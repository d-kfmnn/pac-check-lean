/-
Sparse polynomials with integer coefficients, and the arithmetic the checker
runs on them.

A variable is a `Nat`, a monomial a list of variables, and a polynomial a list
of (coefficient, monomial) terms.  The variables are either Boolean, as in PAC
(`boolean = true`), or ordinary indeterminates, as with pacheck 1's `-e`
(`boolean = false`).  Boolean variables satisfy `x^2 = x`, so a monomial is a
*set* of variables: `sortMono` dedupes on insert, which is `x^2 = x` built into
the representation instead of applied as a rewrite.  Otherwise a monomial is a
*multiset*, a sorted list with repetitions: `x^3*y` is `[x, x, x, y]`.  The flag
matters to `insertSorted` and `monMergeFuel` only, and `Sound.lean` shows that
deduplication is the only Boolean fact the checker uses.

Everything here is structurally recursive (fuel where the recursion is not on a
constructor), for two reasons: the soundness proof inducts on the definitions
directly, and the kernel can unfold them, so that a proof can be checked by
`decide` as well as by `native_decide`.  Where the structural version is slow
as compiled code, a `@[csimp]` lemma swaps in the library's implementation.
-/
namespace PacCheck

abbrev Mono := List Nat            -- sorted; deduped if the variables are Boolean
abbrev Poly := List (Int × Mono)

/-! ### Monomial and polynomial arithmetic -/

/-- Inserts `x` into a sorted monomial.  A Boolean variable that is there
    already is not inserted again: `x * x = x`. -/
def insertSorted (boolean : Bool) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then (if boolean then y :: ys else x :: y :: ys)
    else y :: insertSorted boolean x ys

/-- Strictly ascending.  Recursion on the tail, so that it is structural. -/
def ascending : List Nat → Bool
  | [] => true
  | x :: xs =>
    match xs with
    | [] => true
    | y :: _ => x < y && ascending xs

/-- Strictly descending. -/
def descending : List Nat → Bool
  | [] => true
  | x :: xs =>
    match xs with
    | [] => true
    | y :: _ => y < x && descending xs

/-- Sorted, and deduplicated if the variables are Boolean.  AMulet2 writes the
    variables of a monomial in descending order, the worst case for the
    insertion sort, so a monomial that is already strictly monotone is only
    checked, and reversed if needed.  It has no repeated variables, so this is
    right for both kinds of variables. -/
def sortMono (boolean : Bool) (m : Mono) : Mono :=
  if ascending m then m
  else if descending m then m.reverse
  else m.foldr (insertSorted boolean) []

/-- Merges two sorted monomials in one pass.  A Boolean variable occurring in
    both is kept once, which is `x^2 = x`; any other is kept from both.  The
    fuel makes it structural, as for `mergeAddFuel`; `a.length + b.length` is
    enough. -/
def monMergeFuel (boolean : Bool) : Nat → Mono → Mono → Mono
  | 0, as, bs => as ++ bs
  | _+1, [], bs => bs
  | _+1, as, [] => as
  | f+1, x :: xs, y :: ys =>
    if x < y then x :: monMergeFuel boolean f xs (y :: ys)
    else if y < x then y :: monMergeFuel boolean f (x :: xs) ys
    else if boolean then x :: monMergeFuel boolean f xs ys
    else x :: monMergeFuel boolean f xs (y :: ys)

/-- The product of two monomials.  Sorted if both are; any other input still
    gives the right value, and `normalize` sorts its monomials anyway. -/
def monMul (boolean : Bool) (a b : Mono) : Mono :=
  monMergeFuel boolean (a.length + b.length) a b

def monLt : Mono → Mono → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x != y then x < y else monLt xs ys

/-- `combineAdjacent` from the current run `(c, m)` on, with the finished terms
    in `acc`, last first.  Tail recursive: a recursion per term overflowed the
    interpreter's stack on a product of a TalisMan2 certificate. -/
def combineGo : List (Int × Mono) → Int → Mono → List (Int × Mono) → List (Int × Mono)
  | [], c, m, acc => (if c == 0 then acc else (c, m) :: acc).reverse
  | (c2, m2) :: rest, c, m, acc =>
    if m2 == m then combineGo rest (c + c2) m acc
    else combineGo rest c2 m2 (if c == 0 then acc else (c, m) :: acc)

/-- Merge adjacent equal monomials in a sorted term list, dropping cancellations. -/
def combineAdjacent : List (Int × Mono) → List (Int × Mono)
  | [] => []
  | (c, m) :: rest => combineGo rest c m []

/-! ### Sorting

`List.mergeSort` is defined by well-founded recursion, which the kernel will not
unfold: `decide` on `checkCert` gets stuck there before any arithmetic happens.
`msort` is the same algorithm carried on fuel, which is structural: the same
split into the first `⌈n/2⌉` elements and the rest, and the same stable merge.
With fuel `l.length` it therefore computes exactly `List.mergeSort`
(`msort_eq_msortImpl`), so the kernel reduces `msort` while compiled code runs
the library's sort, which is part of the Lean binary.  Sortedness is not needed
for soundness -- `normalize` has only to permute -- but it is needed for the
checker to *accept*. -/

/-- `List.merge`, carried on fuel; `xs.length + ys.length` is enough. -/
def mergeLe {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x :: xs, [] => x :: xs
  | f+1, x :: xs, y :: ys =>
    if le x y then x :: mergeLe le f xs (y :: ys)
    else y :: mergeLe le f (x :: xs) ys

/-- `List.mergeSort`, carried on fuel. -/
def msortFuel {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | f+1, a :: b :: rest =>
    let n := ((a :: b :: rest).length + 1) / 2
    let xs := msortFuel le f ((a :: b :: rest).take n)
    let ys := msortFuel le f ((a :: b :: rest).drop n)
    mergeLe le (xs.length + ys.length) xs ys

def msort {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  msortFuel le l.length l

/-- What compiled code runs in place of `msort`. -/
def msortImpl {α : Type} (le : α → α → Bool) (l : List α) : List α :=
  l.mergeSort le

theorem mergeLe_eq_merge {α : Type} (le : α → α → Bool) :
    ∀ (f : Nat) (xs ys : List α), xs.length + ys.length ≤ f →
      mergeLe le f xs ys = List.merge xs ys le
  | 0, xs, ys, h => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy; simp [mergeLe]
  | _+1, [], ys, _ => by simp [mergeLe]
  | _+1, x :: xs, [], _ => by simp [mergeLe]
  | f+1, x :: xs, y :: ys, h => by
    rw [mergeLe, List.cons_merge_cons]
    split
    · rw [mergeLe_eq_merge le f xs (y :: ys) (by simp at h ⊢; omega)]
    · rw [mergeLe_eq_merge le f (x :: xs) ys (by simp at h ⊢; omega)]

theorem msortFuel_eq_mergeSort {α : Type} (le : α → α → Bool) :
    ∀ (f : Nat) (l : List α), l.length ≤ f → msortFuel le f l = l.mergeSort le
  | 0, l, h => by
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hl; simp [msortFuel]
  | _+1, [], _ => by simp [msortFuel]
  | _+1, [a], _ => by simp [msortFuel]
  | f+1, a :: b :: rest, h => by
    have h1 : ((a :: b :: rest).take (((a :: b :: rest).length + 1) / 2)).length ≤ f := by
      simp at h ⊢; omega
    have h2 : ((a :: b :: rest).drop (((a :: b :: rest).length + 1) / 2)).length ≤ f := by
      simp at h ⊢; omega
    simp only [msortFuel]
    rw [msortFuel_eq_mergeSort le f _ h1, msortFuel_eq_mergeSort le f _ h2,
      mergeLe_eq_merge le _ _ _ (Nat.le_refl _), List.mergeSort]
    simp only [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]

@[csimp] theorem msort_eq_msortImpl : @msort = @msortImpl := by
  funext α le l
  exact msortFuel_eq_mergeSort le l.length l (Nat.le_refl _)

def normalize (boolean : Bool) (p : Poly) : Poly :=
  combineAdjacent (msort (fun a b => !monLt b.2 a.2) (p.map (fun t => (t.1, sortMono boolean t.2))))

/-- Both operands are already normalised, so a linear merge is correct and is
    cheaper than renormalising -- this is the checker's hot loop.

    Consuming from whichever side is behind is not structural recursion on
    either argument, so Lean compiles it by well-founded recursion and the
    kernel will not unfold it.  The fuel makes it structural; one element is
    consumed per step, so `a.length + b.length` is exactly enough and the
    out-of-fuel case is unreachable.  It returns `as ++ bs` all the same, which
    has the same value -- `evalPoly_append` -- so the soundness proof needs no
    argument that the fuel suffices.  The merged terms are collected in `acc`,
    last first, so that the recursion is a loop: one call per term exhausted
    the interpreter's stack on long polynomials, as for `combineAdjacent`. -/
def mergeAddFuel : Nat → Poly → Poly → Poly → Poly
  | 0, as, bs, acc => acc.reverseAux (as ++ bs)
  | _+1, [], bs, acc => acc.reverseAux bs
  | _+1, as, [], acc => acc.reverseAux as
  | f+1, (c1, m1) :: as, (c2, m2) :: bs, acc =>
    if monLt m1 m2 then mergeAddFuel f as ((c2, m2) :: bs) ((c1, m1) :: acc)
    else if monLt m2 m1 then mergeAddFuel f ((c1, m1) :: as) bs ((c2, m2) :: acc)
    else
      let c := c1 + c2
      if c == 0 then mergeAddFuel f as bs acc else mergeAddFuel f as bs ((c, m1) :: acc)

def mergeAdd (a b : Poly) : Poly := mergeAddFuel (a.length + b.length) a b []

/-- Sorts the monomials of a polynomial, not its terms. -/
def sortTerms (boolean : Bool) (p : Poly) : Poly := p.map (fun t => (t.1, sortMono boolean t.2))

/-- The monomials of both factors are sorted once, so that each of the
    `a.length * b.length` products is a linear merge. -/
def polyMul (boolean : Bool) (a b : Poly) : Poly :=
  let b' := sortTerms boolean b
  normalize boolean ((sortTerms boolean a).foldr
    (fun t acc => b'.map (fun u => (t.1 * u.1, monMul boolean t.2 u.2)) ++ acc) [])

def polyEq (boolean : Bool) (a b : Poly) : Bool := normalize boolean a == normalize boolean b

/-- The comparison of a step: the combination `v` that `evalCombo` computes is
    normalised already (`polyMul` normalises, `mergeAdd` preserves it), so only
    the stated conclusion is.  Sound for any `v`; normalising `v` again, as
    `polyEq` would, only costs a sort per step. -/
def stepEq (boolean : Bool) (v c : Poly) : Bool := v == normalize boolean c

end PacCheck
