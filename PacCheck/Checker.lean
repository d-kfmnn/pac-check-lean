/-
The checker: replays the steps of a PAC proof.

A proof consists of axioms -- indexed polynomials assumed to vanish -- and
steps.  A step has an index, a linear combination `Σ cᵢ · pᵢ` of earlier
polynomials `pᵢ`, cited by index, with polynomial cofactors `cᵢ`, and a stated
conclusion.  The step checks if the combination, computed, equals the
conclusion, which is then established under the step's index.

There are two acceptance conditions:

  * `checkParsed`: the target is the conclusion of the **last** step, as in
    the numeric format of AMulet2 and TalisMan2 (`Numeric.lean`);
  * `verdict`: the target is the conclusion of **some** step, as in pacheck's
    text format (`Pacheck.lean`).

Neither accepts a target that is only an axiom.  `Sound.lean` proves both sound.

A certificate says whether its variables are Boolean (`Cert.boolean`), and the
arithmetic of every step follows it (`Poly.lean`).
-/
import PacCheck.Poly

namespace PacCheck

/-- A proof step: `concl` is claimed to equal the sum of `cofactor * premise`
    over its summands. -/
structure Step where
  idx      : Nat
  summands : List (Nat × Poly)     -- premise index, cofactor
  concl    : Poly
  deriving Inhabited

/-! ### Checking -/

/-- Slots are `none` until installed.  Citing an index that was never
    established is a hard failure rather than silently reading as the zero
    polynomial -- sound either way, but strictness catches pipeline bugs. -/
def emptyEnv (n : Nat) : Array (Option Poly) := Array.replicate n none

def install (env : Array (Option Poly)) : List (Nat × Poly) → Array (Option Poly)
  | [] => env
  | (i, p) :: rest => install (if i < env.size then env.set! i (some p) else env) rest

/-- One round of pairwise sums: `[a, b, c, d, e]` becomes `[a+b, c+d, e]`. -/
def mergePairs : List Poly → List Poly
  | a :: b :: rest => mergeAdd a b :: mergePairs rest
  | ps => ps

/-- The sum of a list of polynomials as a balanced tree of `mergeAdd`s, so
    that each term takes part in about `log₂ n` merges.  Adding the products
    one by one to a running sum merges each of them with all the terms
    accumulated so far: a TalisMan2 step adds 1,024 small products whose
    running sum grows to thousands of terms, which took 17 of the 38 s that
    checking `bp-wt-ks` took.  Each round halves the list, so a fuel of its
    length suffices; running out sums the rest one by one, which has the same
    value. -/
def mergeAllFuel : Nat → List Poly → Poly
  | _, [] => []
  | _, [p] => p
  | 0, ps => ps.foldr mergeAdd []
  | f+1, ps => mergeAllFuel f (mergePairs ps)

def mergeAll (ps : List Poly) : Poly := mergeAllFuel ps.length ps

/-- The product of each summand's cofactor with the polynomial it cites, or
    `none` if one cites an index that was never established. -/
def products (boolean : Bool) (env : Array (Option Poly)) :
    List (Nat × Poly) → Option (List Poly)
  | [] => some []
  | s :: rest =>
    match env.getD s.1 none, products boolean env rest with
    | some q, some ps => some (polyMul boolean s.2 q :: ps)
    | _, _ => none

def evalCombo (boolean : Bool) (env : Array (Option Poly)) (ss : List (Nat × Poly)) :
    Option Poly :=
  (products boolean env ss).map mergeAll

def checkSteps (boolean : Bool) (env : Array (Option Poly)) :
    List Step → Option (Array (Option Poly))
  | [] => some env
  | s :: rest =>
    match evalCombo boolean env s.summands with
    | none => none
    | some v =>
      if stepEq boolean v s.concl && s.idx < env.size
      then checkSteps boolean (env.set! s.idx (some s.concl)) rest
      else none

/-- A certificate, parsed. -/
structure Cert where
  axioms : List (Nat × Poly)
  steps  : List Step
  target : Poly
  /-- Whether the variables are Boolean (`x * x = x`), as in PAC, or ordinary
      indeterminates, as with pacheck 1's `-e`. -/
  boolean : Bool := true

/-- The environment the steps of `pc` start from: a slot for every index the
    proof uses, and the axioms installed. -/
def initEnv (pc : Cert) : Array (Option Poly) :=
  install (emptyEnv ((pc.steps.foldl (fun a s => max a s.idx)
    (pc.axioms.foldl (fun a x => max a x.1) 0)) + 1)) pc.axioms

/-- The numeric format's acceptance condition: every step checks, and the
    target is the conclusion of the **last** step, not merely equal to
    something in the environment.

    Scanning the environment would accept a target that coincides with an axiom,
    i.e. that was never derived at all -- sound, since axioms vanish too, but not
    the statement wanted, which is that the target *follows from* the axioms.
    It is also the whole cost of the final phase: the scan renormalises every
    accumulated polynomial (22k of them for a 32-bit multiplier) where this is
    one comparison.  AMulet2's certificates end with the target at all three
    granularities, including `-p3`, whose proof is a single step. -/
def checkParsed (pc : Cert) : Bool :=
  match pc.steps.getLast? with
  | none => false
  | some last =>
    if !polyEq pc.boolean last.concl pc.target then false else
    match checkSteps pc.boolean (initEnv pc) pc.steps with
    | none => false
    | some _ => true

/-! ### The target as the conclusion of some step -/

/-- `checkSteps`, which also reports whether a step concludes `t`.  `t` must be
    normalised: the combination `v` a step computes is, so the comparison is
    a list equality, which fails at the first difference. -/
def checkStepsFind (boolean : Bool) (t : Poly) :
    Array (Option Poly) → Bool → List Step → Option Bool
  | _, found, [] => some found
  | env, found, s :: rest =>
    match evalCombo boolean env s.summands with
    | none => none
    | some v =>
      if stepEq boolean v s.concl && s.idx < env.size
      then checkStepsFind boolean t (env.set! s.idx (some s.concl)) (found || v == t) rest
      else none

/-- What the checker concluded about a proof. -/
inductive Verdict where
  /-- A step does not check, or cites an index that was never established. -/
  | incorrect
  /-- Every step checks, but none of them concludes the target. -/
  | notInferred
  /-- Every step checks, and one of them concludes the target. -/
  | checked
  deriving DecidableEq, Repr, Inhabited

/-- pacheck's acceptance condition: every step checks, and **some** step
    concludes the target.  The proof may go on after it. -/
def verdict (pc : Cert) : Verdict :=
  match checkStepsFind pc.boolean (normalize pc.boolean pc.target) (initEnv pc) false pc.steps with
  | none => .incorrect
  | some false => .notInferred
  | some true => .checked

end PacCheck
