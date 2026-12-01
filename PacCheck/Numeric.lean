/-
The numeric certificate format, which AMulet2 and TalisMan2 write with
`-lean-reflect`: a PAC proof as one string of integers, separated by spaces.
Variables are natural numbers (AMulet2 uses AIGER literals).

    certificate := axiom* 0  step* 0  target
    axiom       := 1 index poly
    step        := 1 index n (premise cofactor)^n conclusion
    target      := poly
    poly        := n (coefficient k variable^k)^n

A polynomial is its number of terms, then each term as its coefficient, its
number of variables, and the variables: `-z + x*y` with x, y, z = 1, 2, 3 is
`2 -1 1 3 1 2 1 2`, the constant 1 is `1 1 0`, and 0 is `0`.  The `1` before
each axiom and step says that another one follows, the `0` that none does.  A
step claims that its conclusion equals the sum of `cofactor * env[premise]`,
where `env[premise]` is an axiom or an earlier step's conclusion.

For example, the axiom `-z + x*y` (an AND gate), times `1 - x`, gives
`-z + x*z`:

    1 1  2 -1 1 3 1 2 1 2       axiom 1: -z + x*y
    0                           no more axioms
    1 2 1                       step 2, 1 summand:
      1  2 1 0 -1 1 1             premise 1, cofactor 1 - x
         2 -1 1 3 1 2 1 3         conclusion -z + x*z
    0                           no more steps
    2 -1 1 3 1 2 1 3            target -z + x*z

The checker accepts if every step checks and the target is the conclusion of
the last step (`checkParsed`).  Nothing reports parse errors: a malformed
certificate is read as some proof, and the soundness theorems are about what
was read (`certAxioms`, `certTarget`).

A string literal elaborates in constant time, however long, and the parser is
structurally recursive, so the kernel can run `checkCertK` (`decide`) and
compiled code `checkCert` (`native_decide`).  `checkCert` splits at spaces
only (`tokenizeFast`); `checkCertK` at any character other than a digit or `-`.
-/
import PacCheck.Sound

namespace PacCheck

variable {S : Type} [CommRing S] {σ : Nat → S}

/-! ### Parsing -/

/-- `String.splitOn` is defined by well-founded recursion, which the kernel will
    not unfold (as for `List.mergeSort`, see `msort`).  This scans the literal's
    characters instead: structural recursion on `s.data`, which the kernel
    *does* expand for a string literal.  Any character that is neither a digit
    nor `-` separates.

    A left fold, collecting the tokens newest first: `native_decide` runs this
    in the interpreter, which gives up at around 1.3 million nested calls, and a
    certificate has more tokens than that from 16 bits on (`bp-ar-rc-16`;
    AMulet2's 48-bit `r48`). -/
def tokStep : Option (Bool × Nat) × List Int → Char → Option (Bool × Nat) × List Int
  | (cur, acc), c =>
    let d := c.toNat
    if d == 45 then (some (true, 0), acc)
    else if Nat.ble 48 d && Nat.ble d 57 then
      match cur with
      | none => (some (false, d - 48), acc)
      | some (neg, n) => (some (neg, n * 10 + (d - 48)), acc)
    else
      match cur with
      | none => (none, acc)
      | some (neg, n) => (none, (if neg then -(n : Int) else (n : Int)) :: acc)

def tokFinish : Option (Bool × Nat) × List Int → List Int
  | (none, acc) => acc.reverse
  | (some (neg, n), acc) => ((if neg then -(n : Int) else (n : Int)) :: acc).reverse

def tokenize (s : String) : List Int := tokFinish (s.toList.foldl tokStep (none, []))

/-- What compiled code runs in place of `tokenize`: the same fold, over the
    string rather than its character list, which `s.toList` would build in full
    first -- 24 bytes per character, 84 GB for the largest certificate. -/
def tokenizeImpl (s : String) : List Int := tokFinish (s.foldl tokStep (none, []))

@[csimp] theorem tokenize_eq_tokenizeImpl : @tokenize = @tokenizeImpl := by
  funext s
  simp [tokenize, tokenizeImpl, String.foldl_eq_foldl_toList]

def parseMono : Nat → List Int → Mono × List Int
  | 0, ts => ([], ts)
  | n+1, v :: ts => let (m, r) := parseMono n ts; (v.toNat :: m, r)
  | _+1, [] => ([], [])

def parseTerms : Nat → List Int → Poly × List Int
  | 0, ts => ([], ts)
  | n+1, c :: k :: ts =>
    let (m, r)  := parseMono k.toNat ts
    let (p, r') := parseTerms n r
    ((c, m) :: p, r')
  | _+1, ts => ([], ts)

def parsePoly : List Int → Poly × List Int
  | n :: ts => parseTerms n.toNat ts
  | [] => ([], [])

def parseSummands : Nat → List Int → List (Nat × Poly) × List Int
  | 0, ts => ([], ts)
  | n+1, i :: ts =>
    let (c, r)  := parsePoly ts
    let (ss, r') := parseSummands n r
    ((i.toNat, c) :: ss, r')
  | _+1, [] => ([], [])

/-- `1 <idx> <poly>` repeated, terminated by `0`. -/
def parseAxioms : Nat → List Int → List (Nat × Poly) × List Int
  | 0, ts => ([], ts)
  | _+1, 0 :: ts => ([], ts)
  | f+1, 1 :: i :: ts =>
    let (p, r)   := parsePoly ts
    let (as, r') := parseAxioms f r
    ((i.toNat, p) :: as, r')
  | _+1, ts => ([], ts)

/-- `1 <idx> <n> [<premise> <cofactor>]* <conclusion>` repeated, terminated by `0`. -/
def parseSteps : Nat → List Int → List Step × List Int
  | 0, ts => ([], ts)
  | _+1, 0 :: ts => ([], ts)
  | f+1, 1 :: i :: n :: ts =>
    let (ss, r)  := parseSummands n.toNat ts
    let (c, r')  := parsePoly r
    let (st, r'') := parseSteps f r'
    ({ idx := i.toNat, summands := ss, concl := c } :: st, r'')
  | _+1, ts => ([], ts)

/-! ### Certificates -/

/-- Parses a certificate with a given tokenizer.  Soundness does not depend on
    the tokenizer: axioms, steps and target all come from the same token list,
    and the soundness theorems are about what was parsed. -/
def parseCertWith (tok : String → List Int) (cert : String) : Cert :=
  let ts    := tok cert
  let fuel  := ts.length
  let axs   := parseAxioms fuel ts
  let stps  := parseSteps fuel axs.2
  { axioms := axs.1, steps := stps.1, target := (parsePoly stps.2).1 }

/-- The tokenizer of the compiled checker: the library's splitting and number
    parsing, which run as part of the Lean binary instead of one interpreted
    call per character -- 2.5 s instead of 24 s on a 59 MB certificate.  It
    agrees with `tokenize` on the certificates AMulet2 and TalisMan2 emit, which
    consist of numbers separated by single spaces; on other strings the two may
    differ, which affects only which certificates are accepted. -/
def tokenizeFast (s : String) : List Int := (s.splitOn " ").filterMap String.toInt?

/-- Tokenizes the certificate once.  Callers that need several of its parts
    parse once and pass the result on. -/
def parseCert (cert : String) : Cert := parseCertWith tokenizeFast cert

/-- The same with the structural `tokenize`, which the kernel can reduce
    (`String.splitOn` is defined by well-founded recursion). -/
def parseCertK (cert : String) : Cert := parseCertWith tokenize cert

def checkCert (cert : String) : Bool := checkParsed (parseCert cert)

/-- `checkCert` for kernel reduction (`decide`). -/
def checkCertK (cert : String) : Bool := checkParsed (parseCertK cert)

/-! ### Soundness -/

/-- The pieces `checkCert` parses out of a certificate. -/
def certAxioms (cert : String) : List (Nat × Poly) := (parseCert cert).axioms

def certSteps (cert : String) : List Step := (parseCert cert).steps

def certTarget (cert : String) : Poly := (parseCert cert).target

/-- **Soundness.**  If the checker accepts, and every axiom polynomial vanishes
    at an idempotent valuation, then the target vanishes there too.

    For a circuit, the axioms are its gate constraints, which vanish at the
    valuation that evaluating the circuit on an input gives; the theorem then
    says that the target -- the specification -- vanishes on every input. -/
theorem checkCert_sound (h : Idem σ) (cert : String)
    (hax : ∀ i p, (i, p) ∈ certAxioms cert → evalPoly σ p = 0)
    (hchk : checkCert cert = true) :
    evalPoly σ (certTarget cert) = 0 :=
  checkParsed_sound h (parseCert cert) hax hchk

/-- The same for the kernel variant, which tokenizes structurally. -/
theorem checkCertK_sound (h : Idem σ) (cert : String)
    (hax : ∀ i p, (i, p) ∈ (parseCertK cert).axioms → evalPoly σ p = 0)
    (hchk : checkCertK cert = true) :
    evalPoly σ (parseCertK cert).target = 0 :=
  checkParsed_sound h (parseCertK cert) hax hchk

end PacCheck
