/-
pacheck's text format: a PAC proof in three files.

  * input: the axioms, each `<index> <poly>;`
  * proof: the rules, each one of
      `<index> % <index> [*(<poly>)] + ... , <poly>;`  a linear combination of
          established polynomials, with optional cofactors, and its conclusion
      `<index> + <index>, <index>, <poly>;`  the sum of two polynomials, and
          its conclusion (pacheck 1)
      `<index> * <index>, <poly>, <poly>;`  a polynomial times a cofactor, and
          its conclusion (pacheck 1)
      `<index> d;`  deletes the polynomial with that index
  * target: `<poly>;`

A polynomial is a sum of monomials `[<coefficient>[*]] <variable>*<variable>...`
joined by `+` and `-`; a variable is a letter followed by letters, digits and
`_`.  This is the grammar of pacheck 2.0, together with the two rules of
pacheck 1, which are linear combinations of one or two summands.  The checker
accepts when pacheck does: every rule checks and some rule concludes the target
(`verdict`).  As in pacheck, an index must not be in use when a rule introduces
it, and a rule may cite only polynomials that are established and not deleted.

Variables are Boolean (`x * x = x`), unless the parser is told otherwise
(`exponents`, pacheck 1's `-e`).  Then they are ordinary indeterminates, and a
variable may carry an exponent, `x^3`, which is read as `x*x*x`.  A monomial is
stored with one entry per factor, so `maxDegree` bounds the degree that
exponents can give it.

Extension rules (`<index> = <variable>, <poly>;`) are not supported, and are
reported as an error.

The parser is ordinary compiled code and is not verified: `checkPacheck_sound`
(`PacheckSound.lean`) is about the polynomials it returns (`pacheckCert`), and
`pacheckNames` maps the variable numbers back to their names.  Run it with
`native_decide`, or as the `paccheck` executable (`Main.lean`), which does not
depend on Mathlib.
-/
import PacCheck.Checker
import Std.Data.HashMap
import Std.Data.HashSet

namespace PacCheck

/-! ### Tokens -/

inductive Tok where
  | num (n : Nat)
  | var (name : String)
  /-- One of `+ - * % , ; = ( ) ^`. -/
  | sym (c : Char)
  /-- A character that cannot start a token. -/
  | bad (c : Char)
  | eof
  deriving Inhabited, BEq, Repr

/-- The tokens of a file, with the line each one starts on. -/
structure Lexer where
  toks    : Array Tok := #[]
  lines   : Array Nat := #[]
  line    : Nat := 1
  /-- The number or variable being read, and the line it started on. -/
  cur     : Option Tok := none
  curLine : Nat := 1

namespace Lexer

def flush (l : Lexer) : Lexer :=
  match l.cur with
  | none => l
  | some t => { l with toks := l.toks.push t, lines := l.lines.push l.curLine, cur := none }

def push (l : Lexer) (t : Tok) : Lexer :=
  { l with toks := l.toks.push t, lines := l.lines.push l.line }

def start (l : Lexer) (t : Tok) : Lexer :=
  { l.flush with cur := some t, curLine := l.line }

/-- pacheck's tokenizer: a number is a run of digits, a variable a letter
    followed by letters, digits and `_`, and blanks separate. -/
def step (l : Lexer) (c : Char) : Lexer :=
  if c.isDigit then
    match l.cur with
    | some (.num n) => { l with cur := some (.num (10 * n + (c.toNat - '0'.toNat))) }
    | some (.var x) => { l with cur := some (.var (x.push c)) }
    | _ => l.start (.num (c.toNat - '0'.toNat))
  else if c.isAlpha then
    match l.cur with
    | some (.var x) => { l with cur := some (.var (x.push c)) }
    | _ => l.start (.var (String.singleton c))
  else if c == '_' then
    match l.cur with
    | some (.var x) => { l with cur := some (.var (x.push c)) }
    | _ => l.flush.push (.bad c)
  else if c == '\n' then { l.flush with line := l.line + 1 }
  else if c == ' ' || c == '\t' || c == '\r' then l.flush
  else if "+-*%,;=()^".contains c then l.flush.push (.sym c)
  else l.flush.push (.bad c)

end Lexer

def lex (s : String) : Lexer := (s.foldl Lexer.step {}).flush

/-! ### Parsing -/

structure ParseState where
  toks  : Array Tok := #[]
  lines : Array Nat := #[]
  pos   : Nat := 0
  /-- Variable names to numbers, and back. -/
  ids   : Std.HashMap String Nat := {}
  names : Array String := #[]
  /-- The indices established and not deleted. -/
  live  : Std.HashSet Nat := {}
  /-- Whether variables are ordinary indeterminates, which may carry
      exponents (pacheck 1's `-e`), rather than Boolean. -/
  exponents : Bool := false

namespace Parse

abbrev P := StateT ParseState (Except String)

def peek : P Tok := do
  let s ← get
  pure (s.toks.getD s.pos .eof)

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

def fail {α : Type} (msg : String) : P α := do
  let s ← get
  let line := s.lines.getD s.pos (s.lines.back?.getD 1)
  let at_ := match s.toks.getD s.pos .eof with
    | .num n => s!" at '{n}'"
    | .var x => s!" at '{x}'"
    | .sym c | .bad c => s!" at '{c}'"
    | .eof => " at end of file"
  throw s!"line {line}{at_}: {msg}"

def expect (c : Char) : P Unit := do
  if (← peek) == .sym c then advance else fail s!"expected '{c}'"

def skipStar : P Unit := do
  if (← peek) == .sym '*' then advance

/-- The number of a variable: the next free one the first time it is seen. -/
def intern (x : String) : P Nat := modifyGet fun s =>
  match s.ids[x]? with
  | some i => (i, s)
  | none => (s.names.size, { s with ids := s.ids.insert x s.names.size,
                                     names := s.names.push x })

def index : P Nat := do
  match ← peek with
  | .num n => advance; pure n
  | _ => fail "expected an index"

/-- The largest degree that exponents may give a monomial.  `x^e` is stored as
    `e` copies of `x`, and the multiplication of monomials recurses once per
    factor, so this keeps a large exponent from exhausting memory or the
    stack. -/
def maxDegree : Nat := 10000

/-- The exponent of a variable, 1 if there is no `^`.  `acc` is the monomial
    so far. -/
def exponent (acc : Array Nat) : P Nat := do
  unless (← peek) == .sym '^' do return 1
  unless (← get).exponents do
    fail "exponents are allowed only with -e, which makes variables not Boolean"
  advance
  match ← peek with
  | .num e =>
    if acc.size + e > maxDegree then
      fail s!"exponents give the monomial a degree above {maxDegree}"
    advance
    pure e
  | _ => fail "expected an exponent"

partial def vars (acc : Array Nat) : P (Array Nat) := do
  match ← peek with
  | .var x =>
    advance
    let i ← intern x
    let e ← exponent acc
    skipStar
    vars (acc ++ Array.replicate e i)
  | _ => pure acc

/-- A monomial, its sign already read. -/
def mono (neg : Bool) : P (Int × Mono) := do
  let c : Int ← match ← peek with
    | .num n => do advance; pure n
    | .var _ => pure 1
    | _ => fail "expected a monomial"
  skipStar
  let vs ← vars #[]
  pure (if neg then -c else c, vs.toList)

def isSeparator : Tok → Bool
  | .sym ',' | .sym ';' | .sym ')' => true
  | _ => false

partial def polyRest (acc : Array (Int × Mono)) : P Poly := do
  match ← peek with
  | .sym '+' => advance; polyRest (acc.push (← mono false))
  | .sym '-' => advance; polyRest (acc.push (← mono true))
  | t => if isSeparator t then pure acc.toList
         else fail "expected '+', '-', ',', ';' or ')'"

def poly : P Poly := do
  let neg ← if (← peek) == .sym '-' then do advance; pure true else pure false
  polyRest #[← mono neg]

def cite (i : Nat) : P Unit := do
  unless (← get).live.contains i do
    fail s!"polynomial {i} is not established, or was deleted"

def establish (i : Nat) : P Unit := do
  if (← get).live.contains i then fail s!"index {i} already exists"
  modify fun s => { s with live := s.live.insert i }

/-- `<index> [*(<poly>)]`, joined by `+`, up to the `,`. -/
partial def summands (acc : Array (Nat × Poly)) : P (List (Nat × Poly)) := do
  let i ← index
  cite i
  let c ← if (← peek) == .sym '*' then do
      advance; expect '('
      let p ← poly
      expect ')'; pure p
    else pure [(1, [])]
  let acc := acc.push (i, c)
  match ← peek with
  | .sym '+' => advance; summands acc
  | .sym ',' => advance; pure acc.toList
  | _ => fail "expected '+' or ','"

partial def axioms (acc : Array (Nat × Poly)) : P (List (Nat × Poly)) := do
  if (← peek) == .eof then return acc.toList
  let i ← index
  let p ← poly
  expect ';'
  establish i
  axioms (acc.push (i, p))

partial def rules (acc : Array Step) : P (List Step) := do
  if (← peek) == .eof then return acc.toList
  let i ← index
  match ← peek with
  | .var "d" =>
    advance; expect ';'
    modify fun s => { s with live := s.live.erase i }
    rules acc
  | .sym '%' =>
    if (← get).live.contains i then fail s!"index {i} already exists"
    advance
    let ss ← if (← peek) == .sym ',' then do advance; pure [] else summands #[]
    let c ← poly
    expect ';'
    establish i
    rules (acc.push { idx := i, summands := ss, concl := c })
  | .sym '+' =>
    -- pacheck 1's addition: `<index> + <index>, <index>, <conclusion>;`
    if (← get).live.contains i then fail s!"index {i} already exists"
    advance
    let a ← index
    cite a
    expect ','
    let b ← index
    cite b
    expect ','
    let c ← poly
    expect ';'
    establish i
    rules (acc.push { idx := i, summands := [(a, [(1, [])]), (b, [(1, [])])], concl := c })
  | .sym '*' =>
    -- pacheck 1's multiplication: `<index> * <index>, <cofactor>, <conclusion>;`
    if (← get).live.contains i then fail s!"index {i} already exists"
    advance
    let a ← index
    cite a
    expect ','
    let q ← poly
    expect ','
    let c ← poly
    expect ';'
    establish i
    rules (acc.push { idx := i, summands := [(a, q)], concl := c })
  | .sym '=' => fail "extension rules are not supported"
  | _ => fail "expected 'd', '%', '+', '*' or '='"

def target : P Poly := do
  let p ← poly
  expect ';'
  unless (← peek) == .eof do fail "expected the end of the file"
  pure p

/-- Runs `p` on the text of a file; variable numbers and established indices
    carry over from the files before. -/
def file {α : Type} (name text : String) (p : P α) (st : ParseState) :
    Except String (α × ParseState) :=
  let l := lex text
  match p.run { st with toks := l.toks, lines := l.lines, pos := 0 } with
  | .ok r => .ok r
  | .error e => .error s!"{name}: {e}"

end Parse

/-- A proof in pacheck's format, parsed. -/
structure PacProof where
  cert  : Cert
  /-- Variable `v` is named `names[v]`. -/
  names : Array String

/-- Parses the three files; `names` are the files' names for error messages.
    Without a target, the target is the zero polynomial.  With `exponents`, the
    variables are ordinary indeterminates and may carry exponents; otherwise
    they are Boolean. -/
def parsePacheckWith (names : String × String × String)
    (input proof : String) (target : Option String) (exponents : Bool := false) :
    Except String PacProof := do
  let (axs, st) ← Parse.file names.1 input (Parse.axioms #[]) { exponents }
  let (steps, st) ← Parse.file names.2.1 proof (Parse.rules #[]) st
  let (tgt, st) ← match target with
    | some t => Parse.file names.2.2 t Parse.target st
    | none => pure ([], st)
  pure { cert := { axioms := axs, steps := steps, target := tgt, boolean := !exponents },
         names := st.names }

def parsePacheck (input proof : String) (target : Option String) (exponents : Bool := false) :
    Except String PacProof :=
  parsePacheckWith ("input", "proof", "target") input proof target exponents

/-- The parsed proof, or the empty one if a file does not parse.  Its variables
    are Boolean unless `exponents` is set, whether or not the files parse
    (`pacheckCert_boolean`). -/
def pacheckCert (input proof target : String) (exponents : Bool := false) : Cert :=
  match parsePacheck input proof (some target) exponents with
  | .ok pf => { pf.cert with boolean := !exponents }
  | .error _ => { axioms := [], steps := [], target := [], boolean := !exponents }

theorem pacheckCert_boolean (input proof target : String) (exponents : Bool) :
    (pacheckCert input proof target exponents).boolean = !exponents := by
  unfold pacheckCert
  split <;> rfl

/-- The names of the variables of `pacheckCert`: variable `v` is `names[v]`. -/
def pacheckNames (input proof target : String) (exponents : Bool := false) : Array String :=
  match parsePacheck input proof (some target) exponents with
  | .ok pf => pf.names
  | .error _ => #[]

/-- The files parse, every rule checks, and some rule concludes the target. -/
def checkPacheck (input proof target : String) (exponents : Bool := false) : Bool :=
  match parsePacheck input proof (some target) exponents with
  | .ok pf => verdict { pf.cert with boolean := !exponents } == .checked
  | .error _ => false

end PacCheck
