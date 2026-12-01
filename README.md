# PacCheck

A checker for PAC (Practical Algebraic Calculus) proofs, written in Lean 4, with
a machine-checked proof of soundness.

A PAC proof derives a target polynomial from a set of axiom polynomials by a
sequence of linear combinations with polynomial cofactors. Tools for algebraic
circuit verification, such as [AMulet2](https://github.com/d-kfmnn/amulet2) and
[TalisMan2](https://github.com/d-kfmnn/talisman2), write such proofs. Their
axioms are the gate constraints of a circuit, and the target is its
specification. Usually the proof is checked by
[pacheck](https://github.com/d-kfmnn/pacheck2), a C program that has to be
trusted. PacCheck checks the same proofs, and Lean's kernel has checked that
it is sound: if it accepts, the target vanishes wherever the axioms do.

PAC's variables are Boolean. PacCheck also checks proofs about ordinary
polynomials, whose variables are not Boolean and may carry exponents, as
pacheck 1 did with `-e`.

There are two ways to use it:

- **`paccheck`**, a drop-in for pacheck: the same files, arguments and exit
  codes.
- **A Lean library**, which turns a checked proof into a Lean theorem about
  your polynomials.

## What is proved

```lean
theorem PacCheck.verdict_sound {S : Type} [CommRing S] {σ : Nat → S}
    (h : Idem σ) (pc : Cert)
    (hax : ∀ i p, (i, p) ∈ pc.axioms → evalPoly σ p = 0)
    (hv : verdict pc = .checked) :
    evalPoly σ pc.target = 0
```

Suppose the checker accepts a proof, and every axiom evaluates to zero under a
valuation `σ` of the variables in a commutative ring. Then the target evaluates
to zero too. The valuation's values must be idempotent (`Idem σ`, that is
`σ v * σ v = σ v`), because PAC treats variables as Boolean: `x * x = x`. A
valuation by truth values, `fun v => β (f v)` with `f : Nat → Bool`, has
idempotent values (`idem_beta`).

PAC proofs about circuits work modulo `2^n`, and give the modulus as an axiom,
the constant `2^n`. Take `S = ZMod (2^n)`, where that axiom vanishes.

If the variables are not Boolean ([`-e`](#exponents--e)), the valuation can be
any valuation:

```lean
theorem PacCheck.verdict_sound_ring {S : Type} [CommRing S] {σ : Nat → S}
    (pc : Cert) (hb : pc.boolean = false)
    (hax : ∀ i p, (i, p) ∈ pc.axioms → evalPoly σ p = 0)
    (hv : verdict pc = .checked) :
    evalPoly σ pc.target = 0
```

With `S` the integer polynomials modulo the ideal that the axioms generate,
this says that the target is in that ideal.

The two cases differ in one place only. With Boolean variables, multiplying
monomials and normalising them dedupe variables (`x * x = x`); otherwise they
keep every factor. `Cert.boolean` says which case a certificate is in.

The soundness theorems depend on Lean's three standard axioms only (`propext`,
`Classical.choice` and `Quot.sound`). `lake test` checks this in
[`tests/PacCheckTests/Axioms.lean`](tests/PacCheckTests/Axioms.lean). What
must be trusted:

- Lean's kernel.
- For `native_decide` and `paccheck`, also Lean's compiler.
- The parsers. They are not verified, and the theorems are about the
  polynomials they return; `pacheckCert` and `parseCert` show what those are.

## Proof formats

### pacheck's format

pacheck 2.0's format, with pacheck 1's rules: three files, with one rule or
polynomial per `;`.

| file | contents |
|---|---|
| input | the axioms, each `<index> <polynomial>;` |
| proof | the rules (below) |
| target | `<polynomial>;` |

| rule | meaning |
|---|---|
| `<index> % <index> *(<cofactor>) + <index> + ..., <conclusion>;` | a linear combination; `*(<cofactor>)` may be left out |
| `<index> + <index>, <index>, <conclusion>;` | the sum of two polynomials (pacheck 1) |
| `<index> * <index>, <cofactor>, <conclusion>;` | a polynomial times a cofactor (pacheck 1) |
| `<index> d;` | deletes that polynomial |

A proof may mix the rules of both versions. A polynomial is a sum of monomials
such as `-2*a0*b1`, joined by `+` and `-`. A variable is a letter followed by
letters, digits and `_`. The checker accepts when pacheck does: every rule
checks, and some rule concludes the target. As in pacheck:

- an index must not be in use when a rule introduces it;
- a rule may cite only polynomials that exist and were not deleted.

**Not supported:** extension rules (`<index> = <variable>, <polynomial>;`).
They are reported as an error.

#### Exponents (`-e`)

With `-e` (`exponents := true` in the library), the variables are ordinary
indeterminates rather than Boolean, as with pacheck 1's `-e`: `x*x` is not
`x`, and a variable may carry an exponent, as in `3*x^2*y`. `x^0` is 1. Without
`-e`, an exponent is a parse error.

A monomial is stored with one entry per factor, so `x^13` takes 13. To keep a
large exponent from exhausting memory, exponents may give a monomial a degree
of at most 10,000 (`maxDegree`); a larger one is a parse error.

How paccheck differs from pacheck 1:

- If every rule checks but the target is not inferred, the exit code is 2, as
  in pacheck 2. pacheck 1 exits with 0.
- The target must be the conclusion of a rule. pacheck 1 also accepts a target
  that is an axiom, with a warning.
- A cofactor may contain a variable that occurs nowhere before it. pacheck 1
  rejects that.
- pacheck 1's options other than `-e` are not supported, and neither are
  proofs without indices (its `-i`).

### The numeric format

AMulet2 and TalisMan2 write this format with `-lean-reflect`. It holds the
same three parts as pacheck's files (axioms, rules and target), but as one
list of integers in a single string. Lean elaborates a string literal in
constant time however long it is; written as Lean terms, the polynomials
would make elaboration the bottleneck.

**Variables** are natural numbers rather than names. AMulet2 uses the AIGER
literals of the circuit's signals.

**A polynomial** is its number of terms, followed by each term: its
coefficient, its number of variables, and the variables. Writing x, y and z
for the variables 1, 2 and 3:

| polynomial | encoding | read as |
|---|---|---|
| `-z + x*y` | `2 -1 1 3 1 2 1 2` | 2 terms: −1 times 1 variable (3); +1 times 2 variables (1, 2) |
| `1 - x` | `2 1 0 -1 1 1` | 2 terms: +1 times no variable; −1 times 1 variable (1) |
| `1` | `1 1 0` | 1 term: +1 times no variable |
| `256` | `1 256 0` | 1 term: 256 times no variable |
| `0` | `0` | no terms |

As in pacheck's format, variables are Boolean. A variable may be listed twice
in a term, which means the same as once, and the order of variables and of
terms does not matter.

**A certificate** is the axioms, the steps and the target, one after the
other.

- **Axioms.** Each is `1 <index> <polynomial>`. A `0` ends the axioms.
- **Steps.** Each is `1 <index> <n>`, followed by n summands
  `<premise> <cofactor>`, and then the conclusion `<polynomial>`. A `0` ends
  the steps. The step claims that the conclusion equals the sum of each
  cofactor times the polynomial with index `<premise>`. That polynomial must
  be an axiom or the conclusion of an earlier step. A cofactor of 1 is
  written `1 1 0`.
- **Target.** A last `<polynomial>`.

The `1` in front of each axiom and step says that another one follows, and
the `0` says that none does.

**Example.** The proof from [Using the library](#using-the-library), with
x, y and z the variables 1, 2 and 3. In pacheck's format it is:

```
input:   1 -z+x*y;
proof:   2 % 1 *(1-x), -z+x*z;
target:  x*z - z;
```

In the numeric format it is this string:

```
1 1 2 -1 1 3 1 2 1 2 0 1 2 1 1 2 1 0 -1 1 1 2 -1 1 3 1 2 1 3 0 2 -1 1 3 1 2 1 3
```

Split up and annotated, it reads:

```
1 1   2 -1 1 3 1 2 1 2          axiom 1:  -z + x*y
0                               no more axioms
1 2 1                           step 2, with 1 summand:
      1   2 1 0 -1 1 1            premise 1, cofactor 1 - x
          2 -1 1 3 1 2 1 3        conclusion -z + x*z
0                               no more steps
2 -1 1 3 1 2 1 3                target -z + x*z
```

The step checks because (1 − x)(−z + xy) = −z + xy + xz − xy = −z + xz, using
x·x = x. AMulet2's certificate for a 4-bit multiplier starts with
`1 1 1 256 0 1 2 2 -1 1 18 1 2 10 2`: axiom 1 is the modulus 2^8 = 256, and
axiom 2 is the AND gate `-l18 + b0*a0`, with a0, b0 and l18 the literals 2,
10 and 18. The full certificate is in
[`tests/PacCheckTests/Multiplier.lean`](tests/PacCheckTests/Multiplier.lean),
and the same proof in pacheck's format in `tests/data/sp-ar-cl-4.*`.

**How it differs from pacheck's format.**

- The checker accepts if every step checks and the target is the conclusion
  of the **last** step (`checkParsed`). pacheck accepts a target concluded by
  any step.
- There are no deletions. A step may reuse an index, and then replaces the
  polynomial stored there.
- Separate the integers by spaces only. The compiled checker (`checkCert`)
  splits at spaces, so a newline joins its neighbours into one token, which is
  then dropped. The kernel's checker (`checkCertK`) treats any character other
  than a digit or `-` as a separator.
- Nothing reports parse errors. A malformed certificate is read as some
  proof, which the checker then checks. The soundness theorems are about the
  polynomials read (`certAxioms` and `certTarget`), so this cannot make the
  checker accept a wrong proof of those polynomials.

## paccheck

```bash
lake build paccheck
.lake/build/bin/paccheck tests/data/sp-ar-cl-4.input tests/data/sp-ar-cl-4.proof tests/data/sp-ar-cl-4.target
```
```
c read 132 polynomials, 124 rules, 139 variables (0.00 s)
c checked (0.00 s)
s TARGET CHECKED
```

The exit code is 0 if every rule checks and the target is inferred (or no
target is given). It is 1 if a rule is incorrect, a file does not parse or
cannot be read, and 2 if every rule checks but the target is not inferred.

For variables that are not Boolean, add [`-e`](#exponents--e) (or
`--use-exponents`):

```bash
.lake/build/bin/paccheck -e tests/data/exponents.input tests/data/exponents.proof tests/data/exponents.target
```
```
c variables are not Boolean (-e)
c read 2 polynomials, 5 rules, 2 variables (0.00 s)
c checked (0.00 s)
s TARGET CHECKED
```
paccheck does not import Mathlib. It is a 5 MB binary and builds in seconds,
though Lake still fetches Mathlib as a dependency of the package.

On AMulet2's proof for a 32-bit multiplier (`sp-ar-rc-32`: 10,879 rules,
1.7 MB), paccheck takes 0.2 s and pacheck 0.1 s.

## Using the library

Add PacCheck to your `lakefile.toml`:

```toml
[[require]]
name = "pac_check_lean"
git = "https://github.com/d-kfmnn/pac-check-lean"
```

or to your `lakefile.lean`:

```lean
require pac_check_lean from git "https://github.com/d-kfmnn/pac-check-lean"
```

Releases will be tagged with the Lean version they build with (for example
`v4.31.0`). Pin the tag that matches your Lean and Mathlib (`rev = "v4.31.0"`,
or `@ "v4.31.0"`). Then run `lake exe cache get` for Mathlib's prebuilt files,
and `import PacCheck`.

A proof is checked by evaluation, and soundness turns the result into a
theorem. This is from [`tests/PacCheckTests/Pacheck.lean`](tests/PacCheckTests/Pacheck.lean):
the AND gate `z = x ∧ y`, as the axiom `-z + x*y`, implies `z * x = z`.

```lean
import PacCheck
open PacCheck

def andInput  := "1 -z+x*y;\n"
def andProof  := "2 % 1 *(1-x), -z+x*z;\n"
def andTarget := "x*z - z;\n"

example : checkPacheck andInput andProof andTarget = true := by native_decide

-- the variables are numbered in the order they first occur: z, x, y
theorem and_mul_left (x y z : Bool) (hz : z = (x && y)) : (β z : ℤ) * β x = β z := by
  let f : Nat → Bool := fun v => if v = 0 then z else if v = 1 then x else y
  have hax : ∀ i p, (i, p) ∈ (pacheckCert andInput andProof andTarget).axioms →
      evalPoly (fun v => (β (f v) : ℤ)) p = 0 := by
    have : (pacheckCert andInput andProof andTarget).axioms =
        [(1, [(-1, [0]), (1, [1, 2])])] := by native_decide
    rw [this]
    intro i p hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp [f, hz]
  have h := checkPacheck_sound (idem_beta f) andInput andProof andTarget hax (by native_decide)
  have ht : (pacheckCert andInput andProof andTarget).target = [(1, [1, 0]), (-1, [0])] := by
    native_decide
  rw [ht] at h
  simp [f] at h
  linear_combination h
```

For variables that are not Boolean, pass `(exponents := true)` to
`checkPacheck`, `pacheckCert` and `pacheckNames`, and use
`checkPacheck_sound_ring`, which holds for every valuation. In
[`tests/PacCheckTests/Pacheck.lean`](tests/PacCheckTests/Pacheck.lean), the
proof `x^7 * x^6 = x^13` gives `x ^ 7 = 0 → x ^ 13 = 0` in any commutative ring.

In the numeric format, `checkCert` and `checkCert_sound` play the same roles.
`checkCertK` uses only definitions that Lean's kernel unfolds, so a proof can
be checked with `decide`, without trusting the compiler. That is practical
only for small proofs: see [`tests/PacCheckTests/Numeric.lean`](tests/PacCheckTests/Numeric.lean).

For a circuit, the axioms vanish because they are its gate constraints,
evaluated on the circuit's signals. Proving that, by comparing the axioms with
the circuit, is up to the user of the library.

## Layout

| file | contents |
|---|---|
| [`PacCheck/Poly.lean`](PacCheck/Poly.lean) | polynomials and their arithmetic: multiplication, merging, normalisation |
| [`PacCheck/Checker.lean`](PacCheck/Checker.lean) | the checker: replaying the steps, `checkParsed` and `verdict` |
| [`PacCheck/Eval.lean`](PacCheck/Eval.lean) | values of polynomials: `evalPoly`, `Idem`, `Admissible`, `β` |
| [`PacCheck/Sound.lean`](PacCheck/Sound.lean) | soundness: `checkParsed_sound`, `verdict_sound`, `verdict_sound_ring` |
| [`PacCheck/Numeric.lean`](PacCheck/Numeric.lean) | the numeric format: `checkCert`, `checkCertK` and their soundness |
| [`PacCheck/Pacheck.lean`](PacCheck/Pacheck.lean) | pacheck's format: `parsePacheck`, `checkPacheck` |
| [`PacCheck/PacheckSound.lean`](PacCheck/PacheckSound.lean) | `checkPacheck_sound`, `checkPacheck_sound_ring` |
| [`Main.lean`](Main.lean) | `paccheck` |
| [`tests/`](tests/) | `lake test`, and proofs for `scripts/test-cli.sh` |

## Building and testing

```bash
lake exe cache get     # Mathlib's prebuilt files
lake build             # the library and paccheck
lake test              # tests/PacCheckTests
scripts/test-cli.sh    # paccheck on tests/data, and on broken copies of it
```

PacCheck needs Lean and Mathlib v4.31.0.

## Origin

PacCheck is the PAC checker of the Lean development that checks AMulet2's and
TalisMan2's certificates for multipliers. Its definitions are taken from there,
with one change: the arithmetic and the checker take a flag that says whether
the variables are Boolean, for pacheck 1's `-e`.

## License

MIT, see [LICENSE](LICENSE). The proofs in `tests/data/pacheck2-example.*` and
`tests/data/pacheck1-example.*` are examples of pacheck 2.0 and of
[pacheck](https://github.com/d-kfmnn/pacheck) 1 (`examples/ex3.*`), also MIT.
