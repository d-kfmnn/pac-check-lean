/-
pacheck's format on the proof of `Numeric.lean`: the AND gate `z = x ∧ y` as
the axiom `-z + x*y`, multiplied with `1 - x`, gives `-z + x*z`.
-/
import PacCheck

namespace PacCheckTests.Pacheck

open PacCheck

def andInput : String := "1 -z+x*y;\n"
def andProof : String := "2 % 1 *(1-x), -z+x*z;\n"
/-- The conclusion of step 2, its terms in another order. -/
def andTarget : String := "x*z - z;\n"

example : checkPacheck andInput andProof andTarget = true := by native_decide

def verdictOf (input proof target : String) (exponents : Bool := false) : Option Verdict :=
  (parsePacheck input proof (some target) exponents).toOption.map (verdict ·.cert)

def errorOf (input proof target : String) (exponents : Bool := false) : Option String :=
  match parsePacheck input proof (some target) exponents with
  | .ok _ => none
  | .error e => some e

#guard verdictOf andInput andProof andTarget == some .checked
-- The target is only an axiom.
#guard verdictOf andInput andProof "-z+x*y;" == some .notInferred
-- A wrong cofactor.
#guard verdictOf andInput "2 % 1 *(1-y), -z+x*z;" andTarget == some .incorrect
-- A cofactor may be left out (it is 1), and the proof may go on after the target.
#guard verdictOf andInput "2 % 1 *(1-x), -z+x*z;\n3 % 1 + 2, -2*z+x*y+x*z;\n" andTarget
  == some .checked
-- Coefficients, constants, and `*` between a coefficient and its variables.
#guard verdictOf "1 2*x-2;\n" "2 % 1 *(y), 2*x*y-2*y;\n" "2x*y - 2y;\n" == some .checked
-- A proof may delete what it no longer needs...
#guard verdictOf andInput "2 % 1 *(1-x), -z+x*z;\n1 d;\n" andTarget == some .checked
-- ...but not cite it afterwards.
#guard errorOf andInput "1 d;\n2 % 1 *(1-x), -z+x*z;\n" andTarget
  == some "proof: line 2 at '*': polynomial 1 is not established, or was deleted"
-- An index may not be reused while it is in use.
#guard errorOf andInput "1 % 1 *(1-x), -z+x*z;\n" andTarget
  == some "proof: line 1 at '%': index 1 already exists"
-- Extension rules are not supported.
#guard errorOf andInput "2 = v, x*y;\n" andTarget
  == some "proof: line 1 at '=': extension rules are not supported"
-- Syntax errors.
#guard errorOf "1 -z+x*y\n" andProof andTarget
  == some "input: line 1 at end of file: expected '+', '-', ',', ';' or ')'"
#guard errorOf "1 -z+x^2;\n" andProof andTarget
  == some "input: line 1 at '^': exponents are allowed only with -e, which makes variables not Boolean"

/-! ### pacheck 1's rules -/

-- The sum of two polynomials, and a polynomial times a cofactor.
#guard verdictOf andInput "2 * 1, 1-x, -z+x*z;\n" andTarget == some .checked
#guard verdictOf andInput "2 * 1, 1-x, -z+x*z;\n3 + 1, 2, -2*z+x*y+x*z;\n" "-2*z+x*y+x*z;"
  == some .checked
#guard verdictOf andInput "2 * 1, 1-y, -z+x*z;\n" andTarget == some .incorrect
#guard verdictOf andInput "2 + 1, 1, -2*z+2*x*y;\n" "-2*z+2*x*y;" == some .checked
#guard errorOf andInput "2 + 1, 3, -z+x*z;\n" andTarget
  == some "proof: line 1 at ',': polynomial 3 is not established, or was deleted"
#guard errorOf andInput "2 * 1, 1-x; -z+x*z;\n" andTarget
  == some "proof: line 1 at ';': expected ','"

/-! ### Variables that are not Boolean (`-e`) -/

-- `x * x = x` holds for Boolean variables only.
#guard verdictOf "1 x;\n" "2 * 1, x, x;\n" "x;" == some .checked
#guard verdictOf "1 x;\n" "2 * 1, x, x;\n" "x;" (exponents := true) == some .incorrect
#guard verdictOf "1 x;\n" "2 * 1, x, x^2;\n" "x*x;" (exponents := true) == some .checked
-- `x^7` times `x^6` is `x^13`, however the exponents are written.
#guard verdictOf "1 x^7;\n" "2 * 1, x^6, x^13;\n" "x^13;" (exponents := true) == some .checked
#guard verdictOf "1 x^7;\n" "2 * 1, x^6, x^9*x^4;\n" "x^9*x^4;" (exponents := true)
  == some .checked
#guard verdictOf "1 x^7;\n" "2 * 1, x^6, x^12;\n" "x^12;" (exponents := true)
  == some .incorrect
-- `x^0` is 1, and exponents can be split between variables in any order.
#guard verdictOf "1 x^0*y^2-1;\n" "2 * 1, x, x*y^2-x;\n" "-x+y*x*y;" (exponents := true)
  == some .checked
#guard verdictOf "1 2*x^2*y-y^3;\n" "2 % 1 *(y^2-x), 2*x^2*y^3-y^5-2*x^3*y+x*y^3;\n"
  "-y^5+3*x*y^3-2*x^3*y;" (exponents := true) == some .notInferred
#guard verdictOf "1 2*x^2*y-y^3;\n" "2 % 1 *(y^2-x), 2*x^2*y^3-y^5-2*x^3*y+x*y^3;\n"
  "2*x^2*y^3-y^5-2*x^3*y+x*y^3;" (exponents := true) == some .checked
#guard errorOf "1 x^;\n" "" "x;" (exponents := true)
  == some "input: line 1 at ';': expected an exponent"
#guard errorOf "1 x^5000*y^5001;\n" "" "x;" (exponents := true)
  == some "input: line 1 at '5001': exponents give the monomial a degree above 10000"

/-- What soundness gives, with the variables numbered in the order they first
    occur: z is 0, x is 1 and y is 2. -/
theorem and_mul_left (x y z : Bool) (hz : z = (x && y)) : (β z : ℤ) * β x = β z := by
  have hn : pacheckNames andInput andProof andTarget = #["z", "x", "y"] := by native_decide
  let f : Nat → Bool := fun v => if v = 0 then z else if v = 1 then x else y
  have hax : ∀ i p, (i, p) ∈ (pacheckCert andInput andProof andTarget).axioms →
      evalPoly (fun v => (β (f v) : ℤ)) p = 0 := by
    have : (pacheckCert andInput andProof andTarget).axioms = [(1, [(-1, [0]), (1, [1, 2])])] :=
      by native_decide
    rw [this]
    intro i p hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp [f, hz]
  have h := checkPacheck_sound (idem_beta f) andInput andProof andTarget hax (by native_decide)
  have ht : (pacheckCert andInput andProof andTarget).target = [(1, [1, 0]), (-1, [0])] :=
    by native_decide
  rw [ht] at h
  simp [f] at h
  linear_combination h

def powInput  := "1 x^7;\n"
def powProof  := "2 * 1, x^6, x^13;\n"
def powTarget := "x^13;\n"

example : checkPacheck powInput powProof powTarget (exponents := true) = true := by native_decide

/-- What soundness gives for variables that are not Boolean: in any commutative
    ring, `x^7 = 0` implies `x^13 = 0`. -/
theorem pow_thirteen {R : Type} [CommRing R] (x : R) (hx : x ^ 7 = 0) : x ^ 13 = 0 := by
  have hax : ∀ i p, (i, p) ∈ (pacheckCert powInput powProof powTarget true).axioms →
      evalPoly (fun _ => x) p = 0 := by
    have : (pacheckCert powInput powProof powTarget true).axioms =
        [(1, [(1, [0, 0, 0, 0, 0, 0, 0])])] := by native_decide
    rw [this]
    intro i p hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simpa [evalPoly, evalMono, pow_succ] using hx
  have h := checkPacheck_sound_ring (σ := fun _ => x) powInput powProof powTarget hax
    (by native_decide)
  have ht : (pacheckCert powInput powProof powTarget true).target =
      [(1, List.replicate 13 0)] := by native_decide
  rw [ht] at h
  simpa [evalPoly, evalMono, pow_succ] using h

end PacCheckTests.Pacheck
