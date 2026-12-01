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

def verdictOf (input proof target : String) : Option Verdict :=
  (parsePacheck input proof (some target)).toOption.map (verdict ·.cert)

def errorOf (input proof target : String) : Option String :=
  match parsePacheck input proof (some target) with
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
  == some "input: line 1 at '^': expected '+', '-', ',', ';' or ')'"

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

end PacCheckTests.Pacheck
