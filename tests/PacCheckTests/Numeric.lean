/-
The numeric format on a proof small enough to read.  The AND gate `z = x ∧ y`
is the axiom `-z + x*y`; multiplied with `1 - x` it gives `-z + x*z`, so
`z * x = z`.  Variables are numbers: x is 1, y is 2 and z is 3.
-/
import PacCheck

namespace PacCheckTests.Numeric

open PacCheck

/-- axiom 1: `-z + x*y`; step 2: `(1 - x) * [1] = -z + x*z`; target `-z + x*z`. -/
def andCert : String :=
  "1 1 2 -1 1 3 1 2 1 2 0 \
   1 2 1 1 2 1 0 -1 1 1 2 -1 1 3 1 2 1 3 0 \
   2 -1 1 3 1 2 1 3"

/-- The kernel runs the checker... -/
example : checkCertK andCert = true := by decide

/-- ...and so does compiled code. -/
example : checkCert andCert = true := by native_decide

/-- The step claims `-z + x*y*z`, which is not what the combination gives. -/
def wrongStep : String :=
  "1 1 2 -1 1 3 1 2 1 2 0 \
   1 2 1 1 2 1 0 -1 1 1 2 -1 1 3 1 3 1 2 3 0 \
   2 -1 1 3 1 3 1 2 3"

example : checkCertK wrongStep = false := by decide

/-- No step: the target is the axiom itself, which is not derived. -/
def noStep : String := "1 1 2 -1 1 3 1 2 1 2 0 0 2 -1 1 3 1 2 1 2"

example : checkCertK noStep = false := by decide

/-- The step cites index 5, which was never established. -/
def badCite : String :=
  "1 1 2 -1 1 3 1 2 1 2 0 \
   1 2 1 5 2 1 0 -1 1 1 2 -1 1 3 1 2 1 3 0 \
   2 -1 1 3 1 2 1 3"

example : checkCertK badCite = false := by decide

/-- `andCert` with newlines between its parts: the compiled checker splits at
    spaces only, so it rejects this; the kernel's checker does not. -/
def andCertLines : String :=
  "1 1 2 -1 1 3 1 2 1 2 0\n1 2 1 1 2 1 0 -1 1 1 2 -1 1 3 1 2 1 3 0\n2 -1 1 3 1 2 1 3"

#guard !checkCert andCertLines
example : checkCertK andCertLines = true := by decide

/-- What soundness gives: the axiom holds for every input, hence the target. -/
theorem and_mul_left (x y z : Bool) (hz : z = (x && y)) : (β z : ℤ) * β x = β z := by
  let f : Nat → Bool := fun v => if v = 1 then x else if v = 2 then y else z
  have hax : ∀ i p, (i, p) ∈ (parseCertK andCert).axioms →
      evalPoly (fun v => (β (f v) : ℤ)) p = 0 := by
    have : (parseCertK andCert).axioms = [(1, [(-1, [3]), (1, [1, 2])])] := by decide
    rw [this]
    intro i p hp
    simp only [List.mem_singleton, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp [f, hz]
  have h := checkCertK_sound (idem_beta f) andCert hax (by decide)
  have ht : (parseCertK andCert).target = [(-1, [3]), (1, [1, 3])] := by decide
  rw [ht] at h
  simp [f] at h
  linear_combination h

end PacCheckTests.Numeric
