/-
Soundness of the checker for pacheck's format (`Pacheck.lean`).
-/
import PacCheck.Pacheck
import PacCheck.Sound

namespace PacCheck

variable {S : Type} [CommRing S] {σ : Nat → S}

/-- **Soundness** for pacheck's format, for a valuation admissible for the
    variables: idempotent if they are Boolean, any if `exponents` is set. -/
theorem checkPacheck_sound_admissible (input proof target : String) (exponents : Bool)
    (h : Admissible (!exponents) σ)
    (hax : ∀ i p, (i, p) ∈ (pacheckCert input proof target exponents).axioms →
      evalPoly σ p = 0)
    (hchk : checkPacheck input proof target exponents = true) :
    evalPoly σ (pacheckCert input proof target exponents).target = 0 := by
  unfold checkPacheck at hchk
  unfold pacheckCert at hax ⊢
  split at hchk
  · rename_i pf hp
    simp only [hp] at hax ⊢
    exact verdict_sound_admissible { pf.cert with boolean := !exponents } h hax
      (beq_iff_eq.mp hchk)
  · simp at hchk

/-- **Soundness** for pacheck's format.  If the checker accepts, and every axiom
    vanishes at an idempotent valuation, then the target vanishes there too.
    This holds whether or not the variables are Boolean. -/
theorem checkPacheck_sound (h : Idem σ) (input proof target : String) {exponents : Bool}
    (hax : ∀ i p, (i, p) ∈ (pacheckCert input proof target exponents).axioms →
      evalPoly σ p = 0)
    (hchk : checkPacheck input proof target exponents = true) :
    evalPoly σ (pacheckCert input proof target exponents).target = 0 :=
  checkPacheck_sound_admissible input proof target exponents (admissible_of_idem h) hax hchk

/-- **Soundness** for pacheck's format with exponents (pacheck 1's `-e`), where
    the variables are ordinary indeterminates: if the checker accepts, and every
    axiom vanishes at a valuation, then the target vanishes there too, for every
    valuation in every commutative ring. -/
theorem checkPacheck_sound_ring (input proof target : String)
    (hax : ∀ i p, (i, p) ∈ (pacheckCert input proof target true).axioms → evalPoly σ p = 0)
    (hchk : checkPacheck input proof target true = true) :
    evalPoly σ (pacheckCert input proof target true).target = 0 :=
  checkPacheck_sound_admissible input proof target true (admissible_false σ) hax hchk

end PacCheck
