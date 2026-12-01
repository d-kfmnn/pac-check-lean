/-
Soundness of the checker for pacheck's format (`Pacheck.lean`).
-/
import PacCheck.Pacheck
import PacCheck.Sound

namespace PacCheck

variable {S : Type} [CommRing S] {σ : Nat → S}

/-- **Soundness** for pacheck's format.  If the checker accepts, and every axiom
    vanishes at an idempotent valuation, then the target vanishes there too. -/
theorem checkPacheck_sound (h : Idem σ) (input proof target : String)
    (hax : ∀ i p, (i, p) ∈ (pacheckCert input proof target).axioms → evalPoly σ p = 0)
    (hchk : checkPacheck input proof target = true) :
    evalPoly σ (pacheckCert input proof target).target = 0 := by
  unfold checkPacheck at hchk
  unfold pacheckCert at hax ⊢
  split at hchk
  · rename_i pf hp
    simp only [hp] at hax ⊢
    exact verdict_sound h pf.cert hax (beq_iff_eq.mp hchk)
  · simp at hchk

end PacCheck
