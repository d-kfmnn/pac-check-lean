/-
The soundness theorems depend on Lean's three standard axioms only: no `sorry`,
and no `native_decide` (which would show as `Lean.ofReduceBool`).
-/
import PacCheck

/-- info: 'PacCheck.checkParsed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PacCheck.checkParsed_sound

/-- info: 'PacCheck.verdict_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PacCheck.verdict_sound

/-- info: 'PacCheck.checkCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PacCheck.checkCert_sound

/-- info: 'PacCheck.checkCertK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PacCheck.checkCertK_sound

/-- info: 'PacCheck.checkPacheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PacCheck.checkPacheck_sound

/-- info: 'PacCheck.verdict_sound_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PacCheck.verdict_sound_ring

/-- info: 'PacCheck.checkPacheck_sound_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms PacCheck.checkPacheck_sound_ring
