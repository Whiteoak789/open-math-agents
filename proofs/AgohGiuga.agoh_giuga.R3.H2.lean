import OMAReductions.R_AgohGiuga_agoh_giuga_R3
import Mathlib

-- Step AgohGiuga.agoh_giuga.R3.H2
-- Credit: @Zauberio

/-! Commutative divisibility equivalence `(d ∣ a) ↔ ∃ k, a = k * d`. -/

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R3.H2 := by
  intro a d
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by linarith⟩, fun ⟨k, hk⟩ => ⟨k, by linarith⟩⟩
