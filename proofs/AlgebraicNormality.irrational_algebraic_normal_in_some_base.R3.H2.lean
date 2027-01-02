import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3
import Mathlib

-- Step AlgebraicNormality.irrational_algebraic_normal_in_some_base.R3.H2
-- Credit: @Zauberio

/-! Prime bases satisfy `2 ≤ p`. -/

theorem OMA.solution : OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R3.H2 := by
  rintro x ⟨p, hp, hx⟩
  exact ⟨p, hp.two_le, hx⟩
