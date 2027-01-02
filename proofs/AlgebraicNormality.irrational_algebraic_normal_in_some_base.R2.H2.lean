import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2
import Mathlib

-- Step AlgebraicNormality.irrational_algebraic_normal_in_some_base.R2.H2
-- Credit: @Zauberio

/-! Base `10 ≥ 2` witnesses existence of a base `b ≥ 2`. -/

theorem OMA.solution : OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R2.H2 := fun _ hx => ⟨10, by omega, hx⟩
