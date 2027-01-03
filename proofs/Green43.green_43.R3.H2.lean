import OMAReductions.R_Green43_green_43_R3
import Mathlib

-- Step Green43.green_43.R3.H2
-- Credit: @Zauberio

/-! Archimedean unit-fraction choice and `Real.rpow` monotonicity for `1 ≤ N`. -/

theorem OMA.solution : OMA.R_Green43_green_43_R3.H2 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
