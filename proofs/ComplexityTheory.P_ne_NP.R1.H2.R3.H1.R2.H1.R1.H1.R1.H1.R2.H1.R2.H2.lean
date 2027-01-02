import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R2_H1_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R2.H1.R2.H2
-- Credit: @Zauberio

/-! Monotonicity `1 / (16 * (2*m+1)) ≤ 1 / (8 * (2*m+1))`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R2_H1_R2.H2 := by
  intro m
  have hpos : (0 : ℚ) < 2 * (m : ℚ) + 1 := by positivity
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
