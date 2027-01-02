import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3_H1_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R3.H1.R1.H2
-- Credit: @Zauberio

/-! Advantage monotonicity `1 / (4 * (n + 1)^2) ≤ 1 / (4 * (n + 1))`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R3_H1_R1.H2 := by
  intro n
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hle : 4 * ((n : ℚ) + 1) ≤ 4 * ((n : ℚ) + 1) ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) hle
