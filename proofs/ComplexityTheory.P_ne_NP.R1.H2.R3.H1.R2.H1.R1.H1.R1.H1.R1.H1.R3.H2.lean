import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1.R3.H2
-- Credit: @Zauberio

/-! Degree-4 dominance `(2*m+1)^4 ≥ 4 * (2*m+1)^2` for all `m > 0`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R3.H2 := by
  refine ⟨4, fun m hm => ?_⟩
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hbase : (3 : ℚ) ≤ 2 * (m : ℚ) + 1 := by linarith
  have hsq : (9 : ℚ) ≤ (2 * (m : ℚ) + 1) ^ 2 := by nlinarith
  have hle : 4 * (2 * (m : ℚ) + 1) ^ 2 ≤ (2 * (m : ℚ) + 1) ^ 4 := by
    have h4 : (2 * (m : ℚ) + 1) ^ 4 = (2 * (m : ℚ) + 1) ^ 2 * (2 * (m : ℚ) + 1) ^ 2 := by ring
    rw [h4]; nlinarith
  exact one_div_le_one_div_of_le (by positivity) hle
