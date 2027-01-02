import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R2_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R2.H1.R3.H2
-- Credit: @Zauberio

/-! Degree-3 dominance `(2*m+1)^3 ≥ 8 * (2*m+1)` for all `m > 0`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R2_H1_R3.H2 := by
  refine ⟨3, fun m hm => ?_⟩
  have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hbase : (3 : ℚ) ≤ 2 * (m : ℚ) + 1 := by linarith
  have hle : 8 * (2 * (m : ℚ) + 1) ≤ (2 * (m : ℚ) + 1) ^ 3 := by
    have h3 : (2 * (m : ℚ) + 1) ^ 3 = (2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 1) ^ 2 := by ring
    rw [h3]; nlinarith
  exact one_div_le_one_div_of_le (by positivity) hle
