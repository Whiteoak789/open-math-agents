import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R3
import Mathlib

-- Step ComplexityTheory.P_eq_BPP.R3.H2.R3.H2
-- Credit: @Zauberio

/-! Degree-3 integer dominance `(n + 2)^3 ≥ 8 ≥ 6`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3.H2 := by
  refine ⟨3, fun n a b ha hlt => ?_⟩
  have h2 : (2 : ℤ) ≤ (n : ℤ) + 2 := by omega
  have h8 : (8 : ℤ) ≤ ((n : ℤ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) h2 3
    linarith
  have hle : (6 : ℤ) * a ≤ ((n : ℤ) + 2) ^ 3 * a := by nlinarith
  linarith
