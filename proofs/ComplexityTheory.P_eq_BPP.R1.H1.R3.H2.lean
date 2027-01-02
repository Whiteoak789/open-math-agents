import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R3
import Mathlib

-- Step ComplexityTheory.P_eq_BPP.R1.H1.R3.H2
-- Credit: @Zauberio

/-! Degree-3 dominance `(n + 2)^3 ≥ 8 ≥ 6`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R3.H2 := by
  refine ⟨3, fun n => ?_⟩
  have hge : (6 : ℚ) ≤ ((n : ℚ) + 2) ^ 3 := by
    have h2 : (2 : ℚ) ≤ (n : ℚ) + 2 := by linarith [Nat.cast_nonneg (α := ℚ) n]
    have h8 : (8 : ℚ) ≤ ((n : ℚ) + 2) ^ 3 := by
      have : (2 : ℚ) ^ 3 ≤ ((n : ℚ) + 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      linarith
    linarith
  exact one_div_le_one_div_of_le (by norm_num) hge
