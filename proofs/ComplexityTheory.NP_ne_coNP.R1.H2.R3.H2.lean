import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3
import Mathlib

-- Step ComplexityTheory.NP_ne_coNP.R1.H2.R3.H2
-- Credit: @Zauberio

/-! Monotonicity of `Polynomial ℕ` evaluation. -/

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3.H2 := by
  intro s n
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) i)
