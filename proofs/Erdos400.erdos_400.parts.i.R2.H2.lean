import OMAReductions.R_Erdos400_erdos_400_parts_i_R2

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_i_R2.H2 := by
  intro c x hx
  have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  have hnn : 0 ≤ (x : ℝ) * Real.log (x : ℝ) := mul_nonneg (Nat.cast_nonneg x) (Real.log_nonneg h1)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hnn]
