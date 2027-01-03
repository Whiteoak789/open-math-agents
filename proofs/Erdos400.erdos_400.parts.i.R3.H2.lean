import OMAReductions.R_Erdos400_erdos_400_parts_i_R3

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_i_R3.H2 := by
  intro x hx
  have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
  exact mul_nonneg (Nat.cast_nonneg x) (Real.log_nonneg h1)
