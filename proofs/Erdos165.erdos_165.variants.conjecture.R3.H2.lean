import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R3

theorem OMA.solution : OMA.R_Erdos165_erdos_165_variants_conjecture_R3.H2 := by
  intro k hk
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg h1
  positivity
