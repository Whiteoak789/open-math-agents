import OMAReductions.R_Erdos233_erdos_233_R3

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R3.H2 := by
  intro N hN
  refine ⟨by positivity, ?_⟩
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h1
  positivity
