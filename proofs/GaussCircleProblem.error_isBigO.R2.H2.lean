import OMAReductions.R_GaussCircleProblem_error_isBigO_R2

theorem OMA.solution : OMA.R_GaussCircleProblem_error_isBigO_R2.H2 := by
  intro r x hr
  exact Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) x)
