import OMAReductions.R_GaussCircleProblem_error_isBigO_R3

theorem OMA.solution : OMA.R_GaussCircleProblem_error_isBigO_R3.H2 := by
  intro r x hr
  exact Real.rpow_nonneg (by linarith) x
