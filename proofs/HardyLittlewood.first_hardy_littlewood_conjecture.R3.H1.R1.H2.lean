import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R1

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R1.H2 := by
  intro P h
  exact Filter.eventually_atTop.mpr h
