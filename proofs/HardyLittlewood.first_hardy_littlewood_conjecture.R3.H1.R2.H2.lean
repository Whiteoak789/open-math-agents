import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R2

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R2.H2 := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact ⟨j, le_of_lt hj⟩
