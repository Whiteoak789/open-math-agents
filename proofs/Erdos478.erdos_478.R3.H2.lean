import OMAReductions.R_Erdos478_erdos_478_R3

theorem OMA.solution : OMA.R_Erdos478_erdos_478_R3.H2 := by
  intro ε hε
  exact exists_nat_one_div_lt hε
