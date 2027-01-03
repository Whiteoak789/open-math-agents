import OMAReductions.R_Erdos44_erdos_44_R3

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R3.H2 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact ⟨k, le_of_lt hk⟩
