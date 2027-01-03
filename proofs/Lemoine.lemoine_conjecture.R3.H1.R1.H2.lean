import OMAReductions.R_Lemoine_lemoine_conjecture_R3_H1_R1

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R3_H1_R1.H2 := by
  intro n hn ⟨m, hm⟩
  refine ⟨m - 4, ?_⟩
  omega
