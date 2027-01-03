import OMAReductions.R_Lemoine_lemoine_conjecture_R3_H1_R3

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R3_H1_R3.H2 := by
  refine ⟨⟨3, 3, ⟨by omega, by norm_num⟩, ⟨by omega, by norm_num⟩, by norm_num⟩, ?_⟩
  intro n hn ⟨k, hk⟩
  omega
