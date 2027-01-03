import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R2_H1_R1

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R1.H2 := by
  intro m ⟨k, hk⟩
  exact ⟨k, hk, by omega⟩
