import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R3_H1_R2

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R2.H2 := by
  intro n a b c ha hab hbc harea
  refine ⟨by linarith, by linarith, ?_⟩
  linarith
