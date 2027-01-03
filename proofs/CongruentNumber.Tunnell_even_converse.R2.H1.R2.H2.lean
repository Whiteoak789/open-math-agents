import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R2_H1_R2

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R2_H1_R2.H2 := by
  refine ⟨?_, ?_⟩
  · intro m ⟨k, hk⟩
    omega
  · rintro n ⟨a, b, c, _, _, _, hpyth, harea⟩
    exact ⟨a, b, c, hpyth, harea⟩
