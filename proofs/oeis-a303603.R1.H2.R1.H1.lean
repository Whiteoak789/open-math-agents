import OMAReductions.R_oeis_a303603_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a303603_R1_H2_R1.H1 := by
  intro n _hn _h4 rfl
  refine ⟨3, 599, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
