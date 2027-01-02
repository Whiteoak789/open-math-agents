import OMAReductions.R_oeis_a343883_c2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a343883_c2_R1_H2_R1.H1 := by
  intro k hodd h1 hle
  interval_cases k
  · decide
  · omega
  · decide
