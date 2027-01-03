import OMAReductions.R_Oppermann_oppermann_conjecture_R3_H1_R3

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R3_H1_R3.H2 := by
  intro m q hm hle
  have h1 : 1 ≤ m ^ 2 := by nlinarith
  omega
