import OMAReductions.R_Oppermann_oppermann_conjecture_R3_H1_R2

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R3_H1_R2.H2 := by
  intro m hm
  exact ⟨m - 3, by omega, by omega⟩
