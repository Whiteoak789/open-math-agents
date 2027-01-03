import OMAReductions.R_Lemoine_lemoine_conjecture_R3_H1_R2

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R3_H1_R2.H2 := by
  intro p hp hp3
  exact ⟨by omega, hp⟩
