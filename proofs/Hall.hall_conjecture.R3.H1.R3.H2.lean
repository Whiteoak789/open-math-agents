import OMAReductions.R_Hall_hall_conjecture_R3_H1_R3

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R3_H1_R3.H2 := by
  intro k
  exact Nat.pow_pos (by omega)
