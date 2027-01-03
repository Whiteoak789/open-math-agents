import OMAReductions.R_Hall_hall_conjecture_R2_H1_R2

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R2_H1_R2.H2 := by
  intro y
  refine ⟨y.natAbs, ?_⟩
  rw [Int.natAbs_sq]
