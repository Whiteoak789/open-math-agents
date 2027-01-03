import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R3

theorem OMA.solution : OMA.R_SierpinskiNumber_selfridge_conjecture_R3.H2 := by
  intro h
  refine ⟨SierpinskiNumber.selfridge_78557, ?_⟩
  intro k hk
  exact le_of_not_gt fun hlt => h k hlt hk
