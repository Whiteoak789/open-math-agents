import OMAReductions.R_Erdos478_erdos_478_R2

theorem OMA.solution : OMA.R_Erdos478_erdos_478_R2.H2 := by
  intro ε hε
  exact ⟨ε / 2, by linarith, by linarith⟩
