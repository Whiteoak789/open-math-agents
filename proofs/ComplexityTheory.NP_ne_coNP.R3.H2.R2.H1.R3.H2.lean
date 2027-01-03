import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R2_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R2_H1_R3.H2 := by
  intro P h
  obtain ⟨x, _, hx⟩ := h 0
  exact ⟨x, hx⟩
