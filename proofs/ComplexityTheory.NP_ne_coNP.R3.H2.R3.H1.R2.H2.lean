import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R2.H2 := by
  intro R0 hall ⟨p, V, hV, hdec⟩
  obtain ⟨x, _, hx⟩ := hall p V hV 0
  exact hx (hdec x)
