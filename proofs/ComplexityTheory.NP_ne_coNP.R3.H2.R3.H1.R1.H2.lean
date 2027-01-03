import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3_H1_R1.H2 := by
  intro R0 hall ⟨p, V, hV, hdec⟩
  obtain ⟨x, hx⟩ := hall p V hV
  exact hx (hdec x)
