import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R2.H2 := by
  intro M href ⟨p, R, hR, hdec⟩
  obtain ⟨x, hx⟩ := href p R hR
  exact hx (hdec x)
