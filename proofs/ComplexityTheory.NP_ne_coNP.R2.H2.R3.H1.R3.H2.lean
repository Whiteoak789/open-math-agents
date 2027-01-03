import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R3.H2 := by
  intro f hmono N
  exact hmono.id_le N
