import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3_H1_R1.H2 := by
  intro M hco
  refine ⟨hco, ?_⟩
  funext x
  exact Bool.not_not (M x)
