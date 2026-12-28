import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H1_R1

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro n
  have := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_prod n
  have := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1.sum_udiv_eq_sum_proper_add n
  show _ ∧ _ ↔ _
  omega
