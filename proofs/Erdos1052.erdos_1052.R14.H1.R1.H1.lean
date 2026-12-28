import OMAReductions.R_Erdos1052_erdos_1052_R14_H1_R1

-- Credit: @Ciphore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R14_H1_R1.H1 := by
  intro n
  have := @OMA.R_Erdos1052_erdos_1052_R14.sum_udiv_eq_prod n
  have := @OMA.R_Erdos1052_erdos_1052_R14.sum_udiv_eq_sum_proper_add n
  show _ ∧ _ ↔ _
  omega
