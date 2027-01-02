import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H2_R2.H2 := by
  exact fun n h => ⟨h.2, OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h⟩
