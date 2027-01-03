import OMAReductions.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R3_H2_R3_H1_R3.H2 := by
  intro n k a ha
  apply mul_le_mul_of_nonneg_right _ ha
  exact pow_le_pow_left₀ (by omega) (by omega) k
