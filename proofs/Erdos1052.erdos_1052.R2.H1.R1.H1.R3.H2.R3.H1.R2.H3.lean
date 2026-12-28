import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R3_H1_R2.H3 := by
  rintro (_ | a) h
  · omega
  rw [pow_succ]
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), Nat.odd_iff.2 (by omega)⟩
