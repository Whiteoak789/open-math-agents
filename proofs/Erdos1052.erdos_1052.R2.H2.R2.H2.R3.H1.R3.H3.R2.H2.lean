import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3_H3_R2.H2 := by
  rintro p e - - h ⟨k, rfl⟩
  have : p ^ (2 * k + 1) % 4 = 3 := by simp [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 (by omega)
