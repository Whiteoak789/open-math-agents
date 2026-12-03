import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro p e hp h2 h
  have : p % 4 = 1 ∨ p % 4 = 3 := by have := hp.eq_two_or_odd; omega
  have : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · rw [← two_mul, pow_mul, Nat.pow_mod]; rcases this with h | h <;> simp [Nat.pow_mod, h]
    · simp [Nat.pow_mod, h]
  rw [show 1 + p ^ e = 2 * ((1 + p ^ e) / 2) by omega, Nat.factorization_mul (by omega) (by omega)]
  simp [Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ (1 + p ^ e) / 2 by omega)]
