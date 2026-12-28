import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R7_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R7_H3_R1.H1 := by
  intro a ha
  by_contra! h
  have : 16 ∣ 2 ^ a := by simpa using Nat.pow_dvd_pow 2 ha
  have : ¬ 5 ∣ 2 ^ a := fun h => by have := Nat.prime_five.dvd_of_dvd_pow h; omega
  obtain ⟨k, e⟩ : ∃ k, 2 ^ a + 1 = 3 ^ k := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by positivity) fun {d} hd hdvd => by
    have := hd.two_le
    have : d ≤ 3 := by by_contra! c; exact h d hd c hdvd
    interval_cases d <;> omega⟩
  rw [← Nat.div_add_mod k 4, pow_add, pow_mul] at e
  have := Nat.pow_mod (3 ^ 4) (k / 4) 80
  have := Nat.pow_mod (3 ^ 4) (k / 4) 16
  norm_num at *
  obtain h | h | h | h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  all_goals simp [h] at e; omega
