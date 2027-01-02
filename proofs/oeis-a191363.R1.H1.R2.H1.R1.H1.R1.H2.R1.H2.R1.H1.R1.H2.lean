import OMAReductions.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction

/-- In `(900, 1200]` the only odd square that is not a prime power is `33 ^ 2 = 1089`.
For that value, `σ(m) = 1729` and `(p + 1) * σ(m) + 2 = 2 * p * m` would force `449 * p = 1731`. -/
theorem OMA.solution :
    OMA.R_oeis_a191363_R1_H1_R2_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro m p hlo hhi _h1 hodd _hp _hp16 _hcop hsq _hmod hnp
  obtain ⟨k, hk⟩ := hsq
  have hk_le : k ≤ 34 := by
    by_contra h
    have h35 : 35 ≤ k := by omega
    have hmul : 35 * 35 ≤ k * k := Nat.mul_le_mul h35 h35
    rw [← hk] at hmul
    omega
  have hk_ge : 31 ≤ k := by
    by_contra h
    have h30 : k ≤ 30 := by omega
    have hmul : k * k ≤ 30 * 30 := Nat.mul_le_mul h30 h30
    rw [← hk] at hmul
    omega
  interval_cases k
  · exfalso
    exact hnp ⟨31, 2, by norm_num, by decide, by rw [hk]; norm_num⟩
  · rw [hk] at hodd
    norm_num at hodd
  · have hm : m = 1089 := by
      rw [hk]
    have hs : sigma 1 m = 1729 := by
      rw [hm]
      have hcop : Nat.Coprime (3 ^ 2) (11 ^ 2) := by decide
      have hfac : 1089 = 3 ^ 2 * 11 ^ 2 := by norm_num
      rw [hfac, isMultiplicative_sigma.map_mul_of_coprime hcop]
      rw [sigma_one_apply_prime_pow (by norm_num : (3 : ℕ).Prime)]
      rw [sigma_one_apply_prime_pow (by norm_num : (11 : ℕ).Prime)]
      decide
    by_contra heq
    rw [hm] at hs heq
    rw [hs] at heq
    have hdiv : 449 * p = 1731 := by omega
    have hp4 : p < 4 := by
      by_contra h
      have h4 : 4 ≤ p := by omega
      have hmul : 449 * 4 ≤ 449 * p := Nat.mul_le_mul_left 449 h4
      omega
    interval_cases p <;> omega
  · rw [hk] at hodd
    norm_num at hodd
