import OMAReductions.R_oeis_a089654_R2

-- Reduction oeis-a089654.R2.H2.R1 of the step oeis-a089654.R2.H2
-- (rows n ≥ 19 with 3, 5, 11 | 2n + 1 and 2n + 1 ≡ 3, 5, 6 (mod 7)).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps:
--   * n ≤ 2111: the only n in the class are 247, 412, 1072, 1402, 1567, and each row has a
--     composite entry (493 = 17 * 29, 817 = 19 * 43, 1633 = 23 * 71, 2773 = 47 * 59,
--     3133 = 13 * 241);
--   * n ≥ 2112 (so 2n + 1 ≥ 4225 > 2^12 + 127): for each prime q in
--     3, 5, 7, 11, 13, 17, 23, 31, 73, 89, 127 (all have ord_q(2) ≤ 12) and each 1 ≤ k ≤ 12,
--     2n + 1 ≢ 2^k (mod q), since otherwise q divides the entry 2n + 1 - 2^k ≥ 129 > q.
--     This forces 13 | 2n + 1 and removes 8 of 17 classes mod 17, 11 of 23 mod 23, 5 of 31
--     mod 31, 9 of 73 mod 73, 11 of 89 mod 89 and 7 of 127 mod 127: about 98.7% of the step.
-- What is left: n ≥ 2112 in the surviving classes, split by 2n + 1 mod 7 into H1 to H3.

namespace OMA.R_oeis_a089654_R2_H2_R1

open OMA.S_oeis_a089654

/-- Surviving classes with `2n + 1 ≡ 3 (mod 7)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2112 ≤ n → RowAllPrime n →
    (∀ q ∈ ([3, 5, 7, 11, 13, 17, 23, 31, 73, 89, 127] : List ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ 12 →
      (2 * n + 1) % q ≠ 2 ^ k % q) →
    (2 * n + 1) % 7 = 3 → False

/-- Surviving classes with `2n + 1 ≡ 5 (mod 7)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2112 ≤ n → RowAllPrime n →
    (∀ q ∈ ([3, 5, 7, 11, 13, 17, 23, 31, 73, 89, 127] : List ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ 12 →
      (2 * n + 1) % q ≠ 2 ^ k % q) →
    (2 * n + 1) % 7 = 5 → False

/-- Surviving classes with `2n + 1 ≡ 6 (mod 7)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 2112 ≤ n → RowAllPrime n →
    (∀ q ∈ ([3, 5, 7, 11, 13, 17, 23, 31, 73, 89, 127] : List ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ 12 →
      (2 * n + 1) % q ≠ 2 ^ k % q) →
    (2 * n + 1) % 7 = 6 → False

theorem sieve (n : ℕ) (hn : 2112 ≤ n) (H : RowAllPrime n) :
    ∀ q ∈ ([3, 5, 7, 11, 13, 17, 23, 31, 73, 89, 127] : List ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ 12 →
      (2 * n + 1) % q ≠ 2 ^ k % q := by
  intro q hq k hk1 hk12 heq
  have hqp : q.Prime ∧ q ≤ 127 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num⟩
  have hpow : 2 ^ k ≤ 4096 := by
    calc 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hk12
      _ = 4096 := by norm_num
  have hp := H k hk1 (by omega)
  have hdvd : q ∣ 2 * n + 1 - 2 ^ k := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq)
  have := (Nat.prime_dvd_prime_iff_eq hqp.1 hp).mp hdvd
  omega

theorem small_cases (n m : ℕ) (hn : 19 ≤ n) (hn' : n < 2112) (hm : 2 * n + 1 = 165 * m)
    (e7 : (2 * n + 1) % 7 = 3 ∨ (2 * n + 1) % 7 = 5 ∨ (2 * n + 1) % 7 = 6) :
    n = 247 ∨ n = 412 ∨ n = 1072 ∨ n = 1402 ∨ n = 1567 := by
  have hm26 : m < 26 := by omega
  rw [hm] at e7
  interval_cases m <;> omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a089654_R2.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a089654_R2.H2
  intro n hn H e3 e5 e11 e7
  by_cases hbig : 2112 ≤ n
  · exfalso
    have hs := sieve n hbig H
    rcases e7 with h | h | h
    · exact h1 n hbig H hs h
    · exact h2 n hbig H hs h
    · exact h3 n hbig H hs h
  · exfalso
    have h15 : 15 ∣ 2 * n + 1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero e3)
        (Nat.dvd_of_mod_eq_zero e5)
    have h165 : 165 ∣ 2 * n + 1 :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 15) (by norm_num) h15 (Nat.dvd_of_mod_eq_zero e11)
    obtain ⟨m, hm⟩ := h165
    have hcases := small_cases n m hn (by omega) hm e7
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have := H 1 (by norm_num) (by norm_num); norm_num at this
    · have := H 3 (by norm_num) (by norm_num); norm_num at this
    · have := H 9 (by norm_num) (by norm_num); norm_num at this
    · have := H 5 (by norm_num) (by norm_num); norm_num at this
    · have := H 1 (by norm_num) (by norm_num); norm_num at this

end OMA.R_oeis_a089654_R2_H2_R1
