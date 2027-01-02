import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R4_H2_R1

open Finset

-- Reduction Erdos931.erdos_931.variants.exists_prime.R4.H2.R1.H2.R1 of the step
-- Erdos931.erdos_931.variants.exists_prime.R4.H2.R1.H2 (final-prime step for b ≥ 4).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps:
--   * t - (r + 1) = 0: the prime 2 lies in [0, m];
--   * m ≥ 2 (t - (r + 1)): Bertrand's postulate gives a prime in (t - (r + 1), m];
--   * some prime lies in [t - (r + 1), t] (so below t ≤ m);
--   * the prime q ∣ t from S already satisfies q ≥ t - (r + 1) (and q ≤ t ≤ m).
-- What is left: m < 2 (t - (r + 1)), no prime in [t - (r + 1), t], every q as above is
-- below t - (r + 1); H1 is the case t = 2 q and H2 the case t ≥ 3 q.

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H2_R1_H2_R1

/-- The remaining case with t = 2 q. -/
def H1 : Prop := ∀ b m t q : ℕ, 4 ≤ b → t ≤ m →
  let S := (∏ j ∈ Icc 1 b, (m + j)).primeFactors
  let r := S.sup (fun p => t % p)
  b ≤ r → r < t → q ∈ S → r < q → t = 2 * q →
  (∀ x ∈ Icc (t - r) t, x.primeFactors ⊆ S) →
  m < 2 * (t - (r + 1)) → (∀ p ∈ Icc (t - (r + 1)) t, ¬ p.Prime) → q < t - (r + 1) →
  ∃ p : ℕ, p.Prime ∧ t - (r + 1) ≤ p ∧ p ≤ m

/-- The remaining case with q ∣ t and t ≥ 3 q. -/
def H2 : Prop := ∀ b m t q : ℕ, 4 ≤ b → t ≤ m →
  let S := (∏ j ∈ Icc 1 b, (m + j)).primeFactors
  let r := S.sup (fun p => t % p)
  b ≤ r → r < t → q ∈ S → r < q → q ∣ t → 3 * q ≤ t →
  (∀ x ∈ Icc (t - r) t, x.primeFactors ⊆ S) →
  m < 2 * (t - (r + 1)) → (∀ p ∈ Icc (t - (r + 1)) t, ¬ p.Prime) → q < t - (r + 1) →
  ∃ p : ℕ, p.Prime ∧ t - (r + 1) ≤ p ∧ p ≤ m

theorem main : H1 → H2 →
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H2_R1.H2 := by
  intro h1 h2 b m t _hb3 hb4 htm
  show (let S := (∏ j ∈ Icc 1 b, (m + j)).primeFactors
    let r := S.sup (fun p => t % p)
    b ≤ r → r < t → (∃ q ∈ S, r < q ∧ q ∣ t) →
    (∀ x ∈ Icc (t - r) t, x.primeFactors ⊆ S) →
    ∃ p : ℕ, p.Prime ∧ t - (r + 1) ≤ p ∧ p ≤ m)
  intro S r hbr hrt hq hsm
  obtain ⟨q, hqS, hrq, hqt⟩ := hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have ht0 : 0 < t := by omega
  by_cases hz : t - (r + 1) = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  by_cases hB : 2 * (t - (r + 1)) ≤ m
  · obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (t - (r + 1)) hz
    exact ⟨p, hp, hlt.le, le_trans hle hB⟩
  by_cases hP : ∃ p ∈ Icc (t - (r + 1)) t, p.Prime
  · obtain ⟨p, hpI, hp⟩ := hP
    rw [mem_Icc] at hpI
    exact ⟨p, hp, hpI.1, le_trans hpI.2 htm⟩
  push Not at hP
  have hqle : q ≤ t := Nat.le_of_dvd ht0 hqt
  by_cases hQ : t - (r + 1) ≤ q
  · exact ⟨q, hqp, hQ, le_trans hqle htm⟩
  push Not at hB hQ
  obtain ⟨c, hc⟩ := hqt
  have hq0 : 0 < q := hqp.pos
  have hc2 : 2 ≤ c := by
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c <;> omega
    · exact h
  rcases Nat.lt_or_ge c 3 with h3 | h3
  · have hc' : c = 2 := by omega
    subst hc'
    exact h1 b m t q hb4 htm hbr hrt hqS hrq (by rw [hc]; ring) hsm hB hP hQ
  · exact h2 b m t q hb4 htm hbr hrt hqS hrq ⟨c, hc⟩
      (by rw [hc, Nat.mul_comm 3 q]; exact Nat.mul_le_mul_left q h3) hsm hB hP hQ

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R4_H2_R1_H2_R1
