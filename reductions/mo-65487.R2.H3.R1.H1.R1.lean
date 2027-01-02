import OMAReductions.R_mo_65487_R2_H3_R1

-- Reduction mo-65487.R2.H3.R1.H1.R1 of the step mo-65487.R2.H3.R1.H1
-- (no odd s with 3 | s and 2 sigma(s^2) = 3 (s^2 + 1), under the parent's side conditions).
-- Credit: @PaulClark4AWC
--
-- What is proved here, with no gaps, by an abundancy bound:
--   if c * p divides s with gcd(c, p) = 1, then sigma(s^2) >= (s^2 / (c p)^2) * sigma(c^2) * (1 + p + p^2),
--   and the equation 2 sigma(s^2) = 3 s^2 + 3 then forces 2 sigma(c^2)(1 + p + p^2) m <= 3 c^2 p^2 m + 3
--   with m = (s / (c p))^2 >= 1.
--   * c = 3 (always available since 3 | s): sigma(9) = 13 gives m (26 + 26 p - p^2) <= 3, impossible
--     for every prime 5 <= p <= 23. So no prime from 5 to 23 divides s.
--   * c = 9 (when 9 | s): sigma(81) = 121 gives m (242 + 242 p - p^2) <= 3, impossible
--     for every prime 5 <= p <= 241. So when 9 | s, no prime from 5 to 241 divides s.
-- What is left: H1 (3 exactly divides s, all other prime factors >= 29) and
-- H2 (9 | s, all other prime factors >= 243).

namespace OMA.R_mo_65487_R2_H3_R1_H1_R1

open ArithmeticFunction Finset

private lemma sigma_ge_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    (n / d) * sigma 1 d ≤ sigma 1 n := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hn
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hn
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0), sigma_one_apply, sigma_one_apply,
    Finset.mul_sum]
  have hinj : Set.InjOn (fun e => k * e) (d.divisors : Set ℕ) := by
    intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) h
  rw [← Finset.sum_image (f := fun x => x) hinj]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_image, Nat.mem_divisors] at hx ⊢
  obtain ⟨e, ⟨he, _⟩, rfl⟩ := hx
  exact ⟨by rw [mul_comm d k]; exact Nat.mul_dvd_mul_left k he, hn⟩

private lemma sigma_sq_prime {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp]; simp [Finset.sum_range_succ]

/-- If c·p ∣ s with c, p coprime and the equation holds, then an abundancy inequality holds. -/
private lemma key {s c p : ℕ} (hp : p.Prime) (hcp : Nat.Coprime c p) (hs : s ≠ 0)
    (hdiv : c * p ∣ s) (heq : 2 * sigma 1 (s ^ 2) = 3 * (s ^ 2 + 1)) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * (sigma 1 (c ^ 2) * (1 + p + p ^ 2)) * m ≤ 3 * (c ^ 2 * p ^ 2) * m + 3 := by
  obtain ⟨t, ht⟩ := hdiv
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hs ht
  refine ⟨t ^ 2, Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ht0), ?_⟩
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs
  have hd : (c ^ 2 * p ^ 2) ∣ s ^ 2 := ⟨t ^ 2, by rw [ht]; ring⟩
  have hge := sigma_ge_of_dvd hs2 hd
  have hq : s ^ 2 / (c ^ 2 * p ^ 2) = t ^ 2 := by
    rw [ht, show (c * p * t) ^ 2 = (c ^ 2 * p ^ 2) * t ^ 2 by ring]
    have : 0 < c ^ 2 * p ^ 2 := by
      have hc0 : c ≠ 0 := by rintro rfl; simp [ht] at hs
      have := hp.pos
      positivity
    exact Nat.mul_div_cancel_left _ this
  rw [hq, isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow 2 2 hcp), sigma_sq_prime hp] at hge
  have hs2' : s ^ 2 = c ^ 2 * p ^ 2 * t ^ 2 := by rw [ht]; ring
  have h2 : 2 * sigma 1 (s ^ 2) = 3 * (c ^ 2 * p ^ 2 * t ^ 2 + 1) := by rw [heq, hs2']
  generalize sigma 1 (s ^ 2) = X at hge h2
  nlinarith


private lemma sigma_nine : sigma 1 (3 ^ 2) = 13 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]; simp [Finset.sum_range_succ]

private lemma sigma_eightyone : sigma 1 (9 ^ 2) = 121 := by
  rw [show 9 ^ 2 = 3 ^ 4 by norm_num, sigma_one_apply_prime_pow Nat.prime_three]
  simp [Finset.sum_range_succ]

private lemma five_le {s p : ℕ} (hodd : Odd s) (hp : p.Prime) (hps : p ∣ s) (hp3 : p ≠ 3) :
    5 ≤ p := by
  have h2 := hp.two_le
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hps)
  have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

private lemma coprime_three_pow {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    Nat.Coprime (3 ^ k) p :=
  ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm hp3)).pow_left k

/-- 3 exactly divides s and every other prime factor of s is at least 29. -/
def H1 : Prop :=
  ∀ s : ℕ, Odd s → 3 ∣ s → ¬ 9 ∣ s → 3 ≤ s.primeFactors.card →
    (∃ p ∈ s.primeFactors, p % 3 = 1 ∧ s.factorization p % 3 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ s → p = 3 ∨ 29 ≤ p) →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

/-- 9 divides s and every other prime factor of s is at least 243. -/
def H2 : Prop :=
  ∀ s : ℕ, Odd s → 9 ∣ s → 3 ≤ s.primeFactors.card →
    (∃ p ∈ s.primeFactors, p % 3 = 1 ∧ s.factorization p % 3 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ s → p = 3 ∨ 243 ≤ p) →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_mo_65487_R2_H3_R1.H1 := by
  intro h1 h2 s hodd h3 hcard hwit heq
  have hs : s ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) (by decide)
  by_cases h9 : 9 ∣ s
  · refine h2 s hodd h9 hcard hwit ?_ heq
    intro p hp hps
    by_contra hne
    push Not at hne
    obtain ⟨hp3, hlt⟩ := hne
    have h5 := five_le hodd hp hps hp3
    have hcop : Nat.Coprime 9 p := by simpa using coprime_three_pow hp hp3 2
    have hdiv : 9 * p ∣ s := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h9 hps
    obtain ⟨m, hm, hineq⟩ := key hp hcop hs hdiv heq
    rw [sigma_eightyone] at hineq
    have hpm : p * p * m ≤ 242 * p * m := by
      have : p ≤ 242 := by omega
      exact Nat.mul_le_mul_right m (Nat.mul_le_mul_right p this)
    nlinarith
  · refine h1 s hodd h3 h9 hcard hwit ?_ heq
    intro p hp hps
    by_contra hne
    push Not at hne
    obtain ⟨hp3, hlt⟩ := hne
    have h5 := five_le hodd hp hps hp3
    have hcop : Nat.Coprime 3 p := by simpa using coprime_three_pow hp hp3 1
    have hdiv : 3 * p ∣ s := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3 hps
    obtain ⟨m, hm, hineq⟩ := key hp hcop hs hdiv heq
    rw [sigma_nine] at hineq
    have h26 : p ≤ 26 := by
      by_contra hc
      interval_cases p <;> norm_num at hp
    have hpm : p * p * m ≤ 26 * p * m :=
      Nat.mul_le_mul_right m (Nat.mul_le_mul_right p h26)
    nlinarith

end OMA.R_mo_65487_R2_H3_R1_H1_R1
