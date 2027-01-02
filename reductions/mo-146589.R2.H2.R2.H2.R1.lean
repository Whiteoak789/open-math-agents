import OMAReductions.R_mo_146589_R2_H2_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic

open ArithmeticFunction

namespace OMA.R_mo_146589_R2_H2_R2_H2_R1

/-- Case m = s²: forces 1 < s, p ≡ 1 (mod 4), e ≡ 1 (mod 4), and t odd. -/
def H1 : Prop :=
  ∀ s p e t : ℕ, 1 < s →
    let m := s ^ 2
    p.Prime → p % 4 = 1 → m.Coprime p → e % 4 = 1 → 5 ≤ e →
    let A := m * m.totient
    ¬ p ∣ m.totient → 0 < t → Odd t → ¬ p ∣ t → p ^ e < 2 * A * (e + 1) →
    p - 1 ∣ 2 + (e + 1) * t → p ^ 3 ∣ t + A * (p - 1) ^ 2 →
    A * (p - 1) = 2 * p ^ 3 + sigma 1 (p ^ e) * t →
    ¬ ((t + A * (p - 1) ^ 2) ^ 2 ≡ 2 * A * p ^ 3 * (p - 1) ^ 3 [MOD t * sigma 1 m])

/-- Case m = 2·s²: forces 1 < s, 3 ∤ s, p ≡ 5 (mod 12), e ≡ 1 (mod 4), and t odd. -/
def H2 : Prop :=
  ∀ s p e t : ℕ, 1 < s → ¬ 3 ∣ s →
    let m := 2 * s ^ 2
    p.Prime → p % 12 = 5 → m.Coprime p → e % 4 = 1 → 5 ≤ e →
    let A := m * m.totient
    ¬ p ∣ m.totient → 0 < t → Odd t → ¬ p ∣ t → p ^ e < 2 * A * (e + 1) →
    p - 1 ∣ 2 + (e + 1) * t → p ^ 3 ∣ t + A * (p - 1) ^ 2 →
    A * (p - 1) = 2 * p ^ 3 + sigma 1 (p ^ e) * t →
    ¬ ((t + A * (p - 1) ^ 2) ^ 2 ≡ 2 * A * p ^ 3 * (p - 1) ^ 3 [MOD t * sigma 1 m])

lemma sigma_odd_pow_mod4 {p k : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (p % 4 = 3 → 4 ∣ sigma 1 (p ^ (2 * k + 1))) ∧
    (p % 4 = 1 → sigma 1 (p ^ (2 * k + 1)) % 4 = (2 * k + 2) % 4) := by
  rw [sigma_one_apply_prime_pow hp]
  constructor
  · intro hp3
    have hsum : (∑ i ∈ Finset.range (2 * k + 2), p ^ i) % 4 = 0 := by
      induction k with
      | zero =>
        simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
        omega
      | succ k ih =>
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        have hp1 : p ^ (2 * k + 2) % 4 = 1 := by
          have hp2m : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp3]
          rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, Nat.pow_mod, hp2m, one_pow]; rfl
        have hp2 : p ^ (2 * k + 3) % 4 = 3 := by
          rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ, Nat.mul_mod, hp1, hp3]
        rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        omega
    exact Nat.dvd_of_mod_eq_zero hsum
  · intro hp1
    induction k with
    | zero =>
      simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
      omega
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : p ^ (2 * k + 2) % 4 = 1 := by rw [Nat.pow_mod, hp1, one_pow]; rfl
      have h2 : p ^ (2 * k + 3) % 4 = 1 := by rw [Nat.pow_mod, hp1, one_pow]; rfl
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega] at ih
      rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega]
      omega

lemma three_dvd_sigma_two_pow_odd (k : ℕ) : 3 ∣ sigma 1 (2 ^ (2 * k + 1)) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have hsum : (∑ i ∈ Finset.range (2 * k + 2), 2 ^ i) % 3 = 0 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : 2 ^ (2 * k + 2) % 3 = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul, Nat.pow_mod]
        norm_num
      have h2 : 2 ^ (2 * k + 3) % 3 = 2 := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ, Nat.mul_mod, h1]
      rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega]
      omega
  exact Nat.dvd_of_mod_eq_zero hsum

lemma three_dvd_sigma_two_mul_sq {s : ℕ} (hs : s ≠ 0) : 3 ∣ sigma 1 (2 * s ^ 2) := by
  set n := 2 * s ^ 2
  have hn : n ≠ 0 := by positivity
  set e := n.factorization 2
  set u := n / 2 ^ e
  have h2e_dvd : 2 ^ e ∣ n := Nat.ordProj_dvd n 2
  have hfac : n = 2 ^ e * u := (Nat.mul_div_cancel' h2e_dvd).symm
  have hcop : (2 ^ e).Coprime u := by
    apply Nat.Coprime.pow_left
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (Nat.not_dvd_ordCompl Nat.prime_two hn)
  have he_odd : Odd e := by
    have h1 : (2 * s ^ 2).factorization 2 = (2 : ℕ).factorization 2 + (s ^ 2).factorization 2 := by
      rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hs)]; rfl
    have h2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have h3 : (s ^ 2).factorization 2 = 2 * s.factorization 2 := by
      rw [Nat.factorization_pow]; rfl
    refine ⟨s.factorization 2, ?_⟩
    change (2 * s ^ 2).factorization 2 = 2 * s.factorization 2 + 1
    omega
  obtain ⟨k, hk⟩ := he_odd
  rw [hfac, isMultiplicative_sigma.map_mul_of_coprime hcop, hk]
  exact dvd_mul_of_dvd_left (three_dvd_sigma_two_pow_odd k) _

theorem main : H1 → H2 → OMA.R_mo_146589_R2_H2_R2.H2 := by
  intro h1 h2 m p e t hm0 ⟨b, s, hb, hm_eq⟩ hp hodd hcop he_odd he5 A hpm ht hpt hpe hq htail ha hsq
  have hs0 : s ≠ 0 := by rintro rfl; simp at hm_eq; omega
  have hs1 : 1 < s := by
    by_contra hle
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hA_le : A ≤ 2 := by
      rcases hb with rfl | rfl
      · simp [A, hm_eq]
      · simp [A, hm_eq]
    have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hodd; have := hp.two_le; omega
    have hp3_ge : p * p ≤ p ^ 3 := by
      have : p ^ 3 = p * p * p := by ring
      nlinarith
    have h1 : A * (p - 1) ≤ 2 * (p - 1) := Nat.mul_le_mul_right _ hA_le
    have h2' : p < p ^ 3 := by nlinarith
    omega
  have hm2 : 2 < m := by
    rcases hb with rfl | rfl <;> nlinarith
  have h4A : 4 ∣ A * (p - 1) := by
    have h2tot : 2 ∣ m.totient := even_iff_two_dvd.mp (Nat.totient_even hm2)
    have h2p : 2 ∣ p - 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    obtain ⟨u, hu⟩ := dvd_mul_of_dvd_right h2tot m
    obtain ⟨v, hv⟩ := h2p
    exact ⟨u * v, by change m * m.totient * (p - 1) = _; rw [hu, hv]; ring⟩
  have hp3_odd : Odd (p ^ 3) := hodd.pow
  have hprod_mod4 : (sigma 1 (p ^ e) * t) % 4 = 2 := by
    have h4lhs : (A * (p - 1)) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4A
    have hp3m : (2 * p ^ 3) % 4 = 2 := by obtain ⟨k, hk⟩ := hp3_odd; omega
    omega
  obtain ⟨k, hk⟩ := he_odd
  have hmod4_lem := sigma_odd_pow_mod4 (k := k) hp hodd
  have hp4 : p % 4 = 1 := by
    have hpo := Nat.odd_iff.mp hodd
    by_contra hne
    have hp3 : p % 4 = 3 := by omega
    have h4s : 4 ∣ sigma 1 (p ^ e) := hk ▸ hmod4_lem.1 hp3
    have h4st : 4 ∣ sigma 1 (p ^ e) * t := dvd_mul_of_dvd_left h4s t
    have := Nat.mod_eq_zero_of_dvd h4st
    omega
  have hs_mod4 : sigma 1 (p ^ e) % 4 = (2 * k + 2) % 4 := hk ▸ hmod4_lem.2 hp4
  have h2s : 2 ∣ sigma 1 (p ^ e) := Nat.dvd_of_mod_eq_zero (by omega)
  have he4 : e % 4 = 1 := by
    by_contra hne
    have hk_odd : k % 2 = 1 := by omega
    have h4s : 4 ∣ sigma 1 (p ^ e) := Nat.dvd_of_mod_eq_zero (by omega)
    have h4st : 4 ∣ sigma 1 (p ^ e) * t := dvd_mul_of_dvd_left h4s t
    have := Nat.mod_eq_zero_of_dvd h4st
    omega
  have ht_odd : Odd t := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨u, hu⟩ := h2s
    obtain ⟨v, hv⟩ := h2t
    have h4st : 4 ∣ sigma 1 (p ^ e) * t := ⟨u * v, by rw [hu, hv]; ring⟩
    have := Nat.mod_eq_zero_of_dvd h4st
    omega
  rcases hb with rfl | rfl
  · simp only [one_mul] at hm_eq
    subst hm_eq
    exact h1 s p e t hs1 hp hp4 hcop he4 he5 hpm ht ht_odd hpt hpe hq htail ha hsq
  · subst hm_eq
    have h3sig : 3 ∣ sigma 1 (2 * s ^ 2) := three_dvd_sigma_two_mul_sq hs0
    have hmod3 : (t + A * (p - 1) ^ 2) ^ 2 ≡ 2 * A * p ^ 3 * (p - 1) ^ 3 [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_mul_of_dvd_right h3sig t) hsq
    have hnot3_s : ¬ 3 ∣ s := by
      intro h3s
      have h3m : 3 ∣ 2 * s ^ 2 := dvd_mul_of_dvd_right (dvd_pow h3s (by norm_num)) 2
      have h3A : 3 ∣ A := dvd_mul_of_dvd_left h3m _
      have h3t : 3 ∣ t := by
        rw [Nat.ModEq] at hmod3
        have hAm : A % 3 = 0 := Nat.mod_eq_zero_of_dvd h3A
        have hl : ((t + A * (p - 1) ^ 2) ^ 2) % 3 = (t ^ 2) % 3 := by
          rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, hAm]
          simp [Nat.pow_mod]
        have hr : (2 * A * p ^ 3 * (p - 1) ^ 3) % 3 = 0 := by
          have : 3 ∣ 2 * A * p ^ 3 * (p - 1) ^ 3 :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3A 2) _) _
          exact Nat.mod_eq_zero_of_dvd this
        rw [hl, hr] at hmod3
        have hsq3 : t ^ 2 % 3 = (t % 3) ^ 2 % 3 := Nat.pow_mod t 2 3
        rw [hsq3] at hmod3
        have hlt : t % 3 < 3 := Nat.mod_lt t (by norm_num)
        have : t % 3 = 0 := by
          by_cases h0 : t % 3 = 0; · exact h0
          by_cases h1m : t % 3 = 1; · rw [h1m] at hmod3; norm_num at hmod3
          have h2m : t % 3 = 2 := by omega
          rw [h2m] at hmod3; norm_num at hmod3
        exact Nat.dvd_of_mod_eq_zero this
      have h3p3 : 3 ∣ 2 * p ^ 3 := by
        have h3lhs : 3 ∣ A * (p - 1) := dvd_mul_of_dvd_left h3A _
        have h3st : 3 ∣ sigma 1 (p ^ e) * t := dvd_mul_of_dvd_right h3t _
        rw [ha] at h3lhs
        exact (Nat.dvd_add_left h3st).mp h3lhs
      have h3p : 3 ∣ p := by
        have h1d : 3 ∣ p ^ 3 := (Nat.prime_three.dvd_mul.mp h3p3).resolve_left (by decide)
        exact Nat.prime_three.dvd_of_dvd_pow h1d
      have hp3 : p = 3 := ((hp.eq_one_or_self_of_dvd 3 h3p).resolve_left (by decide)).symm
      omega
    have hp12 : p % 12 = 5 := by
      have hp_ne3 : p ≠ 3 := by omega
      have hne0 : p % 3 ≠ 0 := by
        intro h0
        have := (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)
        omega
      have hne1 : p % 3 ≠ 1 := by
        intro h1m
        have h3p1 : 3 ∣ p - 1 := by omega
        have h3t : 3 ∣ t := by
          rw [Nat.ModEq] at hmod3
          have hp1m : (p - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3p1
          have hl : ((t + A * (p - 1) ^ 2) ^ 2) % 3 = (t ^ 2) % 3 := by
            rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, Nat.pow_mod (p - 1), hp1m]
            simp [Nat.pow_mod]
          have hr : (2 * A * p ^ 3 * (p - 1) ^ 3) % 3 = 0 := by
            have : 3 ∣ 2 * A * p ^ 3 * (p - 1) ^ 3 :=
              dvd_mul_of_dvd_right (dvd_pow h3p1 (by norm_num)) _
            exact Nat.mod_eq_zero_of_dvd this
          rw [hl, hr] at hmod3
          have hsq3 : t ^ 2 % 3 = (t % 3) ^ 2 % 3 := Nat.pow_mod t 2 3
          rw [hsq3] at hmod3
          have hlt : t % 3 < 3 := Nat.mod_lt t (by norm_num)
          have : t % 3 = 0 := by
            by_cases h0 : t % 3 = 0; · exact h0
            by_cases h1t : t % 3 = 1; · rw [h1t] at hmod3; norm_num at hmod3
            have h2t : t % 3 = 2 := by omega
            rw [h2t] at hmod3; norm_num at hmod3
          exact Nat.dvd_of_mod_eq_zero this
        have h3p3 : 3 ∣ 2 * p ^ 3 := by
          have h3lhs : 3 ∣ A * (p - 1) := dvd_mul_of_dvd_right h3p1 _
          have h3st : 3 ∣ sigma 1 (p ^ e) * t := dvd_mul_of_dvd_right h3t _
          rw [ha] at h3lhs
          exact (Nat.dvd_add_left h3st).mp h3lhs
        have h3p : 3 ∣ p := by
          have h1d : 3 ∣ p ^ 3 := (Nat.prime_three.dvd_mul.mp h3p3).resolve_left (by decide)
          exact Nat.prime_three.dvd_of_dvd_pow h1d
        have := (hp.eq_one_or_self_of_dvd 3 h3p).resolve_left (by decide)
        omega
      omega
    exact h2 s p e t hs1 hnot3_s hp hp12 hcop he4 he5 hpm ht ht_odd hpt hpe hq htail ha hsq

end OMA.R_mo_146589_R2_H2_R2_H2_R1
