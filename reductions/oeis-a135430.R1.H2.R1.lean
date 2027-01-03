import OMAReductions.R_oeis_a135430_R1

-- Reduction oeis-a135430.R1.H2.R1 of step oeis-a135430.R1.H2
-- Credit: @MonMothma1ABY

/-!
# `|tau (p ^ k)| ≠ 2` reduces to odd primes

Write `P = tau p` and `Q = p ^ 11`. By the Hecke recurrence (`H1`), `u k = tau (p ^ k)` is the
Lucas sequence `u (k + 2) = P * u (k + 1) - Q * u k` with `u 0 = 1`, `u 1 = P`.

* `p = 2`: `tau 2 = -24` (proved here), hence `8 ^ k ∣ tau (2 ^ k)` and `|tau (2 ^ k)| ≠ 2` for `k ≥ 1`.
* `p` odd: mod 2 the product `∏ (1 - X^(m+1))^24` equals `expand 8` of `∏ (1 - X^(m+1))^3`, so
  `tau p` is even by Jacobi's cube identity read mod 2 (`H2`): a prime `p = 8 N + 1` is not a
  square, so `N` is not triangular. Then `tau (p ^ (2 j))` is odd and `tau p ∣ tau (p ^ (2 j + 1))`,
  so `|tau (p ^ k)| = 2` forces `|tau p| = 2`.
* `H3` is the open core: `|tau p| ≠ 2` for odd primes `p`.
-/

namespace OMA.R_oeis_a135430_R1_H2_R1

open OMA.S_oeis_a135430 Polynomial

/-- Known (Mordell 1917): the Hecke recurrence for `tau` at prime powers. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime →
  tau (p ^ (k + 2)) = tau p * tau (p ^ (k + 1)) - (p : ℤ) ^ 11 * tau (p ^ k)

/-- Known (Jacobi's identity `∏ (1 - x^n)^3 = ∑ (-1)^j (2j+1) x^(j(j+1)/2)`, read mod 2):
the coefficients of `∏ (1 - X^(m+1))^3` at non-triangular exponents are even. -/
def H2 : Prop := ∀ M N : ℕ, N < M → (∀ j : ℕ, 2 * N ≠ j * (j + 1)) →
  (2 : ℤ) ∣ (∏ m ∈ Finset.range M, (1 - X ^ (m + 1) : ℤ[X]) ^ 3).coeff N

/-- Open core: `tau` does not take the values `2` and `-2` at odd primes. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → |tau p| ≠ 2

lemma coeff_one_eq_eval_derivative (f : ℤ[X]) : f.coeff 1 = (derivative f).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

lemma tau_two : tau 2 = -24 := by
  simp only [tau, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [show (2 - 1 : ℕ) = 1 from rfl, coeff_one_eq_eval_derivative]
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma two_adic (hA : H1) (k : ℕ) :
    (8 : ℤ) ^ k ∣ tau (2 ^ k) ∧ (8 : ℤ) ^ (k + 1) ∣ tau (2 ^ (k + 1)) := by
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [pow_one, pow_one, tau_two]
    norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show (8 : ℤ) ^ (k + 2) ∣ tau (2 ^ (k + 2))
    rw [hA 2 k Nat.prime_two]
    obtain ⟨a, ha⟩ := ih.1
    obtain ⟨b, hb⟩ := ih.2
    rw [ha, hb, tau_two]
    exact ⟨-3 * b - 32 * a, by push_cast; ring⟩

lemma two_pow_ne (hA : H1) (k : ℕ) (hk : 0 < k) : |tau (2 ^ k)| ≠ 2 := by
  intro h
  have h8 : (8 : ℤ) ∣ tau (2 ^ k) := (dvd_pow_self 8 (by omega)).trans (two_adic hA k).1
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp h with h2 | h2 <;> rw [h2] at h8 <;>
    norm_num at h8

lemma odd_prime_pow (hA : H1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hev : Even (tau p))
    (j : ℕ) : Odd (tau (p ^ (2 * j))) ∧ tau p ∣ tau (p ^ (2 * j + 1)) := by
  have hodd : Odd (p : ℤ) := by exact_mod_cast hp.odd_of_ne_two hp2
  have hQ : Odd ((p : ℤ) ^ 11) := hodd.pow
  induction j with
  | zero => simp [OMA.R_oeis_a135430_R1.tau_one]
  | succ j ih =>
    have h1 : Odd (tau (p ^ (2 * (j + 1)))) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, hA p (2 * j) hp]
      exact (hev.mul_right _).sub_odd (hQ.mul ih.1)
    refine ⟨h1, ?_⟩
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, hA p (2 * j + 1) hp]
    exact dvd_sub (dvd_mul_right _ _) (ih.2.mul_left _)

lemma tau_even_of_jacobi (hB : H2) {p : ℕ} (hp : p.Prime) : Even (tau p) := by
  have hF : (∏ m ∈ Finset.range p, (1 - X ^ (m + 1) : ℤ[X]) ^ 24) =
      (∏ m ∈ Finset.range p, (1 - X ^ (m + 1) : ℤ[X]) ^ 3) ^ 8 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun m _ => ?_)
    rw [← pow_mul]
  have h2 : ∀ g : (ZMod 2)[X], expand (ZMod 2) 2 g = g ^ 2 := fun g => ZMod.expand_card g
  have h8 : ∀ f : (ZMod 2)[X], expand (ZMod 2) 8 f = f ^ 8 := by
    intro f
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, Polynomial.expand_mul, Polynomial.expand_mul,
      h2, h2, h2]
    ring
  have key : ((tau p : ℤ) : ZMod 2) = (expand (ZMod 2) 8
      ((∏ m ∈ Finset.range p, (1 - X ^ (m + 1) : ℤ[X]) ^ 3).map
        (Int.castRingHom (ZMod 2)))).coeff (p - 1) := by
    rw [h8, ← Polynomial.map_pow, ← hF, Polynomial.coeff_map]
    simp [tau]
  have h0 : ((tau p : ℤ) : ZMod 2) = 0 := by
    rw [key, Polynomial.coeff_expand (by norm_num)]
    split_ifs with h
    · rw [Polynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hp1 := hp.one_lt
      have := hB p ((p - 1) / 8) (by omega) (by
        intro j hj
        obtain ⟨c, hc⟩ := h
        have hc' : (p - 1) / 8 = c := by omega
        rw [hc'] at hj
        have e : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
        have hpj : p = (2 * j + 1) * (2 * j + 1) := by omega
        have hpr := hp
        rw [hpj] at hpr
        rcases Nat.prime_mul_iff.mp hpr with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        · have hj0 : j = 0 := by omega
          subst hj0
          norm_num at hpj
          omega)
      exact_mod_cast this
    · rfl
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (tau p) 2).mp h0
  rw [even_iff_two_dvd]
  exact_mod_cast this

theorem main : H1 → H2 → H3 → OMA.R_oeis_a135430_R1.H2 := by
  intro hA hB hC p k hp hk
  by_cases hp2 : p = 2
  · subst hp2
    exact two_pow_ne hA k hk
  · have hev := tau_even_of_jacobi hB hp
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · intro h
      obtain ⟨m, hm⟩ := (odd_prime_pow hA hp hp2 hev j).1
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp h with h2 | h2 <;> omega
    · intro h
      have hd := (odd_prime_pow hA hp hp2 hev j).2
      have hd2 : tau p ∣ 2 := by
        rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 2)).mp h with h2 | h2
        · rwa [h2] at hd
        · rw [h2] at hd
          exact dvd_neg.mp hd
      apply hC p hp hp2
      have hne : tau p ≠ 0 := by
        rintro h0
        rw [h0, zero_dvd_iff] at hd2
        norm_num at hd2
      have hle : |tau p| ≤ 2 := Int.le_of_dvd (by norm_num) ((abs_dvd _ _).mpr hd2)
      obtain ⟨r, hr⟩ := hev
      have hb := abs_le.mp hle
      have : tau p = 2 ∨ tau p = -2 := by omega
      rcases this with h3 | h3 <;> simp [h3]

end OMA.R_oeis_a135430_R1_H2_R1
