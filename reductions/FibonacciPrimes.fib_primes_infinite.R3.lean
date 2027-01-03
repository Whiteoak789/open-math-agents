import FormalConjectures.Wikipedia.FibonacciPrimes

/-!
# Fibonacci primes via a restricted divisor sieve

Reduction by @jsbls. The remaining sieve assertion H1 is open.
H2 is a separate, classical square exclusion. Neither infinitude of
Fibonacci primes nor the sieve assertion is claimed here.

At prime index p > 5 the prime divisors lie in two progressions modulo 2p
and are 1 modulo 4. Distinct candidates are at least 2p - 2 apart, which
shortens the trial division interval for a nonsquare. The rank argument
below proves the classical Fibonacci divisibility property by Frobenius.
For the rank of apparition see R. Knott, The Mathematical Magic of the
Fibonacci Numbers, https://r-knott.surrey.ac.uk/fibonacci/fibmaths.html.
For the separate square case see J. H. E. Cohn, On Square Fibonacci
Numbers, J. London Math. Soc. 39 (1964), 537–540, doi:10.1112/jlms/s1-39.1.537.
-/

namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R3

open Nat

private lemma fib_formula {K : Type} [Field K] {a b : K}
    (ha : a ^ 2 = a + 1) (hb : b ^ 2 = b + 1) (n : ℕ) :
    (a - b) * (Nat.fib n : K) = a ^ n - b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, h₁, h₀, pow_add a n 2, pow_add b n 2,
      ha, hb, pow_succ a n, pow_succ b n]
    ring

private lemma rank_bound (q : ℕ) (hq : q.Prime) (h₂ : q ≠ 2) (h₅ : q ≠ 5) :
    q ∣ Nat.fib (q - 1) ∨ q ∣ Nat.fib (q + 1) := by
  let : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  have nonzero (n : ℕ) (hn : n.Prime) (hne : q ≠ n) : (n : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K q]
    exact fun h => hne ((hn.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)
  have h2 : (2 : K) ≠ 0 := by simpa using nonzero 2 Nat.prime_two h₂
  have h5 : (5 : K) ≠ 0 := by simpa using nonzero 5 (by decide) h₅
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
  let a := (1 + s) / 2
  let b := 1 - a
  have hda : 2 * a = 1 + s := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ h2
  have ha : a ^ 2 = a + 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination (2 * a + s - 1) * hda + hs
  have hb : b ^ 2 = b + 1 := by
    dsimp only [b]
    linear_combination ha
  have hab : a - b ≠ 0 := by
    have he : a - b = s := by
      dsimp only [b]
      linear_combination hda
    rw [he]
    intro h
    exact h5 (by simpa [h] using hs.symm)
  have div_of_eq (n : ℕ) (h : a ^ n = b ^ n) : q ∣ Nat.fib n := by
    apply (CharP.cast_eq_zero_iff K q _).mp
    apply (_root_.mul_eq_zero.mp _).resolve_left hab
    rw [fib_formula ha hb, h, sub_self]
  have hf : (a ^ q) ^ 2 = a ^ q + 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ha, add_pow_char _ _ q, one_pow]
  have hf' : (a ^ q - a) * (a ^ q - b) = 0 := by
    dsimp only [b]
    linear_combination hf - ha
  have hbq : b ^ q = 1 - a ^ q := by
    dsimp only [b]
    rw [sub_pow_char, one_pow]
  rcases _root_.mul_eq_zero.mp hf' with h | h
  · have fix (x : K) (hx : x ^ 2 = x + 1) (hpow : x ^ q = x) : x ^ (q - 1) = 1 := by
      have hn : x ≠ 0 := by
        intro he
        simp [he] at hx
      apply mul_right_cancel₀ hn
      rw [← pow_succ, Nat.sub_add_cancel hq.pos, hpow, one_mul]
    have hqa := sub_eq_zero.mp h
    exact Or.inl (div_of_eq _ ((fix a ha hqa).trans (fix b hb (by rw [hbq, hqa])).symm))
  · have hqa := sub_eq_zero.mp h
    have hqb : b ^ q = a := by rw [hbq, hqa]; dsimp only [b]; ring
    exact Or.inr (div_of_eq _ (by rw [pow_succ, pow_succ, hqa, hqb, mul_comm]))

private lemma index_dvd {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ fib p) (hn : q ∣ fib n) : p ∣ n := by
  by_contra h
  have h1 := (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one
  have hg := Nat.dvd_gcd hd hn
  rw [← Nat.fib_gcd, h1, Nat.fib_one] at hg
  exact hq.ne_one (Nat.eq_one_of_dvd_one hg)

private lemma admissible {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hd : q ∣ fib p) :
    2 * p - 1 ≤ q ∧ q % 4 = 1 ∧ (2 * p ∣ q - 1 ∨ 2 * p ∣ q + 1) := by
  have h₂ : q ≠ 2 := by
    intro he
    have h := index_dvd hp hq hd (n := 3) (by rw [he]; decide)
    have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  have h₅ : q ≠ 5 := by
    intro he
    have h := index_dvd hp hq hd (n := 5) (by rw [he]; decide)
    have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega
  have hq2 := hq.two_le
  have hodd := hq.eq_two_or_odd.resolve_left h₂
  have hc : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (fun h =>
    (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h))).symm
  have hpm : 2 * p ∣ q - 1 ∨ 2 * p ∣ q + 1 := by
    rcases rank_bound q hq h₂ h₅ with hm | hm
    · exact Or.inl (hc.mul_dvd_of_dvd_of_dvd (by omega) (index_dvd hp hq hd hm))
    · exact Or.inr (hc.mul_dvd_of_dvd_of_dvd (by omega) (index_dvd hp hq hd hm))
  refine ⟨?_, ?_, hpm⟩
  · rcases hpm with h | h
    · have := Nat.le_of_dvd (by omega : 0 < q - 1) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < q + 1) h
      omega
  · let : Fact q.Prime := ⟨hq⟩
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hz := (ZMod.natCast_eq_zero_iff (fib p) q).mpr hd
    rw [hk, Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at hz
    have hn : (fib (k + 1) : ZMod q) ≠ 0 := by
      intro he
      have he' : (fib k : ZMod q) = 0 := by
        rw [he, zero_pow (by decide : 2 ≠ 0), zero_add] at hz
        by_contra hn
        exact pow_ne_zero 2 hn hz
      have hh := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp he')
        ((ZMod.natCast_eq_zero_iff _ _).mp he)
      rw [(Nat.fib_coprime_fib_succ k).gcd_eq_one] at hh
      exact hq.ne_one (Nat.eq_one_of_dvd_one hh)
    have := ZMod.mod_four_ne_three_of_sq_eq_neg_sq hn (eq_neg_of_add_eq_zero_left hz)
    omega

private lemma separated {p q r : ℕ} (hq : 2 ≤ q) (hqr : q < r)
    (h4 : q % 4 = 1) (h4' : r % 4 = 1)
    (hq' : 2 * p ∣ q - 1 ∨ 2 * p ∣ q + 1)
    (hr' : 2 * p ∣ r - 1 ∨ 2 * p ∣ r + 1) :
    q + (2 * p - 2) ≤ r := by
  have lift (x : ℕ) (hx : 2 * p ∣ x - 1 ∨ 2 * p ∣ x + 1) :
      ∃ a : ℕ, x - 1 = 2 * p * a ∨ x + 1 = 2 * p * a := by
    rcases hx with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, Or.inl ha⟩
    · exact ⟨a, Or.inr ha⟩
  obtain ⟨a, ha⟩ := lift q hq'
  obtain ⟨b, hb⟩ := lift r hr'
  have hab : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_left (2 * p) h
    omega
  have h := Nat.mul_le_mul_left (2 * p) (show a + 1 ≤ b from hab)
  rw [Nat.mul_succ] at h
  omega

/-- Find arbitrarily large prime indices surviving the restricted sieve. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ 5 < p ∧ p.Prime ∧
    ∀ q : ℕ, q.Prime → 2 * p - 1 ≤ q → q % 4 = 1 →
      (2 * p ∣ q - 1 ∨ 2 * p ∣ q + 1) →
      q * (q + (2 * p - 2)) ≤ fib p → ¬ q ∣ fib p

/-- Square exclusion at prime indices, a special case of Cohn's theorem. -/
def H2 : Prop :=
  ∀ p : ℕ, 5 < p → p.Prime → ¬ IsSquare (fib p)

theorem main : H1 → H2 → type_of% @FibonacciPrimes.fib_primes_infinite := by
  intro sieve nonsquare
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨p, hB, hp5, hp, hs⟩ := sieve (B + 1)
  have hf := Nat.le_fib_add_one p
  refine ⟨fib p, ⟨⟨p, rfl⟩, ?_⟩, by omega⟩
  by_contra hcomp
  let q := (fib p).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : fib p ≠ 1)
  have hd : q ∣ fib p := Nat.minFac_dvd _
  obtain ⟨lo, h4, hpm⟩ := admissible hp hp5 hq hd
  apply hs q hq lo h4 hpm _ hd
  obtain ⟨r, hr⟩ := hd
  have hq2 := hq.two_le
  have hr2 : 2 ≤ r := by
    have hn : r ≠ 1 := by
      intro he
      rw [he, mul_one] at hr
      exact hcomp (hr.symm ▸ hq)
    have hz : r ≠ 0 := by
      intro he
      rw [he, mul_zero] at hr
      omega
    omega
  have hdr : r ∣ fib p := ⟨q, hr.trans (mul_comm _ _)⟩
  have hqr : q < r := by
    have hl : q ≤ r := Nat.minFac_le_of_dvd hr2 hdr
    exact lt_of_le_of_ne hl (fun he => nonsquare p hp5 hp ⟨q, by rw [hr, ← he]⟩)
  rw [hr]
  apply Nat.mul_le_mul_left
  by_cases hpr : r.Prime
  · obtain ⟨_, h4', hpm'⟩ := admissible hp hp5 hpr hdr
    exact separated hq2 hqr h4 h4' hpm hpm'
  · have hmin : q ≤ r.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
        ((Nat.minFac_dvd r).trans hdr)
    have hsqr := (Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega : 0 < r) hpr)
    have hdouble : q + q ≤ q ^ 2 := by nlinarith
    omega

end OMA.R_FibonacciPrimes_fib_primes_infinite_R3
