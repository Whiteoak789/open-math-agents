import OMAStatements.S_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2

-- Reduction wp-does-the-converse-of-wolstenholme-s-theorem-hold-for-all-natural-numbers-c2.R1 of wp-does-the-converse-of-wolstenholme-s-theorem-hold-for-all-natural-numbers-c2
-- Credit: @huynd2210

/-!
# Parity, Prime-Power, and Prime-Quotient Reduction of the Converse of Wolstenholme's Theorem

Reduces the converse of Wolstenholme's theorem
(`∀ n > 1, C(2n - 1, n - 1) ≡ 1 [MOD n ^ 3] → n.Prime`)
to two strictly weaker open cases:

1. `H1`: composite prime powers `n = p ^ k` (`k ≥ 2`) where `p ≥ 5` is a Wolstenholme prime
   (`C(2p - 1, p - 1) ≡ 1 [MOD p ^ 4]`).
2. `H2`: odd composites `n` with at least two distinct prime factors such that for every prime
   `p ∣ n`:
   - `C(2 * (n / p) - 1, n / p - 1) ≡ 1 [MOD p ^ (2 * n.factorization p)]`, and
   - every base-`p` digit of `n` is strictly less than `p / 2` (`2 * ((n / p ^ k) % p) < p`).

All even integers `n ≥ 2`, all powers of `3`, all composite prime powers of non-Wolstenholme primes,
and all odd composites failing either the prime-quotient congruence or the base-`p` digit bound
are unconditionally eliminated in this file using only elementary properties of binomial coefficients
and `p`-adic valuations.
-/

namespace OMA.R_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2_R1

open Finset

private lemma choose_two_mul_eq_two_mul {n : ℕ} (hn : 1 ≤ n) :
    Nat.choose (2 * n) n = 2 * Nat.choose (2 * n - 1) (n - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 1 by omega)
  have hs1 : 2 * n - n = n := by omega
  have hs2 : 2 * n - 1 - (n - 1) = n := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hf1 : (2 * n).factorial = 2 * n * (2 * n - 1).factorial := by
    have he : 2 * n = (2 * n - 1) + 1 := by omega
    nth_rw 1 [he]
    rw [Nat.factorial_succ, ← he]
  have hf2 : n.factorial = n * (n - 1).factorial := by
    have he : n = (n - 1) + 1 := by omega
    nth_rw 1 [he]
    rw [Nat.factorial_succ, ← he]
  have heq : Nat.choose (2 * n) n * (n * (n - 1).factorial * n.factorial) =
      2 * Nat.choose (2 * n - 1) (n - 1) * (n * (n - 1).factorial * n.factorial) := by
    calc
      Nat.choose (2 * n) n * (n * (n - 1).factorial * n.factorial)
          = Nat.choose (2 * n) n * n.factorial * n.factorial := by rw [← hf2]; ring
      _ = (2 * n).factorial := h1
      _ = 2 * n * (2 * n - 1).factorial := hf1
      _ = 2 * n * (Nat.choose (2 * n - 1) (n - 1) * (n - 1).factorial * n.factorial) := by rw [h2]
      _ = 2 * Nat.choose (2 * n - 1) (n - 1) * (n * (n - 1).factorial * n.factorial) := by ring
  have hpos : 0 < n * (n - 1).factorial * n.factorial :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma padicValNat_choose_two_mul {p n b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) :
    padicValNat p (Nat.choose (2 * n) n) =
      ∑ i ∈ Ico 1 b, (2 * n / p ^ i - 2 * (n / p ^ i)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hfac := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at hfac
  have hneq : padicValNat p (Nat.choose (2 * n) n) +
      padicValNat p n.factorial + padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := padicValNat.mul (Nat.choose_pos (show n ≤ 2 * n by omega)).ne'
      (Nat.factorial_pos n).ne' (p := p)
    have h2 := padicValNat.mul
      (Nat.mul_pos (Nat.choose_pos (show n ≤ 2 * n by omega)) (Nat.factorial_pos n)).ne'
      (Nat.factorial_pos n).ne' (p := p)
    rw [hfac] at h2
    omega
  have hb1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
  rw [padicValNat_factorial (p := p) hb, padicValNat_factorial (p := p) hb1] at hneq
  have hle : ∀ i ∈ Ico 1 b, 2 * (n / p ^ i) ≤ 2 * n / p ^ i := by
    intro i _
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    have hdm : n / p ^ i * p ^ i ≤ n := Nat.div_mul_le_self n (p ^ i)
    exact (Nat.le_div_iff_mul_le hpi).mpr (by nlinarith)
  have hsum : ∑ i ∈ Ico 1 b, (2 * n / p ^ i - 2 * (n / p ^ i)) +
      2 * ∑ i ∈ Ico 1 b, n / p ^ i = ∑ i ∈ Ico 1 b, 2 * n / p ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Nat.sub_add_cancel (hle i hi)
  omega

private lemma even_not_pow_two_dvd_choose {n : ℕ} (hn : 1 < n) (heven : 2 ∣ n)
    (hnpow : n ≠ 2 ^ n.factorization 2) :
    2 ∣ Nat.choose (2 * n - 1) (n - 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := n.factorization 2
  have hkpos : 1 ≤ k := by
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) heven
  have hdvdk : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set r := n / 2 ^ k
  have hnr : 2 ^ k * r = n := Nat.mul_div_cancel' hdvdk
  have hrodd : ¬ 2 ∣ r := by
    intro hr2
    have hd : 2 ^ (k + 1) ∣ n := by
      rw [pow_succ, ← hnr]
      exact Nat.mul_dvd_mul_left (2 ^ k) hr2
    have hle : k + 1 ≤ k := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hd
    omega
  have hrpos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.mul_zero] at hnr
    omega
  have hr3 : 3 ≤ r := by
    have hne1 : r ≠ 1 := by
      intro h1
      rw [h1, Nat.mul_one] at hnr
      exact hnpow hnr.symm
    omega
  have hlog : k + 1 ≤ Nat.log 2 n := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    have : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    nlinarith
  set b := Nat.log 2 (2 * n) + 1
  have hval := padicValNat_choose_two_mul Nat.prime_two (n := n) (b := b) (by omega)
  have hlog2 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    constructor
    · rw [pow_succ, Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    · rw [pow_succ, Nat.mul_comm _ 2]
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      omega
  have hm1 : k + 1 ∈ Ico 1 b := by
    simp only [mem_Ico, b, hlog2]; omega
  have hm2 : Nat.log 2 n + 1 ∈ Ico 1 b := by
    simp only [mem_Ico, b, hlog2]; omega
  have hpair : ({k + 1, Nat.log 2 n + 1} : Finset ℕ) ⊆ Ico 1 b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have ht1 : 1 ≤ 2 * n / 2 ^ (k + 1) - 2 * (n / 2 ^ (k + 1)) := by
    have hdiv1 : 2 * n / 2 ^ (k + 1) = r := by
      have : 2 * n = 2 ^ (k + 1) * r := by rw [pow_succ, ← hnr]; ring
      rw [this, Nat.mul_div_right _ (pow_pos (by norm_num) _)]
    have hdiv2 : n / 2 ^ (k + 1) = r / 2 := by
      rw [← hnr, pow_succ, Nat.mul_div_mul_left _ _ (pow_pos (by norm_num) _)]
    rw [hdiv1, hdiv2]
    omega
  have ht2 : 1 ≤ 2 * n / 2 ^ (Nat.log 2 n + 1) - 2 * (n / 2 ^ (Nat.log 2 n + 1)) := by
    have hlt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hle_pow : 2 ^ (Nat.log 2 n + 1) ≤ 2 * n := by
      rw [pow_succ, Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    have hd2 : n / 2 ^ (Nat.log 2 n + 1) = 0 := Nat.div_eq_of_lt hlt_pow
    have hd1 : 1 ≤ 2 * n / 2 ^ (Nat.log 2 n + 1) :=
      (Nat.le_div_iff_mul_le (pow_pos (by norm_num) _)).mpr (by omega)
    omega
  have hge2 : 2 ≤ padicValNat 2 (Nat.choose (2 * n) n) := by
    rw [hval]
    calc
      2 = 1 + 1 := rfl
      _ ≤ (2 * n / 2 ^ (k + 1) - 2 * (n / 2 ^ (k + 1))) +
          (2 * n / 2 ^ (Nat.log 2 n + 1) - 2 * (n / 2 ^ (Nat.log 2 n + 1))) := by omega
      _ = ∑ i ∈ ({k + 1, Nat.log 2 n + 1} : Finset ℕ),
            (2 * n / 2 ^ i - 2 * (n / 2 ^ i)) := by
            rw [Finset.sum_pair (by omega : k + 1 ≠ Nat.log 2 n + 1)]
      _ ≤ ∑ i ∈ Ico 1 b, (2 * n / 2 ^ i - 2 * (n / 2 ^ i)) :=
            Finset.sum_le_sum_of_subset hpair
  have hdvd4 : 4 ∣ Nat.choose (2 * n) n := by
    have h := (padicValNat_dvd_iff_le (p := 2) (Nat.choose_pos (by omega : n ≤ 2 * n)).ne').mpr hge2
    simpa using h
  rw [choose_two_mul_eq_two_mul (by omega : 1 ≤ n)] at hdvd4
  exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp (by simpa using hdvd4)

private lemma two_dvd_choose_two_pow {k j : ℕ} (hj1 : 1 ≤ j) (hjl : j < 2 ^ k) :
    2 ∣ Nat.choose (2 ^ k) j := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 ^ k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ 2 ^ k - 1 by omega)
  have hsub : 2 ^ k - 1 - (j - 1) = 2 ^ k - j := by omega
  rw [hsub] at h2
  have hf1 : (2 ^ k).factorial = 2 ^ k * (2 ^ k - 1).factorial := by
    have he : 2 ^ k = (2 ^ k - 1) + 1 := by have := pow_pos (by norm_num : 0 < 2) k; omega
    nth_rw 1 [he]
    rw [Nat.factorial_succ, ← he]
  have hf2 : j.factorial = j * (j - 1).factorial := by
    have he : j = (j - 1) + 1 := by omega
    nth_rw 1 [he]
    rw [Nat.factorial_succ, ← he]
  have hmul : Nat.choose (2 ^ k) j * j * ((j - 1).factorial * (2 ^ k - j).factorial) =
      2 ^ k * Nat.choose (2 ^ k - 1) (j - 1) * ((j - 1).factorial * (2 ^ k - j).factorial) := by
    calc
      Nat.choose (2 ^ k) j * j * ((j - 1).factorial * (2 ^ k - j).factorial)
          = Nat.choose (2 ^ k) j * j.factorial * (2 ^ k - j).factorial := by rw [hf2]; ring
      _ = (2 ^ k).factorial := h1
      _ = 2 ^ k * (2 ^ k - 1).factorial := hf1
      _ = 2 ^ k * (Nat.choose (2 ^ k - 1) (j - 1) * (j - 1).factorial * (2 ^ k - j).factorial) := by
            rw [h2]
      _ = 2 ^ k * Nat.choose (2 ^ k - 1) (j - 1) * ((j - 1).factorial * (2 ^ k - j).factorial) := by
            ring
  have h := Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
  have hposj : 0 < j := by omega
  have hposc : 0 < Nat.choose (2 ^ k) j := Nat.choose_pos (by omega)
  have hposc' : 0 < Nat.choose (2 ^ k - 1) (j - 1) := Nat.choose_pos (by omega)
  have hvj : padicValNat 2 j < k := by
    by_contra hge
    push_neg at hge
    have hd : 2 ^ k ∣ j := (padicValNat_dvd_iff_le (p := 2) hposj.ne').mpr hge
    have := Nat.le_of_dvd hposj hd
    omega
  have hv := congrArg (padicValNat 2) h
  rw [padicValNat.mul hposc.ne' hposj.ne',
      padicValNat.mul (by positivity : (2 ^ k : ℕ) ≠ 0) hposc'.ne',
      padicValNat.prime_pow] at hv
  have hvc : 1 ≤ padicValNat 2 (Nat.choose (2 ^ k) j) := by omega
  exact (padicValNat_dvd_iff_le (p := 2) hposc.ne').mpr (by simpa using hvc)

private lemma padicValNat_choose_two_pow_mid {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 2 (Nat.choose (2 ^ k) (2 ^ (k - 1))) = 1 := by
  have hn : 2 * 2 ^ (k - 1) = 2 ^ k := by
    have : k - 1 + 1 = k := by omega
    rw [← pow_succ', this]
  rw [← hn]
  have hlog : Nat.log 2 (2 * 2 ^ (k - 1)) = k := by
    rw [hn, Nat.log_pow (by norm_num : 1 < 2)]
  rw [padicValNat_choose_two_mul Nat.prime_two (n := 2 ^ (k - 1)) (b := k + 1) (by omega)]
  have hmem : k ∈ Ico 1 (k + 1) := by simp only [mem_Ico]; omega
  rw [Finset.sum_eq_single k]
  · rw [hn, Nat.div_self (pow_pos (by norm_num) k)]
    have hlt : 2 ^ (k - 1) < 2 ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt hlt]
  · intro i hi hne
    simp only [mem_Ico] at hi
    have hik : i ≤ k - 1 := by omega
    have hdiv1 : 2 ^ (k - 1) / 2 ^ i = 2 ^ (k - 1 - i) := by
      have h : 2 ^ (k - 1) = 2 ^ i * 2 ^ (k - 1 - i) := by rw [← pow_add]; congr 1; omega
      rw [h, Nat.mul_div_right _ (pow_pos (by norm_num) i)]
    have hdiv2 : 2 * 2 ^ (k - 1) / 2 ^ i = 2 * 2 ^ (k - 1 - i) := by
      have h : 2 * 2 ^ (k - 1) = 2 ^ i * (2 * 2 ^ (k - 1 - i)) := by
        rw [← mul_assoc, mul_comm (2 ^ i) 2, mul_assoc, ← pow_add]; congr 2; omega
      rw [h, Nat.mul_div_right _ (pow_pos (by norm_num) i)]
    rw [hdiv1, hdiv2]; omega
  · intro habs; exact absurd hmem habs

private lemma choose_two_pow_mod_four {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose (2 * 2 ^ k - 1) (2 ^ k - 1) ≡ 3 [MOD 4] := by
  by_cases hk1 : k = 1
  · subst hk1; decide
  set n := 2 ^ k
  set h := 2 ^ (k - 1)
  have hnh : 2 * h = n := by
    have : k - 1 + 1 = k := by omega
    simp only [n, h, ← pow_succ', this]
  have hh2 : 2 ≤ h := by
    have : 1 ≤ k - 1 := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) this
  have hvan : Nat.choose (2 * n) n = ∑ j ∈ range (n + 1), Nat.choose n j ^ 2 := by
    have hsum := Nat.add_choose_eq n n n
    rw [show n + n = 2 * n by omega] at hsum
    have hsimp : ∑ ij ∈ antidiagonal n, Nat.choose n ij.1 * Nat.choose n ij.2 =
        ∑ j ∈ range (n + 1), Nat.choose n j ^ 2 := by
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose n a * Nat.choose n b)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Nat.choose_symm (by omega : j ≤ n), sq]
    simpa [hsimp] using hsum
  have hsplit : ∑ j ∈ range (n + 1), Nat.choose n j ^ 2 =
      2 + Nat.choose n h ^ 2 + 2 * ∑ j ∈ Ico 1 h, Nat.choose n j ^ 2 := by
    have h1 : range (n + 1) = insert 0 (insert n (insert h (Ico 1 h ∪ Ico (h + 1) n))) := by
      ext j
      simp only [mem_range, mem_insert, mem_union, mem_Ico]
      omega
    rw [h1]
    rw [Finset.sum_insert (by simp only [mem_insert, mem_union, mem_Ico]; omega)]
    rw [Finset.sum_insert (by simp only [mem_insert, mem_union, mem_Ico]; omega)]
    rw [Finset.sum_insert (by simp only [mem_union, mem_Ico]; omega)]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [mem_Ico] at hj1 hj2; omega)]
    have hsym : ∑ j ∈ Ico (h + 1) n, Nat.choose n j ^ 2 = ∑ j ∈ Ico 1 h, Nat.choose n j ^ 2 := by
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; simp only [mem_Ico] at hj1 hj2; omega
      · intro j hj
        refine ⟨n - j, by simp only [mem_Ico] at hj ⊢; omega, by simp only [mem_Ico] at hj; omega⟩
      · intro j hj
        simp only [mem_Ico] at hj
        rw [Nat.choose_symm (by omega : j ≤ n)]
    rw [hsym, Nat.choose_zero_right, Nat.choose_self]
    ring
  have hpair_mod : 2 * ∑ j ∈ Ico 1 h, Nat.choose n j ^ 2 ≡ 0 [MOD 8] := by
    have h4 : 4 ∣ ∑ j ∈ Ico 1 h, Nat.choose n j ^ 2 := by
      refine Finset.dvd_sum fun j hj => ?_
      simp only [mem_Ico] at hj
      have hd := two_dvd_choose_two_pow (k := k) (j := j) hj.1 (by omega)
      rcases hd with ⟨q, hq⟩
      exact ⟨q ^ 2, by rw [hq]; ring⟩
    rcases h4 with ⟨q, hq⟩
    rw [hq, Nat.ModEq]
    omega
  have hmid_mod : Nat.choose n h ^ 2 ≡ 4 [MOD 8] := by
    have hv : padicValNat 2 (Nat.choose n h) = 1 := padicValNat_choose_two_pow_mid (by omega)
    have hpos : 0 < Nat.choose n h := Nat.choose_pos (by omega)
    have hd2 : 2 ∣ Nat.choose n h := by
      have hd : 2 ^ 1 ∣ Nat.choose n h :=
        (padicValNat_dvd_iff_le (p := 2) hpos.ne').mpr (by rw [hv])
      simpa using hd
    have hnd4 : ¬ 4 ∣ Nat.choose n h := by
      intro hd4
      have hd : 2 ^ 2 ∣ Nat.choose n h := by simpa using hd4
      have hle : 2 ≤ padicValNat 2 (Nat.choose n h) :=
        (padicValNat_dvd_iff_le (p := 2) hpos.ne').mp hd
      omega
    rcases hd2 with ⟨q, hq⟩
    have hqodd : q % 2 = 1 := by
      by_contra hne
      have h2q : 2 ∣ q := by omega
      rcases h2q with ⟨t, ht⟩
      exact hnd4 ⟨t, by rw [hq, ht]; ring⟩
    rw [hq, Nat.ModEq]
    have hq2 : (q * q) % 2 = 1 := by
      rw [Nat.mul_mod, hqodd]
    have : (2 * q) ^ 2 = 4 * (q * q) := by ring
    rw [this]
    omega
  have hmod8 : Nat.choose (2 * n) n ≡ 6 [MOD 8] := by
    rw [hvan, hsplit]
    have := Nat.ModEq.add (Nat.ModEq.add (Nat.ModEq.refl 2) hmid_mod) hpair_mod
    simpa [Nat.ModEq] using this
  rw [choose_two_mul_eq_two_mul (by omega : 1 ≤ n)] at hmod8
  change 2 * Nat.choose (2 * n - 1) (n - 1) % 8 = 6 % 8 at hmod8
  change Nat.choose (2 * n - 1) (n - 1) % 4 = 3 % 4
  omega

private lemma no_even_solution {n : ℕ} (hn : 1 < n) (heven : 2 ∣ n)
    (hcong : Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 3]) : False := by
  by_cases hpow : n = 2 ^ n.factorization 2
  · have hk : 1 ≤ n.factorization 2 := by
      exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) heven
    have h3 : Nat.choose (2 * n - 1) (n - 1) ≡ 3 [MOD 4] := by
      rw [hpow]; exact choose_two_pow_mod_four hk
    have h4dvd : 4 ∣ n ^ 3 := by
      rcases heven with ⟨q, hq⟩
      exact ⟨2 * q ^ 3, by rw [hq]; ring⟩
    have h1 : Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD 4] := hcong.of_dvd h4dvd
    have h13 := h1.symm.trans h3
    norm_num [Nat.ModEq] at h13
  · have hd2 : 2 ∣ Nat.choose (2 * n - 1) (n - 1) := even_not_pow_two_dvd_choose hn heven hpow
    have h2dvd : 2 ∣ n ^ 3 := dvd_trans heven (dvd_pow_self n (by norm_num))
    have h1 : Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD 2] := hcong.of_dvd h2dvd
    rw [Nat.ModEq] at h1
    omega

private lemma odd_base_digit_lt_half {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hp2 : p ≠ 2) (hcong : Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 3]) (k : ℕ) :
    2 * ((n / p ^ k) % p) < p := by
  by_contra hge
  push_neg at hge
  haveI : Fact p.Prime := ⟨hp⟩
  set d := (n / p ^ k) % p
  set b := Nat.log p (2 * n) + 1
  have hpkpos : 0 < p ^ k := pow_pos hp.pos k
  have hdpk : d * p ^ k ≤ n := by
    have h1 : d ≤ n / p ^ k := Nat.mod_le _ _
    exact (Nat.le_div_iff_mul_le hpkpos).mp h1
  have hpowk1 : p ^ (k + 1) ≤ 2 * n := by
    calc
      p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
      _ ≤ 2 * d * p ^ k := Nat.mul_le_mul_right _ hge
      _ = 2 * (d * p ^ k) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hdpk
  have hmem : k + 1 ∈ Ico 1 b := by
    have hlog : k + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpowk1
    simp only [mem_Ico, b]; omega
  have hterm : 1 ≤ 2 * n / p ^ (k + 1) - 2 * (n / p ^ (k + 1)) := by
    set q := n / p ^ (k + 1)
    have hqeq : n / p ^ k = p * q + d := by
      have hdiv : (n / p ^ k) / p = q := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hdm := Nat.div_add_mod (n / p ^ k) p
      rw [hdiv] at hdm
      exact hdm.symm
    have hge_q : (2 * q + 1) * p ^ (k + 1) ≤ 2 * n := by
      have h1 : (p * q + d) * p ^ k ≤ n := by
        rw [← hqeq]; exact Nat.div_mul_le_self n (p ^ k)
      calc
        (2 * q + 1) * p ^ (k + 1) = (2 * p * q + p) * p ^ k := by rw [pow_succ']; ring
        _ ≤ (2 * p * q + 2 * d) * p ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((p * q + d) * p ^ k) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 h1
    have hdiv_ge : 2 * q + 1 ≤ 2 * n / p ^ (k + 1) :=
      (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr hge_q
    omega
  have hval := padicValNat_choose_two_mul hp (n := n) (b := b) (by omega)
  have hge1 : 1 ≤ padicValNat p (Nat.choose (2 * n) n) := by
    rw [hval]
    calc
      1 ≤ 2 * n / p ^ (k + 1) - 2 * (n / p ^ (k + 1)) := hterm
      _ ≤ ∑ i ∈ Ico 1 b, (2 * n / p ^ i - 2 * (n / p ^ i)) :=
            Finset.single_le_sum (f := fun i => 2 * n / p ^ i - 2 * (n / p ^ i))
              (fun _ _ => Nat.zero_le _) hmem
  have hdvd : p ∣ Nat.choose (2 * n) n := by
    have := (padicValNat_dvd_iff_le (p := p) (Nat.choose_pos (by omega : n ≤ 2 * n)).ne').mpr hge1
    simpa using this
  rw [choose_two_mul_eq_two_mul (by omega : 1 ≤ n)] at hdvd
  have hcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hpdvd : p ∣ Nat.choose (2 * n - 1) (n - 1) := hcop.dvd_of_dvd_mul_left hdvd
  have hmod1 : Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD p] :=
    hcong.of_dvd (dvd_trans hpn (dvd_pow_self n (by norm_num)))
  have hmod0 : Nat.choose (2 * n - 1) (n - 1) ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpdvd
  have h01 := hmod0.symm.trans hmod1
  rw [Nat.ModEq] at h01
  have hlt1 : 1 < p := hp.one_lt
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hlt1] at h01
  omega

private lemma choose_mul_prod_Ico {n : ℕ} (hn : 1 ≤ n) :
    Nat.choose (2 * n - 1) (n - 1) * ∏ j ∈ Ico 1 n, j = ∏ j ∈ Ico 1 n, (2 * n - j) := by
  have h1 : ∏ j ∈ Ico 1 n, j = (n - 1).factorial := by
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      · have hsplit : Ico 1 (k + 1) = insert k (Ico 1 k) := by
          ext j; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit, Finset.prod_insert (by simp only [mem_Ico]; omega), ih (by omega)]
        rw [show k + 1 - 1 = k by omega]
        cases k with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
  have h2 : (∏ j ∈ Ico 1 n, (2 * n - j)) * n.factorial = (2 * n - 1).factorial := by
    have hbij : ∏ j ∈ Ico 1 n, (2 * n - j) = ∏ j ∈ Ico (n + 1) (2 * n), j := by
      refine Finset.prod_bij (fun j _ => 2 * n - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq; simp only [mem_Ico] at hj1 hj2; omega
      · intro j hj
        refine ⟨2 * n - j, by simp only [mem_Ico] at hj ⊢; omega, by simp only [mem_Ico] at hj; omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hcat : ∀ a b : ℕ, a ≤ b → (∏ j ∈ Ico (a + 1) (b + 1), j) * a.factorial = b.factorial := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Ico (a + 1) (k + 1 + 1) = insert (k + 1) (Ico (a + 1) (k + 1)) := by
          ext j; simp only [mem_Ico, mem_insert]; omega
        rw [hsplit, Finset.prod_insert (by simp only [mem_Ico]; omega), mul_assoc, ih,
            Nat.factorial_succ]
    have := hcat n (2 * n - 1) (by omega)
    have h2n : 2 * n - 1 + 1 = 2 * n := by omega
    rw [h2n] at this
    exact this
  have hfac := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n - 1 by omega)
  have hsub : 2 * n - 1 - (n - 1) = n := by omega
  rw [hsub, ← h1, ← h2] at hfac
  have hre : (Nat.choose (2 * n - 1) (n - 1) * ∏ j ∈ Ico 1 n, j) * n.factorial =
      (∏ j ∈ Ico 1 n, (2 * n - j)) * n.factorial := by
    calc
      (Nat.choose (2 * n - 1) (n - 1) * ∏ j ∈ Ico 1 n, j) * n.factorial
          = Nat.choose (2 * n - 1) (n - 1) * (∏ j ∈ Ico 1 n, j) * n.factorial := by ring
      _ = (∏ j ∈ Ico 1 n, (2 * n - j)) * n.factorial := hfac
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) hre

private lemma prime_step_cong {n p : ℕ} (hodd : Odd n) (hp : p.Prime) (hpn : p ∣ n) :
    Nat.choose (2 * n - 1) (n - 1) ≡
      Nat.choose (2 * (n / p) - 1) (n / p - 1) [MOD p ^ (2 * n.factorization p)] := by
  set m := n / p
  have hnm : p * m = n := Nat.mul_div_cancel' hpn
  have hmpos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.mul_zero] at hnm
    rcases hodd with ⟨t, ht⟩; omega
  have hnpos : 1 ≤ n := by
    have := hp.pos; nlinarith
  set S := (Ico 1 n).filter (fun j => ¬ p ∣ j)
  set T := (Ico 1 n).filter (fun j => p ∣ j)
  have hsplit_d : ∏ j ∈ Ico 1 n, j = (∏ j ∈ T, j) * (∏ j ∈ S, j) := by
    exact (Finset.prod_filter_mul_prod_filter_not (Ico 1 n) (fun j => p ∣ j) id).symm
  have hsplit_n : ∏ j ∈ Ico 1 n, (2 * n - j) =
      (∏ j ∈ T, (2 * n - j)) * (∏ j ∈ S, (2 * n - j)) := by
    exact (Finset.prod_filter_mul_prod_filter_not (Ico 1 n) (fun j => p ∣ j) (fun j => 2 * n - j)).symm
  have hTd : ∏ j ∈ T, j = p ^ (m - 1) * ∏ i ∈ Ico 1 m, i := by
    have hbij : ∏ j ∈ T, j = ∏ i ∈ Ico 1 m, (p * i) := by
      refine (Finset.prod_bij (fun i _ => p * i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [T, mem_filter, mem_Ico] at hi ⊢
        refine ⟨⟨?_, ?_⟩, dvd_mul_right p i⟩
        · have := hp.pos; nlinarith
        · nlinarith
      · intro i1 _ i2 _ heq; exact Nat.eq_of_mul_eq_mul_left hp.pos heq
      · intro j hj
        simp only [T, mem_filter, mem_Ico] at hj
        rcases hj.2 with ⟨i, rfl⟩
        exact ⟨i, by simp only [mem_Ico]; exact ⟨by nlinarith, by nlinarith⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Ico 1 m).card = m - 1 := by simp [Nat.card_Ico]
    rw [hcard]
  have hTn : ∏ j ∈ T, (2 * n - j) = p ^ (m - 1) * ∏ i ∈ Ico 1 m, (2 * m - i) := by
    have hbij : ∏ j ∈ T, (2 * n - j) = ∏ i ∈ Ico 1 m, (p * (2 * m - i)) := by
      refine (Finset.prod_bij (fun i _ => p * i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [T, mem_filter, mem_Ico] at hi ⊢
        refine ⟨⟨?_, ?_⟩, dvd_mul_right p i⟩
        · have := hp.pos; nlinarith
        · nlinarith
      · intro i1 _ i2 _ heq; exact Nat.eq_of_mul_eq_mul_left hp.pos heq
      · intro j hj
        simp only [T, mem_filter, mem_Ico] at hj
        rcases hj.2 with ⟨i, rfl⟩
        exact ⟨i, by simp only [mem_Ico]; exact ⟨by nlinarith, by nlinarith⟩, rfl⟩
      · intro i hi
        simp only [mem_Ico] at hi
        rw [← hnm, Nat.mul_sub_left_distrib]
        ring_nf
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Ico 1 m).card = m - 1 := by simp [Nat.card_Ico]
    rw [hcard]
  have hrel : Nat.choose (2 * n - 1) (n - 1) * (∏ j ∈ S, j) =
      Nat.choose (2 * m - 1) (m - 1) * (∏ j ∈ S, (2 * n - j)) := by
    have hcn := choose_mul_prod_Ico hnpos
    have hcm := choose_mul_prod_Ico hmpos
    rw [hsplit_d, hsplit_n, hTd, hTn, ← hcm] at hcn
    set C := p ^ (m - 1) * ∏ i ∈ Ico 1 m, i
    have hCpos : 0 < C := by
      refine Nat.mul_pos (pow_pos hp.pos _) ?_
      exact Finset.prod_pos fun i hi => by simp only [mem_Ico] at hi; omega
    have hrew : (Nat.choose (2 * n - 1) (n - 1) * ∏ j ∈ S, j) * C =
        (Nat.choose (2 * m - 1) (m - 1) * ∏ j ∈ S, (2 * n - j)) * C := by
      calc
        (Nat.choose (2 * n - 1) (n - 1) * ∏ j ∈ S, j) * C
            = Nat.choose (2 * n - 1) (n - 1) * (C * ∏ j ∈ S, j) := by ring
        _ = (p ^ (m - 1) * (Nat.choose (2 * m - 1) (m - 1) * ∏ i ∈ Ico 1 m, i)) *
              ∏ j ∈ S, (2 * n - j) := hcn
        _ = (Nat.choose (2 * m - 1) (m - 1) * ∏ j ∈ S, (2 * n - j)) * C := by ring
    exact Nat.eq_of_mul_eq_mul_right hCpos hrew
  set h := n / 2
  have hn2h : n = 2 * h + 1 := by rcases hodd with ⟨t, ht⟩; omega
  set S1 := S.filter (fun j => j ≤ h)
  set S2 := S.filter (fun j => ¬ j ≤ h)
  have hpart : S = S1 ∪ S2 := (Finset.filter_union_filter_not_eq (fun j => j ≤ h) S).symm
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun j hj1 hj2 => by
    simp only [S1, S2, mem_filter] at hj1 hj2
    exact hj2.2 hj1.2
  have hpair_eq : ∀ {f : ℕ → ℕ},
      ∏ j ∈ S, f j = ∏ j ∈ S1, (f j * f (n - j)) := by
    intro f
    rw [hpart, Finset.prod_union hdisj]
    have hbij : ∏ j ∈ S2, f j = ∏ j ∈ S1, f (n - j) := by
      refine (Finset.prod_bij (fun j _ => n - j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [S1, S2, S, mem_filter, mem_Ico] at hj ⊢
        refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro hd
        have : p ∣ j := by
          have := Nat.dvd_sub hpn hd
          have hsub : n - (n - j) = j := by omega
          rwa [hsub] at this
        exact hj.1.2 this
      · intro j1 hj1 j2 hj2 heq
        simp only [S1, S, mem_filter, mem_Ico] at hj1 hj2; omega
      · intro j hj
        simp only [S1, S2, S, mem_filter, mem_Ico] at hj ⊢
        refine ⟨n - j, ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩, by omega⟩
        intro hd
        have : p ∣ j := by
          have := Nat.dvd_sub hpn hd
          have hsub : n - (n - j) = j := by omega
          rwa [hsub] at this
        exact hj.1.2 this
      · intro _ _; rfl
    rw [hbij, ← Finset.prod_mul_distrib]
  have hmod_pair : ∏ j ∈ S, (2 * n - j) ≡ ∏ j ∈ S, j [MOD n ^ 2] := by
    rw [hpair_eq, hpair_eq]
    have hprod : ∀ s : Finset ℕ,
        (∀ j ∈ s, (2 * n - j) * (2 * n - (n - j)) ≡ j * (n - j) [MOD n ^ 2]) →
        ∏ j ∈ s, ((2 * n - j) * (2 * n - (n - j))) ≡ ∏ j ∈ s, (j * (n - j)) [MOD n ^ 2] := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [Nat.ModEq]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (hs a (mem_insert_self a s)).mul (ih fun j hj => hs j (mem_insert_of_mem hj))
    refine hprod S1 fun j hj => ?_
    simp only [S1, S, mem_filter, mem_Ico] at hj
    have hjn : j ≤ n := by omega
    have h2 : 2 * n - (n - j) = n + j := by omega
    rw [h2]
    have hident : (2 * n - j) * (n + j) = j * (n - j) + n ^ 2 * 2 := by
      zify [hjn, show j ≤ 2 * n by omega]; ring
    rw [hident, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hpowdvd : p ^ (2 * n.factorization p) ∣ n ^ 2 := by
    rw [Nat.mul_comm 2, pow_mul]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 2
  have hmod_p : ∏ j ∈ S, (2 * n - j) ≡ ∏ j ∈ S, j [MOD p ^ (2 * n.factorization p)] :=
    hmod_pair.of_dvd hpowdvd
  have hcong_mul : Nat.choose (2 * n - 1) (n - 1) * (∏ j ∈ S, j) ≡
      Nat.choose (2 * m - 1) (m - 1) * (∏ j ∈ S, j) [MOD p ^ (2 * n.factorization p)] := by
    rw [hrel]
    exact (Nat.ModEq.refl _).mul hmod_p
  have hcop : Nat.Coprime (p ^ (2 * n.factorization p)) (∏ j ∈ S, j) := by
    refine Nat.Coprime.pow_left _ ?_
    refine Nat.Coprime.prod_right fun j hj => ?_
    simp only [S, mem_filter] at hj
    exact (hp.coprime_iff_not_dvd).mpr hj.2
  exact Nat.ModEq.cancel_right_of_coprime hcop hcong_mul

private lemma prime_pow_cong_mod_p4 {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    Nat.choose (2 * p ^ k - 1) (p ^ k - 1) ≡ Nat.choose (2 * p - 1) (p - 1) [MOD p ^ 4] := by
  induction k, hk using Nat.le_induction with
  | base => simp [Nat.ModEq]
  | succ k hk ih =>
    have hodd : Odd (p ^ (k + 1)) := Odd.pow (hp.odd_of_ne_two hp2)
    have hstep := prime_step_cong hodd hp (dvd_pow_self p (by omega))
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hdiv, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hstep
    have hdvd4 : p ^ 4 ∣ p ^ (2 * (k + 1)) := pow_dvd_pow p (by omega)
    exact (hstep.of_dvd hdvd4).trans ih

/-- `H1`: No composite prime power of a Wolstenholme prime satisfies the congruence. -/
def H1 : Prop :=
  ∀ (p k : ℕ), p.Prime → 5 ≤ p → 2 ≤ k →
    Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 4] →
    ¬ Nat.choose (2 * p ^ k - 1) (p ^ k - 1) ≡ 1 [MOD (p ^ k) ^ 3]

/-- `H2`: No odd composite with at least two distinct prime factors satisfying the prime-quotient
congruence and the base-`p` half-digit bound at every prime factor satisfies the congruence. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      Nat.choose (2 * (n / p) - 1) (n / p - 1) ≡ 1 [MOD p ^ (2 * n.factorization p)] ∧
      (∀ k : ℕ, 2 * ((n / p ^ k) % p) < p)) →
    ¬ Nat.choose (2 * n - 1) (n - 1) ≡ 1 [MOD n ^ 3]

theorem main :
    H1 → H2 →
    type_of% @OMA.S_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2.main := by
  intro h1 h2 n hn1 hcong
  have hodd : Odd n := by
    rcases Nat.even_or_odd n with he | ho
    · exact absurd (no_even_solution hn1 (even_iff_two_dvd.mp he) hcong) id
    · exact ho
  by_contra hnp
  have hdiv : ∀ p : ℕ, p.Prime → p ∣ n →
      Nat.choose (2 * (n / p) - 1) (n / p - 1) ≡ 1 [MOD p ^ (2 * n.factorization p)] ∧
      (∀ k : ℕ, 2 * ((n / p ^ k) % p) < p) := by
    intro p hp hpn
    have hp2 : p ≠ 2 := by
      intro h2eq; subst h2eq
      rcases hodd with ⟨t, ht⟩
      omega
    refine ⟨?_, odd_base_digit_lt_half hn1 hp hpn hp2 hcong⟩
    have hstep := prime_step_cong hodd hp hpn
    have hpdvd : p ^ (2 * n.factorization p) ∣ n ^ 3 := by
      have ha : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
      calc
        p ^ (2 * n.factorization p) ∣ p ^ (3 * n.factorization p) :=
          pow_dvd_pow p (by omega)
        _ = (p ^ n.factorization p) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
        _ ∣ n ^ 3 := pow_dvd_pow_of_dvd ha 3
    exact hstep.symm.trans (hcong.of_dvd hpdvd)
  by_cases htwo : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n
  · exact h2 n hn1 hnp hodd htwo hdiv hcong
  · push_neg at htwo
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hp2 : p ≠ 2 := by
      intro h2eq
      rw [h2eq] at hpn
      rcases hodd with ⟨t, ht⟩
      omega
    have heq_pow : n = p ^ n.factorization p := by
      have hfac : ∀ q ∈ n.primeFactors, q = p := by
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        by_contra hne
        exact htwo q p hq.1 hp hne hq.2.1 hpn
      have hprod := Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)
      have hpf : n.primeFactors = {p} := by
        ext q
        simp only [mem_singleton]
        exact ⟨hfac q, fun h => by subst h; exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩⟩
      rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at hprod
      exact hprod.symm
    set k := n.factorization p
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k = 0 ∨ k = 1 := by omega
      rcases this with h0 | h1eq
      · rw [heq_pow, h0, pow_zero] at hn1; omega
      · rw [heq_pow, h1eq, pow_one] at hnp; exact hnp hp
    have hp4 : Nat.choose (2 * p - 1) (p - 1) ≡ 1 [MOD p ^ 4] := by
      have hpc := prime_pow_cong_mod_p4 hp hp2 (by omega : 1 ≤ k)
      have hdvd4 : p ^ 4 ∣ n ^ 3 := by
        rw [heq_pow, ← pow_mul]
        exact pow_dvd_pow p (by omega)
      have hcong' : Nat.choose (2 * p ^ k - 1) (p ^ k - 1) ≡ 1 [MOD n ^ 3] := by
        rwa [← heq_pow]
      exact hpc.symm.trans (hcong'.of_dvd hdvd4)
    by_cases hp3 : p = 3
    · rw [hp3] at hp4
      have h52 : Nat.choose 5 2 = 10 := by decide
      rw [Nat.ModEq, show 2 * 3 - 1 = 5 by omega, show 3 - 1 = 2 by omega, h52] at hp4
      omega
    · have hp5 : 5 ≤ p := by
        have h2lt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
        have h4 : p ≠ 4 := by intro h4; rw [h4] at hp; norm_num at hp
        omega
      exact h1 p k hp hp5 hk2 hp4 (by rwa [← heq_pow])

end OMA.R_wp_does_the_converse_of_wolstenholme_s_theorem_hold_for_all_natural_numbers_c2_R1
