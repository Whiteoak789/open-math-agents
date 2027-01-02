import OMAReductions.R_oeis_a234516_R1
import Mathlib

-- Proof of oeis-a234516.R1.H1:
-- (1) alpha(m) is irrational for every composite m >= 2 (via sigma_1(c^q) < c * c^q).
-- (2) For composite m = c^u < n = c^v with n > 512, alpha(m) > alpha(n)
--     (via the exact product formula and Bernoulli lower bound on the smallest prime factor).

namespace OMA.OeisA234516H1

open OMA.S_oeis_a234516 ArithmeticFunction Finset

private lemma prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Nat.support_factorization, Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn

private lemma mul_sigma_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpow2 : p ^ (k + 1 + 1) = p * p ^ (k + 1) := pow_succ' p (k + 1)
    have hmul : (p - 1) * p ^ (k + 1) = p ^ (k + 1 + 1) - p ^ (k + 1) := by
      rw [Nat.sub_mul, one_mul, hpow2]
    rw [hmul]
    have hle : p ^ (k + 1) ≤ p ^ (k + 1 + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega

private lemma sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p ^ k) < p * p ^ k := by
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h := mul_sigma_prime_pow hp k
  have h1 : (p - 1) * sigma 1 (p ^ k) < p ^ (k + 1) := by
    rw [h]
    exact Nat.sub_lt (Nat.pow_pos hp.pos) Nat.one_pos
  have h2 : p ^ (k + 1) ≤ (p - 1) * (p * p ^ k) := by
    rw [← pow_succ']
    exact Nat.le_mul_of_pos_left _ hp1
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)

private lemma sigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  conv_lhs => rw [← prod_primeFactors_pow hn]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_prod
    (fun p => p ^ n.factorization p) n.primeFactors (fun p hp q hq hpq =>
      Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq))

private lemma sigma_pow_lt {c q : ℕ} (hc : 2 ≤ c) (hq : 1 ≤ q) :
    sigma 1 (c ^ q) < c * c ^ q := by
  have hc0 : c ≠ 0 := by omega
  have hcq0 : c ^ q ≠ 0 := pow_ne_zero q hc0
  rw [sigma_eq_prod_primeFactors hcq0, Nat.primeFactors_pow c (by omega)]
  have hne : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hlt : ∏ p ∈ c.primeFactors, sigma 1 (p ^ (c ^ q).factorization p) <
      ∏ p ∈ c.primeFactors, (p * p ^ (c ^ q).factorization p) := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro p hp
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)⟩
    · intro p hp
      exact sigma_prime_pow_lt (Nat.prime_of_mem_primeFactors hp) _
    · exact hne
  have hle : ∏ p ∈ c.primeFactors, (p * p ^ (c ^ q).factorization p) ≤ c * c ^ q := by
    rw [Finset.prod_mul_distrib]
    apply Nat.mul_le_mul
    · have h1 : ∏ p ∈ c.primeFactors, p ≤ ∏ p ∈ c.primeFactors, p ^ c.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hpos : 1 ≤ c.factorization p :=
          (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) hc0).mp
            (Nat.dvd_of_mem_primeFactors hp)
        exact Nat.le_self_pow (by omega) p
      rw [prod_primeFactors_pow hc0] at h1
      exact h1
    · have h3 := prod_primeFactors_pow hcq0
      rw [Nat.primeFactors_pow c (by omega)] at h3
      exact h3.le
  exact lt_of_lt_of_le hlt hle

private lemma exists_common_root {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v) (heq : a ^ v = b ^ u) :
    ∃ c : ℕ, a = c ^ u ∧ b = c ^ v := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hpf : a.primeFactors = b.primeFactors := by
    have h1 := congrArg Nat.primeFactors heq
    rw [Nat.primeFactors_pow a hv.ne', Nat.primeFactors_pow b hu.ne'] at h1
    exact h1
  have hfac : ∀ p : ℕ, v * a.factorization p = u * b.factorization p := by
    intro p
    have h1 := congrArg (fun x => x.factorization p) heq
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
    exact h1
  let c : ℕ := ∏ p ∈ a.primeFactors, p ^ (a.factorization p / u)
  refine ⟨c, ?_, ?_⟩
  · dsimp only [c]
    rw [← Finset.prod_pow]
    conv_lhs => rw [← prod_primeFactors_pow ha0]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul]
    congr 1
    have hdvd : u ∣ a.factorization p :=
      hcop.dvd_of_dvd_mul_left ⟨b.factorization p, hfac p⟩
    exact (Nat.div_mul_cancel hdvd).symm
  · dsimp only [c]
    rw [← Finset.prod_pow, hpf]
    conv_lhs => rw [← prod_primeFactors_pow hb0]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul]
    congr 1
    have hdvd_a : u ∣ a.factorization p :=
      hcop.dvd_of_dvd_mul_left ⟨b.factorization p, hfac p⟩
    have hdvd_b : v ∣ b.factorization p :=
      hcop.symm.dvd_of_dvd_mul_left ⟨a.factorization p, (hfac p).symm⟩
    have hdiv_eq : a.factorization p / u = b.factorization p / v := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hu hv)
      calc (u * v) * (a.factorization p / u)
          = v * (a.factorization p / u * u) := by ring
        _ = v * a.factorization p := by rw [Nat.div_mul_cancel hdvd_a]
        _ = u * b.factorization p := hfac p
        _ = u * (b.factorization p / v * v) := by rw [Nat.div_mul_cancel hdvd_b]
        _ = (u * v) * (b.factorization p / v) := by ring
    rw [hdiv_eq, Nat.div_mul_cancel hdvd_b]

private lemma sigma_gt_succ_of_composite {m : ℕ} (hm : 2 ≤ m) (hmp : ¬ m.Prime) :
    m + 1 < sigma 1 m := by
  obtain ⟨d, hd_dvd, hd1, hdm⟩ : ∃ d, d ∣ m ∧ 1 < d ∧ d < m := by
    refine ⟨m.minFac, Nat.minFac_dvd m, (Nat.minFac_prime (by omega)).one_lt, ?_⟩
    have hle : m.minFac ≤ m := Nat.minFac_le (by omega)
    by_contra h
    have heq : m.minFac = m := by omega
    exact hmp (heq ▸ Nat.minFac_prime (by omega))
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hsum : ∑ x ∈ ({1, d, m} : Finset ℕ), x ≤ ∑ x ∈ m.divisors, x :=
    Finset.sum_le_sum_of_subset hsub
  have hnot1 : (1 : ℕ) ∉ ({d, m} : Finset ℕ) := by simp; omega
  have hnot2 : d ∉ ({m} : Finset ℕ) := by simp; omega
  have hcard : ∑ x ∈ ({1, d, m} : Finset ℕ), x = 1 + d + m := by
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    omega
  omega

private lemma alpha_pos_of_composite {m : ℕ} (hm : 2 ≤ m) (hmp : ¬ m.Prime) :
    0 < alpha m := by
  unfold alpha
  apply div_pos
  · apply Real.log_pos
    rw [one_lt_div (by positivity)]
    exact_mod_cast sigma_gt_succ_of_composite hm hmp
  · exact Real.log_pos (by exact_mod_cast (show 1 < m by omega))

private lemma irrational_alpha {m : ℕ} (hm : 2 ≤ m) (hmp : ¬ m.Prime) :
    Irrational (alpha m) := by
  intro ⟨q, hq⟩
  have hpos : 0 < alpha m := alpha_pos_of_composite hm hmp
  have hqpos : (0 : ℚ) < q := by
    have : (0 : ℝ) < (q : ℝ) := hq.symm ▸ hpos
    exact_mod_cast this
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hqpos
  let p : ℕ := q.num.toNat
  let d : ℕ := q.den
  have hp_pos : 0 < p := by omega
  have hd_pos : 0 < d := q.pos
  have hnatAbs : q.num.natAbs = p := by omega
  have hcop : Nat.Coprime p d := hnatAbs ▸ q.reduced
  have hq_real : (q : ℝ) = (p : ℝ) / (d : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hnum_pos)).symm
  have hlogm : Real.log (m : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < m by omega))).ne'
  have hsig_pos : (0 : ℝ) < (sigma 1 m : ℝ) / ((m : ℝ) + 1) := by
    have := sigma_gt_succ_of_composite hm hmp
    positivity
  have hmul_log : (d : ℝ) * Real.log ((sigma 1 m : ℝ) / ((m : ℝ) + 1)) =
      (p : ℝ) * Real.log (m : ℝ) := by
    have h1 : alpha m = (p : ℝ) / (d : ℝ) := hq.symm.trans hq_real
    unfold alpha at h1
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hlogm, hd0] at h1
    linarith
  have hpow_real : ((sigma 1 m : ℝ) / ((m : ℝ) + 1)) ^ d = (m : ℝ) ^ p := by
    have h1 := congrArg Real.exp hmul_log
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hsig_pos,
      Real.exp_log (by positivity)] at h1
    exact h1
  have hpow_nat : (sigma 1 m) ^ d = m ^ p * (m + 1) ^ d := by
    have h1 : ((sigma 1 m : ℝ) ^ d) = (m : ℝ) ^ p * ((m : ℝ) + 1) ^ d := by
      rw [div_pow] at hpow_real
      have hm1 : ((m : ℝ) + 1) ^ d ≠ 0 := by positivity
      exact (div_eq_iff hm1).mp hpow_real
    exact_mod_cast h1
  have hdvd : (m + 1) ∣ sigma 1 m := by
    rw [← Nat.pow_dvd_pow_iff hd_pos.ne']
    exact ⟨m ^ p, by rw [hpow_nat, mul_comm]⟩
  obtain ⟨r, hr⟩ := hdvd
  have hr_pow : r ^ d = m ^ p := by
    have h1 : (m + 1) ^ d * r ^ d = (m + 1) ^ d * m ^ p := by
      rw [← mul_pow, ← hr, hpow_nat, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hr_pos : 0 < r := by
    have := sigma_gt_succ_of_composite hm hmp
    nlinarith
  obtain ⟨c, hcm, hcr⟩ := exists_common_root (by omega) hr_pos hd_pos hp_pos hcop.symm hr_pow.symm
  have hc2 : 2 ≤ c := by
    by_contra h
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp [hd_pos.ne'] at hcm; omega
    · simp at hcm; omega
  have hlt := sigma_pow_lt hc2 hd_pos
  have hrc : c ≤ r := by
    rw [hcr]
    exact Nat.le_self_pow hp_pos.ne' c
  have hle_m : c * (m + 1) ≤ sigma 1 m := by
    rw [hr]
    nlinarith
  rw [← hcm] at hlt
  nlinarith

private noncomputable def Sinf (c : ℕ) : ℝ :=
  ∏ p ∈ c.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))

private lemma sigma_prime_pow_real {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (sigma 1 (p ^ k) : ℝ) / (p ^ k : ℝ) =
      ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (k + 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpk : (p : ℝ) ^ k ≠ 0 := by positivity
  have hpk1 : (p : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hnat : ((p - 1 : ℕ) : ℝ) * (sigma 1 (p ^ k) : ℝ) = ((p ^ (k + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast mul_sigma_prime_pow hp k
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)] at hnat
  push_cast at hnat
  have hpow : (p : ℝ) ^ (k + 1) = (p : ℝ) * (p : ℝ) ^ k := pow_succ' (p : ℝ) k
  field_simp [hpm1, hpk, hpk1]
  linear_combination (p : ℝ) ^ (k + 1) * hnat + ((p : ℝ) ^ (k + 1) - 1) * hpow

private lemma sigma_pow_div_eq {c u : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u) :
    (sigma 1 (c ^ u) : ℝ) / ((c ^ u : ℕ) : ℝ) =
      ∏ p ∈ c.primeFactors,
        (((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (u * c.factorization p + 1))) := by
  have hc0 : c ≠ 0 := by omega
  have hcu0 : c ^ u ≠ 0 := pow_ne_zero u hc0
  have hprod : ∏ p ∈ c.primeFactors, p ^ (c ^ u).factorization p = c ^ u := by
    have h := prod_primeFactors_pow hcu0
    rwa [Nat.primeFactors_pow c (by omega)] at h
  rw [sigma_eq_prod_primeFactors hcu0, Nat.primeFactors_pow c (by omega)]
  conv_lhs => arg 2; rw [← hprod]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hfp : (c ^ u).factorization p = u * c.factorization p := by
    simp [Nat.factorization_pow]
  rw [hfp]
  exact sigma_prime_pow_real (Nat.prime_of_mem_primeFactors hp) _

private lemma sigma_pow_div_succ_lt_Sinf {c v : ℕ} (hc : 2 ≤ c) (hv : 1 ≤ v) :
    (sigma 1 (c ^ v) : ℝ) / ((c ^ v : ℕ) + 1 : ℝ) < Sinf c := by
  have hc0 : c ≠ 0 := by omega
  have hcv_pos : (0 : ℝ) < (c ^ v : ℕ) := by positivity
  have hsig_pos : (0 : ℝ) < (sigma 1 (c ^ v) : ℝ) := by
    have : 1 ≤ sigma 1 (c ^ v) := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_divisors.mpr (pow_ne_zero v hc0))
    exact_mod_cast this
  have h1 : (sigma 1 (c ^ v) : ℝ) / ((c ^ v : ℕ) + 1 : ℝ) <
      (sigma 1 (c ^ v) : ℝ) / ((c ^ v : ℕ) : ℝ) :=
    div_lt_div_of_pos_left hsig_pos hcv_pos (by linarith)
  refine h1.trans_le ?_
  rw [sigma_pow_div_eq hc hv, Sinf]
  apply Finset.prod_le_prod
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (v * c.factorization p + 1) := one_le_pow₀ hp1.le
    have hdiv : 1 / (p : ℝ) ^ (v * c.factorization p + 1) ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
    exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (by linarith)
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hpos : (0 : ℝ) < 1 / (p : ℝ) ^ (v * c.factorization p + 1) := by positivity
    nlinarith [div_nonneg (show (0 : ℝ) ≤ p by positivity) (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]

private lemma succ_le_three_pow {u : ℕ} (hu : 1 ≤ u) : u + 1 ≤ 3 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

private lemma succ_le_two_pow {u : ℕ} (hu : 2 ≤ u) : u + 1 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

private lemma factor_ge_one {p e u : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hu : 1 ≤ u) :
    1 ≤ ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (u * e + 1)) ^ (u + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases h211 : p = 2 ∧ u * e = 1
  · rcases h211 with ⟨rfl, hue⟩
    have hu1 : u = 1 := (mul_eq_one.mp hue).1
    subst hu1
    rw [hue]
    norm_num
  · have hue_gt : u + 1 ≤ p ^ (u * e) := by
      have hue1 : 1 ≤ u * e := Nat.mul_pos hu he
      by_cases hp3 : 3 ≤ p
      · exact (succ_le_three_pow hu).trans
          ((Nat.pow_le_pow_left hp3 u).trans (Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_right u he)))
      · have hp_eq : p = 2 := by omega
        subst hp_eq
        have hue2 : 2 ≤ u * e := by omega
        by_cases hu1 : u = 1
        · subst hu1
          have : 2 ^ 2 ≤ 2 ^ (1 * e) := Nat.pow_le_pow_right (by omega) hue2
          omega
        · exact (succ_le_two_pow (by omega)).trans
            (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right u he))
    have hbern : 1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (u * e + 1) ≤
        (1 - 1 / (p : ℝ) ^ (u * e + 1)) ^ (u + 1) := by
      have hx : (-2 : ℝ) ≤ -(1 / (p : ℝ) ^ (u * e + 1)) := by
        have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (u * e + 1) := one_le_pow₀ hpr.le
        have : 1 / (p : ℝ) ^ (u * e + 1) ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
        linarith
      have hb := one_add_mul_le_pow hx (u + 1)
      rw [show (1 : ℝ) + ((u + 1 : ℕ) : ℝ) * -(1 / (p : ℝ) ^ (u * e + 1)) =
          1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (u * e + 1) by ring,
        show (1 : ℝ) + -(1 / (p : ℝ) ^ (u * e + 1)) =
          1 - 1 / (p : ℝ) ^ (u * e + 1) by ring] at hb
      exact hb
    have hstep : 1 ≤ ((p : ℝ) / ((p : ℝ) - 1)) * (1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (u * e + 1)) := by
      rw [← div_le_iff₀' (div_pos (by positivity) hpm1), one_div_div]
      have hue_r : ((u + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ (u * e) := by exact_mod_cast hue_gt
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (u * e) := by positivity
      have hpow_s : (p : ℝ) ^ (u * e + 1) = (p : ℝ) * (p : ℝ) ^ (u * e) := pow_succ' (p : ℝ) (u * e)
      rw [hpow_s]
      have hdiv : ((u + 1 : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ) ^ (u * e)) ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hfrac : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
        field_simp [(show (p : ℝ) ≠ 0 by positivity)]
      rw [hfrac]
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hbern (div_nonneg (by positivity) hpm1.le))

private lemma pow_ge_linear_of_ge_four {p u : ℕ} (hp : 2 ≤ p) (hu : 4 ≤ u) :
    (u + 1) * (p + 1) ≤ p ^ u := by
  induction u, hu using Nat.le_induction with
  | base =>
    have h1 : 2 * p ≤ p ^ 2 := by nlinarith
    have h2 : 4 * p ^ 2 ≤ p ^ 4 := by nlinarith
    nlinarith
  | succ k hk ih =>
    rw [pow_succ']
    have h1 : (k + 1 + 1) * (p + 1) ≤ 2 * ((k + 1) * (p + 1)) := by nlinarith
    have h2 : 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
    omega

private lemma single_prime_bernoulli {c u p : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u)
    (hm16 : 16 ≤ c ^ u) (hcomp : ¬ (c ^ u).Prime)
    (hp : p = c.minFac) :
    1 ≤ ((c ^ u : ℕ) / ((c ^ u : ℕ) + 1 : ℝ)) ^ (u + 1) *
      (((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (u * c.factorization p + 1)) ^ (u + 1)) := by
  have hp_prime : p.Prime := hp ▸ Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_dvd : p ∣ c := hp ▸ Nat.minFac_dvd c
  have hc0 : c ≠ 0 := by omega
  have he : 1 ≤ c.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization hp_prime hc0).mp hp_dvd
  set m := c ^ u
  set e := c.factorization p
  set k := u * e
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases h211 : p = 2 ∧ k = 1
  · rcases h211 with ⟨hp_eq, hk1⟩
    have hu1 : u = 1 := (mul_eq_one.mp hk1).1
    have he1 : e = 1 := (mul_eq_one.mp hk1).2
    have hm17 : 17 ≤ m := by
      have hm_ne : m ≠ 16 := by
        intro h16
        have hc16 : c = 16 := by simpa [m, hu1] using h16
        have hf16 : (16 : ℕ).factorization 2 = 4 := by
          have : (2 ^ 4 : ℕ).factorization 2 = 4 := by
            rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
          simpa using this
        have : e = 4 := by dsimp only [e]; rw [hc16, hp_eq]; exact hf16
        omega
      omega
    rw [hu1, hk1, hp_eq]
    have hmr : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm17
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    have h98 : ((2 : ℝ) / (2 - 1)) * (1 - 1 / (2 : ℝ) ^ 2) ^ 2 = 9 / 8 := by norm_num
    rw [h98, div_pow, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 9 / 8)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · have hkey : ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ k + (p : ℝ) / ((m : ℝ) + 1)) ≤ 1 := by
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rcases (show u = 1 ∨ u = 2 ∨ u = 3 ∨ 4 ≤ u by omega) with rfl | rfl | rfl | hu4
      · have hcm : c = m := by simp [m]
        have hp2m : p ^ 2 ≤ m := by
          rw [← hcm, hp]
          exact Nat.minFac_sq_le_self (by omega) (by rwa [hcm])
        have hk_eq : k = e := by simp [k]
        rw [hk_eq]
        rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
          by_cases h2 : p = 2
          · exact Or.inl h2
          · by_cases h3 : p = 3
            · exact Or.inr (Or.inl h3)
            · have hne4 : p ≠ 4 := fun h => by rw [h] at hp_prime; exact absurd hp_prime (by decide)
              exact Or.inr (Or.inr (by omega))) with hp_eq | hp_eq | hp5
        · have he2 : 2 ≤ e := by omega
          have hpe : (4 : ℝ) ≤ (p : ℝ) ^ e := by
            rw [hp_eq]
            have : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he2
            exact_mod_cast this
          have h1 : 1 / (p : ℝ) ^ e ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpe
          have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 2 / 17 := by
            rw [hp_eq]
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (by exact_mod_cast (show 17 ≤ m + 1 by omega))
          push_cast; linarith
        · have hm18 : 18 ≤ m := by
            have h3m : 3 ∣ m := hcm ▸ hp_eq ▸ hp_dvd
            omega
          have hpe : (3 : ℝ) ≤ (p : ℝ) ^ e := by
            rw [hp_eq]
            have : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) he
            exact_mod_cast this
          have h1 : 1 / (p : ℝ) ^ e ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hpe
          have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 3 / 19 := by
            rw [hp_eq]
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (by exact_mod_cast (show 19 ≤ m + 1 by omega))
          push_cast; linarith
        · have hpe : (5 : ℝ) ≤ (p : ℝ) ^ e := by
            have : 5 ≤ p ^ e := hp5.trans (Nat.le_self_pow (by omega) p)
            exact_mod_cast this
          have h1 : 1 / (p : ℝ) ^ e ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hpe
          have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 1 / 5 := by
            rw [div_le_div_iff₀ hm1_pos (by norm_num)]
            have hp2r : (p : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hp2m
            have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            nlinarith
          push_cast; linarith
      · have hc4 : 4 ≤ c := by
          by_contra h
          have : c ^ 2 ≤ 3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        rcases (show p = 2 ∨ p = 3 ∨ 5 ≤ p by
          by_cases h2 : p = 2
          · exact Or.inl h2
          · by_cases h3 : p = 3
            · exact Or.inr (Or.inl h3)
            · have hne4 : p ≠ 4 := fun h => by rw [h] at hp_prime; exact absurd hp_prime (by decide)
              exact Or.inr (Or.inr (by omega))) with hp_eq | hp_eq | hp5
        · by_cases he2 : 2 ≤ e
          · have hpk : (16 : ℝ) ≤ (p : ℝ) ^ k := by
              rw [hp_eq]
              have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              exact_mod_cast this
            have h1 : 1 / (p : ℝ) ^ k ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hpk
            have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 2 / 17 := by
              rw [hp_eq]
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                (by exact_mod_cast (show 17 ≤ m + 1 by omega))
            push_cast; linarith
          · have he1 : e = 1 := by omega
            have hc6 : 6 ≤ c := by
              have h2c : 2 ∣ c := hp_eq ▸ hp_dvd
              have hne4 : c ≠ 4 := by
                intro hc4'
                have hf4 : (4 : ℕ).factorization 2 = 2 := by
                  have : (2 ^ 2 : ℕ).factorization 2 = 2 := by
                    rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
                  simpa using this
                have : e = 2 := by dsimp only [e]; rw [hc4', hp_eq]; exact hf4
                omega
              omega
            have hm36 : 36 ≤ m := Nat.pow_le_pow_left hc6 2
            have hpk : (4 : ℝ) ≤ (p : ℝ) ^ k := by
              rw [hp_eq]
              have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              exact_mod_cast this
            have h1 : 1 / (p : ℝ) ^ k ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpk
            have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 2 / 37 := by
              rw [hp_eq]
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                (by exact_mod_cast (show 37 ≤ m + 1 by omega))
            push_cast; linarith
        · have hc6 : 6 ≤ c := by
            have h3c : 3 ∣ c := hp_eq ▸ hp_dvd
            omega
          have hm36 : 36 ≤ m := Nat.pow_le_pow_left hc6 2
          have hpk : (9 : ℝ) ≤ (p : ℝ) ^ k := by
            rw [hp_eq]
            have : 3 ^ 2 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast this
          have h1 : 1 / (p : ℝ) ^ k ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hpk
          have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 3 / 37 := by
            rw [hp_eq]
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (by exact_mod_cast (show 37 ≤ m + 1 by omega))
          push_cast; linarith
        · have hpc : p ≤ c := Nat.le_of_dvd (by omega) hp_dvd
          have hp2m : p ^ 2 ≤ m := Nat.pow_le_pow_left hpc 2
          have hpk : (25 : ℝ) ≤ (p : ℝ) ^ k := by
            have : 5 ^ 2 ≤ p ^ k := (Nat.pow_le_pow_left hp5 2).trans
              (Nat.pow_le_pow_right hp_prime.pos (by omega))
            exact_mod_cast this
          have h1 : 1 / (p : ℝ) ^ k ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hpk
          have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 1 / 5 := by
            rw [div_le_div_iff₀ hm1_pos (by norm_num)]
            have hp2r : (p : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hp2m
            have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
            nlinarith
          push_cast; linarith
      · have hc3 : 3 ≤ c := by
          by_contra h
          have : c ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (by omega) 3
          omega
        by_cases hp_eq : p = 2
        · have hc4 : 4 ≤ c := by
            have h2c : 2 ∣ c := hp_eq ▸ hp_dvd
            omega
          have hm64 : 64 ≤ m := Nat.pow_le_pow_left hc4 3
          have hpk : (8 : ℝ) ≤ (p : ℝ) ^ k := by
            rw [hp_eq]
            have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            exact_mod_cast this
          have h1 : 1 / (p : ℝ) ^ k ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hpk
          have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 2 / 65 := by
            rw [hp_eq]
            exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
              (by exact_mod_cast (show 65 ≤ m + 1 by omega))
          push_cast; linarith
        · have hp3 : 3 ≤ p := by omega
          have hpc : p ≤ c := Nat.le_of_dvd (by omega) hp_dvd
          have hp3m : p ^ 3 ≤ m := Nat.pow_le_pow_left hpc 3
          have hpk : (27 : ℝ) ≤ (p : ℝ) ^ k := by
            have : 3 ^ 3 ≤ p ^ k := (Nat.pow_le_pow_left hp3 3).trans
              (Nat.pow_le_pow_right hp_prime.pos (by omega))
            exact_mod_cast this
          have h1 : 1 / (p : ℝ) ^ k ≤ 1 / 27 := one_div_le_one_div_of_le (by norm_num) hpk
          have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ 1 / 9 := by
            rw [div_le_div_iff₀ hm1_pos (by norm_num)]
            have hp3r : (p : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hp3m
            have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
            have hp9 : 9 * (p : ℝ) ≤ (p : ℝ) ^ 3 := by nlinarith [sq_nonneg ((p : ℝ) - 3)]
            linarith
          push_cast; linarith
      · have hpc : p ≤ c := Nat.le_of_dvd (by omega) hp_dvd
        have hpu_le_m : (p : ℝ) ^ u ≤ (m : ℝ) := by exact_mod_cast Nat.pow_le_pow_left hpc u
        have hpu_le_pk : (p : ℝ) ^ u ≤ (p : ℝ) ^ k := by
          exact_mod_cast Nat.pow_le_pow_right hp_prime.pos (Nat.le_mul_of_pos_right u he)
        have hpu_pos : (0 : ℝ) < (p : ℝ) ^ u := by positivity
        have h1 : 1 / (p : ℝ) ^ k ≤ 1 / (p : ℝ) ^ u :=
          one_div_le_one_div_of_le hpu_pos hpu_le_pk
        have h2 : (p : ℝ) / ((m : ℝ) + 1) ≤ (p : ℝ) / (p : ℝ) ^ u :=
          div_le_div_of_nonneg_left (by positivity) hpu_pos (by linarith)
        have hbound : ((u + 1 : ℕ) : ℝ) * ((p : ℝ) + 1) ≤ (p : ℝ) ^ u := by
          exact_mod_cast pow_ge_linear_of_ge_four hp2 hu4
        have hsum : 1 / (p : ℝ) ^ k + (p : ℝ) / ((m : ℝ) + 1) ≤ ((p : ℝ) + 1) / (p : ℝ) ^ u := by
          have hadd : 1 / (p : ℝ) ^ u + (p : ℝ) / (p : ℝ) ^ u = ((p : ℝ) + 1) / (p : ℝ) ^ u := by ring
          linarith
        calc ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ k + (p : ℝ) / ((m : ℝ) + 1))
            ≤ ((u + 1 : ℕ) : ℝ) * (((p : ℝ) + 1) / (p : ℝ) ^ u) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = (((u + 1 : ℕ) : ℝ) * ((p : ℝ) + 1)) / (p : ℝ) ^ u := by ring
          _ ≤ 1 := (div_le_one hpu_pos).mpr hbound
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hbm : 1 - ((u + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) := by
      have heq : (m : ℝ) / ((m : ℝ) + 1) = 1 + (-(1 / ((m : ℝ) + 1))) := by
        field_simp [hm1_pos.ne']; ring
      rw [heq]
      have hx : (-2 : ℝ) ≤ -(1 / ((m : ℝ) + 1)) := by
        have : 1 / ((m : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ m by positivity]) hm1_pos.le
        linarith
      have hb := one_add_mul_le_pow hx (u + 1)
      rw [show (1 : ℝ) + ((u + 1 : ℕ) : ℝ) * -(1 / ((m : ℝ) + 1)) =
          1 - ((u + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) by ring] at hb
      exact hb
    have hbp : 1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) ≤
        (1 - 1 / (p : ℝ) ^ (k + 1)) ^ (u + 1) := by
      have hx : (-2 : ℝ) ≤ -(1 / (p : ℝ) ^ (k + 1)) := by
        have hpow : (1 : ℝ) ≤ (p : ℝ) ^ (k + 1) := one_le_pow₀ hpr.le
        have : 1 / (p : ℝ) ^ (k + 1) ≤ 1 := div_le_one_of_le₀ hpow (by positivity)
        linarith
      have hb := one_add_mul_le_pow hx (u + 1)
      rw [show (1 : ℝ) + ((u + 1 : ℕ) : ℝ) * -(1 / (p : ℝ) ^ (k + 1)) =
          1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) by ring,
        show (1 : ℝ) + -(1 / (p : ℝ) ^ (k + 1)) =
          1 - 1 / (p : ℝ) ^ (k + 1) by ring] at hb
      exact hb
    have hpow_s : (p : ℝ) ^ (k + 1) = (p : ℝ) * (p : ℝ) ^ k := pow_succ' (p : ℝ) k
    have hsub_ge : 1 - ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ (k + 1) + 1 / ((m : ℝ) + 1)) ≤
        (1 - ((u + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) * (1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1)) := by
      have hpos1 : (0 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := by positivity
      have hpos2 : (0 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) := by positivity
      have halg : (1 - ((u + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) * (1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1)) =
          1 - ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ (k + 1) + 1 / ((m : ℝ) + 1)) +
            (((u + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) * (((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1)) := by ring
      linarith [mul_nonneg hpos1 hpos2]
    have hnonneg2 : (0 : ℝ) ≤ 1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) := by
      have : ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ k) ≤ 1 := by
        have : (0 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) * ((p : ℝ) / ((m : ℝ) + 1)) := by positivity
        nlinarith
      have hge1 : ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1) ≤ ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ k) := by
        rw [hpow_s, div_eq_mul_one_div]
        have : 1 / ((p : ℝ) * (p : ℝ) ^ k) ≤ 1 / (p : ℝ) ^ k :=
          one_div_le_one_div_of_le (by positivity)
            (by nlinarith [show (0 : ℝ) < (p : ℝ) ^ k by positivity])
        nlinarith
      linarith
    have hprod_ge : 1 - 1 / (p : ℝ) ≤
        ((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) * (1 - 1 / (p : ℝ) ^ (k + 1)) ^ (u + 1) := by
      have hstep1 : 1 - 1 / (p : ℝ) ≤
          1 - ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ (k + 1) + 1 / ((m : ℝ) + 1)) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have hmul : (p : ℝ) * (((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ (k + 1) + 1 / ((m : ℝ) + 1))) =
            ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ k + (p : ℝ) / ((m : ℝ) + 1)) := by
          rw [hpow_s]
          field_simp [hp_pos.ne', hm1_pos.ne']
        have : ((u + 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ (k + 1) + 1 / ((m : ℝ) + 1)) ≤ 1 / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos, mul_comm, hmul]
          exact hkey
        linarith
      have hstep2 : (1 - ((u + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) * (1 - ((u + 1 : ℕ) : ℝ) / (p : ℝ) ^ (k + 1)) ≤
          ((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) * (1 - 1 / (p : ℝ) ^ (k + 1)) ^ (u + 1) :=
        mul_le_mul hbm hbp hnonneg2 (by positivity)
      exact hstep1.trans (hsub_ge.trans hstep2)
    have hmul_p : ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) = 1 := by
      field_simp [hpm1.ne']
    calc (1 : ℝ)
        = ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ)) := hmul_p.symm
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) *
          (((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) * (1 - 1 / (p : ℝ) ^ (k + 1)) ^ (u + 1)) :=
          mul_le_mul_of_nonneg_left hprod_ge (div_nonneg (by positivity) hpm1.le)
      _ = ((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) *
          (((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (k + 1)) ^ (u + 1)) := by ring

private lemma large_m_bound {c u : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u)
    (hm16 : 16 ≤ c ^ u) (hcomp : ¬ (c ^ u).Prime) :
    (Sinf c) ^ u ≤ ((sigma 1 (c ^ u) : ℝ) / ((c ^ u : ℕ) + 1 : ℝ)) ^ (u + 1) := by
  have hSinf_pos : 0 < Sinf c := by
    apply Finset.prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact div_pos (by positivity) (by linarith)
  have hSinf_pow_pos : 0 < (Sinf c) ^ u := pow_pos hSinf_pos u
  rw [← one_le_div hSinf_pow_pos]
  set m := c ^ u
  have hsplit : ((sigma 1 m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) / (Sinf c) ^ u =
      ((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) *
        ∏ p ∈ c.primeFactors,
          (((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (u * c.factorization p + 1)) ^ (u + 1)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hdiv_eq : (sigma 1 m : ℝ) / ((m : ℝ) + 1) =
        ((m : ℝ) / ((m : ℝ) + 1)) * ((sigma 1 m : ℝ) / (m : ℝ)) := by
      field_simp [hm_pos.ne']
    rw [hdiv_eq, mul_pow, mul_div_assoc]
    congr 1
    rw [sigma_pow_div_eq hc hu, Sinf, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hfrac_ne : ((p : ℝ) / ((p : ℝ) - 1)) ≠ 0 := (div_pos (by positivity) (by linarith)).ne'
    rw [mul_pow, pow_succ]
    field_simp [hfrac_ne]
  rw [hsplit]
  set p0 := c.minFac
  have hp0_mem : p0 ∈ c.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd c, by omega⟩
  rw [← Finset.mul_prod_erase _ _ hp0_mem]
  have hrest : 1 ≤ ∏ p ∈ c.primeFactors.erase p0,
      (((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (u * c.factorization p + 1)) ^ (u + 1)) := by
    apply Finset.one_le_prod
    intro p hp
    have hp_mem := Finset.mem_of_mem_erase hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    have he : 1 ≤ c.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hp_prime (by omega)).mp (Nat.dvd_of_mem_primeFactors hp_mem)
    exact factor_ge_one hp_prime he hu
  have hmain := single_prime_bernoulli hc hu hm16 hcomp rfl
  have hmain_nonneg : 0 ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) *
      (((p0 : ℝ) / ((p0 : ℝ) - 1)) * (1 - 1 / (p0 : ℝ) ^ (u * c.factorization p0 + 1)) ^ (u + 1)) :=
    by linarith
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) *
          (((p0 : ℝ) / ((p0 : ℝ) - 1)) * (1 - 1 / (p0 : ℝ) ^ (u * c.factorization p0 + 1)) ^ (u + 1))) *
        ∏ p ∈ c.primeFactors.erase p0,
          (((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (u * c.factorization p + 1)) ^ (u + 1)) :=
        mul_le_mul hmain hrest (by norm_num) hmain_nonneg
    _ = ((m : ℝ) / ((m : ℝ) + 1)) ^ (u + 1) *
        ((((p0 : ℝ) / ((p0 : ℝ) - 1)) * (1 - 1 / (p0 : ℝ) ^ (u * c.factorization p0 + 1)) ^ (u + 1)) *
         ∏ p ∈ c.primeFactors.erase p0,
          (((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (u * c.factorization p + 1)) ^ (u + 1))) := by ring

private lemma Sinf_prime {p : ℕ} (hp : p.Prime) : Sinf p = (p : ℝ) / ((p : ℝ) - 1) := by
  unfold Sinf
  rw [hp.primeFactors]
  simp

private lemma Sinf_pow {c k : ℕ} (hk : k ≠ 0) : Sinf (c ^ k) = Sinf c := by
  unfold Sinf
  rw [Nat.primeFactors_pow c hk]

private lemma Sinf_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Sinf (p * q) = ((p : ℝ) / ((p : ℝ) - 1)) * ((q : ℝ) / ((q : ℝ) - 1)) := by
  unfold Sinf
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  rw [Finset.prod_union (Finset.disjoint_singleton.mpr hpq)]
  simp

private lemma small_m_bound {c u v : ℕ} (hc : 2 ≤ c) (hu : 1 ≤ u) (huv : u < v)
    (hcomp : ¬ (c ^ u).Prime) (hm15 : c ^ u ≤ 15) (h512 : 512 < c ^ v) :
    (Sinf c) ^ u ≤ ((sigma 1 (c ^ u) : ℝ) / ((c ^ u : ℕ) + 1 : ℝ)) ^ v := by
  have hc15 : c ≤ 15 := le_trans (Nat.le_self_pow (by omega) c) hm15
  have hu3 : u ≤ 3 := by
    by_contra h
    have : 2 ^ 4 ≤ c ^ u := (Nat.pow_le_pow_left hc 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hcases : (c = 2 ∧ u = 2) ∨ (c = 2 ∧ u = 3) ∨ (c = 3 ∧ u = 2) ∨
      (c = 4 ∧ u = 1) ∨ (c = 6 ∧ u = 1) ∨ (c = 8 ∧ u = 1) ∨ (c = 9 ∧ u = 1) ∨
      (c = 10 ∧ u = 1) ∨ (c = 12 ∧ u = 1) ∨ (c = 14 ∧ u = 1) ∨ (c = 15 ∧ u = 1) := by
    interval_cases c <;> interval_cases u <;> simp_all only [Nat.reducePow, Nat.reduceLeDiff] <;>
      first
      | exact absurd (by decide : Nat.Prime _) hcomp
      | omega
      | simp
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- c=2, u=2 (m=4)
    have hv10 : 10 ≤ v := by
      by_contra h; have : 2 ^ v ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hS : Sinf 2 = 2 := by rw [Sinf_prime (by decide)]; norm_num
    have hsig : sigma 1 4 = 7 := by decide
    norm_num [hS, hsig]
    calc (4 : ℝ) ≤ (7 / 5 : ℝ) ^ 10 := by norm_num
      _ ≤ (7 / 5 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv10
  · -- c=2, u=3 (m=8)
    have hv10 : 10 ≤ v := by
      by_contra h; have : 2 ^ v ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hS : Sinf 2 = 2 := by rw [Sinf_prime (by decide)]; norm_num
    have hsig : sigma 1 8 = 15 := by decide
    norm_num [hS, hsig]
    calc (8 : ℝ) ≤ (5 / 3 : ℝ) ^ 10 := by norm_num
      _ ≤ (5 / 3 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv10
  · -- c=3, u=2 (m=9)
    have hv6 : 6 ≤ v := by
      by_contra h; have : 3 ^ v ≤ 3 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hS : Sinf 3 = 3 / 2 := by rw [Sinf_prime (by decide)]; norm_num
    have hsig : sigma 1 9 = 13 := by decide
    norm_num [hS, hsig]
    calc (9 / 4 : ℝ) ≤ (13 / 10 : ℝ) ^ 6 := by norm_num
      _ ≤ (13 / 10 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv6
  · -- c=4, u=1 (m=4)
    have hv5 : 5 ≤ v := by
      by_contra h; have : 4 ^ v ≤ 4 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hS : Sinf 4 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, Sinf_pow (by decide), Sinf_prime (by decide)]; norm_num
    have hsig : sigma 1 4 = 7 := by decide
    norm_num [hS, hsig]
    calc (2 : ℝ) ≤ (7 / 5 : ℝ) ^ 5 := by norm_num
      _ ≤ (7 / 5 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv5
  · -- c=6, u=1 (m=6)
    have hv4 : 4 ≤ v := by
      by_contra h; have : 6 ^ v ≤ 6 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hS : Sinf 6 = 3 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, Sinf_mul_primes (by decide) (by decide) (by decide)]; norm_num
    have hsig : sigma 1 6 = 12 := by decide
    norm_num [hS, hsig]
    calc (3 : ℝ) ≤ (12 / 7 : ℝ) ^ 4 := by norm_num
      _ ≤ (12 / 7 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv4
  · -- c=8, u=1 (m=8)
    have hv4 : 4 ≤ v := by
      by_contra h; have : 8 ^ v ≤ 8 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hS : Sinf 8 = 2 := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, Sinf_pow (by decide), Sinf_prime (by decide)]; norm_num
    have hsig : sigma 1 8 = 15 := by decide
    norm_num [hS, hsig]
    calc (2 : ℝ) ≤ (5 / 3 : ℝ) ^ 4 := by norm_num
      _ ≤ (5 / 3 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv4
  · -- c=9, u=1 (m=9)
    have hv3 : 3 ≤ v := by
      by_contra h; have : 9 ^ v ≤ 9 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hS : Sinf 9 = 3 / 2 := by
      rw [show (9 : ℕ) = 3 ^ 2 by rfl, Sinf_pow (by decide), Sinf_prime (by decide)]; norm_num
    have hsig : sigma 1 9 = 13 := by decide
    norm_num [hS, hsig]
    calc (3 / 2 : ℝ) ≤ (13 / 10 : ℝ) ^ 3 := by norm_num
      _ ≤ (13 / 10 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv3
  · -- c=10, u=1 (m=10)
    have hv2 : 2 ≤ v := by omega
    have hS : Sinf 10 = 5 / 2 := by
      rw [show (10 : ℕ) = 2 * 5 by rfl, Sinf_mul_primes (by decide) (by decide) (by decide)]; norm_num
    have hsig : sigma 1 10 = 18 := by decide
    norm_num [hS, hsig]
    calc (5 / 2 : ℝ) ≤ (18 / 11 : ℝ) ^ 2 := by norm_num
      _ ≤ (18 / 11 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv2
  · -- c=12, u=1 (m=12)
    have hv2 : 2 ≤ v := by omega
    have hS : Sinf 12 = 3 := by
      have hpf12 : (12 : ℕ).primeFactors = (6 : ℕ).primeFactors := by
        rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, show (6 : ℕ) = 2 * 3 by rfl,
          Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_pow 2 (by decide)]
      have heq12 : Sinf 12 = Sinf 6 := by unfold Sinf; rw [hpf12]
      rw [heq12, show (6 : ℕ) = 2 * 3 by rfl, Sinf_mul_primes (by decide) (by decide) (by decide)]
      norm_num
    have hsig : sigma 1 12 = 28 := by decide
    norm_num [hS, hsig]
    calc (3 : ℝ) ≤ (28 / 13 : ℝ) ^ 2 := by norm_num
      _ ≤ (28 / 13 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv2
  · -- c=14, u=1 (m=14)
    have hv2 : 2 ≤ v := by omega
    have hS : Sinf 14 = 7 / 3 := by
      rw [show (14 : ℕ) = 2 * 7 by rfl, Sinf_mul_primes (by decide) (by decide) (by decide)]; norm_num
    have hsig : sigma 1 14 = 24 := by decide
    norm_num [hS, hsig]
    calc (7 / 3 : ℝ) ≤ (8 / 5 : ℝ) ^ 2 := by norm_num
      _ ≤ (8 / 5 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv2
  · -- c=15, u=1 (m=15)
    have hv2 : 2 ≤ v := by omega
    have hS : Sinf 15 = 15 / 8 := by
      rw [show (15 : ℕ) = 3 * 5 by rfl, Sinf_mul_primes (by decide) (by decide) (by decide)]; norm_num
    have hsig : sigma 1 15 = 24 := by decide
    norm_num [hS, hsig]
    calc (15 / 8 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ v := pow_le_pow_right₀ (by norm_num) hv2

private lemma alpha_ne_of_common_power_lt {m n a b : ℕ} (hm : 2 ≤ m) (hmp : ¬ m.Prime)
    (hmn : m < n) (h512 : 512 < n) (ha : 0 < a) (hb : 0 < b) (hpow : m ^ a = n ^ b) :
    alpha m ≠ alpha n := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let v := a / g
  let u := b / g
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hcop : Nat.Coprime u v := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hpow' : m ^ v = n ^ u := by
    have h1 : (m ^ v) ^ g = (n ^ u) ^ g := by
      rw [← pow_mul, ← pow_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
      exact hpow
    exact (Nat.pow_left_injective hg.ne') h1
  obtain ⟨c, hcm, hcn⟩ := exists_common_root (by omega) (by omega) hu hv hcop hpow'
  have hc2 : 2 ≤ c := by
    by_contra h
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp [hu.ne'] at hcm; omega
    · simp at hcm; omega
  have huv : u < v := by
    by_contra h
    have hvu : v ≤ u := by omega
    have hle : c ^ v ≤ c ^ u := Nat.pow_le_pow_right (by omega) hvu
    rw [← hcm, ← hcn] at hle
    omega
  intro heq
  have hlogc : Real.log (c : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < c by omega))).ne'
  have hsig_m : (0 : ℝ) < (sigma 1 m : ℝ) / ((m : ℝ) + 1) := by
    have := sigma_gt_succ_of_composite hm hmp
    positivity
  have hsig_n : (0 : ℝ) < (sigma 1 n : ℝ) / ((n : ℝ) + 1) := by
    have : 1 ≤ sigma 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_divisors.mpr (show n ≠ 0 by omega))
    positivity
  have hlog_m : Real.log (m : ℝ) = (u : ℝ) * Real.log (c : ℝ) := by
    rw [hcm]; push_cast; rw [Real.log_pow]
  have hlog_n : Real.log (n : ℝ) = (v : ℝ) * Real.log (c : ℝ) := by
    rw [hcn]; push_cast; rw [Real.log_pow]
  have hlog_eq : (v : ℝ) * Real.log ((sigma 1 m : ℝ) / ((m : ℝ) + 1)) =
      (u : ℝ) * Real.log ((sigma 1 n : ℝ) / ((n : ℝ) + 1)) := by
    unfold alpha at heq
    rw [hlog_m, hlog_n] at heq
    have hu0 : (u : ℝ) ≠ 0 := by positivity
    have hv0 : (v : ℝ) ≠ 0 := by positivity
    field_simp [hu0, hv0, hlogc] at heq
    linarith
  have hpow_eq : ((sigma 1 m : ℝ) / ((m : ℝ) + 1)) ^ v =
      ((sigma 1 n : ℝ) / ((n : ℝ) + 1)) ^ u := by
    have h1 := congrArg Real.exp hlog_eq
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hsig_m, Real.exp_log hsig_n] at h1
    exact h1
  have hlt : ((sigma 1 n : ℝ) / ((n : ℝ) + 1)) ^ u < (Sinf c) ^ u := by
    rw [hcn]
    have h1 := sigma_pow_div_succ_lt_Sinf hc2 hv
    exact pow_lt_pow_left₀ h1 (by positivity) hu.ne'
  have hge : (Sinf c) ^ u ≤ ((sigma 1 m : ℝ) / ((m : ℝ) + 1)) ^ v := by
    rw [hcm]
    by_cases hm16 : 16 ≤ c ^ u
    · have h1 := large_m_bound hc2 hu hm16 (hcm ▸ hmp)
      have hR1 : (1 : ℝ) ≤ (sigma 1 (c ^ u) : ℝ) / ((c ^ u : ℕ) + 1 : ℝ) := by
        have hgt := sigma_gt_succ_of_composite (hcm ▸ hm) (hcm ▸ hmp)
        rw [one_le_div (by positivity)]
        exact_mod_cast hgt.le
      exact h1.trans (pow_le_pow_right₀ hR1 (by omega))
    · exact small_m_bound hc2 hu huv (hcm ▸ hmp) (by omega) (hcn ▸ h512)
  linarith

end OMA.OeisA234516H1

open OMA.OeisA234516H1 in
theorem OMA.solution : OMA.R_oeis_a234516_R1.H1 := by
  intro m n hm hmp hn hnp hne h512 hcase
  rcases hcase with ⟨a, b, ha, hb, hpow⟩ | hrat
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact alpha_ne_of_common_power_lt hm hmp hlt (by omega) ha hb hpow
    · exact (alpha_ne_of_common_power_lt hn hnp hgt (by omega) hb ha hpow.symm).symm
  · exact absurd (irrational_alpha hm hmp) hrat
