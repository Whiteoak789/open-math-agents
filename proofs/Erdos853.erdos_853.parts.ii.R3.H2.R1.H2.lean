import OMAReductions.R_Erdos853_erdos_853_parts_ii_R3_H2_R1
import Mathlib

-- Step Erdos853.erdos_853.parts.ii.R3.H2.R1.H2
-- Credit: @Cube-Oakley


-- Two-dimensional lower bound sieve at sifting ratio 12: a consequence of the Brun sieve
-- (V. Brun, 1919; https://en.wikipedia.org/wiki/Brun_sieve) in the Brun-Hooley form
-- (C. Hooley, On an almost pure sieve, Acta Arith. 66 (1994)), using Mertens' estimates (1874).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos424.erdos_424.variants.exact_density.R3.H1.R1.H3.R1.H4.R1.H1.lean (via LTS Wiki)
-- Credit: Dominik Opwis
/-
Adapted from Dominik Opwis, Hofstadter's set has natural density 2/3.
Source: https://github.com/Dominik-O22/erdos424-density/tree/d60a2da731ba52bc0f9f6a06926595bd75979c32/E424
Licensed under the Apache License, Version 2.0. See LICENSE and
https://www.apache.org/licenses/LICENSE-2.0
-/

section
open Finset MeasureTheory
namespace E424
noncomputable def primesIoc (u v : ℝ) : Finset ℕ := (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime
end E424
namespace E424.T10Aux

/-- The weight `log k / k` at primes, `0` elsewhere. -/
noncomputable def cw (k : ℕ) : ℝ := if k.Prime then Real.log k / k else 0

/-- `Pn n = ∑_{k ≤ n} cw k = ∑_{p ≤ n} log p / p`. -/
noncomputable def Pn (n : ℕ) : ℝ := ∑ k ∈ Icc 0 n, cw k

/-- Sum of `8 k^{-7/4}`, which bounds `∑_p log p / (p (p-1))`. -/
noncomputable def K0 : ℝ := ∑' k : ℕ, 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹

lemma K0_nonneg : 0 ≤ K0 :=
  tsum_nonneg fun k => mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))

lemma Pn_eq_filter (n : ℕ) : Pn n = ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / p := by
  unfold Pn cw
  rw [Finset.sum_filter]

/- ## Factorials -/

lemma log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hl := Real.log_le_log (div_pos (pow_pos hn' n) hf) h
  rw [Real.log_div (pow_pos hn' n).ne' hf.ne', Real.log_pow, Real.log_exp] at hl
  linarith

lemma log_factorial_le (n : ℕ) : Real.log n.factorial ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have := Real.log_le_log hf h
  rwa [Real.log_pow] at this

lemma log_factorial_eq (n : ℕ) : Real.log n.factorial =
    ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [Real.log_nat_eq_sum_factorization]
  simp [Finsupp.sum, Nat.support_factorization]

/-- `p ≤ n` gives `⌊n/p⌋ ≤ v_p(n!)`. -/
lemma nat_div_le_factorization {p n : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (n := n) (b := Nat.log p n + 2) (by omega)]
  have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma primes_subset_primeFactors (n : ℕ) :
    (Icc 0 n).filter Nat.Prime ⊆ n.factorial.primeFactors := by
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  rw [Nat.mem_primeFactors]
  exact ⟨hp.2, (hp.2.dvd_factorial).mpr hp.1.2, n.factorial_ne_zero⟩

lemma primeFactors_subset_primes (n : ℕ) :
    n.factorial.primeFactors ⊆ (Icc 0 n).filter Nat.Prime := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp, hdvd, -⟩ := hp
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨Nat.zero_le _, (hp.dvd_factorial).mp hdvd⟩, hp⟩

/- ## Discrete Mertens bounds for `Pn` -/

/-- Lower bound on `log n!` from `v_p(n!) ≥ ⌊n/p⌋`. -/
lemma weighted_le_log_factorial (n : ℕ) :
    ∑ p ∈ (Icc 0 n).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p ≤ Real.log n.factorial := by
  rw [log_factorial_eq]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (primes_subset_primeFactors n) ?_)
  · apply Finset.sum_le_sum
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have h1 : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
      exact_mod_cast nat_div_le_factorization hp.2
    have h2 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
      have hm := Nat.mod_lt n hp.2.pos
      have : (n : ℝ) < (p : ℝ) * (n / p : ℕ) + p := by
        have hd := Nat.div_add_mod n p
        have : n < p * (n / p) + p := by omega
        exact_mod_cast this
      rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
      nlinarith
    have h3 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    exact mul_le_mul_of_nonneg_right (h2.trans h1) h3
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- `Pn n ≤ log n + log 4`. -/
lemma Pn_le (n : ℕ) : Pn n ≤ Real.log n + Real.log 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Pn, cw]
    exact Real.log_nonneg (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := weighted_le_log_factorial n
  have h2 := log_factorial_le n
  have h3 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn'.le
  have htheta : ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p = Chebyshev.theta n := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  have hsplit : ∑ p ∈ (Icc 0 n).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * Pn n - Chebyshev.theta n := by
    rw [← htheta, Pn_eq_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at h1
  have h4 : (n : ℝ) * Pn n ≤ (n : ℝ) * (Real.log n + Real.log 4) := by
    rw [mul_add]
    rw [mul_comm (Real.log 4)] at h3
    linarith
  exact le_of_mul_le_mul_left h4 hn'

lemma log_div_le_rpow (k : ℕ) (hk : 2 ≤ k) :
    Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k := by linarith
  have hden : (0 : ℝ) < k * ((k : ℝ) - 1) := mul_pos hpos (by linarith)
  have hr : 0 < (k : ℝ) ^ ((7 : ℝ) / 4) := Real.rpow_pos_of_pos hpos _
  have hlog : Real.log k ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div hpos.le (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [show (k : ℝ) ^ ((1 : ℝ) / 4) / ((1 : ℝ) / 4) = 4 * (k : ℝ) ^ ((1 : ℝ) / 4) by ring]
      at h
  have hmul : (k : ℝ) ^ ((7 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4) = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_add hpos, show (7 : ℝ) / 4 + 1 / 4 = 2 by norm_num, Real.rpow_two]
  have key : Real.log k * (k : ℝ) ^ ((7 : ℝ) / 4) ≤ 8 * (k * ((k : ℝ) - 1)) := by
    calc Real.log k * (k : ℝ) ^ ((7 : ℝ) / 4)
        ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ ((7 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hlog hr.le
      _ = 4 * ((k : ℝ) ^ ((7 : ℝ) / 4) * (k : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 4 * (k : ℝ) ^ 2 := by rw [hmul]
      _ ≤ 8 * (k * ((k : ℝ) - 1)) := by nlinarith
  rw [div_le_iff₀ hden]
  have e : 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ * (k * ((k : ℝ) - 1))
      = (8 * (k * ((k : ℝ) - 1))) / (k : ℝ) ^ ((7 : ℝ) / 4) := by ring
  rw [e, le_div_iff₀ hr]
  exact key

/-- `∑_{p ≤ n} log p / (p (p-1)) ≤ K0`. -/
lemma sum_log_div_le (n : ℕ) :
    ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ K0 := by
  have hsum : Summable (fun k : ℕ => 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 8
  have hnn : ∀ k : ℕ, 0 ≤ 8 * ((k : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := fun k => by positivity
  calc ∑ p ∈ (Icc 0 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime, 8 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        exact log_div_le_rpow p (Nat.Prime.two_le (Finset.mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ Icc 0 n, 8 * ((p : ℝ) ^ ((7 : ℝ) / 4))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hnn k)
    _ ≤ K0 := hsum.sum_le_tsum _ (fun k _ => hnn k)

/-- `log n! ≤ n P(n) + n K0` via Legendre's `v_p(n!) ≤ n/(p-1)`. -/
lemma log_factorial_le_Pn (n : ℕ) : Real.log n.factorial ≤ n * Pn n + n * K0 := by
  rw [log_factorial_eq]
  calc ∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) * Real.log p
      ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime, (n.factorial.factorization p : ℝ) * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg (primeFactors_subset_primes n)
          (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ ≤ ∑ p ∈ (Icc 0 n).filter Nat.Prime,
          (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        have hp1 : (p : ℝ) - 1 ≠ 0 := by intro h; linarith
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
        have hle : (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
          have h := Nat.factorization_factorial_le_div_pred hpp n
          calc (n.factorial.factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h
            _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
            _ = (n : ℝ) / ((p : ℝ) - 1) := by rw [hcast]
        have hid : (n : ℝ) * (Real.log p / p + Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))
            = (n : ℝ) / ((p : ℝ) - 1) * Real.log p := by
          field_simp
          ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg p)
    _ = n * Pn n + n * ∑ p ∈ (Icc 0 n).filter Nat.Prime,
          Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Pn_eq_filter]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ n * Pn n + n * K0 := by
        have := sum_log_div_le n
        gcongr

/-- Lower bound `log n - 1 - K0 ≤ Pn n` from `n log n - n ≤ log n!` and `log n! ≤ n Pn n + n K0`. -/
lemma log_sub_le_Pn (n : ℕ) : Real.log n - 1 - K0 ≤ Pn n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Pn, cw]
    linarith [K0_nonneg]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := log_factorial_ge n
  have h2 := log_factorial_le_Pn n
  have h3 : (n : ℝ) * (Real.log n - 1 - K0) = n * Real.log n - n - n * K0 := by ring
  have h4 : (n : ℝ) * (Real.log n - 1 - K0) ≤ n * Pn n := by linarith
  exact le_of_mul_le_mul_left h4 hn'

/-- `|Pn n - log n| ≤ log 4 + 1 + |K0|` for every `n`. -/
lemma Pn_abs_le (n : ℕ) : |Pn n - Real.log n| ≤ Real.log 4 + 1 + |K0| := by
  have h1 := Pn_le n
  have h2 := log_sub_le_Pn n
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le K0, le_abs_self K0, abs_nonneg K0]

/- ## Pn bounded on the real line -/

/-- `|Pn ⌊t⌋ - log t| ≤ K` for all `t ≥ 1`. -/
lemma Pn_floor_bound : ∃ K, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → |Pn ⌊t⌋₊ - Real.log t| ≤ K := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 4 + 1 + |K0| + Real.log 2, by linarith [abs_nonneg K0], fun t ht => ?_⟩
  have hf : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlt : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hfpos : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hf
  have hlog1 : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log (by linarith) hfl
  have hlog2 : Real.log t ≤ Real.log ⌊t⌋₊ + Real.log 2 := by
    have h2f : t ≤ 2 * (⌊t⌋₊ : ℝ) := by linarith
    have hpos : (0 : ℝ) < ⌊t⌋₊ := by linarith
    have := Real.log_le_log (by linarith) h2f
    rw [Real.log_mul (by norm_num) hpos.ne'] at this
    linarith
  have h1 := Pn_abs_le ⌊t⌋₊
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/- ## Abel summation -/

lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => (Real.log s)⁻¹) (-t⁻¹ / (Real.log t) ^ 2) t :=
  (Real.hasDerivAt_log (by linarith : (0 : ℝ) < t).ne').inv (Real.log_pos ht).ne'

lemma continuousOn_inv_log_Ici {u : ℝ} (hu : 2 ≤ u) : ContinuousOn Real.log (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  exact (Real.continuousAt_log h0).continuousWithinAt

/-- The derivative `-t⁻¹ / (log t)^2` of `(log t)⁻¹`, continuous on `[u, ∞)`. -/
lemma continuousOn_g {u : ℝ} (hu : 2 ≤ u) :
    ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Ici u) := by
  intro t ht
  have ht' : u ≤ t := ht
  have h0 : t ≠ 0 := by intro h; linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  apply ContinuousAt.continuousWithinAt
  exact ((continuousAt_inv₀ h0).neg).div ((Real.continuousAt_log h0).pow 2) (pow_ne_zero 2 hl)

lemma integral_g (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∫ t in Set.Ioc u v, -t⁻¹ / (Real.log t) ^ 2 = (Real.log v)⁻¹ - (Real.log u)⁻¹ := by
  have hint : IntervalIntegrable (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) MeasureTheory.volume u v :=
    ((continuousOn_g hu).mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (Real.log s)⁻¹)
      (f' := fun t => -t⁻¹ / (Real.log t) ^ 2)
      (fun x hx => hasDerivAt_inv_log (by rw [Set.uIcc_of_le huv] at hx; linarith [hx.1])) hint]

lemma integral_log_part (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Real.log t =
      -(Real.log (Real.log v) - Real.log (Real.log u)) := by
  have hderiv : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun s => -Real.log (Real.log s))
      ((-x⁻¹ / (Real.log x) ^ 2) * Real.log x) x := by
    intro x hx
    rw [Set.uIcc_of_le huv] at hx
    have hx1 : 1 < x := by linarith [hx.1]
    have hlx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    have h : HasDerivAt (fun y => -Real.log (Real.log y)) (-(x⁻¹ / Real.log x)) x :=
      ((Real.hasDerivAt_log hx0).log hlx).neg
    exact h.congr_deriv (by field_simp)
  have hint : IntervalIntegrable (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t)
      MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le huv]
    exact ((continuousOn_g hu).mono Set.Icc_subset_Ici_self).mul
      ((continuousOn_inv_log_Ici hu).mono Set.Icc_subset_Ici_self)
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -Real.log (Real.log s))
      (f' := fun t => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) hderiv hint]
  ring

/-- The error term of Abel summation: `|∫ g (Pn - log)| ≤ K / log u`. -/
lemma integral_err_le {K : ℝ} (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v)
    (hK : ∀ t : ℝ, 1 ≤ t → |Pn ⌊t⌋₊ - Real.log t| ≤ K) :
    |∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)| ≤
      K * (Real.log u)⁻¹ := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 1 le_rfl)
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hgI : IntegrableOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Ioc u v) :=
    ((continuousOn_g hu).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hbound_int : IntegrableOn (fun t : ℝ => K * -(-t⁻¹ / (Real.log t) ^ 2)) (Set.Ioc u v) :=
    (hgI.neg).const_mul K
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc u v)),
      ‖(-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)‖ ≤ K * -(-t⁻¹ / (Real.log t) ^ 2) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 < t := by linarith [ht.1]
    have hgnn : 0 ≤ -(-t⁻¹ / (Real.log t) ^ 2) := by
      rw [neg_div, neg_neg]
      exact div_nonneg (inv_nonneg.mpr ht0.le) (sq_nonneg _)
    have hgabs : |-t⁻¹ / (Real.log t) ^ 2| = -(-t⁻¹ / (Real.log t) ^ 2) :=
      abs_of_nonpos (by linarith)
    rw [Real.norm_eq_abs, abs_mul, hgabs, mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK t ht1.le) hgnn
  calc |∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)|
      = ‖∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Set.Ioc u v, K * -(-t⁻¹ / (Real.log t) ^ 2) :=
        MeasureTheory.norm_integral_le_of_norm_le hbound_int hae
    _ = K * ((Real.log u)⁻¹ - (Real.log v)⁻¹) := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, integral_g u v hu huv]
        ring
    _ ≤ K * (Real.log u)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith [inv_nonneg.mpr hlv0.le]) hK0

/-- The Abel weights `(log k)⁻¹ * cw k` over `(⌊u⌋, ⌊v⌋]` are the primes' `1/p`. -/
lemma sum_Ioc_inv_eq (u v : ℝ) :
    ∑ k ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (Real.log k)⁻¹ * cw k = ∑ p ∈ primesIoc u v, 1 / (p : ℝ) := by
  unfold primesIoc
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  unfold cw
  split_ifs with hk
  · have h2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.two_le
    have hl : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hk0 : (k : ℝ) ≠ 0 := by intro h; linarith
    rw [← mul_div_assoc, inv_mul_cancel₀ hl]
  · simp

/-- Abel summation: `∑_{u<p≤v} 1/p` as boundary terms minus an integral against `Pn`. -/
lemma abel_sum_eq (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
    ∑ p ∈ primesIoc u v, 1 / (p : ℝ) =
      (Real.log v)⁻¹ * Pn ⌊v⌋₊ - (Real.log u)⁻¹ * Pn ⌊u⌋₊ -
        ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ := by
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hgcont : ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc u v) :=
    (continuousOn_g hu).mono Set.Icc_subset_Ici_self
  have hf_diff : ∀ t ∈ Set.Icc u v, DifferentiableAt ℝ (fun s => (Real.log s)⁻¹) t :=
    fun t ht => (hasDerivAt_inv_log (by linarith [ht.1])).differentiableAt
  have hint : IntegrableOn (deriv fun s => (Real.log s)⁻¹) (Set.Icc u v) := by
    refine IntegrableOn.congr_fun hgcont.integrableOn_Icc (fun t ht => ?_) measurableSet_Icc
    exact (hasDerivAt_inv_log (by linarith [ht.1])).deriv.symm
  have h := sum_mul_eq_sub_sub_integral_mul cw hu0 huv hf_diff hint
  beta_reduce at h
  have hR : ∫ t in Set.Ioc u v, deriv (fun s : ℝ => (Real.log s)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, cw k
      = ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht1 : 1 < t := by linarith [ht.1]
    rw [(hasDerivAt_inv_log ht1).deriv]
    rfl
  rw [sum_Ioc_inv_eq u v, hR] at h
  exact h

/- ## Mertens for `∑_{u<p≤v} 1/p` -/

lemma mertens_bound : ∃ C > 0, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    |∑ p ∈ primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤ C / Real.log u := by
  obtain ⟨K, hK0, hK⟩ := Pn_floor_bound
  refine ⟨3 * K, by linarith, fun u v hu huv => ?_⟩
  have hlu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  have hlv0 : 0 < Real.log v := lt_of_lt_of_le hlu hlv
  have hgcont : ContinuousOn (fun t : ℝ => -t⁻¹ / (Real.log t) ^ 2) (Set.Icc u v) :=
    (continuousOn_g hu).mono Set.Icc_subset_Ici_self
  have hglogI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) (Set.Ioc u v) :=
    ((hgcont.mul ((continuousOn_inv_log_Ici hu).mono Set.Icc_subset_Ici_self)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgPI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊) (Set.Ioc u v) :=
    (integrableOn_mul_sum_Icc cw (m := 0) (by linarith) hgcont.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hgerrI : IntegrableOn (fun t : ℝ => (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t))
      (Set.Ioc u v) :=
    (hgPI.sub hglogI).congr_fun (fun t _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hsplit : ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Pn ⌊t⌋₊ =
      (∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * Real.log t) +
        ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t) := by
    rw [← MeasureTheory.integral_add hglogI hgerrI]
    congr 1
    funext t
    ring
  have hE := integral_err_le (K := K) u v hu huv hK
  have hlogdiv : Real.log (Real.log v / Real.log u) = Real.log (Real.log v) - Real.log (Real.log u) :=
    Real.log_div hlv0.ne' hlu.ne'
  have hv1 : (Real.log v)⁻¹ * Real.log v = 1 := inv_mul_cancel₀ hlv0.ne'
  have hu1 : (Real.log u)⁻¹ * Real.log u = 1 := inv_mul_cancel₀ hlu.ne'
  have hbv : |(Real.log v)⁻¹ * (Pn ⌊v⌋₊ - Real.log v)| ≤ K * (Real.log u)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlv0)]
    have h1 := hK v (by linarith)
    have h2 : (Real.log v)⁻¹ ≤ (Real.log u)⁻¹ := inv_anti₀ hlu hlv
    calc (Real.log v)⁻¹ * |Pn ⌊v⌋₊ - Real.log v| ≤ (Real.log u)⁻¹ * K :=
          mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.mpr hlu.le)
      _ = K * (Real.log u)⁻¹ := mul_comm _ _
  have hbu : |(Real.log u)⁻¹ * (Pn ⌊u⌋₊ - Real.log u)| ≤ K * (Real.log u)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlu)]
    have h1 := hK u (by linarith)
    calc (Real.log u)⁻¹ * |Pn ⌊u⌋₊ - Real.log u| ≤ (Real.log u)⁻¹ * K :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlu.le)
      _ = K * (Real.log u)⁻¹ := mul_comm _ _
  rw [abel_sum_eq u v hu huv, hsplit, integral_log_part u v hu huv, hlogdiv]
  set E := ∫ t in Set.Ioc u v, (-t⁻¹ / (Real.log t) ^ 2) * (Pn ⌊t⌋₊ - Real.log t) with hEdef
  set bv := (Real.log v)⁻¹ * (Pn ⌊v⌋₊ - Real.log v) with hbvdef
  set bu := (Real.log u)⁻¹ * (Pn ⌊u⌋₊ - Real.log u) with hbudef
  have key : (Real.log v)⁻¹ * Pn ⌊v⌋₊ - (Real.log u)⁻¹ * Pn ⌊u⌋₊ -
      (-(Real.log (Real.log v) - Real.log (Real.log u)) + E) -
      (Real.log (Real.log v) - Real.log (Real.log u)) = bv - bu - E := by
    rw [hbvdef, hbudef]
    linear_combination hv1 - hu1
  rw [key, div_eq_mul_inv]
  have h3 : |bv - bu - E| ≤ |bv| + |bu| + |E| :=
    (abs_sub _ _).trans (by linarith [abs_sub bv bu])
  have hEabs : |E| ≤ K * (Real.log u)⁻¹ := hE
  linarith

end E424.T10Aux
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos853.erdos_853.parts.ii.R3.H1.lean (via LTS Wiki)
-- Credit: @lastguru-net
-- Credit: @LordMike
-- The Brun-Hooley sieve below is taken from that file, where it was adapted from @LordMike's
-- proof of Erdos675.erdos_675.variants.brun (PR 7395). The parameters and estimates are new.

namespace Erdos853Covering
lemma crt_on_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (f : ℕ → ℕ) :
    ∃ x : ℕ, ∀ p ∈ P, x ≡ f p [MOD p] := by
  classical
  have hs : ∀ p ∈ P, (id p : ℕ) ≠ 0 := fun p hp => (hP p hp).ne_zero
  have pp : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hP p (Finset.mem_coe.mp hp))
      (hP q (Finset.mem_coe.mp hq))).mpr hne
  let res := Nat.chineseRemainderOfFinset f id P hs pp
  exact ⟨res.1, res.2⟩
end Erdos853Covering

namespace OMA.Brun
open Finset

/- ## Definitions (fixed) -/

/-- `W` is an admissible set of moduli: pairwise coprime, larger than `N`, coprime to `M`. -/
def Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ (W : Set ℕ).Pairwise Nat.Coprime ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b

/-- Indicator that every modulus in `S` divides some `a + M * k` with `a ∈ A`. -/
noncomputable def ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
  if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0

/-- Weight of a block `P`; the coefficient of `S ⊆ P` is `c S.card`. -/
noncomputable def phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ind A M S k

/-- Density of a block weight. -/
noncomputable def dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))

/-- Mass of a block weight (bounds the remainder). -/
noncomputable def mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, |c S.card| * g ^ S.card

/-- Number of moduli in `P` that divide some `a + M * k` with `a ∈ A`. -/
def nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
  (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card

/-- Coefficients of the inclusion-exclusion sum truncated at order `m`. -/
noncomputable def cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0

/-- Coefficients of the first omitted term of order `m + 1`. -/
noncomputable def cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0

/-- Elementary symmetric sum of degree `i` of the numbers `t b`, `b ∈ P`. -/
noncomputable def esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b

/-- Lower end (exclusive) of block `j`. -/
def lo (j : ℕ) : ℕ := 2 ^ 2 ^ j

/-- Upper end (inclusive) of block `j`. -/
def hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)

/-- Block `j` of the moduli: those in `(lo j, hi j]`. -/
def blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)

/-- The integers `k ∈ [1, x]` such that no modulus in `W` divides any `a + M * k`. -/
def sift (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k)

/- ## Block C: counting solutions by the Chinese remainder theorem -/

theorem adm_card_lt (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W) :
    ∀ b ∈ W, A.card < b := by
  intro b hb
  have h1 : A.card ≤ N := by
    have := Finset.card_le_card hadm.1
    simpa using this
  have h2 := (hadm.2.2 b hb).1
  omega

theorem hit_mod (b a M k : ℕ) : b ∣ a + M * (k % b) ↔ b ∣ a + M * k :=
  Nat.ModEq.dvd_iff (((Nat.mod_modEq k b).mul_left M).add_left a) dvd_rfl

theorem hit_mod_of_dvd (b d a M k : ℕ) (hbd : b ∣ d) :
    b ∣ a + M * (k % d) ↔ b ∣ a + M * k :=
  Nat.ModEq.dvd_iff ((((Nat.mod_modEq k d).of_dvd hbd).mul_left M).add_left a) dvd_rfl

theorem hit_exists (M b a : ℕ) (hb : 0 < b) (hc : Nat.Coprime M b) :
    ∃ r, r < b ∧ b ∣ a + M * r := by
  have : NeZero b := ⟨hb.ne'⟩
  refine ⟨(-(a : ZMod b) * ((ZMod.unitOfCoprime M hc)⁻¹ : (ZMod b)ˣ)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime M hc, mul_comm (-(a : ZMod b)) _,
    Units.mul_inv_cancel_left]
  exact add_neg_cancel _

theorem hit_inj (M b a r r' : ℕ) (hc : Nat.Coprime M b) (hr : r < b) (hr' : r' < b)
    (h : b ∣ a + M * r) (h' : b ∣ a + M * r') : r = r' := by
  rcases le_total r r' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + M * (r + d) = (a + M * r) + M * d := by ring
    rw [e] at h'
    have h2 : b ∣ M * d := (Nat.dvd_add_right h).mp h'
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + M * (r' + d) = (a + M * r') + M * d := by ring
    rw [e] at h
    have h2 : b ∣ M * d := (Nat.dvd_add_right h').mp h
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega

theorem crt_card (m n : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((range (m * n)).filter (fun k => P (k % m) ∧ Q (k % n))).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun k _ => (k % m, k % n))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, hk.2.1⟩, Nat.mod_lt _ hn, hk.2.2⟩
  · intro k hk k' hk' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    simp only [Prod.mk.injEq] at heq
    have h1 : k ≡ k' [MOD m] := heq.1
    have h2 : k ≡ k' [MOD n] := heq.2
    have h3 : k ≡ k' [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt hk'.1] at h3
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrs
    obtain ⟨⟨hrm, hPr⟩, hsn, hQs⟩ := hrs
    have hex : ∃ c, c < m * n ∧ c % m = r ∧ c % n = s := by
      refine ⟨(Nat.chineseRemainder h r s).1, Nat.chineseRemainder_lt_mul h r s hm.ne' hn.ne', ?_, ?_⟩
      · have := (Nat.chineseRemainder h r s).2.1
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hrm)
      · have := (Nat.chineseRemainder h r s).2.2
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hsn)
    obtain ⟨c, hlt, hcm, hcn⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by rw [hcm, hcn]; exact ⟨hPr, hQs⟩⟩,
      by simp [hcm, hcn]⟩

theorem periodic_count_mul_aux1 (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s : ℕ) :
    ((Ico s (s + d)).filter P).card = ((range d).filter P).card := by
  have hP : Function.Periodic P d := fun k => propext (hper k)
  rw [Nat.filter_Ico_card_eq_of_periodic s d P hP, Nat.count_eq_card_filter_range]

theorem periodic_count_mul (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (q : ℕ) :
    ((Ico 1 (1 + q * d)).filter P).card = q * ((range d).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 1 + (q + 1) * d = (1 + q * d) + d := by ring
    have hle1 : 1 ≤ 1 + q * d := Nat.le_add_right 1 _
    have hle2 : 1 + q * d ≤ 1 + q * d + d := Nat.le_add_right _ _
    rw [e, ← Finset.Ico_union_Ico_eq_Ico hle1 hle2, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, periodic_count_mul_aux1 P d hper (1 + q * d)]
    ring

theorem periodic_window (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s r : ℕ) (hr : r ≤ d) :
    ((Ico s (s + r)).filter P).card ≤ ((range d).filter P).card := by
  rw [← periodic_count_mul_aux1 P d hper s]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))

theorem periodic_count_nat (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    x / d * ((range d).filter P).card ≤ ((Icc 1 x).filter P).card ∧
      ((Icc 1 x).filter P).card ≤
        x / d * ((range d).filter P).card + ((range d).filter P).card := by
  have hI : Icc 1 x = Ico 1 (1 + x / d * d) ∪ Ico (1 + x / d * d) (1 + x / d * d + x % d) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    have h := Nat.div_add_mod' x d
    omega
  have hsplit : (Icc 1 x).filter P = (Ico 1 (1 + x / d * d)).filter P ∪
      (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P := by
    rw [hI, Finset.filter_union]
  have hA := periodic_count_mul P d hper (x / d)
  have hB := periodic_window P d hper (1 + x / d * d) (x % d) (Nat.mod_lt x hd).le
  have hU := Finset.card_union_le ((Ico 1 (1 + x / d * d)).filter P)
    ((Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P)
  have hL := Finset.card_le_card (Finset.subset_union_left
    (s₁ := (Ico 1 (1 + x / d * d)).filter P)
    (s₂ := (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P))
  rw [← hsplit] at hU hL
  constructor <;> omega

theorem periodic_count (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    |(((Icc 1 x).filter P).card : ℝ) - x * ((((range d).filter P).card : ℝ) / d)| ≤
      (((range d).filter P).card : ℝ) := by
  obtain ⟨h1, h2⟩ := periodic_count_nat P d hd hper x
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hq := Nat.div_add_mod' x d
  have hr := Nat.mod_lt x hd
  have h1R : ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) ≤
      (((Icc 1 x).filter P).card : ℝ) := by
    exact_mod_cast h1
  have h2R : (((Icc 1 x).filter P).card : ℝ) ≤
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) + (((range d).filter P).card : ℝ) := by
    exact_mod_cast h2
  have hxR : (x : ℝ) = ((x / d : ℕ) : ℝ) * d + ((x % d : ℕ) : ℝ) := by
    exact_mod_cast hq.symm
  have hcd : (((range d).filter P).card : ℝ) ≤ d := by
    have := Finset.card_filter_le (range d) P
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hrd : ((x % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ ((x % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcdiv0 : (0 : ℝ) ≤ (((range d).filter P).card : ℝ) / d :=
    div_nonneg (Nat.cast_nonneg _) hdR.le
  have hE : (d : ℝ) * ((((range d).filter P).card : ℝ) / d) = (((range d).filter P).card : ℝ) := by
    field_simp
  have he0 : 0 ≤ ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) :=
    mul_nonneg hr0 hcdiv0
  have he1 : ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) ≤
      (((range d).filter P).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hrd hcdiv0
    linarith
  have hkey : (x : ℝ) * ((((range d).filter P).card : ℝ) / d) =
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) +
        ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) := by
    rw [hxR]
    linear_combination ((x / d : ℕ) : ℝ) * hE
  rw [abs_le]
  constructor <;> linarith

/- ## Block P: sums of products of block weights -/

theorem ind_union (A : Finset ℕ) (M : ℕ) (R S : Finset ℕ) (k : ℕ) :
    ind A M (R ∪ S) k = ind A M R k * ind A M S k := by
  simp only [ind, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem block_lhs (A : Finset ℕ) (M : ℕ) (R P : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → ℝ) (x : ℕ) :
    ∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * ∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k := by
  have h : ∀ k, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * (ind A M (R ∪ S) k * F k) := by
    intro k
    simp only [phi, Finset.mul_sum, ind_union]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  simp only [h, Finset.mul_sum]
  exact Finset.sum_comm

theorem block_rhs (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (δ X : ℝ) :
    X * (∏ b ∈ R, (g / (b : ℝ))) * (δ * dens g P c) =
      ∑ S ∈ P.powerset, c S.card * (X * (∏ b ∈ R ∪ S, (g / (b : ℝ))) * δ) := by
  simp only [dens, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.prod_union (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP)]
  ring

theorem block_err (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (E : ℝ) :
    ∑ S ∈ P.powerset, |c S.card| * (g ^ (R ∪ S).card * E) = g ^ R.card * (E * mass g P c) := by
  simp only [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP),
    pow_add]
  ring

theorem block_step (A : Finset ℕ) (M : ℕ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ)
    (F : ℕ → ℝ) (δ E : ℝ) (x : ℕ)
    (h : ∀ S, S ⊆ P → |∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k
        - x * (∏ b ∈ R ∪ S, ((A.card : ℝ) / (b : ℝ))) * δ| ≤ (A.card : ℝ) ^ (R ∪ S).card * E) :
    |∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k)
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * (δ * dens A.card P c)| ≤
      (A.card : ℝ) ^ R.card * (E * mass A.card P c) := by
  rw [block_lhs, block_rhs _ _ _ hRP, ← block_err _ _ _ hRP, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (abs_nonneg _)

/- ## Block B: pointwise Bonferroni and Hooley inequalities -/

theorem phi_eq_sum (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    phi A M P c k =
      ∑ S ∈ (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).powerset, c S.card := by
  simp only [phi, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

theorem phi_eq_choose (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (hL : nu A M P k ≤ L) :
    phi A M P c k = ∑ i ∈ range (L + 1), c i * ((nu A M P k).choose i : ℝ) := by
  have hc : (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card = nu A M P k := rfl
  have hsub : Finset.range (nu A M P k + 1) ⊆ Finset.range (L + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [phi_eq_sum, Finset.sum_powerset_apply_card, hc, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [nsmul_eq_mul, mul_comm]
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (show nu A M P k < i by omega), zero_smul]

theorem phiU_eq (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ) :
    phi A M P (cU m) k = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((nu A M P k).choose i : ℝ) := by
  have hL : nu A M P k ≤ nu A M P k + m := Nat.le_add_right _ _
  rw [phi_eq_choose A M P (cU m) k (nu A M P k + m) hL]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (nu A M P k + m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := by
      rw [Finset.mem_range] at hi
      omega
    simp only [cU, if_pos hi']
  · intro i _ hi
    have hi' : ¬ i ≤ m := by
      rw [Finset.mem_range, not_lt] at hi
      omega
    simp only [cU, if_neg hi', zero_mul]

theorem phiE_eq (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ) :
    phi A M P (cE m) k = ((nu A M P k).choose (m + 1) : ℝ) := by
  rw [phi_eq_choose A M P (cE m) k (nu A M P k + (m + 1)) (Nat.le_add_right _ _)]
  rw [Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range]
    omega

theorem alt_choose_bounds (m n : ℕ) (hm : Even m) :
    (if n = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ∧
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ≤
        (if n = 0 then (1 : ℝ) else 0) + (n.choose (m + 1) : ℝ) := by
  rcases n with _ | n
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((0 : ℕ).choose i : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
    rw [hs]
    simp
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ) = (n.choose m : ℝ) := by
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
      push_cast at h2
      simpa [hm.neg_one_pow] using h2
    rw [hs, Nat.choose_succ_succ', if_neg (by omega : ¬ (n + 1 = 0))]
    have h0 : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (n.choose (m + 1) : ℝ) := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith

theorem phiU_bounds (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ) (hm : Even m) :
    (if nu A M P k = 0 then (1 : ℝ) else 0) ≤ phi A M P (cU m) k ∧
      phi A M P (cU m) k ≤ (if nu A M P k = 0 then (1 : ℝ) else 0) + phi A M P (cE m) k := by
  rw [phiU_eq, phiE_eq]
  exact alt_choose_bounds m _ hm

theorem sum_prod_ite_succ (n : ℕ) (e u : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), ∏ i ∈ range (n + 1), (if i = j then e i else u i) =
      (∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i)) * u n
        + (∏ i ∈ range n, u i) * e n := by
  have h1 : ∀ j ∈ range n, (∏ i ∈ range (n + 1), (if i = j then e i else u i)) =
      (∏ i ∈ range n, (if i = j then e i else u i)) * u n := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    rw [Finset.prod_range_succ, if_neg (show ¬ (n = j) by omega)]
  have h2 : ∏ i ∈ range (n + 1), (if i = n then e i else u i) = (∏ i ∈ range n, u i) * e n := by
    rw [Finset.prod_range_succ, if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => if_neg (show ¬ (i = n) by
      have := Finset.mem_range.mp hi
      omega))
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, ← Finset.sum_mul, h2]

theorem prod_ite_mul (n j : ℕ) (hj : j < n) (e u : ℕ → ℝ) :
    (∏ i ∈ range n, (if i = j then e i else u i)) * u j = e j * ∏ i ∈ range n, u i := by
  have hmem : j ∈ range n := Finset.mem_range.mpr hj
  have h1 : ∏ i ∈ (range n).erase j, (if i = j then e i else u i) =
      ∏ i ∈ (range n).erase j, u i :=
    Finset.prod_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))
  rw [← Finset.mul_prod_erase (range n) (fun i => if i = j then e i else u i) hmem,
    ← Finset.mul_prod_erase (range n) u hmem, h1, if_pos rfl]
  ring

theorem hooley (n : ℕ) (t u e : ℕ → ℝ) (h0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ u j)
    (h2 : ∀ j, u j ≤ t j + e j) :
    ∏ j ∈ range n, u j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) ≤
      ∏ j ∈ range n, t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : ∀ j, 0 ≤ u j := fun j => le_trans (h0 j) (h1 j)
    have he : ∀ j, 0 ≤ e j := fun j => by linarith [h0 j, h1 j, h2 j]
    have hU : 0 ≤ ∏ i ∈ range n, u i := Finset.prod_nonneg (fun i _ => hu i)
    have hS : 0 ≤ ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) :=
      Finset.sum_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact he i
        · exact hu i))
    rw [sum_prod_ite_succ, Finset.prod_range_succ u n, Finset.prod_range_succ t n]
    nlinarith [mul_le_mul_of_nonneg_right ih (h0 n), mul_nonneg hU (sub_nonneg.mpr (h2 n)),
      mul_nonneg hS (sub_nonneg.mpr (h1 n))]

theorem ind_sift (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j) (k : ℕ) :
    (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k then (1 : ℝ) else 0) =
      ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := by
  have hiff : (∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k) ↔ (∀ j ∈ range n, nu A M (P j) k = 0) := by
    constructor
    · intro h j hj
      unfold nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hex
      obtain ⟨a, ha, hdiv⟩ := hex
      exact h b (hPW j hb) a ha hdiv
    · intro h b hb a ha hdiv
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      have h0 := h j (Finset.mem_range.mpr hj)
      have hpos : 0 < nu A M (P j) k := by
        unfold nu
        apply Finset.card_pos.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbj, a, ha, hdiv⟩⟩
      omega
  rw [Finset.prod_boole]
  by_cases h : ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem sift_pointwise (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (k : ℕ) :
    ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k then (1 : ℝ) else 0) := by
  rw [ind_sift A M W P n hPW hcov k]
  have h0 : ∀ j, (0 : ℝ) ≤ (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := fun j => by
    split_ifs <;> norm_num
  have h1 : ∀ j, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) ≤ phi A M (P j) (cU (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).1
  have h2 : ∀ j, phi A M (P j) (cU (m j)) k ≤
      (if nu A M (P j) k = 0 then (1 : ℝ) else 0) + phi A M (P j) (cE (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).2
  have key : ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k)
      ≤ ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) :=
    hooley n (fun j => if nu A M (P j) k = 0 then (1 : ℝ) else 0)
      (fun j => phi A M (P j) (cU (m j)) k) (fun j => phi A M (P j) (cE (m j)) k) h0 h1 h2
  have hc : ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hc]
  exact key

theorem sieve_sum (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (x : ℕ) :
    ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      ((sift A M W x).card : ℝ) := by
  unfold sift
  rw [Finset.natCast_card_filter]
  have h : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ k ∈ Icc 1 x, ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k :=
    Finset.sum_comm
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  exact sift_pointwise A M W P n hPW hcov m hm k

/- ## Block R: the remainder -/

theorem mass_nonneg (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ mass g P c := by
  unfold mass
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (abs_nonneg _) (pow_nonneg hg _))

theorem mass_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    mass g P c = ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * g ^ i) := by
  unfold mass
  rw [Finset.sum_powerset_apply_card (fun i => |c i| * g ^ i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]
/- ## Block M: the main term -/

theorem esym_zero (t : ℕ → ℝ) (P : Finset ℕ) : esym t P 0 = 1 := by
  unfold esym
  simp

theorem esym_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (i : ℕ) :
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := by
  have hdisj : Disjoint (P.powersetCard (i + 1)) ((P.powersetCard i).image (insert b)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS'
    exact hb ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self b T))
  have hinj : Set.InjOn (insert b) ((P.powersetCard i : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h')
    have hT'b : b ∉ T' := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT')).1 h')
    have h1 : (insert b T).erase b = (insert b T').erase b := by rw [h]
    rwa [Finset.erase_insert hTb, Finset.erase_insert hT'b] at h1
  unfold esym
  rw [Finset.powersetCard_succ_insert hb, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp hT).1 h')
  rw [Finset.prod_insert hTb]

theorem esym_nonneg (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    0 ≤ esym t P i := by
  unfold esym
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro b hb
  exact ht b ((Finset.mem_powersetCard.mp hS).1 hb)

theorem dens_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := by
  unfold dens esym
  have hmaps : ∀ S ∈ P.powerset, S.card ∈ range (P.card + 1) := fun S hS => by
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.mem_powerset.mp hS)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

theorem dens_cU (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cU m) = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
  have hz : ∀ x, P.card < x → esym (fun b => g / (b : ℝ)) P x = 0 := by
    intro x hx
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hx, Finset.sum_empty]
  rw [dens_eq]
  calc ∑ i ∈ range (P.card + 1), cU m i * esym (fun b => g / (b : ℝ)) P i
      = ∑ i ∈ range (P.card + m + 2), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          rw [hz x (by omega), mul_zero]
    _ = ∑ i ∈ range (m + 1), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        symm
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          simp [cU, show ¬ x ≤ m by omega]
    _ = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ≤ m := by
          simp only [Finset.mem_range] at hx
          omega
        simp [cU, hx']

theorem dens_cE (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cE m) = esym (fun b => g / (b : ℝ)) P (m + 1) := by
  rw [dens_eq, Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro hn
    have hn' : P.card < m + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hn', Finset.sum_empty]
    simp

theorem altsum_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (m : ℕ) :
    ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t (insert b P) i =
      ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t P i
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
  have e1 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t (insert b P) (i + 1)
      = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t P (i + 1)
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [esym_insert t P b hb i]
    ring
  rw [show m + 2 = m + 1 + 1 from rfl]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t (insert b P) i) (m + 1),
    Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t P i) (m + 1)]
  rw [e1]
  simp only [esym_zero]
  ring

theorem bonf_aux1 (t : ℕ → ℝ) (i : ℕ) : esym t ∅ (i + 1) = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < i + 1 by simp)]
  simp

theorem bonf_aux2 (t : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t ∅ i = 1 := by
  rw [Finset.sum_range_succ']
  simp [bonf_aux1, esym_zero]

theorem bonf (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b ≤ 1) (m : ℕ) :
    (Even m → ∏ b ∈ P, (1 - t b) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i) ∧
      (Odd m → ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i ≤ ∏ b ∈ P, (1 - t b)) := by
  revert ht m
  refine Finset.induction_on P ?_ ?_
  · intro ht m
    rw [Finset.prod_empty, bonf_aux2]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · intro b P hb ih ht m
    have htb : 0 ≤ t b ∧ t b ≤ 1 := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c ∧ t c ≤ 1 := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    rw [Finset.prod_insert hb]
    have hP1 : ∏ c ∈ P, (1 - t c) ≤ 1 :=
      Finset.prod_le_one (fun c hc => by linarith [(hPt c hc).2])
        (fun c hc => by linarith [(hPt c hc).1])
    have hP0 : 0 ≤ ∏ c ∈ P, (1 - t c) :=
      Finset.prod_nonneg (fun c hc => by linarith [(hPt c hc).2])
    cases m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, esym_zero, pow_zero, one_mul]
      refine ⟨fun _ => ?_, fun h => absurd (Nat.odd_iff.mp h) (by norm_num)⟩
      nlinarith [mul_nonneg htb.1 hP0]
    | succ m' =>
      have hA : ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t (insert b P) i =
          ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t P i
            - t b * ∑ i ∈ range (m' + 1), (-1 : ℝ) ^ i * esym t P i :=
        altsum_insert t P b hb m'
      have ihA := ih hPt (m' + 1)
      have ihB := ih hPt m'
      rw [hA]
      rcases Nat.even_or_odd m' with he | ho
      · have hodd : Odd (m' + 1) := he.add_one
        refine ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hodd), fun _ => ?_⟩
        nlinarith [ihA.2 hodd, ihB.1 he, mul_nonneg htb.1 (sub_nonneg.2 (ihB.1 he))]
      · have hev : Even (m' + 1) := ho.add_one
        refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr hev)⟩
        nlinarith [ihA.1 hev, ihB.2 ho, mul_nonneg htb.1 (sub_nonneg.2 (ihB.2 ho))]

theorem pow_succ_add_le (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (i : ℕ) :
    s ^ (i + 1) + (i + 1) * u * s ^ i ≤ (s + u) ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hu)
    have h2 : 0 ≤ ((k : ℝ) + 1) * u * u * s ^ k := by positivity
    have e1 : (s + u) ^ (k + 1 + 1) = (s + u) ^ (k + 1) * (s + u) := pow_succ _ _
    have e2 : s ^ (k + 1 + 1) = s ^ k * s * s := by ring
    have e3 : s ^ (k + 1) = s ^ k * s := by ring
    rw [e3] at h1
    rw [e1, e2, e3]
    nlinarith [h1, h2]

theorem esym_le (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    esym t P i ≤ (∑ b ∈ P, t b) ^ i / (i.factorial : ℝ) := by
  revert ht i
  refine Finset.induction_on P ?_ ?_
  · intro ht i
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [bonf_aux1]
      simp
  · intro b P hb ih ht i
    have htb : 0 ≤ t b := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    have hS : 0 ≤ ∑ c ∈ P, t c := Finset.sum_nonneg hPt
    rw [Finset.sum_insert hb]
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [esym_insert t P b hb k]
      have ih1 := ih hPt (k + 1)
      have ih0 := ih hPt k
      have key := pow_succ_add_le (∑ c ∈ P, t c) (t b) hS htb k
      have hF : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have eq1 : (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
          + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ))
          = ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
              / ((k + 1).factorial : ℝ) := by
        rw [hfac]
        field_simp
      have hle : ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
            / ((k + 1).factorial : ℝ)
          ≤ (t b + ∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hF.le
        rw [add_comm (t b) (∑ c ∈ P, t c)]
        exact key
      calc esym t P (k + 1) + t b * esym t P k
          ≤ (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
              + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 htb)
        _ = _ := eq1
        _ ≤ _ := hle

theorem one_sub_ge_exp (G t : ℝ) (hG : 0 ≤ G) (ht : 0 ≤ t) (h : t * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * t)) ≤ 1 - t := by
  have h1 : 0 ≤ 1 - t := by nlinarith
  have h2 := Real.add_one_le_exp ((G + 1) * t)
  have key : 1 ≤ (1 - t) * Real.exp ((G + 1) * t) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h1, mul_nonneg ht (sub_nonneg.mpr h)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem V_ge_exp (G : ℝ) (hG : 0 ≤ G) (t : ℕ → ℝ) (P : Finset ℕ)
    (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * ∑ b ∈ P, t b)) ≤ ∏ b ∈ P, (1 - t b) := by
  have hsum : -((G + 1) * ∑ b ∈ P, t b) = ∑ b ∈ P, -((G + 1) * t b) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod (fun b _ => Real.exp_nonneg _)
    (fun b hb => one_sub_ge_exp G (t b) hG (ht b hb).1 (ht b hb).2)

theorem blk_sub (W : Finset ℕ) (j : ℕ) : blk W j ⊆ W := by
  unfold blk
  exact Finset.filter_subset _ _

theorem lo_mono {i j : ℕ} (h : i ≤ j) : lo i ≤ lo j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem blk_disj (W : Finset ℕ) (i j : ℕ) (hij : i ≠ j) : Disjoint (blk W i) (blk W j) := by
  have key : ∀ p q : ℕ, p < q → Disjoint (blk W p) (blk W q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro b hbp hbq
    have h1 : b ≤ lo (p + 1) := (Finset.mem_filter.mp hbp).2.2
    have h2 := (Finset.mem_filter.mp hbq).2.1
    have := lo_mono (show p + 1 ≤ q from hpq)
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem blk_cover (W : Finset ℕ) (n : ℕ) (hW : ∀ b ∈ W, lo 0 < b ∧ b ≤ lo n) :
    ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j := by
  intro b hb
  obtain ⟨h0, hn⟩ := hW b hb
  have : ∀ n, b ≤ lo n → ∃ j, j < n ∧ lo j < b ∧ b ≤ hi j := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h
      by_cases h' : b ≤ lo n
      · obtain ⟨j, hj, hh⟩ := ih h'
        exact ⟨j, by omega, hh⟩
      · exact ⟨n, by omega, by omega, h⟩
  obtain ⟨j, hj, hh⟩ := this n hn
  exact ⟨j, hj, Finset.mem_filter.mpr ⟨hb, hh⟩⟩

theorem prod_blk (W : Finset ℕ) (n : ℕ) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j)
    (f : ℕ → ℝ) : ∏ j ∈ range n, ∏ b ∈ blk W j, f b = ∏ b ∈ W, f b := by
  have hU : (range n).biUnion (blk W) = W := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      exact blk_sub W j hj
    · intro hb
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hbj⟩
  have hdisj : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint (blk W) :=
    fun i _ j _ hij => blk_disj W i j hij
  conv_rhs => rw [← hU]
  rw [Finset.prod_biUnion hdisj]

theorem main_term (n : ℕ) (sg V ε : ℕ → ℝ) (hV : ∀ j, 0 < V j) (hsg : ∀ j, V j ≤ sg j)
    (hε : ∀ j, 0 ≤ ε j) (hsum : ∑ j ∈ range n, ε j / V j ≤ 3 / 4) :
    1 / 4 * ∏ j ∈ range n, V j ≤
      ∏ j ∈ range n, sg j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then ε i else sg i) := by
  have hP0 : 0 ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_nonneg (fun i _ => le_trans (hV i).le (hsg i))
  have hX : ∀ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ε j / V j * ∏ i ∈ range n, sg i := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hXnn : 0 ≤ ∏ i ∈ range n, (if i = j then ε i else sg i) :=
      Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact hε i
        · exact le_trans (hV i).le (hsg i))
    have hkey := prod_ite_mul n j hjn ε sg
    have hm : (∏ i ∈ range n, (if i = j then ε i else sg i)) * V j ≤
        (∏ i ∈ range n, (if i = j then ε i else sg i)) * sg j :=
      mul_le_mul_of_nonneg_left (hsg j) hXnn
    rw [div_mul_eq_mul_div, le_div_iff₀ (hV j)]
    linarith
  have hXsum : ∑ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ∑ j ∈ range n, ε j / V j * ∏ i ∈ range n, sg i := Finset.sum_le_sum hX
  rw [← Finset.sum_mul] at hXsum
  have h2 : (∑ j ∈ range n, ε j / V j) * ∏ i ∈ range n, sg i ≤ 3 / 4 * ∏ i ∈ range n, sg i :=
    mul_le_mul_of_nonneg_right hsum hP0
  have hV' : ∏ i ∈ range n, V i ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_le_prod (fun i _ => (hV i).le) (fun i _ => hsg i)
  linarith


/- ## Tightened parameters for the two-dimensional case -/

/-- Truncation order of the block at depth `i` below the top. -/
def ord (i : ℕ) : ℕ := 4 + 2 * (i / 2)

def mm2 (n j : ℕ) : ℕ := ord (n - 1 - j)

theorem mm2_even (n j : ℕ) : Even (mm2 n j) := ⟨2 + (n - 1 - j) / 2, by unfold mm2 ord; omega⟩

theorem choose_sum_le' (p m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ range (m + 1), (p.choose i : ℝ) * t ^ i ≤ (1 + t * p) ^ m := by
  rw [add_comm 1, add_pow (t * (p : ℝ)) 1 m]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m := by
    rw [Finset.mem_range] at hi
    omega
  have h1 : (p.choose i : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow p i
  have h2 : (1 : ℝ) ≤ (m.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have h3 : 0 ≤ t ^ i := pow_nonneg ht i
  have h4 : (p.choose i : ℝ) * t ^ i ≤ (p : ℝ) ^ i * t ^ i := mul_le_mul_of_nonneg_right h1 h3
  have h5 : t ^ i * (p : ℝ) ^ i * 1 ≤ t ^ i * (p : ℝ) ^ i * (m.choose i : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (pow_nonneg (Nat.cast_nonneg p) i))
  rw [one_pow, mul_one, mul_pow]
  nlinarith [h4, h5]

theorem mass_le' (P : Finset ℕ) (c : ℕ → ℝ) (m : ℕ) (hc : ∀ i, |c i| ≤ if i ≤ m then 1 else 0) :
    mass 2 P c ≤ (1 + 2 * (P.card : ℝ)) ^ m := by
  rw [mass_eq]
  calc ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * 2 ^ i)
      ≤ ∑ i ∈ range (P.card + 1), (if i ≤ m then (P.card.choose i : ℝ) * 2 ^ i else 0) := by
        apply Finset.sum_le_sum
        intro i _
        have := hc i
        split_ifs at this ⊢ with h
        · have h' : |c i| * 2 ^ i ≤ 2 ^ i := mul_le_of_le_one_left (by positivity) this
          exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
        · have : |c i| = 0 := le_antisymm this (abs_nonneg _)
          simp [this]
    _ = ∑ i ∈ (range (P.card + 1)).filter (fun i => i ≤ m), (P.card.choose i : ℝ) * 2 ^ i :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ range (m + 1), (P.card.choose i : ℝ) * 2 ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          positivity
    _ ≤ _ := choose_sum_le' P.card m 2 (by norm_num)

theorem massU_le (P : Finset ℕ) (m : ℕ) : mass 2 P (cU m) ≤ (1 + 2 * (P.card : ℝ)) ^ m :=
  mass_le' P _ m fun i => by unfold cU; split_ifs <;> simp

theorem massE_le (P : Finset ℕ) (m : ℕ) : mass 2 P (cE m) ≤ (1 + 2 * (P.card : ℝ)) ^ (m + 1) :=
  mass_le' P _ (m + 1) fun i => by
    unfold cE
    by_cases h : i = m + 1
    · simp [h]
    · simp only [h, if_false, abs_zero]
      split_ifs <;> norm_num

theorem card_odd (P : Finset ℕ) (h : ℕ) (hP : ∀ b ∈ P, b.Prime ∧ 2 < b ∧ b ≤ 2 * h) (hh : 1 ≤ h) :
    1 + 2 * P.card ≤ 2 * h := by
  have hodd : ∀ b ∈ P, b % 2 = 1 := fun b hb => by
    rcases (hP b hb).1.eq_two_or_odd with h2 | h2
    · have := (hP b hb).2.1; omega
    · exact h2
  have : P.card ≤ (Ico 1 h).card := by
    apply Finset.card_le_card_of_injOn (fun b => b / 2)
    · intro b hb
      have := hP b hb
      have := hodd b hb
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro a ha b hb hab
      have := hodd a ha
      have := hodd b hb
      simp only at hab
      omega
  rw [Nat.card_Ico] at this
  omega

theorem wsum (n : ℕ) : ∑ j ∈ range n, 2 ^ (j + 1) * (4 + (n - 1 - j)) ≤ 10 * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ j ∈ range n, 2 ^ (j + 1) * (4 + (n + 1 - 1 - j)) =
        ∑ j ∈ range n, 2 ^ (j + 1) * (4 + (n - 1 - j)) + ∑ j ∈ range n, 2 ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show 4 + (n + 1 - 1 - j) = (4 + (n - 1 - j)) + 1 by omega]
      ring
    have g : ∀ k : ℕ, ∑ j ∈ range k, 2 ^ (j + 1) + 2 = 2 ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, pow_succ 2 (k + 1)]; omega
    have := g n
    rw [Finset.sum_range_succ, h, show n + 1 - 1 - n = 0 by omega, pow_succ 2 n]
    rw [pow_succ 2 n] at *
    omega

theorem wsum' (n : ℕ) : ∑ j ∈ range n, 2 ^ (j + 1) * mm2 n j ≤ 10 * 2 ^ n := by
  refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) (wsum n)
  unfold mm2 ord
  omega

theorem rem2 (W : Finset ℕ) (hW : ∀ b ∈ W, b.Prime ∧ 2 < b) (n : ℕ) :
    ∏ j ∈ range n, mass 2 (blk W j) (cU (mm2 n j))
        + ∑ j ∈ range n, ∏ i ∈ range n,
            mass 2 (blk W i) (if i = j then cE (mm2 n i) else cU (mm2 n i)) ≤
      ((n : ℝ) + 1) * ((2 : ℝ) ^ 2 ^ n) ^ 11 := by
  set y : ℝ := (2 : ℝ) ^ 2 ^ n with hy
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  set Q : ℕ → ℝ := fun j => (2 : ℝ) ^ (2 ^ (j + 1) * mm2 n j) with hQ
  have hZ : ∀ j, ((hi j : ℕ) : ℝ) = (2 : ℝ) ^ 2 ^ (j + 1) := fun j => by unfold hi; push_cast; rfl
  have hbase : ∀ j, 1 + 2 * ((blk W j).card : ℝ) ≤ ((hi j : ℕ) : ℝ) := by
    intro j
    obtain ⟨h, hh⟩ : ∃ h, hi j = 2 * h := by
      refine ⟨2 ^ (2 ^ (j + 1) - 1), ?_⟩
      unfold hi
      rw [← pow_succ']
      congr 1
      have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      omega
    have hpos : 0 < hi j := by unfold hi; positivity
    have := card_odd (blk W j) h (fun b hb => by
      have hb' := Finset.mem_filter.mp hb
      exact ⟨(hW b hb'.1).1, (hW b hb'.1).2, hh ▸ hb'.2.2⟩) (by omega)
    rw [← hh] at this
    exact_mod_cast this
  have hU : ∀ j, mass 2 (blk W j) (cU (mm2 n j)) ≤ Q j := by
    intro j
    refine (massU_le _ _).trans ?_
    simp only [hQ]
    rw [pow_mul, ← hZ]
    exact pow_le_pow_left₀ (by positivity) (hbase j) _
  have hE : ∀ j < n, mass 2 (blk W j) (cE (mm2 n j)) ≤ Q j * y := by
    intro j hj
    refine (massE_le _ _).trans ?_
    simp only [hQ]
    rw [pow_mul, ← hZ, pow_succ]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (hbase j) _) ((hbase j).trans ?_)
      (by positivity) (by positivity)
    rw [hZ, hy]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => by simp only [hQ]; positivity
  have hPQ : ∏ j ∈ range n, Q j ≤ y ^ 10 := by
    simp only [hQ]
    rw [Finset.prod_pow_eq_pow_sum, hy, ← pow_mul, mul_comm (2 ^ n)]
    exact pow_le_pow_right₀ (by norm_num) (wsum' n)
  have hPQ0 : 0 ≤ ∏ j ∈ range n, Q j := Finset.prod_nonneg fun j _ => hQ0 j
  have h11 : y * ∏ j ∈ range n, Q j ≤ y ^ 11 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hPQ (by linarith)
  have h1 : ∏ j ∈ range n, mass 2 (blk W j) (cU (mm2 n j)) ≤ y ^ 11 :=
    (Finset.prod_le_prod (fun j _ => mass_nonneg _ (by norm_num) _ _) (fun j _ => hU j)).trans
      ((le_mul_of_one_le_left hPQ0 hy1).trans h11)
  have h2 : ∀ j ∈ range n, ∏ i ∈ range n,
      mass 2 (blk W i) (if i = j then cE (mm2 n i) else cU (mm2 n i)) ≤ y ^ 11 := by
    intro j hj
    calc _ ≤ ∏ i ∈ range n, (if i = j then y else 1) * Q i := by
          apply Finset.prod_le_prod (fun i _ => mass_nonneg _ (by norm_num) _ _)
          intro i hi
          split_ifs
          · rw [mul_comm]; exact hE i (Finset.mem_range.mp hi)
          · rw [one_mul]; exact hU i
      _ = y * ∏ i ∈ range n, Q i := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' , if_pos hj]
      _ ≤ _ := h11
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  linarith

theorem exp_le5 : Real.exp (3 / 2) ≤ 5 := by
  have h : Real.exp (3 / 2) ^ 2 ≤ 5 ^ 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    have := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 3 ≤ (2.8 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) _
      _ ≤ _ := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

theorem sum2 (P : Finset ℕ) : ∑ b ∈ P, (2 : ℝ) / (b : ℝ) = 2 * ∑ b ∈ P, 1 / (b : ℝ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem V5 (P : Finset ℕ) (hP : ∀ b ∈ P, 100 ≤ b) (hs : ∑ b ∈ P, 1 / (b : ℝ) ≤ 7 / 10) :
    1 ≤ 5 * ∏ b ∈ P, (1 - (2 : ℝ) / (b : ℝ)) := by
  have hV := V_ge_exp (1 / 20) (by norm_num) (fun b => (2 : ℝ) / (b : ℝ)) P (fun b hb => by
    have : (100 : ℝ) ≤ b := by exact_mod_cast hP b hb
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith)
  simp only [sum2] at hV
  have h1 : Real.exp (-(3 / 2)) ≤ ∏ b ∈ P, (1 - (2 : ℝ) / (b : ℝ)) :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hV
  have h2 : Real.exp (3 / 2) * Real.exp (-(3 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (1 : ℝ) = Real.exp (3 / 2) * Real.exp (-(3 / 2)) := h2.symm
    _ ≤ 5 * Real.exp (-(3 / 2)) := mul_le_mul_of_nonneg_right exp_le5 (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by norm_num)

theorem tail_bound (l : ℕ) :
    5 * ((7 / 5 : ℝ) ^ (4 + 2 * l + 1) / ((4 + 2 * l + 1).factorial : ℝ)) ≤ 1 / 4 / 16 ^ l := by
  induction l with
  | zero => norm_num [Nat.factorial]
  | succ l ih =>
    rw [show 4 + 2 * (l + 1) + 1 = (4 + 2 * l + 1) + 1 + 1 by ring]
    generalize hk : 4 + 2 * l + 1 = k at ih
    have hk5 : 5 ≤ k := by omega
    have hk5' : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have hF : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    have e : 5 * ((7 / 5 : ℝ) ^ (k + 1 + 1) / ((k + 1 + 1).factorial : ℝ)) =
        5 * ((7 / 5 : ℝ) ^ k / (k.factorial : ℝ)) * ((49 / 25) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [e]
    have hr : (49 / 25 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 1)) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ (1 / 4 / 16 ^ l) * (1 / 16) := mul_le_mul ih hr (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp

noncomputable def loss (i : ℕ) : ℝ := if i < 2 then 1 / 4 else (1 / 4) * (1 / 2 : ℝ) ^ i

theorem tail_le_loss (i : ℕ) : (1 / 4 : ℝ) / 16 ^ (i / 2) ≤ loss i := by
  unfold loss
  split_ifs with h
  · rw [show i / 2 = 0 by omega]; norm_num
  · rw [one_div_pow, mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem loss_sum (n : ℕ) : ∑ j ∈ range n, loss (n - 1 - j) ≤ 3 / 4 := by
  have hr : ∑ j ∈ range n, loss (n - 1 - j) = ∑ i ∈ range n, loss i :=
    Finset.sum_range_reflect loss n
  rw [hr]
  -- bound via an explicit potential
  have key : ∀ n : ℕ, ∑ i ∈ range n, loss i + (if n = 0 then 3 / 4 else if n = 1 then 1 / 2
      else (1 / 2) * (1 / 2 : ℝ) ^ n + 1 / 8) ≤ 3 / 4 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      rcases n with _ | _ | n
      · norm_num [loss] at ih ⊢
      · norm_num [loss] at ih ⊢
      · rw [if_neg (by omega), if_neg (by omega)] at ih ⊢
        have hl : loss (n + 1 + 1) = (1 / 4) * (1 / 2 : ℝ) ^ (n + 1 + 1) := if_neg (by omega)
        rw [hl, pow_succ (1 / 2 : ℝ) (n + 1 + 1)]
        linarith
  have := key n
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  split_ifs at this <;> linarith

theorem eps2 (P : Finset ℕ) (hP : ∀ b ∈ P, 100 ≤ b) (hs : ∑ b ∈ P, 1 / (b : ℝ) ≤ 7 / 10) (i : ℕ) :
    dens 2 P (cE (ord i)) / ∏ b ∈ P, (1 - (2 : ℝ) / (b : ℝ)) ≤ loss i := by
  have hV := V5 P hP hs
  have hV0 : 0 < ∏ b ∈ P, (1 - (2 : ℝ) / (b : ℝ)) := by linarith
  rw [div_le_iff₀ hV0, dens_cE]
  have hnn : ∀ b ∈ P, (0 : ℝ) ≤ 2 / (b : ℝ) := fun b _ => by positivity
  have h1 := esym_le (fun b => (2 : ℝ) / (b : ℝ)) P hnn (ord i + 1)
  simp only [sum2] at h1
  have h0 : 0 ≤ 2 * ∑ b ∈ P, 1 / (b : ℝ) := by positivity
  have h2 : (2 * ∑ b ∈ P, 1 / (b : ℝ)) ^ (ord i + 1) / ((ord i + 1).factorial : ℝ) ≤
      (7 / 5 : ℝ) ^ (ord i + 1) / ((ord i + 1).factorial : ℝ) := by
    gcongr
    linarith
  have h3 : 5 * ((7 / 5 : ℝ) ^ (ord i + 1) / ((ord i + 1).factorial : ℝ)) ≤ loss i :=
    (tail_bound (i / 2)).trans (tail_le_loss i)
  have h4 : (0 : ℝ) ≤ (7 / 5 : ℝ) ^ (ord i + 1) / ((ord i + 1).factorial : ℝ) := by positivity
  calc _ ≤ (7 / 5 : ℝ) ^ (ord i + 1) / ((ord i + 1).factorial : ℝ) := h1.trans h2
    _ ≤ (7 / 5 : ℝ) ^ (ord i + 1) / ((ord i + 1).factorial : ℝ) *
        (5 * ∏ b ∈ P, (1 - (2 : ℝ) / (b : ℝ))) := le_mul_of_one_le_right h4 hV
    _ = (5 * ((7 / 5 : ℝ) ^ (ord i + 1) / ((ord i + 1).factorial : ℝ))) *
        ∏ b ∈ P, (1 - (2 : ℝ) / (b : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hV0.le

theorem main2 (W : Finset ℕ) (hW : ∀ b ∈ W, 100 ≤ b) (n : ℕ)
    (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j)
    (hs : ∀ j, ∑ b ∈ blk W j, 1 / (b : ℝ) ≤ 7 / 10) :
    1 / 4 * ∏ b ∈ W, (1 - (2 : ℝ) / (b : ℝ)) ≤
      ∏ j ∈ range n, dens 2 (blk W j) (cU (mm2 n j))
        - ∑ j ∈ range n, ∏ i ∈ range n,
            dens 2 (blk W i) (if i = j then cE (mm2 n i) else cU (mm2 n i)) := by
  have hP : ∀ j, ∀ b ∈ blk W j, 100 ≤ b := fun j b hb => hW b (blk_sub W j hb)
  have hV : ∀ j, 0 < ∏ b ∈ blk W j, (1 - (2 : ℝ) / (b : ℝ)) := fun j => by
    linarith [V5 _ (hP j) (hs j)]
  have hsg : ∀ j, ∏ b ∈ blk W j, (1 - (2 : ℝ) / (b : ℝ)) ≤ dens 2 (blk W j) (cU (mm2 n j)) := by
    intro j
    rw [dens_cU]
    refine (bonf (fun b => (2 : ℝ) / (b : ℝ)) _ (fun b hb => ?_) _).1 (mm2_even n j)
    have : (100 : ℝ) ≤ b := by exact_mod_cast hP j b hb
    exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hε : ∀ j, 0 ≤ dens 2 (blk W j) (cE (mm2 n j)) := fun j => by
    rw [dens_cE]; exact esym_nonneg _ _ (fun b _ => by positivity) _
  have hmt := main_term n (fun j => dens 2 (blk W j) (cU (mm2 n j)))
    (fun j => ∏ b ∈ blk W j, (1 - (2 : ℝ) / (b : ℝ)))
    (fun j => dens 2 (blk W j) (cE (mm2 n j))) hV hsg hε
    ((Finset.sum_le_sum fun j _ => eps2 _ (hP j) (hs j) (n - 1 - j)).trans (loss_sum n))
  have hkey : ∀ j, ∏ i ∈ range n, dens 2 (blk W i) (if i = j then cE (mm2 n i) else cU (mm2 n i))
      = ∏ i ∈ range n, (if i = j then dens 2 (blk W i) (cE (mm2 n i))
          else dens 2 (blk W i) (cU (mm2 n i))) := by
    intro j
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [← prod_blk W n hcov, Finset.sum_congr rfl fun j _ => hkey j]
  exact hmt

theorem growth (n : ℕ) (hn : 10 ≤ n) : 8 * (n + 1) * 5 ^ n ≤ 2 ^ 2 ^ n := by
  have h1 : ∀ n : ℕ, 8 * (n + 1) * 5 ^ n ≤ 2 ^ (4 * n + 4) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show 4 * (n + 1) + 4 = (4 * n + 4) + 4 by ring, pow_add, pow_succ 5]
      calc 8 * (n + 1 + 1) * (5 ^ n * 5) ≤ 16 * (8 * (n + 1) * 5 ^ n) := by nlinarith [Nat.zero_le (5 ^ n)]
        _ ≤ 16 * 2 ^ (4 * n + 4) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  have h2 : 4 * n + 4 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n _ ih => rw [pow_succ]; omega
  exact (h1 n).trans (Nat.pow_le_pow_right (by norm_num) h2)

theorem final2 (n : ℕ) (hn : 10 ≤ n) (V S : ℝ) (hV : 1 ≤ (5 : ℝ) ^ n * V)
    (hS : ((2 : ℝ) ^ 2 ^ n) ^ 12 * (1 / 4 * V) - ((n : ℝ) + 1) * ((2 : ℝ) ^ 2 ^ n) ^ 11 ≤ S) :
    0 < S := by
  have hg : 8 * ((n : ℝ) + 1) * 5 ^ n ≤ (2 : ℝ) ^ 2 ^ n := by exact_mod_cast growth n hn
  generalize (2 : ℝ) ^ 2 ^ n = y at hg hS
  have h5 : (0 : ℝ) < 5 ^ n := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hV0 : 0 < V := by
    by_contra h
    nlinarith
  have h8 : 8 * ((n : ℝ) + 1) ≤ y * V := by
    calc 8 * ((n : ℝ) + 1) ≤ 8 * ((n : ℝ) + 1) * (5 ^ n * V) :=
          le_mul_of_one_le_right (by positivity) hV
      _ = 8 * ((n : ℝ) + 1) * 5 ^ n * V := by ring
      _ ≤ y * V := mul_le_mul_of_nonneg_right hg hV0.le
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hg
  have hy11 : 0 < y ^ 11 := by positivity
  have : 0 < (((n : ℝ) + 1)) * y ^ 11 := by positivity
  have e : y ^ 12 * (1 / 4 * V) = (y * V) / 4 * y ^ 11 := by ring
  rw [e] at hS
  have : 2 * ((n : ℝ) + 1) * y ^ 11 ≤ (y * V) / 4 * y ^ 11 :=
    mul_le_mul_of_nonneg_right (by linarith) hy11.le
  linarith

end OMA.Brun

namespace Erdos853Sieve
open Finset OMA.Brun

/-- Admissibility for offsets of any size. -/
private def Local (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
  (∀ b ∈ W, Set.InjOn (fun a : ℕ => (a : ZMod b)) (A : Set ℕ)) ∧
  (W : Set ℕ).Pairwise Nat.Coprime ∧ ∀ b ∈ W, N < b ∧ M.Coprime b

private theorem residueCount (A : Finset ℕ) (M b : ℕ)
    (inj : Set.InjOn (fun a : ℕ => (a : ZMod b)) (A : Set ℕ)) (hb : 0 < b)
    (hc : Nat.Coprime M b) :
    ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r)).card = A.card := by
  choose f hf using fun a => hit_exists M b a (by omega) hc
  have himg : (range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r) = A.image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, a, ha, hdvd⟩
      exact ⟨a, ha, (hit_inj M b a r (f a) hc hr (hf a).1 hdvd (hf a).2).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hf a).1, a, ha, (hf a).2⟩
  rw [himg, Finset.card_image_of_injOn]
  intro a ha a' ha' heq
  have h1 := (hf a).2
  rw [heq] at h1

  have h2 := (hf a').2
  have z1 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
  have z2 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
  push_cast at z1 z2
  exact inj ha ha' (add_right_cancel (z1.trans z2.symm))

private theorem periodCount (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (S : Finset ℕ) (hS : S ⊆ W) :
    ((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k)).card =
      A.card ^ S.card := by
  revert hS
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert b S hbS ih =>
    intro hS
    have hbW : b ∈ W := hS (Finset.mem_insert_self b S)
    have hSW : S ⊆ W := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ih' := ih hSW
    have hbN := (hadm.2.2 b hbW).1
    have hc : Nat.Coprime M b := (hadm.2.2 b hbW).2
    have hbpos : 0 < b := by omega
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => by
      have := (hadm.2.2 x (hSW hx)).1
      omega)
    have hcop : Nat.Coprime b (∏ x ∈ S, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      apply hadm.2.1 (Finset.mem_coe.mpr hbW) (Finset.mem_coe.mpr (hSW hx))
      rintro rfl
      exact hbS hx
    have hfilt : (range (b * ∏ x ∈ S, x)).filter (fun k => ∀ y ∈ insert b S, ∃ a ∈ A, y ∣ a + M * k) =
        (range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + M * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x))) := by
      apply Finset.filter_congr
      intro k _
      have hb' : (∃ a ∈ A, b ∣ a + M * k) ↔ (∃ a ∈ A, b ∣ a + M * (k % b)) := by
        simp only [hit_mod]
      have hS' : (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * k) ↔
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x)) := by
        constructor
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mpr hd⟩
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mp hd⟩
      simp only [Finset.forall_mem_insert]
      exact and_congr hb' hS'
    have hcrt : ((range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + M * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x)))).card =
        ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r)).card *
          ((range (∏ x ∈ S, x)).filter (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * r)).card :=
      crt_card b (∏ x ∈ S, x) hcop hbpos hSpos (fun r => ∃ a ∈ A, b ∣ a + M * r)
        (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * r)
    rw [Finset.prod_insert hbS, Finset.card_insert_of_notMem hbS, pow_succ', hfilt, hcrt,
      residueCount A M b (hadm.1 b hbW) hbpos hc, ih']

private theorem countBound (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (S : Finset ℕ) (hS : S ⊆ W) (x : ℕ) :
    |∑ k ∈ Icc 1 x, ind A M S k - x * ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ))| ≤
      (A.card : ℝ) ^ S.card := by
  have hdpos : 0 < ∏ b ∈ S, b := Finset.prod_pos (fun b hb => by
    have := (hadm.2.2 b (hS hb)).1
    omega)
  have key : ∀ k, ∀ b ∈ S, ∀ a, b ∣ a + M * (k + ∏ c ∈ S, c) ↔ b ∣ a + M * k := by
    intro k b hb a
    have hbd : b ∣ ∏ c ∈ S, c := Finset.dvd_prod_of_mem (fun c => c) hb
    have h := hit_mod_of_dvd b (∏ c ∈ S, c) a M (k + ∏ c ∈ S, c) hbd
    rw [Nat.add_mod_right, hit_mod_of_dvd b (∏ c ∈ S, c) a M k hbd] at h
    exact h.symm
  have hper : ∀ k, (∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * (k + ∏ c ∈ S, c)) ↔
      (∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k) := by
    intro k
    constructor
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mp hd⟩
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mpr hd⟩
  have hpc := periodic_count (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k) (∏ c ∈ S, c) hdpos hper x
  have hcard : ((((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k)).card : ℕ) : ℝ) =
      (A.card : ℝ) ^ S.card := by
    rw [periodCount A N M W hadm S hS]
    push_cast
    ring
  have hprod : ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ)) =
      (A.card : ℝ) ^ S.card / ((∏ b ∈ S, b : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  simp only [ind, Finset.sum_boole]
  rw [hprod]
  rw [hcard] at hpc
  exact hpc

private theorem productMain (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) (R : Finset ℕ) (hR : R ⊆ W) (hRP : ∀ j, j < n → Disjoint R (P j)) :
    |∑ k ∈ Icc 1 x, ind A M R k * ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      (A.card : ℝ) ^ R.card * ∏ j ∈ range n, mass A.card (P j) (c j) := by
  induction n generalizing R with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one]
    exact countBound A N M W hadm R hR x
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact block_step A M R (P n) (hRP n (Nat.lt_succ_self n)) (c n)
      (fun k => ∏ j ∈ range n, phi A M (P j) (c j) k)
      (∏ j ∈ range n, dens A.card (P j) (c j)) (∏ j ∈ range n, mass A.card (P j) (c j)) x
      (fun S hS => ih (R ∪ S) (Finset.union_subset hR (hS.trans (hPW n)))
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hRP j (by omega), Finset.disjoint_of_subset_left hS (hdisj n j (by omega))⟩))


private theorem productCount (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) :
    |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      ∏ j ∈ range n, mass A.card (P j) (c j) := by
  have h := productMain A N M W hadm P hPW hdisj c x n ∅ (Finset.empty_subset _)
    (fun j _ => Finset.disjoint_empty_left _)
  simpa [ind] using h


private theorem localSieve (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Local A N M W)
    (P : ℕ → Finset ℕ) (n : ℕ) (hPW : ∀ j, P j ⊆ W)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (x : ℕ) :
    x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
          - ∑ j ∈ range n, ∏ i ∈ range n,
              dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
        - (∏ j ∈ range n, mass A.card (P j) (cU (m j))
          + ∑ j ∈ range n, ∏ i ∈ range n,
              mass A.card (P i) (if i = j then cE (m i) else cU (m i))) ≤
      ((sift A M W x).card : ℝ) := by
  have h0 : |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))| ≤
        ∏ j ∈ range n, mass A.card (P j) (cU (m j)) :=
    productCount A N M W hadm P hPW hdisj (fun j => cU (m j)) x n
  have h1 : ∀ j, |∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      - x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))| ≤
        ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    fun j => productCount A N M W hadm P hPW hdisj (fun i => if i = j then cE (m i) else cU (m i)) x n
  have hs := sieve_sum A M W P n hPW hcov m hm x
  have hl : x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∏ j ∈ range n, mass A.card (P j) (cU (m j))
      ≤ ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k := by
    have := (abs_le.mp h0).1
    linarith
  have hu : ∀ j, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    intro j
    have := (abs_le.mp (h1 j)).2
    linarith
  have hsumu : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i))) :=
    Finset.sum_le_sum (fun j _ => hu j)
  have hsplit : ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∑ j ∈ range n, ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hD : x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
        - x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    mul_sub _ _ _
  linarith

theorem log_lo (j : ℕ) : Real.log ((lo j : ℕ) : ℝ) = (2 : ℝ) ^ j * Real.log 2 := by
  unfold lo
  push_cast
  rw [Real.log_pow]
  push_cast
  rfl

theorem blk_sum2 (C : ℝ) (hC : 0 < C)
    (hM : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |∑ p ∈ E424.primesIoc u v, 1 / (p : ℝ) - Real.log (Real.log v / Real.log u)| ≤
        C / Real.log u)
    (J : ℕ) (hJ : 400 * C ≤ 2 ^ J) (W : Finset ℕ) (hW : ∀ b ∈ W, b.Prime ∧ lo J < b) (j : ℕ) :
    ∑ b ∈ blk W j, 1 / (b : ℝ) ≤ 7 / 10 := by
  by_cases hj : J ≤ j
  swap
  · have : blk W j = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
      have hb' := Finset.mem_filter.mp hb
      have h1 : b ≤ lo (j + 1) := hb'.2.2
      have := (hW b hb'.1).2
      have := lo_mono (show j + 1 ≤ J by omega)
      omega
    rw [this]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hu2 : (2 : ℝ) ≤ ((lo j : ℕ) : ℝ) := by
    have : 2 ≤ lo j := lo_mono (Nat.zero_le j)
    exact_mod_cast this
  have huv : ((lo j : ℕ) : ℝ) ≤ ((hi j : ℕ) : ℝ) := by
    exact_mod_cast (lo_mono (Nat.le_succ j) : lo j ≤ hi j)
  have h := (abs_le.mp (hM _ _ hu2 huv)).2
  have hlu := log_lo j
  have hlv : Real.log ((hi j : ℕ) : ℝ) = 2 * Real.log ((lo j : ℕ) : ℝ) := by
    change Real.log ((lo (j + 1) : ℕ) : ℝ) = _
    rw [log_lo, hlu, pow_succ]; ring
  have hpos : 0 < Real.log ((lo j : ℕ) : ℝ) := by rw [hlu]; positivity
  rw [hlv, mul_div_assoc, div_self hpos.ne', mul_one] at h
  have hJj : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hCl : C / Real.log ((lo j : ℕ) : ℝ) ≤ 1 / 200 := by
    rw [div_le_iff₀ hpos, hlu]
    have : (2 : ℝ) ^ j * (0.69 : ℝ) ≤ 2 ^ j * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hsub : blk W j ⊆ E424.primesIoc ((lo j : ℕ) : ℝ) ((hi j : ℕ) : ℝ) := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    unfold E424.primesIoc
    rw [Nat.floor_natCast, Nat.floor_natCast]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hb'.2, (hW b hb'.1).1⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p : ℝ)) hsub
    (fun _ _ _ => by positivity)
  linarith

theorem lower2 (A W : Finset ℕ) (M n : ℕ) (two : A.card = 2) (adm : Local A 2 M W)
    (hn : 10 ≤ n) (hW : ∀ b ∈ W, b.Prime ∧ 100 ≤ b ∧ b ≤ lo n)
    (hs : ∀ j, ∑ b ∈ blk W j, 1 / (b : ℝ) ≤ 7 / 10) : (sift A M W ((2 ^ 2 ^ n) ^ 12)).Nonempty := by
  have hcov := blk_cover W n fun b hb => ⟨by
    have := (hW b hb).2.1
    change 2 < b
    omega, (hW b hb).2.2⟩
  have lower := localSieve A 2 M W adm (blk W) n (blk_sub W) (blk_disj W) hcov (mm2 n)
    (mm2_even n) ((2 ^ 2 ^ n) ^ 12)
  rw [two] at lower
  push_cast at lower
  have model := main2 W (fun b hb => (hW b hb).2.1) n hcov hs
  have errors := rem2 W (fun b hb => ⟨(hW b hb).1, by have := (hW b hb).2.1; omega⟩) n
  have hV : 1 ≤ (5 : ℝ) ^ n * ∏ b ∈ W, (1 - (2 : ℝ) / (b : ℝ)) := by
    rw [← prod_blk W n hcov]
    have : (5 : ℝ) ^ n = ∏ _j ∈ range n, (5 : ℝ) := by simp
    rw [this, ← Finset.prod_mul_distrib]
    calc (1 : ℝ) = ∏ _j ∈ range n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
        (fun j _ => V5 _ (fun b hb => (hW b (blk_sub W j hb)).2.1) (hs j))
  have est := mul_le_mul_of_nonneg_left model (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ 2 ^ n) ^ 12)
  have pos := final2 n hn _ _ hV ((sub_le_sub est errors).trans lower)
  exact Finset.card_pos.mp (by exact_mod_cast pos)

open Nat
private def sieved (M y : ℕ) := ((y+1).primesBelow).filter fun p => ¬p ∣ M

private theorem padded_offsets (B d y : ℕ) :
    ∃ e : ℕ, B<e ∧ ∀ p : ℕ, p.Prime → p ≤ y →
      ¬ B ≡ e [MOD p] ∧ (p ∣ d ∨ B+d ≡ e [MOD p]) := by
  let f (p : ℕ) := if p ∣ d then B+1 else B+d
  obtain ⟨z,hz⟩ := Erdos853Covering.crt_on_primes (Nat.primesLE y) (fun _ hp => (Nat.mem_primesLE.mp hp).2) f
  let e := z+(B+1)*primorial y
  have room := Nat.le_mul_of_pos_right (B+1) (primorial_pos y)
  refine ⟨e,by dsimp [e]; omega,?_⟩
  intro p hp small
  have pd := (hp.dvd_primorial_iff).mpr small
  have he : e ≡ f p [MOD p] := by
    have e0 : e ≡ z [MOD p] := by
      change (z+(B+1)*primorial y) % p = z%p
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right pd _), Nat.add_zero, Nat.mod_mod]
    exact e0.trans (hz p (Nat.mem_primesLE.mpr ⟨small,hp⟩))
  by_cases divides : p ∣ d
  · rw [show f p = B+1 from if_pos divides] at he
    refine ⟨?_, Or.inl divides⟩
    intro eq
    have bad : p ∣ 1 := by
      have zc' : B+0 ≡ B+1 [MOD p] := by simpa using eq.trans he
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B zc').symm
    exact hp.not_dvd_one bad
  · rw [show f p = B+d from if_neg divides] at he
    refine ⟨?_,Or.inr he.symm⟩
    intro eq
    have zc' : B+0 ≡ B+d [MOD p] := by simpa using eq.trans he
    exact divides (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' B zc').symm)


theorem exists_J (C : ℝ) : ∃ J : ℕ, 10 ≤ J ∧ 400 * C ≤ 2 ^ J := by
  obtain ⟨k, hk⟩ := exists_nat_gt (400 * C)
  refine ⟨k + 10, by omega, hk.le.trans ?_⟩
  exact_mod_cast (show k ≤ 2 ^ (k + 10) from
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem roughPairs : ∃ T : ℕ, ∀ n M B d : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ≤ T → p ∣ M) →
    B.Coprime M → (B+d).Coprime M →
    ∃ k ∈ Finset.Icc 1 ((2^2^n)^12), ∀ p : ℕ, p.Prime → p ≤ 2^2^n →
      ¬p ∣ B+M*k ∧ ¬p ∣ (B+d)+M*k := by
  classical
  obtain ⟨C, hC, hM⟩ := E424.T10Aux.mertens_bound
  obtain ⟨J, hJ10, hJ⟩ := exists_J C
  refine ⟨lo J, ?_⟩
  intro n M B d _ pre left right
  have hT : 100 ≤ lo J := le_trans (by norm_num : 100 ≤ 2 ^ 7)
    (Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num : 7 ≤ 2 ^ 10)
      (Nat.pow_le_pow_right (by norm_num) hJ10)))
  let W := sieved M (2 ^ 2 ^ n)
  have info {p : ℕ} (h : p ∈ W) : p.Prime ∧ p ≤ 2 ^ 2 ^ n ∧ ¬p ∣ M := by
    obtain ⟨p0,p1⟩ := Finset.mem_filter.mp h
    obtain ⟨l,pr⟩ := mem_primesBelow.mp p0
    exact ⟨pr,by omega,p1⟩
  have big : ∀ p ∈ W, lo J < p := fun p hp => by
    by_contra! h
    exact (info hp).2.2 (pre p (info hp).1 h)
  have small : ∀ p k : ℕ, p.Prime → p ∣ M → ¬p ∣ B+M*k ∧ ¬p ∣ (B+d)+M*k := by
    intro p k pr div
    have term : p ∣ M*k := dvd_mul_of_dvd_left div _
    constructor
    · exact fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,(Nat.dvd_add_iff_left term).mpr h,div⟩) left
    · exact fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,(Nat.dvd_add_iff_left term).mpr h,div⟩) right
  by_cases hnJ : n ≤ J
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ (by positivity)⟩, fun p pr sm => ?_⟩
    exact small p 1 pr (pre p pr (sm.trans (lo_mono hnJ)))
  obtain ⟨e,eb,padded⟩ := padded_offsets B d (2 ^ 2 ^ n)
  let A : Finset ℕ := {B,e}
  have two : A.card=2 := by simp [A,eb.ne]
  have adm : Local A 2 M W := by
    refine ⟨?_,?_,?_⟩
    · intro p pw
      obtain ⟨pr,sm,-⟩ := info pw
      have ne := (padded p pr sm).1
      intro u hu v hv eq
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
      simp only [A,Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · rfl
      · exact (ne h).elim
      · exact (ne h.symm).elim
      · rfl
    · intro p hp q hq neq
      exact ((info hp).1.coprime_iff_not_dvd).mpr fun h => neq ((Nat.prime_dvd_prime_iff_eq (info hp).1 (info hq).1).mp h)
    · intro p pw
      obtain ⟨pr,-,nd⟩ := info pw
      exact ⟨by have := big p pw; omega,(pr.coprime_iff_not_dvd.mpr nd).symm⟩
  obtain ⟨k,hk⟩ := lower2 A W M n two adm (by omega)
    (fun p hp => ⟨(info hp).1, by have := big p hp; omega, (info hp).2.1⟩)
    (blk_sum2 C hC hM J hJ W fun p hp => ⟨(info hp).1, big p hp⟩)
  obtain ⟨ki,avoid⟩ := Finset.mem_filter.mp hk
  refine ⟨k,ki,?_⟩
  intro p pr sm
  by_cases div : p ∣ M
  · exact small p k pr div
  · have pw : p ∈ W := Finset.mem_filter.mpr ⟨mem_primesBelow.mpr ⟨by omega,pr⟩,div⟩
    have l := avoid p pw B (by simp [A])
    have r := avoid p pw e (by simp [A])
    refine ⟨l,?_⟩
    rcases (padded p pr sm).2 with dup|sep
    · intro h
      apply l
      rw [show (B+d)+M*k = (B+M*k)+d by omega] at h
      exact (Nat.dvd_add_iff_left dup).mpr h
    · exact fun h => r (((sep.add_right (M*k)).dvd_iff dvd_rfl).mp h)

end Erdos853Sieve

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R3_H2_R1.H2 :=
  Erdos853Sieve.roughPairs
