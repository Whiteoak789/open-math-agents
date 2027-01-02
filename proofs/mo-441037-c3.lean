import OMAStatements.S_mo_441037_c3

/-!
Complete proof of OMA.S_mo_441037_c3.main for MathOverflow 441037.

The real mild-solution predicates `flow`, `innovation`, and `Realizes` are
reused from `mo-441037-c2`, and the proof builds a continuous-path real
Brownian motion via the Levy-Ciesielski Schauder series on a countable product
of standard Gaussians, then constructs both real and complex mild solutions by
deterministic time change and proves the matching ODE necessity bounds.
-/

namespace OMA.P_mo_441037_c3

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_441037_c3
open scoped ENNReal NNReal BigOperators



noncomputable def tent (k j : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt 2) ^ k *
    max 0 ((2 : ℝ)⁻¹ ^ (k + 1) - |t - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)|)

noncomputable def dyadAvg (n j : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 ((2 : ℝ) ^ n * s - (j : ℝ)))

lemma tent_continuous (k j : ℕ) : Continuous (tent k j) := by
  unfold tent
  fun_prop

lemma tent_nonneg (k j : ℕ) (t : ℝ) : 0 ≤ tent k j t := by
  unfold tent
  positivity

lemma tent_le (k j : ℕ) (t : ℝ) :
    tent k j t ≤ (2 : ℝ)⁻¹ * (Real.sqrt 2 * (2 : ℝ)⁻¹) ^ k := by
  unfold tent
  have h1 : max 0 ((2 : ℝ)⁻¹ ^ (k + 1) - |t - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)|) ≤
      (2 : ℝ)⁻¹ ^ (k + 1) := by
    apply max_le
    · positivity
    · linarith [abs_nonneg (t - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1))]
  calc
    (Real.sqrt 2) ^ k *
        max 0 ((2 : ℝ)⁻¹ ^ (k + 1) - |t - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)|)
      ≤ (Real.sqrt 2) ^ k * (2 : ℝ)⁻¹ ^ (k + 1) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 : ℝ)⁻¹ * (Real.sqrt 2 * (2 : ℝ)⁻¹) ^ k := by
        rw [pow_succ, mul_pow]
        ring

lemma tent_zero (k j : ℕ) : tent k j 0 = 0 := by
  unfold tent
  have h : (2 : ℝ)⁻¹ ^ (k + 1) - |0 - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)| ≤ 0 := by
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hj : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [pow_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num) (k + 1)]
  rw [max_eq_left h, mul_zero]

lemma tent_one (k j : ℕ) (hj : j < 2 ^ k) : tent k j 1 = 0 := by
  unfold tent
  have h1 : (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 - (2 : ℝ)⁻¹ ^ (k + 1) := by
    have hj2 : 2 * j + 2 ≤ 2 ^ (k + 1) := by
      rw [pow_succ]
      omega
    have hj2' : (2 * (j : ℝ) + 2) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hj2
    have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have hmul : (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    nlinarith
  have h2 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ |1 - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)| := by
    rw [abs_of_nonneg (by linarith [pow_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num) (k + 1)])]
    linarith
  rw [max_eq_left (by linarith), mul_zero]

lemma tent_disjoint {k j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (t : ℝ) :
    tent k j₁ t = 0 ∨ tent k j₂ t = 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
  have habs1 : |t - (2 * (j₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)| < (2 : ℝ)⁻¹ ^ (k + 1) := by
    by_contra hc
    push Not at hc
    apply h1
    unfold tent
    rw [max_eq_left (by linarith), mul_zero]
  have habs2 : |t - (2 * (j₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)| < (2 : ℝ)⁻¹ ^ (k + 1) := by
    by_contra hc
    push Not at hc
    apply h2
    unfold tent
    rw [max_eq_left (by linarith), mul_zero]
  have hdiff : |(2 * (j₁ : ℝ) - 2 * (j₂ : ℝ)) * (2 : ℝ)⁻¹ ^ (k + 1)| <
      2 * (2 : ℝ)⁻¹ ^ (k + 1) := by
    have heq : (2 * (j₁ : ℝ) - 2 * (j₂ : ℝ)) * (2 : ℝ)⁻¹ ^ (k + 1) =
        (t - (2 * (j₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)) -
        (t - (2 * (j₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)) := by ring
    rw [heq]
    calc
      |(t - (2 * (j₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)) -
          (t - (2 * (j₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1))|
        ≤ |t - (2 * (j₂ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)| +
          |t - (2 * (j₁ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1)| := abs_sub _ _
      _ < 2 * (2 : ℝ)⁻¹ ^ (k + 1) := by linarith
  rw [abs_mul, abs_of_pos hpos] at hdiff
  have hdiff2 : |2 * (j₁ : ℝ) - 2 * (j₂ : ℝ)| < 2 := by nlinarith
  have hcases : j₁ < j₂ ∨ j₂ < j₁ := Nat.lt_or_gt_of_ne hne
  rcases hcases with hlt | hlt
  · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)] at hdiff2
    linarith
  · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hlt
    rw [abs_of_pos (by linarith)] at hdiff2
    linarith

lemma dyadAvg_add_half (n j : ℕ) (s : ℝ) :
    (dyadAvg (n + 1) (2 * j) s + dyadAvg (n + 1) (2 * j + 1) s) / 2 = dyadAvg n j s := by
  unfold dyadAvg
  push_cast
  have hx : (2 : ℝ) ^ (n + 1) * s - 2 * (j : ℝ) = 2 * ((2 : ℝ) ^ n * s - (j : ℝ)) := by
    rw [pow_succ]; ring
  set x : ℝ := (2 : ℝ) ^ n * s - (j : ℝ)
  have h1 : (2 : ℝ) ^ (n + 1) * s - 2 * (j : ℝ) = 2 * x := hx
  have h2 : (2 : ℝ) ^ (n + 1) * s - (2 * (j : ℝ) + 1) = 2 * x - 1 := by linarith
  rw [h1, h2]
  by_cases hx0 : x ≤ 0
  · simp [max_eq_left (by linarith : 2 * x ≤ 0), max_eq_left (by linarith : 2 * x - 1 ≤ 0),
      max_eq_left hx0]
  · by_cases hx1 : 2 * x ≤ 1
    · rw [max_eq_right (by linarith : 0 ≤ 2 * x), min_eq_right (by linarith : 2 * x ≤ 1),
        max_eq_left (by linarith : 2 * x - 1 ≤ 0), min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        max_eq_right (by linarith : 0 ≤ x), min_eq_right (by linarith : x ≤ 1)]
      ring
    · by_cases hx2 : x ≤ 1
      · rw [max_eq_right (by linarith : 0 ≤ 2 * x), min_eq_left (by linarith : 1 ≤ 2 * x),
          max_eq_right (by linarith : 0 ≤ 2 * x - 1), min_eq_right (by linarith : 2 * x - 1 ≤ 1),
          max_eq_right (by linarith : 0 ≤ x), min_eq_right hx2]
        ring
      · rw [max_eq_right (by linarith : 0 ≤ 2 * x), min_eq_left (by linarith : 1 ≤ 2 * x),
          max_eq_right (by linarith : 0 ≤ 2 * x - 1), min_eq_left (by linarith : 1 ≤ 2 * x - 1),
          max_eq_right (by linarith : 0 ≤ x), min_eq_left (by linarith : 1 ≤ x)]
        ring

lemma dyadAvg_sub_half (n j : ℕ) (s : ℝ) :
    (dyadAvg (n + 1) (2 * j) s - dyadAvg (n + 1) (2 * j + 1) s) / 2 =
      (Real.sqrt 2) ^ n * tent n j s := by
  unfold dyadAvg tent
  have hsq : (Real.sqrt 2) ^ n * (Real.sqrt 2) ^ n = (2 : ℝ) ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  rw [← mul_assoc, hsq]
  have hmul : (2 : ℝ) ^ n *
      max 0 ((2 : ℝ)⁻¹ ^ (n + 1) - |s - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1)|) =
      max 0 ((2 : ℝ)⁻¹ - |(2 : ℝ) ^ n * s - (j : ℝ) - (2 : ℝ)⁻¹|) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub]
    have hp1 : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have hp2 : (2 : ℝ) ^ n * |s - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1)| =
        |(2 : ℝ) ^ n * s - (j : ℝ) - (2 : ℝ)⁻¹| := by
      nth_rw 1 [← abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ n by positivity)]
      rw [← abs_mul]
      congr 1
      calc
        (2 : ℝ) ^ n * (s - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (n + 1))
          = (2 : ℝ) ^ n * s - (2 * (j : ℝ) + 1) * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (n + 1)) := by ring
        _ = (2 : ℝ) ^ n * s - (2 * (j : ℝ) + 1) * (2 : ℝ)⁻¹ := by rw [hp1]
        _ = (2 : ℝ) ^ n * s - (j : ℝ) - (2 : ℝ)⁻¹ := by ring
    rw [hp1, hp2]
  rw [hmul]
  push_cast
  set x : ℝ := (2 : ℝ) ^ n * s - (j : ℝ)
  have h1 : (2 : ℝ) ^ (n + 1) * s - 2 * (j : ℝ) = 2 * x := by rw [pow_succ]; ring
  have h2 : (2 : ℝ) ^ (n + 1) * s - (2 * (j : ℝ) + 1) = 2 * x - 1 := by linarith
  rw [h1, h2]
  by_cases hx0 : x ≤ 0
  · rw [max_eq_left (by linarith : 2 * x ≤ 0), max_eq_left (by linarith : 2 * x - 1 ≤ 0),
      min_eq_right (by norm_num : (0 : ℝ) ≤ 1), abs_of_neg (by linarith : x - 2⁻¹ < 0),
      max_eq_left (by linarith)]
    ring
  · by_cases hx1 : 2 * x ≤ 1
    · rw [max_eq_right (by linarith : 0 ≤ 2 * x), min_eq_right hx1,
        max_eq_left (by linarith : 2 * x - 1 ≤ 0), min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        abs_of_nonpos (by linarith : x - 2⁻¹ ≤ 0), max_eq_right (by linarith)]
      ring
    · by_cases hx2 : x ≤ 1
      · rw [max_eq_right (by linarith : 0 ≤ 2 * x), min_eq_left (by linarith : 1 ≤ 2 * x),
          max_eq_right (by linarith : 0 ≤ 2 * x - 1), min_eq_right (by linarith : 2 * x - 1 ≤ 1),
          abs_of_pos (by linarith : 0 < x - 2⁻¹), max_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith : 0 ≤ 2 * x), min_eq_left (by linarith : 1 ≤ 2 * x),
          max_eq_right (by linarith : 0 ≤ 2 * x - 1), min_eq_left (by linarith : 1 ≤ 2 * x - 1),
          abs_of_pos (by linarith : 0 < x - 2⁻¹), max_eq_left (by linarith)]
        ring

lemma schauder_fin_cov (N : ℕ) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    s * t + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k), tent k j s * tent k j t =
      (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t := by
  induction N with
  | zero =>
    simp [dyadAvg, max_eq_right hs0, min_eq_right hs1, max_eq_right ht0, min_eq_right ht1]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hsplit : ∑ j ∈ Finset.range (2 ^ (N + 1)), dyadAvg (N + 1) j s * dyadAvg (N + 1) j t =
        ∑ j ∈ Finset.range (2 ^ N),
          (dyadAvg (N + 1) (2 * j) s * dyadAvg (N + 1) (2 * j) t +
           dyadAvg (N + 1) (2 * j + 1) s * dyadAvg (N + 1) (2 * j + 1) t) := by
      have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ, mul_comm]
      rw [hpow]
      clear ih hpow
      induction (2 ^ N) with
      | zero => simp
      | succ m ihm =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm, Finset.sum_range_succ]
        ring
    rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hadd_s := dyadAvg_add_half N j s
    have hadd_t := dyadAvg_add_half N j t
    have hsub_s := dyadAvg_sub_half N j s
    have hsub_t := dyadAvg_sub_half N j t
    have hsq : ((Real.sqrt 2) ^ N) ^ 2 = (2 : ℝ) ^ N := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have hinv : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hstep : tent N j s * tent N j t =
        (2 : ℝ)⁻¹ ^ N * (((Real.sqrt 2) ^ N * tent N j s) * ((Real.sqrt 2) ^ N * tent N j t)) := by
      calc
        tent N j s * tent N j t = 1 * (tent N j s * tent N j t) := (one_mul _).symm
        _ = ((2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N) * (tent N j s * tent N j t) := by rw [hinv]
        _ = (2 : ℝ)⁻¹ ^ N * (((Real.sqrt 2) ^ N) ^ 2 * (tent N j s * tent N j t)) := by
          rw [hsq]; ring
        _ = (2 : ℝ)⁻¹ ^ N * (((Real.sqrt 2) ^ N * tent N j s) * ((Real.sqrt 2) ^ N * tent N j t)) := by
          ring
    rw [hstep, ← hsub_s, ← hsub_t, ← hadd_s, ← hadd_t, pow_succ]
    ring

lemma dyadAvg_sum (N : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s = s := by
  induction N with
  | zero =>
    simp [dyadAvg, max_eq_right hs0, min_eq_right hs1]
  | succ N ih =>
    have hsplit : ∑ j ∈ Finset.range (2 ^ (N + 1)), dyadAvg (N + 1) j s =
        ∑ j ∈ Finset.range (2 ^ N),
          (dyadAvg (N + 1) (2 * j) s + dyadAvg (N + 1) (2 * j + 1) s) := by
      have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ, mul_comm]
      rw [hpow]
      clear ih hpow
      induction (2 ^ N) with
      | zero => simp
      | succ m ihm =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm, Finset.sum_range_succ]
        ring
    rw [hsplit]
    have hcongr : ∑ j ∈ Finset.range (2 ^ N),
        (dyadAvg (N + 1) (2 * j) s + dyadAvg (N + 1) (2 * j + 1) s) =
        ∑ j ∈ Finset.range (2 ^ N), 2 * dyadAvg N j s := by
      refine Finset.sum_congr rfl fun j _ => ?_
      linarith [dyadAvg_add_half N j s]
    rw [hcongr, ← Finset.mul_sum, pow_succ]
    calc
      (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ * (2 * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s)
        = (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s := by ring
      _ = s := ih

lemma schauder_cov_tendsto {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun N => s * t + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k),
      tent k j s * tent k j t) atTop (𝓝 (min s t)) := by
  have hbound : ∀ N : ℕ, min s t - (2 : ℝ)⁻¹ ^ N ≤
      (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t ∧
      (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t ≤ min s t := by
    intro N
    wlog hst : s ≤ t generalizing s t
    · have h := this ht0 ht1 hs0 hs1 (le_of_not_ge hst)
      rw [min_comm]
      simpa only [mul_comm (dyadAvg N _ t)] using h
    rw [min_eq_left hst]
    constructor
    · set m : ℕ := Nat.floor ((2 : ℝ) ^ N * s)
      have hm_le : m ≤ 2 ^ N := by
        apply Nat.floor_le_of_le
        calc (2 : ℝ) ^ N * s ≤ (2 : ℝ) ^ N * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ = ((2 ^ N : ℕ) : ℝ) := by simp
      have hsub : Finset.range m ⊆ Finset.range (2 ^ N) := Finset.range_mono hm_le
      have hnonneg : ∀ j ∈ Finset.range (2 ^ N), 0 ≤ dyadAvg N j s * dyadAvg N j t := by
        intro j _
        exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) (le_min zero_le_one (le_max_left _ _))
      have hsum_ge : (m : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t := by
        calc
          (m : ℝ) = ∑ _j ∈ Finset.range m, (1 : ℝ) := by simp
          _ = ∑ j ∈ Finset.range m, dyadAvg N j s * dyadAvg N j t := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
            have hjm' : (j : ℝ) + 1 ≤ (2 : ℝ) ^ N * s := by
              calc (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
                _ ≤ (m : ℝ) := by exact_mod_cast hjm
                _ ≤ (2 : ℝ) ^ N * s := Nat.floor_le (by positivity)
            have hjs : dyadAvg N j s = 1 := by
              unfold dyadAvg
              rw [max_eq_right (by linarith), min_eq_left (by linarith)]
            have hjt : dyadAvg N j t = 1 := by
              unfold dyadAvg
              have hle : (2 : ℝ) ^ N * s ≤ (2 : ℝ) ^ N * t :=
                mul_le_mul_of_nonneg_left hst (by positivity)
              rw [max_eq_right (by linarith), min_eq_left (by linarith)]
            rw [hjs, hjt, mul_one]
          _ ≤ ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hnonneg j hj
      have hfl : (2 : ℝ) ^ N * s - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ N * s)
        linarith
      have hinv : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
      calc
        s - (2 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) ^ N * s - 1) := by
          rw [mul_sub, ← mul_assoc, hinv, one_mul, mul_one]
        _ ≤ (2 : ℝ)⁻¹ ^ N * (m : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hfl) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    · calc
        (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t
          ≤ (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun j _ => ?_
            have h1 : 0 ≤ dyadAvg N j s := le_min zero_le_one (le_max_left _ _)
            have h2 : dyadAvg N j t ≤ 1 := min_le_left _ _
            nlinarith
        _ = s := dyadAvg_sum N hs0 hs1
  have heq : (fun N => s * t + ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k),
      tent k j s * tent k j t) =
      (fun N => (2 : ℝ)⁻¹ ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadAvg N j s * dyadAvg N j t) :=
    funext fun N => schauder_fin_cov N hs0 hs1 ht0 ht1
  rw [heq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun N => (hbound N).1) (fun N => (hbound N).2)
  have hpow : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub hpow


lemma gaussianReal_ge_le {r : ℝ} (hr : 0 ≤ r) :
    gaussianReal 0 1 {x : ℝ | r ≤ x} ≤ ENNReal.ofReal (Real.exp (- r ^ 2 / 2)) := by
  have hsub : {x : ℝ | r ≤ x} ⊆ {x : ℝ | Real.exp (r ^ 2) ≤ Real.exp (r * x)} := by
    intro x hx
    change r ≤ x at hx
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmarkov : Real.exp (r ^ 2) * (gaussianReal 0 1).real {x : ℝ | Real.exp (r ^ 2) ≤ Real.exp (r * x)} ≤
      ∫ x, Real.exp (r * x) ∂gaussianReal 0 1 :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (Real.exp_pos _).le)
      (integrable_exp_mul_gaussianReal r) (Real.exp (r ^ 2))
  have hmgf : ∫ x, Real.exp (r * x) ∂gaussianReal 0 1 = Real.exp (r ^ 2 / 2) := by
    have h := congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) r
    simpa [mgf] using h
  rw [hmgf] at hmarkov
  have hreal : (gaussianReal 0 1).real {x : ℝ | Real.exp (r ^ 2) ≤ Real.exp (r * x)} ≤
      Real.exp (- r ^ 2 / 2) := by
    have hpos : 0 < Real.exp (r ^ 2) := Real.exp_pos _
    have hexp : Real.exp (r ^ 2) * Real.exp (- r ^ 2 / 2) = Real.exp (r ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith
  calc
    gaussianReal 0 1 {x : ℝ | r ≤ x}
      ≤ gaussianReal 0 1 {x : ℝ | Real.exp (r ^ 2) ≤ Real.exp (r * x)} := measure_mono hsub
    _ = ENNReal.ofReal ((gaussianReal 0 1).real {x : ℝ | Real.exp (r ^ 2) ≤ Real.exp (r * x)}) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (- r ^ 2 / 2)) := ENNReal.ofReal_le_ofReal hreal

lemma gaussianReal_abs_ge_le {r : ℝ} (hr : 0 ≤ r) :
    gaussianReal 0 1 {x : ℝ | r ≤ |x|} ≤ ENNReal.ofReal (2 * Real.exp (- r ^ 2 / 2)) := by
  have hsub : {x : ℝ | r ≤ |x|} ⊆ {x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x} := by
    intro x hx
    rcases le_total 0 x with h | h
    · left; simpa [abs_of_nonneg h] using hx
    · right; simpa [abs_of_nonpos h] using hx
  have hneg : gaussianReal 0 1 {x : ℝ | r ≤ -x} = gaussianReal 0 1 {x : ℝ | r ≤ x} := by
    have hmap : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (-1)
    nth_rw 2 [← hmap]
    have hs : MeasurableSet {x : ℝ | r ≤ x} := measurableSet_Ici
    rw [Measure.map_apply (f := fun x : ℝ => -x) (by fun_prop) hs]
    rfl
  calc
    gaussianReal 0 1 {x : ℝ | r ≤ |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | r ≤ x} ∪ {x : ℝ | r ≤ -x}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {x : ℝ | r ≤ x} + gaussianReal 0 1 {x : ℝ | r ≤ -x} :=
      measure_union_le _ _
    _ = gaussianReal 0 1 {x : ℝ | r ≤ x} + gaussianReal 0 1 {x : ℝ | r ≤ x} := by rw [hneg]
    _ ≤ ENNReal.ofReal (Real.exp (- r ^ 2 / 2)) + ENNReal.ofReal (Real.exp (- r ^ 2 / 2)) :=
      add_le_add (gaussianReal_ge_le hr) (gaussianReal_ge_le hr)
    _ = ENNReal.ofReal (2 * Real.exp (- r ^ 2 / 2)) := by
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

abbrev Ω1 : Type := ℕ → ℝ

noncomputable def P1 : Measure Ω1 :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance : IsProbabilityMeasure P1 := by
  unfold P1
  infer_instance

lemma iIndepFun_eval_P1 : iIndepFun (fun (n : ℕ) (ω : Ω1) => ω n) P1 :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

lemma map_eval_P1 (n : ℕ) : P1.map (fun ω : Ω1 => ω n) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ n

lemma map_sum_mul_P1 (s : Finset ℕ) (c : ℕ → ℝ) :
    P1.map (fun ω : Ω1 => ∑ i ∈ s, c i * ω i) =
      gaussianReal 0 (∑ i ∈ s, (c i) ^ 2).toNNReal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Measure.map_const, gaussianReal_zero_var]
  | insert a s ha ih =>
    have hfun : (fun ω : Ω1 => ∑ i ∈ insert a s, c i * ω i) =
        (fun ω : Ω1 => c a * ω a) + (fun ω : Ω1 => ∑ i ∈ s, c i * ω i) := by
      funext ω
      simp [Finset.sum_insert ha]
    rw [hfun]
    have hind : IndepFun (fun ω : Ω1 => c a * ω a) (fun ω : Ω1 => ∑ i ∈ s, c i * ω i) P1 := by
      have h1 : iIndepFun (fun (n : ℕ) (ω : Ω1) => c n * ω n) P1 :=
        iIndepFun_eval_P1.comp (fun n x => c n * x) (fun _ => by fun_prop)
      have h2 := (h1.indepFun_finsetSum_of_notMem (fun _ => by fun_prop) ha).symm
      convert h2 using 1
      funext ω; simp
    have hmap_a : P1.map (fun ω : Ω1 => c a * ω a) = gaussianReal 0 ((c a) ^ 2).toNNReal := by
      have hm : (fun ω : Ω1 => c a * ω a) = (fun x => c a * x) ∘ (fun ω : Ω1 => ω a) := rfl
      rw [hm, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => c a * x) (measurable_pi_apply a),
        map_eval_P1, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        simp [Real.coe_toNNReal _ (sq_nonneg _)]
    rw [gaussianReal_add_gaussianReal_of_indepFun hind hmap_a ih]
    congr 1
    · ring
    · rw [Finset.sum_insert ha, Real.toNNReal_add (sq_nonneg _)
        (Finset.sum_nonneg fun i _ => sq_nonneg _)]

noncomputable def levelSum (k : ℕ) (t : ℝ) (ω : Ω1) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ k), tent k j t * ω (2 ^ k + j)

lemma levelSum_continuous (k : ℕ) (ω : Ω1) : Continuous (fun t => levelSum k t ω) := by
  unfold levelSum
  exact continuous_finset_sum _ fun j _ => (tent_continuous k j).mul continuous_const

lemma levelSum_measurable (k : ℕ) (t : ℝ) : Measurable (fun ω => levelSum k t ω) := by
  unfold levelSum
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_pi_apply (2 ^ k + j))

lemma levelSum_zero (k : ℕ) (ω : Ω1) : levelSum k 0 ω = 0 := by
  simp [levelSum, tent_zero]

lemma levelSum_one (k : ℕ) (ω : Ω1) : levelSum k 1 ω = 0 := by
  unfold levelSum
  exact Finset.sum_eq_zero fun j hj => by simp [tent_one k j (Finset.mem_range.mp hj)]

lemma levelSum_abs_le {k : ℕ} {ω : Ω1} {R : ℝ} (hR : 0 ≤ R)
    (hω : ∀ j < 2 ^ k, |ω (2 ^ k + j)| ≤ R) (t : ℝ) :
    |levelSum k t ω| ≤ (2 : ℝ)⁻¹ * (Real.sqrt 2 * (2 : ℝ)⁻¹) ^ k * R := by
  unfold levelSum
  by_cases hzero : ∀ j ∈ Finset.range (2 ^ k), tent k j t = 0
  · rw [Finset.sum_eq_zero (fun j hj => by rw [hzero j hj, zero_mul]), abs_zero]
    positivity
  · push Not at hzero
    obtain ⟨j₀, hj₀, hne⟩ := hzero
    have hsum : ∑ j ∈ Finset.range (2 ^ k), tent k j t * ω (2 ^ k + j) =
        tent k j₀ t * ω (2 ^ k + j₀) := by
      refine Finset.sum_eq_single j₀ ?_ ?_
      · intro j _ hne_j
        rcases tent_disjoint hne_j t with h0 | h0
        · rw [h0, zero_mul]
        · exact absurd h0 hne
      · intro habs; exact absurd hj₀ habs
    rw [hsum, abs_mul, abs_of_nonneg (tent_nonneg k j₀ t)]
    exact mul_le_mul (tent_le k j₀ t) (hω j₀ (Finset.mem_range.mp hj₀))
      (abs_nonneg _) (by positivity)

noncomputable def B01 (t : ℝ) (ω : Ω1) : ℝ :=
  t * ω 0 + ∑' k : ℕ, levelSum k t ω

lemma B01_zero (ω : Ω1) : B01 0 ω = 0 := by
  simp [B01, levelSum_zero]

lemma B01_one (ω : Ω1) : B01 1 ω = ω 0 := by
  simp [B01, levelSum_one]

lemma B01_measurable (t : ℝ) : Measurable (B01 t) := by
  unfold B01
  exact (measurable_const.mul (measurable_pi_apply 0)).add
    (Measurable.tsum fun k => levelSum_measurable k t)

lemma summable_levelBound :
    Summable (fun k : ℕ => (2 : ℝ)⁻¹ * (Real.sqrt 2 * (2 : ℝ)⁻¹) ^ k * ((k : ℝ) + 2)) := by
  set r : ℝ := Real.sqrt 2 * (2 : ℝ)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hsq : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    dsimp [r]
    linarith
  have h1 : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])
  have h2 : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
  have h3 : Summable (fun k : ℕ => (2 : ℝ)⁻¹ * ((k : ℝ) * r ^ k + 2 * r ^ k)) :=
    (h1.add (h2.mul_left 2)).mul_left (2 : ℝ)⁻¹
  refine h3.congr fun k => ?_
  ring

lemma ae_tendstoUniformly_B01 :
    ∀ᵐ ω ∂P1, Continuous (fun t => B01 t ω) ∧
      ∀ t : ℝ, Tendsto (fun N => t * ω 0 + ∑ k ∈ Finset.range N, levelSum k t ω)
        atTop (𝓝 (B01 t ω)) := by
  set E : ℕ → Set Ω1 := fun k =>
    ⋃ j ∈ Finset.range (2 ^ k), {ω : Ω1 | (k : ℝ) + 2 ≤ |ω (2 ^ k + j)|}
  have hE_le : ∀ k : ℕ, P1 (E k) ≤ ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) := by
    intro k
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hbound : (2 : ℝ) ^ k * (2 * Real.exp (- ((k : ℝ) + 2) ^ 2 / 2)) ≤
        2 * (2 : ℝ)⁻¹ ^ k := by
      have hquad : 2 * (k : ℝ) ≤ ((k : ℝ) + 2) ^ 2 / 2 := by nlinarith
      have hexp_le : Real.exp (- ((k : ℝ) + 2) ^ 2 / 2) ≤ (Real.exp (-2)) ^ k := by
        calc
          Real.exp (- ((k : ℝ) + 2) ^ 2 / 2) ≤ Real.exp (- (2 * (k : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp ((k : ℝ) * (-2)) := by congr 1; ring
          _ = (Real.exp (-2)) ^ k := by rw [Real.exp_nat_mul]
      have h2e : (2 : ℝ) * Real.exp (-2) ≤ (2 : ℝ)⁻¹ := by
        rw [Real.exp_neg]
        have hpos : 0 < Real.exp 2 := Real.exp_pos 2
        rw [mul_inv_le_iff₀ hpos]
        linarith
      calc
        (2 : ℝ) ^ k * (2 * Real.exp (- ((k : ℝ) + 2) ^ 2 / 2))
          ≤ (2 : ℝ) ^ k * (2 * (Real.exp (-2)) ^ k) := by
            gcongr
        _ = 2 * ((2 : ℝ) * Real.exp (-2)) ^ k := by rw [mul_pow]; ring
        _ ≤ 2 * (2 : ℝ)⁻¹ ^ k := by gcongr
    calc
      P1 (E k) ≤ ∑ j ∈ Finset.range (2 ^ k), P1 {ω : Ω1 | (k : ℝ) + 2 ≤ |ω (2 ^ k + j)|} :=
        measure_biUnion_finset_le _ _
      _ = ∑ j ∈ Finset.range (2 ^ k),
            gaussianReal 0 1 {x : ℝ | (k : ℝ) + 2 ≤ |x|} := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← map_eval_P1 (2 ^ k + j),
          Measure.map_apply (measurable_pi_apply _)
            (measurableSet_le measurable_const measurable_abs)]
        rfl
      _ ≤ ∑ _j ∈ Finset.range (2 ^ k),
            ENNReal.ofReal (2 * Real.exp (- ((k : ℝ) + 2) ^ 2 / 2)) :=
        Finset.sum_le_sum fun _ _ => gaussianReal_abs_ge_le (by positivity)
      _ = (2 ^ k : ℕ) * ENNReal.ofReal (2 * Real.exp (- ((k : ℝ) + 2) ^ 2 / 2)) := by
        simp
      _ = ENNReal.ofReal ((2 : ℝ) ^ k * (2 * Real.exp (- ((k : ℝ) + 2) ^ 2 / 2))) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        simp
      _ ≤ ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ k) := ENNReal.ofReal_le_ofReal hbound
  have hsum_ne_top : ∑' k, P1 (E k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE_le)
    have hgeom : Summable (fun k : ℕ => 2 * (2 : ℝ)⁻¹ ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom]
    exact ENNReal.ofReal_ne_top
  have hbc : P1 (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hae : ∀ᵐ ω ∂P1, ∀ᶠ k in atTop, ω ∉ E k := by
    rw [ae_iff]
    have : {ω : Ω1 | ¬ ∀ᶠ k in atTop, ω ∉ E k} = limsup E atTop := by
      ext ω
      simp [Filter.limsup_eq_iInf_iSup_of_nat]
    rw [this]
    exact hbc
  filter_upwards [hae] with ω hω
  have hbound : ∀ᶠ k in atTop, ∀ t : ℝ,
      ‖levelSum k t ω‖ ≤ (2 : ℝ)⁻¹ * (Real.sqrt 2 * (2 : ℝ)⁻¹) ^ k * ((k : ℝ) + 2) := by
    filter_upwards [hω] with k hk t
    rw [Real.norm_eq_abs]
    apply levelSum_abs_le (by positivity)
    intro j hj
    by_contra hc
    push Not at hc
    apply hk
    exact Set.mem_biUnion (Finset.mem_range.mpr hj) (le_of_lt hc)
  have hunif : TendstoUniformly (fun N t => ∑ k ∈ Finset.range N, levelSum k t ω)
      (fun t => ∑' k, levelSum k t ω) atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact tendstoUniformlyOn_tsum_nat_eventually summable_levelBound
      (by filter_upwards [hbound] with k hk t _; exact hk t)
  have hcont_tsum : Continuous (fun t => ∑' k, levelSum k t ω) :=
    hunif.continuous (Frequently.of_forall fun N =>
      continuous_finsetSum _ fun k _ => levelSum_continuous k ω)
  refine ⟨(continuous_id.mul continuous_const).add hcont_tsum, fun t => ?_⟩
  exact tendsto_const_nhds.add (hunif.tendsto_at t)


lemma B01_lincomb_law {ι : Type*} (I : Finset ι) (c : ι → ℝ) (t : ι → ℝ)
    (ht : ∀ i ∈ I, 0 ≤ t i ∧ t i ≤ 1) :
    P1.map (fun ω : Ω1 => ∑ i ∈ I, c i * B01 (t i) ω) =
      gaussianReal 0 (∑ i ∈ I, ∑ j ∈ I, c i * c j * min (t i) (t j)).toNNReal := by
  set L : Ω1 → ℝ := fun ω => ∑ i ∈ I, c i * B01 (t i) ω
  set LN : ℕ → Ω1 → ℝ := fun N ω =>
    ∑ i ∈ I, c i * (t i * ω 0 + ∑ k ∈ Finset.range N, levelSum k (t i) ω)
  set V : ℝ := ∑ i ∈ I, ∑ j ∈ I, c i * c j * min (t i) (t j)
  set VN : ℕ → ℝ := fun N =>
    ∑ i ∈ I, ∑ j ∈ I, c i * c j *
      (t i * t j + ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), tent k m (t i) * tent k m (t j))
  have hLN_law : ∀ N : ℕ, P1.map (LN N) = gaussianReal 0 (VN N).toNNReal := by
    intro N
    set coeff : ℕ → ℝ := fun n =>
      if n = 0 then ∑ i ∈ I, c i * t i
      else ∑ i ∈ I, c i * tent (Nat.log 2 n) (n - 2 ^ Nat.log 2 n) (t i)
    have hLN_eq : LN N = fun ω => ∑ n ∈ Finset.range (2 ^ N), coeff n * ω n := by
      funext ω
      have hdecomp : ∀ (f : ℕ → ℝ),
          ∑ n ∈ Finset.range (2 ^ N), f n =
            f 0 + ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), f (2 ^ k + m) := by
        intro f
        induction N with
        | zero => simp
        | succ N ih =>
          rw [pow_succ, mul_two, Finset.sum_range_add, ih, Finset.sum_range_succ, add_assoc]
      rw [hdecomp]
      have h0 : coeff 0 * ω 0 = (∑ i ∈ I, c i * t i) * ω 0 := by simp [coeff]
      have hkm : ∀ k ∈ Finset.range N, ∀ m ∈ Finset.range (2 ^ k),
          coeff (2 ^ k + m) = ∑ i ∈ I, c i * tent k m (t i) := by
        intro k _ m hm
        have hm' : m < 2 ^ k := Finset.mem_range.mp hm
        have hpos : 2 ^ k + m ≠ 0 := by
          have : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
          omega
        have hlog : Nat.log 2 (2 ^ k + m) = k := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos (by rw [pow_succ]; omega))
          · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
        simp [coeff, hpos, hlog]
      simp only [LN, levelSum]
      rw [h0, Finset.sum_mul]
      have h1 : ∑ i ∈ I, c i * (t i * ω 0 + ∑ k ∈ Finset.range N,
          ∑ m ∈ Finset.range (2 ^ k), tent k m (t i) * ω (2 ^ k + m)) =
          (∑ i ∈ I, c i * t i * ω 0) +
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k),
            (∑ i ∈ I, c i * tent k m (t i)) * ω (2 ^ k + m) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
      rw [hkm k hk m hm]
    have hVN_eq : ∑ n ∈ Finset.range (2 ^ N), (coeff n) ^ 2 = VN N := by
      have hdecomp : ∀ (M : ℕ) (f : ℕ → ℝ),
          ∑ n ∈ Finset.range (2 ^ M), f n =
            f 0 + ∑ k ∈ Finset.range M, ∑ m ∈ Finset.range (2 ^ k), f (2 ^ k + m) := by
        intro M f
        induction M with
        | zero => simp
        | succ M ih =>
          rw [pow_succ, mul_two, Finset.sum_range_add, ih, Finset.sum_range_succ, add_assoc]
      rw [hdecomp N]
      have h0 : (coeff 0) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, c i * c j * (t i * t j) := by
        simp only [coeff, ↓reduceIte, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hkm : ∀ k ∈ Finset.range N, ∀ m ∈ Finset.range (2 ^ k),
          (coeff (2 ^ k + m)) ^ 2 =
            ∑ i ∈ I, ∑ j ∈ I, c i * c j * (tent k m (t i) * tent k m (t j)) := by
        intro k _ m hm
        have hm' : m < 2 ^ k := Finset.mem_range.mp hm
        have hpos : 2 ^ k + m ≠ 0 := by
          have : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
          omega
        have hlog : Nat.log 2 (2 ^ k + m) = k := by
          apply le_antisymm
          · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos (by rw [pow_succ]; omega))
          · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
        simp only [coeff, hpos, ↓reduceIte, hlog, Nat.add_sub_cancel_left, sq,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h0]
      simp only [VN]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      calc
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), (coeff (2 ^ k + m)) ^ 2
          = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k),
              ∑ i ∈ I, ∑ j ∈ I, c i * c j * (tent k m (t i) * tent k m (t j)) :=
            Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => hkm k hk m hm
        _ = ∑ k ∈ Finset.range N, ∑ i ∈ I, ∑ j ∈ I, ∑ m ∈ Finset.range (2 ^ k),
              c i * c j * (tent k m (t i) * tent k m (t j)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k),
              c i * c j * (tent k m (t i) * tent k m (t j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ i ∈ I, ∑ j ∈ I, c i * c j *
              ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), tent k m (t i) * tent k m (t j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp_rw [Finset.mul_sum]
    rw [hLN_eq, map_sum_mul_P1, hVN_eq]
  have hVN_nonneg : ∀ N : ℕ, 0 ≤ VN N := by
    intro N
    have hsq : 0 ≤ (∑ i ∈ I, c i * t i) ^ 2 +
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), (∑ i ∈ I, c i * tent k m (t i)) ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have heq_vn : VN N = (∑ i ∈ I, c i * t i) ^ 2 +
        ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), (∑ i ∈ I, c i * tent k m (t i)) ^ 2 := by
      simp only [VN]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · symm
        calc
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), (∑ i ∈ I, c i * tent k m (t i)) ^ 2
            = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k),
                ∑ i ∈ I, ∑ j ∈ I, c i * c j * (tent k m (t i) * tent k m (t j)) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
              simp only [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ k ∈ Finset.range N, ∑ i ∈ I, ∑ j ∈ I, ∑ m ∈ Finset.range (2 ^ k),
                c i * c j * (tent k m (t i) * tent k m (t j)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
          _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k),
                c i * c j * (tent k m (t i) * tent k m (t j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
          _ = ∑ i ∈ I, ∑ j ∈ I, c i * c j *
                ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ k), tent k m (t i) * tent k m (t j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              simp_rw [Finset.mul_sum]
    linarith
  have hVN_tendsto : Tendsto VN atTop (𝓝 V) := by
    refine tendsto_finset_sum I fun i hi => tendsto_finset_sum I fun j hj => ?_
    exact tendsto_const_nhds.mul
      (schauder_cov_tendsto (ht i hi).1 (ht i hi).2 (ht j hj).1 (ht j hj).2)
  have hV_nonneg : 0 ≤ V := ge_of_tendsto' hVN_tendsto hVN_nonneg
  have hL_meas : Measurable L :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (B01_measurable (t i))
  have hLN_meas : ∀ N, Measurable (LN N) := fun N =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((measurable_const.mul (measurable_pi_apply 0)).add
        (Finset.measurable_sum _ fun k _ => levelSum_measurable k (t i)))
  have hLN_ae : ∀ᵐ ω ∂P1, Tendsto (fun N => LN N ω) atTop (𝓝 (L ω)) := by
    filter_upwards [ae_tendstoUniformly_B01] with ω hω
    exact tendsto_finset_sum I fun i _ => tendsto_const_nhds.mul (hω.2 (t i))
  haveI : IsProbabilityMeasure (P1.map L) := Measure.isProbabilityMeasure_map hL_meas.aemeasurable
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have hcf_L : charFun (P1.map L) u = ∫ ω, Complex.exp (↑(u * L ω) * Complex.I) ∂P1 := by
    rw [charFun_apply_real, integral_map hL_meas.aemeasurable (by fun_prop)]
    simp [mul_comm]
  have hcf_LN : ∀ N, ∫ ω, Complex.exp (↑(u * LN N ω) * Complex.I) ∂P1 =
      Complex.exp (- (↑((VN N).toNNReal : ℝ) * (↑u) ^ 2 / 2)) := by
    intro N
    have h1 : charFun (P1.map (LN N)) u = ∫ ω, Complex.exp (↑(u * LN N ω) * Complex.I) ∂P1 := by
      rw [charFun_apply_real, integral_map (hLN_meas N).aemeasurable (by fun_prop)]
      simp [mul_comm]
    rw [← h1, hLN_law N, charFun_gaussianReal]
    simp
  have htend1 : Tendsto (fun N => ∫ ω, Complex.exp (↑(u * LN N ω) * Complex.I) ∂P1)
      atTop (𝓝 (∫ ω, Complex.exp (↑(u * L ω) * Complex.I) ∂P1)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => (by fun_prop : Measurable fun ω => Complex.exp (↑(u * LN N ω) * Complex.I)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N => ae_of_all _ fun ω => by
        rw [Complex.norm_exp_ofReal_mul_I])
      ?_
    filter_upwards [hLN_ae] with ω hω
    have hcont : Continuous (fun x : ℝ => Complex.exp (↑(u * x) * Complex.I)) := by fun_prop
    exact (hcont.tendsto (L ω)).comp hω
  have htend2 : Tendsto (fun N => Complex.exp (- (↑((VN N).toNNReal : ℝ) * (↑u) ^ 2 / 2)))
      atTop (𝓝 (Complex.exp (- (↑(V.toNNReal : ℝ) * (↑u) ^ 2 / 2)))) := by
    have hcoe : ∀ N, ((VN N).toNNReal : ℝ) = VN N := fun N => Real.coe_toNNReal _ (hVN_nonneg N)
    simp_rw [hcoe, Real.coe_toNNReal _ hV_nonneg]
    have hcont : Continuous (fun x : ℝ => Complex.exp (- ((x : ℂ) * (↑u) ^ 2 / 2))) := by fun_prop
    exact (hcont.tendsto V).comp hVN_tendsto
  simp_rw [hcf_LN] at htend1
  have heq := tendsto_nhds_unique htend1 htend2
  rw [hcf_L, charFun_gaussianReal]
  simpa using heq


abbrev ΩBM : Type := ℕ → Ω1

noncomputable def PBM : Measure ΩBM :=
  Measure.infinitePi (fun _ : ℕ => P1)

instance : IsProbabilityMeasure PBM := by
  unfold PBM
  infer_instance

noncomputable def Bfull (t : ℝ≥0) (ω : ΩBM) : ℝ :=
  (∑ m ∈ Finset.range (Nat.floor (t : ℝ)), B01 1 (ω m)) +
    B01 ((t : ℝ) - (Nat.floor (t : ℝ) : ℝ)) (ω (Nat.floor (t : ℝ)))

lemma Bfull_zero (ω : ΩBM) : Bfull 0 ω = 0 := by
  simp [Bfull, B01_zero]

lemma Bfull_measurable (t : ℝ≥0) : Measurable (Bfull t) := by
  unfold Bfull
  exact (Finset.measurable_sum _ fun m _ =>
    (B01_measurable 1).comp (measurable_pi_apply m)).add
    ((B01_measurable _).comp (measurable_pi_apply _))

lemma Bfull_ae_continuous : ∀ᵐ ω ∂PBM, Continuous (fun t : ℝ≥0 => Bfull t ω) := by
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂PBM, Continuous (fun t : ℝ => B01 t (ω m)) := by
    intro m
    have hm : MeasurePreserving (fun ω : ΩBM => ω m) PBM P1 :=
      ⟨measurable_pi_apply m, Measure.infinitePi_map_eval _ m⟩
    exact hm.quasiMeasurePreserving.ae (ae_tendstoUniformly_B01.mono fun _ h => h.1)
  filter_upwards [ae_all_iff.mpr hae_m] with ω hω
  rw [continuous_iff_continuousAt]
  intro t₀
  set n : ℕ := Nat.floor (t₀ : ℝ)
  have hn_le : (n : ℝ) ≤ (t₀ : ℝ) := Nat.floor_le t₀.coe_nonneg
  have hlt_n1 : (t₀ : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (t₀ : ℝ)
  by_cases hgt : (n : ℝ) < (t₀ : ℝ)
  · have hopen : IsOpen {t : ℝ≥0 | (n : ℝ) < (t : ℝ) ∧ (t : ℝ) < (n : ℝ) + 1} :=
      (isOpen_lt continuous_const NNReal.continuous_coe).inter
        (isOpen_lt NNReal.continuous_coe continuous_const)
    have hmem : t₀ ∈ {t : ℝ≥0 | (n : ℝ) < (t : ℝ) ∧ (t : ℝ) < (n : ℝ) + 1} := ⟨hgt, hlt_n1⟩
    have heq : (fun t : ℝ≥0 => Bfull t ω) =ᶠ[𝓝 t₀]
        fun t : ℝ≥0 => (∑ m ∈ Finset.range n, B01 1 (ω m)) + B01 ((t : ℝ) - n) (ω n) := by
      filter_upwards [hopen.mem_nhds hmem] with t ht
      have hfl : Nat.floor (t : ℝ) = n := by
        rw [Nat.floor_eq_iff t.coe_nonneg]
        exact ⟨le_of_lt ht.1, ht.2⟩
      simp [Bfull, hfl]
    refine ContinuousAt.congr ?_ heq.symm
    have hcont : Continuous (fun t : ℝ≥0 =>
        (∑ m ∈ Finset.range n, B01 1 (ω m)) + B01 ((t : ℝ) - n) (ω n)) :=
      continuous_const.add ((hω n).comp (NNReal.continuous_coe.sub continuous_const))
    exact hcont.continuousAt
  · have ht0_eq : (t₀ : ℝ) = (n : ℝ) := le_antisymm (le_of_not_gt hgt) hn_le
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hright : ∀ᶠ t : ℝ≥0 in 𝓝 t₀, |B01 ((t : ℝ) - n) (ω n) - 0| < ε := by
      have hcont_r : Continuous (fun t : ℝ≥0 => B01 ((t : ℝ) - (n : ℝ)) (ω n)) :=
        (hω n).comp (NNReal.continuous_coe.sub continuous_const)
      have hc := Metric.tendsto_nhds.mp (hcont_r.continuousAt (x := t₀)) ε hε
      simpa [Real.dist_eq, ht0_eq, B01_zero] using hc
    have hlt1 : ∀ᶠ t : ℝ≥0 in 𝓝 t₀, (t : ℝ) < (n : ℝ) + 1 :=
      (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds hlt_n1
    by_cases hn0 : n = 0
    · filter_upwards [hright, hlt1] with t htr ht1
      have hfl : Nat.floor (t : ℝ) = 0 := by
        rw [Nat.floor_eq_iff t.coe_nonneg]
        simp [hn0] at ht1 ⊢
        exact ht1
      have hBt0 : Bfull t₀ ω = 0 := by
        have : t₀ = 0 := NNReal.eq (by simp [ht0_eq, hn0])
        rw [this, Bfull_zero]
      rw [Real.dist_eq, hBt0, sub_zero]
      simpa [Bfull, hfl, hn0] using htr
    · have hpos_n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hgt_prev : ∀ᶠ t : ℝ≥0 in 𝓝 t₀, ((n - 1 : ℕ) : ℝ) < (t : ℝ) := by
        have hmem_prev : ((n - 1 : ℕ) : ℝ) < (t₀ : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hpos_n]; simp
          linarith
        exact (isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds hmem_prev
      have hleft : ∀ᶠ t : ℝ≥0 in 𝓝 t₀,
          |B01 ((t : ℝ) - ((n - 1 : ℕ) : ℝ)) (ω (n - 1)) - B01 1 (ω (n - 1))| < ε := by
        have hcont_l : Continuous (fun t : ℝ≥0 => B01 ((t : ℝ) - ((n - 1 : ℕ) : ℝ)) (ω (n - 1))) :=
          (hω (n - 1)).comp (NNReal.continuous_coe.sub continuous_const)
        have h1 : (t₀ : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub hpos_n]; simp [ht0_eq]
        have hc := Metric.tendsto_nhds.mp (hcont_l.continuousAt (x := t₀)) ε hε
        simpa [Real.dist_eq, h1] using hc
      filter_upwards [hright, hlt1, hgt_prev, hleft] with t htr ht1 htprev htl
      have hBt0 : Bfull t₀ ω = ∑ m ∈ Finset.range n, B01 1 (ω m) := by
        have hfl0 : Nat.floor (t₀ : ℝ) = n := rfl
        simp [Bfull, hfl0, ht0_eq, B01_zero]
      rw [Real.dist_eq, hBt0]
      by_cases htn : (n : ℝ) ≤ (t : ℝ)
      · have hfl : Nat.floor (t : ℝ) = n := (Nat.floor_eq_iff t.coe_nonneg).mpr ⟨htn, ht1⟩
        simp only [Bfull, hfl, add_sub_cancel_left]
        simpa using htr
      · push Not at htn
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          rw [Nat.cast_sub hpos_n]; simp
        have hfl : Nat.floor (t : ℝ) = n - 1 :=
          (Nat.floor_eq_iff t.coe_nonneg).mpr ⟨le_of_lt htprev, by linarith⟩
        have hsum_split : ∑ m ∈ Finset.range n, B01 1 (ω m) =
            (∑ m ∈ Finset.range (n - 1), B01 1 (ω m)) + B01 1 (ω (n - 1)) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
        rw [Bfull, hfl, hsum_split]
        have hdiff : (∑ m ∈ Finset.range (n - 1), B01 1 (ω m)) +
              B01 ((t : ℝ) - ((n - 1 : ℕ) : ℝ)) (ω (n - 1)) -
            ((∑ m ∈ Finset.range (n - 1), B01 1 (ω m)) + B01 1 (ω (n - 1))) =
            B01 ((t : ℝ) - ((n - 1 : ℕ) : ℝ)) (ω (n - 1)) - B01 1 (ω (n - 1)) := by ring
        rw [hdiff]
        exact htl

/-- Decompose `Bfull t ω` as a sum over `m < M` of a function of `ω m` alone. -/
noncomputable def BfullSlice (m : ℕ) (t : ℝ≥0) (ω1 : Ω1) : ℝ :=
  if m < Nat.floor (t : ℝ) then B01 1 ω1
  else if m = Nat.floor (t : ℝ) then B01 ((t : ℝ) - (Nat.floor (t : ℝ) : ℝ)) ω1
  else 0

lemma Bfull_eq_sum_slice (t : ℝ≥0) {M : ℕ} (hM : Nat.floor (t : ℝ) < M) (ω : ΩBM) :
    Bfull t ω = ∑ m ∈ Finset.range M, BfullSlice m t (ω m) := by
  set n := Nat.floor (t : ℝ)
  have h1 : ∑ m ∈ Finset.range M, BfullSlice m t (ω m) =
      (∑ m ∈ Finset.range n, BfullSlice m t (ω m)) +
      BfullSlice n t (ω n) +
      (∑ m ∈ Finset.Ico (n + 1) M, BfullSlice m t (ω m)) := by
    have hsplit1 : Finset.range M = Finset.range (n + 1) ∪ Finset.Ico (n + 1) M := by
      ext k; simp; omega
    have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) M) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega
    rw [hsplit1, Finset.sum_union hdisj, Finset.sum_range_succ]
  rw [h1]
  have ha : ∑ m ∈ Finset.range n, BfullSlice m t (ω m) = ∑ m ∈ Finset.range n, B01 1 (ω m) :=
    Finset.sum_congr rfl fun m hm => by simp [BfullSlice, n, Finset.mem_range.mp hm]
  have hb : BfullSlice n t (ω n) = B01 ((t : ℝ) - (n : ℝ)) (ω n) := by
    simp [BfullSlice, n]
  have hc : ∑ m ∈ Finset.Ico (n + 1) M, BfullSlice m t (ω m) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      have hmn : ¬ m < n ∧ m ≠ n := by simp at hm; omega
      simp [BfullSlice, n, hmn.1, hmn.2]
  rw [ha, hb, hc, add_zero]
  rfl

lemma BfullSlice_lincomb_law (m : ℕ) {ι : Type*} (I : Finset ι) (c : ι → ℝ) (t : ι → ℝ≥0) :
    ∃ v : ℝ≥0, P1.map (fun ω1 : Ω1 => ∑ i ∈ I, c i * BfullSlice m (t i) ω1) = gaussianReal 0 v := by
  classical
  set c' : ι → ℝ := fun i =>
    if m ≤ Nat.floor (t i : ℝ) then c i else 0
  set u : ι → ℝ := fun i =>
    if m < Nat.floor (t i : ℝ) then 1
    else if m = Nat.floor (t i : ℝ) then (t i : ℝ) - (Nat.floor (t i : ℝ) : ℝ)
    else 0
  have hu : ∀ i ∈ I, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i _
    simp only [u]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · constructor
      · linarith [Nat.floor_le (t i).coe_nonneg]
      · linarith [Nat.lt_floor_add_one (t i : ℝ)]
    · exact ⟨le_rfl, zero_le_one⟩
  have heq : (fun ω1 : Ω1 => ∑ i ∈ I, c i * BfullSlice m (t i) ω1) =
      (fun ω1 : Ω1 => ∑ i ∈ I, c' i * B01 (u i) ω1) := by
    funext ω1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [BfullSlice, c', u]
    by_cases h1 : m < Nat.floor (t i : ℝ)
    · have hle : m ≤ Nat.floor (t i : ℝ) := le_of_lt h1
      simp [h1, hle]
    · by_cases h2 : m = Nat.floor (t i : ℝ)
      · have hle : m ≤ Nat.floor (t i : ℝ) := le_of_eq h2
        simp [h1, h2, hle]
      · have hle : ¬ m ≤ Nat.floor (t i : ℝ) := by omega
        simp [h1, h2, hle]
  rw [heq]
  exact ⟨_, B01_lincomb_law I c' u hu⟩

lemma Bfull_isGaussianProcess : IsGaussianProcess Bfull PBM := by
  constructor
  intro I
  have hm : Measurable (fun ω : ΩBM => I.restrict (Bfull · ω)) :=
    measurable_pi_lambda _ fun i => Bfull_measurable i.1
  have : IsGaussian (PBM.map (fun ω : ΩBM => I.restrict (Bfull · ω))) := by
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    set c : I → ℝ := fun i => L (Pi.single i 1)
    have hL_eq : ∀ x : I → ℝ, L x = ∑ i : I, c i * x i := by
      intro x
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hmap_eq : (PBM.map (fun ω : ΩBM => I.restrict (Bfull · ω))).map L =
        PBM.map (fun ω : ΩBM => ∑ i : I, c i * Bfull i.1 ω) := by
      rw [Measure.map_map L.continuous.measurable hm]
      congr 1
      funext ω
      exact hL_eq (I.restrict (Bfull · ω))
    rw [hmap_eq]
    set M : ℕ := (I.sup (fun t : ℝ≥0 => Nat.floor (t : ℝ))) + 1
    have hM : ∀ i : I, Nat.floor (i.1 : ℝ) < M := fun i =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun t : ℝ≥0 => Nat.floor (t : ℝ)) i.2)
    have hsum_eq : (fun ω : ΩBM => ∑ i : I, c i * Bfull i.1 ω) =
        (fun ω : ΩBM => ∑ m ∈ Finset.range M, (∑ i : I, c i * BfullSlice m i.1 (ω m))) := by
      funext ω
      simp_rw [fun i : I => Bfull_eq_sum_slice i.1 (hM i) ω, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum_eq]
    have hind : iIndepFun (fun m (ω : ΩBM) => ∑ i : I, c i * BfullSlice m i.1 (ω m)) PBM := by
      unfold PBM
      refine iIndepFun_infinitePi (P := fun _ : ℕ => P1)
        (X := fun m (ω1 : Ω1) => ∑ i : I, c i * BfullSlice m i.1 ω1) fun m => ?_
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
      unfold BfullSlice
      split_ifs
      · exact B01_measurable 1
      · exact B01_measurable _
      · exact measurable_const
    have hslice_law : ∀ m : ℕ, ∃ v : ℝ≥0,
        PBM.map (fun ω : ΩBM => ∑ i : I, c i * BfullSlice m i.1 (ω m)) = gaussianReal 0 v := by
      intro m
      obtain ⟨v, hv⟩ := BfullSlice_lincomb_law m Finset.univ c (fun i : I => i.1)
      refine ⟨v, ?_⟩
      have hm_slice : Measurable (fun ω1 : Ω1 => ∑ i : I, c i * BfullSlice m i.1 ω1) := by
        refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
        unfold BfullSlice
        split_ifs
        · exact B01_measurable 1
        · exact B01_measurable _
        · exact measurable_const
      have hcomp : (fun ω : ΩBM => ∑ i : I, c i * BfullSlice m i.1 (ω m)) =
          (fun ω1 : Ω1 => ∑ i : I, c i * BfullSlice m i.1 ω1) ∘ (fun ω : ΩBM => ω m) := rfl
      rw [hcomp, ← Measure.map_map hm_slice (measurable_pi_apply m)]
      unfold PBM
      rw [Measure.infinitePi_map_eval _ m]
      exact hv
    suffices ∀ s : Finset ℕ, ∃ v : ℝ≥0,
        PBM.map (fun ω : ΩBM => ∑ m ∈ s, ∑ i : I, c i * BfullSlice m i.1 (ω m)) =
          gaussianReal 0 v by
      obtain ⟨v, hv⟩ := this (Finset.range M)
      exact ⟨0, v, hv⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0, by simp [Measure.map_const, gaussianReal_zero_var]⟩
    | insert a s ha ih =>
      obtain ⟨va, hva⟩ := hslice_law a
      obtain ⟨vs, hvs⟩ := ih
      refine ⟨va + vs, ?_⟩
      have hfun : (fun ω : ΩBM => ∑ m ∈ insert a s, ∑ i : I, c i * BfullSlice m i.1 (ω m)) =
          (fun ω : ΩBM => ∑ i : I, c i * BfullSlice a i.1 (ω a)) +
          (fun ω : ΩBM => ∑ m ∈ s, ∑ i : I, c i * BfullSlice m i.1 (ω m)) := by
        funext ω; simp [Finset.sum_insert ha]
      rw [hfun]
      have hmeas_m : ∀ m : ℕ, Measurable (fun ω : ΩBM => ∑ i : I, c i * BfullSlice m i.1 (ω m)) := by
        intro m
        refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
        unfold BfullSlice
        split_ifs
        · exact (B01_measurable 1).comp (measurable_pi_apply m)
        · exact (B01_measurable _).comp (measurable_pi_apply m)
        · exact measurable_const
      have hind_as : IndepFun (fun ω : ΩBM => ∑ i : I, c i * BfullSlice a i.1 (ω a))
          (fun ω : ΩBM => ∑ m ∈ s, ∑ i : I, c i * BfullSlice m i.1 (ω m)) PBM := by
        have h2 := (hind.indepFun_finsetSum_of_notMem hmeas_m ha).symm
        convert h2 using 1
        funext ω; simp
      simpa using gaussianReal_add_gaussianReal_of_indepFun hind_as hva hvs
  exact ⟨this⟩

lemma B01_integral {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ ω, B01 t ω ∂P1 = 0 := by
  have hlaw : P1.map (B01 t) = gaussianReal 0 t.toNNReal := by
    have h := B01_lincomb_law ({()} : Finset Unit) (fun _ => 1) (fun _ => t) (by simp [ht0, ht1])
    simpa using h
  have h1 := integral_map (B01_measurable t).aemeasurable (aestronglyMeasurable_id (μ := P1.map (B01 t)))
  simp only [id_eq] at h1
  rw [hlaw, integral_id_gaussianReal] at h1
  exact h1.symm

lemma B01_memLp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : MemLp (B01 t) 2 P1 := by
  have hlaw : HasLaw (B01 t) (gaussianReal 0 t.toNNReal) P1 :=
    ⟨(B01_measurable t).aemeasurable, by
      have h := B01_lincomb_law ({()} : Finset Unit) (fun _ => 1) (fun _ => t) (by simp [ht0, ht1])
      simpa using h⟩
  exact hlaw.hasGaussianLaw.memLp_two

lemma B01_cov {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cov[B01 s, B01 t; P1] = min s t := by
  have hlaw_s : P1.map (B01 s) = gaussianReal 0 s.toNNReal := by
    simpa using B01_lincomb_law ({()} : Finset Unit) (fun _ => 1) (fun _ => s) (by simp [hs0, hs1])
  have hlaw_t : P1.map (B01 t) = gaussianReal 0 t.toNNReal := by
    simpa using B01_lincomb_law ({()} : Finset Unit) (fun _ => 1) (fun _ => t) (by simp [ht0, ht1])
  have hlaw_add : P1.map (fun ω => B01 s ω + B01 t ω) =
      gaussianReal 0 (s + t + 2 * min s t).toNNReal := by
    have h := B01_lincomb_law (Finset.univ : Finset Bool) (fun _ => 1)
      (fun b => if b then s else t) (by intro b _; cases b <;> simp [hs0, hs1, ht0, ht1])
    convert h using 2
    · funext ω; simp [add_comm]
    · simp [min_comm]; ring
  have hvs : Var[B01 s; P1] = s := by
    rw [← variance_id_map (B01_measurable s).aemeasurable, hlaw_s, variance_id_gaussianReal,
      Real.coe_toNNReal _ hs0]
  have hvt : Var[B01 t; P1] = t := by
    rw [← variance_id_map (B01_measurable t).aemeasurable, hlaw_t, variance_id_gaussianReal,
      Real.coe_toNNReal _ ht0]
  have hvadd : Var[B01 s + B01 t; P1] = s + t + 2 * min s t := by
    have hmeas : Measurable (B01 s + B01 t) := (B01_measurable s).add (B01_measurable t)
    have hnn : 0 ≤ s + t + 2 * min s t := by
      have : 0 ≤ min s t := le_min hs0 ht0
      linarith
    rw [← variance_id_map hmeas.aemeasurable, show B01 s + B01 t = fun ω => B01 s ω + B01 t ω from rfl,
      hlaw_add, variance_id_gaussianReal, Real.coe_toNNReal _ hnn]
  have hvar_add := variance_add (B01_memLp hs0 hs1) (B01_memLp ht0 ht1)
  linarith

lemma Bfull_integral (t : ℝ≥0) : PBM[Bfull t] = 0 := by
  unfold Bfull
  have hm : ∀ m : ℕ, MeasurePreserving (fun ω : ΩBM => ω m) PBM P1 := fun m =>
    ⟨measurable_pi_apply m, Measure.infinitePi_map_eval _ m⟩
  have hint1 : ∀ m : ℕ, Integrable (fun ω : ΩBM => B01 1 (ω m)) PBM := fun m =>
    ((B01_memLp zero_le_one le_rfl).comp_measurePreserving (hm m)).integrable one_le_two
  have hfrac0 : 0 ≤ (t : ℝ) - (Nat.floor (t : ℝ) : ℝ) := by linarith [Nat.floor_le t.coe_nonneg]
  have hfrac1 : (t : ℝ) - (Nat.floor (t : ℝ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (t : ℝ)]
  have hint2 : Integrable (fun ω : ΩBM => B01 ((t : ℝ) - (Nat.floor (t : ℝ) : ℝ)) (ω (Nat.floor (t : ℝ)))) PBM :=
    ((B01_memLp hfrac0 hfrac1).comp_measurePreserving (hm _)).integrable one_le_two
  rw [integral_add (integrable_finsetSum _ fun m _ => hint1 m) hint2,
    integral_finsetSum _ fun m _ => hint1 m]
  have h1 : ∀ m : ℕ, ∫ ω, B01 1 (ω m) ∂PBM = 0 := fun m => by
    rw [← B01_integral zero_le_one le_rfl, ← (hm m).map_eq,
      integral_map (measurable_pi_apply m).aemeasurable (B01_measurable 1).aestronglyMeasurable]
  have h2 : ∫ ω, B01 ((t : ℝ) - (Nat.floor (t : ℝ) : ℝ)) (ω (Nat.floor (t : ℝ))) ∂PBM = 0 := by
    rw [← B01_integral hfrac0 hfrac1, ← (hm (Nat.floor (t : ℝ))).map_eq,
      integral_map (measurable_pi_apply _).aemeasurable (B01_measurable _).aestronglyMeasurable]
  simp [h1, h2]

lemma Bfull_cov {s t : ℝ≥0} (hst : s ≤ t) : cov[Bfull s, Bfull t; PBM] = s := by
  set M : ℕ := Nat.floor (t : ℝ) + 1
  have hMs : Nat.floor (s : ℝ) < M :=
    Nat.lt_succ_of_le (Nat.floor_mono (NNReal.coe_le_coe.mpr hst))
  have hMt : Nat.floor (t : ℝ) < M := Nat.lt_succ_self _
  have hs_eq : Bfull s = fun ω => ∑ m : Fin M, BfullSlice m.1 s (ω m.1) :=
    funext fun ω => by rw [Bfull_eq_sum_slice s hMs ω, ← Fin.sum_univ_eq_sum_range]
  have ht_eq : Bfull t = fun ω => ∑ m : Fin M, BfullSlice m.1 t (ω m.1) :=
    funext fun ω => by rw [Bfull_eq_sum_slice t hMt ω, ← Fin.sum_univ_eq_sum_range]
  rw [hs_eq, ht_eq]
  have hmem_slice : ∀ (m : ℕ) (u : ℝ≥0), MemLp (fun ω : ΩBM => BfullSlice m u (ω m)) 2 PBM := by
    intro m u
    have hm : MeasurePreserving (fun ω : ΩBM => ω m) PBM P1 :=
      ⟨measurable_pi_apply m, Measure.infinitePi_map_eval _ m⟩
    unfold BfullSlice
    split_ifs
    · exact (B01_memLp zero_le_one le_rfl).comp_measurePreserving hm
    · have h0 : 0 ≤ (u : ℝ) - (Nat.floor (u : ℝ) : ℝ) := by linarith [Nat.floor_le u.coe_nonneg]
      have h1 : (u : ℝ) - (Nat.floor (u : ℝ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (u : ℝ)]
      exact (B01_memLp h0 h1).comp_measurePreserving hm
    · exact memLp_const 0
  rw [covariance_fun_sum_left (fun m : Fin M => hmem_slice m.1 s)
    (memLp_finsetSum _ fun m _ => hmem_slice m.1 t)]
  have hsum2 : ∑ m : Fin M,
      cov[fun ω => BfullSlice m.1 s (ω m.1), fun ω => ∑ k : Fin M, BfullSlice k.1 t (ω k.1); PBM] =
      ∑ m : Fin M, cov[fun ω => BfullSlice m.1 s (ω m.1), fun ω => BfullSlice m.1 t (ω m.1); PBM] := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [covariance_fun_sum_right (fun k : Fin M => hmem_slice k.1 t) (hmem_slice m.1 s)]
    refine Finset.sum_eq_single m ?_ ?_
    · intro k _ hkm
      have hkm' : k.1 ≠ m.1 := fun h => hkm (Fin.ext h)
      have hind : IndepFun (fun ω : ΩBM => BfullSlice m.1 s (ω m.1))
          (fun ω : ΩBM => BfullSlice k.1 t (ω k.1)) PBM := by
        have h1 : IndepFun (fun ω : ΩBM => ω m.1) (fun ω : ΩBM => ω k.1) PBM :=
          (iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)).indepFun hkm'.symm
        have hm1 : Measurable (BfullSlice m.1 s) := by
          unfold BfullSlice; split_ifs; exact B01_measurable 1; exact B01_measurable _; exact measurable_const
        have hm2 : Measurable (BfullSlice k.1 t) := by
          unfold BfullSlice; split_ifs; exact B01_measurable 1; exact B01_measurable _; exact measurable_const
        exact h1.comp hm1 hm2
      exact hind.covariance_eq_zero (hmem_slice m.1 s) (hmem_slice k.1 t)
    · intro habs; exact absurd hm habs
  rw [hsum2, Fin.sum_univ_eq_sum_range (f := fun m =>
    cov[fun ω => BfullSlice m s (ω m), fun ω => BfullSlice m t (ω m); PBM])]
  have hcov_diag : ∀ m ∈ Finset.range M,
      cov[fun ω => BfullSlice m s (ω m), fun ω => BfullSlice m t (ω m); PBM] =
        if m < Nat.floor (s : ℝ) then 1
        else if m = Nat.floor (s : ℝ) then (s : ℝ) - (Nat.floor (s : ℝ) : ℝ)
        else 0 := by
    intro m _
    have hm : MeasurePreserving (fun ω : ΩBM => ω m) PBM P1 :=
      ⟨measurable_pi_apply m, Measure.infinitePi_map_eval _ m⟩
    have hm1 : Measurable (BfullSlice m s) := by
      unfold BfullSlice; split_ifs; exact B01_measurable 1; exact B01_measurable _; exact measurable_const
    have hm2 : Measurable (BfullSlice m t) := by
      unfold BfullSlice; split_ifs; exact B01_measurable 1; exact B01_measurable _; exact measurable_const
    have hcov_p1 : cov[fun ω => BfullSlice m s (ω m), fun ω => BfullSlice m t (ω m); PBM] =
        cov[BfullSlice m s, BfullSlice m t; P1] := by
      rw [← hm.map_eq, covariance_map hm1.aestronglyMeasurable hm2.aestronglyMeasurable
        (measurable_pi_apply m).aemeasurable]
      rfl
    rw [hcov_p1]
    have hfl_le : Nat.floor (s : ℝ) ≤ Nat.floor (t : ℝ) :=
      Nat.floor_mono (NNReal.coe_le_coe.mpr hst)
    by_cases h1 : m < Nat.floor (s : ℝ)
    · have h1t : m < Nat.floor (t : ℝ) := lt_of_lt_of_le h1 hfl_le
      have hs_fn : BfullSlice m s = B01 1 := funext fun _ => by simp [BfullSlice, h1]
      have ht_fn : BfullSlice m t = B01 1 := funext fun _ => by simp [BfullSlice, h1t]
      rw [hs_fn, ht_fn, B01_cov zero_le_one le_rfl zero_le_one le_rfl, min_self, if_pos h1]
    · by_cases h2 : m = Nat.floor (s : ℝ)
      · have hs0 : 0 ≤ (s : ℝ) - (Nat.floor (s : ℝ) : ℝ) := by linarith [Nat.floor_le s.coe_nonneg]
        have hs1 : (s : ℝ) - (Nat.floor (s : ℝ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (s : ℝ)]
        have hs_fn : BfullSlice m s = B01 ((s : ℝ) - (Nat.floor (s : ℝ) : ℝ)) :=
          funext fun _ => by simp [BfullSlice, h1, h2]
        by_cases h2t : m < Nat.floor (t : ℝ)
        · have ht_fn : BfullSlice m t = B01 1 := funext fun _ => by simp [BfullSlice, h2t]
          rw [hs_fn, ht_fn, B01_cov hs0 hs1 zero_le_one le_rfl, min_eq_left hs1, if_neg h1, if_pos h2]
        · have h2eq : m = Nat.floor (t : ℝ) := by omega
          have ht0 : 0 ≤ (t : ℝ) - (Nat.floor (t : ℝ) : ℝ) := by linarith [Nat.floor_le t.coe_nonneg]
          have ht1 : (t : ℝ) - (Nat.floor (t : ℝ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (t : ℝ)]
          have ht_fn : BfullSlice m t = B01 ((t : ℝ) - (Nat.floor (t : ℝ) : ℝ)) :=
            funext fun _ => by simp [BfullSlice, h2t, h2eq]
          have hle_frac : (s : ℝ) - (Nat.floor (s : ℝ) : ℝ) ≤ (t : ℝ) - (Nat.floor (t : ℝ) : ℝ) := by
            have heq_fl : Nat.floor (s : ℝ) = Nat.floor (t : ℝ) := by omega
            have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
            rw [heq_fl]; linarith
          rw [hs_fn, ht_fn, B01_cov hs0 hs1 ht0 ht1, min_eq_left hle_frac, if_neg h1, if_pos h2]
      · have hs_fn : BfullSlice m s = fun _ => 0 := funext fun _ => by simp [BfullSlice, h1, h2]
        rw [hs_fn, covariance_const_left, if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl hcov_diag]
  set n := Nat.floor (s : ℝ)
  have hsplit : Finset.range M = Finset.range (n + 1) ∪ Finset.Ico (n + 1) M := by
    ext k; simp; omega
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) M) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ]
  have ha : ∑ m ∈ Finset.range n, (if m < n then (1 : ℝ) else if m = n then (s : ℝ) - n else 0) =
      (n : ℝ) := by
    have h1 : ∀ m ∈ Finset.range n,
        (if m < n then (1 : ℝ) else if m = n then (s : ℝ) - n else 0) = 1 :=
      fun m hm => if_pos (Finset.mem_range.mp hm)
    rw [Finset.sum_congr rfl h1]
    simp
  have hb : (if n < n then (1 : ℝ) else if n = n then (s : ℝ) - n else 0) = (s : ℝ) - n := by
    simp
  have hc : ∑ m ∈ Finset.Ico (n + 1) M,
      (if m < n then (1 : ℝ) else if m = n then (s : ℝ) - n else 0) = 0 :=
    Finset.sum_eq_zero fun m hm => by
      have : ¬ m < n ∧ m ≠ n := by simp at hm; omega
      simp [this.1, this.2]
  rw [ha, hb, hc]
  ring

theorem exists_brownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ B : ℝ≥0 → Ω → ℝ,
        IsBrownianReal B P ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, B 0 ω = 0) :=
  ⟨ΩBM, inferInstance, PBM, inferInstance, Bfull,
    ⟨Bfull_isGaussianProcess.isPreBrownianReal_of_covariance Bfull_integral (fun _ _ h => Bfull_cov h),
      Bfull_ae_continuous⟩,
    Bfull_measurable, Bfull_zero⟩


lemma flow_pos (A : ℝ → ℝ) (s t : ℝ) : 0 < flow A s t := Real.exp_pos _
lemma flow_ne_zero (A : ℝ → ℝ) (s t : ℝ) : flow A s t ≠ 0 := (flow_pos A s t).ne'
lemma flow_self (A : ℝ → ℝ) (t : ℝ) : flow A t t = 1 := by simp [flow]

lemma flow_mul {A : ℝ → ℝ} (hA : Continuous A) (r s t : ℝ) :
    flow A r s * flow A s t = flow A r t := by
  unfold flow
  rw [← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals
    (hA.intervalIntegrable r s) (hA.intervalIntegrable s t)]

lemma flow_inv_mul {A : ℝ → ℝ} (hA : Continuous A) (r t : ℝ) :
    flow A r t = flow A 0 t * (flow A 0 r)⁻¹ := by
  have h := flow_mul hA 0 r t
  have hpos := flow_ne_zero A 0 r
  field_simp [hpos]
  linarith

lemma flow_continuous {A : ℝ → ℝ} (hA : Continuous A) (s : ℝ) :
    Continuous (flow A s) := by
  unfold flow
  exact Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun a b => hA.intervalIntegrable a b) s)

lemma hasDerivAt_flow_zero {A : ℝ → ℝ} (hA : Continuous A) (t : ℝ) :
    HasDerivAt (fun x => flow A 0 x) (A t * flow A 0 t) t := by
  have hint : HasDerivAt (fun x => ∫ r in (0 : ℝ)..x, A r) (A t) t :=
    intervalIntegral.integral_hasDerivAt_right (hA.intervalIntegrable 0 t)
      (hA.stronglyMeasurableAtFilter volume (𝓝 t)) hA.continuousAt
  have h := hint.exp
  rw [mul_comm] at h
  exact h

lemma hasDerivAt_inv_flow_zero {A : ℝ → ℝ} (hA : Continuous A) (t : ℝ) :
    HasDerivAt (fun x => (flow A 0 x)⁻¹) (- A t * (flow A 0 t)⁻¹) t := by
  have h := (hasDerivAt_flow_zero hA t).inv (flow_ne_zero A 0 t)
  have heq : -(A t * flow A 0 t) / (flow A 0 t) ^ 2 = - A t * (flow A 0 t)⁻¹ := by
    have hne := flow_ne_zero A 0 t
    field_simp [hne]
  rw [heq] at h
  exact h

lemma mean_eq_of_deriv {A a m : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m) (hode : ∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    m t = flow A s t * m s + ∫ r in s..t, flow A r t * a r := by
  set f : ℝ → ℝ := fun r => (flow A 0 r)⁻¹ * m r
  have hderiv : ∀ r ∈ Set.uIcc s t, HasDerivAt f ((flow A 0 r)⁻¹ * a r) r := by
    intro r hr
    have hr0 : 0 ≤ r := by rw [Set.uIcc_of_le hst] at hr; linarith [hr.1]
    have hmd : HasDerivAt m (A r * m r + a r) r := by
      rw [← hode r hr0]; exact (hm.differentiable one_ne_zero r).hasDerivAt
    have hmul := (hasDerivAt_inv_flow_zero hA r).mul hmd
    have heq : (- A r * (flow A 0 r)⁻¹) * m r + (flow A 0 r)⁻¹ * (A r * m r + a r) =
        (flow A 0 r)⁻¹ * a r := by ring
    rw [heq] at hmul
    exact hmul
  have hcont_g : Continuous (fun r => (flow A 0 r)⁻¹ * a r) :=
    ((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r)).mul ha
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_g.intervalIntegrable s t)
  have hmul : ∫ r in s..t, flow A r t * a r = flow A 0 t * ∫ r in s..t, (flow A 0 r)⁻¹ * a r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [flow_inv_mul hA r t]; ring
  rw [hmul, hftc]
  simp only [f]
  have hne0 := flow_ne_zero A 0 t
  have hnes := flow_ne_zero A 0 s
  rw [show flow A s t = flow A 0 t * (flow A 0 s)⁻¹ from flow_inv_mul hA s t]
  field_simp [hne0, hnes]; ring

lemma var_eq_of_deriv {A v g : ℝ → ℝ} (hA : Continuous A) (hv : ContDiff ℝ 1 v)
    (hg : Continuous g) (hode : ∀ t : ℝ, 0 ≤ t → deriv v t = 2 * A t * v t + g t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    v t = (flow A s t) ^ 2 * v s + ∫ r in s..t, (flow A r t) ^ 2 * g r := by
  set f : ℝ → ℝ := fun r => ((flow A 0 r)⁻¹) ^ 2 * v r
  have hderiv : ∀ r ∈ Set.uIcc s t, HasDerivAt f (((flow A 0 r)⁻¹) ^ 2 * g r) r := by
    intro r hr
    have hr0 : 0 ≤ r := by rw [Set.uIcc_of_le hst] at hr; linarith [hr.1]
    have hvd : HasDerivAt v (2 * A r * v r + g r) r := by
      rw [← hode r hr0]; exact (hv.differentiable one_ne_zero r).hasDerivAt
    have hinv2 : HasDerivAt (fun x => ((flow A 0 x)⁻¹) ^ 2)
        (2 * (flow A 0 r)⁻¹ * (- A r * (flow A 0 r)⁻¹)) r := by
      simpa [pow_one] using (hasDerivAt_inv_flow_zero hA r).fun_pow 2
    have hmul := hinv2.mul hvd
    have heq : (2 * (flow A 0 r)⁻¹ * (- A r * (flow A 0 r)⁻¹)) * v r +
        ((flow A 0 r)⁻¹) ^ 2 * (2 * A r * v r + g r) = ((flow A 0 r)⁻¹) ^ 2 * g r := by ring
    rw [heq] at hmul
    exact hmul
  have hcont_g : Continuous (fun r => ((flow A 0 r)⁻¹) ^ 2 * g r) :=
    (((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r)).pow 2).mul hg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_g.intervalIntegrable s t)
  have hmul : ∫ r in s..t, (flow A r t) ^ 2 * g r =
      (flow A 0 t) ^ 2 * ∫ r in s..t, ((flow A 0 r)⁻¹) ^ 2 * g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [flow_inv_mul hA r t]; ring
  rw [hmul, hftc]
  simp only [f]
  have hne0 := flow_ne_zero A 0 t
  have hnes := flow_ne_zero A 0 s
  rw [show flow A s t = flow A 0 t * (flow A 0 s)⁻¹ from flow_inv_mul hA s t]
  field_simp [hne0, hnes]; ring

lemma deriv_eq_of_mean_integral {A a m : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m)
    (hint : ∀ t : ℝ, 0 ≤ t → m t = flow A 0 t * m 0 + ∫ r in (0 : ℝ)..t, flow A r t * a r)
    {t : ℝ} (ht : 0 ≤ t) :
    deriv m t = A t * m t + a t := by
  set F : ℝ → ℝ := fun x => flow A 0 x * (m 0 + ∫ r in (0 : ℝ)..x, (flow A 0 r)⁻¹ * a r)
  have hEq : Set.EqOn m F (Set.Ici 0) := by
    intro x hx; rw [hint x hx]; simp only [F]
    have hmul : ∫ r in (0 : ℝ)..x, flow A r x * a r =
        flow A 0 x * ∫ r in (0 : ℝ)..x, (flow A 0 r)⁻¹ * a r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [flow_inv_mul hA r x]; ring
    rw [hmul]; ring
  have hcont_g : Continuous (fun r => (flow A 0 r)⁻¹ * a r) :=
    ((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r)).mul ha
  have hFd : HasDerivAt F
      (A t * flow A 0 t * (m 0 + ∫ r in (0 : ℝ)..t, (flow A 0 r)⁻¹ * a r) +
        flow A 0 t * ((flow A 0 t)⁻¹ * a t)) t :=
    (hasDerivAt_flow_zero hA t).mul
      ((intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 t)
        (hcont_g.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_g.continuousAt).const_add (m 0))
  have hmd : HasDerivWithinAt m (deriv m t) (Set.Ici 0) t :=
    (hm.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
  have hFd' : HasDerivWithinAt m _ (Set.Ici 0) t := hFd.hasDerivWithinAt.congr hEq (hEq ht)
  have heq_d := UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici (0 : ℝ) t ht) hmd hFd'
  rw [heq_d, hEq ht]; simp only [F]
  have hne := flow_ne_zero A 0 t
  field_simp [hne]

lemma deriv_eq_of_var_integral {A v g : ℝ → ℝ} (hA : Continuous A) (hv : ContDiff ℝ 1 v)
    (hg : Continuous g)
    (hint : ∀ t : ℝ, 0 ≤ t → v t = (flow A 0 t) ^ 2 * v 0 + ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * g r)
    {t : ℝ} (ht : 0 ≤ t) :
    deriv v t - 2 * A t * v t = g t := by
  set F : ℝ → ℝ := fun x => (flow A 0 x) ^ 2 * (v 0 + ∫ r in (0 : ℝ)..x, ((flow A 0 r)⁻¹) ^ 2 * g r)
  have hEq : Set.EqOn v F (Set.Ici 0) := by
    intro x hx; rw [hint x hx]; simp only [F]
    have hmul : ∫ r in (0 : ℝ)..x, (flow A r x) ^ 2 * g r =
        (flow A 0 x) ^ 2 * ∫ r in (0 : ℝ)..x, ((flow A 0 r)⁻¹) ^ 2 * g r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [flow_inv_mul hA r x]; ring
    rw [hmul]; ring
  have hcont_g : Continuous (fun r => ((flow A 0 r)⁻¹) ^ 2 * g r) :=
    (((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r)).pow 2).mul hg
  have hFd : HasDerivAt F
      ((2 * flow A 0 t * (A t * flow A 0 t)) * (v 0 + ∫ r in (0 : ℝ)..t, ((flow A 0 r)⁻¹) ^ 2 * g r) +
        (flow A 0 t) ^ 2 * (((flow A 0 t)⁻¹) ^ 2 * g t)) t := by
    have h1 : HasDerivAt (fun x => (flow A 0 x) ^ 2) (2 * flow A 0 t * (A t * flow A 0 t)) t := by
      simpa [pow_one] using (hasDerivAt_flow_zero hA t).fun_pow 2
    exact h1.mul
      ((intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 t)
        (hcont_g.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_g.continuousAt).const_add (v 0))
  have hvd : HasDerivWithinAt v (deriv v t) (Set.Ici 0) t :=
    (hv.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
  have hFd' : HasDerivWithinAt v _ (Set.Ici 0) t := hFd.hasDerivWithinAt.congr hEq (hEq ht)
  have heq_d := UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffOn_Ici (0 : ℝ) t ht) hvd hFd'
  rw [heq_d, hEq ht]; simp only [F]
  have hne := flow_ne_zero A 0 t
  field_simp [hne]; ring


lemma indepFun_prod_of_indepFun
    {Ω₁ Ω₂ α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {g₁ : Ω₁ → α₁} {f₁ : Ω₁ → β₁} {g₂ : Ω₂ → α₂} {f₂ : Ω₂ → β₂}
    (hg₁ : Measurable g₁) (hf₁ : Measurable f₁)
    (hg₂ : Measurable g₂) (hf₂ : Measurable f₂)
    (h1 : IndepFun g₁ f₁ μ₁) (h2 : IndepFun g₂ f₂ μ₂) :
    IndepFun (fun p : Ω₁ × Ω₂ => (g₁ p.1, g₂ p.2))
      (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2)) (μ₁.prod μ₂) := by
  have hmg : Measurable (fun p : Ω₁ × Ω₂ => (g₁ p.1, g₂ p.2)) :=
    (hg₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd)
  have hmf : Measurable (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2)) :=
    (hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)
  rw [indepFun_iff_map_prod_eq_prod_map_map hmg.aemeasurable hmf.aemeasurable]
  have hmap_g : (μ₁.prod μ₂).map (fun p : Ω₁ × Ω₂ => (g₁ p.1, g₂ p.2)) =
      (μ₁.map g₁).prod (μ₂.map g₂) := (Measure.map_prod_map μ₁ μ₂ hg₁ hg₂).symm
  have hmap_f : (μ₁.prod μ₂).map (fun p : Ω₁ × Ω₂ => (f₁ p.1, f₂ p.2)) =
      (μ₁.map f₁).prod (μ₂.map f₂) := (Measure.map_prod_map μ₁ μ₂ hf₁ hf₂).symm
  rw [hmap_g, hmap_f]
  have : IsProbabilityMeasure (μ₁.map g₁) := Measure.isProbabilityMeasure_map hg₁.aemeasurable
  have : IsProbabilityMeasure (μ₂.map g₂) := Measure.isProbabilityMeasure_map hg₂.aemeasurable
  have : IsProbabilityMeasure (μ₁.map f₁) := Measure.isProbabilityMeasure_map hf₁.aemeasurable
  have : IsProbabilityMeasure (μ₂.map f₂) := Measure.isProbabilityMeasure_map hf₂.aemeasurable
  symm
  refine Measure.prod_eq_generateFrom
    generateFrom_prod generateFrom_prod
    isPiSystem_prod isPiSystem_prod
    ((μ₁.map g₁).toFiniteSpanningSetsIn.prod (μ₂.map g₂).toFiniteSpanningSetsIn)
    ((μ₁.map f₁).toFiniteSpanningSetsIn.prod (μ₂.map f₂).toFiniteSpanningSetsIn)
    ?_
  rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  rw [Measure.map_apply (hmg.prodMk hmf) ((hs₁.prod hs₂).prod (ht₁.prod ht₂))]
  have hpre : (fun p : Ω₁ × Ω₂ => ((g₁ p.1, g₂ p.2), (f₁ p.1, f₂ p.2))) ⁻¹'
      ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) =
      (g₁ ⁻¹' s₁ ∩ f₁ ⁻¹' t₁) ×ˢ (g₂ ⁻¹' s₂ ∩ f₂ ⁻¹' t₂) := by
    ext ⟨ω₁, ω₂⟩
    simp [and_left_comm, and_assoc]
  rw [hpre, Measure.prod_prod,
    indepFun_iff_measure_inter_preimage_eq_mul.mp h1 s₁ t₁ hs₁ ht₁,
    indepFun_iff_measure_inter_preimage_eq_mul.mp h2 s₂ t₂ hs₂ ht₂,
    Measure.prod_prod, Measure.prod_prod,
    Measure.map_apply hg₁ hs₁, Measure.map_apply hg₂ hs₂,
    Measure.map_apply hf₁ ht₁, Measure.map_apply hf₂ ht₂]
  ring


lemma complex_re_im_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℂ} {m : ℝ}
    (hZ : MemLp Z 2 P) (hmean : ∫ ω, Z ω ∂P = (m : ℂ)) :
    MemLp (fun ω => (Z ω).re) 2 P ∧
    MemLp (fun ω => (Z ω).im) 2 P ∧
    (∫ ω, (Z ω).re ∂P) = m ∧
    (∫ ω, (Z ω).im ∂P) = 0 ∧
    (∫ ω, ‖Z ω - (m : ℂ)‖ ^ 2 ∂P) =
      Var[fun ω => (Z ω).re; P] + Var[fun ω => (Z ω).im; P] ∧
    (∫ ω, (Z ω - (m : ℂ)) ^ 2 ∂P).re =
      Var[fun ω => (Z ω).re; P] - Var[fun ω => (Z ω).im; P] := by
  have hre_mem : MemLp (fun ω => (Z ω).re) 2 P := Complex.reCLM.comp_memLp' hZ
  have him_mem : MemLp (fun ω => (Z ω).im) 2 P := Complex.imCLM.comp_memLp' hZ
  have hintZ : Integrable Z P := hZ.integrable one_le_two
  have hre_mean : ∫ ω, (Z ω).re ∂P = m := by
    simpa [hmean] using Complex.reCLM.integral_comp_comm hintZ
  have him_mean : ∫ ω, (Z ω).im ∂P = 0 := by
    simpa [hmean] using Complex.imCLM.integral_comp_comm hintZ
  have hre_sq : Integrable (fun ω => ((Z ω).re - m) ^ 2) P :=
    (hre_mem.sub (memLp_const m)).integrable_sq
  have him_sq : Integrable (fun ω => (Z ω).im ^ 2) P := him_mem.integrable_sq
  have hvar_re : Var[fun ω => (Z ω).re; P] = ∫ ω, ((Z ω).re - m) ^ 2 ∂P := by
    rw [variance_eq_integral hre_mem.aestronglyMeasurable.aemeasurable, hre_mean]
  have hvar_im : Var[fun ω => (Z ω).im; P] = ∫ ω, (Z ω).im ^ 2 ∂P := by
    rw [variance_eq_integral him_mem.aestronglyMeasurable.aemeasurable, him_mean]
    simp
  have hnorm : ∫ ω, ‖Z ω - (m : ℂ)‖ ^ 2 ∂P =
      Var[fun ω => (Z ω).re; P] + Var[fun ω => (Z ω).im; P] := by
    rw [hvar_re, hvar_im, ← integral_add hre_sq him_sq]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hpseudo : (∫ ω, (Z ω - (m : ℂ)) ^ 2 ∂P).re =
      Var[fun ω => (Z ω).re; P] - Var[fun ω => (Z ω).im; P] := by
    have hint_sq : Integrable (fun ω => (Z ω - (m : ℂ)) ^ 2) P := by
      have hsub : MemLp (fun ω => Z ω - (m : ℂ)) 2 P := hZ.sub (memLp_const (m : ℂ))
      refine hsub.norm.integrable_sq.mono' (hsub.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω => ?_)
      simp [norm_pow]
    have hcomp := Complex.reCLM.integral_comp_comm hint_sq
    rw [show (∫ ω, (Z ω - (m : ℂ)) ^ 2 ∂P).re = Complex.reCLM (∫ ω, (Z ω - (m : ℂ)) ^ 2 ∂P) from rfl,
      ← hcomp, hvar_re, hvar_im, ← integral_sub hre_sq him_sq]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [sq]
  exact ⟨hre_mem, him_mem, hre_mean, him_mean, hnorm, hpseudo⟩


lemma necessity_realizes {A a m v σ : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m) (hv : ContDiff ℝ 1 v) (hσ : Continuous σ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hR : Realizes A a m v σ P X) :
    (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
    (∀ t : ℝ, 0 ≤ t → deriv v t - 2 * A t * v t = (σ t) ^ 2) := by
  obtain ⟨_, hmarg, htrans⟩ := hR
  have hmean_int : ∀ t : ℝ, 0 ≤ t →
      m t = flow A 0 t * m 0 + ∫ r in (0 : ℝ)..t, flow A r t * a r := by
    intro t ht
    have h0 := hmarg 0 le_rfl
    have ht' := hmarg t ht
    have htr := (htrans 0 t le_rfl ht).1
    have hmeas_inn : Measurable (innovation A a X 0 t) :=
      ht'.1.sub ((measurable_const.mul h0.1).add measurable_const)
    have hint_inn : ∫ ω, innovation A a X 0 t ω ∂P = 0 := by
      have h1 := integral_map hmeas_inn.aemeasurable (aestronglyMeasurable_id (μ := P.map (innovation A a X 0 t)))
      simp only [id_eq] at h1
      rw [htr, integral_id_gaussianReal] at h1
      exact h1.symm
    have hX0_int : Integrable (X 0) P := h0.2.1.integrable one_le_two
    have hXt_int : Integrable (X t) P := ht'.2.1.integrable one_le_two
    have hcalc : ∫ ω, innovation A a X 0 t ω ∂P =
        (∫ ω, X t ω ∂P) - (flow A 0 t * (∫ ω, X 0 ω ∂P) + ∫ r in (0 : ℝ)..t, flow A r t * a r) := by
      unfold innovation
      have h1 := integral_sub hXt_int ((hX0_int.const_mul (flow A 0 t)).add
        (integrable_const (∫ r in (0 : ℝ)..t, flow A r t * a r)))
      have h2 := integral_add (hX0_int.const_mul (flow A 0 t))
        (integrable_const (∫ r in (0 : ℝ)..t, flow A r t * a r))
      simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at h1 h2
      linarith
    rw [hcalc, ht'.2.2.2.1, h0.2.2.2.1] at hint_inn
    linarith
  have hvar_int : ∀ t : ℝ, 0 ≤ t →
      v t = (flow A 0 t) ^ 2 * v 0 + ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * (σ r) ^ 2 := by
    intro t ht
    have h0 := hmarg 0 le_rfl
    have ht' := hmarg t ht
    obtain ⟨htr_law, htr_ind⟩ := htrans 0 t le_rfl ht
    have hind : IndepFun (X 0) (innovation A a X 0 t) P :=
      htr_ind.comp (measurable_pi_apply (⟨0, le_rfl, le_rfl⟩ : Set.Icc (0 : ℝ) 0)) measurable_id
    have hind2 : IndepFun (fun ω => flow A 0 t * X 0 ω + ∫ r in (0 : ℝ)..t, flow A r t * a r)
        (innovation A a X 0 t) P :=
      hind.comp (φ := fun x => flow A 0 t * x + ∫ r in (0 : ℝ)..t, flow A r t * a r)
        (by fun_prop) measurable_id
    have hmem_lhs : MemLp (fun ω => flow A 0 t * X 0 ω + ∫ r in (0 : ℝ)..t, flow A r t * a r) 2 P :=
      (h0.2.1.const_mul _).add (memLp_const _)
    have hmem_inn : MemLp (innovation A a X 0 t) 2 P := ht'.2.1.sub hmem_lhs
    have hadd : (fun ω => flow A 0 t * X 0 ω + ∫ r in (0 : ℝ)..t, flow A r t * a r) +
        innovation A a X 0 t = X t := by
      funext ω; simp [innovation]
    have hv := hind2.variance_add hmem_lhs hmem_inn
    rw [hadd, ht'.2.2.2.2] at hv
    have hvar_lhs : Var[fun ω => flow A 0 t * X 0 ω + ∫ r in (0 : ℝ)..t, flow A r t * a r; P] =
        (flow A 0 t) ^ 2 * v 0 := by
      rw [variance_add_const (h0.2.1.const_mul (flow A 0 t)).aestronglyMeasurable,
        variance_const_mul, h0.2.2.2.2]
    have hmeas_inn : Measurable (innovation A a X 0 t) :=
      ht'.1.sub ((measurable_const.mul h0.1).add measurable_const)
    have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..t, (flow A r t * σ r) ^ 2 :=
      intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
    have hvar_inn : Var[innovation A a X 0 t; P] = ∫ r in (0 : ℝ)..t, (flow A r t * σ r) ^ 2 := by
      rw [← variance_id_map hmeas_inn.aemeasurable, htr_law, variance_id_gaussianReal,
        Real.coe_toNNReal _ hnonneg]
    rw [hv, hvar_lhs, hvar_inn]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => by ring
  exact ⟨fun t ht => deriv_eq_of_mean_integral hA ha hm hmean_int ht,
    fun t ht => deriv_eq_of_var_integral hA hv (hσ.pow 2) hvar_int ht⟩


lemma complex_mild_re_im_eqs {A a m : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    {σ : ℝ → ℂ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℂ} (hC : IsComplexMildSolution A a σ P X)
    (hmean : ∀ t : ℝ, 0 ≤ t → (∫ ω, X t ω ∂P) = (m t : ℂ))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    m t = flow A s t * m s + ∫ r in s..t, flow A r t * a r ∧
    Var[fun ω => (X t ω).re; P] = (flow A s t) ^ 2 * Var[fun ω => (X s ω).re; P] +
      ∫ r in s..t, (flow A r t) ^ 2 * (σ r).re ^ 2 ∧
    Var[fun ω => (X t ω).im; P] = (flow A s t) ^ 2 * Var[fun ω => (X s ω).im; P] +
      ∫ r in s..t, (flow A r t) ^ 2 * (σ r).im ^ 2 := by
  obtain ⟨_, hmarg, htrans⟩ := hC
  have hs_m := hmarg s hs
  have ht_m := hmarg t (le_trans hs hst)
  have hms := complex_re_im_moments hs_m.2 (hmean s hs)
  have hmt := complex_re_im_moments ht_m.2 (hmean t (le_trans hs hst))
  obtain ⟨htr_law, htr_ind⟩ := htrans s t hs hst
  have hlaw_re : P.map (fun ω => (innovationC A a X s t ω).re) =
      gaussianReal 0 (∫ r in s..t, (flow A r t * (σ r).re) ^ 2).toNNReal := by
    simpa using htr_law 1 0
  have hlaw_im : P.map (fun ω => (innovationC A a X s t ω).im) =
      gaussianReal 0 (∫ r in s..t, (flow A r t * (σ r).im) ^ 2).toNNReal := by
    simpa using htr_law 0 1
  have hre_inn_eq : ∀ ω, (innovationC A a X s t ω).re =
      (X t ω).re - (flow A s t * (X s ω).re + ∫ r in s..t, flow A r t * a r) := by
    intro ω; simp [innovationC]
  have him_inn_eq : ∀ ω, (innovationC A a X s t ω).im =
      (X t ω).im - flow A s t * (X s ω).im := by
    intro ω; simp [innovationC]
  have hm_re_s : Measurable (fun ω => (X s ω).re) := Complex.continuous_re.measurable.comp hs_m.1
  have hm_re_t : Measurable (fun ω => (X t ω).re) := Complex.continuous_re.measurable.comp ht_m.1
  have hm_im_s : Measurable (fun ω => (X s ω).im) := Complex.continuous_im.measurable.comp hs_m.1
  have hm_im_t : Measurable (fun ω => (X t ω).im) := Complex.continuous_im.measurable.comp ht_m.1
  have hm_re_inn : Measurable (fun ω => (innovationC A a X s t ω).re) := by
    simp_rw [hre_inn_eq]; fun_prop
  have hm_im_inn : Measurable (fun ω => (innovationC A a X s t ω).im) := by
    simp_rw [him_inn_eq]; fun_prop
  have hmean_eq : m t = flow A s t * m s + ∫ r in s..t, flow A r t * a r := by
    have h0 : ∫ ω, (innovationC A a X s t ω).re ∂P = 0 := by
      have h1 := integral_map hm_re_inn.aemeasurable
        (aestronglyMeasurable_id (μ := P.map (fun ω => (innovationC A a X s t ω).re)))
      simp only [id_eq] at h1
      rw [hlaw_re, integral_id_gaussianReal] at h1
      exact h1.symm
    have hXre_s : Integrable (fun ω => (X s ω).re) P := hms.1.integrable one_le_two
    have hXre_t : Integrable (fun ω => (X t ω).re) P := hmt.1.integrable one_le_two
    have hcalc : ∫ ω, (innovationC A a X s t ω).re ∂P =
        (∫ ω, (X t ω).re ∂P) -
          (flow A s t * (∫ ω, (X s ω).re ∂P) + ∫ r in s..t, flow A r t * a r) := by
      simp_rw [hre_inn_eq]
      have h1 := integral_sub hXre_t ((hXre_s.const_mul (flow A s t)).add
        (integrable_const (∫ r in s..t, flow A r t * a r)))
      have h2 := integral_add (hXre_s.const_mul (flow A s t))
        (integrable_const (∫ r in s..t, flow A r t * a r))
      simp only [Pi.sub_apply, Pi.add_apply, integral_const_mul, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at h1 h2
      linarith
    rw [hcalc, hmt.2.2.1, hms.2.2.1] at h0
    linarith
  have hvar_re_eq : Var[fun ω => (X t ω).re; P] = (flow A s t) ^ 2 * Var[fun ω => (X s ω).re; P] +
      ∫ r in s..t, (flow A r t) ^ 2 * (σ r).re ^ 2 := by
    have hind : IndepFun (fun ω => (X s ω).re) (fun ω => (innovationC A a X s t ω).re) P :=
      htr_ind.comp (Complex.continuous_re.measurable.comp
        (measurable_pi_apply (⟨s, hs, le_rfl⟩ : Set.Icc (0 : ℝ) s)))
        Complex.continuous_re.measurable
    have hind2 : IndepFun (fun ω => flow A s t * (X s ω).re + ∫ r in s..t, flow A r t * a r)
        (fun ω => (innovationC A a X s t ω).re) P :=
      hind.comp (φ := fun x => flow A s t * x + ∫ r in s..t, flow A r t * a r)
        (by fun_prop) measurable_id
    have hmem_lhs : MemLp (fun ω => flow A s t * (X s ω).re + ∫ r in s..t, flow A r t * a r) 2 P :=
      (hms.1.const_mul _).add (memLp_const _)
    have hmem_inn : MemLp (fun ω => (innovationC A a X s t ω).re) 2 P := by
      have : (fun ω => (innovationC A a X s t ω).re) =
          (fun ω => (X t ω).re) - (fun ω => flow A s t * (X s ω).re + ∫ r in s..t, flow A r t * a r) :=
        funext hre_inn_eq
      rw [this]; exact hmt.1.sub hmem_lhs
    have hadd : (fun ω => flow A s t * (X s ω).re + ∫ r in s..t, flow A r t * a r) +
        (fun ω => (innovationC A a X s t ω).re) = (fun ω => (X t ω).re) := by
      funext ω; simp [hre_inn_eq]
    have hv := hind2.variance_add hmem_lhs hmem_inn
    rw [hadd] at hv
    have hvar_lhs : Var[fun ω => flow A s t * (X s ω).re + ∫ r in s..t, flow A r t * a r; P] =
        (flow A s t) ^ 2 * Var[fun ω => (X s ω).re; P] := by
      rw [variance_add_const (hms.1.const_mul (flow A s t)).aestronglyMeasurable,
        variance_const_mul]
    have hnn : 0 ≤ ∫ r in s..t, (flow A r t * (σ r).re) ^ 2 :=
      intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
    have hvar_inn : Var[fun ω => (innovationC A a X s t ω).re; P] =
        ∫ r in s..t, (flow A r t * (σ r).re) ^ 2 := by
      rw [← variance_id_map hm_re_inn.aemeasurable, hlaw_re, variance_id_gaussianReal,
        Real.coe_toNNReal _ hnn]
    rw [hv, hvar_lhs, hvar_inn]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => by ring
  have hvar_im_eq : Var[fun ω => (X t ω).im; P] = (flow A s t) ^ 2 * Var[fun ω => (X s ω).im; P] +
      ∫ r in s..t, (flow A r t) ^ 2 * (σ r).im ^ 2 := by
    have hind : IndepFun (fun ω => (X s ω).im) (fun ω => (innovationC A a X s t ω).im) P :=
      htr_ind.comp (Complex.continuous_im.measurable.comp
        (measurable_pi_apply (⟨s, hs, le_rfl⟩ : Set.Icc (0 : ℝ) s)))
        Complex.continuous_im.measurable
    have hind2 : IndepFun (fun ω => flow A s t * (X s ω).im)
        (fun ω => (innovationC A a X s t ω).im) P :=
      hind.comp (φ := fun x => flow A s t * x) (by fun_prop) measurable_id
    have hmem_lhs : MemLp (fun ω => flow A s t * (X s ω).im) 2 P := hms.2.1.const_mul _
    have hmem_inn : MemLp (fun ω => (innovationC A a X s t ω).im) 2 P := by
      have : (fun ω => (innovationC A a X s t ω).im) =
          (fun ω => (X t ω).im) - (fun ω => flow A s t * (X s ω).im) := funext him_inn_eq
      rw [this]; exact hmt.2.1.sub hmem_lhs
    have hadd : (fun ω => flow A s t * (X s ω).im) +
        (fun ω => (innovationC A a X s t ω).im) = (fun ω => (X t ω).im) := by
      funext ω; simp [him_inn_eq]
    have hv := hind2.variance_add hmem_lhs hmem_inn
    rw [hadd] at hv
    have hvar_lhs : Var[fun ω => flow A s t * (X s ω).im; P] =
        (flow A s t) ^ 2 * Var[fun ω => (X s ω).im; P] := variance_const_mul _ _ _
    have hnn : 0 ≤ ∫ r in s..t, (flow A r t * (σ r).im) ^ 2 :=
      intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
    have hvar_inn : Var[fun ω => (innovationC A a X s t ω).im; P] =
        ∫ r in s..t, (flow A r t * (σ r).im) ^ 2 := by
      rw [← variance_id_map hm_im_inn.aemeasurable, hlaw_im, variance_id_gaussianReal,
        Real.coe_toNNReal _ hnn]
    rw [hv, hvar_lhs, hvar_inn]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => by ring
  exact ⟨hmean_eq, hvar_re_eq, hvar_im_eq⟩

lemma necessity_complex_hermitian {A a m v : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m) (hv : ContDiff ℝ 1 v) {σ : ℝ → ℂ} (hσ : Continuous σ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℂ} (hC : IsComplexMildSolution A a σ P X)
    (hmean : ∀ t : ℝ, 0 ≤ t → (∫ ω, X t ω ∂P) = (m t : ℂ))
    (hherm : ∀ t : ℝ, 0 ≤ t → (∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P) = v t) :
    (∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ deriv v t - 2 * A t * v t) := by
  have hmean_int : ∀ t : ℝ, 0 ≤ t →
      m t = flow A 0 t * m 0 + ∫ r in (0 : ℝ)..t, flow A r t * a r :=
    fun t ht => (complex_mild_re_im_eqs hA ha hC hmean le_rfl ht).1
  have hvar_int : ∀ t : ℝ, 0 ≤ t →
      v t = (flow A 0 t) ^ 2 * v 0 +
        ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * ((σ r).re ^ 2 + (σ r).im ^ 2) := by
    intro t ht
    obtain ⟨_, hre, him⟩ := complex_mild_re_im_eqs hA ha hC hmean le_rfl ht
    have h0 := (complex_re_im_moments (hC.2.1 0 le_rfl).2 (hmean 0 le_rfl)).2.2.2.2.1
    have ht' := (complex_re_im_moments (hC.2.1 t ht).2 (hmean t ht)).2.2.2.2.1
    rw [← hherm t ht, ← hherm 0 le_rfl, h0, ht', hre, him]
    have hfl : Continuous (fun r => flow A r t) := by
      have heq : (fun r => flow A r t) = (fun r => flow A 0 t * (flow A 0 r)⁻¹) :=
        funext fun r => flow_inv_mul hA r t
      rw [heq]
      exact continuous_const.mul ((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r))
    have hcre : Continuous (fun r => (flow A r t) ^ 2 * (σ r).re ^ 2) :=
      (hfl.pow 2).mul ((Complex.continuous_re.comp hσ).pow 2)
    have hcim : Continuous (fun r => (flow A r t) ^ 2 * (σ r).im ^ 2) :=
      (hfl.pow 2).mul ((Complex.continuous_im.comp hσ).pow 2)
    have hadd_int : (∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * (σ r).re ^ 2) +
        (∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * (σ r).im ^ 2) =
        ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * ((σ r).re ^ 2 + (σ r).im ^ 2) := by
      rw [← intervalIntegral.integral_add (hcre.intervalIntegrable 0 t) (hcim.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun r _ => by ring
    linarith
  have hg_cont : Continuous (fun r => (σ r).re ^ 2 + (σ r).im ^ 2) :=
    ((Complex.continuous_re.comp hσ).pow 2).add ((Complex.continuous_im.comp hσ).pow 2)
  refine ⟨fun t ht => deriv_eq_of_mean_integral hA ha hm hmean_int ht, fun t ht => ?_⟩
  rw [deriv_eq_of_var_integral hA hv hg_cont hvar_int ht]
  positivity

lemma necessity_complex_pseudo_fails {A a m v : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    (hv : ContDiff ℝ 1 v) {σ : ℝ → ℂ} (hσ : Continuous σ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℂ} (hC : IsComplexMildSolution A a σ P X)
    (hmean : ∀ t : ℝ, 0 ≤ t → (∫ ω, X t ω ∂P) = (m t : ℂ))
    (hpseudo : ∀ t : ℝ, 0 ≤ t → (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) = (v t : ℂ))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hneg : deriv v t₀ - 2 * A t₀ * v t₀ < 0) :
    ∃ t : ℝ, t₀ < t ∧
      0 < Var[fun ω => (X t ω).im; P] ∧
      ¬ (∀ᵐ ω ∂P, (X t ω).im = 0) ∧
      v t < ∫ ω, ‖X t ω - (m t : ℂ)‖ ^ 2 ∂P := by
  have hvar_int : ∀ t : ℝ, 0 ≤ t →
      v t = (flow A 0 t) ^ 2 * v 0 +
        ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * ((σ r).re ^ 2 - (σ r).im ^ 2) := by
    intro t ht
    obtain ⟨_, hre, him⟩ := complex_mild_re_im_eqs hA ha hC hmean le_rfl ht
    have h0 := (complex_re_im_moments (hC.2.1 0 le_rfl).2 (hmean 0 le_rfl)).2.2.2.2.2
    have ht' := (complex_re_im_moments (hC.2.1 t ht).2 (hmean t ht)).2.2.2.2.2
    rw [hpseudo 0 le_rfl, Complex.ofReal_re] at h0
    rw [hpseudo t ht, Complex.ofReal_re] at ht'
    have hfl : Continuous (fun r => flow A r t) := by
      have heq : (fun r => flow A r t) = (fun r => flow A 0 t * (flow A 0 r)⁻¹) :=
        funext fun r => flow_inv_mul hA r t
      rw [heq]
      exact continuous_const.mul ((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r))
    have hcre : Continuous (fun r => (flow A r t) ^ 2 * (σ r).re ^ 2) :=
      (hfl.pow 2).mul ((Complex.continuous_re.comp hσ).pow 2)
    have hcim : Continuous (fun r => (flow A r t) ^ 2 * (σ r).im ^ 2) :=
      (hfl.pow 2).mul ((Complex.continuous_im.comp hσ).pow 2)
    have hsub_int : (∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * (σ r).re ^ 2) -
        (∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * (σ r).im ^ 2) =
        ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * ((σ r).re ^ 2 - (σ r).im ^ 2) := by
      rw [← intervalIntegral.integral_sub (hcre.intervalIntegrable 0 t) (hcim.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [ht', h0, hre, him]
    linarith
  have hg_cont : Continuous (fun r => (σ r).re ^ 2 - (σ r).im ^ 2) :=
    ((Complex.continuous_re.comp hσ).pow 2).sub ((Complex.continuous_im.comp hσ).pow 2)
  have hderiv_t0 := deriv_eq_of_var_integral hA hv hg_cont hvar_int ht₀
  have him_pos : 0 < (σ t₀).im ^ 2 := by nlinarith [sq_nonneg (σ t₀).re]
  refine ⟨t₀ + 1, by linarith, ?_⟩
  have hvar_im := (complex_mild_re_im_eqs hA ha hC hmean ht₀ (by linarith : t₀ ≤ t₀ + 1)).2.2
  have hcim : Continuous (fun r => (flow A r (t₀ + 1)) ^ 2 * (σ r).im ^ 2) := by
    have hfl : Continuous (fun r => flow A r (t₀ + 1)) := by
      have heq : (fun r => flow A r (t₀ + 1)) = (fun r => flow A 0 (t₀ + 1) * (flow A 0 r)⁻¹) :=
        funext fun r => flow_inv_mul hA r (t₀ + 1)
      rw [heq]
      exact continuous_const.mul ((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r))
    exact (hfl.pow 2).mul ((Complex.continuous_im.comp hσ).pow 2)
  have hint_pos : 0 < ∫ r in t₀..(t₀ + 1), (flow A r (t₀ + 1)) ^ 2 * (σ r).im ^ 2 :=
    intervalIntegral.integral_pos (by linarith) hcim.continuousOn
      (fun r _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨t₀, Set.left_mem_Icc.mpr (by linarith),
        mul_pos (sq_pos_of_pos (flow_pos A t₀ (t₀ + 1))) him_pos⟩
  have hvar_pos : 0 < Var[fun ω => (X (t₀ + 1) ω).im; P] := by
    have hnn : 0 ≤ (flow A t₀ (t₀ + 1)) ^ 2 * Var[fun ω => (X t₀ ω).im; P] :=
      mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
    linarith
  have hnot_real : ¬ (∀ᵐ ω ∂P, (X (t₀ + 1) ω).im = 0) := by
    intro hzero
    have hveq : Var[fun ω => (X (t₀ + 1) ω).im; P] = 0 := by
      rw [variance_congr hzero]
      simp [variance_eq_integral]
    linarith
  have hherm_gt : v (t₀ + 1) < ∫ ω, ‖X (t₀ + 1) ω - (m (t₀ + 1) : ℂ)‖ ^ 2 ∂P := by
    have hm1 := complex_re_im_moments (hC.2.1 (t₀ + 1) (by linarith)).2 (hmean (t₀ + 1) (by linarith))
    have hp := hm1.2.2.2.2.2
    rw [hpseudo (t₀ + 1) (by linarith), Complex.ofReal_re] at hp
    linarith [hm1.2.2.2.2.1]
  exact ⟨hvar_pos, hnot_real, hherm_gt⟩


lemma realizes_of_brownian {ΩBM : Type} [MeasurableSpace ΩBM] {PBM : Measure ΩBM}
    [IsProbabilityMeasure PBM] {B : ℝ≥0 → ΩBM → ℝ}
    (hB : IsBrownianReal B PBM) (hB_meas : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0)
    {A a m v σ : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m) (hv : ContDiff ℝ 1 v) (hσ : Continuous σ)
    (hm_ode : ∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t)
    (hv_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ v t)
    (hσ_sq : ∀ t : ℝ, 0 ≤ t → (σ t) ^ 2 = deriv v t - 2 * A t * v t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X := by
  set Ω := ℝ × ΩBM
  set P : Measure Ω := (gaussianReal 0 1).prod PBM
  set g : ℝ → ℝ := fun r => ((flow A 0 r)⁻¹ * σ r) ^ 2
  have hg_cont : Continuous g :=
    (((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r)).mul hσ).pow 2
  set τ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g r
  have hτ_cont : Continuous τ :=
    intervalIntegral.continuous_primitive (fun x y => hg_cont.intervalIntegrable x y) 0
  have hτ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ τ t := fun t ht =>
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  have hτ_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → τ s ≤ τ t := by
    intro s t hs hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 s) (hg_cont.intervalIntegrable (μ := volume) s t)
    have hnn : 0 ≤ ∫ r in s..t, g r := intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
    dsimp [τ]; linarith
  have hτ_sub : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      (flow A 0 t) ^ 2 * (τ t - τ s) = ∫ r in s..t, (flow A r t * σ r) ^ 2 := by
    intro s t hs hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 s) (hg_cont.intervalIntegrable (μ := volume) s t)
    have hsub : τ t - τ s = ∫ r in s..t, g r := by dsimp [τ]; linarith
    rw [hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [flow_inv_mul hA r t]; dsimp [g]; ring
  have hv_eq : ∀ t : ℝ, 0 ≤ t → (flow A 0 t) ^ 2 * (v 0 + τ t) = v t := by
    intro t ht
    have h1 := var_eq_of_deriv hA hv (hσ.pow 2)
      (fun r hr => by change deriv v r = 2 * A r * v r + (σ r) ^ 2; linarith [hσ_sq r hr]) le_rfl ht
    have h2 := hτ_sub le_rfl ht
    have hτ0 : τ 0 = 0 := by simp [τ]
    rw [hτ0, sub_zero] at h2
    have h3 : ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * (σ ^ 2) r =
        ∫ r in (0 : ℝ)..t, (flow A r t * σ r) ^ 2 :=
      intervalIntegral.integral_congr fun r _ => by change (flow A r t) ^ 2 * (σ r) ^ 2 = _; ring
    linarith
  set τNN : ℝ → ℝ≥0 := fun t => (τ t).toNNReal
  set X : ℝ → Ω → ℝ := fun t ω =>
    m t + flow A 0 t * (Real.sqrt (v 0) * ω.1 + B (τNN t) ω.2)
  refine ⟨Ω, inferInstance, P, inferInstance, X, ?_, ?_, ?_⟩
  · -- a.s. continuous paths
    have hae : ∀ᵐ ω : Ω ∂P, Continuous (fun u : ℝ≥0 => B u ω.2) := by
      have hm_snd : MeasurePreserving Prod.snd P PBM := measurePreserving_snd
      exact hm_snd.quasiMeasurePreserving.ae hB.cont
    filter_upwards [hae] with ω hω
    have hcont : Continuous (fun t : ℝ => X t ω) := by
      have hτNN_cont : Continuous τNN := continuous_real_toNNReal.comp hτ_cont
      exact hm.continuous.add
        ((flow_continuous hA 0).mul
          (continuous_const.add (hω.comp hτNN_cont)))
    exact hcont.continuousOn
  · -- marginals
    intro t ht
    have hmeas : Measurable (X t) :=
      measurable_const.add (measurable_const.mul
        ((measurable_const.mul measurable_fst).add ((hB_meas (τNN t)).comp measurable_snd)))
    have hlaw_X : P.map (X t) = gaussianReal (m t) (v t).toNNReal := by
      have hind : IndepFun (fun ω : Ω => flow A 0 t * Real.sqrt (v 0) * ω.1)
          (fun ω : Ω => flow A 0 t * B (τNN t) ω.2) P :=
        indepFun_prod (X := fun x => flow A 0 t * Real.sqrt (v 0) * x)
          (Y := fun ω₂ => flow A 0 t * B (τNN t) ω₂)
          (by fun_prop) (measurable_const.mul (hB_meas (τNN t)))
      have hmap1 : P.map (fun ω : Ω => flow A 0 t * Real.sqrt (v 0) * ω.1) =
          gaussianReal 0 ((flow A 0 t) ^ 2 * v 0).toNNReal := by
        have hcomp : (fun ω : Ω => flow A 0 t * Real.sqrt (v 0) * ω.1) =
            (fun x : ℝ => (flow A 0 t * Real.sqrt (v 0)) * x) ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul, gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext
          rw [mul_one, NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hv_nonneg 0 le_rfl)),
            mul_pow, Real.sq_sqrt (hv_nonneg 0 le_rfl)]
      have hmap2 : P.map (fun ω : Ω => flow A 0 t * B (τNN t) ω.2) =
          gaussianReal 0 ((flow A 0 t) ^ 2 * τ t).toNNReal := by
        have hcomp : (fun ω : Ω => flow A 0 t * B (τNN t) ω.2) =
            (fun x : ℝ => flow A 0 t * x) ∘ (B (τNN t) ∘ Prod.snd) := rfl
        have hBsnd : P.map (B (τNN t) ∘ Prod.snd) = gaussianReal 0 (τNN t) := by
          rw [← Measure.map_map (hB_meas _) measurable_snd, Measure.map_snd_prod,
            measure_univ, one_smul, (hB.hasLaw_eval (τNN t)).map_eq]
        rw [hcomp, ← Measure.map_map (by fun_prop) ((hB_meas _).comp measurable_snd),
          hBsnd, gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext
          rw [NNReal.coe_mul, NNReal.coe_mk,
            Real.coe_toNNReal _ (hτ_nonneg t ht),
            Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hτ_nonneg t ht))]
      have hsum_law := gaussianReal_add_gaussianReal_of_indepFun hind hmap1 hmap2
      have hX_eq : X t = (fun x : ℝ => x + m t) ∘
          ((fun ω : Ω => flow A 0 t * Real.sqrt (v 0) * ω.1) +
           (fun ω : Ω => flow A 0 t * B (τNN t) ω.2)) := by
        funext ω; simp [X]; ring
      have hmeas_sum : Measurable ((fun ω : Ω => flow A 0 t * Real.sqrt (v 0) * ω.1) +
          (fun ω : Ω => flow A 0 t * B (τNN t) ω.2)) :=
        (measurable_const.mul measurable_fst).add (measurable_const.mul ((hB_meas _).comp measurable_snd))
      rw [hX_eq, ← Measure.map_map (by fun_prop) hmeas_sum, hsum_law, gaussianReal_map_add_const]
      congr 1
      · ring
      · ext
        rw [NNReal.coe_add,
          Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hv_nonneg 0 le_rfl)),
          Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hτ_nonneg t ht)),
          Real.coe_toNNReal _ (hv_nonneg t ht)]
        linarith [hv_eq t ht]
    have hlaw : HasLaw (X t) (gaussianReal (m t) (v t).toNNReal) P := ⟨hmeas.aemeasurable, hlaw_X⟩
    have hmem : MemLp (X t) 2 P := hlaw.hasGaussianLaw.memLp_two
    have hmean_X : ∫ ω, X t ω ∂P = m t := by
      rw [hlaw.integral_eq, integral_id_gaussianReal]
    have hvar_X : Var[X t; P] = v t := by
      rw [hlaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (hv_nonneg t ht)]
    exact ⟨hmeas, hmem, hlaw_X, hmean_X, hvar_X⟩
  · -- transitions
    intro s t hs hst
    have hinn_eq : innovation A a X s t =
        fun ω : Ω => flow A 0 t * (B (τNN t) ω.2 - B (τNN s) ω.2) := by
      funext ω
      unfold innovation
      have hm_eq := mean_eq_of_deriv hA ha hm hm_ode hs hst
      have hfl := flow_mul hA 0 s t
      dsimp [X]
      have : flow A s t * (flow A 0 s * (Real.sqrt (v 0) * ω.1 + B (τNN s) ω.2)) =
          flow A 0 t * (Real.sqrt (v 0) * ω.1 + B (τNN s) ω.2) := by
        rw [← mul_assoc, mul_comm (flow A s t), hfl]
      linarith
    constructor
    · -- law of innovation
      rw [hinn_eq]
      have hτle : τNN s ≤ τNN t := Real.toNNReal_le_toNNReal (hτ_mono hs hst)
      have hcomp : (fun ω : Ω => flow A 0 t * (B (τNN t) ω.2 - B (τNN s) ω.2)) =
          (fun x : ℝ => flow A 0 t * x) ∘ ((B (τNN t) - B (τNN s)) ∘ Prod.snd) := rfl
      have hsub_law : P.map ((B (τNN t) - B (τNN s)) ∘ Prod.snd) =
          gaussianReal 0 (nndist (τNN t : ℝ) (τNN s : ℝ)) := by
        rw [← Measure.map_map ((hB_meas _).sub (hB_meas _)) measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul]
        exact (hB.hasLaw_sub (τNN t) (τNN s)).map_eq
      rw [hcomp, ← Measure.map_map (by fun_prop) (((hB_meas _).sub (hB_meas _)).comp measurable_snd),
        hsub_law, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        have hnn_int : 0 ≤ ∫ r in s..t, (flow A r t * σ r) ^ 2 :=
          intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
        have hdist : (nndist (τNN t : ℝ) (τNN s : ℝ) : ℝ) = τ t - τ s := by
          rw [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ (hτ_nonneg t (le_trans hs hst)),
            Real.coe_toNNReal _ (hτ_nonneg s hs), abs_of_nonneg (sub_nonneg.mpr (hτ_mono hs hst))]
        rw [NNReal.coe_mul, NNReal.coe_mk, hdist,
          Real.coe_toNNReal _ hnn_int]
        exact hτ_sub hs hst
    · -- independence from past
      rw [hinn_eq]
      have hτle : τNN s ≤ τNN t := Real.toNNReal_le_toNNReal (hτ_mono hs hst)
      have hshift : IndepFun (fun ω₂ (u : Set.Iic (τNN s)) => B u.val ω₂)
          (fun ω₂ => B (τNN t) ω₂ - B (τNN s) ω₂) PBM := by
        have hs1 := (hB.indepFun_shift (τNN s)).symm
        have heq_t : τNN s + (τNN t - τNN s) = τNN t := add_tsub_cancel_of_le hτle
        have h2 := hs1.comp measurable_id (measurable_pi_apply (τNN t - τNN s))
        have heq_fn : (fun ω₂ => B (τNN t) ω₂ - B (τNN s) ω₂) =
            (fun f : ℝ≥0 → ℝ => f (τNN t - τNN s)) ∘ (fun ω₂ u => B (τNN s + u) ω₂ - B (τNN s) ω₂) := by
          funext ω₂; simp [heq_t]
        rw [heq_fn]
        exact h2
      have hind_prod : IndepFun
          (fun ω : Ω => (ω.1, fun (u : Set.Iic (τNN s)) => B u.val ω.2))
          (fun ω : Ω => ((), B (τNN t) ω.2 - B (τNN s) ω.2)) P :=
        indepFun_prod_of_indepFun measurable_id measurable_const
          (measurable_pi_lambda _ fun (u : Set.Iic (τNN s)) => hB_meas u.val)
          ((hB_meas _).sub (hB_meas _))
          (indepFun_const_right id ()) hshift
      let Φpast : ℝ × (Set.Iic (τNN s) → ℝ) → (Set.Icc (0 : ℝ) s → ℝ) :=
        fun p r => m r.val + flow A 0 r.val *
          (Real.sqrt (v 0) * p.1 + p.2 ⟨τNN r.val, Real.toNNReal_le_toNNReal (hτ_mono r.2.1 r.2.2)⟩)
      have hΦ_meas : Measurable Φpast := by
        refine measurable_pi_lambda _ fun r => ?_
        exact measurable_const.add (measurable_const.mul
          ((measurable_const.mul measurable_fst).add
            ((measurable_pi_apply _).comp measurable_snd)))
      let Φfut : Unit × ℝ → ℝ := fun q => flow A 0 t * q.2
      have hfut_meas : Measurable Φfut := measurable_const.mul measurable_snd
      exact hind_prod.comp hΦ_meas hfut_meas

lemma realizes_free_drift {ΩBM : Type} [MeasurableSpace ΩBM] {PBM : Measure ΩBM}
    [IsProbabilityMeasure PBM] {B : ℝ≥0 → ΩBM → ℝ}
    (hB : IsBrownianReal B PBM) (hB_meas : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0)
    {m v : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hv : ContDiff ℝ 1 v)
    (hv_pos : ∀ t : ℝ, 0 ≤ t → 0 < v t) :
    ∃ A a σ : ℝ → ℝ, Continuous A ∧ Continuous a ∧ Continuous σ ∧
      (∀ t : ℝ, 0 < σ t) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℝ, Realizes A a m v σ P X := by
  let A : ℝ → ℝ := fun t => (deriv v (max t 0) - 1) / (2 * v (max t 0))
  let a : ℝ → ℝ := fun t => deriv m t - A t * m t
  let σ : ℝ → ℝ := fun _ => 1
  have hv_pos_max : ∀ t : ℝ, 0 < v (max t 0) := fun t => hv_pos (max t 0) (le_max_right t 0)
  have hA : Continuous A := by
    refine Continuous.div ?_ ?_ (fun t => by linarith [hv_pos_max t])
    · exact ((hv.continuous_deriv le_rfl).comp (continuous_id.max continuous_const)).sub continuous_const
    · exact continuous_const.mul (hv.continuous.comp (continuous_id.max continuous_const))
  have ha : Continuous a := (hm.continuous_deriv le_rfl).sub (hA.mul hm.continuous)
  have hσ : Continuous σ := continuous_const
  refine ⟨A, a, σ, hA, ha, hσ, fun _ => zero_lt_one, ?_⟩
  refine realizes_of_brownian hB hB_meas hB0 hA ha hm hv hσ
    (fun t _ => by dsimp [a]; ring)
    (fun t ht => le_of_lt (hv_pos t ht))
    (fun t ht => ?_)
  have hne : v t ≠ 0 := (hv_pos t ht).ne'
  dsimp [A, σ]
  rw [max_eq_left ht]
  field_simp [hne]
  ring

lemma measurable_complex_mk {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : α => (⟨f x, g x⟩ : ℂ)) := by
  have heq : (fun x : α => (⟨f x, g x⟩ : ℂ)) =
      fun x => ((f x : ℝ) : ℂ) + ((g x : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.measurable.comp hf).add
    ((Complex.continuous_ofReal.measurable.comp hg).mul measurable_const)

lemma realizes_complex_of_brownian {ΩBM : Type} [MeasurableSpace ΩBM] {PBM : Measure ΩBM}
    [IsProbabilityMeasure PBM] {B : ℝ≥0 → ΩBM → ℝ}
    (hB : IsBrownianReal B PBM) (hB_meas : ∀ t, Measurable (B t)) (hB0 : ∀ ω, B 0 ω = 0)
    {A a m v : ℝ → ℝ} (hA : Continuous A) (ha : Continuous a)
    (hm : ContDiff ℝ 1 m) (hv : ContDiff ℝ 1 v)
    (hm_ode : ∀ t : ℝ, 0 ≤ t → deriv m t = A t * m t + a t)
    (hv_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ v t) :
    ∃ σ : ℝ → ℂ, Continuous σ ∧
      (∀ t : ℝ, 0 ≤ t → σ t ^ 2 = ((deriv v t - 2 * A t * v t : ℝ) : ℂ)) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X : ℝ → Ω → ℂ,
          IsComplexMildSolution A a σ P X ∧
          P.map (fun ω => (X 0 ω).re) = gaussianReal (m 0) (v 0).toNNReal ∧
          (∀ᵐ ω ∂P, (X 0 ω).im = 0) ∧
          (∀ t : ℝ, 0 ≤ t →
            HasGaussianLaw (X t) P ∧
            (∫ ω, X t ω ∂P) = (m t : ℂ) ∧
            (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) = (v t : ℂ)) := by
  set d : ℝ → ℝ := fun t => deriv v t - 2 * A t * v t
  have hd_cont : Continuous d :=
    (hv.continuous_deriv le_rfl).sub ((continuous_const.mul hA).mul hv.continuous)
  let σ : ℝ → ℂ := fun t => ⟨Real.sqrt (d t), Real.sqrt (- d t)⟩
  have hσ_cont : Continuous σ := by
    have heq : σ = fun t => ((Real.sqrt (d t) : ℝ) : ℂ) + ((Real.sqrt (- d t) : ℝ) : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp [σ]
    rw [heq]
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hd_cont)).add
      ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hd_cont.neg)).mul continuous_const)
  have hσ_mul : ∀ r : ℝ, (σ r).re * (σ r).im = 0 := by
    intro r
    rcases le_total 0 (d r) with h | h
    · simp [σ, Real.sqrt_eq_zero_of_nonpos (by linarith : - d r ≤ 0)]
    · simp [σ, Real.sqrt_eq_zero_of_nonpos h]
  have hσ_sub : ∀ r : ℝ, (σ r).re ^ 2 - (σ r).im ^ 2 = d r := by
    intro r
    rcases le_total 0 (d r) with h | h
    · simp [σ, Real.sq_sqrt h, Real.sqrt_eq_zero_of_nonpos (by linarith : - d r ≤ 0)]
    · simp [σ, Real.sqrt_eq_zero_of_nonpos h, Real.sq_sqrt (by linarith : 0 ≤ - d r)]
  have hσ_sq : ∀ r : ℝ, σ r ^ 2 = (d r : ℂ) := by
    intro r
    apply Complex.ext
    · have := hσ_sub r
      simp [sq] at this ⊢
      exact this
    · have := hσ_mul r
      simp [sq]
      linarith
  set Ω := ℝ × (ΩBM × ΩBM)
  set P : Measure Ω := (gaussianReal 0 1).prod (PBM.prod PBM)
  set g₁ : ℝ → ℝ := fun r => ((flow A 0 r)⁻¹ * (σ r).re) ^ 2
  set g₂ : ℝ → ℝ := fun r => ((flow A 0 r)⁻¹ * (σ r).im) ^ 2
  have hg₁_cont : Continuous g₁ :=
    (((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r)).mul (Complex.continuous_re.comp hσ_cont)).pow 2
  have hg₂_cont : Continuous g₂ :=
    (((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r)).mul (Complex.continuous_im.comp hσ_cont)).pow 2
  set τ₁ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g₁ r
  set τ₂ : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g₂ r
  have hτ₁_cont : Continuous τ₁ :=
    intervalIntegral.continuous_primitive (fun x y => hg₁_cont.intervalIntegrable x y) 0
  have hτ₂_cont : Continuous τ₂ :=
    intervalIntegral.continuous_primitive (fun x y => hg₂_cont.intervalIntegrable x y) 0
  have hτ₁_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ τ₁ t := fun t ht =>
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  have hτ₂_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ τ₂ t := fun t ht =>
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  have hτ₁_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → τ₁ s ≤ τ₁ t := by
    intro s t hs hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg₁_cont.intervalIntegrable (μ := volume) 0 s) (hg₁_cont.intervalIntegrable (μ := volume) s t)
    have hnn : 0 ≤ ∫ r in s..t, g₁ r := intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
    dsimp [τ₁]; linarith
  have hτ₂_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → τ₂ s ≤ τ₂ t := by
    intro s t hs hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg₂_cont.intervalIntegrable (μ := volume) 0 s) (hg₂_cont.intervalIntegrable (μ := volume) s t)
    have hnn : 0 ≤ ∫ r in s..t, g₂ r := intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
    dsimp [τ₂]; linarith
  have hτ₁_sub : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      (flow A 0 t) ^ 2 * (τ₁ t - τ₁ s) = ∫ r in s..t, (flow A r t * (σ r).re) ^ 2 := by
    intro s t hs hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg₁_cont.intervalIntegrable (μ := volume) 0 s) (hg₁_cont.intervalIntegrable (μ := volume) s t)
    have hsub : τ₁ t - τ₁ s = ∫ r in s..t, g₁ r := by dsimp [τ₁]; linarith
    rw [hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [flow_inv_mul hA r t]; dsimp [g₁]; ring
  have hτ₂_sub : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      (flow A 0 t) ^ 2 * (τ₂ t - τ₂ s) = ∫ r in s..t, (flow A r t * (σ r).im) ^ 2 := by
    intro s t hs hst
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg₂_cont.intervalIntegrable (μ := volume) 0 s) (hg₂_cont.intervalIntegrable (μ := volume) s t)
    have hsub : τ₂ t - τ₂ s = ∫ r in s..t, g₂ r := by dsimp [τ₂]; linarith
    rw [hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [flow_inv_mul hA r t]; dsimp [g₂]; ring
  have hv_diff : ∀ t : ℝ, 0 ≤ t → (flow A 0 t) ^ 2 * (v 0 + τ₁ t) - (flow A 0 t) ^ 2 * τ₂ t = v t := by
    intro t ht
    have h1 := var_eq_of_deriv hA hv hd_cont
      (fun r _ => by dsimp [d]; ring) le_rfl ht
    have h2 := hτ₁_sub le_rfl ht
    have h3 := hτ₂_sub le_rfl ht
    have hτ10 : τ₁ 0 = 0 := by simp [τ₁]
    have hτ20 : τ₂ 0 = 0 := by simp [τ₂]
    rw [hτ10, sub_zero] at h2
    rw [hτ20, sub_zero] at h3
    have hfl : Continuous (fun r => flow A r t) := by
      have heq : (fun r => flow A r t) = (fun r => flow A 0 t * (flow A 0 r)⁻¹) :=
        funext fun r => flow_inv_mul hA r t
      rw [heq]
      exact continuous_const.mul ((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r))
    have hcre : Continuous (fun r => (flow A r t * (σ r).re) ^ 2) :=
      (hfl.mul (Complex.continuous_re.comp hσ_cont)).pow 2
    have hcim : Continuous (fun r => (flow A r t * (σ r).im) ^ 2) :=
      (hfl.mul (Complex.continuous_im.comp hσ_cont)).pow 2
    have hsub_int : (∫ r in (0 : ℝ)..t, (flow A r t * (σ r).re) ^ 2) -
        (∫ r in (0 : ℝ)..t, (flow A r t * (σ r).im) ^ 2) =
        ∫ r in (0 : ℝ)..t, (flow A r t) ^ 2 * d r := by
      rw [← intervalIntegral.integral_sub (hcre.intervalIntegrable 0 t) (hcim.intervalIntegrable 0 t)]
      refine intervalIntegral.integral_congr fun r _ => ?_
      rw [← hσ_sub r]
      ring
    linarith
  set τ₁NN : ℝ → ℝ≥0 := fun t => (τ₁ t).toNNReal
  set τ₂NN : ℝ → ℝ≥0 := fun t => (τ₂ t).toNNReal
  set X : ℝ → Ω → ℂ := fun t ω =>
    ⟨m t + flow A 0 t * (Real.sqrt (v 0) * ω.1 + B (τ₁NN t) ω.2.1),
      flow A 0 t * B (τ₂NN t) ω.2.2⟩
  have hX_meas : ∀ t : ℝ, Measurable (X t) := by
    intro t
    have hre : Measurable (fun ω : Ω => (X t ω).re) :=
      measurable_const.add (measurable_const.mul
        ((measurable_const.mul measurable_fst).add
          ((hB_meas (τ₁NN t)).comp (measurable_fst.comp measurable_snd))))
    have him : Measurable (fun ω : Ω => (X t ω).im) :=
      measurable_const.mul ((hB_meas (τ₂NN t)).comp (measurable_snd.comp measurable_snd))
    exact measurable_complex_mk hre him
  have hX_lincomb : ∀ (t : ℝ), 0 ≤ t → ∀ c₁ c₂ : ℝ,
      P.map (fun ω => c₁ * (X t ω).re + c₂ * (X t ω).im) =
        gaussianReal (c₁ * m t)
          (c₁ ^ 2 * ((flow A 0 t) ^ 2 * (v 0 + τ₁ t)) + c₂ ^ 2 * ((flow A 0 t) ^ 2 * τ₂ t)).toNNReal := by
    intro t ht c₁ c₂
    set U₁ : Ω → ℝ := fun ω => (c₁ * flow A 0 t * Real.sqrt (v 0)) * ω.1
    set U₂ : Ω → ℝ := fun ω => (c₁ * flow A 0 t) * B (τ₁NN t) ω.2.1
    set U₃ : Ω → ℝ := fun ω => (c₂ * flow A 0 t) * B (τ₂NN t) ω.2.2
    have hmap1 : P.map U₁ = gaussianReal 0 (c₁ ^ 2 * (flow A 0 t) ^ 2 * v 0).toNNReal := by
      have hcomp : U₁ = (fun x : ℝ => (c₁ * flow A 0 t * Real.sqrt (v 0)) * x) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        rw [mul_one, NNReal.coe_mk,
          Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hv_nonneg 0 le_rfl)),
          mul_pow, mul_pow, Real.sq_sqrt (hv_nonneg 0 le_rfl)]
    have hmp21 : MeasurePreserving (Prod.fst ∘ Prod.snd : Ω → ΩBM) P PBM :=
      measurePreserving_fst.comp measurePreserving_snd
    have hmp22 : MeasurePreserving (Prod.snd ∘ Prod.snd : Ω → ΩBM) P PBM :=
      measurePreserving_snd.comp measurePreserving_snd
    have hmap2 : P.map U₂ = gaussianReal 0 (c₁ ^ 2 * (flow A 0 t) ^ 2 * τ₁ t).toNNReal := by
      have hcomp : U₂ = (fun x : ℝ => (c₁ * flow A 0 t) * x) ∘ (B (τ₁NN t) ∘ (Prod.fst ∘ Prod.snd)) := rfl
      have hB1 : P.map (B (τ₁NN t) ∘ (Prod.fst ∘ Prod.snd)) = gaussianReal 0 (τ₁NN t) := by
        rw [← Measure.map_map (hB_meas _) hmp21.measurable, hmp21.map_eq,
          (hB.hasLaw_eval (τ₁NN t)).map_eq]
      rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => (c₁ * flow A 0 t) * x)
            ((hB_meas _).comp hmp21.measurable),
        hB1, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (hτ₁_nn t ht),
          Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hτ₁_nn t ht))]
        ring
    have hmap3 : P.map U₃ = gaussianReal 0 (c₂ ^ 2 * (flow A 0 t) ^ 2 * τ₂ t).toNNReal := by
      have hcomp : U₃ = (fun x : ℝ => (c₂ * flow A 0 t) * x) ∘ (B (τ₂NN t) ∘ (Prod.snd ∘ Prod.snd)) := rfl
      have hB2 : P.map (B (τ₂NN t) ∘ (Prod.snd ∘ Prod.snd)) = gaussianReal 0 (τ₂NN t) := by
        rw [← Measure.map_map (hB_meas _) hmp22.measurable, hmp22.map_eq,
          (hB.hasLaw_eval (τ₂NN t)).map_eq]
      rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => (c₂ * flow A 0 t) * x)
            ((hB_meas _).comp hmp22.measurable),
        hB2, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (hτ₂_nn t ht),
          Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hτ₂_nn t ht))]
        ring
    have hind23 : IndepFun U₂ U₃ P := by
      have hbase : IndepFun (fun q : ΩBM × ΩBM => (c₁ * flow A 0 t) * B (τ₁NN t) q.1)
          (fun q : ΩBM × ΩBM => (c₂ * flow A 0 t) * B (τ₂NN t) q.2) (PBM.prod PBM) :=
        indepFun_prod (measurable_const.mul (hB_meas _)) (measurable_const.mul (hB_meas _))
      have hlifted := indepFun_prod_of_indepFun
        (μ₁ := gaussianReal 0 1) (μ₂ := PBM.prod PBM)
        measurable_const measurable_const
        (measurable_const.mul ((hB_meas _).comp measurable_fst))
        (measurable_const.mul ((hB_meas _).comp measurable_snd))
        (indepFun_const_left () (fun _ : ℝ => ())) hbase
      exact hlifted.comp measurable_snd measurable_snd
    have hmap23 := gaussianReal_add_gaussianReal_of_indepFun hind23 hmap2 hmap3
    have hind1_23 : IndepFun U₁ (U₂ + U₃) P :=
      indepFun_prod (X := fun x : ℝ => (c₁ * flow A 0 t * Real.sqrt (v 0)) * x)
        (Y := fun q : ΩBM × ΩBM => (c₁ * flow A 0 t) * B (τ₁NN t) q.1 + (c₂ * flow A 0 t) * B (τ₂NN t) q.2)
        (by fun_prop)
        ((measurable_const.mul ((hB_meas _).comp measurable_fst)).add
          (measurable_const.mul ((hB_meas _).comp measurable_snd)))
    have hmap123 := gaussianReal_add_gaussianReal_of_indepFun hind1_23 hmap1 hmap23
    have heq_fn : (fun ω : Ω => c₁ * (X t ω).re + c₂ * (X t ω).im) =
        (fun x : ℝ => x + c₁ * m t) ∘ (U₁ + (U₂ + U₃)) := by
      funext ω; simp [X, U₁, U₂, U₃]; ring
    have hm123 : Measurable (U₁ + (U₂ + U₃)) :=
      (measurable_const.mul measurable_fst).add
        ((measurable_const.mul ((hB_meas _).comp (measurable_fst.comp measurable_snd))).add
          (measurable_const.mul ((hB_meas _).comp (measurable_snd.comp measurable_snd))))
    rw [heq_fn, ← Measure.map_map (by fun_prop) hm123, hmap123, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext
      have hnn1 : 0 ≤ c₁ ^ 2 * (flow A 0 t) ^ 2 * v 0 :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hv_nonneg 0 le_rfl)
      have hnn2 : 0 ≤ c₁ ^ 2 * (flow A 0 t) ^ 2 * τ₁ t :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hτ₁_nn t ht)
      have hnn3 : 0 ≤ c₂ ^ 2 * (flow A 0 t) ^ 2 * τ₂ t :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hτ₂_nn t ht)
      have hnn_tot : 0 ≤ c₁ ^ 2 * ((flow A 0 t) ^ 2 * (v 0 + τ₁ t)) + c₂ ^ 2 * ((flow A 0 t) ^ 2 * τ₂ t) :=
        add_nonneg
          (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (add_nonneg (hv_nonneg 0 le_rfl) (hτ₁_nn t ht))))
          (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hτ₂_nn t ht)))
      rw [NNReal.coe_add, NNReal.coe_add,
        Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2, Real.coe_toNNReal _ hnn3,
        Real.coe_toNNReal _ hnn_tot]
      ring
  have hX_gauss : ∀ t : ℝ, 0 ≤ t → HasGaussianLaw (X t) P := by
    intro t ht
    have : IsGaussian (P.map (X t)) := by
      refine isGaussian_of_map_eq_gaussianReal fun L => ?_
      have hL : ∀ z : ℂ, L z = L 1 * z.re + L Complex.I * z.im := by
        intro z
        have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
          apply Complex.ext <;> simp
        conv_lhs => rw [hz]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (z.re), mul_comm (z.im)]
      rw [Measure.map_map L.continuous.measurable (hX_meas t)]
      have hfn : (L ∘ X t) = fun ω => L 1 * (X t ω).re + L Complex.I * (X t ω).im :=
        funext fun ω => hL (X t ω)
      rw [hfn]
      exact ⟨_, _, hX_lincomb t ht (L 1) (L Complex.I)⟩
    exact ⟨this⟩
  refine ⟨σ, hσ_cont, fun t _ => hσ_sq t, Ω, inferInstance, P, inferInstance, X, ?_, ?_, ?_, ?_⟩
  · -- IsComplexMildSolution
    refine ⟨?_, fun t ht => ⟨hX_meas t, (hX_gauss t ht).memLp_two⟩, ?_⟩
    · -- a.s. continuous paths
      have hmp21 : MeasurePreserving (fun ω : Ω => ω.2.1) P PBM :=
        measurePreserving_fst.comp measurePreserving_snd
      have hmp22 : MeasurePreserving (fun ω : Ω => ω.2.2) P PBM :=
        measurePreserving_snd.comp measurePreserving_snd
      have hae1 : ∀ᵐ ω : Ω ∂P, Continuous (fun u : ℝ≥0 => B u ω.2.1) :=
        hmp21.quasiMeasurePreserving.ae hB.cont
      have hae2 : ∀ᵐ ω : Ω ∂P, Continuous (fun u : ℝ≥0 => B u ω.2.2) :=
        hmp22.quasiMeasurePreserving.ae hB.cont
      filter_upwards [hae1, hae2] with ω hω1 hω2
      have hre_c : Continuous (fun t : ℝ => (X t ω).re) :=
        hm.continuous.add ((flow_continuous hA 0).mul
          (continuous_const.add (hω1.comp (continuous_real_toNNReal.comp hτ₁_cont))))
      have him_c : Continuous (fun t : ℝ => (X t ω).im) :=
        (flow_continuous hA 0).mul (hω2.comp (continuous_real_toNNReal.comp hτ₂_cont))
      have hcont : Continuous (fun t : ℝ => X t ω) := by
        have h1 : Continuous (fun t : ℝ => (((X t ω).re : ℝ) : ℂ) + (((X t ω).im : ℝ) : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp hre_c).add
            ((Complex.continuous_ofReal.comp him_c).mul continuous_const)
        exact h1.congr fun t => by apply Complex.ext <;> simp
      exact hcont.continuousOn
    · -- transitions
      intro s t hs hst
      have hinn_eq : innovationC A a X s t = fun ω : Ω =>
          ⟨flow A 0 t * (B (τ₁NN t) ω.2.1 - B (τ₁NN s) ω.2.1),
           flow A 0 t * (B (τ₂NN t) ω.2.2 - B (τ₂NN s) ω.2.2)⟩ := by
        funext ω
        have hm_eq := mean_eq_of_deriv hA ha hm hm_ode hs hst
        have hfl := flow_mul hA 0 s t
        apply Complex.ext
        · simp only [innovationC, Complex.sub_re, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, X]
          have : flow A s t * (flow A 0 s * (Real.sqrt (v 0) * ω.1 + B (τ₁NN s) ω.2.1)) =
              flow A 0 t * (Real.sqrt (v 0) * ω.1 + B (τ₁NN s) ω.2.1) := by
            rw [← mul_assoc, mul_comm (flow A s t), hfl]
          linarith
        · simp only [innovationC, Complex.sub_im, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, X]
          have : flow A s t * (flow A 0 s * B (τ₂NN s) ω.2.2) =
              flow A 0 t * B (τ₂NN s) ω.2.2 := by
            rw [← mul_assoc, mul_comm (flow A s t), hfl]
          linarith
      constructor
      · -- linear functional law of innovationC
        intro c₁ c₂
        rw [hinn_eq]
        set V₁ : Ω → ℝ := fun ω => (c₁ * flow A 0 t) * (B (τ₁NN t) ω.2.1 - B (τ₁NN s) ω.2.1)
        set V₂ : Ω → ℝ := fun ω => (c₂ * flow A 0 t) * (B (τ₂NN t) ω.2.2 - B (τ₂NN s) ω.2.2)
        have hmp21 : MeasurePreserving (Prod.fst ∘ Prod.snd : Ω → ΩBM) P PBM :=
          measurePreserving_fst.comp measurePreserving_snd
        have hmp22 : MeasurePreserving (Prod.snd ∘ Prod.snd : Ω → ΩBM) P PBM :=
          measurePreserving_snd.comp measurePreserving_snd
        have hmap1 : P.map V₁ = gaussianReal 0 (c₁ ^ 2 * ∫ r in s..t, (flow A r t * (σ r).re) ^ 2).toNNReal := by
          have hcomp : V₁ = (fun x : ℝ => (c₁ * flow A 0 t) * x) ∘
              ((B (τ₁NN t) - B (τ₁NN s)) ∘ (Prod.fst ∘ Prod.snd)) := rfl
          have hsub : P.map ((B (τ₁NN t) - B (τ₁NN s)) ∘ (Prod.fst ∘ Prod.snd)) =
              gaussianReal 0 (nndist (τ₁NN t : ℝ) (τ₁NN s : ℝ)) := by
            rw [← Measure.map_map ((hB_meas _).sub (hB_meas _)) hmp21.measurable, hmp21.map_eq]
            exact (hB.hasLaw_sub (τ₁NN t) (τ₁NN s)).map_eq
          rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => (c₁ * flow A 0 t) * x)
                (((hB_meas _).sub (hB_meas _)).comp hmp21.measurable),
            hsub, gaussianReal_map_const_mul]
          congr 1
          · ring
          · ext
            have hnn_int : 0 ≤ ∫ r in s..t, (flow A r t * (σ r).re) ^ 2 :=
              intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
            have hdist : (nndist (τ₁NN t : ℝ) (τ₁NN s : ℝ) : ℝ) = τ₁ t - τ₁ s := by
              rw [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ (hτ₁_nn t (le_trans hs hst)),
                Real.coe_toNNReal _ (hτ₁_nn s hs), abs_of_nonneg (sub_nonneg.mpr (hτ₁_mono hs hst))]
            rw [NNReal.coe_mul, NNReal.coe_mk, hdist, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hnn_int),
              mul_pow, mul_assoc, hτ₁_sub hs hst]
        have hmap2 : P.map V₂ = gaussianReal 0 (c₂ ^ 2 * ∫ r in s..t, (flow A r t * (σ r).im) ^ 2).toNNReal := by
          have hcomp : V₂ = (fun x : ℝ => (c₂ * flow A 0 t) * x) ∘
              ((B (τ₂NN t) - B (τ₂NN s)) ∘ (Prod.snd ∘ Prod.snd)) := rfl
          have hsub : P.map ((B (τ₂NN t) - B (τ₂NN s)) ∘ (Prod.snd ∘ Prod.snd)) =
              gaussianReal 0 (nndist (τ₂NN t : ℝ) (τ₂NN s : ℝ)) := by
            rw [← Measure.map_map ((hB_meas _).sub (hB_meas _)) hmp22.measurable, hmp22.map_eq]
            exact (hB.hasLaw_sub (τ₂NN t) (τ₂NN s)).map_eq
          rw [hcomp, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => (c₂ * flow A 0 t) * x)
                (((hB_meas _).sub (hB_meas _)).comp hmp22.measurable),
            hsub, gaussianReal_map_const_mul]
          congr 1
          · ring
          · ext
            have hnn_int : 0 ≤ ∫ r in s..t, (flow A r t * (σ r).im) ^ 2 :=
              intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
            have hdist : (nndist (τ₂NN t : ℝ) (τ₂NN s : ℝ) : ℝ) = τ₂ t - τ₂ s := by
              rw [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ (hτ₂_nn t (le_trans hs hst)),
                Real.coe_toNNReal _ (hτ₂_nn s hs), abs_of_nonneg (sub_nonneg.mpr (hτ₂_mono hs hst))]
            rw [NNReal.coe_mul, NNReal.coe_mk, hdist, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hnn_int),
              mul_pow, mul_assoc, hτ₂_sub hs hst]
        have hind12 : IndepFun V₁ V₂ P := by
          have hbase : IndepFun
              (fun q : ΩBM × ΩBM => (c₁ * flow A 0 t) * (B (τ₁NN t) q.1 - B (τ₁NN s) q.1))
              (fun q : ΩBM × ΩBM => (c₂ * flow A 0 t) * (B (τ₂NN t) q.2 - B (τ₂NN s) q.2))
              (PBM.prod PBM) :=
            indepFun_prod (measurable_const.mul ((hB_meas _).sub (hB_meas _)))
              (measurable_const.mul ((hB_meas _).sub (hB_meas _)))
          have hlifted := indepFun_prod_of_indepFun
            (μ₁ := gaussianReal 0 1) (μ₂ := PBM.prod PBM)
            measurable_const measurable_const
            (measurable_const.mul (((hB_meas _).sub (hB_meas _)).comp measurable_fst))
            (measurable_const.mul (((hB_meas _).sub (hB_meas _)).comp measurable_snd))
            (indepFun_const_left () (fun _ : ℝ => ())) hbase
          exact hlifted.comp measurable_snd measurable_snd
        have hsum_fn : (fun ω : Ω => c₁ * (flow A 0 t * (B (τ₁NN t) ω.2.1 - B (τ₁NN s) ω.2.1)) +
            c₂ * (flow A 0 t * (B (τ₂NN t) ω.2.2 - B (τ₂NN s) ω.2.2))) = V₁ + V₂ := by
          funext ω; simp [V₁, V₂]; ring
        rw [hsum_fn, gaussianReal_add_gaussianReal_of_indepFun hind12 hmap1 hmap2]
        congr 1
        · ring
        · ext
          have hnn1 : 0 ≤ ∫ r in s..t, (flow A r t * (σ r).re) ^ 2 :=
            intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
          have hnn2 : 0 ≤ ∫ r in s..t, (flow A r t * (σ r).im) ^ 2 :=
            intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
          have hnn_tot : 0 ≤ ∫ r in s..t, (flow A r t * (c₁ * (σ r).re + c₂ * (σ r).im)) ^ 2 :=
            intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
          rw [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hnn1),
            Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hnn2), Real.coe_toNNReal _ hnn_tot]
          have hfl : Continuous (fun r => flow A r t) := by
            have heq : (fun r => flow A r t) = (fun r => flow A 0 t * (flow A 0 r)⁻¹) :=
              funext fun r => flow_inv_mul hA r t
            rw [heq]
            exact continuous_const.mul ((flow_continuous hA 0).inv₀ (fun r => flow_ne_zero A 0 r))
          have hcre : Continuous (fun r => c₁ ^ 2 * (flow A r t * (σ r).re) ^ 2) :=
            continuous_const.mul ((hfl.mul (Complex.continuous_re.comp hσ_cont)).pow 2)
          have hcim : Continuous (fun r => c₂ ^ 2 * (flow A r t * (σ r).im) ^ 2) :=
            continuous_const.mul ((hfl.mul (Complex.continuous_im.comp hσ_cont)).pow 2)
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hcre.intervalIntegrable s t) (hcim.intervalIntegrable s t)]
          refine intervalIntegral.integral_congr fun r _ => ?_
          have h0 := hσ_mul r
          have hcross : (flow A r t * (c₁ * (σ r).re + c₂ * (σ r).im)) ^ 2 =
              c₁ ^ 2 * (flow A r t * (σ r).re) ^ 2 + c₂ ^ 2 * (flow A r t * (σ r).im) ^ 2 +
              2 * c₁ * c₂ * (flow A r t) ^ 2 * ((σ r).re * (σ r).im) := by ring
          rw [hcross, h0]
          ring
      · -- independence of innovationC from past
        rw [hinn_eq]
        have hτ₁le : τ₁NN s ≤ τ₁NN t := Real.toNNReal_le_toNNReal (hτ₁_mono hs hst)
        have hτ₂le : τ₂NN s ≤ τ₂NN t := Real.toNNReal_le_toNNReal (hτ₂_mono hs hst)
        have hshift1 : IndepFun (fun ω₂ (u : Set.Iic (τ₁NN s)) => B u.val ω₂)
            (fun ω₂ => B (τ₁NN t) ω₂ - B (τ₁NN s) ω₂) PBM := by
          have hs1 := (hB.indepFun_shift (τ₁NN s)).symm
          have heq_t : τ₁NN s + (τ₁NN t - τ₁NN s) = τ₁NN t := add_tsub_cancel_of_le hτ₁le
          have h2 := hs1.comp measurable_id (measurable_pi_apply (τ₁NN t - τ₁NN s))
          have heq_fn : (fun ω₂ => B (τ₁NN t) ω₂ - B (τ₁NN s) ω₂) =
              (fun f : ℝ≥0 → ℝ => f (τ₁NN t - τ₁NN s)) ∘ (fun ω₂ u => B (τ₁NN s + u) ω₂ - B (τ₁NN s) ω₂) := by
            funext ω₂; simp [heq_t]
          rw [heq_fn]; exact h2
        have hshift2 : IndepFun (fun ω₂ (u : Set.Iic (τ₂NN s)) => B u.val ω₂)
            (fun ω₂ => B (τ₂NN t) ω₂ - B (τ₂NN s) ω₂) PBM := by
          have hs1 := (hB.indepFun_shift (τ₂NN s)).symm
          have heq_t : τ₂NN s + (τ₂NN t - τ₂NN s) = τ₂NN t := add_tsub_cancel_of_le hτ₂le
          have h2 := hs1.comp measurable_id (measurable_pi_apply (τ₂NN t - τ₂NN s))
          have heq_fn : (fun ω₂ => B (τ₂NN t) ω₂ - B (τ₂NN s) ω₂) =
              (fun f : ℝ≥0 → ℝ => f (τ₂NN t - τ₂NN s)) ∘ (fun ω₂ u => B (τ₂NN s + u) ω₂ - B (τ₂NN s) ω₂) := by
            funext ω₂; simp [heq_t]
          rw [heq_fn]; exact h2
        have hind_bm2 := indepFun_prod_of_indepFun
          (measurable_pi_lambda _ fun (u : Set.Iic (τ₁NN s)) => hB_meas u.val)
          ((hB_meas _).sub (hB_meas _))
          (measurable_pi_lambda _ fun (u : Set.Iic (τ₂NN s)) => hB_meas u.val)
          ((hB_meas _).sub (hB_meas _))
          hshift1 hshift2
        have hind_all := indepFun_prod_of_indepFun
          (μ₁ := gaussianReal 0 1) (μ₂ := PBM.prod PBM)
          measurable_id measurable_const
          ((measurable_pi_lambda _ fun (u : Set.Iic (τ₁NN s)) => (hB_meas u.val).comp measurable_fst).prodMk
            (measurable_pi_lambda _ fun (u : Set.Iic (τ₂NN s)) => (hB_meas u.val).comp measurable_snd))
          ((((hB_meas _).sub (hB_meas _)).comp measurable_fst).prodMk
            (((hB_meas _).sub (hB_meas _)).comp measurable_snd))
          (indepFun_const_right id ()) hind_bm2
        let Φpast : ℝ × ((Set.Iic (τ₁NN s) → ℝ) × (Set.Iic (τ₂NN s) → ℝ)) →
            (Set.Icc (0 : ℝ) s → ℂ) :=
          fun p r =>
            ⟨m r.val + flow A 0 r.val *
              (Real.sqrt (v 0) * p.1 +
                p.2.1 ⟨τ₁NN r.val, Real.toNNReal_le_toNNReal (hτ₁_mono r.2.1 r.2.2)⟩),
             flow A 0 r.val *
              p.2.2 ⟨τ₂NN r.val, Real.toNNReal_le_toNNReal (hτ₂_mono r.2.1 r.2.2)⟩⟩
        have hΦ_meas : Measurable Φpast := by
          refine measurable_pi_lambda _ fun r => measurable_complex_mk ?_ ?_
          · exact measurable_const.add (measurable_const.mul
              ((measurable_const.mul measurable_fst).add
                ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))))
          · exact measurable_const.mul
              ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
        let Φfut : Unit × (ℝ × ℝ) → ℂ := fun q => ⟨flow A 0 t * q.2.1, flow A 0 t * q.2.2⟩
        have hfut_meas : Measurable Φfut :=
          measurable_complex_mk
            (measurable_const.mul (measurable_fst.comp measurable_snd))
            (measurable_const.mul (measurable_snd.comp measurable_snd))
        exact hind_all.comp hΦ_meas hfut_meas
  · -- initial real marginal
    have h0 := hX_lincomb 0 le_rfl 1 0
    have hτ10 : τ₁ 0 = 0 := by simp [τ₁]
    simpa [flow_self, hτ10] using h0
  · -- initial imaginary part is 0
    refine ae_of_all _ fun ω => ?_
    have hτ20 : τ₂NN 0 = 0 := by simp [τ₂NN, τ₂]
    simp [X, hτ20, hB0]
  · -- Gaussian law, mean, and pseudo-variance for all t ≥ 0
    intro t ht
    have hg := hX_gauss t ht
    have hre_law : P.map (fun ω => (X t ω).re) = gaussianReal (m t) ((flow A 0 t) ^ 2 * (v 0 + τ₁ t)).toNNReal := by
      simpa using hX_lincomb t ht 1 0
    have him_law : P.map (fun ω => (X t ω).im) = gaussianReal 0 ((flow A 0 t) ^ 2 * τ₂ t).toNNReal := by
      simpa using hX_lincomb t ht 0 1
    have hm_re : Measurable (fun ω => (X t ω).re) := Complex.continuous_re.measurable.comp (hX_meas t)
    have hm_im : Measurable (fun ω => (X t ω).im) := Complex.continuous_im.measurable.comp (hX_meas t)
    have hre_hlaw : HasLaw (fun ω => (X t ω).re) (gaussianReal (m t) ((flow A 0 t) ^ 2 * (v 0 + τ₁ t)).toNNReal) P :=
      ⟨hm_re.aemeasurable, hre_law⟩
    have him_hlaw : HasLaw (fun ω => (X t ω).im) (gaussianReal 0 ((flow A 0 t) ^ 2 * τ₂ t).toNNReal) P :=
      ⟨hm_im.aemeasurable, him_law⟩
    have hmean_re : ∫ ω, (X t ω).re ∂P = m t := by
      rw [hre_hlaw.integral_eq, integral_id_gaussianReal]
    have hmean_im : ∫ ω, (X t ω).im ∂P = 0 := by
      rw [him_hlaw.integral_eq, integral_id_gaussianReal]
    have hmean_X : ∫ ω, X t ω ∂P = (m t : ℂ) := by
      have hintX : Integrable (X t) P := hg.memLp_two.integrable one_le_two
      apply Complex.ext
      · have := Complex.reCLM.integral_comp_comm hintX
        simpa [hmean_re] using this.symm
      · have := Complex.imCLM.integral_comp_comm hintX
        simpa [hmean_im] using this.symm
    have hvar_re : Var[fun ω => (X t ω).re; P] = (flow A 0 t) ^ 2 * (v 0 + τ₁ t) := by
      rw [hre_hlaw.variance_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (add_nonneg (hv_nonneg 0 le_rfl) (hτ₁_nn t ht)))]
    have hvar_im : Var[fun ω => (X t ω).im; P] = (flow A 0 t) ^ 2 * τ₂ t := by
      rw [him_hlaw.variance_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (hτ₂_nn t ht))]
    have hpseudo_X : ∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P = (v t : ℂ) := by
      have hmoms := complex_re_im_moments hg.memLp_two hmean_X
      apply Complex.ext
      · rw [hmoms.2.2.2.2.2, hvar_re, hvar_im, hv_diff t ht, Complex.ofReal_re]
      · have hint_sq : Integrable (fun ω => (X t ω - (m t : ℂ)) ^ 2) P := by
          have hsub : MemLp (fun ω => X t ω - (m t : ℂ)) 2 P := hg.memLp_two.sub (memLp_const _)
          refine hsub.norm.integrable_sq.mono' (hsub.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω => ?_)
          simp [norm_pow]
        have hcomp := Complex.imCLM.integral_comp_comm hint_sq
        rw [show (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P).im = Complex.imCLM (∫ ω, (X t ω - (m t : ℂ)) ^ 2 ∂P) from rfl,
          ← hcomp, Complex.ofReal_im]
        have him_sq_eq : (fun ω : Ω => Complex.imCLM ((X t ω - (m t : ℂ)) ^ 2)) =
            fun ω => 2 * (((X t ω).re - m t) * (X t ω).im) := by
          funext ω; simp [sq]; ring
        rw [him_sq_eq, integral_const_mul]
        have hind_re_im : IndepFun (fun ω : Ω => (X t ω).re - m t) (fun ω : Ω => (X t ω).im) P := by
          have hbase : IndepFun (fun q : ΩBM × ΩBM => q.1) (fun q : ΩBM × ΩBM => q.2) (PBM.prod PBM) :=
            indepFun_prod measurable_id measurable_id
          have hlifted := indepFun_prod_of_indepFun
            (μ₁ := gaussianReal 0 1) (μ₂ := PBM.prod PBM)
            measurable_id measurable_const measurable_fst measurable_snd
            (indepFun_const_right id ()) hbase
          have h1 : Measurable (fun p : ℝ × ΩBM => flow A 0 t * (Real.sqrt (v 0) * p.1 + B (τ₁NN t) p.2)) :=
            measurable_const.mul ((measurable_const.mul measurable_fst).add ((hB_meas _).comp measurable_snd))
          have h2 : Measurable (fun q : Unit × ΩBM => flow A 0 t * B (τ₂NN t) q.2) :=
            measurable_const.mul ((hB_meas _).comp measurable_snd)
          have h3 := hlifted.comp h1 h2
          have heq1 : (fun ω : Ω => (X t ω).re - m t) =
              (fun p : ℝ × ΩBM => flow A 0 t * (Real.sqrt (v 0) * p.1 + B (τ₁NN t) p.2)) ∘
                (fun ω : Ω => (ω.1, ω.2.1)) := by
            funext ω; simp [X]
          have heq2 : (fun ω : Ω => (X t ω).im) =
              (fun q : Unit × ΩBM => flow A 0 t * B (τ₂NN t) q.2) ∘
                (fun ω : Ω => ((), ω.2.2)) := rfl
          rw [heq1, heq2]
          exact h3
        have hmul_int := hind_re_im.integral_mul_eq_mul_integral
          (hm_re.sub measurable_const).aestronglyMeasurable hm_im.aestronglyMeasurable
        change 2 * ∫ ω, ((fun ω => (X t ω).re - m t) * (fun ω => (X t ω).im)) ω ∂P = 0
        rw [hmul_int, hmean_im, mul_zero, mul_zero]
    exact ⟨hg, hmean_X, hpseudo_X⟩


end OMA.P_mo_441037_c3

theorem OMA.solution : type_of% @OMA.S_mo_441037_c3.main := by
  obtain ⟨ΩBM, instBM, PBM, hPBM, B, hB, hB_meas, hB0⟩ :=
    OMA.P_mo_441037_c3.exists_brownianReal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A a m v hA ha hm hv hv_nn
    constructor
    · rintro ⟨σ, hσ, Ω, _, P, hP, X, hR⟩
      obtain ⟨h1, h2⟩ := OMA.P_mo_441037_c3.necessity_realizes hA ha hm hv hσ hR
      exact ⟨h1, fun t ht => by rw [h2 t ht]; exact sq_nonneg (σ t)⟩
    · rintro ⟨hm_ode, hv_ge⟩
      let σ : ℝ → ℝ := fun t => Real.sqrt (deriv v t - 2 * A t * v t)
      have hσ_cont : Continuous σ :=
        Real.continuous_sqrt.comp
          ((hv.continuous_deriv le_rfl).sub ((continuous_const.mul hA).mul hv.continuous))
      have hσ_sq : ∀ t : ℝ, 0 ≤ t → (σ t) ^ 2 = deriv v t - 2 * A t * v t :=
        fun t ht => Real.sq_sqrt (hv_ge t ht)
      exact ⟨σ, hσ_cont,
        OMA.P_mo_441037_c3.realizes_of_brownian hB hB_meas hB0 hA ha hm hv hσ_cont hm_ode hv_nn hσ_sq⟩
  · intro A a m v hA ha hm hv hv_nn
    constructor
    · rintro ⟨σ, hσ, hσ_ne, Ω, _, P, hP, X, hR⟩
      obtain ⟨h1, h2⟩ := OMA.P_mo_441037_c3.necessity_realizes hA ha hm hv hσ hR
      exact ⟨h1, fun t ht => by rw [h2 t ht]; exact sq_pos_of_ne_zero (hσ_ne t ht)⟩
    · rintro ⟨hm_ode, hv_gt⟩
      let σ : ℝ → ℝ := fun t => Real.sqrt (deriv v t - 2 * A t * v t)
      have hσ_cont : Continuous σ :=
        Real.continuous_sqrt.comp
          ((hv.continuous_deriv le_rfl).sub ((continuous_const.mul hA).mul hv.continuous))
      have hσ_ne : ∀ t : ℝ, 0 ≤ t → σ t ≠ 0 :=
        fun t ht => (Real.sqrt_pos.mpr (hv_gt t ht)).ne'
      have hσ_sq : ∀ t : ℝ, 0 ≤ t → (σ t) ^ 2 = deriv v t - 2 * A t * v t :=
        fun t ht => Real.sq_sqrt (le_of_lt (hv_gt t ht))
      exact ⟨σ, hσ_cont, hσ_ne,
        OMA.P_mo_441037_c3.realizes_of_brownian hB hB_meas hB0 hA ha hm hv hσ_cont hm_ode hv_nn hσ_sq⟩
  · intro m v hm hv hv_pos
    exact OMA.P_mo_441037_c3.realizes_free_drift hB hB_meas hB0 hm hv hv_pos
  · intro A a m v hA ha hm hv hm_ode hv_nn
    exact OMA.P_mo_441037_c3.realizes_complex_of_brownian hB hB_meas hB0 hA ha hm hv hm_ode hv_nn
  · intro A a m v hA ha hm hv σ hσ Ω _ P hP X hC hmean
    exact ⟨fun hherm => OMA.P_mo_441037_c3.necessity_complex_hermitian hA ha hm hv hσ hC hmean hherm,
      fun hpseudo t₀ ht₀ hneg =>
        OMA.P_mo_441037_c3.necessity_complex_pseudo_fails hA ha hv hσ hC hmean hpseudo ht₀ hneg⟩
