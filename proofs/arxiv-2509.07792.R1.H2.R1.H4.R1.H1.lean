import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1
-- Step arxiv-2509.07792.R1.H2.R1.H4.R1.H1: combines the child proofs already on main through reduction arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.
-- Sources: proofs/arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H1.lean, proofs/arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H2.lean, proofs/arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H3.lean

-- From reductions/arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.lean
section RollupReduction
namespace OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1

open Complex Filter Asymptotics Topology MeasureTheory

def H1 : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
    ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
        cos (Real.pi * (5 / 4 - t * I) / 2) -
      (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I))‖ ≤
      C * t ^ (-(1 / 4) : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ T : ℝ, 8 ≤ T →
    ‖(∫ t : ℝ in (2 : ℝ)..T, (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
          (n : ℂ) ^ (-(5 / 4 - t * I)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0)‖ ≤
      C * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))

def H3 : Prop :=
  ∀ k m : ℕ, ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →
    Summable (fun n : ℕ => (1 + Real.log n) ^ k *
      ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))) ∧
    ∑' n : ℕ, (1 + Real.log n) ^ k *
      ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0)) ≤
      C * (T ^ (3 / 4 : ℝ) * Real.log T ^ m)

theorem logpow_le (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n →
    (1 + Real.log n) ^ k ≤ A * (n : ℝ) ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun n hn => ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set ε : ℝ := 1 / (8 * k) with hε
    have hε0 : 0 < ε := by positivity
    refine ⟨(1 + 1 / ε) ^ k, by positivity, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have h1 : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε0.le
    have h2 : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0 hε0
    have h3 : 1 + Real.log n ≤ (1 + 1 / ε) * (n : ℝ) ^ ε := by
      have : (n : ℝ) ^ ε / ε = 1 / ε * (n : ℝ) ^ ε := by ring
      nlinarith
    have hl0 : 0 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
    calc (1 + Real.log n) ^ k ≤ ((1 + 1 / ε) * (n : ℝ) ^ ε) ^ k := pow_le_pow_left₀ hl0 h3 k
      _ = (1 + 1 / ε) ^ k * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hn0]
        congr 2
        rw [hε]
        field_simp

theorem summable_b {b : ℕ → ℂ} {C : ℝ} {k : ℕ} (hb : ∀ n : ℕ, ‖b n‖ ≤ C * (1 + Real.log n) ^ k)
    {s : ℂ} (hs : 9 / 8 < s.re) : LSeriesSummable b s := by
  obtain ⟨A, _, hA⟩ := logpow_le k
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 1)
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨C * A, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  calc ‖b n‖ ≤ C * (1 + Real.log n) ^ k := hb n
    _ ≤ C * (A * (n : ℝ) ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left (hA n hn1) hC
    _ = C * A * (n : ℝ) ^ ((9 / 8 : ℝ) - 1) := by
      rw [show (9 / 8 : ℝ) - 1 = 1 / 8 by norm_num]
      ring

theorem G_cont : Continuous (fun t : ℝ => 2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) *
    Gamma (5 / 4 - t * I) * cos (Real.pi * (5 / 4 - t * I) / 2)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hre : (0 : ℝ) < (5 / 4 - t * I : ℂ).re := by norm_num
  have hd := (OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.G_diff
    (fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2)) rfl).differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hre)
  exact hd.continuousAt.comp (f := fun t : ℝ => (5 / 4 - t * I : ℂ)) (by fun_prop)

theorem log_contAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => Real.log (t / (2 * Real.pi))) t :=
  ContinuousAt.log (by fun_prop) (by positivity)

theorem M_contOn : ContinuousOn (fun t : ℝ => (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)))
    (Set.Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  apply ContinuousAt.continuousWithinAt
  have hlog := log_contAt ht0
  have h1 : ContinuousAt (fun t : ℝ => (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuous_rpow_const (by norm_num)).continuousAt.comp
        (f := fun t : ℝ => t / (2 * Real.pi)) (by fun_prop))
  have h2 : ContinuousAt
      (fun t : ℝ => (((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ))) t :=
    Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_id.mul hlog).sub continuousAt_id).sub continuousAt_const)
  exact h1.mul (Complex.continuous_exp.continuousAt.comp ((h2.mul continuousAt_const).neg))

theorem L_contOn (m : ℕ) :
    ContinuousOn (fun t : ℝ => (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) (Set.Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact (Complex.continuous_ofReal.continuousAt.comp (log_contAt ht)).pow m

theorem cpow_cont (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun t : ℝ => (n : ℂ) ^ (-(5 / 4 - t * I))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)

theorem term_cont (b : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term b (5 / 4 - t * I) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [LSeries.term_zero]
    exact continuous_const
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have e : (fun t : ℝ => LSeries.term b (5 / 4 - t * I) n) =
        fun t : ℝ => b n / (n : ℂ) ^ (5 / 4 - t * I) := by
      funext t
      rw [LSeries.term_of_ne_zero (by omega)]
    rw [e]
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) fun t => ?_
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)

theorem norm_cpow_n (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(5 / 4 - t * I))‖ = (n : ℝ) ^ (-(5 / 4) : ℝ) := by
  rw [norm_natCast_cpow_of_pos (by omega)]
  congr 1
  simp

theorem log_le_T {t T : ℝ} (ht : 2 ≤ t) (htT : t ≤ T) :
    ‖(Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ 2 + Real.log T := by
  have h := OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.log_ratio_le ht
  have h2 : Real.log t ≤ Real.log T := Real.log_le_log (by linarith) htT
  linarith

theorem stir_err (Gt Mt : ℝ → ℂ) (C1 : ℝ)
    (hC1 : ∀ t : ℝ, 2 ≤ t → ‖Gt t - Mt t‖ ≤ C1 * t ^ (-(1 / 4) : ℝ)) (hC10 : 0 ≤ C1)
    (m n : ℕ) (hn : 1 ≤ n) {T : ℝ} (hT : 2 ≤ T) :
    ‖∫ t : ℝ in (2 : ℝ)..T, (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m‖ ≤
      4 / 3 * C1 * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by
  have hlT : 0 ≤ 2 + Real.log T := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
  set c : ℝ := C1 * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log T) ^ m with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ t ∈ Set.Ioc (2 : ℝ) T, ‖(Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m‖ ≤ c * t ^ (-(1 / 4) : ℝ) := by
    intro t ht
    have ht2 : 2 ≤ t := ht.1.le
    rw [norm_mul, norm_mul, norm_pow, norm_cpow_n n hn]
    have h1 := hC1 t ht2
    have h2 := log_le_T ht2 ht.2
    have h3 : ‖(Real.log (t / (2 * Real.pi)) : ℂ)‖ ^ m ≤ (2 + Real.log T) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) h2 m
    have hnp : 0 ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) := by positivity
    calc ‖Gt t - Mt t‖ * (n : ℝ) ^ (-(5 / 4) : ℝ) * ‖(Real.log (t / (2 * Real.pi)) : ℂ)‖ ^ m
        ≤ C1 * t ^ (-(1 / 4) : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log T) ^ m := by
          gcongr
      _ = c * t ^ (-(1 / 4) : ℝ) := by rw [hc]; ring
  have hint : IntervalIntegrable (fun t : ℝ => c * t ^ (-(1 / 4) : ℝ)) volume 2 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ hpt) hint
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))] at hle
  have h34 : (-(1 / 4) : ℝ) + 1 = 3 / 4 := by norm_num
  rw [h34] at hle
  have h2p : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hq : (T ^ (3 / 4 : ℝ) - 2 ^ (3 / 4 : ℝ)) / (3 / 4) ≤ 4 / 3 * T ^ (3 / 4 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  calc _ ≤ c * ((T ^ (3 / 4 : ℝ) - 2 ^ (3 / 4 : ℝ)) / (3 / 4)) := hle
    _ ≤ c * (4 / 3 * T ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hq hc0
    _ = 4 / 3 * C1 * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by
      rw [hc]; ring

theorem key (b : ℕ → ℂ) (C : ℝ) (k m : ℕ) (hb : ∀ n : ℕ, ‖b n‖ ≤ C * (1 + Real.log n) ^ k)
    (Gt Mt : ℝ → ℂ)
    (hGt : Gt = fun t : ℝ => 2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
      cos (Real.pi * (5 / 4 - t * I) / 2))
    (hMt : Mt = fun t : ℝ => (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)))
    (C1 : ℝ) (hC1 : ∀ t : ℝ, 2 ≤ t → ‖Gt t - Mt t‖ ≤ C1 * t ^ (-(1 / 4) : ℝ))
    (T : ℝ) (hT : 8 ≤ T) (E : ℕ → ℝ) (hE0 : ∀ n, 0 ≤ E n) (C2 : ℝ)
    (hC2 : ∀ n : ℕ, 1 ≤ n →
      ‖(∫ t : ℝ in (2 : ℝ)..T, Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0)‖ ≤ C2 * E n)
    (hEge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m ≤ E n)
    (hsum : Summable fun n : ℕ => (1 + Real.log n) ^ k * E n) :
    ‖(∫ t : ℝ in (2 : ℝ)..T, LSeries b (5 / 4 - t * I) * Gt t *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b n * (Real.log n : ℂ) ^ m‖ ≤
      C * (|C2| + 4 / 3 * C1) * ∑' n : ℕ, (1 + Real.log n) ^ k * E n := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 1)
  have hC10 : 0 ≤ C1 := by
    have h := (norm_nonneg _).trans (hC1 2 le_rfl)
    have h2 : (0 : ℝ) < 2 ^ (-(1 / 4) : ℝ) := by positivity
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hneg) h2]
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub : Set.uIcc (2 : ℝ) T ⊆ Set.Ioi 0 := by
    intro t ht
    rw [Set.uIcc_of_le hT2] at ht
    exact lt_of_lt_of_le (by norm_num) ht.1
  have hGc : Continuous Gt := hGt ▸ G_cont
  have hMc : ContinuousOn Mt (Set.Ioi 0) := hMt ▸ M_contOn
  have hLc := L_contOn m
  have hFc : ∀ n : ℕ, ContinuousOn (fun t : ℝ => LSeries.term b (5 / 4 - t * I) n * Gt t *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) (Set.Ioi 0) := fun n =>
    (((term_cont b n).continuousOn).mul hGc.continuousOn).mul hLc
  have hLS : ∀ t : ℝ, LSeriesSummable b (5 / 4 - t * I) := fun t =>
    summable_b hb (by norm_num)
  have hGLc : ContinuousOn (fun t : ℝ => Gt t * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m)
      (Set.Icc 2 T) :=
    (hGc.continuousOn.mul hLc).mono fun t ht => lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hGLc
  have hHS : HasSum (fun n : ℕ => ∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) n * Gt t *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m)
      (∫ t : ℝ in (2 : ℝ)..T, LSeries b (5 / 4 - t * I) * Gt t *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖LSeries.term b (5 / 4 : ℂ) n‖ * B) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · refine ((hFc n).mono ?_).aestronglyMeasurable measurableSet_uIoc
      intro t ht
      rw [Set.uIoc_of_le hT2] at ht
      exact lt_trans (by norm_num) ht.1
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hT2] at ht
      have hB' := hB t ⟨ht.1.le, ht.2⟩
      rw [mul_assoc, norm_mul]
      have he : ‖LSeries.term b (5 / 4 - t * I) n‖ = ‖LSeries.term b (5 / 4 : ℂ) n‖ := by
        simp only [LSeries.norm_term_eq]
        norm_num
      rw [he]
      exact mul_le_mul_of_nonneg_left hB' (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun t _ => ?_
      have hs : LSeriesSummable b (5 / 4 : ℂ) := summable_b hb (by norm_num)
      exact (summable_norm_iff.mpr hs).mul_right B
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun t _ => ?_
      exact ((hLS t).LSeriesHasSum.mul_right _).mul_right _
  set f : ℕ → ℂ := fun n => if n = 0 then 0 else
    b n * (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0) with hf
  have hfS : HasSum f (∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b n * (Real.log n : ℂ) ^ m) := by
    have hmem : ∀ n : ℕ, n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ ↔ 1 ≤ n ∧ 2 * Real.pi * n ≤ T := by
      intro n
      rw [Finset.mem_Icc, Nat.le_floor_iff (div_nonneg (by linarith) hpi.le), le_div_iff₀ hpi,
        mul_comm]
    have h1 : HasSum f (∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, f n) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [hf]
      · have hn' : ¬ (2 * Real.pi * n ≤ T) := fun h => hn ((hmem n).mpr ⟨hn0, h⟩)
        simp [hf, hn', Nat.pos_iff_ne_zero.mp hn0]
    have h2 : ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, f n =
        ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b n * (Real.log n : ℂ) ^ m := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (hmem n).mp hn
      simp [hf, hn'.2, Nat.pos_iff_ne_zero.mp hn'.1]
    rw [h2] at h1
    exact h1
  have hint_n : ∀ n : ℕ, 1 ≤ n → ∀ g : ℝ → ℂ, ContinuousOn g (Set.Ioi 0) →
      IntervalIntegrable (fun t => g t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) volume 2 T := by
    intro n hn g hg
    exact (((hg.mul (cpow_cont n hn).continuousOn).mul hLc).mono hsub).intervalIntegrable
  have hdecomp : ∀ n : ℕ, 1 ≤ n →
      (∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) n * Gt t *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) =
      b n * ((∫ t : ℝ in (2 : ℝ)..T, Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) +
        ∫ t : ℝ in (2 : ℝ)..T, (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) := by
    intro n hn
    have h1 : IntervalIntegrable (fun t : ℝ => Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) volume 2 T := hint_n n hn Mt hMc
    have h2 : IntervalIntegrable (fun t : ℝ => (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) volume 2 T :=
      hint_n n hn (fun t => Gt t - Mt t) (hGc.continuousOn.sub hMc)
    rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg, div_eq_mul_inv]
    ring
  have hbound : ∀ n : ℕ, ‖(∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) n * Gt t *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) - f n‖ ≤
      C * (|C2| + 4 / 3 * C1) * ((1 + Real.log n) ^ k * E n) := by
    intro n
    have hl0 : 0 ≤ (1 + Real.log n) ^ k :=
      pow_nonneg (by linarith [Real.log_natCast_nonneg n]) k
    have hKC : 0 ≤ C * (|C2| + 4 / 3 * C1) :=
      mul_nonneg hC0 (add_nonneg (abs_nonneg _) (by linarith))
    have hK0 : 0 ≤ C * (|C2| + 4 / 3 * C1) * ((1 + Real.log n) ^ k * E n) :=
      mul_nonneg hKC (mul_nonneg hl0 (hE0 n))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) 0 * Gt t *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) - f 0 = 0 := by
        simp [hf, LSeries.term_zero]
      rw [h0, norm_zero]
      exact hK0
    · have hn1 : 1 ≤ n := hn
      rw [hdecomp n hn1]
      have hfn : f n = b n * (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0) := by
        simp [hf, Nat.pos_iff_ne_zero.mp hn]
      rw [hfn]
      set J := (∫ t : ℝ in (2 : ℝ)..T, Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) with hJ
      set S := ∫ t : ℝ in (2 : ℝ)..T, (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m with hS
      set μn := (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0) with hμ
      have e : b n * (J + S) / (2 * Real.pi) - b n * μn =
          b n * ((J / (2 * Real.pi) - μn) + S / (2 * Real.pi)) := by ring
      rw [e, norm_mul]
      have h1 : ‖J / (2 * Real.pi) - μn‖ ≤ |C2| * E n :=
        (hC2 n hn1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hE0 n))
      have h2 : ‖S / (2 * Real.pi)‖ ≤ 4 / 3 * C1 * E n := by
        rw [norm_div]
        have hS' := stir_err Gt Mt C1 hC1 hC10 m n hn1 hT2
        have hpi1 : 1 ≤ ‖(2 * Real.pi : ℂ)‖ := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
          linarith [Real.pi_gt_three]
        calc ‖S‖ / ‖(2 * Real.pi : ℂ)‖ ≤ ‖S‖ := div_le_self (norm_nonneg _) hpi1
          _ ≤ 4 / 3 * C1 * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) *
              (2 + Real.log T) ^ m) := hS'
          _ ≤ 4 / 3 * C1 * E n :=
              mul_le_mul_of_nonneg_left (hEge n hn1) (by linarith)
      have h3 := norm_add_le (J / (2 * Real.pi) - μn) (S / (2 * Real.pi))
      have hbn := hb n
      have hE1 : 0 ≤ |C2| * E n + 4 / 3 * C1 * E n :=
        add_nonneg (mul_nonneg (abs_nonneg _) (hE0 n)) (mul_nonneg (by linarith) (hE0 n))
      calc ‖b n‖ * ‖J / (2 * Real.pi) - μn + S / (2 * Real.pi)‖
          ≤ (C * (1 + Real.log n) ^ k) * (|C2| * E n + 4 / 3 * C1 * E n) :=
            mul_le_mul hbn (h3.trans (add_le_add h1 h2)) (norm_nonneg _) (mul_nonneg hC0 hl0)
        _ = C * (|C2| + 4 / 3 * C1) * ((1 + Real.log n) ^ k * E n) := by ring
  have hHS2 := (hHS.div_const (2 * Real.pi : ℂ)).sub hfS
  have hg := hsum.hasSum.mul_left (C * (|C2| + 4 / 3 * C1))
  exact hHS2.norm_le_of_bounded hg hbound

theorem if_nonneg' (m n : ℕ) (T : ℝ) : 0 ≤ (if Real.pi * n ≤ T then
    (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
      (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0) := by
  have hl : 0 ≤ 2 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  split_ifs
  · apply add_nonneg
    · exact mul_nonneg (by positivity) (pow_nonneg hl _)
    · apply div_nonneg (pow_nonneg hl _)
      have := Real.sqrt_nonneg (n : ℝ)
      have := abs_nonneg (Real.log (T / (2 * Real.pi * n)))
      nlinarith
  · exact le_rfl

theorem first_nonneg (m n : ℕ) {T : ℝ} (hT : 8 ≤ T) :
    0 ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m := by
  have : 0 ≤ 2 + Real.log T := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
  exact mul_nonneg (by positivity) (pow_nonneg this _)

theorem rollup_reduction_main : H1 → H2 → H3 → OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 b C k m hb
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2 m
  obtain ⟨C3, hC3⟩ := h3 k m
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 1)
  have hC10 : 0 ≤ C1 := by
    have h := (norm_nonneg _).trans (hC1 2 le_rfl)
    have h2 : (0 : ℝ) < 2 ^ (-(1 / 4) : ℝ) := by positivity
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hneg) h2]
  have hKC : 0 ≤ C * (|C2| + 4 / 3 * C1) :=
    mul_nonneg hC0 (add_nonneg (abs_nonneg _) (by linarith))
  refine IsBigO.of_bound (C * (|C2| + 4 / 3 * C1) * C3) ?_
  filter_upwards [eventually_ge_atTop 8] with T hT
  have hk := key b C k m hb _ _ rfl rfl C1 hC1 T hT
    (fun n : ℕ => (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))
    (fun n => add_nonneg (first_nonneg m n hT) (if_nonneg' m n T)) C2 (fun n hn => hC2 n hn T hT)
    (fun n _ => le_add_of_nonneg_right (if_nonneg' m n T)) (hC3 T hT).1
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hR : ‖T ^ (3 / 4 : ℝ) * Real.log T ^ m‖ = T ^ (3 / 4 : ℝ) * Real.log T ^ m :=
    Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hlT _))
  rw [hR]
  refine le_trans hk ?_
  rw [mul_assoc (C * (|C2| + 4 / 3 * C1)) C3]
  exact mul_le_mul_of_nonneg_left (hC3 T hT).2 hKC

end OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1
end RollupReduction

-- From proofs/arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H1.lean
section RollupPart1
open Complex Filter Asymptotics Topology MeasureTheory Finset

namespace StirlingH1
noncomputable section

lemma slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ slitPlane :=
  Or.inl hz

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro h; rw [h, zero_re] at hz; exact lt_irrefl 0 hz

/-- Elementary bound `‖exp z - 1‖ ≤ Real.exp ‖z‖ * ‖z‖` for all `z : ℂ`. -/
lemma norm_exp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z)) (z * Complex.exp ((u : ℂ) * z)) u := by
    intro u _
    have h1 : HasDerivAt (fun w : ℂ => w * z) z (u : ℂ) := by
      simpa using (hasDerivAt_id (u : ℂ)).mul_const z
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (w * z)) (Complex.exp ((u : ℂ) * z) * z) (u : ℂ) :=
      (Complex.hasDerivAt_exp ((u : ℂ) * z)).comp (u : ℂ) h1
    simpa [mul_comm] using h2.comp_ofReal
  have hint : IntervalIntegrable (fun u : ℝ => z * Complex.exp ((u : ℂ) * z)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have heq : ∫ u : ℝ in (0 : ℝ)..1, z * Complex.exp ((u : ℂ) * z) = Complex.exp z - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  rw [← heq]
  have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ‖z * Complex.exp ((u : ℂ) * z)‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    rw [norm_mul, Complex.norm_exp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
    apply Real.exp_le_exp.mpr
    calc ((u : ℂ) * z).re ≤ ‖(u : ℂ) * z‖ := Complex.re_le_norm _
      _ = |u| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = u * ‖z‖ := by rw [abs_of_pos hu.1]
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- First + second integration by parts on `[0, 1]` for `log (s + k + u)`. -/
lemma em_step {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    (Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 -
      ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (k : ℂ) + (u : ℂ)) =
      ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2 := by
  have hre : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < (s + (k : ℂ) + (u : ℂ)).re := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    simp only [add_re, natCast_re, ofReal_re]
    linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
  have hne : ∀ u ∈ Set.uIcc (0 : ℝ) 1, s + (k : ℂ) + (u : ℂ) ≠ 0 :=
    fun u hu => ne_zero_of_re_pos (hre u hu)
  have hu1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) 1 u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℂ => x - (1 / 2 : ℂ)) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).sub_const (1 / 2 : ℂ)
    simpa using h1.comp_ofReal
  have hv1 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.log (s + (k : ℂ) + (x : ℂ)))
        (s + (k : ℂ) + (u : ℂ))⁻¹ u := by
    intro u hu
    have h1 : HasDerivAt (fun z : ℂ => (s + (k : ℂ)) + z) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).const_add (s + (k : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => Complex.log (s + (k : ℂ) + z))
        ((s + (k : ℂ) + (u : ℂ))⁻¹ * 1) (u : ℂ) :=
      (Complex.hasDerivAt_log (slitPlane_of_re_pos (hre u hu))).comp (u : ℂ) h1
    simpa using h2.comp_ofReal
  have hc1_u : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 0 1 := intervalIntegrable_const
  have hc1_v : IntervalIntegrable (fun u : ℝ => (s + (k : ℂ) + (u : ℂ))⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.inv₀ (by fun_prop) hne
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1 hc1_u hc1_v
  have h1_eval :
      ((1 - 1 / 2 : ℝ) : ℂ) * Complex.log (s + (k : ℂ) + (1 : ℝ)) -
        ((0 - 1 / 2 : ℝ) : ℂ) * Complex.log (s + (k : ℂ) + (0 : ℝ)) =
      (Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 := by
    push_cast; ring_nf
  have hu2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (((x ^ 2 - x) / 2 : ℝ) : ℂ)) ((u - 1 / 2 : ℝ) : ℂ) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => (z ^ 2 - z) / 2) ((2 * (u : ℂ) ^ 1 - 1) / 2) (u : ℂ) :=
      ((hasDerivAt_pow 2 (u : ℂ)).sub (hasDerivAt_id (u : ℂ))).div_const 2
    have h1' : HasDerivAt (fun z : ℂ => (z ^ 2 - z) / 2) ((u : ℂ) - 1 / 2) (u : ℂ) := by
      convert h1 using 1; ring
    simpa using h1'.comp_ofReal
  have hv2 : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (s + (k : ℂ) + (x : ℂ))⁻¹)
        (-((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹) u := by
    intro u hu
    have h1 : HasDerivAt (fun z : ℂ => (s + (k : ℂ)) + z) 1 (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).const_add (s + (k : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => (s + (k : ℂ) + z)⁻¹)
        (-((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹ * 1) (u : ℂ) :=
      (hasDerivAt_inv (hne u hu)).comp (u : ℂ) h1
    simpa using h2.comp_ofReal
  have hc2_u : IntervalIntegrable (fun u : ℝ => ((u - 1 / 2 : ℝ) : ℂ)) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have hc2_v : IntervalIntegrable (fun u : ℝ => -((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) (fun u hu => pow_ne_zero 2 (hne u hu)))
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2 hc2_u hc2_v
  have h2_eval :
      ((((1 : ℝ) ^ 2 - 1) / 2 : ℝ) : ℂ) * (s + (k : ℂ) + (1 : ℝ))⁻¹ -
        ((((0 : ℝ) ^ 2 - 0) / 2 : ℝ) : ℂ) * (s + (k : ℂ) + (0 : ℝ))⁻¹ = 0 := by
    norm_num
  rw [h1_eval] at ibp1
  rw [h2_eval] at ibp2
  simp only [one_mul, mul_neg, intervalIntegral.integral_neg] at ibp1 ibp2
  have hrhs :
      (∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2) =
      ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) * ((s + (k : ℂ) + (u : ℂ)) ^ 2)⁻¹ :=
    intervalIntegral.integral_congr fun u _ => div_eq_mul_inv _ _
  rw [hrhs]
  linear_combination -ibp1 + ibp2

/-- Antiderivative of `log (s + x)` on `[0, n]`. -/
lemma integral_log_add {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ x : ℝ in (0 : ℝ)..(n : ℝ), Complex.log (s + (x : ℂ)) =
      (s + (n : ℂ)) * Complex.log (s + (n : ℂ)) - (n : ℂ) - s * Complex.log s := by
  have hre : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ), 0 < (s + (x : ℂ)).re := by
    intro x hx
    rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hx
    simp only [add_re, ofReal_re]; linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ),
      HasDerivAt (fun y : ℝ => (s + (y : ℂ)) * Complex.log (s + (y : ℂ)) - (s + (y : ℂ)))
        (Complex.log (s + (x : ℂ))) x := by
    intro x hx
    have hne : s + (x : ℂ) ≠ 0 := ne_zero_of_re_pos (hre x hx)
    have ha : HasDerivAt (fun z : ℂ => s + z) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).const_add s
    have hl : HasDerivAt (fun z : ℂ => Complex.log (s + z)) ((s + (x : ℂ))⁻¹ * 1) (x : ℂ) :=
      (Complex.hasDerivAt_log (slitPlane_of_re_pos (hre x hx))).comp (x : ℂ) ha
    have hm : HasDerivAt (fun z : ℂ => (s + z) * Complex.log (s + z) - (s + z))
        (1 * Complex.log (s + (x : ℂ)) + (s + (x : ℂ)) * ((s + (x : ℂ))⁻¹ * 1) - 1) (x : ℂ) :=
      (ha.mul hl).sub ha
    have hm' : HasDerivAt (fun z : ℂ => (s + z) * Complex.log (s + z) - (s + z))
        (Complex.log (s + (x : ℂ))) (x : ℂ) := by
      convert hm using 1
      rw [one_mul, mul_one, mul_inv_cancel₀ hne, add_sub_cancel_right]
    exact hm'.comp_ofReal
  have hint : IntervalIntegrable (fun x : ℝ => Complex.log (s + (x : ℂ))) volume 0 (n : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have ha : HasDerivAt (fun z : ℂ => s + z) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).const_add s
    have hc : ContinuousAt (fun z : ℂ => Complex.log (s + z)) (x : ℂ) :=
      ((Complex.hasDerivAt_log (slitPlane_of_re_pos (hre x hx))).comp (x : ℂ) ha).continuousAt
    exact (hc.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [ofReal_natCast, ofReal_zero, add_zero]
  ring

/-- Helper: sum of unit-interval integrals of `log (s + k + u)`. -/
lemma sum_integral_log_add {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (k : ℂ) + (u : ℂ)) =
      ∫ x : ℝ in (0 : ℝ)..(n : ℝ), Complex.log (s + (x : ℂ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hshift :
        ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (m : ℂ) + (u : ℂ)) =
          ∫ x : ℝ in (m : ℝ)..((m + 1 : ℕ) : ℝ), Complex.log (s + (x : ℂ)) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun x : ℝ => Complex.log (s + (x : ℂ))) (m : ℝ) (a := (0 : ℝ)) (b := 1)
      simpa [add_assoc, Nat.cast_add, Nat.cast_one] using hcomp
    rw [hshift]
    have hcont : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun x : ℝ => Complex.log (s + (x : ℂ))) volume a b := by
      intro a b ha hab
      apply ContinuousOn.intervalIntegrable
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hre : 0 < (s + (x : ℂ)).re := by simp only [add_re, ofReal_re]; linarith [hx.1]
      have ha' : HasDerivAt (fun z : ℂ => s + z) 1 (x : ℂ) :=
        (hasDerivAt_id (x : ℂ)).const_add s
      have hc : ContinuousAt (fun z : ℂ => Complex.log (s + z)) (x : ℂ) :=
        ((Complex.hasDerivAt_log (slitPlane_of_re_pos hre)).comp (x : ℂ) ha').continuousAt
      exact (hc.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hcont 0 m (le_refl 0) (Nat.cast_nonneg m))
      (hcont m (m + 1 : ℕ) (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m))]

/-- Helper: trapezoidal sum of `log (s + k)`. -/
lemma sum_avg_log_add (s : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
      (Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 =
    (∑ k ∈ Finset.range (n + 1), Complex.log (s + (k : ℂ))) -
      (Complex.log s + Complex.log (s + (n : ℂ))) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m + 1)]
    ring

/-- Sum of Euler-Maclaurin steps from `0` to `n - 1`. -/
lemma em_sum {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Complex.log (s + (k : ℂ)) =
      (s + (n : ℂ) + 1 / 2) * Complex.log (s + (n : ℂ)) - (n : ℂ) - (s - 1 / 2) * Complex.log s +
        ∑ k ∈ Finset.range n,
          ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2 := by
  have hsum_step :
      ∑ k ∈ Finset.range n,
        ((Complex.log (s + ((k + 1 : ℕ) : ℂ)) + Complex.log (s + (k : ℂ))) / 2 -
          ∫ u : ℝ in (0 : ℝ)..1, Complex.log (s + (k : ℂ) + (u : ℂ))) =
      ∑ k ∈ Finset.range n,
        ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2 :=
    Finset.sum_congr rfl fun k _ => em_step hs k
  rw [Finset.sum_sub_distrib, sum_avg_log_add, sum_integral_log_add hs, integral_log_add hs n] at hsum_step
  linear_combination hsum_step

/-- Uniform bound on the Euler-Maclaurin remainder `R_n(s)`. -/
lemma rem_bound {σ t : ℝ} (hσ : 1 ≤ σ) (ht : 0 < t) (n : ℕ) :
    ‖∑ k ∈ Finset.range n,
      ∫ u : ℝ in (0 : ℝ)..1,
        (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (((σ : ℂ) - t * I) + (k : ℂ) + (u : ℂ)) ^ 2‖ ≤
      Real.pi / (16 * t) := by
  set s : ℂ := (σ : ℂ) - t * I
  have hterm : ∀ k : ℕ,
      ‖∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖ ≤
        (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
    intro k
    have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖(((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖ ≤
          (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
      intro u hu
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      have hnum : |(u ^ 2 - u) / 2| ≤ 1 / 8 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u - 1 / 2), hu.1, hu.2]
      have hden_eq : ‖s + (k : ℂ) + (u : ℂ)‖ ^ 2 = (σ + (k : ℝ) + u) ^ 2 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [s, add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one,
          sub_zero, natCast_re, add_im, sub_im, ofReal_im, mul_im, natCast_im, zero_sub,
          add_zero]
        ring
      have hden_ge : ((k : ℝ) + 1) ^ 2 + t ^ 2 ≤ ‖s + (k : ℂ) + (u : ℂ)‖ ^ 2 := by
        rw [hden_eq]
        have h1 : (k : ℝ) + 1 ≤ σ + (k : ℝ) + u := by linarith [hu.1]
        have h2 : 0 ≤ (k : ℝ) + 1 := by positivity
        nlinarith
      have hden_pos : 0 < ((k : ℝ) + 1) ^ 2 + t ^ 2 := by positivity
      calc |(u ^ 2 - u) / 2| / ‖s + (k : ℂ) + (u : ℂ)‖ ^ 2
          ≤ (1 / 8) / (((k : ℝ) + 1) ^ 2 + t ^ 2) :=
            div_le_div₀ (by norm_num) hnum hden_pos hden_ge
        _ = (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by ring
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)))
      (fun u hu => hbd u (by rwa [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu))
    simpa using h
  have hstep_int : ∀ k : ℕ,
      1 / (((k : ℝ) + 1) ^ 2 + t ^ 2) ≤ ∫ x : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (x ^ 2 + t ^ 2) := by
    intro k
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hmono : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        1 / (((k : ℝ) + 1) ^ 2 + t ^ 2) ≤ 1 / (x ^ 2 + t ^ 2) := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx.1
      have hx1 : x ≤ (k : ℝ) + 1 := by exact_mod_cast hx.2
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hint : IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + t ^ 2)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      apply Continuous.intervalIntegrable
      refine continuous_const.div (by fun_prop) (fun x => by positivity)
    have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint hmono
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsum_int :
      ∑ k ∈ Finset.range n, ∫ x : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (x ^ 2 + t ^ 2) =
        ∫ x : ℝ in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + t ^ 2) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hint : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + t ^ 2)) volume a b := by
        intro a b; apply Continuous.intervalIntegrable
        exact continuous_const.div (by fun_prop) (fun x => by positivity)
      exact intervalIntegral.integral_add_adjacent_intervals (hint 0 m) (hint m (m + 1 : ℕ))
  have harctan : ∫ x : ℝ in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + t ^ 2) = Real.arctan ((n : ℝ) / t) / t := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (n : ℝ),
        HasDerivAt (fun y : ℝ => Real.arctan (y / t) / t) (1 / (x ^ 2 + t ^ 2)) x := by
      intro x _
      have hd1 : HasDerivAt (fun y : ℝ => y / t) (1 / t) x :=
        (hasDerivAt_id x).div_const t
      have hd2 := (Real.hasDerivAt_arctan (x / t)).comp x hd1
      have hd3 := hd2.div_const t
      have hval : 1 / (1 + (x / t) ^ 2) * (1 / t) / t = 1 / (x ^ 2 + t ^ 2) := by
        have hpos : (1 : ℝ) + (x / t) ^ 2 ≠ 0 := by positivity
        have hpos2 : x ^ 2 + t ^ 2 ≠ 0 := by positivity
        field_simp [ht.ne', hpos, hpos2]
        ring
      exact hval ▸ hd3
    have hint : IntervalIntegrable (fun x : ℝ => 1 / (x ^ 2 + t ^ 2)) volume 0 (n : ℝ) := by
      apply Continuous.intervalIntegrable
      exact continuous_const.div (by fun_prop) (fun x => by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  calc ‖∑ k ∈ Finset.range n,
          ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖
      ≤ ∑ k ∈ Finset.range n,
          ‖∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (1 / 8 : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (1 / 8 : ℝ) * ∑ k ∈ Finset.range n, 1 / (((k : ℝ) + 1) ^ 2 + t ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ (1 / 8 : ℝ) * ∑ k ∈ Finset.range n,
          ∫ x : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), 1 / (x ^ 2 + t ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hstep_int k) (by norm_num)
    _ = (1 / 8 : ℝ) * (Real.arctan ((n : ℝ) / t) / t) := by rw [hsum_int, harctan]
    _ ≤ (1 / 8 : ℝ) * ((Real.pi / 2) / t) := by
        have hlt := (Real.arctan_lt_pi_div_two ((n : ℝ) / t)).le
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlt ht.le) (by norm_num)
    _ = Real.pi / (16 * t) := by ring

/-- `log (s + n) = log (1 + s / n) + log n` when `0 < s.re` and `0 < n`. -/
lemma log_add_nat {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    Complex.log (s + (n : ℂ)) = Complex.log (1 + s / (n : ℂ)) + Complex.log (n : ℂ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1_re : 0 < (1 + s / (n : ℂ)).re := by
    rw [add_re, one_re, ← Complex.ofReal_natCast, div_ofReal_re]
    positivity
  have h1_ne : 1 + s / (n : ℂ) ≠ 0 := ne_zero_of_re_pos h1_re
  have hlog_n : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have him : (Complex.log (1 + s / (n : ℂ)) + Complex.log (n : ℂ)).im ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [add_im, hlog_n, ofReal_im, add_zero, Complex.log_im]
    exact Complex.arg_mem_Ioc _
  rw [← Complex.log_exp him.1 him.2, Complex.exp_add, Complex.exp_log h1_ne, Complex.exp_log hn0]
  congr 1
  field_simp [hn0]
  ring

/-- Limit `(s + n + 1/2) * log (1 + s / n) → s` as `n → ∞`. -/
lemma tendsto_mul_log_one_add_div (s : ℂ) :
    Tendsto (fun n : ℕ => (s + (n : ℂ) + 1 / 2) * Complex.log (1 + s / (n : ℂ))) atTop (𝓝 s) := by
  have hdiv : Tendsto (fun n : ℕ => s / (n : ℂ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hc : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hr
      rw [Complex.ofReal_zero] at hc
      exact hc.congr fun n => by simp
    simpa [div_eq_mul_inv] using h0.const_mul s
  have hlog0 : Tendsto (fun n : ℕ => Complex.log (1 + s / (n : ℂ))) atTop (𝓝 0) := by
    have hc : ContinuousAt Complex.log 1 :=
      (Complex.hasDerivAt_log (Or.inl (by norm_num))).continuousAt
    have h1 : Tendsto (fun n : ℕ => 1 + s / (n : ℂ)) atTop (𝓝 1) := by
      simpa using hdiv.const_add 1
    have hcomp : Tendsto (fun n : ℕ => Complex.log (1 + s / (n : ℂ))) atTop (𝓝 (Complex.log 1)) :=
      hc.tendsto.comp h1
    rwa [Complex.log_one] at hcomp
  have hpart1 : Tendsto (fun n : ℕ => (s + 1 / 2) * Complex.log (1 + s / (n : ℂ))) atTop (𝓝 0) := by
    simpa using hlog0.const_mul (s + 1 / 2)
  have hpart2 : Tendsto (fun n : ℕ => (n : ℂ) * Complex.log (1 + s / (n : ℂ))) atTop (𝓝 s) := by
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hslope : Tendsto (fun z : ℂ => z⁻¹ * Complex.log (1 + z)) (𝓝[≠] 0) (𝓝 1) := by
        have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) + z) 1 0 :=
          (hasDerivAt_id (0 : ℂ)).const_add 1
        have hslit : ((1 : ℂ) + 0) ∈ slitPlane := Or.inl (by norm_num)
        have hd : HasDerivAt (fun z : ℂ => Complex.log (1 + z)) (((1 : ℂ) + 0)⁻¹ * 1) 0 :=
          (Complex.hasDerivAt_log hslit).comp 0 h1
        have hd' : HasDerivAt (fun z : ℂ => Complex.log (1 + z)) 1 0 := by
          simpa using hd
        rw [hasDerivAt_iff_tendsto_slope_zero] at hd'
        refine hd'.congr fun z => ?_
        simp [smul_eq_mul, Complex.log_one]
      have hdiv_nhds : Tendsto (fun n : ℕ => s / (n : ℂ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hdiv, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact div_ne_zero hs0 (Nat.cast_ne_zero.mpr hn.ne')
      have hcomp := (hslope.comp hdiv_nhds).const_mul s
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Function.comp_apply]
      field_simp [hs0, hn0]
  have hadd := hpart1.add hpart2
  rw [zero_add] at hadd
  refine hadd.congr fun n => by ring

/-- Complex Stirling approximation for `Γ(σ - it)` with `1 ≤ σ` and `2 ≤ t`. -/
lemma gamma_stirling {σ t : ℝ} (hσ : 1 ≤ σ) (ht : 2 ≤ t) :
    ‖Complex.Gamma ((σ : ℂ) - (t : ℂ) * I) -
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp ((((σ : ℂ) - (t : ℂ) * I) - 1 / 2) * Complex.log ((σ : ℂ) - (t : ℂ) * I) -
          ((σ : ℂ) - (t : ℂ) * I))‖ ≤
      (Real.exp 1 * Real.pi / (16 * t)) *
        ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          Complex.exp ((((σ : ℂ) - (t : ℂ) * I) - 1 / 2) * Complex.log ((σ : ℂ) - (t : ℂ) * I) -
            ((σ : ℂ) - (t : ℂ) * I))‖ := by
  set s : ℂ := (σ : ℂ) - (t : ℂ) * I
  set M : ℂ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp ((s - 1 / 2) * Complex.log s - s)
  have hs_re : 0 < s.re := by
    have : s.re = σ := by simp [s]
    linarith
  have ht_pos : 0 < t := by linarith
  let R : ℕ → ℂ := fun n => ∑ k ∈ Finset.range n,
    ∫ u : ℝ in (0 : ℝ)..1, (((u ^ 2 - u) / 2 : ℝ) : ℂ) / (s + (k : ℂ) + (u : ℂ)) ^ 2
  let Mn : ℕ → ℂ := fun n =>
    ((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp ((s - 1 / 2) * Complex.log s - (s + (n : ℂ) + 1 / 2) * Complex.log (1 + s / (n : ℂ)))
  have hMn_tendsto : Tendsto Mn atTop (𝓝 M) := by
    have hst : Tendsto (fun n : ℕ => ((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ)) atTop
        (𝓝 ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)) := by
      have hr : Tendsto (fun n : ℕ => Stirling.stirlingSeq n * Real.sqrt 2) atTop
          (𝓝 (Real.sqrt Real.pi * Real.sqrt 2)) :=
        Stirling.tendsto_stirlingSeq_sqrt_pi.mul_const (Real.sqrt 2)
      have heq : Real.sqrt Real.pi * Real.sqrt 2 = Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_mul Real.pi_pos.le, mul_comm]
      rw [heq] at hr
      exact (Complex.continuous_ofReal.tendsto _).comp hr
    have hexp : Tendsto (fun n : ℕ =>
        Complex.exp ((s - 1 / 2) * Complex.log s - (s + (n : ℂ) + 1 / 2) * Complex.log (1 + s / (n : ℂ))))
        atTop (𝓝 (Complex.exp ((s - 1 / 2) * Complex.log s - s))) :=
      (Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.sub (tendsto_mul_log_one_add_div s))
    exact hst.mul hexp
  have hseq_eq : ∀ n : ℕ, 0 < n → Complex.GammaSeq s n = Mn n * Complex.exp (-R n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hprod : ∏ k ∈ Finset.range (n + 1), (s + (k : ℂ)) =
        Complex.exp (∑ k ∈ Finset.range (n + 1), Complex.log (s + (k : ℂ))) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hre : 0 < (s + (k : ℂ)).re := by
        simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (Complex.exp_log (ne_zero_of_re_pos hre)).symm
    have hfac_real : (n.factorial : ℝ) =
        Stirling.stirlingSeq n * Real.sqrt 2 * Real.exp (((n : ℝ) + 1 / 2) * Real.log n - n) := by
      have hst : Stirling.stirlingSeq n * (Real.sqrt (2 * n) * ((n : ℝ) / Real.exp 1) ^ n) = (n.factorial : ℝ) := by
        unfold Stirling.stirlingSeq
        exact div_mul_cancel₀ _ (by positivity)
      have hexp_eq : Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n =
          Real.exp (((n : ℝ) + 1 / 2) * Real.log n - n) := by
        rw [Real.exp_sub, mul_comm ((n : ℝ) + 1 / 2), Real.exp_mul, Real.exp_log hn_pos,
          Real.rpow_add hn_pos, Real.rpow_natCast, div_pow, ← Real.exp_nat_mul, mul_one,
          Real.sqrt_eq_rpow]
        ring
      rw [← hst, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← hexp_eq]
      ring
    have hfac : ((n.factorial : ℕ) : ℂ) =
        ((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ) *
          Complex.exp (((n : ℂ) + 1 / 2) * Complex.log (n : ℂ) - (n : ℂ)) := by
      have hlog_n : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      rw [← Complex.ofReal_natCast, hfac_real, Complex.ofReal_mul, Complex.ofReal_exp, hlog_n]
      congr 2
      push_cast; ring
    have hcpow : (n : ℂ) ^ s = Complex.exp (s * Complex.log (n : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero hn0, mul_comm]
    rw [Complex.GammaSeq, hprod, hcpow, hfac, em_sum hs_re n, log_add_nat hs_re hn]
    have hcancel :
        Complex.exp (s * Complex.log (n : ℂ)) *
            (((Stirling.stirlingSeq n * Real.sqrt 2 : ℝ) : ℂ) *
              Complex.exp (((n : ℂ) + 1 / 2) * Complex.log (n : ℂ) - (n : ℂ))) /
          Complex.exp ((s + (n : ℂ) + 1 / 2) * (Complex.log (1 + s / (n : ℂ)) + Complex.log (n : ℂ)) -
            (n : ℂ) - (s - 1 / 2) * Complex.log s + R n) =
        Mn n * Complex.exp (-R n) := by
      dsimp only [Mn]
      rw [mul_left_comm, ← Complex.exp_add, mul_div_assoc, ← Complex.exp_sub,
        mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    exact hcancel
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      ‖Complex.GammaSeq s n - Mn n‖ ≤ (Real.exp 1 * Real.pi / (16 * t)) * ‖Mn n‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hseq_eq n hn]
    have hsub : Mn n * Complex.exp (-R n) - Mn n = Mn n * (Complex.exp (-R n) - 1) := by ring
    rw [hsub, norm_mul, mul_comm ‖Mn n‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hR : ‖-R n‖ ≤ Real.pi / (16 * t) := by
      rw [norm_neg]; exact rem_bound hσ ht_pos n
    have hR1 : ‖-R n‖ ≤ 1 := by
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have : Real.pi / (16 * t) ≤ 4 / 32 := by
        calc Real.pi / (16 * t) ≤ 4 / (16 * t) := div_le_div_of_nonneg_right hpi.le (by positivity)
          _ ≤ 4 / (16 * 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          _ = 4 / 32 := by norm_num
      linarith
    calc ‖Complex.exp (-R n) - 1‖ ≤ Real.exp ‖-R n‖ * ‖-R n‖ := norm_exp_sub_one_le _
      _ ≤ Real.exp 1 * (Real.pi / (16 * t)) :=
          mul_le_mul (Real.exp_le_exp.mpr hR1) hR (norm_nonneg _) (Real.exp_pos 1).le
      _ = Real.exp 1 * Real.pi / (16 * t) := by ring
  have hlhs : Tendsto (fun n : ℕ => ‖Complex.GammaSeq s n - Mn n‖) atTop (𝓝 ‖Complex.Gamma s - M‖) :=
    ((Complex.GammaSeq_tendsto_Gamma s).sub hMn_tendsto).norm
  have hrhs : Tendsto (fun n : ℕ => (Real.exp 1 * Real.pi / (16 * t)) * ‖Mn n‖) atTop
      (𝓝 ((Real.exp 1 * Real.pi / (16 * t)) * ‖M‖)) :=
    hMn_tendsto.norm.const_mul _
  exact le_of_tendsto_of_tendsto hlhs hrhs hle_ev

/-- Elementary bound `0 ≤ x - arctan x ≤ x^3 / 3` for `0 ≤ x`. -/
lemma sub_arctan_le {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 3 / 3 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => y - Real.arctan y) (u ^ 2 / (1 + u ^ 2)) u := by
    intro u _
    have h := (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
    have hval : 1 - 1 / (1 + u ^ 2) = u ^ 2 / (1 + u ^ 2) := by
      have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
      field_simp [hpos]; ring
    exact hval ▸ h
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 2 / (1 + u ^ 2)) volume 0 x := by
    apply Continuous.intervalIntegrable
    exact (continuous_pow 2).div (by fun_prop) (fun u => by positivity)
  have heq : ∫ u : ℝ in (0 : ℝ)..x, u ^ 2 / (1 + u ^ 2) = x - Real.arctan x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp
  rw [← heq]
  constructor
  · exact intervalIntegral.integral_nonneg hx fun u _ => by positivity
  · have hcube : ∫ u : ℝ in (0 : ℝ)..x, u ^ 2 = x ^ 3 / 3 := by
      rw [integral_pow]; norm_num
    rw [← hcube]
    refine intervalIntegral.integral_mono_on hx hint ((continuous_pow 2).intervalIntegrable 0 x) ?_
    intro u _
    exact div_le_self (sq_nonneg u) (by linarith [sq_nonneg u])

/-- Exact argument of `5/4 - t * I` for `t > 0`: `-π/2 + arctan (5 / (4 * t))`. -/
lemma arg_five_fourths_sub {t : ℝ} (ht : 0 < t) :
    (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I).arg = -Real.pi / 2 + Real.arctan (5 / (4 * t)) := by
  set s : ℂ := ((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I
  set α : ℝ := Real.arctan (5 / (4 * t))
  set θ : ℝ := -Real.pi / 2 + α
  have hα_pos : 0 < α := Real.arctan_pos.mpr (by positivity)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    dsimp only [θ]; constructor <;> linarith [Real.pi_pos]
  have hs_norm_pos : 0 < ‖s‖ := by
    rw [norm_pos_iff]
    exact ne_zero_of_re_pos (by simp [s])
  have hs_norm_ne : ‖s‖ ≠ 0 := hs_norm_pos.ne'
  have hnorm_sq : ‖s‖ ^ 2 = t ^ 2 * (1 + (5 / (4 * t)) ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [s]
    field_simp [ht.ne']; ring
  have hnorm_eq : ‖s‖ = t * Real.sqrt (1 + (5 / (4 * t)) ^ 2) := by
    have h1 : ‖s‖ ^ 2 = (t * Real.sqrt (1 + (5 / (4 * t)) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
    exact (sq_eq_sq₀ (norm_nonneg s) (by positivity)).mp h1
  have hcos : Real.cos θ = (5 / 4 : ℝ) / ‖s‖ := by
    have h1 : Real.cos θ = Real.sin α := by
      dsimp only [θ]; rw [show -Real.pi / 2 + α = α - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    rw [h1, Real.sin_arctan, hnorm_eq]
    have hsq_pos : 0 < Real.sqrt (1 + (5 / (4 * t)) ^ 2) := by positivity
    field_simp [ht.ne', hsq_pos.ne']
  have hsin : Real.sin θ = -t / ‖s‖ := by
    have h1 : Real.sin θ = -Real.cos α := by
      dsimp only [θ]; rw [show -Real.pi / 2 + α = α - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    rw [h1, Real.cos_arctan, hnorm_eq]
    have hsq_pos : 0 < Real.sqrt (1 + (5 / (4 * t)) ^ 2) := by positivity
    field_simp [ht.ne', hsq_pos.ne']
  have hs_eq : s = (‖s‖ : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext
    · simp only [s, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, sub_re,
        mul_zero, mul_one, sub_zero, add_zero, zero_mul]
      exact (mul_div_cancel₀ (5 / 4 : ℝ) hs_norm_ne).symm
    · simp only [s, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, sub_im,
        mul_zero, mul_one, add_zero, zero_mul, zero_add]
      rw [mul_div_cancel₀ (-t) hs_norm_ne]; ring
  rw [hs_eq]
  exact Complex.arg_mul_cos_add_sin_mul_I hs_norm_pos hθ_mem

/-- Helper: `Real.exp (3 / 2) ≤ 5`. -/
lemma exp_three_halves_le_five : Real.exp (3 / 2 : ℝ) ≤ 5 := by
  have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp 1 ^ 3 < 25 := by nlinarith [sq_nonneg (Real.exp 1)]
  have hlt2 : Real.exp (3 / 2 : ℝ) ^ 2 < 5 ^ 2 := by linarith
  nlinarith [Real.exp_pos (3 / 2)]

/-- Main theorem: Complex Stirling asymptotic for `H1`. -/
theorem main_h1 :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - (t : ℂ) * I)) * Gamma (5 / 4 - (t : ℂ) * I) *
          cos (Real.pi * (5 / 4 - (t : ℂ) * I) / 2) -
        (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I))‖ ≤
        C * t ^ (-(1 / 4) : ℝ) := by
  refine ⟨100, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set s : ℂ := ((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I
  have hs_cast : (5 / 4 : ℂ) - (t : ℂ) * I = s := by dsimp only [s]; push_cast; rfl
  set M : ℂ := ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp ((s - 1 / 2) * Complex.log s - s)
  set P : ℂ := (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I))
  have hP_norm : ‖P‖ = (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) := by
    dsimp only [P]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_exp]
    simp
  set w : ℂ := ((Real.pi * t / 2 : ℝ) : ℂ) + ((5 * Real.pi / 8 : ℝ) : ℂ) * I
  have h2cos : 2 * Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.exp w * (1 + Complex.exp (-2 * w)) := by
    rw [Complex.cos]
    have h1 : (Real.pi : ℂ) * s / 2 * I = w := by
      dsimp only [s, w]; push_cast; ring_nf; simp [I_sq]; ring
    have h2 : -((Real.pi : ℂ) * s / 2) * I = -w := by
      calc -((Real.pi : ℂ) * s / 2) * I = -((Real.pi : ℂ) * s / 2 * I) := by ring
        _ = -w := by rw [h1]
    rw [h1, h2, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    rw [mul_add, mul_one, ← Complex.exp_add]
    congr 2; ring
  set δ_re : ℝ := (1 / 2) * Real.log (1 + 25 / (16 * t ^ 2))
  set δ_im : ℝ := Real.arctan (5 / (4 * t))
  have hlog_s_re : (Complex.log s).re = Real.log t + δ_re := by
    rw [Complex.log_re]
    have hnorm_sq : ‖s‖ ^ 2 = t ^ 2 * (1 + 25 / (16 * t ^ 2)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [s]
      field_simp [ht_pos.ne']; ring
    have hnorm : ‖s‖ = t * Real.sqrt (1 + 25 / (16 * t ^ 2)) := by
      have h1 : ‖s‖ ^ 2 = (t * Real.sqrt (1 + 25 / (16 * t ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
      exact (sq_eq_sq₀ (norm_nonneg s) (by positivity)).mp h1
    rw [hnorm, Real.log_mul ht_pos.ne' (by positivity), Real.log_sqrt (by positivity)]
    dsimp only [δ_re]; ring
  have hlog_s_im : (Complex.log s).im = -Real.pi / 2 + δ_im := by
    rw [Complex.log_im]; exact arg_five_fourths_sub ht_pos
  set E : ℂ := (((3 / 4 : ℝ) * δ_re + t * (δ_im - 5 / (4 * t)) : ℝ) : ℂ) +
    (((3 / 4 : ℝ) * δ_im - t * δ_re : ℝ) : ℂ) * I
  have hM_prod :
      (2 * Real.pi : ℂ) ^ (-s) * M * Complex.exp w = P * Complex.exp E := by
    have hcpow : (2 * Real.pi : ℂ) ^ (-s) = Complex.exp (-s * (Real.log (2 * Real.pi) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast h2pi_pos.ne')]
      have : Complex.log (2 * Real.pi : ℂ) = (Real.log (2 * Real.pi) : ℂ) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log h2pi_pos.le]
      rw [this, mul_comm]
    have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
        Complex.exp (((1 / 2 : ℝ) * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2pi_pos]
      congr 1; ring
    have hP_exp : P = Complex.exp
        ((((3 / 4 : ℝ) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) -
          (((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) := by
      dsimp only [P]
      rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.rpow_def_of_pos (by positivity),
        mul_comm (Real.log (t / (2 * Real.pi))) (3 / 4 : ℝ), Complex.exp_neg, ← div_eq_mul_inv]
    dsimp only [M]
    rw [hcpow, hsqrt, hP_exp]
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hlog_div : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
      Real.log_div ht_pos.ne' h2pi_pos.ne'
    rw [hlog_div]
    have hreE : E.re = (3 / 4 : ℝ) * δ_re + t * (δ_im - 5 / (4 * t)) := by
      dsimp only [E]; rw [add_re, ofReal_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, add_zero]
    have himE : E.im = (3 / 4 : ℝ) * δ_im - t * δ_re := by
      dsimp only [E]; rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, zero_mul, add_zero]
    have hreS : s.re = 5 / 4 := by simp [s]
    have himS : s.im = -t := by simp [s]
    have hreW : w.re = Real.pi * t / 2 := by simp [w]
    have himW : w.im = 5 * Real.pi / 8 := by simp [w]
    apply Complex.ext
    · simp only [add_re, sub_re, mul_re, neg_re, add_im, sub_im, neg_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, hreE, hreS, himS, hreW, hlog_s_re, hlog_s_im,
        div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div]
      field_simp [ht_pos.ne']
      ring
    · simp only [add_im, sub_im, mul_im, neg_im, add_re, sub_re, neg_re, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, himE, hreS, himS, himW, hlog_s_re,
        hlog_s_im, div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div]
      ring
  have hδre : 0 ≤ δ_re ∧ δ_re ≤ 25 / (32 * t ^ 2) := by
    dsimp only [δ_re]
    constructor
    · exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 25 / (16 * t ^ 2) by positivity]))
    · have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 25 / (16 * t ^ 2) by positivity)
      have hring : (1 / 2 : ℝ) * (25 / (16 * t ^ 2)) = 25 / (32 * t ^ 2) := by ring
      linarith
  have hδim_sub := sub_arctan_le (show (0 : ℝ) ≤ 5 / (4 * t) by positivity)
  have hδim_pos : 0 ≤ δ_im := Real.arctan_nonneg.mpr (by positivity)
  have hδim_le : δ_im ≤ 5 / (4 * t) := by linarith [hδim_sub.1]
  have hE_re : |E.re| ≤ 2 / t ^ 2 := by
    have hre : E.re = (3 / 4 : ℝ) * δ_re + t * (δ_im - 5 / (4 * t)) := by
      dsimp only [E]; rw [add_re, ofReal_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero, add_zero]
    rw [hre, abs_le]
    have h1 : 0 ≤ (3 / 4 : ℝ) * δ_re := by linarith [hδre.1]
    have h2 : (3 / 4 : ℝ) * δ_re ≤ 75 / (128 * t ^ 2) := by
      have hr : (3 / 4 : ℝ) * (25 / (32 * t ^ 2)) = 75 / (128 * t ^ 2) := by ring
      linarith [hδre.2]
    have h3 : t * (δ_im - 5 / (4 * t)) ≤ 0 := by nlinarith [hδim_sub.1]
    have h4 : -(125 / (192 * t ^ 2)) ≤ t * (δ_im - 5 / (4 * t)) := by
      have hpow : (5 / (4 * t)) ^ 3 / 3 = 125 / (192 * t ^ 3) := by ring
      have hsub : 5 / (4 * t) - δ_im ≤ 125 / (192 * t ^ 3) := by linarith [hδim_sub.2]
      have hmul : t * (5 / (4 * t) - δ_im) ≤ t * (125 / (192 * t ^ 3)) :=
        mul_le_mul_of_nonneg_left hsub ht_pos.le
      have hsimp : t * (125 / (192 * t ^ 3)) = 125 / (192 * t ^ 2) := by field_simp [ht_pos.ne']
      linarith
    have ht2 : (0 : ℝ) < t ^ 2 := by positivity
    constructor
    · have : 125 / (192 * t ^ 2) ≤ 2 / t ^ 2 := by
        have : 125 / (192 * t ^ 2) = (125 / 192 : ℝ) / t ^ 2 := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht2.le
      linarith
    · have : 75 / (128 * t ^ 2) ≤ 2 / t ^ 2 := by
        have : 75 / (128 * t ^ 2) = (75 / 128 : ℝ) / t ^ 2 := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht2.le
      linarith
  have hE_im : |E.im| ≤ 2 / t := by
    have him : E.im = (3 / 4 : ℝ) * δ_im - t * δ_re := by
      dsimp only [E]; rw [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, zero_mul, add_zero]
    rw [him, abs_le]
    have h1 : 0 ≤ (3 / 4 : ℝ) * δ_im := by linarith
    have h2 : (3 / 4 : ℝ) * δ_im ≤ 15 / (16 * t) := by
      have hr : (3 / 4 : ℝ) * (5 / (4 * t)) = 15 / (16 * t) := by ring
      linarith
    have h3 : 0 ≤ t * δ_re := mul_nonneg ht_pos.le hδre.1
    have h4 : t * δ_re ≤ 25 / (32 * t) := by
      have hm := mul_le_mul_of_nonneg_left hδre.2 ht_pos.le
      have hs : t * (25 / (32 * t ^ 2)) = 25 / (32 * t) := by field_simp [ht_pos.ne']
      linarith
    constructor
    · have : 25 / (32 * t) ≤ 2 / t := by
        have : 25 / (32 * t) = (25 / 32 : ℝ) / t := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht_pos.le
      linarith
    · have : 15 / (16 * t) ≤ 2 / t := by
        have : 15 / (16 * t) = (15 / 16 : ℝ) / t := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) ht_pos.le
      linarith
  have hE_norm : ‖E‖ ≤ 3 / t := by
    have h1 := Complex.norm_le_abs_re_add_abs_im E
    have h2 : 2 / t ^ 2 ≤ 1 / t := by
      have : 2 / t ^ 2 = (2 / t) / t := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by rw [div_le_one ht_pos]; linarith) ht_pos.le
    have h3 : 1 / t + 2 / t = 3 / t := by ring
    linarith
  have hE_norm_le : ‖E‖ ≤ 3 / 2 := by
    have : 3 / t ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
    linarith
  have hw_norm : ‖Complex.exp (-2 * w)‖ ≤ 1 / t := by
    rw [Complex.norm_exp]
    have hre : (-2 * w).re = -(Real.pi * t) := by simp [w]; ring
    rw [hre, Real.exp_neg]
    have hge : t ≤ Real.exp (Real.pi * t) := by
      have h1 : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := by
        linarith [Real.add_one_le_exp (Real.pi * t)]
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le ht_pos hge
  have hexpE_le : Real.exp ‖E‖ ≤ 5 :=
    (Real.exp_le_exp.mpr hE_norm_le).trans exp_three_halves_le_five
  have hfac_err : ‖Complex.exp E * (1 + Complex.exp (-2 * w)) - 1‖ ≤ 20 / t := by
    have hsplit : Complex.exp E * (1 + Complex.exp (-2 * w)) - 1 =
        (Complex.exp E - 1) + Complex.exp E * Complex.exp (-2 * w) := by ring
    rw [hsplit]
    have hterm1 : ‖Complex.exp E - 1‖ ≤ 15 / t := by
      calc ‖Complex.exp E - 1‖ ≤ Real.exp ‖E‖ * ‖E‖ := norm_exp_sub_one_le E
        _ ≤ 5 * (3 / t) := mul_le_mul hexpE_le hE_norm (norm_nonneg E) (by norm_num)
        _ = 15 / t := by ring
    have hterm2 : ‖Complex.exp E * Complex.exp (-2 * w)‖ ≤ 5 / t := by
      rw [norm_mul, Complex.norm_exp]
      have hre_le : Real.exp E.re ≤ Real.exp ‖E‖ := Real.exp_le_exp.mpr (Complex.re_le_norm E)
      calc Real.exp E.re * ‖Complex.exp (-2 * w)‖
          ≤ 5 * (1 / t) := mul_le_mul (hre_le.trans hexpE_le) hw_norm (norm_nonneg _) (by norm_num)
        _ = 5 / t := by ring
    calc ‖(Complex.exp E - 1) + Complex.exp E * Complex.exp (-2 * w)‖
        ≤ ‖Complex.exp E - 1‖ + ‖Complex.exp E * Complex.exp (-2 * w)‖ := norm_add_le _ _
      _ ≤ 15 / t + 5 / t := add_le_add hterm1 hterm2
      _ = 20 / t := by ring
  have hstirl : ‖Complex.Gamma s - M‖ ≤ (Real.exp 1 * Real.pi / (16 * t)) * ‖M‖ :=
    gamma_stirling (σ := 5 / 4) (by norm_num) ht
  have hmain_split :
      2 * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * cos ((Real.pi : ℂ) * s / 2) - P =
        ((2 * Real.pi : ℂ) ^ (-s) * (Gamma s - M) * (Complex.exp w * (1 + Complex.exp (-2 * w)))) +
        P * (Complex.exp E * (1 + Complex.exp (-2 * w)) - 1) := by
    have h1 : 2 * (2 * Real.pi : ℂ) ^ (-s) * Gamma s * cos ((Real.pi : ℂ) * s / 2) =
        (2 * Real.pi : ℂ) ^ (-s) * Gamma s * (2 * cos ((Real.pi : ℂ) * s / 2)) := by ring
    rw [h1, h2cos]
    have h2 : (2 * Real.pi : ℂ) ^ (-s) * M * (Complex.exp w * (1 + Complex.exp (-2 * w))) =
        P * (Complex.exp E * (1 + Complex.exp (-2 * w))) := by
      calc (2 * Real.pi : ℂ) ^ (-s) * M * (Complex.exp w * (1 + Complex.exp (-2 * w)))
          = ((2 * Real.pi : ℂ) ^ (-s) * M * Complex.exp w) * (1 + Complex.exp (-2 * w)) := by ring
        _ = (P * Complex.exp E) * (1 + Complex.exp (-2 * w)) := by rw [hM_prod]
        _ = P * (Complex.exp E * (1 + Complex.exp (-2 * w))) := by ring
    linear_combination h2
  have hnorm_M_prod : ‖(2 * Real.pi : ℂ) ^ (-s)‖ * ‖M‖ * ‖Complex.exp w‖ ≤ 5 * ‖P‖ := by
    have h := congrArg norm hM_prod
    simp only [norm_mul] at h
    rw [h, mul_comm ‖P‖]
    have hexp_le : ‖Complex.exp E‖ ≤ 5 := by
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp.mpr (Complex.re_le_norm E)).trans hexpE_le
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg P)
  have h1plus_le : ‖1 + Complex.exp (-2 * w)‖ ≤ 2 := by
    calc ‖1 + Complex.exp (-2 * w)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * w)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / t := by simpa using hw_norm
      _ ≤ 2 := by
        have : 1 / t ≤ 1 := by rw [div_le_one ht_pos]; linarith
        linarith
  have hpartA :
      ‖(2 * Real.pi : ℂ) ^ (-s) * (Gamma s - M) * (Complex.exp w * (1 + Complex.exp (-2 * w)))‖ ≤
        (10 / t) * ‖P‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    have hcoeff : Real.exp 1 * Real.pi / (16 * t) ≤ 1 / t := by
      have he := Real.exp_one_lt_d9
      have hpi := Real.pi_lt_four
      have hnum : Real.exp 1 * Real.pi ≤ 16 := by nlinarith [Real.exp_pos 1, Real.pi_pos]
      have : Real.exp 1 * Real.pi / (16 * t) = (Real.exp 1 * Real.pi / 16) / t := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) ht_pos.le
    calc ‖(2 * Real.pi : ℂ) ^ (-s)‖ * ‖Gamma s - M‖ * (‖Complex.exp w‖ * ‖1 + Complex.exp (-2 * w)‖)
        ≤ ‖(2 * Real.pi : ℂ) ^ (-s)‖ * ((1 / t) * ‖M‖) * (‖Complex.exp w‖ * 2) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (hstirl.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg M))) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left h1plus_le (norm_nonneg _))
            (by positivity) (by positivity)
      _ = (2 / t) * (‖(2 * Real.pi : ℂ) ^ (-s)‖ * ‖M‖ * ‖Complex.exp w‖) := by ring
      _ ≤ (2 / t) * (5 * ‖P‖) := mul_le_mul_of_nonneg_left hnorm_M_prod (by positivity)
      _ = (10 / t) * ‖P‖ := by ring
  have hpartB : ‖P * (Complex.exp E * (1 + Complex.exp (-2 * w)) - 1)‖ ≤ (20 / t) * ‖P‖ := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hfac_err (norm_nonneg P)
  have hP_le : ‖P‖ / t ≤ t ^ (-(1 / 4) : ℝ) := by
    rw [hP_norm]
    have hdiv_le : (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) ≤ t ^ (3 / 4 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact div_le_self ht_pos.le hge1
    calc (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t
        ≤ t ^ (3 / 4 : ℝ) / t := div_le_div_of_nonneg_right hdiv_le ht_pos.le
      _ = t ^ (-(1 / 4) : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one t]
        rw [← Real.rpow_sub ht_pos]
        norm_num
  rw [hs_cast, hmain_split]
  calc ‖(2 * Real.pi : ℂ) ^ (-s) * (Gamma s - M) * (Complex.exp w * (1 + Complex.exp (-2 * w))) +
          P * (Complex.exp E * (1 + Complex.exp (-2 * w)) - 1)‖
      ≤ (10 / t) * ‖P‖ + (20 / t) * ‖P‖ := (norm_add_le _ _).trans (add_le_add hpartA hpartB)
    _ = 30 * (‖P‖ / t) := by ring
    _ ≤ 30 * t ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_left hP_le (by norm_num)
    _ ≤ 100 * t ^ (-(1 / 4) : ℝ) := by
      have : (0 : ℝ) ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg ht_pos.le _
      linarith

end
end StirlingH1


private theorem rollup_child_1 : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1.H1 :=
  StirlingH1.main_h1
end RollupPart1

-- From proofs/arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H2.lean
section RollupPart2
open Complex Filter Asymptotics Topology MeasureTheory intervalIntegral

namespace StationaryH2
noncomputable section

/-! ### Part 1: Fresnel integral bounds via complex Gaussian + integration by parts -/

lemma fresnel_ibp (b : ℂ) (hb_re : 0 ≤ b.re) (hb_norm : 1 ≤ ‖b‖)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ‖∫ w in a..c, Complex.exp (-b * (w : ℂ) ^ 2)‖ ≤ 1 / a := by
  have hb0 : b ≠ 0 := by
    intro h; rw [h, norm_zero] at hb_norm; linarith
  have hmem : ∀ w ∈ Set.uIcc a c, 0 < w := by
    intro w hw; rw [Set.uIcc_of_le hac] at hw; linarith [hw.1]
  have hf_deriv : ∀ w ∈ Set.uIcc a c,
      HasDerivAt (fun x : ℝ => -(1 : ℂ) / (2 * b * (x : ℂ)))
        ((1 : ℂ) / (2 * b * (w : ℂ) ^ 2)) w := by
    intro w hw
    have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmem w hw).ne'
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 w := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => 2 * b * (x : ℂ)) (2 * b) w := by
      simpa using h1.const_mul (2 * b)
    have h3 : HasDerivAt (fun x : ℝ => (2 * b * (x : ℂ))⁻¹)
        (-(2 * b) / (2 * b * (w : ℂ)) ^ 2) w :=
      h2.inv (mul_ne_zero (mul_ne_zero two_ne_zero hb0) hw0)
    have h4 : HasDerivAt (fun x : ℝ => -(1 : ℂ) * (2 * b * (x : ℂ))⁻¹)
        (-(1 : ℂ) * (-(2 * b) / (2 * b * (w : ℂ)) ^ 2)) w := h3.const_mul (-(1 : ℂ))
    convert h4 using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hb0, hw0]
  have hg_deriv : ∀ w ∈ Set.uIcc a c,
      HasDerivAt (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2))
        (-2 * b * (w : ℂ) * Complex.exp (-b * (w : ℂ) ^ 2)) w := by
    intro w _
    have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * (w : ℂ)) w := by
      simpa [pow_one] using (hasDerivAt_pow 2 (w : ℂ)).comp_ofReal
    have h3 : HasDerivAt (fun x : ℝ => -b * (x : ℂ) ^ 2) (-b * (2 * (w : ℂ))) w :=
      h2.const_mul (-b)
    have h4 : HasDerivAt (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2))
        (Complex.exp (-b * (w : ℂ) ^ 2) * (-b * (2 * (w : ℂ)))) w :=
      (Complex.hasDerivAt_exp _).comp w h3
    convert h4 using 1
    ring
  have hf'_int : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / (2 * b * (x : ℂ) ^ 2)) volume a c := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmem x hx).ne'
    exact ((continuousAt_const.div
      ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2)))
      (mul_ne_zero (mul_ne_zero two_ne_zero hb0) (pow_ne_zero 2 hx0)))).continuousWithinAt
  have hg'_int : IntervalIntegrable
      (fun x : ℝ => -2 * b * (x : ℂ) * Complex.exp (-b * (x : ℂ) ^ 2)) volume a c := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hg_deriv hf'_int hg'_int
  have hlhs : ∫ w in a..c, Complex.exp (-b * (w : ℂ) ^ 2) =
      ∫ w in a..c, (-(1 : ℂ) / (2 * b * (w : ℂ))) *
        (-2 * b * (w : ℂ) * Complex.exp (-b * (w : ℂ) ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro w hw
    have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmem w hw).ne'
    field_simp [hb0, hw0]
  rw [hlhs, hibp]
  have hexp_le : ∀ w : ℝ, ‖Complex.exp (-b * (w : ℂ) ^ 2)‖ ≤ 1 := by
    intro w
    rw [Complex.norm_exp]
    have hre : (-b * (w : ℂ) ^ 2).re = -b.re * w ^ 2 := by
      simp [mul_re, sq, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
  have hc_pos : 0 < c := lt_of_lt_of_le ha hac
  have hbd_c : ‖-(1 : ℂ) / (2 * b * (c : ℂ)) * Complex.exp (-b * (c : ℂ) ^ 2)‖ ≤ 1 / (2 * c) := by
    rw [norm_mul, norm_div, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    calc 1 / (2 * ‖b‖ * c) * ‖Complex.exp (-b * (c : ℂ) ^ 2)‖
        ≤ 1 / (2 * ‖b‖ * c) * 1 := by gcongr; exact hexp_le c
      _ = 1 / (2 * ‖b‖ * c) := mul_one _
      _ ≤ 1 / (2 * 1 * c) := by gcongr
      _ = 1 / (2 * c) := by ring
  have hbd_a : ‖-(1 : ℂ) / (2 * b * (a : ℂ)) * Complex.exp (-b * (a : ℂ) ^ 2)‖ ≤ 1 / (2 * a) := by
    rw [norm_mul, norm_div, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg ha.le]
    calc 1 / (2 * ‖b‖ * a) * ‖Complex.exp (-b * (a : ℂ) ^ 2)‖
        ≤ 1 / (2 * ‖b‖ * a) * 1 := by gcongr; exact hexp_le a
      _ = 1 / (2 * ‖b‖ * a) := mul_one _
      _ ≤ 1 / (2 * 1 * a) := by gcongr
      _ = 1 / (2 * a) := by ring
  have hint_le : ‖∫ w in a..c, (1 : ℂ) / (2 * b * (w : ℂ) ^ 2) * Complex.exp (-b * (w : ℂ) ^ 2)‖ ≤
      1 / (2 * a) - 1 / (2 * c) := by
    have hnorm : ‖∫ w in a..c, (1 : ℂ) / (2 * b * (w : ℂ) ^ 2) * Complex.exp (-b * (w : ℂ) ^ 2)‖ ≤
        ∫ w in a..c, 1 / (2 * w ^ 2) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le hac ?_ ?_)
      · filter_upwards with w hw
        have hw0 : 0 < w := lt_trans ha hw.1
        rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg hw0.le]
        calc 1 / (2 * ‖b‖ * w ^ 2) * ‖Complex.exp (-b * (w : ℂ) ^ 2)‖
            ≤ 1 / (2 * ‖b‖ * w ^ 2) * 1 := by gcongr; exact hexp_le w
          _ = 1 / (2 * ‖b‖ * w ^ 2) := mul_one _
          _ ≤ 1 / (2 * 1 * w ^ 2) := by gcongr
          _ = 1 / (2 * w ^ 2) := by ring
      · apply ContinuousOn.intervalIntegrable
        intro x hx
        have hx0 : 0 < x := hmem x hx
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx0.ne'))).continuousWithinAt
    have heval : ∫ w in a..c, (1 : ℝ) / (2 * w ^ 2) = 1 / (2 * a) - 1 / (2 * c) := by
      have hd : ∀ w ∈ Set.uIcc a c,
          HasDerivAt (fun x : ℝ => -(1 : ℝ) / (2 * x)) (1 / (2 * w ^ 2)) w := by
        intro w hw
        have hw0 : w ≠ 0 := (hmem w hw).ne'
        have h1 : HasDerivAt (fun x : ℝ => (2 * x)⁻¹) (-(2 * 1) / (2 * w) ^ 2) w :=
          ((hasDerivAt_id w).const_mul (2 : ℝ)).inv (mul_ne_zero two_ne_zero hw0)
        have h2 : HasDerivAt (fun x : ℝ => -(1 : ℝ) * (2 * x)⁻¹)
            (-(1 : ℝ) * (-(2 * 1) / (2 * w) ^ 2)) w := h1.const_mul (-(1 : ℝ))
        have hfun : (fun x : ℝ => -(1 : ℝ) / (2 * x)) = fun x : ℝ => -(1 : ℝ) * (2 * x)⁻¹ := by
          funext x; rw [div_eq_mul_inv]
        rw [hfun]
        convert h2 using 1
        field_simp [hw0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · ring
      · apply ContinuousOn.intervalIntegrable
        intro x hx
        have hx0 : 0 < x := hmem x hx
        exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx0.ne'))).continuousWithinAt
    linarith
  calc ‖-(1 : ℂ) / (2 * b * (c : ℂ)) * Complex.exp (-b * (c : ℂ) ^ 2) -
          -(1 : ℂ) / (2 * b * (a : ℂ)) * Complex.exp (-b * (a : ℂ) ^ 2) -
          ∫ w in a..c, (1 : ℂ) / (2 * b * (w : ℂ) ^ 2) * Complex.exp (-b * (w : ℂ) ^ 2)‖
      ≤ ‖-(1 : ℂ) / (2 * b * (c : ℂ)) * Complex.exp (-b * (c : ℂ) ^ 2) -
          -(1 : ℂ) / (2 * b * (a : ℂ)) * Complex.exp (-b * (a : ℂ) ^ 2)‖ +
        ‖∫ w in a..c, (1 : ℂ) / (2 * b * (w : ℂ) ^ 2) * Complex.exp (-b * (w : ℂ) ^ 2)‖ :=
        norm_sub_le _ _
    _ ≤ ‖-(1 : ℂ) / (2 * b * (c : ℂ)) * Complex.exp (-b * (c : ℂ) ^ 2)‖ +
        ‖-(1 : ℂ) / (2 * b * (a : ℂ)) * Complex.exp (-b * (a : ℂ) ^ 2)‖ +
        ‖∫ w in a..c, (1 : ℂ) / (2 * b * (w : ℂ) ^ 2) * Complex.exp (-b * (w : ℂ) ^ 2)‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ 1 / (2 * c) + 1 / (2 * a) + (1 / (2 * a) - 1 / (2 * c)) := by linarith
    _ = 1 / a := by ring

lemma fresnel_tail_nonneg {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    ‖∫ w in a..c, Complex.exp (-I * (w : ℂ) ^ 2)‖ ≤ 4 / (1 + a) := by
  have hb_re : 0 ≤ (I : ℂ).re := by simp
  have hb_norm : 1 ≤ ‖(I : ℂ)‖ := by simp
  have hnorm1 : ∀ w : ℝ, ‖Complex.exp (-I * (w : ℂ) ^ 2)‖ = 1 := by
    intro w; rw [Complex.norm_exp]; simp [mul_re, sq]
  by_cases h1 : 1 ≤ a
  · have h := fresnel_ibp I hb_re hb_norm (by linarith) hac
    have hle : 1 / a ≤ 4 / (1 + a) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    exact h.trans hle
  · push Not at h1
    by_cases hc1 : c ≤ 1
    · have h : ‖∫ w in a..c, Complex.exp (-I * (w : ℂ) ^ 2)‖ ≤ c - a := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := c)
          (f := fun w : ℝ => Complex.exp (-I * (w : ℂ) ^ 2)) (fun w _ => (hnorm1 w).le)
        rw [abs_of_nonneg (by linarith), one_mul] at this
        exact this
      have hle : c - a ≤ 4 / (1 + a) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      exact h.trans hle
    · push Not at hc1
      have hsplit : ∫ w in a..c, Complex.exp (-I * (w : ℂ) ^ 2) =
          (∫ w in a..1, Complex.exp (-I * (w : ℂ) ^ 2)) +
          (∫ w in (1 : ℝ)..c, Complex.exp (-I * (w : ℂ) ^ 2)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
      rw [hsplit]
      have hleft : ‖∫ w in a..1, Complex.exp (-I * (w : ℂ) ^ 2)‖ ≤ 1 := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := 1)
          (f := fun w : ℝ => Complex.exp (-I * (w : ℂ) ^ 2)) (fun w _ => (hnorm1 w).le)
        rw [abs_of_nonneg (by linarith), one_mul] at this
        linarith
      have hright : ‖∫ w in (1 : ℝ)..c, Complex.exp (-I * (w : ℂ) ^ 2)‖ ≤ 1 := by
        simpa using fresnel_ibp I hb_re hb_norm zero_lt_one hc1.le
      calc ‖(∫ w in a..1, Complex.exp (-I * (w : ℂ) ^ 2)) +
              ∫ w in (1 : ℝ)..c, Complex.exp (-I * (w : ℂ) ^ 2)‖
          ≤ ‖∫ w in a..1, Complex.exp (-I * (w : ℂ) ^ 2)‖ +
            ‖∫ w in (1 : ℝ)..c, Complex.exp (-I * (w : ℂ) ^ 2)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by linarith
        _ ≤ 4 / (1 + a) := by rw [le_div_iff₀ (by linarith)]; linarith

lemma fresnel_tail_nonpos {a c : ℝ} (hac : a ≤ c) (hc : c ≤ 0) :
    ‖∫ w in a..c, Complex.exp (-I * (w : ℂ) ^ 2)‖ ≤ 4 / (1 + |c|) := by
  have heq : ∫ w in a..c, Complex.exp (-I * (w : ℂ) ^ 2) =
      ∫ w in (-c)..(-a), Complex.exp (-I * (w : ℂ) ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (a := a) (b := c)
      (f := fun w : ℝ => Complex.exp (-I * (w : ℂ) ^ 2))
    simpa [neg_sq] using h
  rw [heq, abs_of_nonpos hc]
  exact fresnel_tail_nonneg (by linarith) (by linarith)

lemma cpow_pi_div_I :
    ((Real.pi : ℂ) / I) ^ (1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * I) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (Real.pi : ℂ) / I = (Real.pi : ℂ) * (-I) := by
    rw [div_eq_mul_inv, inv_I]
  rw [h1, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne') (neg_ne_zero.mpr I_ne_zero))]
  have hlog : Complex.log ((Real.pi : ℂ) * (-I)) = (Real.log Real.pi : ℂ) - (Real.pi / 2 : ℂ) * I := by
    apply Complex.ext
    · rw [Complex.log_re, norm_mul, norm_neg, norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hpi.le]
      simp
    · rw [Complex.log_im]
      have harg : Complex.arg ((Real.pi : ℂ) * (-I)) = -(Real.pi / 2) := by
        rw [Complex.arg_real_mul (-I) hpi, Complex.arg_neg_I]
      rw [harg]
      simp [sub_im, mul_im, div_ofNat_re, div_ofNat_im]
  rw [hlog]
  have hsqrt : (Real.sqrt Real.pi : ℂ) = Complex.exp ((1 / 2 : ℂ) * (Real.log Real.pi : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpi, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hsqrt, ← Complex.exp_add]
  congr 1; ring

lemma fresnel_symm_bound {R : ℝ} (hR : 1 ≤ R) :
    ‖(∫ w in (-R)..R, Complex.exp (-I * (w : ℂ) ^ 2)) -
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * I)‖ ≤ 2 / R := by
  have hR_pos : 0 < R := by linarith
  -- First prove for every η > 0: ‖∫_{-R}^R exp(-(η+I)*w^2) - (π/(η+I))^(1/2)‖ ≤ 2/R
  have hη_bound : ∀ η : ℝ, 0 < η →
      ‖(∫ w in (-R)..R, Complex.exp (-((η : ℂ) + I) * (w : ℂ) ^ 2)) -
        ((Real.pi : ℂ) / ((η : ℂ) + I)) ^ (1 / 2 : ℂ)‖ ≤ 2 / R := by
    intro η hη
    set b : ℂ := (η : ℂ) + I
    have hb_re : 0 < b.re := by simp [b, hη]
    have hb_norm : 1 ≤ ‖b‖ := by
      have : 1 ≤ b.im := by simp [b]
      exact this.trans (Complex.abs_im_le_norm b |>.trans' (le_abs_self _))
    have hgauss := integral_gaussian_complex hb_re
    rw [← hgauss]
    have hint_all : Integrable (fun w : ℝ => Complex.exp (-b * (w : ℂ) ^ 2)) volume :=
      integrable_cexp_neg_mul_sq hb_re
    have htend : Tendsto (fun M : ℝ => ∫ w in (-M)..M, Complex.exp (-b * (w : ℂ) ^ 2))
        atTop (𝓝 (∫ w : ℝ, Complex.exp (-b * (w : ℂ) ^ 2))) :=
      intervalIntegral_tendsto_integral hint_all tendsto_neg_atTop_atBot tendsto_id
    have hev : ∀ᶠ M : ℝ in atTop,
        ‖(∫ w in (-R)..R, Complex.exp (-b * (w : ℂ) ^ 2)) -
          (∫ w in (-M)..M, Complex.exp (-b * (w : ℂ) ^ 2))‖ ≤ 2 / R := by
      filter_upwards [eventually_ge_atTop R] with M hM
      have hc : Continuous (fun w : ℝ => Complex.exp (-b * (w : ℂ) ^ 2)) := by fun_prop
      have h1 : ∫ w in (-M)..M, Complex.exp (-b * (w : ℂ) ^ 2) =
          (∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2)) +
          (∫ w in (-R)..R, Complex.exp (-b * (w : ℂ) ^ 2)) +
          (∫ w in R..M, Complex.exp (-b * (w : ℂ) ^ 2)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
      rw [h1]
      have hsub : (∫ w in (-R)..R, Complex.exp (-b * (w : ℂ) ^ 2)) -
          ((∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2)) +
            (∫ w in (-R)..R, Complex.exp (-b * (w : ℂ) ^ 2)) +
            (∫ w in R..M, Complex.exp (-b * (w : ℂ) ^ 2))) =
          -(∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2)) -
            (∫ w in R..M, Complex.exp (-b * (w : ℂ) ^ 2)) := by ring
      rw [hsub]
      have hright := fresnel_ibp b hb_re.le hb_norm hR_pos hM
      have hleft : ‖∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2)‖ ≤ 1 / R := by
        have heq : ∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2) =
            ∫ w in R..M, Complex.exp (-b * (w : ℂ) ^ 2) := by
          have h := intervalIntegral.integral_comp_neg (a := -M) (b := -R)
            (f := fun w : ℝ => Complex.exp (-b * (w : ℂ) ^ 2))
          simpa [neg_sq] using h
        rw [heq]; exact hright
      calc ‖-(∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2)) -
              ∫ w in R..M, Complex.exp (-b * (w : ℂ) ^ 2)‖
          ≤ ‖-(∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2))‖ +
            ‖∫ w in R..M, Complex.exp (-b * (w : ℂ) ^ 2)‖ := norm_sub_le _ _
        _ = ‖∫ w in (-M)..(-R), Complex.exp (-b * (w : ℂ) ^ 2)‖ +
            ‖∫ w in R..M, Complex.exp (-b * (w : ℂ) ^ 2)‖ := by rw [norm_neg]
        _ ≤ 1 / R + 1 / R := by linarith
        _ = 2 / R := by ring
    exact le_of_tendsto (tendsto_const_nhds.sub htend).norm hev
  -- Now let η → 0⁺
  rw [← cpow_pi_div_I]
  have htend_int : Tendsto (fun η : ℝ => ∫ w in (-R)..R, Complex.exp (-((η : ℂ) + I) * (w : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ w in (-R)..R, Complex.exp (-I * (w : ℂ) ^ 2))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < ε / (2 * R * R ^ 2 + 1) by positivity))] with η hη0 hη_small
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hdiff_le : ∀ w ∈ Set.uIcc (-R) R,
        ‖Complex.exp (-((η : ℂ) + I) * (w : ℂ) ^ 2) - Complex.exp (-I * (w : ℂ) ^ 2)‖ ≤ η * R ^ 2 := by
      intro w hw
      rw [Set.uIcc_of_le (by linarith)] at hw
      have hfac : Complex.exp (-((η : ℂ) + I) * (w : ℂ) ^ 2) - Complex.exp (-I * (w : ℂ) ^ 2) =
          Complex.exp (-I * (w : ℂ) ^ 2) * (Complex.exp (-(η : ℂ) * (w : ℂ) ^ 2) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; ring
      rw [hfac, norm_mul]
      have h1 : ‖Complex.exp (-I * (w : ℂ) ^ 2)‖ = 1 := by
        rw [Complex.norm_exp]; simp [mul_re, sq]
      rw [h1, one_mul]
      have h2 : Complex.exp (-(η : ℂ) * (w : ℂ) ^ 2) - 1 = ((Real.exp (-(η * w ^ 2)) - 1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]
        congr 2; push_cast; ring
      rw [h2, Complex.norm_real, Real.norm_eq_abs]
      have hle0 : -(η * w ^ 2) ≤ 0 := by nlinarith [sq_nonneg w, Set.mem_Ioi.mp hη0]
      have hexp1 : Real.exp (-(η * w ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr hle0
      have hexp2 : 1 - η * w ^ 2 ≤ Real.exp (-(η * w ^ 2)) := by
        linarith [Real.add_one_le_exp (-(η * w ^ 2))]
      rw [abs_of_nonpos (by linarith)]
      have hw2 : w ^ 2 ≤ R ^ 2 := by nlinarith [hw.1, hw.2]
      nlinarith [Set.mem_Ioi.mp hη0]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := η * R ^ 2) (a := -R) (b := R)
      (fun w hw => hdiff_le w (Set.uIoc_subset_uIcc hw))
    rw [show R - -R = 2 * R by ring, abs_of_nonneg (by positivity)] at hbd
    have hsmall : η < ε / (2 * R * R ^ 2 + 1) := hη_small
    have hpos : 0 < 2 * R * R ^ 2 + 1 := by positivity
    rw [lt_div_iff₀ hpos] at hsmall
    nlinarith [Set.mem_Ioi.mp hη0]
  have htend_rhs : Tendsto (fun η : ℝ => ((Real.pi : ℂ) / ((η : ℂ) + I)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((Real.pi : ℂ) / I) ^ (1 / 2 : ℂ))) := by
    have hdiv : Tendsto (fun η : ℝ => (Real.pi : ℂ) / ((η : ℂ) + I))
        (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi : ℂ) / I)) := by
      have h0 : Tendsto (fun η : ℝ => (η : ℂ) + I) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℂ) + I)) :=
        ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds)
      rw [zero_add] at h0
      exact tendsto_const_nhds.div h0 I_ne_zero
    have hslit : (Real.pi : ℂ) / I ∈ Complex.slitPlane := by
      right
      rw [div_eq_mul_inv, inv_I]
      simp [Real.pi_pos.ne']
    have hcont : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) ((Real.pi : ℂ) / I) := by
      have hne : (Real.pi : ℂ) / I ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero
      have h1 : ContinuousAt (fun z : ℂ => Complex.exp (Complex.log z * (1 / 2 : ℂ))) ((Real.pi : ℂ) / I) :=
        Complex.continuous_exp.continuousAt.comp (((Complex.hasDerivAt_log hslit).continuousAt).mul continuousAt_const)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hne] with z hz
      exact (Complex.cpow_def_of_ne_zero hz (1 / 2 : ℂ)).symm
    exact hcont.tendsto.comp hdiv
  have hlim := (htend_int.sub htend_rhs).norm
  exact le_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with η hη; exact hη_bound η hη)

lemma fresnel_straddle {A C : ℝ} (hA : A ≤ 0) (hC : 0 ≤ C) :
    ‖(∫ w in A..C, Complex.exp (-I * (w : ℂ) ^ 2)) -
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * I)‖ ≤
      4 / (1 + |A|) + 4 / (1 + C) := by
  set L := (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * I)
  have hforR : ∀ R : ℝ, max 1 (max (-A) C) ≤ R →
      ‖(∫ w in A..C, Complex.exp (-I * (w : ℂ) ^ 2)) - L‖ ≤
        2 / R + 4 / (1 + |A|) + 4 / (1 + C) := by
    intro R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hRA : -R ≤ A := by linarith [(le_max_left (-A) C).trans ((le_max_right 1 _).trans hR)]
    have hRC : C ≤ R := (le_max_right (-A) C).trans ((le_max_right 1 _).trans hR)
    have hc : Continuous (fun w : ℝ => Complex.exp (-I * (w : ℂ) ^ 2)) := by fun_prop
    have hsplit : ∫ w in (-R)..R, Complex.exp (-I * (w : ℂ) ^ 2) =
        (∫ w in (-R)..A, Complex.exp (-I * (w : ℂ) ^ 2)) +
        (∫ w in A..C, Complex.exp (-I * (w : ℂ) ^ 2)) +
        (∫ w in C..R, Complex.exp (-I * (w : ℂ) ^ 2)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have heq : (∫ w in A..C, Complex.exp (-I * (w : ℂ) ^ 2)) - L =
        ((∫ w in (-R)..R, Complex.exp (-I * (w : ℂ) ^ 2)) - L) -
        (∫ w in (-R)..A, Complex.exp (-I * (w : ℂ) ^ 2)) -
        (∫ w in C..R, Complex.exp (-I * (w : ℂ) ^ 2)) := by
      rw [hsplit]; ring
    rw [heq]
    have h1 := fresnel_symm_bound hR1
    have h2 := fresnel_tail_nonpos hRA hA
    have h3 := fresnel_tail_nonneg hC hRC
    calc ‖((∫ w in (-R)..R, Complex.exp (-I * (w : ℂ) ^ 2)) - L) -
            (∫ w in (-R)..A, Complex.exp (-I * (w : ℂ) ^ 2)) -
            (∫ w in C..R, Complex.exp (-I * (w : ℂ) ^ 2))‖
        ≤ ‖((∫ w in (-R)..R, Complex.exp (-I * (w : ℂ) ^ 2)) - L) -
            (∫ w in (-R)..A, Complex.exp (-I * (w : ℂ) ^ 2))‖ +
          ‖∫ w in C..R, Complex.exp (-I * (w : ℂ) ^ 2)‖ := norm_sub_le _ _
      _ ≤ ‖(∫ w in (-R)..R, Complex.exp (-I * (w : ℂ) ^ 2)) - L‖ +
          ‖∫ w in (-R)..A, Complex.exp (-I * (w : ℂ) ^ 2)‖ +
          ‖∫ w in C..R, Complex.exp (-I * (w : ℂ) ^ 2)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 / R + 4 / (1 + |A|) + 4 / (1 + C) := by linarith
  have htend : Tendsto (fun R : ℝ => 2 / R + 4 / (1 + |A|) + 4 / (1 + C)) atTop
      (𝓝 (0 + 4 / (1 + |A|) + 4 / (1 + C))) := by
    exact ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).add tendsto_const_nhds
  rw [zero_add] at htend
  exact ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop (max 1 (max (-A) C))] with R hR; exact hforR R hR)


/-! ### Part 2: Far-region integration by parts -/

def phi (n : ℕ) (t : ℝ) : ℝ := t * Real.log (t / (2 * Real.pi * n)) - t

def amp (m n : ℕ) (t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (Real.log (t / (2 * Real.pi))) ^ m

lemma log_div_two_pi_abs_le {t b : ℝ} (ht : 2 ≤ t) (htb : t ≤ b) :
    |Real.log (t / (2 * Real.pi))| ≤ 2 + Real.log b := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_gt1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have ht_pos : 0 < t := by linarith
  have hb_pos : 0 < b := by linarith
  have hupper : Real.log (t / (2 * Real.pi)) ≤ Real.log b := by
    apply Real.log_le_log (by positivity)
    calc t / (2 * Real.pi) ≤ t / 1 := div_le_div_of_nonneg_left ht_pos.le zero_lt_one h2pi_gt1
      _ = t := div_one t
      _ ≤ b := htb
  have hlower : -(2 + Real.log b) ≤ Real.log (t / (2 * Real.pi)) := by
    have hlogb_nonneg : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
    have hpi_lt : Real.pi < Real.exp 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have he2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      linarith [Real.pi_lt_four]
    have h1 : Real.exp (-2) ≤ t / (2 * Real.pi) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 2) h2pi_pos]
      -- need 2 * pi ≤ t * exp 2, since pi < exp 2 and 2 ≤ t
      nlinarith [Real.exp_pos 2]
    have h2 : (-2 : ℝ) ≤ Real.log (t / (2 * Real.pi)) := by
      rw [← Real.log_exp (-2)]
      exact Real.log_le_log (Real.exp_pos _) h1
    linarith
  exact abs_le.mpr ⟨hlower, by linarith⟩

lemma hasDerivAt_phi {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phi n) (Real.log (t / (2 * Real.pi * n))) t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc_pos : (0 : ℝ) < 2 * Real.pi * n := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x / (2 * Real.pi * n)) (1 / (2 * Real.pi * n)) t :=
    (hasDerivAt_id t).div_const (2 * Real.pi * n)
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi * n)))
      ((1 / (2 * Real.pi * n)) / (t / (2 * Real.pi * n))) t :=
    h1.log (by positivity)
  have h3 : HasDerivAt (fun x : ℝ => x * Real.log (x / (2 * Real.pi * n)) - x)
      (1 * Real.log (t / (2 * Real.pi * n)) + t * ((1 / (2 * Real.pi * n)) / (t / (2 * Real.pi * n))) - 1) t :=
    ((hasDerivAt_id t).mul h2).sub (hasDerivAt_id t)
  unfold phi
  convert h3 using 1
  field_simp [ht.ne', hc_pos.ne']
  ring

lemma hasDerivAt_amp (m n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (amp m n)
      ((n : ℝ) ^ (-(5 / 4) : ℝ) * (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t *
        (3 / 4 * (Real.log (t / (2 * Real.pi))) ^ m +
          (m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1))) t := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv_pos : 0 < t / (2 * Real.pi) := by positivity
  have hdiv : HasDerivAt (fun x : ℝ => x / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
    (hasDerivAt_id t).div_const (2 * Real.pi)
  have hrpow : HasDerivAt (fun x : ℝ => (x / (2 * Real.pi)) ^ (3 / 4 : ℝ))
      ((3 / 4 : ℝ) * (t / (2 * Real.pi)) ^ (3 / 4 - 1 : ℝ) * (1 / (2 * Real.pi))) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl hdiv_pos.ne')).comp t hdiv
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) (1 / t) t := by
    convert hdiv.log hdiv_pos.ne' using 1
    field_simp [ht.ne', h2pi_pos.ne']
  have hlogp : HasDerivAt (fun x : ℝ => (Real.log (x / (2 * Real.pi))) ^ m)
      ((m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1) * (1 / t)) t := by
    simpa [Function.comp_def] using (hasDerivAt_pow m (Real.log (t / (2 * Real.pi)))).comp t hlog
  have hmul : HasDerivAt (fun x : ℝ =>
        (x / (2 * Real.pi)) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) *
          (Real.log (x / (2 * Real.pi))) ^ m)
      (((3 / 4 : ℝ) * (t / (2 * Real.pi)) ^ (3 / 4 - 1 : ℝ) * (1 / (2 * Real.pi)) *
          (n : ℝ) ^ (-(5 / 4) : ℝ)) * (Real.log (t / (2 * Real.pi))) ^ m +
        ((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ)) *
          ((m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1) * (1 / t))) t :=
    (hrpow.mul_const _).mul hlogp
  unfold amp
  convert hmul using 1
  have hrpow_eq : (t / (2 * Real.pi)) ^ (3 / 4 - 1 : ℝ) * (1 / (2 * Real.pi)) =
      (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t := by
    rw [Real.rpow_sub hdiv_pos, Real.rpow_one]
    field_simp [ht.ne', h2pi_pos.ne']
  calc (n : ℝ) ^ (-(5 / 4) : ℝ) * (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t *
          (3 / 4 * Real.log (t / (2 * Real.pi)) ^ m +
            ↑m * Real.log (t / (2 * Real.pi)) ^ (m - 1))
      = 3 / 4 * ((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t) * (n : ℝ) ^ (-(5 / 4) : ℝ) *
          Real.log (t / (2 * Real.pi)) ^ m +
        (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) *
          (↑m * Real.log (t / (2 * Real.pi)) ^ (m - 1) * (1 / t)) := by ring
    _ = 3 / 4 * (t / (2 * Real.pi)) ^ (3 / 4 - 1 : ℝ) * (1 / (2 * Real.pi)) *
          (n : ℝ) ^ (-(5 / 4) : ℝ) * Real.log (t / (2 * Real.pi)) ^ m +
        (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) *
          (↑m * Real.log (t / (2 * Real.pi)) ^ (m - 1) * (1 / t)) := by rw [← hrpow_eq]; ring

lemma far_ibp (m n : ℕ) (hn : 1 ≤ n) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hphi' : ∀ t ∈ Set.uIcc a b, Real.log 2 ≤ |Real.log (t / (2 * Real.pi * n))|) :
    ‖∫ t in a..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ ≤
      ((2 + 4 / 3 * (3 / 4 + (m : ℝ))) / Real.log 2 + 4 / 3 / (Real.log 2) ^ 2) *
        (n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ge1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ t ∈ Set.uIcc a b, 2 ≤ t ∧ t ≤ b := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht; exact ⟨by linarith [ht.1], ht.2⟩
  have hphi'_ne : ∀ t ∈ Set.uIcc a b, Real.log (t / (2 * Real.pi * n)) ≠ 0 := by
    intro t ht h0
    have := hphi' t ht
    rw [h0, abs_zero] at this
    linarith
  set amp' : ℝ → ℝ := fun t =>
    (n : ℝ) ^ (-(5 / 4) : ℝ) * (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t *
      (3 / 4 * (Real.log (t / (2 * Real.pi))) ^ m +
        (m : ℝ) * (Real.log (t / (2 * Real.pi))) ^ (m - 1))
  set u : ℝ → ℂ := fun t => I * ((amp m n t / Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ)
  set u' : ℝ → ℂ := fun t =>
    I * (((amp' t * Real.log (t / (2 * Real.pi * n)) - amp m n t * (1 / t)) /
      (Real.log (t / (2 * Real.pi * n))) ^ 2 : ℝ) : ℂ)
  have hu_deriv : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [(hmem t ht).1]
    have hlog_deriv : HasDerivAt (fun x : ℝ => Real.log (x / (2 * Real.pi * n))) (1 / t) t := by
      have hc : (0 : ℝ) < 2 * Real.pi * n := by positivity
      have hdiv : HasDerivAt (fun x : ℝ => x / (2 * Real.pi * n)) (1 / (2 * Real.pi * n)) t :=
        (hasDerivAt_id t).div_const (2 * Real.pi * n)
      convert hdiv.log (by positivity) using 1
      field_simp [ht_pos.ne', hc.ne']
    have hq := (hasDerivAt_amp m n ht_pos).div hlog_deriv (hphi'_ne t ht)
    exact (hq.ofReal_comp).const_mul I
  have hv_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Complex.exp (-((phi n x : ℝ) : ℂ) * I))
        ((-((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) * I) *
          Complex.exp (-((phi n t : ℝ) : ℂ) * I)) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [(hmem t ht).1]
    have h1 : HasDerivAt (fun x : ℝ => -((phi n x : ℝ) : ℂ) * I)
        (-((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) * I) t := by
      simpa using (((hasDerivAt_phi hn ht_pos).ofReal_comp).neg).mul_const I
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-((phi n x : ℝ) : ℂ) * I))
        (Complex.exp (-((phi n t : ℝ) : ℂ) * I) * (-((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) * I)) t :=
      (Complex.hasDerivAt_exp _).comp t h1
    convert h2 using 1
    ring
  have hu'_int : IntervalIntegrable u' volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht_pos : 0 < t := by linarith [(hmem t ht).1]
    have hc : (0 : ℝ) < 2 * Real.pi * n := by positivity
    have hcont_amp : ContinuousAt (amp m n) t := (hasDerivAt_amp m n ht_pos).continuousAt
    have hcont_log1 : ContinuousAt (fun x : ℝ => Real.log (x / (2 * Real.pi))) t :=
      (continuousAt_id.div_const _).log (by positivity)
    have hcont_log2 : ContinuousAt (fun x : ℝ => Real.log (x / (2 * Real.pi * n))) t :=
      (continuousAt_id.div_const _).log (by positivity)
    have hcont_amp' : ContinuousAt amp' t := by
      have h1 : ContinuousAt (fun x : ℝ => (x / (2 * Real.pi)) ^ (3 / 4 : ℝ)) t :=
        (continuousAt_id.div_const _).rpow continuousAt_const (Or.inl (by positivity))
      exact (((continuousAt_const.mul h1).div continuousAt_id ht_pos.ne').mul
        ((continuousAt_const.mul (hcont_log1.pow m)).add (continuousAt_const.mul (hcont_log1.pow (m - 1)))))
    have hreal : ContinuousAt (fun x : ℝ =>
        (amp' x * Real.log (x / (2 * Real.pi * n)) - amp m n x * (1 / x)) /
          (Real.log (x / (2 * Real.pi * n))) ^ 2) t :=
      ((hcont_amp'.mul hcont_log2).sub (hcont_amp.mul (continuousAt_const.div continuousAt_id ht_pos.ne'))).div
        (hcont_log2.pow 2) (pow_ne_zero 2 (hphi'_ne t ht))
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hreal)).continuousWithinAt
  have hv'_int : IntervalIntegrable (fun t : ℝ =>
      (-((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) * I) *
        Complex.exp (-((phi n t : ℝ) : ℂ) * I)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht_pos : 0 < t := by linarith [(hmem t ht).1]
    have hc : (0 : ℝ) < 2 * Real.pi * n := by positivity
    have hcont_log2 : ContinuousAt (fun x : ℝ => Real.log (x / (2 * Real.pi * n))) t :=
      (continuousAt_id.div_const _).log (by positivity)
    have hcont_phi : ContinuousAt (phi n) t := (hasDerivAt_phi hn ht_pos).continuousAt
    exact ((((Complex.continuous_ofReal.continuousAt.comp hcont_log2).neg).mul continuousAt_const).mul
      (Complex.continuous_exp.continuousAt.comp
        (((Complex.continuous_ofReal.continuousAt.comp hcont_phi).neg).mul continuousAt_const))).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hlhs : ∫ t in a..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I) =
      ∫ t in a..b, u t * ((-((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) * I) *
        Complex.exp (-((phi n t : ℝ) : ℂ) * I)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hne : ((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hphi'_ne t ht)
    simp only [u, Complex.ofReal_div]
    have hII : (I : ℂ) * (-((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) * I) =
        ((Real.log (t / (2 * Real.pi * n)) : ℝ) : ℂ) := by
      calc I * (-↑(Real.log (t / (2 * Real.pi * n))) * I)
          = -(I * I) * ↑(Real.log (t / (2 * Real.pi * n))) := by ring
        _ = ↑(Real.log (t / (2 * Real.pi * n))) := by rw [I_mul_I]; ring
    calc (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)
        = (amp m n t : ℂ) / ↑(Real.log (t / (2 * Real.pi * n))) *
            ↑(Real.log (t / (2 * Real.pi * n))) * Complex.exp (-((phi n t : ℝ) : ℂ) * I) := by
          rw [div_mul_cancel₀ _ hne]
      _ = (amp m n t : ℂ) / ↑(Real.log (t / (2 * Real.pi * n))) *
            (I * (-↑(Real.log (t / (2 * Real.pi * n))) * I)) *
            Complex.exp (-((phi n t : ℝ) : ℂ) * I) := by rw [hII]
      _ = I * ((amp m n t : ℂ) / ↑(Real.log (t / (2 * Real.pi * n)))) *
            (-↑(Real.log (t / (2 * Real.pi * n))) * I *
              Complex.exp (-((phi n t : ℝ) : ℂ) * I)) := by ring
  rw [hlhs, hibp]
  have hexp1 : ∀ t : ℝ, ‖Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ = 1 := by
    intro t; rw [Complex.norm_exp]; simp
  have hL : 1 ≤ 2 + Real.log b := by
    have : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
    linarith
  have hamp_le : ∀ t ∈ Set.uIcc a b,
      |amp m n t| ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m := by
    intro t ht
    obtain ⟨ht2, htb⟩ := hmem t ht
    have ht_pos : 0 < t := by linarith
    simp only [amp, abs_mul, abs_pow]
    have h1 : |(t / (2 * Real.pi)) ^ (3 / 4 : ℝ)| ≤ t ^ (3 / 4 : ℝ) := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow (by positivity)
        (by calc t / (2 * Real.pi) ≤ t / 1 := div_le_div_of_nonneg_left ht_pos.le zero_lt_one h2pi_ge1
              _ = t := div_one t) (by norm_num)
    have h2 : |(n : ℝ) ^ (-(5 / 4) : ℝ)| = (n : ℝ) ^ (-(5 / 4) : ℝ) :=
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)
    have h3 : |Real.log (t / (2 * Real.pi))| ^ m ≤ (2 + Real.log b) ^ m :=
      pow_le_pow_left₀ (abs_nonneg _) (log_div_two_pi_abs_le ht2 htb) m
    rw [h2]
    calc |(t / (2 * Real.pi)) ^ (3 / 4 : ℝ)| * (n : ℝ) ^ (-(5 / 4) : ℝ) * |Real.log (t / (2 * Real.pi))| ^ m
        ≤ t ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log b) ^ m := by gcongr
      _ = (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m := by ring
  have hamp'_le : ∀ t ∈ Set.uIcc a b,
      |amp' t| ≤ (3 / 4 + (m : ℝ)) * (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) * (2 + Real.log b) ^ m := by
    intro t ht
    obtain ⟨ht2, htb⟩ := hmem t ht
    have ht_pos : 0 < t := by linarith
    simp only [amp', abs_mul, abs_div]
    have h1 : |(t / (2 * Real.pi)) ^ (3 / 4 : ℝ)| / |t| ≤ t ^ (-(1 / 4) : ℝ) := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _), abs_of_pos ht_pos]
      have hle : (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) ≤ t ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (by calc t / (2 * Real.pi) ≤ t / 1 := div_le_div_of_nonneg_left ht_pos.le zero_lt_one h2pi_ge1
                _ = t := div_one t) (by norm_num)
      calc (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) / t ≤ t ^ (3 / 4 : ℝ) / t := by gcongr
        _ = t ^ (3 / 4 - 1 : ℝ) := by rw [Real.rpow_sub ht_pos, Real.rpow_one]
        _ = t ^ (-(1 / 4) : ℝ) := by norm_num
    have h2 : |(n : ℝ) ^ (-(5 / 4) : ℝ)| = (n : ℝ) ^ (-(5 / 4) : ℝ) :=
      abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)
    have h3 : |3 / 4 * Real.log (t / (2 * Real.pi)) ^ m +
        (m : ℝ) * Real.log (t / (2 * Real.pi)) ^ (m - 1)| ≤
        (3 / 4 + (m : ℝ)) * (2 + Real.log b) ^ m := by
      have ha1 : |Real.log (t / (2 * Real.pi))| ^ m ≤ (2 + Real.log b) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) (log_div_two_pi_abs_le ht2 htb) m
      have ha2 : |Real.log (t / (2 * Real.pi))| ^ (m - 1) ≤ (2 + Real.log b) ^ m := by
        calc |Real.log (t / (2 * Real.pi))| ^ (m - 1)
            ≤ (2 + Real.log b) ^ (m - 1) :=
              pow_le_pow_left₀ (abs_nonneg _) (log_div_two_pi_abs_le ht2 htb) (m - 1)
          _ ≤ (2 + Real.log b) ^ m := pow_le_pow_right₀ hL (Nat.sub_le m 1)
      calc |3 / 4 * Real.log (t / (2 * Real.pi)) ^ m +
              (m : ℝ) * Real.log (t / (2 * Real.pi)) ^ (m - 1)|
          ≤ |3 / 4 * Real.log (t / (2 * Real.pi)) ^ m| +
            |(m : ℝ) * Real.log (t / (2 * Real.pi)) ^ (m - 1)| := abs_add_le _ _
        _ = 3 / 4 * |Real.log (t / (2 * Real.pi))| ^ m +
            (m : ℝ) * |Real.log (t / (2 * Real.pi))| ^ (m - 1) := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
        _ ≤ 3 / 4 * (2 + Real.log b) ^ m + (m : ℝ) * (2 + Real.log b) ^ m := by gcongr
        _ = (3 / 4 + (m : ℝ)) * (2 + Real.log b) ^ m := by ring
    rw [h2, mul_div_assoc]
    calc (n : ℝ) ^ (-(5 / 4) : ℝ) * (|(t / (2 * Real.pi)) ^ (3 / 4 : ℝ)| / |t|) *
            |3 / 4 * Real.log (t / (2 * Real.pi)) ^ m +
              (m : ℝ) * Real.log (t / (2 * Real.pi)) ^ (m - 1)|
        ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) * ((3 / 4 + (m : ℝ)) * (2 + Real.log b) ^ m) := by gcongr
      _ = (3 / 4 + (m : ℝ)) * (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) * (2 + Real.log b) ^ m := by ring
  have hbd_u : ∀ t ∈ Set.uIcc a b,
      ‖u t * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ ≤
        (1 / Real.log 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m := by
    intro t ht
    obtain ⟨ht2, htb⟩ := hmem t ht
    rw [norm_mul, hexp1, mul_one]
    simp only [u, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have hpow : t ^ (3 / 4 : ℝ) ≤ b ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by linarith) htb (by norm_num)
    calc |amp m n t| / |Real.log (t / (2 * Real.pi * n))|
        ≤ ((n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m) / Real.log 2 := by
          gcongr; exact hamp_le t ht; exact hphi' t ht
      _ ≤ ((n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m) / Real.log 2 := by gcongr
      _ = (1 / Real.log 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m := by ring
  set K_int : ℝ := ((3 / 4 + (m : ℝ)) / Real.log 2 + 1 / (Real.log 2) ^ 2) *
      (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log b) ^ m
  have hint_le : ‖∫ t in a..b, u' t * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ ≤
      K_int * (4 / 3 * b ^ (3 / 4 : ℝ)) := by
    have hnorm : ‖∫ t in a..b, u' t * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ ≤
        ∫ t in a..b, K_int * t ^ (-(1 / 4) : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ ?_
      · filter_upwards with t ht
        have ht_u : t ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab]; exact ⟨ht.1.le, ht.2⟩
        have ht_pos : 0 < t := by linarith [(hmem t ht_u).1]
        rw [norm_mul, hexp1, mul_one]
        simp only [u', norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsplit : (amp' t * Real.log (t / (2 * Real.pi * n)) - amp m n t * (1 / t)) /
            (Real.log (t / (2 * Real.pi * n))) ^ 2 =
            amp' t / Real.log (t / (2 * Real.pi * n)) -
              (amp m n t / t) / (Real.log (t / (2 * Real.pi * n))) ^ 2 := by
          field_simp [hphi'_ne t ht_u, ht_pos.ne']
        rw [hsplit]
        have h1 : |amp' t / Real.log (t / (2 * Real.pi * n))| ≤
            ((3 / 4 + (m : ℝ)) / Real.log 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log b) ^ m *
              t ^ (-(1 / 4) : ℝ) := by
          rw [abs_div]
          calc |amp' t| / |Real.log (t / (2 * Real.pi * n))|
              ≤ ((3 / 4 + (m : ℝ)) * (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) * (2 + Real.log b) ^ m) /
                  Real.log 2 := by gcongr; exact hamp'_le t ht_u; exact hphi' t ht_u
            _ = ((3 / 4 + (m : ℝ)) / Real.log 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log b) ^ m *
                  t ^ (-(1 / 4) : ℝ) := by ring
        have h2 : |(amp m n t / t) / (Real.log (t / (2 * Real.pi * n))) ^ 2| ≤
            (1 / (Real.log 2) ^ 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log b) ^ m *
              t ^ (-(1 / 4) : ℝ) := by
          rw [abs_div, abs_div, abs_pow, abs_of_pos ht_pos]
          have hdivt : |amp m n t| / t ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) * (2 + Real.log b) ^ m := by
            calc |amp m n t| / t
                ≤ ((n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m) / t := by
                  gcongr; exact hamp_le t ht_u
              _ = (n : ℝ) ^ (-(5 / 4) : ℝ) * (t ^ (3 / 4 : ℝ) / t) * (2 + Real.log b) ^ m := by ring
              _ = (n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) * (2 + Real.log b) ^ m := by
                  rw [show t ^ (3 / 4 : ℝ) / t = t ^ (-(1 / 4) : ℝ) by
                    rw [show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub ht_pos, Real.rpow_one]]
          have hsq : (Real.log 2) ^ 2 ≤ |Real.log (t / (2 * Real.pi * n))| ^ 2 :=
            pow_le_pow_left₀ hlog2.le (hphi' t ht_u) 2
          calc |amp m n t| / t / |Real.log (t / (2 * Real.pi * n))| ^ 2
              ≤ ((n : ℝ) ^ (-(5 / 4) : ℝ) * t ^ (-(1 / 4) : ℝ) * (2 + Real.log b) ^ m) / (Real.log 2) ^ 2 := by
                gcongr
            _ = (1 / (Real.log 2) ^ 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log b) ^ m *
                  t ^ (-(1 / 4) : ℝ) := by ring
        calc |amp' t / Real.log (t / (2 * Real.pi * n)) -
                (amp m n t / t) / (Real.log (t / (2 * Real.pi * n))) ^ 2|
            ≤ |amp' t / Real.log (t / (2 * Real.pi * n))| +
              |(amp m n t / t) / (Real.log (t / (2 * Real.pi * n))) ^ 2| := abs_sub _ _
          _ ≤ K_int * t ^ (-(1 / 4) : ℝ) := by simp only [K_int]; linarith
      · apply ContinuousOn.intervalIntegrable
        intro t ht
        have ht_pos : 0 < t := by linarith [(hmem t ht).1]
        exact (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl ht_pos.ne'))).continuousWithinAt
    have heval : ∫ t in a..b, K_int * t ^ (-(1 / 4) : ℝ) ≤ K_int * (4 / 3 * b ^ (3 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_const_mul]
      have hK_nn : 0 ≤ K_int := by positivity
      have hint_rpow : ∫ t in a..b, t ^ (-(1 / 4) : ℝ) = (b ^ (3 / 4 : ℝ) - a ^ (3 / 4 : ℝ)) / (3 / 4) := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4)))]
        norm_num
      rw [hint_rpow]
      have ha_nn : 0 ≤ a ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hle : (b ^ (3 / 4 : ℝ) - a ^ (3 / 4 : ℝ)) / (3 / 4) ≤ 4 / 3 * b ^ (3 / 4 : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left hle hK_nn
    exact hnorm.trans heval
  have hba := hbd_u b (Set.right_mem_uIcc)
  have haa := hbd_u a (Set.left_mem_uIcc)
  calc ‖u b * Complex.exp (-((phi n b : ℝ) : ℂ) * I) -
          u a * Complex.exp (-((phi n a : ℝ) : ℂ) * I) -
          ∫ t in a..b, u' t * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖
      ≤ ‖u b * Complex.exp (-((phi n b : ℝ) : ℂ) * I) -
          u a * Complex.exp (-((phi n a : ℝ) : ℂ) * I)‖ +
        ‖∫ t in a..b, u' t * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
    _ ≤ ‖u b * Complex.exp (-((phi n b : ℝ) : ℂ) * I)‖ +
        ‖u a * Complex.exp (-((phi n a : ℝ) : ℂ) * I)‖ +
        ‖∫ t in a..b, u' t * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (1 / Real.log 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m +
        (1 / Real.log 2) * (n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m +
        K_int * (4 / 3 * b ^ (3 / 4 : ℝ)) := by linarith
    _ = ((2 + 4 / 3 * (3 / 4 + (m : ℝ))) / Real.log 2 + 4 / 3 / (Real.log 2) ^ 2) *
          (n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m := by
      simp only [K_int]; ring


/-! ### Part 3: Elementary phase/Morse lemmas and general oscillatory cutout IBP -/

def psi (x : ℝ) : ℝ := x * Real.log x - x + 1

lemma hasDerivAt_psi {x : ℝ} (hx : 0 < x) : HasDerivAt psi (Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t - t + 1) (1 * Real.log x + x * x⁻¹ - 1) x :=
    (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id x)).add_const (1 : ℝ)
  exact h1.congr_deriv (by field_simp [hx.ne']; ring)

lemma log_abs_bounds {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |x - 1| / 2 ≤ |Real.log x| ∧ |Real.log x| ≤ 2 * |x - 1| := by
  rcases eq_or_ne x 1 with rfl | hne
  · simp
  · have hpos : ∀ t ∈ Set.Icc (min 1 x) (max 1 x), 0 < t := by
      intro t ht
      have hmin : 1 / 2 ≤ min 1 x := le_min (by norm_num) hx1
      linarith [ht.1]
    have hlt : min 1 x < max 1 x := by
      rcases lt_or_gt_of_ne hne with h | h
      · simp [min_eq_right h.le, max_eq_left h.le, h]
      · simp [min_eq_left h.le, max_eq_right h.le, h]
    have hcont : ContinuousOn Real.log (Set.Icc (min 1 x) (max 1 x)) :=
      fun t ht => (Real.continuousAt_log (hpos t ht).ne').continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo (min 1 x) (max 1 x), HasDerivAt Real.log t⁻¹ t :=
      fun t ht => Real.hasDerivAt_log (hpos t (Set.Ioo_subset_Icc_self ht)).ne'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t => t⁻¹) hlt hcont hderiv
    have hc1 : 1 / 2 ≤ c := by
      have : 1 / 2 ≤ min 1 x := le_min (by norm_num) hx1
      linarith [hc.1]
    have hc2 : c ≤ 2 := by
      have : max 1 x ≤ 2 := max_le (by norm_num) hx2
      linarith [hc.2]
    have hc_pos : 0 < c := by linarith
    have heq : |Real.log x| = |x - 1| / c := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_right h.le, max_eq_left h.le, Real.log_one] at hslope
        have h1 : -Real.log x = (1 - x) / c := by
          have hsub : 1 - x ≠ 0 := by linarith
          field_simp [hsub, hc_pos.ne'] at hslope ⊢
          linarith
        have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos (by linarith) h.le
        rw [abs_of_nonpos hlog_neg, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
        rw [show -(x - 1) = 1 - x by ring]
        exact h1
      · rw [min_eq_left h.le, max_eq_right h.le, Real.log_one] at hslope
        have h1 : Real.log x = (x - 1) / c := by
          have hsub : x - 1 ≠ 0 := by linarith
          field_simp [hsub, hc_pos.ne'] at hslope ⊢
          linarith
        have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg h.le
        rw [abs_of_nonneg hlog_pos, abs_of_nonneg (by linarith : 0 ≤ x - 1)]
        exact h1
    rw [heq]
    constructor
    · exact div_le_div_of_nonneg_left (abs_nonneg _) hc_pos hc2
    · calc |x - 1| / c ≤ |x - 1| / (1 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hc1
        _ = 2 * |x - 1| := by ring

lemma hasDerivAt_sub_one_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s - 1) ^ k) ((k : ℝ) * (t - 1) ^ (k - 1)) t := by
  have h := (hasDerivAt_pow k (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)
  simpa [Function.comp_def] using h

lemma hasDerivAt_one_sub_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s) ^ k) (-((k : ℝ) * (1 - t) ^ (k - 1))) t := by
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    have h0 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (0 - 1) t := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    exact h0.congr_deriv (by ring)
  have h : HasDerivAt (fun s : ℝ => (1 - s) ^ k) ((k : ℝ) * (1 - t) ^ (k - 1) * (-1)) t := by
    simpa [Function.comp_def] using (hasDerivAt_pow k (1 - t)).comp t hsub
  exact h.congr_deriv (by ring)

lemma log_sub_le_sq {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |Real.log x - (x - 1)| ≤ (x - 1) ^ 2 := by
  have h1 : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun s => Real.log s - (s - 1)) (t⁻¹ - 1) t := by
    intro t ht
    have ht_pos : 0 < t := by
      rcases le_total 1 x with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.1]
    exact (Real.hasDerivAt_log ht_pos.ne').sub ((hasDerivAt_id t).sub_const 1)
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹ - 1) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht_pos : 0 < t := by
      rcases le_total 1 x with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.1]
    exact ((continuousAt_id.inv₀ ht_pos.ne').sub continuousAt_const).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hint
  simp only [Real.log_one, sub_self, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ Set.uIoc (1 : ℝ) x, ‖t⁻¹ - 1‖ ≤ 2 * |t - 1| := by
    intro t ht
    have ht1 : 1 / 2 ≤ t := by
      rcases le_total 1 x with h | h
      · rw [Set.uIoc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIoc_of_ge h] at ht; linarith [ht.1]
    have ht_pos : 0 < t := by linarith
    rw [Real.norm_eq_abs, show t⁻¹ - 1 = -(t - 1) / t by field_simp [ht_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos ht_pos]
    calc |t - 1| / t ≤ |t - 1| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) ht1
      _ = 2 * |t - 1| := by ring
  rcases le_total 1 x with h | h
  · have hle : |∫ t in (1 : ℝ)..x, (t⁻¹ - 1)| ≤ ∫ t in (1 : ℝ)..x, 2 * (t - 1) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with t ht
      have htu : t ∈ Set.uIoc (1 : ℝ) x := by rw [Set.uIoc_of_le h]; exact ht
      simpa [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - 1)] using hbound t htu
    have heval : ∫ t in (1 : ℝ)..x, 2 * (t - 1) = (x - 1) ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun s => (s - 1) ^ 2) (2 * (t - 1)) t := by
        intro t _; simpa using hasDerivAt_sub_one_pow 2 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    linarith
  · rw [intervalIntegral.integral_symm x 1, abs_neg]
    have hle : |∫ t in x..(1 : ℝ), (t⁻¹ - 1)| ≤ ∫ t in x..(1 : ℝ), 2 * (1 - t) := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with t ht
      have htu : t ∈ Set.uIoc (1 : ℝ) x := by rw [Set.uIoc_of_ge h]; exact ht
      have hneg : |t - 1| = 1 - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
      simpa [hneg] using hbound t htu
    have heval : ∫ t in x..(1 : ℝ), 2 * (1 - t) = (x - 1) ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc x (1 : ℝ), HasDerivAt (fun s => -((1 - s) ^ 2)) (2 * (1 - t)) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => -((1 - s) ^ 2)) (-(-(2 * (1 - t) ^ (2 - 1)))) t :=
          (hasDerivAt_one_sub_pow 2 t).neg
        exact h0.congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    linarith

lemma psi_bounds {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    (x - 1) ^ 2 / 4 ≤ psi x ∧ psi x ≤ (x - 1) ^ 2 := by
  have hd : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt psi (Real.log t) t := by
    intro t ht
    have ht_pos : 0 < t := by
      rcases le_total 1 x with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.1]
    exact hasDerivAt_psi ht_pos
  have hint : IntervalIntegrable Real.log volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht_pos : 0 < t := by
      rcases le_total 1 x with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.1]
    exact (Real.continuousAt_log ht_pos.ne').continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hpsi1 : psi 1 = 0 := by simp [psi]
  rw [hpsi1, sub_zero] at hftc
  rw [← hftc]
  rcases le_total 1 x with h | h
  · have h1 : ∫ t in (1 : ℝ)..x, (t - 1) / 2 ≤ ∫ t in (1 : ℝ)..x, Real.log t := by
      refine intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _) hint ?_
      intro t ht
      have hlb := (log_abs_bounds (x := t) (by linarith [ht.1]) (by linarith [ht.2])).1
      rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - 1), abs_of_nonneg (Real.log_nonneg ht.1)] at hlb
      exact hlb
    have h2 : ∫ t in (1 : ℝ)..x, Real.log t ≤ ∫ t in (1 : ℝ)..x, 2 * (t - 1) := by
      refine intervalIntegral.integral_mono_on h hint (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro t ht
      have hub := (log_abs_bounds (x := t) (by linarith [ht.1]) (by linarith [ht.2])).2
      rw [abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - 1), abs_of_nonneg (Real.log_nonneg ht.1)] at hub
      exact hub
    have hev1 : ∫ t in (1 : ℝ)..x, (t - 1) / 2 = (x - 1) ^ 2 / 4 := by
      have h' : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun s => (s - 1) ^ 2 / 4) ((t - 1) / 2) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => (s - 1) ^ 2 / 4) ((2 : ℝ) * (t - 1) ^ (2 - 1) / 4) t :=
          (hasDerivAt_sub_one_pow 2 t).div_const 4
        exact h0.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have hev2 : ∫ t in (1 : ℝ)..x, 2 * (t - 1) = (x - 1) ^ 2 := by
      have h' : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun s => (s - 1) ^ 2) (2 * (t - 1)) t := by
        intro t _; simpa using hasDerivAt_sub_one_pow 2 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    exact ⟨by linarith, by linarith⟩
  · rw [intervalIntegral.integral_symm x 1, ← intervalIntegral.integral_neg]
    have hint_neg : IntervalIntegrable (fun t => -Real.log t) volume x 1 := hint.symm.neg
    have h1 : ∫ t in x..(1 : ℝ), (1 - t) / 2 ≤ ∫ t in x..(1 : ℝ), -Real.log t := by
      refine intervalIntegral.integral_mono_on h (Continuous.intervalIntegrable (by fun_prop) _ _) hint_neg ?_
      intro t ht
      have hlb := (log_abs_bounds (x := t) (by linarith [ht.1]) (by linarith [ht.2])).1
      rw [abs_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0),
        abs_of_nonpos (Real.log_nonpos (by linarith [ht.1]) ht.2)] at hlb
      linarith
    have h2 : ∫ t in x..(1 : ℝ), -Real.log t ≤ ∫ t in x..(1 : ℝ), 2 * (1 - t) := by
      refine intervalIntegral.integral_mono_on h hint_neg (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro t ht
      have hub := (log_abs_bounds (x := t) (by linarith [ht.1]) (by linarith [ht.2])).2
      rw [abs_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0),
        abs_of_nonpos (Real.log_nonpos (by linarith [ht.1]) ht.2)] at hub
      linarith
    have hev1 : ∫ t in x..(1 : ℝ), (1 - t) / 2 = (x - 1) ^ 2 / 4 := by
      have h' : ∀ t ∈ Set.uIcc x (1 : ℝ), HasDerivAt (fun s => -((1 - s) ^ 2 / 4)) ((1 - t) / 2) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => -((1 - s) ^ 2 / 4)) (-(-((2 : ℝ) * (1 - t) ^ (2 - 1)) / 4)) t :=
          ((hasDerivAt_one_sub_pow 2 t).div_const 4).neg
        exact h0.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    have hev2 : ∫ t in x..(1 : ℝ), 2 * (1 - t) = (x - 1) ^ 2 := by
      have h' : ∀ t ∈ Set.uIcc x (1 : ℝ), HasDerivAt (fun s => -((1 - s) ^ 2)) (2 * (1 - t)) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => -((1 - s) ^ 2)) (-(-(2 * (1 - t) ^ (2 - 1)))) t :=
          (hasDerivAt_one_sub_pow 2 t).neg
        exact h0.congr_deriv (by norm_num)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    exact ⟨by linarith, by linarith⟩

lemma two_psi_sub_log_sq_le {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |2 * psi x - (Real.log x) ^ 2| ≤ 3 * |x - 1| ^ 3 := by
  have hd : ∀ t ∈ Set.uIcc (1 : ℝ) x,
      HasDerivAt (fun s => 2 * psi s - (Real.log s) ^ 2) (2 * (t - 1) * Real.log t / t) t := by
    intro t ht
    have ht_pos : 0 < t := by
      rcases le_total 1 x with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.1]
    have h1 := (hasDerivAt_psi ht_pos).const_mul 2
    have h2 : HasDerivAt (fun s => (Real.log s) ^ 2) (2 * Real.log t ^ 1 * t⁻¹) t := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (Real.log t)).comp t (Real.hasDerivAt_log ht_pos.ne')
    have h3 : HasDerivAt (fun s : ℝ => 2 * psi s - (Real.log s) ^ 2)
        (2 * Real.log t - 2 * Real.log t ^ 1 * t⁻¹) t := h1.sub h2
    exact h3.congr_deriv (by field_simp [ht_pos.ne'])
  have hint : IntervalIntegrable (fun t : ℝ => 2 * (t - 1) * Real.log t / t) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht_pos : 0 < t := by
      rcases le_total 1 x with h | h
      · rw [Set.uIcc_of_le h] at ht; linarith [ht.1]
      · rw [Set.uIcc_of_ge h] at ht; linarith [ht.1]
    exact (((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
      (Real.continuousAt_log ht_pos.ne')).div continuousAt_id ht_pos.ne').continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have hval1 : 2 * psi 1 - (Real.log 1) ^ 2 = 0 := by simp [psi]
  rw [hval1, sub_zero] at hftc
  rw [← hftc]
  have hbd : ∀ t ∈ Set.uIoc (1 : ℝ) x, ‖2 * (t - 1) * Real.log t / t‖ ≤ 8 * (t - 1) ^ 2 := by
    intro t ht
    have ht1 : 1 / 2 ≤ t ∧ t ≤ 2 := by
      rcases le_total 1 x with h | h
      · rw [Set.uIoc_of_le h] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [Set.uIoc_of_ge h] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht_pos : 0 < t := by linarith [ht1.1]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hlog := (log_abs_bounds ht1.1 ht1.2).2
    calc 2 * |t - 1| * |Real.log t| / t
        ≤ 2 * |t - 1| * (2 * |t - 1|) / (1 / 2) := by
          gcongr; exact ht1.1
      _ = 8 * |t - 1| ^ 2 := by ring
      _ = 8 * (t - 1) ^ 2 := by rw [sq_abs]
  rcases le_total 1 x with h | h
  · have hle : |∫ t in (1 : ℝ)..x, 2 * (t - 1) * Real.log t / t| ≤ ∫ t in (1 : ℝ)..x, 8 * (t - 1) ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with t ht
      exact hbd t (by rw [Set.uIoc_of_le h]; exact ht)
    have hev : ∫ t in (1 : ℝ)..x, 8 * (t - 1) ^ 2 = 8 / 3 * (x - 1) ^ 3 := by
      have h' : ∀ t ∈ Set.uIcc (1 : ℝ) x, HasDerivAt (fun s => 8 / 3 * (s - 1) ^ 3) (8 * (t - 1) ^ 2) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => 8 / 3 * (s - 1) ^ 3) (8 / 3 * ((3 : ℝ) * (t - 1) ^ (3 - 1))) t :=
          (hasDerivAt_sub_one_pow 3 t).const_mul (8 / 3 : ℝ)
        exact h0.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    rw [abs_of_nonneg (by linarith : 0 ≤ x - 1)]
    have : 0 ≤ (x - 1) ^ 3 := pow_nonneg (by linarith) 3
    linarith
  · rw [intervalIntegral.integral_symm x 1, abs_neg]
    have hle : |∫ t in x..(1 : ℝ), 2 * (t - 1) * Real.log t / t| ≤ ∫ t in x..(1 : ℝ), 8 * (1 - t) ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le h ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with t ht
      have := hbd t (by rw [Set.uIoc_of_ge h]; exact ht)
      simpa [show (t - 1) ^ 2 = (1 - t) ^ 2 by ring] using this
    have hev : ∫ t in x..(1 : ℝ), 8 * (1 - t) ^ 2 = 8 / 3 * (1 - x) ^ 3 := by
      have h' : ∀ t ∈ Set.uIcc x (1 : ℝ), HasDerivAt (fun s => -(8 / 3 * (1 - s) ^ 3)) (8 * (1 - t) ^ 2) t := by
        intro t _
        have h0 : HasDerivAt (fun s : ℝ => -(8 / 3 * (1 - s) ^ 3))
            (-(8 / 3 * -((3 : ℝ) * (1 - t) ^ (3 - 1)))) t :=
          ((hasDerivAt_one_sub_pow 3 t).const_mul (8 / 3 : ℝ)).neg
        exact h0.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' (Continuous.intervalIntegrable (by fun_prop) _ _)]
      ring
    rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    have : 0 ≤ (1 - x) ^ 3 := pow_nonneg (by linarith) 3
    have hneg : -(x - 1) = 1 - x := by ring
    rw [hneg]; linarith

def u_map (x : ℝ) : ℝ := if x < 1 then -Real.sqrt (2 * psi x) else Real.sqrt (2 * psi x)

def u_deriv (x : ℝ) : ℝ := if x = 1 then 1 else Real.log x / u_map x

lemma u_map_sq {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) : (u_map x) ^ 2 = 2 * psi x := by
  have hnn : 0 ≤ 2 * psi x := by linarith [(psi_bounds hx1 hx2).1, sq_nonneg (x - 1)]
  unfold u_map
  split_ifs
  · rw [neg_sq, Real.sq_sqrt hnn]
  · rw [Real.sq_sqrt hnn]

lemma u_map_abs_bounds {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |x - 1| / 2 ≤ |u_map x| ∧ |u_map x| ≤ 2 * |x - 1| := by
  have hsq := u_map_sq hx1 hx2
  obtain ⟨h1, h2⟩ := psi_bounds hx1 hx2
  constructor
  · have hsq_le : (|x - 1| / 2) ^ 2 ≤ |u_map x| ^ 2 := by
      rw [sq_abs, hsq, div_pow, sq_abs]; linarith
    nlinarith [sq_nonneg (|u_map x| - |x - 1| / 2), abs_nonneg (u_map x), abs_nonneg (x - 1)]
  · have hsq_le : |u_map x| ^ 2 ≤ (2 * |x - 1|) ^ 2 := by
      rw [sq_abs, hsq, mul_pow, sq_abs]; linarith
    nlinarith [sq_nonneg (2 * |x - 1| - |u_map x|), abs_nonneg (u_map x), abs_nonneg (x - 1)]

lemma u_map_ne_zero {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) (hne : x ≠ 1) : u_map x ≠ 0 := by
  intro h0
  have h := (u_map_abs_bounds hx1 hx2).1
  rw [h0, abs_zero] at h
  have : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith

lemma u_map_add_log_abs_ge {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |x - 1| ≤ |u_map x + Real.log x| := by
  have hu := (u_map_abs_bounds hx1 hx2).1
  have hl := (log_abs_bounds hx1 hx2).1
  by_cases hlt : x < 1
  · have hu_np : u_map x ≤ 0 := by unfold u_map; rw [if_pos hlt]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    have hl_np : Real.log x ≤ 0 := Real.log_nonpos (by linarith) hlt.le
    rw [abs_of_nonpos (by linarith : u_map x + Real.log x ≤ 0)]
    rw [abs_of_nonpos hu_np] at hu
    rw [abs_of_nonpos hl_np] at hl
    linarith
  · push Not at hlt
    have hu_nn : 0 ≤ u_map x := by unfold u_map; rw [if_neg (not_lt.mpr hlt)]; exact Real.sqrt_nonneg _
    have hl_nn : 0 ≤ Real.log x := Real.log_nonneg hlt
    rw [abs_of_nonneg (by linarith : 0 ≤ u_map x + Real.log x)]
    rw [abs_of_nonneg hu_nn] at hu
    rw [abs_of_nonneg hl_nn] at hl
    linarith

lemma u_map_sub_log_le {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |u_map x - Real.log x| ≤ 3 * (x - 1) ^ 2 := by
  rcases eq_or_ne x 1 with rfl | hne
  · simp [u_map, psi]
  · have hmul : |u_map x - Real.log x| * |u_map x + Real.log x| = |2 * psi x - (Real.log x) ^ 2| := by
      rw [← abs_mul, show (u_map x - Real.log x) * (u_map x + Real.log x) = (u_map x) ^ 2 - (Real.log x) ^ 2 by ring,
        u_map_sq hx1 hx2]
    have h1 := two_psi_sub_log_sq_le hx1 hx2
    have h2 := u_map_add_log_abs_ge hx1 hx2
    have h3 : |u_map x - Real.log x| * |x - 1| ≤ 3 * |x - 1| ^ 3 := by
      calc |u_map x - Real.log x| * |x - 1|
          ≤ |u_map x - Real.log x| * |u_map x + Real.log x| := by gcongr
        _ = |2 * psi x - (Real.log x) ^ 2| := hmul
        _ ≤ 3 * |x - 1| ^ 3 := h1
    have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [← sq_abs]
    nlinarith

lemma one_sub_u_deriv_le {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    |1 - u_deriv x| ≤ 6 * |x - 1| := by
  rcases eq_or_ne x 1 with rfl | hne
  · simp [u_deriv]
  · unfold u_deriv
    rw [if_neg hne]
    have hu0 : u_map x ≠ 0 := u_map_ne_zero hx1 hx2 hne
    rw [show 1 - Real.log x / u_map x = (u_map x - Real.log x) / u_map x by field_simp [hu0], abs_div]
    have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    calc |u_map x - Real.log x| / |u_map x|
        ≤ (3 * (x - 1) ^ 2) / (|x - 1| / 2) := by
          gcongr
          · exact u_map_sub_log_le hx1 hx2
          · exact (u_map_abs_bounds hx1 hx2).1
      _ = 6 * |x - 1| := by rw [← sq_abs]; field_simp [hpos.ne']; ring

lemma hasDerivAt_u_map {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 2) :
    HasDerivAt u_map (u_deriv x) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · unfold u_deriv; rw [if_neg hlt.ne]
    have hpsi_pos : 0 < 2 * psi x := by
      have := (psi_bounds hx1 hx2).1
      have : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith
    have hsqrt : HasDerivAt (fun t => -Real.sqrt (2 * psi t))
        (-(2 * Real.log x / (2 * Real.sqrt (2 * psi x)))) x := by
      have h1 := ((hasDerivAt_psi (by linarith)).const_mul 2).sqrt hpsi_pos.ne'
      exact h1.neg
    have hloc : u_map =ᶠ[𝓝 x] (fun t => -Real.sqrt (2 * psi t)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      unfold u_map; rw [if_pos (Set.mem_Iio.mp ht)]
    refine (hsqrt.congr_of_eventuallyEq hloc).congr_deriv ?_
    unfold u_map; rw [if_pos hlt]
    have hs0 : Real.sqrt (2 * psi x) ≠ 0 := (Real.sqrt_pos.mpr hpsi_pos).ne'
    field_simp [hs0]
  · unfold u_deriv; rw [if_pos rfl]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hu1 : u_map 1 = 0 := by simp [u_map, psi]
    simp only [hu1, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hball : Set.Ioo (-(min (1 / 2) (c / 4))) (min (1 / 2) (c / 4)) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr (by positivity)) (by positivity)
    filter_upwards [hball] with h hh
    have hx1' : 1 / 2 ≤ 1 + h := by linarith [hh.1, min_le_left (1 / 2 : ℝ) (c / 4)]
    have hx2' : 1 + h ≤ 2 := by linarith [hh.2, min_le_left (1 / 2 : ℝ) (c / 4)]
    have habs : |h| ≤ c / 4 := by
      rw [abs_le]
      exact ⟨by linarith [hh.1, min_le_right (1 / 2 : ℝ) (c / 4)],
        by linarith [hh.2, min_le_right (1 / 2 : ℝ) (c / 4)]⟩
    simp only [smul_eq_mul, mul_one, Real.norm_eq_abs]
    have hdiff : |u_map (1 + h) - h| ≤ 4 * h ^ 2 := by
      have h1 := u_map_sub_log_le hx1' hx2'
      have h2 := log_sub_le_sq hx1' hx2'
      simp only [add_sub_cancel_left] at h1 h2
      calc |u_map (1 + h) - h|
          = |(u_map (1 + h) - Real.log (1 + h)) + (Real.log (1 + h) - h)| := by ring_nf
        _ ≤ |u_map (1 + h) - Real.log (1 + h)| + |Real.log (1 + h) - h| := abs_add_le _ _
        _ ≤ 3 * h ^ 2 + h ^ 2 := by linarith
        _ = 4 * h ^ 2 := by ring
    calc |u_map (1 + h) - h| ≤ 4 * h ^ 2 := hdiff
      _ = 4 * |h| * |h| := by rw [← sq_abs]; ring
      _ ≤ 4 * (c / 4) * |h| := by gcongr
      _ = c * |h| := by ring
  · unfold u_deriv; rw [if_neg hgt.ne']
    have hpsi_pos : 0 < 2 * psi x := by
      have := (psi_bounds hx1 hx2).1
      have : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith
    have hsqrt : HasDerivAt (fun t => Real.sqrt (2 * psi t))
        (2 * Real.log x / (2 * Real.sqrt (2 * psi x))) x :=
      ((hasDerivAt_psi (by linarith)).const_mul 2).sqrt hpsi_pos.ne'
    have hloc : u_map =ᶠ[𝓝 x] (fun t => Real.sqrt (2 * psi t)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      unfold u_map; rw [if_neg (not_lt.mpr (Set.mem_Ioi.mp ht).le)]
    refine (hsqrt.congr_of_eventuallyEq hloc).congr_deriv ?_
    unfold u_map; rw [if_neg (not_lt.mpr hgt.le)]
    have hs0 : Real.sqrt (2 * psi x) ≠ 0 := (Real.sqrt_pos.mpr hpsi_pos).ne'
    field_simp [hs0]

lemma continuousOn_u_deriv : ContinuousOn u_deriv (Set.Icc (1 / 2) 2) := by
  intro x hx
  rcases eq_or_ne x 1 with rfl | hne
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 6), by positivity, fun y hy hdist => ?_⟩
    rw [Real.dist_eq, show u_deriv 1 = 1 by simp [u_deriv], abs_sub_comm]
    calc |1 - u_deriv y| ≤ 6 * |y - 1| := one_sub_u_deriv_le hy.1 hy.2
      _ < 6 * (ε / 6) := by
        have : |y - 1| < ε / 6 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hdist) (min_le_right _ _)
        linarith
      _ = ε := by ring
  · have hu_cont : ContinuousAt u_map x := (hasDerivAt_u_map hx.1 hx.2).continuousAt
    have hlog_cont : ContinuousAt Real.log x := Real.continuousAt_log (by linarith [hx.1])
    have hq_cont : ContinuousAt (fun t => Real.log t / u_map t) x :=
      hlog_cont.div hu_cont (u_map_ne_zero hx.1 hx.2 hne)
    have hloc : u_deriv =ᶠ[𝓝 x] (fun t => Real.log t / u_map t) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with t ht
      unfold u_deriv; rw [if_neg ht]
    exact (hq_cont.congr hloc.symm).continuousWithinAt

lemma osc_ibp_away {n : ℕ} (hn : 16 ≤ n) {f q q' : ℝ → ℝ} {M M1 : ℝ}
    (hM : 0 ≤ M) (hM1 : 0 ≤ M1)
    {c d : ℝ} (hcd : c ≤ d)
    (hside : (1 / 2 ≤ c ∧ d ≤ 1 - (n : ℝ) ^ (-(1 / 2) : ℝ)) ∨
      (1 + (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ c ∧ d ≤ 2))
    (hfq : ∀ x ∈ Set.uIcc c d, f x = Real.log x * q x)
    (hq_deriv : ∀ x ∈ Set.uIcc c d, HasDerivAt q (q' x) x)
    (hq'_cont : ContinuousOn q' (Set.uIcc c d))
    (hq_bd : ∀ x ∈ Set.uIcc c d, |q x| ≤ 2 * M)
    (hq'_bd : ∀ x ∈ Set.uIcc c d, |q' x| ≤ M1 / |x - 1|) :
    ‖(Real.sqrt n : ℂ) * ∫ x in c..d, (f x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
      ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam_pos : (0 : ℝ) < 2 * Real.pi * n := by positivity
  set ε : ℝ := (n : ℝ) ^ (-(1 / 2) : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hmem : ∀ x ∈ Set.uIcc c d, 1 / 2 ≤ x ∧ x ≤ 2 ∧ ε ≤ |x - 1| := by
    intro x hx
    rw [Set.uIcc_of_le hcd] at hx
    rcases hside with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
      rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
    · refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
      rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1]
  set u : ℝ → ℂ := fun x => I * ((q x / (2 * Real.pi * n) : ℝ) : ℂ)
  set u' : ℝ → ℂ := fun x => I * ((q' x / (2 * Real.pi * n) : ℝ) : ℂ)
  have hu_deriv : ∀ x ∈ Set.uIcc c d, HasDerivAt u (u' x) x := by
    intro x hx
    exact (((hq_deriv x hx).div_const (2 * Real.pi * n)).ofReal_comp).const_mul I
  have hv_deriv : ∀ x ∈ Set.uIcc c d,
      HasDerivAt (fun t : ℝ => Complex.exp (-((2 * Real.pi * n * psi t : ℝ) : ℂ) * I))
        ((-((2 * Real.pi * n * Real.log x : ℝ) : ℂ) * I) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) x := by
    intro x hx
    have hx_pos : 0 < x := by linarith [(hmem x hx).1]
    have h1 : HasDerivAt (fun t : ℝ => -((2 * Real.pi * n * psi t : ℝ) : ℂ) * I)
        (-((2 * Real.pi * n * Real.log x : ℝ) : ℂ) * I) x := by
      simpa using ((((hasDerivAt_psi hx_pos).const_mul (2 * Real.pi * n)).ofReal_comp).neg).mul_const I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-((2 * Real.pi * n * psi t : ℝ) : ℂ) * I))
        (Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) *
          (-((2 * Real.pi * n * Real.log x : ℝ) : ℂ) * I)) x :=
      (Complex.hasDerivAt_exp _).comp x h1
    convert h2 using 1; ring
  have hu'_int : IntervalIntegrable u' volume c d := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact continuousWithinAt_const.mul (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hq'_cont x hx).div_const _))
  have hv'_int : IntervalIntegrable (fun x : ℝ =>
      (-((2 * Real.pi * n * Real.log x : ℝ) : ℂ) * I) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) volume c d := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx_pos : 0 < x := by linarith [(hmem x hx).1]
    have hlog := Real.continuousAt_log hx_pos.ne'
    have hpsi := (hasDerivAt_psi hx_pos).continuousAt
    exact ((((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hlog)).neg).mul
      continuousAt_const).mul (Complex.continuous_exp.continuousAt.comp
        (((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hpsi)).neg).mul
          continuousAt_const))).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have hlhs : ∫ x in c..d, (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) =
      ∫ x in c..d, u x * ((-((2 * Real.pi * n * Real.log x : ℝ) : ℂ) * I) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [hfq x hx]
    simp only [u, Complex.ofReal_mul, Complex.ofReal_div]
    have hlam_ne : ((2 * Real.pi * n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    have hII : (I : ℂ) * (-I) = 1 := by simp
    push_cast
    field_simp [hlam_ne]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [I_sq]; field_simp [hn_ne]
  rw [hlhs, hibp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hexp1 : ∀ x : ℝ, ‖Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ = 1 := by
    intro x; rw [Complex.norm_exp]; simp
  have hbd_u : ∀ x ∈ Set.uIcc c d,
      ‖u x * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
        2 * M / (2 * Real.pi * n) := by
    intro x hx
    rw [norm_mul, hexp1, mul_one]
    simp only [u, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hlam_pos]
    exact div_le_div_of_nonneg_right (hq_bd x hx) hlam_pos.le
  have hint_log : ∫ x in c..d, 1 / |x - 1| ≤ 2 + Real.log n := by
    have hlog_inv : Real.log (1 / ε) ≤ 2 + Real.log n := by
      have h1 : 1 / ε = (n : ℝ) ^ (1 / 2 : ℝ) := by
        simp only [ε, one_div, ← Real.rpow_neg hn_pos.le, neg_neg]
      rw [h1, Real.log_rpow hn_pos]
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      linarith
    rcases hside with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · have hcongr : ∫ x in c..d, 1 / |x - 1| = ∫ x in c..d, 1 / (1 - x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hcd] at hx
        dsimp only
        rw [abs_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]
        congr 1; ring
      rw [hcongr]
      have hftc : ∫ x in c..d, 1 / (1 - x) = Real.log (1 - c) - Real.log (1 - d) := by
        have h' : ∀ x ∈ Set.uIcc c d, HasDerivAt (fun t => -Real.log (1 - t)) (1 / (1 - x)) x := by
          intro x hx
          rw [Set.uIcc_of_le hcd] at hx
          have hpos : 0 < 1 - x := by linarith [hx.2]
          have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
            ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
          have hl : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (-(-1 / (1 - x))) x :=
            (hsub.log hpos.ne').neg
          exact hl.congr_deriv (by field_simp [hpos.ne'])
        have hint' : IntervalIntegrable (fun x : ℝ => 1 / (1 - x)) volume c d := by
          apply ContinuousOn.intervalIntegrable
          intro x hx; rw [Set.uIcc_of_le hcd] at hx
          have hne : 1 - x ≠ 0 := by linarith [hx.2]
          exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hne).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' hint']; ring
      have h1c : 0 < 1 - c := by linarith
      have h1d : 0 < 1 - d := by linarith
      rw [hftc, ← Real.log_div h1c.ne' h1d.ne']
      have hle : (1 - c) / (1 - d) ≤ 1 / ε := by
        calc (1 - c) / (1 - d) ≤ (1 / 2) / ε := by gcongr <;> linarith
          _ ≤ 1 / ε := by gcongr; norm_num
      exact (Real.log_le_log (div_pos h1c h1d) hle).trans hlog_inv
    · have hcongr : ∫ x in c..d, 1 / |x - 1| = ∫ x in c..d, 1 / (x - 1) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hcd] at hx
        dsimp only
        rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x - 1)]
      rw [hcongr]
      have hftc : ∫ x in c..d, 1 / (x - 1) = Real.log (d - 1) - Real.log (c - 1) := by
        have h' : ∀ x ∈ Set.uIcc c d, HasDerivAt (fun t => Real.log (t - 1)) (1 / (x - 1)) x := by
          intro x hx
          rw [Set.uIcc_of_le hcd] at hx
          have hpos : 0 < x - 1 := by linarith [hx.1]
          have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
          convert hsub.log hpos.ne' using 1
        have hint' : IntervalIntegrable (fun x : ℝ => 1 / (x - 1)) volume c d := by
          apply ContinuousOn.intervalIntegrable
          intro x hx; rw [Set.uIcc_of_le hcd] at hx
          have hne : x - 1 ≠ 0 := by linarith [hx.1]
          exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h' hint']
      have hd1 : 0 < d - 1 := by linarith
      have hc1 : 0 < c - 1 := by linarith
      rw [hftc, ← Real.log_div hd1.ne' hc1.ne']
      have hle : (d - 1) / (c - 1) ≤ 1 / ε := by
        gcongr <;> linarith
      exact (Real.log_le_log (div_pos hd1 hc1) hle).trans hlog_inv
  have hint_le : ‖∫ x in c..d, u' x * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
      M1 * (2 + Real.log n) / (2 * Real.pi * n) := by
    have hnorm : ‖∫ x in c..d, u' x * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
        ∫ x in c..d, (M1 / (2 * Real.pi * n)) * (1 / |x - 1|) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hcd ?_ ?_
      · filter_upwards with x hx
        have hxu : x ∈ Set.uIcc c d := by rw [Set.uIcc_of_le hcd]; exact ⟨hx.1.le, hx.2⟩
        rw [norm_mul, hexp1, mul_one]
        simp only [u', norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hlam_pos]
        calc |q' x| / (2 * Real.pi * n)
            ≤ (M1 / |x - 1|) / (2 * Real.pi * n) := div_le_div_of_nonneg_right (hq'_bd x hxu) hlam_pos.le
          _ = M1 / (2 * Real.pi * n) * (1 / |x - 1|) := by ring
      · apply ContinuousOn.intervalIntegrable
        intro x hx
        have hpos : 0 < |x - 1| := lt_of_lt_of_le hε_pos (hmem x hx).2.2
        exact (continuousAt_const.mul (continuousAt_const.div
          (continuous_abs.continuousAt.comp (continuousAt_id.sub continuousAt_const)) hpos.ne')).continuousWithinAt
    rw [intervalIntegral.integral_const_mul] at hnorm
    calc ‖∫ x in c..d, u' x * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖
        ≤ M1 / (2 * Real.pi * n) * ∫ x in c..d, 1 / |x - 1| := hnorm
      _ ≤ M1 / (2 * Real.pi * n) * (2 + Real.log n) := by gcongr
      _ = M1 * (2 + Real.log n) / (2 * Real.pi * n) := by ring
  have hsqrt_div : Real.sqrt n / (2 * Real.pi * n) = (n : ℝ) ^ (-(1 / 2) : ℝ) / (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hn_pos, Real.rpow_one]
    ring
  calc Real.sqrt n * ‖u d * Complex.exp (-((2 * Real.pi * n * psi d : ℝ) : ℂ) * I) -
          u c * Complex.exp (-((2 * Real.pi * n * psi c : ℝ) : ℂ) * I) -
          ∫ x in c..d, u' x * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖
      ≤ Real.sqrt n * (‖u d * Complex.exp (-((2 * Real.pi * n * psi d : ℝ) : ℂ) * I)‖ +
          ‖u c * Complex.exp (-((2 * Real.pi * n * psi c : ℝ) : ℂ) * I)‖ +
          ‖∫ x in c..d, u' x * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖) := by
        gcongr
        calc ‖u d * _ - u c * _ - _‖ ≤ ‖u d * _ - u c * _‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ ‖u d * _‖ + ‖u c * _‖ + ‖_‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ Real.sqrt n * (2 * M / (2 * Real.pi * n) + 2 * M / (2 * Real.pi * n) +
          M1 * (2 + Real.log n) / (2 * Real.pi * n)) := by
        gcongr
        · exact hbd_u d Set.right_mem_uIcc
        · exact hbd_u c Set.left_mem_uIcc
    _ = (4 * M + M1 * (2 + Real.log n)) * (Real.sqrt n / (2 * Real.pi * n)) := by ring
    _ = ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
        rw [hsqrt_div]; ring

lemma osc_cutout {n : ℕ} (hn : 16 ≤ n) {B : ℝ} (hB1 : 1 / 2 ≤ B) (hB2 : B ≤ 2)
    {f q q' : ℝ → ℝ} {M M1 : ℝ} (hM : 0 ≤ M) (hM1 : 0 ≤ M1)
    (hf_cont : ContinuousOn f (Set.Icc (1 / 2) 2))
    (hf_bd : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, |f x| ≤ M * |x - 1|)
    (hfq : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, x ≠ 1 → f x = Real.log x * q x)
    (hq_deriv : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, x ≠ 1 → HasDerivAt q (q' x) x)
    (hq'_cont : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, x ≠ 1 → ContinuousWithinAt q' (Set.Icc (1 / 2) 2 \ {1}) x)
    (hq_bd : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, x ≠ 1 → |q x| ≤ 2 * M)
    (hq'_bd : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, x ≠ 1 → |q' x| ≤ M1 / |x - 1|) :
    ‖(Real.sqrt n : ℂ) * ∫ x in (1 / 2 : ℝ)..B, (f x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
      (2 * M + (8 * M + 2 * M1 * (2 + Real.log n)) / (2 * Real.pi)) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set ε : ℝ := (n : ℝ) ^ (-(1 / 2) : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hε_le : ε ≤ 1 / 4 := by
    have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (4 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have heq : ε = 1 / Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_pos.le]
    rw [heq]
    exact one_div_le_one_div_of_le (by norm_num) hsq
  have hint_all : ∀ a b : ℝ, 1 / 2 ≤ a → b ≤ 2 → a ≤ b →
      IntervalIntegrable (fun x : ℝ => (f x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) volume a b := by
    intro a b ha hb hab
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx_mem : x ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_pos : 0 < x := by linarith [hx_mem.1]
    have hfc : ContinuousWithinAt (fun t => (f t : ℂ)) (Set.uIcc a b) x :=
      (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hf_cont x hx_mem)).mono
        (by intro t ht; rw [Set.uIcc_of_le hab] at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hexpc : ContinuousAt (fun t : ℝ => Complex.exp (-((2 * Real.pi * n * psi t : ℝ) : ℂ) * I)) x :=
      Complex.continuous_exp.continuousAt.comp
        (((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (hasDerivAt_psi hx_pos).continuousAt)).neg).mul continuousAt_const)
    exact hfc.mul hexpc.continuousWithinAt
  have hcont_sub : ∀ c d : ℝ, c ≤ d →
      ((1 / 2 ≤ c ∧ d ≤ 1 - ε) ∨ (1 + ε ≤ c ∧ d ≤ 2)) →
      ContinuousOn q' (Set.uIcc c d) := by
    intro c d hcd hside x hx
    rw [Set.uIcc_of_le hcd] at hx
    have hsub : Set.uIcc c d ⊆ Set.Icc (1 / 2) 2 \ {1} := by
      intro t ht; rw [Set.uIcc_of_le hcd] at ht
      rcases hside with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp; linarith [ht.2]⟩
      · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp; linarith [ht.1]⟩
    have hx_mem := hsub (by rw [Set.uIcc_of_le hcd]; exact hx)
    exact (hq'_cont x hx_mem.1 hx_mem.2).mono hsub
  have haway : ∀ c d : ℝ, c ≤ d →
      ((1 / 2 ≤ c ∧ d ≤ 1 - ε) ∨ (1 + ε ≤ c ∧ d ≤ 2)) →
      ‖(Real.sqrt n : ℂ) * ∫ x in c..d, (f x : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
        ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) * ε := by
    intro c d hcd hside
    have hmem' : ∀ x ∈ Set.uIcc c d, x ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ x ≠ 1 := by
      intro x hx; rw [Set.uIcc_of_le hcd] at hx
      rcases hside with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.2]⟩
      · exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hx.1]⟩
    exact osc_ibp_away hn hM hM1 hcd hside
      (fun x hx => hfq x (hmem' x hx).1 (hmem' x hx).2)
      (fun x hx => hq_deriv x (hmem' x hx).1 (hmem' x hx).2)
      (hcont_sub c d hcd hside)
      (fun x hx => hq_bd x (hmem' x hx).1 (hmem' x hx).2)
      (fun x hx => hq'_bd x (hmem' x hx).1 (hmem' x hx).2)
  have hmid_box : ∀ c d : ℝ, c ≤ d → 1 - ε ≤ c → d ≤ 1 + ε →
      ‖(Real.sqrt n : ℂ) * ∫ x in c..d, (f x : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤ 2 * M * ε := by
    intro c d hcd hc hd
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hbd_int : ‖∫ x in c..d, (f x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤ M * ε * (d - c) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * ε) (a := c) (b := d)
        (f := fun x : ℝ => (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I))
        (fun x hx => by
          rw [Set.uIoc_of_le hcd] at hx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hexp0 : Real.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I).re = 1 := by simp
          rw [hexp0, mul_one]
          have hxm : x ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hax : |x - 1| ≤ ε := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          exact (hf_bd x hxm).trans (by gcongr))
      rwa [abs_of_nonneg (by linarith)] at h
    have hlen : d - c ≤ 2 * ε := by linarith
    have hsq_eq : Real.sqrt n * (ε * ε) = ε := by
      have heq : ε = 1 / Real.sqrt n := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hn_pos.le]
      rw [heq]
      have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hs0]
    calc Real.sqrt n * ‖∫ x in c..d, (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖
        ≤ Real.sqrt n * (M * ε * (d - c)) := by gcongr
      _ ≤ Real.sqrt n * (M * ε * (2 * ε)) := by gcongr
      _ = 2 * M * (Real.sqrt n * (ε * ε)) := by ring
      _ = 2 * M * ε := by rw [hsq_eq]
  have hlogn_nn : 0 ≤ 2 + Real.log n := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hA_nn : 0 ≤ (4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi) := by positivity
  have h2A : (8 * M + 2 * M1 * (2 + Real.log n)) / (2 * Real.pi) =
      2 * ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) := by ring
  by_cases hB_left : B ≤ 1 - ε
  · have h1 := haway (1 / 2) B hB1 (Or.inl ⟨le_rfl, hB_left⟩)
    rw [h2A]
    have : ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) ≤
        2 * M + 2 * ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right this hε_pos.le)
  · push Not at hB_left
    by_cases hB_mid : B ≤ 1 + ε
    · have hsplit : ∫ x in (1 / 2 : ℝ)..B, (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) =
          (∫ x in (1 / 2 : ℝ)..(1 - ε), (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) +
          (∫ x in (1 - ε)..B, (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_all (1 / 2) (1 - ε) le_rfl (by linarith) (by linarith))
          (hint_all (1 - ε) B (by linarith) hB2 hB_left.le)).symm
      rw [hsplit, mul_add]
      have h1 := haway (1 / 2) (1 - ε) (by linarith) (Or.inl ⟨le_rfl, le_rfl⟩)
      have h2 := hmid_box (1 - ε) B hB_left.le le_rfl hB_mid
      rw [h2A]
      calc ‖(Real.sqrt n : ℂ) * _ + (Real.sqrt n : ℂ) * _‖
          ≤ ‖(Real.sqrt n : ℂ) * _‖ + ‖(Real.sqrt n : ℂ) * _‖ := norm_add_le _ _
        _ ≤ ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) * ε + 2 * M * ε := by linarith
        _ = (2 * M + (4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) * ε := by ring
        _ ≤ (2 * M + 2 * ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi))) * ε := by
            gcongr; linarith
    · push Not at hB_mid
      have hsplit : ∫ x in (1 / 2 : ℝ)..B, (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) =
          (∫ x in (1 / 2 : ℝ)..(1 - ε), (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) +
          (∫ x in (1 - ε)..(1 + ε), (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) +
          (∫ x in (1 + ε)..B, (f x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_all (1 / 2) (1 - ε) le_rfl (by linarith) (by linarith))
          (hint_all (1 - ε) (1 + ε) (by linarith) (by linarith) (by linarith))]
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_all (1 / 2) (1 + ε) le_rfl (by linarith) (by linarith))
          (hint_all (1 + ε) B (by linarith) hB2 hB_mid.le)]
      rw [hsplit, mul_add, mul_add]
      have h1 := haway (1 / 2) (1 - ε) (by linarith) (Or.inl ⟨le_rfl, le_rfl⟩)
      have h2 := hmid_box (1 - ε) (1 + ε) (by linarith) le_rfl le_rfl
      have h3 := haway (1 + ε) B hB_mid.le (Or.inr ⟨le_rfl, hB2⟩)
      calc ‖(Real.sqrt n : ℂ) * _ + (Real.sqrt n : ℂ) * _ + (Real.sqrt n : ℂ) * _‖
          ≤ ‖(Real.sqrt n : ℂ) * _ + (Real.sqrt n : ℂ) * _‖ + ‖(Real.sqrt n : ℂ) * _‖ := norm_add_le _ _
        _ ≤ ‖(Real.sqrt n : ℂ) * _‖ + ‖(Real.sqrt n : ℂ) * _‖ + ‖(Real.sqrt n : ℂ) * _‖ := by
          gcongr; exact norm_add_le _ _
        _ ≤ ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) * ε + 2 * M * ε +
            ((4 * M + M1 * (2 + Real.log n)) / (2 * Real.pi)) * ε := by linarith
        _ = (2 * M + (8 * M + 2 * M1 * (2 + Real.log n)) / (2 * Real.pi)) * ε := by ring


/-! ### Part 4: Middle region (amplitude, phase, Fresnel) and main theorem H2 -/

def h_amp (m n : ℕ) (x : ℝ) : ℝ := x ^ (3 / 4 : ℝ) * (Real.log n + Real.log x) ^ m

lemma hasDerivAt_h_amp (m n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (h_amp m n)
      (x ^ (-(1 / 4) : ℝ) * (3 / 4 * (Real.log n + Real.log x) ^ m +
        (m : ℝ) * (Real.log n + Real.log x) ^ (m - 1))) x := by
  have hrpow : HasDerivAt (fun t : ℝ => t ^ (3 / 4 : ℝ)) ((3 / 4 : ℝ) * x ^ (3 / 4 - 1 : ℝ)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hlog : HasDerivAt (fun t : ℝ => Real.log n + Real.log t) x⁻¹ x :=
    (Real.hasDerivAt_log hx.ne').const_add (Real.log n)
  have hlogp : HasDerivAt (fun t : ℝ => (Real.log n + Real.log t) ^ m)
      ((m : ℝ) * (Real.log n + Real.log x) ^ (m - 1) * x⁻¹) x := by
    simpa [Function.comp_def] using (hasDerivAt_pow m (Real.log n + Real.log x)).comp x hlog
  have hmul := hrpow.mul hlogp
  have hpow_eq : x ^ (3 / 4 : ℝ) * x⁻¹ = x ^ (-(1 / 4) : ℝ) := by
    rw [show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub hx, Real.rpow_one, ← div_eq_mul_inv]
  have hpow_eq2 : x ^ (3 / 4 - 1 : ℝ) = x ^ (-(1 / 4) : ℝ) := by norm_num
  unfold h_amp
  refine hmul.congr_deriv ?_
  rw [hpow_eq2]
  calc (3 / 4 : ℝ) * x ^ (-(1 / 4) : ℝ) * (Real.log n + Real.log x) ^ m +
          x ^ (3 / 4 : ℝ) * ((m : ℝ) * (Real.log n + Real.log x) ^ (m - 1) * x⁻¹)
      = (3 / 4 : ℝ) * x ^ (-(1 / 4) : ℝ) * (Real.log n + Real.log x) ^ m +
          (x ^ (3 / 4 : ℝ) * x⁻¹) * ((m : ℝ) * (Real.log n + Real.log x) ^ (m - 1)) := by ring
    _ = x ^ (-(1 / 4) : ℝ) * (3 / 4 * (Real.log n + Real.log x) ^ m +
          (m : ℝ) * (Real.log n + Real.log x) ^ (m - 1)) := by rw [hpow_eq]; ring

lemma mid_amp_err (m n : ℕ) (hn : 16 ≤ n) {B : ℝ} (hB1 : 1 / 2 ≤ B) (hB2 : B ≤ 2) :
    ‖(Real.sqrt n : ℂ) * ∫ x in (1 / 2 : ℝ)..B,
        ((h_amp m n x - (Real.log n) ^ m : ℝ) : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
      (2 * (3 / 4 + (m : ℝ)) * (2 + (8 + 20) / (2 * Real.pi))) *
        (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL : 1 ≤ 2 + Real.log n := by linarith
  set h' : ℝ → ℝ := fun x => x ^ (-(1 / 4) : ℝ) *
    (3 / 4 * (Real.log n + Real.log x) ^ m + (m : ℝ) * (Real.log n + Real.log x) ^ (m - 1))
  set f : ℝ → ℝ := fun x => h_amp m n x - (Real.log n) ^ m
  set M : ℝ := 2 * (3 / 4 + (m : ℝ)) * (2 + Real.log n) ^ m
  have hM_nn : 0 ≤ M := by positivity
  have hh'_le : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, |h' x| ≤ M := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hlogx : |Real.log x| ≤ 2 := by
      have := (log_abs_bounds hx.1 hx.2).2
      have h1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      linarith
    have hsum : |Real.log n + Real.log x| ≤ 2 + Real.log n := by
      calc |Real.log n + Real.log x| ≤ |Real.log n| + |Real.log x| := abs_add_le _ _
        _ = Real.log n + |Real.log x| := by rw [abs_of_nonneg hlogn_nn]
        _ ≤ 2 + Real.log n := by linarith
    have hxpow : x ^ (-(1 / 4) : ℝ) ≤ 2 := by
      calc x ^ (-(1 / 4) : ℝ) ≤ (1 / 2 : ℝ) ^ (-(1 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    simp only [h', abs_mul]
    rw [abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hbr : |3 / 4 * (Real.log n + Real.log x) ^ m +
        (m : ℝ) * (Real.log n + Real.log x) ^ (m - 1)| ≤
        (3 / 4 + (m : ℝ)) * (2 + Real.log n) ^ m := by
      have hp1 : |Real.log n + Real.log x| ^ m ≤ (2 + Real.log n) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) hsum m
      have hp2 : |Real.log n + Real.log x| ^ (m - 1) ≤ (2 + Real.log n) ^ m :=
        (pow_le_pow_left₀ (abs_nonneg _) hsum (m - 1)).trans (pow_le_pow_right₀ hL (Nat.sub_le m 1))
      calc |3 / 4 * (Real.log n + Real.log x) ^ m + (m : ℝ) * (Real.log n + Real.log x) ^ (m - 1)|
          ≤ |3 / 4 * (Real.log n + Real.log x) ^ m| +
            |(m : ℝ) * (Real.log n + Real.log x) ^ (m - 1)| := abs_add_le _ _
        _ = 3 / 4 * |Real.log n + Real.log x| ^ m + (m : ℝ) * |Real.log n + Real.log x| ^ (m - 1) := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
        _ ≤ 3 / 4 * (2 + Real.log n) ^ m + (m : ℝ) * (2 + Real.log n) ^ m := by gcongr
        _ = (3 / 4 + (m : ℝ)) * (2 + Real.log n) ^ m := by ring
    calc x ^ (-(1 / 4) : ℝ) * |3 / 4 * (Real.log n + Real.log x) ^ m +
            (m : ℝ) * (Real.log n + Real.log x) ^ (m - 1)|
        ≤ 2 * ((3 / 4 + (m : ℝ)) * (2 + Real.log n) ^ m) := by gcongr
      _ = M := by simp only [M]; ring
  have hf_bd : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, |f x| ≤ M * |x - 1| := by
    intro x hx
    have hf1 : f 1 = 0 := by simp [f, h_amp]
    rcases eq_or_ne x 1 with rfl | hne
    · simp [hf1]
    · have hlt : min 1 x < max 1 x := by
        rcases lt_or_gt_of_ne hne with h | h
        · simp [min_eq_right h.le, max_eq_left h.le, h]
        · simp [min_eq_left h.le, max_eq_right h.le, h]
      have hsub : Set.Icc (min 1 x) (max 1 x) ⊆ Set.Icc (1 / 2 : ℝ) 2 := by
        intro t ht
        exact ⟨le_trans (le_min (by norm_num) hx.1) ht.1, le_trans ht.2 (max_le (by norm_num) hx.2)⟩
      have hderiv : ∀ t ∈ Set.Icc (min 1 x) (max 1 x), HasDerivAt f (h' t) t := by
        intro t ht
        have ht_pos : 0 < t := by linarith [(hsub ht).1]
        exact (hasDerivAt_h_amp m n ht_pos).sub_const _
      have hcont : ContinuousOn f (Set.Icc (min 1 x) (max 1 x)) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f h' hlt hcont
        (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
      have hc_mem : c ∈ Set.Icc (1 / 2 : ℝ) 2 := hsub (Set.Ioo_subset_Icc_self hc)
      have heq : |f x| = |h' c| * |x - 1| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_right h.le, max_eq_left h.le, hf1] at hslope
          have hsub0 : 1 - x ≠ 0 := by linarith
          have hf_eq : f x = -(h' c * (1 - x)) := by field_simp [hsub0] at hslope; linarith
          rw [hf_eq, abs_neg, abs_mul, show |1 - x| = |x - 1| by rw [abs_sub_comm]]
        · rw [min_eq_left h.le, max_eq_right h.le, hf1] at hslope
          have hsub0 : x - 1 ≠ 0 := by linarith
          have hf_eq : f x = h' c * (x - 1) := by field_simp [hsub0] at hslope; linarith
          rw [hf_eq, abs_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (hh'_le c hc_mem) (abs_nonneg _)
  set q : ℝ → ℝ := fun x => f x / Real.log x
  set q' : ℝ → ℝ := fun x => (h' x * Real.log x - f x * x⁻¹) / (Real.log x) ^ 2
  have hlog_ne : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, x ≠ 1 → Real.log x ≠ 0 := by
    intro x hx hne h0
    have := (log_abs_bounds hx.1 hx.2).1
    rw [h0, abs_zero] at this
    have : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  have hcut := osc_cutout hn hB1 hB2 (f := f) (q := q) (q' := q') (M := M) (M1 := 10 * M)
    hM_nn (by positivity)
    (fun x hx => ((hasDerivAt_h_amp m n (by linarith [hx.1])).sub_const _).continuousAt.continuousWithinAt)
    hf_bd
    (fun x hx hne => by simp only [q]; rw [mul_div_cancel₀ _ (hlog_ne x hx hne)])
    (fun x hx hne => ((hasDerivAt_h_amp m n (by linarith [hx.1])).sub_const _).div
      (Real.hasDerivAt_log (by linarith [hx.1])) (hlog_ne x hx hne))
    (fun x hx hne => by
      have hx_pos : 0 < x := by linarith [hx.1]
      have hlogc := Real.continuousAt_log hx_pos.ne'
      have hfc : ContinuousAt f x := ((hasDerivAt_h_amp m n hx_pos).sub_const ((Real.log n) ^ m)).continuousAt
      have hh'c : ContinuousAt h' x := by
        have hrp : ContinuousAt (fun t : ℝ => t ^ (-(1 / 4) : ℝ)) x :=
          continuousAt_id.rpow continuousAt_const (Or.inl hx_pos.ne')
        have hls : ContinuousAt (fun t : ℝ => Real.log n + Real.log t) x :=
          continuousAt_const.add hlogc
        exact hrp.mul ((continuousAt_const.mul (hls.pow m)).add (continuousAt_const.mul (hls.pow (m - 1))))
      exact (((hh'c.mul hlogc).sub (hfc.mul (continuousAt_id.inv₀ hx_pos.ne'))).div
        (hlogc.pow 2) (pow_ne_zero 2 (hlog_ne x hx hne))).continuousWithinAt)
    (fun x hx hne => by
      simp only [q, abs_div]
      have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      calc |f x| / |Real.log x| ≤ (M * |x - 1|) / (|x - 1| / 2) := by
            gcongr; exact hf_bd x hx; exact (log_abs_bounds hx.1 hx.2).1
        _ = 2 * M := by field_simp [hpos.ne'])
    (fun x hx hne => by
      have hx_pos : 0 < x := by linarith [hx.1]
      have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlog_lb := (log_abs_bounds hx.1 hx.2).1
      have hsplit : q' x = h' x / Real.log x - f x / (x * (Real.log x) ^ 2) := by
        simp only [q']; field_simp [hlog_ne x hx hne, hx_pos.ne']
      rw [hsplit]
      have h1 : |h' x / Real.log x| ≤ 2 * M / |x - 1| := by
        rw [abs_div]
        calc |h' x| / |Real.log x| ≤ M / (|x - 1| / 2) := by gcongr; exact hh'_le x hx
          _ = 2 * M / |x - 1| := by ring
      have h2 : |f x / (x * (Real.log x) ^ 2)| ≤ 8 * M / |x - 1| := by
        rw [abs_div, abs_mul, abs_of_pos hx_pos, abs_pow]
        have hsq : (|x - 1| / 2) ^ 2 ≤ |Real.log x| ^ 2 := pow_le_pow_left₀ (by positivity) hlog_lb 2
        calc |f x| / (x * |Real.log x| ^ 2)
            ≤ (M * |x - 1|) / ((1 / 2) * (|x - 1| / 2) ^ 2) := by
              gcongr; exact hf_bd x hx; exact hx.1
          _ = 8 * M / |x - 1| := by field_simp [hpos.ne']; ring
      calc |h' x / Real.log x - f x / (x * (Real.log x) ^ 2)|
          ≤ |h' x / Real.log x| + |f x / (x * (Real.log x) ^ 2)| := abs_sub _ _
        _ ≤ 2 * M / |x - 1| + 8 * M / |x - 1| := by linarith
        _ = 10 * M / |x - 1| := by ring)
  have h1 : 2 * M + (8 * M + 2 * (10 * M) * (2 + Real.log n)) / (2 * Real.pi) ≤
      (2 * M + (8 * M + 20 * M) / (2 * Real.pi)) * (2 + Real.log n) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1a : 2 * M ≤ 2 * M * (2 + Real.log n) := by nlinarith
    have h1b : 8 * M / (2 * Real.pi) ≤ 8 * M / (2 * Real.pi) * (2 + Real.log n) := by
      have : 0 ≤ 8 * M / (2 * Real.pi) := by positivity
      nlinarith
    have h1c : (8 * M + 2 * (10 * M) * (2 + Real.log n)) / (2 * Real.pi) =
        8 * M / (2 * Real.pi) + 20 * M / (2 * Real.pi) * (2 + Real.log n) := by ring
    have h1d : (2 * M + (8 * M + 20 * M) / (2 * Real.pi)) * (2 + Real.log n) =
        2 * M * (2 + Real.log n) + 8 * M / (2 * Real.pi) * (2 + Real.log n) +
        20 * M / (2 * Real.pi) * (2 + Real.log n) := by ring
    linarith
  have heq_rhs : (2 * M + (8 * M + 20 * M) / (2 * Real.pi)) * (2 + Real.log n) * (n : ℝ) ^ (-(1 / 2) : ℝ) =
      (2 * (3 / 4 + (m : ℝ)) * (2 + (8 + 20) / (2 * Real.pi))) *
        (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by
    simp only [M, pow_succ]; ring
  calc ‖(Real.sqrt n : ℂ) * _‖
      ≤ (2 * M + (8 * M + 2 * (10 * M) * (2 + Real.log n)) / (2 * Real.pi)) * (n : ℝ) ^ (-(1 / 2) : ℝ) := hcut
    _ ≤ (2 * M + (8 * M + 20 * M) / (2 * Real.pi)) * (2 + Real.log n) * (n : ℝ) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
    _ = _ := heq_rhs

lemma mid_phase_err (n : ℕ) (hn : 16 ≤ n) {B : ℝ} (hB1 : 1 / 2 ≤ B) (hB2 : B ≤ 2) :
    ‖(Real.sqrt n : ℂ) * ∫ x in (1 / 2 : ℝ)..B,
        ((1 - u_deriv x : ℝ) : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)‖ ≤
      (12 + (48 + 5632) / (2 * Real.pi)) * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL : 1 ≤ 2 + Real.log n := by linarith
  set f : ℝ → ℝ := fun x => 1 - u_deriv x
  set q : ℝ → ℝ := fun x => (Real.log x)⁻¹ - (u_map x)⁻¹
  set q' : ℝ → ℝ := fun x => -(x⁻¹ / (Real.log x) ^ 2) + Real.log x / (u_map x) ^ 3
  have hlog_ne : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, x ≠ 1 → Real.log x ≠ 0 := by
    intro x hx hne h0
    have := (log_abs_bounds hx.1 hx.2).1
    rw [h0, abs_zero] at this
    have : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  have hcut := osc_cutout hn hB1 hB2 (f := f) (q := q) (q' := q') (M := 6) (M1 := 2816)
    (by norm_num) (by norm_num)
    (continuousOn_const.sub continuousOn_u_deriv)
    (fun x hx => one_sub_u_deriv_le hx.1 hx.2)
    (fun x hx hne => by
      simp only [f, q, u_deriv, if_neg hne]
      have hl0 := hlog_ne x hx hne
      have hu0 := u_map_ne_zero hx.1 hx.2 hne
      field_simp [hl0, hu0])
    (fun x hx hne => by
      have hx_pos : 0 < x := by linarith [hx.1]
      have hl0 := hlog_ne x hx hne
      have hu0 := u_map_ne_zero hx.1 hx.2 hne
      have h1 : HasDerivAt (fun t => (Real.log t)⁻¹) (-(x⁻¹) / (Real.log x) ^ 2) x :=
        (Real.hasDerivAt_log hx_pos.ne').inv hl0
      have h2 : HasDerivAt (fun t => (u_map t)⁻¹) (-(u_deriv x) / (u_map x) ^ 2) x :=
        (hasDerivAt_u_map hx.1 hx.2).inv hu0
      refine (h1.sub h2).congr_deriv ?_
      simp only [q', u_deriv, if_neg hne]
      field_simp [hx_pos.ne', hl0, hu0]; ring)
    (fun x hx hne => by
      have hx_pos : 0 < x := by linarith [hx.1]
      have hl0 := hlog_ne x hx hne
      have hu0 := u_map_ne_zero hx.1 hx.2 hne
      have hlogc := Real.continuousAt_log hx_pos.ne'
      have huc := (hasDerivAt_u_map hx.1 hx.2).continuousAt
      exact ((((continuousAt_id.inv₀ hx_pos.ne').div (hlogc.pow 2) (pow_ne_zero 2 hl0)).neg).add
        (hlogc.div (huc.pow 3) (pow_ne_zero 3 hu0))).continuousWithinAt)
    (fun x hx hne => by
      have hl0 := hlog_ne x hx hne
      have hu0 := u_map_ne_zero hx.1 hx.2 hne
      have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hq_eq : q x = (1 - u_deriv x) / Real.log x := by
        simp only [q, u_deriv, if_neg hne]; field_simp [hl0, hu0]
      rw [hq_eq, abs_div]
      calc |1 - u_deriv x| / |Real.log x| ≤ (6 * |x - 1|) / (|x - 1| / 2) := by
            gcongr; exact one_sub_u_deriv_le hx.1 hx.2; exact (log_abs_bounds hx.1 hx.2).1
        _ = 2 * 6 := by field_simp [hpos.ne'])
    (fun x hx hne => by
      have hx_pos : 0 < x := by linarith [hx.1]
      have hl0 := hlog_ne x hx hne
      have hu0 := u_map_ne_zero hx.1 hx.2 hne
      have hpos : 0 < |x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hq'_eq : q' x = (x * (Real.log x) ^ 3 - (u_map x) ^ 3) / (x * (Real.log x) ^ 2 * (u_map x) ^ 3) := by
        simp only [q']; field_simp [hx_pos.ne', hl0, hu0]; ring
      rw [hq'_eq, abs_div]
      have hnum_eq : x * (Real.log x) ^ 3 - (u_map x) ^ 3 =
          (x - 1) * (Real.log x) ^ 3 + (Real.log x - u_map x) *
            ((Real.log x) ^ 2 + u_map x * Real.log x + (u_map x) ^ 2) := by ring
      have hlog_ub := (log_abs_bounds hx.1 hx.2).2
      have hu_ub := (u_map_abs_bounds hx.1 hx.2).2
      have hlog_lb := (log_abs_bounds hx.1 hx.2).1
      have hu_lb := (u_map_abs_bounds hx.1 hx.2).1
      have hnum_le : |x * (Real.log x) ^ 3 - (u_map x) ^ 3| ≤ 44 * |x - 1| ^ 4 := by
        rw [hnum_eq]
        have h1 : |(x - 1) * (Real.log x) ^ 3| ≤ 8 * |x - 1| ^ 4 := by
          rw [abs_mul, abs_pow]
          have : |Real.log x| ^ 3 ≤ (2 * |x - 1|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hlog_ub 3
          calc |x - 1| * |Real.log x| ^ 3 ≤ |x - 1| * (2 * |x - 1|) ^ 3 := by gcongr
            _ = 8 * |x - 1| ^ 4 := by ring
        have h2 : |Real.log x - u_map x| ≤ 3 * |x - 1| ^ 2 := by
          rw [abs_sub_comm, sq_abs]; exact u_map_sub_log_le hx.1 hx.2
        have h3 : |(Real.log x) ^ 2 + u_map x * Real.log x + (u_map x) ^ 2| ≤ 12 * |x - 1| ^ 2 := by
          have ha : |(Real.log x) ^ 2| ≤ 4 * |x - 1| ^ 2 := by
            rw [abs_pow]; calc |Real.log x| ^ 2 ≤ (2 * |x - 1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlog_ub 2
              _ = 4 * |x - 1| ^ 2 := by ring
          have hb : |u_map x * Real.log x| ≤ 4 * |x - 1| ^ 2 := by
            rw [abs_mul]; calc |u_map x| * |Real.log x| ≤ (2 * |x - 1|) * (2 * |x - 1|) := by gcongr
              _ = 4 * |x - 1| ^ 2 := by ring
          have hc : |(u_map x) ^ 2| ≤ 4 * |x - 1| ^ 2 := by
            rw [abs_pow]; calc |u_map x| ^ 2 ≤ (2 * |x - 1|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu_ub 2
              _ = 4 * |x - 1| ^ 2 := by ring
          calc |(Real.log x) ^ 2 + u_map x * Real.log x + (u_map x) ^ 2|
              ≤ |(Real.log x) ^ 2 + u_map x * Real.log x| + |(u_map x) ^ 2| := abs_add_le _ _
            _ ≤ |(Real.log x) ^ 2| + |u_map x * Real.log x| + |(u_map x) ^ 2| := by gcongr; exact abs_add_le _ _
            _ ≤ 12 * |x - 1| ^ 2 := by linarith
        calc |(x - 1) * (Real.log x) ^ 3 + (Real.log x - u_map x) *
                ((Real.log x) ^ 2 + u_map x * Real.log x + (u_map x) ^ 2)|
            ≤ |(x - 1) * (Real.log x) ^ 3| +
              |(Real.log x - u_map x) * ((Real.log x) ^ 2 + u_map x * Real.log x + (u_map x) ^ 2)| := abs_add_le _ _
          _ = |(x - 1) * (Real.log x) ^ 3| +
              |Real.log x - u_map x| * |(Real.log x) ^ 2 + u_map x * Real.log x + (u_map x) ^ 2| := by rw [abs_mul (Real.log x - u_map x)]
          _ ≤ 8 * |x - 1| ^ 4 + (3 * |x - 1| ^ 2) * (12 * |x - 1| ^ 2) := by gcongr
          _ = 44 * |x - 1| ^ 4 := by ring
      have hden_ge : |x - 1| ^ 5 / 64 ≤ |x * (Real.log x) ^ 2 * (u_map x) ^ 3| := by
        rw [abs_mul, abs_mul, abs_of_pos hx_pos, abs_pow, abs_pow]
        have hsq : (|x - 1| / 2) ^ 2 ≤ |Real.log x| ^ 2 := pow_le_pow_left₀ (by positivity) hlog_lb 2
        have hcu : (|x - 1| / 2) ^ 3 ≤ |u_map x| ^ 3 := pow_le_pow_left₀ (by positivity) hu_lb 3
        calc |x - 1| ^ 5 / 64 = (1 / 2) * (|x - 1| / 2) ^ 2 * (|x - 1| / 2) ^ 3 := by ring
          _ ≤ x * |Real.log x| ^ 2 * |u_map x| ^ 3 := by gcongr; exact hx.1
      calc |x * (Real.log x) ^ 3 - (u_map x) ^ 3| / |x * (Real.log x) ^ 2 * (u_map x) ^ 3|
          ≤ (44 * |x - 1| ^ 4) / (|x - 1| ^ 5 / 64) := by gcongr
        _ = 2816 / |x - 1| := by field_simp [hpos.ne']; ring)
  have h1 : 2 * 6 + (8 * 6 + 2 * 2816 * (2 + Real.log n)) / (2 * Real.pi) ≤
      (12 + (48 + 5632) / (2 * Real.pi)) * (2 + Real.log n) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have ha : (12 : ℝ) ≤ 12 * (2 + Real.log n) := by nlinarith
    have hb : (48 : ℝ) / (2 * Real.pi) ≤ 48 / (2 * Real.pi) * (2 + Real.log n) := by
      have : (0 : ℝ) ≤ 48 / (2 * Real.pi) := by positivity
      nlinarith
    have hc : (8 * 6 + 2 * 2816 * (2 + Real.log n)) / (2 * Real.pi) =
        48 / (2 * Real.pi) + 5632 / (2 * Real.pi) * (2 + Real.log n) := by ring
    have hd : (12 + (48 + 5632) / (2 * Real.pi)) * (2 + Real.log n) =
        12 * (2 + Real.log n) + 48 / (2 * Real.pi) * (2 + Real.log n) +
        5632 / (2 * Real.pi) * (2 + Real.log n) := by ring
    linarith
  calc ‖(Real.sqrt n : ℂ) * _‖
      ≤ (2 * 6 + (8 * 6 + 2 * 2816 * (2 + Real.log n)) / (2 * Real.pi)) * (n : ℝ) ^ (-(1 / 2) : ℝ) := hcut
    _ ≤ (12 + (48 + 5632) / (2 * Real.pi)) * (2 + Real.log n) * (n : ℝ) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
    _ = (12 + (48 + 5632) / (2 * Real.pi)) * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) := by ring

lemma mid_fresnel_main (n : ℕ) (hn : 16 ≤ n) {B : ℝ} (hB1 : 1 / 2 ≤ B) (hB2 : B ≤ 2) :
    ‖Complex.exp ((Real.pi / 4 : ℂ) * I) * (Real.sqrt n : ℂ) *
        (∫ x in (1 / 2 : ℝ)..B, (u_deriv x : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) -
        (if 1 ≤ B then (1 : ℂ) else 0)‖ ≤
      (16 / Real.sqrt Real.pi) * (n : ℝ) ^ (-(1 / 2) : ℝ) +
        (16 / Real.sqrt Real.pi) / (1 + Real.sqrt n * |Real.log B|) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hsqrt_pi_ge1 : 1 ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  -- Step A: change of variable v = u_map x
  have hsub1 : ∫ x in (1 / 2 : ℝ)..B, (u_deriv x : ℂ) *
      Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) =
      ∫ v in (u_map (1 / 2))..(u_map B),
        Complex.exp (-((Real.pi * n * v ^ 2 : ℝ) : ℂ) * I) := by
    have hcongr : ∫ x in (1 / 2 : ℝ)..B, (u_deriv x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) =
        ∫ x in (1 / 2 : ℝ)..B, u_deriv x •
          Complex.exp (-((Real.pi * n * (u_map x) ^ 2 : ℝ) : ℂ) * I) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hB1] at hx
      dsimp only
      rw [Complex.real_smul, u_map_sq hx.1 (hx.2.trans hB2)]
      congr 2; push_cast; ring
    rw [hcongr]
    exact intervalIntegral.integral_comp_smul_deriv
      (fun x hx => by
        rw [Set.uIcc_of_le hB1] at hx
        exact hasDerivAt_u_map hx.1 (hx.2.trans hB2))
      (continuousOn_u_deriv.mono (by
        intro x hx; rw [Set.uIcc_of_le hB1] at hx; exact ⟨hx.1, hx.2.trans hB2⟩))
      (by fun_prop : Continuous (fun v : ℝ => Complex.exp (-((Real.pi * n * v ^ 2 : ℝ) : ℂ) * I)))
  -- Step B: linear substitution w = √(π n) * v
  set c : ℝ := Real.sqrt (Real.pi * n)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hsub2 : ∫ v in (u_map (1 / 2))..(u_map B),
      Complex.exp (-((Real.pi * n * v ^ 2 : ℝ) : ℂ) * I) =
      ((1 / c : ℝ) : ℂ) * ∫ w in (c * u_map (1 / 2))..(c * u_map B),
        Complex.exp (-I * (w : ℂ) ^ 2) := by
    have hmul := intervalIntegral.integral_comp_mul_left (a := u_map (1 / 2)) (b := u_map B)
      (c := c) (f := fun w : ℝ => Complex.exp (-I * (w : ℂ) ^ 2))
    have hc_sq : c ^ 2 = Real.pi * n := Real.sq_sqrt (by positivity)
    have heq : ∫ v in (u_map (1 / 2))..(u_map B),
        Complex.exp (-I * ((c * v : ℝ) : ℂ) ^ 2) =
        ∫ v in (u_map (1 / 2))..(u_map B),
          Complex.exp (-((Real.pi * n * v ^ 2 : ℝ) : ℂ) * I) := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      congr 1
      have h1 : ((c * v : ℝ) : ℂ) ^ 2 = ((Real.pi * n * v ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, mul_pow, hc_sq]
      rw [h1]; ring
    rw [← heq, hmul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one, ← one_div]
    exact hc_pos.ne'
  rw [hsub1, hsub2]
  have hpref : (Real.sqrt n : ℂ) * ((1 / c : ℝ) : ℂ) = ((1 / Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [c, Real.sqrt_mul hpi_pos.le]
    have hs0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hs0, hsqrt_pi_pos.ne']
  have hrew : Complex.exp ((Real.pi / 4 : ℂ) * I) * (Real.sqrt n : ℂ) *
      (((1 / c : ℝ) : ℂ) * ∫ w in (c * u_map (1 / 2))..(c * u_map B), Complex.exp (-I * (w : ℂ) ^ 2)) =
      Complex.exp ((Real.pi / 4 : ℂ) * I) * ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
        ∫ w in (c * u_map (1 / 2))..(c * u_map B), Complex.exp (-I * (w : ℂ) ^ 2) := by
    rw [mul_assoc (Complex.exp _), ← mul_assoc (Real.sqrt n : ℂ), hpref]; ring
  rw [hrew]
  have hnorm_pref : ‖Complex.exp ((Real.pi / 4 : ℂ) * I) * ((1 / Real.sqrt Real.pi : ℝ) : ℂ)‖ =
      1 / Real.sqrt Real.pi := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ((Real.pi / 4 : ℂ) * I).re = 0 := by simp [mul_re, div_ofNat_im]
    rw [this, Real.exp_zero, one_mul]
  have hcu_B : (1 / 4) * (1 + Real.sqrt n * |Real.log B|) ≤ 1 + c * |u_map B| := by
    have huB := (u_map_abs_bounds hB1 hB2).1
    have hlB := (log_abs_bounds hB1 hB2).2
    have h1 : |Real.log B| / 4 ≤ |u_map B| := by linarith
    have hc_ge : Real.sqrt n ≤ c := by
      simp only [c, Real.sqrt_mul hpi_pos.le]
      nlinarith [Real.sqrt_nonneg n]
    have h2 : Real.sqrt n * |Real.log B| / 4 ≤ c * |u_map B| := by
      calc Real.sqrt n * |Real.log B| / 4 = Real.sqrt n * (|Real.log B| / 4) := by ring
        _ ≤ c * |u_map B| := by gcongr
    linarith
  have htail_B : (4 / Real.sqrt Real.pi) / (1 + c * |u_map B|) ≤
      (16 / Real.sqrt Real.pi) / (1 + Real.sqrt n * |Real.log B|) := by
    have hpos1 : 0 < 1 + Real.sqrt n * |Real.log B| := by positivity
    have hpos2 : 0 < 1 + c * |u_map B| := by positivity
    calc (4 / Real.sqrt Real.pi) / (1 + c * |u_map B|)
        ≤ (4 / Real.sqrt Real.pi) / ((1 / 4) * (1 + Real.sqrt n * |Real.log B|)) := by gcongr
      _ = (16 / Real.sqrt Real.pi) / (1 + Real.sqrt n * |Real.log B|) := by field_simp [hsqrt_pi_pos.ne', hpos1.ne']; ring
  have hu_half_neg : u_map (1 / 2) ≤ 0 := by
    unfold u_map; rw [if_pos (by norm_num : (1 / 2 : ℝ) < 1)]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hu_half_abs : 1 / 4 ≤ |u_map (1 / 2)| := by
    have := (u_map_abs_bounds (x := 1 / 2) le_rfl (by norm_num)).1
    norm_num at this; exact this
  by_cases hB : 1 ≤ B
  · rw [if_pos hB]
    have huB_nn : 0 ≤ u_map B := by
      unfold u_map; rw [if_neg (not_lt.mpr hB)]; exact Real.sqrt_nonneg _
    have h1_eq : (1 : ℂ) = Complex.exp ((Real.pi / 4 : ℂ) * I) * ((1 / Real.sqrt Real.pi : ℝ) : ℂ) *
        ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * I)) := by
      have hexp : Complex.exp ((Real.pi / 4 : ℂ) * I) * Complex.exp (-(Real.pi / 4 : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      have hsr : ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, one_div_mul_cancel hsqrt_pi_pos.ne', Complex.ofReal_one]
      calc (1 : ℂ) = (Complex.exp ((Real.pi / 4 : ℂ) * I) * Complex.exp (-(Real.pi / 4 : ℂ) * I)) *
              (((1 / Real.sqrt Real.pi : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ)) := by rw [hexp, hsr, mul_one]
        _ = _ := by ring
    rw [h1_eq, ← mul_sub, norm_mul, hnorm_pref]
    have hstr := fresnel_straddle (A := c * u_map (1 / 2)) (C := c * u_map B)
      (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hu_half_neg) (mul_nonneg hc_pos.le huB_nn)
    rw [abs_mul, abs_of_pos hc_pos] at hstr
    have hhalf_bd : (4 / Real.sqrt Real.pi) / (1 + c * |u_map (1 / 2)|) ≤
        (16 / Real.sqrt Real.pi) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
      have hge : Real.sqrt n / 4 ≤ 1 + c * |u_map (1 / 2)| := by
        have hc_ge : Real.sqrt n ≤ c := by
          simp only [c, Real.sqrt_mul hpi_pos.le]; nlinarith [Real.sqrt_nonneg n]
        have : Real.sqrt n * (1 / 4) ≤ c * |u_map (1 / 2)| := by gcongr
        linarith
      have heq : (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt n := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, ← one_div]
      rw [heq]
      calc (4 / Real.sqrt Real.pi) / (1 + c * |u_map (1 / 2)|)
          ≤ (4 / Real.sqrt Real.pi) / (Real.sqrt n / 4) := by gcongr
        _ = (16 / Real.sqrt Real.pi) * (1 / Real.sqrt n) := by ring
    have hstr' : ‖(∫ w in (c * u_map (1 / 2))..(c * u_map B), Complex.exp (-I * (w : ℂ) ^ 2)) -
        (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℂ) * I)‖ ≤
        4 / (1 + c * |u_map (1 / 2)|) + 4 / (1 + c * |u_map B|) := by
      rwa [abs_of_nonneg huB_nn]
    calc 1 / Real.sqrt Real.pi * ‖_‖
        ≤ 1 / Real.sqrt Real.pi * (4 / (1 + c * |u_map (1 / 2)|) + 4 / (1 + c * |u_map B|)) := by gcongr
      _ = (4 / Real.sqrt Real.pi) / (1 + c * |u_map (1 / 2)|) +
          (4 / Real.sqrt Real.pi) / (1 + c * |u_map B|) := by ring
      _ ≤ (16 / Real.sqrt Real.pi) * (n : ℝ) ^ (-(1 / 2) : ℝ) +
          (16 / Real.sqrt Real.pi) / (1 + Real.sqrt n * |Real.log B|) := by linarith
  · rw [if_neg hB, sub_zero, norm_mul, hnorm_pref]
    push Not at hB
    have huB_np : u_map B ≤ 0 := by
      unfold u_map; rw [if_pos hB]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    have hmono : u_map (1 / 2) ≤ u_map B := by
      unfold u_map
      rw [if_pos (by norm_num : (1 / 2 : ℝ) < 1), if_pos hB]
      rw [neg_le_neg_iff]
      apply Real.sqrt_le_sqrt
      -- psi is decreasing on [1/2, 1] since psi' = log < 0
      have hd : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) B, HasDerivAt psi (Real.log t) t := by
        intro t ht; rw [Set.uIcc_of_le hB1] at ht; exact hasDerivAt_psi (by linarith [ht.1])
      have hint : IntervalIntegrable Real.log volume (1 / 2) B := by
        apply ContinuousOn.intervalIntegrable
        intro t ht; rw [Set.uIcc_of_le hB1] at ht
        exact (Real.continuousAt_log (by linarith [ht.1])).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      have hnp : ∫ t in (1 / 2 : ℝ)..B, Real.log t ≤ 0 := by
        have := intervalIntegral.integral_mono_on hB1 hint intervalIntegrable_const
          (fun t ht => Real.log_nonpos (by linarith [ht.1]) (by linarith [ht.2]))
        simpa using this
      linarith
    have htail := fresnel_tail_nonpos (a := c * u_map (1 / 2)) (c := c * u_map B)
      (mul_le_mul_of_nonneg_left hmono hc_pos.le) (mul_nonpos_of_nonneg_of_nonpos hc_pos.le huB_np)
    rw [abs_mul, abs_of_pos hc_pos] at htail
    calc 1 / Real.sqrt Real.pi * ‖_‖
        ≤ 1 / Real.sqrt Real.pi * (4 / (1 + c * |u_map B|)) := by gcongr
      _ = (4 / Real.sqrt Real.pi) / (1 + c * |u_map B|) := by ring
      _ ≤ (16 / Real.sqrt Real.pi) / (1 + Real.sqrt n * |Real.log B|) := htail_B
      _ ≤ (16 / Real.sqrt Real.pi) * (n : ℝ) ^ (-(1 / 2) : ℝ) +
          (16 / Real.sqrt Real.pi) / (1 + Real.sqrt n * |Real.log B|) := by
        have : 0 ≤ (16 / Real.sqrt Real.pi) * (n : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
        linarith

lemma integrand_eq (m n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
      (n : ℂ) ^ (-(5 / 4 - (t : ℂ) * I)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m =
    Complex.exp ((Real.pi / 4 : ℂ) * I) * ((amp m n t : ℝ) : ℂ) *
      Complex.exp (-((phi n t : ℝ) : ℂ) * I) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hcpow : (n : ℂ) ^ (-(5 / 4 - (t : ℂ) * I)) =
      (((n : ℝ) ^ (-(5 / 4) : ℝ) : ℝ) : ℂ) * Complex.exp (((t * Real.log n : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hn_ne, show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_log hn_pos.le,
      Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hlog_div : Real.log (t / (2 * Real.pi * n)) = Real.log (t / (2 * Real.pi)) - Real.log n := by
    rw [show t / (2 * Real.pi * n) = (t / (2 * Real.pi)) / n by ring,
      Real.log_div (by positivity) hn_pos.ne']
  rw [hcpow]
  simp only [amp, phi, Complex.ofReal_mul, Complex.ofReal_pow, hlog_div]
  have hexp_eq : Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
      Complex.exp ((t : ℂ) * (Real.log n : ℂ) * I) =
      Complex.exp ((Real.pi / 4 : ℂ) * I) *
        Complex.exp (-((t * (Real.log (t / (2 * Real.pi)) - Real.log n) - t : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc ↑((t / (2 * Real.pi)) ^ (3 / 4 : ℝ)) *
          Complex.exp (-(↑(t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4) * I)) *
          (↑((n : ℝ) ^ (-(5 / 4) : ℝ)) * Complex.exp ((t : ℂ) * (Real.log n : ℂ) * I)) *
          ↑(Real.log (t / (2 * Real.pi))) ^ m
      = ↑((t / (2 * Real.pi)) ^ (3 / 4 : ℝ)) * ↑((n : ℝ) ^ (-(5 / 4) : ℝ)) *
          ↑(Real.log (t / (2 * Real.pi))) ^ m *
          (Complex.exp (-(↑(t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4) * I)) *
            Complex.exp ((t : ℂ) * (Real.log n : ℂ) * I)) := by ring
    _ = ↑((t / (2 * Real.pi)) ^ (3 / 4 : ℝ)) * ↑((n : ℝ) ^ (-(5 / 4) : ℝ)) *
          ↑(Real.log (t / (2 * Real.pi))) ^ m *
          (Complex.exp ((Real.pi / 4 : ℂ) * I) *
            Complex.exp (-↑(t * (Real.log (t / (2 * Real.pi)) - Real.log n) - t) * I)) := by rw [hexp_eq]
    _ = _ := by ring

lemma mid_region_t (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ b : ℝ, Real.pi * n ≤ b → b ≤ 4 * Real.pi * n →
      ‖(Complex.exp ((Real.pi / 4 : ℂ) * I) *
          ∫ t in (Real.pi * n)..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) /
            (2 * Real.pi) -
          (if 2 * Real.pi * n ≤ b then (Real.log n : ℂ) ^ m else 0)‖ ≤
        C * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (b / (2 * Real.pi * n))|)) := by
  set C1 : ℝ := 2 * (3 / 4 + (m : ℝ)) * (2 + 28 / (2 * Real.pi))
  set C2 : ℝ := 12 + 5680 / (2 * Real.pi)
  set C3 : ℝ := 16 / Real.sqrt Real.pi
  set Csmall : ℝ := 4 * (3 * Real.pi * 16 * 2 ^ (3 / 4 : ℝ) + 1)
  refine ⟨max Csmall (C1 + C2 + C3), by positivity, fun n hn b hb1 hb2 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hc_pos : 0 < 2 * Real.pi * n := by positivity
  have hL : 1 ≤ 2 + Real.log n := by linarith
  by_cases hn16 : n < 16
  · -- Trivial bound for 1 ≤ n ≤ 15
    have hn_le16 : (n : ℝ) ≤ 16 := by exact_mod_cast hn16.le
    have hinv_ge : 1 / 4 ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
      have h1 : (16 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos hn_pos hn_le16 (by norm_num)
    have hamp_bd : ∀ t ∈ Set.uIoc (Real.pi * n) b,
        ‖(amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ ≤
          2 ^ (3 / 4 : ℝ) * (2 + Real.log n) ^ m := by
      intro t ht
      rw [Set.uIoc_of_le hb1] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hexp0 : Real.exp (-((phi n t : ℝ) : ℂ) * I).re = 1 := by simp
      rw [hexp0, mul_one]
      simp only [amp, abs_mul, abs_pow]
      have ht_pos : 0 < t := by linarith [ht.1, Real.pi_pos]
      have hdiv_le : t / (2 * Real.pi) ≤ 2 * n := by
        rw [div_le_iff₀ h2pi_pos]; linarith [ht.2]
      have hdiv_ge : (n : ℝ) / 2 ≤ t / (2 * Real.pi) := by
        rw [le_div_iff₀ h2pi_pos]; linarith [ht.1]
      have hpow_le : |(t / (2 * Real.pi)) ^ (3 / 4 : ℝ)| * |(n : ℝ) ^ (-(5 / 4) : ℝ)| ≤ 2 ^ (3 / 4 : ℝ) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
          abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
        have h1 : (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) ≤ (2 * n) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
        rw [Real.mul_rpow (by norm_num) hn_pos.le] at h1
        have h2 : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) ≤ 1 := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
        calc (t / (2 * Real.pi)) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ)
            ≤ 2 ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) := by gcongr
          _ = 2 ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ)) := by ring
          _ ≤ 2 ^ (3 / 4 : ℝ) * 1 := by gcongr
          _ = 2 ^ (3 / 4 : ℝ) := mul_one _
      have hlog_le : |Real.log (t / (2 * Real.pi))| ≤ 2 + Real.log n := by
        have hup : Real.log (t / (2 * Real.pi)) ≤ Real.log n + Real.log 2 := by
          rw [← Real.log_mul hn_pos.ne' (by norm_num), mul_comm (n : ℝ) 2]
          exact Real.log_le_log (by positivity) hdiv_le
        have hlo : Real.log n - Real.log 2 ≤ Real.log (t / (2 * Real.pi)) := by
          rw [← Real.log_div hn_pos.ne' (by norm_num)]
          exact Real.log_le_log (by positivity) hdiv_ge
        have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact mul_le_mul hpow_le (pow_le_pow_left₀ (abs_nonneg _) hlog_le m) (by positivity) (by positivity)
    have hint_bd : ‖∫ t in (Real.pi * n)..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)‖ ≤
        3 * Real.pi * 16 * 2 ^ (3 / 4 : ℝ) * (2 + Real.log n) ^ m := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hamp_bd
      rw [abs_of_nonneg (by linarith)] at h
      have hlen : b - Real.pi * n ≤ 3 * Real.pi * 16 := by nlinarith [Real.pi_pos]
      calc ‖∫ t in (Real.pi * n)..b, _‖
          ≤ 2 ^ (3 / 4 : ℝ) * (2 + Real.log n) ^ m * (b - Real.pi * n) := h
        _ ≤ 2 ^ (3 / 4 : ℝ) * (2 + Real.log n) ^ m * (3 * Real.pi * 16) := by gcongr
        _ = 3 * Real.pi * 16 * 2 ^ (3 / 4 : ℝ) * (2 + Real.log n) ^ m := by ring
    have hterm1 : ‖(Complex.exp ((Real.pi / 4 : ℂ) * I) *
        ∫ t in (Real.pi * n)..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) /
          (2 * Real.pi)‖ ≤ 3 * Real.pi * 16 * 2 ^ (3 / 4 : ℝ) * (2 + Real.log n) ^ m := by
      rw [norm_div, norm_mul, Complex.norm_exp]
      have hexp0 : ((Real.pi / 4 : ℂ) * I).re = 0 := by simp [mul_re, div_ofNat_im]
      rw [hexp0, Real.exp_zero, one_mul]
      have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
        linarith [Real.pi_gt_three]
      calc ‖∫ t in (Real.pi * n)..b, _‖ / ‖(2 * Real.pi : ℂ)‖
          ≤ ‖∫ t in (Real.pi * n)..b, _‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h2pi_ge1
        _ = ‖∫ t in (Real.pi * n)..b, _‖ := div_one _
        _ ≤ _ := hint_bd
    have hterm2 : ‖(if 2 * Real.pi * n ≤ b then (Real.log n : ℂ) ^ m else 0)‖ ≤ (2 + Real.log n) ^ m := by
      split_ifs
      · rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hlogn_nn]
        exact pow_le_pow_left₀ hlogn_nn (by linarith) m
      · simp; positivity
    have hpow_le : (2 + Real.log n) ^ m ≤ (2 + Real.log n) ^ (m + 1) :=
      pow_le_pow_right₀ hL (Nat.le_succ m)
    have hsecond_nn : 0 ≤ (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (b / (2 * Real.pi * n))|) := by
      positivity
    have hsub_le := norm_sub_le
      ((Complex.exp ((Real.pi / 4 : ℂ) * I) *
          ∫ t in (Real.pi * n)..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) / (2 * Real.pi))
      (if 2 * Real.pi * n ≤ b then (Real.log n : ℂ) ^ m else 0)
    have hcs : 3 * Real.pi * 16 * 2 ^ (3 / 4 : ℝ) + 1 = Csmall * (1 / 4) := by simp only [Csmall]; ring
    have hstep1 : (3 * Real.pi * 16 * 2 ^ (3 / 4 : ℝ) + 1) * (2 + Real.log n) ^ m ≤
        Csmall * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by
      rw [hcs]
      have h1 : Csmall * (1 / 4) * (2 + Real.log n) ^ m ≤ Csmall * (1 / 4) * (2 + Real.log n) ^ (m + 1) := by gcongr
      have h2 : Csmall * (1 / 4) * (2 + Real.log n) ^ (m + 1) ≤
          Csmall * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by gcongr
      linarith
    have hmax : Csmall ≤ max Csmall (C1 + C2 + C3) := le_max_left _ _
    have h1 : Csmall * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) ≤
        max Csmall (C1 + C2 + C3) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) := by gcongr
    have h2 : 0 ≤ max Csmall (C1 + C2 + C3) *
        ((2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (b / (2 * Real.pi * n))|)) := by positivity
    linarith
  · push Not at hn16
    set B : ℝ := b / (2 * Real.pi * n)
    have hB1 : 1 / 2 ≤ B := by simp only [B]; rw [le_div_iff₀ hc_pos]; linarith
    have hB2 : B ≤ 2 := by simp only [B]; rw [div_le_iff₀ hc_pos]; linarith
    -- Change of variable t = (2 * π * n) * x
    have hcov : (∫ t in (Real.pi * n)..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) /
        (2 * Real.pi) =
        (Real.sqrt n : ℂ) * ∫ x in (1 / 2 : ℝ)..B,
          (h_amp m n x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) := by
      have hmul := intervalIntegral.integral_comp_mul_left (a := 1 / 2) (b := B) (c := 2 * Real.pi * n)
        (f := fun t : ℝ => (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I))
      have ha_eq : (2 * Real.pi * n) * (1 / 2) = Real.pi * n := by ring
      have hb_eq : (2 * Real.pi * n) * B = b := mul_div_cancel₀ b hc_pos.ne'
      rw [ha_eq, hb_eq] at hmul
      -- hmul : ∫ x in (1/2)..B, f(c*x) = c⁻¹ • ∫ t in (π*n)..b, f(t)
      have hmul2 : ∫ t in (Real.pi * n)..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I) =
          ((2 * Real.pi * n : ℝ) : ℂ) * ∫ x in (1 / 2 : ℝ)..B,
            (amp m n ((2 * Real.pi * n) * x) : ℂ) *
              Complex.exp (-((phi n ((2 * Real.pi * n) * x) : ℝ) : ℂ) * I) := by
        rw [hmul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul]
        exact hc_pos.ne'
      rw [hmul2]
      have hcongr : ∫ x in (1 / 2 : ℝ)..B,
          (amp m n ((2 * Real.pi * n) * x) : ℂ) *
            Complex.exp (-((phi n ((2 * Real.pi * n) * x) : ℝ) : ℂ) * I) =
          (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ∫ x in (1 / 2 : ℝ)..B,
            (h_amp m n x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hB1] at hx
        have hx_pos : 0 < x := by linarith [hx.1]
        dsimp only
        have hamp_eq : amp m n ((2 * Real.pi * n) * x) = (n : ℝ) ^ (-(1 / 2) : ℝ) * h_amp m n x := by
          simp only [amp, h_amp]
          have hdiv : (2 * Real.pi * n) * x / (2 * Real.pi) = (n : ℝ) * x := by
            field_simp [h2pi_pos.ne']
          rw [hdiv, Real.mul_rpow hn_pos.le hx_pos.le, Real.log_mul hn_pos.ne' hx_pos.ne']
          have hpow : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc (n : ℝ) ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) *
                  (Real.log n + Real.log x) ^ m
              = ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ)) *
                  (x ^ (3 / 4 : ℝ) * (Real.log n + Real.log x) ^ m) := by ring
            _ = _ := by rw [hpow]
        have hexp_eq : Complex.exp (-((phi n ((2 * Real.pi * n) * x) : ℝ) : ℂ) * I) =
            Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) := by
          have hphi_eq : phi n ((2 * Real.pi * n) * x) = 2 * Real.pi * n * psi x - 2 * Real.pi * n := by
            simp only [phi, psi]
            rw [mul_div_cancel_left₀ x hc_pos.ne']
            ring
          rw [hphi_eq]
          have hsplit : -((2 * Real.pi * n * psi x - 2 * Real.pi * n : ℝ) : ℂ) * I =
              -((2 * Real.pi * n * psi x : ℝ) : ℂ) * I + (n : ℂ) * (2 * Real.pi * I) := by
            push_cast; ring
          rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
        rw [hamp_eq, hexp_eq, Complex.ofReal_mul]; ring
      rw [hcongr]
      have hcoef : ((2 * Real.pi * n : ℝ) : ℂ) * (((n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) / (2 * Real.pi : ℂ) =
          (Real.sqrt n : ℂ) := by
        rw [← Complex.ofReal_mul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_div]
        congr 1
        have h1 : (n : ℝ) * (n : ℝ) ^ (-(1 / 2) : ℝ) = Real.sqrt n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num)]; norm_num
        field_simp [h2pi_pos.ne']
        linarith
      rw [← mul_assoc, mul_div_right_comm, hcoef]
    have hcond : (2 * Real.pi * n ≤ b) ↔ (1 ≤ B) := by
      simp only [B, one_le_div hc_pos]
    rw [mul_div_assoc, hcov, if_congr hcond rfl rfl]
    -- Split h_amp = (h_amp - (log n)^m) + (log n)^m * (1 - u_deriv) + (log n)^m * u_deriv
    have hint_h : IntervalIntegrable (fun x : ℝ => (h_amp m n x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) volume (1 / 2) B := by
      apply ContinuousOn.intervalIntegrable
      intro x hx; rw [Set.uIcc_of_le hB1] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact ((Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_h_amp m n hx_pos).continuousAt).mul
        (Complex.continuous_exp.continuousAt.comp
          (((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.mul (hasDerivAt_psi hx_pos).continuousAt)).neg).mul
            continuousAt_const))).continuousWithinAt
    have hint_u : IntervalIntegrable (fun x : ℝ => (u_deriv x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) volume (1 / 2) B := by
      apply ContinuousOn.intervalIntegrable
      intro x hx; rw [Set.uIcc_of_le hB1] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      have huc : ContinuousWithinAt (fun t => (u_deriv t : ℂ)) (Set.uIcc (1 / 2) B) x :=
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (continuousOn_u_deriv x ⟨hx.1, hx.2.trans hB2⟩)).mono
          (by intro t ht; rw [Set.uIcc_of_le hB1] at ht; exact ⟨ht.1, ht.2.trans hB2⟩)
      exact huc.mul (Complex.continuous_exp.continuousAt.comp
        (((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (hasDerivAt_psi hx_pos).continuousAt)).neg).mul
          continuousAt_const)).continuousWithinAt
    have hint_1 : IntervalIntegrable (fun x : ℝ =>
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) volume (1 / 2) B := by
      apply ContinuousOn.intervalIntegrable
      intro x hx; rw [Set.uIcc_of_le hB1] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      exact (Complex.continuous_exp.continuousAt.comp
        (((Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul (hasDerivAt_psi hx_pos).continuousAt)).neg).mul
          continuousAt_const)).continuousWithinAt
    have hsplit_int : ∫ x in (1 / 2 : ℝ)..B,
        (h_amp m n x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) =
        (∫ x in (1 / 2 : ℝ)..B, ((h_amp m n x - (Real.log n) ^ m : ℝ) : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) +
        ((Real.log n : ℂ) ^ m) *
          (∫ x in (1 / 2 : ℝ)..B, ((1 - u_deriv x : ℝ) : ℂ) *
            Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) +
        ((Real.log n : ℂ) ^ m) *
          (∫ x in (1 / 2 : ℝ)..B, (u_deriv x : ℂ) *
            Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have hint_a : IntervalIntegrable (fun x : ℝ => ((h_amp m n x - (Real.log n) ^ m : ℝ) : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) volume (1 / 2) B := by
        have : (fun x : ℝ => ((h_amp m n x - (Real.log n) ^ m : ℝ) : ℂ) *
            Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) =
            (fun x : ℝ => (h_amp m n x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) -
              ((Real.log n : ℂ) ^ m) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) := by
          funext x; push_cast; ring
        rw [this]; exact hint_h.sub (hint_1.const_mul _)
      have hint_b : IntervalIntegrable (fun x : ℝ => (Real.log n : ℂ) ^ m *
          (((1 - u_deriv x : ℝ) : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I))) volume (1 / 2) B := by
        have : (fun x : ℝ => (Real.log n : ℂ) ^ m *
            (((1 - u_deriv x : ℝ) : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I))) =
            (fun x : ℝ => (Real.log n : ℂ) ^ m * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I) -
              (Real.log n : ℂ) ^ m * ((u_deriv x : ℂ) * Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I))) := by
          funext x; push_cast; ring
        rw [this]; exact (hint_1.const_mul _).sub (hint_u.const_mul _)
      rw [← intervalIntegral.integral_add hint_a hint_b,
        ← intervalIntegral.integral_add (hint_a.add hint_b) (hint_u.const_mul _)]
      apply intervalIntegral.integral_congr
      intro x _; dsimp only; push_cast; ring
    have hbig_eq : Complex.exp ((Real.pi / 4 : ℂ) * I) * ((Real.sqrt n : ℂ) *
        ∫ x in (1 / 2 : ℝ)..B, (h_amp m n x : ℂ) *
          Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) -
        (if 1 ≤ B then (Real.log n : ℂ) ^ m else 0) =
        Complex.exp ((Real.pi / 4 : ℂ) * I) *
          ((Real.sqrt n : ℂ) * ∫ x in (1 / 2 : ℝ)..B, ((h_amp m n x - (Real.log n) ^ m : ℝ) : ℂ) *
            Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) +
        (Real.log n : ℂ) ^ m * (Complex.exp ((Real.pi / 4 : ℂ) * I) *
          ((Real.sqrt n : ℂ) * ∫ x in (1 / 2 : ℝ)..B, ((1 - u_deriv x : ℝ) : ℂ) *
            Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I))) +
        (Real.log n : ℂ) ^ m *
          (Complex.exp ((Real.pi / 4 : ℂ) * I) * (Real.sqrt n : ℂ) *
            (∫ x in (1 / 2 : ℝ)..B, (u_deriv x : ℂ) *
              Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) -
            (if 1 ≤ B then (1 : ℂ) else 0)) := by
      rw [hsplit_int]
      split_ifs <;> ring
    rw [hbig_eq]
    have hexp1 : ‖Complex.exp ((Real.pi / 4 : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_exp]; simp [mul_re, div_ofNat_im]
    have hlogm : ‖(Real.log n : ℂ) ^ m‖ ≤ (2 + Real.log n) ^ m := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hlogn_nn]
      exact pow_le_pow_left₀ hlogn_nn (by linarith) m
    have he1 := mid_amp_err m n hn16 hB1 hB2
    have he2 := mid_phase_err n hn16 hB1 hB2
    have he3 := mid_fresnel_main n hn16 hB1 hB2
    set I1 : ℂ := ∫ x in (1 / 2 : ℝ)..B, ((h_amp m n x - (Real.log n) ^ m : ℝ) : ℂ) *
      Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)
    set I2 : ℂ := ∫ x in (1 / 2 : ℝ)..B, ((1 - u_deriv x : ℝ) : ℂ) *
      Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)
    set I3 : ℂ := Complex.exp ((Real.pi / 4 : ℂ) * I) * (Real.sqrt n : ℂ) *
      (∫ x in (1 / 2 : ℝ)..B, (u_deriv x : ℂ) *
        Complex.exp (-((2 * Real.pi * n * psi x : ℝ) : ℂ) * I)) -
      (if 1 ≤ B then (1 : ℂ) else 0)
    have ht1 : ‖Complex.exp ((Real.pi / 4 : ℂ) * I) * ((Real.sqrt n : ℂ) * I1)‖ ≤
        C1 * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by
      rw [norm_mul, hexp1, one_mul]
      simpa only [C1, show (8 + 20 : ℝ) = 28 by norm_num] using he1
    have ht2 : ‖(Real.log n : ℂ) ^ m * (Complex.exp ((Real.pi / 4 : ℂ) * I) * ((Real.sqrt n : ℂ) * I2))‖ ≤
        C2 * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by
      rw [norm_mul, norm_mul, hexp1, one_mul]
      have he2' : ‖(Real.sqrt n : ℂ) * I2‖ ≤ C2 * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) := by
        simpa only [C2, show (48 + 5632 : ℝ) = 5680 by norm_num] using he2
      calc ‖(Real.log n : ℂ) ^ m‖ * ‖(Real.sqrt n : ℂ) * I2‖
          ≤ (2 + Real.log n) ^ m * (C2 * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n)) := by gcongr
        _ = C2 * (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by rw [pow_succ]; ring
    have ht3 : ‖(Real.log n : ℂ) ^ m * I3‖ ≤
        C3 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log B|)) := by
      rw [norm_mul]
      have hpow_le : (2 + Real.log n) ^ m ≤ (2 + Real.log n) ^ (m + 1) :=
        pow_le_pow_right₀ hL (Nat.le_succ m)
      calc ‖(Real.log n : ℂ) ^ m‖ * ‖I3‖
          ≤ (2 + Real.log n) ^ m * (C3 * (n : ℝ) ^ (-(1 / 2) : ℝ) +
              C3 / (1 + Real.sqrt n * |Real.log B|)) := by gcongr
        _ = C3 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ m +
              (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log B|)) := by ring
        _ ≤ C3 * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
              (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log B|)) := by gcongr
    have hC_le : C1 + C2 + C3 ≤ max Csmall (C1 + C2 + C3) := le_max_right _ _
    have hC3_le : C3 ≤ max Csmall (C1 + C2 + C3) :=
      (by have : 0 ≤ C1 := by positivity
          have : 0 ≤ C2 := by positivity
          linarith : C3 ≤ C1 + C2 + C3).trans hC_le
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (C1 + C2 + C3) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) +
          C3 * ((2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log B|)) := by linarith
      _ ≤ max Csmall (C1 + C2 + C3) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) +
          max Csmall (C1 + C2 + C3) * ((2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log B|)) := by gcongr
      _ = max Csmall (C1 + C2 + C3) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
            (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log B|)) := by ring

theorem main_h2 :
    ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ T : ℝ, 8 ≤ T →
      ‖(∫ t : ℝ in (2 : ℝ)..T, (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
            (n : ℂ) ^ (-(5 / 4 - t * I)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
          (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0)‖ ≤
        C * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
          (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
            (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0)) := by
  intro m
  obtain ⟨Cmid, hCmid_nn, hmid⟩ := mid_region_t m
  set Cfar : ℝ := (2 + 4 / 3 * (3 / 4 + (m : ℝ))) / Real.log 2 + 4 / 3 / (Real.log 2) ^ 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCfar_nn : 0 ≤ Cfar := by positivity
  refine ⟨2 * Cfar + Cmid * (1 + 1 / Real.log 2), fun n hn T hT => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
    linarith [Real.pi_gt_three]
  have hexp1 : ‖Complex.exp ((Real.pi / 4 : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_exp]; simp [mul_re, div_ofNat_im]
  -- Rewrite original integral using integrand_eq
  have hrew : ∫ t : ℝ in (2 : ℝ)..T, (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
        (n : ℂ) ^ (-(5 / 4 - t * I)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m =
      Complex.exp ((Real.pi / 4 : ℂ) * I) *
        ∫ t in (2 : ℝ)..T, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (2 : ℝ) ≤ T)] at ht
    dsimp only
    rw [integrand_eq m n hn (by linarith [ht.1]), mul_assoc]
  rw [hrew]
  have hint_t : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable
    intro t ht; rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    exact ((Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_amp m n ht_pos).continuousAt).mul
      (Complex.continuous_exp.continuousAt.comp
        (((Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_phi hn ht_pos).continuousAt).neg).mul
          continuousAt_const))).continuousWithinAt
  have hfar_div : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      (∀ t ∈ Set.uIcc a b, Real.log 2 ≤ |Real.log (t / (2 * Real.pi * n))|) →
      ‖(Complex.exp ((Real.pi / 4 : ℂ) * I) *
        ∫ t in a..b, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) / (2 * Real.pi)‖ ≤
      Cfar * (n : ℝ) ^ (-(5 / 4) : ℝ) * b ^ (3 / 4 : ℝ) * (2 + Real.log b) ^ m := by
    intro a b ha hab hphi'
    rw [norm_div, norm_mul, hexp1, one_mul]
    calc ‖∫ t in a..b, _‖ / ‖(2 * Real.pi : ℂ)‖
        ≤ ‖∫ t in a..b, _‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h2pi_ge1
      _ = ‖∫ t in a..b, _‖ := div_one _
      _ ≤ _ := far_ibp m n hn ha hab hphi'
  have hleft_phi : ∀ b : ℝ, 2 ≤ b → b ≤ Real.pi * n →
      ∀ t ∈ Set.uIcc (2 : ℝ) b, Real.log 2 ≤ |Real.log (t / (2 * Real.pi * n))| := by
    intro b hb hb_le t ht
    rw [Set.uIcc_of_le hb] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hle : t / (2 * Real.pi * n) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [ht.2]
    have hlog : Real.log (t / (2 * Real.pi * n)) ≤ -Real.log 2 := by
      rw [← Real.log_inv, ← one_div]
      exact Real.log_le_log (by positivity) hle
    rw [abs_of_nonpos (by linarith)]; linarith
  have hright_phi : ∀ T' : ℝ, 4 * Real.pi * n ≤ T' →
      ∀ t ∈ Set.uIcc (4 * Real.pi * n) T', Real.log 2 ≤ |Real.log (t / (2 * Real.pi * n))| := by
    intro T' hT' t ht
    rw [Set.uIcc_of_le hT'] at ht
    have hge : 2 ≤ t / (2 * Real.pi * n) := by
      rw [le_div_iff₀ (by positivity)]; linarith [ht.1]
    have hlog : Real.log 2 ≤ Real.log (t / (2 * Real.pi * n)) := Real.log_le_log (by norm_num) hge
    rw [abs_of_nonneg (by linarith)]; exact hlog
  have hbase_nn : 0 ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m := by
    have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    positivity
  by_cases hT_lt : T < Real.pi * n
  · -- Case 1: T < π * n
    rw [if_neg (by linarith : ¬ 2 * Real.pi * n ≤ T), if_neg (not_le.mpr hT_lt), sub_zero, add_zero]
    have h1 := hfar_div 2 T le_rfl (by linarith) (hleft_phi T (by linarith) hT_lt.le)
    have hC : Cfar ≤ 2 * Cfar + Cmid * (1 + 1 / Real.log 2) := by
      have : 0 ≤ Cmid * (1 + 1 / Real.log 2) := by positivity
      linarith
    calc ‖_‖ ≤ Cfar * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hbase_nn
  · -- Case 2: π * n ≤ T
    push Not at hT_lt
    rw [if_pos hT_lt]
    have hpi_n_ge2 : 2 ≤ Real.pi * n := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_gt_three]
    have hleft := hfar_div 2 (Real.pi * n) le_rfl hpi_n_ge2 (hleft_phi (Real.pi * n) hpi_n_ge2 le_rfl)
    have hleft_T : Cfar * (n : ℝ) ^ (-(5 / 4) : ℝ) * (Real.pi * n) ^ (3 / 4 : ℝ) * (2 + Real.log (Real.pi * n)) ^ m ≤
        Cfar * (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m := by
      have h1 : (Real.pi * n) ^ (3 / 4 : ℝ) ≤ T ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hT_lt (by norm_num)
      have hln : 0 ≤ Real.log (Real.pi * n) := Real.log_nonneg (by linarith)
      have h2 : (2 + Real.log (Real.pi * n)) ^ m ≤ (2 + Real.log T) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.log_le_log (by positivity) hT_lt]) m
      have h2nn : 0 ≤ (2 + Real.log (Real.pi * n)) ^ m := by positivity
      gcongr
    have hmid_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) := by
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      positivity
    have htail_nn : 0 ≤ (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) := by
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      positivity
    by_cases hT_mid : T ≤ 4 * Real.pi * n
    · -- Subcase 2a: π * n ≤ T ≤ 4 * π * n
      have hsplit : ∫ t in (2 : ℝ)..T, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I) =
          (∫ t in (2 : ℝ)..(Real.pi * n), (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) +
          (∫ t in (Real.pi * n)..T, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) :=
        (intervalIntegral.integral_add_adjacent_intervals (hint_t 2 (Real.pi * n) le_rfl hpi_n_ge2)
          (hint_t (Real.pi * n) T hpi_n_ge2 hT_lt)).symm
      rw [hsplit, mul_add, add_div, add_sub_assoc]
      have hm := hmid n hn T hT_lt hT_mid
      have hC1 : Cfar ≤ 2 * Cfar + Cmid * (1 + 1 / Real.log 2) := by
        have : 0 ≤ Cmid * (1 + 1 / Real.log 2) := by positivity
        linarith
      have hC2 : Cmid ≤ 2 * Cfar + Cmid * (1 + 1 / Real.log 2) := by
        have : 0 ≤ Cmid / Real.log 2 := by positivity
        have hmul : Cmid * (1 + 1 / Real.log 2) = Cmid + Cmid / Real.log 2 := by ring
        linarith
      have hleft_le : ‖(Complex.exp ((Real.pi / 4 : ℂ) * I) *
            ∫ t in (2 : ℝ)..(Real.pi * n), (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) /
              (2 * Real.pi)‖ ≤
          Cfar * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by
        have := hleft.trans hleft_T; linarith
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ Cfar * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) +
            Cmid * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
              (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|)) := by linarith
        _ ≤ (2 * Cfar + Cmid * (1 + 1 / Real.log 2)) *
              ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) +
            (2 * Cfar + Cmid * (1 + 1 / Real.log 2)) *
              ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
                (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|)) := by
            gcongr
        _ = _ := by ring
    · -- Subcase 2b: 4 * π * n < T
      push Not at hT_mid
      have h4pi_ge : Real.pi * n ≤ 4 * Real.pi * n := by nlinarith [Real.pi_pos]
      have h2pi_le : 2 * Real.pi * n ≤ T := by nlinarith [Real.pi_pos]
      have h2pi_le4 : 2 * Real.pi * n ≤ 4 * Real.pi * n := by nlinarith [Real.pi_pos]
      have hsplit : ∫ t in (2 : ℝ)..T, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I) =
          (∫ t in (2 : ℝ)..(Real.pi * n), (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) +
          (∫ t in (Real.pi * n)..(4 * Real.pi * n), (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) +
          (∫ t in (4 * Real.pi * n)..T, (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hint_t 2 (Real.pi * n) le_rfl hpi_n_ge2)
          (hint_t (Real.pi * n) (4 * Real.pi * n) hpi_n_ge2 h4pi_ge)]
        rw [intervalIntegral.integral_add_adjacent_intervals (hint_t 2 (4 * Real.pi * n) le_rfl (by linarith))
          (hint_t (4 * Real.pi * n) T (by linarith) hT_mid.le)]
      rw [hsplit, mul_add, mul_add, add_div, add_div, if_pos h2pi_le]
      set F : ℝ → ℂ := fun t => (amp m n t : ℂ) * Complex.exp (-((phi n t : ℝ) : ℂ) * I)
      have hrearr : (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (2 : ℝ)..(Real.pi * n), F t) / (2 * Real.pi) +
          (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (Real.pi * n)..(4 * Real.pi * n), F t) / (2 * Real.pi) +
          (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (4 * Real.pi * n)..T, F t) / (2 * Real.pi) -
          (Real.log n : ℂ) ^ m =
          (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (2 : ℝ)..(Real.pi * n), F t) / (2 * Real.pi) +
          (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (4 * Real.pi * n)..T, F t) / (2 * Real.pi) +
          ((Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (Real.pi * n)..(4 * Real.pi * n), F t) / (2 * Real.pi) -
            (if 2 * Real.pi * n ≤ 4 * Real.pi * n then (Real.log n : ℂ) ^ m else 0)) := by
        rw [if_pos h2pi_le4]; ring
      rw [hrearr]
      have hright := hfar_div (4 * Real.pi * n) T (by linarith) hT_mid.le (hright_phi T hT_mid.le)
      have hm := hmid n hn (4 * Real.pi * n) h4pi_ge le_rfl
      -- Bound the extra (2 + log n)^m / (1 + √n * log 2) term by (1 / log 2) * n^(-1/2) * (2 + log n)^(m+1)
      have hlog_4 : Real.log ((4 * Real.pi * n) / (2 * Real.pi * n)) = Real.log 2 := by
        congr 1; field_simp [Real.pi_pos.ne', hn_pos.ne']; ring
      rw [hlog_4, abs_of_pos hlog2] at hm
      have hextra : (2 + Real.log n) ^ m / (1 + Real.sqrt n * Real.log 2) ≤
          (1 / Real.log 2) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) := by
        have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
        have hpow_le : (2 + Real.log n) ^ m ≤ (2 + Real.log n) ^ (m + 1) :=
          pow_le_pow_right₀ (by linarith) (Nat.le_succ m)
        have hden : Real.sqrt n * Real.log 2 ≤ 1 + Real.sqrt n * Real.log 2 := by linarith
        have heq : (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt n := by
          rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le, ← one_div]
        rw [heq]
        calc (2 + Real.log n) ^ m / (1 + Real.sqrt n * Real.log 2)
            ≤ (2 + Real.log n) ^ (m + 1) / (Real.sqrt n * Real.log 2) := by gcongr
          _ = (1 / Real.log 2) * (1 / Real.sqrt n * (2 + Real.log n) ^ (m + 1)) := by ring
      have hmid_simp : Cmid * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
            (2 + Real.log n) ^ m / (1 + Real.sqrt n * Real.log 2)) ≤
          Cmid * (1 + 1 / Real.log 2) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) := by
        calc Cmid * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
              (2 + Real.log n) ^ m / (1 + Real.sqrt n * Real.log 2))
            ≤ Cmid * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
              (1 / Real.log 2) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1))) := by gcongr
          _ = _ := by ring
      have hC1 : 2 * Cfar ≤ 2 * Cfar + Cmid * (1 + 1 / Real.log 2) := by
        have : 0 ≤ Cmid * (1 + 1 / Real.log 2) := by positivity
        linarith
      have hC2 : Cmid * (1 + 1 / Real.log 2) ≤ 2 * Cfar + Cmid * (1 + 1 / Real.log 2) := by linarith
      set A1 : ℂ := (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (2 : ℝ)..(Real.pi * n), F t) / (2 * Real.pi)
      set A2 : ℂ := (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (4 * Real.pi * n)..T, F t) / (2 * Real.pi)
      set A3 : ℂ := (Complex.exp ((Real.pi / 4 : ℂ) * I) * ∫ t in (Real.pi * n)..(4 * Real.pi * n), F t) / (2 * Real.pi) -
          (if 2 * Real.pi * n ≤ 4 * Real.pi * n then (Real.log n : ℂ) ^ m else 0)
      have htri : ‖A1 + A2 + A3‖ ≤ ‖A1‖ + ‖A2‖ + ‖A3‖ := by
        linarith [norm_add_le (A1 + A2) A3, norm_add_le A1 A2]
      have hA1 : ‖A1‖ ≤ Cfar * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by
        have := hleft.trans hleft_T; linarith
      have hA2 : ‖A2‖ ≤ Cfar * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by
        linarith [hright]
      have hA3 : ‖A3‖ ≤ Cmid * (1 + 1 / Real.log 2) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) :=
        hm.trans hmid_simp
      have h1 : 2 * Cfar * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) ≤
          (2 * Cfar + Cmid * (1 + 1 / Real.log 2)) *
            ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) :=
        mul_le_mul_of_nonneg_right hC1 hbase_nn
      have h2 : Cmid * (1 + 1 / Real.log 2) * ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1)) ≤
          (2 * Cfar + Cmid * (1 + 1 / Real.log 2)) *
            ((n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
              (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|)) := by
        have h2a := mul_le_mul_of_nonneg_right hC2 hmid_nn
        have h2b : 0 ≤ (2 * Cfar + Cmid * (1 + 1 / Real.log 2)) *
            ((2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|)) := by positivity
        linarith
      change ‖A1 + A2 + A3‖ ≤ _
      linarith

end
end StationaryH2


private theorem rollup_child_2 : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1.H2 :=
  StationaryH2.main_h2
end RollupPart2

-- From proofs/arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H3.lean
section RollupPart3
-- Step arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H3: hypothesis H3 of reduction arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1
-- Credit: @Deldor14
-- H3 := ∀ k m : ℕ, ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →     Summable (fun n : ℕ => (1 + Real.log n) ^ k *       ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +         (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +           (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))) ∧     ∑' n : ℕ, (1 + Real.log n) ^ k *       ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +         (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +           (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0)) ≤       C * (T ^ (3 / 4 : ℝ) * Real.log T ^ m)

open Real
open OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1

namespace MomentBound
noncomputable section

def W (j : ℤ) := 1 / |(j : ℝ) + 1/2| ^ (9/8 : ℝ)
lemma wp (j : ℤ) : 0 ≤ W j := by unfold W; positivity
lemma hd (j : ℤ) : 0 < |(j : ℝ) + 1/2| := by
  apply abs_pos.mpr
  rcases le_or_gt 0 j with h|h
  · have : (0:ℝ) ≤ j := by exact_mod_cast h
    linarith
  · have : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith

lemma wrap {T y : ℝ} (ht : 8 ≤ T) (j : ℤ)
    (ha : |(j:ℝ)+1/2| ≤ T)
    (hb : |(j:ℝ)+1/2| * y ≤ 2 * √T) :
    y ≤ 2 * T ^ (5/8:ℝ) * W j := by
  have hp : 0 < T := by linarith
  unfold W
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by have := hd j; positivity)]
  rw [show (9/8:ℝ) = 1 + 1/8 by norm_num, Real.rpow_add (hd j), Real.rpow_one,
    show (5/8:ℝ) = 1/2 + 1/8 by norm_num, Real.rpow_add hp, ← sqrt_eq_rpow]
  rw [← mul_assoc, mul_comm y, ← mul_assoc]
  exact mul_le_mul hb (Real.rpow_le_rpow (abs_nonneg _) ha (by norm_num)) (by positivity) (by positivity)

lemma close {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (h : x ≤ 2*n) :
    |(⌊x⌋:ℝ) - n + 1/2| ≤ 1 + 2*n * |log (x/n)| := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  have hl := log_le_sub_one_of_pos (div_pos hx hn)
  have hu := one_sub_inv_le_log_of_pos (div_pos hx hn)
  rw [inv_div] at hu
  have h₃ := mul_le_mul_of_nonneg_right (hu.trans (le_abs_self _)) hx.le
  have h₄ := mul_le_mul_of_nonneg_right ((neg_le_abs (log (x/n)))) hn.le
  have h₅ := mul_le_mul_of_nonneg_right hl hn.le
  rw [sub_mul, div_mul_cancel₀ _ hx.ne'] at h₃
  rw [sub_mul, div_mul_cancel₀ _ hn.ne'] at h₅
  have h₆ := mul_le_mul_of_nonneg_right h (abs_nonneg (log (x/n)))
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hn.le (abs_nonneg (log (x/n)))]

lemma resonance {T n x : ℝ} (ht : 8 ≤ T) (hn : 0 < n) (hnT : n ≤ T)
    (hx : 0 < x) (hxt : x ≤ T/2) (hn1 : 1 ≤ n) :
    |(if x ≤ 2*n then (⌊x⌋:ℝ) - n else -n) + 1/2| ≤ T ∧
    |(if x ≤ 2*n then (⌊x⌋:ℝ) - n else -n) + 1/2| ≤
      2 * √T * (1 + √n * |log (x/n)|) := by
  have hrt : 1 ≤ √T := by exact (Real.one_le_sqrt.mpr (by linarith : 1 ≤ T))
  have hr : n ≤ √T * √n := by
    calc n = √n * √n := (Real.mul_self_sqrt hn.le).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnT) (by positivity)
  have hu := mul_le_mul_of_nonneg_right hr (abs_nonneg (log (x/n)))
  split_ifs with h
  · have hf : (0:ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx.le
    exact ⟨abs_le.mpr (by constructor <;> linarith [Int.floor_le x]),by linarith [close hx hn h]⟩
  · rw [abs_of_nonpos (by linarith : -n+1/2 ≤ 0)]
    have hl := one_sub_inv_le_log_of_pos (div_pos hx hn)
    rw [inv_div] at hl
    have ha : 1/2 ≤ |log (x/n)| := by
      have : n/x ≤ 1/2 := (div_le_iff₀ hx).mpr (by linarith)
      linarith [le_abs_self (log (x/n))]
    exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left ha hn.le]⟩

def D (T : ℝ) (n : ℕ) := W (-(n:ℤ)) + W (⌊T/(2*π)⌋ - n)
lemma dp (T : ℝ) (n : ℕ) : 0 ≤ D T n := add_nonneg (wp _) (wp _)
lemma wle (T : ℝ) (n : ℕ) : W (-(n:ℤ)) ≤ D T n := le_add_of_nonneg_right (wp _)

lemma kernels {T : ℝ} (ht : 8 ≤ T) (n : ℕ) (h : π*n ≤ T) :
    (n:ℝ) ^ (-(1/2):ℝ) ≤ 2*T^(5/8:ℝ)*D T n ∧
    1 / (1 + √(n:ℝ) * |log (T/(2*π*n))|) ≤ 2*T^(5/8:ℝ)*D T n := by
  have ht0 : 0 < T := by linarith
  have hnT : (n:ℝ) ≤ T := by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]
  have hrt : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left (wle T n) (show 0 ≤ 2*T^(5/8:ℝ) by positivity)
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have hb : (1:ℝ) ≤ 2*T^(5/8:ℝ)*D T 0 := by
      refine le_trans (wrap ht (0:ℤ) ?_ ?_) (by simpa using he)
      · norm_num; linarith
      · norm_num; linarith
    norm_num [Real.zero_rpow] at *
    exact ⟨by linarith, hb⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  constructor
  · refine le_trans (wrap ht (-(n:ℤ)) ?_ ?_) he
    · push_cast
      exact abs_le.mpr (by constructor <;> linarith)
    · push_cast
      rw [Real.rpow_neg hn0.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hs := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnT) (Real.sqrt_nonneg (n:ℝ))
      rw [Real.mul_self_sqrt hn0.le] at hs
      rw [abs_of_nonpos (by linarith : -(n:ℝ)+1/2 ≤ 0)]
      linarith
  · let x := T/(2*π)
    have hx : 0 < x := by unfold x; positivity
    have hxt : x ≤ T/2 := by
      unfold x
      rw [div_le_iff₀ (by positivity : 0 < 2*π)]
      nlinarith [Real.pi_gt_three]
    let j : ℤ := if x ≤ 2*n then ⌊x⌋ - n else -(n:ℤ)
    have hej : W j ≤ D T n := by
      dsimp [j]
      split
      · exact le_add_of_nonneg_left (wp _)
      · exact wle T n
    have hj : (j:ℝ) = if x ≤ 2*n then (⌊x⌋:ℝ) - n else -(n:ℝ) := by
      unfold j; split <;> push_cast <;> rfl
    obtain ⟨ha,hb⟩ := resonance ht hn0 hnT hx hxt hn1
    refine le_trans (wrap ht j ?_ ?_) (mul_le_mul_of_nonneg_left hej (by positivity))
    · rw [hj]; exact ha
    · rw [hj, ← div_div, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      exact hb

lemma logT {T : ℝ} (ht : 8 ≤ T) : 1 ≤ log T := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2*2) (by linarith : 2*2 ≤ T)
  rw [Real.log_mul (by norm_num) (by norm_num)] at hh
  linarith [Real.log_two_gt_d9]

lemma slow (k m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 8 ≤ T → ∀ n : ℕ, π*n ≤ T →
    (1+log n)^k * (2+log n)^m ≤ B*T^(1/8:ℝ) := by
  obtain ⟨A,hA,h⟩ := logpow_le (k+m)
  refine ⟨2^m*(1+A),by positivity,?_⟩
  intro T ht n hn
  have ht1 : 1 ≤ T := by linarith
  have htp : 0 < T := by linarith
  have hT := Real.one_le_rpow ht1 (by norm_num : (0:ℝ) ≤ 1/8)
  have hl := Real.log_natCast_nonneg n
  have hnT : (n:ℝ) ≤ T := by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]
  have hB : (1+log n)^(k+m) ≤ (1+A)*T^(1/8:ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn0
    · simp only [Nat.cast_zero, Real.log_zero, add_zero, one_pow]
      nlinarith
    · exact (h n hn0).trans (mul_le_mul (by linarith)
        (Real.rpow_le_rpow (by positivity) hnT (by norm_num)) (by positivity) (by positivity))
  calc
    _ ≤ (1+log n)^k * (2*(1+log n))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity)
    _ = 2^m * (1+log n)^(k+m) := by rw [pow_add, mul_pow]; ring
    _ ≤ _ := by rw [mul_assoc (2^m:ℝ) (1+A)]; exact mul_le_mul_of_nonneg_left hB (by positivity)

lemma tail (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, ∀ n : ℕ,
    (1+log n)^k * (n:ℝ)^(-(5/4):ℝ) ≤ A * D T n := by
  obtain ⟨A,hA,h⟩ := logpow_le k
  refine ⟨A,hA,?_⟩
  intro T n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have := dp T 0
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num : (-(5/4):ℝ) ≠ 0), mul_zero]
    positivity
  have hn0 : (0:ℝ) < n := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (A * (n:ℝ)^(1/8:ℝ)) * (n:ℝ)^(-(5/4):ℝ) :=
      mul_le_mul_of_nonneg_right (h n hn) (by positivity)
    _ = A * (1 / (n:ℝ)^(9/8:ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hn0,show (1/8+ -(5/4):ℝ) = -(9/8) by norm_num,
        Real.rpow_neg hn0.le, one_div]
    _ ≤ A * W (-(n:ℤ)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      unfold W
      apply one_div_le_one_div_of_le (by have := hd (-(n:ℤ)); positivity)
      apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
      push_cast
      exact abs_le.mpr (by constructor <;> linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left (wle T n) hA

lemma boundSeries (T : ℝ) :
    Summable (D T) ∧ ∑' n, D T n ≤ 2 * ∑' j, W j := by
  have h : Summable W := (Real.summable_one_div_int_add_rpow (1/2) (9/8)).mpr (by norm_num)
  have gen (f : ℕ → ℤ) (hi : Function.Injective f) :
      Summable (fun n => W (f n)) ∧ ∑' n, W (f n) ≤ ∑' j, W j := by
    have hc := h.comp_injective hi
    exact ⟨hc, Summable.tsum_le_tsum_of_inj f hi (fun j _ => wp j) (fun _ => le_rfl) hc h⟩
  obtain ⟨h₁,b₁⟩ := gen (fun n => -(n:ℤ)) (by intro a b h; simp at h; exact h)
  obtain ⟨h₂,b₂⟩ := gen (fun n => ⌊T/(2*π)⌋ - (n:ℤ)) (by intro a b h; simp at h; exact h)
  refine ⟨h₁.add h₂, ?_⟩
  unfold D
  rw [h₁.tsum_add h₂]
  linarith

def cut (m : ℕ) (T : ℝ) (n : ℕ) :=
  if π*n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + log n) ^ (m + 1) +
      (2 + log n) ^ m / (1 + √(n:ℝ) * |log (T / (2 * π * n))|) else 0

def term (k m : ℕ) (T : ℝ) (n : ℕ) :=
  (1 + log n)^k * ((n:ℝ)^(-(5/4):ℝ) * T^(3/4:ℝ) * (2+log T)^m + cut m T n)

lemma error (k m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 8 ≤ T → ∀ n : ℕ,
    (1+log n)^k * cut m T n ≤ C * T^(3/4:ℝ) * D T n := by
  obtain ⟨B,hB,b⟩ := slow k (m+1)
  obtain ⟨A,hA,a⟩ := slow k m
  refine ⟨2*(B+A),by positivity,?_⟩
  intro T ht n
  have ht0 : 0 < T := by linarith
  have hd0 := dp T n
  have hl := log_natCast_nonneg n
  unfold cut
  split_ifs with h
  · obtain ⟨h₁,h₂⟩ := kernels ht n h
    calc
      _ = ((1+log n)^k * (2+log n)^(m+1)) * (n:ℝ)^(-(1/2):ℝ) +
          ((1+log n)^k * (2+log n)^m) * (1 / (1 + √(n:ℝ) * |log (T/(2*π*n))|)) := by ring
      _ ≤ B*T^(1/8:ℝ) * (2*T^(5/8:ℝ)*D T n) + A*T^(1/8:ℝ) * (2*T^(5/8:ℝ)*D T n) :=
        add_le_add (mul_le_mul (b T ht n h) h₁ (by positivity) (by positivity))
          (mul_le_mul (a T ht n h) h₂ (by positivity) (by positivity))
      _ = _ := by
        rw [show (3/4:ℝ) = 1/8 + 5/8 by norm_num,Real.rpow_add ht0]
        ring
  · rw [mul_zero]; positivity

lemma full (k m : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →
    Summable (term k m T) ∧ ∑' n, term k m T n ≤ C * (T^(3/4:ℝ) * log T ^ m) := by
  obtain ⟨A,hA,a⟩ := tail k
  obtain ⟨B,hB,b⟩ := error k m
  refine ⟨(A * 3^m + B) * (2 * ∑' j, W j), ?_⟩
  intro T ht
  have ht0 : 0 < T := by linarith
  have ht1 := logT ht
  have ht2 : 0 ≤ log T := by linarith
  have he : (2 + log T)^m ≤ 3^m * log T^m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  let M := (A * 3^m + B) * (T^(3/4:ℝ) * log T ^ m)
  have hm : 0 ≤ M := by unfold M; positivity
  have hnon (n : ℕ) : 0 ≤ term k m T n := by
    have := log_natCast_nonneg n
    unfold term cut
    split <;> positivity
  have hle (n : ℕ) : term k m T n ≤ M * D T n := by
    have := dp T n
    have h₁ := mul_le_mul
      (mul_le_mul_of_nonneg_right (a T n) (show 0 ≤ T^(3/4:ℝ) by positivity))
      he (by positivity) (by positivity)
    have h₂ := le_mul_of_one_le_right
      (show 0 ≤ B * T^(3/4:ℝ) * D T n by positivity) (one_le_pow₀ ht1 (n := m))
    unfold term M
    rw [mul_add]
    calc
      _ ≤ A * D T n * T^(3/4:ℝ) * (3^m * log T^m) +
          B * T^(3/4:ℝ) * D T n * log T^m := by
        apply add_le_add _ ((b T ht n).trans h₂)
        convert h₁ using 1
        ring
      _ = _ := by ring
  obtain ⟨hs,hbound⟩ := boundSeries T
  have hsum := Summable.of_nonneg_of_le hnon hle (hs.mul_left M)
  refine ⟨hsum, (hsum.tsum_le_tsum hle (hs.mul_left M)).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hbound hm).trans ?_
  unfold M
  exact le_of_eq (by ring)

end
end MomentBound

private theorem rollup_child_3 : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1.H3 := by
  exact MomentBound.full
end RollupPart3


theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H1 := OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1.rollup_reduction_main rollup_child_1 rollup_child_2 rollup_child_3
