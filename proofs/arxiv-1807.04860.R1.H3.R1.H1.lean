import OMAReductions.R_arxiv_1807_04860_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.P_arxiv_1807_04860_R1_H3_R1_H1

open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal NNReal Topology

noncomputable def pa (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

lemma pa_nonneg (n : ℕ) : 0 ≤ pa n := by
  unfold pa; split_ifs
  · exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
  · exact le_rfl

set_option maxHeartbeats 4000000 in
open ArithmeticFunction ArithmeticFunction.vonMangoldt in
lemma Qbound : ∃ C : ℝ, 1 ≤ C ∧ ∀ s δ : ℝ, 0 < s → s ≤ 1 → |δ| ≤ 1 →
    Summable (fun n : ℕ => pa n * (n:ℝ) ^ (-s)) ∧
    |∑' n : ℕ, pa n * (n:ℝ) ^ (-s) * Real.cos (δ * Real.log n) - s / (s ^ 2 + δ ^ 2)| ≤ C := by
  have hcont := continuousOn_LFunctionResidueClassAux (q := 1) (1 : ZMod 1)
  have hK : IsCompact (Set.Icc (1:ℝ) 2 ×ℂ Set.Icc (-1:ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hcont.mono (by
    intro z hz; exact hz.1.1))
  have hΛ : ∀ n : ℕ, residueClass (1 : ZMod 1) n = ArithmeticFunction.vonMangoldt n := by
    intro n
    unfold residueClass
    rw [Set.indicator_of_mem]
    exact Subsingleton.elim (α := ZMod 1) _ _
  have hnp := summable_residueClass_non_primes_div (q := 1) (a := (1 : ZMod 1))
  simp only [hΛ] at hnp
  set D := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n:ℝ) with hD
  have hnn : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n:ℝ) := by
    intro n; split_ifs
    · simp
    · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)
  refine ⟨max 1 (C0 + D), le_max_left _ _, ?_⟩
  intro s δ hs hs1 hδ
  set z : ℂ := (1 + s : ℝ) + (δ : ℝ) * Complex.I with hz
  have hzre : z.re = 1 + s := by simp [hz]
  have hzim : z.im = δ := by simp [hz]
  have hzgt : 1 < z.re := by rw [hzre]; linarith
  have hsum : LSeriesSummable (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z :=
    LSeriesSummable_vonMangoldt hzgt
  have hterm : ∀ n : ℕ, (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z n).re =
      ArithmeticFunction.vonMangoldt n / n * (n:ℝ) ^ (-s) * Real.cos (δ * Real.log n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hnc : ((n:ℝ):ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
    rw [LSeries.term_of_ne_zero hn.ne']
    have e1 : ((n:ℂ)) ^ z = ((n:ℝ) ^ (1 + s) : ℝ) * Complex.exp ((δ * Real.log n : ℝ) * Complex.I) := by
      rw [show (n:ℂ) = ((n:ℝ):ℂ) by simp, Complex.cpow_def_of_ne_zero hnc, hz, mul_add,
        Complex.exp_add, Complex.ofReal_cpow hn'.le, Complex.cpow_def_of_ne_zero hnc]
      congr 2
      rw [← Complex.ofReal_log hn'.le]; push_cast; ring
    rw [e1, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, show -(((δ * Real.log n : ℝ):ℂ) * Complex.I) =
        ((-(δ * Real.log n) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Real.rpow_add hn', Real.rpow_neg hn'.le, Real.rpow_one]
    field_simp
  have hnorm : ∀ n : ℕ, ‖LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z n‖ =
      ArithmeticFunction.vonMangoldt n / n * (n:ℝ) ^ (-s) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [LSeries.norm_term_eq, if_neg hn.ne', hzre, Real.rpow_add hn', Real.rpow_neg hn'.le,
      Real.rpow_one, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    field_simp
  have hS : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / n * (n:ℝ) ^ (-s)) := by
    have := hsum.norm
    exact this.congr hnorm
  have hpw : ∀ n : ℕ, (n:ℝ) ^ (-s) ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  have hpw0 : ∀ n : ℕ, 0 ≤ (n:ℝ) ^ (-s) := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsplit : ∀ n : ℕ, pa n + (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n:ℝ) = ArithmeticFunction.vonMangoldt n / n := by
    intro n; unfold pa
    by_cases h : n.Prime
    · simp [h, vonMangoldt_apply_prime h]
    · simp [h]
  have hpaS : Summable (fun n : ℕ => pa n * (n:ℝ) ^ (-s)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (pa_nonneg n) (hpw0 n)) (fun n => ?_) hS
    apply mul_le_mul_of_nonneg_right _ (hpw0 n)
    rw [← hsplit n]; linarith [hnn n]
  refine ⟨hpaS, ?_⟩
  have hcosb : ∀ (f : ℕ → ℝ) , (∀ n, 0 ≤ f n) → Summable f →
      Summable (fun n : ℕ => f n * Real.cos (δ * Real.log n)) := by
    intro f hf hfs
    refine Summable.of_norm_bounded hfs fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf n)]
    exact mul_le_of_le_one_right (hf n) (Real.abs_cos_le_one _)
  set r : ℕ → ℝ := fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n:ℝ) * (n:ℝ) ^ (-s) with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => mul_nonneg (hnn n) (hpw0 n)
  have hrle : ∀ n, r n ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n:ℝ) :=
    fun n => mul_le_of_le_one_right (hnn n) (hpw n)
  have hrS : Summable r := Summable.of_nonneg_of_le hr0 hrle hnp
  have hA := hcosb _ (fun n => mul_nonneg (pa_nonneg n) (hpw0 n)) hpaS
  have hB := hcosb r hr0 hrS
  have hRe : (LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) z).re =
      ∑' n : ℕ, pa n * (n:ℝ) ^ (-s) * Real.cos (δ * Real.log n) +
      ∑' n : ℕ, r n * Real.cos (δ * Real.log n) := by
    rw [LSeries, Complex.re_tsum hsum, ← hA.tsum_add hB]
    refine tsum_congr fun n => ?_
    rw [hterm, ← hsplit n, hr]; ring
  have hBb : |∑' n : ℕ, r n * Real.cos (δ * Real.log n)| ≤ D := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hnp.hasSum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr0 n)]
    exact (mul_le_of_le_one_right (hr0 n) (Real.abs_cos_le_one _)).trans (hrle n)
  have hAux := eqOn_LFunctionResidueClassAux (q := 1) (a := (1 : ZMod 1)) isUnit_one hzgt
  have hCz := hC0 z ⟨by rw [Set.mem_preimage, hzre]; constructor <;> linarith,
    by rw [Set.mem_preimage, hzim]; exact abs_le.mp hδ⟩
  rw [hAux] at hCz
  simp only [hΛ, Nat.totient_one, Nat.cast_one, inv_one] at hCz
  have h3 := (Complex.abs_re_le_norm _).trans hCz
  have h4 : ((1:ℂ) / (z - 1)).re = s / (s ^ 2 + δ ^ 2) := by
    have : z - 1 = (s:ℂ) + (δ:ℂ) * Complex.I := by rw [hz]; push_cast; ring
    rw [this, one_div, Complex.inv_re, Complex.normSq_add_mul_I]; simp
  rw [Complex.sub_re, h4, hRe] at h3
  refine le_trans ?_ (le_max_right _ _)
  have := abs_le.mp h3; have h5 := abs_le.mp hBb
  rw [abs_le]; constructor <;> linarith [this.1, this.2, h5.1, h5.2]

set_option maxHeartbeats 1000000 in
/-- Increment of the truncated prime sum. -/
lemma incr : ∃ C : ℝ, 1 ≤ C ∧ ∀ T s' s δ : ℝ, 1 ≤ T → 0 < s' → s' ≤ s → s ≤ 1 → |δ| ≤ 1 →
    |∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      ((p:ℝ) ^ (-s') - (p:ℝ) ^ (-s)) / p * Real.cos (δ * Real.log p) -
      1 / 2 * Real.log ((s ^ 2 + δ ^ 2) / (s' ^ 2 + δ ^ 2))| ≤
      C * (s - s') * (1 + Real.exp (-(s' * Real.log T / 2)) / s') := by
  obtain ⟨C, hC1, hC⟩ := Qbound
  refine ⟨3 * C, by linarith, ?_⟩
  intro T s' s δ hT hs' hss hs1 hδ
  set P := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime with hP
  set f : ℝ → ℝ := fun x => ∑ p ∈ P, (p:ℝ) ^ (-x) / p * Real.cos (δ * Real.log p) +
    1 / 2 * Real.log (x ^ 2 + δ ^ 2) with hf
  set f' : ℝ → ℝ := fun x => -(∑ p ∈ P, pa p * (p:ℝ) ^ (-x) * Real.cos (δ * Real.log p)) +
    x / (x ^ 2 + δ ^ 2) with hf'
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hder : ∀ x ∈ Set.Icc s' s, HasDerivWithinAt f (f' x) (Set.Icc s' s) x := by
    intro x hx
    have hx0 : 0 < x := hs'.trans_le hx.1
    apply HasDerivAt.hasDerivWithinAt
    apply HasDerivAt.add
    · rw [← Finset.sum_neg_distrib]
      apply HasDerivAt.fun_sum
      intro p hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast (hPp p hp).pos
      have h1 := ((hasDerivAt_id x).neg.const_rpow hp0)
      have h2 := (h1.div_const (p:ℝ)).mul_const (Real.cos (δ * Real.log p))
      refine h2.congr_deriv ?_
      simp [pa, if_pos (hPp p hp)]; ring
    · have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + δ ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const (δ ^ 2)
      have hpos : x ^ 2 + δ ^ 2 ≠ 0 := by positivity
      refine ((h1.log hpos).const_mul (1/2)).congr_deriv ?_
      field_simp
  have hE0 : 0 ≤ Real.exp (-(s' * Real.log T / 2)) := (Real.exp_pos _).le
  have hbd : ∀ x ∈ Set.Icc s' s, ‖f' x‖ ≤ 3 * C * (1 + Real.exp (-(s' * Real.log T / 2)) / s') := by
    intro x hx
    have hx0 : 0 < x := hs'.trans_le hx.1
    have hx1 : x ≤ 1 := hx.2.trans hs1
    obtain ⟨hS, hQ⟩ := hC x δ hx0 hx1 hδ
    obtain ⟨hS2, hQ2⟩ := hC (x / 2) 0 (by positivity) (by linarith) (by simp)
    have hcS : Summable (fun n : ℕ => pa n * (n:ℝ) ^ (-x) * Real.cos (δ * Real.log n)) := by
      refine Summable.of_norm_bounded hS fun n => ?_
      have h0 : 0 ≤ pa n * (n:ℝ) ^ (-x) :=
        mul_nonneg (pa_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)
    have hspl := hcS.sum_add_tsum_subtype_compl P
    set t : ℝ := ∑' n : {n // n ∉ P}, pa n * ((n:ℕ):ℝ) ^ (-x) * Real.cos (δ * Real.log (n:ℕ)) with ht
    have hE : Real.exp (-(x * Real.log T / 2)) ≤ Real.exp (-(s' * Real.log T / 2)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hx.1 (Real.log_nonneg hT)
      linarith
    have htb : |t| ≤ Real.exp (-(x * Real.log T / 2)) * ∑' n : ℕ, pa n * (n:ℝ) ^ (-(x / 2)) := by
      rw [← tsum_mul_left, ← Real.norm_eq_abs]
      have hg : Summable (fun n : ℕ => Real.exp (-(x * Real.log T / 2)) * (pa n * (n:ℝ) ^ (-(x / 2)))) :=
        hS2.mul_left _
      have hg0 : ∀ n : ℕ, 0 ≤ Real.exp (-(x * Real.log T / 2)) * (pa n * (n:ℝ) ^ (-(x / 2))) :=
        fun n => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (pa_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      refine (tsum_of_norm_bounded (hg.subtype {n | n ∉ P}).hasSum fun n => ?_).trans
        (Summable.tsum_subtype_le _ {n | n ∉ P} hg0 hg)
      obtain ⟨n, hn⟩ := n
      simp only [Function.comp]
      by_cases hpr : n.Prime
      · have hnT : T ≤ n := by
          by_contra hlt
          push Not at hlt
          apply hn
          rw [hP, Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (Nat.le_floor hlt.le), hpr⟩
        have hn0 : (0:ℝ) < n := by linarith
        have h0 : 0 ≤ pa n * (n:ℝ) ^ (-x) :=
          mul_nonneg (pa_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        refine (mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)).trans ?_
        rw [show -x = -(x/2) + -(x/2) by ring, Real.rpow_add hn0]
        have h5 : (n:ℝ) ^ (-(x/2)) ≤ Real.exp (-(x * Real.log T / 2)) := by
          rw [Real.rpow_def_of_pos hn0]
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hnT) hx0.le
          linarith
        have h6 : 0 ≤ pa n * (n:ℝ) ^ (-(x/2)) :=
          mul_nonneg (pa_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        calc _ = (n:ℝ) ^ (-(x/2)) * (pa n * (n:ℝ) ^ (-(x/2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 h6
      · simp [pa, hpr]
    have hQ3 : ∑' n : ℕ, pa n * (n:ℝ) ^ (-(x / 2)) ≤ 3 * C / x := by
      have h7 := (abs_le.mp hQ2).2
      simp only [zero_mul, Real.cos_zero, mul_one] at h7
      have h8 : x / 2 / ((x/2) ^ 2 + 0 ^ 2) = 2 / x := by field_simp; ring
      rw [h8] at h7
      have h9 : C ≤ C / x := le_div_self (by linarith) hx0 hx1
      have h10 : 2 / x ≤ 2 * C / x := div_le_div_of_nonneg_right (by linarith) hx0.le
      have h11 : 3 * C / x = 2 * C / x + C / x := by ring
      linarith
    have hQ3' : 3 * C / x ≤ 3 * C / s' := div_le_div_of_nonneg_left (by linarith) hs' hx.1
    have htb2 : |t| ≤ 3 * C * (Real.exp (-(s' * Real.log T / 2)) / s') := by
      calc |t| ≤ _ := htb
        _ ≤ Real.exp (-(s' * Real.log T / 2)) * (3 * C / s') := by
          apply mul_le_mul hE (hQ3.trans hQ3') _ hE0
          exact tsum_nonneg fun n =>
            mul_nonneg (pa_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = _ := by ring
    have hfx : f' x = t - (∑' n : ℕ, pa n * (n:ℝ) ^ (-x) * Real.cos (δ * Real.log n) -
        x / (x ^ 2 + δ ^ 2)) := by
      rw [← hspl]; simp only [hf']; ring
    rw [Real.norm_eq_abs, hfx]
    have := abs_sub t (∑' n : ℕ, pa n * (n:ℝ) ^ (-x) * Real.cos (δ * Real.log n) -
        x / (x ^ 2 + δ ^ 2))
    nlinarith
  have hmv := (convex_Icc s' s).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    (Set.left_mem_Icc.mpr hss) (Set.right_mem_Icc.mpr hss)
  have hs0 : 0 < s := hs'.trans_le hss
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hss)] at hmv
  have e : ∑ p ∈ P, ((p:ℝ) ^ (-s') - (p:ℝ) ^ (-s)) / p * Real.cos (δ * Real.log p) -
      1 / 2 * Real.log ((s ^ 2 + δ ^ 2) / (s' ^ 2 + δ ^ 2)) = -(f s - f s') := by
    simp only [hf]
    rw [Real.log_div (by positivity) (by positivity)]
    have : ∑ p ∈ P, ((p:ℝ) ^ (-s') - (p:ℝ) ^ (-s)) / p * Real.cos (δ * Real.log p) =
      ∑ p ∈ P, (p:ℝ) ^ (-s') / p * Real.cos (δ * Real.log p) -
      ∑ p ∈ P, (p:ℝ) ^ (-s) / p * Real.cos (δ * Real.log p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [this]; ring
  rw [e, abs_neg]
  calc _ ≤ _ := hmv
    _ = _ := by ring

/-- Odd solution of the heat equation. -/
noncomputable def u (t y : ℝ) : ℝ := y / (t * √t) * Real.exp (-y ^ 2 / (2 * t))

lemma u_measurable (t : ℝ) : Measurable (u t) := by unfold u; fun_prop

lemma u_nonneg {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : 0 ≤ u t y := by
  unfold u; positivity

lemma pdf_mul_u {t : ℝ} {v : ℝ≥0} (ht : 0 < t) (hv : 0 < v) (c y : ℝ) :
    gaussianPDFReal c v y * u t y =
      (Real.exp (-c ^ 2 / (2 * (t + v))) / (t * √(t + v))) *
        (gaussianPDFReal (c * t / (t + v)) (Real.toNNReal (t * v / (t + v))) y * y) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have h1 : (0:ℝ) < t + v := by positivity
  unfold gaussianPDFReal u
  rw [Real.coe_toNNReal _ (by positivity)]
  have e1 : √(2 * π * (t * v / (t + v))) = √(2 * π * v) * √t / √(t + v) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
    congr 1; field_simp
  rw [e1]
  have e2 : Real.exp (-(y - c) ^ 2 / (2 * v)) * Real.exp (-y ^ 2 / (2 * t)) =
      Real.exp (-c ^ 2 / (2 * (t + v))) *
        Real.exp (-(y - c * t / (t + v)) ^ 2 / (2 * (t * v / (t + v)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp; ring
  have s1 : √(2 * π * v) ≠ 0 := by positivity
  have s2 : √t ≠ 0 := by positivity
  have s3 : √(t + v) ≠ 0 := by positivity
  calc _ = (√(2 * π * v))⁻¹ * (y / (t * √t)) *
        (Real.exp (-(y - c) ^ 2 / (2 * v)) * Real.exp (-y ^ 2 / (2 * t))) := by ring
    _ = _ := by rw [e2]; field_simp

lemma u_integrable {t : ℝ} {v : ℝ≥0} (ht : 0 < t) (hv : 0 < v) (c : ℝ) :
    Integrable (fun y => gaussianPDFReal c v y * u t y) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  simp_rw [pdf_mul_u ht hv]
  apply Integrable.const_mul
  have hne : Real.toNNReal (t * v / (t + v)) ≠ 0 := by
    have : 0 < t * v / (t + v) := by positivity
    simpa using this
  have h := (memLp_id_gaussianReal (μ := c * t / (t + v)) (v := Real.toNNReal (t * v / (t + v))) 1).integrable le_rfl
  rw [gaussianReal_of_var_ne_zero _ hne,
    integrable_withDensity_iff (measurable_gaussianPDF _ _) (by simp [gaussianPDF_lt_top])] at h
  simpa [toReal_gaussianPDF, mul_comm] using h

lemma heat {t : ℝ} {v : ℝ≥0} (ht : 0 < t) (hv : 0 < v) (c : ℝ) :
    ∫ y, gaussianPDFReal c v y * u t y = u (t + v) c := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have h1 : (0:ℝ) < t + v := by positivity
  simp_rw [pdf_mul_u ht hv]
  rw [integral_const_mul]
  have hne : Real.toNNReal (t * v / (t + v)) ≠ 0 := by
    have : 0 < t * v / (t + v) := by positivity
    simpa using this
  have h := integral_id_gaussianReal (μ := c * t / (t + v)) (v := Real.toNNReal (t * v / (t + v)))
  rw [integral_gaussianReal_eq_integral_smul hne] at h
  simp only [smul_eq_mul] at h
  rw [h]; unfold u
  have s3 : √(t + v) ≠ 0 := by positivity
  field_simp

lemma int_right {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    ∫ y in (0:ℝ)..a, y * Real.exp (-y ^ 2 / (2 * t)) = t * (1 - Real.exp (-a ^ 2 / (2 * t))) := by
  have h : ∀ y ∈ Set.uIcc 0 a, HasDerivAt (fun y => -t * Real.exp (-y ^ 2 / (2 * t)))
      (y * Real.exp (-y ^ 2 / (2 * t))) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * t)) (-(2 * y) / (2 * t)) y := by
      simpa using ((hasDerivAt_pow 2 y).neg.div_const (2 * t))
    refine (h1.exp.const_mul (-t)).congr_deriv ?_
    have ht' := ht.ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

lemma int_left {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => y * Real.exp (-y ^ 2 / (2 * t))) (Set.Iic 0) ∧
    ∫ y in Set.Iic (0:ℝ), y * Real.exp (-y ^ 2 / (2 * t)) = -t := by
  have hI : Integrable (fun y : ℝ => y * Real.exp (-y ^ 2 / (2 * t))) := by
    have := integrable_mul_exp_neg_mul_sq (b := 1 / (2 * t)) (by positivity)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only; congr 2; ring
  refine ⟨hI.integrableOn, ?_⟩
  have h : ∀ y ∈ Set.Iic (0:ℝ), HasDerivAt (fun y => -t * Real.exp (-y ^ 2 / (2 * t)))
      (y * Real.exp (-y ^ 2 / (2 * t))) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * t)) (-(2 * y) / (2 * t)) y := by
      simpa using ((hasDerivAt_pow 2 y).neg.div_const (2 * t))
    refine (h1.exp.const_mul (-t)).congr_deriv ?_
    have ht' := ht.ne'
    field_simp
  have hl : Tendsto (fun y : ℝ => -t * Real.exp (-y ^ 2 / (2 * t))) atBot (𝓝 0) := by
    rw [show (0:ℝ) = -t * 0 by ring]
    apply Tendsto.const_mul
    apply Real.tendsto_exp_atBot.comp
    have : Tendsto (fun y : ℝ => y ^ 2) atBot atTop := by
      refine ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_abs_atBot_atTop).congr fun y => ?_
      simp [Function.comp]
    have h2 := (this.atTop_div_const (show (0:ℝ) < 2 * t by positivity))
    have h3 := tendsto_neg_atTop_atBot.comp h2
    refine h3.congr fun y => ?_
    simp only [Function.comp]; ring
  rw [integral_Iic_of_hasDerivAt_of_tendsto' h hI.integrableOn hl]
  simp

set_option maxHeartbeats 1000000 in
/-- The killed part has nonnegative mass. -/
lemma killed_nonneg {t a c : ℝ} {v : ℝ≥0} (ht : 0 < t) (hv : 0 < v) (ha : 0 < a)
    (hav : 2 * (v:ℝ) ≤ a ^ 2) (hc : a ≤ c) :
    0 ≤ ∫ y in Set.Iic a, gaussianPDFReal c v y * u t y := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  set τ := t * v / (t + v) with hτ
  have hτ0 : 0 < τ := by positivity
  have hint := u_integrable ht hv c
  have hs : Set.Iic a = Set.Iic 0 ∪ Set.Ioc 0 a := (Set.Iic_union_Ioc_eq_Iic ha.le).symm
  rw [hs, setIntegral_union (by
    rw [Set.disjoint_left]; intro x h1 h2; exact absurd h1 (not_le.mpr h2.1)) measurableSet_Ioc
    hint.integrableOn hint.integrableOn]
  set κ := gaussianPDFReal c v 0 / (t * √t) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)
  have hcont : Continuous (fun y : ℝ => y * Real.exp (-y ^ 2 / (2 * t))) := by fun_prop
  have b1 : κ * (-τ) ≤ ∫ y in Set.Iic (0:ℝ), gaussianPDFReal c v y * u t y := by
    rw [← (int_left hτ0).2, ← integral_const_mul]
    apply setIntegral_mono_on ((int_left hτ0).1.const_mul _) hint.integrableOn measurableSet_Iic
    intro y hy
    have hy : y ≤ 0 := hy
    have key : gaussianPDFReal c v y * Real.exp (-y ^ 2 / (2 * t)) ≤
        gaussianPDFReal c v 0 * Real.exp (-y ^ 2 / (2 * τ)) := by
      unfold gaussianPDFReal
      rw [mul_assoc (√(2 * π * v))⁻¹, mul_assoc (√(2 * π * v))⁻¹, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have : -(0 - c) ^ 2 / (2 * (v:ℝ)) + -y ^ 2 / (2 * τ) -
        (-(y - c) ^ 2 / (2 * (v:ℝ)) + -y ^ 2 / (2 * t)) = (-y) * c / v := by
        rw [hτ]; field_simp; ring
      have h2 : 0 ≤ (-y) * c / v := div_nonneg (mul_nonneg (by linarith) (by linarith)) hv'.le
      linarith
    have : (y / (t * √t)) * (gaussianPDFReal c v 0 * Real.exp (-y ^ 2 / (2 * τ))) ≤
        (y / (t * √t)) * (gaussianPDFReal c v y * Real.exp (-y ^ 2 / (2 * t))) :=
      mul_le_mul_of_nonpos_left key (div_nonpos_of_nonpos_of_nonneg hy (by positivity))
    unfold u; rw [hκ]
    calc _ = (y / (t * √t)) * (gaussianPDFReal c v 0 * Real.exp (-y ^ 2 / (2 * τ))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have b2 : κ * (t * (1 - Real.exp (-a ^ 2 / (2 * t)))) ≤
      ∫ y in Set.Ioc (0:ℝ) a, gaussianPDFReal c v y * u t y := by
    rw [← int_right ht ha.le, intervalIntegral.integral_of_le ha.le, ← integral_const_mul]
    apply setIntegral_mono_on ((hcont.integrableOn_Ioc).const_mul _) hint.integrableOn
      measurableSet_Ioc
    intro y hy
    have key : gaussianPDFReal c v 0 ≤ gaussianPDFReal c v y := by
      unfold gaussianPDFReal
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hy.1, hy.2]
    have hnn : 0 ≤ y / (t * √t) * Real.exp (-y ^ 2 / (2 * t)) := by
      have := hy.1; positivity
    unfold u; rw [hκ]
    calc _ = gaussianPDFReal c v 0 * (y / (t * √t) * Real.exp (-y ^ 2 / (2 * t))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right key hnn
  have b3 : τ ≤ t * (1 - Real.exp (-a ^ 2 / (2 * t))) := by
    have h1 : 1 + (v:ℝ) / t ≤ Real.exp (a ^ 2 / (2 * t)) := by
      have := Real.add_one_le_exp (a ^ 2 / (2 * t))
      have h2 : (v:ℝ) / t ≤ a ^ 2 / (2 * t) := by
        rw [div_le_div_iff₀ ht (by positivity)]; nlinarith
      linarith
    have h3 : Real.exp (-a ^ 2 / (2 * t)) ≤ t / (t + v) := by
      rw [show -a ^ 2 / (2 * t) = -(a ^ 2 / (2 * t)) by ring, Real.exp_neg,
        show t / (t + v) = (1 + (v:ℝ) / t)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) h1
    have h4 : τ = t * (1 - t / (t + v)) := by rw [hτ]; field_simp; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  nlinarith [mul_le_mul_of_nonneg_left b3 hκ0]

lemma lint_gauss {v : ℝ≥0} (hv : 0 < v) (c : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f (c - s) ∂gaussianReal 0 v = ∫⁻ y, ENNReal.ofReal (gaussianPDFReal c v y) * f y := by
  have h := gaussianReal_map_const_sub (μ := 0) (v := v) c
  rw [sub_zero] at h
  rw [← lintegral_map (f := f) (g := fun s => c - s) hf (by fun_prop), h,
    gaussianReal_of_var_ne_zero _ hv.ne', lintegral_withDensity_eq_lintegral_mul _
      (measurable_gaussianPDF _ _) hf]
  rfl

/-- Supersolution with killing below `0` (shift `a`). -/
lemma super {t a x : ℝ} {v : ℝ≥0} (ht : 0 < t) (hv : 0 < v) (ha : 0 < a)
    (hav : 2 * (v:ℝ) ≤ a ^ 2) (hx : 0 ≤ x) :
    ∫⁻ s, (Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t (z + a))) (x - s)
      ∂gaussianReal 0 v ≤ ENNReal.ofReal (u (t + v) (x + a)) := by
  have hm : Measurable ((Set.Ici a).indicator (fun z => ENNReal.ofReal (u t z))) :=
    ((u_measurable t).ennreal_ofReal).indicator measurableSet_Ici
  have e : ∀ s, (Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t (z + a))) (x - s) =
      (Set.Ici a).indicator (fun z => ENNReal.ofReal (u t z)) ((x + a) - s) := by
    intro s
    by_cases h : 0 ≤ x - s
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr h), Set.indicator_of_mem (Set.mem_Ici.mpr (show a ≤ x + a - s by linarith))]
      congr 2; ring
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_Ici.mp h')), Set.indicator_of_notMem
        (fun h' => h (by have := Set.mem_Ici.mp h'; linarith))]
  simp_rw [e]
  rw [lint_gauss hv _ _ hm]
  have hint := u_integrable ht hv (x + a)
  have e2 : ∀ y, ENNReal.ofReal (gaussianPDFReal (x + a) v y) *
      (Set.Ici a).indicator (fun z => ENNReal.ofReal (u t z)) y =
      (Set.Ici a).indicator (fun y => ENNReal.ofReal (gaussianPDFReal (x + a) v y * u t y)) y := by
    intro y
    by_cases h : y ∈ Set.Ici a
    · simp only [Set.indicator_of_mem h]
      rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    · simp [Set.indicator_of_notMem h]
  simp_rw [e2]
  rw [lintegral_indicator measurableSet_Ici, ← ofReal_integral_eq_lintegral_ofReal
    hint.integrableOn]
  · apply ENNReal.ofReal_le_ofReal
    rw [← heat ht hv, ← integral_add_compl (measurableSet_Ici (a := a)) hint]
    have := killed_nonneg ht hv ha hav (show a ≤ x + a by linarith)
    rw [Set.compl_Ici, ← integral_Iic_eq_integral_Iio]
    linarith
  · refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun y hy => ?_)
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (u_nonneg ht (ha.le.trans hy))

/-- Subsolution with killing below `0`. -/
lemma sub {t x : ℝ} {v : ℝ≥0} (ht : 0 < t) (hv : 0 < v) :
    ENNReal.ofReal (u (t + v) x) ≤
    ∫⁻ s, (Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t z)) (x - s)
      ∂gaussianReal 0 v := by
  have hm : Measurable ((Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t z))) :=
    ((u_measurable t).ennreal_ofReal).indicator measurableSet_Ici
  rw [lint_gauss hv _ _ hm]
  have hint := u_integrable ht hv x
  have e2 : ∀ y, ENNReal.ofReal (gaussianPDFReal x v y) *
      (Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t z)) y =
      (Set.Ici (0:ℝ)).indicator (fun y => ENNReal.ofReal (gaussianPDFReal x v y * u t y)) y := by
    intro y
    by_cases h : y ∈ Set.Ici (0:ℝ)
    · simp only [Set.indicator_of_mem h]
      rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    · simp [Set.indicator_of_notMem h]
  simp_rw [e2]
  rw [lintegral_indicator measurableSet_Ici, ← ofReal_integral_eq_lintegral_ofReal
    hint.integrableOn]
  · apply ENNReal.ofReal_le_ofReal
    rw [← heat ht hv, ← integral_add_compl (measurableSet_Ici (a := (0:ℝ))) hint]
    have : ∫ y in (Set.Ici (0:ℝ))ᶜ, gaussianPDFReal x v y * u t y ≤ 0 := by
      apply setIntegral_nonpos measurableSet_Ici.compl
      intro y hy
      have hy : y < 0 := by simpa using hy
      apply mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg _ _ _)
      unfold u
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hy.le (by positivity))
        (Real.exp_pos _).le
    linarith
  · refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun y hy => ?_)
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (u_nonneg ht hy)

section Chain
variable {E S : Type} [MeasurableSpace E] [MeasurableSpace S]

def st (f : ℕ → S → E → S) (s0 : S) : ℕ → (ℕ → E) → S
  | 0, _ => s0
  | k + 1, y => f k (st f s0 k y) (y k)

noncomputable def al (f : ℕ → S → E → S) (s0 : S) (g : S → ℝ≥0∞) : ℕ → (ℕ → E) → ℝ≥0∞
  | 0, _ => g s0
  | k + 1, y => al f s0 g k y * g (st f s0 (k + 1) y)

variable {f : ℕ → S → E → S} {s0 : S} {g : S → ℝ≥0∞}

lemma st_congr (k : ℕ) (y y' : ℕ → E) (h : ∀ i < k, y i = y' i) :
    st f s0 k y = st f s0 k y' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [st]
    rw [ih fun i hi => h i (by omega), h k (by omega)]

lemma al_congr (k : ℕ) (y y' : ℕ → E) (h : ∀ i < k, y i = y' i) :
    al f s0 g k y = al f s0 g k y' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [al]
    rw [ih fun i hi => h i (by omega), st_congr (k + 1) y y' h]

lemma st_meas (hf : ∀ k, Measurable (fun p : S × E => f k p.1 p.2)) (k : ℕ) :
    Measurable (st f s0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact (hf k).comp (ih.prodMk (measurable_pi_apply k))

lemma al_meas (hf : ∀ k, Measurable (fun p : S × E => f k p.1 p.2)) (hg : Measurable g) (k : ℕ) :
    Measurable (al f s0 g k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact ih.mul (hg.comp (st_meas hf (k + 1)))

lemma al_ne_zero {k : ℕ} {y : ℕ → E} (h : al f s0 g k y ≠ 0) : g (st f s0 k y) ≠ 0 := by
  cases k with
  | zero => exact h
  | succ k => exact right_ne_zero_of_mul h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → E}

lemma hist_indep [Inhabited E] (hf : ∀ k, Measurable (fun p : S × E => f k p.1 p.2)) (hg : Measurable g)
    (hY : ∀ k, Measurable (Y k)) (hi : iIndepFun Y P) (k : ℕ) :
    IndepFun (fun ω => (st f s0 k (fun i => Y i ω), al f s0 g k (fun i => Y i ω))) (Y k) P := by
  classical
  have h := hi.indepFun_finset (Finset.range k) {k} (by simp) hY
  let ext : (Finset.range k → E) → ℕ → E := fun y i => if h : i ∈ Finset.range k then y ⟨i, h⟩ else default
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i ∈ Finset.range k
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  have hψ : Measurable (fun y : (({k} : Finset ℕ) → E) => y ⟨k, by simp⟩) := measurable_pi_apply _
  have h2 := h.comp (φ := fun y => (st f s0 k (ext y), al f s0 g k (ext y)))
    (ψ := fun y : (({k} : Finset ℕ) → E) => y ⟨k, by simp⟩)
    (((st_meas hf k).comp hext).prodMk ((al_meas hf hg k).comp hext))
    hψ
  have e : (fun ω => (st f s0 k (fun i => Y i ω), al f s0 g k (fun i => Y i ω))) =
      (fun y => (st f s0 k (ext y), al f s0 g k (ext y))) ∘
        fun (a : Ω) (i : Finset.range k) => Y i a := by
    funext ω
    simp only [Function.comp]
    rw [st_congr k _ (ext fun i => Y i ω) (fun i hi => by simp [ext, hi]),
      al_congr k _ (ext fun i => Y i ω) (fun i hi => by simp [ext, hi])]
  rw [e]
  exact h2

lemma chain_step [Inhabited E] (hf : ∀ k, Measurable (fun p : S × E => f k p.1 p.2))
    (hg : Measurable g) (hY : ∀ k, Measurable (Y k)) (hi : iIndepFun Y P) (k : ℕ)
    (G : S × E → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, al f s0 g k (fun i => Y i ω) * G (st f s0 k (fun i => Y i ω), Y k ω) ∂P =
    ∫⁻ ω, al f s0 g k (fun i => Y i ω) *
      ∫⁻ y, G (st f s0 k (fun i => Y i ω), y) ∂(P.map (Y k)) ∂P := by
  have hm : Measurable (fun ω => (fun i => Y i ω)) := measurable_pi_lambda _ hY
  have hH : Measurable (fun ω => (st f s0 k (fun i => Y i ω), al f s0 g k (fun i => Y i ω))) :=
    ((st_meas hf k).comp hm).prodMk ((al_meas hf hg k).comp hm)
  have hind := hist_indep (s0 := s0) hf hg hY hi k
  rw [indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable (hY k).aemeasurable] at hind
  have : IsProbabilityMeasure (P.map (Y k)) := Measure.isProbabilityMeasure_map (hY k).aemeasurable
  have hF : Measurable (fun p : (S × ℝ≥0∞) × E => p.1.2 * G (p.1.1, p.2)) := by fun_prop
  have h1 := lintegral_map (μ := P) hF (hH.prodMk (hY k))
  simp only at h1
  rw [← h1, hind, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hH]
  refine lintegral_congr fun ω => ?_
  simp only
  rw [lintegral_const_mul _ (by fun_prop)]

lemma chain_le [Inhabited E] (hf : ∀ k, Measurable (fun p : S × E => f k p.1 p.2))
    (hg : Measurable g) (hY : ∀ k, Measurable (Y k)) (hi : iIndepFun Y P)
    (U : ℕ → S → ℝ≥0∞) (hU : ∀ k, Measurable (U k)) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → ∀ s, g s ≠ 0 →
      ∫⁻ y, g (f k s y) * U (k + 1) (f k s y) ∂(P.map (Y k)) ≤ U k s) :
    ∫⁻ ω, al f s0 g b (fun i => Y i ω) * U b (st f s0 b (fun i => Y i ω)) ∂P ≤
    ∫⁻ ω, al f s0 g a (fun i => Y i ω) * U a (st f s0 a (fun i => Y i ω)) ∂P := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ (ih fun i h1 h2 => h i h1 (by omega))
    have := chain_step (s0 := s0) hf hg hY hi k (fun p => g (f k p.1 p.2) * U (k + 1) (f k p.1 p.2))
      ((hg.comp (hf k)).mul ((hU _).comp (hf k)))
    simp only [al, st, mul_assoc] at this ⊢
    rw [this]
    refine lintegral_mono fun ω => ?_
    by_cases h0 : al f s0 g k (fun i => Y i ω) = 0
    · simp [h0]
    · exact mul_le_mul_right (h k hk (by omega) _ (al_ne_zero h0)) _

lemma chain_ge [Inhabited E] (hf : ∀ k, Measurable (fun p : S × E => f k p.1 p.2))
    (hg : Measurable g) (hY : ∀ k, Measurable (Y k)) (hi : iIndepFun Y P)
    (U : ℕ → S → ℝ≥0∞) (hU : ∀ k, Measurable (U k)) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → ∀ s, g s ≠ 0 →
      U k s ≤ ∫⁻ y, g (f k s y) * U (k + 1) (f k s y) ∂(P.map (Y k))) :
    ∫⁻ ω, al f s0 g a (fun i => Y i ω) * U a (st f s0 a (fun i => Y i ω)) ∂P ≤
    ∫⁻ ω, al f s0 g b (fun i => Y i ω) * U b (st f s0 b (fun i => Y i ω)) ∂P := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans (ih fun i h1 h2 => h i h1 (by omega)) ?_
    have := chain_step (s0 := s0) hf hg hY hi k (fun p => g (f k p.1 p.2) * U (k + 1) (f k p.1 p.2))
      ((hg.comp (hf k)).mul ((hU _).comp (hf k)))
    simp only [al, st, mul_assoc] at this ⊢
    rw [this]
    refine lintegral_mono fun ω => ?_
    by_cases h0 : al f s0 g k (fun i => Y i ω) = 0
    · simp [h0]
    · exact mul_le_mul_right (h k hk (by omega) _ (al_ne_zero h0)) _

end Chain

lemma lint0 {v : ℝ≥0} (hv : 0 < v) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s ∂gaussianReal 0 v = ∫⁻ s, ENNReal.ofReal (gaussianPDFReal 0 v s) * f s := by
  rw [gaussianReal_of_var_ne_zero _ hv.ne', lintegral_withDensity_eq_lintegral_mul _
      (measurable_gaussianPDF _ _) hf]
  rfl

lemma tilt_rw {v : ℝ≥0} (hv : 0 < v) (l z m : ℝ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-l * (z + m - s))) * w (z + m - s) ∂gaussianReal 0 v =
    ∫⁻ s, ENNReal.ofReal (Real.exp (-l * z) * (gaussianPDFReal 0 v (s + m) * Real.exp (l * s))) *
      w (z - s) := by
  rw [lint0 hv _ (by fun_prop), ← lintegral_add_right_eq_self _ m]
  refine lintegral_congr fun s => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 2
  · rw [show -l * (z + m - (s + m)) = -l * z + l * s by ring, Real.exp_add]; ring
  · ring

lemma tilt_le {v v2 : ℝ≥0} (hv : 0 < v) (hv2 : 0 < v2) (l z m K : ℝ) (hK : 0 ≤ K)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    (h : ∀ s, gaussianPDFReal 0 v (s + m) * Real.exp (l * s) ≤ K * gaussianPDFReal 0 v2 s) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-l * (z + m - s))) * w (z + m - s) ∂gaussianReal 0 v ≤
    ENNReal.ofReal (Real.exp (-l * z) * K) * ∫⁻ s, w (z - s) ∂gaussianReal 0 v2 := by
  rw [tilt_rw hv _ _ _ _ hw, lint0 hv2 _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun s => ?_
  simp only
  rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _) (w _), ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s) (Real.exp_pos _).le

lemma tilt_pdf {v : ℝ≥0} (hv : 0 < v) (l s : ℝ) :
    gaussianPDFReal 0 v (s + l * v) * Real.exp (l * s) =
      Real.exp (-(l ^ 2 * v / 2)) * gaussianPDFReal 0 v s := by
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  unfold gaussianPDFReal
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2; field_simp; ring

lemma tilt_ge {v : ℝ≥0} (hv : 0 < v) (l z : ℝ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    ENNReal.ofReal (Real.exp (-l * z) * Real.exp (-(l ^ 2 * v / 2))) * ∫⁻ s, w (z - s) ∂gaussianReal 0 v ≤
    ∫⁻ s, ENNReal.ofReal (Real.exp (-l * (z + l * v - s))) * w (z + l * v - s) ∂gaussianReal 0 v := by
  rw [tilt_rw hv _ _ _ _ hw, lint0 hv _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun s => ?_
  simp only
  rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _) (w _), ← ENNReal.ofReal_mul (by positivity),
    tilt_pdf hv, mul_assoc]

lemma pdf_infl {v v2 : ℝ≥0} (hv : 0 < v) (h : v ≤ v2) (s : ℝ) :
    gaussianPDFReal 0 v s ≤ √(v2 / v) * gaussianPDFReal 0 v2 s := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hv2 : (0:ℝ) < v2 := by exact_mod_cast hv.trans_le h
  have h' : (v:ℝ) ≤ v2 := by exact_mod_cast h
  unfold gaussianPDFReal
  have e : √((v2:ℝ) / v) * (√(2 * π * v2))⁻¹ = (√(2 * π * v))⁻¹ := by
    rw [Real.sqrt_div hv2.le, Real.sqrt_mul (x := 2 * π) (by positivity) (v2:ℝ),
      Real.sqrt_mul (x := 2 * π) (by positivity) (v:ℝ)]
    have : √(v2:ℝ) ≠ 0 := by positivity
    have h3 : √(2 * π) ≠ 0 := by positivity
    field_simp
  rw [← mul_assoc, e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma infl {v v2 : ℝ≥0} (hv : 0 < v) (h : v ≤ v2) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s ∂gaussianReal 0 v ≤ ENNReal.ofReal (√(v2 / v)) * ∫⁻ s, f s ∂gaussianReal 0 v2 := by
  rw [lint0 hv _ hf, lint0 (hv.trans_le h) _ hf, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun s => ?_
  simp only
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pdf_infl hv h s)) _

/-- Phase one step. -/
lemma T1 {v σ : ℝ≥0} (hv : 0 < v) (h : v ≤ σ) (l z : ℝ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-l * (z + l * σ - s))) * w (z + l * σ - s) ∂gaussianReal 0 v ≤
    ENNReal.ofReal (√(σ / v) * (Real.exp (-l * z) * Real.exp (-(l ^ 2 * σ / 2)))) *
      ∫⁻ s, w (z - s) ∂gaussianReal 0 σ := by
  refine (infl hv h _ (by fun_prop)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine mul_le_mul_right ?_ _
  exact tilt_le (hv.trans_le h) (hv.trans_le h) _ _ _ _ (Real.exp_pos _).le w hw
    fun s => (tilt_pdf (hv.trans_le h) l s).le

set_option maxHeartbeats 1000000 in
/-- Phase two step. -/
lemma T2 {σ e : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (he : (e:ℝ) ≤ 1 / 8) {l : ℝ} (hl : 0 ≤ l)
    (hl2 : l ≤ 2) (z : ℝ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-l * (z + l * σ - s))) * w (z + l * σ - s)
      ∂gaussianReal 0 (σ * (1 + e)) ≤
    ENNReal.ofReal (Real.exp (-l * z) * Real.exp (6 * e - l ^ 2 * σ / 2)) *
      ∫⁻ s, w (z - s) ∂gaussianReal 0 (σ * (1 + 6 * e)) := by
  have hσ' : (0:ℝ) < σ := by exact_mod_cast hσ
  have hσ1' : (σ:ℝ) ≤ 1 := by exact_mod_cast hσ1
  have he0 : (0:ℝ) ≤ e := e.2
  refine tilt_le (by positivity) (by positivity) _ _ _ _ (Real.exp_pos _).le w hw fun s => ?_
  unfold gaussianPDFReal
  push_cast
  have e1 : (√(2 * π * (σ * (1 + e))))⁻¹ ≤ Real.exp (3 * e) * (√(2 * π * (σ * (1 + 6 * e))))⁻¹ := by
    have h1 : √(2 * π * (σ * (1 + 6 * e))) ≤ Real.exp (3 * e) * √(2 * π * (σ * (1 + e))) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      have h2 : 1 + 6 * (e:ℝ) ≤ Real.exp ((2:ℕ) * (3 * e)) := by
        have := Real.add_one_le_exp (((2:ℕ):ℝ) * (3 * e)); push_cast at this ⊢; linarith
      calc 2 * π * (σ * (1 + 6 * (e:ℝ))) = (1 + 6 * (e:ℝ)) * (2 * π * σ) := by ring
        _ ≤ Real.exp ((2:ℕ) * (3 * e)) * (2 * π * (σ * (1 + e))) := by
          apply mul_le_mul h2 _ (by positivity) (Real.exp_pos _).le
          have : 0 ≤ 2 * π * σ * (e:ℝ) := by positivity
          linarith
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 0 < √(2 * π * (σ * (1 + 6 * (e:ℝ)))) := by positivity
    calc (1:ℝ) = √(2 * π * (σ * (1 + 6 * (e:ℝ)))) * (√(2 * π * (σ * (1 + 6 * (e:ℝ)))))⁻¹ := by
          field_simp
      _ ≤ Real.exp (3 * e) * √(2 * π * (σ * (1 + e))) * (√(2 * π * (σ * (1 + 6 * (e:ℝ)))))⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have e2 : -(s + l * σ - 0) ^ 2 / (2 * (σ * (1 + (e:ℝ)))) + l * s ≤
      3 * e - l ^ 2 * σ / 2 + -(s - 0) ^ 2 / (2 * (σ * (1 + 6 * e))) := by
    have id1 : -(s + l * σ - 0) ^ 2 / (2 * (σ * (1 + (e:ℝ)))) + l * s -
      (-(l ^ 2 * σ / 2) + -(s - 0) ^ 2 / (2 * (σ * (1 + 6 * e)))) =
      (l * s + l ^ 2 * σ / 2) * (e / (1 + e)) - s ^ 2 / (2 * σ) * (5 * e / ((1 + e) * (1 + 6 * e))) := by
      field_simp; ring
    have f0 : 0 ≤ (e:ℝ) / (1 + e) := by positivity
    have f1 : (e:ℝ) / (1 + e) ≤ e := div_le_self he0 (by linarith)
    have f2 : 2 * (e / (1 + e)) ≤ 5 * (e:ℝ) / ((1 + e) * (1 + 6 * e)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (e:ℝ) * (1 + e) * (3 - 12 * e) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    have f3 : s ^ 2 / 2 ≤ s ^ 2 / (2 * σ) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have f4 : s ^ 2 / 2 * (2 * (e / (1 + e))) ≤ s ^ 2 / (2 * σ) * (5 * e / ((1 + e) * (1 + 6 * e))) :=
      mul_le_mul f3 f2 (by positivity) (by positivity)
    have f5 : l * s + l ^ 2 * σ / 2 - s ^ 2 ≤ 3 := by
      have : l ^ 2 ≤ 4 := by nlinarith
      have h7 : l ^ 2 * σ ≤ 4 * 1 := mul_le_mul this hσ1' hσ'.le (by norm_num)
      nlinarith [sq_nonneg (s - l / 2)]
    have f6 : (l * s + l ^ 2 * σ / 2 - s ^ 2) * (e / (1 + e)) ≤ 3 * (e / (1 + e)) :=
      mul_le_mul_of_nonneg_right f5 f0
    nlinarith
  calc _ = (√(2 * π * (σ * (1 + e))))⁻¹ *
        Real.exp (-(s + l * σ - 0) ^ 2 / (2 * (σ * (1 + (e:ℝ)))) + l * s) := by
          rw [Real.exp_add]; ring
    _ ≤ (Real.exp (3 * e) * (√(2 * π * (σ * (1 + 6 * e))))⁻¹) *
        Real.exp (3 * e - l ^ 2 * σ / 2 + -(s - 0) ^ 2 / (2 * (σ * (1 + 6 * e)))) :=
          mul_le_mul e1 (Real.exp_le_exp.mpr e2) (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [show 6 * (e:ℝ) - l ^ 2 * σ / 2 = 3 * e + (3 * e - l ^ 2 * σ / 2) by ring,
        Real.exp_add (3 * (e:ℝ)) (3 * e - l ^ 2 * σ / 2), Real.exp_add (3 * (e:ℝ) - l ^ 2 * σ / 2)]
      ring

/-- Law of a centered Gaussian pair with equal variances, via sum and difference. -/
def BG (σ : ℝ≥0) (c : ℝ) (μ : Measure (ℝ × ℝ)) : Prop :=
  μ.map (fun y => (y.1 + y.2, y.1 - y.2)) =
    (gaussianReal 0 (Real.toNNReal (2 * σ + 2 * c))).prod (gaussianReal 0 (Real.toNNReal (2 * σ - 2 * c)))

lemma BG_of_cov {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : HasGaussianLaw (fun ω => (X ω, Y ω)) P) (σ : ℝ≥0) (c : ℝ)
    (mX : P[X] = 0) (mY : P[Y] = 0) (vX : Var[X; P] = σ) (vY : Var[Y; P] = σ)
    (hc : cov[X, Y; P] = c) : BG σ c (P.map (fun ω => (X ω, Y ω))) := by
  have lX : MemLp X 2 P := h.fst.memLp_two
  have lY : MemLp Y 2 P := h.snd.memLp_two
  have hj : HasGaussianLaw (fun ω => (X ω + Y ω, X ω - Y ω)) P := by
    have := h.map_fun (((ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) - (ContinuousLinearMap.snd ℝ ℝ ℝ)))
    simpa using this
  have hind : IndepFun (fun ω => X ω + Y ω) (fun ω => X ω - Y ω) P := by
    apply hj.indepFun_of_covariance_eq_zero
    have e1 : (fun ω => X ω + Y ω) = X + Y := rfl
    have e2 : (fun ω => X ω - Y ω) = X - Y := rfl
    rw [e1, e2, covariance_add_left lX lY (lX.sub lY), covariance_sub_right lX lX lY,
      covariance_sub_right lY lX lY, covariance_self hX.aemeasurable, covariance_self hY.aemeasurable,
      vX, vY, covariance_comm Y X]
    ring
  unfold BG
  rw [Measure.map_map (by fun_prop) (hX.prodMk hY)]
  change P.map (fun ω => (X ω + Y ω, X ω - Y ω)) = _
  rw [(indepFun_iff_map_prod_eq_prod_map_map (f := fun ω => X ω + Y ω) (g := fun ω => X ω - Y ω) (hX.add hY).aemeasurable (hX.sub hY).aemeasurable).mp hind]
  have iX := lX.integrable one_le_two
  have iY := lY.integrable one_le_two
  have g1 := hj.fst.map_eq_gaussianReal
  have g2 := hj.snd.map_eq_gaussianReal
  have m1 : P[fun ω => X ω + Y ω] = 0 := by rw [integral_add iX iY, mX, mY, add_zero]
  have m2 : P[fun ω => X ω - Y ω] = 0 := by rw [integral_sub iX iY, mX, mY, sub_zero]
  have v1 : Var[fun ω => X ω + Y ω; P] = 2 * σ + 2 * c := by
    rw [variance_fun_add lX lY, vX, vY, hc]; ring
  have v2 : Var[fun ω => X ω - Y ω; P] = 2 * σ - 2 * c := by
    rw [variance_fun_sub lX lY, vX, vY, hc]; ring
  rw [m1, v1] at g1
  rw [m2, v2] at g2
  exact congrArg₂ _ g1 g2

noncomputable def f1 (l : ℝ) (σ : ℕ → ℝ≥0) (k : ℕ) (z y : ℝ) : ℝ := z + l * σ k - y
noncomputable def g1 (z : ℝ) : ℝ≥0∞ := (Set.Ici (0:ℝ)).indicator 1 z
noncomputable def f2 (l : ℝ) (σ : ℕ → ℝ≥0) (k : ℕ) (z y : ℝ × ℝ) : ℝ × ℝ :=
  (f1 l σ k z.1 y.1, f1 l σ k z.2 y.2)
noncomputable def g2 (z : ℝ × ℝ) : ℝ≥0∞ := g1 z.1 * g1 z.2

lemma g1_meas : Measurable g1 := (measurable_one).indicator measurableSet_Ici
lemma g2_meas : Measurable g2 := (g1_meas.comp measurable_fst).mul (g1_meas.comp measurable_snd)
lemma f1_meas (l : ℝ) (σ : ℕ → ℝ≥0) (k : ℕ) : Measurable (fun p : ℝ × ℝ => f1 l σ k p.1 p.2) := by
  unfold f1; fun_prop
lemma f2_meas (l : ℝ) (σ : ℕ → ℝ≥0) (k : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => f2 l σ k p.1 p.2) := by
  unfold f2 f1; fun_prop

lemma g1_ne {z : ℝ} (h : g1 z ≠ 0) : 0 ≤ z := by
  by_contra h'; exact h (Set.indicator_of_notMem (fun h2 => h' (Set.mem_Ici.mp h2)) _)
lemma g1_pos {z : ℝ} (h : 0 ≤ z) : g1 z = 1 := Set.indicator_of_mem (Set.mem_Ici.mpr h) _
lemma g1_neg {z : ℝ} (h : ¬ 0 ≤ z) : g1 z = 0 :=
  Set.indicator_of_notMem (fun h2 => h (Set.mem_Ici.mp h2)) _
lemma g1_le (z : ℝ) : g1 z ≤ 1 := by
  by_cases h : 0 ≤ z
  · rw [g1_pos h]
  · rw [g1_neg h]; exact bot_le

lemma u_meas2 (t a : ℝ) : Measurable (fun z => ENNReal.ofReal (u t (z + a))) :=
  ((u_measurable t).comp (measurable_id.add_const a)).ennreal_ofReal

lemma ind_eq (t a z : ℝ) : (Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t (z + a))) z =
    g1 z * ENNReal.ofReal (u t (z + a)) := by
  by_cases h : 0 ≤ z
  · rw [g1_pos h, Set.indicator_of_mem (Set.mem_Ici.mpr h), one_mul]
  · rw [g1_neg h, Set.indicator_of_notMem (fun h2 => h (Set.mem_Ici.mp h2)), zero_mul]

lemma w_meas (t a : ℝ) :
    Measurable ((Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t (z + a)))) :=
  (u_meas2 t a).indicator measurableSet_Ici

lemma S1 {v σ : ℝ≥0} (hv : 0 < v) (h : v ≤ σ) {a : ℝ} (ha : 0 < a) (hav : 2 * (σ:ℝ) ≤ a ^ 2)
    (l : ℝ) {z t : ℝ} (ht : 0 < t) (hz : 0 ≤ z) :
    ∫⁻ s, g1 (z + l * σ - s) * (ENNReal.ofReal (Real.exp (-l * (z + l * σ - s))) *
      ENNReal.ofReal (u t (z + l * σ - s + a))) ∂gaussianReal 0 v ≤
    ENNReal.ofReal (√(σ / v) * (Real.exp (-l * z) * Real.exp (-(l ^ 2 * σ / 2)))) *
      ENNReal.ofReal (u (t + σ) (z + a)) := by
  refine le_trans (le_of_eq ?_) ((T1 hv h l z _ (w_meas t a)).trans
    (mul_le_mul_right (super ht (hv.trans_le h) ha hav hz) _))
  refine lintegral_congr fun s => ?_
  rw [ind_eq]; ring

lemma S2 {σ e : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (he : (e:ℝ) ≤ 1 / 8) {a : ℝ} (ha : 2 ≤ a)
    {l : ℝ} (hl : 0 ≤ l) (hl2 : l ≤ 2) {z t : ℝ} (ht : 0 < t) (hz : 0 ≤ z) :
    ∫⁻ s, g1 (z + l * σ - s) * (ENNReal.ofReal (Real.exp (-l * (z + l * σ - s))) *
      ENNReal.ofReal (u t (z + l * σ - s + a))) ∂gaussianReal 0 (σ * (1 + e)) ≤
    ENNReal.ofReal (Real.exp (-l * z) * Real.exp (6 * e - l ^ 2 * σ / 2)) *
      ENNReal.ofReal (u (t + σ * (1 + 6 * e)) (z + a)) := by
  have h1 : (σ:ℝ) ≤ 1 := by exact_mod_cast hσ1
  have h2 := super (v := σ * (1 + 6 * e)) ht (by positivity) (by linarith : 0 < a) (by
    push_cast
    have : (σ:ℝ) * (1 + 6 * e) ≤ 1 * 2 := mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
    nlinarith) hz
  push_cast at h2
  refine le_trans (le_of_eq ?_) ((T2 hσ hσ1 he hl hl2 z _ (w_meas t a)).trans
    (mul_le_mul_right h2 _))
  refine lintegral_congr fun s => ?_
  rw [ind_eq]; ring

lemma SL {σ : ℝ≥0} (hσ : 0 < σ) (l : ℝ) {z t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (-l * z) * Real.exp (-(l ^ 2 * σ / 2))) *
      ENNReal.ofReal (u (t + σ) z) ≤
    ∫⁻ s, g1 (z + l * σ - s) * (ENNReal.ofReal (Real.exp (-l * (z + l * σ - s))) *
      ENNReal.ofReal (u t (z + l * σ - s))) ∂gaussianReal 0 σ := by
  have hm : Measurable ((Set.Ici (0:ℝ)).indicator (fun z => ENNReal.ofReal (u t z))) :=
    ((u_measurable t).ennreal_ofReal).indicator measurableSet_Ici
  refine ((mul_le_mul_right (sub (x := z) ht hσ) _).trans (tilt_ge hσ l z _ hm)).trans (le_of_eq ?_)
  refine lintegral_congr fun s => ?_
  have := ind_eq t 0 (z + l * σ - s)
  simp only [add_zero] at this
  rw [this]; ring

lemma BG_lint {σ : ℝ≥0} {c : ℝ} {μ : Measure (ℝ × ℝ)} (h : BG σ c μ) (G : ℝ × ℝ → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ y, G y ∂μ = ∫⁻ s, ∫⁻ d, G ((s + d) / 2, (s - d) / 2)
      ∂gaussianReal 0 (Real.toNNReal (2 * σ - 2 * c)) ∂gaussianReal 0 (Real.toNNReal (2 * σ + 2 * c)) := by
  have hH : Measurable (fun p : ℝ × ℝ => G ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) := by fun_prop
  rw [← lintegral_prod (fun p : ℝ × ℝ => G ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) hH.aemeasurable,
    ← h, lintegral_map hH (by fun_prop)]
  refine lintegral_congr fun y => ?_
  simp only
  congr 1; ext <;> simp

lemma BG_prod (σ : ℝ≥0) : BG σ 0 ((gaussianReal 0 σ).prod (gaussianReal 0 σ)) := by
  have hi : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd ((gaussianReal 0 σ).prod (gaussianReal 0 σ)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp
  have l1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 σ) ((gaussianReal 0 σ).prod (gaussianReal 0 σ)) :=
    ⟨measurable_fst.aemeasurable, by simp⟩
  have l2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 σ) ((gaussianReal 0 σ).prod (gaussianReal 0 σ)) :=
    ⟨measurable_snd.aemeasurable, by simp⟩
  have h := BG_of_cov (P := (gaussianReal 0 σ).prod (gaussianReal 0 σ)) measurable_fst measurable_snd
    (hi.hasGaussianLaw l1.hasGaussianLaw l2.hasGaussianLaw) σ 0
    (by rw [l1.integral_eq]; simp) (by rw [l2.integral_eq]; simp)
    (by rw [l1.variance_eq]; simp) (by rw [l2.variance_eq]; simp)
    (hi.covariance_eq_zero l1.hasGaussianLaw.memLp_two l2.hasGaussianLaw.memLp_two)
  simpa using h

set_option maxHeartbeats 1000000 in
lemma P2 {σ e : ℝ≥0} {c : ℝ} {μ : Measure (ℝ × ℝ)} (h : BG σ c μ) (hσ : 0 < σ)
    (he : (e:ℝ) ≤ 1 / 8) (hc : |c| ≤ e * σ) (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ y, G y ∂μ ≤ ENNReal.ofReal (Real.exp (6 * e)) *
      ∫⁻ x, ∫⁻ y, G (x, y) ∂gaussianReal 0 (σ * (1 + e)) ∂gaussianReal 0 (σ * (1 + e)) := by
  have hσ' : (0:ℝ) < σ := by exact_mod_cast hσ
  have he0 : (0:ℝ) ≤ e := e.2
  have hc1 := (abs_le.mp hc).1
  have hc2 := (abs_le.mp hc).2
  have hes : (e:ℝ) * σ ≤ 1 / 8 * σ := mul_le_mul_of_nonneg_right he hσ'.le
  rw [← lintegral_prod G hG.aemeasurable, BG_lint (BG_prod _) G hG, BG_lint h G hG]
  set W : ℝ≥0 := Real.toNNReal (2 * (σ * (1 + e) : ℝ≥0) + 2 * 0) with hW
  have hW2 : Real.toNNReal (2 * (σ * (1 + e) : ℝ≥0) - 2 * 0) = W := by rw [hW]; simp
  have hWr : (W:ℝ) = 2 * σ * (1 + e) := by
    rw [hW, Real.coe_toNNReal _ (by positivity)]; push_cast; ring
  rw [hW2]
  have key : ∀ x : ℝ, |x| ≤ e * σ → 0 < Real.toNNReal (2 * σ + 2 * x) ∧
      Real.toNNReal (2 * σ + 2 * x) ≤ W ∧
      √(W / (Real.toNNReal (2 * σ + 2 * x) : ℝ≥0)) ≤ Real.exp (3 * e) := by
    intro x hx
    have hx1 := (abs_le.mp hx).1
    have hx2 := (abs_le.mp hx).2
    have hp : 0 < 2 * (σ:ℝ) + 2 * x := by linarith
    refine ⟨by simpa using hp, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hp.le, hWr]; linarith
    · rw [Real.coe_toNNReal _ hp.le, hWr, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul,
        div_le_iff₀ hp]
      have h2 : 1 + 6 * (e:ℝ) ≤ Real.exp ((2:ℕ) * (3 * e)) := by
        have := Real.add_one_le_exp (((2:ℕ):ℝ) * (3 * e)); push_cast at this ⊢; linarith
      calc 2 * σ * (1 + (e:ℝ)) ≤ (1 + 6 * e) * (2 * σ - 2 * (e * σ)) := by
            have : 0 ≤ (σ:ℝ) * e * (4 - 6 * e) := mul_nonneg (by positivity) (by linarith)
            nlinarith
        _ ≤ (1 + 6 * e) * (2 * σ + 2 * x) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 hp.le
  obtain ⟨a1, a2, a3⟩ := key c hc
  obtain ⟨b1, b2, b3⟩ := key (-c) (by rwa [abs_neg])
  rw [show 2 * (σ:ℝ) + 2 * -c = 2 * σ - 2 * c by ring] at b1 b2 b3
  have m1 : Measurable (fun p : ℝ × ℝ => G ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) := by fun_prop
  have m2 : Measurable (fun s => ∫⁻ d, G ((s + d) / 2, (s - d) / 2) ∂gaussianReal 0 W) :=
    m1.lintegral_prod_right'
  calc _ ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (3 * e)) * ∫⁻ d, G ((s + d) / 2, (s - d) / 2)
        ∂gaussianReal 0 W ∂gaussianReal 0 (Real.toNNReal (2 * σ + 2 * c)) := by
        refine lintegral_mono fun s => ?_
        refine (infl b1 b2 _ (by fun_prop)).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal b3) _)
    _ = ENNReal.ofReal (Real.exp (3 * e)) * ∫⁻ s, ∫⁻ d, G ((s + d) / 2, (s - d) / 2)
        ∂gaussianReal 0 W ∂gaussianReal 0 (Real.toNNReal (2 * σ + 2 * c)) := lintegral_const_mul _ m2
    _ ≤ ENNReal.ofReal (Real.exp (3 * e)) * (ENNReal.ofReal (Real.exp (3 * e)) *
        ∫⁻ s, ∫⁻ d, G ((s + d) / 2, (s - d) / 2) ∂gaussianReal 0 W ∂gaussianReal 0 W) :=
        mul_le_mul_right ((infl a1 a2 _ m2).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal a3) _)) _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3; ring

lemma P1 {σ : ℝ≥0} {c : ℝ} {μ : Measure (ℝ × ℝ)} (h : BG σ c μ) (hc : 0 ≤ (σ:ℝ) + c)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ y, F ((y.1 + y.2) / 2) ∂μ = ∫⁻ s, F s ∂gaussianReal 0 (Real.toNNReal ((σ + c) / 2)) := by
  rw [BG_lint h (fun y => F ((y.1 + y.2) / 2)) (by fun_prop)]
  have : ∀ s d : ℝ, ((s + d) / 2 + (s - d) / 2) / 2 = s / 2 := by intros; ring
  simp only [this, lintegral_const, measure_univ, mul_one]
  have h2 := gaussianReal_map_div_const (μ := 0) (v := Real.toNNReal (2 * σ + 2 * c)) 2
  rw [← lintegral_map (f := F) (g := fun s => s / 2) hF (by fun_prop), h2, zero_div]
  congr 2
  rw [← NNReal.coe_inj]
  push_cast
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
  ring

section Chains
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma st1_meas {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (l B : ℝ) (σ : ℕ → ℝ≥0) (k : ℕ) :
    Measurable (fun ω => st (f1 l σ) B k (fun i => X i ω)) :=
  (st_meas (f1_meas l σ) k).comp (measurable_pi_lambda _ hX)

lemma al1_meas {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (l B : ℝ) (σ : ℕ → ℝ≥0) (k : ℕ) :
    Measurable (fun ω => al (f1 l σ) B g1 k (fun i => X i ω)) :=
  (al_meas (f1_meas l σ) g1_meas k).comp (measurable_pi_lambda _ hX)

set_option maxHeartbeats 1000000 in
lemma UB1 {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X P) (σ : ℕ → ℝ≥0) (n : ℕ)
    (hσ : ∀ k < n, 0 < σ k) (hσ1 : ∀ k < n, σ k ≤ 1)
    (hlaw : ∀ k < n, P.map (X k) = gaussianReal 0 (σ k)) (l B : ℝ) (hB : 0 ≤ B) {b : ℝ} (hb : 0 < b) :
    ∫⁻ ω, al (f1 l σ) B g1 n (fun i => X i ω) *
      (ENNReal.ofReal (Real.exp (-l * st (f1 l σ) B n (fun i => X i ω))) *
        ENNReal.ofReal (u b (st (f1 l σ) B n (fun i => X i ω) + 2))) ∂P ≤
    ENNReal.ofReal (Real.exp (-l * B) * Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)))) *
      ENNReal.ofReal (u (b + ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)) (B + 2)) := by
  let U : ℕ → ℝ → ℝ≥0∞ := fun k z => (ENNReal.ofReal (Real.exp (-l * z)) *
    ENNReal.ofReal (u (b + ∑ i ∈ Finset.Ico k n, (σ i : ℝ)) (z + 2))) *
      ENNReal.ofReal (Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico k n, (σ i : ℝ))))
  have hU : ∀ k, Measurable (U k) := fun k =>
    ((by fun_prop : Measurable fun z => ENNReal.ofReal (Real.exp (-l * z))).mul (u_meas2 _ _)).mul_const _
  have h := chain_le (s0 := B) (f1_meas l σ) g1_meas hX hi U hU (Nat.zero_le n) (by
    intro k _ hk z hz
    have hz := g1_ne hz
    have hs := Finset.sum_eq_sum_Ico_succ_bot hk (fun i => (σ i : ℝ))
    have ht : 0 < b + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ) :=
      add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ => (σ i).2)
    have h1 : (σ k : ℝ) ≤ 1 := by exact_mod_cast hσ1 k hk
    have h0 : (σ k : ℝ) ≠ 0 := by exact_mod_cast (hσ k hk).ne'
    have := S1 (a := 2) (hσ k hk) le_rfl (by norm_num) (by linarith) l ht hz
    rw [hlaw k hk]
    simp only [U, f1]
    simp_rw [← mul_assoc]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    simp_rw [mul_assoc]
    refine (mul_le_mul_left this _).trans (le_of_eq ?_)
    rw [hs, div_self h0, Real.sqrt_one, one_mul, ENNReal.ofReal_mul (Real.exp_pos _).le,
      show Real.exp (-(l ^ 2 / 2 * ((σ k : ℝ) + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ)))) =
        Real.exp (-(l ^ 2 * σ k / 2)) * Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ))) by
        rw [← Real.exp_add]; congr 1; ring, ENNReal.ofReal_mul (Real.exp_pos _).le,
      show b + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ) + σ k =
        b + ((σ k : ℝ) + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ)) by ring]
    ring)
  simp only [U, Finset.Ico_self, Finset.sum_empty, add_zero, mul_zero, neg_zero, Real.exp_zero,
    ENNReal.ofReal_one, mul_one, al, st, g1_pos hB, one_mul, lintegral_const, measure_univ] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

set_option maxHeartbeats 1000000 in
lemma LB1 {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X P) (σ : ℕ → ℝ≥0) (n : ℕ)
    (hσ : ∀ k < n, 0 < σ k)
    (hlaw : ∀ k < n, P.map (X k) = gaussianReal 0 (σ k)) (l B : ℝ) (hB : 0 ≤ B) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (Real.exp (-l * B) * Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)))) *
      ENNReal.ofReal (u (b + ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)) B) ≤
    ∫⁻ ω, al (f1 l σ) B g1 n (fun i => X i ω) *
      (ENNReal.ofReal (Real.exp (-l * st (f1 l σ) B n (fun i => X i ω))) *
        ENNReal.ofReal (u b (st (f1 l σ) B n (fun i => X i ω)))) ∂P := by
  let U : ℕ → ℝ → ℝ≥0∞ := fun k z => (ENNReal.ofReal (Real.exp (-l * z)) *
    ENNReal.ofReal (u (b + ∑ i ∈ Finset.Ico k n, (σ i : ℝ)) z)) *
      ENNReal.ofReal (Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico k n, (σ i : ℝ))))
  have hU : ∀ k, Measurable (U k) := fun k =>
    ((by fun_prop : Measurable fun z => ENNReal.ofReal (Real.exp (-l * z))).mul
      (u_measurable _).ennreal_ofReal).mul_const _
  have h := chain_ge (s0 := B) (f1_meas l σ) g1_meas hX hi U hU (Nat.zero_le n) (by
    intro k _ hk z hz
    have hs := Finset.sum_eq_sum_Ico_succ_bot hk (fun i => (σ i : ℝ))
    have ht : 0 < b + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ) :=
      add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ => (σ i).2)
    have := SL (hσ k hk) l (z := z) ht
    rw [hlaw k hk]
    simp only [U, f1]
    simp_rw [← mul_assoc]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    simp_rw [mul_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_left this _)
    rw [hs, ENNReal.ofReal_mul (Real.exp_pos _).le,
      show Real.exp (-(l ^ 2 / 2 * ((σ k : ℝ) + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ)))) =
        Real.exp (-(l ^ 2 * σ k / 2)) * Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ))) by
        rw [← Real.exp_add]; congr 1; ring, ENNReal.ofReal_mul (Real.exp_pos _).le,
      show b + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ) + σ k =
        b + ((σ k : ℝ) + ∑ i ∈ Finset.Ico (k+1) n, (σ i : ℝ)) by ring]
    ring)
  simp only [U, Finset.Ico_self, Finset.sum_empty, add_zero, mul_zero, neg_zero, Real.exp_zero,
    ENNReal.ofReal_one, mul_one, al, st, g1_pos hB, one_mul, lintegral_const, measure_univ] at h
  refine le_trans (le_of_eq ?_) h
  rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

noncomputable def psi (l t z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-l * z)) * ENNReal.ofReal (u t (z + 2))

lemma psi_meas (l t : ℝ) : Measurable (psi l t) :=
  (by fun_prop : Measurable fun z => ENNReal.ofReal (Real.exp (-l * z))).mul (u_meas2 _ _)

set_option maxHeartbeats 1000000 in
lemma PH2 {Y : ℕ → Ω → ℝ × ℝ} (hY : ∀ k, Measurable (Y k)) (hi : iIndepFun Y P) (σ e : ℕ → ℝ≥0)
    (c : ℕ → ℝ) (j n : ℕ) (hj : j ≤ n)
    (hσ : ∀ k < n, 0 < σ k) (hσ1 : ∀ k < n, σ k ≤ 1)
    (hlaw : ∀ k < n, BG (σ k) (c k) (P.map (Y k)))
    (he : ∀ k, j ≤ k → k < n → (e k : ℝ) ≤ 1 / 8) (hc : ∀ k, j ≤ k → k < n → |c k| ≤ e k * σ k)
    (l : ℝ) (hl : 0 ≤ l) (hl2 : l ≤ 2) (B : ℝ × ℝ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ ω, al (f2 l σ) B g2 n (fun i => Y i ω) *
      (psi l b (st (f2 l σ) B n (fun i => Y i ω)).1 * psi l b (st (f2 l σ) B n (fun i => Y i ω)).2) ∂P ≤
    (∫⁻ ω, al (f2 l σ) B g2 j (fun i => Y i ω) *
      (psi l (b + ∑ i ∈ Finset.Ico j n, (σ i * (1 + 6 * e i) : ℝ)) (st (f2 l σ) B j (fun i => Y i ω)).1 *
       psi l (b + ∑ i ∈ Finset.Ico j n, (σ i * (1 + 6 * e i) : ℝ)) (st (f2 l σ) B j (fun i => Y i ω)).2) ∂P)
      * ENNReal.ofReal (Real.exp (∑ i ∈ Finset.Ico j n, (18 * e i - l ^ 2 * σ i : ℝ))) := by
  let τ : ℕ → ℝ := fun k => b + ∑ i ∈ Finset.Ico k n, (σ i * (1 + 6 * e i) : ℝ)
  let A : ℕ → ℝ := fun k => Real.exp (∑ i ∈ Finset.Ico k n, (18 * e i - l ^ 2 * σ i : ℝ))
  let U : ℕ → ℝ × ℝ → ℝ≥0∞ := fun k z => (psi l (τ k) z.1 * psi l (τ k) z.2) * ENNReal.ofReal (A k)
  have hU0 : ∀ k, Measurable (fun z : ℝ × ℝ => psi l (τ k) z.1 * psi l (τ k) z.2) := fun k =>
    ((psi_meas _ _).comp measurable_fst).mul ((psi_meas _ _).comp measurable_snd)
  have hU : ∀ k, Measurable (U k) := fun k => (hU0 k).mul_const _
  have h := chain_le (s0 := B) (f2_meas l σ) g2_meas hY hi U hU hj (by
    intro k hjk hk z hz
    have hz1 := g1_ne (left_ne_zero_of_mul hz)
    have hz2 := g1_ne (right_ne_zero_of_mul hz)
    have ht : 0 < τ (k + 1) :=
      add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ => by positivity)
    have hτ : τ k = τ (k + 1) + σ k * (1 + 6 * e k) := by
      simp only [τ]; rw [Finset.sum_eq_sum_Ico_succ_bot hk]; ring
    have hA : A k = Real.exp (18 * e k - l ^ 2 * σ k) * A (k + 1) := by
      simp only [A]; rw [Finset.sum_eq_sum_Ico_succ_bot hk, Real.exp_add]
    let F : ℝ → ℝ → ℝ≥0∞ := fun z s => g1 (z + l * σ k - s) * psi l (τ (k+1)) (z + l * σ k - s)
    have hF : ∀ z, Measurable (F z) := fun z =>
      (g1_meas.comp (by fun_prop)).mul ((psi_meas _ _).comp (by fun_prop))
    have hS : ∀ z, 0 ≤ z → ∫⁻ s, F z s ∂gaussianReal 0 (σ k * (1 + e k)) ≤
        ENNReal.ofReal (Real.exp (6 * e k - l ^ 2 * σ k / 2)) * psi l (τ k) z := by
      intro z hz
      refine (S2 (a := 2) (hσ k hk) (hσ1 k hk) (he k hjk hk) le_rfl hl hl2 ht hz).trans (le_of_eq ?_)
      rw [hτ]; unfold psi
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-l * z))]
    have e0 : ∀ y : ℝ × ℝ, g2 (f2 l σ k z y) * U (k + 1) (f2 l σ k z y) =
        (F z.1 y.1 * F z.2 y.2) * ENNReal.ofReal (A (k+1)) := by
      intro y; simp only [g2, f2, f1, U, F]; ring
    simp_rw [e0]
    have hFF : Measurable (fun y : ℝ × ℝ => F z.1 y.1 * F z.2 y.2) :=
      ((hF _).comp measurable_fst).mul ((hF _).comp measurable_snd)
    rw [lintegral_mul_const _ hFF]
    have h2 := P2 (hlaw k hk) (hσ k hk) (he k hjk hk) (hc k hjk hk) _ hFF
    simp only at h2
    have e1 : ∫⁻ x, ∫⁻ y, F z.1 x * F z.2 y ∂gaussianReal 0 (σ k * (1 + e k))
        ∂gaussianReal 0 (σ k * (1 + e k)) = (∫⁻ s, F z.1 s ∂gaussianReal 0 (σ k * (1 + e k))) *
          ∫⁻ s, F z.2 s ∂gaussianReal 0 (σ k * (1 + e k)) := by
      rw [← lintegral_mul_const _ (hF _)]
      exact lintegral_congr fun x => lintegral_const_mul _ (hF _)
    rw [e1] at h2
    refine (mul_le_mul_left (h2.trans (mul_le_mul_right (mul_le_mul' (hS _ hz1) (hS _ hz2)) _)) _).trans
      (le_of_eq ?_)
    simp only [U]
    have e2 : ENNReal.ofReal (A k) = ENNReal.ofReal (Real.exp (6 * e k)) *
        (ENNReal.ofReal (Real.exp (6 * e k - l ^ 2 * σ k / 2)) *
        ENNReal.ofReal (Real.exp (6 * e k - l ^ 2 * σ k / 2))) * ENNReal.ofReal (A (k+1)) := by
      have e3 : Real.exp (18 * e k - l ^ 2 * σ k) = Real.exp (6 * e k) *
          (Real.exp (6 * e k - l ^ 2 * σ k / 2) * Real.exp (6 * e k - l ^ 2 * σ k / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      rw [hA, ENNReal.ofReal_mul (Real.exp_pos _).le, e3, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [e2]; ring)
  simp only [U, A, τ, Finset.Ico_self, Finset.sum_empty, add_zero, Real.exp_zero, ENNReal.ofReal_one,
    mul_one] at h
  refine h.trans (le_of_eq ?_)
  simp_rw [← mul_assoc]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

set_option maxHeartbeats 1000000 in
lemma PH1 {Y : ℕ → Ω → ℝ × ℝ} (hY : ∀ k, Measurable (Y k)) (hi : iIndepFun Y P) (σ : ℕ → ℝ≥0)
    (c d : ℕ → ℝ) (j : ℕ)
    (hσ : ∀ k < j, 0 < σ k) (hσ1 : ∀ k < j, σ k ≤ 1)
    (hlaw : ∀ k < j, BG (σ k) (c k) (P.map (Y k)))
    (hc1 : ∀ k < j, c k ≤ σ k) (hc0 : ∀ k < j, 0 < σ k + c k)
    (hd : ∀ k < j, √(σ k / ((σ k + c k) / 2)) ≤ Real.exp (d k))
    (l B : ℝ) (hB : 0 ≤ B) {b : ℝ} (hb : 0 < b) :
    ∫⁻ ω, al (f2 l σ) (B, B) g2 j (fun i => Y i ω) *
      psi l b (((st (f2 l σ) (B, B) j (fun i => Y i ω)).1 + (st (f2 l σ) (B, B) j (fun i => Y i ω)).2) / 2) ∂P ≤
      psi l (b + ∑ i ∈ Finset.Ico 0 j, (σ i : ℝ)) B *
        ENNReal.ofReal (Real.exp (∑ i ∈ Finset.Ico 0 j, (d i - l ^ 2 * σ i / 2 : ℝ))) := by
  let τ : ℕ → ℝ := fun k => b + ∑ i ∈ Finset.Ico k j, (σ i : ℝ)
  let A : ℕ → ℝ := fun k => Real.exp (∑ i ∈ Finset.Ico k j, (d i - l ^ 2 * σ i / 2 : ℝ))
  let U : ℕ → ℝ × ℝ → ℝ≥0∞ := fun k z => psi l (τ k) ((z.1 + z.2) / 2) * ENNReal.ofReal (A k)
  have hU : ∀ k, Measurable (U k) := fun k => ((psi_meas _ _).comp (by fun_prop)).mul_const _
  have h := chain_le (s0 := (B, B)) (f2_meas l σ) g2_meas hY hi U hU (Nat.zero_le j) (by
    intro k _ hk z hz
    have hz1 := g1_ne (left_ne_zero_of_mul hz)
    have hz2 := g1_ne (right_ne_zero_of_mul hz)
    have hx : 0 ≤ (z.1 + z.2) / 2 := by linarith
    have ht : 0 < τ (k + 1) :=
      add_pos_of_pos_of_nonneg hb (Finset.sum_nonneg fun i _ => (σ i).2)
    have hτ : τ k = τ (k + 1) + σ k := by
      simp only [τ]; rw [Finset.sum_eq_sum_Ico_succ_bot hk]; ring
    have hA : A k = Real.exp (d k - l ^ 2 * σ k / 2) * A (k + 1) := by
      simp only [A]; rw [Finset.sum_eq_sum_Ico_succ_bot hk, Real.exp_add]
    set x := (z.1 + z.2) / 2 with hxd
    let F : ℝ → ℝ≥0∞ := fun s => g1 (x + l * σ k - s) * psi l (τ (k+1)) (x + l * σ k - s)
    have hF : Measurable F := (g1_meas.comp (by fun_prop)).mul ((psi_meas _ _).comp (by fun_prop))
    have h1 : (σ k : ℝ) ≤ 1 := by exact_mod_cast hσ1 k hk
    have hv0 : 0 < (σ k + c k) / 2 := by linarith [hc0 k hk]
    have hvv : ((Real.toNNReal ((σ k + c k) / 2) : ℝ≥0) : ℝ) = (σ k + c k) / 2 :=
      Real.coe_toNNReal _ hv0.le
    have hv : 0 < Real.toNNReal ((σ k + c k) / 2) := by simpa using hv0
    have hvσ : Real.toNNReal ((σ k + c k) / 2) ≤ σ k := by
      rw [← NNReal.coe_le_coe, hvv]; linarith [hc1 k hk]
    have hS := S1 (a := 2) hv hvσ (by norm_num) (by linarith) l ht hx
    rw [hvv, ← hτ] at hS
    have e0 : ∀ y : ℝ × ℝ, g2 (f2 l σ k z y) * U (k + 1) (f2 l σ k z y) ≤
        F ((y.1 + y.2) / 2) * ENNReal.ofReal (A (k+1)) := by
      intro y
      have e1 : (f1 l σ k z.1 y.1 + f1 l σ k z.2 y.2) / 2 = x + l * σ k - (y.1 + y.2) / 2 := by
        unfold f1; rw [hxd]; ring
      simp only [g2, f2, U, F, e1]
      rw [mul_assoc (g1 _) (psi _ _ _)]
      refine mul_le_mul_left ?_ _
      by_cases ha : 0 ≤ f1 l σ k z.1 y.1
      · by_cases hb' : 0 ≤ f1 l σ k z.2 y.2
        · rw [g1_pos (show 0 ≤ x + l * σ k - (y.1 + y.2) / 2 by rw [← e1]; linarith)]
          rw [g1_pos ha, g1_pos hb', one_mul]
        · rw [g1_neg hb', mul_zero]; exact bot_le
      · rw [g1_neg ha, zero_mul]; exact bot_le
    refine (lintegral_mono e0).trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, P1 (hlaw k hk) (hc0 k hk).le F hF]
    have hS' : ∫⁻ s, F s ∂gaussianReal 0 (Real.toNNReal ((σ k + c k) / 2)) ≤ _ := hS
    have hp : ENNReal.ofReal (√(σ k / ((σ k + c k) / 2)) *
        (Real.exp (-l * x) * Real.exp (-(l ^ 2 * σ k / 2)))) * ENNReal.ofReal (u (τ k) (x + 2)) ≤
        psi l (τ k) x * ENNReal.ofReal (Real.exp (d k - l ^ 2 * σ k / 2)) := by
      unfold psi
      rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [sub_eq_add_neg, Real.exp_add]
      calc _ ≤ Real.exp (d k) * (Real.exp (-l * x) * Real.exp (-(l ^ 2 * σ k / 2))) :=
            mul_le_mul_of_nonneg_right (hd k hk) (by positivity)
        _ = _ := by ring
    refine (mul_le_mul' hS' le_rfl).trans ((mul_le_mul' hp le_rfl).trans (le_of_eq ?_))
    simp only [U]
    rw [hA, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc])
  have hg : g2 (B, B) = 1 := by simp [g2, g1_pos hB]
  simp only [U, A, τ, Finset.Ico_self, Finset.sum_empty, add_zero, Real.exp_zero, ENNReal.ofReal_one,
    mul_one, al, st, hg, one_mul, lintegral_const, measure_univ, add_self_div_two] at h
  exact h

end Chains

lemma u_le {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : u t y ≤ y / (t * √t) := by
  unfold u
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  rw [neg_div]; exact neg_nonpos.mpr (by positivity)

lemma tt_mono {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : s * √s ≤ t * √t :=
  mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (hs.le.trans h)

noncomputable def iL (z : ℝ) : ℝ≥0∞ := (Set.Iic (9:ℝ)).indicator 1 z
lemma iL_meas : Measurable iL := (measurable_one).indicator measurableSet_Iic
lemma iL_pos {z : ℝ} (h : z ≤ 9) : iL z = 1 := Set.indicator_of_mem (Set.mem_Iic.mpr h) _
lemma iL_neg {z : ℝ} (h : ¬ z ≤ 9) : iL z = 0 :=
  Set.indicator_of_notMem (fun h2 => h (Set.mem_Iic.mp h2)) _

lemma iL_le {l z : ℝ} (hl : 0 ≤ l) (hl2 : l ≤ 2) (hz : 0 ≤ z) :
    iL z ≤ ENNReal.ofReal (Real.exp 79) * psi l 1 z := by
  by_cases h : z ≤ 9
  · rw [iL_pos h]; unfold psi
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    unfold u
    rw [Real.sqrt_one, mul_one, div_one]
    have h1 : 1 ≤ Real.exp 79 * (Real.exp (-l * z) * Real.exp (-(z + 2) ^ 2 / (2 * 1))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.one_le_exp
      have : l * z ≤ 2 * 9 := mul_le_mul hl2 h hz (by norm_num)
      nlinarith
    calc (1:ℝ) ≤ (z + 2) * 1 := by linarith
      _ ≤ (z + 2) * (Real.exp 79 * (Real.exp (-l * z) * Real.exp (-(z + 2) ^ 2 / (2 * 1)))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = _ := by ring
  · rw [iL_neg h]; exact bot_le

lemma low_pt {l z : ℝ} (hl : 0 ≤ l) (hz : 0 ≤ z) :
    ENNReal.ofReal (Real.exp (-l * z)) * ENNReal.ofReal (u 1 z) ≤
      iL z + ENNReal.ofReal (3 * Real.exp (-9)) * psi l 2 z := by
  have hu : u 1 z = z * Real.exp (-z ^ 2 / 2) := by unfold u; simp
  by_cases h : z ≤ 9
  · rw [iL_pos h]
    refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp (-l * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : u 1 z ≤ 1 := by
      rw [hu]
      have h3 : z ≤ Real.exp (z ^ 2 / 2) := by
        have := Real.add_one_le_exp (z ^ 2 / 2); nlinarith [sq_nonneg (z - 1)]
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h3
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (u_nonneg one_pos hz) zero_le_one
      _ = 1 := one_mul 1
  · rw [iL_neg h, zero_add]; push Not at h
    unfold psi
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hu]; unfold u
    have h2 : 2 * √2 ≤ (3:ℝ) := by
      have := Real.sqrt_le_sqrt (show (2:ℝ) ≤ (3/2)^2 by norm_num)
      rw [Real.sqrt_sq (by norm_num)] at this; linarith
    have h3 : Real.exp (-z ^ 2 / 2) ≤ Real.exp (-9) * Real.exp (-(z + 2) ^ 2 / (2 * 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have h4 : z ≤ 3 * ((z + 2) / (2 * √2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith
    calc _ ≤ 3 * ((z + 2) / (2 * √2)) * (Real.exp (-9) * Real.exp (-(z + 2) ^ 2 / (2 * 2))) :=
          mul_le_mul h4 h3 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring

section Mom
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1000000 in
lemma E1 {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X P) (σ : ℕ → ℝ≥0) (n : ℕ)
    (hσ : ∀ k < n, 0 < σ k) (hσ1 : ∀ k < n, σ k ≤ 1)
    (hlaw : ∀ k < n, P.map (X k) = gaussianReal 0 (σ k)) (l : ℝ) (hl : 0 ≤ l) (hl2 : l ≤ 2) :
    ∫⁻ ω, al (f1 l σ) 1 g1 n (fun i => X i ω) * iL (st (f1 l σ) 1 n (fun i => X i ω)) ∂P ≤
    ENNReal.ofReal (3 * Real.exp 79 * Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ))) /
      ((1 + ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)) * √(1 + ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)))) := by
  have h := UB1 hX hi σ n hσ hσ1 hlaw l 1 zero_le_one (b := 1) one_pos
  set V := ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ) with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => (σ i).2
  have hpt : ∀ ω, al (f1 l σ) 1 g1 n (fun i => X i ω) * iL (st (f1 l σ) 1 n (fun i => X i ω)) ≤
      ENNReal.ofReal (Real.exp 79) * (al (f1 l σ) 1 g1 n (fun i => X i ω) *
        psi l 1 (st (f1 l σ) 1 n (fun i => X i ω))) := by
    intro ω
    by_cases h0 : al (f1 l σ) 1 g1 n (fun i => X i ω) = 0
    · simp [h0]
    · rw [mul_left_comm]
      exact mul_le_mul_right (iL_le hl hl2 (g1_ne (al_ne_zero h0))) _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.exp (-l * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := u_le (t := 1 + V) (y := 1 + 2) (by positivity) (by norm_num)
  calc _ = Real.exp 79 * Real.exp (-(l ^ 2 / 2 * V)) * (Real.exp (-l * 1) * u (1 + V) (1 + 2)) := by ring
    _ ≤ Real.exp 79 * Real.exp (-(l ^ 2 / 2 * V)) * (1 * ((1 + 2) / ((1 + V) * √(1 + V)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (u_nonneg (by positivity) (by norm_num)) zero_le_one)
        (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
lemma E2 {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X P) (σ : ℕ → ℝ≥0) (n : ℕ)
    (hσ : ∀ k < n, 0 < σ k) (hσ1 : ∀ k < n, σ k ≤ 1)
    (hlaw : ∀ k < n, P.map (X k) = gaussianReal 0 (σ k)) (l : ℝ) (hl : 0 ≤ l) (hl2 : l ≤ 2)
    (hR : ENNReal.ofReal (1/2) ≤ ∫⁻ y, g1 y ∂(P.map (X n))) :
    ENNReal.ofReal (Real.exp (-2) / 8 * Real.exp (-(l ^ 2 / 2 * ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ))) /
      ((1 + ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)) * √(1 + ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ)))) ≤
    ∫⁻ ω, al (f1 l σ) 1 g1 n (fun i => X i ω) *
      (iL (st (f1 l σ) 1 n (fun i => X i ω)) * g1 (X n ω)) ∂P := by
  have h1 := LB1 hX hi σ n hσ hlaw l 1 zero_le_one (b := 1) one_pos
  have h2 := UB1 hX hi σ n hσ hσ1 hlaw l 1 zero_le_one (b := 2) two_pos
  have h3 := chain_step (s0 := (1:ℝ)) (f1_meas l σ) g1_meas hX hi n (fun p => iL p.1 * g1 p.2)
    ((iL_meas.comp measurable_fst).mul (g1_meas.comp measurable_snd))
  simp only at h3
  rw [h3]
  simp_rw [lintegral_const_mul _ g1_meas, ← mul_assoc]
  set V := ∑ i ∈ Finset.Ico 0 n, (σ i : ℝ) with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => (σ i).2
  set I := ∫⁻ ω, al (f1 l σ) 1 g1 n (fun i => X i ω) * iL (st (f1 l σ) 1 n (fun i => X i ω)) ∂P with hI
  have hm1 : Measurable (fun ω => al (f1 l σ) 1 g1 n (fun i => X i ω) * iL (st (f1 l σ) 1 n (fun i => X i ω))) :=
    (al1_meas hX l 1 σ n).mul (iL_meas.comp (st1_meas hX l 1 σ n))
  rw [lintegral_mul_const _ hm1]
  set D := (1 + V) * √(1 + V) with hD
  have hD0 : 0 < D := by positivity
  set K := Real.exp (-l * 1) * Real.exp (-(l ^ 2 / 2 * V)) with hK
  have hK0 : 0 < K := by positivity
  have h4 : ENNReal.ofReal K * ENNReal.ofReal (u (1 + V) 1) ≤
      I + ENNReal.ofReal (3 * Real.exp (-9)) * (ENNReal.ofReal K * ENNReal.ofReal (u (2 + V) (1 + 2))) := by
    refine h1.trans ?_
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right h2 _) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hI, ← lintegral_add_left hm1]
    refine lintegral_mono fun ω => ?_
    by_cases h0 : al (f1 l σ) 1 g1 n (fun i => X i ω) = 0
    · simp [h0]
    · refine (mul_le_mul_right (low_pt hl (g1_ne (al_ne_zero h0))) _).trans (le_of_eq ?_)
      unfold psi; ring
  have h5 : ENNReal.ofReal (K * (1/4) / D) ≤ I := by
    rw [← ENNReal.ofReal_mul hK0.le, ← ENNReal.ofReal_mul hK0.le,
      ← ENNReal.ofReal_mul (by positivity)] at h4
    have h6 := tsub_le_iff_right.mpr h4
    refine le_trans ?_ h6
    rw [← ENNReal.ofReal_sub _ (by
      have := u_nonneg (t := 2 + V) (y := 1 + 2) (by positivity) (by norm_num); positivity)]
    apply ENNReal.ofReal_le_ofReal
    have a1 : 1 / 2 / D ≤ u (1 + V) 1 := by
      unfold u
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hD0.le
      rw [one_mul]
      have := Real.add_one_le_exp (-1 ^ 2 / (2 * (1 + V)))
      have h7 : 1 / (2 * (1 + V)) ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left <;> linarith
      have h8 : (-1:ℝ) ^ 2 / (2 * (1 + V)) = 1 / (2 * (1 + V)) := by norm_num
      have h9 : -(1:ℝ) ^ 2 / (2 * (1 + V)) = -(1 / (2 * (1 + V))) := by ring
      rw [h9] at this ⊢
      linarith
    have a2 : u (2 + V) (1 + 2) ≤ 3 / D := by
      refine (u_le (by positivity) (by norm_num)).trans ?_
      rw [show (1:ℝ) + 2 = 3 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) hD0 (tt_mono (by positivity) (by linarith))
    have a3 : Real.exp (-9) ≤ 1 / 36 := by
      have h10 : (36:ℝ) ≤ Real.exp 9 := by
        have := Real.add_one_le_exp (3:ℝ)
        have h11 : Real.exp 9 = Real.exp 3 * Real.exp 3 * Real.exp 3 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        rw [h11]
        have h4' : (4:ℝ) ≤ Real.exp 3 := by linarith
        nlinarith [mul_le_mul h4' h4' (by norm_num) (by linarith)]
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h10
    have a4 : 3 * Real.exp (-9) * (K * u (2 + V) (1 + 2)) ≤ 3 * (1/36) * (K * (3 / D)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left a2 hK0.le)
        (mul_nonneg hK0.le (u_nonneg (by positivity) (by norm_num))) (by norm_num)
    have a5 := mul_le_mul_of_nonneg_left a1 hK0.le
    have a6 : K * (1/4) / D = K * (1/2/D) - 3 * (1/36) * (K * (3/D)) := by ring
    linarith
  refine le_trans ?_ (mul_le_mul' h5 hR)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h7 : Real.exp (-2) ≤ Real.exp (-l * 1) := Real.exp_le_exp.mpr (by linarith)
  rw [show K * (1/4) / D * (1/2) = Real.exp (-l * 1) / 8 * Real.exp (-(l ^ 2 / 2 * V)) / D by
    rw [hK]; ring]
  gcongr

lemma al2_eq (l : ℝ) (σ : ℕ → ℝ≥0) (B B' : ℝ) (k : ℕ) (x x' : ℕ → ℝ) :
    st (f2 l σ) (B, B') k (fun i => (x i, x' i)) = (st (f1 l σ) B k x, st (f1 l σ) B' k x') ∧
    al (f2 l σ) (B, B') g2 k (fun i => (x i, x' i)) = al (f1 l σ) B g1 k x * al (f1 l σ) B' g1 k x' := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : st (f2 l σ) (B, B') (k+1) (fun i => (x i, x' i)) =
        (st (f1 l σ) B (k+1) x, st (f1 l σ) B' (k+1) x') := by
      simp only [st, ih.1, f2]
    refine ⟨h1, ?_⟩
    rw [al, h1, ih.2]
    simp only [al, g2]; ring

noncomputable def cm (m : ℕ) : ℝ := ((m:ℝ) + 3) ^ 5 * Real.exp (-m)

lemma cm_summable : Summable cm := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul 5 (r := 1) one_pos
  have h2 := (summable_nat_add_iff 3).mpr h
  refine (h2.mul_left (Real.exp 3)).congr fun m => ?_
  unfold cm; push_cast
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 1000000 in
lemma hand {l τ T z z' : ℝ} (hl : 1 ≤ l) (hT : 1 ≤ T) (hτ : T ≤ τ) (hz : 0 ≤ z) (hz' : 0 ≤ z') :
    psi l τ z * psi l τ z' ≤ ENNReal.ofReal (1 / T ^ 3) *
      ∑' m : ℕ, ENNReal.ofReal (cm m) * psi l (((m:ℝ) + 3) ^ 2) ((z + z') / 2) := by
  set x := (z + z') / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum ⌊x⌋₊) _)
  set m := ⌊x⌋₊
  have hm1 : (m:ℝ) ≤ x := Nat.floor_le hx0
  have hm2 : x < m + 1 := Nat.lt_floor_add_one x
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hτ0 : 0 < τ := by linarith
  have hcm : 0 ≤ cm m := by unfold cm; positivity
  have hub := u_nonneg (t := ((m:ℝ) + 3) ^ 2) (y := x + 2) (by positivity) (by linarith)
  unfold psi
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hcm,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
      (u_nonneg hτ0 (by linarith))), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have a1 : u τ (z + 2) * u τ (z' + 2) ≤ (x + 2) ^ 2 / T ^ 3 := by
    calc _ ≤ ((z + 2) / (τ * √τ)) * ((z' + 2) / (τ * √τ)) :=
          mul_le_mul (u_le hτ0 (by linarith)) (u_le hτ0 (by linarith)) (u_nonneg hτ0 (by linarith))
            (by positivity)
      _ = ((z + 2) * (z' + 2)) / τ ^ 3 := by
          rw [div_mul_div_comm]; congr 1
          calc τ * √τ * (τ * √τ) = τ ^ 2 * (√τ * √τ) := by ring
            _ = τ ^ 3 := by rw [Real.mul_self_sqrt hτ0.le]; ring
      _ ≤ (x + 2) ^ 2 / T ^ 3 := by
          apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by linarith) hτ 3)
          rw [hx]; nlinarith [sq_nonneg (z - z')]
  have a2 : ((m:ℝ) + 3) ^ 2 * Real.exp (-m) ≤ cm m * u (((m:ℝ) + 3) ^ 2) (x + 2) := by
    unfold cm u
    rw [Real.sqrt_sq (by positivity)]
    have e1 : 1 / 2 ≤ Real.exp (-(x + 2) ^ 2 / (2 * ((m:ℝ) + 3) ^ 2)) := by
      have h1 := Real.add_one_le_exp (-(x + 2) ^ 2 / (2 * ((m:ℝ) + 3) ^ 2))
      have h2 : (x + 2) ^ 2 / (2 * ((m:ℝ) + 3) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := pow_le_pow_left₀ (by linarith : 0 ≤ x + 2) (by linarith : x + 2 ≤ m + 3) 2
        linarith
      rw [neg_div] at h1 ⊢; linarith
    have e2 : 1 ≤ (x + 2) * Real.exp (-(x + 2) ^ 2 / (2 * ((m:ℝ) + 3) ^ 2)) := by nlinarith
    have e3 : ((m:ℝ) + 3) ^ 5 * Real.exp (-m) * ((x + 2) / (((m:ℝ) + 3) ^ 2 * (m + 3)) *
      Real.exp (-(x + 2) ^ 2 / (2 * ((m:ℝ) + 3) ^ 2))) = ((m:ℝ) + 3) ^ 2 * Real.exp (-m) *
        ((x + 2) * Real.exp (-(x + 2) ^ 2 / (2 * ((m:ℝ) + 3) ^ 2))) := by
      field_simp
    rw [e3]
    exact le_mul_of_one_le_right (by positivity) e2
  have a3 : (x + 2) ^ 2 * Real.exp (-l * x) ≤ ((m:ℝ) + 3) ^ 2 * Real.exp (-m) := by
    apply mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) _ (Real.exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr; nlinarith
  have e4 : Real.exp (-l * z) * Real.exp (-l * z') = Real.exp (-l * x) * Real.exp (-l * x) := by
    rw [← Real.exp_add, ← Real.exp_add, hx]; congr 1; ring
  calc Real.exp (-l * z) * u τ (z + 2) * (Real.exp (-l * z') * u τ (z' + 2))
      = (Real.exp (-l * z) * Real.exp (-l * z')) * (u τ (z + 2) * u τ (z' + 2)) := by ring
    _ ≤ (Real.exp (-l * x) * Real.exp (-l * x)) * ((x + 2) ^ 2 / T ^ 3) := by
        rw [e4]; exact mul_le_mul_of_nonneg_left a1 (by positivity)
    _ = 1 / T ^ 3 * Real.exp (-l * x) * ((x + 2) ^ 2 * Real.exp (-l * x)) := by ring
    _ ≤ 1 / T ^ 3 * Real.exp (-l * x) * (cm m * u (((m:ℝ) + 3) ^ 2) (x + 2)) :=
        mul_le_mul_of_nonneg_left (a3.trans a2) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
lemma E3 {X X' : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hX' : ∀ k, Measurable (X' k))
    (hi : iIndepFun (fun k ω => (X k ω, X' k ω)) P) (σ e : ℕ → ℝ≥0)
    (c d : ℕ → ℝ) (j n : ℕ) (hj : j ≤ n)
    (hσ : ∀ k < n, 0 < σ k) (hσ1 : ∀ k < n, σ k ≤ 1)
    (hlaw : ∀ k < n, BG (σ k) (c k) (P.map (fun ω => (X k ω, X' k ω))))
    (he : ∀ k, j ≤ k → k < n → (e k : ℝ) ≤ 1 / 8) (hc : ∀ k, j ≤ k → k < n → |c k| ≤ e k * σ k)
    (hc1 : ∀ k < j, c k ≤ σ k) (hc0 : ∀ k < j, 0 < σ k + c k)
    (hd : ∀ k < j, √(σ k / ((σ k + c k) / 2)) ≤ Real.exp (d k))
    (l : ℝ) (hl : 1 ≤ l) (hl2 : l ≤ 2) :
    ∫⁻ ω, (al (f1 l σ) 1 g1 n (fun i => X i ω) * iL (st (f1 l σ) 1 n (fun i => X i ω))) *
      (al (f1 l σ) 1 g1 n (fun i => X' i ω) * iL (st (f1 l σ) 1 n (fun i => X' i ω))) ∂P ≤
    ENNReal.ofReal (3 * Real.exp 158 * (∑' m, cm m) *
      (Real.exp (∑ i ∈ Finset.Ico j n, (18 * e i - l ^ 2 * σ i : ℝ)) *
       Real.exp (∑ i ∈ Finset.Ico 0 j, (d i - l ^ 2 * σ i / 2 : ℝ))) /
      ((1 + ∑ i ∈ Finset.Ico j n, (σ i : ℝ)) ^ 3 *
       ((1 + ∑ i ∈ Finset.Ico 0 j, (σ i : ℝ)) * √(1 + ∑ i ∈ Finset.Ico 0 j, (σ i : ℝ))))) := by
  have hY : ∀ k, Measurable (fun ω => (X k ω, X' k ω)) := fun k => (hX k).prodMk (hX' k)
  have hl0 : 0 ≤ l := by linarith
  have h2 := PH2 hY hi σ e c j n hj hσ hσ1 hlaw he hc l hl0 hl2 (1, 1) (b := 1) one_pos
  set E2 := Real.exp (∑ i ∈ Finset.Ico j n, (18 * e i - l ^ 2 * σ i : ℝ)) with hE2
  set E1 := Real.exp (∑ i ∈ Finset.Ico 0 j, (d i - l ^ 2 * σ i / 2 : ℝ)) with hE1
  set T := 1 + ∑ i ∈ Finset.Ico j n, (σ i : ℝ) with hT
  set V := ∑ i ∈ Finset.Ico 0 j, (σ i : ℝ) with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => (σ i).2
  have hT1 : 1 ≤ T := by
    have : 0 ≤ ∑ i ∈ Finset.Ico j n, (σ i : ℝ) := Finset.sum_nonneg fun i _ => (σ i).2
    linarith
  have hτ : T ≤ 1 + ∑ i ∈ Finset.Ico j n, (σ i * (1 + 6 * e i) : ℝ) := by
    rw [hT]; refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
    exact le_mul_of_one_le_right (σ i).2 (by have := (e i).2; linarith [NNReal.coe_nonneg (e i)])
  have hj' : j ≤ n := hj
  have hS0 : 0 ≤ ∑' m, cm m := tsum_nonneg fun m => by unfold cm; positivity
  have step2 : ∫⁻ ω, al (f2 l σ) (1, 1) g2 j (fun i => (X i ω, X' i ω)) *
      (psi l (1 + ∑ i ∈ Finset.Ico j n, (σ i * (1 + 6 * e i) : ℝ)) (st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).1 *
       psi l (1 + ∑ i ∈ Finset.Ico j n, (σ i * (1 + 6 * e i) : ℝ)) (st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).2) ∂P
      ≤ ENNReal.ofReal (1 / T ^ 3) * (ENNReal.ofReal (∑' m, cm m) *
        (ENNReal.ofReal (3 / ((1 + V) * √(1 + V))) * ENNReal.ofReal E1)) := by
    have hm : Measurable (fun ω => (fun i => (X i ω, X' i ω))) := measurable_pi_lambda _ hY
    have m1 := (al_meas (s0 := ((1:ℝ), (1:ℝ))) (f2_meas l σ) g2_meas j).comp hm
    have m2 := (st_meas (s0 := ((1:ℝ), (1:ℝ))) (f2_meas l σ) j).comp hm
    have hpt : ∀ ω, al (f2 l σ) (1, 1) g2 j (fun i => (X i ω, X' i ω)) *
      (psi l (1 + ∑ i ∈ Finset.Ico j n, (σ i * (1 + 6 * e i) : ℝ)) (st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).1 *
       psi l (1 + ∑ i ∈ Finset.Ico j n, (σ i * (1 + 6 * e i) : ℝ)) (st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).2)
       ≤ ENNReal.ofReal (1 / T ^ 3) * ∑' m : ℕ, ENNReal.ofReal (cm m) *
        (al (f2 l σ) (1, 1) g2 j (fun i => (X i ω, X' i ω)) * psi l (((m:ℝ) + 3) ^ 2)
        (((st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).1 + (st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).2) / 2)) := by
      intro ω
      by_cases h0 : al (f2 l σ) (1, 1) g2 j (fun i => (X i ω, X' i ω)) = 0
      · simp [h0]
      · have hg := al_ne_zero h0
        refine (mul_le_mul_right (hand hl hT1 hτ (g1_ne (left_ne_zero_of_mul hg))
          (g1_ne (right_ne_zero_of_mul hg))) _).trans (le_of_eq ?_)
        rw [mul_left_comm, ← ENNReal.tsum_mul_left]
        congr 1; refine tsum_congr fun m => ?_
        rw [mul_left_comm]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have hmm : ∀ m : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (cm m) *
        (al (f2 l σ) (1, 1) g2 j (fun i => (X i ω, X' i ω)) * psi l (((m:ℝ) + 3) ^ 2)
        (((st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).1 +
          (st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).2) / 2))) P := by
      intro m
      have m3 : Measurable (fun ω => psi l (((m:ℝ) + 3) ^ 2)
        (((st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).1 +
          (st (f2 l σ) (1, 1) j (fun i => (X i ω, X' i ω))).2) / 2)) :=
        (psi_meas _ _).comp ((((measurable_fst.comp m2)).add (measurable_snd.comp m2)).div_const 2)
      have m4 : Measurable (fun ω => al (f2 l σ) (1, 1) g2 j (fun i => (X i ω, X' i ω))) := m1
      exact ((m4.mul m3).const_mul _).aemeasurable
    rw [lintegral_tsum hmm]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by unfold cm; positivity) cm_summable,
      ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    refine (PH1 hY hi σ c d j (fun k hk => hσ k (by omega)) (fun k hk => hσ1 k (by omega))
      (fun k hk => hlaw k (by omega)) hc1 hc0 hd l 1 zero_le_one (b := ((m:ℝ) + 3) ^ 2)
      (by positivity)).trans ?_
    refine mul_le_mul_left ?_ _
    unfold psi
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have b1 : Real.exp (-l * 1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hb1 : 1 ≤ ((m:ℝ) + 3) ^ 2 := by nlinarith
    have b2 : u (((m:ℝ) + 3) ^ 2 + V) (1 + 2) ≤ 3 / ((1 + V) * √(1 + V)) := by
      refine (u_le (by positivity) (by norm_num)).trans ?_
      rw [show (1:ℝ) + 2 = 3 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (tt_mono (by positivity) (by linarith))
    calc _ ≤ 1 * (3 / ((1 + V) * √(1 + V))) :=
          mul_le_mul b1 b2 (u_nonneg (by positivity) (by norm_num)) zero_le_one
      _ = _ := one_mul _
  have hpt : ∀ ω, (al (f1 l σ) 1 g1 n (fun i => X i ω) * iL (st (f1 l σ) 1 n (fun i => X i ω))) *
      (al (f1 l σ) 1 g1 n (fun i => X' i ω) * iL (st (f1 l σ) 1 n (fun i => X' i ω))) ≤
      ENNReal.ofReal (Real.exp 158) * (al (f2 l σ) (1, 1) g2 n (fun i => (X i ω, X' i ω)) *
        (psi l 1 (st (f2 l σ) (1, 1) n (fun i => (X i ω, X' i ω))).1 *
         psi l 1 (st (f2 l σ) (1, 1) n (fun i => (X i ω, X' i ω))).2)) := by
    intro ω
    obtain ⟨q1, q2⟩ := al2_eq l σ 1 1 n (fun i => X i ω) (fun i => X' i ω)
    rw [q1, q2]
    by_cases h0 : al (f1 l σ) 1 g1 n (fun i => X i ω) = 0
    · simp [h0]
    by_cases h0' : al (f1 l σ) 1 g1 n (fun i => X' i ω) = 0
    · simp [h0']
    have r1 := iL_le hl0 hl2 (g1_ne (al_ne_zero h0))
    have r2 := iL_le hl0 hl2 (g1_ne (al_ne_zero h0'))
    have e158 : ENNReal.ofReal (Real.exp 158) = ENNReal.ofReal (Real.exp 79) * ENNReal.ofReal (Real.exp 79) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; norm_num
    rw [e158]
    refine (mul_le_mul' (mul_le_mul_right r1 _) (mul_le_mul_right r2 _)).trans (le_of_eq ?_)
    ring
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (h2.trans (mul_le_mul_left step2 _)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end Mom

noncomputable def hh (m : ℕ) : ℝ := 1 / ((1 + (m:ℝ)) * √(1 + (m:ℝ)))

lemma hh_pos (m : ℕ) : 0 < hh m := by unfold hh; positivity

lemma hh_summable : Summable hh := by
  have h := (Real.summable_one_div_nat_rpow (p := 3/2)).mpr (by norm_num)
  refine ((summable_nat_add_iff 1).mpr h).congr fun m => ?_
  unfold hh
  have h0 : (0:ℝ) < 1 + m := by positivity
  push_cast
  rw [add_comm (m:ℝ) 1, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add h0, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

noncomputable def lam (n : ℕ) : ℝ := 2 - 3 / 2 * (Real.log n / n)

lemma log_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx.ne' two_ne_zero] at h
  have := Real.log_two_lt_d9
  linarith

lemma lam_bds {n : ℕ} (hn : 1 ≤ n) : 1 ≤ lam n ∧ lam n ≤ 2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log n / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn0 two_pos]; linarith [log_half hn0]
  have h2 : 0 ≤ Real.log n / n := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hn0.le
  unfold lam; constructor <;> linarith

lemma exp_log32 {x : ℝ} (hx : 0 < x) : Real.exp (3 / 2 * Real.log x) = x * √x := by
  rw [show 3 / 2 * Real.log x = Real.log x + Real.log x * (1/2) by ring, Real.exp_add,
    Real.exp_log hx, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]

lemma logsq {n : ℕ} (hn : 1 ≤ n) : (Real.log n) ^ 2 / n ≤ 4 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have h1 : Real.log n ≤ 2 * √n := by
    have := Real.log_le_self (Real.sqrt_nonneg (n:ℝ))
    rw [Real.log_sqrt hn0.le] at this; linarith
  rw [div_le_iff₀ hn0]
  calc (Real.log n) ^ 2 ≤ (2 * √n) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * n := by rw [mul_pow, Real.sq_sqrt hn0.le]; norm_num

/-- exponent bounds for the one point function -/
lemma num1 {C V : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hV : |V - n / 2| ≤ C) :
    n - 3 / 2 * Real.log n - 2 * C ≤ lam n ^ 2 / 2 * V ∧
    lam n ^ 2 / 2 * V ≤ n - 3 / 2 * Real.log n + 3 + 2 * C := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨a1, a2⟩ := lam_bds hn
  have hl : lam n ^ 2 / 2 * (n / 2) = n - 3 / 2 * Real.log n + 9 / 16 * ((Real.log n) ^ 2 / n) := by
    unfold lam; field_simp; ring
  have h3 := logsq hn
  have h4 : 0 ≤ (Real.log n) ^ 2 / n := by positivity
  have h5 : lam n ^ 2 / 2 ≤ 2 := by nlinarith
  have h6 : 0 ≤ lam n ^ 2 / 2 := by positivity
  have h7 : lam n ^ 2 / 2 * V = lam n ^ 2 / 2 * (n / 2) + lam n ^ 2 / 2 * (V - n / 2) := by ring
  have h8 : |lam n ^ 2 / 2 * (V - n / 2)| ≤ 2 * C := by
    rw [abs_mul, abs_of_nonneg h6]
    exact mul_le_mul h5 hV (abs_nonneg _) (by norm_num)
  have h9 := abs_le.mp h8
  rw [h7, hl]
  constructor <;> linarith [h9.1, h9.2]

lemma t32 {W t m : ℝ} (hW : 1 ≤ W) (hm : 0 < m) (h : m / W ≤ t) :
    1 / (t * √t) ≤ W ^ 2 * (1 / (m * √m)) := by
  have hW0 : 0 < W := by linarith
  have h1 := tt_mono (by positivity) h
  have h2 : m * √m / W ^ 2 ≤ m / W * √(m / W) := by
    rw [Real.sqrt_div hm.le, div_mul_div_comm]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : √W ≤ W := by
      rw [Real.sqrt_le_left hW0.le]; nlinarith
    nlinarith
  have h3 : 0 < m * √m / W ^ 2 := by positivity
  calc 1 / (t * √t) ≤ 1 / (m * √m / W ^ 2) := one_div_le_one_div_of_le h3 (h2.trans h1)
    _ = _ := by field_simp

lemma bern {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    Real.exp (Real.log n * (r / n)) ≤ 1 + r := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.rpow_def_of_pos hn0]
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := (n:ℝ) - 1) (by linarith)
    (p := (r:ℝ) / n) (by positivity) ((div_le_one hn0).mpr hr')
  rw [show 1 + ((n:ℝ) - 1) = n by ring] at h
  refine h.trans ?_
  have : (r:ℝ) / n * (n - 1) = r - r / n := by field_simp
  have h2 : 0 ≤ (r:ℝ) / n := by positivity
  rw [this]; linarith

lemma split32 {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h : t ≤ a + b) :
    t * √t ≤ 4 * (a * √a + b * √b) := by
  have h2 : ∀ x : ℝ, 0 < x → (2 * x) * √(2 * x) ≤ 4 * (x * √x) := by
    intro x hx
    rw [Real.sqrt_mul two_pos.le]
    have : √2 ≤ (2:ℝ) := by rw [Real.sqrt_le_left two_pos.le]; norm_num
    have h3 : 0 ≤ x * √x := by positivity
    nlinarith
  have ha' : 0 ≤ a * √a := by positivity
  have hb' : 0 ≤ b * √b := by positivity
  rcases le_total a b with hab | hab
  · have := (tt_mono ht (by linarith : t ≤ 2 * b)).trans (h2 b hb); linarith
  · have := (tt_mono ht (by linarith : t ≤ 2 * a)).trans (h2 a ha); linarith

set_option maxHeartbeats 1000000 in
/-- numeric bound for the two point function -/
lemma num2 {C V S E D : ℝ} (hC : 0 ≤ C) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) (hV0 : 0 ≤ V)
    (hS0 : 0 ≤ S) (hV : |V - j / 2| ≤ C) (hS : |V + S - n / 2| ≤ C) (hE : E ≤ C) (hD : D ≤ C) :
    Real.exp (18 * E - lam n ^ 2 * S) * Real.exp (D - lam n ^ 2 * V / 2) /
      ((1 + S) ^ 3 * ((1 + V) * √(1 + V))) ≤
    Real.exp (25 * C) * (2 * (1 + 2 * C)) ^ 5 * 4 * Real.exp (-(2 * n - j)) * (hh (n - j) + hh j) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨a1, a2⟩ := lam_bds hn
  obtain ⟨r, hr⟩ : ∃ r, n = j + r := ⟨n - j, by omega⟩
  have hnr : n - j = r := by omega
  have hrn : r ≤ n := by omega
  have hnR : (n:ℝ) = j + r := by exact_mod_cast hr
  rw [hnr]
  set W := 2 * (1 + 2 * C) with hW
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have v1 := abs_le.mp hV
  have v2 := abs_le.mp hS
  have b1 : (1 + (j:ℝ)) / W ≤ 1 + V := by
    rw [div_le_iff₀ hW0, hW]; nlinarith [mul_nonneg hV0 hC, v1.1]
  have b2 : (1 + (r:ℝ)) / W ≤ 1 + S := by
    rw [div_le_iff₀ hW0, hW]; nlinarith [mul_nonneg hS0 hC, v1.2, v2.1]
  have b3 : 1 / (1 + S) ^ 3 ≤ W ^ 3 * (1 / (1 + (r:ℝ)) ^ 3) := by
    calc 1 / (1 + S) ^ 3 ≤ 1 / ((1 + (r:ℝ)) / W) ^ 3 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) b2 3)
      _ = _ := by field_simp
  have b4 := t32 hW1 (show 0 < 1 + (j:ℝ) by positivity) b1
  have hx0 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have e1 : 18 * E - lam n ^ 2 * S + (D - lam n ^ 2 * V / 2) ≤
      25 * C + (-(2 * n - j) + (3 / 2 * Real.log n + 3 / 2 * (Real.log n * (r / n)))) := by
    have l1 : 1 - 3 / 2 * (Real.log n / n) ≤ lam n ^ 2 / 4 := by
      have : lam n ^ 2 / 4 = 1 - 3 / 2 * (Real.log n / n) + 9 / 16 * (Real.log n / n) ^ 2 := by
        unfold lam; ring
      rw [this]; nlinarith [sq_nonneg (Real.log n / n)]
    have l2 : lam n ^ 2 ≤ 4 := by nlinarith
    have l3 : lam n ^ 2 * S + lam n ^ 2 * V / 2 = lam n ^ 2 * ((V + S) - V / 2) := by ring
    have l4 : (2 * n - j) / 4 - 3 / 2 * C ≤ (V + S) - V / 2 := by linarith [v1.2, v2.1]
    have l5 : lam n ^ 2 * ((2 * n - j) / 4 - 3 / 2 * C) ≤ lam n ^ 2 * ((V + S) - V / 2) :=
      mul_le_mul_of_nonneg_left l4 (sq_nonneg _)
    have l6 : (1 - 3 / 2 * (Real.log n / n)) * (2 * n - j) ≤ lam n ^ 2 / 4 * (2 * n - j) :=
      mul_le_mul_of_nonneg_right l1 (by linarith)
    have l7 : (1 - 3 / 2 * (Real.log n / n)) * (2 * n - j) =
        (2 * n - j) - (3 / 2 * Real.log n + 3 / 2 * (Real.log n * (r / n))) := by
      have : (r:ℝ) = n - j := by linarith
      rw [this]; field_simp; ring
    have l8 : lam n ^ 2 * (3 / 2 * C) ≤ 4 * (3 / 2 * C) := mul_le_mul_of_nonneg_right l2 (by positivity)
    nlinarith
  have hr1 : (0:ℝ) < 1 + r := by positivity
  have hj1 : (0:ℝ) < 1 + j := by positivity
  have e2 : Real.exp (3 / 2 * (Real.log n * (r / n))) ≤ (1 + r) * √(1 + r) := by
    have h1 := bern hn hrn
    have h2 : Real.exp (3 / 2 * (Real.log n * (r / n))) =
      Real.exp (Real.log n * (r / n)) * √(Real.exp (Real.log n * (r / n))) := by
      rw [← exp_log32 (Real.exp_pos _), Real.log_exp]
    rw [h2]
    exact tt_mono (Real.exp_pos _) h1
  have e3 : Real.exp (18 * E - lam n ^ 2 * S) * Real.exp (D - lam n ^ 2 * V / 2) ≤
      Real.exp (25 * C) * (Real.exp (-(2 * n - j)) * ((n * √n) * ((1 + r) * √(1 + r)))) := by
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr e1).trans ?_
    rw [Real.exp_add, Real.exp_add, Real.exp_add, exp_log32 hn0]
    gcongr
  have e4 : (n * √n) * ((1 + r) * √(1 + r)) * (1 / (1 + (r:ℝ)) ^ 3 * (1 / ((1 + j) * √(1 + j)))) ≤
      4 * (hh r + hh j) := by
    set t : ℝ := n / ((1 + r) * (1 + j)) with ht
    have ht0 : 0 < t := by positivity
    have h1 : t ≤ 1 / (1 + (r:ℝ)) + 1 / (1 + j) := by
      rw [ht, div_add_div _ _ hr1.ne' hj1.ne']
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have h2 := split32 (by positivity) (by positivity) ht0 h1
    have h3 : ∀ x : ℝ, 0 < x → 1 / x * √(1 / x) = 1 / (x * √x) := by
      intro x hx; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp
    rw [h3 _ hr1, h3 _ hj1] at h2
    unfold hh
    refine le_trans (le_of_eq ?_) h2
    rw [ht, Real.sqrt_div hn0.le, Real.sqrt_mul hr1.le]
    have q1 : √(1 + (r:ℝ)) ^ 2 = 1 + r := Real.sq_sqrt hr1.le
    have q2 : √(1 + (r:ℝ)) ≠ 0 := by positivity
    have q3 : √(1 + (j:ℝ)) ≠ 0 := by positivity
    rw [div_mul_div_comm, one_mul, mul_one_div, div_mul_div_comm,
      div_eq_div_iff (by positivity) (by positivity)]
    calc _ = (n * √n) * (1 + r) * (√(1 + (r:ℝ)) ^ 2) * ((1 + r) * (1 + j) * √(1 + j)) := by ring
      _ = _ := by rw [q1]; ring
  calc _ = (Real.exp (18 * E - lam n ^ 2 * S) * Real.exp (D - lam n ^ 2 * V / 2)) *
        (1 / (1 + S) ^ 3 * (1 / ((1 + V) * √(1 + V)))) := by
          rw [one_div_mul_one_div, mul_one_div]
    _ ≤ (Real.exp (25 * C) * (Real.exp (-(2 * n - j)) * ((n * √n) * ((1 + r) * √(1 + r))))) *
        (W ^ 3 * (1 / (1 + (r:ℝ)) ^ 3) * (W ^ 2 * (1 / ((1 + j) * √(1 + j))))) :=
        mul_le_mul e3 (mul_le_mul b3 b4 (by positivity) (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (25 * C) * W ^ 5 * Real.exp (-(2 * n - j)) *
        ((n * √n) * ((1 + r) * √(1 + r)) * (1 / (1 + (r:ℝ)) ^ 3 * (1 / ((1 + j) * √(1 + j))))) := by ring
    _ ≤ Real.exp (25 * C) * W ^ 5 * Real.exp (-(2 * n - j)) * (4 * (hh r + hh j)) :=
        mul_le_mul_of_nonneg_left e4 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Second moment method in `ℝ≥0∞`. -/
lemma second_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Ω → ℝ≥0∞) (hF : Measurable F) (hfin : ∀ ω, F ω ≠ ⊤) {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (h1 : ENNReal.ofReal c ≤ ∫⁻ ω, F ω ∂P) (h2 : ∫⁻ ω, F ω * F ω ∂P ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (c ^ 2 / M) ≤ P {ω | F ω ≠ 0} := by
  have hS : MeasurableSet {ω | F ω ≠ 0} := (measurableSet_eq_fun hF measurable_const).compl
  set s := M / c with hs
  have hs0 : 0 < s := by positivity
  have hpt : ∀ ω, F ω ≤ ENNReal.ofReal (1 / (2 * s)) * (F ω * F ω) +
      ENNReal.ofReal (s / 2) * ({ω | F ω ≠ 0} : Set Ω).indicator 1 ω := by
    intro ω
    by_cases h0 : F ω = 0
    · rw [h0]; exact bot_le
    · rw [Set.indicator_of_mem (show ω ∈ {ω | F ω ≠ 0} from h0), Pi.one_apply, mul_one]
      obtain ⟨x, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ F ω = ENNReal.ofReal x :=
        ⟨(F ω).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hfin ω)).symm⟩
      rw [hx.2, ← ENNReal.ofReal_mul hx.1, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by have := hx.1; positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have : 1 / (2 * s) * (x * x) + s / 2 - x = (x - s) ^ 2 / (2 * s) := by field_simp; ring
      have h3 : 0 ≤ (x - s) ^ 2 / (2 * s) := by positivity
      linarith
  have h3 := h1.trans (lintegral_mono hpt)
  have hFF : Measurable (fun ω => F ω * F ω) := hF.mul hF
  rw [lintegral_add_left (hFF.const_mul _), lintegral_const_mul _ hFF,
    lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS] at h3
  have h4 := h3.trans (add_le_add_left (mul_le_mul_right h2 _) _)
  have hp : P {ω | F ω ≠ 0} = ENNReal.ofReal (P.real {ω | F ω ≠ 0}) := by simp
  rw [hp] at h4 ⊢
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  apply ENNReal.ofReal_le_ofReal
  have h5 : 1 / (2 * s) * M = c / 2 := by rw [hs]; field_simp
  rw [h5] at h4
  have h6 : c / 2 ≤ s / 2 * P.real {ω | F ω ≠ 0} := by linarith
  have h7 : c ^ 2 / M = (c / 2) * (2 / s) := by rw [hs]; field_simp
  rw [h7]
  calc _ ≤ (s / 2 * P.real {ω | F ω ≠ 0}) * (2 / s) := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by field_simp

/-- The data for the branching estimate. -/
structure Dat (C : ℝ) (n N : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (σ : ℕ → ℝ≥0)
    (X : Fin N → ℕ → Ω → ℝ) (J : Fin N → Fin N → ℕ) : Prop where
  meas : ∀ i k, Measurable (X i k)
  ind : ∀ i, iIndepFun (X i) P
  ind2 : ∀ i i', iIndepFun (fun k ω => (X i k ω, X i' k ω)) P
  pos : ∀ k < n, 0 < σ k
  le1 : ∀ k < n, σ k ≤ 1
  law : ∀ i, ∀ k < n, P.map (X i k) = gaussianReal 0 (σ k)
  res : ∀ i, ENNReal.ofReal (1/2) ≤ ∫⁻ y, g1 y ∂(P.map (X i n))
  var : ∀ j ≤ n, |∑ k ∈ Finset.Ico 0 j, (σ k : ℝ) - j / 2| ≤ C
  Jle : ∀ i i', J i i' ≤ n
  pair : ∀ i i', i ≠ i' → ∃ (e : ℕ → ℝ≥0) (c d : ℕ → ℝ),
    (∀ k < n, BG (σ k) (c k) (P.map (fun ω => (X i k ω, X i' k ω)))) ∧
    (∀ k, J i i' ≤ k → k < n → (e k : ℝ) ≤ 1 / 8) ∧
    (∀ k, J i i' ≤ k → k < n → |c k| ≤ e k * σ k) ∧
    (∀ k < J i i', c k ≤ σ k) ∧ (∀ k < J i i', 0 < σ k + c k) ∧
    (∀ k < J i i', √(σ k / ((σ k + c k) / 2)) ≤ Real.exp (d k)) ∧
    ∑ k ∈ Finset.Ico (J i i') n, (e k : ℝ) ≤ C ∧ ∑ k ∈ Finset.Ico 0 (J i i'), d k ≤ C
  count : ∀ i, ∀ j ≤ n, (((Finset.univ.filter fun i' => i ≠ i' ∧ J i i' = j).card : ℕ) : ℝ) ≤
    C * Real.exp (n - j)
  Nlo : Real.exp n / C ≤ N
  Nhi : (N:ℝ) ≤ C * Real.exp n

set_option maxHeartbeats 1000000 in
theorem brw {C : ℝ} (hC : 1 ≤ C) : ∃ p : ℝ, 0 < p ∧ ∀ (n N : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (σ : ℕ → ℝ≥0) (X : Fin N → ℕ → Ω → ℝ)
    (J : Fin N → Fin N → ℕ), 1 ≤ n → Dat C n N Ω P σ X J →
    ENNReal.ofReal p ≤ P {ω | ∃ i, al (f1 (lam n) σ) 1 g1 n (fun k => X i k ω) ≠ 0 ∧
      st (f1 (lam n) σ) 1 n (fun k => X i k ω) ≤ 9 ∧ 0 ≤ X i n ω} := by
  have hC0 : 0 < C := by linarith
  set W := 2 * (1 + 2 * C) with hW
  have hW1 : 1 ≤ W := by linarith
  set A := 1 + C + 1 with hA
  set c1 := 1 / C * (Real.exp (-2) / 8 * Real.exp (-(3 + 2 * C)) / (A * √A)) with hc1
  have hA0 : 0 < A := by positivity
  have hc1p : 0 < c1 := by positivity
  set S0 := ∑' m, hh m with hS0
  have hS0p : 0 ≤ S0 := tsum_nonneg fun m => (hh_pos m).le
  have hcm0 : 0 ≤ ∑' m, cm m := tsum_nonneg fun m => by unfold cm; positivity
  set K2 := 3 * Real.exp 158 * (∑' m, cm m) * (Real.exp (25 * C) * W ^ 5 * 4) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  set M := C * (3 * Real.exp 79 * Real.exp (2 * C) * W ^ 2) + C * (C * K2 * (2 * S0)) with hM
  have hMp : 0 < M := by positivity
  refine ⟨c1 ^ 2 / M, by positivity, ?_⟩
  intro n N Ω _ P _ σ X J hn D
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨a1, a2⟩ := lam_bds hn
  have a0 : 0 ≤ lam n := by linarith
  set V := ∑ k ∈ Finset.Ico 0 n, (σ k : ℝ) with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => (σ i).2
  have hVb := D.var n le_rfl
  rw [← hV] at hVb
  have hVb' := abs_le.mp hVb
  obtain ⟨n1, n2⟩ := num1 hC0.le hn hVb
  let G : Fin N → Ω → ℝ≥0∞ := fun i ω => al (f1 (lam n) σ) 1 g1 n (fun k => X i k ω) *
    iL (st (f1 (lam n) σ) 1 n (fun k => X i k ω))
  let f : Fin N → Ω → ℝ≥0∞ := fun i ω => al (f1 (lam n) σ) 1 g1 n (fun k => X i k ω) *
    (iL (st (f1 (lam n) σ) 1 n (fun k => X i k ω)) * g1 (X i n ω))
  have hfm : ∀ i, Measurable (f i) := fun i =>
    (al1_meas (D.meas i) _ _ _ _).mul ((iL_meas.comp (st1_meas (D.meas i) _ _ _ _)).mul
      (g1_meas.comp (D.meas i n)))
  have hal1 : ∀ (k : ℕ) (x : ℕ → ℝ), al (f1 (lam n) σ) 1 g1 k x ≤ 1 := by
    intro k x
    induction k with
    | zero => exact g1_le _
    | succ k ih => exact mul_le_one' ih (g1_le _)
  have hiL1 : ∀ z, iL z ≤ 1 := by
    intro z
    by_cases h : z ≤ 9
    · rw [iL_pos h]
    · rw [iL_neg h]; exact bot_le
  have hfG : ∀ i ω, f i ω ≤ G i ω := by
    intro i ω
    exact mul_le_mul_right (mul_le_of_le_one_right' (g1_le _)) _
  have hG1 : ∀ i ω, G i ω ≤ 1 := fun i ω => mul_le_one' (hal1 _ _) (hiL1 _)
  have hf1 : ∀ i ω, f i ω ≤ 1 := fun i ω => (hfG i ω).trans (hG1 i ω)
  let F : Ω → ℝ≥0∞ := fun ω => ∑ i, f i ω
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ => hfm i
  have hFfin : ∀ ω, F ω ≠ ⊤ := fun ω => ENNReal.sum_ne_top.mpr fun i _ =>
    ((hf1 i ω).trans_lt ENNReal.one_lt_top).ne
  -- first moment
  have hup : 1 + V ≤ n * A := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [hA]; nlinarith [hVb'.2]
  have m1 : ENNReal.ofReal c1 ≤ ∫⁻ ω, F ω ∂P := by
    rw [lintegral_finsetSum _ fun i _ => hfm i]
    have hi : ∀ i, ENNReal.ofReal (Real.exp (-2) / 8 * Real.exp (-(3 + 2 * C)) / (A * √A) *
        Real.exp (-n)) ≤ ∫⁻ ω, f i ω ∂P := by
      intro i
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (E2 (D.meas i) (D.ind i) σ n D.pos D.le1 (D.law i)
        (lam n) a0 a2 (D.res i))
      rw [← hV]
      have h1 : (1 + V) * √(1 + V) ≤ (n * √n) * (A * √A) := by
        refine (tt_mono (by positivity) hup).trans (le_of_eq ?_)
        rw [Real.sqrt_mul hn0.le]; ring
      have h2 : Real.exp (-n) * (n * √n) * Real.exp (-(3 + 2 * C)) ≤ Real.exp (-(lam n ^ 2 / 2 * V)) := by
        rw [← exp_log32 hn0, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr; linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ Real.exp (-2) / 8 * Real.exp (-(3 + 2 * C)) * Real.exp (-n) * ((n * √n) * (A * √A)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.exp (-2) / 8 * (Real.exp (-n) * (n * √n) * Real.exp (-(3 + 2 * C))) * (A * √A) := by ring
        _ ≤ _ := by gcongr
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => hi i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    have h3 : Real.exp n * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
    calc c1 = Real.exp n / C * (Real.exp (-2) / 8 * Real.exp (-(3 + 2 * C)) / (A * √A) * Real.exp (-n)) := by
          rw [hc1]
          calc _ = 1 / C * (Real.exp (-2) / 8 * Real.exp (-(3 + 2 * C)) / (A * √A)) *
                (Real.exp n * Real.exp (-n)) := by rw [h3, mul_one]
            _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right D.Nlo (by positivity)
  -- second moment
  have dg : ∀ i, ∫⁻ ω, f i ω * f i ω ∂P ≤
      ENNReal.ofReal (3 * Real.exp 79 * Real.exp (2 * C) * W ^ 2 * Real.exp (-n)) := by
    intro i
    have h1 : ∫⁻ ω, f i ω * f i ω ∂P ≤ ∫⁻ ω, G i ω ∂P :=
      lintegral_mono fun ω => (mul_le_of_le_one_right' (hf1 i ω)).trans (hfG i ω)
    refine h1.trans ((E1 (D.meas i) (D.ind i) σ n D.pos D.le1 (D.law i) (lam n) a0 a2).trans
      (ENNReal.ofReal_le_ofReal ?_))
    rw [← hV]
    have h2 : (n:ℝ) / W ≤ 1 + V := by
      rw [div_le_iff₀ (by positivity), hW]; nlinarith [mul_nonneg hV0 hC0.le, hVb'.1]
    have h3 := t32 hW1 hn0 h2
    have h4 : Real.exp (-(lam n ^ 2 / 2 * V)) ≤ Real.exp (-n) * (n * √n) * Real.exp (2 * C) := by
      rw [← exp_log32 hn0, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith
    calc _ = 3 * Real.exp 79 * (Real.exp (-(lam n ^ 2 / 2 * V)) * (1 / ((1 + V) * √(1 + V)))) := by ring
      _ ≤ 3 * Real.exp 79 * ((Real.exp (-n) * (n * √n) * Real.exp (2 * C)) * (W ^ 2 * (1 / (n * √n)))) := by
          gcongr
      _ = 3 * Real.exp 79 * Real.exp (2 * C) * W ^ 2 * Real.exp (-n) * ((n * √n) * (1 / (n * √n))) := by ring
      _ = _ := by rw [mul_one_div_cancel (by positivity), mul_one]
  have od : ∀ i i', i ≠ i' → ∫⁻ ω, f i ω * f i' ω ∂P ≤
      ENNReal.ofReal (K2 * Real.exp (-(2 * n - J i i')) * (hh (n - J i i') + hh (J i i'))) := by
    intro i i' hne
    obtain ⟨e, c, d, p1, p2, p3, p4, p5, p6, p7, p8⟩ := D.pair i i' hne
    have hJ := D.Jle i i'
    refine (lintegral_mono fun ω => mul_le_mul' (hfG i ω) (hfG i' ω)).trans ?_
    refine (E3 (D.meas i) (D.meas i') (D.ind2 i i') σ e c d _ n hJ D.pos D.le1 p1 p2 p3 p4 p5 p6
      (lam n) a1 a2).trans (ENNReal.ofReal_le_ofReal ?_)
    set V1 := ∑ k ∈ Finset.Ico 0 (J i i'), (σ k : ℝ) with hV1
    set S1 := ∑ k ∈ Finset.Ico (J i i') n, (σ k : ℝ) with hS1
    have hVS : V1 + S1 = V := Finset.sum_Ico_consecutive _ (Nat.zero_le _) hJ
    have s1 : ∑ k ∈ Finset.Ico (J i i') n, (18 * e k - lam n ^ 2 * σ k : ℝ) =
        18 * ∑ k ∈ Finset.Ico (J i i') n, (e k : ℝ) - lam n ^ 2 * S1 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    have s2 : ∑ k ∈ Finset.Ico 0 (J i i'), (d k - lam n ^ 2 * σ k / 2 : ℝ) =
        ∑ k ∈ Finset.Ico 0 (J i i'), d k - lam n ^ 2 * V1 / 2 := by
      rw [Finset.sum_sub_distrib, hV1, Finset.mul_sum, Finset.sum_div]
    rw [s1, s2]
    have h := num2 hC0.le hn hJ (V := V1) (S := S1) (Finset.sum_nonneg fun i _ => (σ i).2)
      (Finset.sum_nonneg fun i _ => (σ i).2) (D.var _ hJ) (by rw [hVS]; exact hVb) p7 p8
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * Real.exp 158 * (∑' m, cm m))
    refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq ?_))
    · rw [mul_div_assoc]
    · rw [hK2, hW]; ring
  have m2 : ∫⁻ ω, F ω * F ω ∂P ≤ ENNReal.ofReal M := by
    have e1 : ∀ ω, F ω * F ω = ∑ i, ∑ i', f i ω * f i' ω := fun ω => Finset.sum_mul_sum _ _ _ _
    simp_rw [e1]
    have hff : ∀ i i', Measurable (fun ω => f i ω * f i' ω) := fun i i' => (hfm i).mul (hfm i')
    have e2 : ∫⁻ ω, ∑ i, ∑ i', f i ω * f i' ω ∂P = ∑ i, ∑ i', ∫⁻ ω, f i ω * f i' ω ∂P := by
      rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun i' _ => hff i i']
      exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun i' _ => hff i i'
    rw [e2]
    set q := 3 * Real.exp 79 * Real.exp (2 * C) * W ^ 2 * Real.exp (-n) with hq
    have row : ∀ i, ∑ i', ∫⁻ ω, f i ω * f i' ω ∂P ≤
        ENNReal.ofReal (q + C * K2 * Real.exp (-n) * (2 * S0)) := by
      intro i
      let w : Fin N → ℝ := fun i' => if i = i' then q else
        K2 * Real.exp (-(2 * n - J i i')) * (hh (n - J i i') + hh (J i i'))
      have hw0 : ∀ i', 0 ≤ w i' := by
        intro i'; simp only [w]; split_ifs
        · positivity
        · have := hh_pos (n - J i i'); have := hh_pos (J i i'); positivity
      have hw : ∀ i', ∫⁻ ω, f i ω * f i' ω ∂P ≤ ENNReal.ofReal (w i') := by
        intro i'
        by_cases h : i = i'
        · subst h; simp only [w, if_true]; exact dg i
        · simp only [w, if_neg h]; exact od i i' h
      refine (Finset.sum_le_sum fun i' _ => hw i').trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i' _ => hw0 i']
      apply ENNReal.ofReal_le_ofReal
      have t1 : ∑ i', w i' = q + ∑ i' ∈ Finset.univ.filter (fun i' => i ≠ i'), w i' := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i' => i = i')]
        congr 1
        rw [Finset.filter_eq]; simp [w]
      have t2 : ∑ i' ∈ Finset.univ.filter (fun i' => i ≠ i'), w i' =
          ∑ j ∈ Finset.range (n+1), ∑ i' ∈ (Finset.univ.filter (fun i' => i ≠ i')).filter (fun i' => J i i' = j), w i' :=
        (Finset.sum_fiberwise_of_maps_to (fun i' _ => Finset.mem_range.mpr (by have := D.Jle i i'; omega)) _).symm
      have t3 : ∀ j ∈ Finset.range (n+1),
          ∑ i' ∈ (Finset.univ.filter (fun i' => i ≠ i')).filter (fun i' => J i i' = j), w i' ≤
          C * K2 * Real.exp (-n) * (hh (n - j) + hh j) := by
        intro j hj
        have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
        have hh0 : 0 ≤ hh (n - j) + hh j := (add_pos (hh_pos _) (hh_pos _)).le
        rw [Finset.filter_filter]
        rw [Finset.sum_congr rfl (g := fun _ => K2 * Real.exp (-(2 * n - j)) * (hh (n - j) + hh j))
          (fun i' hi' => by
            have := (Finset.mem_filter.mp hi').2
            simp only [w, if_neg this.1, this.2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (D.count i j hj') (by positivity)).trans (le_of_eq ?_)
        have : Real.exp (-(n:ℝ)) = Real.exp (n - j) * Real.exp (-(2 * n - j)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring
      have t4 : ∑ j ∈ Finset.range (n+1), (hh (n - j) + hh j) ≤ 2 * S0 := by
        rw [Finset.sum_add_distrib]
        have r1 : ∑ j ∈ Finset.range (n+1), hh (n - j) = ∑ j ∈ Finset.range (n+1), hh j := by
          have := Finset.sum_range_reflect hh (n+1)
          simpa using this
        have r2 : ∑ j ∈ Finset.range (n+1), hh j ≤ S0 :=
          hh_summable.sum_le_tsum _ fun m _ => (hh_pos m).le
        rw [r1]; linarith
      rw [t1, t2]
      refine add_le_add_right ((Finset.sum_le_sum t3).trans ?_) _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left t4 (by positivity)
    refine (Finset.sum_le_sum fun i _ => row i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right D.Nhi (by positivity)).trans (le_of_eq ?_)
    have h3 : Real.exp n * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
    rw [hq, hM]
    calc _ = (Real.exp n * Real.exp (-n)) * (C * (3 * Real.exp 79 * Real.exp (2 * C) * W ^ 2) +
          C * (C * K2 * (2 * S0))) := by ring
      _ = _ := by rw [h3, one_mul]
  refine (second_moment F hFm hFfin hc1p hMp m1 m2).trans (measure_mono ?_)
  intro ω hω
  have hω : F ω ≠ 0 := hω
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω
  refine ⟨i, left_ne_zero_of_mul hi, ?_, ?_⟩
  · by_contra h; exact left_ne_zero_of_mul (right_ne_zero_of_mul hi) (iL_neg h)
  · exact g1_ne (right_ne_zero_of_mul (right_ne_zero_of_mul hi))

lemma Cur {A B Ω : Type} [Countable A] [Countable B] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : A × B → Ω → ℝ} (hm : ∀ z, Measurable (G z)) (hi : iIndepFun G P)
    (hl : ∀ z, P.map (G z) = gaussianReal 0 1) :
    iIndepFun (fun a ω b => G (a, b) ω) P := by
  have hj : P.map (fun ω z => G z ω) = Measure.infinitePi (fun _ : A × B => gaussianReal 0 1) := by
    rw [hi.map_fun_eq_infinitePi_map hm]; congr 1; funext z; exact hl z
  have hm1 : Measurable (fun ω z => G z ω) := measurable_pi_lambda _ hm
  have e : P.map (fun ω a b => G (a, b) ω) =
      Measure.infinitePi (fun _ : A => Measure.infinitePi (fun _ : B => gaussianReal 0 1)) := by
    rw [← Measure.infinitePi_map_curry (fun (_ : A) (_ : B) => gaussianReal 0 1)]
    have hj' : P.map (fun ω z => G z ω) =
        Measure.infinitePi (fun p : A × B => (fun (_ : A) (_ : B) => gaussianReal 0 1) p.1 p.2) := hj
    rw [← hj', Measure.map_map (MeasurableEquiv.measurable _) hm1]; rfl
  have hm2 : Measurable (fun ω a b => G (a, b) ω) :=
    measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => hm _
  have e2 : ∀ a, P.map (fun ω b => G (a, b) ω) = Measure.infinitePi (fun _ : B => gaussianReal 0 1) := by
    intro a
    rw [← Measure.infinitePi_map_eval (fun _ : A => Measure.infinitePi (fun _ : B => gaussianReal 0 1)) a,
      ← e, Measure.map_map (measurable_pi_apply a) hm2]; rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun a => measurable_pi_lambda _ fun b => hm _), e]
  congr 1; funext a; exact (e2 a).symm

section Lin
variable {I Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

lemma lin (hm : ∀ z, Measurable (Z z)) (hi : iIndepFun Z P)
    (hl : ∀ z, P.map (Z z) = gaussianReal 0 1) (s : Finset I) (c d : I → ℝ) :
    HasGaussianLaw (fun ω => (∑ x ∈ s, c x * Z x ω, ∑ x ∈ s, d x * Z x ω)) P ∧
    P[fun ω => ∑ x ∈ s, c x * Z x ω] = 0 ∧
    cov[fun ω => ∑ x ∈ s, c x * Z x ω, fun ω => ∑ x ∈ s, d x * Z x ω; P] = ∑ x ∈ s, c x * d x := by
  classical
  have hL : ∀ z, HasLaw (Z z) (gaussianReal 0 1) P := fun z => ⟨(hm z).aemeasurable, hl z⟩
  have hG : ∀ z, HasGaussianLaw (Z z) P := fun z => (hL z).hasGaussianLaw
  have h2 : ∀ z, MemLp (Z z) 2 P := fun z => (hG z).memLp_two
  have hE : ∀ z, P[Z z] = 0 := fun z => by rw [(hL z).integral_eq]; simp
  have hV : ∀ z, Var[Z z; P] = 1 := fun z => by rw [(hL z).variance_eq]; simp
  refine ⟨?_, ?_, ?_⟩
  · have hi' : iIndepFun (fun (x : s) ω => (c x * Z x ω, d x * Z x ω)) P :=
      (hi.precomp (g := fun x : s => (x : I)) Subtype.val_injective).comp
        (fun x y => (c x * y, d x * y)) (fun x => by fun_prop)
    have hG' : ∀ x : s, HasGaussianLaw (fun ω => (c x * Z x ω, d x * Z x ω)) P := by
      intro x
      have := (hG x).map_fun (((c x) • ContinuousLinearMap.id ℝ ℝ).prod ((d x) • ContinuousLinearMap.id ℝ ℝ))
      simpa using this
    have h := iIndepFun.hasGaussianLaw_fun_sum hG' hi'
    have e : (fun ω => (∑ x ∈ s, c x * Z x ω, ∑ x ∈ s, d x * Z x ω)) =
        fun ω => ∑ x : s, (c x * Z x ω, d x * Z x ω) := by
      funext ω
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; exact (Finset.sum_coe_sort s fun x => c x * Z x ω).symm
      · rw [Prod.snd_sum]; exact (Finset.sum_coe_sort s fun x => d x * Z x ω).symm
    rw [e]
    exact h
  · rw [integral_finsetSum _ fun x _ => ((h2 x).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [integral_const_mul, hE, mul_zero]
  · rw [covariance_fun_sum_fun_sum' (fun x _ => (h2 x).const_mul _) (fun x _ => (h2 x).const_mul _)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_eq_single x]
    · rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self (hm x).aemeasurable, hV]
      ring
    · intro y _ hy
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (hi.indepFun hy.symm).covariance_eq_zero (h2 x) (h2 y)]; ring
    · intro h; exact absurd hx h

lemma lin_law (hm : ∀ z, Measurable (Z z)) (hi : iIndepFun Z P)
    (hl : ∀ z, P.map (Z z) = gaussianReal 0 1) (s : Finset I) (c : I → ℝ) :
    P.map (fun ω => ∑ x ∈ s, c x * Z x ω) = gaussianReal 0 (Real.toNNReal (∑ x ∈ s, c x * c x)) := by
  obtain ⟨h1, h2, h3⟩ := lin hm hi hl s c c
  have h := h1.fst.map_eq_gaussianReal
  have hmm : Measurable (fun ω => ∑ x ∈ s, c x * Z x ω) :=
    Finset.measurable_sum _ fun x _ => (hm x).const_mul _
  rw [covariance_self hmm.aemeasurable] at h3
  rw [h2, h3] at h
  exact h

lemma lin_BG (hm : ∀ z, Measurable (Z z)) (hi : iIndepFun Z P)
    (hl : ∀ z, P.map (Z z) = gaussianReal 0 1) (s : Finset I) (c d : I → ℝ)
    (hcd : ∑ x ∈ s, c x * c x = ∑ x ∈ s, d x * d x) :
    BG (Real.toNNReal (∑ x ∈ s, c x * c x)) (∑ x ∈ s, c x * d x)
      (P.map (fun ω => (∑ x ∈ s, c x * Z x ω, ∑ x ∈ s, d x * Z x ω))) := by
  obtain ⟨h1, h2, h3⟩ := lin hm hi hl s c d
  obtain ⟨-, h2', h3'⟩ := lin hm hi hl s d d
  obtain ⟨-, -, h3''⟩ := lin hm hi hl s c c
  have hmm : ∀ c : I → ℝ, Measurable (fun ω => ∑ x ∈ s, c x * Z x ω) := fun c =>
    Finset.measurable_sum _ fun x _ => (hm x).const_mul _
  have hpos : 0 ≤ ∑ x ∈ s, c x * c x := Finset.sum_nonneg fun x _ => mul_self_nonneg _
  rw [covariance_self (hmm _).aemeasurable] at h3' h3''
  exact BG_of_cov (hmm c) (hmm d) h1 _ _ h2 h2' (by rw [h3'', Real.coe_toNNReal _ hpos])
    (by rw [h3', Real.coe_toNNReal _ hpos, hcd]) h3
end Lin

lemma half_mass (v : ℝ≥0) : ENNReal.ofReal (1/2) ≤ ∫⁻ y, g1 y ∂gaussianReal 0 v := by
  have e : ∫⁻ y, g1 y ∂gaussianReal 0 v = gaussianReal 0 v (Set.Ici 0) := lintegral_indicator_one measurableSet_Ici
  rw [e]
  have h1 : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have h2 : 1 ≤ gaussianReal 0 v (Set.Ici 0) + gaussianReal 0 v (Set.Ici 0) := by
    have h3 : (1:ℝ≥0∞) = gaussianReal 0 v (Set.Iic 0 ∪ Set.Ici 0) := by rw [Set.Iic_union_Ici]; simp
    rw [h3]
    refine (measure_union_le _ _).trans ?_
    rw [h1]
  have hp : gaussianReal 0 v (Set.Ici 0) = ENNReal.ofReal ((gaussianReal 0 v).real (Set.Ici 0)) := by simp
  rw [hp, ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [hp]
  exact ENNReal.ofReal_le_ofReal (by linarith)

noncomputable def sc (K : ℕ) (k : ℕ) : ℝ := Real.exp (-((K:ℝ) + k))

lemma sc_pos (K k : ℕ) : 0 < sc K k := Real.exp_pos _
lemma sc_le_one (K k : ℕ) : sc K k ≤ 1 := Real.exp_le_one_iff.mpr (by
  have : (0:ℝ) ≤ (K:ℝ) + k := by positivity
  linarith)
lemma sc_anti (K : ℕ) {k j : ℕ} (h : k ≤ j) : sc K j ≤ sc K k := by
  apply Real.exp_le_exp.mpr
  have : (k:ℝ) ≤ j := by exact_mod_cast h
  linarith

noncomputable def aw (K n k p : ℕ) : ℝ :=
  if k < n then (p:ℝ) ^ (-sc K (k+1)) - (p:ℝ) ^ (-sc K k)
  else 1 - ((p:ℝ) ^ (-sc K n) - (p:ℝ) ^ (-sc K 0))

lemma rp_mono (K p : ℕ) {k j : ℕ} (h : k ≤ j) : (p:ℝ) ^ (-sc K k) ≤ (p:ℝ) ^ (-sc K j) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Real.zero_rpow (by have := sc_pos K k; linarith : -sc K k ≠ 0),
      Real.zero_rpow (by have := sc_pos K j; linarith : -sc K j ≠ 0)]
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith [sc_anti K h])

lemma aw_nonneg (K n k p : ℕ) : 0 ≤ aw K n k p := by
  unfold aw; split_ifs
  · linarith [rp_mono K p (Nat.le_succ k)]
  · have h1 : (p:ℝ) ^ (-sc K n) ≤ 1 := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [Real.zero_rpow (by have := sc_pos K n; linarith : -sc K n ≠ 0)]
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith [sc_pos K n])
    have h2 : 0 ≤ (p:ℝ) ^ (-sc K 0) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    linarith

lemma aw_sum (K n p : ℕ) : ∑ k ∈ Finset.range (n+1), aw K n k p = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun k => (p:ℝ) ^ (-sc K (k+1)) - (p:ℝ) ^ (-sc K k))
    (fun k hk => by rw [aw, if_pos (Finset.mem_range.mp hk)]),
    Finset.sum_range_sub (fun k => (p:ℝ) ^ (-sc K k)), aw, if_neg (lt_irrefl n)]
  ring

noncomputable def co (K n : ℕ) (h : ℝ) (k : ℕ) (x : Bool × ℕ) : ℝ :=
  √(aw K n k x.2 / (2 * x.2)) * (if x.1 then Real.sin (h * Real.log x.2) else Real.cos (h * Real.log x.2))

noncomputable def cv (Q : Finset ℕ) (K n k : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ Q, aw K n k p / (2 * p) * Real.cos (δ * Real.log p)

lemma co_sum (Q : Finset ℕ) (K n k : ℕ) (h h' : ℝ) :
    ∑ x ∈ Finset.univ ×ˢ Q, co K n h k x * co K n h' k x = cv Q K n k (h - h') := by
  rw [Finset.sum_product, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h0 : 0 ≤ aw K n k p / (2 * p) := div_nonneg (aw_nonneg _ _ _ _) (by positivity)
  simp only [co, if_true, Bool.false_eq_true, if_false]
  rw [sub_mul, Real.cos_sub]
  calc _ = (√(aw K n k p / (2 * p)) * √(aw K n k p / (2 * p))) * (Real.cos (h * Real.log p) *
      Real.cos (h' * Real.log p) + Real.sin (h * Real.log p) * Real.sin (h' * Real.log p)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt h0]

abbrev OO := ℕ × (Bool × ℕ) → ℝ
noncomputable abbrev PP : Measure OO := Measure.infinitePi (fun _ => gaussianReal 0 1)

lemma coord_ind : iIndepFun (fun (z : ℕ × (Bool × ℕ)) (ω : OO) => ω z) PP :=
  iIndepFun_infinitePi (X := fun _ => id) fun _ => measurable_id

lemma coord_law (z : ℕ × (Bool × ℕ)) : PP.map (fun ω : OO => ω z) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ => gaussianReal 0 1) z

noncomputable def XX (Q : Finset ℕ) (K n : ℕ) (h : ℝ) (k : ℕ) (ω : OO) : ℝ :=
  ∑ x ∈ Finset.univ ×ˢ Q, co K n h k x * ω (k, x)

noncomputable def GG (K n : ℕ) (x : Bool × ℕ) (ω : OO) : ℝ :=
  ∑ k ∈ Finset.range (n+1), √(aw K n k x.2) * ω (k, x)

lemma XX_meas (Q : Finset ℕ) (K n : ℕ) (h : ℝ) (k : ℕ) : Measurable (XX Q K n h k) := by
  unfold XX; fun_prop

lemma blocks : iIndepFun (fun k (ω : OO) (x : Bool × ℕ) => ω (k, x)) PP :=
  Cur (fun z => measurable_pi_apply z) coord_ind coord_law

lemma XX_ind2 (Q : Finset ℕ) (K n : ℕ) (h h' : ℝ) :
    iIndepFun (fun k ω => (XX Q K n h k ω, XX Q K n h' k ω)) PP :=
  blocks.comp (fun k (y : Bool × ℕ → ℝ) => (∑ x ∈ Finset.univ ×ˢ Q, co K n h k x * y x,
    ∑ x ∈ Finset.univ ×ˢ Q, co K n h' k x * y x)) (fun k => by fun_prop)

lemma XX_ind (Q : Finset ℕ) (K n : ℕ) (h : ℝ) : iIndepFun (XX Q K n h) PP :=
  blocks.comp (fun k (y : Bool × ℕ → ℝ) => ∑ x ∈ Finset.univ ×ˢ Q, co K n h k x * y x)
    (fun k => by fun_prop)

lemma row_ind (k : ℕ) : iIndepFun (fun (x : Bool × ℕ) (ω : OO) => ω (k, x)) PP :=
  coord_ind.precomp (g := fun x => (k, x)) fun x y h => (Prod.mk.inj h).2

lemma XX_law (Q : Finset ℕ) (K n : ℕ) (h : ℝ) (k : ℕ) :
    PP.map (XX Q K n h k) = gaussianReal 0 (Real.toNNReal (cv Q K n k 0)) := by
  have := lin_law (P := PP) (fun x => measurable_pi_apply (k, x)) (row_ind k) (fun x => coord_law (k, x))
    (Finset.univ ×ˢ Q) (co K n h k)
  rw [co_sum, sub_self] at this
  exact this

lemma XX_BG (Q : Finset ℕ) (K n : ℕ) (h h' : ℝ) (k : ℕ) :
    BG (Real.toNNReal (cv Q K n k 0)) (cv Q K n k (h - h'))
      (PP.map (fun ω => (XX Q K n h k ω, XX Q K n h' k ω))) := by
  have := lin_BG (P := PP) (fun x => measurable_pi_apply (k, x)) (row_ind k) (fun x => coord_law (k, x))
    (Finset.univ ×ˢ Q) (co K n h k) (co K n h' k) (by rw [co_sum, co_sum, sub_self, sub_self])
  rw [co_sum, co_sum, sub_self] at this
  exact this

lemma GG_ind (K n : ℕ) : iIndepFun (GG K n) PP := by
  have h1 : iIndepFun (fun (z : (Bool × ℕ) × ℕ) (ω : OO) => ω (z.2, z.1)) PP :=
    coord_ind.precomp (g := fun z : (Bool × ℕ) × ℕ => (z.2, z.1)) fun x y h => by
      have := Prod.mk.inj h; exact Prod.ext this.2 this.1
  have h2 := Cur (G := fun (z : (Bool × ℕ) × ℕ) (ω : OO) => ω (z.2, z.1))
    (fun z => measurable_pi_apply _) h1 (fun z => coord_law _)
  exact h2.comp (fun x (y : ℕ → ℝ) => ∑ k ∈ Finset.range (n+1), √(aw K n k x.2) * y k)
    (fun k => by fun_prop)

lemma GG_law (K n : ℕ) (x : Bool × ℕ) : PP.map (GG K n x) = gaussianReal 0 1 := by
  have h1 : iIndepFun (fun (k : ℕ) (ω : OO) => ω (k, x)) PP :=
    coord_ind.precomp (g := fun k => (k, x)) fun a b h => (Prod.mk.inj h).1
  have := lin_law (P := PP) (fun k => measurable_pi_apply (k, x)) h1 (fun k => coord_law (k, x))
    (Finset.range (n+1)) (fun k => √(aw K n k x.2))
  rw [Finset.sum_congr rfl (fun k _ => Real.mul_self_sqrt (aw_nonneg K n k x.2)), aw_sum,
    Real.toNNReal_one] at this
  exact this

lemma GG_meas (K n : ℕ) (x : Bool × ℕ) : Measurable (GG K n x) := by
  unfold GG; fun_prop

lemma XX_sum (Q : Finset ℕ) (K n : ℕ) (h : ℝ) (ω : OO) :
    ∑ k ∈ Finset.range (n+1), XX Q K n h k ω =
    ∑ p ∈ Q, (GG K n (false, p) ω * Real.cos (h * Real.log p) +
      GG K n (true, p) ω * Real.sin (h * Real.log p)) / √(2 * (p:ℝ)) := by
  unfold XX
  rw [Finset.sum_comm, Finset.sum_product, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold GG co
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.sqrt_div (aw_nonneg _ _ _ _)]; ring

lemma exp_half (m : ℕ) : Real.exp (-(m:ℝ)) ≤ (1/2:ℝ) ^ m := by
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by have := Real.add_one_le_exp (1:ℝ); linarith)
  calc Real.exp (-(m:ℝ)) = Real.exp (-1) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h m

lemma exp1_le : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith

noncomputable def er (η : ℝ) (n k : ℕ) : ℝ := η * ((1/2:ℝ) ^ k + (1/2:ℝ) ^ (n - 1 - k))

lemma er_nonneg {η : ℝ} (h : 0 ≤ η) (n k : ℕ) : 0 ≤ er η n k := by unfold er; positivity

lemma er_le {η : ℝ} (h : 0 ≤ η) (n k : ℕ) : er η n k ≤ 2 * η := by
  unfold er
  have h1 : (1/2:ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1/2:ℝ) ^ (n-1-k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

lemma er_sum {η : ℝ} (h : 0 ≤ η) (n : ℕ) : ∑ k ∈ Finset.range n, er η n k ≤ 4 * η := by
  unfold er
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_reflect (fun k => (1/2:ℝ) ^ k) n]
  have := sum_geometric_two_le n
  nlinarith

lemma er_sub {η : ℝ} (h : 0 ≤ η) (n : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range n) :
    ∑ k ∈ s, er η n k ≤ 4 * η :=
  (Finset.sum_le_sum_of_subset_of_nonneg hs fun k _ _ => er_nonneg h n k).trans (er_sum h n)

noncomputable def lr (K k : ℕ) (δ : ℝ) : ℝ :=
  Real.log ((sc K k ^ 2 + δ ^ 2) / (sc K (k+1) ^ 2 + δ ^ 2))

lemma sc_succ (K k : ℕ) : sc K k = Real.exp 1 * sc K (k+1) := by
  unfold sc; rw [← Real.exp_add]; congr 1; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma cvest : ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ (K n : ℕ) (T : ℝ), 1 ≤ T → Real.exp K ≤ sc K n * Real.log T →
    ∀ k < n, ∀ δ : ℝ, |δ| ≤ 1 →
    |cv ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) K n k δ - 1/4 * lr K k δ| ≤
      er (3 * C1 * Real.exp (-K)) n k := by
  obtain ⟨C1, hC1, H⟩ := incr
  refine ⟨C1, hC1, ?_⟩
  intro K n T hT hL k hk δ hδ
  have h := H T (sc K (k+1)) (sc K k) δ hT (sc_pos _ _) (sc_anti K (Nat.le_succ k)) (sc_le_one _ _) hδ
  have e1 : cv ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) K n k δ - 1/4 * lr K k δ =
      1/2 * (∑ p ∈ (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime,
      ((p:ℝ) ^ (-sc K (k+1)) - (p:ℝ) ^ (-sc K k)) / p * Real.cos (δ * Real.log p) -
      1 / 2 * Real.log ((sc K k ^ 2 + δ ^ 2) / (sc K (k+1) ^ 2 + δ ^ 2))) := by
    unfold cv lr aw
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [if_pos hk]; ring
    · ring
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hs := sc_pos K k
  have hs1 := sc_pos K (k+1)
  set x := sc K (k+1) * Real.log T with hx
  have hxl : Real.exp K * Real.exp ((n - 1 - k : ℕ) : ℝ) ≤ x := by
    have : sc K (k+1) = sc K n * Real.exp ((n - 1 - k : ℕ) : ℝ) := by
      unfold sc; rw [← Real.exp_add]; congr 1
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hx, this, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hL (Real.exp_pos _).le
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hxl
  have h1 : Real.exp (-(x / 2)) ≤ 2 / x := by
    rw [Real.exp_neg, show 2 / x = (x / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) (by have := Real.add_one_le_exp (x/2); linarith)
  have h2 : 2 / x ≤ 2 * (Real.exp (-K) * (1/2:ℝ) ^ (n-1-k)) := by
    have h3 : 1 / x ≤ Real.exp (-K) * Real.exp (-((n - 1 - k : ℕ) : ℝ)) := by
      rw [← Real.exp_add, ← neg_add, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by rw [Real.exp_add]; exact hxl)
    have h4 := mul_le_mul_of_nonneg_left (exp_half (n-1-k)) (Real.exp_pos (-(K:ℝ))).le
    have h5 : 2 / x = 2 * (1 / x) := by ring
    rw [h5]; linarith
  have h6 : sc K k ≤ Real.exp (-K) * (1/2:ℝ) ^ k := by
    unfold sc; rw [neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_half k) (Real.exp_pos _).le
  have h7 : (sc K k - sc K (k+1)) * (1 + Real.exp (-(x / 2)) / sc K (k+1)) ≤
      sc K k + 3 * Real.exp (-(x/2)) := by
    have hq : 0 ≤ Real.exp (-(x/2)) / sc K (k+1) := by positivity
    calc _ ≤ sc K k * (1 + Real.exp (-(x / 2)) / sc K (k+1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc K k + Real.exp 1 * Real.exp (-(x/2)) := by
          rw [mul_add, mul_one, sc_succ K k]; field_simp
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right exp1_le (Real.exp_pos (-(x/2))).le
          linarith
  have hee := Real.exp_pos (-(K:ℝ))
  have hp1 : 0 ≤ (1/2:ℝ) ^ k := by positivity
  have hp2 : 0 ≤ (1/2:ℝ) ^ (n-1-k) := by positivity
  calc _ ≤ 1/2 * (C1 * ((sc K k - sc K (k+1)) * (1 + Real.exp (-(x / 2)) / sc K (k+1)))) := by
        rw [← mul_assoc C1]; exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 1/2 * (C1 * (Real.exp (-K) * (1/2:ℝ) ^ k + 3 * (2 * (Real.exp (-K) * (1/2:ℝ) ^ (n-1-k))))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ ≤ _ := by
        unfold er
        have : 0 ≤ C1 * Real.exp (-K) * (1/2:ℝ) ^ k := by positivity
        nlinarith

lemma lr_zero (K k : ℕ) : lr K k 0 = 2 := by
  unfold lr
  rw [sc_succ K k]
  have := sc_pos K (k+1)
  rw [show ((Real.exp 1 * sc K (k+1)) ^ 2 + (0:ℝ) ^ 2) / (sc K (k+1) ^ 2 + 0 ^ 2) = Real.exp 1 ^ 2 by
    field_simp; ring, Real.log_pow, Real.log_exp]
  norm_num

lemma lr_nonneg (K k : ℕ) (δ : ℝ) : 0 ≤ lr K k δ := by
  unfold lr
  have h1 := sc_pos K (k+1)
  have h2 := sc_anti K (Nat.le_succ k)
  apply Real.log_nonneg
  rw [one_le_div (by positivity)]
  have := pow_le_pow_left₀ h1.le h2 2
  linarith

lemma lr_up (K k : ℕ) {δ : ℝ} (hδ : δ ≠ 0) : lr K k δ ≤ sc K k ^ 2 / δ ^ 2 := by
  unfold lr
  have h1 := sc_pos K (k+1)
  have h2 := sc_pos K k
  have h0 : 0 < δ ^ 2 := by positivity
  have h3 := Real.log_le_sub_one_of_pos (show 0 < (sc K k ^ 2 + δ ^ 2) / (sc K (k+1) ^ 2 + δ ^ 2) by positivity)
  refine h3.trans ?_
  have h4 : (sc K k ^ 2 + δ ^ 2) / (sc K (k+1) ^ 2 + δ ^ 2) ≤ (sc K k ^ 2 + δ ^ 2) / δ ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) h0 (by nlinarith [sq_nonneg (sc K (k+1))])
  have h5 : (sc K k ^ 2 + δ ^ 2) / δ ^ 2 = sc K k ^ 2 / δ ^ 2 + 1 := by rw [add_div, div_self h0.ne']
  rw [h5] at h4
  linarith

lemma lr_lo (K k : ℕ) (δ : ℝ) : 2 - δ ^ 2 / sc K (k+1) ^ 2 ≤ lr K k δ := by
  have h1 := sc_pos K (k+1)
  have h2 := sc_pos K k
  have h3 : lr K k δ = 2 - Real.log ((sc K k ^ 2 * (sc K (k+1) ^ 2 + δ ^ 2)) /
      (sc K (k+1) ^ 2 * (sc K k ^ 2 + δ ^ 2))) := by
    have h4 : (2:ℝ) = Real.log (sc K k ^ 2 / sc K (k+1) ^ 2) := by
      have := lr_zero K k; unfold lr at this; simpa using this.symm
    rw [h4, ← Real.log_div (by positivity) (by positivity)]
    unfold lr; congr 1; field_simp
  rw [h3]
  have h5 := Real.log_le_sub_one_of_pos (show 0 < (sc K k ^ 2 * (sc K (k+1) ^ 2 + δ ^ 2)) /
      (sc K (k+1) ^ 2 * (sc K k ^ 2 + δ ^ 2)) by positivity)
  have h6 : (sc K k ^ 2 * (sc K (k+1) ^ 2 + δ ^ 2)) / (sc K (k+1) ^ 2 * (sc K k ^ 2 + δ ^ 2)) ≤
      1 + δ ^ 2 / sc K (k+1) ^ 2 := by
    rw [show 1 + δ ^ 2 / sc K (k+1) ^ 2 = (sc K (k+1) ^ 2 + δ ^ 2) / sc K (k+1) ^ 2 by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (sc K (k+1) ^ 2 + δ ^ 2) * sc K (k+1) ^ 2 * δ ^ 2 := by positivity
    nlinarith
  linarith

noncomputable def JJ (K n : ℕ) (δ : ℝ) : ℕ := min n ⌈Real.log (4 / |δ|) - K⌉₊

lemma JJ_hi {K n k : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (h1 : JJ K n δ ≤ k) (h2 : k < n) :
    sc K k ≤ |δ| / 4 * Real.exp (-((k - JJ K n δ : ℕ) : ℝ)) := by
  have hδ' : 0 < |δ| := abs_pos.mpr hδ
  have h3 : JJ K n δ = ⌈Real.log (4 / |δ|) - K⌉₊ := by
    unfold JJ at h1 ⊢; omega
  have h4 : Real.log (4 / |δ|) - K ≤ JJ K n δ := by rw [h3]; exact Nat.le_ceil _
  have h5 : |δ| / 4 = Real.exp (-Real.log (4 / |δ|)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [h5, ← Real.exp_add, Nat.cast_sub h1]
  apply Real.exp_le_exp.mpr; linarith

lemma JJ_lo {K n k : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (h1 : k < JJ K n δ) : |δ| < 4 * sc K k := by
  have hδ' : 0 < |δ| := abs_pos.mpr hδ
  have h3 : k < ⌈Real.log (4 / |δ|) - K⌉₊ := lt_of_lt_of_le h1 (min_le_right _ _)
  have h4 := Nat.lt_ceil.mp h3
  have h5 : |δ| / 4 = Real.exp (-Real.log (4 / |δ|)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h6 : |δ| / 4 < sc K k := by
    rw [h5]; apply Real.exp_lt_exp.mpr; linarith
  linarith

lemma cv_le (Q : Finset ℕ) (K n k : ℕ) (δ : ℝ) : cv Q K n k δ ≤ cv Q K n k 0 := by
  unfold cv
  refine Finset.sum_le_sum fun p _ => ?_
  rw [zero_mul, Real.cos_zero]
  exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (div_nonneg (aw_nonneg _ _ _ _) (by positivity))

lemma count_lem {N : ℕ} (i : Fin N) (S : Finset (Fin N)) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i' ∈ S, |(i:ℝ) - (i':ℝ)| < R) : (S.card : ℝ) ≤ 2 * R + 2 := by
  have h1 : S.card ≤ (Finset.Ioo ((i:ℤ) - ⌈R⌉₊) ((i:ℤ) + ⌈R⌉₊)).card := by
    apply Finset.card_le_card_of_injOn (fun i' : Fin N => ((i':ℕ):ℤ))
    · intro i' hi'
      have h2 := (h i' hi').trans_le (Nat.le_ceil R)
      have h3 : |((i:ℕ):ℤ) - ((i':ℕ):ℤ)| < (⌈R⌉₊:ℤ) := by exact_mod_cast h2
      have h4 := abs_lt.mp h3
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      constructor <;> linarith [h4.1, h4.2]
    · intro a _ b _ hab
      have : ((a:ℕ):ℤ) = ((b:ℕ):ℤ) := hab
      exact Fin.ext (by exact_mod_cast this)
  rw [Int.card_Ioo] at h1
  have h2 : S.card ≤ 2 * ⌈R⌉₊ := by omega
  have h3 : (S.card:ℝ) ≤ 2 * (⌈R⌉₊:ℝ) := by exact_mod_cast h2
  have h4 := Nat.ceil_lt_add_one hR
  linarith

set_option maxHeartbeats 1000000 in
lemma mkDat {C1 : ℝ} (hC1 : 1 ≤ C1) {K n : ℕ} {T : ℝ} (hn : 1 ≤ n)
    (hη : 3 * C1 * Real.exp (-K) ≤ 1/200)
    (H : ∀ k < n, ∀ δ : ℝ, |δ| ≤ 1 →
    |cv ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) K n k δ - 1/4 * lr K k δ| ≤
      er (3 * C1 * Real.exp (-K)) n k) :
    Dat 1000 n ⌊Real.exp n⌋₊ OO PP
      (fun k => Real.toNNReal (cv ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) K n k 0))
      (fun i => XX ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) K n ((i:ℝ) / (⌊Real.exp n⌋₊ : ℝ)))
      (fun i i' => JJ K n ((i:ℝ) / (⌊Real.exp n⌋₊ : ℝ) - (i':ℝ) / (⌊Real.exp n⌋₊ : ℝ))) := by
  set Q := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime with hQ
  set η := 3 * C1 * Real.exp (-K) with hηd
  have hη0 : 0 ≤ η := by positivity
  set N := ⌊Real.exp n⌋₊ with hN
  have hexp : 2 ≤ Real.exp n := by
    have := Real.add_one_le_exp (n:ℝ)
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hN1 : (N:ℝ) ≤ Real.exp n := Nat.floor_le (Real.exp_pos _).le
  have hN2 : Real.exp n - 1 < N := by have := Nat.lt_floor_add_one (Real.exp n); linarith
  have hN0 : (0:ℝ) < N := by linarith
  have hs : ∀ k < n, |cv Q K n k 0 - 1/2| ≤ er η n k := by
    intro k hk
    have := H k hk 0 (by simp)
    rw [lr_zero] at this
    convert this using 3; norm_num
  have her : ∀ k, er η n k ≤ 1/100 := fun k => (er_le hη0 n k).trans (by linarith)
  have hs1 : ∀ k < n, 49/100 ≤ cv Q K n k 0 := fun k hk => by
    have := (abs_le.mp (hs k hk)).1; linarith [her k]
  have hs2 : ∀ k < n, cv Q K n k 0 ≤ 51/100 := fun k hk => by
    have := (abs_le.mp (hs k hk)).2; linarith [her k]
  have hcoe : ∀ k < n, ((Real.toNNReal (cv Q K n k 0) : ℝ≥0) : ℝ) = cv Q K n k 0 := fun k hk =>
    Real.coe_toNNReal _ (by linarith [hs1 k hk])
  have hdle : ∀ i i' : Fin N, |(i:ℝ) / N - (i':ℝ) / N| ≤ 1 := by
    intro i i'
    have h1 : (i:ℝ) ≤ N := by exact_mod_cast i.2.le
    have h2 : (i':ℝ) ≤ N := by exact_mod_cast i'.2.le
    have h3 : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg _
    have h4 : (0:ℝ) ≤ (i':ℝ) := Nat.cast_nonneg _
    rw [← sub_div, abs_div, abs_of_pos hN0, div_le_one hN0, abs_le]
    constructor <;> linarith
  have hdne : ∀ i i' : Fin N, i ≠ i' → (i:ℝ) / N - (i':ℝ) / N ≠ 0 := by
    intro i i' h h0
    apply h
    rw [← sub_div, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have : (i:ℝ) = (i':ℝ) := by linarith
      exact Fin.ext (by exact_mod_cast this)
    · exact absurd h0 hN0.ne'
  refine ⟨fun i k => XX_meas _ _ _ _ _, fun i => XX_ind _ _ _ _, fun i i' => XX_ind2 _ _ _ _ _,
    ?_, ?_, fun i k _ => XX_law _ _ _ _ _, ?_, ?_, fun i i' => min_le_left _ _, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact Real.toNNReal_pos.mpr (by linarith [hs1 k hk])
  · intro k hk
    rw [Real.toNNReal_le_one]; linarith [hs2 k hk]
  · intro i
    rw [XX_law]; exact half_mass _
  · intro j hj
    rw [← Finset.range_eq_Ico]
    have e : ∑ k ∈ Finset.range j, ((Real.toNNReal (cv Q K n k 0) : ℝ≥0) : ℝ) - j / 2 =
        ∑ k ∈ Finset.range j, (cv Q K n k 0 - 1/2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun k hk => hcoe k (by have := Finset.mem_range.mp hk; omega)]
      ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => hs k (by have := Finset.mem_range.mp hk; omega)).trans ?_
    refine (er_sub hη0 n _ (Finset.range_subset_range.mpr hj)).trans (by linarith)
  · intro i i' hne
    set δ := (i:ℝ) / N - (i':ℝ) / N with hδ
    have hδ0 : δ ≠ 0 := hdne i i' hne
    have hδ1 : |δ| ≤ 1 := hdle i i'
    have hδp : 0 < |δ| := abs_pos.mpr hδ0
    set J := JJ K n δ with hJ
    have hJn : J ≤ n := min_le_left _ _
    let eb : ℕ → ℝ := fun k => 5/2 * (1/64 * (1/2:ℝ) ^ (k - J) + er η n k)
    have heb0 : ∀ k, 0 ≤ eb k := fun k => by
      have := er_nonneg hη0 n k; simp only [eb]; positivity
    let db : ℕ → ℝ := fun k => 5/2 * (2 * er η n k + 36 * (1/2:ℝ) ^ (J - 1 - k))
    have hcl : ∀ k < n, -(1/100) ≤ cv Q K n k δ := by
      intro k hk
      have h1 := (abs_le.mp (H k hk δ hδ1)).1
      linarith [lr_nonneg K k δ, her k]
    refine ⟨fun k => Real.toNNReal (eb k), fun k => cv Q K n k δ, db,
      fun k _ => XX_BG _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _ _
      rw [Real.coe_toNNReal _ (heb0 k)]
      have : (1/2:ℝ) ^ (k - J) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [eb]; linarith [her k]
    · intro k hk1 hk2
      rw [Real.coe_toNNReal _ (heb0 k), hcoe k hk2]
      have h1 := JJ_hi hδ0 hk1 hk2
      have h2 : lr K k δ ≤ 1/16 * (1/2:ℝ) ^ (k - J) := by
        refine (lr_up K k hδ0).trans ?_
        rw [div_le_iff₀ (by positivity), ← sq_abs δ]
        have h3 := h1.trans (mul_le_mul_of_nonneg_left (exp_half (k - J)) (by positivity : 0 ≤ |δ|/4))
        have h4 := pow_le_pow_left₀ (sc_pos K k).le h3 2
        have h5 : (1/2:ℝ) ^ (k - J) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h6 : 0 ≤ (1/2:ℝ) ^ (k - J) := by positivity
        have h7 : ((1/2:ℝ) ^ (k - J)) ^ 2 ≤ (1/2:ℝ) ^ (k - J) := by nlinarith
        calc _ ≤ _ := h4
          _ = 1/16 * |δ| ^ 2 * ((1/2:ℝ) ^ (k - J)) ^ 2 := by ring
          _ ≤ 1/16 * |δ| ^ 2 * (1/2:ℝ) ^ (k - J) := mul_le_mul_of_nonneg_left h7 (by positivity)
          _ = _ := by ring
      have h8 := abs_le.mp (H k hk2 δ hδ1)
      have h9 := lr_nonneg K k δ
      have h10 : |cv Q K n k δ| ≤ 1/64 * (1/2:ℝ) ^ (k - J) + er η n k := by
        have h6 : 0 ≤ (1/2:ℝ) ^ (k - J) := by positivity
        rw [abs_le]; constructor <;> linarith [h8.1, h8.2]
      have h11 := hs1 k hk2
      have h12 := (abs_nonneg _).trans h10
      refine h10.trans ?_
      simp only [eb]
      nlinarith
    · intro k hk
      rw [hcoe k (by omega)]; exact cv_le _ _ _ _ _
    · intro k hk
      rw [hcoe k (by omega)]; linarith [hcl k (by omega), hs1 k (by omega)]
    · intro k hk
      have hkn : k < n := by omega
      rw [hcoe k hkn]
      have a1 := hs1 k hkn
      have a2 := hcl k hkn
      have a3 := cv_le Q K n k δ
      have b1 : δ ^ 2 / sc K (k+1) ^ 2 ≤ 144 * (1/2:ℝ) ^ (J - 1 - k) := by
        have c1 := JJ_lo hδ0 (show J - 1 < J by omega)
        have c2 : sc K (J - 1) = Real.exp 1 * (sc K (k+1) * Real.exp (-((J - 1 - k : ℕ) : ℝ))) := by
          have q1 : ((J - 1 : ℕ) : ℝ) = (J:ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have q2 : ((J - 1 - k : ℕ) : ℝ) = (J:ℝ) - 1 - k := by rw [Nat.cast_sub (by omega), q1]
          unfold sc; rw [← Real.exp_add, ← Real.exp_add]; congr 1
          rw [q1, q2]; push_cast; ring
        have c3 := exp_half (J - 1 - k)
        have hsp := sc_pos K (k+1)
        have c4 : |δ| ≤ 12 * sc K (k+1) * (1/2:ℝ) ^ (J - 1 - k) := by
          rw [c2] at c1
          refine c1.le.trans ?_
          have := mul_le_mul exp1_le (mul_le_mul_of_nonneg_left c3 hsp.le) (by positivity) (by norm_num)
          linarith
        have c5 := pow_le_pow_left₀ (abs_nonneg δ) c4 2
        rw [sq_abs] at c5
        rw [div_le_iff₀ (by positivity)]
        have h5 : (1/2:ℝ) ^ (J - 1 - k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h6 : 0 ≤ (1/2:ℝ) ^ (J - 1 - k) := by positivity
        have h7 : ((1/2:ℝ) ^ (J - 1 - k)) ^ 2 ≤ (1/2:ℝ) ^ (J - 1 - k) := by nlinarith
        calc _ ≤ _ := c5
          _ = 144 * sc K (k+1) ^ 2 * ((1/2:ℝ) ^ (J - 1 - k)) ^ 2 := by ring
          _ ≤ 144 * sc K (k+1) ^ 2 * (1/2:ℝ) ^ (J - 1 - k) := mul_le_mul_of_nonneg_left h7 (by positivity)
          _ = _ := by ring
      have b2 := lr_lo K k δ
      have b3 := (abs_le.mp (H k hkn δ hδ1)).1
      have b4 := (abs_le.mp (hs k hkn)).2
      have b5 : cv Q K n k 0 - cv Q K n k δ ≤ 2 * er η n k + 36 * (1/2:ℝ) ^ (J - 1 - k) := by linarith
      set σ := cv Q K n k 0
      set c := cv Q K n k δ
      have hpos : 0 < (σ + c) / 2 := by linarith
      have d1 : 1 ≤ σ / ((σ + c) / 2) := by rw [one_le_div hpos]; linarith
      have d2 : σ / ((σ + c) / 2) ≤ 1 + db k := by
        rw [div_le_iff₀ hpos]
        have hb : 0 ≤ db k := by
          have := er_nonneg hη0 n k; simp only [db]; positivity
        have d3 : σ - c ≤ 2/5 * db k := by simp only [db]; linarith
        nlinarith
      have d4 : √(σ / ((σ + c) / 2)) ≤ σ / ((σ + c) / 2) := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have := Real.add_one_le_exp (db k)
      linarith
    · rw [Finset.sum_congr rfl fun k _ => Real.coe_toNNReal _ (heb0 k)]
      simp only [eb]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      have g1 := sum_geometric_two_le (n - J)
      have g2 := er_sub hη0 n (Finset.Ico J n) (fun k hk => by
        have := Finset.mem_Ico.mp hk; exact Finset.mem_range.mpr this.2)
      simp only [Nat.add_sub_cancel_left]
      linarith
    · simp only [db]
      rw [← Finset.range_eq_Ico, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_range_reflect (fun k => (1/2:ℝ) ^ k) J]
      have g1 := sum_geometric_two_le J
      have g2 := er_sub hη0 n (Finset.range J) (Finset.range_subset_range.mpr hJn)
      linarith
  · intro i j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have h1 : ((Finset.univ.filter fun i' => i ≠ i' ∧
          JJ K n ((i:ℝ) / N - (i':ℝ) / N) = 0).card : ℝ) ≤ N := by
        have := Finset.card_le_univ (Finset.univ.filter fun i' : Fin N => i ≠ i' ∧
          JJ K n ((i:ℝ) / N - (i':ℝ) / N) = 0)
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      refine h1.trans (hN1.trans ?_)
      rw [Nat.cast_zero, sub_zero]; linarith
    · have hE : 1 ≤ Real.exp ((n:ℝ) - j) := by
        apply Real.one_le_exp
        have : (j:ℝ) ≤ n := by exact_mod_cast hj
        linarith
      refine (count_lem i _ (R := 12 * Real.exp ((n:ℝ) - j)) (by positivity) ?_).trans (by linarith)
      intro i' hi'
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi').2
      have h3 := JJ_lo (k := j - 1) (hdne i i' h1) (by rw [h2]; omega)
      rw [← sub_div, abs_div, abs_of_pos hN0, div_lt_iff₀ hN0] at h3
      refine h3.trans_le ?_
      have h4 : sc K (j-1) ≤ 3 * Real.exp (-(j:ℝ)) := by
        have h5 : sc K (j-1) ≤ Real.exp 1 * Real.exp (-(j:ℝ)) := by
          unfold sc; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          rw [Nat.cast_sub hj0]; push_cast
          have : (0:ℝ) ≤ K := Nat.cast_nonneg K
          linarith
        exact h5.trans (mul_le_mul_of_nonneg_right exp1_le (Real.exp_pos _).le)
      calc 4 * sc K (j-1) * N ≤ 4 * (3 * Real.exp (-(j:ℝ))) * Real.exp n := by
            apply mul_le_mul _ hN1 hN0.le (by positivity); linarith
        _ = 12 * Real.exp ((n:ℝ) - j) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
  · linarith
  · linarith

lemma st_formula (l B : ℝ) (σ : ℕ → ℝ≥0) (k : ℕ) (x : ℕ → ℝ) :
    st (f1 l σ) B k x = B + l * ∑ i ∈ Finset.Ico 0 k, (σ i : ℝ) - ∑ i ∈ Finset.range k, x i := by
  induction k with
  | zero => simp [st]
  | succ k ih =>
    rw [st, ih, f1, Finset.sum_Ico_succ_top (Nat.zero_le k), Finset.sum_range_succ]; ring

set_option maxHeartbeats 1000000 in
theorem final : OMA.R_arxiv_1807_04860_R1_H3_R1.H1 := by
  intro Ω _ _ g hi hl
  intro fieldAt miss
  obtain ⟨C1, hC1, H⟩ := cvest
  obtain ⟨p, hp, hbrw⟩ := brw (C := 1000) (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 3 * C1 * Real.exp (-(K:ℝ)) ≤ 1/200 := by
    obtain ⟨K, hK⟩ := exists_nat_ge (600 * C1)
    refine ⟨K, ?_⟩
    have h1 := Real.add_one_le_exp (K:ℝ)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  refine ⟨max (1 - p) (1/2), 2 * K + 2010, Real.exp (Real.exp (2 * K + 2)), ?_, ?_, ?_⟩
  · exact lt_max_of_lt_right (by norm_num)
  · exact max_lt (by linarith) (by norm_num)
  intro T hT
  set L := Real.log T with hL
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hLge : Real.exp (2 * K + 2) ≤ L := by
    rw [hL, ← Real.log_exp (Real.exp (2 * K + 2))]; exact Real.log_le_log (Real.exp_pos _) hT
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hLge
  set y := Real.log L with hy
  have hyge : 2 * (K:ℝ) + 2 ≤ y := by
    rw [hy, ← Real.log_exp (2 * (K:ℝ) + 2)]; exact Real.log_le_log (Real.exp_pos _) hLge
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hy0 : 0 < y := by linarith
  have hT1 : 1 ≤ T := le_trans (Real.one_le_exp (Real.exp_pos _).le) hT
  have hfl : 2 * K + 2 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
  set n := ⌊y⌋₊ - 2 * K with hn
  have hn1 : 1 ≤ n := by omega
  have hnR : (n:ℝ) = ⌊y⌋₊ - 2 * K := by rw [hn, Nat.cast_sub (by omega)]; push_cast; ring
  have hny : (n:ℝ) ≤ y - 2 * K := by rw [hnR]; linarith [Nat.floor_le hy0.le]
  have hny2 : y - 2 * K - 1 < n := by rw [hnR]; linarith [Nat.lt_floor_add_one y]
  have hsc : Real.exp K ≤ sc K n * Real.log T := by
    rw [← hL, ← Real.exp_log hL0, ← hy]
    unfold sc; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  set Q := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime with hQ
  have D := mkDat hC1 (T := T) hn1 hK (H K n T hT1 hsc)
  have hb := hbrw n _ OO PP _ _ _ hn1 D
  -- deterministic consequence
  let fld : (Bool × ℕ → ℝ) → ℝ → ℝ := fun z h =>
    ∑ p ∈ Q, (z (false,p) * Real.cos (h * Real.log p) +
        z (true,p) * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))
  let Mx : (Bool × ℕ → ℝ) → ℝ := fun z => sSup (fld z '' Set.Icc (0:ℝ) 1)
  have hMc : Continuous Mx := by
    apply isCompact_Icc.continuous_sSup
    simp only [fld]; fun_prop
  let S : Set (Bool × ℕ → ℝ) := {z | Mx z - OMA.S_arxiv_1807_04860.m T < -(2 * K + 2010)}
  have hS : MeasurableSet S := measurableSet_lt (hMc.measurable.sub measurable_const) measurable_const
  have hgm : ∀ i, AEMeasurable (g i) (volume : Measure Ω) := fun i => (hl i).aemeasurable
  have hlaw : (volume : Measure Ω).map (fun ω i => g i ω) = PP.map (fun ω x => GG K n x ω) := by
    rw [hi.map_fun_eq_infinitePi_map₀' hgm, (GG_ind K n).map_fun_eq_infinitePi_map (GG_meas K n)]
    congr 1; funext i; rw [(hl i).map_eq, GG_law]
  have hmiss : (volume : Measure Ω) (miss T (2 * K + 2010)) = PP ((fun ω x => GG K n x ω) ⁻¹' S) := by
    have e : miss T (2 * K + 2010) = (fun ω i => g i ω) ⁻¹' S := rfl
    rw [e, ← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.2 hgm) hS, hlaw,
      Measure.map_apply (measurable_pi_lambda _ (GG_meas K n)) hS]
  have hcomp : {ω | ∃ i : Fin ⌊Real.exp n⌋₊, al (f1 (lam n) (fun k => Real.toNNReal (cv Q K n k 0))) 1 g1 n
        (fun k => XX Q K n ((i:ℝ) / (⌊Real.exp n⌋₊ : ℝ)) k ω) ≠ 0 ∧
      st (f1 (lam n) (fun k => Real.toNNReal (cv Q K n k 0))) 1 n
        (fun k => XX Q K n ((i:ℝ) / (⌊Real.exp n⌋₊ : ℝ)) k ω) ≤ 9 ∧
      0 ≤ XX Q K n ((i:ℝ) / (⌊Real.exp n⌋₊ : ℝ)) n ω} ⊆ ((fun ω x => GG K n x ω) ⁻¹' S)ᶜ := by
    rintro ω ⟨i, -, h1, h2⟩ hmem
    have hmem : Mx (fun x => GG K n x ω) - OMA.S_arxiv_1807_04860.m T < -(2 * K + 2010) := hmem
    set h := (i:ℝ) / (⌊Real.exp n⌋₊ : ℝ) with hh
    have hh1 : h ∈ Set.Icc (0:ℝ) 1 := by
      have a1 : (i:ℝ) ≤ (⌊Real.exp n⌋₊ : ℝ) := by exact_mod_cast i.2.le
      exact ⟨by positivity, div_le_one_of_le₀ a1 (by positivity)⟩
    have hfc : Continuous (fld (fun x => GG K n x ω)) := by simp only [fld]; fun_prop
    have hle : fld (fun x => GG K n x ω) h ≤ Mx (fun x => GG K n x ω) :=
      le_csSup (isCompact_Icc.image hfc).bddAbove (Set.mem_image_of_mem _ hh1)
    have hsum : fld (fun x => GG K n x ω) h = ∑ k ∈ Finset.range (n+1), XX Q K n h k ω :=
      (XX_sum Q K n h ω).symm
    rw [Finset.sum_range_succ] at hsum
    rw [st_formula] at h1
    have hV := (abs_le.mp (D.var n le_rfl)).1
    set V := ∑ k ∈ Finset.Ico 0 n, ((Real.toNNReal (cv Q K n k 0) : ℝ≥0) : ℝ) with hVd
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    obtain ⟨l1, l2⟩ := lam_bds hn1
    have hlV : n - 3/4 * Real.log n - 2000 ≤ lam n * V := by
      have q1 : lam n * (n / 2 - 1000) ≤ lam n * V := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have q2 : lam n * (n / 2) = n - 3/4 * Real.log n := by unfold lam; field_simp; ring
      have q3 : lam n * (n / 2 - 1000) = lam n * (n / 2) - lam n * 1000 := by ring
      linarith
    have hm : OMA.S_arxiv_1807_04860.m T = y - 3/4 * Real.log y := by
      unfold OMA.S_arxiv_1807_04860.m; rw [← hL, ← hy]
    have hlog : Real.log n ≤ Real.log y := Real.log_le_log hn0 (by linarith)
    rw [hm] at hmem
    linarith
  have hcov : (volume : Measure Ω).real (miss T (2 * K + 2010)) ≤ 1 - p := by
    have hSm : MeasurableSet ((fun ω x => GG K n x ω) ⁻¹' S) := (measurable_pi_lambda _ (GG_meas K n)) hS
    have h1 := hb.trans (measure_mono hcomp)
    have h2 : PP ((fun ω x => GG K n x ω) ⁻¹' S)ᶜ =
        ENNReal.ofReal (PP.real ((fun ω x => GG K n x ω) ⁻¹' S)ᶜ) := by simp
    rw [h2, ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, probReal_compl_eq_one_sub hSm] at h1
    have h3 : (volume : Measure Ω).real (miss T (2 * K + 2010)) = PP.real ((fun ω x => GG K n x ω) ⁻¹' S) := by
      unfold Measure.real; rw [hmiss]
    rw [h3]; linarith
  exact hcov.trans (le_max_left _ _)

end OMA.P_arxiv_1807_04860_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_1807_04860_R1_H3_R1.H1 :=
  OMA.P_arxiv_1807_04860_R1_H3_R1_H1.final
