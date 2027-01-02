import OMAStatements.S_mo_335204_c3

/-!
Exact asymptotics for MathOverflow 335204 (`mo-335204-c3`).
Original source: https://mathoverflow.net/questions/335204

The uniform-quantizer distortion reduction in Section 2 adapts the
algebraic identities from `mo-335204`.
-/

open Finset MeasureTheory ProbabilityTheory Set Filter Real OMA.S_mo_335204_c3

namespace OMA.P_mo_335204_c3

noncomputable section

/-! Section 1: Basic Gaussian PDF and CDF properties -/

private lemma density_formula (t : ℝ) :
    density t = (1 / √(2 * π)) * exp (-(t ^ 2) / 2) := by
  simp [density, gaussianPDFReal_def]

private lemma density_even (t : ℝ) : density (-t) = density t := by
  simp only [density_formula, neg_sq]

private lemma density_pos (t : ℝ) : 0 < density t :=
  gaussianPDFReal_pos 0 1 t one_ne_zero

private lemma density_continuous : Continuous density := by
  rw [show density = _ from funext density_formula]
  fun_prop

private lemma density_integrable : Integrable density :=
  integrable_gaussianPDFReal 0 1

private lemma density_anti_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    density b ≤ density a := by
  rw [density_formula, density_formula]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  linarith

private lemma density_le_density_zero (t : ℝ) : density t ≤ density 0 := by
  rw [density_formula, density_formula]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg t]

private lemma density_hasDerivAt (t : ℝ) : HasDerivAt density (-t * density t) t := by
  rw [show density = _ from funext density_formula]
  have h := ((((hasDerivAt_id t).pow 2).neg.div_const 2).exp).const_mul
    (1 / √(2 * π))
  refine h.congr_deriv ?_
  change (1 / √(2 * π)) *
      (exp (-(t ^ 2) / 2) * (-(2 * t ^ (2 - 1) * 1) / 2)) = _
  norm_num
  ring

private lemma cdf_eq_integral (t : ℝ) : OMA.S_mo_335204_c3.cdf t = ∫ z in Iic t, density z := by
  unfold OMA.S_mo_335204_c3.cdf density
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Iic t),
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic fun z _ => (gaussianPDFReal_pos 0 1 z one_ne_zero).le

private lemma cdf_complement (t : ℝ) : cdf (-t) = 1 - cdf t := by
  rw [cdf_eq_integral, cdf_eq_integral]
  have href : (∫ z in Iic (-t), density z) = ∫ z in Ioi t, density z := by
    simpa only [density_even, neg_neg] using integral_comp_neg_Iic (-t) density
  have htotal := intervalIntegral.integral_Iic_add_Ioi (b := t)
    density_integrable.integrableOn density_integrable.integrableOn
  have hnorm : (∫ z, density z) = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [href]
  linarith

private lemma cdf_zero : OMA.S_mo_335204_c3.cdf 0 = 1 / 2 := by
  have h := cdf_complement 0
  simp at h
  linarith

private lemma cdf_pos (t : ℝ) : 0 < cdf t := by
  rw [cdf_eq_integral]
  apply (integral_pos_iff_support_of_nonneg (fun z => (density_pos z).le)
    density_integrable.integrableOn).2
  have hs : Function.support density = univ := by
    ext z
    simp [Function.mem_support, (density_pos z).ne']
  rw [hs, Measure.restrict_apply_univ, Real.volume_Iic]
  exact ENNReal.zero_lt_top

private lemma cdf_hasDerivAt (t : ℝ) : HasDerivAt OMA.S_mo_335204_c3.cdf (density t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (density_integrable.intervalIntegrable (a := 0) (b := t))
    density_integrable.aestronglyMeasurable.stronglyMeasurableAtFilter density_continuous.continuousAt
  have he : OMA.S_mo_335204_c3.cdf = fun y => (∫ z in (0 : ℝ)..y, density z) + OMA.S_mo_335204_c3.cdf 0 := by
    funext y
    rw [cdf_eq_integral, cdf_eq_integral]
    exact (sub_eq_iff_eq_add).mp
      (intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y)
        density_integrable.integrableOn density_integrable.integrableOn)
  rw [he]
  exact h.add_const _

private lemma tendsto_pow_mul_density_atTop (k : ℕ) :
    Tendsto (fun z : ℝ => z ^ k * density z) atTop (nhds 0) := by
  have h0 : Tendsto (fun z : ℝ => (1 / √(2 * π)) * ((2 : ℝ) ^ k * ((z / 2) ^ k * exp (-(z / 2)))))
      atTop (nhds 0) := by
    have ht : Tendsto (fun z : ℝ => (z / 2) ^ k * exp (-(z / 2))) atTop (nhds 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa using (ht.const_mul ((2 : ℝ) ^ k)).const_mul (1 / √(2 * π))
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    exact mul_nonneg (pow_nonneg (by linarith) k) (density_pos z).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    rw [density_formula]
    have hexp : exp (-(z ^ 2) / 2) ≤ exp (-(z / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hpow : (2 : ℝ) ^ k * (z / 2) ^ k = z ^ k := by
      rw [← mul_pow]
      ring
    have hpos : 0 ≤ (1 / √(2 * π)) := by positivity
    calc
      z ^ k * ((1 / √(2 * π)) * exp (-(z ^ 2) / 2))
          = (1 / √(2 * π)) * (z ^ k * exp (-(z ^ 2) / 2)) := by ring
      _ ≤ (1 / √(2 * π)) * (z ^ k * exp (-(z / 2))) := by
          gcongr
      _ = (1 / √(2 * π)) * ((2 : ℝ) ^ k * ((z / 2) ^ k * exp (-(z / 2)))) := by
          rw [← hpow]
          ring

private lemma integral_Ioi_mul_density (t : ℝ) :
    ∫ z in Ioi t, z * density z = density t := by
  have hlim : Tendsto (fun z : ℝ => -density z) atTop (nhds 0) := by
    have h := tendsto_pow_mul_density_atTop 0
    simpa using h.neg
  have hderiv : ∀ z ∈ Ici t, HasDerivAt (fun w => -density w) (z * density z) z := by
    intro z _
    simpa using (density_hasDerivAt z).fun_neg
  by_cases ht : 0 ≤ t
  · have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun z hz => mul_nonneg (le_trans ht (Set.mem_Ioi.mp hz).le) (density_pos z).le) hlim
    linarith
  · have hint : Integrable (fun z : ℝ => z * density z) := by
      have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      have heq : (fun z : ℝ => z * density z) =
          fun z => (1 / √(2 * π)) * (z * exp (-(1 / 2) * z ^ 2)) := by
        funext z
        rw [density_formula]
        ring_nf
      rw [heq]
      exact h.const_mul _
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint.integrableOn hlim
    linarith

private lemma one_sub_cdf_le (t : ℝ) (ht : 0 < t) : 1 - cdf t ≤ density t / t := by
  have h1 : 1 - cdf t = ∫ z in Ioi t, density z := by
    have hc := cdf_complement t
    have href : (∫ z in Iic (-t), density z) = ∫ z in Ioi t, density z := by
      simpa only [density_even, neg_neg] using integral_comp_neg_Iic (-t) density
    rw [← hc, cdf_eq_integral, href]
  rw [h1, le_div_iff₀ ht, ← integral_Ioi_mul_density t, ← integral_mul_const]
  refine setIntegral_mono_on (density_integrable.integrableOn.mul_const t) ?_ measurableSet_Ioi ?_
  · have h := integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : (fun z : ℝ => z * density z) =
        fun z => (1 / √(2 * π)) * (z * exp (-(1 / 2) * z ^ 2)) := by
      funext z
      rw [density_formula]
      ring_nf
    rw [heq]
    exact (h.const_mul _).integrableOn
  · intro z hz
    have hzt : t ≤ z := (Set.mem_Ioi.mp hz).le
    nlinarith [density_pos z]

private lemma tendsto_cdf_atTop : Tendsto OMA.S_mo_335204_c3.cdf atTop (nhds 1) := by
  have hsub : Tendsto (fun t : ℝ => 1 - cdf t) atTop (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => density t / t) atTop (nhds 0) := by
      have hd : Tendsto density atTop (nhds 0) := by
        simpa using tendsto_pow_mul_density_atTop 0
      simpa using hd.div_atTop tendsto_id
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards with t
      have h := cdf_complement t
      linarith [cdf_pos (-t)]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact one_sub_cdf_le t ht
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  simpa using h

private lemma integrable_sq_sub_mul_density (y : ℝ) :
    Integrable (fun z : ℝ => (z - y) ^ 2 * density z) := by
  have hdom : Integrable (fun z : ℝ =>
      (1 / √(2 * π)) * (8 + 2 * y ^ 2) * exp (-(1 / 4) * z ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (Continuous.mul (by fun_prop) density_continuous).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (density_pos z).le), density_formula]
    have hsq : (z - y) ^ 2 ≤ 2 * z ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (z + y)]
    have hexp1 : z ^ 2 / 4 ≤ exp (z ^ 2 / 4) := by
      have := Real.add_one_le_exp (z ^ 2 / 4)
      linarith
    have hexp2 : (1 : ℝ) ≤ exp (z ^ 2 / 4) := Real.one_le_exp (by positivity)
    have hprod : exp (z ^ 2 / 4) * exp (-(z ^ 2) / 2) = exp (-(1 / 4) * z ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hle : (z - y) ^ 2 * exp (-(z ^ 2) / 2) ≤ (8 + 2 * y ^ 2) * exp (-(1 / 4) * z ^ 2) := by
      rw [← hprod, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith
    calc
      (z - y) ^ 2 * ((1 / √(2 * π)) * exp (-(z ^ 2) / 2))
          = (1 / √(2 * π)) * ((z - y) ^ 2 * exp (-(z ^ 2) / 2)) := by ring
      _ ≤ (1 / √(2 * π)) * ((8 + 2 * y ^ 2) * exp (-(1 / 4) * z ^ 2)) := by
          gcongr
      _ = (1 / √(2 * π)) * (8 + 2 * y ^ 2) * exp (-(1 / 4) * z ^ 2) := by ring

/-! Section 2: Reindexing to `range m` and uniform-quantizer distortion reduction
    (adapting the algebraic reduction from `mo-335204`) -/

private def mOffset (m j : ℕ) : ℝ := (j : ℝ) - ((m : ℝ) - 1) / 2

private def densitySum (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, density (mOffset m j * x)

private def pairSum (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m,
    cdf (-(mOffset m (max i j) * x)) * cdf (mOffset m (min i j) * x)

private def ratio (m : ℕ) (x : ℝ) : ℝ :=
  (densitySum m x) ^ 2 / pairSum m x

private def distortion (m : ℕ) (g x : ℝ) : ℝ :=
  1 - 2 * g * densitySum m x + g ^ 2 * pairSum m x

private def D (m : ℕ) (x : ℝ) : ℝ := distortion m x x

private lemma offset_succ_eq_mOffset {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    offset n (j + 1) = mOffset (n - 1) j := by
  unfold offset mOffset
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn, Nat.cast_one]
  ring

private lemma numerator_eq_densitySum_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    numerator n x = (densitySum (n - 1) x) ^ 2 := by
  unfold numerator densitySum
  rw [← sum_mul_sum, sq]
  have hsum : (∑ i ∈ Ico 1 n, density (offset n i * x)) =
      ∑ j ∈ range (n - 1), density (mOffset (n - 1) j * x) := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have h1 : i - 1 + 1 = i := by omega
      rw [← offset_succ_eq_mOffset hn (i - 1), h1]
  rw [hsum]

private lemma mOffset_mono (m : ℕ) : Monotone (mOffset m) := by
  intro i j hij
  unfold mOffset
  have h : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith

private lemma denominator_eq_pairSum {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    denominator n x = pairSum (n - 1) x := by
  unfold denominator pairSum
  refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hi' : i - 1 + 1 = i := by omega
      have hj' : j - 1 + 1 = j := by omega
      have hoi : offset n i = mOffset (n - 1) (i - 1) := by
        rw [← offset_succ_eq_mOffset hn (i - 1), hi']
      have hoj : offset n j = mOffset (n - 1) (j - 1) := by
        rw [← offset_succ_eq_mOffset hn (j - 1), hj']
      rw [hoi, hoj, (mOffset_mono (n - 1)).map_max, (mOffset_mono (n - 1)).map_min]

private lemma chi_eq_ratio {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    chi n x = ratio (n - 1) x := by
  unfold chi ratio
  rw [numerator_eq_densitySum_sq hn, denominator_eq_pairSum hn]

private lemma sum_max (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m, f (max i j)) =
      ∑ j ∈ range m, (2 * (j : ℝ) + 1) * f j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (f := fun i => ∑ j ∈ range (k + 1), f (max i j)),
      sum_range_succ (f := fun j => (2 * (j : ℝ) + 1) * f j)]
    have h₁ : (∑ i ∈ range k, ∑ j ∈ range (k + 1), f (max i j)) =
        ∑ i ∈ range k, ((∑ j ∈ range k, f (max i j)) + f k) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_range_succ, max_eq_right (Nat.le_of_lt (mem_range.mp hi))]
    have h₂ : (∑ j ∈ range (k + 1), f (max k j)) = ((k : ℝ) + 1) * f k := by
      calc
        _ = ∑ j ∈ range (k + 1), f k := by
          apply sum_congr rfl
          intro j hj
          rw [max_eq_left (show j ≤ k by have := mem_range.mp hj; omega)]
        _ = _ := by simp [nsmul_eq_mul]
    rw [h₁, sum_add_distrib, ih, h₂]
    simp [nsmul_eq_mul]
    ring

private lemma sum_mOffset_eq_zero (m : ℕ) :
    ∑ j ∈ range m, mOffset m j = 0 := by
  have href : (∑ j ∈ range m, mOffset m j) = ∑ j ∈ range m, (-mOffset m j) := by
    calc
      _ = ∑ j ∈ range m, mOffset m (m - 1 - j) := (sum_range_reflect (mOffset m) m).symm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        unfold mOffset
        rw [Nat.cast_sub (show j ≤ m - 1 by omega),
          Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
        ring
  rw [sum_neg_distrib] at href
  linarith

private lemma pair_formula (m : ℕ) (x : ℝ) :
    pairSum m x = ((m : ℝ) / 2) ^ 2 +
      2 * ∑ j ∈ range m, mOffset m j * cdf (-(mOffset m j * x)) := by
  let q : ℕ → ℝ := fun j => cdf (-(mOffset m j * x))
  have href : (∑ j ∈ range m, q j) = ∑ j ∈ range m, (1 - q j) := by
    calc
      _ = ∑ j ∈ range m, q (m - 1 - j) := (sum_range_reflect q m).symm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have ho : mOffset m (m - 1 - j) = -mOffset m j := by
          unfold mOffset
          rw [Nat.cast_sub (show j ≤ m - 1 by omega),
            Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
          ring
        dsimp [q]
        rw [ho, neg_mul, neg_neg]
        linarith [cdf_complement (mOffset m j * x)]
  have hq : (∑ j ∈ range m, q j) = (m : ℝ) / 2 := by
    rw [sum_sub_distrib] at href
    simp at href
    linarith
  have hp (i j : ℕ) :
      cdf (-(mOffset m (max i j) * x)) * cdf (mOffset m (min i j) * x) =
        q (max i j) - q i * q j := by
    have hc : cdf (mOffset m (min i j) * x) = 1 - q (min i j) := by
      dsimp [q]
      linarith [cdf_complement (mOffset m (min i j) * x)]
    rw [hc]
    change q (max i j) * (1 - q (min i j)) = _
    rcases le_total i j with hij | hji
    · rw [max_eq_right hij, min_eq_left hij]
      ring
    · rw [max_eq_left hji, min_eq_right hji]
      ring
  have hw : (∑ j ∈ range m, (2 * (j : ℝ) + 1) * q j) =
      (m : ℝ) * (∑ j ∈ range m, q j) +
      2 * ∑ j ∈ range m, mOffset m j * q j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold mOffset
    ring
  change pairSum m x = ((m : ℝ) / 2) ^ 2 + 2 * ∑ j ∈ range m, mOffset m j * q j
  unfold pairSum
  simp_rw [hp, sum_sub_distrib]
  rw [sum_max, ← sum_mul_sum, hw, hq]
  ring

private def moment (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, mOffset m j ^ 2 * density (mOffset m j * x)

private lemma densitySum_pos (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    0 < densitySum m x := by
  apply sum_pos (fun j _ => density_pos _)
  exact ⟨0, mem_range.mpr (by omega)⟩

private lemma pairSum_pos (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    0 < pairSum m x := by
  have hn : (range m).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  apply sum_pos _ hn
  intro i _
  exact sum_pos (fun j _ => mul_pos (cdf_pos _) (cdf_pos _)) hn

private lemma moment_pos (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    0 < moment m x := by
  have hc : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have ho : mOffset m 0 < 0 := by
    unfold mOffset
    simp
    linarith
  apply sum_pos'
  · intro j _
    exact mul_nonneg (sq_nonneg _) (density_pos _).le
  · exact ⟨0, mem_range.mpr (by omega),
      mul_pos (sq_pos_of_ne_zero ho.ne) (density_pos _)⟩

private lemma linear_hasDerivAt (a x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a

private lemma densitySum_hasDerivAt (m : ℕ) (x : ℝ) :
    HasDerivAt (densitySum m) (-x * moment m x) x := by
  unfold moment
  rw [mul_sum]
  apply HasDerivAt.fun_sum
  intro j _
  apply ((density_hasDerivAt _).comp x (linear_hasDerivAt (mOffset m j) x)).congr_deriv
  ring

private lemma pairSum_hasDerivAt (m : ℕ) (x : ℝ) :
    HasDerivAt (pairSum m) (-2 * moment m x) x := by
  have hs : HasDerivAt (fun y => ∑ j ∈ range m, mOffset m j * OMA.S_mo_335204_c3.cdf (-(mOffset m j * y)))
      (-moment m x) x := by
    unfold moment
    rw [← neg_one_mul, mul_sum]
    apply HasDerivAt.fun_sum
    intro j _
    apply (((cdf_hasDerivAt _).comp x (linear_hasDerivAt (mOffset m j) x).neg).const_mul
      (mOffset m j)).congr_deriv
    change mOffset m j * (density (-(mOffset m j * x)) * (-mOffset m j)) = _
    rw [density_even]
    ring
  rw [show pairSum m = _ from funext (pair_formula m)]
  exact ((hs.const_mul 2).const_add _).congr_deriv (by ring)

private lemma ratio_hasDerivAt (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    HasDerivAt (ratio m)
      (2 * densitySum m x * moment m x * (densitySum m x - x * pairSum m x) /
        (pairSum m x) ^ 2) x := by
  exact (((densitySum_hasDerivAt m x).pow 2).div (pairSum_hasDerivAt m x)
    (pairSum_pos m hm x).ne').congr_deriv (by
      simp only [Pi.pow_apply]
      ring)

private lemma stationary (m : ℕ) (hm : 2 ≤ m) (x : ℝ) :
    deriv (ratio m) x = 0 ↔ densitySum m x = x * pairSum m x := by
  rw [(ratio_hasDerivAt m hm x).deriv, div_eq_zero_iff]
  simp [(densitySum_pos m hm x).ne', (pairSum_pos m hm x).ne',
    (moment_pos m hm x).ne', sub_eq_zero]

private lemma distortion_hasDerivAt (m : ℕ) (g x : ℝ) :
    HasDerivAt (distortion m g) (2 * g * (x - g) * moment m x) x := by
  exact ((((densitySum_hasDerivAt m x).const_mul (2 * g)).const_sub 1).add
    ((pairSum_hasDerivAt m x).const_mul (g ^ 2))).congr_deriv (by ring)

private lemma fixed_gain_minimum (m : ℕ) (hm : 2 ≤ m) (g x : ℝ) (hg : 0 < g) :
    distortion m g g ≤ distortion m g x := by
  have hc : Continuous (distortion m g) :=
    continuous_iff_continuousAt.mpr fun y => (distortion_hasDerivAt m g y).continuousAt
  rcases lt_trichotomy x g with h | rfl | h
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (distortion m g)
      (fun y => 2 * g * (y - g) * moment m y) h hc.continuousOn
      (fun y _ => distortion_hasDerivAt m g y)
    have hsign : 2 * g * (t - g) * moment m t ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht.2.le))
        (moment_pos m hm t).le
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    have hsub := mul_nonpos_of_nonpos_of_nonneg hsign (sub_nonneg.mpr h.le)
    linarith
  · exact le_rfl
  · obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (distortion m g)
      (fun y => 2 * g * (y - g) * moment m y) h hc.continuousOn
      (fun y _ => distortion_hasDerivAt m g y)
    have hsign : 0 ≤ 2 * g * (t - g) * moment m t := by
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1.le))
        (moment_pos m hm t).le
    rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at he
    have hsub := mul_nonneg hsign (sub_nonneg.mpr h.le)
    linarith

private lemma complete_square (m : ℕ) (hm : 2 ≤ m) (g x : ℝ) :
    distortion m g x = 1 - ratio m x +
      pairSum m x * (g - densitySum m x / pairSum m x) ^ 2 := by
  unfold distortion ratio
  field_simp [(pairSum_pos m hm x).ne']
  ring

private lemma distortion_lower_bound (m : ℕ) (hm : 2 ≤ m) (g x : ℝ) :
    1 - ratio m x ≤ distortion m g x := by
  rw [complete_square m hm]
  exact le_add_of_nonneg_right (mul_nonneg (pairSum_pos m hm x).le (sq_nonneg _))

private lemma max_ratio_value (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : 0 < x)
    (h : ∀ y : ℝ, 0 < y → ratio m y ≤ ratio m x) :
    D m x = 1 - ratio m x := by
  have hmax : IsMaxOn (ratio m) (Ioi 0) x := fun y hy => h y hy
  have hs := (stationary m hm x).mp (hmax.isLocalMax (isOpen_Ioi.mem_nhds hx)).deriv_eq_zero
  have he : x = densitySum m x / pairSum m x :=
    (eq_div_iff (pairSum_pos m hm x).ne').mpr hs.symm
  unfold D
  rw [complete_square m hm, show x - densitySum m x / pairSum m x = 0 from sub_eq_zero.mpr he]
  ring

private lemma isMax_ratio_iff_isMin_D (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : 0 < x) :
    (∀ y : ℝ, 0 < y → ratio m y ≤ ratio m x) ↔ (∀ y : ℝ, 0 < y → D m x ≤ D m y) := by
  constructor
  · intro h y hy
    rw [max_ratio_value m hm x hx h]
    exact (sub_le_sub_left (h y hy) 1).trans (distortion_lower_bound m hm y y)
  · intro h y hy
    let g := densitySum m y / pairSum m y
    have hg : 0 < g := div_pos (densitySum_pos m hm y) (pairSum_pos m hm y)
    have he : distortion m g y = 1 - ratio m y := by
      rw [complete_square m hm]
      simp [g]
    have hle := (distortion_lower_bound m hm x x).trans
      ((h g hg).trans ((fixed_gain_minimum m hm g y hg).trans_eq he))
    linarith

/-! Section 3: Existence of global maximizer for every `n ≥ 3` -/

private lemma D_continuous (m : ℕ) : Continuous (D m) := by
  have hd : Continuous (densitySum m) :=
    continuous_iff_continuousAt.mpr fun x => (densitySum_hasDerivAt m x).continuousAt
  have hp : Continuous (pairSum m) :=
    continuous_iff_continuousAt.mpr fun x => (pairSum_hasDerivAt m x).continuousAt
  unfold D distortion
  fun_prop

private lemma D_zero (m : ℕ) : D m 0 = 1 := by
  unfold D distortion
  ring

private lemma D_hasDerivAt_zero (m : ℕ) :
    HasDerivAt (D m) (-2 * densitySum m 0) 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x * densitySum m x) (2 * densitySum m 0) 0 := by
    have ha := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul (densitySum_hasDerivAt m 0)
    refine ha.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 * pairSum m x) 0 0 := by
    have hb := ((hasDerivAt_id (0 : ℝ)).pow 2).mul (pairSum_hasDerivAt m 0)
    refine hb.congr_deriv ?_
    norm_num
  have h3 := (h1.const_sub 1).add h2
  refine h3.congr_deriv ?_
  ring

private lemma exists_D_lt_one (m : ℕ) (hm : 2 ≤ m) : ∃ x₀ : ℝ, 0 < x₀ ∧ D m x₀ < 1 := by
  have hderiv := D_hasDerivAt_zero m
  have hneg : -2 * densitySum m 0 < 0 := by
    linarith [densitySum_pos m hm 0]
  have hslope := hderiv.tendsto_slope_zero_right
  have hev := (hslope.eventually (gt_mem_nhds hneg)).and self_mem_nhdsWithin
  obtain ⟨x₀, hx₀_lt, hx₀_pos⟩ := hev.exists
  have hx₀_pos' : 0 < x₀ := Set.mem_Ioi.mp hx₀_pos
  rw [smul_eq_mul, zero_add, D_zero] at hx₀_lt
  have hsub : D m x₀ - 1 < 0 := by
    have hmul := mul_lt_mul_of_pos_left hx₀_lt hx₀_pos'
    rw [← mul_assoc, mul_inv_cancel₀ hx₀_pos'.ne', one_mul, mul_zero] at hmul
    exact hmul
  exact ⟨x₀, hx₀_pos', by linarith⟩

private lemma eventually_D_gt_of_lt_one (m : ℕ) (hm : 2 ≤ m) {c : ℝ} (hc : c < 1) :
    ∀ᶠ x : ℝ in atTop, c < D m x := by
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hlim : Tendsto (fun x : ℝ => x * densitySum m x) atTop (nhds 0) := by
      have heq : (fun x : ℝ => x * densitySum m x) =
          fun x => ∑ j ∈ range m, x * density (mOffset m j * x) := by
        funext x
        unfold densitySum
        rw [mul_sum]
      rw [heq]
      have hterm : ∀ j ∈ range m, Tendsto (fun x : ℝ => x * density (mOffset m j * x)) atTop (nhds 0) := by
        intro j _
        have hne : mOffset m j ≠ 0 := by
          unfold mOffset
          intro h0
          have h2 : (2 * j : ℤ) = (2 * k : ℤ) - 1 := by
            have h' : 2 * (j : ℝ) = (m : ℝ) - 1 := by linarith
            rw [hk] at h'
            have h'' : (2 * j : ℝ) = (2 * k : ℝ) - 1 := by push_cast at h' ⊢; linarith
            exact_mod_cast h''
          omega
        have habs : 0 < |mOffset m j| := abs_pos.mpr hne
        have h1 : Tendsto (fun x : ℝ => (|mOffset m j| * x) ^ 1 * density (|mOffset m j| * x))
            atTop (nhds 0) :=
          (tendsto_pow_mul_density_atTop 1).comp (tendsto_id.const_mul_atTop habs)
        have h2 : Tendsto (fun x : ℝ => |mOffset m j|⁻¹ * ((|mOffset m j| * x) ^ 1 * density (|mOffset m j| * x)))
            atTop (nhds 0) := by
          simpa using h1.const_mul (|mOffset m j|⁻¹)
        refine h2.congr fun x => ?_
        have hde : density (|mOffset m j| * x) = density (mOffset m j * x) := by
          rcases le_or_gt 0 (mOffset m j) with hpos | hneg'
          · rw [abs_of_nonneg hpos]
          · rw [abs_of_neg hneg', neg_mul, density_even]
        rw [hde, pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ habs.ne', one_mul]
      simpa using tendsto_finsetSum (range m) hterm
    filter_upwards [(hlim.const_mul 2).eventually (gt_mem_nhds (by linarith : 2 * (0 : ℝ) < 1 - c))] with x hx
    have hp : 0 ≤ x ^ 2 * pairSum m x := mul_nonneg (sq_nonneg x) (pairSum_pos m hm x).le
    unfold D distortion
    linarith
  · have hmem : k ∈ range m := mem_range.mpr (by omega)
    have hzero : mOffset m k = 0 := by
      unfold mOffset
      rw [hk]
      push_cast
      ring
    have hp_ge : ∀ x : ℝ, (1 / 4 : ℝ) ≤ pairSum m x := by
      intro x
      unfold pairSum
      have h1 : (∑ j ∈ range m, cdf (-(mOffset m (max k j) * x)) * cdf (mOffset m (min k j) * x)) ≤
          ∑ i ∈ range m, ∑ j ∈ range m,
            cdf (-(mOffset m (max i j) * x)) * cdf (mOffset m (min i j) * x) :=
        single_le_sum
          (f := fun i => ∑ j ∈ range m,
            cdf (-(mOffset m (max i j) * x)) * cdf (mOffset m (min i j) * x))
          (fun i _ => sum_nonneg fun j _ => mul_nonneg (cdf_pos _).le (cdf_pos _).le) hmem
      have h2 : cdf (-(mOffset m (max k k) * x)) * cdf (mOffset m (min k k) * x) ≤
          ∑ j ∈ range m, cdf (-(mOffset m (max k j) * x)) * cdf (mOffset m (min k j) * x) :=
        single_le_sum
          (f := fun j => cdf (-(mOffset m (max k j) * x)) * cdf (mOffset m (min k j) * x))
          (fun j _ => mul_nonneg (cdf_pos _).le (cdf_pos _).le) hmem
      have h3 : cdf (-(mOffset m (max k k) * x)) * cdf (mOffset m (min k k) * x) = 1 / 4 := by
        simp [hzero]
        rw [cdf_zero]
        norm_num
      linarith
    have hs_le : ∀ x : ℝ, densitySum m x ≤ (m : ℝ) * density 0 := by
      intro x
      unfold densitySum
      calc
        ∑ j ∈ range m, density (mOffset m j * x)
            ≤ ∑ _j ∈ range m, density 0 := sum_le_sum fun j _ => density_le_density_zero _
        _ = (m : ℝ) * density 0 := by simp [nsmul_eq_mul]
    filter_upwards [eventually_ge_atTop (max 1 (8 * (m : ℝ) * density 0 + 4 * |c| + 4))] with x hx
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 8 * (m : ℝ) * density 0 + 4 * |c| + 4 ≤ x := le_trans (le_max_right _ _) hx
    have hD : D m x ≥ 1 - 2 * x * ((m : ℝ) * density 0) + (1 / 4) * x ^ 2 := by
      unfold D distortion
      have h1 := hs_le x
      have h2 := hp_ge x
      nlinarith
    have hc_le : c ≤ |c| := le_abs_self c
    have hquad1 : (1 / 4) * x * (4 * |c| + 4) ≤ (1 / 4) * x ^ 2 - 2 * x * ((m : ℝ) * density 0) := by
      nlinarith only [hx1, hx2]
    have hquad2 : |c| + 1 ≤ (1 / 4) * x * (4 * |c| + 4) := by
      nlinarith only [hx1, abs_nonneg c]
    linarith only [hD, hquad1, hquad2, hc_le]

private lemma exists_global_max_chi (n : ℕ) (hn : 3 ≤ n) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → chi n x ≤ chi n d := by
  have hm : 2 ≤ n - 1 := by omega
  obtain ⟨x₀, hx₀_pos, hx₀_lt⟩ := exists_D_lt_one (n - 1) hm
  have hev := eventually_D_gt_of_lt_one (n - 1) hm hx₀_lt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  let R := max R₀ (x₀ + 1)
  have hx₀_le : x₀ ≤ R := by
    have : x₀ + 1 ≤ R := le_max_right _ _
    linarith
  obtain ⟨d, hd_mem, hd_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ R)) (D_continuous (n - 1)).continuousOn
  have hd_le_x₀ : D (n - 1) d ≤ D (n - 1) x₀ :=
    hd_min ⟨hx₀_pos.le, hx₀_le⟩
  have hd_pos : 0 < d := by
    rcases eq_or_lt_of_le hd_mem.1 with h0 | hpos
    · rw [← h0, D_zero] at hd_le_x₀
      linarith
    · exact hpos
  refine ⟨d, hd_pos, ?_⟩
  rw [show chi n = ratio (n - 1) from funext (chi_eq_ratio (by omega))]
  rw [isMax_ratio_iff_isMin_D (n - 1) hm d hd_pos]
  intro y hy
  by_cases hyR : y ≤ R
  · exact hd_min ⟨hy.le, hyR⟩
  · push Not at hyR
    have hR₀y : R₀ ≤ y := le_trans (le_max_left _ _) hyR.le
    exact le_trans hd_le_x₀ (hR₀ y hR₀y).le

/-! Section 4: Exact cell-by-cell integral representation of `D m x` -/

private def cellAnti (y z : ℝ) : ℝ :=
  (1 + y ^ 2) * cdf z - (z - 2 * y) * density z

private lemma cellAnti_hasDerivAt (y z : ℝ) :
    HasDerivAt (cellAnti y) ((z - y) ^ 2 * density z) z := by
  have h1 := (cdf_hasDerivAt z).const_mul (1 + y ^ 2)
  have h2 := ((hasDerivAt_id z).sub_const (2 * y)).mul (density_hasDerivAt z)
  refine (h1.sub h2).congr_deriv ?_
  simp only [id_eq]
  ring

private lemma tendsto_cellAnti_atTop (y : ℝ) :
    Tendsto (cellAnti y) atTop (nhds (1 + y ^ 2)) := by
  unfold cellAnti
  have h1 : Tendsto (fun z : ℝ => (1 + y ^ 2) * cdf z) atTop (nhds (1 + y ^ 2)) := by
    simpa using tendsto_cdf_atTop.const_mul (1 + y ^ 2)
  have h2 : Tendsto (fun z : ℝ => (z - 2 * y) * density z) atTop (nhds 0) := by
    have ha := tendsto_pow_mul_density_atTop 1
    have hb := (tendsto_pow_mul_density_atTop 0).const_mul (2 * y)
    have hab : Tendsto (fun z : ℝ => z ^ 1 * density z - 2 * y * (z ^ 0 * density z))
        atTop (nhds 0) := by
      simpa using ha.sub hb
    refine hab.congr fun z => ?_
    ring
  simpa using h1.sub h2

private lemma integral_Ioi_cell (y a : ℝ) :
    ∫ z in Ioi a, (z - y) ^ 2 * density z = (1 + y ^ 2) - cellAnti y a :=
  integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun z _ => cellAnti_hasDerivAt y z)
    (fun z _ => mul_nonneg (sq_nonneg _) (density_pos z).le)
    (tendsto_cellAnti_atTop y)

private lemma integral_cell_eq (y a b : ℝ) :
    ∫ z in a..b, (z - y) ^ 2 * density z = cellAnti y b - cellAnti y a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => cellAnti_hasDerivAt y z)
    ((integrable_sq_sub_mul_density y).intervalIntegrable)

private def thr (m : ℕ) (x : ℝ) (j : ℕ) : ℝ := mOffset m j * x

private def ctr (m : ℕ) (x : ℝ) (r : ℕ) : ℝ := ((r : ℝ) - (m : ℝ) / 2) * x

private def halfSpan (m : ℕ) (x : ℝ) : ℝ := ((m : ℝ) - 1) / 2 * x

private def DOver (m : ℕ) (x : ℝ) : ℝ :=
  2 * ∫ z in Ioi (halfSpan m x), (z - (halfSpan m x + x / 2)) ^ 2 * density z

private def DGran (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (m - 1), ∫ z in (thr m x j)..(thr m x (j + 1)),
    (z - ctr m x (j + 1)) ^ 2 * density z

private lemma thr_zero (m : ℕ) (x : ℝ) : thr m x 0 = -halfSpan m x := by
  unfold thr mOffset halfSpan
  simp

private lemma thr_last {m : ℕ} (hm : 1 ≤ m) (x : ℝ) : thr m x (m - 1) = halfSpan m x := by
  unfold thr mOffset halfSpan
  rw [Nat.cast_sub hm, Nat.cast_one]
  ring

private lemma ctr_zero (m : ℕ) (x : ℝ) : ctr m x 0 = -(halfSpan m x + x / 2) := by
  unfold ctr halfSpan
  simp
  ring

private lemma ctr_last (m : ℕ) (x : ℝ) : ctr m x m = halfSpan m x + x / 2 := by
  unfold ctr halfSpan
  ring

private lemma thr_succ (m : ℕ) (x : ℝ) (j : ℕ) : thr m x (j + 1) = thr m x j + x := by
  unfold thr mOffset
  push_cast
  ring

private lemma ctr_eq_thr_sub (m : ℕ) (x : ℝ) (j : ℕ) : ctr m x j = thr m x j - x / 2 := by
  unfold ctr thr mOffset
  ring

private lemma ctr_succ_eq_thr_add (m : ℕ) (x : ℝ) (j : ℕ) :
    ctr m x (j + 1) = thr m x j + x / 2 := by
  unfold ctr thr mOffset
  push_cast
  ring

private lemma cellAnti_neg (y z : ℝ) :
    cellAnti (-y) (-z) = (1 + y ^ 2) - cellAnti y z := by
  unfold cellAnti
  rw [cdf_complement, density_even]
  ring

private lemma D_eq_DOver_add_DGran {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    D m x = DOver m x + DGran m x := by
  have hm1 : 1 ≤ m := by omega
  have hover : DOver m x =
      cellAnti (ctr m x 0) (thr m x 0) +
      ((1 + (ctr m x m) ^ 2) - cellAnti (ctr m x m) (thr m x (m - 1))) := by
    unfold DOver
    rw [integral_Ioi_cell, ctr_zero, thr_zero, ctr_last, thr_last hm1, cellAnti_neg]
    ring
  have hgran : DGran m x =
      (∑ j ∈ range (m - 1), cellAnti (ctr m x (j + 1)) (thr m x (j + 1))) -
      ∑ j ∈ range (m - 1), cellAnti (ctr m x (j + 1)) (thr m x j) := by
    unfold DGran
    simp_rw [integral_cell_eq]
    rw [sum_sub_distrib]
  have hpos_sum : cellAnti (ctr m x 0) (thr m x 0) +
      ∑ j ∈ range (m - 1), cellAnti (ctr m x (j + 1)) (thr m x (j + 1)) =
      ∑ j ∈ range m, cellAnti (ctr m x j) (thr m x j) := by
    have h := Finset.sum_range_succ' (fun j => cellAnti (ctr m x j) (thr m x j)) (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    linarith
  have hneg_sum : (∑ j ∈ range (m - 1), cellAnti (ctr m x (j + 1)) (thr m x j)) +
      cellAnti (ctr m x m) (thr m x (m - 1)) =
      ∑ j ∈ range m, cellAnti (ctr m x (j + 1)) (thr m x j) := by
    have h := Finset.sum_range_succ (fun j => cellAnti (ctr m x (j + 1)) (thr m x j)) (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    exact h.symm
  have htel : DOver m x + DGran m x =
      1 + (ctr m x m) ^ 2 +
      ∑ j ∈ range m, (cellAnti (ctr m x j) (thr m x j) - cellAnti (ctr m x (j + 1)) (thr m x j)) := by
    rw [hover, hgran, sum_sub_distrib]
    linarith [hpos_sum, hneg_sum]
  have hjmp : ∀ j : ℕ,
      cellAnti (ctr m x j) (thr m x j) - cellAnti (ctr m x (j + 1)) (thr m x j) =
      2 * x ^ 2 * (mOffset m j * cdf (-(mOffset m j * x))) -
      2 * x ^ 2 * mOffset m j - 2 * x * density (mOffset m j * x) := by
    intro j
    unfold cellAnti
    rw [ctr_eq_thr_sub, ctr_succ_eq_thr_add]
    have hc : cdf (thr m x j) = 1 - cdf (-thr m x j) := by
      linarith [cdf_complement (thr m x j)]
    rw [hc]
    unfold thr
    ring
  rw [htel]
  simp_rw [hjmp, sum_sub_distrib]
  rw [← mul_sum, ← mul_sum, ← mul_sum, sum_mOffset_eq_zero]
  have hcm : ctr m x m = (m : ℝ) / 2 * x := by
    unfold ctr
    ring
  rw [hcm]
  unfold D distortion densitySum
  rw [pair_formula]
  ring

private lemma DOver_nonneg (m : ℕ) (x : ℝ) : 0 ≤ DOver m x := by
  unfold DOver
  apply mul_nonneg (by norm_num)
  exact setIntegral_nonneg measurableSet_Ioi fun z _ =>
    mul_nonneg (sq_nonneg _) (density_pos z).le

private lemma DGran_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ DGran m x := by
  unfold DGran
  apply sum_nonneg
  intro j _
  apply intervalIntegral.integral_nonneg
  · rw [thr_succ]; linarith
  · intro z _
    exact mul_nonneg (sq_nonneg _) (density_pos z).le

/-! Section 5: Elementary bounds on `DGran` and `DOver` -/

private lemma integral_sq_sub_midpoint (a b : ℝ) :
    ∫ z in a..b, (z - (a + b) / 2) ^ 2 = (b - a) ^ 3 / 12 := by
  have hd : ∀ z ∈ uIcc a b,
      HasDerivAt (fun w : ℝ => (w - (a + b) / 2) ^ 3 / 3) ((z - (a + b) / 2) ^ 2) z := by
    intro z _
    refine ((((hasDerivAt_id z).sub_const ((a + b) / 2)).pow 3).div_const 3).congr_deriv ?_
    simp only [id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun w : ℝ => (w - (a + b) / 2) ^ 2).intervalIntegrable a b)]
  ring

private lemma density_cell_bounds {a b M z : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (ha : -M ≤ a) (hb : b ≤ M) (hz : z ∈ Icc a b) :
    exp (-M * (b - a)) * density ((a + b) / 2) ≤ density z ∧
    density z ≤ exp (M * (b - a)) * density ((a + b) / 2) := by
  set y := (a + b) / 2 with hy_def
  have hy_abs : |y| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz_abs : |z| ≤ M := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hdiff_abs : |z - y| ≤ (b - a) / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsum_abs : |z + y| ≤ 2 * M := by
    calc
      |z + y| ≤ |z| + |y| := abs_add_le z y
      _ ≤ M + M := add_le_add hz_abs hy_abs
      _ = 2 * M := by ring
  have hsq_diff : |z ^ 2 / 2 - y ^ 2 / 2| ≤ M * (b - a) := by
    have hfac : z ^ 2 / 2 - y ^ 2 / 2 = (z - y) * (z + y) / 2 := by ring
    rw [hfac, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |z - y| * |z + y| / 2 ≤ ((b - a) / 2) * (2 * M) / 2 := by gcongr
      _ = M * (b - a) / 2 := by ring
      _ ≤ M * (b - a) := by nlinarith [sub_nonneg.mpr hab]
  have hle_exp := abs_le.mp hsq_diff
  rw [density_formula, density_formula]
  constructor
  · calc
      exp (-M * (b - a)) * ((1 / √(2 * π)) * exp (-(y ^ 2) / 2))
          = (1 / √(2 * π)) * exp (-M * (b - a) + -(y ^ 2) / 2) := by
            rw [Real.exp_add]; ring
      _ ≤ (1 / √(2 * π)) * exp (-(z ^ 2) / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            linarith [hle_exp.2]
  · calc
      (1 / √(2 * π)) * exp (-(z ^ 2) / 2)
          ≤ (1 / √(2 * π)) * exp (M * (b - a) + -(y ^ 2) / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            linarith [hle_exp.1]
      _ = exp (M * (b - a)) * ((1 / √(2 * π)) * exp (-(y ^ 2) / 2)) := by
            rw [Real.exp_add]; ring

private lemma cell_moment_bounds {a b M : ℝ} (hx : 0 < b - a) (hM : 0 ≤ M)
    (ha : -M ≤ a) (hb : b ≤ M) :
    exp (-2 * M * (b - a)) * ((b - a) ^ 2 / 12) * (∫ z in a..b, density z) ≤
      ∫ z in a..b, (z - (a + b) / 2) ^ 2 * density z ∧
    ∫ z in a..b, (z - (a + b) / 2) ^ 2 * density z ≤
      exp (2 * M * (b - a)) * ((b - a) ^ 2 / 12) * (∫ z in a..b, density z) := by
  have hab : a ≤ b := by linarith
  set y := (a + b) / 2
  set d := b - a
  have hint_d : IntervalIntegrable density volume a b := density_continuous.intervalIntegrable a b
  have hint_m : IntervalIntegrable (fun z => (z - y) ^ 2 * density z) volume a b :=
    (Continuous.mul (by fun_prop) density_continuous).intervalIntegrable a b
  have hmass_lo : exp (-M * d) * density y * d ≤ ∫ z in a..b, density z := by
    have hconst : (∫ _z in a..b, exp (-M * d) * density y) = exp (-M * d) * density y * d := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_d
      fun z hz => (density_cell_bounds hab hM ha hb hz).1
  have hmass_hi : (∫ z in a..b, density z) ≤ exp (M * d) * density y * d := by
    have hconst : (∫ _z in a..b, exp (M * d) * density y) = exp (M * d) * density y * d := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab hint_d intervalIntegrable_const
      fun z hz => (density_cell_bounds hab hM ha hb hz).2
  have hmom_lo : exp (-M * d) * density y * (d ^ 3 / 12) ≤
      ∫ z in a..b, (z - y) ^ 2 * density z := by
    have hconst : (∫ z in a..b, (z - y) ^ 2 * (exp (-M * d) * density y)) =
        exp (-M * d) * density y * (d ^ 3 / 12) := by
      rw [intervalIntegral.integral_mul_const, integral_sq_sub_midpoint]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous fun z : ℝ => (z - y) ^ 2 * (exp (-M * d) * density y)).intervalIntegrable a b)
      hint_m
      fun z hz => mul_le_mul_of_nonneg_left (density_cell_bounds hab hM ha hb hz).1 (sq_nonneg _)
  have hmom_hi : (∫ z in a..b, (z - y) ^ 2 * density z) ≤
      exp (M * d) * density y * (d ^ 3 / 12) := by
    have hconst : (∫ z in a..b, (z - y) ^ 2 * (exp (M * d) * density y)) =
        exp (M * d) * density y * (d ^ 3 / 12) := by
      rw [intervalIntegral.integral_mul_const, integral_sq_sub_midpoint]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hab hint_m
      ((by fun_prop : Continuous fun z : ℝ => (z - y) ^ 2 * (exp (M * d) * density y)).intervalIntegrable a b)
      fun z hz => mul_le_mul_of_nonneg_left (density_cell_bounds hab hM ha hb hz).2 (sq_nonneg _)
  have hexp_mul_lo : exp (-2 * M * d) * exp (M * d) = exp (-M * d) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_mul_hi : exp (2 * M * d) * exp (-M * d) = exp (M * d) := by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · calc
      exp (-2 * M * d) * (d ^ 2 / 12) * (∫ z in a..b, density z)
          ≤ exp (-2 * M * d) * (d ^ 2 / 12) * (exp (M * d) * density y * d) := by
            gcongr
      _ = (exp (-2 * M * d) * exp (M * d)) * density y * (d ^ 3 / 12) := by ring
      _ = exp (-M * d) * density y * (d ^ 3 / 12) := by rw [hexp_mul_lo]
      _ ≤ ∫ z in a..b, (z - y) ^ 2 * density z := hmom_lo
  · calc
      ∫ z in a..b, (z - y) ^ 2 * density z
          ≤ exp (M * d) * density y * (d ^ 3 / 12) := hmom_hi
      _ = (exp (2 * M * d) * exp (-M * d)) * density y * (d ^ 3 / 12) := by rw [hexp_mul_hi]
      _ = exp (2 * M * d) * (d ^ 2 / 12) * (exp (-M * d) * density y * d) := by ring
      _ ≤ exp (2 * M * d) * (d ^ 2 / 12) * (∫ z in a..b, density z) := by
            gcongr

private lemma DGran_le {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    DGran m x ≤ exp (2 * halfSpan m x * x) * (x ^ 2 / 12) := by
  have hm1 : 1 ≤ m := by omega
  have hT : 0 ≤ halfSpan m x := by
    unfold halfSpan
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith
  have hsum_le : DGran m x ≤
      ∑ j ∈ range (m - 1), exp (2 * halfSpan m x * x) * (x ^ 2 / 12) *
        (∫ z in (thr m x j)..(thr m x (j + 1)), density z) := by
    unfold DGran
    apply sum_le_sum
    intro j hj
    have hj' : j < m - 1 := mem_range.mp hj
    have hdiff : thr m x (j + 1) - thr m x j = x := by rw [thr_succ]; ring
    have hmid : (thr m x j + thr m x (j + 1)) / 2 = ctr m x (j + 1) := by
      rw [thr_succ, ctr_succ_eq_thr_add]; ring
    have ha : -halfSpan m x ≤ thr m x j := by
      rw [← thr_zero]
      exact mul_le_mul_of_nonneg_right (mOffset_mono m (Nat.zero_le j)) hx.le
    have hb : thr m x (j + 1) ≤ halfSpan m x := by
      rw [← thr_last hm1]
      exact mul_le_mul_of_nonneg_right (mOffset_mono m (by omega)) hx.le
    have hbnd := (cell_moment_bounds (by linarith : 0 < thr m x (j + 1) - thr m x j) hT ha hb).2
    rw [hdiff, hmid] at hbnd
    exact hbnd
  have htel : (∑ j ∈ range (m - 1), ∫ z in (thr m x j)..(thr m x (j + 1)), density z) =
      ∫ z in (-halfSpan m x)..(halfSpan m x), density z := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => density_continuous.intervalIntegrable _ _)]
    rw [thr_zero, thr_last hm1]
  have hmass : (∫ z in (-halfSpan m x)..(halfSpan m x), density z) ≤ 1 := by
    have h1 : (∫ z in (-halfSpan m x)..(halfSpan m x), density z) =
        cdf (halfSpan m x) - cdf (-halfSpan m x) := by
      rw [cdf_eq_integral, cdf_eq_integral]
      exact (intervalIntegral.integral_Iic_sub_Iic
        density_integrable.integrableOn density_integrable.integrableOn).symm
    have hle1 : cdf (halfSpan m x) ≤ 1 := by
      linarith [cdf_pos (-halfSpan m x), cdf_complement (halfSpan m x)]
    rw [h1]
    linarith [cdf_pos (-halfSpan m x)]
  calc
    DGran m x
        ≤ exp (2 * halfSpan m x * x) * (x ^ 2 / 12) *
          ∑ j ∈ range (m - 1), ∫ z in (thr m x j)..(thr m x (j + 1)), density z := by
          rw [mul_sum]
          exact hsum_le
    _ = exp (2 * halfSpan m x * x) * (x ^ 2 / 12) *
          ∫ z in (-halfSpan m x)..(halfSpan m x), density z := by rw [htel]
    _ ≤ exp (2 * halfSpan m x * x) * (x ^ 2 / 12) * 1 := by
          gcongr
    _ = exp (2 * halfSpan m x * x) * (x ^ 2 / 12) := mul_one _

private lemma DGran_ge_of_span {m : ℕ} (hm : 2 ≤ m) {x A : ℝ} (hx : 0 < x) (hA : 0 < A)
    (hT : A + x ≤ halfSpan m x) :
    exp (-2 * (A + x) * x) * (x ^ 2 / 12) * (2 * cdf A - 1) ≤ DGran m x := by
  have hu_pos : 1 ≤ ((m : ℝ) - 1) / 2 - A / x := by
    unfold halfSpan at hT
    have h1 : A / x + 1 ≤ ((m : ℝ) - 1) / 2 := by
      rw [← mul_le_mul_iff_left₀ hx]
      have hmul : (A / x + 1) * x = A + x := by field_simp [hx.ne']
      linarith
    linarith
  let u := ((m : ℝ) - 1) / 2 - A / x
  let v := ((m : ℝ) - 1) / 2 + A / x
  let a := Nat.floor u
  let b := Nat.ceil v
  have ha_le : (a : ℝ) ≤ u := Nat.floor_le (by dsimp only [u]; linarith)
  have ha_gt : u - 1 < (a : ℝ) := by
    have := Nat.lt_floor_add_one u
    linarith
  have hv_le : v ≤ (m - 2 : ℕ) := by
    have h2 : (m - 2 : ℕ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub hm]; norm_num
    rw [h2]
    dsimp only [v]
    linarith
  have hb_le : b ≤ m - 1 := by
    have : b ≤ m - 2 := Nat.ceil_le.mpr hv_le
    omega
  have hb_ge : v ≤ (b : ℝ) := Nat.le_ceil v
  have hb_lt : (b : ℝ) < v + 1 := Nat.ceil_lt_add_one (by
    dsimp only [v]
    have : 0 < A / x := div_pos hA hx
    linarith)
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ (b : ℝ) := by
      have : 0 < A / x := div_pos hA hx
      dsimp only [u] at ha_le
      dsimp only [v] at hb_ge
      linarith
    exact_mod_cast this
  dsimp only [u] at ha_le ha_gt
  dsimp only [v] at hb_ge hb_lt
  have hsub : Finset.Ico a b ⊆ Finset.range (m - 1) := by
    intro j hj
    simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
    omega
  have hta_le : thr m x a ≤ -A := by
    unfold thr mOffset
    have : ((a : ℝ) - ((m : ℝ) - 1) / 2) ≤ -(A / x) := by linarith
    calc
      ((a : ℝ) - ((m : ℝ) - 1) / 2) * x ≤ -(A / x) * x := by gcongr
      _ = -A := by field_simp [hx.ne']
  have hta_ge : -(A + x) ≤ thr m x a := by
    unfold thr mOffset
    have : -(A / x) - 1 < ((a : ℝ) - ((m : ℝ) - 1) / 2) := by linarith
    have hmul : (-(A / x) - 1) * x < ((a : ℝ) - ((m : ℝ) - 1) / 2) * x := by gcongr
    have heq : (-(A / x) - 1) * x = -(A + x) := by field_simp [hx.ne']; ring
    linarith
  have htb_ge : A ≤ thr m x b := by
    unfold thr mOffset
    have : A / x ≤ (b : ℝ) - ((m : ℝ) - 1) / 2 := by linarith
    calc
      A = (A / x) * x := by field_simp [hx.ne']
      _ ≤ ((b : ℝ) - ((m : ℝ) - 1) / 2) * x := by gcongr
  have htb_le : thr m x b ≤ A + x := by
    unfold thr mOffset
    have : (b : ℝ) - ((m : ℝ) - 1) / 2 < A / x + 1 := by linarith
    have hmul : ((b : ℝ) - ((m : ℝ) - 1) / 2) * x < (A / x + 1) * x := by gcongr
    have heq : (A / x + 1) * x = A + x := by field_simp [hx.ne']
    linarith
  have hstep1 : (∑ j ∈ Finset.Ico a b, ∫ z in (thr m x j)..(thr m x (j + 1)),
      (z - ctr m x (j + 1)) ^ 2 * density z) ≤ DGran m x := by
    unfold DGran
    exact sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
      intervalIntegral.integral_nonneg (by rw [thr_succ]; linarith) fun z _ =>
        mul_nonneg (sq_nonneg _) (density_pos z).le
  have hstep2 : (∑ j ∈ Finset.Ico a b, exp (-2 * (A + x) * x) * (x ^ 2 / 12) *
      (∫ z in (thr m x j)..(thr m x (j + 1)), density z)) ≤
      ∑ j ∈ Finset.Ico a b, ∫ z in (thr m x j)..(thr m x (j + 1)),
        (z - ctr m x (j + 1)) ^ 2 * density z := by
    apply sum_le_sum
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have hdiff : thr m x (j + 1) - thr m x j = x := by rw [thr_succ]; ring
    have hmid : (thr m x j + thr m x (j + 1)) / 2 = ctr m x (j + 1) := by
      rw [thr_succ, ctr_succ_eq_thr_add]; ring
    have hlo : -(A + x) ≤ thr m x j :=
      le_trans hta_ge (mul_le_mul_of_nonneg_right (mOffset_mono m hj.1) hx.le)
    have hhi : thr m x (j + 1) ≤ A + x :=
      le_trans (mul_le_mul_of_nonneg_right (mOffset_mono m (by omega)) hx.le) htb_le
    have hbnd := (cell_moment_bounds (by linarith : 0 < thr m x (j + 1) - thr m x j)
      (by linarith) hlo hhi).1
    rw [hdiff, hmid] at hbnd
    exact hbnd
  have htel : (∑ j ∈ Finset.Ico a b, ∫ z in (thr m x j)..(thr m x (j + 1)), density z) =
      ∫ z in (thr m x a)..(thr m x b), density z := by
    have hbij : (∑ j ∈ Finset.Ico a b, ∫ z in (thr m x j)..(thr m x (j + 1)), density z) =
        ∑ k ∈ Finset.range (b - a), ∫ z in (thr m x (a + k))..(thr m x (a + (k + 1))), density z := by
      refine Finset.sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨a + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have h1 : a + (j - a) = j := by omega
        have h2 : a + (j - a + 1) = j + 1 := by omega
        rw [h1, h2]
    rw [hbij, intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => density_continuous.intervalIntegrable _ _)]
    simp [Nat.add_sub_of_le hab]
  have hmass : 2 * cdf A - 1 ≤ ∫ z in (thr m x a)..(thr m x b), density z := by
    have h1 : (∫ z in (thr m x a)..(thr m x b), density z) = cdf (thr m x b) - cdf (thr m x a) := by
      rw [cdf_eq_integral, cdf_eq_integral]
      exact (intervalIntegral.integral_Iic_sub_Iic
        density_integrable.integrableOn density_integrable.integrableOn).symm
    have hmono : Monotone OMA.S_mo_335204_c3.cdf := by
      intro s t hst
      rw [cdf_eq_integral, cdf_eq_integral]
      exact setIntegral_mono_set density_integrable.integrableOn
        (Eventually.of_forall fun z => (density_pos z).le)
        (Eventually.of_forall fun z hz => le_trans hz hst)
    rw [h1]
    have hca : cdf (thr m x a) ≤ cdf (-A) := hmono hta_le
    have hcb : cdf A ≤ cdf (thr m x b) := hmono htb_ge
    linarith [cdf_complement A]
  calc
    exp (-2 * (A + x) * x) * (x ^ 2 / 12) * (2 * cdf A - 1)
        ≤ exp (-2 * (A + x) * x) * (x ^ 2 / 12) * ∫ z in (thr m x a)..(thr m x b), density z := by
          gcongr
    _ = ∑ j ∈ Finset.Ico a b, exp (-2 * (A + x) * x) * (x ^ 2 / 12) *
          (∫ z in (thr m x j)..(thr m x (j + 1)), density z) := by
          rw [← htel, mul_sum]
    _ ≤ DGran m x := le_trans hstep2 hstep1

private lemma D_ge_of_large_x {m : ℕ} (hm : 2 ≤ m) {δ₀ x : ℝ} (hδ : 0 < δ₀) (hx : δ₀ ≤ x) :
    (δ₀ / 4) ^ 2 * (δ₀ / 4) * density (δ₀ / 2) ≤ D m x := by
  have hxpos : 0 < x := lt_of_lt_of_le hδ hx
  rw [D_eq_DOver_add_DGran hm]
  have hle : DGran m x ≤ DOver m x + DGran m x := le_add_of_nonneg_left (DOver_nonneg m x)
  refine le_trans ?_ hle
  unfold DGran
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    have hmem : k - 1 ∈ range (m - 1) := mem_range.mpr (by omega)
    have hsingle : (∫ z in (thr m x (k - 1))..(thr m x (k - 1 + 1)),
        (z - ctr m x (k - 1 + 1)) ^ 2 * density z) ≤
        ∑ j ∈ range (m - 1), ∫ z in (thr m x j)..(thr m x (j + 1)),
          (z - ctr m x (j + 1)) ^ 2 * density z :=
      single_le_sum (f := fun j => ∫ z in (thr m x j)..(thr m x (j + 1)),
          (z - ctr m x (j + 1)) ^ 2 * density z)
        (fun j _ => intervalIntegral.integral_nonneg (by rw [thr_succ]; linarith)
          fun z _ => mul_nonneg (sq_nonneg _) (density_pos z).le) hmem
    refine le_trans ?_ hsingle
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq]
    have ht1 : thr m x (k - 1) = -(x / 2) := by
      unfold thr mOffset
      rw [hk, Nat.cast_sub hk1]
      push_cast
      ring
    have ht2 : thr m x k = x / 2 := by
      unfold thr mOffset
      rw [hk]
      push_cast
      ring
    have hc : ctr m x k = 0 := by
      unfold ctr
      rw [hk]
      push_cast
      ring
    rw [ht1, ht2, hc]
    have hcont : Continuous (fun z : ℝ => (z - 0) ^ 2 * density z) :=
      Continuous.mul (by fun_prop) density_continuous
    have hsub1 : (∫ z in (δ₀ / 4)..(δ₀ / 2), (z - 0) ^ 2 * density z) ≤
        ∫ z in (-(x / 2))..(x / 2), (z - 0) ^ 2 * density z := by
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (-(x / 2)) (δ₀ / 4))
        (hcont.intervalIntegrable (μ := volume) (δ₀ / 4) (x / 2))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (δ₀ / 4) (δ₀ / 2))
        (hcont.intervalIntegrable (μ := volume) (δ₀ / 2) (x / 2))
      have hnn1 : 0 ≤ ∫ z in (-(x / 2))..(δ₀ / 4), (z - 0) ^ 2 * density z :=
        intervalIntegral.integral_nonneg (by linarith) fun z _ => mul_nonneg (sq_nonneg _) (density_pos z).le
      have hnn2 : 0 ≤ ∫ z in (δ₀ / 2)..(x / 2), (z - 0) ^ 2 * density z :=
        intervalIntegral.integral_nonneg (by linarith) fun z _ => mul_nonneg (sq_nonneg _) (density_pos z).le
      linarith
    have hsub2 : (δ₀ / 4) ^ 2 * (δ₀ / 4) * density (δ₀ / 2) ≤
        ∫ z in (δ₀ / 4)..(δ₀ / 2), (z - 0) ^ 2 * density z := by
      have hconst : (∫ _z in (δ₀ / 4)..(δ₀ / 2), (δ₀ / 4) ^ 2 * density (δ₀ / 2)) =
          (δ₀ / 4) ^ 2 * (δ₀ / 4) * density (δ₀ / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((Continuous.mul (by fun_prop) density_continuous).intervalIntegrable _ _) fun z hz => ?_
      have hsq : (δ₀ / 4) ^ 2 ≤ (z - 0) ^ 2 := by nlinarith [hz.1]
      have hd : density (δ₀ / 2) ≤ density z := density_anti_nonneg (by linarith [hz.1]) hz.2
      exact mul_le_mul hsq hd (density_pos _).le (sq_nonneg _)
    exact le_trans hsub2 hsub1
  · have hk1 : 1 ≤ k := by omega
    have hmem : k ∈ range (m - 1) := mem_range.mpr (by omega)
    have hsingle : (∫ z in (thr m x k)..(thr m x (k + 1)),
        (z - ctr m x (k + 1)) ^ 2 * density z) ≤
        ∑ j ∈ range (m - 1), ∫ z in (thr m x j)..(thr m x (j + 1)),
          (z - ctr m x (j + 1)) ^ 2 * density z :=
      single_le_sum (f := fun j => ∫ z in (thr m x j)..(thr m x (j + 1)),
          (z - ctr m x (j + 1)) ^ 2 * density z)
        (fun j _ => intervalIntegral.integral_nonneg (by rw [thr_succ]; linarith)
          fun z _ => mul_nonneg (sq_nonneg _) (density_pos z).le) hmem
    refine le_trans ?_ hsingle
    have ht1 : thr m x k = 0 := by
      unfold thr mOffset
      rw [hk]
      push_cast
      ring
    have ht2 : thr m x (k + 1) = x := by
      rw [thr_succ, ht1, zero_add]
    have hc : ctr m x (k + 1) = x / 2 := by
      rw [ctr_succ_eq_thr_add, ht1, zero_add]
    rw [ht1, ht2, hc]
    have hcont : Continuous (fun z : ℝ => (z - x / 2) ^ 2 * density z) :=
      Continuous.mul (by fun_prop) density_continuous
    have hsub1 : (∫ z in (0 : ℝ)..(δ₀ / 4), (z - x / 2) ^ 2 * density z) ≤
        ∫ z in (0 : ℝ)..x, (z - x / 2) ^ 2 * density z := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 (δ₀ / 4))
        (hcont.intervalIntegrable (μ := volume) (δ₀ / 4) x)
      have hnn : 0 ≤ ∫ z in (δ₀ / 4)..x, (z - x / 2) ^ 2 * density z :=
        intervalIntegral.integral_nonneg (by linarith) fun z _ => mul_nonneg (sq_nonneg _) (density_pos z).le
      linarith
    have hsub2 : (δ₀ / 4) ^ 2 * (δ₀ / 4) * density (δ₀ / 2) ≤
        ∫ z in (0 : ℝ)..(δ₀ / 4), (z - x / 2) ^ 2 * density z := by
      have hconst : (∫ _z in (0 : ℝ)..(δ₀ / 4), (δ₀ / 4) ^ 2 * density (δ₀ / 2)) =
          (δ₀ / 4) ^ 2 * (δ₀ / 4) * density (δ₀ / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((Continuous.mul (by fun_prop) density_continuous).intervalIntegrable _ _) fun z hz => ?_
      have hsq : (δ₀ / 4) ^ 2 ≤ (z - x / 2) ^ 2 := by nlinarith [hz.2]
      have hd : density (δ₀ / 2) ≤ density z := density_anti_nonneg hz.1 (by linarith [hz.2])
      exact mul_le_mul hsq hd (density_pos _).le (sq_nonneg _)
    exact le_trans hsub2 hsub1

private lemma integral_Ioi_sq_mul_exp_neg {T : ℝ} (hT : 0 < T) :
    ∫ z in Ioi T, (z - T) ^ 2 * exp (-T * (z - T)) = 2 / T ^ 3 := by
  let g : ℝ → ℝ := fun z =>
    -((z - T) ^ 2 / T + 2 * (z - T) / T ^ 2 + 2 / T ^ 3) * exp (-T * (z - T))
  have hderiv : ∀ z ∈ Ici T, HasDerivAt g ((z - T) ^ 2 * exp (-T * (z - T))) z := by
    intro z _
    have h1 : HasDerivAt (fun w : ℝ => -((w - T) ^ 2 / T + 2 * (w - T) / T ^ 2 + 2 / T ^ 3))
        (-(2 * (z - T) / T + 2 / T ^ 2)) z := by
      have ha := (((hasDerivAt_id z).sub_const T).pow 2).div_const T
      have hb := (((hasDerivAt_id z).sub_const T).const_mul 2).div_const (T ^ 2)
      refine ((ha.add hb).add_const (2 / T ^ 3)).neg.congr_deriv ?_
      simp only [id_eq]
      ring
    have h2 : HasDerivAt (fun w : ℝ => exp (-T * (w - T))) (-T * exp (-T * (z - T))) z := by
      have hc := (((hasDerivAt_id z).sub_const T).const_mul (-T)).exp
      refine hc.congr_deriv ?_
      simp only [id_eq]
      ring
    refine (h1.mul h2).congr_deriv ?_
    set E := exp (-T * (z - T))
    have hpoly : -(2 * (z - T) / T + 2 / T ^ 2) +
        -((z - T) ^ 2 / T + 2 * (z - T) / T ^ 2 + 2 / T ^ 3) * (-T) = (z - T) ^ 2 := by
      field_simp [hT.ne']
      ring
    calc
      -(2 * (z - T) / T + 2 / T ^ 2) * E +
          -((z - T) ^ 2 / T + 2 * (z - T) / T ^ 2 + 2 / T ^ 3) * (-T * E)
          = (-(2 * (z - T) / T + 2 / T ^ 2) +
              -((z - T) ^ 2 / T + 2 * (z - T) / T ^ 2 + 2 / T ^ 3) * (-T)) * E := by ring
      _ = (z - T) ^ 2 * E := by rw [hpoly]
  have hlim : Tendsto g atTop (nhds 0) := by
    have hshift : Tendsto (fun z : ℝ => T * (z - T)) atTop atTop := by
      have hsub : Tendsto (fun z : ℝ => z - T) atTop atTop := by
        simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -T))
      exact hsub.const_mul_atTop hT
    have hp2 : Tendsto (fun z : ℝ => (T * (z - T)) ^ 2 * exp (-(T * (z - T)))) atTop (nhds 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hshift
    have hp1 : Tendsto (fun z : ℝ => (T * (z - T)) ^ 1 * exp (-(T * (z - T)))) atTop (nhds 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hshift
    have hp0 : Tendsto (fun z : ℝ => (T * (z - T)) ^ 0 * exp (-(T * (z - T)))) atTop (nhds 0) :=
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hshift
    have hcomb : Tendsto (fun z : ℝ =>
        -(1 / T ^ 3) * ((T * (z - T)) ^ 2 * exp (-(T * (z - T)))) -
        (2 / T ^ 3) * ((T * (z - T)) ^ 1 * exp (-(T * (z - T)))) -
        (2 / T ^ 3) * ((T * (z - T)) ^ 0 * exp (-(T * (z - T))))) atTop (nhds 0) := by
      have ha := hp2.const_mul (-(1 / T ^ 3))
      have hb := hp1.const_mul (2 / T ^ 3)
      have hc := hp0.const_mul (2 / T ^ 3)
      have hab := (ha.sub hb).sub hc
      simpa only [mul_zero, sub_zero] using hab
    refine hcomb.congr fun z => ?_
    dsimp only [g]
    rw [show -(T * (z - T)) = -T * (z - T) by ring]
    set E := exp (-T * (z - T))
    have hpoly : -(1 / T ^ 3) * (T * (z - T)) ^ 2 - (2 / T ^ 3) * (T * (z - T)) ^ 1 -
        (2 / T ^ 3) * (T * (z - T)) ^ 0 =
        -((z - T) ^ 2 / T + 2 * (z - T) / T ^ 2 + 2 / T ^ 3) := by
      field_simp [hT.ne']
      ring
    calc
      -(1 / T ^ 3) * ((T * (z - T)) ^ 2 * E) - (2 / T ^ 3) * ((T * (z - T)) ^ 1 * E) -
          (2 / T ^ 3) * ((T * (z - T)) ^ 0 * E)
          = (-(1 / T ^ 3) * (T * (z - T)) ^ 2 - (2 / T ^ 3) * (T * (z - T)) ^ 1 -
              (2 / T ^ 3) * (T * (z - T)) ^ 0) * E := by ring
      _ = -((z - T) ^ 2 / T + 2 * (z - T) / T ^ 2 + 2 / T ^ 3) * E := by rw [hpoly]
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun z _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hlim
  rw [h]
  dsimp only [g]
  simp [sub_self]

private lemma DOver_le {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    DOver m x ≤ 4 * density (halfSpan m x) / (halfSpan m x) ^ 3 +
      x ^ 2 * density (halfSpan m x) / (2 * halfSpan m x) := by
  set T := halfSpan m x
  have hT : 0 < T := by
    unfold T halfSpan
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    nlinarith
  have hpt : ∀ z ∈ Ioi T,
      (z - (T + x / 2)) ^ 2 * density z ≤
      density T * ((z - T) ^ 2 * exp (-T * (z - T))) + (x / 2) ^ 2 * density z := by
    intro z hz
    have hzT : T ≤ z := (Set.mem_Ioi.mp hz).le
    have hsq : (z - (T + x / 2)) ^ 2 ≤ (z - T) ^ 2 + (x / 2) ^ 2 := by
      nlinarith
    have hd : density z ≤ density T * exp (-T * (z - T)) := by
      rw [density_formula, density_formula, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (z - T)]
    have h1 : (z - T) ^ 2 * density z ≤ density T * ((z - T) ^ 2 * exp (-T * (z - T))) := by
      calc
        (z - T) ^ 2 * density z ≤ (z - T) ^ 2 * (density T * exp (-T * (z - T))) :=
          mul_le_mul_of_nonneg_left hd (sq_nonneg _)
        _ = density T * ((z - T) ^ 2 * exp (-T * (z - T))) := by ring
    calc
      (z - (T + x / 2)) ^ 2 * density z
          ≤ ((z - T) ^ 2 + (x / 2) ^ 2) * density z :=
            mul_le_mul_of_nonneg_right hsq (density_pos z).le
      _ = (z - T) ^ 2 * density z + (x / 2) ^ 2 * density z := by ring
      _ ≤ density T * ((z - T) ^ 2 * exp (-T * (z - T))) + (x / 2) ^ 2 * density z := by linarith
  have hint_exp : IntegrableOn (fun z => (z - T) ^ 2 * exp (-T * (z - T))) (Ioi T) := by
    have hdom : IntegrableOn (fun z => (16 / T ^ 2) * exp (-(T / 2) * (z - T))) (Ioi T) := by
      have h1 : IntegrableOn (fun z => exp (-(T / 2) * z)) (Ioi T) :=
        integrableOn_exp_mul_Ioi (by linarith) T
      have heq : (fun z => (16 / T ^ 2) * exp (-(T / 2) * (z - T))) =
          fun z => ((16 / T ^ 2) * exp (T ^ 2 / 2)) * exp (-(T / 2) * z) := by
        funext z
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [heq]
      exact h1.const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hpos : 0 ≤ T * (z - T) / 4 := by nlinarith [(Set.mem_Ioi.mp hz).le]
    have hexp : T * (z - T) / 4 ≤ exp (T * (z - T) / 4) := by
      linarith [Real.add_one_le_exp (T * (z - T) / 4)]
    have hsq : (T * (z - T) / 4) ^ 2 ≤ exp (T * (z - T) / 2) := by
      have h2 := mul_self_le_mul_self hpos hexp
      rw [← Real.exp_add] at h2
      have he : T * (z - T) / 4 + T * (z - T) / 4 = T * (z - T) / 2 := by ring
      rw [he] at h2
      simpa [sq] using h2
    have hmul : (z - T) ^ 2 ≤ (16 / T ^ 2) * exp (T * (z - T) / 2) := by
      have : (T ^ 2 / 16) * (z - T) ^ 2 ≤ exp (T * (z - T) / 2) := by
        convert hsq using 1
        ring
      have h16 : (0 : ℝ) < 16 / T ^ 2 := by positivity
      have hle := mul_le_mul_of_nonneg_left this h16.le
      have hsimp : (16 / T ^ 2) * ((T ^ 2 / 16) * (z - T) ^ 2) = (z - T) ^ 2 := by
        field_simp [hT.ne']
      linarith
    have hcomb : exp (T * (z - T) / 2) * exp (-T * (z - T)) = exp (-(T / 2) * (z - T)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (z - T) ^ 2 * exp (-T * (z - T))
          ≤ (16 / T ^ 2) * exp (T * (z - T) / 2) * exp (-T * (z - T)) := by gcongr
      _ = (16 / T ^ 2) * (exp (T * (z - T) / 2) * exp (-T * (z - T))) := by ring
      _ = (16 / T ^ 2) * exp (-(T / 2) * (z - T)) := by rw [hcomb]
  have hint_rhs : IntegrableOn
      (fun z => density T * ((z - T) ^ 2 * exp (-T * (z - T))) + (x / 2) ^ 2 * density z)
      (Ioi T) :=
    (hint_exp.const_mul (density T)).add (density_integrable.integrableOn.const_mul _)
  have hint_lhs : IntegrableOn (fun z => (z - (T + x / 2)) ^ 2 * density z) (Ioi T) :=
    (integrable_sq_sub_mul_density (T + x / 2)).integrableOn
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hpt
  rw [integral_add (hint_exp.const_mul _) (density_integrable.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, integral_Ioi_sq_mul_exp_neg hT] at hmono
  have htail : (∫ z in Ioi T, density z) ≤ density T / T := by
    have h1 : (∫ z in Ioi T, density z) = 1 - cdf T := by
      have hc := cdf_complement T
      have href : (∫ z in Iic (-T), density z) = ∫ z in Ioi T, density z := by
        simpa only [density_even, neg_neg] using integral_comp_neg_Iic (-T) density
      rw [← href, ← cdf_eq_integral, hc]
    rw [h1]
    exact one_sub_cdf_le T hT
  unfold DOver
  change 2 * ∫ z in Ioi T, (z - (T + x / 2)) ^ 2 * density z ≤
    4 * density T / T ^ 3 + x ^ 2 * density T / (2 * T)
  have hmul2 : 2 * (density T * (2 / T ^ 3) + (x / 2) ^ 2 * (density T / T)) =
      4 * density T / T ^ 3 + x ^ 2 * density T / (2 * T) := by ring
  nlinarith [sq_nonneg (x / 2)]

private lemma DOver_ge_of_small_x {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 / 2) * density (halfSpan m x + 2) ≤ DOver m x := by
  set T := halfSpan m x
  have hT : 0 ≤ T := by
    unfold T halfSpan
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  have hint_all : IntegrableOn (fun z => (z - (T + x / 2)) ^ 2 * density z) (Ioi T) :=
    (integrable_sq_sub_mul_density (T + x / 2)).integrableOn
  have hsub : Set.Ioc (T + 1) (T + 2) ⊆ Set.Ioi T := by
    intro z hz
    simp only [Set.mem_Ioc, Set.mem_Ioi] at hz ⊢
    linarith
  have hmono1 : (∫ z in Set.Ioc (T + 1) (T + 2), (z - (T + x / 2)) ^ 2 * density z) ≤
      ∫ z in Set.Ioi T, (z - (T + x / 2)) ^ 2 * density z :=
    setIntegral_mono_set hint_all
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (density_pos z).le)
      (Eventually.of_forall hsub)
  have hmono2 : (1 / 4) * density (T + 2) ≤
      ∫ z in Set.Ioc (T + 1) (T + 2), (z - (T + x / 2)) ^ 2 * density z := by
    rw [← intervalIntegral.integral_of_le (by linarith : T + 1 ≤ T + 2)]
    have hconst : (∫ _z in (T + 1)..(T + 2), (1 / 4 : ℝ) * density (T + 2)) =
        (1 / 4) * density (T + 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((Continuous.mul (by fun_prop) density_continuous).intervalIntegrable _ _) fun z hz => ?_
    have hsq : (1 / 4 : ℝ) ≤ (z - (T + x / 2)) ^ 2 := by
      have : (1 / 2 : ℝ) ≤ z - (T + x / 2) := by linarith [hz.1]
      nlinarith
    have hd : density (T + 2) ≤ density z := density_anti_nonneg (by linarith [hz.1]) hz.2
    exact mul_le_mul hsq hd (density_pos _).le (sq_nonneg _)
  unfold DOver
  change (1 / 2) * density (T + 2) ≤ 2 * ∫ z in Ioi T, (z - (T + x / 2)) ^ 2 * density z
  linarith

/-! Section 6: Exact asymptotics and power-law refutation -/

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_sqrt_log_nat_atTop : Tendsto (fun n : ℕ => √(log (n : ℝ))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_log_div_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => log (n : ℝ) / (n : ℝ) ^ r) atTop (nhds 0) :=
  ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_rpow_div_rpow_zero (p : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => log (n : ℝ) ^ p / (n : ℝ) ^ s) atTop (nhds 0) :=
  ((isLittleO_log_rpow_rpow_atTop p hs).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma eventually_min_D_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 < d →
      (∀ x : ℝ, 0 < x → D (n - 1) d ≤ D (n - 1) x) →
      D (n - 1) d ≤ (1 + ε) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by
  let δ := min 1 (ε / 10)
  have hδ_pos : 0 < δ := lt_min one_pos (by linarith)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ ε / 10 := min_le_right _ _
  have hcoeff : (1 + δ / 2) ^ 2 < 1 + ε / 2 := by
    have : (1 + δ / 2) ^ 2 = 1 + δ + δ ^ 2 / 4 := by ring
    nlinarith
  have hratio_lim : Tendsto (fun n : ℕ =>
      exp (4 * (2 + δ) ^ 2 * log (n : ℝ) / ((n : ℝ) - 2)) *
        ((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (1 + δ / 2) ^ 2)
      atTop (nhds ((1 + δ / 2) ^ 2)) := by
    have hlog_div : Tendsto (fun n : ℕ => log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa using tendsto_log_div_rpow_zero one_pos
    have hfrac : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 2)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 2 / (n : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      have hinv : Tendsto (fun n : ℕ => (1 - 2 / (n : ℝ))⁻¹) atTop (nhds 1) := by
        simpa using h1.inv₀ one_ne_zero
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn2 : (n : ℝ) - 2 ≠ 0 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hn0, hn2]
    have hexp_arg : Tendsto (fun n : ℕ => 4 * (2 + δ) ^ 2 * log (n : ℝ) / ((n : ℝ) - 2))
        atTop (nhds 0) := by
      have hprod : Tendsto (fun n : ℕ =>
          4 * (2 + δ) ^ 2 * (log (n : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 2)))
          atTop (nhds 0) := by
        simpa using ((hlog_div.const_mul (4 * (2 + δ) ^ 2)).mul hfrac)
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn2 : (n : ℝ) - 2 ≠ 0 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hn0, hn2]
    have hexp : Tendsto (fun n : ℕ => exp (4 * (2 + δ) ^ 2 * log (n : ℝ) / ((n : ℝ) - 2)))
        atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hexp_arg
    have hsq : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) - 2)) ^ 2) atTop (nhds 1) := by
      simpa using hfrac.pow 2
    simpa using (hexp.mul hsq).mul_const ((1 + δ / 2) ^ 2)
  have hev_gran : ∀ᶠ n : ℕ in atTop,
      exp (4 * (2 + δ) ^ 2 * log (n : ℝ) / ((n : ℝ) - 2)) *
        ((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (1 + δ / 2) ^ 2 < 1 + ε / 2 :=
    hratio_lim.eventually (gt_mem_nhds hcoeff)
  have hev_log : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ log (n : ℝ) :=
    tendsto_log_nat_atTop.eventually (eventually_ge_atTop 4)
  have hev_over : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (log (n : ℝ)) < ε / 20 := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / log (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    exact h0.eventually (gt_mem_nhds (by linarith))
  have hev_x : ∀ᶠ n : ℕ in atTop, 6 * √(log (n : ℝ)) / ((n : ℝ) - 2) ≤ 1 := by
    have h0 : Tendsto (fun n : ℕ => 6 * (log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      have := tendsto_log_div_rpow_zero one_pos
      simpa using this.const_mul 6
    filter_upwards [eventually_ge_atTop 10, h0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn hlt
    have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_ge : 1 ≤ log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hnR
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) this
    have hsqrt_le : √(log (n : ℝ)) ≤ log (n : ℝ) := by
      have hsq : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg (log (n : ℝ))]
    have hn2 : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
    rw [div_le_one (by linarith)]
    have h1 : 6 * log (n : ℝ) ≤ (n : ℝ) / 2 := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))).mp (by linarith : log (n : ℝ) / (n : ℝ) < 1 / 12)
      linarith
    linarith
  filter_upwards [eventually_ge_atTop 10, hev_gran, hev_log, hev_over, hev_x]
    with n hn hgran hlog hover hx_small d _ hdmin
  have hm : 2 ≤ n - 1 := by omega
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < log (n : ℝ) := by linarith
  have hsqrt_pos : 0 < √(log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  let T : ℝ := (2 + δ) * √(log (n : ℝ))
  let x : ℝ := 2 * T / ((n : ℝ) - 2)
  have hT_pos : 0 < T := mul_pos (by linarith) hsqrt_pos
  have hT_ge1 : 1 ≤ T := by
    have hsq1 : (2 : ℝ) ≤ √(log (n : ℝ)) := by
      rw [show (2 : ℝ) = √4 by norm_num]
      exact Real.sqrt_le_sqrt hlog
    nlinarith
  have hx_pos : 0 < x := div_pos (by linarith) hn2_pos
  have hspan : halfSpan (n - 1) x = T := by
    unfold halfSpan
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp only [x]
    field_simp [hn2_pos.ne']
    ring
  have hD_le : D (n - 1) d ≤ DOver (n - 1) x + DGran (n - 1) x := by
    rw [← D_eq_DOver_add_DGran hm]
    exact hdmin x hx_pos
  have hgran_bnd : DGran (n - 1) x ≤ (1 + ε / 2) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by
    have h1 := DGran_le hm hx_pos
    rw [hspan] at h1
    have h2Tx : 2 * T * x = 4 * (2 + δ) ^ 2 * log (n : ℝ) / ((n : ℝ) - 2) := by
      dsimp only [x, T]
      have hsq : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt hlog_pos.le
      field_simp [hn2_pos.ne']
      nlinarith
    have hx2 : x ^ 2 / 12 =
        ((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (1 + δ / 2) ^ 2 * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by
      dsimp only [x, T]
      have hsq : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt hlog_pos.le
      field_simp [hn2_pos.ne', (show (n : ℝ) ≠ 0 by linarith)]
      nlinarith
    rw [h2Tx, hx2] at h1
    calc
      DGran (n - 1) x
          ≤ exp (4 * (2 + δ) ^ 2 * log (n : ℝ) / ((n : ℝ) - 2)) *
            ((n : ℝ) / ((n : ℝ) - 2)) ^ 2 * (1 + δ / 2) ^ 2 *
            (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by linarith
      _ ≤ (1 + ε / 2) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by
            have hbase : 0 ≤ 4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2) := by positivity
            exact mul_le_mul_of_nonneg_right hgran.le hbase
  have hover_bnd : DOver (n - 1) x ≤ (ε / 2) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by
    have h1 := DOver_le hm hx_pos
    rw [hspan] at h1
    have hT2 : T ^ 2 / 2 ≥ 2 * log (n : ℝ) := by
      dsimp only [T]
      have hsq : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt hlog_pos.le
      have h4 : 4 ≤ (2 + δ) ^ 2 := by nlinarith only [hδ_pos]
      rw [mul_pow, hsq]
      nlinarith only [h4, hlog_pos]
    have hdens : density T ≤ 1 / (n : ℝ) ^ 2 := by
      rw [density_formula]
      have hpi : 1 ≤ √(2 * π) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hc : 1 / √(2 * π) ≤ 1 := div_le_one_of_le₀ hpi (by positivity)
      have hexp : exp (-(T ^ 2) / 2) ≤ 1 / (n : ℝ) ^ 2 := by
        have h2 : exp (-2 * log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
          rw [show -2 * log (n : ℝ) = -(2 * log (n : ℝ)) by ring, Real.exp_neg,
            show 2 * log (n : ℝ) = log ((n : ℝ) ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (by positivity), one_div]
        rw [← h2]
        apply Real.exp_le_exp.mpr
        linarith
      calc
        1 / √(2 * π) * exp (-(T ^ 2) / 2) ≤ 1 * (1 / (n : ℝ) ^ 2) := by gcongr
        _ = 1 / (n : ℝ) ^ 2 := one_mul _
    have hx_le1 : x ≤ 1 := by
      dsimp only [x, T]
      have hnum : 2 * ((2 + δ) * √(log (n : ℝ))) ≤ 6 * √(log (n : ℝ)) := by nlinarith
      calc
        2 * ((2 + δ) * √(log (n : ℝ))) / ((n : ℝ) - 2)
            ≤ 6 * √(log (n : ℝ)) / ((n : ℝ) - 2) := by gcongr
        _ ≤ 1 := hx_small
    have hx2_le1 : x ^ 2 ≤ 1 := by
      nlinarith only [hx_pos, hx_le1]
    have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT_ge1
    have hterm1 : 4 * density T / T ^ 3 ≤ 4 / (n : ℝ) ^ 2 := by
      have hdens_nn : 0 ≤ density T := (density_pos T).le
      calc
        4 * density T / T ^ 3 ≤ 4 * (1 / (n : ℝ) ^ 2) / 1 := by gcongr
        _ = 4 / (n : ℝ) ^ 2 := by ring
    have hterm2 : x ^ 2 * density T / (2 * T) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
      have hdens_nn : 0 ≤ density T := (density_pos T).le
      calc
        x ^ 2 * density T / (2 * T) ≤ 1 * (1 / (n : ℝ) ^ 2) / (2 * 1) := by gcongr
        _ = 1 / (2 * (n : ℝ) ^ 2) := by ring
    have hover_num : 5 / (n : ℝ) ^ 2 ≤ (ε / 2) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by
      have hlog_inv : 20 < ε * log (n : ℝ) := by
        rw [div_lt_iff₀ hlog_pos] at hover
        linarith
      have hpos_n2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have : 5 ≤ (ε / 2) * (4 * log (n : ℝ) / 3) := by linarith
      calc
        5 / (n : ℝ) ^ 2 ≤ ((ε / 2) * (4 * log (n : ℝ) / 3)) / (n : ℝ) ^ 2 := by gcongr
        _ = (ε / 2) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by ring
    have h45 : 4 / (n : ℝ) ^ 2 + 1 / (2 * (n : ℝ) ^ 2) ≤ 5 / (n : ℝ) ^ 2 := by
      have hpos_n2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have : (4 + 1 / 2 : ℝ) ≤ 5 := by norm_num
      calc
        4 / (n : ℝ) ^ 2 + 1 / (2 * (n : ℝ) ^ 2) = (4 + 1 / 2) / (n : ℝ) ^ 2 := by ring
        _ ≤ 5 / (n : ℝ) ^ 2 := by gcongr
    linarith only [h1, hterm1, hterm2, h45, hover_num]
  linarith only [hD_le, hgran_bnd, hover_bnd]

private lemma eventually_d_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 < d →
      (∀ x : ℝ, 0 < x → D (n - 1) d ≤ D (n - 1) x) →
      (1 - ε) * (4 * √(log (n : ℝ)) / (n : ℝ)) ≤ d := by
  have hev_upper := eventually_min_D_upper one_pos
  have hev_sqrt : ∀ᶠ n : ℕ in atTop, 2 ≤ ε * √(log (n : ℝ)) :=
    (tendsto_sqrt_log_nat_atTop.const_mul_atTop hε0).eventually (eventually_ge_atTop 2)
  have hev_d1 : ∀ᶠ n : ℕ in atTop, 4 * √(log (n : ℝ)) / (n : ℝ) ≤ 1 := by
    have h0 : Tendsto (fun n : ℕ => 4 * (log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_log_div_rpow_zero one_pos).const_mul 4
    filter_upwards [eventually_ge_atTop 10, h0.eventually (gt_mem_nhds one_pos)] with n hn hlt
    have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_ge : 1 ≤ log (n : ℝ) := by
      have : Real.exp 1 ≤ (n : ℝ) := le_trans (by linarith [Real.exp_one_lt_d9]) hnR
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) this
    have hsqrt_le : √(log (n : ℝ)) ≤ log (n : ℝ) := by
      have hsq : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt (by linarith)
      nlinarith [Real.sqrt_nonneg (log (n : ℝ))]
    calc
      4 * √(log (n : ℝ)) / (n : ℝ) ≤ 4 * (log (n : ℝ) / (n : ℝ)) := by
        rw [mul_div_assoc]; gcongr
      _ ≤ 1 := hlt.le
  have hev_rpow : ∀ᶠ n : ℕ in atTop,
      (8 / 3 : ℝ) * (2 * √(2 * π)) * (log (n : ℝ) / (n : ℝ) ^ ε) < 1 := by
    have h0 : Tendsto (fun n : ℕ => (8 / 3 : ℝ) * (2 * √(2 * π)) * (log (n : ℝ) / (n : ℝ) ^ ε))
        atTop (nhds 0) := by
      simpa using (tendsto_log_div_rpow_zero hε0).const_mul ((8 / 3 : ℝ) * (2 * √(2 * π)))
    exact h0.eventually (gt_mem_nhds one_pos)
  filter_upwards [eventually_ge_atTop 10, hev_upper, hev_sqrt, hev_d1, hev_rpow]
    with n hn hupper hsqrt hd1 hrpow d hd_pos hdmin
  by_contra hlt
  push Not at hlt
  have hm : 2 ≤ n - 1 := by omega
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < log (n : ℝ) := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < √(log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hd_le1 : d ≤ 1 := by
    have hpos4 : 0 ≤ 4 * √(log (n : ℝ)) / (n : ℝ) := by positivity
    have : (1 - ε) * (4 * √(log (n : ℝ)) / (n : ℝ)) ≤ 4 * √(log (n : ℝ)) / (n : ℝ) := by
      nlinarith only [hε0, hpos4]
    linarith
  have hT_le : halfSpan (n - 1) d ≤ (2 - 2 * ε) * √(log (n : ℝ)) := by
    unfold halfSpan
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hcoeff : ((n : ℝ) - 1 - 1) / 2 ≤ (n : ℝ) / 2 := by linarith
    have hmul1 : ((n : ℝ) - 1 - 1) / 2 * d ≤ (n : ℝ) / 2 * d :=
      mul_le_mul_of_nonneg_right hcoeff hd_pos.le
    have hmul2 : (n : ℝ) / 2 * d ≤ (n : ℝ) / 2 * ((1 - ε) * (4 * √(log (n : ℝ)) / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hlt.le (by linarith)
    have hsimp : (n : ℝ) / 2 * ((1 - ε) * (4 * √(log (n : ℝ)) / (n : ℝ))) =
        (2 - 2 * ε) * √(log (n : ℝ)) := by
      field_simp [(show (n : ℝ) ≠ 0 by linarith)]
      ring
    linarith
  have hT2_le : halfSpan (n - 1) d + 2 ≤ (2 - ε) * √(log (n : ℝ)) := by linarith
  have hT_nn : 0 ≤ halfSpan (n - 1) d := by
    unfold halfSpan
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    nlinarith
  have hD_lo : (1 / 2) * density ((2 - ε) * √(log (n : ℝ))) ≤ D (n - 1) d := by
    rw [D_eq_DOver_add_DGran hm]
    have h1 := DOver_ge_of_small_x hm hd_pos hd_le1
    have h2 := DGran_nonneg (n - 1) hd_pos.le
    have h3 : density ((2 - ε) * √(log (n : ℝ))) ≤ density (halfSpan (n - 1) d + 2) :=
      density_anti_nonneg (by linarith) hT2_le
    linarith
  have hexp_ge : (n : ℝ) ^ (-(2 - ε)) ≤ exp (-(((2 - ε) * √(log (n : ℝ))) ^ 2) / 2) := by
    have hsq : ((2 - ε) * √(log (n : ℝ))) ^ 2 / 2 ≤ (2 - ε) * log (n : ℝ) := by
      have hsq' : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt hlog_pos.le
      have hcoeff : (2 - ε) ^ 2 / 2 ≤ 2 - ε := by nlinarith
      calc
        ((2 - ε) * √(log (n : ℝ))) ^ 2 / 2 = ((2 - ε) ^ 2 / 2) * log (n : ℝ) := by
          rw [mul_pow, hsq']; ring
        _ ≤ (2 - ε) * log (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff hlog_pos.le
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
    apply Real.exp_le_exp.mpr
    linarith
  have hD_lo2 : (1 / (2 * √(2 * π))) * (n : ℝ) ^ (-(2 - ε)) ≤ D (n - 1) d := by
    calc
      (1 / (2 * √(2 * π))) * (n : ℝ) ^ (-(2 - ε))
          ≤ (1 / (2 * √(2 * π))) * exp (-(((2 - ε) * √(log (n : ℝ))) ^ 2) / 2) := by gcongr
      _ = (1 / 2) * density ((2 - ε) * √(log (n : ℝ))) := by
            rw [density_formula]; ring
      _ ≤ D (n - 1) d := hD_lo
  have hD_hi := hupper d hd_pos hdmin
  have hcombine : (1 / (2 * √(2 * π))) * (n : ℝ) ^ (-(2 - ε)) ≤
      (1 + 1) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := le_trans hD_lo2 hD_hi
  have hrpow_id : (n : ℝ) ^ (-(2 - ε)) * (n : ℝ) ^ 2 = (n : ℝ) ^ ε := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add (by linarith : (0 : ℝ) < (n : ℝ))]
    congr 1
    norm_num
  have hcontra : 1 ≤ (8 / 3 : ℝ) * (2 * √(2 * π)) * (log (n : ℝ) / (n : ℝ) ^ ε) := by
    have hmul : (n : ℝ) ^ (-(2 - ε)) * (n : ℝ) ^ 2 ≤
        (2 * √(2 * π)) * ((1 + 1) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2))) * (n : ℝ) ^ 2 := by
      have hpos : (0 : ℝ) < 2 * √(2 * π) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hcombine hpos.le
      have h2 : (2 * √(2 * π)) * (1 / (2 * √(2 * π)) * (n : ℝ) ^ (-(2 - ε))) = (n : ℝ) ^ (-(2 - ε)) := by
        field_simp [hpos.ne']
      rw [h2] at h1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [hrpow_id] at hmul
    have hsimp : (2 * √(2 * π)) * ((1 + 1) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2))) * (n : ℝ) ^ 2 =
        (8 / 3 : ℝ) * (2 * √(2 * π)) * log (n : ℝ) := by
      field_simp [(show (n : ℝ) ≠ 0 by linarith)]
      ring
    rw [hsimp] at hmul
    have hne : (0 : ℝ) < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) ε
    rw [mul_div_assoc', le_div_iff₀ hne]
    linarith
  linarith

private lemma eventually_D_gran_lower {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 < d →
      (∀ x : ℝ, 0 < x → D (n - 1) d ≤ D (n - 1) x) →
      (1 - η) ^ 2 * (d ^ 2 / 12) ≤ D (n - 1) d := by
  have hcdf_ev : ∀ᶠ A : ℝ in atTop, 1 - η / 2 < cdf A :=
    tendsto_cdf_atTop.eventually (lt_mem_nhds (by linarith : 1 - η / 2 < 1))
  rw [Filter.eventually_atTop] at hcdf_ev
  obtain ⟨A₀, hA₀⟩ := hcdf_ev
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hA_cdf : 1 - η ≤ 2 * cdf A - 1 := by
    have := hA₀ A (le_max_left _ _)
    linarith
  let δ₀ : ℝ := min 1 (η / (4 * (A + 1)))
  have hδ0_pos : 0 < δ₀ := lt_min one_pos (div_pos hη0 (by linarith))
  have hδ0_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ0_exp : 1 - η ≤ exp (-2 * (A + δ₀) * δ₀) := by
    have h1 : 2 * (A + δ₀) * δ₀ ≤ η := by
      have h2 : δ₀ ≤ η / (4 * (A + 1)) := min_le_right _ _
      have h3 : A + δ₀ ≤ A + 1 := by linarith
      have h4 : 2 * (A + δ₀) * δ₀ ≤ 2 * (A + 1) * (η / (4 * (A + 1))) := by gcongr
      have h5 : 2 * (A + 1) * (η / (4 * (A + 1))) = η / 2 := by
        field_simp [(show A + 1 ≠ 0 by linarith)]
        ring
      linarith
    have h6 : 1 - 2 * (A + δ₀) * δ₀ ≤ exp (-2 * (A + δ₀) * δ₀) := by
      have := Real.add_one_le_exp (-2 * (A + δ₀) * δ₀)
      linarith
    linarith
  have hev_upper := eventually_min_D_upper hη0
  have hev_d_lo := eventually_d_lower hη0 (by linarith)
  have hev_small_D : ∀ᶠ n : ℕ in atTop,
      (1 + η) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) <
        (δ₀ / 4) ^ 2 * (δ₀ / 4) * density (δ₀ / 2) := by
    have hc : 0 < (δ₀ / 4) ^ 2 * (δ₀ / 4) * density (δ₀ / 2) := by
      have := density_pos (δ₀ / 2)
      positivity
    have h0 : Tendsto (fun n : ℕ => (1 + η) * (4 / 3 : ℝ) * (log (n : ℝ) / (n : ℝ) ^ (2 : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_log_div_rpow_zero (by norm_num : (0 : ℝ) < 2)).const_mul ((1 + η) * (4 / 3))
    have h0' : Tendsto (fun n : ℕ => (1 + η) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)))
        atTop (nhds 0) := by
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.rpow_two]
      ring
    exact h0'.eventually (gt_mem_nhds hc)
  have hev_span : ∀ᶠ n : ℕ in atTop, A + δ₀ ≤ √(log (n : ℝ)) :=
    tendsto_sqrt_log_nat_atTop.eventually (eventually_ge_atTop (A + δ₀))
  filter_upwards [eventually_ge_atTop 10, hev_upper, hev_d_lo, hev_small_D, hev_span]
    with n hn hupper hdlo hsmallD hspan d hd_pos hdmin
  have hm : 2 ≤ n - 1 := by omega
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < log (n : ℝ) := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < √(log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hD_hi := hupper d hd_pos hdmin
  have hd_ge := hdlo d hd_pos hdmin
  have hd_lt_δ0 : d < δ₀ := by
    by_contra hge
    push Not at hge
    have hbig := D_ge_of_large_x hm hδ0_pos hge
    linarith
  have hT_ge : A + d ≤ halfSpan (n - 1) d := by
    unfold halfSpan
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h1 : (n : ℝ) / 3 ≤ ((n : ℝ) - 1 - 1) / 2 := by linarith
    have h2 : (n : ℝ) / 3 * ((1 - η) * (4 * √(log (n : ℝ)) / (n : ℝ))) ≤
        ((n : ℝ) - 1 - 1) / 2 * d := by
      have hpos_l : 0 ≤ (1 - η) * (4 * √(log (n : ℝ)) / (n : ℝ)) := by
        have : 0 ≤ 1 - η := by linarith
        positivity
      exact mul_le_mul h1 hd_ge hpos_l (by linarith)
    have h3 : (n : ℝ) / 3 * ((1 - η) * (4 * √(log (n : ℝ)) / (n : ℝ))) =
        (4 / 3) * (1 - η) * √(log (n : ℝ)) := by
      field_simp [(show (n : ℝ) ≠ 0 by linarith)]
    have h4 : 1 ≤ (4 / 3) * (1 - η) := by linarith
    have h5 : √(log (n : ℝ)) ≤ (4 / 3) * (1 - η) * √(log (n : ℝ)) := by nlinarith
    linarith
  rw [D_eq_DOver_add_DGran hm]
  have h1 := DGran_ge_of_span hm hd_pos hA_pos hT_ge
  have h2 := DOver_nonneg (n - 1) d
  have hexp_mono : exp (-2 * (A + δ₀) * δ₀) ≤ exp (-2 * (A + d) * d) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h3 : (1 - η) ≤ exp (-2 * (A + d) * d) := le_trans hδ0_exp hexp_mono
  have h4 : (1 - η) * (d ^ 2 / 12) * (1 - η) ≤
      exp (-2 * (A + d) * d) * (d ^ 2 / 12) * (2 * cdf A - 1) := by
    have hnn1 : 0 ≤ (1 - η) * (d ^ 2 / 12) := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have hnn2 : 0 ≤ 1 - η := by linarith
    have hnn3 : 0 ≤ exp (-2 * (A + d) * d) * (d ^ 2 / 12) := by positivity
    calc
      (1 - η) * (d ^ 2 / 12) * (1 - η)
          ≤ exp (-2 * (A + d) * d) * (d ^ 2 / 12) * (1 - η) := by gcongr
      _ ≤ exp (-2 * (A + d) * d) * (d ^ 2 / 12) * (2 * cdf A - 1) := by gcongr
  linarith

private lemma eventually_D_lower_and_d_upper {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 < d →
      (∀ x : ℝ, 0 < x → D (n - 1) d ≤ D (n - 1) x) →
      (1 - ε) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) ≤ D (n - 1) d ∧
      d ≤ (1 + ε) * (4 * √(log (n : ℝ)) / (n : ℝ)) := by
  let η : ℝ := ε / 10
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 10 := by dsimp only [η]; linarith
  have hev_gran := eventually_D_gran_lower hη0 hη1
  have hev_upper := eventually_min_D_upper hη0
  have hev_d_lo := eventually_d_lower hη0 (by linarith)
  filter_upwards [eventually_ge_atTop 10, hev_gran, hev_upper, hev_d_lo]
    with n hn hgran hupper hdlo d hd_pos hdmin
  have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < log (n : ℝ) := Real.log_pos (by linarith)
  have hD_gran_lo := hgran d hd_pos hdmin
  have hD_hi := hupper d hd_pos hdmin
  have hd_ge := hdlo d hd_pos hdmin
  constructor
  · have hd2 : ((1 - η) * (4 * √(log (n : ℝ)) / (n : ℝ))) ^ 2 ≤ d ^ 2 := by
      have hnn : 0 ≤ (1 - η) * (4 * √(log (n : ℝ)) / (n : ℝ)) := by
        have : 0 ≤ 1 - η := by linarith
        positivity
      nlinarith only [hd_ge, hnn, hd_pos]
    have hsq_eq : ((1 - η) * (4 * √(log (n : ℝ)) / (n : ℝ))) ^ 2 / 12 =
        (1 - η) ^ 2 * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) := by
      have hsq : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt hlog_pos.le
      rw [mul_pow, div_pow, mul_pow, hsq]
      ring
    have hcoeff : 1 - ε ≤ (1 - η) ^ 4 := by
      have h1 : (1 - η) ^ 2 ≥ 1 - 2 * η := by nlinarith only [hη0]
      have h2 : (1 - η) ^ 4 = ((1 - η) ^ 2) ^ 2 := by ring
      have h3 : (1 - 2 * η) ^ 2 ≥ 1 - 4 * η := by nlinarith only [hη0]
      have h4 : 0 ≤ 1 - 2 * η := by linarith only [hη1]
      have h5 : (1 - 2 * η) ^ 2 ≤ ((1 - η) ^ 2) ^ 2 := by nlinarith only [h1, h4]
      dsimp only [η] at h1 h3 h4 h5 ⊢
      linarith only [h2, h3, h5, hε0]
    have hbase_nn : 0 ≤ 4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2) := by positivity
    calc
      (1 - ε) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2))
          ≤ (1 - η) ^ 4 * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hcoeff hbase_nn
      _ = (1 - η) ^ 2 * ((1 - η) ^ 2 * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2))) := by ring
      _ = (1 - η) ^ 2 * (((1 - η) * (4 * √(log (n : ℝ)) / (n : ℝ))) ^ 2 / 12) := by rw [hsq_eq]
      _ ≤ (1 - η) ^ 2 * (d ^ 2 / 12) := by gcongr
      _ ≤ D (n - 1) d := hD_gran_lo
  · have hcomb : (1 - η) ^ 2 * (d ^ 2 / 12) ≤ (1 + η) * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) :=
      le_trans hD_gran_lo hD_hi
    have hcoeff : 1 + η ≤ (1 + ε) ^ 2 * (1 - η) ^ 2 := by
      have hprod : 1 + η ≤ (1 + ε) * (1 - η) := by
        dsimp only [η]
        nlinarith only [hε0, hε1]
      have hnn : 0 ≤ 1 + η := by linarith only [hη0]
      have hsq : (1 + η) ^ 2 ≤ ((1 + ε) * (1 - η)) ^ 2 := by nlinarith only [hprod, hnn]
      have h1 : 1 + η ≤ (1 + η) ^ 2 := by nlinarith only [hη0]
      have h2 : ((1 + ε) * (1 - η)) ^ 2 = (1 + ε) ^ 2 * (1 - η) ^ 2 := mul_pow _ _ 2
      linarith only [h1, hsq, h2]
    have hbase_eq : 12 * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) =
        (4 * √(log (n : ℝ)) / (n : ℝ)) ^ 2 := by
      have hsq : √(log (n : ℝ)) ^ 2 = log (n : ℝ) := Real.sq_sqrt hlog_pos.le
      rw [div_pow, mul_pow, hsq]
      ring
    have hd2_le : (1 - η) ^ 2 * d ^ 2 ≤
        (1 - η) ^ 2 * ((1 + ε) * (4 * √(log (n : ℝ)) / (n : ℝ))) ^ 2 := by
      have h1 : (1 - η) ^ 2 * d ^ 2 ≤ (1 + η) * (12 * (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2))) := by
        linarith only [hcomb]
      rw [hbase_eq] at h1
      have h2 : (1 + η) * (4 * √(log (n : ℝ)) / (n : ℝ)) ^ 2 ≤
          ((1 + ε) ^ 2 * (1 - η) ^ 2) * (4 * √(log (n : ℝ)) / (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      have h3 : ((1 + ε) ^ 2 * (1 - η) ^ 2) * (4 * √(log (n : ℝ)) / (n : ℝ)) ^ 2 =
          (1 - η) ^ 2 * ((1 + ε) * (4 * √(log (n : ℝ)) / (n : ℝ))) ^ 2 := by
        set B := 4 * √(log (n : ℝ)) / (n : ℝ)
        rw [mul_pow]
        ring
      exact (h1.trans h2).trans_eq h3
    have h1η_pos : 0 < (1 - η) ^ 2 := by
      have : 0 < 1 - η := by linarith only [hη1]
      positivity
    have hd2_le' : d ^ 2 ≤ ((1 + ε) * (4 * √(log (n : ℝ)) / (n : ℝ))) ^ 2 :=
      le_of_mul_le_mul_left hd2_le h1η_pos
    have hrhs_nn : 0 ≤ (1 + ε) * (4 * √(log (n : ℝ)) / (n : ℝ)) := by positivity
    nlinarith only [hd2_le', hd_pos, hrhs_nn]

private lemma tendsto_maximizer_asymptotics
    (d : ℕ → ℝ)
    (hd : ∀ n : ℕ, 3 ≤ n → 0 < d n ∧ ∀ x : ℝ, 0 < x → chi n x ≤ chi n (d n)) :
    Tendsto (fun n : ℕ => d n / (4 * √(log (n : ℝ)) / (n : ℝ))) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ => (1 - chi n (d n)) / (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)))
      atTop (nhds 1) := by
  have hmin : ∀ n : ℕ, 3 ≤ n →
      (∀ x : ℝ, 0 < x → D (n - 1) (d n) ≤ D (n - 1) x) ∧
      1 - chi n (d n) = D (n - 1) (d n) := by
    intro n hn
    have hm : 2 ≤ n - 1 := by omega
    have h1 := hd n hn
    have hchi : ∀ x : ℝ, 0 < x → ratio (n - 1) x ≤ ratio (n - 1) (d n) := by
      intro x hx
      simpa only [chi_eq_ratio (by omega : 1 ≤ n)] using h1.2 x hx
    refine ⟨(isMax_ratio_iff_isMin_D (n - 1) hm (d n) h1.1).mp hchi, ?_⟩
    rw [chi_eq_ratio (by omega : 1 ≤ n)]
    exact (max_ratio_value (n - 1) hm (d n) h1.1 hchi).symm
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' := min (ε / 2) (1 / 2)
    have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hev1 := eventually_d_lower hε'0 hε'1
    have hev2 := eventually_D_lower_and_d_upper hε'0 hε'1
    have hev : ∀ᶠ n : ℕ in atTop,
        dist (d n / (4 * √(log (n : ℝ)) / (n : ℝ))) 1 < ε := by
      filter_upwards [eventually_ge_atTop 3, hev1, hev2] with n hn hlo hhi
      have h1 := hd n hn
      have h2 := hmin n hn
      have hpos : 0 < 4 * √(log (n : ℝ)) / (n : ℝ) := by
        have hlog : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hsq : 0 < √(log (n : ℝ)) := Real.sqrt_pos.mpr hlog
        positivity
      have hlow := hlo (d n) h1.1 h2.1
      have hupp := (hhi (d n) h1.1 h2.1).2
      rw [Real.dist_eq, abs_lt]
      have hdiv_lo : 1 - ε' ≤ d n / (4 * √(log (n : ℝ)) / (n : ℝ)) :=
        (le_div_iff₀ hpos).mpr hlow
      have hdiv_hi : d n / (4 * √(log (n : ℝ)) / (n : ℝ)) ≤ 1 + ε' :=
        (div_le_iff₀ hpos).mpr hupp
      have hε'le : ε' ≤ ε / 2 := min_le_left _ _
      constructor <;> linarith
    exact Filter.eventually_atTop.mp hev
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' := min (ε / 2) (1 / 2)
    have hε'0 : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hev1 := eventually_min_D_upper hε'0
    have hev2 := eventually_D_lower_and_d_upper hε'0 hε'1
    have hev : ∀ᶠ n : ℕ in atTop,
        dist ((1 - chi n (d n)) / (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2))) 1 < ε := by
      filter_upwards [eventually_ge_atTop 3, hev1, hev2] with n hn hhi hlo
      have h1 := hd n hn
      have h2 := hmin n hn
      have hpos : 0 < 4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2) := by
        have hlog : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity
      have hlow := (hlo (d n) h1.1 h2.1).1
      have hupp := hhi (d n) h1.1 h2.1
      rw [h2.2, Real.dist_eq, abs_lt]
      have hdiv_lo : 1 - ε' ≤ D (n - 1) (d n) / (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) :=
        (le_div_iff₀ hpos).mpr hlow
      have hdiv_hi : D (n - 1) (d n) / (4 * log (n : ℝ) / (3 * (n : ℝ) ^ 2)) ≤ 1 + ε' :=
        (div_le_iff₀ hpos).mpr hupp
      have hε'le : ε' ≤ ε / 2 := min_le_left _ _
      constructor <;> linarith
    exact Filter.eventually_atTop.mp hev

private lemma tendsto_add_one_div_rpow (α : ℝ) :
    Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (n : ℝ)) ^ α) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  have h3 := (Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)).tendsto.comp h2
  simpa only [Function.comp_def, Real.one_rpow] using h3

private lemma ratio_log_rpow_vs_power_lt {p k c α : ℝ} (hc : 0 < c) (hα : α < k) :
    Tendsto (fun n : ℕ => (log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)))
      atTop (nhds 0) := by
  have hs : 0 < k - α := by linarith
  have h1 := tendsto_log_rpow_div_rpow_zero p hs
  have h2 := tendsto_add_one_div_rpow α
  have hprod : Tendsto (fun n : ℕ =>
      (1 / c) * (log (n : ℝ) ^ p / (n : ℝ) ^ (k - α)) * ((((n : ℝ) + 1) / (n : ℝ)) ^ α))
      atTop (nhds 0) := by
    simpa using ((h1.const_mul (1 / c)).mul h2)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.rpow_neg hn1_pos.le, Real.div_rpow hn1_pos.le hn_pos.le,
    Real.rpow_sub hn_pos]
  have hne1 : ((n : ℝ) + 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn1_pos α).ne'
  have hne2 : (n : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos hn_pos k).ne'
  have hne3 : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
  field_simp [hc.ne', hne1, hne2, hne3]

private lemma ratio_log_rpow_vs_power_ge {p k c α : ℝ} (hp : 0 < p) (hc : 0 < c) (hα : k ≤ α) :
    Tendsto (fun n : ℕ => (log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)))
      atTop atTop := by
  have hlogp : Tendsto (fun n : ℕ => log (n : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_log_nat_atTop
  have h2 := tendsto_add_one_div_rpow α
  have hlow : ∀ᶠ n : ℕ in atTop,
      (1 / (2 * c)) * log (n : ℝ) ^ p ≤
        (log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)) := by
    filter_upwards [eventually_ge_atTop 3, h2.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn hhalf
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_nn : 0 ≤ log (n : ℝ) := (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).le
    have hlogp_nn : 0 ≤ log (n : ℝ) ^ p := Real.rpow_nonneg hlog_nn p
    have hpow_ge : (1 : ℝ) ≤ (n : ℝ) ^ (α - k) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
    have heq : (log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)) =
        (1 / c) * log (n : ℝ) ^ p * (n : ℝ) ^ (α - k) * (((n : ℝ) + 1) / (n : ℝ)) ^ α := by
      rw [Real.rpow_neg hn1_pos.le, Real.div_rpow hn1_pos.le hn_pos.le, Real.rpow_sub hn_pos]
      have hne1 : ((n : ℝ) + 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn1_pos α).ne'
      have hne2 : (n : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos hn_pos k).ne'
      have hne3 : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hn_pos α).ne'
      field_simp [hc.ne', hne1, hne2, hne3]
    rw [heq]
    calc
      (1 / (2 * c)) * log (n : ℝ) ^ p
          = (1 / c) * log (n : ℝ) ^ p * 1 * (1 / 2) := by ring
      _ ≤ (1 / c) * log (n : ℝ) ^ p * (n : ℝ) ^ (α - k) * (((n : ℝ) + 1) / (n : ℝ)) ^ α := by
            gcongr
  exact tendsto_atTop_mono' atTop hlow (hlogp.const_mul_atTop (by positivity))

private lemma power_law_consequences
    (f : ℕ → ℝ) {A p k : ℝ} (hA : 0 < A) (hp : 0 < p)
    (hf : Tendsto (fun n : ℕ => f n / (A * (log (n : ℝ) ^ p / (n : ℝ) ^ k))) atTop (nhds 1)) :
    (∀ c α : ℝ, 0 < c →
      ¬ Tendsto (fun n : ℕ => f n / (c * ((n : ℝ) + 1) ^ (-α))) atTop (nhds 1)) ∧
    (∀ c α : ℝ, 0 < c → α < k →
      Tendsto (fun n : ℕ => f n / (c * ((n : ℝ) + 1) ^ (-α))) atTop (nhds 0)) := by
  have hrewrite : ∀ c α : ℝ, 0 < c →
      (fun n : ℕ => f n / (c * ((n : ℝ) + 1) ^ (-α))) =ᶠ[atTop]
      fun n : ℕ =>
        (f n / (A * (log (n : ℝ) ^ p / (n : ℝ) ^ k))) *
        (A * ((log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)))) := by
    intro c α hc
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlp : log (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hlog_pos p).ne'
    have hnk : (n : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos hn_pos k).ne'
    have hna : ((n : ℝ) + 1) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hn1_pos (-α)).ne'
    field_simp [hA.ne', hc.ne', hlp, hnk, hna]
  have hlt : ∀ c α : ℝ, 0 < c → α < k →
      Tendsto (fun n : ℕ => f n / (c * ((n : ℝ) + 1) ^ (-α))) atTop (nhds 0) := by
    intro c α hc hα
    have h2 : Tendsto (fun n : ℕ =>
        A * ((log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)))) atTop (nhds 0) := by
      simpa using (ratio_log_rpow_vs_power_lt hc hα).const_mul A
    have hprod : Tendsto (fun n : ℕ =>
        (f n / (A * (log (n : ℝ) ^ p / (n : ℝ) ^ k))) *
        (A * ((log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α))))) atTop (nhds 0) := by
      simpa using hf.mul h2
    exact hprod.congr' (hrewrite c α hc).symm
  refine ⟨?_, hlt⟩
  intro c α hc h1
  rcases lt_or_ge α k with hα | hα
  · have h0 := hlt c α hc hα
    have : (1 : ℝ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at this
  · have hinf : Tendsto (fun n : ℕ =>
        A * ((log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)))) atTop atTop :=
      (ratio_log_rpow_vs_power_ge hp hc hα).const_mul_atTop hA
    have hprod_inf : Tendsto (fun n : ℕ => f n / (c * ((n : ℝ) + 1) ^ (-α))) atTop atTop := by
      have hlow : ∀ᶠ n : ℕ in atTop,
          (1 / 2 : ℝ) * (A * ((log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α)))) ≤
            f n / (c * ((n : ℝ) + 1) ^ (-α)) := by
        filter_upwards [hrewrite c α hc, hf.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
          eventually_ge_atTop 3] with n heq hhalf hn
        rw [heq]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hlog_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hpos : 0 ≤ A * ((log (n : ℝ) ^ p / (n : ℝ) ^ k) / (c * ((n : ℝ) + 1) ^ (-α))) := by
          have := Real.rpow_pos_of_pos hlog_pos p
          have := Real.rpow_pos_of_pos hn_pos k
          have := Real.rpow_pos_of_pos hn1_pos (-α)
          positivity
        exact mul_le_mul_of_nonneg_right hhalf.le hpos
      exact tendsto_atTop_mono' atTop hlow (hinf.const_mul_atTop (by norm_num))
    exact not_tendsto_nhds_of_tendsto_atTop hprod_inf 1 h1

end

end OMA.P_mo_335204_c3

theorem OMA.solution : type_of% @OMA.S_mo_335204_c3.main := by
  refine ⟨fun n hn => OMA.P_mo_335204_c3.exists_global_max_chi n hn, ?_⟩
  intro d hd
  obtain ⟨hd_lim, hm_lim⟩ := OMA.P_mo_335204_c3.tendsto_maximizer_asymptotics d hd
  have hd_rpow : Tendsto
      (fun n : ℕ => d n / ((4 : ℝ) * (log (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (1 : ℝ))))
      atTop (nhds 1) := by
    refine hd_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n _
    rw [Real.sqrt_eq_rpow, Real.rpow_one]
    ring
  have hm_rpow : Tendsto
      (fun n : ℕ => (1 - chi n (d n)) / ((4 / 3 : ℝ) * (log (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (2 : ℝ))))
      atTop (nhds 1) := by
    refine hm_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n _
    rw [Real.rpow_one, Real.rpow_two]
    ring
  obtain ⟨hd_no_pow, hd_lt⟩ := OMA.P_mo_335204_c3.power_law_consequences d
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1 / 2) hd_rpow
  obtain ⟨hm_no_pow, hm_lt⟩ := OMA.P_mo_335204_c3.power_law_consequences (fun n => 1 - chi n (d n))
    (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num : (0 : ℝ) < 1) hm_rpow
  refine ⟨hd_lim, hm_lim, fun c α hc => ⟨hd_no_pow c α hc, hm_no_pow c α hc⟩, ?_, ?_⟩
  · exact hd_lt (exp (1.4 : ℝ)) (0.88 : ℝ) (Real.exp_pos _) (by norm_num)
  · exact hm_lt (exp (0.71 : ℝ)) (1.81 : ℝ) (Real.exp_pos _) (by norm_num)


