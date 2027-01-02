import OMAStatements.S_mo_221404_c2

open OMA.S_mo_221404_c2 BoundedContinuousFunction

namespace OMA.P_mo_221404_c2

open MeasureTheory Set BoundedContinuousFunction Classical
open scoped ENNReal

noncomputable def planeToProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma planeToProd_apply (z : Plane) : planeToProd z = (z 0, z 1) := rfl

lemma planeToProd_symm_apply (p : ℝ × ℝ) :
    planeToProd.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

lemma measurePreserving_planeToProd : MeasurePreserving planeToProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

lemma measurePreserving_planeToProd_symm : MeasurePreserving planeToProd.symm volume volume :=
  measurePreserving_planeToProd.symm

def rectSet : Set Plane :=
  {z : Plane | z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (-1 : ℝ) 1}

lemma measurableSet_rectSet : MeasurableSet rectSet := by
  have h0 : Measurable fun z : Plane => z 0 := (PiLp.continuous_apply 2 _ 0).measurable
  have h1 : Measurable fun z : Plane => z 1 := (PiLp.continuous_apply 2 _ 1).measurable
  exact (h0 measurableSet_Ioo).inter (h1 measurableSet_Ioo)

lemma rectSet_eq_preimage :
    rectSet = planeToProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  ext z
  simp [rectSet, planeToProd_apply, mem_prod]

lemma lintegral_rectSet (h : Plane → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z in rectSet, h z =
      ∫⁻ s in Ioo (-1 : ℝ) 1, ∫⁻ t in Ioo (0 : ℝ) 1, h (WithLp.toLp 2 ![t, s]) := by
  have hmp := measurePreserving_planeToProd
  rw [rectSet_eq_preimage]
  have h1 : ∫⁻ z in planeToProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1), h z =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, h (planeToProd.symm p) := by
    rw [← hmp.symm.setLIntegral_comp_preimage_emb planeToProd.symm.measurableEmbedding]
    simp [planeToProd_apply]
  rw [h1]
  have h2 : (∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, h (planeToProd.symm p)) =
      ∫⁻ p, (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1).indicator (fun q => h (planeToProd.symm q)) p := by
    rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  rw [h2, Measure.volume_eq_prod, lintegral_prod_symm]
  · symm
    rw [← lintegral_indicator measurableSet_Ioo]
    symm
    refine lintegral_congr_ae ?_
    filter_upwards with s
    by_cases hs : s ∈ Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have h3 : (fun t => (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1).indicator
          (fun q => h (planeToProd.symm q)) (t, s)) =
          (Ioo (0 : ℝ) 1).indicator (fun t => h (WithLp.toLp 2 ![t, s])) := by
        ext t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · simp [ht, hs, planeToProd_symm_apply]
        · simp [ht, hs]
      rw [h3, lintegral_indicator measurableSet_Ioo]
    · rw [Set.indicator_of_notMem hs]
      have h0 : ∀ t : ℝ, (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1).indicator
          (fun q => h (planeToProd.symm q)) (t, s) = 0 := fun t => by simp [hs]
      simp [h0]
  · exact (hh.comp planeToProd.symm.measurable).indicator
      (measurableSet_Ioo.prod measurableSet_Ioo) |>.aemeasurable

noncomputable def perpVec (u : Plane) : Plane :=
  WithLp.toLp 2 ![-u 1, u 0]

lemma perpVec_norm_sq (u : Plane) : ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, perpVec]
  ring

lemma perpVec_norm (u : Plane) : ‖perpVec u‖ = ‖u‖ := by
  have h1 : ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 := perpVec_norm_sq u
  nlinarith [norm_nonneg (perpVec u), norm_nonneg u]

lemma inner_self_perpVec (u : Plane) : inner ℝ u (perpVec u) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [perpVec, dotProduct, Fin.sum_univ_two]
  ring

lemma norm_add_smul_perpVec_le (u : Plane) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ‖u + s • perpVec u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : ‖u + s • perpVec u‖ ^ 2 = (1 + s ^ 2) * ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, perpVec_norm_sq,
      inner_smul_right, inner_self_perpVec, mul_zero, mul_zero, add_zero]
    ring
  have hs2 : s ^ 2 ≤ 1 := by
    have h1 : -1 ≤ s := hs.1
    have h2 : s ≤ 1 := hs.2
    nlinarith
  have hle : ‖u + s • perpVec u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ‖u‖]
  exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u))

noncomputable def morreyMap (x u : Plane) (z : Plane) : Plane :=
  x + (z 0) • u + (z 0 * z 1) • perpVec u

noncomputable def projPlane (i : Fin 2) : Plane →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i

noncomputable def morreyDeriv (u z : Plane) : Plane →L[ℝ] Plane :=
  (projPlane 0).smulRight u +
    ((z 0) • (projPlane 1) + (z 1) • (projPlane 0)).smulRight (perpVec u)

lemma hasFDerivAt_morreyMap (x u z : Plane) :
    HasFDerivAt (morreyMap x u) (morreyDeriv u z) z := by
  have h0 : HasFDerivAt (fun w : Plane => w 0) (projPlane 0) z :=
    (projPlane 0).hasFDerivAt
  have h1 : HasFDerivAt (fun w : Plane => w 1) (projPlane 1) z :=
    (projPlane 1).hasFDerivAt
  have hlin1 : HasFDerivAt (fun w : Plane => (w 0) • u) ((projPlane 0).smulRight u) z :=
    h0.smul_const u
  have hprod : HasFDerivAt (fun w : Plane => w 0 * w 1)
      ((z 0) • (projPlane 1) + (z 1) • (projPlane 0)) z :=
    h0.mul h1
  have hlin2 : HasFDerivAt (fun w : Plane => (w 0 * w 1) • perpVec u)
      (((z 0) • (projPlane 1) + (z 1) • (projPlane 0)).smulRight (perpVec u)) z :=
    hprod.smul_const (perpVec u)
  exact (hlin1.const_add x).add hlin2

lemma det_morreyDeriv (u z : Plane) :
    ((morreyDeriv u z : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane).det = z 0 * ‖u‖ ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 (1 : ℝ) := by
    simp [b, EuclideanSpace.basisFun_apply]
  have h_apply : ∀ w : Plane,
      (morreyDeriv u z : Plane →ₗ[ℝ] Plane) w =
        (w 0) • u + (z 0 * w 1 + z 1 * w 0) • perpVec u := by
    intro w
    simp [morreyDeriv, projPlane, add_smul]
  have h00 : LinearMap.toMatrix b b (morreyDeriv u z : Plane →ₗ[ℝ] Plane) 0 0 =
      u 0 - z 1 * u 1 := by
    rw [LinearMap.toMatrix_apply, h_apply, hb0]
    simp [b, EuclideanSpace.basisFun_repr, perpVec]
    ring
  have h10 : LinearMap.toMatrix b b (morreyDeriv u z : Plane →ₗ[ℝ] Plane) 1 0 =
      u 1 + z 1 * u 0 := by
    rw [LinearMap.toMatrix_apply, h_apply, hb0]
    simp [b, EuclideanSpace.basisFun_repr, perpVec]
  have h01 : LinearMap.toMatrix b b (morreyDeriv u z : Plane →ₗ[ℝ] Plane) 0 1 =
      - (z 0 * u 1) := by
    rw [LinearMap.toMatrix_apply, h_apply, hb1]
    simp [b, EuclideanSpace.basisFun_repr, perpVec]
  have h11 : LinearMap.toMatrix b b (morreyDeriv u z : Plane →ₗ[ℝ] Plane) 1 1 =
      z 0 * u 0 := by
    rw [LinearMap.toMatrix_apply, h_apply, hb1]
    simp [b, EuclideanSpace.basisFun_repr, perpVec]
  rw [h00, h10, h01, h11, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

lemma inner_perpVec_self (u : Plane) : inner ℝ (perpVec u) u = 0 := by
  rw [real_inner_comm, inner_self_perpVec]

lemma injOn_morreyMap (x u : Plane) (hu : u ≠ 0) :
    Set.InjOn (morreyMap x u) rectSet := by
  intro z hz w hw hzw
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hdiff : (z 0 - w 0) • u + (z 0 * z 1 - w 0 * w 1) • perpVec u = 0 := by
    have : morreyMap x u z - morreyMap x u w = 0 := sub_eq_zero.mpr hzw
    simpa [morreyMap, sub_smul, add_sub_add_comm] using this
  have hinner1 : inner ℝ ((z 0 - w 0) • u + (z 0 * z 1 - w 0 * w 1) • perpVec u) u = 0 := by
    rw [hdiff, inner_zero_left]
  simp only [inner_add_left, inner_smul_left, inner_perpVec_self, starRingEnd_apply, star_trivial,
    mul_zero, add_zero, real_inner_self_eq_norm_sq] at hinner1
  have hz0 : z 0 = w 0 := sub_eq_zero.mp ((mul_eq_zero.mp hinner1).resolve_right hu2)
  have hinner2 :
      inner ℝ ((z 0 - w 0) • u + (z 0 * z 1 - w 0 * w 1) • perpVec u) (perpVec u) = 0 := by
    rw [hdiff, inner_zero_left]
  simp only [inner_add_left, inner_smul_left, inner_self_perpVec, starRingEnd_apply, star_trivial,
    mul_zero, zero_add, real_inner_self_eq_norm_sq, perpVec_norm_sq, hz0, ← mul_sub] at hinner2
  have hw0_pos : w 0 ≠ 0 := by linarith [hw.1.1]
  have hsub : w 0 * (z 1 - w 1) = 0 := (mul_eq_zero.mp hinner2).resolve_right hu2
  have hz1 : z 1 = w 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hw0_pos)
  ext i
  fin_cases i
  · exact hz0
  · exact hz1

lemma lintegral_fderiv_morreyMap_le {φ : Plane → ℝ} (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {q : ℝ} (hq : 2 < q) (hbound : eLpNorm (fderiv ℝ φ) (ENNReal.ofReal q) volume ≤ 1)
    (x u : Plane) (hu : u ≠ 0) :
    ∫⁻ z in rectSet, ‖fderiv ℝ φ (morreyMap x u z)‖ₑ ^ q * ENNReal.ofReal (z 0) ≤
      (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ := by
  have hq0 : 0 < q := by linarith
  have hq_ne_zero : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hq_ne_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have heLp : ∫⁻ w : Plane, ‖fderiv ℝ φ w‖ₑ ^ q ≤ 1 := by
    have h1 := eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top
      (f := fderiv ℝ φ) (μ := (volume : Measure Plane))
    simp only [ENNReal.toReal_ofReal hq0.le] at h1
    rw [h1] at hbound
    have h2 : ((∫⁻ w : Plane, ‖fderiv ℝ φ w‖ₑ ^ q) ^ (1 / q)) ^ q ≤ 1 ^ q :=
      ENNReal.rpow_le_rpow hbound hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.one_rpow] at h2
    exact h2
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ := (volume : Measure Plane))
    measurableSet_rectSet (fun z _ => (hasFDerivAt_morreyMap x u z).hasFDerivWithinAt)
    (injOn_morreyMap x u hu) (fun w => ‖fderiv ℝ φ w‖ₑ ^ q)
  have hcov_le : ∫⁻ z in rectSet, ENNReal.ofReal |(morreyDeriv u z : Plane →ₗ[ℝ] Plane).det| *
      ‖fderiv ℝ φ (morreyMap x u z)‖ₑ ^ q ≤ 1 := by
    rw [← hcov]
    exact (setLIntegral_le_lintegral (morreyMap x u '' rectSet) _).trans heLp
  have hdet_eq : ∀ z ∈ rectSet,
      ENNReal.ofReal |(morreyDeriv u z : Plane →ₗ[ℝ] Plane).det| *
        ‖fderiv ℝ φ (morreyMap x u z)‖ₑ ^ q =
      ENNReal.ofReal (‖u‖ ^ 2) * (‖fderiv ℝ φ (morreyMap x u z)‖ₑ ^ q * ENNReal.ofReal (z 0)) := by
    intro z hz
    rw [det_morreyDeriv, abs_of_nonneg (mul_nonneg hz.1.1.le (sq_nonneg ‖u‖)),
      ENNReal.ofReal_mul hz.1.1.le]
    ring
  have hcov_eq : ∫⁻ z in rectSet, ENNReal.ofReal (‖u‖ ^ 2) *
      (‖fderiv ℝ φ (morreyMap x u z)‖ₑ ^ q * ENNReal.ofReal (z 0)) ≤ 1 := by
    rw [setLIntegral_congr_fun measurableSet_rectSet hdet_eq] at hcov_le
    exact hcov_le
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hcov_eq
  rw [ENNReal.le_inv_iff_mul_le]
  simpa [mul_comm] using hcov_eq

lemma two_lt_of_holder {p q : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hpq : p.HolderConjugate q) :
    2 < q := by
  have hinv := hpq.inv_add_inv_eq_one
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have h1p : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp₂
  simp only [one_div] at h1p
  have h1q : q⁻¹ < 2⁻¹ := by linarith
  rw [← one_div, ← one_div] at h1q
  exact (one_div_lt_one_div hq0 (by norm_num)).mp h1q

lemma lintegral_inv_rpow_rectSet {p : ℝ} (_hp : 1 < p) (hp₂ : p < 2) :
    ∫⁻ z in rectSet, (ENNReal.ofReal (z 0)) ^ (-(p - 1)) ≤
      ENNReal.ofReal (2 / (2 - p)) := by
  have hm : Measurable fun z : Plane => (ENNReal.ofReal (z 0)) ^ (-(p - 1)) :=
    (ENNReal.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).measurable.pow_const _
  rw [lintegral_rectSet _ hm]
  have hinner : ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal t) ^ (-(p - 1)) =
      ENNReal.ofReal (1 / (2 - p)) := by
    have hr : -1 < -(p - 1) := by linarith
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(p - 1))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have hint_on : IntegrableOn (fun t : ℝ => t ^ (-(p - 1))) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
    have hval : ∫ t in Ioo (0 : ℝ) 1, t ^ (-(p - 1)) = 1 / (2 - p) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        _root_.integral_rpow (Or.inl hr)]
      have hpos : (0 : ℝ) < -(p - 1) + 1 := by linarith
      rw [Real.zero_rpow hpos.ne', Real.one_rpow, sub_zero]
      ring
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun t : ℝ => t ^ (-(p - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le _
    have hof := ofReal_integral_eq_lintegral_ofReal
      (hint_on.mono_set Ioo_subset_Ioc_self) hnonneg
    rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht => ENNReal.ofReal_rpow_of_pos ht.1]
    rw [← hof, hval]
  have h0 : ∀ s : ℝ, ∫⁻ t in Ioo (0 : ℝ) 1,
      (ENNReal.ofReal ((WithLp.toLp 2 ![t, s]) 0)) ^ (-(p - 1)) =
      ENNReal.ofReal (1 / (2 - p)) := fun _ => hinner
  simp_rw [h0]
  rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, show (1 : ℝ) + 1 = 2 by norm_num,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (by linarith)),
    show 1 / (2 - p) * 2 = 2 / (2 - p) by ring]

lemma morrey_ptwise_radial {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x y : Plane) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ‖φ ((1 / 2 : ℝ) • (x + y) + s • perpVec ((1 / 2 : ℝ) • (y - x))) - φ x‖ ≤
      Real.sqrt 2 * ‖(1 / 2 : ℝ) • (y - x)‖ *
        ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x ((1 / 2 : ℝ) • (y - x)) (WithLp.toLp 2 ![t, s]))‖ := by
  let m := (1 / 2 : ℝ) • (x + y)
  let u := (1 / 2 : ℝ) • (y - x)
  change ‖φ (m + s • perpVec u) - φ x‖ ≤
    Real.sqrt 2 * ‖u‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖
  have hdiff : ∀ v : Plane, Differentiable ℝ φ := fun _ => hφ.differentiable (by simp)
  have hcont_fderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  let w := u + s • perpVec u
  have hm_eq : x + w = m + s • perpVec u := by
    simp only [w, m, u]
    ext i
    fin_cases i <;> simp <;> ring
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => φ (x + t • w)) (fderiv ℝ φ (x + t • w) w) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => x + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    exact (hdiff 0 (x + t • w)).hasFDerivAt.comp_hasDerivAt t h1
  have hmap : Continuous (fun t : ℝ => x + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hint_f : IntervalIntegrable (fun t : ℝ => fderiv ℝ φ (x + t • w) w) volume 0 1 :=
    ((hcont_fderiv.comp hmap).clm_apply continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f
  simp only [zero_smul, add_zero, one_smul, hm_eq] at hftc
  rw [← hftc]
  have hnorm := @intervalIntegral.norm_integral_le_integral_norm ℝ _ _ 0 1
    (fun t : ℝ => fderiv ℝ φ (x + t • w) w) volume zero_le_one
  refine hnorm.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  have heq_fn : ∀ t : ℝ, x + t • w = morreyMap x u (WithLp.toLp 2 ![t, s]) := by
    intro t
    simp only [morreyMap, w, smul_add, smul_smul]
    ext i
    fin_cases i <;> simp <;> ring
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => Real.sqrt 2 * ‖u‖ * ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) volume 0 1 := by
    refine (continuous_const.mul ((hcont_fderiv.comp hmap).norm.congr fun t => ?_)).intervalIntegrable 0 1
    dsimp only [Function.comp_apply]
    rw [heq_fn t]
  refine intervalIntegral.integral_mono_on zero_le_one hint_f.norm hint_rhs fun t _ => ?_
  have hle := (fderiv ℝ φ (x + t • w)).le_opNorm w
  have hw : ‖w‖ ≤ Real.sqrt 2 * ‖u‖ := norm_add_smul_perpVec_le u hs
  rw [heq_fn t] at hle ⊢
  calc ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s])) w‖
      ≤ ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ * ‖w‖ := hle
    _ ≤ ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ * (Real.sqrt 2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = Real.sqrt 2 * ‖u‖ * ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ := by ring

lemma morrey_lintegral_bound {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {p q : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hpq : p.HolderConjugate q)
    (hbound : eLpNorm (fderiv ℝ φ) (ENNReal.ofReal q) volume ≤ 1)
    (x u : Plane) (hu : u ≠ 0) :
    ∫⁻ z in rectSet, ‖fderiv ℝ φ (morreyMap x u z)‖ₑ ≤
      (ENNReal.ofReal (‖u‖ ^ 2)) ^ (-(1 / q)) * (ENNReal.ofReal (2 / (2 - p))) ^ (1 / p) := by
  have hq : 2 < q := two_lt_of_holder hp hp₂ hpq
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hcont_fderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  let μ := (volume : Measure Plane).restrict rectSet
  let fz : Plane → ℝ≥0∞ := fun z => ‖fderiv ℝ φ (morreyMap x u z)‖ₑ * (ENNReal.ofReal (z 0)) ^ (1 / q)
  let gz : Plane → ℝ≥0∞ := fun z => (ENNReal.ofReal (z 0)) ^ (-(1 / q))
  have hprod_eq : ∀ z ∈ rectSet, fz z * gz z = ‖fderiv ℝ φ (morreyMap x u z)‖ₑ := by
    intro z hz
    simp only [fz, gz, mul_assoc]
    have h0 : ENNReal.ofReal (z 0) ≠ 0 := by simp [hz.1.1]
    have ht : ENNReal.ofReal (z 0) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [← ENNReal.rpow_add _ _ h0 ht, add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have hcont_m : Continuous (morreyMap x u) :=
    (continuous_const.add ((PiLp.continuous_apply 2 _ 0).smul continuous_const)).add
      (((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)).smul continuous_const)
  have hf_meas : AEMeasurable fz μ :=
    (((hcont_fderiv.comp hcont_m).enorm).measurable.mul
      ((ENNReal.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).measurable.pow_const _)).aemeasurable
  have hg_meas : AEMeasurable gz μ :=
    ((ENNReal.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).measurable.pow_const _).aemeasurable
  have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm hf_meas hg_meas
  rw [← setLIntegral_congr_fun measurableSet_rectSet hprod_eq]
  have hf_pow : ∫⁻ z, fz z ^ q ∂μ =
      ∫⁻ z in rectSet, ‖fderiv ℝ φ (morreyMap x u z)‖ₑ ^ q * ENNReal.ofReal (z 0) := by
    refine lintegral_congr_ae ?_
    filter_upwards with z
    simp only [fz]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  have hg_pow : ∫⁻ z, gz z ^ p ∂μ =
      ∫⁻ z in rectSet, (ENNReal.ofReal (z 0)) ^ (-(p - 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards with z
    simp only [gz]
    have hpq_eq : -(1 / q) * p = -(p - 1) := by
      have hinv := hpq.inv_add_inv_eq_one
      field_simp [hp0.ne', hq0.ne'] at hinv ⊢
      linarith
    rw [← ENNReal.rpow_mul, hpq_eq]
  rw [hf_pow, hg_pow] at hL
  have h1 := lintegral_fderiv_morreyMap_le hφ hq hbound x u hu
  have h2 := lintegral_inv_rpow_rectSet hp hp₂
  have h1r := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hq0.le)
  have h2r := ENNReal.rpow_le_rpow h2 (one_div_nonneg.mpr hp0.le)
  have h1r_eq : (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ ^ (1 / q) = (ENNReal.ofReal (‖u‖ ^ 2)) ^ (-(1 / q)) := by
    rw [ENNReal.rpow_neg, ENNReal.inv_rpow]
  rw [h1r_eq] at h1r
  change ∫⁻ z in rectSet, fz z * gz z ≤ _ at hL
  exact hL.trans (mul_le_mul' h1r h2r)

lemma continuous_morreyMap (x u : Plane) : Continuous (morreyMap x u) := by
  refine (continuous_const.add ((PiLp.continuous_apply 2 _ 0).smul continuous_const)).add ?_
  exact (((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)).smul continuous_const)

lemma continuous_morrey_norm {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x u : Plane) :
    Continuous (Function.uncurry fun s t : ℝ =>
      ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) := by
  have hcont_fderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have h : (Function.uncurry fun s t : ℝ =>
      ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) =
      fun p : ℝ × ℝ => ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![p.2, p.1]))‖ := rfl
  rw [h]
  exact (hcont_fderiv.comp ((continuous_morreyMap x u).comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> [exact continuous_snd; exact continuous_fst])))).norm

lemma continuous_morrey_out {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x u : Plane) :
    Continuous (fun s : ℝ => ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_morrey_norm hφ x u) 0 1

lemma morrey_avg_le_iter {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x y : Plane) :
    let m := (1 / 2 : ℝ) • (x + y)
    let u := (1 / 2 : ℝ) • (y - x)
    ‖φ x - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ (m + s • perpVec u)‖ ≤
      (1 / 2 : ℝ) * (Real.sqrt 2 * ‖u‖) *
        ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ := by
  dsimp only
  set m := (1 / 2 : ℝ) • (x + y)
  set u := (1 / 2 : ℝ) • (y - x)
  have havg_eq : φ x - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ (m + s • perpVec u) =
      (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, (φ x - φ (m + s • perpVec u)) := by
    have hcont_s : Continuous (fun s : ℝ => φ (m + s • perpVec u)) :=
      (hφ.continuous).comp (continuous_const.add (continuous_id.smul continuous_const))
    have hint_s : IntervalIntegrable (fun s : ℝ => φ (m + s • perpVec u)) volume (-1) 1 :=
      hcont_s.intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_s, intervalIntegral.integral_const]
    norm_num
    ring
  rw [havg_eq, norm_mul, Real.norm_of_nonneg (by norm_num)]
  have hnorm_s := @intervalIntegral.norm_integral_le_integral_norm ℝ _ _ (-1 : ℝ) 1
    (fun s : ℝ => φ x - φ (m + s • perpVec u)) volume (by norm_num)
  have hint_diff : IntervalIntegrable (fun s : ℝ => φ x - φ (m + s • perpVec u)) volume (-1) 1 :=
    (continuous_const.sub ((hφ.continuous).comp (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable (-1) 1
  have hint_rhs : IntervalIntegrable (fun s : ℝ => Real.sqrt 2 * ‖u‖ *
      ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) volume (-1) 1 :=
    (continuous_const.mul (continuous_morrey_out hφ x u)).intervalIntegrable (-1) 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num) hint_diff.norm hint_rhs fun s hs => by
    rw [norm_sub_rev]
    exact morrey_ptwise_radial hφ x y hs
  rw [intervalIntegral.integral_const_mul] at hmono
  calc (1 / 2 : ℝ) * ‖∫ s in (-1 : ℝ)..1, φ x - φ (m + s • perpVec u)‖
      ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * ‖u‖ *
          ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) :=
        mul_le_mul_of_nonneg_left (hnorm_s.trans hmono) (by norm_num)
    _ = (1 / 2 : ℝ) * (Real.sqrt 2 * ‖u‖) *
          ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ := by ring

lemma morrey_iter_enn {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x u : Plane) :
    ENNReal.ofReal (∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) =
      ∫⁻ z in rectSet, ‖fderiv ℝ φ (morreyMap x u z)‖ₑ := by
  have hcont_fderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hm_enorm : Measurable fun z : Plane => ‖fderiv ℝ φ (morreyMap x u z)‖ₑ :=
    ((hcont_fderiv.comp (continuous_morreyMap x u)).enorm).measurable
  rw [lintegral_rectSet _ hm_enorm]
  have h_inner_eq : ∀ s : ℝ, ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ₑ =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) := by
    intro s
    have hcont_t : Continuous (fun t : ℝ => ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) :=
      (hcont_fderiv.comp ((continuous_morreyMap x u).comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> [exact continuous_id; exact continuous_const])))).norm
    have hint_t : IntegrableOn (fun t : ℝ => ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hcont_t.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hof := ofReal_integral_eq_lintegral_ofReal (hint_t.mono_set Ioo_subset_Ioc_self)
      (ae_of_all _ fun _ => norm_nonneg _)
    rw [hof]
    simp_rw [ofReal_norm]
  simp_rw [h_inner_eq]
  have hint_out : IntegrableOn (fun s : ℝ => ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖)
      (Ioc (-1) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      ((continuous_morrey_out hφ x u).intervalIntegrable (-1) 1)
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  refine ofReal_integral_eq_lintegral_ofReal (hint_out.mono_set Ioo_subset_Ioc_self) ?_
  filter_upwards with s
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _

lemma morrey_half_bound {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {p q : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hpq : p.HolderConjugate q)
    (hbound : eLpNorm (fderiv ℝ φ) (ENNReal.ofReal q) volume ≤ 1)
    {x y : Plane} (hxy : x ≠ y) :
    let m := (1 / 2 : ℝ) • (x + y)
    let u := (1 / 2 : ℝ) • (y - x)
    ‖φ x - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ (m + s • perpVec u)‖ ≤
      (Real.sqrt 2 / 2) * (1 / 2 : ℝ) ^ (1 - 2 / q) * (2 / (2 - p)) ^ (1 / p) *
        ‖x - y‖ ^ (1 - 2 / q) := by
  intro m u
  have hq : 2 < q := two_lt_of_holder hp hp₂ hpq
  have hu : u ≠ 0 := by
    intro h0
    apply hxy
    have : y - x = 0 := by
      have := congr_arg (fun v : Plane => (2 : ℝ) • v) h0
      simpa [u, smul_smul] using this
    exact (sub_eq_zero.mp this).symm
  have hle_iter := morrey_avg_le_iter hφ x y
  dsimp only at hle_iter
  have hiter_enn := morrey_iter_enn hφ x u
  have hholder := morrey_lintegral_bound hφ hp hp₂ hpq hbound x u hu
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have h2p_pos : 0 < 2 / (2 - p) := div_pos (by norm_num) (sub_pos.mpr hp₂)
  have hholder_real : ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ ≤
      (‖u‖ ^ 2) ^ (-(1 / q)) * (2 / (2 - p)) ^ (1 / p) := by
    rw [← hiter_enn] at hholder
    rw [ENNReal.ofReal_rpow_of_pos hu_pos, ENNReal.ofReal_rpow_of_pos h2p_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu_pos.le _)] at hholder
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
      (Real.rpow_nonneg h2p_pos.le _))).mp hholder
  have hu_norm : ‖u‖ = (1 / 2 : ℝ) * ‖x - y‖ := by
    simp only [u, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_sub_rev]
  calc ‖φ x - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ (m + s • perpVec u)‖
      ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * ‖u‖) *
          ∫ s in (-1 : ℝ)..1, ∫ t in (0 : ℝ)..1, ‖fderiv ℝ φ (morreyMap x u (WithLp.toLp 2 ![t, s]))‖ := hle_iter
    _ ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * ‖u‖) * ((‖u‖ ^ 2) ^ (-(1 / q)) * (2 / (2 - p)) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left hholder_real (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)))
    _ = (Real.sqrt 2 / 2) * (2 / (2 - p)) ^ (1 / p) * (‖u‖ * (‖u‖ ^ 2) ^ (-(1 / q))) := by ring
    _ = (Real.sqrt 2 / 2) * (1 / 2 : ℝ) ^ (1 - 2 / q) * (2 / (2 - p)) ^ (1 / p) * ‖x - y‖ ^ (1 - 2 / q) := by
        have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hxypos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hpow_u : ‖u‖ * (‖u‖ ^ 2) ^ (-(1 / q)) = ‖u‖ ^ (1 - 2 / q) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ‖u‖]
          rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hupos.le, ← Real.rpow_add hupos]
          congr 1
          push_cast
          ring
        rw [hpow_u, hu_norm, Real.mul_rpow (by norm_num) (norm_nonneg (x - y))]
        ring

lemma morrey_osc_bound {φ : Plane → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {p q : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hpq : p.HolderConjugate q)
    (hbound : eLpNorm (fderiv ℝ φ) (ENNReal.ofReal q) volume ≤ 1)
    (x y : Plane) :
    ‖φ x - φ y‖ ≤
      2 * ((Real.sqrt 2 / 2) * (1 / 2 : ℝ) ^ (1 - 2 / q) * (2 / (2 - p)) ^ (1 / p)) *
        ‖x - y‖ ^ (1 - 2 / q) := by
  by_cases hxy : x = y
  · subst hxy
    simp
    positivity
  · have hq : 2 < q := two_lt_of_holder hp hp₂ hpq
    have h1 := morrey_half_bound hφ hp hp₂ hpq hbound hxy
    have h2 := morrey_half_bound hφ hp hp₂ hpq hbound (Ne.symm hxy)
    have hm_symm : (1 / 2 : ℝ) • (y + x) = (1 / 2 : ℝ) • (x + y) := by rw [add_comm]
    have hu_symm : perpVec ((1 / 2 : ℝ) • (x - y)) = -perpVec ((1 / 2 : ℝ) • (y - x)) := by
      ext i
      fin_cases i <;> simp [perpVec] <;> ring
    have hint_symm : ∫ s in (-1 : ℝ)..1, φ ((1 / 2 : ℝ) • (y + x) + s • perpVec ((1 / 2 : ℝ) • (x - y))) =
        ∫ s in (-1 : ℝ)..1, φ ((1 / 2 : ℝ) • (x + y) + s • perpVec ((1 / 2 : ℝ) • (y - x))) := by
      simp_rw [hm_symm, hu_symm, smul_neg, ← neg_smul]
      simpa using (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
        (fun s : ℝ => φ ((1 / 2 : ℝ) • (x + y) + s • perpVec ((1 / 2 : ℝ) • (y - x)))))
    dsimp only at h1 h2
    rw [hint_symm, norm_sub_rev y x] at h2
    calc ‖φ x - φ y‖
        = ‖(φ x - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ ((1 / 2 : ℝ) • (x + y) + s • perpVec ((1 / 2 : ℝ) • (y - x)))) -
            (φ y - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ ((1 / 2 : ℝ) • (x + y) + s • perpVec ((1 / 2 : ℝ) • (y - x))))‖ := by
          ring_nf
      _ ≤ ‖φ x - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ ((1 / 2 : ℝ) • (x + y) + s • perpVec ((1 / 2 : ℝ) • (y - x)))‖ +
            ‖φ y - (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, φ ((1 / 2 : ℝ) • (x + y) + s • perpVec ((1 / 2 : ℝ) • (y - x)))‖ :=
          norm_sub_le _ _
      _ ≤ _ := by linarith

lemma exists_notMem_region {Ω : Set Plane} (U : Subdomain Ω) :
    ∃ x₀ : Plane, x₀ ∉ Region U := by
  obtain ⟨R, hR⟩ := U.property.2.1.isBounded.subset_ball 0
  refine ⟨WithLp.toLp 2 ![max R 0 + 1, 0], fun hx => ?_⟩
  have hmem := hR hx
  rw [Metric.mem_ball, dist_zero_right] at hmem
  have hnorm : ‖WithLp.toLp 2 ![max R 0 + 1, 0]‖ = max R 0 + 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq (by positivity : 0 ≤ max R 0 + 1)]
  linarith [le_max_left R 0]

lemma testClosure_compact {Ω : Set Plane} (U : Subdomain Ω) {p q : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (hpq : p.HolderConjugate q) :
    IsCompact (TestClosure U q) ∧
      ∃ B_U : ℝ, 0 ≤ B_U ∧ ∀ g ∈ TestClosure U q, ∀ x : Region U, g x ∈ Icc (-B_U) B_U := by
  have hq : 2 < q := two_lt_of_holder hp hp₂ hpq
  have hα : 0 < 1 - 2 / q := by
    have : 2 / q < 1 := (div_lt_one (by linarith)).mpr hq
    linarith
  let Cq : ℝ := 2 * ((Real.sqrt 2 / 2) * (1 / 2 : ℝ) ^ (1 - 2 / q) * (2 / (2 - p)) ^ (1 / p))
  have hCq : 0 ≤ Cq := by positivity
  obtain ⟨x₀, hx₀⟩ := exists_notMem_region U
  have hR_bdd : Bornology.IsBounded (insert x₀ (Region U)) :=
    U.property.2.1.isBounded.insert x₀
  obtain ⟨D, hD_pos, hD⟩ := hR_bdd.subset_ball_lt 0 0
  let B_U : ℝ := Cq * (2 * D) ^ (1 - 2 / q)
  have hB_U : 0 ≤ B_U := mul_nonneg hCq (Real.rpow_nonneg (by linarith) _)
  have h_in_s : ∀ (g : (Region U : Set Plane) →ᵇ ℝ) (x : Region U),
      g ∈ range (restrictTest U (q := q)) → g x ∈ Icc (-B_U) B_U := by
    rintro _ x ⟨φ, rfl⟩
    have hx₀_U : x₀ ∉ U.val := fun h => hx₀ (subset_closure h)
    have hx₀_supp : x₀ ∉ tsupport φ.val := fun h => hx₀_U (φ.property.2.2.1 h)
    have hφ0 : φ.val x₀ = 0 := image_eq_zero_of_notMem_tsupport hx₀_supp
    have hosc := morrey_osc_bound φ.property.1 hp hp₂ hpq φ.property.2.2.2.2 x.val x₀
    rw [hφ0, sub_zero] at hosc
    have hdist : ‖x.val - x₀‖ ≤ 2 * D := by
      have hx1 : dist x.val 0 < D := hD (mem_insert_of_mem x₀ x.property)
      have hx2 : dist x₀ 0 < D := hD (mem_insert x₀ (Region U))
      rw [← dist_eq_norm]
      calc dist x.val x₀ ≤ dist x.val 0 + dist x₀ 0 := dist_triangle_right _ _ _
        _ ≤ D + D := add_le_add hx1.le hx2.le
        _ = 2 * D := by ring
    have hbound : ‖φ.val x.val‖ ≤ B_U := by
      refine hosc.trans (mul_le_mul_of_nonneg_left ?_ hCq)
      exact Real.rpow_le_rpow (norm_nonneg _) hdist hα.le
    rw [Real.norm_eq_abs, abs_le] at hbound
    exact hbound
  have h_equi : Equicontinuous ((↑) : range (restrictTest U (q := q)) → Region U → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => Cq * r ^ (1 - 2 / q)) ?_ _ ?_
    · have htend : Filter.Tendsto (fun r : ℝ => r ^ (1 - 2 / q)) (nhds 0) (nhds ((0 : ℝ) ^ (1 - 2 / q))) :=
        (Real.continuous_rpow_const hα.le).continuousAt.tendsto
      rw [Real.zero_rpow hα.ne'] at htend
      simpa using htend.const_mul Cq
    · rintro y x ⟨_, ⟨φ, rfl⟩⟩
      have hosc := morrey_osc_bound φ.property.1 hp hp₂ hpq φ.property.2.2.2.2 y.val x.val
      change ‖(restrictTest U φ) y - (restrictTest U φ) x‖ ≤
        Cq * ‖y.val - x.val‖ ^ (1 - 2 / q) at hosc
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
      exact hosc
  have hcomp : IsCompact (TestClosure U q) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B_U) B_U) isCompact_Icc
      (range (restrictTest U (q := q))) h_in_s h_equi
  refine ⟨hcomp, B_U, hB_U, fun g hg x => ?_⟩
  exact (Metric.mem_of_closed' isClosed_Icc).2 fun ε hε =>
    let ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.1 hg ε hε
    ⟨h x, h_in_s h x hh, lt_of_le_of_lt (dist_coe_le_dist _) hdist⟩

noncomputable def pairingOnRegion {Ω : Set Plane} (U : Subdomain Ω) (f : Plane → ℝ)
    (g : (Region U : Set Plane) →ᵇ ℝ) : ℝ :=
  ∫ x in Region U, f x * (if hx : x ∈ Region U then g ⟨x, hx⟩ else 0)

lemma pairingOnRegion_restrictTest {Ω : Set Plane} (U : Subdomain Ω) (f : Plane → ℝ)
    {q : ℝ} (φ : Test U.val q) :
    pairingOnRegion U f (restrictTest U φ) = ∫ x in Region U, f x * φ.val x := by
  refine setIntegral_congr_fun isClosed_closure.measurableSet fun x hx => ?_
  simp [hx, restrictTest]

lemma integrableOn_pairing {Ω : Set Plane} (U : Subdomain Ω) {f : Plane → ℝ}
    (hf : IntegrableOn f (Region U) volume) (g : (Region U : Set Plane) →ᵇ ℝ) :
    IntegrableOn (fun x => f x * if hx : x ∈ Region U then g ⟨x, hx⟩ else 0) (Region U) volume := by
  rw [IntegrableOn]
  have hcont : ContinuousOn (fun x => if hx : x ∈ Region U then g ⟨x, hx⟩ else 0) (Region U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    ext x
    simp [x.property]
  have hmul := hf.bdd_mul (hcont.aestronglyMeasurable isClosed_closure.measurableSet)
    (ae_of_all _ fun x => by
      by_cases hx : x ∈ Region U
      · simpa [hx] using g.norm_coe_le_norm ⟨x, hx⟩
      · simp [hx, norm_nonneg])
  simpa only [mul_comm] using hmul

lemma pairingOnRegion_bound {Ω : Set Plane} (U : Subdomain Ω) {f : Plane → ℝ}
    (hf : IntegrableOn f (Region U) volume) (g : (Region U : Set Plane) →ᵇ ℝ) :
    ‖pairingOnRegion U f g‖ ≤ (∫ x in Region U, ‖f x‖) * ‖g‖ := by
  have hint_prod := integrableOn_pairing U hf g
  have hnorm_le : ‖pairingOnRegion U f g‖ ≤
      ∫ x in Region U, ‖f x‖ * ‖g‖ := by
    calc ‖pairingOnRegion U f g‖
        ≤ ∫ x in Region U, ‖f x * (if hx : x ∈ Region U then g ⟨x, hx⟩ else 0)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Region U, ‖f x‖ * ‖g‖ := by
          refine integral_mono hint_prod.norm (hf.norm.mul_const ‖g‖) fun x => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hx : x ∈ Region U
          · simpa [hx] using g.norm_coe_le_norm ⟨x, hx⟩
          · simp [hx, norm_nonneg]
  simpa [integral_mul_const] using hnorm_le

lemma pairingOnRegion_dist {Ω : Set Plane} (U : Subdomain Ω) {f : Plane → ℝ}
    (hf : IntegrableOn f (Region U) volume) (g₁ g₂ : (Region U : Set Plane) →ᵇ ℝ) :
    dist (pairingOnRegion U f g₁) (pairingOnRegion U f g₂) ≤
      (∫ x in Region U, ‖f x‖) * dist g₁ g₂ := by
  have hsub : pairingOnRegion U f g₁ - pairingOnRegion U f g₂ = pairingOnRegion U f (g₁ - g₂) := by
    have h1 := integrableOn_pairing U hf g₁
    have h2 := integrableOn_pairing U hf g₂
    rw [pairingOnRegion, pairingOnRegion, ← integral_sub h1 h2]
    refine setIntegral_congr_fun isClosed_closure.measurableSet fun x hx => ?_
    simp [hx, mul_sub]
  rw [dist_eq_norm, hsub]
  exact (pairingOnRegion_bound U hf (g₁ - g₂)).trans_eq (by rw [dist_eq_norm])

end OMA.P_mo_221404_c2

theorem OMA.solution : type_of% @OMA.S_mo_221404_c2.main := by
  intro Ω hΩ _ p q hp hp₂ hpq B hB hM
  classical
  have hU_data : ∀ U : Subdomain Ω,
      ∃ (M_U : ℝ) (B_U : ℝ), 0 ≤ M_U ∧ 0 ≤ B_U ∧
        (∀ f ∈ B, ∫ x in Region U, ‖f x‖ ≤ M_U) ∧
        IsCompact (TestClosure U q) ∧
        (∀ g ∈ TestClosure U q, ∀ x : Region U, g x ∈ Set.Icc (-B_U) B_U) := by
    intro U
    obtain ⟨M, hM_U⟩ := hM (Region U) U.property.2.2 U.property.2.1
    obtain ⟨hcomp, B_U, hB_U, hIn⟩ := OMA.P_mo_221404_c2.testClosure_compact U hp hp₂ hpq
    exact ⟨max M 0, B_U, le_max_right M 0, hB_U,
      fun f hf => (hM_U f hf).trans (le_max_left M 0), hcomp, hIn⟩
  choose M_U B_U hM_nn hB_nn hM_le hU_comp hU_in using hU_data
  let F : B → (∀ U : Subdomain Ω, TestClosure U q →ᵇ ℝ) := fun f U =>
    letI : CompactSpace (TestClosure U q) := isCompact_iff_compactSpace.mp (hU_comp U)
    BoundedContinuousFunction.mkOfCompact
      ⟨fun (g : TestClosure U q) => OMA.P_mo_221404_c2.pairingOnRegion U f.val g.val, by
        have hf_int := hB f.val f.property (Region U) U.property.2.2 U.property.2.1
        rw [continuous_iff_continuousAt]
        intro (g₀ : TestClosure U q)
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε / (M_U U + 1), div_pos hε (by linarith [hM_nn U]), fun (g : TestClosure U q) hg => ?_⟩
        have hdist := OMA.P_mo_221404_c2.pairingOnRegion_dist U hf_int g.val g₀.val
        have hnorm_le : ∫ x in Region U, ‖f.val x‖ ≤ M_U U := hM_le U f.val f.property
        have hg' : dist g.val g₀.val < ε / (M_U U + 1) := hg
        calc dist (OMA.P_mo_221404_c2.pairingOnRegion U f.val g.val)
                (OMA.P_mo_221404_c2.pairingOnRegion U f.val g₀.val)
            ≤ (∫ x in Region U, ‖f.val x‖) * dist g.val g₀.val := hdist
          _ ≤ M_U U * dist g.val g₀.val := mul_le_mul_of_nonneg_right hnorm_le dist_nonneg
          _ ≤ M_U U * (ε / (M_U U + 1)) :=
              mul_le_mul_of_nonneg_left hg'.le (hM_nn U)
          _ < 1 * ε := by
              rw [show M_U U * (ε / (M_U U + 1)) = (M_U U / (M_U U + 1)) * ε by ring]
              exact mul_lt_mul_of_pos_right ((div_lt_one (by linarith [hM_nn U])).mpr (by linarith [hM_nn U])) hε
          _ = ε := one_mul ε⟩
  refine ⟨F, ?_, ?_⟩
  · intro f U φ
    exact OMA.P_mo_221404_c2.pairingOnRegion_restrictTest U f.val φ
  · have hcoord_comp : ∀ U : Subdomain Ω,
        IsCompact (closure (Set.range (fun f : B => F f U))) := by
      intro U
      let _inst : CompactSpace (TestClosure U q) := isCompact_iff_compactSpace.mp (hU_comp U)
      refine BoundedContinuousFunction.arzela_ascoli
        (Set.Icc (-(M_U U * B_U U)) (M_U U * B_U U)) isCompact_Icc
        (Set.range (fun f : B => F f U)) ?_ ?_
      · rintro _ g ⟨f, rfl⟩
        have hf_int := hB f.val f.property (Region U) U.property.2.2 U.property.2.1
        have hbd := OMA.P_mo_221404_c2.pairingOnRegion_bound U hf_int g.val
        have hg_norm : ‖g.val‖ ≤ B_U U := by
          rw [BoundedContinuousFunction.norm_le (hB_nn U)]
          intro x
          have hx := hU_in U g.val g.property x
          rw [Real.norm_eq_abs, abs_le]
          exact hx
        have hval : ‖OMA.P_mo_221404_c2.pairingOnRegion U f.val g.val‖ ≤ M_U U * B_U U := by
          calc ‖OMA.P_mo_221404_c2.pairingOnRegion U f.val g.val‖
              ≤ (∫ x in Region U, ‖f.val x‖) * ‖g.val‖ := hbd
            _ ≤ M_U U * ‖g.val‖ := mul_le_mul_of_nonneg_right (hM_le U f.val f.property) (norm_nonneg _)
            _ ≤ M_U U * B_U U := mul_le_mul_of_nonneg_left hg_norm (hM_nn U)
        rw [Real.norm_eq_abs, abs_le] at hval
        exact hval
      · refine Metric.equicontinuous_of_continuity_modulus (fun r => M_U U * r)
          (by simpa using ((continuous_const_mul (M_U U)).continuousAt (x := (0 : ℝ))).tendsto) _ ?_
        rintro (g : TestClosure U q) (g₀ : TestClosure U q) ⟨_, ⟨f, rfl⟩⟩
        have hf_int := hB f.val f.property (Region U) U.property.2.2 U.property.2.1
        have hdist := OMA.P_mo_221404_c2.pairingOnRegion_dist U hf_int g.val g₀.val
        have hg_dist : dist g.val g₀.val = dist g g₀ := rfl
        exact hdist.trans (mul_le_mul_of_nonneg_right (hM_le U f.val f.property) dist_nonneg)
    have hpi_comp : IsCompact (Set.pi Set.univ fun U : Subdomain Ω =>
        closure (Set.range (fun f : B => F f U))) :=
      isCompact_univ_pi hcoord_comp
    refine IsCompact.of_isClosed_subset hpi_comp isClosed_closure ?_
    refine closure_minimal ?_ hpi_comp.isClosed
    rintro _ ⟨f, rfl⟩ U _
    exact subset_closure ⟨f, rfl⟩
