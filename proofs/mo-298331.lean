import OMAStatements.S_mo_298331

-- Proof of mo-298331: Distribution of random hyperplanes in projective spaces
-- and the conic secant / tangent specialization.
-- All 7 conjuncts proved elementarily via polar coordinates, exponential substitution,
-- exact u |-> -w/u inversion symmetry, linear determinant scaling on C,
-- dominated convergence, and 1D polar-Laplacian integration by parts.

namespace OMA.P_mo_298331

open OMA.S_mo_298331 MeasureTheory Filter Set Complex
open scoped BigOperators ENNReal Topology Real

/-! ## Section 0: Small reusable measure helpers -/

private lemma measurable_flattenedSample : Measurable flattenedSample := by
  unfold flattenedSample; fun_prop

private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  have heq : Complex.polarCoord.symm =
      fun p : ℝ × ℝ => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
    funext Complex.polarCoord_symm_apply
  rw [heq]; fun_prop

private lemma measurable_complex_polarCoord_symm : Measurable Complex.polarCoord.symm :=
  continuous_complex_polarCoord_symm.measurable

private lemma measurePreserving_sub_left_real (a : ℝ) :
    MeasurePreserving (fun x : ℝ => a - x) volume volume := by
  have h : (fun x : ℝ => a - x) = (fun x => a + x) ∘ (fun x => -x) := by
    funext x; dsimp [Function.comp]; ring
  rw [h]
  exact (measurePreserving_add_left volume a).comp (Measure.measurePreserving_neg volume)

private lemma periodic_lintegral_Ioc_eq {f : ℝ → ℝ≥0∞} {T : ℝ} (hT : 0 < T)
    (hf : Function.Periodic f T) (a b : ℝ) :
    ∫⁻ x in Ioc a (a + T), f x = ∫⁻ x in Ioc b (b + T), f x := by
  have hf_zsmul : ∀ (k : ℤ) (x : ℝ), f (x + (k : ℝ) * T) = f x := by
    have hnat : ∀ (n : ℕ) (x : ℝ), f (x + (n : ℝ) * T) = f x := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [show x + ((n + 1 : ℕ) : ℝ) * T = (x + (n : ℝ) * T) + T by push_cast; ring, hf, ih]
    intro k x
    cases k with
    | ofNat n => simpa using hnat n x
    | negSucc n =>
      have h1 := hnat (n + 1) (x + (Int.negSucc n : ℝ) * T)
      have h0 : x + (Int.negSucc n : ℝ) * T + ((n + 1 : ℕ) : ℝ) * T = x := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [h0] at h1; exact h1.symm
  let k : ℤ := ⌊(a - b) / T⌋
  let a' : ℝ := a - (k : ℝ) * T
  have ha'_eq : ∫⁻ x in Ioc a (a + T), f x = ∫⁻ x in Ioc a' (a' + T), f x := by
    have hmp := measurePreserving_add_right volume ((k : ℝ) * T)
    have hpre : (fun x : ℝ => x + (k : ℝ) * T) ⁻¹' Ioc a (a + T) = Ioc a' (a' + T) := by
      ext x; simp only [mem_preimage, mem_Ioc, a']; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hcomp := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight _).measurableEmbedding
      f (Ioc a (a + T))
    rw [hpre] at hcomp
    have hcomp' : ∫⁻ x in Ioc a' (a' + T), f x = ∫⁻ x in Ioc a (a + T), f x := by
      simpa [hf_zsmul k] using hcomp
    exact hcomp'.symm
  rw [ha'_eq]
  have hlo : b ≤ a' := by
    have := (le_div_iff₀ hT).mp (Int.floor_le ((a - b) / T))
    dsimp [a', k]; linarith
  have hhi : a' ≤ b + T := by
    have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((a - b) / T))
    dsimp [a', k]; linarith
  have hsplit1 : Ioc a' (a' + T) = Ioc a' (b + T) ∪ Ioc (b + T) (a' + T) :=
    (Ioc_union_Ioc_eq_Ioc hhi (by linarith)).symm
  have hsplit2 : Ioc b (b + T) = Ioc b a' ∪ Ioc a' (b + T) :=
    (Ioc_union_Ioc_eq_Ioc hlo hhi).symm
  rw [hsplit1, hsplit2,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  have hshift : ∫⁻ x in Ioc (b + T) (a' + T), f x = ∫⁻ x in Ioc b a', f x := by
    have hmp := measurePreserving_add_right volume T
    have hpre : (fun x : ℝ => x + T) ⁻¹' Ioc (b + T) (a' + T) = Ioc b a' := by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hcomp := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight T).measurableEmbedding
      f (Ioc (b + T) (a' + T))
    rw [hpre] at hcomp
    calc ∫⁻ x in Ioc (b + T) (a' + T), f x
        = ∫⁻ x in Ioc b a', f (x + T) := hcomp.symm
      _ = ∫⁻ x in Ioc b a', f x := lintegral_congr fun x => hf x
  rw [hshift, add_comm]

/-! ## Section 1: Parameter density and probability law (Part 2) -/

private lemma parameterDensity_pos (a : ℂ) : 0 < parameterDensity a := by
  unfold parameterDensity; positivity

private lemma parameterDensity_nonneg (a : ℂ) : 0 ≤ parameterDensity a :=
  (parameterDensity_pos a).le

private lemma parameterDensity_le (a : ℂ) : parameterDensity a ≤ (Real.pi)⁻¹ := by
  unfold parameterDensity
  rw [one_div]
  refine inv_anti₀ Real.pi_pos ?_
  have h1 : (1 : ℝ) ≤ (1 + ‖a‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖a‖]
  nlinarith [Real.pi_pos]

private lemma continuous_parameterDensity : Continuous parameterDensity := by
  unfold parameterDensity
  refine continuous_const.div ?_ (fun a => by positivity)
  exact continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).pow 2)

private lemma measurable_parameterDensity : Measurable parameterDensity :=
  continuous_parameterDensity.measurable

private lemma parameterDensity_lipschitz (a b : ℂ) :
    |parameterDensity a - parameterDensity b| ≤ (2 / Real.pi) * ‖a - b‖ := by
  let h : ℝ → ℝ := fun t => ((1 + t ^ 2) ^ 2)⁻¹
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (-4 * t / (1 + t ^ 2) ^ 3) t := by
    intro t
    have hpos : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
      have hi : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
      have hp := hi.pow 2
      have heq : ((2 : ℕ) : ℝ) * (1 + t ^ 2) ^ (2 - 1) * (2 * t) = 2 * (1 + t ^ 2) * (2 * t) := by
        push_cast; ring
      rwa [heq] at hp
    have hinv := h1.inv hpos
    have heq : -(2 * (1 + t ^ 2) * (2 * t)) / ((1 + t ^ 2) ^ 2) ^ 2 = -4 * t / (1 + t ^ 2) ^ 3 := by
      field_simp; ring
    rwa [heq] at hinv
  have hh_bound : ∀ t : ℝ, ‖-4 * t / (1 + t ^ 2) ^ 3‖ ≤ 2 := by
    intro t
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3),
        div_le_iff₀ (by positivity)]
    have h1 : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have h2 : 1 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
    have h3 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 3 := by nlinarith [sq_nonneg t]
    have h4 : |-4 * t| = 4 * |t| := by rw [abs_mul]; norm_num
    linarith
  have hmvt : ‖h ‖a‖ - h ‖b‖‖ ≤ 2 * ‖‖a‖ - ‖b‖‖ :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hh_deriv t).hasDerivWithinAt) (fun t _ => hh_bound t) (mem_univ _) (mem_univ _)
  have hdiff : parameterDensity a - parameterDensity b = (Real.pi)⁻¹ * (h ‖a‖ - h ‖b‖) := by
    unfold parameterDensity; dsimp [h]; field_simp
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have hab : ‖‖a‖ - ‖b‖‖ ≤ ‖a - b‖ := by
    rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le a b
  rw [Real.norm_eq_abs] at hmvt
  calc Real.pi⁻¹ * |h ‖a‖ - h ‖b‖|
      ≤ Real.pi⁻¹ * (2 * ‖a - b‖) := by gcongr; exact le_trans hmvt (by gcongr)
    _ = 2 / Real.pi * ‖a - b‖ := by ring

private lemma hasDerivAt_neg_inv_two_pi_one_add_sq (r : ℝ) :
    HasDerivAt (fun x : ℝ => -(2 * Real.pi * (1 + x ^ 2))⁻¹)
      (r / (Real.pi * (1 + r ^ 2) ^ 2)) r := by
  have hpos : 2 * Real.pi * (1 + r ^ 2) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (1 + x ^ 2)) (4 * Real.pi * r) r := by
    have hi : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (1 : ℝ)
    have hmul := hi.const_mul (2 * Real.pi)
    have heq : 2 * Real.pi * (2 * r) = 4 * Real.pi * r := by ring
    rwa [heq] at hmul
  have h2 := (h1.inv hpos).neg
  have heq : -(-(4 * Real.pi * r) / (2 * Real.pi * (1 + r ^ 2)) ^ 2) =
      r / (Real.pi * (1 + r ^ 2) ^ 2) := by field_simp; ring
  rwa [heq] at h2

private lemma tendsto_neg_inv_two_pi_one_add_sq_atTop :
    Tendsto (fun x : ℝ => -(2 * Real.pi * (1 + x ^ 2))⁻¹) atTop (𝓝 0) := by
  have hbot : Tendsto (fun r : ℝ => 2 * Real.pi * (1 + r ^ 2)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  simpa using (tendsto_inv_atTop_zero.comp hbot).neg

private lemma integral_r_div_one_add_sq_sq_Ioi :
    ∫ r in Ioi (0 : ℝ), r / (Real.pi * (1 + r ^ 2) ^ 2) = (2 * Real.pi)⁻¹ := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (a := (0 : ℝ))
    (fun r _ => hasDerivAt_neg_inv_two_pi_one_add_sq r)
    (fun r hr => by have hr0 : 0 < r := hr; positivity)
    tendsto_neg_inv_two_pi_one_add_sq_atTop
  simpa using h

private lemma lintegral_parameterDensity :
    ∫⁻ a : ℂ, ENNReal.ofReal (parameterDensity a) = 1 := by
  rw [← Complex.lintegral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod, setLIntegral_prod]
  · have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • ENNReal.ofReal (parameterDensity (Complex.polarCoord.symm (r, θ))) =
        ENNReal.ofReal (2 * Real.pi * (r / (Real.pi * (1 + r ^ 2) ^ 2))) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • ENNReal.ofReal (parameterDensity (Complex.polarCoord.symm (r, θ))) =
          ENNReal.ofReal (r / (Real.pi * (1 + r ^ 2) ^ 2)) := by
        intro θ _
        unfold parameterDensity
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr0, smul_eq_mul,
            ← ENNReal.ofReal_mul hr0.le]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const,
          Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
          ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hint : IntegrableOn (fun r : ℝ => r / (Real.pi * (1 + r ^ 2) ^ 2)) (Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg'
        (fun r _ => hasDerivAt_neg_inv_two_pi_one_add_sq r)
        (fun r hr => by have hr0 : 0 < r := hr; positivity)
        tendsto_neg_inv_two_pi_one_add_sq_atTop
    have hint2 : IntegrableOn (fun r : ℝ => 2 * Real.pi * (r / (Real.pi * (1 + r ^ 2) ^ 2)))
        (Ioi 0) volume := hint.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint2
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by have hr0 : 0 < r := hr; positivity)]
    rw [integral_const_mul, integral_r_div_one_add_sq_sq_Ioi,
        mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  · refine (measurable_fst.ennreal_ofReal.mul ?_).aemeasurable
    exact (measurable_parameterDensity.comp measurable_complex_polarCoord_symm).ennreal_ofReal

private lemma isProbabilityMeasure_parameterLaw : IsProbabilityMeasure parameterLaw := by
  constructor
  rw [parameterLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_parameterDensity

private lemma integrable_parameterDensity : Integrable parameterDensity volume := by
  refine ⟨continuous_parameterDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have heq : (fun a : ℂ => ‖parameterDensity a‖ₑ) = fun a => ENNReal.ofReal (parameterDensity a) := by
    ext a; exact Real.enorm_eq_ofReal (parameterDensity_nonneg a)
  rw [heq, lintegral_parameterDensity]
  exact ENNReal.one_lt_top

private lemma integral_parameterDensity : ∫ a : ℂ, parameterDensity a = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal integrable_parameterDensity
    (Eventually.of_forall parameterDensity_nonneg)
  rw [lintegral_parameterDensity] at h
  have hnn : 0 ≤ ∫ a : ℂ, parameterDensity a := integral_nonneg parameterDensity_nonneg
  have := congr_arg ENNReal.toReal h
  simpa [ENNReal.toReal_ofReal hnn] using this

/-! ## Section 2: Complex linear scaling and polar inversion symmetry -/

private lemma det_mulLeft_complex (c : ℂ) :
    LinearMap.det (LinearMap.mulLeft ℝ c) = ‖c‖ ^ 2 := by
  let b := Complex.basisOneI
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hrepr : ∀ z : ℂ, (b.repr z) 0 = z.re ∧ (b.repr z) 1 = z.im := fun z => by
    constructor <;> simp [b, Complex.coe_basisOneI_repr]
  have h0 : b 0 = 1 := by simp [b, Complex.coe_basisOneI]
  have h1 : b 1 = Complex.I := by simp [b, Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, h0, h1, mul_one,
    (hrepr c).1, (hrepr c).2, (hrepr (c * Complex.I)).1, (hrepr (c * Complex.I)).2,
    Complex.mul_I_re, Complex.mul_I_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma lintegral_comp_mul_left_complex {c : ℂ} (hc : c ≠ 0)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ b : ℂ, g (c * b) ∂volume = ENNReal.ofReal (‖c‖ ^ 2)⁻¹ * ∫⁻ w : ℂ, g w ∂volume := by
  let f : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ c
  have hdet : LinearMap.det f = ‖c‖ ^ 2 := det_mulLeft_complex c
  have hdet_ne : LinearMap.det f ≠ 0 := by rw [hdet]; positivity
  have hmap : Measure.map f volume = ENNReal.ofReal |(LinearMap.det f)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  have hmeas : Measurable f := (continuous_const.mul continuous_id).measurable
  have h := lintegral_map (μ := volume) hg hmeas
  rw [hmap, lintegral_smul_measure, hdet, abs_of_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hc) 2))] at h
  exact h.symm

private lemma polar_exp_lintegral (g : ℂ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u : ℂ, g u / ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ t : ℝ, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        g (Complex.polarCoord.symm (Real.exp t, θ)) := by
  rw [← Complex.lintegral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod, setLIntegral_prod]
  · have hsimp : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r • (g (Complex.polarCoord.symm (r, θ)) /
            ENNReal.ofReal (‖Complex.polarCoord.symm (r, θ)‖ ^ 2)) =
        ENNReal.ofReal r⁻¹ *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (r, θ)) := by
      intro r hr
      have hr0 : 0 < r := hr
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr0, smul_eq_mul, div_eq_mul_inv,
          ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < r ^ 2),
          mul_comm (g _), ← mul_assoc, ← ENNReal.ofReal_mul hr0.le]
      congr 1; congr 1; field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioi hsimp]
    have heq_img : Ioi (0 : ℝ) = Real.exp '' univ := by
      ext r; simp only [mem_Ioi, mem_image, mem_univ, true_and]
      exact ⟨fun hr => ⟨Real.log r, Real.exp_log hr⟩, fun ⟨t, ht⟩ => ht ▸ Real.exp_pos t⟩
    rw [heq_img, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
    simp only [Measure.restrict_univ]
    refine lintegral_congr fun t => ?_
    rw [abs_of_pos (Real.exp_pos t), ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos t).le,
        mul_inv_cancel₀ (Real.exp_pos t).ne', ENNReal.ofReal_one, one_mul]
  · refine (measurable_fst.ennreal_ofReal.smul ?_).aemeasurable
    exact (hg.comp measurable_complex_polarCoord_symm).div
      ((continuous_norm.comp continuous_complex_polarCoord_symm).pow 2).measurable.ennreal_ofReal

private lemma lintegral_inv_symm_complex {w : ℂ} (hw : w ≠ 0) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : ℂ, g u / ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ v : ℂ, g (-w / v) / ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [polar_exp_lintegral g hg, polar_exp_lintegral (fun v => g (-w / v)) (hg.comp (by fun_prop))]
  have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
  let t0 : ℝ := Real.log ‖-w‖
  let α : ℝ := Complex.arg (-w)
  have hnw_eq : -w = (Real.exp t0 : ℂ) * Complex.exp (α * Complex.I) := by
    dsimp [t0, α]
    rw [Real.exp_log (norm_pos_iff.mpr hnw)]
    exact (Complex.norm_mul_exp_arg_mul_I (-w)).symm
  have hpolar_exp : ∀ s θ : ℝ,
      Complex.polarCoord.symm (Real.exp s, θ) = (Real.exp s : ℂ) * Complex.exp (θ * Complex.I) := by
    intro s θ
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hdiv : ∀ t θ : ℝ,
      -w / Complex.polarCoord.symm (Real.exp t, θ) =
        Complex.polarCoord.symm (Real.exp (t0 - t), α - θ) := by
    intro t θ
    rw [hnw_eq, hpolar_exp, hpolar_exp, Real.exp_sub]
    have h1 : Complex.exp (((α - θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (α * Complex.I) / Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_sub]; congr 1; push_cast; ring
    rw [h1, Complex.ofReal_div]
    ring
  simp_rw [hdiv]
  have hper : ∀ s : ℝ,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (Real.exp s, α - θ)) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (Real.exp s, θ)) := by
    intro s
    let hθ : ℝ → ℝ≥0∞ := fun θ => g (Complex.polarCoord.symm (Real.exp s, θ))
    have hθ_per : Function.Periodic hθ (2 * Real.pi) := fun θ => by
      dsimp [hθ]; congr 1; rw [hpolar_exp, hpolar_exp]; congr 1
      rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hθ_meas : Measurable hθ :=
      hg.comp (measurable_complex_polarCoord_symm.comp (measurable_const.prodMk measurable_id))
    have hmp := measurePreserving_sub_left_real α
    have hpre : (fun θ : ℝ => α - θ) ⁻¹' Ioo (α - Real.pi) (α + Real.pi) = Ioo (-Real.pi) Real.pi := by
      ext θ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have h1 : ∫⁻ θ in Ioo (-Real.pi) Real.pi, hθ (α - θ) =
        ∫⁻ θ in Ioo (α - Real.pi) (α + Real.pi), hθ θ := by
      have hc := hmp.setLIntegral_comp_preimage_emb
        (Homeomorph.subLeft α).toMeasurableEquiv.measurableEmbedding hθ
        (Ioo (α - Real.pi) (α + Real.pi))
      rw [hpre] at hc; exact hc
    change ∫⁻ θ in Ioo (-Real.pi) Real.pi, hθ (α - θ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, hθ θ
    rw [h1,
        setLIntegral_congr (Ioo_ae_eq_Ioc (a := α - Real.pi) (b := α + Real.pi)),
        setLIntegral_congr (Ioo_ae_eq_Ioc (a := -Real.pi) (b := Real.pi))]
    have hadd := periodic_lintegral_Ioc_eq (by positivity : 0 < 2 * Real.pi) hθ_per
      (α - Real.pi) (-Real.pi)
    rw [show α - Real.pi + 2 * Real.pi = α + Real.pi by ring,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] at hadd
    exact hadd
  simp_rw [hper]
  exact ((measurePreserving_sub_left_real t0).lintegral_comp_emb
    (Homeomorph.subLeft t0).toMeasurableEquiv.measurableEmbedding _).symm

private lemma lintegral_inv_symm_subset {w : ℂ} (hw : w ≠ 0) {S : Set ℂ} (hS : MeasurableSet S)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u in S, g u / ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ v in {v | -w / v ∈ S}, g (-w / v) / ENNReal.ofReal (‖v‖ ^ 2) := by
  have h1 := lintegral_inv_symm_complex hw (g := S.indicator g) (hg.indicator hS)
  have hlhs : ∫⁻ u : ℂ, S.indicator g u / ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ u in S, g u / ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ S <;> simp [hu]
  have hrhs : ∫⁻ v : ℂ, S.indicator g (-w / v) / ENNReal.ofReal (‖v‖ ^ 2) =
      ∫⁻ v in {v | -w / v ∈ S}, g (-w / v) / ENNReal.ofReal (‖v‖ ^ 2) := by
    have hmeas : MeasurableSet {v : ℂ | -w / v ∈ S} := hS.preimage (by fun_prop)
    rw [← lintegral_indicator hmeas]
    refine lintegral_congr fun v => ?_
    by_cases hv : -w / v ∈ S <;> simp [hv]
  rwa [hlhs, hrhs] at h1

private lemma norm_sphere_measure_zero (r : ℝ) : volume {u : ℂ | ‖u‖ = r} = 0 := by
  have hS : MeasurableSet {u : ℂ | ‖u‖ = r} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [← setLIntegral_one, ← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod, setLIntegral_prod]
  · have hinner : ∀ ρ ∈ Ioi (0 : ℝ),
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ • ({u : ℂ | ‖u‖ = r}).indicator (1 : ℂ → ℝ≥0∞)
            (Complex.polarCoord.symm (ρ, θ)) =
        ({r} : Set ℝ).indicator (fun ρ => ENNReal.ofReal (2 * Real.pi * ρ)) ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      by_cases heq : ρ = r
      · subst heq
        rw [indicator_of_mem (mem_singleton _)]
        have hc : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ρ • ({u : ℂ | ‖u‖ = ρ}).indicator (1 : ℂ → ℝ≥0∞)
              (Complex.polarCoord.symm (ρ, θ)) = ENNReal.ofReal ρ := by
          intro θ _; simp [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
        rw [setLIntegral_congr_fun measurableSet_Ioo hc, setLIntegral_const,
            Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
            ← ENNReal.ofReal_mul hρ0.le, mul_comm]
      · rw [indicator_of_notMem (by simp [heq])]
        have hc : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal ρ • ({u : ℂ | ‖u‖ = r}).indicator (1 : ℂ → ℝ≥0∞)
              (Complex.polarCoord.symm (ρ, θ)) = 0 := by
          intro θ _; simp [Complex.norm_polarCoord_symm, abs_of_pos hρ0, heq]
        rw [setLIntegral_congr_fun measurableSet_Ioo hc, lintegral_zero]
    have houter : ∫⁻ ρ in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ • ({u : ℂ | ‖u‖ = r}).indicator (1 : ℂ → ℝ≥0∞)
            (Complex.polarCoord.symm (ρ, θ)) =
        ∫⁻ ρ in Ioi (0 : ℝ),
          ({r} : Set ℝ).indicator (fun ρ => ENNReal.ofReal (2 * Real.pi * ρ)) ρ :=
      setLIntegral_congr_fun measurableSet_Ioi hinner
    have hzero : ∫⁻ ρ in Ioi (0 : ℝ),
          ({r} : Set ℝ).indicator (fun ρ => ENNReal.ofReal (2 * Real.pi * ρ)) ρ = 0 := by
      rw [lintegral_indicator (measurableSet_singleton r),
          Measure.restrict_restrict (measurableSet_singleton r)]
      exact setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left Real.volume_singleton)
    exact (houter.trans hzero)
  · refine (measurable_fst.ennreal_ofReal.smul ?_).aemeasurable
    exact (measurable_const.indicator hS).comp measurable_complex_polarCoord_symm

private lemma integral_inv_symm_subset {w : ℂ} (hw : w ≠ 0) {S : Set ℂ} (hS : MeasurableSet S)
    {g : ℂ → ℝ} (hg : Measurable g) (hgnn : ∀ u, 0 ≤ g u) :
    ∫ u in S, g u / ‖u‖ ^ 2 = ∫ v in {v | -w / v ∈ S}, g (-w / v) / ‖v‖ ^ 2 := by
  have hlin := lintegral_inv_symm_subset hw hS hg.ennreal_ofReal
  have hne0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
    rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
  have hl_eq : ∫⁻ u in S, ENNReal.ofReal (g u / ‖u‖ ^ 2) =
      ∫⁻ v in {v | -w / v ∈ S}, ENNReal.ofReal (g (-w / v) / ‖v‖ ^ 2) := by
    have h1 : ∫⁻ u in S, ENNReal.ofReal (g u / ‖u‖ ^ 2) =
        ∫⁻ u in S, ENNReal.ofReal (g u) / ENNReal.ofReal (‖u‖ ^ 2) :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun u hu =>
        ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hu) 2)))
    have h2 : ∫⁻ v in {v | -w / v ∈ S}, ENNReal.ofReal (g (-w / v) / ‖v‖ ^ 2) =
        ∫⁻ v in {v | -w / v ∈ S}, ENNReal.ofReal (g (-w / v)) / ENNReal.ofReal (‖v‖ ^ 2) :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun v hv =>
        ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hv) 2)))
    rw [h1, h2]; exact hlin
  have hi_iff : IntegrableOn (fun u => g u / ‖u‖ ^ 2) S volume ↔
      IntegrableOn (fun v => g (-w / v) / ‖v‖ ^ 2) {v | -w / v ∈ S} volume := by
    constructor <;> intro hi
    · refine ⟨((hg.comp (by fun_prop)).div (continuous_norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have : ∫⁻ v in {v | -w / v ∈ S}, ‖g (-w / v) / ‖v‖ ^ 2‖ₑ =
          ∫⁻ u in S, ‖g u / ‖u‖ ^ 2‖ₑ := by
        simpa [Real.enorm_eq_ofReal (div_nonneg (hgnn _) (sq_nonneg _))] using hl_eq.symm
      rw [this]; exact hi.hasFiniteIntegral
    · refine ⟨(hg.div (continuous_norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have : ∫⁻ u in S, ‖g u / ‖u‖ ^ 2‖ₑ =
          ∫⁻ v in {v | -w / v ∈ S}, ‖g (-w / v) / ‖v‖ ^ 2‖ₑ := by
        simpa [Real.enorm_eq_ofReal (div_nonneg (hgnn _) (sq_nonneg _))] using hl_eq
      rw [this]; exact hi.hasFiniteIntegral
  by_cases hi : IntegrableOn (fun u => g u / ‖u‖ ^ 2) S volume
  · have hi2 := hi_iff.mp hi
    have h1 := ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun u => div_nonneg (hgnn u) (sq_nonneg _))
    have h2 := ofReal_integral_eq_lintegral_ofReal hi2
      (Eventually.of_forall fun v => div_nonneg (hgnn _) (sq_nonneg _))
    rw [hl_eq, ← h2] at h1
    have hnn1 : 0 ≤ ∫ u in S, g u / ‖u‖ ^ 2 :=
      integral_nonneg fun u => div_nonneg (hgnn u) (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ v in {v | -w / v ∈ S}, g (-w / v) / ‖v‖ ^ 2 :=
      integral_nonneg fun v => div_nonneg (hgnn _) (sq_nonneg _)
    have := congr_arg ENNReal.toReal h1
    simpa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] using this
  · rw [integral_undef hi, integral_undef (mt hi_iff.mpr hi)]

private lemma ann_integral_radial {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : Measurable f) (hfnn : ∀ r, a < r → r < b → 0 ≤ f r)
    (hfi : IntegrableOn (fun r => f r / r) (Ioo a b) volume) :
    ∫ u in {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b}, f ‖u‖ / ‖u‖ ^ 2 =
      2 * Real.pi * ∫ r in Ioo a b, f r / r := by
  let S : Set ℂ := {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hlin : ∫⁻ u in S, ENNReal.ofReal (f ‖u‖ / ‖u‖ ^ 2) =
      ENNReal.ofReal (2 * Real.pi * ∫ r in Ioo a b, f r / r) := by
    rw [← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm,
        show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
        Measure.volume_eq_prod, setLIntegral_prod]
    · have hinner : ∀ r ∈ Ioi (0 : ℝ),
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • S.indicator (fun u => ENNReal.ofReal (f ‖u‖ / ‖u‖ ^ 2))
              (Complex.polarCoord.symm (r, θ)) =
          (Ioo a b).indicator (fun r => ENNReal.ofReal (2 * Real.pi * (f r / r))) r := by
        intro r hr
        have hr0 : 0 < r := hr
        have hmem_iff : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) ∈ S ↔ r ∈ Ioo a b := by
          intro θ; simp [S, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        by_cases hrm : r ∈ Ioo a b
        · rw [indicator_of_mem hrm]
          have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r • S.indicator (fun u => ENNReal.ofReal (f ‖u‖ / ‖u‖ ^ 2))
                (Complex.polarCoord.symm (r, θ)) = ENNReal.ofReal (f r / r) := by
            intro θ _
            rw [indicator_of_mem ((hmem_iff θ).mpr hrm), Complex.norm_polarCoord_symm,
                abs_of_pos hr0, smul_eq_mul, ← ENNReal.ofReal_mul hr0.le]
            congr 1; field_simp
          rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const,
              Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
              ← ENNReal.ofReal_mul (div_nonneg (hfnn r hrm.1 hrm.2) hr0.le), mul_comm]
        · rw [indicator_of_notMem hrm]
          have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r • S.indicator (fun u => ENNReal.ofReal (f ‖u‖ / ‖u‖ ^ 2))
                (Complex.polarCoord.symm (r, θ)) = 0 := by
            intro θ _
            rw [indicator_of_notMem (mt (hmem_iff θ).mp hrm), smul_zero]
          rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
          lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          show Ioo a b ∩ Ioi 0 = Ioo a b from inter_eq_left.mpr fun (r : ℝ) (hr : r ∈ Ioo a b) => lt_trans ha hr.1]
      rw [← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul (2 * Real.pi))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
          mul_nonneg (by positivity) (div_nonneg (hfnn r hr.1 hr.2) (lt_trans ha hr.1).le))]
      rw [integral_const_mul]
    · refine (measurable_fst.ennreal_ofReal.smul ?_).aemeasurable
      exact (((hf.comp continuous_norm.measurable).div
        (continuous_norm.pow 2).measurable).ennreal_ofReal.indicator hS).comp
        measurable_complex_polarCoord_symm
  have hnn_ae : ∀ᵐ u ∂volume.restrict S, 0 ≤ f ‖u‖ / ‖u‖ ^ 2 :=
    ae_restrict_of_forall_mem hS fun u hu => div_nonneg (hfnn ‖u‖ hu.1 hu.2) (sq_nonneg _)
  have hint : IntegrableOn (fun u : ℂ => f ‖u‖ / ‖u‖ ^ 2) S volume := by
    refine ⟨((hf.comp continuous_norm.measurable).div
      (continuous_norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun u => ‖f ‖u‖ / ‖u‖ ^ 2‖ₑ) =ᵐ[volume.restrict S]
        fun u => ENNReal.ofReal (f ‖u‖ / ‖u‖ ^ 2) :=
      hnn_ae.mono fun u hu => Real.enorm_eq_ofReal hu
    rw [lintegral_congr_ae heq, hlin]; exact ENNReal.ofReal_lt_top
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnn_ae
  rw [hlin] at h1
  have hnn1 : 0 ≤ ∫ u in S, f ‖u‖ / ‖u‖ ^ 2 := integral_nonneg_of_ae hnn_ae
  have hnn2 : 0 ≤ 2 * Real.pi * ∫ r in Ioo a b, f r / r :=
    mul_nonneg (by positivity) (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      fun r hr => div_nonneg (hfnn r hr.1 hr.2) (lt_trans ha hr.1).le))
  have := congr_arg ENNReal.toReal h1
  simpa [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] using this

/-! ## Section 3: Conic normal asymptotic (Part 6) and tangent limit (Part 7) -/

private lemma measurable_normalIntegrand (z w : ℂ) : Measurable (normalIntegrand z w) := by
  unfold normalIntegrand
  exact ((measurable_parameterDensity.comp (by fun_prop)).mul
    (measurable_parameterDensity.comp (by fun_prop))).div (continuous_norm.pow 2).measurable

private lemma normalIntegrand_nonneg (z w u : ℂ) : 0 ≤ normalIntegrand z w u := by
  unfold normalIntegrand
  exact div_nonneg (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)) (sq_nonneg _)

private lemma normalIntegrand_outer_integrable (z w : ℂ) :
    IntegrableOn (normalIntegrand z w) {u : ℂ | 1 ≤ ‖u‖} volume ∧
      ∫ u in {u : ℂ | 1 ≤ ‖u‖}, normalIntegrand z w u ≤ Real.pi⁻¹ := by
  have hS : MeasurableSet {u : ℂ | 1 ≤ ‖u‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hdom : IntegrableOn (fun u : ℂ => Real.pi⁻¹ * parameterDensity (z + u))
      {u : ℂ | 1 ≤ ‖u‖} volume :=
    ((integrable_parameterDensity.comp_add_left z).const_mul _).integrableOn
  have hle : ∀ u ∈ {u : ℂ | 1 ≤ ‖u‖},
      normalIntegrand z w u ≤ Real.pi⁻¹ * parameterDensity (z + u) := by
    intro u hu
    have hu1 : (1 : ℝ) ≤ ‖u‖ := hu
    have hsq : (1 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith
    unfold normalIntegrand
    calc parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2
        ≤ parameterDensity (z + u) * parameterDensity (z - w / u) / 1 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _)) one_pos hsq
      _ = parameterDensity (z - w / u) * parameterDensity (z + u) := by ring
      _ ≤ Real.pi⁻¹ * parameterDensity (z + u) :=
          mul_le_mul_of_nonneg_right (parameterDensity_le _) (parameterDensity_nonneg _)
  have hint : IntegrableOn (normalIntegrand z w) {u : ℂ | 1 ≤ ‖u‖} volume :=
    hdom.mono' (measurable_normalIntegrand z w).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (normalIntegrand_nonneg z w u)]
        exact hle u hu)
  refine ⟨hint, ?_⟩
  calc ∫ u in {u : ℂ | 1 ≤ ‖u‖}, normalIntegrand z w u
      ≤ ∫ u in {u : ℂ | 1 ≤ ‖u‖}, Real.pi⁻¹ * parameterDensity (z + u) :=
        setIntegral_mono_on hint hdom hS hle
    _ ≤ ∫ u : ℂ, Real.pi⁻¹ * parameterDensity (z + u) :=
        setIntegral_le_integral ((integrable_parameterDensity.comp_add_left z).const_mul _)
          (Eventually.of_forall fun u => mul_nonneg (by positivity) (parameterDensity_nonneg _))
    _ = Real.pi⁻¹ * ∫ u : ℂ, parameterDensity (z + u) := integral_const_mul _ _
    _ = Real.pi⁻¹ := by
        rw [integral_add_left_eq_self parameterDensity z, integral_parameterDensity, mul_one]

private lemma normalIntegrand_inner_integrable {z w : ℂ} (hw : w ≠ 0) :
    IntegrableOn (normalIntegrand z w) {u : ℂ | ‖u‖ ≤ ‖w‖} volume ∧
      ∫ u in {u : ℂ | ‖u‖ ≤ ‖w‖}, normalIntegrand z w u ≤ Real.pi⁻¹ := by
  have hS : MeasurableSet {u : ℂ | ‖u‖ ≤ ‖w‖} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hS0 : MeasurableSet {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter hS
  have hpre : {v : ℂ | -w / v ∈ {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖}} = {v : ℂ | 1 ≤ ‖v‖} := by
    ext v; simp only [mem_setOf_eq, norm_div, norm_neg]
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
    constructor
    · rintro ⟨hpos, hle⟩
      have hv : 0 < ‖v‖ := by
        by_contra h0; push Not at h0
        have : ‖v‖ = 0 := le_antisymm h0 (norm_nonneg v)
        simp [this] at hpos
      rw [div_le_iff₀ hv] at hle; nlinarith
    · intro hv1
      have hv : 0 < ‖v‖ := lt_of_lt_of_le one_pos hv1
      exact ⟨div_pos hwp hv, (div_le_iff₀ hv).mpr (by nlinarith)⟩
  have hnum_eq : ∀ v : ℂ,
      parameterDensity (z + (-w / v)) * parameterDensity (z - w / (-w / v)) =
        parameterDensity (z + v) * parameterDensity (z - w / v) := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have h1 : w / (-w / v) = -v := by field_simp [hw, hv]
      have h2 : z - (-v) = z + v := by ring
      have h3 : z + (-w / v) = z - w / v := by ring
      rw [h1, h2, h3, mul_comm]
  have hlin_sym := lintegral_inv_symm_subset hw hS0
    (g := fun u => ENNReal.ofReal (parameterDensity (z + u) * parameterDensity (z - w / u)))
    ((measurable_parameterDensity.comp (by fun_prop)).mul
      (measurable_parameterDensity.comp (by fun_prop))).ennreal_ofReal
  rw [hpre] at hlin_sym
  have hne0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
    rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
  have hl_eq : ∫⁻ u in {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖}, ENNReal.ofReal (normalIntegrand z w u) =
      ∫⁻ v in {v : ℂ | 1 ≤ ‖v‖}, ENNReal.ofReal (normalIntegrand z w v) := by
    have h1 : ∫⁻ u in {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖}, ENNReal.ofReal (normalIntegrand z w u) =
        ∫⁻ u in {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖},
          ENNReal.ofReal (parameterDensity (z + u) * parameterDensity (z - w / u)) /
            ENNReal.ofReal (‖u‖ ^ 2) :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun u hu => by
        unfold normalIntegrand; exact ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hu) 2)))
    have h2 : ∫⁻ v in {v : ℂ | 1 ≤ ‖v‖}, ENNReal.ofReal (normalIntegrand z w v) =
        ∫⁻ v in {v : ℂ | 1 ≤ ‖v‖},
          ENNReal.ofReal (parameterDensity (z + (-w / v)) * parameterDensity (z - w / (-w / v))) /
            ENNReal.ofReal (‖v‖ ^ 2) :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun v hv => by
        dsimp only; rw [hnum_eq v]; unfold normalIntegrand
        exact ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hv) 2)))
    rw [h1, h2]; exact hlin_sym
  have hdiff_ae : ({u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖} : Set ℂ) =ᵐ[volume] {u : ℂ | ‖u‖ ≤ ‖w‖} := by
    have h0 : volume ({(0 : ℂ)} : Set ℂ) = 0 := by
      have := norm_sphere_measure_zero 0; simpa [norm_eq_zero] using this
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun u ⟨h1, h2⟩ => (h2 h1.2).elim) measure_empty
    · refine measure_mono_null (fun u ⟨h1, h2⟩ => ?_) h0
      simp only [mem_setOf_eq, mem_singleton_iff] at h1 h2 ⊢
      by_contra hne; exact h2 ⟨norm_pos_iff.mpr hne, h1⟩
  obtain ⟨houter_int, houter_le⟩ := normalIntegrand_outer_integrable z w
  have hl_outer : ∫⁻ v in {v : ℂ | 1 ≤ ‖v‖}, ENNReal.ofReal (normalIntegrand z w v) =
      ENNReal.ofReal (∫ v in {v : ℂ | 1 ≤ ‖v‖}, normalIntegrand z w v) :=
    (ofReal_integral_eq_lintegral_ofReal houter_int
      (Eventually.of_forall (normalIntegrand_nonneg z w))).symm
  have hinner_int0 : IntegrableOn (normalIntegrand z w) {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖} volume := by
    refine ⟨(measurable_normalIntegrand z w).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have : (fun u => ‖normalIntegrand z w u‖ₑ) = fun u => ENNReal.ofReal (normalIntegrand z w u) := by
      ext u; exact Real.enorm_eq_ofReal (normalIntegrand_nonneg z w u)
    rw [this, hl_eq, hl_outer]; exact ENNReal.ofReal_lt_top
  refine ⟨hinner_int0.congr_set_ae hdiff_ae.symm, ?_⟩
  rw [← setIntegral_congr_set hdiff_ae]
  have h1 := ofReal_integral_eq_lintegral_ofReal hinner_int0
    (Eventually.of_forall (normalIntegrand_nonneg z w))
  rw [hl_eq, hl_outer] at h1
  have hnn1 : 0 ≤ ∫ u in {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖}, normalIntegrand z w u :=
    integral_nonneg (normalIntegrand_nonneg z w)
  have hnn2 : 0 ≤ ∫ v in {v : ℂ | 1 ≤ ‖v‖}, normalIntegrand z w v :=
    integral_nonneg (normalIntegrand_nonneg z w)
  have heq : ∫ u in {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ ≤ ‖w‖}, normalIntegrand z w u =
      ∫ v in {v : ℂ | 1 ≤ ‖v‖}, normalIntegrand z w v := by
    have := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at this
    exact this
  rw [heq]; exact houter_le

private lemma normalIntegrand_mid_integrable_and_bound {z w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ < 1) :
    let S := {u : ℂ | ‖w‖ < ‖u‖ ∧ ‖u‖ < 1}
    IntegrableOn (normalIntegrand z w) S volume ∧
      |(∫ u in S, normalIntegrand z w u) - 2 * Real.pi * (parameterDensity z) ^ 2 *
        Real.log (1 / ‖w‖)| ≤ 8 / Real.pi := by
  intro S
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hfin_S : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono fun u hu => by
      simpa [Metric.ball, dist_zero_right] using hu.2)
      (measure_ball_lt_top (x := (0 : ℂ)) (r := 1))
  have hlog_int : IntegrableOn (fun r : ℝ => (parameterDensity z) ^ 2 / r) (Ioo ‖w‖ 1) volume :=
    (continuousOn_const.div continuousOn_id fun r hr =>
      (lt_of_lt_of_le hwp hr.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hmain_val : ∫ u in S, (parameterDensity z) ^ 2 / ‖u‖ ^ 2 =
      2 * Real.pi * (parameterDensity z) ^ 2 * Real.log (1 / ‖w‖) := by
    rw [ann_integral_radial hwp hw1.le measurable_const (fun _ _ _ => sq_nonneg _) hlog_int]
    have hinv : ∫ r in Ioo ‖w‖ 1, (parameterDensity z) ^ 2 / r =
        (parameterDensity z) ^ 2 * Real.log (1 / ‖w‖) := by
      have h1 : (fun r : ℝ => (parameterDensity z) ^ 2 / r) =
          fun r => (parameterDensity z) ^ 2 * r⁻¹ := by ext r; ring
      rw [h1, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hw1.le, integral_inv_of_pos hwp one_pos]
    rw [hinv]; ring
  have hmain_int : IntegrableOn (fun u : ℂ => (parameterDensity z) ^ 2 / ‖u‖ ^ 2) S volume :=
    (integrableOn_const (C := (parameterDensity z) ^ 2 / ‖w‖ ^ 2) (hs := hfin_S.ne)).mono'
      (measurable_const.div (continuous_norm.pow 2).measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [hu.1, hwp]))
  have hmid_int : IntegrableOn (normalIntegrand z w) S volume :=
    (integrableOn_const (C := Real.pi⁻¹ ^ 2 / ‖w‖ ^ 2) (hs := hfin_S.ne)).mono'
      (measurable_normalIntegrand z w).aestronglyMeasurable
      (ae_restrict_of_forall_mem hS fun u hu => by
        rw [Real.norm_eq_abs, abs_of_nonneg (normalIntegrand_nonneg z w u)]
        unfold normalIntegrand
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith [hu.1, hwp])
        rw [sq]
        exact mul_le_mul (parameterDensity_le _) (parameterDensity_le _)
          (parameterDensity_nonneg _) (by positivity))
  refine ⟨hmid_int, ?_⟩
  rw [← hmain_val, ← integral_sub hmid_int hmain_int]
  let errF : ℝ → ℝ := fun r => r + ‖w‖ / r
  have hpt : ∀ u ∈ S,
      |normalIntegrand z w u - (parameterDensity z) ^ 2 / ‖u‖ ^ 2| ≤
        (2 / Real.pi ^ 2) * (errF ‖u‖ / ‖u‖ ^ 2) := by
    intro u hu
    unfold normalIntegrand; dsimp [errF]
    rw [← sub_div, abs_div, abs_of_pos (pow_pos (lt_trans hwp hu.1) 2)]
    have hlip1 := parameterDensity_lipschitz (z + u) z
    have hlip2 := parameterDensity_lipschitz (z - w / u) z
    rw [show ‖z + u - z‖ = ‖u‖ by simp] at hlip1
    rw [show ‖z - w / u - z‖ = ‖w‖ / ‖u‖ by simp [norm_div]] at hlip2
    have hdiff : parameterDensity (z + u) * parameterDensity (z - w / u) - (parameterDensity z) ^ 2 =
        (parameterDensity (z + u) - parameterDensity z) * parameterDensity (z - w / u) +
        parameterDensity z * (parameterDensity (z - w / u) - parameterDensity z) := by ring
    have hnum : |parameterDensity (z + u) * parameterDensity (z - w / u) - (parameterDensity z) ^ 2| ≤
        (2 / Real.pi ^ 2) * (‖u‖ + ‖w‖ / ‖u‖) := by
      rw [hdiff]
      calc |(parameterDensity (z + u) - parameterDensity z) * parameterDensity (z - w / u) +
              parameterDensity z * (parameterDensity (z - w / u) - parameterDensity z)|
          ≤ |(parameterDensity (z + u) - parameterDensity z) * parameterDensity (z - w / u)| +
              |parameterDensity z * (parameterDensity (z - w / u) - parameterDensity z)| :=
            abs_add_le _ _
        _ = |parameterDensity (z + u) - parameterDensity z| * |parameterDensity (z - w / u)| +
              |parameterDensity z| * |parameterDensity (z - w / u) - parameterDensity z| := by
            rw [abs_mul, abs_mul]
        _ ≤ (2 / Real.pi * ‖u‖) * Real.pi⁻¹ + Real.pi⁻¹ * (2 / Real.pi * (‖w‖ / ‖u‖)) := by
            rw [abs_of_nonneg (parameterDensity_nonneg _), abs_of_nonneg (parameterDensity_nonneg _)]
            refine add_le_add ?_ ?_
            · exact mul_le_mul hlip1 (parameterDensity_le _) (parameterDensity_nonneg _) (by positivity)
            · exact mul_le_mul (parameterDensity_le _) hlip2 (abs_nonneg _) (by positivity)
        _ = 2 / Real.pi ^ 2 * (‖u‖ + ‖w‖ / ‖u‖) := by ring
    calc |parameterDensity (z + u) * parameterDensity (z - w / u) - (parameterDensity z) ^ 2| / ‖u‖ ^ 2
        ≤ (2 / Real.pi ^ 2 * (‖u‖ + ‖w‖ / ‖u‖)) / ‖u‖ ^ 2 := by gcongr
      _ = 2 / Real.pi ^ 2 * ((‖u‖ + ‖w‖ / ‖u‖) / ‖u‖ ^ 2) := by ring
  have herr_int_r : IntegrableOn (fun r : ℝ => errF r / r) (Ioo ‖w‖ 1) volume :=
    ((continuousOn_id.add (continuousOn_const.div continuousOn_id fun r hr =>
      (lt_of_lt_of_le hwp hr.1).ne')).div continuousOn_id fun r hr =>
      (lt_of_lt_of_le hwp hr.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have herr_val : ∫ u in S, errF ‖u‖ / ‖u‖ ^ 2 = 4 * Real.pi * (1 - ‖w‖) := by
    rw [ann_integral_radial hwp hw1.le (by dsimp [errF]; fun_prop)
      (fun r hr1 _ => by dsimp [errF]; have := lt_trans hwp hr1; positivity) herr_int_r]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hw1.le]
    have hftc : ∫ r in ‖w‖..1, errF r / r = (1 - ‖w‖ / 1) - (‖w‖ - ‖w‖ / ‖w‖) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ => r - ‖w‖ / r) (fun r hr => ?_) ?_
      · have hr_pos : 0 < r := lt_of_lt_of_le hwp (by rw [uIcc_of_le hw1.le] at hr; exact hr.1)
        have h1 : HasDerivAt (fun x : ℝ => ‖w‖ / x) (-‖w‖ / r ^ 2) r := by
          have hd := (hasDerivAt_inv hr_pos.ne').const_mul ‖w‖
          have heq : (fun x : ℝ => ‖w‖ * x⁻¹) = fun x => ‖w‖ / x := by ext x; ring
          have hdeq : ‖w‖ * -(r ^ 2)⁻¹ = -‖w‖ / r ^ 2 := by ring
          rwa [heq, hdeq] at hd
        have hsub := (hasDerivAt_id r).sub h1
        have heq : 1 - -‖w‖ / r ^ 2 = errF r / r := by dsimp [errF]; field_simp [hr_pos.ne']; ring
        rwa [heq] at hsub
      · exact ((continuousOn_id.add (continuousOn_const.div continuousOn_id fun r hr => by
            rw [uIcc_of_le hw1.le] at hr; exact (lt_of_lt_of_le hwp hr.1).ne')).div
          continuousOn_id fun r hr => by
            rw [uIcc_of_le hw1.le] at hr; exact (lt_of_lt_of_le hwp hr.1).ne').intervalIntegrable
    rw [hftc, div_one, div_self hwp.ne']; ring
  have herr_int : IntegrableOn (fun u : ℂ => errF ‖u‖ / ‖u‖ ^ 2) S volume :=
    (integrableOn_const (C := (1 + 1) / ‖w‖ ^ 2) (hs := hfin_S.ne)).mono'
      ((by dsimp [errF]; fun_prop : Measurable fun u : ℂ => errF ‖u‖ / ‖u‖ ^ 2).aestronglyMeasurable)
      (ae_restrict_of_forall_mem hS fun u hu => by
        have hup : 0 < ‖u‖ := lt_trans hwp hu.1
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [errF]; positivity)]
        dsimp [errF]
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith [hu.1, hwp])
        have hdiv : ‖w‖ / ‖u‖ ≤ 1 := (div_le_one hup).mpr hu.1.le
        linarith [hu.2])
  calc |∫ u in S, (normalIntegrand z w u - (parameterDensity z) ^ 2 / ‖u‖ ^ 2)|
      ≤ ∫ u in S, |normalIntegrand z w u - (parameterDensity z) ^ 2 / ‖u‖ ^ 2| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u in S, (2 / Real.pi ^ 2) * (errF ‖u‖ / ‖u‖ ^ 2) :=
        setIntegral_mono_on
          ((hmid_int.sub hmain_int).norm.congr (Eventually.of_forall fun u => by
            simp [Real.norm_eq_abs]))
          (herr_int.const_mul _) hS hpt
    _ = (2 / Real.pi ^ 2) * ∫ u in S, errF ‖u‖ / ‖u‖ ^ 2 := integral_const_mul _ _
    _ = (2 / Real.pi ^ 2) * (4 * Real.pi * (1 - ‖w‖)) := by rw [herr_val]
    _ ≤ 8 / Real.pi := by
        rw [show 2 / Real.pi ^ 2 * (4 * Real.pi * (1 - ‖w‖)) = 8 / Real.pi * (1 - ‖w‖) by
          field_simp; ring]
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos, hwp]

private lemma normalIntegrand_integrable {z w : ℂ} (hw : w ≠ 0) :
    Integrable (normalIntegrand z w) volume := by
  have h1 := (normalIntegrand_outer_integrable z w).1
  have h2 := (normalIntegrand_inner_integrable (z := z) hw).1
  by_cases hw1 : ‖w‖ < 1
  · have h3 := (normalIntegrand_mid_integrable_and_bound (z := z) hw hw1).1
    have hunion : {u : ℂ | 1 ≤ ‖u‖} ∪ {u : ℂ | ‖u‖ ≤ ‖w‖} ∪ {u : ℂ | ‖w‖ < ‖u‖ ∧ ‖u‖ < 1} = univ := by
      ext u; simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
      by_cases ha : 1 ≤ ‖u‖
      · exact Or.inl (Or.inl ha)
      · by_cases hb : ‖u‖ ≤ ‖w‖
        · exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨lt_of_not_ge hb, lt_of_not_ge ha⟩
    rw [← integrableOn_univ, ← hunion]
    exact (h1.union h2).union h3
  · have hunion : {u : ℂ | 1 ≤ ‖u‖} ∪ {u : ℂ | ‖u‖ ≤ ‖w‖} = univ := by
      ext u; simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
      by_cases ha : 1 ≤ ‖u‖
      · exact Or.inl ha
      · exact Or.inr (by linarith [not_lt.mp hw1])
    rw [← integrableOn_univ, ← hunion]
    exact h1.union h2

private lemma conicNormalDensity_bound (z : ℂ) :
    ∃ C > 0, ∃ δ > 0, ∀ z' w : ℂ, ‖z' - z‖ < δ → 0 < ‖w‖ → ‖w‖ < δ →
      |conicNormalDensity z' w - 2 * Real.pi * (parameterDensity z') ^ 2 *
        Real.log (1 / ‖w‖)| ≤ C := by
  refine ⟨10 / Real.pi, by positivity, 1 / 2, by norm_num, fun z' w _ hwp hwl => ?_⟩
  have hw : w ≠ 0 := norm_pos_iff.mp hwp
  have hw1 : ‖w‖ < 1 := by linarith
  let S1 : Set ℂ := {u : ℂ | 1 ≤ ‖u‖}
  let S2 : Set ℂ := {u : ℂ | ‖u‖ ≤ ‖w‖}
  let S3 : Set ℂ := {u : ℂ | ‖w‖ < ‖u‖ ∧ ‖u‖ < 1}
  have hS1 : MeasurableSet S1 := (isClosed_le continuous_const continuous_norm).measurableSet
  have hS2 : MeasurableSet S2 := (isClosed_le continuous_norm continuous_const).measurableSet
  have hS3 : MeasurableSet S3 :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have h1 := normalIntegrand_outer_integrable z' w
  have h2 := normalIntegrand_inner_integrable (z := z') hw
  have h3 := normalIntegrand_mid_integrable_and_bound (z := z') hw hw1
  have hsplit : conicNormalDensity z' w =
      (∫ u in S1, normalIntegrand z' w u) +
      (∫ u in S2, normalIntegrand z' w u) +
      (∫ u in S3, normalIntegrand z' w u) := by
    unfold conicNormalDensity
    have hunion : S1 ∪ S2 ∪ S3 = univ := by
      ext u; simp only [S1, S2, S3, mem_union, mem_setOf_eq, mem_univ, iff_true]
      by_cases ha : 1 ≤ ‖u‖
      · exact Or.inl (Or.inl ha)
      · by_cases hb : ‖u‖ ≤ ‖w‖
        · exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨lt_of_not_ge hb, lt_of_not_ge ha⟩
    have hd12 : Disjoint S1 S2 := disjoint_left.mpr fun u a b =>
      not_lt.mpr (le_trans (show 1 ≤ ‖u‖ from a) (show ‖u‖ ≤ ‖w‖ from b)) hw1
    have hd123 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun u ab c => by
      rcases ab with a | b
      · exact not_lt.mpr (show 1 ≤ ‖u‖ from a) c.2
      · exact not_lt.mpr (show ‖u‖ ≤ ‖w‖ from b) c.1
    rw [← setIntegral_univ, ← hunion,
        setIntegral_union hd123 hS3 (h1.1.union h2.1) h3.1,
        setIntegral_union hd12 hS2 h1.1 h2.1]
  rw [hsplit]
  have hnn1 : 0 ≤ ∫ u in S1, normalIntegrand z' w u := integral_nonneg (normalIntegrand_nonneg z' w)
  have hnn2 : 0 ≤ ∫ u in S2, normalIntegrand z' w u := integral_nonneg (normalIntegrand_nonneg z' w)
  have hrew : (∫ u in S1, normalIntegrand z' w u) + (∫ u in S2, normalIntegrand z' w u) +
      (∫ u in S3, normalIntegrand z' w u) -
      2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖) =
      (∫ u in S1, normalIntegrand z' w u) + (∫ u in S2, normalIntegrand z' w u) +
      ((∫ u in S3, normalIntegrand z' w u) -
        2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖)) := by ring
  rw [hrew]
  have ha1 := abs_add_le ((∫ u in S1, normalIntegrand z' w u) + (∫ u in S2, normalIntegrand z' w u))
    ((∫ u in S3, normalIntegrand z' w u) -
      2 * Real.pi * (parameterDensity z') ^ 2 * Real.log (1 / ‖w‖))
  have ha2 := abs_add_le (∫ u in S1, normalIntegrand z' w u) (∫ u in S2, normalIntegrand z' w u)
  rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2] at ha2
  have h10 : 10 / Real.pi = Real.pi⁻¹ + Real.pi⁻¹ + 8 / Real.pi := by ring
  linarith [h1.2, h2.2, h3.2, h10]

private lemma tangent_bound_on_outer {z w u : ℂ} (hw : w ≠ 0) (hu : Real.sqrt ‖w‖ < ‖u‖) :
    ‖‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u)‖ ≤
      (4 / Real.pi) * parameterDensity (z + u) := by
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsqp : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hwp
  have hnn : 0 ≤ ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (parameterDensity_nonneg _)) (parameterDensity_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hnorm_lt : ‖w / u ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos (lt_trans hsqp hu) 2)]
    have : Real.sqrt ‖w‖ ^ 2 = ‖w‖ := Real.sq_sqrt hwp.le
    nlinarith [hu, hsqp]
  have hfac : ‖1 - w / u ^ 2‖ ^ 2 ≤ 4 := by
    have h1 : ‖1 - w / u ^ 2‖ ≤ 2 := by
      calc ‖1 - w / u ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖w / u ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖w / u ^ 2‖ := by simp
        _ ≤ 2 := by linarith
    nlinarith [norm_nonneg (1 - w / u ^ 2)]
  calc ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u)
      ≤ 4 * parameterDensity (z + u) * Real.pi⁻¹ := by
        refine mul_le_mul ?_ (parameterDensity_le _) (parameterDensity_nonneg _) (by
          exact mul_nonneg (by norm_num) (parameterDensity_nonneg _))
        exact mul_le_mul_of_nonneg_right hfac (parameterDensity_nonneg _)
    _ = 4 / Real.pi * parameterDensity (z + u) := by ring

private lemma tangent_integrand_symm_eq {z w : ℂ} (hw : w ≠ 0) :
    let S := {u : ℂ | Real.sqrt ‖w‖ < ‖u‖}
    conicTangentDensity z w =
      2 * ∫ u in S, ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u) := by
  intro S
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsqp : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hwp
  let g : ℂ → ℝ := fun u => ‖u - w / u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u))
  have hg_meas : Measurable g :=
    ((measurable_id.sub (measurable_const.div measurable_id)).norm.pow_const 2).mul
      ((measurable_parameterDensity.comp (by fun_prop)).mul
        (measurable_parameterDensity.comp (by fun_prop)))
  have hg_nn : ∀ u, 0 ≤ g u := fun u =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (parameterDensity_nonneg _) (parameterDensity_nonneg _))
  have hrew : ∀ u : ℂ, ‖u - w / u‖ ^ 2 * normalIntegrand z w u = g u / ‖u‖ ^ 2 := by
    intro u; dsimp [g, normalIntegrand]; ring
  let S_lt : Set ℂ := {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < Real.sqrt ‖w‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hS_lt : MeasurableSet S_lt :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hpre : {v : ℂ | -w / v ∈ S_lt} = S := by
    ext v; simp only [S_lt, S, mem_setOf_eq, norm_div, norm_neg]
    constructor
    · rintro ⟨hpos, hlt⟩
      have hv : 0 < ‖v‖ := by
        by_contra h0; push Not at h0
        have : ‖v‖ = 0 := le_antisymm h0 (norm_nonneg v)
        simp [this] at hpos
      rw [div_lt_iff₀ hv] at hlt
      have hsq : Real.sqrt ‖w‖ * Real.sqrt ‖w‖ = ‖w‖ := Real.mul_self_sqrt hwp.le
      nlinarith
    · intro hvgt
      have hv : 0 < ‖v‖ := lt_trans hsqp hvgt
      refine ⟨div_pos hwp hv, (div_lt_iff₀ hv).mpr ?_⟩
      have hsq : Real.sqrt ‖w‖ * Real.sqrt ‖w‖ = ‖w‖ := Real.mul_self_sqrt hwp.le
      nlinarith
  have hg_inv : ∀ v : ℂ, g (-w / v) = g v := by
    intro v
    by_cases hv : v = 0
    · simp [g, hv]
    · dsimp [g]
      have h1 : w / (-w / v) = -v := by field_simp [hw, hv]
      rw [h1, show -w / v - -v = v - w / v by ring, show z - -v = z + v by ring,
          show z + -w / v = z - w / v by ring, mul_comm (parameterDensity (z - w / v))]
  have hsym := integral_inv_symm_subset hw hS_lt hg_meas hg_nn
  rw [hpre] at hsym
  have hsym' : ∫ u in S_lt, g u / ‖u‖ ^ 2 = ∫ v in S, g v / ‖v‖ ^ 2 := by
    rw [hsym]; exact setIntegral_congr_fun hS fun v _ => by rw [hg_inv v]
  have hS_eq : ∀ u ∈ S,
      g u / ‖u‖ ^ 2 = ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u) := by
    intro u hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_trans hsqp hu)
    dsimp [g]
    have heq : ‖u - w / u‖ = ‖u‖ * ‖1 - w / u ^ 2‖ := by
      rw [← norm_mul]; congr 1; field_simp [hu0]
    rw [heq, mul_pow]; field_simp [norm_ne_zero_iff.mpr hu0]
  have hdom_int : Integrable (fun u : ℂ => (4 / Real.pi) * parameterDensity (z + u)) volume :=
    (integrable_parameterDensity.comp_add_left z).const_mul _
  have hm_outer : Measurable fun u : ℂ =>
      ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u) :=
    (((measurable_const.sub (measurable_const.div (measurable_id.pow_const 2))).norm.pow_const 2).mul
      (measurable_parameterDensity.comp (by fun_prop))).mul
      (measurable_parameterDensity.comp (by fun_prop))
  have hS_int : IntegrableOn (fun u => g u / ‖u‖ ^ 2) S volume := by
    have hi2 : IntegrableOn (fun u =>
        ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u)) S volume :=
      hdom_int.integrableOn.mono' hm_outer.aestronglyMeasurable
        (ae_restrict_of_forall_mem hS fun u hu => tangent_bound_on_outer hw hu)
    exact hi2.congr_fun (fun u hu => (hS_eq u hu).symm) hS
  have hunion_ae : (S_lt ∪ S : Set ℂ) =ᵐ[volume] univ := by
    refine MeasureTheory.ae_eq_set.mpr ⟨by simp, ?_⟩
    refine measure_mono_null (fun u ⟨_, hu⟩ => ?_)
      (measure_union_null (norm_sphere_measure_zero 0) (norm_sphere_measure_zero (Real.sqrt ‖w‖)))
    simp only [mem_union, mem_setOf_eq, S_lt, S] at hu ⊢
    push Not at hu
    by_cases h0' : ‖u‖ = 0
    · exact Or.inl h0'
    · right; exact le_antisymm hu.2 (hu.1 (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0')))
  have hS_lt_int : IntegrableOn (fun u => g u / ‖u‖ ^ 2) S_lt volume := by
    refine ⟨(hg_meas.div (continuous_norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hlin := lintegral_inv_symm_subset hw hS_lt hg_meas.ennreal_ofReal
    rw [hpre] at hlin
    have hne0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
      rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
    have heq1 : ∫⁻ u in S_lt, ‖g u / ‖u‖ ^ 2‖ₑ =
        ∫⁻ u in S_lt, ENNReal.ofReal (g u) / ENNReal.ofReal (‖u‖ ^ 2) :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun u hu => by
        dsimp only
        rw [Real.enorm_eq_ofReal (div_nonneg (hg_nn u) (sq_nonneg _))]
        exact ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hu) 2)))
    have heq2 : ∫⁻ v in S, ENNReal.ofReal (g (-w / v)) / ENNReal.ofReal (‖v‖ ^ 2) =
        ∫⁻ v in S, ‖g v / ‖v‖ ^ 2‖ₑ :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun v hv => by
        dsimp only
        rw [hg_inv v, Real.enorm_eq_ofReal (div_nonneg (hg_nn v) (sq_nonneg _))]
        exact (ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hv) 2)).symm))
    rw [heq1, hlin, heq2]; exact hS_int.hasFiniteIntegral
  unfold conicTangentDensity; simp_rw [hrew]
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae]
  have hd_lt_S : Disjoint S_lt S := disjoint_left.mpr fun u h1 h2 =>
    not_lt.mpr (le_of_lt (show ‖u‖ < Real.sqrt ‖w‖ from h1.2))
      (show Real.sqrt ‖w‖ < ‖u‖ from h2)
  rw [setIntegral_union hd_lt_S hS hS_lt_int hS_int, hsym', ← two_mul]
  congr 1; exact setIntegral_congr_fun hS hS_eq

private lemma tangentIntegrand_integrable {z w : ℂ} (hw : w ≠ 0) :
    Integrable (fun u : ℂ => ‖u - w / u‖ ^ 2 * normalIntegrand z w u) volume := by
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsqp : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hwp
  let S : Set ℂ := {u : ℂ | Real.sqrt ‖w‖ < ‖u‖}
  let S_lt : Set ℂ := {u : ℂ | 0 < ‖u‖ ∧ ‖u‖ < Real.sqrt ‖w‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hS_lt : MeasurableSet S_lt :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hS_int : IntegrableOn (fun u => ‖u - w / u‖ ^ 2 * normalIntegrand z w u) S volume := by
    have hm_outer : Measurable fun u : ℂ =>
        ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u) :=
      (((measurable_const.sub (measurable_const.div (measurable_id.pow_const 2))).norm.pow_const 2).mul
        (measurable_parameterDensity.comp (by fun_prop))).mul
        (measurable_parameterDensity.comp (by fun_prop))
    have hi2 : IntegrableOn (fun u =>
        ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u)) S volume :=
      ((integrable_parameterDensity.comp_add_left z).const_mul _).integrableOn.mono'
        hm_outer.aestronglyMeasurable
        (ae_restrict_of_forall_mem hS fun u hu => tangent_bound_on_outer hw hu)
    refine hi2.congr_fun (fun u hu => ?_) hS
    have hu0 : u ≠ 0 := norm_pos_iff.mp (lt_trans hsqp hu)
    unfold normalIntegrand
    have heq : ‖u - w / u‖ ^ 2 / ‖u‖ ^ 2 = ‖1 - w / u ^ 2‖ ^ 2 := by
      rw [← div_pow, ← norm_div]; congr 2; field_simp [hu0]
    rw [show ‖u - w / u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u) / ‖u‖ ^ 2) =
      (‖u - w / u‖ ^ 2 / ‖u‖ ^ 2) * parameterDensity (z + u) * parameterDensity (z - w / u) by ring, heq]
  have hpre : {v : ℂ | -w / v ∈ S_lt} = S := by
    ext v; simp only [S_lt, S, mem_setOf_eq, norm_div, norm_neg]
    constructor
    · rintro ⟨hpos, hlt⟩
      have hv : 0 < ‖v‖ := by
        by_contra h0; push Not at h0
        have : ‖v‖ = 0 := le_antisymm h0 (norm_nonneg v)
        simp [this] at hpos
      rw [div_lt_iff₀ hv] at hlt
      have hsq : Real.sqrt ‖w‖ * Real.sqrt ‖w‖ = ‖w‖ := Real.mul_self_sqrt hwp.le
      nlinarith
    · intro hvgt
      have hv : 0 < ‖v‖ := lt_trans hsqp hvgt
      refine ⟨div_pos hwp hv, (div_lt_iff₀ hv).mpr ?_⟩
      have hsq : Real.sqrt ‖w‖ * Real.sqrt ‖w‖ = ‖w‖ := Real.mul_self_sqrt hwp.le
      nlinarith
  have hS_lt_int : IntegrableOn (fun u => ‖u - w / u‖ ^ 2 * normalIntegrand z w u) S_lt volume := by
    let g : ℂ → ℝ := fun u => ‖u - w / u‖ ^ 2 * (parameterDensity (z + u) * parameterDensity (z - w / u))
    have hg_meas : Measurable g :=
      ((measurable_id.sub (measurable_const.div measurable_id)).norm.pow_const 2).mul
        ((measurable_parameterDensity.comp (by fun_prop)).mul
          (measurable_parameterDensity.comp (by fun_prop)))
    refine ⟨(hg_meas.div (continuous_norm.pow 2).measurable).aestronglyMeasurable.congr
      (Eventually.of_forall fun u => by dsimp [g, normalIntegrand]; ring), ?_⟩
    rw [hasFiniteIntegral_def]
    have hlin := lintegral_inv_symm_subset hw hS_lt hg_meas.ennreal_ofReal
    rw [hpre] at hlin
    have hne0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
      rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
    have h1 : ∫⁻ u in S_lt, ‖‖u - w / u‖ ^ 2 * normalIntegrand z w u‖ₑ =
        ∫⁻ u in S_lt, ENNReal.ofReal (g u) / ENNReal.ofReal (‖u‖ ^ 2) :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun u hu => by
        dsimp only
        rw [Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg _) (normalIntegrand_nonneg z w u))]
        dsimp [g, normalIntegrand]; rw [← mul_div_assoc]
        exact ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hu) 2)))
    have h2 : ∫⁻ v in S, ENNReal.ofReal (g (-w / v)) / ENNReal.ofReal (‖v‖ ^ 2) =
        ∫⁻ v in S, ‖‖v - w / v‖ ^ 2 * normalIntegrand z w v‖ₑ :=
      lintegral_congr_ae (ae_restrict_of_ae (hne0.mono fun v hv => by
        have hgi : g (-w / v) = g v := by
          dsimp [g]
          have h1' : w / (-w / v) = -v := by field_simp [hw, hv]
          rw [h1', show -w / v - -v = v - w / v by ring, show z - -v = z + v by ring,
              show z + -w / v = z - w / v by ring, mul_comm (parameterDensity (z - w / v))]
        dsimp only
        rw [hgi, Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg _) (normalIntegrand_nonneg z w v))]
        dsimp [g, normalIntegrand]; rw [← mul_div_assoc]
        exact (ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hv) 2)).symm))
    rw [h1, hlin, h2]; exact hS_int.hasFiniteIntegral
  have hunion_ae : (S_lt ∪ S : Set ℂ) =ᵐ[volume] univ := by
    refine MeasureTheory.ae_eq_set.mpr ⟨by simp, ?_⟩
    refine measure_mono_null (fun u ⟨_, hu⟩ => ?_)
      (measure_union_null (norm_sphere_measure_zero 0) (norm_sphere_measure_zero (Real.sqrt ‖w‖)))
    simp only [mem_union, mem_setOf_eq, S_lt, S] at hu ⊢
    push Not at hu
    by_cases h0' : ‖u‖ = 0
    · exact Or.inl h0'
    · right; exact le_antisymm hu.2 (hu.1 (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h0')))
  rw [← integrableOn_univ]
  exact (hS_lt_int.union hS_int).congr_set_ae hunion_ae.symm

private lemma conicTangentDensity_tendsto (z : ℂ) :
    Tendsto (conicTangentDensity z) (𝓝[≠] (0 : ℂ)) (𝓝 (2 * parameterDensity z)) := by
  let F : ℂ → ℂ → ℝ := fun w u =>
    ({u : ℂ | Real.sqrt ‖w‖ < ‖u‖}).indicator
      (fun u => ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u)) u
  have heq : ∀ᶠ w in 𝓝[≠] (0 : ℂ), conicTangentDensity z w = 2 * ∫ u : ℂ, F w u := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => ?_
    rw [tangent_integrand_symm_eq hw]
    congr 1
    exact (integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet).symm
  refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
  have hlim : Tendsto (fun w : ℂ => ∫ u : ℂ, F w u) (𝓝[≠] (0 : ℂ))
      (𝓝 (∫ u : ℂ, parameterDensity (z + u) * parameterDensity z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℂ => (4 / Real.pi) * parameterDensity (z + u)) ?_ ?_ ?_ ?_
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun w _ => ?_
      have hm_F : Measurable (F w) :=
        (((measurable_const.sub (measurable_const.div (measurable_id.pow_const 2))).norm.pow_const 2).mul
          (measurable_parameterDensity.comp (by fun_prop)) |>.mul
          (measurable_parameterDensity.comp (by fun_prop))).indicator
          (isOpen_lt continuous_const continuous_norm).measurableSet
      exact hm_F.aestronglyMeasurable
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => Eventually.of_forall fun u => ?_
      by_cases hu : Real.sqrt ‖w‖ < ‖u‖
      · dsimp [F]
        rw [indicator_of_mem (show u ∈ {u : ℂ | Real.sqrt ‖w‖ < ‖u‖} from hu)]
        exact tangent_bound_on_outer hw hu
      · dsimp [F]
        rw [indicator_of_notMem (show u ∉ {u : ℂ | Real.sqrt ‖w‖ < ‖u‖} from hu), abs_zero]
        exact mul_nonneg (by positivity) (parameterDensity_nonneg _)
    · exact (integrable_parameterDensity.comp_add_left z).const_mul _
    · have h0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
        rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
      filter_upwards [h0] with u hu
      have hsq_tend : Tendsto (fun w : ℂ => Real.sqrt ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have hc : Continuous (fun w : ℂ => Real.sqrt ‖w‖) := Real.continuous_sqrt.comp continuous_norm
        simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have hev_mem : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Real.sqrt ‖w‖ < ‖u‖ :=
        hsq_tend.eventually (gt_mem_nhds (norm_pos_iff.mpr hu))
      have hinner_tend : Tendsto (fun w : ℂ =>
          ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u))
          (𝓝[≠] (0 : ℂ)) (𝓝 (parameterDensity (z + u) * parameterDensity z)) := by
        have hc : Continuous (fun w : ℂ =>
            ‖1 - w / u ^ 2‖ ^ 2 * parameterDensity (z + u) * parameterDensity (z - w / u)) :=
          (((continuous_const.sub (continuous_id.div_const _)).norm.pow 2).mul continuous_const).mul
            (continuous_parameterDensity.comp (continuous_const.sub (continuous_id.div_const _)))
        simpa using (hc.continuousAt (x := (0 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      exact hinner_tend.congr' (hev_mem.mono fun w hw => by
        dsimp [F]; rw [indicator_of_mem (show u ∈ {u : ℂ | Real.sqrt ‖w‖ < ‖u‖} from hw)])
  have hval : ∫ u : ℂ, parameterDensity (z + u) * parameterDensity z = parameterDensity z := by
    rw [integral_mul_const, integral_add_left_eq_self parameterDensity z,
        integral_parameterDensity, one_mul]
  rw [hval] at hlim
  simpa [mul_comm] using hlim.const_mul 2

/-! ## Section 4: Measures and secant action (Parts 3, 4, 5) -/

private lemma conicNormalMeasure_eq :
    conicNormalMeasure = volume.withDensity (fun p => ENNReal.ofReal (conicNormalDensity p.1 p.2)) := by
  haveI : IsProbabilityMeasure parameterLaw := isProbabilityMeasure_parameterLaw
  have hfl : Measurable flattenedSample := measurable_flattenedSample
  ext S hS
  rw [conicNormalMeasure, Measure.map_apply hfl hS, spaceAndSamples, withDensity_apply _ hS,
      ← setLIntegral_one, ← lintegral_indicator (hS.preimage hfl),
      lintegral_prod _ (measurable_const.indicator (hS.preimage hfl)).aemeasurable]
  have hinner_z : ∀ z : ℂ,
      ∫⁻ ab : ℂ × ℂ, (flattenedSample ⁻¹' S).indicator 1 (z, ab) ∂(parameterLaw.prod parameterLaw) =
      ∫⁻ w : ℂ, S.indicator (fun p => ENNReal.ofReal (conicNormalDensity p.1 p.2)) (z, w) ∂volume := by
    intro z
    have hm_ab : Measurable fun ab : ℂ × ℂ => (flattenedSample ⁻¹' S).indicator (1 : ℂ × ℂ × ℂ → ℝ≥0∞) (z, ab) :=
      (measurable_const.indicator (hS.preimage hfl)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_ab.aemeasurable]
    have hpar_lint : ∀ f : ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ x, f x ∂parameterLaw = ∫⁻ x, ENNReal.ofReal (parameterDensity x) * f x ∂volume :=
      fun f hf => by
        rw [parameterLaw, show (ENNReal.ofReal ∘ parameterDensity) = fun x => ENNReal.ofReal (parameterDensity x) from rfl]
        exact lintegral_withDensity_eq_lintegral_mul _ measurable_parameterDensity.ennreal_ofReal hf
    have hstep1 : ∫⁻ a, ∫⁻ b, (flattenedSample ⁻¹' S).indicator 1 (z, a, b) ∂parameterLaw ∂parameterLaw =
        ∫⁻ a, ENNReal.ofReal (parameterDensity a) *
          (∫⁻ b, ENNReal.ofReal (parameterDensity b) *
            S.indicator 1 (z, -(a - z) * (b - z)) ∂volume) ∂volume := by
      have hm_b : ∀ a : ℂ, Measurable fun b : ℂ => S.indicator (1 : ℂ × ℂ → ℝ≥0∞) (z, -(a - z) * (b - z)) :=
        fun a => (measurable_const.indicator hS).comp (by fun_prop)
      rw [hpar_lint _ hm_ab.lintegral_prod_right']
      refine lintegral_congr fun a => ?_
      congr 1; exact hpar_lint _ (hm_b a)
    rw [hstep1]
    rw [← lintegral_add_left_eq_self (f := fun a => ENNReal.ofReal (parameterDensity a) *
          ∫⁻ b, ENNReal.ofReal (parameterDensity b) * S.indicator 1 (z, -(a - z) * (b - z)) ∂volume) z]
    have hne0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
      rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
    have hstep2 : ∫⁻ u, ENNReal.ofReal (parameterDensity (z + u)) *
          ∫⁻ b, ENNReal.ofReal (parameterDensity b) * S.indicator 1 (z, -(z + u - z) * (b - z)) ∂volume =
        ∫⁻ u, ∫⁻ w, ENNReal.ofReal (normalIntegrand z w u) * S.indicator 1 (z, w) ∂volume := by
      refine lintegral_congr_ae (hne0.mono fun u hu => ?_)
      dsimp only
      rw [show z + u - z = u by ring,
          ← lintegral_add_left_eq_self (f := fun b =>
            ENNReal.ofReal (parameterDensity b) * S.indicator 1 (z, -u * (b - z))) z]
      have hch := lintegral_comp_mul_left_complex (neg_ne_zero.mpr hu)
        (g := fun w => ENNReal.ofReal (parameterDensity (z - w / u)) * S.indicator 1 (z, w))
        ((measurable_parameterDensity.comp (by fun_prop)).ennreal_ofReal.mul
          ((measurable_const.indicator hS).comp (by fun_prop)))
      have hshift : ∫⁻ b', ENNReal.ofReal (parameterDensity (z + b')) *
            S.indicator 1 (z, -u * (z + b' - z)) =
          ∫⁻ w, ENNReal.ofReal (‖-u‖ ^ 2)⁻¹ *
            (ENNReal.ofReal (parameterDensity (z - w / u)) * S.indicator 1 (z, w)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hch]
        refine lintegral_congr fun b' => ?_
        have h1 : z - (-u * b') / u = z + b' := by field_simp [hu]; ring
        have h2 : -u * (z + b' - z) = -u * b' := by ring
        rw [h1, h2]
      rw [hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      rw [norm_neg, ← mul_assoc, ← mul_assoc]
      congr 1; unfold normalIntegrand
      rw [ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hu) 2),
          ENNReal.ofReal_mul (parameterDensity_nonneg _),
          ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.mpr hu) 2), div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hstep2]
    have hm_sw : Measurable (Function.uncurry fun u w : ℂ =>
        ENNReal.ofReal (normalIntegrand z w u) * S.indicator 1 (z, w)) := by
      have hm1 : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (normalIntegrand z p.2 p.1) := by
        unfold normalIntegrand
        exact (((measurable_parameterDensity.comp (by fun_prop)).mul
          (measurable_parameterDensity.comp (by fun_prop))).div
          ((continuous_norm.comp continuous_fst).pow 2).measurable).ennreal_ofReal
      exact hm1.mul ((measurable_const.indicator hS).comp (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap hm_sw.aemeasurable]
    have hnw0 : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := hne0
    refine lintegral_congr_ae (hnw0.mono fun w hw => ?_)
    dsimp only
    by_cases hzw : (z, w) ∈ S
    · simp only [indicator_of_mem hzw, Pi.one_apply, mul_one]
      exact (ofReal_integral_eq_lintegral_ofReal (normalIntegrand_integrable hw)
        (Eventually.of_forall (normalIntegrand_nonneg z w))).symm
    · simp only [indicator_of_notMem hzw]
      refine (lintegral_congr fun u => ?_).trans lintegral_zero
      rw [mul_zero]
  have hfin_eq : (∫⁻ x : ℂ, ∫⁻ y : ℂ × ℂ, (flattenedSample ⁻¹' S).indicator 1 (x, y)
      ∂(parameterLaw.prod parameterLaw) ∂volume) =
      ∫⁻ z : ℂ, ∫⁻ w : ℂ, S.indicator (fun p => ENNReal.ofReal (conicNormalDensity p.1 p.2)) (z, w) ∂volume :=
    lintegral_congr hinner_z
  refine hfin_eq.trans ?_
  have hm_dens : Measurable fun p : ℂ × ℂ =>
      S.indicator (fun q => ENNReal.ofReal (conicNormalDensity q.1 q.2)) p := by
    refine Measurable.indicator ?_ hS
    unfold conicNormalDensity
    have hm_int : StronglyMeasurable fun q : (ℂ × ℂ) × ℂ => normalIntegrand q.1.1 q.1.2 q.2 := by
      unfold normalIntegrand
      exact (((measurable_parameterDensity.comp (by fun_prop)).mul
        (measurable_parameterDensity.comp (by fun_prop))).div
        ((continuous_norm.comp continuous_snd).pow 2).measurable).stronglyMeasurable
    exact hm_int.integral_prod_right'.measurable.ennreal_ofReal
  rw [← lintegral_prod _ hm_dens.aemeasurable, lintegral_indicator hS, Measure.volume_eq_prod]

private lemma conicTangentMeasure_eq :
    conicTangentMeasure = volume.withDensity (fun p => ENNReal.ofReal (conicTangentDensity p.1 p.2)) := by
  haveI : IsProbabilityMeasure parameterLaw := isProbabilityMeasure_parameterLaw
  have hfl : Measurable flattenedSample := measurable_flattenedSample
  have hm_wt : Measurable fun p : ℂ × ℂ × ℂ => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2 :=
    by fun_prop
  ext S hS
  rw [conicTangentMeasure, Measure.map_apply hfl hS,
      withDensity_apply _ (hS.preimage hfl), withDensity_apply _ hS,
      ← lintegral_indicator (hS.preimage hfl), spaceAndSamples,
      lintegral_prod _ (hm_wt.indicator (hS.preimage hfl)).aemeasurable]
  have hinner_z : ∀ z : ℂ,
      ∫⁻ ab : ℂ × ℂ, (flattenedSample ⁻¹' S).indicator
          (fun p => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2) (z, ab)
          ∂(parameterLaw.prod parameterLaw) =
      ∫⁻ w : ℂ, S.indicator (fun p => ENNReal.ofReal (conicTangentDensity p.1 p.2)) (z, w) ∂volume := by
    intro z
    have hm_ab : Measurable fun ab : ℂ × ℂ =>
        (flattenedSample ⁻¹' S).indicator
          (fun p => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2) (z, ab) :=
      (hm_wt.indicator (hS.preimage hfl)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_ab.aemeasurable]
    have hpar_lint : ∀ f : ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ x, f x ∂parameterLaw = ∫⁻ x, ENNReal.ofReal (parameterDensity x) * f x ∂volume :=
      fun f hf => by
        rw [parameterLaw, show (ENNReal.ofReal ∘ parameterDensity) = fun x => ENNReal.ofReal (parameterDensity x) from rfl]
        exact lintegral_withDensity_eq_lintegral_mul _ measurable_parameterDensity.ennreal_ofReal hf
    have hstep1 : ∫⁻ a, ∫⁻ b, (flattenedSample ⁻¹' S).indicator
          (fun p => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2) (z, a, b) ∂parameterLaw ∂parameterLaw =
        ∫⁻ a, ENNReal.ofReal (parameterDensity a) *
          (∫⁻ b, ENNReal.ofReal (parameterDensity b) *
            S.indicator (fun _ => ENNReal.ofReal (‖a + b - 2 * z‖ ^ 2)) (z, -(a - z) * (b - z)) ∂volume) ∂volume := by
      have hm_outer : Measurable fun a : ℂ =>
          ∫⁻ b, (flattenedSample ⁻¹' S).indicator
            (fun p => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2) (z, a, b) ∂parameterLaw :=
        hm_ab.lintegral_prod_right'
      rw [hpar_lint _ hm_outer]
      refine lintegral_congr fun a => ?_
      congr 1
      have hm_b0 : Measurable fun b : ℂ =>
          (flattenedSample ⁻¹' S).indicator
            (fun p => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2) (z, a, b) :=
        hm_ab.comp (measurable_const.prodMk measurable_id)
      rw [hpar_lint _ hm_b0]
      refine lintegral_congr fun b => ?_
      congr 1
      by_cases hm : (z, -(a - z) * (b - z)) ∈ S
      · rw [indicator_of_mem (show (z, a, b) ∈ flattenedSample ⁻¹' S from hm),
            indicator_of_mem hm, ENNReal.ofReal_pow (norm_nonneg _)]
      · rw [indicator_of_notMem (show (z, a, b) ∉ flattenedSample ⁻¹' S from hm),
            indicator_of_notMem hm]
    rw [hstep1]
    rw [← lintegral_add_left_eq_self (f := fun a => ENNReal.ofReal (parameterDensity a) *
          ∫⁻ b, ENNReal.ofReal (parameterDensity b) *
            S.indicator (fun _ => ENNReal.ofReal (‖a + b - 2 * z‖ ^ 2)) (z, -(a - z) * (b - z)) ∂volume) z]
    have hne0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
      rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
    have hstep2 : ∫⁻ u, ENNReal.ofReal (parameterDensity (z + u)) *
          ∫⁻ b, ENNReal.ofReal (parameterDensity b) *
            S.indicator (fun _ => ENNReal.ofReal (‖z + u + b - 2 * z‖ ^ 2))
              (z, -(z + u - z) * (b - z)) ∂volume =
        ∫⁻ u, ∫⁻ w, ENNReal.ofReal (‖u - w / u‖ ^ 2 * normalIntegrand z w u) * S.indicator 1 (z, w) ∂volume := by
      refine lintegral_congr_ae (hne0.mono fun u hu => ?_)
      dsimp only
      rw [show z + u - z = u by ring,
          ← lintegral_add_left_eq_self (f := fun b =>
            ENNReal.ofReal (parameterDensity b) *
              S.indicator (fun _ => ENNReal.ofReal (‖z + u + b - 2 * z‖ ^ 2)) (z, -u * (b - z))) z]
      have hch := lintegral_comp_mul_left_complex (neg_ne_zero.mpr hu)
        (g := fun w => ENNReal.ofReal (parameterDensity (z - w / u)) *
          ENNReal.ofReal (‖u - w / u‖ ^ 2) * S.indicator 1 (z, w))
        (((measurable_parameterDensity.comp (by fun_prop)).ennreal_ofReal.mul (by fun_prop)).mul
          ((measurable_const.indicator hS).comp (by fun_prop)))
      have hshift : ∫⁻ b', ENNReal.ofReal (parameterDensity (z + b')) *
            S.indicator (fun _ => ENNReal.ofReal (‖z + u + (z + b') - 2 * z‖ ^ 2))
              (z, -u * (z + b' - z)) =
          ∫⁻ w, ENNReal.ofReal (‖-u‖ ^ 2)⁻¹ *
            (ENNReal.ofReal (parameterDensity (z - w / u)) *
              ENNReal.ofReal (‖u - w / u‖ ^ 2) * S.indicator 1 (z, w)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hch]
        refine lintegral_congr fun b' => ?_
        have h1 : z - (-u * b') / u = z + b' := by field_simp [hu]; ring
        have h2 : u - (-u * b') / u = u + b' := by field_simp [hu]; ring
        have h3 : z + u + (z + b') - 2 * z = u + b' := by ring
        have h4 : -u * (z + b' - z) = -u * b' := by ring
        rw [h1, h2, h3, h4]
        by_cases hm : (z, -u * b') ∈ S
        · rw [indicator_of_mem hm, indicator_of_mem hm, Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero, mul_zero]
      rw [hshift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      rw [norm_neg, ← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1; unfold normalIntegrand
      rw [ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_div_of_pos (pow_pos (norm_pos_iff.mpr hu) 2),
          ENNReal.ofReal_mul (parameterDensity_nonneg _),
          ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.mpr hu) 2), div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hstep2]
    have hm_sw : Measurable (Function.uncurry fun u w : ℂ =>
        ENNReal.ofReal (‖u - w / u‖ ^ 2 * normalIntegrand z w u) * S.indicator 1 (z, w)) := by
      have hm1 : Measurable fun p : ℂ × ℂ => ENNReal.ofReal (‖p.1 - p.2 / p.1‖ ^ 2 * normalIntegrand z p.2 p.1) := by
        unfold normalIntegrand
        exact (((measurable_fst.sub (measurable_snd.div measurable_fst)).norm.pow_const 2).mul
          (((measurable_parameterDensity.comp (by fun_prop)).mul
            (measurable_parameterDensity.comp (by fun_prop))).div
            ((continuous_norm.comp continuous_fst).pow 2).measurable)).ennreal_ofReal
      exact hm1.mul ((measurable_const.indicator hS).comp (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap hm_sw.aemeasurable]
    have hnw0 : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := hne0
    refine lintegral_congr_ae (hnw0.mono fun w hw => ?_)
    dsimp only
    by_cases hzw : (z, w) ∈ S
    · simp only [indicator_of_mem hzw, Pi.one_apply, mul_one]
      exact (ofReal_integral_eq_lintegral_ofReal (tangentIntegrand_integrable hw)
        (Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (normalIntegrand_nonneg z w u))).symm
    · simp only [indicator_of_notMem hzw]
      refine (lintegral_congr fun u => ?_).trans lintegral_zero
      rw [mul_zero]
  have hfin_eq : (∫⁻ x : ℂ, ∫⁻ y : ℂ × ℂ, (flattenedSample ⁻¹' S).indicator
      (fun p => ENNReal.ofReal ‖p.2.1 + p.2.2 - 2 * p.1‖ ^ 2) (x, y)
      ∂(parameterLaw.prod parameterLaw) ∂volume) =
      ∫⁻ z : ℂ, ∫⁻ w : ℂ, S.indicator (fun p => ENNReal.ofReal (conicTangentDensity p.1 p.2)) (z, w) ∂volume :=
    lintegral_congr hinner_z
  refine hfin_eq.trans ?_
  have hm_dens : Measurable fun p : ℂ × ℂ =>
      S.indicator (fun q => ENNReal.ofReal (conicTangentDensity q.1 q.2)) p := by
    refine Measurable.indicator ?_ hS
    unfold conicTangentDensity
    have hm_int : StronglyMeasurable fun q : (ℂ × ℂ) × ℂ =>
        ‖q.2 - q.1.2 / q.2‖ ^ 2 * normalIntegrand q.1.1 q.1.2 q.2 := by
      unfold normalIntegrand
      exact (((measurable_snd.sub ((measurable_snd.comp measurable_fst).div measurable_snd)).norm.pow_const 2).mul
        (((measurable_parameterDensity.comp (by fun_prop)).mul
          (measurable_parameterDensity.comp (by fun_prop))).div
          ((continuous_norm.comp continuous_snd).pow 2).measurable)).stronglyMeasurable
    exact hm_int.integral_prod_right'.measurable.ennreal_ofReal
  rw [← lintegral_prod _ hm_dens.aemeasurable, lintegral_indicator hS, Measure.volume_eq_prod]

private lemma normalAction_secantLaw (φ : Chart 1 → ℝ)
    (hφ_smooth : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ) (hφ_cs : HasCompactSupport φ) :
    normalAction secantLaw φ =
      ∫ p, φ ((fun _ => p.1), p.2 + p.1 ^ 2) ∂conicNormalMeasure := by
  haveI : IsProbabilityMeasure parameterLaw := isProbabilityMeasure_parameterLaw
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_cs
  have hφ_bd : ∀ z, ‖φ z‖ ≤ M := fun z => by simpa [Real.norm_eq_abs] using hM z
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : Chart 1)
  have hφ_supp : ∀ x : Fin 1 → ℂ, ∀ y : ℂ, R < ‖x 0‖ → φ (x, y) = 0 := by
    intro x y hgt
    by_contra hne
    have hd : dist (x, y) 0 ≤ R := hR (subset_tsupport _ hne)
    have hx : ‖x 0‖ ≤ R := calc
      ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
      _ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
      _ = dist (x, y) 0 := by rw [Prod.dist_eq]; simp
      _ ≤ R := hd
    linarith
  have hsec_meas : Measurable secantForm := by unfold secantForm; fun_prop
  have hlhs : normalAction secantLaw φ =
      ∫ ab : ℂ × ℂ, (∫ z : ℂ, φ ((fun _ => z), (ab.1 + ab.2) * z - ab.1 * ab.2) ∂volume)
        ∂(parameterLaw.prod parameterLaw) := by
    unfold normalAction secantLaw
    have hsm : StronglyMeasurable (fun L : AffineForm 1 => if L.2.2 = 0 then (0 : ℝ) else
        ∫ x : Fin 1 → ℂ, φ (x, -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2) ∂volume) := by
      refine StronglyMeasurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
        stronglyMeasurable_const ?_
      have hm_ev : StronglyMeasurable fun p : AffineForm 1 × (Fin 1 → ℂ) =>
          φ (p.2, -(p.1.1 + ∑ i, p.1.2.1 i * p.2 i) / p.1.2.2) := by
        refine hφ_cont.measurable.comp ?_ |>.stronglyMeasurable
        exact measurable_snd.prodMk ((measurable_fst.comp measurable_fst |>.add
          (Finset.measurable_sum _ fun i _ =>
            ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).mul
              ((measurable_pi_apply i).comp measurable_snd))).neg.div
          (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      exact hm_ev.integral_prod_right'
    rw [integral_map hsec_meas.aemeasurable hsm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ab => ?_)
    have hr_pos : 0 < Real.sqrt (‖ab.1 * ab.2‖ ^ 2 + ‖ab.1 + ab.2‖ ^ 2 + 1) :=
      Real.sqrt_pos.mpr (by positivity)
    have hr_ne : (Real.sqrt (‖ab.1 * ab.2‖ ^ 2 + ‖ab.1 + ab.2‖ ^ 2 + 1) : ℂ) ≠ 0 := by
      exact_mod_cast hr_pos.ne'
    have hinv_ne : (secantForm ab).2.2 ≠ 0 := by
      dsimp [secantForm]; exact div_ne_zero one_ne_zero hr_ne
    dsimp only
    rw [if_neg hinv_ne]
    dsimp only [secantForm]
    have hmp := volume_preserving_funUnique (Fin 1) ℂ
    rw [← hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only; congr 1; apply Prod.ext
    · ext i; fin_cases i; rfl
    · simp only [Fin.sum_univ_one, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
      field_simp [hr_ne]; ring
  have hdom_ball : Integrable (fun p : ℂ × ℂ × ℂ =>
      (Metric.closedBall (0 : ℂ) R).indicator (fun _ => M) p.1)
      (volume.prod (parameterLaw.prod parameterLaw)) := by
    have h1 : Integrable ((Metric.closedBall (0 : ℂ) R).indicator fun _ => M) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    simpa [mul_one] using h1.mul_prod (integrable_const (1 : ℝ) : Integrable _ (parameterLaw.prod parameterLaw))
  have hbd_fn : ∀ (g : ℂ × ℂ × ℂ → ℂ), ∀ p : ℂ × ℂ × ℂ,
      ‖φ ((fun _ => p.1), g p)‖ ≤ (Metric.closedBall (0 : ℂ) R).indicator (fun _ => M) p.1 := by
    intro g p
    by_cases hm : p.1 ∈ Metric.closedBall (0 : ℂ) R
    · rw [indicator_of_mem hm]; exact hφ_bd _
    · rw [indicator_of_notMem hm]
      have hgt : R < ‖p.1‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hm; exact hm
      rw [hφ_supp _ _ hgt, norm_zero]
  have hrhs : ∫ p, φ ((fun _ => p.1), p.2 + p.1 ^ 2) ∂conicNormalMeasure =
      ∫ z : ℂ, ∫ ab : ℂ × ℂ, φ ((fun _ => z), (ab.1 + ab.2) * z - ab.1 * ab.2)
        ∂(parameterLaw.prod parameterLaw) ∂volume := by
    have hfl : Measurable flattenedSample := measurable_flattenedSample
    have hφ_c : Continuous fun p : ℂ × ℂ => φ ((fun _ => p.1), p.2 + p.1 ^ 2) :=
      hφ_cont.comp ((continuous_pi fun _ => continuous_fst).prodMk (continuous_snd.add (continuous_fst.pow 2)))
    rw [conicNormalMeasure, integral_map hfl.aemeasurable hφ_c.aestronglyMeasurable, spaceAndSamples]
    dsimp only [flattenedSample]
    have hint : Integrable (fun p : ℂ × ℂ × ℂ =>
        φ ((fun _ => p.1), -(p.2.1 - p.1) * (p.2.2 - p.1) + p.1 ^ 2))
        (volume.prod (parameterLaw.prod parameterLaw)) :=
      hdom_ball.mono' (hφ_c.measurable.comp hfl).aestronglyMeasurable
        (Eventually.of_forall (hbd_fn _))
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun z =>
      integral_congr_ae (Eventually.of_forall fun ab => by congr 1; congr 1; ring))
  rw [hlhs, hrhs]
  have hint_prod : Integrable (fun p : ℂ × ℂ × ℂ =>
      φ ((fun _ => p.1), (p.2.1 + p.2.2) * p.1 - p.2.1 * p.2.2))
      (volume.prod (parameterLaw.prod parameterLaw)) :=
    hdom_ball.mono' (hφ_cont.comp ((continuous_pi fun _ => continuous_fst).prodMk (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall (hbd_fn _))
  exact (integral_integral_swap hint_prod).symm

/-! ## Section 5: Poincaré–Lelong identity (Part 1) -/

private lemma of_top_le_three {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) f) : ContDiff ℝ 3 f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma integrable_abs_log_norm_ball (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun u : ℂ => |Real.log ‖u‖|) (Metric.ball 0 R) volume := by
  have hS : MeasurableSet (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.measurableSet
  have hlin : ∫⁻ u in Metric.ball (0 : ℂ) R, ENNReal.ofReal |Real.log ‖u‖| < ⊤ := by
    rw [← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm,
        show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
        Measure.volume_eq_prod, setLIntegral_prod]
    · have hinner : ∀ r ∈ Ioi (0 : ℝ),
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • (Metric.ball (0 : ℂ) R).indicator
              (fun u => ENNReal.ofReal |Real.log ‖u‖|) (Complex.polarCoord.symm (r, θ)) =
          (Ioo 0 R).indicator (fun r => ENNReal.ofReal (2 * Real.pi * (r * |Real.log r|))) r := by
        intro r hr
        have hr0 : 0 < r := hr
        by_cases hrm : r < R
        · rw [indicator_of_mem (show r ∈ Ioo 0 R from ⟨hr0, hrm⟩)]
          have hc : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r • (Metric.ball (0 : ℂ) R).indicator
                (fun u => ENNReal.ofReal |Real.log ‖u‖|) (Complex.polarCoord.symm (r, θ)) =
              ENNReal.ofReal (r * |Real.log r|) := by
            intro θ _
            have hm : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) R := by
              simp [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0, hrm]
            rw [indicator_of_mem hm, Complex.norm_polarCoord_symm, abs_of_pos hr0,
                smul_eq_mul, ← ENNReal.ofReal_mul hr0.le]
          rw [setLIntegral_congr_fun measurableSet_Ioo hc, setLIntegral_const,
              Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring,
              ← ENNReal.ofReal_mul (mul_nonneg hr0.le (abs_nonneg _)), mul_comm]
        · rw [indicator_of_notMem (fun h => hrm h.2)]
          have hc : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal r • (Metric.ball (0 : ℂ) R).indicator
                (fun u => ENNReal.ofReal |Real.log ‖u‖|) (Complex.polarCoord.symm (r, θ)) = 0 := by
            intro θ _
            have hm : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) R := by
              simp [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0, hrm]
            rw [indicator_of_notMem hm, smul_zero]
          rw [setLIntegral_congr_fun measurableSet_Ioo hc, lintegral_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
          lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo,
          show Ioo 0 R ∩ Ioi 0 = Ioo 0 R from inter_eq_left.mpr fun r hr => hr.1]
      have hc : Continuous (fun r : ℝ => 2 * Real.pi * |r * Real.log r|) :=
        continuous_const.mul Real.continuous_mul_log.abs
      have hint : IntegrableOn (fun r : ℝ => 2 * Real.pi * (r * |Real.log r|)) (Ioo 0 R) volume :=
        (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          (fun r hr => by simp [abs_mul, abs_of_pos hr.1]) measurableSet_Ioo
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
          mul_nonneg (by positivity) (mul_nonneg hr.1.le (abs_nonneg _)))]
      exact ENNReal.ofReal_lt_top
    · refine (measurable_fst.ennreal_ofReal.mul ?_).aemeasurable
      exact (((Real.measurable_log.comp continuous_norm.measurable).abs.ennreal_ofReal).indicator hS).comp
        measurable_complex_polarCoord_symm
  refine ⟨(Real.measurable_log.comp continuous_norm.measurable).abs.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have heq : (fun u : ℂ => ‖|Real.log ‖u‖|‖ₑ) = fun u => ENNReal.ofReal |Real.log ‖u‖| := by
    ext u; rw [Real.enorm_eq_ofReal (abs_nonneg _)]
  rw [heq]; exact hlin

private lemma lintegral_max_neg_log_unitBall_lt_top :
    ∫⁻ u : ℂ, ENNReal.ofReal (max 0 (-Real.log ‖u‖)) < ⊤ := by
  have heq : (fun u : ℂ => ENNReal.ofReal (max 0 (-Real.log ‖u‖))) =
      (Metric.ball (0 : ℂ) 1).indicator (fun u => ENNReal.ofReal (max 0 (-Real.log ‖u‖))) := by
    ext u
    by_cases hu : u ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu]
      have hge : 1 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hlog : 0 ≤ Real.log ‖u‖ := Real.log_nonneg hge
      rw [max_eq_left (by linarith), ENNReal.ofReal_zero]
  rw [heq, lintegral_indicator Metric.isOpen_ball.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono fun u => ?_)
    (integrable_abs_log_norm_ball 1 one_pos).hasFiniteIntegral
  have hle : max 0 (-Real.log ‖u‖) ≤ |Real.log ‖u‖| :=
    max_le (abs_nonneg _) (neg_le_abs _)
  calc ENNReal.ofReal (max 0 (-Real.log ‖u‖))
      ≤ ENNReal.ofReal |Real.log ‖u‖| := ENNReal.ofReal_le_ofReal hle
    _ = ‖|Real.log ‖u‖|‖ₑ := (Real.enorm_eq_ofReal (abs_nonneg _)).symm

private lemma integral_iteratedDeriv_two_eq_zero (f : ℝ → ℝ)
    (hf_smooth : ContDiff ℝ 3 f) (hf_cs : HasCompactSupport f) :
    ∫ t : ℝ, iteratedDeriv 2 f t = 0 := by
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R > 0, ∀ t : ℝ, R ≤ |t| → t ∉ tsupport f := by
    obtain ⟨R0, hR0⟩ := hf_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R0 0 + 1, by positivity, fun t ht hmem => ?_⟩
    have hd : |t| ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hmem
    linarith [le_max_left R0 0]
  have hderiv_supp : ∀ t : ℝ, R ≤ |t| → deriv f t = 0 := fun t ht => by
    have hz : f =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem
      ((isClosed_tsupport f).isOpen_compl.mem_nhds (hR_supp t ht))
      fun s hs => image_eq_zero_of_notMem_tsupport hs
    simpa using hz.deriv_eq
  have h2_supp : ∀ t : ℝ, R ≤ |t| → iteratedDeriv 2 f t = 0 := fun t ht => by
    have hz : f =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem
      ((isClosed_tsupport f).isOpen_compl.mem_nhds (hR_supp t ht))
      fun s hs => image_eq_zero_of_notMem_tsupport hs
    simpa using hz.iteratedDeriv_eq 2
  have heq : ∫ t : ℝ, iteratedDeriv 2 f t = ∫ t in (-R)..R, iteratedDeriv 2 f t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => h2_supp t ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [heq]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := deriv f) (f' := iteratedDeriv 2 f) (a := -R) (b := R)
    (fun t _ => by
      have hd := (hf_smooth.differentiable_iteratedDeriv 1 (by norm_num)).differentiableAt.hasDerivAt
        (x := t)
      have he1 : iteratedDeriv 1 f = deriv f := iteratedDeriv_one
      have he2 : iteratedDeriv 2 f t = deriv (deriv f) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [he1] at hd; rw [he2]; exact hd)
    ((hf_smooth.continuous_iteratedDeriv 2 (by norm_num)).intervalIntegrable _ _)
  rw [hftc, hderiv_supp R (by rw [abs_of_pos hR_pos]),
      hderiv_supp (-R) (by rw [abs_neg, abs_of_pos hR_pos]), sub_self]

private lemma iteratedDeriv_two_dir_eq_sndFDeriv {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (u v : ℂ) :
    iteratedDeriv 2 (fun t : ℝ => ψ (u + (t : ℂ) * v)) 0 =
      fderiv ℝ (fderiv ℝ ψ) u v v := by
  have hg_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ => u + (s : ℂ) * v) v t := fun t => by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add u
    rwa [show Complex.ofRealCLM 1 * v = v by simp] at h1
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ψ (u + (s : ℂ) * v))
      (fderiv ℝ ψ (u + (t : ℂ) * v) v) t := fun t =>
    (hψ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hg_at t)
  have hd_eq : deriv (fun s : ℝ => ψ (u + (s : ℂ) * v)) =
      fun t : ℝ => fderiv ℝ ψ (u + (t : ℂ) * v) v := funext fun t => (h1 t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq]
  have hf2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) (u + ((0 : ℝ) : ℂ) * v))
      (u + ((0 : ℝ) : ℂ) * v) :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hclm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf2.comp_hasDerivAt (0 : ℝ) (hg_at 0))
  have hd := hclm.deriv
  rw [show u + ((0 : ℝ) : ℂ) * v = u by simp] at hd
  exact hd

private lemma verticalLaplacian_eq_sndFDeriv {n : ℕ} {φ : Chart n → ℝ}
    (hφ : ContDiff ℝ 3 φ) (x : Fin n → ℂ) (y : ℂ) :
    verticalLaplacian φ (x, y) =
      fderiv ℝ (fderiv ℝ (fun w => φ (x, w))) y 1 1 +
      fderiv ℝ (fderiv ℝ (fun w => φ (x, w))) y Complex.I Complex.I := by
  have hψ : ContDiff ℝ 3 (fun w => φ (x, w)) := hφ.comp (contDiff_const.prodMk contDiff_id)
  unfold verticalLaplacian
  have h1 := iteratedDeriv_two_dir_eq_sndFDeriv hψ y 1
  have h2 := iteratedDeriv_two_dir_eq_sndFDeriv hψ y Complex.I
  simpa using congrArg₂ (· + ·) h1 h2

private lemma continuous_verticalLaplacian {n : ℕ} {φ : Chart n → ℝ}
    (hφ : ContDiff ℝ 3 φ) : Continuous (verticalLaplacian φ) := by
  have hcont_dir : ∀ v : ℂ, Continuous fun z : Chart n =>
      fderiv ℝ (fderiv ℝ (fun w => φ (z.1, w))) z.2 v v := by
    intro v
    have heq : (fun z : Chart n => fderiv ℝ (fderiv ℝ (fun w => φ (z.1, w))) z.2 v v) =
        fun z : Chart n => fderiv ℝ (fderiv ℝ φ) z (0, v) (0, v) := by
      ext ⟨x, y⟩
      have hψ : ContDiff ℝ 3 (fun w => φ (x, w)) := hφ.comp (contDiff_const.prodMk contDiff_id)
      rw [← iteratedDeriv_two_dir_eq_sndFDeriv hψ y v]
      have hg_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (x, y + (s : ℂ) * v)) (0, v) t := fun t => by
        have h2 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add y
        rw [show Complex.ofRealCLM 1 * v = v by simp] at h2
        exact (hasDerivAt_const t x).prodMk h2
      have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => φ (x, y + (s : ℂ) * v))
          (fderiv ℝ φ (x, y + (t : ℂ) * v) (0, v)) t := fun t =>
        (hφ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hg_at t)
      have hd_eq : deriv (fun s : ℝ => φ (x, y + (s : ℂ) * v)) =
          fun t : ℝ => fderiv ℝ φ (x, y + (t : ℂ) * v) (0, v) := funext fun t => (h1 t).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd_eq]
      have hf2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (x, y + ((0 : ℝ) : ℂ) * v))
          (x, y + ((0 : ℝ) : ℂ) * v) :=
        ((hφ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)).differentiableAt.hasFDerivAt
      have hd := ((ContinuousLinearMap.apply ℝ ℝ ((0 : Fin n → ℂ), v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hf2.comp_hasDerivAt (0 : ℝ) (hg_at 0))).deriv
      rw [show (x, y + ((0 : ℝ) : ℂ) * v) = (x, y) by simp] at hd
      exact hd
    rw [heq]
    exact (((hφ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous.clm_apply
      continuous_const).clm_apply continuous_const
  have heq : verticalLaplacian φ = fun z : Chart n =>
      fderiv ℝ (fderiv ℝ (fun w => φ (z.1, w))) z.2 1 1 +
      fderiv ℝ (fderiv ℝ (fun w => φ (z.1, w))) z.2 Complex.I Complex.I :=
    funext fun ⟨x, y⟩ => verticalLaplacian_eq_sndFDeriv hφ x y
  rw [heq]; exact (hcont_dir 1).add (hcont_dir Complex.I)

private lemma support_verticalLaplacian_subset_tsupport {n : ℕ} (φ : Chart n → ℝ) :
    Function.support (verticalLaplacian φ) ⊆ tsupport φ := by
  intro z hz
  by_contra hnm
  have hnhd : (tsupport φ)ᶜ ∈ 𝓝 z := (isClosed_tsupport φ).isOpen_compl.mem_nhds hnm
  have h0 : ∀ v : ℂ, iteratedDeriv 2 (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * v)) 0 = 0 := fun v => by
    have hc : Continuous fun t : ℝ => (z.1, z.2 + (t : ℂ) * v) :=
      continuous_const.prodMk (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hz0 : (fun t : ℝ => φ (z.1, z.2 + (t : ℂ) * v)) =ᶠ[𝓝 0] 0 :=
      (hc.continuousAt (x := (0 : ℝ)) |>.tendsto.eventually
        (by
          change (tsupport φ)ᶜ ∈ 𝓝 (z.1, z.2 + ((0 : ℝ) : ℂ) * v)
          rwa [show (z.1, z.2 + ((0 : ℝ) : ℂ) * v) = z by simp])).mono
        fun t ht => image_eq_zero_of_notMem_tsupport ht
    simpa using hz0.iteratedDeriv_eq 2
  have h1 : iteratedDeriv 2 (fun t : ℝ => φ (z.1, z.2 + (t : ℂ))) 0 = 0 := by simpa using h0 1
  have h2 := h0 Complex.I
  exact hz (by unfold verticalLaplacian; rw [h1, h2, add_zero])

private lemma integral_verticalLaplacian_eq_zero {n : ℕ} (φ : Chart n → ℝ)
    (hφ : ContDiff ℝ 3 φ) (hφ_cs : HasCompactSupport φ) (x : Fin n → ℂ) :
    ∫ y : ℂ, verticalLaplacian φ (x, y) = 0 := by
  let ψ : ℂ → ℝ := fun y => φ (x, y)
  have hψ : ContDiff ℝ 3 ψ := hφ.comp (contDiff_const.prodMk contDiff_id)
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact
      (hφ_cs.isCompact.image continuous_snd) fun y hy => ⟨(x, y), subset_tsupport _ hy, rfl⟩
  have hdir_cont : ∀ v : ℂ, Continuous fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y v v := fun v =>
    (((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous.clm_apply
      continuous_const).clm_apply continuous_const
  have hdir_cs : ∀ v : ℂ, HasCompactSupport fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y v v := fun v =>
    HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun y hy => by
      by_contra hnm
      have hc : Continuous fun t : ℝ => y + (t : ℂ) * v := by fun_prop
      have hz0 : (fun t : ℝ => ψ (y + (t : ℂ) * v)) =ᶠ[𝓝 0] 0 :=
        (hc.continuousAt (x := (0 : ℝ)) |>.tendsto.eventually
          (by
            change (tsupport ψ)ᶜ ∈ 𝓝 (y + ((0 : ℝ) : ℂ) * v)
            rw [show y + ((0 : ℝ) : ℂ) * v = y by simp]
            exact (isClosed_tsupport ψ).isOpen_compl.mem_nhds hnm)).mono
          fun t ht => image_eq_zero_of_notMem_tsupport ht
      exact hy (by
        change fderiv ℝ (fderiv ℝ ψ) y v v = 0
        rw [← iteratedDeriv_two_dir_eq_sndFDeriv hψ y v]
        simpa using hz0.iteratedDeriv_eq 2)
  have hdir_zero : ∀ (v : ℂ) (hv : v = 1 ∨ v = Complex.I),
      ∫ y : ℂ, fderiv ℝ (fderiv ℝ ψ) y v v = 0 := by
    intro v hv
    have hint : Integrable (fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y v v) volume :=
      (hdir_cont v).integrable_of_hasCompactSupport (hdir_cs v)
    rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hint' : Integrable ((fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y v v) ∘
        Complex.measurableEquivRealProd.symm) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hint
    rcases hv with rfl | rfl
    · change ∫ x : ℝ × ℝ, ((fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y 1 1) ∘
        Complex.measurableEquivRealProd.symm) x ∂volume = 0
      rw [Measure.volume_eq_prod, integral_prod_symm _ hint']
      refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
      let f : ℝ → ℝ := fun a => ψ ⟨a, b⟩
      have hf_s : ContDiff ℝ 3 f :=
        hψ.comp (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const))
      have hf_cs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact (hψ_cs.isCompact.image Complex.continuous_re)
          fun a ha => ⟨⟨a, b⟩, subset_tsupport _ ha, rfl⟩
      have heq : ∀ a : ℝ, ((fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y 1 1) ∘
          Complex.measurableEquivRealProd.symm) (a, b) = iteratedDeriv 2 f a := fun a => by
        dsimp only [Function.comp_apply]
        rw [show Complex.measurableEquivRealProd.symm (a, b) = (⟨a, b⟩ : ℂ) from rfl,
            ← iteratedDeriv_two_dir_eq_sndFDeriv hψ ⟨a, b⟩ 1,
            show (fun t : ℝ => ψ (⟨a, b⟩ + (t : ℂ) * 1)) = fun t => f (a + t)
              from funext fun t => by dsimp [f]; congr 1; exact Complex.ext (by simp) (by simp),
            iteratedDeriv_comp_const_add]; dsimp only; rw [add_zero]
      simp_rw [heq]; exact integral_iteratedDeriv_two_eq_zero f hf_s hf_cs
    · change ∫ x : ℝ × ℝ, ((fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y Complex.I Complex.I) ∘
        Complex.measurableEquivRealProd.symm) x ∂volume = 0
      rw [Measure.volume_eq_prod, integral_prod _ hint']
      refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
      let f : ℝ → ℝ := fun b => ψ ⟨a, b⟩
      have hf_s : ContDiff ℝ 3 f :=
        hψ.comp (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
      have hf_cs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact (hψ_cs.isCompact.image Complex.continuous_im)
          fun b hb => ⟨⟨a, b⟩, subset_tsupport _ hb, rfl⟩
      have heq : ∀ b : ℝ, ((fun y : ℂ => fderiv ℝ (fderiv ℝ ψ) y Complex.I Complex.I) ∘
          Complex.measurableEquivRealProd.symm) (a, b) = iteratedDeriv 2 f b := fun b => by
        dsimp only [Function.comp_apply]
        rw [show Complex.measurableEquivRealProd.symm (a, b) = (⟨a, b⟩ : ℂ) from rfl,
            ← iteratedDeriv_two_dir_eq_sndFDeriv hψ ⟨a, b⟩ Complex.I,
            show (fun t : ℝ => ψ (⟨a, b⟩ + (t : ℂ) * Complex.I)) = fun t => f (b + t)
              from funext fun t => by dsimp [f]; congr 1; exact Complex.ext (by simp) (by simp),
            iteratedDeriv_comp_const_add]; dsimp only; rw [add_zero]
      simp_rw [heq]; exact integral_iteratedDeriv_two_eq_zero f hf_s hf_cs
  simp_rw [verticalLaplacian_eq_sndFDeriv hφ x]
  rw [integral_add ((hdir_cont 1).integrable_of_hasCompactSupport (hdir_cs 1))
        ((hdir_cont Complex.I).integrable_of_hasCompactSupport (hdir_cs Complex.I)),
      hdir_zero 1 (Or.inl rfl), hdir_zero Complex.I (Or.inr rfl), add_zero]

private lemma hasDerivAt_fderiv_apply {ψ : ℂ → ℝ} {γ v : ℝ → ℂ} {γ' v' : ℂ} {t : ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hγ : HasDerivAt γ γ' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => fderiv ℝ ψ (γ s) (v s))
      (fderiv ℝ (fderiv ℝ ψ) (γ t) γ' (v t) + fderiv ℝ ψ (γ t) v') t := by
  have hdiff_f1 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hL : HasDerivAt (fun s : ℝ => fderiv ℝ ψ (γ s))
      (fderiv ℝ (fderiv ℝ ψ) (γ t) γ') t :=
    (hdiff_f1.differentiableAt (x := γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hB : HasFDerivAt (fun q : (ℂ →L[ℝ] ℝ) × ℂ => q.1 q.2)
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℝ)).deriv (fderiv ℝ ψ (γ t), v t))
      (fderiv ℝ ψ (γ t), v t) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℝ)).hasFDerivAt (fderiv ℝ ψ (γ t), v t)
  have hd_eq : ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℂ) (F := ℝ)).deriv
      (fderiv ℝ ψ (γ t), v t)) (fderiv ℝ (fderiv ℝ ψ) (γ t) γ', v') =
      fderiv ℝ (fderiv ℝ ψ) (γ t) γ' (v t) + fderiv ℝ ψ (γ t) v' := by
    change fderiv ℝ ψ (γ t) v' + fderiv ℝ (fderiv ℝ ψ) (γ t) γ' (v t) = _
    exact add_comm _ _
  rw [← hd_eq]
  exact hB.comp_hasDerivAt t (hL.prodMk hv)

private lemma polar_lap_eq {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 3 ψ) {r θ : ℝ} (hr : 0 < r) :
    r * (fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) 1 1 +
         fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) Complex.I Complex.I) =
      (r * fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ))
          (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp ((θ : ℂ) * Complex.I)) +
       fderiv ℝ ψ (Complex.polarCoord.symm (r, θ)) (Complex.exp ((θ : ℂ) * Complex.I))) +
      r⁻¹ * deriv (fun φ : ℝ =>
        fderiv ℝ ψ (Complex.polarCoord.symm (r, φ))
          ((r : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * Complex.I))) θ := by
  let e_r : ℝ → ℂ := fun φ => Complex.exp ((φ : ℂ) * Complex.I)
  let e_θ : ℝ → ℂ := fun φ => e_r φ * Complex.I
  have hderiv_er : HasDerivAt e_r (e_θ θ) θ := by
    have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    exact (Complex.hasDerivAt_exp _).comp θ h1
  have hderiv_eθ : HasDerivAt e_θ (-e_r θ) θ := by
    have h1 := hderiv_er.mul_const Complex.I
    have heq : e_θ θ * Complex.I = -e_r θ := by dsimp [e_θ]; rw [mul_assoc, Complex.I_mul_I]; ring
    rwa [heq] at h1
  have hp_eq : ∀ φ : ℝ, Complex.polarCoord.symm (r, φ) = (r : ℂ) * e_r φ := fun φ => by
    dsimp [e_r]; rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hderiv_p_θ : HasDerivAt (fun φ : ℝ => Complex.polarCoord.symm (r, φ)) ((r : ℂ) * e_θ θ) θ := by
    simp_rw [hp_eq]
    simpa [mul_assoc] using hderiv_er.const_mul (r : ℂ)
  have hdiff_f1 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2_symm : fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) Complex.I 1 =
      fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) 1 Complex.I :=
    ((hψ.contDiffAt (x := Complex.polarCoord.symm (r, θ))).isSymmSndFDerivAt (by norm_num)).eq Complex.I 1
  have hD1_θ : HasDerivAt (fun φ : ℝ => fderiv ℝ ψ (Complex.polarCoord.symm (r, φ)) ((r : ℂ) * e_θ φ))
      (fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) ((r : ℂ) * e_θ θ) ((r : ℂ) * e_θ θ) +
       fderiv ℝ ψ (Complex.polarCoord.symm (r, θ)) (-((r : ℂ) * e_r θ))) θ :=
    hasDerivAt_fderiv_apply hψ hderiv_p_θ (by simpa [mul_neg] using hderiv_eθ.const_mul (r : ℂ))
  change r * (fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) 1 1 +
         fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) Complex.I Complex.I) =
      (r * fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) (e_r θ) (e_r θ) +
       fderiv ℝ ψ (Complex.polarCoord.symm (r, θ)) (e_r θ)) +
      r⁻¹ * deriv (fun φ : ℝ => fderiv ℝ ψ (Complex.polarCoord.symm (r, φ)) ((r : ℂ) * e_θ φ)) θ
  rw [hD1_θ.deriv]
  have her : e_r θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    dsimp [e_r]; rw [Complex.exp_mul_I]; simp
  have heθ : e_θ θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I := by
    dsimp [e_θ]; rw [her]; simp [Complex.real_smul]; ring_nf; simp [Complex.I_sq]; ring
  have hsm2 : (r : ℂ) * e_θ θ = r • e_θ θ := by simp [Complex.real_smul]
  have hneg_sm : -((r : ℂ) * e_r θ) = (-r) • e_r θ := by simp [Complex.real_smul, neg_smul]
  rw [hsm2, hneg_sm]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [her, heθ]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hD2_symm]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]
  linear_combination -r * (fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) 1 1 +
    fderiv ℝ (fderiv ℝ ψ) (Complex.polarCoord.symm (r, θ)) Complex.I Complex.I) * hcs

private lemma poincare_lelong_plane_annulus {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {R M0 : ℝ} (hR_pos : 0 < R)
    (hR_supp : ∀ u : ℂ, R ≤ ‖u‖ → u ∉ tsupport ψ)
    (hM0 : ∀ u : ℂ, ‖fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I‖ ≤ M0)
    (B B2 : ℝ) (hD1_bd : ∀ u v, |fderiv ℝ ψ u v| ≤ B * ‖v‖)
    (hD2_bd : ∀ u v w, |fderiv ℝ (fderiv ℝ ψ) u v w| ≤ B2 * ‖v‖ * ‖w‖)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ∫ u in {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R}, Real.log ‖u‖ *
      (fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I) =
    2 * Real.pi *
      (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ψ (Complex.polarCoord.symm (ε, θ))) -
       ε * Real.log ε * ((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
         fderiv ℝ ψ (Complex.polarCoord.symm (ε, θ)) (Complex.exp ((θ : ℂ) * Complex.I)))) := by
  let lap : ℂ → ℝ := fun u =>
    fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I
  let p : ℝ → ℝ → ℂ := fun r θ => Complex.polarCoord.symm (r, θ)
  let e_r : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  let e_θ : ℝ → ℂ := fun θ => e_r θ * Complex.I
  have hp_eq : ∀ r θ, p r θ = (r : ℂ) * e_r θ := fun r θ => by
    dsimp [p, e_r]; rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hderiv_p_r : ∀ r θ, HasDerivAt (fun s : ℝ => p s θ) (e_r θ) r := fun r θ => by
    simp_rw [hp_eq]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (e_r θ)
  have hderiv_er : ∀ θ, HasDerivAt e_r (e_θ θ) θ := fun θ => by
    have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    exact (Complex.hasDerivAt_exp _).comp θ h1
  have hderiv_eθ : ∀ θ, HasDerivAt e_θ (-e_r θ) θ := fun θ => by
    have h1 := (hderiv_er θ).mul_const Complex.I
    have heq : e_θ θ * Complex.I = -e_r θ := by dsimp [e_θ]; rw [mul_assoc, Complex.I_mul_I]; ring
    rwa [heq] at h1
  have hderiv_p_θ : ∀ r θ, HasDerivAt (fun φ : ℝ => p r φ) ((r : ℂ) * e_θ θ) θ := fun r θ => by
    simp_rw [hp_eq]
    simpa [mul_assoc] using (hderiv_er θ).const_mul (r : ℂ)
  have hcont_er : Continuous e_r := by dsimp [e_r]; fun_prop
  have hcont_eθ : Continuous e_θ := hcont_er.mul continuous_const
  have hcont_p : Continuous (Function.uncurry p) := continuous_complex_polarCoord_symm
  have hcont_f1 : Continuous (fderiv ℝ ψ) := (hψ.fderiv_right (m := 2) (by norm_num)).continuous
  have hcont_f2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  have hdiff_f1 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hlap_cont : Continuous lap :=
    ((hcont_f2.clm_apply continuous_const).clm_apply continuous_const).add
      ((hcont_f2.clm_apply continuous_const).clm_apply continuous_const)
  have hcont_dθ : ∀ r : ℝ, Continuous fun θ : ℝ =>
      deriv (fun φ : ℝ => fderiv ℝ ψ (p r φ) ((r : ℂ) * e_θ φ)) θ := fun r => by
    have heq : (fun θ : ℝ => deriv (fun φ : ℝ => fderiv ℝ ψ (p r φ) ((r : ℂ) * e_θ φ)) θ) =
        fun θ => fderiv ℝ (fderiv ℝ ψ) (p r θ) ((r : ℂ) * e_θ θ) ((r : ℂ) * e_θ θ) +
          fderiv ℝ ψ (p r θ) (-((r : ℂ) * e_r θ)) := funext fun θ =>
      (hasDerivAt_fderiv_apply hψ (hderiv_p_θ r θ) (by simpa [mul_neg] using (hderiv_eθ θ).const_mul (r : ℂ))).deriv
    rw [heq]
    have hcp : Continuous fun θ : ℝ => p r θ := hcont_p.comp (continuous_const.prodMk continuous_id)
    exact (((hcont_f2.comp hcp).clm_apply (continuous_const.mul hcont_eθ)).clm_apply
      (continuous_const.mul hcont_eθ)).add
      ((hcont_f1.comp hcp).clm_apply (continuous_const.mul hcont_er).neg)
  let g : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ψ (p r θ)
  let g1 : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ ψ (p r θ) (e_r θ)
  let g2 : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ (fderiv ℝ ψ) (p r θ) (e_r θ) (e_r θ)
  have hcont_g1 : Continuous g1 := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hcont_f1.comp hcont_p).clm_apply (hcont_er.comp continuous_snd)) (-Real.pi) Real.pi)
  have hcont_g2 : Continuous g2 := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hcont_f2.comp hcont_p).clm_apply (hcont_er.comp continuous_snd)).clm_apply
        (hcont_er.comp continuous_snd)) (-Real.pi) Real.pi)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (g1 r) r := fun r => by
    have hpar := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s θ => ψ (p s θ)) (F' := fun s θ => fderiv ℝ ψ (p s θ) (e_r θ))
      (bound := fun _ => B) (s := univ) (a := -Real.pi) (b := Real.pi) (x₀ := r)
      Filter.univ_mem
      (Eventually.of_forall fun s =>
        (hψ.continuous.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      ((hψ.continuous.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
      (((hcont_f1.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).clm_apply
        hcont_er).aestronglyMeasurable)
      (Eventually.of_forall fun θ _ s _ => by
        rw [Real.norm_eq_abs]; simpa [e_r, Complex.norm_exp_ofReal_mul_I] using hD1_bd (p s θ) (e_r θ))
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun θ _ s _ =>
        (hψ.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hderiv_p_r s θ))
    exact hpar.2.const_mul (2 * Real.pi)⁻¹
  have hg1_deriv : ∀ r : ℝ, HasDerivAt g1 (g2 r) r := fun r => by
    have hpar := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s θ => fderiv ℝ ψ (p s θ) (e_r θ))
      (F' := fun s θ => fderiv ℝ (fderiv ℝ ψ) (p s θ) (e_r θ) (e_r θ))
      (bound := fun _ => B2) (s := univ) (a := -Real.pi) (b := Real.pi) (x₀ := r) (μ := volume)
      Filter.univ_mem
      (Eventually.of_forall fun s =>
        ((hcont_f1.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).clm_apply
          hcont_er).aestronglyMeasurable)
      (((hcont_f1.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).clm_apply
        hcont_er).intervalIntegrable _ _)
      ((((hcont_f2.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).clm_apply
        hcont_er).clm_apply hcont_er).aestronglyMeasurable)
      (Eventually.of_forall fun θ _ s _ => by
        rw [Real.norm_eq_abs]
        simpa [e_r, Complex.norm_exp_ofReal_mul_I] using hD2_bd (p s θ) (e_r θ) (e_r θ))
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun θ _ s _ =>
        (ContinuousLinearMap.apply ℝ ℝ (e_r θ)).hasFDerivAt.comp_hasDerivAt s
          ((hdiff_f1.differentiableAt (x := p s θ)).hasFDerivAt.comp_hasDerivAt s (hderiv_p_r s θ)))
    exact hpar.2.const_mul (2 * Real.pi)⁻¹
  let S : Set ℂ := {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [← integral_indicator hS, ← Complex.integral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod]
  have hfin_prod : IntegrableOn (fun q : ℝ × ℝ =>
      q.1 • S.indicator (fun u => Real.log ‖u‖ * lap u) (Complex.polarCoord.symm q))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hfin_rect : (volume.prod volume) (Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    let Cbd : ℝ := R * max |Real.log ε| |Real.log R| * max M0 0
    have hdom : IntegrableOn (fun q : ℝ × ℝ =>
        (Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun _ => Cbd) q)
        (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
      ((integrableOn_const (C := Cbd) (hs := hfin_rect.ne)).integrable_indicator
        (measurableSet_Ioo.prod measurableSet_Ioo)).integrableOn
    refine hdom.mono'
      ((measurable_fst.smul (((Real.measurable_log.comp continuous_norm.measurable).mul
        hlap_cont.measurable).indicator hS |>.comp measurable_complex_polarCoord_symm)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioo) fun ⟨r, θ⟩ ⟨hr, hθ⟩ => ?_)
    have hr0 : 0 < r := hr
    by_cases hrm : r ∈ Ioo ε R
    · rw [indicator_of_mem (s := Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi) ⟨hrm, hθ⟩]
      have hm : Complex.polarCoord.symm (r, θ) ∈ S := by
        simp [S, abs_of_pos hr0, hrm.1, hrm.2]
      rw [indicator_of_mem hm, Complex.norm_polarCoord_symm, abs_of_pos hr0,
          norm_smul, Real.norm_eq_abs, abs_of_pos hr0, Real.norm_eq_abs, abs_mul]
      have hlog_bd : |Real.log r| ≤ max |Real.log ε| |Real.log R| := by
        have h1 : Real.log ε ≤ Real.log r := Real.log_le_log hε hrm.1.le
        have h2 : Real.log r ≤ Real.log R := Real.log_le_log hr0 hrm.2.le
        exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ε), le_max_left |Real.log ε| |Real.log R|],
          by linarith [le_abs_self (Real.log R), le_max_right |Real.log ε| |Real.log R|]⟩
      calc r * (|Real.log r| * |lap (Complex.polarCoord.symm (r, θ))|)
          ≤ R * (max |Real.log ε| |Real.log R| * max M0 0) :=
            mul_le_mul hrm.2.le
              (mul_le_mul hlog_bd (le_trans (hM0 _) (le_max_left _ _)) (abs_nonneg _) (by positivity))
              (by positivity) hR_pos.le
        _ = Cbd := by dsimp [Cbd]; ring
    · rw [indicator_of_notMem (s := Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi) (fun h => hrm h.1)]
      have hm : Complex.polarCoord.symm (r, θ) ∉ S := fun h =>
        hrm (by simp [S, abs_of_pos hr0] at h; exact h)
      rw [indicator_of_notMem (s := S) hm, smul_zero, norm_zero]
  rw [setIntegral_prod _ hfin_prod]
  have hinner_r : ∀ r ∈ Ioi (0 : ℝ),
      ∫ θ in Ioo (-Real.pi) Real.pi,
        r • S.indicator (fun u => Real.log ‖u‖ * lap u) (Complex.polarCoord.symm (r, θ)) =
      (Ioo ε R).indicator (fun r => 2 * Real.pi * (Real.log r * (r * g2 r + g1 r))) r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases hrm : r ∈ Ioo ε R
    · rw [indicator_of_mem hrm]
      have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
          r • S.indicator (fun u => Real.log ‖u‖ * lap u) (Complex.polarCoord.symm (r, θ)) =
          Real.log r * (r * lap (p r θ)) := fun θ _ => by
        have hm : Complex.polarCoord.symm (r, θ) ∈ S := by
          simp [S, abs_of_pos hr0, hrm.1, hrm.2]
        rw [indicator_of_mem hm, Complex.norm_polarCoord_symm, abs_of_pos hr0, smul_eq_mul]
        dsimp [p]; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
          intervalIntegral.integral_const_mul]
      have hper_zero : ∫ θ in (-Real.pi)..Real.pi,
          deriv (fun φ : ℝ => fderiv ℝ ψ (p r φ) ((r : ℂ) * e_θ φ)) θ = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun φ : ℝ => fderiv ℝ ψ (p r φ) ((r : ℂ) * e_θ φ))
          (f' := deriv (fun φ : ℝ => fderiv ℝ ψ (p r φ) ((r : ℂ) * e_θ φ)))
          (a := -Real.pi) (b := Real.pi)
          (fun θ _ => (hasDerivAt_fderiv_apply hψ (hderiv_p_θ r θ)
            (by simpa [mul_neg] using (hderiv_eθ θ).const_mul (r : ℂ))).differentiableAt.hasDerivAt)
          ((hcont_dθ r).intervalIntegrable _ _)
        rw [hftc]
        have hpi : p r Real.pi = p r (-Real.pi) := by
          simp [hp_eq, e_r, Complex.exp_mul_I, Real.cos_neg, Real.sin_neg, Real.sin_pi]
        have heθ_pi : e_θ Real.pi = e_θ (-Real.pi) := by
          simp [e_θ, e_r, Complex.exp_mul_I, Real.cos_neg, Real.sin_neg, Real.sin_pi]
        rw [hpi, heθ_pi, sub_self]
      have hc1 : Continuous fun θ : ℝ =>
          r * fderiv ℝ (fderiv ℝ ψ) (p r θ) (e_r θ) (e_r θ) :=
        continuous_const.mul
          (((hcont_f2.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).clm_apply hcont_er).clm_apply
            hcont_er)
      have hc2 : Continuous fun θ : ℝ => fderiv ℝ ψ (p r θ) (e_r θ) :=
        (hcont_f1.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).clm_apply hcont_er
      have hsum_eq : ∫ θ in (-Real.pi)..Real.pi, r * lap (p r θ) =
          2 * Real.pi * (r * g2 r + g1 r) := by
        simp_rw [show ∀ θ, r * lap (p r θ) =
          (r * fderiv ℝ (fderiv ℝ ψ) (p r θ) (e_r θ) (e_r θ) + fderiv ℝ ψ (p r θ) (e_r θ)) +
          r⁻¹ * deriv (fun φ : ℝ => fderiv ℝ ψ (p r φ) ((r : ℂ) * e_θ φ)) θ
          from fun θ => polar_lap_eq hψ hr0]
        rw [intervalIntegral.integral_add
              (f := fun θ => r * fderiv ℝ (fderiv ℝ ψ) (p r θ) (e_r θ) (e_r θ) + fderiv ℝ ψ (p r θ) (e_r θ))
              (g := fun θ => r⁻¹ * deriv (fun φ : ℝ => fderiv ℝ ψ (p r φ) ((r : ℂ) * e_θ φ)) θ)
              ((hc1.add hc2).intervalIntegrable _ _)
              ((continuous_const.mul (hcont_dθ r)).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, hper_zero, mul_zero, add_zero,
            intervalIntegral.integral_add
              (f := fun θ => r * fderiv ℝ (fderiv ℝ ψ) (p r θ) (e_r θ) (e_r θ))
              (g := fun θ => fderiv ℝ ψ (p r θ) (e_r θ))
              (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul]
        dsimp [g1, g2]; field_simp [Real.pi_pos.ne']
      rw [hsum_eq]; ring
    · rw [indicator_of_notMem hrm]
      have hcongr : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
          r • S.indicator (fun u => Real.log ‖u‖ * lap u) (Complex.polarCoord.symm (r, θ)) = 0 :=
        fun θ _ => by
          have hm : Complex.polarCoord.symm (r, θ) ∉ S := fun h =>
            hrm (by simp [S, abs_of_pos hr0] at h; exact h)
          rw [indicator_of_notMem hm, smul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_r,
      integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      show Ioo ε R ∩ Ioi 0 = Ioo ε R from inter_eq_left.mpr fun r hr => lt_trans hε hr.1,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hεR.le,
      intervalIntegral.integral_const_mul]
  congr 1
  have hrg1_deriv : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x * g1 x) (r * g2 r + g1 r) r := fun r => by
    have hd : HasDerivAt (fun x : ℝ => x * g1 x) (1 * g1 r + r * g2 r) r :=
      (hasDerivAt_id r).mul (hg1_deriv r)
    have heq : 1 * g1 r + r * g2 r = r * g2 r + g1 r := by ring
    rwa [heq] at hd
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := Real.log) (u' := fun r => r⁻¹)
    (v := fun r => r * g1 r) (v' := fun r => r * g2 r + g1 r)
    (a := ε) (b := R)
    (fun r hr => Real.hasDerivAt_log
      (lt_of_lt_of_le hε (by rw [uIcc_of_le hεR.le] at hr; exact hr.1)).ne')
    (fun r _ => hrg1_deriv r)
    ((continuousOn_inv₀.mono fun r hr => by
      rw [uIcc_of_le hεR.le] at hr; exact (lt_of_lt_of_le hε hr.1).ne').intervalIntegrable)
    (((continuous_id.mul hcont_g2).add hcont_g1).intervalIntegrable _ _)
  rw [hibp]
  have hinv_cancel : ∫ r in ε..R, r⁻¹ * (r * g1 r) = ∫ r in ε..R, g1 r :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hεR.le] at hr; field_simp [(lt_of_lt_of_le hε hr.1).ne']
  rw [hinv_cancel,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg_deriv r)
        (hcont_g1.intervalIntegrable _ _)]
  have hgR : g R = 0 := by
    dsimp [g]
    have hz : ∀ θ : ℝ, ψ (p R θ) = 0 := fun θ =>
      image_eq_zero_of_notMem_tsupport
        (hR_supp _ (by simp [p, abs_of_pos hR_pos]))
    simp [hz]
  have hg1R : g1 R = 0 := by
    dsimp [g1]
    have hz : ∀ θ : ℝ, fderiv ℝ ψ (p R θ) (e_r θ) = 0 := fun θ => by
      have hf0 : ψ =ᶠ[𝓝 (p R θ)] 0 := Filter.eventually_of_mem
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds
          (hR_supp _ (by simp [p, abs_of_pos hR_pos])))
        fun z hz => image_eq_zero_of_notMem_tsupport hz
      rw [hf0.fderiv_eq]; simp
    simp [hz]
  rw [hgR, hg1R, mul_zero, mul_zero, zero_sub, zero_sub, sub_neg_eq_add]
  dsimp [g, g1, p, e_r]
  ring

private lemma poincare_lelong_plane (ψ : ℂ → ℝ)
    (hψ : ContDiff ℝ 3 ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ u : ℂ, Real.log ‖u‖ *
      (fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I) =
    2 * Real.pi * ψ 0 := by
  let lap : ℂ → ℝ := fun u =>
    fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I
  let p : ℝ → ℝ → ℂ := fun r θ => Complex.polarCoord.symm (r, θ)
  let e_r : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  have hcont_er : Continuous e_r := by dsimp [e_r]; fun_prop
  have hcont_p : Continuous (Function.uncurry p) := continuous_complex_polarCoord_symm
  have hcont_f1 : Continuous (fderiv ℝ ψ) := (hψ.fderiv_right (m := 2) (by norm_num)).continuous
  have hcont_f2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    ((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R > 0, ∀ u : ℂ, R ≤ ‖u‖ → u ∉ tsupport ψ := by
    obtain ⟨R0, hR0⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max R0 0 + 1, by positivity, fun u hu hmem => ?_⟩
    have hd : ‖u‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hmem
    linarith [le_max_left R0 0]
  have hlap_supp : ∀ u : ℂ, R ≤ ‖u‖ → lap u = 0 := fun u hu => by
    have h0 : ∀ v : ℂ, fderiv ℝ (fderiv ℝ ψ) u v v = 0 := fun v => by
      rw [← iteratedDeriv_two_dir_eq_sndFDeriv hψ u v]
      have hc : Continuous fun t : ℝ => u + (t : ℂ) * v := by fun_prop
      have hz : (fun t : ℝ => ψ (u + (t : ℂ) * v)) =ᶠ[𝓝 0] 0 :=
        (hc.continuousAt (x := (0 : ℝ)) |>.tendsto.eventually
          (by
            change (tsupport ψ)ᶜ ∈ 𝓝 (u + ((0 : ℝ) : ℂ) * v)
            rw [show u + ((0 : ℝ) : ℂ) * v = u by simp]
            exact (isClosed_tsupport ψ).isOpen_compl.mem_nhds (hR_supp u hu))).mono
          fun t ht => image_eq_zero_of_notMem_tsupport ht
      simpa using hz.iteratedDeriv_eq 2
    dsimp [lap]; rw [h0 1, h0 Complex.I, add_zero]
  have hlap_cont : Continuous lap :=
    ((hcont_f2.clm_apply continuous_const).clm_apply continuous_const).add
      ((hcont_f2.clm_apply continuous_const).clm_apply continuous_const)
  obtain ⟨M0, hM0⟩ := hlap_cont.bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) fun u hu => by
      by_contra hnot
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      exact hu (hlap_supp u hnot.le))
  obtain ⟨B0, hB0⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_f1.continuousOn
  let B : ℝ := max B0 0
  have hD1_bd : ∀ u v, |fderiv ℝ ψ u v| ≤ B * ‖v‖ := fun u v => by
    rw [← Real.norm_eq_abs]
    have hnorm : ‖fderiv ℝ ψ u‖ ≤ B := by
      by_cases hu : u ∈ Metric.closedBall (0 : ℂ) R
      · exact le_trans (hB0 u hu) (le_max_left _ _)
      · have hge : R ≤ ‖u‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hu; exact hu.le
        have h0 : ψ =ᶠ[𝓝 u] 0 := Filter.eventually_of_mem
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds (hR_supp u hge))
          fun z hz => image_eq_zero_of_notMem_tsupport hz
        rw [h0.fderiv_eq]; simp [B]
    exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hbd_ab : ∀ a b : ℂ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℂ, |fderiv ℝ (fderiv ℝ ψ) u a b| ≤ M := fun a b => by
    have hc : Continuous fun u : ℂ => fderiv ℝ (fderiv ℝ ψ) u a b :=
      (hcont_f2.clm_apply continuous_const).clm_apply continuous_const
    obtain ⟨M0', hM0'⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M0' 0, le_max_right _ _, fun u => ?_⟩
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) R
    · have h1 := hM0' u hu; rw [Real.norm_eq_abs] at h1; exact le_trans h1 (le_max_left _ _)
    · have hge : R ≤ ‖u‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hu; exact hu.le
      have h0 : fderiv ℝ ψ =ᶠ[𝓝 u] 0 := Filter.eventually_of_mem
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds (hR_supp u hge))
        fun z hz => by
          have hz0 : ψ =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem
            ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hz)
            fun w hw => image_eq_zero_of_notMem_tsupport hw
          rw [hz0.fderiv_eq]; simp
      rw [h0.fderiv_eq]; simp
  obtain ⟨M11, hM11_nn, hM11⟩ := hbd_ab 1 1
  obtain ⟨M1I, hM1I_nn, hM1I⟩ := hbd_ab 1 Complex.I
  obtain ⟨MI1, hMI1_nn, hMI1⟩ := hbd_ab Complex.I 1
  obtain ⟨MII, hMII_nn, hMII⟩ := hbd_ab Complex.I Complex.I
  let B2 : ℝ := 4 * max (max M11 M1I) (max MI1 MII)
  have hD2_bd : ∀ u v w, |fderiv ℝ (fderiv ℝ ψ) u v w| ≤ B2 * ‖v‖ * ‖w‖ := fun u v w => by
    let M : ℝ := max (max M11 M1I) (max MI1 MII)
    have hM_nn : 0 ≤ M := le_trans hM11_nn (le_trans (le_max_left _ _) (le_max_left _ _))
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hv, hw]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    have hvre : |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
    have hvim : |v.im| ≤ ‖v‖ := Complex.abs_im_le_norm v
    have hwre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have hwim : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
    have h11 : |fderiv ℝ (fderiv ℝ ψ) u 1 1| ≤ M :=
      le_trans (hM11 u) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h1I : |fderiv ℝ (fderiv ℝ ψ) u 1 Complex.I| ≤ M :=
      le_trans (hM1I u) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hI1 : |fderiv ℝ (fderiv ℝ ψ) u Complex.I 1| ≤ M :=
      le_trans (hMI1 u) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hII : |fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I| ≤ M :=
      le_trans (hMII u) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hterm : ∀ (a b c : ℝ), |a| ≤ ‖v‖ → |b| ≤ ‖w‖ → |c| ≤ M →
        |a * (b * c)| ≤ M * ‖v‖ * ‖w‖ := fun a b c ha hb hc => by
      rw [abs_mul, abs_mul]
      calc |a| * (|b| * |c|) ≤ ‖v‖ * (‖w‖ * M) :=
            mul_le_mul ha (mul_le_mul hb hc (abs_nonneg _) (norm_nonneg _))
              (by positivity) (norm_nonneg _)
        _ = M * ‖v‖ * ‖w‖ := by ring
    have htri : ∀ x1 x2 x3 x4 : ℝ, |x1 + x2 + (x3 + x4)| ≤ |x1| + |x2| + |x3| + |x4| :=
      fun x1 x2 x3 x4 => by
        linarith [abs_add_le (x1 + x2) (x3 + x4), abs_add_le x1 x2, abs_add_le x3 x4]
    have hstep1 := htri
      (v.re * (w.re * fderiv ℝ (fderiv ℝ ψ) u 1 1))
      (v.im * (w.re * fderiv ℝ (fderiv ℝ ψ) u Complex.I 1))
      (v.re * (w.im * fderiv ℝ (fderiv ℝ ψ) u 1 Complex.I))
      (v.im * (w.im * fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I))
    have ha1 := hterm v.re w.re _ hvre hwre h11
    have ha2 := hterm v.im w.re _ hvim hwre hI1
    have ha3 := hterm v.re w.im _ hvre hwim h1I
    have ha4 := hterm v.im w.im _ hvim hwim hII
    have hrearr : w.re * (v.re * fderiv ℝ (fderiv ℝ ψ) u 1 1 + v.im * fderiv ℝ (fderiv ℝ ψ) u Complex.I 1) +
        w.im * (v.re * fderiv ℝ (fderiv ℝ ψ) u 1 Complex.I + v.im * fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I) =
      v.re * (w.re * fderiv ℝ (fderiv ℝ ψ) u 1 1) + v.im * (w.re * fderiv ℝ (fderiv ℝ ψ) u Complex.I 1) +
        (v.re * (w.im * fderiv ℝ (fderiv ℝ ψ) u 1 Complex.I) + v.im * (w.im * fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I)) := by ring
    rw [hrearr]
    dsimp [B2]; linarith
  let g : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, ψ (p r θ)
  let g1 : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ ψ (p r θ) (e_r θ)
  have hint_full : Integrable (fun u : ℂ => Real.log ‖u‖ * lap u) volume := by
    rw [← integrableOn_univ]
    have hin : IntegrableOn (fun u : ℂ => Real.log ‖u‖ * lap u) (Metric.ball 0 R) volume :=
      ((integrable_abs_log_norm_ball R hR_pos).const_mul (max M0 0)).mono'
        ((Real.measurable_log.comp continuous_norm.measurable).mul hlap_cont.measurable).aestronglyMeasurable
        (Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm (max M0 0)]
          exact mul_le_mul_of_nonneg_left (le_trans (hM0 u) (le_max_left _ _)) (abs_nonneg _))
    have hout : IntegrableOn (fun u : ℂ => Real.log ‖u‖ * lap u) (Metric.ball 0 R)ᶜ volume :=
      integrableOn_zero.congr_fun (fun u hu => by
        simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu
        rw [hlap_supp u hu, mul_zero]) Metric.isOpen_ball.measurableSet.compl
    exact (hin.union hout).congr_set_ae (by simp [union_compl_self])
  have htend_lhs : Tendsto (fun ε : ℝ => ∫ u in {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R}, Real.log ‖u‖ * lap u)
      (𝓝[>] 0) (𝓝 (∫ u : ℂ, Real.log ‖u‖ * lap u)) := by
    refine Tendsto.congr (fun ε => integral_indicator
      ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet)) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖Real.log ‖u‖ * lap u‖)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ =>
        ((Real.measurable_log.comp continuous_norm.measurable).mul hlap_cont.measurable
          |>.indicator ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
            (isOpen_lt continuous_norm continuous_const).measurableSet)).aestronglyMeasurable)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε _ => Eventually.of_forall fun u => by
        by_cases hu : u ∈ {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R}
        · rw [indicator_of_mem hu]
        · rw [indicator_of_notMem hu, norm_zero]; exact norm_nonneg _)
      hint_full.norm ?_
    have h0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
      rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
    filter_upwards [h0] with u hu
    by_cases hR' : ‖u‖ < R
    · exact tendsto_const_nhds.congr'
        (((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (norm_pos_iff.mpr hu))).mono
          fun ε hε => by
            dsimp only
            rw [indicator_of_mem (show u ∈ {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R} from ⟨hε, hR'⟩)])
    · rw [hlap_supp u (le_of_not_gt hR'), mul_zero]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun ε => by
        dsimp only
        rw [indicator_of_notMem (show u ∉ {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R} from fun h => hR' h.2)])
  have htend_rhs : Tendsto (fun ε : ℝ => 2 * Real.pi * (g ε - ε * Real.log ε * g1 ε))
      (𝓝[>] 0) (𝓝 (2 * Real.pi * ψ 0)) := by
    have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (ψ 0)) := by
      have hcont_g : Continuous g := continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun r θ => ψ (p r θ)) (hψ.continuous.comp hcont_p) (-Real.pi) Real.pi)
      have hg_at0 : g 0 = ψ 0 := by
        dsimp [g, p]
        simp only [Complex.polarCoord_symm_apply, Complex.ofReal_zero, zero_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
      rw [← hg_at0]; exact (hcont_g.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hg1_bd : ∀ ε : ℝ, |g1 ε| ≤ B := fun ε => by
      dsimp [g1]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
      calc (2 * Real.pi)⁻¹ * |∫ θ in (-Real.pi)..Real.pi, fderiv ℝ ψ (p ε θ) (e_r θ)|
          ≤ (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, |fderiv ℝ ψ (p ε θ) (e_r θ)| :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos]))
              (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ * ∫ _ in (-Real.pi)..Real.pi, B :=
            mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on
              (by linarith [Real.pi_pos])
              (((hcont_f1.comp (hcont_p.comp (continuous_const.prodMk continuous_id))).clm_apply
                hcont_er).abs.intervalIntegrable _ _)
              (intervalIntegrable_const (μ := volume)) fun θ _ => by
                simpa [e_r, Complex.norm_exp_ofReal_mul_I] using hD1_bd (p ε θ) (e_r θ))
              (by positivity)
        _ = B := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
                show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc,
                inv_mul_cancel₀ (by positivity), one_mul]
    have hlog0 : Tendsto (fun ε : ℝ => ε * Real.log ε * g1 ε) (𝓝[>] 0) (𝓝 0) := by
      have hml : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hbd_tend : Tendsto (fun ε : ℝ => B * |ε * Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
        simpa only [abs_zero, mul_zero] using hml.abs.const_mul B
      exact squeeze_zero_norm (f := fun ε : ℝ => ε * Real.log ε * g1 ε) (fun ε => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |ε * Real.log ε| * |g1 ε| ≤ |ε * Real.log ε| * B :=
              mul_le_mul_of_nonneg_left (hg1_bd ε) (abs_nonneg _)
          _ = B * |ε * Real.log ε| := mul_comm _ _)
        hbd_tend
    have hsub := hg0.sub hlog0
    have hmul := hsub.const_mul (2 * Real.pi)
    rw [sub_zero] at hmul
    exact hmul
  have hev_ann : (fun ε : ℝ => ∫ u in {u : ℂ | ε < ‖u‖ ∧ ‖u‖ < R}, Real.log ‖u‖ * lap u) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => 2 * Real.pi * (g ε - ε * Real.log ε * g1 ε)) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT hR_pos) fun ε hε => by
      dsimp only [lap, g, g1, p, e_r]
      exact poincare_lelong_plane_annulus hψ hR_pos hR_supp hM0 B B2 hD1_bd hD2_bd hε.1 hε.2
  exact tendsto_nhds_unique (htend_lhs.congr' hev_ann) htend_rhs

private lemma log_norm_mul_shift_bound {c u : ℂ} {ε₀ M_R : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ‖c‖) (hc_le : ‖c‖ ≤ 1) (hM_pos : 1 ≤ M_R)
    (hprod_le : ‖c * u‖ ≤ M_R) :
    |Real.log ‖c * u‖| ≤ max (Real.log M_R) (-Real.log ε₀) + max 0 (-Real.log ‖u‖) := by
  by_cases hu0 : u = 0
  · subst hu0; simp only [mul_zero, norm_zero, Real.log_zero, abs_zero]
    exact add_nonneg (le_trans (Real.log_nonneg hM_pos) (le_max_left _ _)) (le_max_left _ _)
  · have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hcp : 0 < ‖c‖ := lt_of_lt_of_le hε₀_pos hε₀_le
    by_cases hu1 : 1 ≤ ‖u‖
    · have hlo : ε₀ ≤ ‖c * u‖ := by rw [norm_mul]; nlinarith
      have h1 : Real.log ε₀ ≤ Real.log ‖c * u‖ := Real.log_le_log hε₀_pos hlo
      have h2 : Real.log ‖c * u‖ ≤ Real.log M_R := Real.log_le_log (by rw [norm_mul]; exact mul_pos hcp hup) hprod_le
      have habs : |Real.log ‖c * u‖| ≤ max (Real.log M_R) (-Real.log ε₀) :=
        abs_le.mpr ⟨by linarith [le_max_right (Real.log M_R) (-Real.log ε₀)],
          by linarith [le_max_left (Real.log M_R) (-Real.log ε₀)]⟩
      linarith [le_max_left (0 : ℝ) (-Real.log ‖u‖)]
    · have hu_lt : ‖u‖ ≤ 1 := le_of_not_ge hu1
      have hprod1 : ‖c * u‖ ≤ 1 := by rw [norm_mul]; nlinarith
      have hlog_np : Real.log ‖c * u‖ ≤ 0 := Real.log_nonpos (by rw [norm_mul]; exact (mul_pos hcp hup).le) hprod1
      rw [abs_of_nonpos hlog_np, norm_mul, Real.log_mul hcp.ne' hup.ne']
      have h1 : -Real.log ‖c‖ ≤ -Real.log ε₀ := neg_le_neg (Real.log_le_log hε₀_pos hε₀_le)
      linarith [le_max_right (Real.log M_R) (-Real.log ε₀), le_max_right (0 : ℝ) (-Real.log ‖u‖)]

private lemma lintegral_abs_log_eval_ball_le (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : AffineForm n, normSqForm L = 1 →
      ∫⁻ z in Metric.ball (0 : Chart n) R, ENNReal.ofReal |Real.log ‖evaluate L z‖| ≤
        ENNReal.ofReal C := by
  let M_R : ℝ := 1 + ((n : ℝ) + 1) * R
  let ε₀ : ℝ := 1 / (4 * ((n : ℝ) + 1) * (R + 1))
  have hM_ge1 : 1 ≤ M_R := by
    dsimp [M_R]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hR.le]
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hvol_C : volume (Metric.ball (0 : ℂ) R) < ⊤ := measure_ball_lt_top
  have hvol_X : volume (Metric.ball (0 : Fin n → ℂ) R) < ⊤ := measure_ball_lt_top
  have hI_lt : ∫⁻ u : ℂ, ENNReal.ofReal (max 0 (-Real.log ‖u‖)) < ⊤ :=
    lintegral_max_neg_log_unitBall_lt_top
  let K0 : ℝ := max (Real.log M_R) (max (-Real.log ε₀) (Real.log 2))
  let I0 : ℝ := (∫⁻ u : ℂ, ENNReal.ofReal (max 0 (-Real.log ‖u‖))).toReal
  let vC : ℝ := (volume (Metric.ball (0 : ℂ) R)).toReal
  let vX : ℝ := (volume (Metric.ball (0 : Fin n → ℂ) R)).toReal
  let C : ℝ := vX * (vC * K0 + I0) + (volume (Metric.ball (0 : Chart n) R)).toReal * K0
  refine ⟨C, by positivity, fun L hL => ?_⟩
  have hnorm_le : ‖L.1‖ ≤ 1 ∧ (∀ i, ‖L.2.1 i‖ ≤ 1) ∧ ‖L.2.2‖ ≤ 1 := by
    unfold normSqForm at hL
    have hs_nn : 0 ≤ ∑ i : Fin n, ‖L.2.1 i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by nlinarith [sq_nonneg ‖L.1‖, sq_nonneg ‖L.2.2‖, norm_nonneg L.1], fun i => ?_,
      by nlinarith [sq_nonneg ‖L.1‖, sq_nonneg ‖L.2.2‖, norm_nonneg L.2.2]⟩
    have hi : ‖L.2.1 i‖ ^ 2 ≤ ∑ j : Fin n, ‖L.2.1 j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖L.2.1 j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg ‖L.1‖, sq_nonneg ‖L.2.2‖, norm_nonneg (L.2.1 i)]
  have heval_le : ∀ z ∈ Metric.ball (0 : Chart n) R, ‖evaluate L z‖ ≤ M_R := fun ⟨x, y⟩ hz => by
    have hz' : ‖x‖ < R ∧ ‖y‖ < R := by simpa [Metric.mem_ball, Prod.dist_eq, dist_zero_right] using hz
    unfold evaluate; dsimp [M_R]
    calc ‖L.1 + (∑ i, L.2.1 i * x i) + L.2.2 * y‖
        ≤ ‖L.1 + (∑ i, L.2.1 i * x i)‖ + ‖L.2.2 * y‖ := norm_add_le _ _
      _ ≤ ‖L.1‖ + ‖∑ i, L.2.1 i * x i‖ + ‖L.2.2 * y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 1 + (∑ i : Fin n, ‖L.2.1 i‖ * ‖x i‖) + 1 * R := by
          refine add_le_add (add_le_add hnorm_le.1 ?_) ?_
          · exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_mul])
          · rw [norm_mul]; exact mul_le_mul hnorm_le.2.2 hz'.2.le (norm_nonneg _) zero_le_one
      _ ≤ 1 + (∑ _ : Fin n, R) + R := by
          refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)) (by rw [one_mul])
          exact le_trans (mul_le_mul (hnorm_le.2.1 i) (le_trans (norm_le_pi_norm x i) hz'.1.le)
            (norm_nonneg _) zero_le_one) (by simp)
      _ = 1 + ((n : ℝ) + 1) * R := by simp; ring
  by_cases hc : ε₀ ≤ ‖L.2.2‖
  · have hball_eq : Metric.ball (0 : Chart n) R = Metric.ball (0 : Fin n → ℂ) R ×ˢ Metric.ball (0 : ℂ) R := by
      ext ⟨x, y⟩; simp [Metric.mem_ball, Prod.dist_eq, dist_zero_right]
    rw [hball_eq, Measure.volume_eq_prod, setLIntegral_prod]
    · have hinner_x : ∀ x ∈ Metric.ball (0 : Fin n → ℂ) R,
          ∫⁻ y in Metric.ball (0 : ℂ) R, ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖| ≤
            ENNReal.ofReal (vC * K0 + I0) := fun x hx => by
        let y0 : ℂ := -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2
        have hc0 : L.2.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε₀_pos hc)
        have hpt : ∀ y ∈ Metric.ball (0 : ℂ) R,
            ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖| ≤
              ENNReal.ofReal K0 + ENNReal.ofReal (max 0 (-Real.log ‖y - y0‖)) := fun y hy => by
          have hev_eq : evaluate L (x, y) = L.2.2 * (y - y0) := by
            unfold evaluate; dsimp [y0]; field_simp [hc0]; ring
          have hz_mem : (x, y) ∈ Metric.ball (0 : Chart n) R := by
            rw [hball_eq]; exact ⟨hx, hy⟩
          have hb := log_norm_mul_shift_bound hε₀_pos hc hnorm_le.2.2 hM_ge1
            (by rw [← hev_eq]; exact heval_le (x, y) hz_mem)
          rw [← hev_eq] at hb
          have hb' : |Real.log ‖evaluate L (x, y)‖| ≤ K0 + max 0 (-Real.log ‖y - y0‖) :=
            le_trans hb (add_le_add (max_le_max le_rfl (le_max_left _ _)) le_rfl)
          rw [← ENNReal.ofReal_add (le_trans (Real.log_nonneg hM_ge1) (le_max_left _ _)) (le_max_left _ _)]
          exact ENNReal.ofReal_le_ofReal hb'
        calc ∫⁻ y in Metric.ball (0 : ℂ) R, ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖|
            ≤ ∫⁻ y in Metric.ball (0 : ℂ) R,
                (ENNReal.ofReal K0 + ENNReal.ofReal (max 0 (-Real.log ‖y - y0‖))) :=
              setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
          _ = (∫⁻ _ in Metric.ball (0 : ℂ) R, ENNReal.ofReal K0) +
                ∫⁻ y in Metric.ball (0 : ℂ) R, ENNReal.ofReal (max 0 (-Real.log ‖y - y0‖)) :=
              lintegral_add_left measurable_const _
          _ ≤ ENNReal.ofReal K0 * volume (Metric.ball (0 : ℂ) R) +
                ∫⁻ y : ℂ, ENNReal.ofReal (max 0 (-Real.log ‖y - y0‖)) := by
              rw [setLIntegral_const]
              exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
          _ = ENNReal.ofReal (vC * K0 + I0) := by
              rw [lintegral_sub_right_eq_self (f := fun u : ℂ => ENNReal.ofReal (max 0 (-Real.log ‖u‖))) y0,
                  ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg (le_trans (Real.log_nonneg hM_ge1) (le_max_left _ _)))
                    ENNReal.toReal_nonneg,
                  ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                  ENNReal.ofReal_toReal hvol_C.ne,
                  ENNReal.ofReal_toReal hI_lt.ne, mul_comm (volume _)]
      calc ∫⁻ x in Metric.ball (0 : Fin n → ℂ) R,
              ∫⁻ y in Metric.ball (0 : ℂ) R, ENNReal.ofReal |Real.log ‖evaluate L (x, y)‖|
          ≤ ∫⁻ _ in Metric.ball (0 : Fin n → ℂ) R, ENNReal.ofReal (vC * K0 + I0) :=
            setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hinner_x)
        _ = ENNReal.ofReal (vC * K0 + I0) * volume (Metric.ball (0 : Fin n → ℂ) R) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (vX * (vC * K0 + I0)) := by
            rw [mul_comm, ← ENNReal.ofReal_toReal hvol_X.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        _ ≤ ENNReal.ofReal C := by
            have hnn : 0 ≤ (volume (Metric.ball (0 : Chart n) R)).toReal * K0 :=
              mul_nonneg ENNReal.toReal_nonneg (le_trans (Real.log_nonneg hM_ge1) (le_max_left _ _))
            exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
    · have hc_ev : Continuous (evaluate L) := by unfold evaluate; fun_prop
      exact (Real.measurable_log.comp (continuous_norm.comp hc_ev).measurable).abs.ennreal_ofReal.aemeasurable
  · by_cases hb : ∃ i0 : Fin n, ε₀ ≤ ‖L.2.1 i0‖
    · obtain ⟨i0, hi0⟩ := hb
      have hi0_ne : L.2.1 i0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε₀_pos hi0)
      cases n with
      | zero => exact (Fin.elim0 i0)
      | succ m =>
        let e : (ℂ × (Fin m → ℂ)) × ℂ ≃ᵐ Chart (m + 1) :=
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i0).symm).prodCongr
            (MeasurableEquiv.refl ℂ)
        have hmp : MeasurePreserving e ((volume.prod volume).prod volume) volume :=
          ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i0).symm).prod
            (MeasurePreserving.id volume)
        have hc_ev : Continuous (evaluate L) := by unfold evaluate; fun_prop
        have hmeas_f : Measurable fun z : Chart (m + 1) => ENNReal.ofReal |Real.log ‖evaluate L z‖| :=
          (Real.measurable_log.comp (continuous_norm.comp hc_ev).measurable).abs.ennreal_ofReal
        have hmeas_fe : Measurable fun q : (ℂ × (Fin m → ℂ)) × ℂ =>
            ENNReal.ofReal |Real.log ‖evaluate L (e q)‖| := hmeas_f.comp e.measurable
        have he_app : ∀ (xi : ℂ) (x' : Fin m → ℂ) (y : ℂ),
            e ((xi, x'), y) = (i0.insertNth xi x', y) := fun _ _ _ => rfl
        have hball_pre : e ⁻¹' Metric.ball (0 : Chart (m + 1)) R =
            (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : Fin m → ℂ) R) ×ˢ Metric.ball (0 : ℂ) R := by
          ext ⟨⟨xi, x'⟩, y⟩
          rw [mem_preimage, he_app, mem_prod, mem_prod, Metric.mem_ball, Metric.mem_ball,
              Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
              dist_zero_right, dist_zero_right, Prod.norm_def, max_lt_iff,
              pi_norm_lt_iff hR, pi_norm_lt_iff hR]
          constructor
          · rintro ⟨hx, hy⟩
            exact ⟨⟨by simpa using hx i0, fun j => by simpa using hx (i0.succAbove j)⟩, hy⟩
          · rintro ⟨⟨hxi, hx'⟩, hy⟩
            exact ⟨fun i => i0.succAboveCases (by simpa using hxi) (fun j => by simpa using hx' j) i, hy⟩
        rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding _ (Metric.ball 0 R), hball_pre]
        let vX' : ℝ := (volume (Metric.ball (0 : Fin m → ℂ) R)).toReal
        have hvol_X' : volume (Metric.ball (0 : Fin m → ℂ) R) < ⊤ := measure_ball_lt_top
        have hvX_eq : vX = vC * vX' := by
          have h1 : (volume : Measure (Fin (m + 1) → ℂ)) (Metric.ball 0 R) =
              volume (Metric.ball (0 : ℂ) R) * volume (Metric.ball (0 : Fin m → ℂ) R) := by
            have hmp1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i0).symm
            have hpre1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) i0).symm ⁻¹'
                Metric.ball (0 : Fin (m + 1) → ℂ) R =
                Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : Fin m → ℂ) R := by
              ext ⟨xi, x'⟩
              simp only [mem_preimage, mem_prod, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR,
                MeasurableEquiv.piFinSuccAbove_symm_apply]
              exact ⟨fun h => ⟨by simpa using h i0, fun j => by simpa using h (i0.succAbove j)⟩,
                fun ⟨h1, h2⟩ i =>
                  i0.succAboveCases (by simpa using h1) (fun j => by simpa using h2 j) i⟩
            rw [← hmp1.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet, hpre1,
                Measure.volume_eq_prod, Measure.prod_prod]
          dsimp [vX, vC, vX']; rw [h1, ENNReal.toReal_mul]
        rw [setLIntegral_prod_symm (f := fun q => ENNReal.ofReal |Real.log ‖evaluate L (e q)‖|)
          hmeas_fe.aemeasurable]
        have hinner_xi : ∀ y ∈ Metric.ball (0 : ℂ) R, ∀ x' ∈ Metric.ball (0 : Fin m → ℂ) R,
            ∫⁻ xi in Metric.ball (0 : ℂ) R, ENNReal.ofReal |Real.log ‖evaluate L (e ((xi, x'), y))‖| ≤
              ENNReal.ofReal (vC * K0 + I0) := fun y hy x' hx' => by
          let x0 : ℂ := -(L.1 + (∑ j : Fin m, L.2.1 (i0.succAbove j) * x' j) + L.2.2 * y) / L.2.1 i0
          have hpt : ∀ xi ∈ Metric.ball (0 : ℂ) R,
              ENNReal.ofReal |Real.log ‖evaluate L (e ((xi, x'), y))‖| ≤
                ENNReal.ofReal K0 + ENNReal.ofReal (max 0 (-Real.log ‖xi - x0‖)) := fun xi hxi => by
            have hev_eq : evaluate L (e ((xi, x'), y)) = L.2.1 i0 * (xi - x0) := by
              unfold evaluate; rw [he_app]; dsimp [x0]
              rw [Fin.sum_univ_succAbove _ i0]
              simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              field_simp [hi0_ne]; ring
            have hz_mem : e ((xi, x'), y) ∈ Metric.ball (0 : Chart (m + 1)) R := by
              change ((xi, x'), y) ∈ e ⁻¹' Metric.ball 0 R; rw [hball_pre]; exact ⟨⟨hxi, hx'⟩, hy⟩
            have hb_xi := log_norm_mul_shift_bound hε₀_pos hi0 (hnorm_le.2.1 i0) hM_ge1
              (by rw [← hev_eq]; exact heval_le _ hz_mem)
            rw [← hev_eq] at hb_xi
            have hb' : |Real.log ‖evaluate L (e ((xi, x'), y))‖| ≤ K0 + max 0 (-Real.log ‖xi - x0‖) :=
              le_trans hb_xi (add_le_add (max_le_max le_rfl (le_max_left _ _)) le_rfl)
            rw [← ENNReal.ofReal_add (le_trans (Real.log_nonneg hM_ge1) (le_max_left _ _)) (le_max_left _ _)]
            exact ENNReal.ofReal_le_ofReal hb'
          calc ∫⁻ xi in Metric.ball (0 : ℂ) R, ENNReal.ofReal |Real.log ‖evaluate L (e ((xi, x'), y))‖|
              ≤ ∫⁻ xi in Metric.ball (0 : ℂ) R,
                  (ENNReal.ofReal K0 + ENNReal.ofReal (max 0 (-Real.log ‖xi - x0‖))) :=
                setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
            _ = (∫⁻ _ in Metric.ball (0 : ℂ) R, ENNReal.ofReal K0) +
                  ∫⁻ xi in Metric.ball (0 : ℂ) R, ENNReal.ofReal (max 0 (-Real.log ‖xi - x0‖)) :=
                lintegral_add_left measurable_const _
            _ ≤ ENNReal.ofReal K0 * volume (Metric.ball (0 : ℂ) R) +
                  ∫⁻ xi : ℂ, ENNReal.ofReal (max 0 (-Real.log ‖xi - x0‖)) := by
                rw [setLIntegral_const]
                exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)
            _ = ENNReal.ofReal (vC * K0 + I0) := by
                rw [lintegral_sub_right_eq_self (f := fun u : ℂ => ENNReal.ofReal (max 0 (-Real.log ‖u‖))) x0,
                    ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg
                      (le_trans (Real.log_nonneg hM_ge1) (le_max_left _ _))) ENNReal.toReal_nonneg,
                    ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                    ENNReal.ofReal_toReal hvol_C.ne,
                    ENNReal.ofReal_toReal hI_lt.ne, mul_comm (volume _)]
        calc ∫⁻ y in Metric.ball (0 : ℂ) R,
                ∫⁻ p in Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : Fin m → ℂ) R,
                  ENNReal.ofReal |Real.log ‖evaluate L (e (p, y))‖| ∂(volume.prod volume)
            ≤ ∫⁻ _ in Metric.ball (0 : ℂ) R, ENNReal.ofReal (vX' * (vC * K0 + I0)) := by
              refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun y hy => ?_)
              rw [setLIntegral_prod_symm (f := fun p : ℂ × (Fin m → ℂ) =>
                ENNReal.ofReal |Real.log ‖evaluate L (e (p, y))‖|)
                (hmeas_fe.comp (measurable_id.prodMk measurable_const)).aemeasurable]
              calc ∫⁻ x' in Metric.ball (0 : Fin m → ℂ) R,
                      ∫⁻ xi in Metric.ball (0 : ℂ) R, ENNReal.ofReal |Real.log ‖evaluate L (e ((xi, x'), y))‖|
                  ≤ ∫⁻ _ in Metric.ball (0 : Fin m → ℂ) R, ENNReal.ofReal (vC * K0 + I0) :=
                    setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun x' hx' => hinner_xi y hy x' hx')
                _ = ENNReal.ofReal (vX' * (vC * K0 + I0)) := by
                    rw [setLIntegral_const, mul_comm, ← ENNReal.ofReal_toReal hvol_X'.ne,
                        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          _ = ENNReal.ofReal (vC * vX' * (vC * K0 + I0)) := by
              rw [setLIntegral_const, mul_comm, ← ENNReal.ofReal_toReal hvol_C.ne,
                  ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_assoc]
          _ = ENNReal.ofReal (vX * (vC * K0 + I0)) := by rw [← hvX_eq]
          _ ≤ ENNReal.ofReal C := by
              have hnn : 0 ≤ (volume (Metric.ball (0 : Chart (m + 1)) R)).toReal * K0 :=
                mul_nonneg ENNReal.toReal_nonneg (le_trans (Real.log_nonneg hM_ge1) (le_max_left _ _))
              exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)
    · push Not at hc hb
      have hsum_sq : ∑ i : Fin n, ‖L.2.1 i‖ ^ 2 ≤ (n : ℝ) * ε₀ ^ 2 := by
        calc ∑ i : Fin n, ‖L.2.1 i‖ ^ 2 ≤ ∑ _ : Fin n, ε₀ ^ 2 :=
              Finset.sum_le_sum fun i _ => by nlinarith [hb i, norm_nonneg (L.2.1 i)]
          _ = (n : ℝ) * ε₀ ^ 2 := by simp
      have hsmall_sq : ((n : ℝ) + 1) * ε₀ ^ 2 ≤ 1 / 16 := by
        dsimp [ε₀]
        have hpos_d : 0 < ((n : ℝ) + 1) * (R + 1) := by positivity
        field_simp [hpos_d.ne']
        nlinarith [sq_nonneg R, Nat.cast_nonneg (α := ℝ) n]
      have hL1_ge : 3 / 4 ≤ ‖L.1‖ := by
        unfold normSqForm at hL
        have hc2 : ‖L.2.2‖ ^ 2 ≤ ε₀ ^ 2 := by nlinarith [hc, norm_nonneg L.2.2]
        have h1 : 9 / 16 ≤ ‖L.1‖ ^ 2 := by linarith
        nlinarith [norm_nonneg L.1]
      have hpt : ∀ z ∈ Metric.ball (0 : Chart n) R,
          ENNReal.ofReal |Real.log ‖evaluate L z‖| ≤ ENNReal.ofReal K0 := fun ⟨x, y⟩ hz => by
        have hz' : ‖x‖ < R ∧ ‖y‖ < R := by simpa [Metric.mem_ball, Prod.dist_eq, dist_zero_right] using hz
        have htail : ‖(∑ i, L.2.1 i * x i) + L.2.2 * y‖ ≤ 1 / 4 := by
          calc ‖(∑ i, L.2.1 i * x i) + L.2.2 * y‖
              ≤ (∑ i : Fin n, ‖L.2.1 i‖ * ‖x i‖) + ‖L.2.2‖ * ‖y‖ := by
                refine le_trans (norm_add_le _ _) (add_le_add ?_ (by rw [norm_mul]))
                exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => by rw [norm_mul])
            _ ≤ (∑ _ : Fin n, ε₀ * R) + ε₀ * R := by
                refine add_le_add (Finset.sum_le_sum fun i _ =>
                  mul_le_mul (hb i).le (le_trans (norm_le_pi_norm x i) hz'.1.le) (norm_nonneg _) hε₀_pos.le)
                  (mul_le_mul hc.le hz'.2.le (norm_nonneg _) hε₀_pos.le)
            _ = ((n : ℝ) + 1) * ε₀ * R := by simp; ring
            _ ≤ 1 / 4 := by
                dsimp [ε₀]
                have hpos_d : 0 < ((n : ℝ) + 1) * (R + 1) := by positivity
                field_simp [hpos_d.ne']
                nlinarith [hR.le, Nat.cast_nonneg (α := ℝ) n]
        have hlo : 1 / 2 ≤ ‖evaluate L (x, y)‖ := by
          unfold evaluate
          have htri := norm_sub_le (L.1 + ((∑ i, L.2.1 i * x i) + L.2.2 * y))
            ((∑ i, L.2.1 i * x i) + L.2.2 * y)
          rw [add_sub_cancel_right] at htri
          rw [add_assoc]; linarith
        have hhi := heval_le (x, y) hz
        have h1 : -Real.log 2 ≤ Real.log ‖evaluate L (x, y)‖ := by
          have : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
          rw [← this]; exact Real.log_le_log (by norm_num) hlo
        have h2 : Real.log ‖evaluate L (x, y)‖ ≤ Real.log M_R :=
          Real.log_le_log (by linarith) hhi
        refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [le_max_right (-Real.log ε₀) (Real.log 2), le_max_right (Real.log M_R) (max (-Real.log ε₀) (Real.log 2))]
        · linarith [le_max_left (Real.log M_R) (max (-Real.log ε₀) (Real.log 2))]
      calc ∫⁻ z in Metric.ball (0 : Chart n) R, ENNReal.ofReal |Real.log ‖evaluate L z‖|
          ≤ ∫⁻ _ in Metric.ball (0 : Chart n) R, ENNReal.ofReal K0 :=
            setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall hpt)
        _ = ENNReal.ofReal ((volume (Metric.ball (0 : Chart n) R)).toReal * K0) := by
            rw [setLIntegral_const, mul_comm,
                ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Chart n)) (r := R)).ne,
                ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        _ ≤ ENNReal.ofReal C := by
          have hnn : 0 ≤ vX * (vC * K0 + I0) :=
            mul_nonneg ENNReal.toReal_nonneg (add_nonneg
              (mul_nonneg ENNReal.toReal_nonneg (le_trans (Real.log_nonneg hM_ge1) (le_max_left _ _)))
              ENNReal.toReal_nonneg)
          exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith)

private lemma part1_poincare_lelong (n : ℕ) (ν : Measure (AffineForm n)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ L ∂ν, normSqForm L = 1) :
    LocallyIntegrable (logPotential ν) volume ∧
      ∀ (φ : Chart n → ℝ), ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ → HasCompactSupport φ →
        normalAction ν φ =
          (2 * Real.pi)⁻¹ * ∫ z, logPotential ν z * verticalLaplacian φ z := by
  have hm_ev : Measurable fun p : AffineForm n × Chart n => Real.log ‖evaluate p.1 p.2‖ :=
    Real.measurable_log.comp (continuous_norm.comp (by unfold evaluate; fun_prop)).measurable
  have hjoint_ball : ∀ R > 0, Integrable (fun p : AffineForm n × Chart n =>
      Real.log ‖evaluate p.1 p.2‖) (ν.prod (volume.restrict (Metric.ball (0 : Chart n) R))) := by
    intro R hR
    obtain ⟨C, _, hC⟩ := lintegral_abs_log_eval_ball_le n R hR
    refine ⟨hm_ev.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hm_ev.enorm.aemeasurable]
    have hle : ∫⁻ L, (∫⁻ z in Metric.ball (0 : Chart n) R, ‖Real.log ‖evaluate L z‖‖ₑ ∂volume) ∂ν ≤
        ∫⁻ _, ENNReal.ofReal C ∂ν :=
      lintegral_mono_ae (hν.mono fun L hL => by
        calc ∫⁻ z in Metric.ball (0 : Chart n) R, ‖Real.log ‖evaluate L z‖‖ₑ ∂volume
            = ∫⁻ z in Metric.ball (0 : Chart n) R, ENNReal.ofReal |Real.log ‖evaluate L z‖| ∂volume :=
              lintegral_congr fun z => Real.enorm_eq_ofReal_abs _
          _ ≤ ENNReal.ofReal C := hC L hL)
    exact lt_of_le_of_lt hle (by simp [ENNReal.ofReal_lt_top])
  constructor
  · intro z0
    let R : ℝ := ‖z0‖ + 1
    have hR : 0 < R := by positivity
    have hmem : Metric.ball (0 : Chart n) R ∈ 𝓝 z0 :=
      Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, dist_zero_right, R])
    refine ⟨Metric.ball (0 : Chart n) R, hmem, ?_⟩
    have hj := hjoint_ball R hR
    refine ⟨hj.integral_prod_right.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    calc ∫⁻ z in Metric.ball (0 : Chart n) R, ‖logPotential ν z‖ₑ
        ≤ ∫⁻ z in Metric.ball (0 : Chart n) R, ∫⁻ L, ‖Real.log ‖evaluate L z‖‖ₑ ∂ν :=
          lintegral_mono fun z => enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ p : AffineForm n × Chart n, ‖Real.log ‖evaluate p.1 p.2‖‖ₑ
            ∂(ν.prod (volume.restrict (Metric.ball (0 : Chart n) R))) :=
          (lintegral_prod_symm _ hm_ev.enorm.aemeasurable).symm
      _ < ⊤ := hj.hasFiniteIntegral
  · intro φ hφ_top hφ_cs
    have hφ : ContDiff ℝ 3 φ := of_top_le_three hφ_top
    have hlap_cont : Continuous (verticalLaplacian φ) := continuous_verticalLaplacian hφ
    obtain ⟨R0, hR0⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : Chart n)
    let R : ℝ := max R0 0 + 1
    have hR : 0 < R := by positivity
    have hlap_supp : ∀ z : Chart n, z ∉ Metric.ball (0 : Chart n) R → verticalLaplacian φ z = 0 := by
      intro z hz; by_contra hne
      have hd : ‖z‖ ≤ R0 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hR0 (support_verticalLaplacian_subset_tsupport φ hne)
      exact hz (by simp [Metric.mem_ball, dist_zero_right, R]; linarith [le_max_left R0 0])
    have hlap_cs : HasCompactSupport (verticalLaplacian φ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Chart n) R) fun z hz => by
        by_contra hnot
        exact hz (hlap_supp z fun h => hnot (Metric.ball_subset_closedBall h))
    obtain ⟨M_φ, hM_φ⟩ := hlap_cont.bounded_above_of_compact_support hlap_cs
    have hj_prod : Integrable (fun p : AffineForm n × Chart n =>
        Real.log ‖evaluate p.1 p.2‖ * verticalLaplacian φ p.2) (ν.prod volume) := by
      have hjR := (hjoint_ball R hR).norm.const_mul (max M_φ 0)
      refine ⟨(hm_ev.mul (hlap_cont.measurable.comp measurable_snd)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def,
          lintegral_prod (f := fun p : AffineForm n × Chart n =>
            ‖Real.log ‖evaluate p.1 p.2‖ * verticalLaplacian φ p.2‖ₑ)
            (hm_ev.mul (hlap_cont.measurable.comp measurable_snd)).enorm.aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono fun L => ?_)
        (by
          have hfin : ∫⁻ p : AffineForm n × Chart n,
              ENNReal.ofReal (max M_φ 0) * ‖Real.log ‖evaluate p.1 p.2‖‖ₑ
              ∂(ν.prod (volume.restrict (Metric.ball (0 : Chart n) R))) < ⊤ := by
            rw [lintegral_const_mul (μ := ν.prod (volume.restrict (Metric.ball (0 : Chart n) R)))
              (f := fun p : AffineForm n × Chart n => ‖Real.log ‖evaluate p.1 p.2‖‖ₑ) _ hm_ev.enorm]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hjoint_ball R hR).hasFiniteIntegral
          rwa [lintegral_prod (f := fun p : AffineForm n × Chart n =>
              ENNReal.ofReal (max M_φ 0) * ‖Real.log ‖evaluate p.1 p.2‖‖ₑ)
            (measurable_const.mul hm_ev.enorm).aemeasurable] at hfin)
      rw [show (∫⁻ z : Chart n, ‖Real.log ‖evaluate L z‖ * verticalLaplacian φ z‖ₑ) =
          ∫⁻ z in Metric.ball (0 : Chart n) R, ‖Real.log ‖evaluate L z‖ * verticalLaplacian φ z‖ₑ by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Metric.ball (0 : Chart n) R
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz, hlap_supp z hz, mul_zero, enorm_zero]]
      refine lintegral_mono fun z => ?_
      rw [enorm_mul, mul_comm ‖Real.log _‖ₑ]
      exact mul_le_mul_left (by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_trans (hM_φ z) (le_max_left _ _))) _
    have hfub : ∫ z : Chart n, logPotential ν z * verticalLaplacian φ z =
        ∫ L : AffineForm n, (∫ z : Chart n, Real.log ‖evaluate L z‖ * verticalLaplacian φ z) ∂ν := by
      have hpull : ∀ z : Chart n,
          logPotential ν z * verticalLaplacian φ z =
          ∫ L : AffineForm n, Real.log ‖evaluate L z‖ * verticalLaplacian φ z ∂ν :=
        fun z => (integral_mul_const _ _).symm
      simp_rw [hpull]
      exact (integral_integral_swap hj_prod).symm
    rw [hfub, ← integral_const_mul]
    unfold normalAction
    refine integral_congr_ae (hν.mono fun L hL => ?_)
    have hL_int : Integrable (fun z : Chart n => Real.log ‖evaluate L z‖ * verticalLaplacian φ z) volume := by
      obtain ⟨C, _, hC⟩ := lintegral_abs_log_eval_ball_le n R hR
      have hc_ev : Continuous (evaluate L) := by unfold evaluate; fun_prop
      refine ⟨((Real.measurable_log.comp (continuous_norm.comp hc_ev).measurable).mul
        hlap_cont.measurable).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      rw [show (∫⁻ z : Chart n, ‖Real.log ‖evaluate L z‖ * verticalLaplacian φ z‖ₑ) =
          ∫⁻ z in Metric.ball (0 : Chart n) R, ‖Real.log ‖evaluate L z‖ * verticalLaplacian φ z‖ₑ by
        rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ Metric.ball (0 : Chart n) R
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz, hlap_supp z hz, mul_zero, enorm_zero]]
      calc ∫⁻ z in Metric.ball (0 : Chart n) R, ‖Real.log ‖evaluate L z‖ * verticalLaplacian φ z‖ₑ
          ≤ ∫⁻ z in Metric.ball (0 : Chart n) R,
              ENNReal.ofReal (max M_φ 0) * ENNReal.ofReal |Real.log ‖evaluate L z‖| := by
            refine lintegral_mono fun z => ?_
            rw [enorm_mul, mul_comm ‖Real.log _‖ₑ, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_trans (hM_φ z) (le_max_left _ _))) _
        _ = ENNReal.ofReal (max M_φ 0) *
              ∫⁻ z in Metric.ball (0 : Chart n) R, ENNReal.ofReal |Real.log ‖evaluate L z‖| :=
            lintegral_const_mul _ ((Real.measurable_log.comp (continuous_norm.comp hc_ev).measurable).abs.ennreal_ofReal)
        _ ≤ ENNReal.ofReal (max M_φ 0) * ENNReal.ofReal C := mul_le_mul_right (hC L hL) _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    dsimp only
    rw [Measure.volume_eq_prod, integral_prod _ hL_int]
    by_cases hc0 : L.2.2 = 0
    · rw [if_pos hc0]
      have hzero : ∀ x : Fin n → ℂ,
          ∫ y : ℂ, Real.log ‖evaluate L (x, y)‖ * verticalLaplacian φ (x, y) = 0 := fun x => by
        have hev : ∀ y : ℂ, evaluate L (x, y) = evaluate L (x, 0) := fun y => by
          unfold evaluate; rw [hc0]; simp
        simp_rw [hev, integral_const_mul, integral_verticalLaplacian_eq_zero φ hφ hφ_cs x, mul_zero]
      simp_rw [hzero]; simp
    · rw [if_neg hc0]
      have hinner_x : ∀ x : Fin n → ℂ,
          (2 * Real.pi)⁻¹ * ∫ y : ℂ, Real.log ‖evaluate L (x, y)‖ * verticalLaplacian φ (x, y) =
            φ (x, -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2) := fun x => by
        let y0 : ℂ := -(L.1 + ∑ i, L.2.1 i * x i) / L.2.2
        let ψ : ℂ → ℝ := fun u => φ (x, y0 + u)
        have hψ : ContDiff ℝ 3 ψ := hφ.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
        have hψ_cs : HasCompactSupport ψ :=
          HasCompactSupport.of_support_subset_isCompact
            (hφ_cs.isCompact.image (continuous_snd.sub (continuous_const (y := y0))))
            fun u hu => ⟨(x, y0 + u), subset_tsupport _ hu, by dsimp; ring⟩
        rw [← integral_add_left_eq_self
          (fun y : ℂ => Real.log ‖evaluate L (x, y)‖ * verticalLaplacian φ (x, y)) y0]
        have hne0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := by
          rw [ae_iff]; simpa [norm_eq_zero] using norm_sphere_measure_zero 0
        have heq_int : ∫ u : ℂ, Real.log ‖evaluate L (x, y0 + u)‖ * verticalLaplacian φ (x, y0 + u) =
            ∫ u : ℂ, (Real.log ‖L.2.2‖ * verticalLaplacian φ (x, y0 + u) +
              Real.log ‖u‖ * (fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I)) := by
          refine integral_congr_ae (hne0.mono fun u hu => ?_)
          have hev : evaluate L (x, y0 + u) = L.2.2 * u := by
            unfold evaluate; dsimp [y0]; field_simp [hc0]; ring
          have hlap_eq : verticalLaplacian φ (x, y0 + u) =
              fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I := by
            rw [verticalLaplacian_eq_sndFDeriv hφ x (y0 + u)]
            have hsh : ∀ v : ℂ,
                fderiv ℝ (fderiv ℝ (fun w => φ (x, w))) (y0 + u) v v =
                fderiv ℝ (fderiv ℝ ψ) u v v := fun v => by
              have hφx : ContDiff ℝ 3 (fun w => φ (x, w)) := hφ.comp (contDiff_const.prodMk contDiff_id)
              rw [← iteratedDeriv_two_dir_eq_sndFDeriv hφx (y0 + u) v,
                  ← iteratedDeriv_two_dir_eq_sndFDeriv hψ u v]
              congr 1; funext t; dsimp [ψ]; congr 2; ring
            rw [hsh 1, hsh Complex.I]
          dsimp only
          rw [hev, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hu),
              add_mul, hlap_eq]
        rw [heq_int]
        have hi1 : Integrable (fun u : ℂ => Real.log ‖L.2.2‖ * verticalLaplacian φ (x, y0 + u)) volume :=
          ((hlap_cont.comp (continuous_const.prodMk (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hφ_cs.isCompact.image (continuous_snd.sub (continuous_const (y := y0))))
              fun u hu => ⟨(x, y0 + u), support_verticalLaplacian_subset_tsupport φ hu, by dsimp; ring⟩)).const_mul _
        have hi2 : Integrable (fun u : ℂ => Real.log ‖u‖ *
            (fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I)) volume := by
          let lapψ : ℂ → ℝ := fun u =>
            fderiv ℝ (fderiv ℝ ψ) u 1 1 + fderiv ℝ (fderiv ℝ ψ) u Complex.I Complex.I
          have hcont_l : Continuous lapψ :=
            (((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous.clm_apply
              continuous_const |>.clm_apply continuous_const).add
            (((hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous.clm_apply
              continuous_const |>.clm_apply continuous_const)
          obtain ⟨R1, hR1_pos, hR1_s⟩ : ∃ R1 > 0, ∀ u : ℂ, R1 ≤ ‖u‖ → lapψ u = 0 := by
            obtain ⟨R0', hR0'⟩ := hψ_cs.isCompact.isBounded.subset_closedBall (0 : ℂ)
            refine ⟨max R0' 0 + 1, by positivity, fun u hu => ?_⟩
            have hnm : u ∉ tsupport ψ := fun hmem => by
              have : ‖u‖ ≤ R0' := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0' hmem
              linarith [le_max_left R0' 0]
            have h0 : ∀ v : ℂ, fderiv ℝ (fderiv ℝ ψ) u v v = 0 := fun v => by
              rw [← iteratedDeriv_two_dir_eq_sndFDeriv hψ u v]
              have hz : (fun t : ℝ => ψ (u + (t : ℂ) * v)) =ᶠ[𝓝 0] 0 :=
                ((show Continuous fun t : ℝ => u + (t : ℂ) * v by fun_prop).continuousAt (x := (0 : ℝ))
                  |>.tendsto.eventually (by
                    change ∀ᶠ y in 𝓝 (u + ((0 : ℝ) : ℂ) * v), y ∉ tsupport ψ
                    rw [show u + ((0 : ℝ) : ℂ) * v = u by simp]
                    exact (isClosed_tsupport ψ).isOpen_compl.mem_nhds hnm)).mono
                  fun t ht => image_eq_zero_of_notMem_tsupport ht
              simpa using hz.iteratedDeriv_eq 2
            dsimp [lapψ]; rw [h0 1, h0 Complex.I, add_zero]
          obtain ⟨M1, hM1⟩ := hcont_l.bounded_above_of_compact_support
            (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R1) fun u hu => by
              by_contra hnot; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
              exact hu (hR1_s u hnot.le))
          rw [← integrableOn_univ]
          have hin : IntegrableOn (fun u : ℂ => Real.log ‖u‖ * lapψ u) (Metric.ball 0 R1) volume :=
            ((integrable_abs_log_norm_ball R1 hR1_pos).const_mul (max M1 0)).mono'
              ((Real.measurable_log.comp continuous_norm.measurable).mul hcont_l.measurable).aestronglyMeasurable
              (Eventually.of_forall fun u => by
                rw [Real.norm_eq_abs, abs_mul, mul_comm (max M1 0)]
                exact mul_le_mul_of_nonneg_left (le_trans (hM1 u) (le_max_left _ _)) (abs_nonneg _))
          have hout : IntegrableOn (fun u : ℂ => Real.log ‖u‖ * lapψ u) (Metric.ball 0 R1)ᶜ volume :=
            (integrableOn_zero (s := (Metric.ball (0 : ℂ) R1)ᶜ)).congr_fun (fun u hu => by
              simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu
              rw [hR1_s u hu, mul_zero]) Metric.isOpen_ball.measurableSet.compl
          exact (hin.union hout).congr_set_ae (by simp [union_compl_self])
        rw [integral_add hi1 hi2, integral_const_mul,
            integral_add_left_eq_self (fun y : ℂ => verticalLaplacian φ (x, y)) y0,
            integral_verticalLaplacian_eq_zero φ hφ hφ_cs x, mul_zero, zero_add,
            poincare_lelong_plane ψ hψ hψ_cs, ← mul_assoc,
            inv_mul_cancel₀ (by positivity), one_mul]
        dsimp [ψ]; rw [add_zero]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => (hinner_x x).symm)

end OMA.P_mo_298331

theorem OMA.solution : type_of% @OMA.S_mo_298331.main := by
  exact ⟨OMA.P_mo_298331.part1_poincare_lelong,
    OMA.P_mo_298331.isProbabilityMeasure_parameterLaw,
    OMA.P_mo_298331.normalAction_secantLaw,
    OMA.P_mo_298331.conicNormalMeasure_eq,
    OMA.P_mo_298331.conicTangentMeasure_eq,
    OMA.P_mo_298331.conicNormalDensity_bound,
    OMA.P_mo_298331.conicTangentDensity_tendsto⟩
