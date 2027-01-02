import OMAStatements.S_mo_371999_c3

/-!
Proof of the closed-form Klein-Gordon sine and cosine propagators in every space dimension `d ≥ 1`
for https://mathoverflow.net/questions/371999, extending the `d = 1` result and reusing the Bessel
power series definition `besselJ` from `mo-371999-c2`.

The proof proceeds in four parts:
1. Gaussian moment recurrences on `(0, ∞)` and `ℝ`.
2. Polar-coordinate and orthogonal-invariance computation of the spherical average of
   `x ↦ exp(-i ⟨x, ξ⟩)` over the unit sphere `S^(d-1)` in `ℝ^d`.
3. Action of the iterated radial operator `r⁻¹ d/dr` on power series, reducing every odd dimension
   to `cos(r ‖ξ‖)` and every even dimension to `J₀(r ‖ξ‖)`.
4. Evaluation of the resulting trigonometric-Bessel integrals on `[0, π/2]` via power-series
   expansion and termwise integration.
-/

namespace OMA.P_mo_371999_c3

open scoped Nat
open MeasureTheory Set Filter Topology OMA.S_mo_371999_c3

/-! Section 1: Gaussian moment integrals -/

lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) := by
  have hcont : Continuous (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) := by fun_prop
  have h1 : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) (Ioi 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) one_pos (k : ℝ)
    have hbound := ho.bound (show (0 : ℝ) < 1 by norm_num)
    rw [Filter.eventually_atTop] at hbound
    rcases hbound with ⟨M, hM⟩
    set M' := max M 1
    have hM' : 0 ≤ M' := le_trans zero_le_one (le_max_right _ _)
    have h_Ioc : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) (Ioc 0 M') :=
      hcont.integrableOn_Ioc
    have h_Ioi : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) (Ioi M') := by
      have hint_exp : IntegrableOn (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) (Ioi M') :=
        integrableOn_exp_mul_Ioi (by norm_num) M'
      refine hint_exp.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hrM : M ≤ r := le_trans (le_max_left _ _) hr.le
      have hspec := hM r hrM
      simp only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.rpow_natCast, neg_one_mul] at hspec ⊢
      simpa using hspec
    have hunion : Ioi (0 : ℝ) = Ioc 0 M' ∪ Ioi M' := (Ioc_union_Ioi_eq_Ioi hM').symm
    rw [hunion]
    exact h_Ioc.union h_Ioi
  have h2 : IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) (Iio 0) := by
    have hcomp := h1.comp_neg
    have hset : -Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    rw [hset] at hcomp
    have hmul : Integrable (fun r : ℝ => (-1 : ℝ) ^ k * ((-r) ^ k * Real.exp (-((-r) ^ 2))))
        (volume.restrict (Iio 0)) := hcomp.const_mul ((-1 : ℝ) ^ k)
    refine hmul.congr (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    have hneg : (-1 : ℝ) ^ k * (-r) ^ k = r ^ k := by rw [← mul_pow]; simp
    rw [← mul_assoc, hneg, neg_sq]
  have huniv : (univ : Set ℝ) = Iio 0 ∪ {0} ∪ Ioi 0 := by ext x; simp
  rw [← integrableOn_univ, huniv]
  exact (h2.union (integrableOn_singleton (μ := volume) (x := (0 : ℝ)) (hx := by simp))).union h1

lemma integral_Ioi_pow_mul_exp_neg_sq_pos (k : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 2)) := by
  have hint := (integrable_pow_mul_exp_neg_sq k).integrableOn (s := Ioi 0)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r : ℝ => r ^ k * Real.exp (-(r ^ 2))) ∩ Ioi 0 := by
      intro r hr
      refine ⟨?_, hr⟩
      exact mul_ne_zero (pow_ne_zero k (ne_of_gt hr)) (Real.exp_ne_zero _)
    exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.le k) (Real.exp_nonneg _)
  · exact hint

lemma integral_Ioi_pow_add_two_mul_exp_neg_sq (k : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (k + 2) * Real.exp (-(r ^ 2)) =
      ((k + 1 : ℝ) / 2) * ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 2)) := by
  let F : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * r ^ (k + 1) * Real.exp (-(r ^ 2))
  let F' : ℝ → ℝ := fun r =>
    r ^ (k + 2) * Real.exp (-(r ^ 2)) - ((k + 1 : ℝ) / 2) * (r ^ k * Real.exp (-(r ^ 2)))
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt F (F' r) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x ^ (k + 1))
        (-(1 / 2 : ℝ) * ((k + 1 : ℝ) * r ^ k)) r := by
      simpa using (hasDerivAt_pow (k + 1) r).const_mul (-(1 / 2 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2)))
        (Real.exp (-(r ^ 2)) * -(2 * r)) r := by
      have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * r)) r := by
        have := (hasDerivAt_pow 2 r).const_mul (-1 : ℝ)
        simpa using this
      exact hsq.exp
    exact (h1.mul h2).congr_deriv (by dsimp only [F']; ring)
  have hF'int : IntegrableOn F' (Ioi 0) :=
    ((integrable_pow_mul_exp_neg_sq (k + 2)).integrableOn).sub
      (((integrable_pow_mul_exp_neg_sq k).integrableOn).const_mul _)
  have htend : Tendsto F atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) one_pos ((k + 1 : ℕ) : ℝ)
    have h0 : Tendsto (fun r : ℝ => Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    have hpow : Tendsto (fun r : ℝ => r ^ (k + 1) * Real.exp (-(r ^ 2))) atTop (𝓝 0) := by
      have hlim := ho.tendsto_div_nhds_zero
      have hmul := hlim.mul h0
      simp only [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _
      rw [div_mul_cancel₀ _ (Real.exp_ne_zero _), Real.rpow_natCast, neg_one_mul]
    have := hpow.const_mul (-(1 / 2 : ℝ))
    simpa [F, mul_assoc] using this
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'int htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  have hsub : ∫ r in Ioi (0 : ℝ), F' r =
      (∫ r in Ioi (0 : ℝ), r ^ (k + 2) * Real.exp (-(r ^ 2))) -
        ((k + 1 : ℝ) / 2) * ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 2)) := by
    rw [integral_sub ((integrable_pow_mul_exp_neg_sq (k + 2)).integrableOn)
      (((integrable_pow_mul_exp_neg_sq k).integrableOn).const_mul _),
      integral_const_mul]
  linarith

lemma integral_Ioi_pow_mul_exp_neg_sq_step (k n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * n + k) * Real.exp (-(r ^ 2)) =
      (∏ j ∈ Finset.range n, (((k + 1 : ℝ) / 2) + j)) *
        ∫ r in Ioi (0 : ℝ), r ^ k * Real.exp (-(r ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : 2 * (n + 1) + k = (2 * n + k) + 2 := by omega
    rw [hexp, integral_Ioi_pow_add_two_mul_exp_neg_sq, ih, Finset.prod_range_succ]
    push_cast
    ring

lemma integral_pow_mul_exp_neg_sq_odd (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n + 1) * Real.exp (-(x ^ 2)) = 0 := by
  have hint := integrable_pow_mul_exp_neg_sq (2 * n + 1)
  have hsplit : ∫ x : ℝ, x ^ (2 * n + 1) * Real.exp (-(x ^ 2)) =
      (∫ x in Iic (0 : ℝ), x ^ (2 * n + 1) * Real.exp (-(x ^ 2))) +
        (∫ x in Ioi (0 : ℝ), x ^ (2 * n + 1) * Real.exp (-(x ^ 2))) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
  have hleft : ∫ x in Iic (0 : ℝ), x ^ (2 * n + 1) * Real.exp (-(x ^ 2)) =
      -(∫ x in Ioi (0 : ℝ), x ^ (2 * n + 1) * Real.exp (-(x ^ 2))) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => x ^ (2 * n + 1) * Real.exp (-(x ^ 2)))
    simp only [neg_zero] at hcomp
    rw [← hcomp, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Odd.neg_pow ⟨n, rfl⟩, neg_sq]
    ring
  linarith

lemma integral_pow_mul_exp_neg_sq_even_eq_two_mul_Ioi (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n) * Real.exp (-(x ^ 2)) =
      2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * n) * Real.exp (-(r ^ 2)) := by
  have hint := integrable_pow_mul_exp_neg_sq (2 * n)
  have hsplit : ∫ x : ℝ, x ^ (2 * n) * Real.exp (-(x ^ 2)) =
      (∫ x in Iic (0 : ℝ), x ^ (2 * n) * Real.exp (-(x ^ 2))) +
        (∫ x in Ioi (0 : ℝ), x ^ (2 * n) * Real.exp (-(x ^ 2))) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
  have hleft : ∫ x in Iic (0 : ℝ), x ^ (2 * n) * Real.exp (-(x ^ 2)) =
      ∫ x in Ioi (0 : ℝ), x ^ (2 * n) * Real.exp (-(x ^ 2)) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ => x ^ (2 * n) * Real.exp (-(x ^ 2)))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Even.neg_pow ⟨n, by ring⟩, neg_sq]
  linarith

lemma prod_half_add_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.range n, ((1 : ℝ) / 2 + j) = ((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hfac : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hfac, Nat.factorial_succ]
    push_cast
    have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma integral_pow_mul_exp_neg_sq_even (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n) * Real.exp (-(x ^ 2)) =
      ((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ)) * ∫ x : ℝ, Real.exp (-(x ^ 2)) := by
  have h1 := integral_pow_mul_exp_neg_sq_even_eq_two_mul_Ioi n
  have h0 := integral_pow_mul_exp_neg_sq_even_eq_two_mul_Ioi 0
  simp only [mul_zero, pow_zero, one_mul] at h0
  have hstep := integral_Ioi_pow_mul_exp_neg_sq_step 0 n
  simp only [add_zero, pow_zero, one_mul, Nat.cast_zero, zero_add] at hstep
  rw [h1, hstep, h0, prod_half_add_eq_factorial]
  ring

/-! Section 2: Polar coordinates and spherical average of plane waves -/

lemma exists_linearIsometryEquiv_map_single {d : ℕ} (hd : 0 < d)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
    ∃ L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      L (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) = u := by
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  by_cases heu : e = u
  · exact ⟨LinearIsometryEquiv.refl ℝ _, heu⟩
  · set w : EuclideanSpace ℝ (Fin d) := e - u
    have hw : w ≠ 0 := sub_ne_zero.mpr heu
    set K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {w})ᗮ
    refine ⟨Submodule.reflection K, ?_⟩
    have hmemK : e - ((inner ℝ w e / ‖w‖ ^ 2) • w) ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      field_simp
      ring
    have hproj : K.starProjection e = e - ((inner ℝ w e / ‖w‖ ^ 2) • w) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmemK (fun z hz => ?_)
      have hsub : e - (e - ((inner ℝ w e / ‖w‖ ^ 2) • w)) = (inner ℝ w e / ‖w‖ ^ 2) • w := by abel
      rw [hsub, inner_smul_left]
      simp only [RCLike.conj_to_real]
      have hwz : inner ℝ w z = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hz
      rw [hwz, mul_zero]
    have hcoeff : inner ℝ w e / ‖w‖ ^ 2 = 1 / 2 := by
      have hwsq : ‖w‖ ^ 2 = 2 - 2 * inner ℝ e u := by
        rw [norm_sub_sq_real, he, hu]; ring
      have hwe : inner ℝ w e = 1 - inner ℝ e u := by
        simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, he, one_pow, real_inner_comm u e]
      have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      have h1u : 1 - inner ℝ e u ≠ 0 := by intro h; apply hwn; linarith
      rw [hwe, hwsq]
      field_simp
    rw [Submodule.reflection_apply, hproj, hcoeff]
    simp only [w]
    module

lemma integral_inner_pow_mul_exp_neg_norm_sq_polar {d : ℕ} (hd : 0 < d)
    (ξ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ x ξ) ^ m * Real.exp (-(‖x‖ ^ 2)) =
      (∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) *
      (∫ r in Ioi (0 : ℝ), r ^ (m + d - 1) * Real.exp (-(r ^ 2))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hcompl : ∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ x ξ) ^ m * Real.exp (-(‖x‖ ^ 2)) =
      ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))),
        (inner ℝ x ξ) ^ m * Real.exp (-(‖x‖ ^ 2)) := by
    rw [← setIntegral_univ]
    refine setIntegral_congr_set ?_
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · simp only [sdiff_compl, univ_inter, measure_singleton]
    · simp
  rw [hcompl, ← MeasureTheory.integral_subtype_comap (measurableSet_singleton 0).compl]
  have mp := Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) × Ioi (0 : ℝ) → ℝ :=
    fun p => ((inner ℝ (p.1 : EuclideanSpace ℝ (Fin d)) ξ) ^ m) *
      ((p.2 : ℝ) ^ m * Real.exp (-((p.2 : ℝ) ^ 2)))
  have hcomp := mp.integral_comp (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).measurableEmbedding g
  have hfun : (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) =>
      g (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)) x)) =
      (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) =>
        (inner ℝ (x : EuclideanSpace ℝ (Fin d)) ξ) ^ m *
          Real.exp (-(‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2))) := by
    ext x
    simp only [g, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    have hx0 : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    rw [inner_smul_left, RCLike.conj_to_real, mul_pow, inv_pow]
    have hpow0 : ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ m ≠ 0 := pow_ne_zero m hx0
    field_simp
  rw [← hfun, hcomp]
  have hprod_mul := MeasureTheory.integral_prod_mul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)
    (ν := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1))
    (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m)
    (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ m * Real.exp (-((r : ℝ) ^ 2)))
  change (∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ),
      (inner ℝ (z.1 : EuclideanSpace ℝ (Fin d)) ξ) ^ m * ((z.2 : ℝ) ^ m * Real.exp (-((z.2 : ℝ) ^ 2)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1))) = _
  rw [hprod_mul]
  congr 1
  rw [hdim, Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · simp only [smul_eq_mul]
    have htoReal : (fun r : Ioi (0 : ℝ) =>
        (ENNReal.ofReal ((r : ℝ) ^ (d - 1))).toReal * ((r : ℝ) ^ m * Real.exp (-((r : ℝ) ^ 2)))) =
        fun r : Ioi (0 : ℝ) => (r : ℝ) ^ (m + d - 1) * Real.exp (-((r : ℝ) ^ 2)) := by
      ext r
      rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _)]
      have hexp : d - 1 + m = m + d - 1 := by omega
      rw [← mul_assoc, ← pow_add, hexp]
    rw [htoReal, MeasureTheory.integral_subtype_comap measurableSet_Ioi
      (f := fun r : ℝ => r ^ (m + d - 1) * Real.exp (-(r ^ 2)))]
  · fun_prop
  · filter_upwards with r
    exact ENNReal.ofReal_lt_top

lemma integral_inner_pow_mul_exp_neg_norm_sq_cartesian {d : ℕ} (hd : 0 < d)
    (ξ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ x ξ) ^ m * Real.exp (-(‖x‖ ^ 2)) =
      ‖ξ‖ ^ m * (∫ t : ℝ, t ^ m * Real.exp (-(t ^ 2))) *
        (∫ t : ℝ, Real.exp (-(t ^ 2))) ^ (d - 1) := by
  let i0 : Fin d := ⟨0, hd⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin d) := if ξ = 0 then e else ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by
    by_cases hξ : ξ = 0
    · simp [u, hξ, e]
    · simp [u, hξ, norm_smul]
  have hξu : ξ = ‖ξ‖ • u := by
    by_cases hξ : ξ = 0
    · simp [hξ]
    · simp [u, hξ, smul_smul]
  rcases exists_linearIsometryEquiv_map_single hd u hu with ⟨L, hL⟩
  have hrot : ∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ x ξ) ^ m * Real.exp (-(‖x‖ ^ 2)) =
      ∫ x : EuclideanSpace ℝ (Fin d), (inner ℝ (L x) ξ) ^ m * Real.exp (-(‖L x‖ ^ 2)) := by
    have hmp : MeasurePreserving L.toMeasurableEquiv volume volume := L.measurePreserving
    exact (hmp.integral_comp' (g := fun x => (inner ℝ x ξ) ^ m * Real.exp (-(‖x‖ ^ 2)))).symm
  rw [hrot]
  have hsimp : (fun x : EuclideanSpace ℝ (Fin d) => (inner ℝ (L x) ξ) ^ m * Real.exp (-(‖L x‖ ^ 2))) =
      fun x : EuclideanSpace ℝ (Fin d) => ‖ξ‖ ^ m * ((x i0) ^ m * Real.exp (-(‖x‖ ^ 2))) := by
    ext x
    have hinner : inner ℝ (L x) ξ = ‖ξ‖ * x i0 := by
      calc inner ℝ (L x) ξ = inner ℝ (L x) (‖ξ‖ • u) := by conv_lhs => rw [hξu]
        _ = ‖ξ‖ * inner ℝ (L x) u := inner_smul_right _ _ _
        _ = ‖ξ‖ * inner ℝ (L x) (L e) := by rw [← hL]
        _ = ‖ξ‖ * inner ℝ x e := by rw [L.inner_map_map]
        _ = ‖ξ‖ * x i0 := by simp [e, EuclideanSpace.inner_single_right]
    rw [L.norm_map, hinner, mul_pow, mul_assoc]
  rw [hsimp, integral_const_mul]
  let fac : Fin d → ℝ → ℝ := fun i t =>
    if i = i0 then t ^ m * Real.exp (-(t ^ 2)) else Real.exp (-(t ^ 2))
  have hlp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun y : Fin d → ℝ => ∏ i : Fin d, fac i (y i))
  have hgeq : (fun x : EuclideanSpace ℝ (Fin d) => (x i0) ^ m * Real.exp (-(‖x‖ ^ 2))) =
      fun x => ∏ i : Fin d, fac i (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) i) := by
    ext x
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← Finset.sum_neg_distrib, Real.exp_sum]
    have hsymm : ∀ i : Fin d, ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) i = x i := fun _ => rfl
    simp_rw [hsymm]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => fac i (x i)) (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => Real.exp (-((x i) ^ 2))) (Finset.mem_univ i0)]
    simp only [fac, if_true]
    rw [mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    simp [hne]
  rw [hgeq, hlp]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (E := fun _ : Fin d => ℝ) (f := fac)]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => ∫ t : ℝ, fac i t) (Finset.mem_univ i0)]
  have h0fac : (∫ t : ℝ, fac i0 t) = ∫ t : ℝ, t ^ m * Real.exp (-(t ^ 2)) := by
    simp [fac]
  rw [h0fac]
  have hrest : ∏ i ∈ Finset.univ.erase i0, ∫ t : ℝ, fac i t =
      (∫ t : ℝ, Real.exp (-(t ^ 2))) ^ (d - 1) := by
    have hcongr : ∏ i ∈ Finset.univ.erase i0, ∫ t : ℝ, fac i t =
        ∏ _i ∈ Finset.univ.erase i0, ∫ t : ℝ, Real.exp (-(t ^ 2)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [fac, hne]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
      Fintype.card_fin]
  rw [hrest]
  ring

lemma toSphere_real_univ_pos {d : ℕ} (hd : 0 < d) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real univ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hd)
  rw [Measure.toSphere_real_apply_univ]
  have hdim : 0 < (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; positivity
  have hball : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume 0 one_pos, measure_ball_lt_top⟩
  positivity

lemma sphereAvg_inner_pow_odd {d : ℕ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ⨍ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n + 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere = 0 := by
  have hpol := integral_inner_pow_mul_exp_neg_norm_sq_polar hd ξ (2 * n + 1)
  have hcart := integral_inner_pow_mul_exp_neg_norm_sq_cartesian hd ξ (2 * n + 1)
  rw [integral_pow_mul_exp_neg_sq_odd, mul_zero, zero_mul] at hcart
  have hmul : (∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n + 1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) *
      (∫ r in Ioi (0 : ℝ), r ^ (2 * n + 1 + d - 1) * Real.exp (-(r ^ 2))) = 0 := by
    linarith
  have hpos := integral_Ioi_pow_mul_exp_neg_sq_pos (2 * n + 1 + d - 1)
  have hint0 : ∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n + 1)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hpos.ne'
  rw [average_eq, hint0, smul_zero]

lemma sphereAvg_inner_pow_even {d : ℕ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ⨍ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ) * (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j))) *
        ‖ξ‖ ^ (2 * n) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  have hpol := integral_inner_pow_mul_exp_neg_norm_sq_polar hd ξ (2 * n)
  have hcart := integral_inner_pow_mul_exp_neg_norm_sq_cartesian hd ξ (2 * n)
  have hpol0 := integral_inner_pow_mul_exp_neg_norm_sq_polar hd ξ 0
  have hcart0 := integral_inner_pow_mul_exp_neg_norm_sq_cartesian hd ξ 0
  simp only [pow_zero, one_mul, zero_add, integral_const, smul_eq_mul, mul_one] at hpol0 hcart0
  have hJ0 : ∫ r in Ioi (0 : ℝ), r ^ (2 * n + d - 1) * Real.exp (-(r ^ 2)) =
      (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j)) *
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(r ^ 2)) := by
    have hstep := integral_Ioi_pow_mul_exp_neg_sq_step (d - 1) n
    have heq1 : 2 * n + (d - 1) = 2 * n + d - 1 := by omega
    have heq2 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      rw [Nat.cast_sub hd]; simp
    rw [heq1] at hstep
    simpa [heq2] using hstep
  have hG := integral_pow_mul_exp_neg_sq_even n
  have hJpos : 0 < ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(r ^ 2)) :=
    integral_Ioi_pow_mul_exp_neg_sq_pos (d - 1)
  have hμpos : 0 < μ.real univ := toSphere_real_univ_pos hd
  have hPpos : 0 < ∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j) :=
    Finset.prod_pos fun j _ => by positivity
  have hcomb : (∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n) ∂μ) *
      ((∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j)) *
        ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(r ^ 2))) =
      ‖ξ‖ ^ (2 * n) * (((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ))) *
        (μ.real univ * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(r ^ 2))) := by
    calc (∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n) ∂μ) *
            ((∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j)) *
              ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(r ^ 2)))
        = (∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n) ∂μ) *
            ∫ r in Ioi (0 : ℝ), r ^ (2 * n + d - 1) * Real.exp (-(r ^ 2)) := by rw [← hJ0]
      _ = ‖ξ‖ ^ (2 * n) * (∫ t : ℝ, t ^ (2 * n) * Real.exp (-(t ^ 2))) *
            (∫ t : ℝ, Real.exp (-(t ^ 2))) ^ (d - 1) := by rw [← hpol, hcart]
      _ = ‖ξ‖ ^ (2 * n) * (((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ))) *
            ((∫ t : ℝ, Real.exp (-(t ^ 2))) * (∫ t : ℝ, Real.exp (-(t ^ 2))) ^ (d - 1)) := by
          rw [hG]; ring
      _ = ‖ξ‖ ^ (2 * n) * (((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ))) *
            (μ.real univ * ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * Real.exp (-(r ^ 2))) := by
          rw [← hcart0, hpol0]
  have hcancel : (∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ (2 * n) ∂μ) *
      (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j)) =
      ‖ξ‖ ^ (2 * n) * (((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ))) * μ.real univ := by
    apply mul_right_cancel₀ hJpos.ne'
    linarith
  rw [average_eq, smul_eq_mul]
  have hμne : μ.real univ ≠ 0 := hμpos.ne'
  have hPne : ∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j) ≠ 0 := hPpos.ne'
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp at hcancel ⊢
  linarith

lemma sphereAvg_planeWave_raw {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    sphereAvg d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) r =
      ∑' m : ℕ, ((-Complex.I * (r : ℂ)) ^ m / (m ! : ℂ)) *
        ((⨍ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere : ℝ) : ℂ) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  unfold sphereAvg
  rw [average_eq]
  have hexp : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Complex.exp (-((inner ℝ (r • (ω : EuclideanSpace ℝ (Fin d))) ξ : ℝ) : ℂ) * Complex.I) =
        ∑' m : ℕ, (((-Complex.I * (r : ℂ)) ^ m / (m ! : ℂ)) *
          ((inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ : ℝ) : ℂ) ^ m) := by
    intro ω
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun m => ?_
    rw [inner_smul_left, RCLike.conj_to_real]
    push_cast
    ring
  simp_rw [hexp]
  let F : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℂ :=
    fun m ω => ((-Complex.I * (r : ℂ)) ^ m / (m ! : ℂ)) *
      ((inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ : ℝ) : ℂ) ^ m
  have hF_bound : ∀ m ω, ‖F m ω‖ ≤ (|r| * ‖ξ‖) ^ m / (m ! : ℝ) := by
    intro m ω
    simp only [F, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, norm_natCast, one_mul]
    have hcs : |inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ| ≤ ‖ξ‖ := by
      have h := abs_real_inner_le_norm (ω : EuclideanSpace ℝ (Fin d)) ξ
      have hω : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      simpa [hω] using h
    rw [mul_pow, ← div_mul_eq_mul_div]
    gcongr
  have hF_int : ∀ m, Integrable (F m) μ := by
    intro m
    have hcont : Continuous (F m) := by
      dsimp only [F]
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_sum : Summable (fun m => ∫ ω, ‖F m ω‖ ∂μ) := by
    have hdom : Summable (fun m => μ.real univ * ((|r| * ‖ξ‖) ^ m / (m ! : ℝ))) :=
      (Real.summable_pow_div_factorial (|r| * ‖ξ‖)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_) hdom
    calc ∫ ω, ‖F m ω‖ ∂μ
        ≤ ∫ _ω, (|r| * ‖ξ‖) ^ m / (m ! : ℝ) ∂μ :=
          integral_mono (hF_int m).norm (integrable_const _) (hF_bound m)
      _ = μ.real univ * ((|r| * ‖ξ‖) ^ m / (m ! : ℝ)) := by simp [integral_const]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  rw [Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [F]
  rw [integral_const_mul, average_eq]
  have hofReal : ∫ ω, ((inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ : ℝ) : ℂ) ^ m ∂μ =
      ((∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m ∂μ : ℝ) : ℂ) := by
    have hint_m : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m) μ :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_m
    simpa using hcomm
  rw [hofReal, smul_eq_mul]
  push_cast
  ring

lemma sphereAvg_planeWave {d : ℕ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    sphereAvg d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) r =
      ∑' n : ℕ, (((-1 : ℝ) ^ n / ((n ! : ℝ) * (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j))) *
        ((‖ξ‖ ^ 2 / 4) ^ n * r ^ (2 * n)) : ℝ) : ℂ) := by
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  rw [sphereAvg_planeWave_raw ξ r]
  have havg_bound : ∀ m : ℕ,
      |⨍ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m ∂μ| ≤ ‖ξ‖ ^ m := by
    intro m
    rw [average_eq, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (toSphere_real_univ_pos hd).le)]
    have hint_m : Integrable (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m) μ :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖(inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m‖ ≤ ‖ξ‖ ^ m := by
      intro ω
      rw [Real.norm_eq_abs, abs_pow]
      have hcs : |inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ| ≤ ‖ξ‖ := by
        have h := abs_real_inner_le_norm (ω : EuclideanSpace ℝ (Fin d)) ξ
        have hω : ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
        simpa [hω] using h
      exact pow_le_pow_left₀ (abs_nonneg _) hcs m
    have hinv0 : 0 ≤ (μ.real univ)⁻¹ := inv_nonneg.mpr (toSphere_real_univ_pos hd).le
    calc (μ.real univ)⁻¹ * |∫ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m ∂μ|
        ≤ (μ.real univ)⁻¹ * ∫ ω, ‖(inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m‖ ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ hinv0
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ (μ.real univ)⁻¹ * ∫ _ω, ‖ξ‖ ^ m ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hint_m.norm (integrable_const _) hpt) hinv0
      _ = (μ.real univ)⁻¹ * (μ.real univ * ‖ξ‖ ^ m) := by simp [integral_const]
      _ = ‖ξ‖ ^ m := by rw [← mul_assoc, inv_mul_cancel₀ (toSphere_real_univ_pos hd).ne', one_mul]
  let term : ℕ → ℂ := fun m =>
    ((-Complex.I * (r : ℂ)) ^ m / (m ! : ℂ)) *
      ((⨍ ω, (inner ℝ (ω : EuclideanSpace ℝ (Fin d)) ξ) ^ m ∂μ : ℝ) : ℂ)
  have hsumm : Summable term := by
    refine Summable.of_norm_bounded (g := fun m => (|r| * ‖ξ‖) ^ m / (m ! : ℝ))
      (Real.summable_pow_div_factorial _) fun m => ?_
    simp only [term, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, norm_natCast, one_mul]
    rw [mul_pow, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (havg_bound m)
      (div_nonneg (pow_nonneg (abs_nonneg r) m) (Nat.cast_nonneg _))
  have heven_s : Summable (fun n : ℕ => term (2 * n)) :=
    hsumm.comp_injective (fun a b (h : 2 * a = 2 * b) => by omega)
  have hodd_s : Summable (fun n : ℕ => term (2 * n + 1)) :=
    hsumm.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
  change (∑' m : ℕ, term m) = _
  rw [← tsum_even_add_odd heven_s hodd_s]
  have hodd : ∑' n : ℕ, term (2 * n + 1) = 0 := by
    have hz : ∀ n : ℕ, term (2 * n + 1) = 0 := fun n => by
      simp only [term]
      rw [sphereAvg_inner_pow_odd hd, Complex.ofReal_zero, mul_zero]
    simp [hz]
  rw [hodd, add_zero]
  refine tsum_congr fun n => ?_
  simp only [term]
  rw [sphereAvg_inner_pow_even hd]
  have hI : (-Complex.I * (r : ℂ)) ^ (2 * n) = ((-1 : ℝ) ^ n * r ^ (2 * n) : ℝ) := by
    rw [mul_pow, pow_mul, neg_sq, Complex.I_sq]
    push_cast
    ring
  rw [hI, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  have h2n : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hP : (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j)) ≠ 0 :=
    (Finset.prod_pos fun j _ => by positivity).ne'
  have hpow : (‖ξ‖ ^ 2 / 4 : ℝ) ^ n = ‖ξ‖ ^ (2 * n) / (4 : ℝ) ^ n := by
    rw [div_pow, ← pow_mul]
  rw [hpow]
  field_simp

/-! Section 3: Radial differential operators on power series -/

def IsRapidCoeff (c : ℕ → ℝ) : Prop :=
  ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ n : ℕ, |c n| ≤ A * C ^ n / (n ! : ℝ)

lemma IsRapidCoeff.summable_mul_pow {c : ℕ → ℝ} (hc : IsRapidCoeff c) (p : ℕ) (r : ℝ) :
    Summable (fun n : ℕ => ((c n * r ^ (2 * n + p) : ℝ) : ℂ)) := by
  rcases hc with ⟨A, C, hA, hC, hbound⟩
  have hdom : Summable (fun n : ℕ => A * |r| ^ p * ((C * r ^ 2) ^ n / (n ! : ℝ))) :=
    (Real.summable_pow_div_factorial (C * r ^ 2)).mul_left _
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, pow_add, pow_mul, sq_abs]
  calc |c n| * ((r ^ 2) ^ n * |r| ^ p)
      ≤ (A * C ^ n / (n ! : ℝ)) * ((r ^ 2) ^ n * |r| ^ p) := by gcongr; exact hbound n
    _ = A * |r| ^ p * ((C * r ^ 2) ^ n / (n ! : ℝ)) := by rw [mul_pow]; ring

lemma two_mul_add_le_pow (p n : ℕ) : (2 * n + p : ℝ) ≤ (p + 2 : ℝ) * (2 : ℝ) ^ n := by
  have h : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h' : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  nlinarith

lemma IsRapidCoeff.mul_linear {c : ℕ → ℝ} (hc : IsRapidCoeff c) (p : ℕ) :
    IsRapidCoeff (fun n => c n * (2 * n + p : ℝ)) := by
  rcases hc with ⟨A, C, hA, hC, hbound⟩
  refine ⟨A * (p + 2), 2 * C, by positivity, by positivity, fun n => ?_⟩
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + p)]
  calc |c n| * (2 * n + p : ℝ)
      ≤ (A * C ^ n / (n ! : ℝ)) * ((p + 2 : ℝ) * (2 : ℝ) ^ n) :=
        mul_le_mul (hbound n) (two_mul_add_le_pow p n) (by positivity) (by positivity)
    _ = A * (p + 2) * (2 * C) ^ n / (n ! : ℝ) := by rw [mul_pow]; ring

lemma IsRapidCoeff.mul_prod_sub {c : ℕ → ℝ} (hc : IsRapidCoeff c) (m p : ℕ) (hmp : 2 * m ≤ p) :
    IsRapidCoeff (fun n => c n * ∏ j ∈ Finset.range m, ((2 * n + p : ℝ) - 2 * j)) := by
  induction m with
  | zero => simpa using hc
  | succ m ih =>
    have hmp' : 2 * m ≤ p := by omega
    rcases (ih hmp').mul_linear (p - 2 * m) with ⟨A, C, hA, hC, hbound⟩
    refine ⟨A, C, hA, hC, fun n => ?_⟩
    have heq : c n * ∏ j ∈ Finset.range (m + 1), ((2 * n + p : ℝ) - 2 * j) =
        (c n * ∏ j ∈ Finset.range m, ((2 * n + p : ℝ) - 2 * j)) * (2 * n + (p - 2 * m : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ, ← mul_assoc, Nat.cast_sub hmp']
      push_cast
      ring
    dsimp only
    rw [heq]
    exact hbound n

lemma hasDerivAt_tsum_even_pow {c : ℕ → ℝ} (hc : IsRapidCoeff c) (p : ℕ) (r₀ : ℝ) :
    HasDerivAt (fun r : ℝ => ∑' n : ℕ, ((c n * r ^ (2 * n + p) : ℝ) : ℂ))
      (∑' n : ℕ, ((c n * (2 * n + p : ℝ) * r₀ ^ (2 * n + p - 1) : ℝ) : ℂ)) r₀ := by
  set R : ℝ := |r₀| + 1
  have hR : 0 < R := by positivity
  have hc' := hc.mul_linear p
  rcases hc' with ⟨A, C, hA, hC, hbound⟩
  let u : ℕ → ℝ := fun n => A * R ^ p * ((C * R ^ 2) ^ n / (n ! : ℝ))
  have hu : Summable u := (Real.summable_pow_div_factorial (C * R ^ 2)).mul_left _
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun n (r : ℝ) => ((c n * r ^ (2 * n + p) : ℝ) : ℂ))
    (g' := fun n (r : ℝ) => ((c n * (2 * n + p : ℝ) * r ^ (2 * n + p - 1) : ℝ) : ℂ))
    (t := Ioo (-R) R) (y₀ := 0) hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => by
      have hd : HasDerivAt (fun r : ℝ => c n * r ^ (2 * n + p))
          (c n * (2 * n + p : ℝ) * y ^ (2 * n + p - 1)) y :=
        ((hasDerivAt_pow (2 * n + p) y).const_mul (c n)).congr_deriv (by push_cast; ring)
      exact hd.ofReal_comp)
    (fun n y hy => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow]
      have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hpow : |y| ^ (2 * n + p - 1) ≤ R ^ (2 * n + p) := by
        have h1 : |y| ^ (2 * n + p - 1) ≤ R ^ (2 * n + p - 1) := pow_le_pow_left₀ (abs_nonneg _) hyR _
        have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg r₀]
        exact h1.trans (pow_le_pow_right₀ hR1 (Nat.sub_le _ _))
      calc |c n * (2 * n + p : ℝ)| * |y| ^ (2 * n + p - 1)
          ≤ (A * C ^ n / (n ! : ℝ)) * R ^ (2 * n + p) :=
            mul_le_mul (hbound n) hpow (by positivity) (by positivity)
        _ = u n := by
            simp only [u, pow_add, pow_mul, mul_pow]
            ring)
    (by simp [hR]) (hc.summable_mul_pow p 0)
    ⟨by linarith [neg_abs_le r₀], by linarith [le_abs_self r₀]⟩

lemma radialDeriv_iterate_tsum {c : ℕ → ℝ} (hc : IsRapidCoeff c) :
    ∀ (m p : ℕ), 2 * m ≤ p → ∀ r ∈ Ioi (0 : ℝ),
      radialDeriv^[m] (fun u => ∑' n : ℕ, ((c n * u ^ (2 * n + p) : ℝ) : ℂ)) r =
        ∑' n : ℕ, ((c n * (∏ j ∈ Finset.range m, ((2 * n + p : ℝ) - 2 * j)) *
          r ^ (2 * n + (p - 2 * m)) : ℝ) : ℂ) := by
  intro m
  induction m with
  | zero =>
    intro p _ r _
    simp
  | succ m ih =>
    intro p hmp r hr
    rw [Function.iterate_succ_apply']
    have hmp' : 2 * m ≤ p := by omega
    let c' : ℕ → ℝ := fun n => c n * ∏ j ∈ Finset.range m, ((2 * n + p : ℝ) - 2 * j)
    have hc' : IsRapidCoeff c' := hc.mul_prod_sub m p hmp'
    let g : ℝ → ℂ := fun u => ∑' n : ℕ, ((c' n * u ^ (2 * n + (p - 2 * m)) : ℝ) : ℂ)
    have heq : radialDeriv^[m] (fun u => ∑' n : ℕ, ((c n * u ^ (2 * n + p) : ℝ) : ℂ)) =ᶠ[𝓝 r] g := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
      exact ih p hmp' u hu
    change ((r⁻¹ : ℝ) : ℂ) * deriv (radialDeriv^[m] (fun u => ∑' n : ℕ, ((c n * u ^ (2 * n + p) : ℝ) : ℂ))) r = _
    rw [heq.deriv_eq, (hasDerivAt_tsum_even_pow hc' (p - 2 * m) r).deriv, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hexp : 2 * n + (p - 2 * m) - 1 = (2 * n + (p - 2 * (m + 1))) + 1 := by omega
    rw [hexp, pow_succ, ← Complex.ofReal_mul]
    congr 1
    simp only [c']
    rw [Finset.prod_range_succ, Nat.cast_sub hmp']
    push_cast
    field_simp
    ring

lemma isRapidCoeff_planeWave (d : ℕ) (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsRapidCoeff (fun n : ℕ =>
      (-1 : ℝ) ^ n / ((n ! : ℝ) * (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j))) * (‖ξ‖ ^ 2 / 4) ^ n) := by
  refine ⟨1, ‖ξ‖ ^ 2 / 2, zero_le_one, by positivity, fun n => ?_⟩
  have hP : (1 / 2 : ℝ) ^ n ≤ ∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j) := by
    calc (1 / 2 : ℝ) ^ n = ∏ _j ∈ Finset.range n, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j) := by
          refine Finset.prod_le_prod (fun _ _ => by norm_num) fun j _ => ?_
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith [Nat.cast_nonneg (α := ℝ) j]
  have hPpos : 0 < ∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j) :=
    lt_of_lt_of_le (by positivity) hP
  have hfnpos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hfnpos hPpos), abs_of_nonneg (by positivity)]
  rw [one_mul, div_mul_eq_mul_div, one_mul]
  calc (‖ξ‖ ^ 2 / 4) ^ n / ((n ! : ℝ) * ∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j))
      ≤ (‖ξ‖ ^ 2 / 4) ^ n / ((n ! : ℝ) * (1 / 2 : ℝ) ^ n) := by gcongr
    _ = (‖ξ‖ ^ 2 / 2) ^ n / (n ! : ℝ) := by
        rw [div_pow, div_pow, div_pow, one_pow]
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [h4]
        field_simp

lemma prod_odd_zero (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), ((2 * k + 1 : ℝ) - 2 * j) = ((2 * k + 1)‼ : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have hshift : ∏ j ∈ Finset.range (k + 1), ((2 * ((k + 1 : ℕ) : ℝ) + 1) - 2 * ((j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range (k + 1), ((2 * k + 1 : ℝ) - 2 * j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hshift, ih]
    have hdf : (2 * (k + 1) + 1)‼ = (2 * k + 3) * (2 * k + 1)‼ := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.doubleFactorial_add_two]
    rw [hdf]
    push_cast
    ring

lemma odd_coeff_identity (k n : ℕ) :
    1 / ((2 * k + 1)‼ : ℝ) * (∏ j ∈ Finset.range (k + 1), ((2 * n + 2 * k + 1 : ℝ) - 2 * j)) /
        ((n ! : ℝ) * (∏ j ∈ Finset.range n, ((2 * (k + 1) + 1 : ℝ) / 2 + j))) / (4 : ℝ) ^ n =
      1 / ((2 * n)! : ℝ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, div_one]
    rw [prod_odd_zero k]
    have hne : ((2 * k + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    field_simp
  | succ n ih =>
    have hPstep : (∏ j ∈ Finset.range (k + 1), ((2 * ((n + 1 : ℕ) : ℝ) + 2 * k + 1) - 2 * j)) *
        (2 * n + 1 : ℝ) =
        (2 * n + 2 * k + 3 : ℝ) * (∏ j ∈ Finset.range (k + 1), ((2 * n + 2 * k + 1 : ℝ) - 2 * j)) := by
      have hl : ∏ j ∈ Finset.range (k + 1), ((2 * ((n + 1 : ℕ) : ℝ) + 2 * k + 1) - 2 * j) =
          (2 * n + 2 * k + 3 : ℝ) * ∏ j ∈ Finset.range k, ((2 * n + 2 * k + 1 : ℝ) - 2 * j) := by
        rw [Finset.prod_range_succ']
        push_cast
        rw [mul_comm]
        congr 1
        · ring
        · refine Finset.prod_congr rfl fun j _ => by ring
      have hr : ∏ j ∈ Finset.range (k + 1), ((2 * n + 2 * k + 1 : ℝ) - 2 * j) =
          (∏ j ∈ Finset.range k, ((2 * n + 2 * k + 1 : ℝ) - 2 * j)) * (2 * n + 1 : ℝ) := by
        rw [Finset.prod_range_succ]
        congr 1
        ring
      rw [hl, hr]
      ring
    have hQstep : ∏ j ∈ Finset.range (n + 1), ((2 * (k + 1) + 1 : ℝ) / 2 + j) =
        (∏ j ∈ Finset.range n, ((2 * (k + 1) + 1 : ℝ) / 2 + j)) * ((2 * n + 2 * k + 3 : ℝ) / 2) := by
      rw [Finset.prod_range_succ]
      congr 1
      ring
    have hfac : ((2 * (n + 1))! : ℝ) = (2 * n + 2 : ℝ) * (2 * n + 1 : ℝ) * ((2 * n)! : ℝ) := by
      have : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hQstep, Nat.factorial_succ, hfac]
    have hPne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    have hQne : (∏ j ∈ Finset.range n, ((2 * (k + 1) + 1 : ℝ) / 2 + j)) ≠ 0 :=
      (Finset.prod_pos fun j _ => by positivity).ne'
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hdf : ((2 * k + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hmid : (2 * n + 2 * k + 3 : ℝ) ≠ 0 := by positivity
    have hPeq : ∏ j ∈ Finset.range (k + 1), ((2 * ((n + 1 : ℕ) : ℝ) + 2 * k + 1) - 2 * j) =
        (2 * n + 2 * k + 3 : ℝ) * (∏ j ∈ Finset.range (k + 1), ((2 * n + 2 * k + 1 : ℝ) - 2 * j)) /
          (2 * n + 1 : ℝ) := by
      rw [eq_div_iff hPne]; exact hPstep
    rw [hPeq]
    have hih : (∏ j ∈ Finset.range (k + 1), ((2 * n + 2 * k + 1 : ℝ) - 2 * j)) =
        ((2 * k + 1)‼ : ℝ) * (n ! : ℝ) * (∏ j ∈ Finset.range n, ((2 * (k + 1) + 1 : ℝ) / 2 + j)) *
          (4 : ℝ) ^ n / ((2 * n)! : ℝ) := by
      field_simp at ih ⊢
      linarith
    rw [hih]
    push_cast
    field_simp
    ring

lemma prod_even_zero (k : ℕ) :
    ∏ j ∈ Finset.range k, ((2 * k : ℝ) - 2 * j) = (2 : ℝ) ^ k * (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have hshift : ∏ j ∈ Finset.range k, ((2 * ((k + 1 : ℕ) : ℝ)) - 2 * ((j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range k, ((2 * k : ℝ) - 2 * j) := by
      refine Finset.prod_congr rfl fun j _ => by push_cast; ring
    rw [hshift, ih, Nat.factorial_succ]
    push_cast
    ring

lemma even_coeff_identity (k n : ℕ) :
    1 / ((2 : ℝ) ^ k * (k ! : ℝ)) * (∏ j ∈ Finset.range k, ((2 * n + 2 * k : ℝ) - 2 * j)) /
        ((n ! : ℝ) * (∏ j ∈ Finset.range n, ((k + 1 : ℝ) + j))) =
      1 / ((n ! : ℝ) * (n ! : ℝ)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      Finset.range_zero, Finset.prod_empty, mul_one, div_one]
    rw [prod_even_zero k]
    have hne : (2 : ℝ) ^ k * (k ! : ℝ) ≠ 0 := by
      exact mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    field_simp
  | succ n ih =>
    have hQstep : ∏ j ∈ Finset.range (n + 1), ((k + 1 : ℝ) + j) =
        (∏ j ∈ Finset.range n, ((k + 1 : ℝ) + j)) * ((k + 1 : ℝ) + n) := by
      rw [Finset.prod_range_succ]
    have hPstep : (∏ j ∈ Finset.range k, ((2 * ((n + 1 : ℕ) : ℝ) + 2 * k) - 2 * j)) * (2 * n + 2 : ℝ) =
        (2 * n + 2 * k + 2 : ℝ) * (∏ j ∈ Finset.range k, ((2 * n + 2 * k : ℝ) - 2 * j)) := by
      cases k with
      | zero => simp
      | succ k =>
        have hl : ∏ j ∈ Finset.range (k + 1), ((2 * ((n + 1 : ℕ) : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) - 2 * j) =
            (2 * n + 2 * ((k + 1 : ℕ) : ℝ) + 2) *
              ∏ j ∈ Finset.range k, ((2 * n + 2 * ((k + 1 : ℕ) : ℝ)) - 2 * j) := by
          rw [Finset.prod_range_succ']
          push_cast
          rw [mul_comm]
          congr 1
          · ring
          · refine Finset.prod_congr rfl fun j _ => by ring
        have hr : ∏ j ∈ Finset.range (k + 1), ((2 * n + 2 * ((k + 1 : ℕ) : ℝ)) - 2 * j) =
            (∏ j ∈ Finset.range k, ((2 * n + 2 * ((k + 1 : ℕ) : ℝ)) - 2 * j)) * (2 * n + 2 : ℝ) := by
          rw [Finset.prod_range_succ]
          push_cast
          congr 1
          ring
        rw [hl, hr]
        ring
    rw [hQstep, Nat.factorial_succ]
    have hPne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
    have hQne : (∏ j ∈ Finset.range n, ((k + 1 : ℝ) + j)) ≠ 0 :=
      (Finset.prod_pos fun j _ => by positivity).ne'
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hPeq : ∏ j ∈ Finset.range k, ((2 * ((n + 1 : ℕ) : ℝ) + 2 * k) - 2 * j) =
        (2 * n + 2 * k + 2 : ℝ) * (∏ j ∈ Finset.range k, ((2 * n + 2 * k : ℝ) - 2 * j)) /
          (2 * n + 2 : ℝ) := by
      rw [eq_div_iff hPne]; exact hPstep
    rw [hPeq]
    have hih : ∏ j ∈ Finset.range k, ((2 * n + 2 * k : ℝ) - 2 * j) =
        (2 : ℝ) ^ k * (k ! : ℝ) * (∏ j ∈ Finset.range n, ((k + 1 : ℝ) + j)) / (n ! : ℝ) := by
      field_simp at ih ⊢
      linarith
    rw [hih]
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hkn1 : (k : ℝ) + 1 + n ≠ 0 := by positivity
    field_simp
    ring

lemma oddRadialOp_planeWave {d : ℕ} (hd : d % 2 = 1) (ξ : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    oddRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) r =
      ((Real.cos (r * ‖ξ‖) : ℝ) : ℂ) := by
  have hdpos : 0 < d := by omega
  let c : ℕ → ℝ := fun n =>
    (-1 : ℝ) ^ n / ((n ! : ℝ) * (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j))) * (‖ξ‖ ^ 2 / 4) ^ n
  have hc : IsRapidCoeff c := isRapidCoeff_planeWave d hdpos ξ
  unfold oddRadialOp
  cases hdiv : d / 2 with
  | zero =>
    dsimp only
    have hd1 : d = 1 := by omega
    have hd1r : (d : ℝ) = 1 := by exact_mod_cast hd1
    rw [sphereAvg_planeWave hdpos ξ r, Real.cos_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    congr 1
    rw [hd1r, prod_half_add_eq_factorial n]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_pow, div_pow, ← pow_mul]
    field_simp
  | succ k =>
    dsimp only
    have hdeq : d = 2 * (k + 1) + 1 := by omega
    have hdeqr : (d : ℝ) = 2 * (k + 1 : ℝ) + 1 := by exact_mod_cast hdeq
    have hfun : (fun u => ((u ^ (2 * k + 1) : ℝ) : ℂ) *
        sphereAvg d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) u) =
        fun u => ∑' n : ℕ, ((c n * u ^ (2 * n + (2 * k + 1)) : ℝ) : ℂ) := by
      ext u
      rw [sphereAvg_planeWave hdpos ξ u, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [← Complex.ofReal_mul]
      congr 1
      simp only [c, pow_add]
      ring
    rw [hfun]
    let c' : ℕ → ℝ := fun n => c n * ∏ j ∈ Finset.range k, ((2 * n + ((2 * k + 1 : ℕ) : ℝ)) - 2 * j)
    have hc' : IsRapidCoeff c' := hc.mul_prod_sub k (2 * k + 1) (by omega)
    let g : ℝ → ℂ := fun u => ∑' n : ℕ, ((c' n * u ^ (2 * n + 1) : ℝ) : ℂ)
    have heq : radialDeriv^[k] (fun u => ∑' n : ℕ, ((c n * u ^ (2 * n + (2 * k + 1)) : ℝ) : ℂ)) =ᶠ[𝓝 r] g := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
      have hrad := radialDeriv_iterate_tsum hc k (2 * k + 1) (by omega) u hu
      have hsub : 2 * k + 1 - 2 * k = 1 := by omega
      simpa [g, c', hsub] using hrad
    rw [heq.deriv_eq, (hasDerivAt_tsum_even_pow hc' 1 r).deriv, ← tsum_mul_left,
      Real.cos_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [← Complex.ofReal_mul]
    congr 1
    have hsub : 2 * n + 1 - 1 = 2 * n := by omega
    rw [hsub]
    simp only [c', c]
    have hprod : (∏ j ∈ Finset.range k, ((2 * n + ((2 * k + 1 : ℕ) : ℝ)) - 2 * j)) * (2 * n + 1 : ℝ) =
        ∏ j ∈ Finset.range (k + 1), ((2 * n + 2 * k + 1 : ℝ) - 2 * j) := by
      rw [Finset.prod_range_succ]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => by push_cast; ring
      · ring
    have hid := odd_coeff_identity k n
    rw [hdeqr]
    have hpow : (‖ξ‖ ^ 2 / 4) ^ n = ‖ξ‖ ^ (2 * n) / (4 : ℝ) ^ n := by rw [div_pow, ← pow_mul]
    rw [hpow, mul_pow, Nat.cast_one]
    calc 1 / ((2 * k + 1)‼ : ℝ) *
          ((-1 : ℝ) ^ n / ((n ! : ℝ) * ∏ j ∈ Finset.range n, ((2 * (k + 1) + 1 : ℝ) / 2 + j)) *
              (‖ξ‖ ^ (2 * n) / (4 : ℝ) ^ n) *
            (∏ j ∈ Finset.range k, ((2 * n + ((2 * k + 1 : ℕ) : ℝ)) - 2 * j)) * (2 * n + 1 : ℝ) * r ^ (2 * n))
        = (-1 : ℝ) ^ n * (r ^ (2 * n) * ‖ξ‖ ^ (2 * n)) *
            (1 / ((2 * k + 1)‼ : ℝ) *
              ((∏ j ∈ Finset.range k, ((2 * n + ((2 * k + 1 : ℕ) : ℝ)) - 2 * j)) * (2 * n + 1 : ℝ)) /
              ((n ! : ℝ) * ∏ j ∈ Finset.range n, ((2 * (k + 1) + 1 : ℝ) / 2 + j)) / (4 : ℝ) ^ n) := by ring
      _ = (-1 : ℝ) ^ n * (r ^ (2 * n) * ‖ξ‖ ^ (2 * n)) * (1 / ((2 * n)! : ℝ)) := by
          rw [hprod, hid]
      _ = (-1 : ℝ) ^ n * (r ^ (2 * n) * ‖ξ‖ ^ (2 * n)) / ((2 * n)! : ℝ) := by ring

lemma evenRadialOp_planeWave {d : ℕ} (hd0 : 0 < d) (hd : d % 2 = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    evenRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) r =
      ((besselJ 0 (r * ‖ξ‖) : ℝ) : ℂ) := by
  set k := d / 2 - 1
  have hdeq : d = 2 * (k + 1) := by omega
  let c : ℕ → ℝ := fun n =>
    (-1 : ℝ) ^ n / ((n ! : ℝ) * (∏ j ∈ Finset.range n, ((d : ℝ) / 2 + j))) * (‖ξ‖ ^ 2 / 4) ^ n
  have hc : IsRapidCoeff c := isRapidCoeff_planeWave d hd0 ξ
  unfold evenRadialOp
  change ((1 / ((2 : ℝ) ^ k * (k ! : ℝ)) : ℝ) : ℂ) *
      radialDeriv^[k] (fun u => ((u ^ (2 * k) : ℝ) : ℂ) *
        sphereAvg d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) u) r = _
  have hfun : (fun u => ((u ^ (2 * k) : ℝ) : ℂ) *
      sphereAvg d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) u) =
      fun u => ∑' n : ℕ, ((c n * u ^ (2 * n + 2 * k) : ℝ) : ℂ) := by
    ext u
    rw [sphereAvg_planeWave hd0 ξ u, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [c, pow_add]
    ring
  rw [hfun, radialDeriv_iterate_tsum hc k (2 * k) le_rfl r hr, ← tsum_mul_left]
  unfold besselJ
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [← Complex.ofReal_mul]
  congr 1
  have hsub : 2 * k - 2 * k = 0 := Nat.sub_self _
  rw [hsub, add_zero, add_zero]
  simp only [c]
  have hd2 : (d : ℝ) / 2 = (k + 1 : ℝ) := by
    have hdeqr : (d : ℝ) = 2 * ((k : ℝ) + 1) := by exact_mod_cast hdeq
    linarith
  rw [hd2]
  have hid := even_coeff_identity k n
  have hpow : (r * ‖ξ‖ / 2) ^ (2 * n) = (‖ξ‖ ^ 2 / 4) ^ n * r ^ (2 * n) := by
    rw [pow_mul (r * ‖ξ‖ / 2) 2 n, pow_mul r 2 n, ← mul_pow]
    congr 1
    ring
  rw [hpow]
  have hcast2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
  simp_rw [hcast2k]
  calc 1 / ((2 : ℝ) ^ k * (k ! : ℝ)) *
        ((-1 : ℝ) ^ n / ((n ! : ℝ) * ∏ j ∈ Finset.range n, ((k + 1 : ℝ) + j)) *
          (‖ξ‖ ^ 2 / 4) ^ n * (∏ j ∈ Finset.range k, ((2 * n + 2 * k : ℝ) - 2 * j)) * r ^ (2 * n))
      = (-1 : ℝ) ^ n * ((‖ξ‖ ^ 2 / 4) ^ n * r ^ (2 * n)) *
          (1 / ((2 : ℝ) ^ k * (k ! : ℝ)) * (∏ j ∈ Finset.range k, ((2 * n + 2 * k : ℝ) - 2 * j)) /
            ((n ! : ℝ) * ∏ j ∈ Finset.range n, ((k + 1 : ℝ) + j))) := by ring
    _ = (-1 : ℝ) ^ n * ((‖ξ‖ ^ 2 / 4) ^ n * r ^ (2 * n)) * (1 / ((n ! : ℝ) * (n ! : ℝ))) := by
        rw [hid]
    _ = (-1 : ℝ) ^ n / ((n ! : ℝ) * (n ! : ℝ)) * ((‖ξ‖ ^ 2 / 4) ^ n * r ^ (2 * n)) := by ring

lemma hasDerivAt_besselJ0_mul (ρ r : ℝ) :
    HasDerivAt (fun u : ℝ => ((besselJ 0 (u * ρ) : ℝ) : ℂ))
      (((-(ρ * besselJ 1 (r * ρ)) : ℝ) : ℂ)) r := by
  let c : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / ((n ! : ℝ) * (n ! : ℝ)) * (ρ / 2) ^ (2 * n)
  have hc : IsRapidCoeff c := by
    refine ⟨1, ρ ^ 2 / 4, zero_le_one, by positivity, fun n => ?_⟩
    have hfn : (1 : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hfnpos : (0 : ℝ) < (n ! : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hfnpos hfnpos),
      abs_pow, pow_mul, sq_abs, div_pow, one_mul]
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4, div_mul_eq_mul_div, one_mul]
    calc (ρ ^ 2 / 4) ^ n / ((n ! : ℝ) * (n ! : ℝ))
        ≤ (ρ ^ 2 / 4) ^ n / ((n ! : ℝ) * 1) := by gcongr
      _ = (ρ ^ 2 / 4) ^ n / (n ! : ℝ) := by ring
  have hfun : (fun u : ℝ => ((besselJ 0 (u * ρ) : ℝ) : ℂ)) =
      fun u => ∑' n : ℕ, ((c n * u ^ (2 * n + 0) : ℝ) : ℂ) := by
    ext u
    unfold besselJ
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    congr 1
    simp only [c, add_zero]
    rw [mul_div_right_comm, mul_pow]
    ring
  rw [hfun]
  have hd := hasDerivAt_tsum_even_pow hc 0 r
  convert hd using 1
  unfold besselJ
  rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_neg]
  have hsumm : Summable (fun n : ℕ => ((c n * (2 * n + ((0 : ℕ) : ℝ)) * r ^ (2 * n + 0 - 1) : ℝ) : ℂ)) := by
    have h0n := ((hc.mul_linear 0).summable_mul_pow 0 (max |r| 1)).norm
    refine Summable.of_norm_bounded h0n fun n => ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, Nat.cast_zero, add_zero]
    gcongr
    have hr1 : |r| ≤ max |r| 1 := le_max_left _ _
    have hm1 : 1 ≤ max |r| 1 := le_max_right _ _
    have hm0 : 0 ≤ max |r| 1 := le_trans zero_le_one hm1
    rw [abs_of_nonneg hm0]
    exact (pow_le_pow_left₀ (abs_nonneg _) hr1 _).trans (pow_le_pow_right₀ hm1 (Nat.sub_le _ _))
  rw [hsumm.tsum_eq_zero_add]
  simp only [mul_zero, Nat.cast_zero, add_zero, zero_mul, Complex.ofReal_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
  congr 1
  simp only [c]
  have hexp : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have hexp2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  have hpow : (r * ρ / 2) ^ (2 * n + 1) = (ρ / 2) ^ (2 * n + 1) * r ^ (2 * n + 1) := by
    rw [show r * ρ / 2 = (ρ / 2) * r by ring, mul_pow]
  rw [hexp, hexp2, hpow, pow_succ (-1 : ℝ), Nat.factorial_succ,
    pow_succ (ρ / 2) (2 * n + 1)]
  push_cast
  have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma deriv_evenRadialOp_planeWave {d : ℕ} (hd0 : 0 < d) (hd : d % 2 = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    deriv (evenRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I))) r =
      ((-(‖ξ‖ * besselJ 1 (r * ‖ξ‖)) : ℝ) : ℂ) := by
  have heq : evenRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) =ᶠ[𝓝 r]
      fun u => ((besselJ 0 (u * ‖ξ‖) : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu
    exact evenRadialOp_planeWave hd0 hd ξ hu
  rw [heq.deriv_eq, (hasDerivAt_besselJ0_mul ‖ξ‖ r).deriv]

/-! Section 4: Trigonometric-Bessel integrals and main theorem -/

lemma tsum_prod_eq_tsum_range {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    ∑' p : ℕ × ℕ, f p = ∑' m : ℕ, ∑ j ∈ Finset.range (m + 1), f (j, m - j) := by
  let e : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ :=
    { toFun := fun x => (x.2.1, x.1 - x.2.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
      left_inv := fun ⟨m, ⟨j, hj⟩⟩ => by
        have hm : j + (m - j) = m := by omega
        refine Sigma.ext hm ?_
        dsimp only
        exact (Fin.heq_ext_iff (by omega)).mpr rfl
      right_inv := fun ⟨j, k⟩ => by
        ext
        · dsimp only
        · dsimp only; omega }
  rw [← e.tsum_eq f]
  have hsig := Summable.tsum_sigma' (f := fun x : (m : ℕ) × Fin (m + 1) => f (e x))
    (fun m => (hasSum_fintype _).summable) (e.summable_iff.mpr hf)
  rw [hsig]
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j, m - j)) (m + 1)]

lemma integral_cos_pow_mul_sin_pow (j k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * k + 1) =
      ((2 * j)! : ℝ) * (k ! : ℝ) * (4 : ℝ) ^ k * ((j + k)! : ℝ) /
        ((j ! : ℝ) * ((2 * j + 2 * k + 1)! : ℝ)) := by
  induction k with
  | zero =>
    have hftc : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j) * Real.sin θ =
        (-(Real.cos (Real.pi / 2) ^ (2 * j + 1) / (2 * j + 1 : ℝ))) -
          (-(Real.cos 0 ^ (2 * j + 1) / (2 * j + 1 : ℝ))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ => -(Real.cos θ ^ (2 * j + 1) / (2 * j + 1 : ℝ)))
        (fun θ _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      have h1 : HasDerivAt (fun θ => Real.cos θ ^ (2 * j + 1))
          (((2 * j + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * j) * (-Real.sin θ)) θ := by
        have h := (hasDerivAt_pow (2 * j + 1) (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
        exact h.congr_deriv (by simp)
      have h2 : HasDerivAt (fun θ => -(Real.cos θ ^ (2 * j + 1) / (2 * j + 1 : ℝ)))
          (-(((2 * j + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * j) * (-Real.sin θ) / (2 * j + 1 : ℝ))) θ := by
        have h := (h1.div_const (2 * j + 1 : ℝ)).const_mul (-1 : ℝ)
        simpa using h
      refine h2.congr_deriv ?_
      have hne : (2 * j + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    simp only [mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, add_zero] at hftc ⊢
    rw [hftc, Real.cos_pi_div_two, Real.cos_zero, zero_pow (by omega), one_pow]
    have hfac : ((2 * j + 1)! : ℝ) = (2 * j + 1 : ℝ) * ((2 * j)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h2j : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2j1 : (2 * j + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  | succ k ih =>
    let F : ℝ → ℝ := fun θ => -(Real.cos θ ^ (2 * j + 1) * Real.sin θ ^ (2 * k + 2))
    let F' : ℝ → ℝ := fun θ =>
      (2 * j + 2 * k + 3 : ℝ) * (Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * (k + 1) + 1)) -
        (2 * k + 2 : ℝ) * (Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * k + 1))
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt F (F' θ) θ := by
      intro θ _
      have hc : HasDerivAt (fun θ => Real.cos θ ^ (2 * j + 1))
          (((2 * j + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * j) * (-Real.sin θ)) θ := by
        have h := (hasDerivAt_pow (2 * j + 1) (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
        exact h.congr_deriv (by simp)
      have hs : HasDerivAt (fun θ => Real.sin θ ^ (2 * k + 2))
          (((2 * k + 2 : ℕ) : ℝ) * Real.sin θ ^ (2 * k + 1) * Real.cos θ) θ := by
        have h := (hasDerivAt_pow (2 * k + 2) (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
        exact h.congr_deriv (by simp)
      have hmul : HasDerivAt F
          (-((((2 * j + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * j) * (-Real.sin θ)) * Real.sin θ ^ (2 * k + 2) +
            Real.cos θ ^ (2 * j + 1) * (((2 * k + 2 : ℕ) : ℝ) * Real.sin θ ^ (2 * k + 1) * Real.cos θ))) θ := by
        have h := (hc.mul hs).const_mul (-1 : ℝ)
        simpa [F] using h
      refine hmul.congr_deriv ?_
      dsimp only [F']
      have hpy : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hexp1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hexp2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [hexp1, hexp2, pow_add (Real.sin θ) (2 * k + 1) 2, pow_succ (Real.sin θ) (2 * k + 1),
        pow_succ (Real.cos θ) (2 * j)]
      push_cast
      linear_combination -(2 * (k : ℝ) + 2) * Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * k + 1) * hpy
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by dsimp [F']; fun_prop : Continuous F').intervalIntegrable _ _)
    have hF0 : F 0 = 0 := by simp [F]
    have hFpi : F (Real.pi / 2) = 0 := by simp [F, Real.cos_pi_div_two]
    rw [hFpi, hF0, sub_zero] at hftc
    have hsub : ∫ θ in (0 : ℝ)..(Real.pi / 2), F' θ =
        (2 * j + 2 * k + 3 : ℝ) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * (k + 1) + 1)) -
          (2 * k + 2 : ℝ) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * k + 1)) := by
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hrec : (2 * j + 2 * k + 3 : ℝ) *
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * (k + 1) + 1)) =
        (2 * k + 2 : ℝ) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j) * Real.sin θ ^ (2 * k + 1)) := by
      linarith
    rw [ih] at hrec
    have hfac1 : ((2 * j + 2 * (k + 1) + 1)! : ℝ) =
        (2 * j + 2 * k + 3 : ℝ) * (2 * j + 2 * k + 2 : ℝ) * ((2 * j + 2 * k + 1)! : ℝ) := by
      have : 2 * j + 2 * (k + 1) + 1 = (2 * j + 2 * k + 1) + 2 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : ((j + (k + 1))! : ℝ) = (j + k + 1 : ℝ) * ((j + k)! : ℝ) := by
      have : j + (k + 1) = (j + k) + 1 := by omega
      rw [this, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac1, hfac2, Nat.factorial_succ k, pow_succ 4 k]
    push_cast
    have h1 : (2 * j + 2 * k + 3 : ℝ) ≠ 0 := by positivity
    have h2 : (2 * j + 2 * k + 2 : ℝ) ≠ 0 := by positivity
    have h3 : ((2 * j + 2 * k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp at hrec ⊢
    linarith

lemma summable_besselJ_term (n : ℕ) (z : ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k / ((k ! : ℝ) * ((k + n)! : ℝ)) * (z / 2) ^ (2 * k + n)) := by
  have hdom : Summable (fun k : ℕ => |z / 2| ^ n * (((z / 2) ^ 2) ^ k / (k ! : ℝ))) :=
    (Real.summable_pow_div_factorial _).mul_left _
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos _))),
    abs_pow, pow_add, pow_mul, sq_abs]
  have hkn : (1 : ℝ) ≤ ((k + n)! : ℝ) := by exact_mod_cast Nat.factorial_pos (k + n)
  have hfk : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc 1 / ((k ! : ℝ) * ((k + n)! : ℝ)) * (((z / 2) ^ 2) ^ k * |z / 2| ^ n)
      ≤ 1 / ((k ! : ℝ) * 1) * (((z / 2) ^ 2) ^ k * |z / 2| ^ n) := by gcongr
    _ = |z / 2| ^ n * (((z / 2) ^ 2) ^ k / (k ! : ℝ)) := by ring

lemma integral_cos_besselJ0_sin (a b : ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (a * Real.cos θ) * besselJ 0 (b * Real.sin θ) * Real.sin θ =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (a ^ 2 + b ^ 2) ^ m / ((2 * m + 1)! : ℝ) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi]
  let F : ℕ × ℕ → ℝ → ℝ := fun p θ =>
    ((-1 : ℝ) ^ p.1 * (a * Real.cos θ) ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
      ((-1 : ℝ) ^ p.2 / ((p.2 ! : ℝ) * (p.2 ! : ℝ)) * (b * Real.sin θ / 2) ^ (2 * p.2)) * Real.sin θ
  have hpt : ∀ θ : ℝ, Real.cos (a * Real.cos θ) * besselJ 0 (b * Real.sin θ) * Real.sin θ =
      ∑' p : ℕ × ℕ, F p θ := by
    intro θ
    rw [Real.cos_eq_tsum, besselJ]
    have hs1 : Summable (fun j : ℕ => (-1 : ℝ) ^ j * (a * Real.cos θ) ^ (2 * j) / ((2 * j)! : ℝ)) := by
      refine Summable.of_norm_bounded (g := fun j => |a * Real.cos θ| ^ (2 * j) / ((2 * j)! : ℝ))
        ((Real.summable_pow_div_factorial |a * Real.cos θ|).comp_injective (fun _ _ h => by omega)) fun j => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, Nat.abs_cast]
    have hs2 := summable_besselJ_term 0 (b * Real.sin θ)
    have hprod : Summable (fun p : ℕ × ℕ =>
        ((-1 : ℝ) ^ p.1 * (a * Real.cos θ) ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
          ((-1 : ℝ) ^ p.2 / ((p.2 ! : ℝ) * ((p.2 + 0)! : ℝ)) * (b * Real.sin θ / 2) ^ (2 * p.2 + 0))) := by
      have h := hs1.norm.mul_of_nonneg hs2.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact Summable.of_norm (h.congr fun p => (norm_mul _ _).symm)
    rw [hs1.tsum_mul_tsum hs2 hprod, ← tsum_mul_right]
    refine tsum_congr fun p => ?_
    simp [F]
  simp_rw [hpt]
  have hF_bound : ∀ (p : ℕ × ℕ) (θ : ℝ), ‖F p θ‖ ≤
      (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) * ((|b| / 2) ^ (2 * p.2) / ((p.2 ! : ℝ) * (p.2 ! : ℝ))) := by
    intro p θ
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, h2]
    have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    calc (|a| * |Real.cos θ|) ^ (2 * p.1) / ((2 * p.1)! : ℝ) *
          (1 / ((p.2 ! : ℝ) * (p.2 ! : ℝ)) * (|b| * |Real.sin θ| / 2) ^ (2 * p.2)) * |Real.sin θ|
        ≤ (|a| * 1) ^ (2 * p.1) / ((2 * p.1)! : ℝ) *
          (1 / ((p.2 ! : ℝ) * (p.2 ! : ℝ)) * (|b| * 1 / 2) ^ (2 * p.2)) * 1 := by gcongr
      _ = (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
          ((|b| / 2) ^ (2 * p.2) / ((p.2 ! : ℝ) * (p.2 ! : ℝ))) := by ring
  have hB1 : Summable (fun j : ℕ => |a| ^ (2 * j) / ((2 * j)! : ℝ)) :=
    (Real.summable_pow_div_factorial |a|).comp_injective (fun _ _ h => by omega)
  have hB2 : Summable (fun k : ℕ => (|b| / 2) ^ (2 * k) / ((k ! : ℝ) * (k ! : ℝ))) := by
    have h := Real.summable_pow_div_factorial ((|b| / 2) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h
    have hfk : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hfk0 : (0 : ℝ) < (k ! : ℝ) := by positivity
    rw [pow_mul]
    calc ((|b| / 2) ^ 2) ^ k / ((k ! : ℝ) * (k ! : ℝ))
        ≤ ((|b| / 2) ^ 2) ^ k / ((k ! : ℝ) * 1) := by gcongr
      _ = ((|b| / 2) ^ 2) ^ k / (k ! : ℝ) := by ring
  have hBprod : Summable (fun p : ℕ × ℕ =>
      (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) * ((|b| / 2) ^ (2 * p.2) / ((p.2 ! : ℝ) * (p.2 ! : ℝ)))) :=
    hB1.mul_of_nonneg hB2 (fun _ => by positivity) (fun _ => by positivity)
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Ioc 0 (Real.pi / 2))) := by
    intro p
    have hc : Continuous (F p) := by dsimp [F]; fun_prop
    exact hc.integrableOn_Ioc
  have hF_sum : Summable (fun p : ℕ × ℕ => ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖F p θ‖) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_)
      (hBprod.mul_left (Real.pi / 2))
    calc ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖F p θ‖
        ≤ ∫ _θ in Ioc (0 : ℝ) (Real.pi / 2),
            (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) * ((|b| / 2) ^ (2 * p.2) / ((p.2 ! : ℝ) * (p.2 ! : ℝ))) :=
          integral_mono (hF_int p).norm (integrable_const _) (hF_bound p)
      _ = (Real.pi / 2) * ((|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
            ((|b| / 2) ^ (2 * p.2) / ((p.2 ! : ℝ) * (p.2 ! : ℝ)))) := by
          simp [integral_const, Real.volume_real_Ioc_of_le hpi]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ p : ℕ × ℕ, ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), F p θ =
      (-1 : ℝ) ^ (p.1 + p.2) * ((p.1 + p.2)! : ℝ) /
        ((p.1 ! : ℝ) * (p.2 ! : ℝ) * ((2 * (p.1 + p.2) + 1)! : ℝ)) *
        (a ^ 2) ^ p.1 * (b ^ 2) ^ p.2 := by
    intro p
    rw [← intervalIntegral.integral_of_le hpi]
    have hfactor : (fun θ => F p θ) = fun θ =>
        (((-1 : ℝ) ^ p.1 * a ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
          ((-1 : ℝ) ^ p.2 / ((p.2 ! : ℝ) * (p.2 ! : ℝ)) * (b / 2) ^ (2 * p.2))) *
          (Real.cos θ ^ (2 * p.1) * Real.sin θ ^ (2 * p.2 + 1)) := by
      ext θ
      simp only [F, mul_pow, mul_div_right_comm, pow_succ]
      ring
    rw [hfactor, intervalIntegral.integral_const_mul, integral_cos_pow_mul_sin_pow p.1 p.2]
    have h2j : ((2 * p.1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfj : (p.1 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : (p.2 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2jk : ((2 * p.1 + 2 * p.2 + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have heq : 2 * (p.1 + p.2) + 1 = 2 * p.1 + 2 * p.2 + 1 := by omega
    have hbpow : (b / 2) ^ (2 * p.2) * (4 : ℝ) ^ p.2 = (b ^ 2) ^ p.2 := by
      rw [pow_mul, div_pow, ← mul_pow]
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4, div_mul_cancel₀ _ (by norm_num)]
    rw [heq, pow_add (-1 : ℝ), pow_mul a 2]
    calc ((-1 : ℝ) ^ p.1 * (a ^ 2) ^ p.1 / ((2 * p.1)! : ℝ) *
            ((-1 : ℝ) ^ p.2 / ((p.2 ! : ℝ) * (p.2 ! : ℝ)) * (b / 2) ^ (2 * p.2))) *
          (((2 * p.1)! : ℝ) * (p.2 ! : ℝ) * (4 : ℝ) ^ p.2 * ((p.1 + p.2)! : ℝ) /
            ((p.1 ! : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ)))
        = (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2 * ((p.1 + p.2)! : ℝ) /
            ((p.1 ! : ℝ) * (p.2 ! : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ)) *
            (a ^ 2) ^ p.1 * ((b / 2) ^ (2 * p.2) * (4 : ℝ) ^ p.2) := by
          field_simp
      _ = (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2 * ((p.1 + p.2)! : ℝ) /
            ((p.1 ! : ℝ) * (p.2 ! : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ)) *
            (a ^ 2) ^ p.1 * (b ^ 2) ^ p.2 := by rw [hbpow]
  simp_rw [hterm]
  have hsum_terms : Summable (fun p : ℕ × ℕ =>
      (-1 : ℝ) ^ (p.1 + p.2) * ((p.1 + p.2)! : ℝ) /
        ((p.1 ! : ℝ) * (p.2 ! : ℝ) * ((2 * (p.1 + p.2) + 1)! : ℝ)) *
        (a ^ 2) ^ p.1 * (b ^ 2) ^ p.2) := by
    refine Summable.of_norm_bounded (g := fun p => ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖F p θ‖) hF_sum fun p => ?_
    rw [← hterm p]
    exact norm_integral_le_integral_norm _
  rw [tsum_prod_eq_tsum_range hsum_terms]
  refine tsum_congr fun m => ?_
  rw [add_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hadd : j + (m - j) = m := Nat.add_sub_of_le hjm
  dsimp only
  rw [hadd, Nat.choose_eq_factorial_div_factorial hjm]
  have hcast : ((m ! / (j ! * (m - j)!) : ℕ) : ℝ) = (m ! : ℝ) / ((j ! : ℝ) * ((m - j)! : ℝ)) := by
    rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hjm)
      (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))]
    push_cast; rfl
  rw [hcast]
  have hfj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfmj : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m1 : ((2 * m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

lemma integral_cos_besselJ1 (a b : ℝ) :
    Real.cos a - b * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (a * Real.cos θ) * besselJ 1 (b * Real.sin θ) =
      Real.cos √(a ^ 2 + b ^ 2) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  rw [intervalIntegral.integral_of_le hpi]
  let F : ℕ × ℕ → ℝ → ℝ := fun p θ =>
    ((-1 : ℝ) ^ p.1 * (a * Real.cos θ) ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
      ((-1 : ℝ) ^ p.2 / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ)) * (b * Real.sin θ / 2) ^ (2 * p.2 + 1))
  have hpt : ∀ θ : ℝ, Real.cos (a * Real.cos θ) * besselJ 1 (b * Real.sin θ) =
      ∑' p : ℕ × ℕ, F p θ := by
    intro θ
    rw [Real.cos_eq_tsum, besselJ]
    have hs1 : Summable (fun j : ℕ => (-1 : ℝ) ^ j * (a * Real.cos θ) ^ (2 * j) / ((2 * j)! : ℝ)) := by
      refine Summable.of_norm_bounded (g := fun j => |a * Real.cos θ| ^ (2 * j) / ((2 * j)! : ℝ))
        ((Real.summable_pow_div_factorial |a * Real.cos θ|).comp_injective (fun _ _ h => by omega)) fun j => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, Nat.abs_cast]
    have hs2 := summable_besselJ_term 1 (b * Real.sin θ)
    have hprod : Summable (fun p : ℕ × ℕ => F p θ) := by
      have h := hs1.norm.mul_of_nonneg hs2.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      exact Summable.of_norm (h.congr fun p => (norm_mul _ _).symm)
    exact hs1.tsum_mul_tsum hs2 hprod
  simp_rw [hpt]
  have hF_bound : ∀ (p : ℕ × ℕ) (θ : ℝ), ‖F p θ‖ ≤
      (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) * ((|b| / 2) ^ (2 * p.2 + 1) / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ))) := by
    intro p θ
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, h2]
    have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    calc (|a| * |Real.cos θ|) ^ (2 * p.1) / ((2 * p.1)! : ℝ) *
          (1 / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ)) * (|b| * |Real.sin θ| / 2) ^ (2 * p.2 + 1))
        ≤ (|a| * 1) ^ (2 * p.1) / ((2 * p.1)! : ℝ) *
          (1 / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ)) * (|b| * 1 / 2) ^ (2 * p.2 + 1)) := by gcongr
      _ = (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
          ((|b| / 2) ^ (2 * p.2 + 1) / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ))) := by ring
  have hB1 : Summable (fun j : ℕ => |a| ^ (2 * j) / ((2 * j)! : ℝ)) :=
    (Real.summable_pow_div_factorial |a|).comp_injective (fun _ _ h => by omega)
  have hB2 : Summable (fun k : ℕ => (|b| / 2) ^ (2 * k + 1) / ((k ! : ℝ) * ((k + 1)! : ℝ))) := by
    have h := (Real.summable_pow_div_factorial ((|b| / 2) ^ 2)).mul_left (|b| / 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) h
    have hfk : (1 : ℝ) ≤ ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    have hfk0 : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [pow_succ, pow_mul]
    calc ((|b| / 2) ^ 2) ^ k * (|b| / 2) / ((k ! : ℝ) * ((k + 1)! : ℝ))
        ≤ ((|b| / 2) ^ 2) ^ k * (|b| / 2) / ((k ! : ℝ) * 1) := by gcongr
      _ = (|b| / 2) * (((|b| / 2) ^ 2) ^ k / (k ! : ℝ)) := by ring
  have hBprod : Summable (fun p : ℕ × ℕ =>
      (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) * ((|b| / 2) ^ (2 * p.2 + 1) / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ)))) :=
    hB1.mul_of_nonneg hB2 (fun _ => by positivity) (fun _ => by positivity)
  have hF_int : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Ioc 0 (Real.pi / 2))) := by
    intro p
    have hc : Continuous (F p) := by dsimp [F]; fun_prop
    exact hc.integrableOn_Ioc
  have hF_sum : Summable (fun p : ℕ × ℕ => ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖F p θ‖) := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) (fun p => ?_)
      (hBprod.mul_left (Real.pi / 2))
    calc ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖F p θ‖
        ≤ ∫ _θ in Ioc (0 : ℝ) (Real.pi / 2),
            (|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) * ((|b| / 2) ^ (2 * p.2 + 1) / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ))) :=
          integral_mono (hF_int p).norm (integrable_const _) (hF_bound p)
      _ = (Real.pi / 2) * ((|a| ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
            ((|b| / 2) ^ (2 * p.2 + 1) / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ)))) := by
          simp [integral_const, Real.volume_real_Ioc_of_le hpi]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  have hterm : ∀ p : ℕ × ℕ, b * ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), F p θ =
      -((-1 : ℝ) ^ (p.1 + p.2 + 1) * ((p.1 + p.2 + 1)! : ℝ) /
        ((p.1 ! : ℝ) * ((p.2 + 1)! : ℝ) * ((2 * (p.1 + p.2 + 1))! : ℝ)) *
        (a ^ 2) ^ p.1 * (b ^ 2) ^ (p.2 + 1)) := by
    intro p
    rw [← intervalIntegral.integral_of_le hpi]
    have hfactor : (fun θ => F p θ) = fun θ =>
        (((-1 : ℝ) ^ p.1 * a ^ (2 * p.1) / ((2 * p.1)! : ℝ)) *
          ((-1 : ℝ) ^ p.2 / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ)) * (b / 2) ^ (2 * p.2 + 1))) *
          (Real.cos θ ^ (2 * p.1) * Real.sin θ ^ (2 * p.2 + 1)) := by
      ext θ
      simp only [F, mul_pow, mul_div_right_comm]
      ring
    rw [hfactor, intervalIntegral.integral_const_mul, integral_cos_pow_mul_sin_pow p.1 p.2]
    have h2j : ((2 * p.1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfj : (p.1 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk : (p.2 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk1 : ((p.2 + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2jk : ((2 * p.1 + 2 * p.2 + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac1 : ((2 * (p.1 + p.2 + 1))! : ℝ) =
        (2 * (p.1 + p.2 + 1) : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ) := by
      have : 2 * (p.1 + p.2 + 1) = (2 * p.1 + 2 * p.2 + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((p.1 + p.2 + 1)! : ℝ) = (p.1 + p.2 + 1 : ℝ) * ((p.1 + p.2)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hbpow : b * (b / 2) ^ (2 * p.2 + 1) * (4 : ℝ) ^ p.2 = (b ^ 2) ^ (p.2 + 1) / 2 := by
      rw [pow_succ (b / 2), pow_mul (b / 2) 2, pow_succ (b ^ 2), div_pow]
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4]
      have hcancel : (b ^ 2 / 4) ^ p.2 * (4 : ℝ) ^ p.2 = (b ^ 2) ^ p.2 := by
        rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
      calc b * ((b ^ 2 / 4) ^ p.2 * (b / 2)) * (4 : ℝ) ^ p.2
          = ((b ^ 2 / 4) ^ p.2 * (4 : ℝ) ^ p.2) * (b ^ 2 / 2) := by ring
        _ = (b ^ 2) ^ p.2 * (b ^ 2 / 2) := by rw [hcancel]
        _ = (b ^ 2) ^ p.2 * b ^ 2 / 2 := by ring
    rw [hfac1, hfac2, pow_succ (-1 : ℝ), pow_add (-1 : ℝ), pow_mul a 2]
    have hsumpos : (p.1 + p.2 + 1 : ℝ) ≠ 0 := by positivity
    calc b * (((-1 : ℝ) ^ p.1 * (a ^ 2) ^ p.1 / ((2 * p.1)! : ℝ) *
            ((-1 : ℝ) ^ p.2 / ((p.2 ! : ℝ) * ((p.2 + 1)! : ℝ)) * (b / 2) ^ (2 * p.2 + 1))) *
          (((2 * p.1)! : ℝ) * (p.2 ! : ℝ) * (4 : ℝ) ^ p.2 * ((p.1 + p.2)! : ℝ) /
            ((p.1 ! : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ))))
        = (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2 * ((p.1 + p.2)! : ℝ) /
            ((p.1 ! : ℝ) * ((p.2 + 1)! : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ)) *
            (a ^ 2) ^ p.1 * (b * (b / 2) ^ (2 * p.2 + 1) * (4 : ℝ) ^ p.2) := by
          field_simp
      _ = (-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2 * ((p.1 + p.2)! : ℝ) /
            ((p.1 ! : ℝ) * ((p.2 + 1)! : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ)) *
            (a ^ 2) ^ p.1 * ((b ^ 2) ^ (p.2 + 1) / 2) := by rw [hbpow]
      _ = -((-1 : ℝ) ^ p.1 * (-1 : ℝ) ^ p.2 * (-1) * ((p.1 + p.2 + 1 : ℝ) * ((p.1 + p.2)! : ℝ)) /
            ((p.1 ! : ℝ) * ((p.2 + 1)! : ℝ) * (2 * (p.1 + p.2 + 1 : ℝ) * ((2 * p.1 + 2 * p.2 + 1)! : ℝ))) *
            (a ^ 2) ^ p.1 * (b ^ 2) ^ (p.2 + 1)) := by
          field_simp
  simp_rw [hterm]
  have hsum_terms : Summable (fun p : ℕ × ℕ =>
      -((-1 : ℝ) ^ (p.1 + p.2 + 1) * ((p.1 + p.2 + 1)! : ℝ) /
        ((p.1 ! : ℝ) * ((p.2 + 1)! : ℝ) * ((2 * (p.1 + p.2 + 1))! : ℝ)) *
        (a ^ 2) ^ p.1 * (b ^ 2) ^ (p.2 + 1))) := by
    refine Summable.of_norm_bounded (g := fun p => |b| * ∫ θ in Ioc (0 : ℝ) (Real.pi / 2), ‖F p θ‖)
      (hF_sum.mul_left |b|) fun p => ?_
    rw [← hterm p, norm_mul, Real.norm_eq_abs b]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)
  rw [tsum_prod_eq_tsum_range hsum_terms]
  have hcos_ab : Real.cos √(a ^ 2 + b ^ 2) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (a ^ 2 + b ^ 2) ^ m / ((2 * m)! : ℝ) := by
    rw [Real.cos_eq_tsum]
    refine tsum_congr fun m => ?_
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  have hcos_a : Real.cos a = ∑' m : ℕ, (-1 : ℝ) ^ m * (a ^ 2) ^ m / ((2 * m)! : ℝ) := by
    rw [Real.cos_eq_tsum]
    refine tsum_congr fun m => ?_
    rw [pow_mul]
  have hs_ab : Summable (fun m : ℕ => (-1 : ℝ) ^ m * (a ^ 2 + b ^ 2) ^ m / ((2 * m)! : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun m => (a ^ 2 + b ^ 2) ^ m / ((2 * m)! : ℝ)) ?_ fun m => ?_
    · have h := (Real.summable_pow_div_factorial √(a ^ 2 + b ^ 2)).comp_injective
        (fun x y (h : 2 * x = 2 * y) => by omega)
      simpa only [Function.comp_def, pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)] using h
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), Nat.abs_cast]
  have hs_a : Summable (fun m : ℕ => (-1 : ℝ) ^ m * (a ^ 2) ^ m / ((2 * m)! : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun m => (a ^ 2) ^ m / ((2 * m)! : ℝ)) ?_ fun m => ?_
    · have h := (Real.summable_pow_div_factorial |a|).comp_injective
        (fun x y (h : 2 * x = 2 * y) => by omega)
      simpa only [Function.comp_def, pow_mul, sq_abs] using h
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), Nat.abs_cast]
  have hanti : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1),
        -((-1 : ℝ) ^ (j + (m - j) + 1) * ((j + (m - j) + 1)! : ℝ) /
          ((j ! : ℝ) * (((m - j) + 1)! : ℝ) * ((2 * (j + (m - j) + 1))! : ℝ)) *
          (a ^ 2) ^ j * (b ^ 2) ^ ((m - j) + 1))) =
      (-1 : ℝ) ^ (m + 1) * (a ^ 2) ^ (m + 1) / ((2 * (m + 1))! : ℝ) -
        (-1 : ℝ) ^ (m + 1) * (a ^ 2 + b ^ 2) ^ (m + 1) / ((2 * (m + 1))! : ℝ) := by
    intro m
    conv_rhs => rw [add_pow, Finset.sum_range_succ, mul_add ((-1 : ℝ) ^ (m + 1)), add_div]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, tsub_self, pow_zero]
    rw [Finset.mul_sum, Finset.sum_div, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjm1 : j ≤ m + 1 := by omega
    have hsub : m + 1 - j = (m - j) + 1 := by omega
    have hadd : j + (m - j) = m := Nat.add_sub_of_le hjm
    rw [hadd, hsub, Nat.choose_eq_factorial_div_factorial hjm1]
    have hcast : (((m + 1)! / (j ! * (m + 1 - j)!) : ℕ) : ℝ) =
        ((m + 1)! : ℝ) / ((j ! : ℝ) * ((m + 1 - j)! : ℝ)) := by
      rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hjm1)
        (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))]
      push_cast; rfl
    rw [hcast, hsub]
    have hfj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfmj : (((m - j) + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m : ((2 * (m + 1))! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  simp_rw [hanti]
  rw [hcos_a, hcos_ab, hs_a.tsum_eq_zero_add, hs_ab.tsum_eq_zero_add]
  have hs_a' : Summable (fun m : ℕ => (-1 : ℝ) ^ (m + 1) * (a ^ 2) ^ (m + 1) / ((2 * (m + 1))! : ℝ)) :=
    hs_a.comp_injective Nat.succ_injective
  have hs_ab' : Summable (fun m : ℕ => (-1 : ℝ) ^ (m + 1) * (a ^ 2 + b ^ 2) ^ (m + 1) / ((2 * (m + 1))! : ℝ)) :=
    hs_ab.comp_injective Nat.succ_injective
  rw [hs_a'.tsum_sub hs_ab']
  simp
  ring

lemma tsum_sin_div (ω : ℝ) (hω : 0 < ω) :
    ∑' m : ℕ, (-1 : ℝ) ^ m * (ω ^ 2) ^ m / ((2 * m + 1)! : ℝ) = Real.sin ω / ω := by
  rw [Real.sin_eq_tsum, ← tsum_div_const]
  refine tsum_congr fun m => ?_
  rw [pow_succ ω (2 * m), ← pow_mul ω 2 m]
  have hne : ω ≠ 0 := hω.ne'
  field_simp

lemma subst_sin_interval {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..t, g r =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), g (t * Real.sin θ) * (t * Real.cos θ) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := Real.pi / 2)
    (f := fun θ => t * Real.sin θ) (f' := fun θ => t * Real.cos θ) (g := g)
    (by fun_prop)
    (fun θ _ => by simpa using (Real.hasDerivAt_sin θ).const_mul t)
    (fun θ hθ => by
      rw [min_eq_left hpi, max_eq_right hpi] at hθ
      exact mul_nonneg ht.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩))
  simpa [Real.sin_zero, Real.sin_pi_div_two] using h.symm

lemma integral_cos_odd_sin (t ρ : ℝ) (ht : 0 < t) :
    ∫ r in (0 : ℝ)..t, besselJ 0 √(t ^ 2 - r ^ 2) * Real.cos (r * ρ) =
      Real.sin (t * √(1 + ρ ^ 2)) / √(1 + ρ ^ 2) := by
  rw [subst_sin_interval ht]
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      besselJ 0 √(t ^ 2 - (t * Real.sin θ) ^ 2) * Real.cos (t * Real.sin θ * ρ) * (t * Real.cos θ) =
      t * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (t * ρ * Real.sin θ) * besselJ 0 (t * Real.cos θ) * Real.cos θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsq : t ^ 2 - (t * Real.sin θ) ^ 2 = (t * Real.cos θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, Real.sqrt_sq (mul_nonneg ht.le hcos)]
    ring_nf
  rw [hcongr]
  have hswap := intervalIntegral.integral_comp_sub_left
    (f := fun θ => Real.cos (t * ρ * Real.cos θ) * besselJ 0 (t * Real.sin θ) * Real.sin θ)
    (a := 0) (b := Real.pi / 2) (Real.pi / 2)
  simp only [sub_zero, sub_self, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hswap
  rw [hswap, integral_cos_besselJ0_sin (t * ρ) t]
  have hsq : (t * ρ) ^ 2 + t ^ 2 = (t * √(1 + ρ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hωpos : 0 < t * √(1 + ρ ^ 2) := mul_pos ht (Real.sqrt_pos.mpr (by positivity))
  rw [hsq, tsum_sin_div _ hωpos]
  have htne : t ≠ 0 := ht.ne'
  field_simp

lemma integral_cos_odd_cos (t ρ : ℝ) (ht : 0 < t) :
    Real.cos (t * ρ) -
      ∫ r in (0 : ℝ)..t, t * besselJ 1 √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) * Real.cos (r * ρ) =
      Real.cos (t * √(1 + ρ ^ 2)) := by
  rw [subst_sin_interval ht]
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      t * besselJ 1 √(t ^ 2 - (t * Real.sin θ) ^ 2) / √(t ^ 2 - (t * Real.sin θ) ^ 2) *
        Real.cos (t * Real.sin θ * ρ) * (t * Real.cos θ) =
      t * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (t * ρ * Real.sin θ) * besselJ 1 (t * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsq : t ^ 2 - (t * Real.sin θ) ^ 2 = (t * Real.cos θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, Real.sqrt_sq (mul_pos ht hcos).le]
    have hne : t * Real.cos θ ≠ 0 := (mul_pos ht hcos).ne'
    field_simp
  rw [hcongr]
  have hswap := intervalIntegral.integral_comp_sub_left
    (f := fun θ => Real.cos (t * ρ * Real.cos θ) * besselJ 1 (t * Real.sin θ))
    (a := 0) (b := Real.pi / 2) (Real.pi / 2)
  simp only [sub_zero, sub_self, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hswap
  rw [hswap, integral_cos_besselJ1 (t * ρ) t]
  congr 1
  have hsq : (t * ρ) ^ 2 + t ^ 2 = (t * √(1 + ρ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Real.sqrt_sq (mul_pos ht (Real.sqrt_pos.mpr (by positivity))).le]

lemma integral_cos_even_sin (t ρ : ℝ) (ht : 0 < t) :
    ∫ r in (0 : ℝ)..t, r * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) * besselJ 0 (r * ρ) =
      Real.sin (t * √(1 + ρ ^ 2)) / √(1 + ρ ^ 2) := by
  rw [subst_sin_interval ht]
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (t * Real.sin θ) * Real.cos √(t ^ 2 - (t * Real.sin θ) ^ 2) / √(t ^ 2 - (t * Real.sin θ) ^ 2) *
        besselJ 0 (t * Real.sin θ * ρ) * (t * Real.cos θ) =
      t * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (t * Real.cos θ) * besselJ 0 (t * ρ * Real.sin θ) * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsq : t ^ 2 - (t * Real.sin θ) ^ 2 = (t * Real.cos θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, Real.sqrt_sq (mul_pos ht hcos).le]
    have hne : t * Real.cos θ ≠ 0 := (mul_pos ht hcos).ne'
    field_simp
  rw [hcongr, integral_cos_besselJ0_sin t (t * ρ)]
  have hsq : t ^ 2 + (t * ρ) ^ 2 = (t * √(1 + ρ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hωpos : 0 < t * √(1 + ρ ^ 2) := mul_pos ht (Real.sqrt_pos.mpr (by positivity))
  rw [hsq, tsum_sin_div _ hωpos]
  have htne : t ≠ 0 := ht.ne'
  field_simp

lemma integral_cos_even_cos (t ρ : ℝ) (ht : 0 < t) :
    Real.cos t +
      ∫ r in (0 : ℝ)..t, t * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) * (-(ρ * besselJ 1 (r * ρ))) =
      Real.cos (t * √(1 + ρ ^ 2)) := by
  rw [subst_sin_interval ht]
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      t * Real.cos √(t ^ 2 - (t * Real.sin θ) ^ 2) / √(t ^ 2 - (t * Real.sin θ) ^ 2) *
        (-(ρ * besselJ 1 (t * Real.sin θ * ρ))) * (t * Real.cos θ) =
      -(t * ρ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (t * Real.cos θ) * besselJ 1 (t * ρ * Real.sin θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi]
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsq : t ^ 2 - (t * Real.sin θ) ^ 2 = (t * Real.cos θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, Real.sqrt_sq (mul_pos ht hcos).le]
    have hne : t * Real.cos θ ≠ 0 := (mul_pos ht hcos).ne'
    field_simp
  rw [hcongr, ← sub_eq_add_neg, integral_cos_besselJ1 t (t * ρ)]
  congr 1
  have hsq : t ^ 2 + (t * ρ) ^ 2 = (t * √(1 + ρ ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hsq, Real.sqrt_sq (mul_pos ht (Real.sqrt_pos.mpr (by positivity))).le]

theorem main_proof :
    ∀ (d : ℕ), 0 < d → ∀ (t : ℝ), 0 < t → ∀ (ξ : EuclideanSpace ℝ (Fin d)),
      kernelSin d t (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) =
        ((Real.sin (t * √(1 + ‖ξ‖ ^ 2)) / √(1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) ∧
      kernelCos d t (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) =
        ((Real.cos (t * √(1 + ‖ξ‖ ^ 2)) : ℝ) : ℂ) := by
  intro d hd t ht ξ
  constructor
  · unfold kernelSin
    split_ifs with hodd
    · have hcongr : ∫ r in (0 : ℝ)..t,
          ((besselJ 0 √(t ^ 2 - r ^ 2) : ℝ) : ℂ) *
            oddRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) r =
          ∫ r in (0 : ℝ)..t, ((besselJ 0 √(t ^ 2 - r ^ 2) * Real.cos (r * ‖ξ‖) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        rw [oddRadialOp_planeWave hodd ξ hr.1, ← Complex.ofReal_mul]
      rw [hcongr, intervalIntegral.integral_ofReal, integral_cos_odd_sin t ‖ξ‖ ht]
    · have heven : d % 2 = 0 := by omega
      have hcongr : ∫ r in (0 : ℝ)..t,
          ((r * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) : ℝ) : ℂ) *
            evenRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) r =
          ∫ r in (0 : ℝ)..t,
            ((r * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) * besselJ 0 (r * ‖ξ‖) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        rw [evenRadialOp_planeWave hd heven ξ hr.1, ← Complex.ofReal_mul]
      rw [hcongr, intervalIntegral.integral_ofReal, integral_cos_even_sin t ‖ξ‖ ht]
  · unfold kernelCos
    split_ifs with hodd
    · rw [oddRadialOp_planeWave hodd ξ ht]
      have hcongr : ∫ r in (0 : ℝ)..t,
          ((t * besselJ 1 √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) : ℝ) : ℂ) *
            oddRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) r =
          ∫ r in (0 : ℝ)..t,
            ((t * besselJ 1 √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) * Real.cos (r * ‖ξ‖) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        rw [oddRadialOp_planeWave hodd ξ hr.1, ← Complex.ofReal_mul]
      rw [hcongr, intervalIntegral.integral_ofReal, ← Complex.ofReal_sub, integral_cos_odd_cos t ‖ξ‖ ht]
    · have heven : d % 2 = 0 := by omega
      have h0 : (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I)) 0 = 1 := by
        simp
      rw [h0, mul_one]
      have hcongr : ∫ r in (0 : ℝ)..t,
          ((t * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) : ℝ) : ℂ) *
            deriv (evenRadialOp d (fun x => Complex.exp (-((inner ℝ x ξ : ℝ) : ℂ) * Complex.I))) r =
          ∫ r in (0 : ℝ)..t,
            ((t * Real.cos √(t ^ 2 - r ^ 2) / √(t ^ 2 - r ^ 2) * (-(‖ξ‖ * besselJ 1 (r * ‖ξ‖))) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
        rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        rw [deriv_evenRadialOp_planeWave hd heven ξ hr.1, ← Complex.ofReal_mul]
      rw [hcongr, intervalIntegral.integral_ofReal, ← Complex.ofReal_add, integral_cos_even_cos t ‖ξ‖ ht]

end OMA.P_mo_371999_c3

theorem OMA.solution : type_of% @OMA.S_mo_371999_c3.main :=
  OMA.P_mo_371999_c3.main_proof

