import OMAReductions.R_mo_373218_R1_H2_R1_H1_R1
import Mathlib

/-!
# Fano curves are diffeomorphic to the sphere

Target: `mo-373218.R1.H2.R1.H1.R1.H1`, a step of the reduction
`reductions/mo-373218.R1.H2.R1.H1.R1.lean`.
Question: https://mathoverflow.net/questions/373218

**The result is known.** A compact Riemann surface with ample anticanonical bundle has genus zero, and a compact
Riemann surface of genus zero is the Riemann sphere (uniformization, or Riemann-Roch). No novelty is claimed. This
settles only complex dimension one of the question. The proof uses neither the genus nor Riemann-Roch:

1. The given sections of a power of the anticanonical bundle define a conformal metric with positive curvature
   (`FanoC.toMet`, `FanoC.curv`).
2. Stokes and the curvature identity give an `L²` estimate for the operator `∂̄` on forms `c dz` (`FanoC.bochner`). With
   the theorems of Hahn-Banach and Riesz it gives weak solutions of `∂̄ u = α` (`FanoC.weak_sol`).
3. Weyl's lemma (`FanoC.weyl`) makes them regular. So for every point `p` there is a function which is holomorphic
   outside `p` and has a simple pole at `p` (`FanoC.pole`).
4. If `F` has its only pole at `p`, `G` has its only pole at `a` and `F a = c`, then `(F - c) * (G - G p)` is constant.
   Hence `F` is injective with nonzero derivative (`FanoC.key`), and it is a homeomorphism onto the sphere.
5. Composing two such maps gives the diffeomorphism (`FanoC.diffeo`).

The proof uses neither the second countability hypothesis nor the hypothesis that an affine chart is missing.
-/

/-! ### Part: Pln -/
section
open Set Topology Filter Function MeasureTheory Complex
open scoped ContDiff ComplexConjugate
namespace FanoC

/-- The operator `∂/∂z̄`. -/
noncomputable def db (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)
/-- The operator `∂/∂z`. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

lemma db_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : db f z = db g z := by simp only [db, h.fderiv_eq]
lemma dz_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by simp only [dz, h.fderiv_eq]

lemma db_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y * g y) z = db f z * g z + f z * db g z := by
  simp only [db, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
lemma dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun y => f y * g y) z = dz f z * g z + f z * dz g z := by
  simp only [dz, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
lemma db_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y + g y) z = db f z + db g z := by
  simp only [db, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring
lemma dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun y => f y + g y) z = dz f z + dz g z := by
  simp only [dz, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring
lemma db_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    db (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, db (f i) z := by
  simp only [db, fderiv_fun_sum hf, ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
lemma dz_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dz (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, dz (f i) z := by
  simp only [dz, fderiv_fun_sum hf, ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
lemma db_const (c z : ℂ) : db (fun _ => c) z = 0 := by simp [db]
lemma db_smul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℝ f z) : db (fun y => c * f y) z = c * db f z := by
  rw [db_mul (differentiableAt_const c) hf, db_const]; ring

lemma fderivR {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = v * deriv f z := by
  rw [hf.fderiv_restrictScalars ℝ]
  simp [fderiv_eq_smul_deriv]

lemma db_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : db f z = 0 := by
  rw [db, fderivR hf, fderivR hf, ← mul_assoc, I_mul_I]; ring
lemma dz_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : dz f z = deriv f z := by
  rw [dz, fderivR hf, fderivR hf, ← mul_assoc, I_mul_I]; ring

lemma fderiv_eq (f : ℂ → ℂ) (z v : ℂ) : fderiv ℝ f z v = dz f z * v + db f z * conj v := by
  have h : v = v.re • (1 : ℂ) + v.im • I := by simp
  have e : fderiv ℝ f z v = v.re * fderiv ℝ f z 1 + v.im * fderiv ℝ f z I := by
    conv_lhs => rw [h, map_add, map_smul, map_smul]
    simp
  have h2 : v = v.re + v.im * I := (re_add_im v).symm
  have h3 : conj v = v.re - v.im * I := by apply Complex.ext <;> simp
  rw [e, h3, dz, db]
  conv_rhs => rw [h2]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  linear_combination (v.im : ℂ) * (fderiv ℝ f z I) * I_mul_I

lemma hol_of_db {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h : db f z = 0) : DifferentiableAt ℂ f z := by
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  refine ⟨(dz f z) • (1 : ℂ →L[ℂ] ℂ), ?_⟩
  ext1 v
  simp [fderiv_eq, h]

lemma fdc {f T : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (T z)) (hT : DifferentiableAt ℝ T z) (v : ℂ) :
    fderiv ℝ (fun y => f (T y)) z v = fderiv ℝ f (T z) (fderiv ℝ T z v) := by
  have := fderiv_comp z hf hT
  exact congrArg (fun L => L v) this

lemma db_comp {f T : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (T z)) (hT : DifferentiableAt ℂ T z) :
    db (fun y => f (T y)) z = db f (T z) * conj (deriv T z) := by
  have a := fdc hf (hT.restrictScalars ℝ)
  rw [db, a, a, fderivR hT, fderivR hT, fderiv_eq f, fderiv_eq f, map_mul, map_mul, conj_I, map_one]
  linear_combination (1/2) * (dz f (T z) * deriv T z - db f (T z) * conj (deriv T z)) * I_mul_I
lemma dz_comp {f T : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (T z)) (hT : DifferentiableAt ℂ T z) :
    dz (fun y => f (T y)) z = dz f (T z) * deriv T z := by
  have a := fdc hf (hT.restrictScalars ℝ)
  rw [dz, a, a, fderivR hT, fderivR hT, fderiv_eq f, fderiv_eq f, map_mul, map_mul, conj_I, map_one]
  linear_combination -(1/2) * (dz f (T z) * deriv T z - db f (T z) * conj (deriv T z)) * I_mul_I

/-- Holomorphic outer function. -/
lemma db_outer {h f : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h (f z)) (hf : DifferentiableAt ℝ f z) :
    db (fun y => h (f y)) z = deriv h (f z) * db f z := by
  have a := fdc (hh.restrictScalars ℝ) hf
  rw [db, a, a, fderivR hh, fderivR hh, db]; ring
lemma dz_outer {h f : ℂ → ℂ} {z : ℂ} (hh : DifferentiableAt ℂ h (f z)) (hf : DifferentiableAt ℝ f z) :
    dz (fun y => h (f y)) z = deriv h (f z) * dz f z := by
  have a := fdc (hh.restrictScalars ℝ) hf
  rw [dz, a, a, fderivR hh, fderivR hh, dz]; ring

lemma fderiv_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun y => conj (f y)) z v = conj (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun y => conj (f y)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]; simp
lemma db_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) : db (fun y => conj (f y)) z = conj (dz f z) := by
  simp only [db, dz, fderiv_conj hf, map_mul, map_sub, conj_I, map_div₀, map_one, map_ofNat]; ring
lemma dz_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) : dz (fun y => conj (f y)) z = conj (db f z) := by
  simp only [db, dz, fderiv_conj hf, map_mul, map_add, conj_I, map_div₀, map_one, map_ofNat]; ring

lemma diff_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) : DifferentiableAt ℝ (fun y => conj (f y)) z :=
  (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp z hf

lemma cd_conj {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (fun y => conj (f y)) z :=
  (conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp z hf
lemma cd_fd {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
lemma cd_db {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (db f) z :=
  contDiffAt_const.mul ((cd_fd hf 1).add (contDiffAt_const.mul (cd_fd hf I)))
lemma cd_dz {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dz f) z :=
  contDiffAt_const.mul ((cd_fd hf 1).sub (contDiffAt_const.mul (cd_fd hf I)))
lemma cd_diff {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : DifferentiableAt ℝ f z := hf.differentiableAt (by simp)
lemma cd_ev {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
  ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)
lemma cd_hol {f : ℂ → ℂ} {z : ℂ} (hf : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ f y) : ContDiffAt ℝ ∞ f z :=
  ((analyticAt_iff_eventually_differentiableAt.2 hf).contDiffAt (n := ∞)).restrict_scalars ℝ

lemma db_supp {f : ℂ → ℂ} : support (db f) ⊆ tsupport f := by
  intro z hz
  by_contra h
  exact hz (by rw [db_congr (notMem_tsupport_iff_eventuallyEq.1 h)]; exact db_const 0 z)

/-- Stokes in the plane. -/
lemma int_db {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : ∫ z, db f z = 0 := by
  have key : ∀ v : ℂ, ∫ z, fderiv ℝ f z v = 0 := by
    intro v
    have h1 : Integrable (fun z => fderiv ℝ f z v) :=
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hs.fderiv_apply (𝕜 := ℝ) v)
    have h2 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure ℂ))
      (f := fun _ : ℂ => (1 : ℝ)) (g := f) (v := v) (by simp) (by simpa using h1)
      (by simpa using hf.continuous.integrable_of_hasCompactSupport hs) (by simp) (fun x _ => hf.differentiable (by simp) x)
    simpa using h2
  have i1 : ∀ v : ℂ, Integrable (fun z => fderiv ℝ f z v) := fun v =>
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hs.fderiv_apply (𝕜 := ℝ) v)
  simp only [db]
  rw [integral_const_mul, integral_add (i1 1) ((i1 I).const_mul I), integral_const_mul, key, key]; simp

end FanoC
end

/-! ### Part: Wey -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate Convolution
namespace FanoC

/-- Area mean value property. -/
lemma area_mean {g : ℂ → ℂ} {c : ℂ} {s S : ℝ} (hs : 0 < s) (hS : s < S) (hg : DifferentiableOn ℂ g (ball c S)) :
    ∫ z in ball c s, g z = (Real.pi * s ^ 2 : ℝ) • g c := by
  have e0 : ∫ z in ball c s, g z = ∫ z in ball (0 : ℂ) s, g (c + z) := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (μ := (volume : Measure ℂ)) _ c]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [indicator, mem_ball, dist_eq_norm]
  rw [e0, ← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  have hT : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := Complex.polarCoord_target
  have e1 : ∀ p ∈ Complex.polarCoord.target, p.1 • (ball (0 : ℂ) s).indicator (fun z => g (c + z)) (Complex.polarCoord.symm p)
      = (Iio s ×ˢ univ).indicator (fun p : ℝ × ℝ => p.1 • g (circleMap c p.1 p.2)) p := by
    rintro ⟨r, t⟩ hp
    rw [hT] at hp
    have hr : 0 < r := hp.1
    have hn : ‖Complex.polarCoord.symm (r, t)‖ = r := by rw [norm_polarCoord_symm]; exact abs_of_pos hr
    have he : c + Complex.polarCoord.symm (r, t) = circleMap c r t := by
      rw [Complex.polarCoord_symm_apply, circleMap, exp_mul_I]; simp
    by_cases h : r < s
    · rw [indicator_of_mem (by simpa [hn, abs_of_pos hr] using h), indicator_of_mem (by simpa using h), he]
    · rw [indicator_of_notMem (by simpa [hn, abs_of_pos hr] using h), indicator_of_notMem (by simpa using h), smul_zero]
  change ∫ p in Complex.polarCoord.target, p.1 • (ball (0 : ℂ) s).indicator (fun z => g (c + z)) (Complex.polarCoord.symm p) = _
  rw [setIntegral_congr_fun (by rw [hT]; exact measurableSet_Ioi.prod measurableSet_Ioo) e1,
    setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ), hT, prod_inter_prod, inter_univ, Ioi_inter_Iio]
  have inn : ∀ r ∈ Ioo 0 s, ∫ t in Ioo (-Real.pi) Real.pi, r • g (circleMap c r t) = r • ((2 * Real.pi) • g c) := by
    intro r hr
    have h1 : DiffContOnCl ℂ g (ball c |r|) := by
      rw [abs_of_pos hr.1]
      exact (hg.mono (closedBall_subset_ball (hr.2.trans hS))).diffContOnCl_ball subset_rfl
    have h2 := h1.circleAverage
    rw [Real.circleAverage_def] at h2
    have h3 : ∫ t in (-Real.pi)..Real.pi, g (circleMap c r t) = ∫ t in (0)..(2 * Real.pi), g (circleMap c r t) := by
      have := (((periodic_circleMap c r).comp g)).intervalIntegral_add_eq (-Real.pi) 0
      simp only [comp_apply] at this
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
      exact this
    rw [integral_smul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), h3, ← h2,
      smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 • g (circleMap c p.1 p.2)) (Ioo 0 s ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine IntegrableOn.mono_set (t := Icc 0 s ×ˢ Icc (-Real.pi) Real.pi) ?_ (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    refine continuousOn_fst.smul (hg.continuousOn.comp ?_ ?_)
    · refine Continuous.continuousOn ?_
      simp only [circleMap]; fun_prop
    · rintro ⟨r, t⟩ hp
      have h0 : 0 ≤ r := hp.1.1
      have h1 : r ≤ s := hp.1.2
      simpa [mem_ball, dist_eq_norm, circleMap, abs_of_nonneg h0] using h1.trans_lt hS
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi, setIntegral_congr_fun measurableSet_Ioo inn, integral_smul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le, integral_id, smul_smul]
  congr 1; ring

/-- The derivative of a mollification. -/
lemma db_conv {ρ : ℂ → ℝ} {u : ℂ → ℂ} (hρ : ContDiff ℝ ∞ ρ) (hs : HasCompactSupport ρ) (hu : LocallyIntegrable u) (x : ℂ) :
    db (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x = - ∫ y, u y * db (fun y => (ρ (x - y) : ℂ)) y := by
  have h1 : HasFDerivAt (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)
      ((fderiv ℝ ρ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ, volume] u) x) x :=
    hs.hasFDerivAt_convolution_left _ (hρ.of_le (by simp)) hu x
  have ex : ConvolutionExistsAt (fderiv ℝ ρ) u x ((ContinuousLinearMap.lsmul ℝ ℝ).precompL ℂ) volume :=
    (hs.fderiv (𝕜 := ℝ)).convolutionExists_left _ (hρ.continuous_fderiv (by simp)) hu x
  have h2 : ∀ v : ℂ, fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x v = ∫ y, (fderiv ℝ ρ (x - y) v) • u y := by
    intro v
    rw [h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply ex,
      ← integral_sub_left_eq_self _ (volume : Measure ℂ) x]
    simp [ContinuousLinearMap.precompL_apply]
  have h3 : ∀ v : ℂ, Integrable (fun y => (fderiv ℝ ρ (x - y) v) • u y) := by
    intro v
    have := (ContinuousLinearMap.integrable_comp (ContinuousLinearMap.apply ℝ ℂ v) ex).comp_sub_left x
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [ContinuousLinearMap.precompL_apply]
  have h4 : ∀ y v : ℂ, fderiv ℝ (fun y => (ρ (x - y) : ℂ)) y v = -((fderiv ℝ ρ (x - y) v : ℝ) : ℂ) := by
    intro y v
    have a : HasFDerivAt (fun y => x - y) (-(ContinuousLinearMap.id ℝ ℂ)) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have b := (ofRealCLM.hasFDerivAt.comp _ ((hρ.differentiable (by simp) (x - y)).hasFDerivAt)).comp y a
    have c : HasFDerivAt (fun y => (ρ (x - y) : ℂ)) _ y := b
    rw [c.fderiv]; simp
  rw [db, h2, h2, ← integral_const_mul, ← integral_add (h3 1) ((h3 I).const_mul I), ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [db, h4, real_smul]; ring

lemma conv_L1 {ρ : ℂ → ℝ} {u : ℂ → ℂ} (h0 : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ) (h1 : ∫ x, ρ x = 1) (hu : Integrable u) (s : Set ℂ) :
    ∫ x in s, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x‖ ≤ ∫ x, ‖u x‖ := by
  have hc : Integrable (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := hi.integrable_convolution _ hu
  have hc' : Integrable (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => ‖u x‖) := hi.integrable_convolution _ hu.norm
  calc _ ≤ ∫ x, ‖(ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x‖ :=
        setIntegral_le_integral hc.norm (Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ ∫ x, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => ‖u x‖) x := by
        refine integral_mono hc.norm hc' fun x => ?_
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp [abs_of_nonneg (h0 y)]
    _ = _ := by
        rw [integral_convolution _ hi hu.norm, h1]; simp

/-- **Weyl's lemma** for the Cauchy-Riemann operator. -/
theorem weyl {u : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (hu : IntegrableOn u (ball c R))
    (hw : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball c R → ∫ z, u z * db φ z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c (R / 4)) ∧ ∀ᵐ z ∂(volume.restrict (ball c (R / 4))), u z = g z := by
  set u0 := (ball c R).indicator u with hu0
  have iu : Integrable u0 := hu.integrable_indicator measurableSet_ball
  set M := ∫ x, ‖u0 x‖
  have hδ : ∀ n : ℕ, 0 < R / 4 / (n + 1) := fun n => by positivity
  have hδ' : ∀ n : ℕ, R / 4 / (n + 1) ≤ R / 4 := fun n => div_le_self (by positivity) (by linarith [n.cast_nonneg (α := ℝ)])
  let ρ : ℕ → ContDiffBump (0 : ℂ) := fun n => ⟨R / 4 / (n + 1) / 2, R / 4 / (n + 1), by linarith [hδ n], by linarith [hδ n]⟩
  let G : ℕ → ℂ → ℂ := fun n => (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u0
  have sρ : ∀ n, ContDiff ℝ ∞ ((ρ n).normed volume) := fun n => (ρ n).contDiff_normed
  have cρ : ∀ n, HasCompactSupport ((ρ n).normed volume) := fun n => (ρ n).hasCompactSupport_normed
  have sG : ∀ n, ContDiff ℝ ∞ (G n) := fun n => (cρ n).contDiff_convolution_left _ (sρ n) iu.locallyIntegrable
  have hG : ∀ n, DifferentiableOn ℂ (G n) (ball c (3 * R / 4)) := by
    intro n x hx
    refine (hol_of_db ((sG n).differentiable (by simp) x) ?_).differentiableWithinAt
    rw [db_conv (sρ n) (cρ n) iu.locallyIntegrable, neg_eq_zero]
    have sub : tsupport (fun y => ((ρ n).normed volume (x - y) : ℂ)) ⊆ closedBall x (R / 4 / (n + 1)) := by
      refine closure_minimal (fun y hy => ?_) isClosed_closedBall
      have h1 : x - y ∈ support ((ρ n).normed volume) := fun h => hy (by simp [h])
      rw [(ρ n).support_normed_eq] at h1
      have h2 : ‖x - y‖ < R / 4 / (n + 1) := by simpa using h1
      rw [mem_closedBall, dist_comm, dist_eq_norm]; exact h2.le
    have sub' : tsupport (fun y => ((ρ n).normed volume (x - y) : ℂ)) ⊆ ball c R := by
      refine sub.trans (closedBall_subset_ball' ?_)
      have := hδ' n; have := mem_ball.1 hx; linarith
    have := hw (fun y => ((ρ n).normed volume (x - y) : ℂ))
      (ofRealCLM.contDiff.comp ((sρ n).comp (contDiff_const.sub contDiff_id)))
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub) sub'
    refine Eq.trans ?_ this
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball c R
    · simp [hu0, indicator_of_mem hy]
    · have : db (fun y => ((ρ n).normed volume (x - y) : ℂ)) y = 0 := by
        by_contra h; exact hy (sub' (db_supp h))
      simp only [this, mul_zero]
  have ae : ∀ᵐ x, Tendsto (fun n => G n x) atTop (𝓝 (u0 x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := ρ) (K := 2) ?_ ?_ iu.locallyIntegrable
    · simpa [ρ, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (R / 4)
    · exact Eventually.of_forall fun n => by simp only [ρ]; linarith
  have L1 : ∀ n (s : Set ℂ), ∫ x in s, ‖G n x‖ ≤ M := fun n s =>
    conv_L1 (ρ n).nonneg_normed (ρ n).integrable_normed (ρ n).integral_normed iu s
  set A : ℝ := Real.pi * (R / 8) ^ 2
  have hA : 0 < A := by positivity
  have mean : ∀ n, ∀ z ∈ ball c (R / 2), G n z = A⁻¹ • ∫ w in ball z (R / 8), G n w := by
    intro n z hz
    rw [area_mean (S := R / 4) (by positivity) (by linarith) ((hG n).mono (ball_subset_ball' (by have := mem_ball.1 hz; linarith))),
      smul_smul, inv_mul_cancel₀ hA.ne', one_smul]
  have bd : ∀ n, ∀ z ∈ ball c (R / 2), ‖G n z‖ ≤ A⁻¹ * M := by
    intro n z hz
    rw [mean n z hz, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_integral_le_integral_norm _).trans (L1 n _)
  have iG : ∀ n (z : ℂ) (r : ℝ), IntegrableOn (G n) (ball z r) := fun n z r =>
    ((sG n).continuous.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall
  haveI fin : IsFiniteMeasure (volume.restrict (ball c (R / 2))) := ⟨by simpa using (measure_ball_lt_top (μ := (volume : Measure ℂ)) (x := c) (r := R / 2))⟩
  have dct : Tendsto (fun n => ∫ w in ball c (R / 2), ‖G n w - u0 w‖) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball c (R / 2))) (F := fun n w => ‖G n w - u0 w‖)
      (f := fun _ => 0) (fun w => A⁻¹ * M + ‖u0 w‖)
      (fun n => (((iG n c _).sub iu.integrableOn).norm).aestronglyMeasurable)
      (((integrable_const _)).add iu.norm.integrableOn) ?_ ?_
    · simpa using this
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by gcongr; exact bd n w hw)
    · refine ae_restrict_of_ae ?_
      filter_upwards [ae] with w hw
      simpa using (hw.sub_const (u0 w)).norm
  let g : ℂ → ℂ := fun z => A⁻¹ • ∫ w in ball z (R / 8), u0 w
  have unif : TendstoUniformlyOn G g atTop (ball c (R / 4)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 := (tendsto_order.1 (dct.const_mul A⁻¹)).2 ε (by simpa using hε)
    filter_upwards [h1] with n hn z hz
    refine lt_of_le_of_lt ?_ hn
    have hz2 : z ∈ ball c (R / 2) := ball_subset_ball (by linarith) hz
    rw [dist_comm, dist_eq_norm, mean n z hz2, ← smul_sub, ← integral_sub (iG n z _) iu.integrableOn, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_set ((iG n c _).sub iu.integrableOn).norm (Eventually.of_forall fun _ => norm_nonneg _) ?_
    exact (ball_subset_ball' (by have := mem_ball.1 hz; linarith)).eventuallyLE
  refine ⟨g, ?_, ?_⟩
  · exact unif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hG n).mono (ball_subset_ball (by linarith))) isOpen_ball
  · filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae ae] with z hz h1
    have h2 := tendsto_nhds_unique h1 (unif.tendsto_at hz)
    rw [← h2, hu0, indicator_of_mem (ball_subset_ball (by linarith) hz)]

end FanoC
end

/-! ### Part: Mea -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace FanoC

/-- A one-dimensional complex atlas with complex-valued charts. -/
structure RS (X : Type) [TopologicalSpace X] where
  a : X → OpenPartialHomeomorph X ℂ
  mem : ∀ x, x ∈ (a x).source
  hol : ∀ i j x, x ∈ (a i).source → x ∈ (a j).source → DifferentiableAt ℂ (fun z => a j ((a i).symm z)) (a i x)

variable {X : Type} [TopologicalSpace X]

namespace RS
variable (S : RS X)

/-- Change of coordinates. -/
noncomputable def T (i j : X) (z : ℂ) : ℂ := S.a j ((S.a i).symm z)

variable {S}
lemma T_ap {i x : X} (j : X) (hi : x ∈ (S.a i).source) : S.T i j (S.a i x) = S.a j x := by
  simp [T, (S.a i).left_inv hi]

/-- The set where the change of coordinates is defined. -/
def dom (S : RS X) (i j : X) : Set ℂ := (S.a i).target ∩ (S.a i).symm ⁻¹' (S.a j).source

lemma dom_open (i j : X) : IsOpen (S.dom i j) := (S.a i).isOpen_inter_preimage_symm (S.a j).open_source
lemma mem_dom {i j x : X} (hi : x ∈ (S.a i).source) (hj : x ∈ (S.a j).source) : S.a i x ∈ S.dom i j :=
  ⟨(S.a i).map_source hi, by simpa [(S.a i).left_inv hi] using hj⟩
lemma T_hol {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : DifferentiableAt ℂ (S.T i j) z := by
  have := S.hol i j ((S.a i).symm z) ((S.a i).map_target hz.1) hz.2
  rwa [(S.a i).right_inv hz.1] at this
lemma T_mem {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : S.T i j z ∈ S.dom j i :=
  mem_dom hz.2 ((S.a i).map_target hz.1)
lemma T_T {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : S.T j i (S.T i j z) = z := by
  rw [T, T, (S.a j).left_inv hz.2, (S.a i).right_inv hz.1]
lemma T_symm {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : (S.a j).symm (S.T i j z) = (S.a i).symm z := (S.a j).left_inv hz.2
lemma T_deriv {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : deriv (S.T j i) (S.T i j z) * deriv (S.T i j) z = 1 := by
  have h1 := ((T_hol (T_mem hz)).hasDerivAt.comp z (T_hol hz).hasDerivAt)
  have h2 : (S.T j i ∘ S.T i j) =ᶠ[𝓝 z] id := by
    filter_upwards [(dom_open i j).mem_nhds hz] with y hy using T_T hy
  exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_id z)
lemma T_ne {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : deriv (S.T i j) z ≠ 0 := right_ne_zero_of_mul_eq_one (T_deriv hz)
lemma T_inj (i j : X) : InjOn (S.T i j) (S.dom i j) := fun x hx y hy h => by rw [← T_T hx, h, T_T hy]
lemma T_cd {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : ContDiffAt ℝ ∞ (S.T i j) z :=
  cd_hol (by filter_upwards [(dom_open i j).mem_nhds hz] with y hy using T_hol hy)
lemma T_hol' {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : DifferentiableAt ℂ (deriv (S.T i j)) z :=
  ((analyticAt_iff_eventually_differentiableAt.2
    (by filter_upwards [(dom_open i j).mem_nhds hz] with y hy using T_hol hy)).deriv).differentiableAt
lemma T_cd' {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : ContDiffAt ℝ ∞ (deriv (S.T i j)) z :=
  cd_hol (by filter_upwards [(dom_open i j).mem_nhds hz] with y hy using T_hol' hy)
end RS

/-- A conformal metric: the length of `∂/∂z` squared is `exp (-w)`. -/
structure Met (S : RS X) where
  w : X → ℂ → ℝ
  sm : ∀ i, ∀ z ∈ (S.a i).target, ContDiffAt ℝ ∞ (w i) z
  tr : ∀ i j z, z ∈ S.dom i j → Real.exp (w j (S.T i j z)) = Real.exp (w i z) * ‖deriv (S.T i j) z‖ ^ 2

lemma det_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) : (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 := by
  have h : ((fderiv ℝ f z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (deriv f z) := by
    ext1 v
    simp [fderivR hf, mul_comm]
  have h2 : (fderiv ℝ f z).det = LinearMap.det ((fderiv ℝ f z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := rfl
  rw [h2, h, ← Algebra.norm_apply, Algebra.norm_complex_apply, normSq_eq_norm_sq]

variable {S : RS X} [MeasurableSpace X] [BorelSpace X]

/-- The area measure in one chart. -/
noncomputable def nu (g : Met S) (j : X) : Measure X :=
  ((volume.restrict (S.a j).target).withDensity fun z => ENNReal.ofReal (Real.exp (-g.w j z))).map (S.a j).symm

lemma dens_meas (g : Met S) (j : X) :
    AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-g.w j z))) (volume.restrict (S.a j).target) := by
  refine ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable (AEMeasurable.neg ?_))
  exact ContinuousOn.aemeasurable (fun z hz => (g.sm j z hz).continuousAt.continuousWithinAt) (S.a j).open_target.measurableSet

lemma symm_meas (S : RS X) (j : X) : AEMeasurable (S.a j).symm (volume.restrict (S.a j).target) :=
  (S.a j).continuousOn_symm.aemeasurable (S.a j).open_target.measurableSet

lemma symm_meas' (g : Met S) (j : X) : AEMeasurable (S.a j).symm
    ((volume.restrict (S.a j).target).withDensity fun z => ENNReal.ofReal (Real.exp (-g.w j z))) :=
  (symm_meas S j).mono_ac (withDensity_absolutelyContinuous _ _)

lemma nu_apply (g : Met S) (j : X) {B : Set X} (hB : MeasurableSet B) (hs : B ⊆ (S.a j).source) :
    nu g j B = ∫⁻ z in S.a j '' B, ENNReal.ofReal (Real.exp (-g.w j z)) := by
  have him : S.a j '' B = (S.a j).target ∩ (S.a j).symm ⁻¹' B := by
    rw [(S.a j).image_eq_target_inter_inv_preimage hs]
  have hm : NullMeasurableSet ((S.a j).symm ⁻¹' B) (volume.restrict (S.a j).target) :=
    (symm_meas S j).nullMeasurableSet_preimage hB
  rw [nu, Measure.map_apply_of_aemeasurable (symm_meas' g j) hB, withDensity_apply₀ _ hm, Measure.restrict_restrict₀ hm,
    inter_comm, him]

lemma img_meas (S : RS X) (j : X) {B : Set X} (hB : MeasurableSet B) (hs : B ⊆ (S.a j).source) : MeasurableSet (S.a j '' B) := by
  rw [(S.a j).image_eq_target_inter_inv_preimage hs]
  have h := (continuousOn_iff_continuous_restrict.1 (S.a j).continuousOn_symm).measurable hB
  have := (S.a j).open_target.measurableSet.subtype_image h
  convert this using 1
  ext z; simp [and_comm]

lemma nu_compat (g : Met S) (i j : X) {B : Set X} (hB : MeasurableSet B) (hi : B ⊆ (S.a i).source) (hj : B ⊆ (S.a j).source) :
    nu g i B = nu g j B := by
  have hd : S.a i '' B ⊆ S.dom i j := by rintro _ ⟨x, hx, rfl⟩; exact RS.mem_dom (hi hx) (hj hx)
  have e : S.a j '' B = S.T i j '' (S.a i '' B) := by
    rw [image_image]
    exact image_congr fun x hx => (RS.T_ap j (hi hx)).symm
  rw [nu_apply g i hB hi, nu_apply g j hB hj, e,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (img_meas S i hB hi)
      (fun z hz => (((RS.T_hol (hd hz)).restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt) ((RS.T_inj i j).mono hd)]
  refine setLIntegral_congr_fun (img_meas S i hB hi) fun z hz => ?_
  have h1 := g.tr i j z (hd hz)
  have h3 : ‖deriv (S.T i j) z‖ ≠ 0 := norm_ne_zero_iff.2 (RS.T_ne (hd hz))
  have h2 : 0 < ‖deriv (S.T i j) z‖ ^ 2 := by have := norm_pos_iff.2 (RS.T_ne (hd hz)); positivity
  rw [det_hol (RS.T_hol (hd hz)), abs_of_pos h2, ← ENNReal.ofReal_mul h2.le, Real.exp_neg, Real.exp_neg, h1]
  congr 1
  field_simp

lemma nu_source (g : Met S) (j : X) : nu g j (S.a j).sourceᶜ = 0 := by
  rw [nu, Measure.map_apply_of_aemeasurable (symm_meas' g j) (S.a j).open_source.measurableSet.compl]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply₀' (S.a j).open_target.measurableSet.nullMeasurableSet]
  convert measure_empty (μ := (volume : Measure ℂ))
  ext z; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun h hz => h ((S.a j).map_target hz)

/-- The area measure. -/
theorem area [CompactSpace X] [Nonempty X] (g : Met S) : ∃ μ : Measure X, ∀ j, μ.restrict (S.a j).source = nu g j := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (S.a x).source) (fun x => (S.a x).open_source)
    (fun x _ => mem_iUnion.2 ⟨x, S.mem x⟩)
  have htn : (t : Set X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.1 (ht (mem_univ x)); exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := t.countable_toSet.exists_eq_range htn
  have cov : ⋃ n, (S.a (e n)).source = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨n, rfl⟩ : i ∈ range e := he ▸ hi
    exact mem_iUnion.2 ⟨n, hx⟩
  let P := disjointed fun n => (S.a (e n)).source
  have hPm : ∀ n, MeasurableSet (P n) := fun n => MeasurableSet.disjointed (fun n => (S.a (e n)).open_source.measurableSet) n
  have hPs : ∀ n, P n ⊆ (S.a (e n)).source := fun n => disjointed_subset _ n
  have hPd : Pairwise (Disjoint on P) := disjoint_disjointed _
  have hPu : ⋃ n, P n = univ := by rw [iUnion_disjointed, cov]
  refine ⟨Measure.sum fun n => (nu g (e n)).restrict (P n), fun j => ?_⟩
  ext B hB
  have hsj := (S.a j).open_source.measurableSet
  rw [Measure.restrict_apply hB, Measure.sum_apply _ (hB.inter hsj)]
  have h1 : ∀ n, (nu g (e n)).restrict (P n) (B ∩ (S.a j).source) = nu g j (B ∩ (S.a j).source ∩ P n) := by
    intro n
    rw [Measure.restrict_apply (hB.inter hsj)]
    exact nu_compat g _ _ ((hB.inter hsj).inter (hPm n)) (inter_subset_right.trans (hPs n))
      (inter_subset_left.trans inter_subset_right)
  simp only [h1]
  rw [← measure_iUnion (fun m n h => (hPd h).mono inter_subset_right inter_subset_right) (fun n => (hB.inter hsj).inter (hPm n)),
    ← inter_iUnion, hPu, inter_univ]
  exact measure_inter_conull (nu_source g j)

lemma nu_int (g : Met S) (j : X) {f : X → ℂ} (hf : AEStronglyMeasurable f (nu g j)) :
    ∫ x, f x ∂(nu g j) = ∫ z in (S.a j).target, (Real.exp (-g.w j z) : ℂ) * f ((S.a j).symm z) := by
  rw [nu, integral_map (symm_meas' g j) hf, integral_withDensity_eq_integral_toReal_smul₀ (dens_meas g j)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, real_smul]

lemma nu_integrable (g : Met S) (j : X) {f : X → ℂ} (hf : AEStronglyMeasurable f (nu g j)) :
    Integrable f (nu g j) ↔ IntegrableOn (fun z => (Real.exp (-g.w j z) : ℂ) * f ((S.a j).symm z)) (S.a j).target := by
  rw [nu, integrable_map_measure hf (symm_meas' g j), integrable_withDensity_iff_integrable_smul₀' (dens_meas g j)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, real_smul]

end FanoC
end

/-! ### Part: Frm -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace FanoC
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Smooth forms `c dz`. -/
structure IsForm (S : RS X) (c : X → ℂ → ℂ) : Prop where
  sm : ∀ i, ∀ z ∈ (S.a i).target, ContDiffAt ℝ ∞ (c i) z
  tr : ∀ i j z, z ∈ S.dom i j → c i z = c j (S.T i j z) * deriv (S.T i j) z

/-- Smooth functions. -/
def SmF (S : RS X) (f : X → ℂ) : Prop := ∀ i, ∀ z ∈ (S.a i).target, ContDiffAt ℝ ∞ (fun y => f ((S.a i).symm y)) z

/-- The complex-valued exponential of the weight. -/
noncomputable def Met.E (g : Met S) (i : X) (z : ℂ) : ℂ := (Real.exp (g.w i z) : ℂ)
lemma Met.E_sm (g : Met S) {i : X} {z : ℂ} (hz : z ∈ (S.a i).target) : ContDiffAt ℝ ∞ (g.E i) z :=
  ofRealCLM.contDiff.contDiffAt.comp z (Real.contDiff_exp.contDiffAt.comp z (g.sm i z hz))
lemma Met.E_ne (g : Met S) (i : X) (z : ℂ) : g.E i z ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
lemma Met.E_tr (g : Met S) {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) :
    g.E j (S.T i j z) = g.E i z * (deriv (S.T i j) z * conj (deriv (S.T i j) z)) := by
  rw [Met.E, g.tr i j z hz, mul_conj, normSq_eq_norm_sq, Met.E]; push_cast; rfl

lemma cont_of_charts {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (h : ∀ x, ContinuousAt (fun z => f ((S.a x).symm z)) (S.a x x)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 := (h x).comp ((S.a x).continuousAt (S.mem x))
  refine h1.congr ?_
  filter_upwards [(S.a x).open_source.mem_nhds (S.mem x)] with y hy
  simp [(S.a x).left_inv hy]

/-- The function `*∂̄c`. -/
noncomputable def Lam (g : Met S) (c : X → ℂ → ℂ) (x : X) : ℂ := g.E x (S.a x x) * db (c x) (S.a x x)

lemma form_db {c : X → ℂ → ℂ} (hc : IsForm S c) {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) :
    db (c i) z = db (c j) (S.T i j z) * conj (deriv (S.T i j) z) * deriv (S.T i j) z := by
  have h1 : c i =ᶠ[𝓝 z] fun y => c j (S.T i j y) * deriv (S.T i j) y := by
    filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy using hc.tr i j y hy
  have d1 := cd_diff (hc.sm j _ (RS.T_mem hz).1)
  rw [db_congr h1, db_mul (f := fun y => c j (S.T i j y)) (d1.comp z ((RS.T_hol hz).restrictScalars ℝ)) (cd_diff (RS.T_cd' hz)),
    db_comp d1 (RS.T_hol hz), db_hol (RS.T_hol' hz)]
  ring

lemma Lam_eq (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) {j x : X} (hx : x ∈ (S.a j).source) :
    Lam g c x = g.E j (S.a j x) * db (c j) (S.a j x) := by
  have hz := RS.mem_dom (S := S) (S.mem x) hx
  have h1 := g.E_tr hz
  rw [RS.T_ap j (S.mem x)] at h1
  rw [Lam, form_db hc hz, RS.T_ap j (S.mem x), h1]; ring

lemma Lam_cont (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) : Continuous (Lam g c) := by
  refine cont_of_charts (S := S) fun x => ?_
  have hz := (S.a x).map_source (S.mem x)
  have h : ContinuousAt (fun z => g.E x z * db (c x) z) (S.a x x) :=
    ((g.E_sm hz).mul (cd_db (hc.sm x _ hz))).continuousAt
  refine h.congr ?_
  filter_upwards [(S.a x).open_target.mem_nhds hz] with z hz
  rw [Lam_eq g hc ((S.a x).map_target hz), (S.a x).right_inv hz]

lemma IsForm.mul {c : X → ℂ → ℂ} (hc : IsForm S c) {f : X → ℂ} (hf : SmF S f) :
    IsForm S fun i z => f ((S.a i).symm z) * c i z where
  sm i z hz := (hf i z hz).mul (hc.sm i z hz)
  tr i j z hz := by rw [hc.tr i j z hz, RS.T_symm hz]; ring
lemma IsForm.add {c d : X → ℂ → ℂ} (hc : IsForm S c) (hd : IsForm S d) : IsForm S (c + d) where
  sm i z hz := (hc.sm i z hz).add (hd.sm i z hz)
  tr i j z hz := by simp only [Pi.add_apply]; rw [hc.tr i j z hz, hd.tr i j z hz]; ring
lemma IsForm.smul {c : X → ℂ → ℂ} (hc : IsForm S c) (k : ℂ) : IsForm S (k • c) where
  sm i z hz := contDiffAt_const.mul (hc.sm i z hz)
  tr i j z hz := by simp only [Pi.smul_apply, smul_eq_mul]; rw [hc.tr i j z hz]; ring
lemma IsForm.zero : IsForm S (0 : X → ℂ → ℂ) where
  sm _ _ _ := contDiffAt_const
  tr i j z hz := by simp

open Classical in
/-- Extension by zero of a form given in one chart. -/
noncomputable def ext1 (S : RS X) (j : X) (φ : ℂ → ℂ) (i : X) (z : ℂ) : ℂ :=
  if (S.a i).symm z ∈ (S.a j).source then φ (S.T i j z) * deriv (S.T i j) z else 0
open Classical in
/-- Extension by zero of a function given in one chart. -/
noncomputable def ext0 (S : RS X) (j : X) (φ : ℂ → ℂ) (x : X) : ℂ := if x ∈ (S.a j).source then φ (S.a j x) else 0

/-- Compact subsets of a chart. -/
lemma chart_cpt {j : X} {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ (S.a j).target) : IsCompact ((S.a j).symm '' K) :=
  hK.image_of_continuousOn ((S.a j).continuousOn_symm.mono hs)

lemma ext_far [T2Space X] {j : X} {φ : ℂ → ℂ} (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (S.a j).target) {x : X}
    (hx : x ∉ (S.a j).source) : ∀ᶠ y in 𝓝 x, y ∈ (S.a j).source → φ (S.a j y) = 0 := by
  have h1 : x ∉ (S.a j).symm '' tsupport φ := by
    rintro ⟨z, hz, rfl⟩; exact hx ((S.a j).map_target (hs hz))
  filter_upwards [(chart_cpt hc hs).isClosed.isOpen_compl.mem_nhds h1] with y hy hj
  by_contra h
  exact hy ⟨S.a j y, subset_tsupport _ h, (S.a j).left_inv hj⟩

lemma ext1_form [T2Space X] {j : X} {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (S.a j).target) : IsForm S (ext1 S j φ) where
  sm i z hz := by
    by_cases h : (S.a i).symm z ∈ (S.a j).source
    · have hd : z ∈ S.dom i j := ⟨hz, h⟩
      refine ((hφ.contDiffAt.comp z (RS.T_cd hd)).mul (RS.T_cd' hd)).congr_of_eventuallyEq ?_
      filter_upwards [(RS.dom_open i j).mem_nhds hd] with y hy
      simp only [ext1, if_pos (show (S.a i).symm y ∈ (S.a j).source from hy.2), comp_apply]
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [((S.a i).symm.continuousAt hz).eventually (ext_far hc hs h)] with y hy
      rw [ext1]
      split_ifs with h2
      · rw [RS.T, hy h2, zero_mul]
      · rfl
  tr i k z hz := by
    have hm := RS.T_symm hz
    by_cases h : (S.a i).symm z ∈ (S.a j).source
    · rw [ext1, ext1, if_pos h, if_pos (hm ▸ h)]
      have hj : z ∈ S.dom i j := ⟨hz.1, h⟩
      have hk : S.T i k z ∈ S.dom k j := ⟨(RS.T_mem hz).1, by rw [mem_preimage, RS.T_symm hz]; exact h⟩
      have e : S.T i j =ᶠ[𝓝 z] S.T k j ∘ S.T i k := by
        filter_upwards [(RS.dom_open i k).mem_nhds hz] with y hy
        simp only [comp_apply, RS.T]
        rw [(S.a k).left_inv hy.2]
      rw [e.deriv_eq, e.eq_of_nhds, comp_apply, deriv_comp z (RS.T_hol hk) (RS.T_hol hz)]; ring
    · rw [ext1, ext1, if_neg h, if_neg (hm ▸ h), zero_mul]

lemma ext0_sm [T2Space X] {j : X} {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (S.a j).target) : SmF S (ext0 S j φ) := by
  intro i z hz
  by_cases h : (S.a i).symm z ∈ (S.a j).source
  · have hd : z ∈ S.dom i j := ⟨hz, h⟩
    refine (hφ.contDiffAt.comp z (RS.T_cd hd)).congr_of_eventuallyEq ?_
    filter_upwards [(RS.dom_open i j).mem_nhds hd] with y hy
    simp only [ext0, if_pos (show (S.a i).symm y ∈ (S.a j).source from hy.2), comp_apply, RS.T]
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [((S.a i).symm.continuousAt hz).eventually (ext_far hc hs h)] with y hy
    rw [ext0]
    split_ifs with h2
    · exact hy h2
    · rfl

lemma SmF.cont {f : X → ℂ} (hf : SmF S f) : Continuous f :=
  cont_of_charts (S := S) fun x => (hf x _ ((S.a x).map_source (S.mem x))).continuousAt

/-- A bump function near a point. -/
lemma bump [T2Space X] (x : X) : ∃ (b : X → ℂ) (K : Set X), SmF S b ∧ IsCompact K ∧ K ⊆ (S.a x).source ∧ (∀ y ∉ K, b y = 0) ∧
    b x = 1 ∧ ∀ y, ∃ r : ℝ, 0 ≤ r ∧ b y = r := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (S.a x).open_target _ ((S.a x).map_source (S.mem x))
  let β : ContDiffBump (S.a x x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : ℂ → ℂ := fun z => (β z : ℂ)
  have sub : tsupport φ ⊆ closedBall (S.a x x) (r / 2) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have : z ∈ support β := fun h => hz (by simp [φ, h])
    rw [β.support_eq] at this; exact ball_subset_closedBall this
  have hc : HasCompactSupport φ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub
  have hs' : tsupport φ ⊆ (S.a x).target := sub.trans ((closedBall_subset_ball (by linarith)).trans hs)
  refine ⟨ext0 S x φ, (S.a x).symm '' tsupport φ, ext0_sm (ofRealCLM.contDiff.comp β.contDiff) hc hs', chart_cpt hc hs', ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (S.a x).map_target (hs' hz)
  · intro y hy
    rw [ext0]; split_ifs with h
    · by_contra h2; exact hy ⟨_, subset_tsupport _ h2, (S.a x).left_inv h⟩
    · rfl
  · rw [ext0, if_pos (S.mem x)]; simp only [φ]
    rw [β.one_of_mem_closedBall (mem_closedBall_self (by positivity))]; simp
  · intro y; rw [ext0]; split_ifs
    · exact ⟨_, β.nonneg, rfl⟩
    · exact ⟨0, le_rfl, by simp⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- The measure is the area measure of the metric. -/
def IsArea (g : Met S) (μ : Measure X) : Prop := ∀ j, μ.restrict (S.a j).source = nu g j

lemma area_finite [CompactSpace X] {g : Met S} {μ : Measure X} (hμ : IsArea g μ) : IsFiniteMeasure μ := by
  have : IsLocallyFiniteMeasure μ := by
    refine ⟨fun x => ?_⟩
    have hz := (S.a x).map_source (S.mem x)
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (S.a x).open_target _ hz
    have hs' : closedBall (S.a x x) (r / 2) ⊆ (S.a x).target := (closedBall_subset_ball (by linarith)).trans hs
    let U := (S.a x).source ∩ S.a x ⁻¹' ball (S.a x x) (r / 2)
    have hU : IsOpen U := (S.a x).isOpen_inter_preimage isOpen_ball
    refine ⟨U, hU.mem_nhds ⟨S.mem x, mem_ball_self (by positivity)⟩, ?_⟩
    have h1 : μ U = nu g x U := by rw [← hμ x, Measure.restrict_apply hU.measurableSet, inter_eq_left.2 inter_subset_left]
    rw [h1, nu_apply g x hU.measurableSet inter_subset_left]
    have h2 : S.a x '' U ⊆ closedBall (S.a x x) (r / 2) := by rintro _ ⟨y, hy, rfl⟩; exact ball_subset_closedBall hy.2
    refine (lintegral_mono_set h2).trans_lt ?_
    have h3 : IntegrableOn (fun z => Real.exp (-g.w x z)) (closedBall (S.a x x) (r / 2)) :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun z hz =>
        (Real.continuous_exp.continuousAt.comp (g.sm x z (hs' hz)).continuousAt.neg).continuousWithinAt
    exact h3.lintegral_lt_top
  exact inferInstance

lemma area_int {g : Met S} {μ : Measure X} (hμ : IsArea g μ) (j : X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫ x in (S.a j).source, f x ∂μ = ∫ z in (S.a j).target, (Real.exp (-g.w j z) : ℂ) * f ((S.a j).symm z) := by
  rw [hμ j, nu_int g j (by rw [← hμ j]; exact hf.restrict)]

/-- Stokes, for a form supported in one chart. -/
lemma stokes_loc [T2Space X] {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {c : X → ℂ → ℂ} (hc : IsForm S c) {j : X} {K : Set X}
    (hK : IsCompact K) (hs : K ⊆ (S.a j).source) (h0 : ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ K → c i z = 0) :
    ∫ x, Lam g c x ∂μ = 0 := by
  have hL : ∀ x ∉ K, Lam g c x = 0 := by
    intro x hx
    have hz := (S.a x).map_source (S.mem x)
    have e : c x =ᶠ[𝓝 (S.a x x)] fun _ => 0 := by
      have h1 : ContinuousAt (S.a x).symm (S.a x x) := (S.a x).symm.continuousAt hz
      have h2 : Kᶜ ∈ 𝓝 ((S.a x).symm (S.a x x)) := by
        rw [(S.a x).left_inv (S.mem x)]; exact hK.isClosed.isOpen_compl.mem_nhds hx
      filter_upwards [h1 h2, (S.a x).open_target.mem_nhds hz] with z hz1 hz2 using h0 x z hz2 hz1
    rw [Lam, db_congr e, db_const, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (S.a j).source) (fun x hx => hL x fun h => hx (hs h)),
    area_int hμ j (Lam_cont g hc).aestronglyMeasurable]
  set L := S.a j '' K
  have hLc : IsCompact L := hK.image_of_continuousOn ((S.a j).continuousOn.mono hs)
  have hLt : L ⊆ (S.a j).target := by rintro _ ⟨x, hx, rfl⟩; exact (S.a j).map_source (hs hx)
  let φ : ℂ → ℂ := (S.a j).target.indicator (c j)
  have hφ0 : ∀ z ∉ L, φ z = 0 := by
    intro z hz
    by_cases h : z ∈ (S.a j).target
    · rw [show φ z = c j z from indicator_of_mem h _]
      exact h0 j z h fun h2 => hz ⟨_, h2, (S.a j).right_inv h⟩
    · exact indicator_of_notMem h _
  have hφ : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases h : z ∈ (S.a j).target
    · refine (hc.sm j z h).congr_of_eventuallyEq ?_
      filter_upwards [(S.a j).open_target.mem_nhds h] with y hy using indicator_of_mem hy _
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hLc.isClosed.isOpen_compl.mem_nhds fun h2 => h (hLt h2)] with y hy using hφ0 y hy
  have hφc : HasCompactSupport φ := HasCompactSupport.intro hLc hφ0
  have hz0 : ∀ z ∉ (S.a j).target, db φ z = 0 := by
    intro z hz
    have hL2 : z ∉ L := fun h => hz (hLt h)
    by_contra h
    have hsub : support φ ⊆ L := fun y hy => by_contra fun h3 => hy (hφ0 y h3)
    exact hL2 (closure_minimal hsub hLc.isClosed (db_supp h))
  rw [← int_db hφ hφc, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz0]
  · refine setIntegral_congr_fun (S.a j).open_target.measurableSet fun z hz => ?_
    have e : φ =ᶠ[𝓝 z] c j := by
      filter_upwards [(S.a j).open_target.mem_nhds hz] with y hy using indicator_of_mem hy _
    rw [Lam_eq g hc ((S.a j).map_target hz), (S.a j).right_inv hz, db_congr e, ← mul_assoc, Met.E, ← ofReal_mul, ← Real.exp_add]
    simp

/-- Stokes on a compact surface. -/
theorem stokes [T2Space X] [CompactSpace X] {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {c : X → ℂ → ℂ} (hc : IsForm S c) :
    ∫ x, Lam g c x ∂μ = 0 := by
  haveI := area_finite hμ
  choose b K hb hK hKs hb0 hb1 hbr using fun x => bump (S := S) x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | b x y ≠ 0}) (fun x => isOpen_ne.preimage (hb x).cont)
    (fun x _ => mem_iUnion.2 ⟨x, by simp [hb1 x]⟩)
  let s : X → ℂ := fun y => ∑ x ∈ t, b x y
  have hs0 : ∀ y, s y ≠ 0 := by
    intro y
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    choose r hr hbr' using fun x => hbr x y
    have e : s y = ((∑ x ∈ t, r x : ℝ) : ℂ) := by simp [s, hbr']
    rw [e, ofReal_ne_zero]
    have : r x ≠ 0 := fun h => hy (by rw [hbr' x, h]; simp)
    exact (Finset.sum_pos' (fun i _ => hr i) ⟨x, hx, lt_of_le_of_ne (hr x) this.symm⟩).ne'
  have hsS : SmF S s := fun i z hz => ContDiffAt.sum fun x _ => hb x i z hz
  let d : X → X → ℂ → ℂ := fun x i z => (b x ((S.a i).symm z) * (s ((S.a i).symm z))⁻¹) * c i z
  have hd : ∀ x, IsForm S (d x) := fun x =>
    hc.mul (f := fun y => b x y * (s y)⁻¹) fun i z hz => (hb x i z hz).mul ((hsS i z hz).inv (hs0 _))
  have hsum : ∀ y, Lam g c y = ∑ x ∈ t, Lam g (d x) y := by
    intro y
    have hz := (S.a y).map_source (S.mem y)
    have e : c y = fun z => ∑ x ∈ t, d x y z := by
      funext z
      simp only [d]
      rw [← Finset.sum_mul, ← Finset.sum_mul, mul_inv_cancel₀ (hs0 _), one_mul]
    simp only [Lam]
    rw [← Finset.mul_sum, ← db_sum _ fun x _ => cd_diff ((hd x).sm y _ hz), ← e]
  simp only [hsum]
  rw [integral_finset_sum _ fun x _ => (Lam_cont g (hd x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_eq_zero fun x _ => stokes_loc hμ (hd x) (hK x) (hKs x) fun i z _ h => ?_
  simp [d, hb0 x _ h]

end FanoC
end

/-! ### Part: Boc -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace FanoC
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- The weight as a complex-valued function. -/
noncomputable def Met.W (g : Met S) (i : X) (z : ℂ) : ℂ := (g.w i z : ℂ)
lemma Met.W_sm (g : Met S) {i : X} {z : ℂ} (hz : z ∈ (S.a i).target) : ContDiffAt ℝ ∞ (g.W i) z :=
  ofRealCLM.contDiff.contDiffAt.comp z (g.sm i z hz)
lemma Met.dz_E (g : Met S) {i : X} {z : ℂ} (hz : z ∈ (S.a i).target) : dz (g.E i) z = g.E i z * dz (g.W i) z := by
  have e : g.E i = fun y => Complex.exp (g.W i y) := by funext y; simp [Met.E, Met.W]
  rw [e, dz_outer Complex.differentiableAt_exp (cd_diff (g.W_sm hz)), Complex.deriv_exp]
lemma Met.db_E (g : Met S) {i : X} {z : ℂ} (hz : z ∈ (S.a i).target) : db (g.E i) z = g.E i z * db (g.W i) z := by
  have e : g.E i = fun y => Complex.exp (g.W i y) := by funext y; simp [Met.E, Met.W]
  rw [e, db_outer Complex.differentiableAt_exp (cd_diff (g.W_sm hz)), Complex.deriv_exp]
lemma Met.db_W (g : Met S) {i : X} {z : ℂ} (hz : z ∈ (S.a i).target) : db (g.W i) z = conj (dz (g.W i) z) := by
  have e : g.W i = fun y => conj (g.W i y) := by funext y; simp [Met.W]
  conv_lhs => rw [e]
  exact db_conj (cd_diff (g.W_sm hz))
lemma Met.E_conj (g : Met S) (i : X) (z : ℂ) : conj (g.E i z) = g.E i z := conj_ofReal _

/-- The curvature density. -/
noncomputable def Met.k (g : Met S) (i : X) (z : ℂ) : ℂ := db (dz (g.W i)) z

lemma Met.dzW_tr (g : Met S) {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) :
    dz (g.W i) z = dz (g.W j) (S.T i j z) * deriv (S.T i j) z - deriv (deriv (S.T i j)) z / deriv (S.T i j) z := by
  have h1 : (fun y => g.E j (S.T i j y)) =ᶠ[𝓝 z] fun y => g.E i y * (deriv (S.T i j) y * conj (deriv (S.T i j) y)) := by
    filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy using g.E_tr hy
  have dT := cd_diff (RS.T_cd' hz)
  have h2 := dz_congr h1
  rw [dz_comp (cd_diff (g.E_sm (RS.T_mem hz).1)) (RS.T_hol hz), dz_mul (g := fun y => deriv (S.T i j) y * conj (deriv (S.T i j) y))
    (cd_diff (g.E_sm hz.1)) (dT.mul (diff_conj dT)), dz_mul dT (diff_conj dT), dz_conj dT, db_hol (RS.T_hol' hz), dz_hol (RS.T_hol' hz),
    g.dz_E hz.1, g.dz_E (RS.T_mem hz).1, g.E_tr hz] at h2
  have n1 := RS.T_ne hz
  have n2 : conj (deriv (S.T i j) z) ≠ 0 := (map_ne_zero _).2 n1
  have n3 := g.E_ne i z
  have h3 : (g.E i z * conj (deriv (S.T i j) z)) * (dz (g.W j) (S.T i j z) * deriv (S.T i j) z * deriv (S.T i j) z)
      = (g.E i z * conj (deriv (S.T i j) z)) * (dz (g.W i) z * deriv (S.T i j) z + deriv (deriv (S.T i j)) z) := by
    simp only [map_zero, mul_zero, add_zero] at h2
    linear_combination h2
  have h4 := mul_left_cancel₀ (mul_ne_zero n3 n2) h3
  field_simp
  linear_combination -h4

lemma Met.k_tr (g : Met S) {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) :
    g.k i z = g.k j (S.T i j z) * conj (deriv (S.T i j) z) * deriv (S.T i j) z := by
  let H : ℂ → ℂ := fun y => deriv (deriv (S.T i j)) y / deriv (S.T i j) y
  have hH : DifferentiableAt ℂ H z := by
    refine DifferentiableAt.div ?_ (RS.T_hol' hz) (RS.T_ne hz)
    exact ((analyticAt_iff_eventually_differentiableAt.2
      (by filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy using RS.T_hol' hy)).deriv).differentiableAt
  have h1 : dz (g.W i) =ᶠ[𝓝 z] fun y => dz (g.W j) (S.T i j y) * deriv (S.T i j) y + (-1) * H y := by
    filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy
    rw [g.dzW_tr hy]; simp only [H]; ring
  have d1 := cd_diff (cd_dz (g.W_sm (RS.T_mem hz).1))
  have d2 := RS.T_hol hz
  have d3 : DifferentiableAt ℝ (fun y => dz (g.W j) (S.T i j y)) z := d1.comp z (d2.restrictScalars ℝ)
  have d4 := cd_diff (RS.T_cd' hz)
  rw [Met.k, db_congr h1, db_add (d3.fun_mul d4) ((hH.restrictScalars ℝ).const_mul _), db_mul d3 d4, db_comp d1 d2,
    db_hol (RS.T_hol' hz), db_smul _ _ _ (hH.restrictScalars ℝ), db_hol hH, Met.k]
  ring

/-- The curvature function. -/
noncomputable def Met.K (g : Met S) (x : X) : ℂ := g.E x (S.a x x) * g.k x (S.a x x)

lemma Met.K_cont (g : Met S) : Continuous g.K := by
  refine cont_of_charts (S := S) fun x => ?_
  have hz := (S.a x).map_source (S.mem x)
  have h : ContinuousAt (fun z => g.E x z * g.k x z) (S.a x x) :=
    ((g.E_sm hz).mul (cd_db (cd_dz (g.W_sm hz)))).continuousAt
  refine h.congr ?_
  filter_upwards [(S.a x).open_target.mem_nhds hz] with z hz
  set y := (S.a x).symm z
  have hy : y ∈ (S.a x).source := (S.a x).map_target hz
  have hd := RS.mem_dom (S := S) (S.mem y) hy
  have e : S.a x y = z := (S.a x).right_inv hz
  have h1 := g.E_tr hd
  have h2 := g.k_tr hd
  rw [RS.T_ap x (S.mem y), e] at h1 h2
  rw [Met.K, h1, h2]; ring

/-- The squared norm of a form. -/
noncomputable def Nrm (g : Met S) (c : X → ℂ → ℂ) (x : X) : ℝ := Real.exp (g.w x (S.a x x)) * ‖c x (S.a x x)‖ ^ 2

lemma Nrm_eq (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) {j x : X} (hx : x ∈ (S.a j).source) :
    Nrm g c x = Real.exp (g.w j (S.a j x)) * ‖c j (S.a j x)‖ ^ 2 := by
  have hz := RS.mem_dom (S := S) (S.mem x) hx
  have h1 := g.tr _ _ _ hz
  have h2 := hc.tr _ _ _ hz
  rw [RS.T_ap j (S.mem x)] at h1 h2
  rw [Nrm, h1, h2, norm_mul]; ring

lemma Nrm_cont (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) : Continuous (Nrm g c) := by
  refine cont_of_charts (S := S) fun x => ?_
  have hz := (S.a x).map_source (S.mem x)
  have h : ContinuousAt (fun z => Real.exp (g.w x z) * ‖c x z‖ ^ 2) (S.a x x) :=
    (Real.continuous_exp.continuousAt.comp (g.sm x _ hz).continuousAt).mul ((hc.sm x _ hz).continuousAt.norm.pow 2)
  refine h.congr ?_
  filter_upwards [(S.a x).open_target.mem_nhds hz] with z hz
  rw [Nrm_eq g hc ((S.a x).map_target hz), (S.a x).right_inv hz]

/-- First boundary term. -/
noncomputable def QQ (g : Met S) (c : X → ℂ → ℂ) (i : X) (z : ℂ) : ℂ := conj (c i z) * dz (fun y => g.E i y * c i y) z
/-- Second boundary term. -/
noncomputable def PP (g : Met S) (c : X → ℂ → ℂ) (i : X) (z : ℂ) : ℂ := c i z * g.E i z * conj (db (c i) z)

lemma QQ_form (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) : IsForm S (QQ g c) where
  sm i z hz := (cd_conj (hc.sm i z hz)).mul (cd_dz ((g.E_sm hz).mul (hc.sm i z hz)))
  tr i j z hz := by
    let H : ℂ → ℂ := fun y => (conj (deriv (S.T i j) y))⁻¹
    have dT := cd_diff (RS.T_cd' hz)
    have n2 : conj (deriv (S.T i j) z) ≠ 0 := (map_ne_zero _).2 (RS.T_ne hz)
    have d1 : DifferentiableAt ℝ (fun y => g.E j y * c j y) (S.T i j z) :=
      (cd_diff (g.E_sm (RS.T_mem hz).1)).mul (cd_diff (hc.sm j _ (RS.T_mem hz).1))
    have d2 : DifferentiableAt ℝ (fun y => g.E j (S.T i j y) * c j (S.T i j y)) z := d1.comp z ((RS.T_hol hz).restrictScalars ℝ)
    have hi : DifferentiableAt ℂ (fun y => (deriv (S.T i j) y)⁻¹) z := (RS.T_hol' hz).inv (RS.T_ne hz)
    have eH : H = fun y => conj ((deriv (S.T i j) y)⁻¹) := by funext y; simp [H]
    have dH : DifferentiableAt ℝ H z := by rw [eH]; exact diff_conj (hi.restrictScalars ℝ)
    have zH : dz H z = 0 := by rw [eH, dz_conj (hi.restrictScalars ℝ), db_hol hi, map_zero]
    have h1 : (fun y => g.E i y * c i y) =ᶠ[𝓝 z] fun y => (g.E j (S.T i j y) * c j (S.T i j y)) * H y := by
      filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy
      have n1 := RS.T_ne hy
      have n2 : conj (deriv (S.T i j) y) ≠ 0 := (map_ne_zero _).2 n1
      rw [hc.tr i j y hy, g.E_tr hy]; simp only [H]; field_simp
    rw [QQ, QQ, dz_congr h1, dz_mul d2 dH, zH, dz_comp (f := fun y => g.E j y * c j y) d1 (RS.T_hol hz), hc.tr i j z hz, map_mul]
    simp only [H]; field_simp; ring

lemma PP_form (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) : IsForm S (PP g c) where
  sm i z hz := ((hc.sm i z hz).mul (g.E_sm hz)).mul (cd_conj (cd_db (hc.sm i z hz)))
  tr i j z hz := by
    rw [PP, PP, form_db hc hz, hc.tr i j z hz, g.E_tr hz]; simp only [map_mul, conj_conj]; ring

lemma boch_id (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) (x : X) :
    conj (Lam g (PP g c) x) - Lam g (QQ g c) x = Lam g c x * conj (Lam g c x) - g.K x * (g.E x (S.a x x) * (c x (S.a x x) * conj (c x (S.a x x))))
      - g.E x (S.a x x) ^ 2 * ((dz (c x) (S.a x x) + dz (g.W x) (S.a x x) * c x (S.a x x)) *
        conj (dz (c x) (S.a x x) + dz (g.W x) (S.a x x) * c x (S.a x x))) := by
  set z := S.a x x
  have hz : z ∈ (S.a x).target := (S.a x).map_source (S.mem x)
  have sc := hc.sm x z hz
  have dc := cd_diff sc
  have dE := cd_diff (g.E_sm hz)
  have dW := cd_diff (g.W_sm hz)
  have ddb := cd_diff (cd_db sc)
  have ddz := cd_diff (cd_dz sc)
  have ddW := cd_diff (cd_dz (g.W_sm hz))
  have h1 : db (PP g c x) z = (db (c x) z * g.E x z + c x z * (g.E x z * conj (dz (g.W x) z))) * conj (db (c x) z)
      + c x z * g.E x z * conj (dz (db (c x)) z) := by
    have : PP g c x = fun y => (c x y * g.E x y) * conj (db (c x) y) := rfl
    rw [this, db_mul (dc.fun_mul dE) (diff_conj ddb), db_mul dc dE, g.db_E hz, g.db_W hz, db_conj ddb]
  have e2 : dz (fun y => g.E x y * c x y) =ᶠ[𝓝 z] fun y => g.E x y * (dz (c x) y + dz (g.W x) y * c x y) := by
    filter_upwards [(S.a x).open_target.mem_nhds hz] with y hy
    rw [dz_mul (cd_diff (g.E_sm hy)) (cd_diff (hc.sm x y hy)), g.dz_E hy]; ring
  have h2 : db (QQ g c x) z = conj (dz (c x) z) * (g.E x z * (dz (c x) z + dz (g.W x) z * c x z))
      + conj (c x z) * (g.E x z * conj (dz (g.W x) z) * (dz (c x) z + dz (g.W x) z * c x z)
        + g.E x z * (db (dz (c x)) z + (g.k x z * c x z + dz (g.W x) z * db (c x) z))) := by
    have e : QQ g c x =ᶠ[𝓝 z] fun y => conj (c x y) * (g.E x y * (dz (c x) y + dz (g.W x) y * c x y)) := by
      filter_upwards [e2] with y hy; rw [QQ, hy]
    have d5 : DifferentiableAt ℝ (fun y => dz (c x) y + dz (g.W x) y * c x y) z := ddz.fun_add (ddW.fun_mul dc)
    rw [db_congr e, db_mul (diff_conj dc) (dE.fun_mul d5), db_mul dE d5, db_add ddz (ddW.fun_mul dc), db_mul ddW dc, db_conj dc, g.db_E hz, g.db_W hz,
      Met.k]
  have comm : dz (db (c x)) z = db (dz (c x)) z := by
    have sd : ∀ v u : ℂ, fderiv ℝ (fun y => fderiv ℝ (c x) y v) z u = fderiv ℝ (fderiv ℝ (c x)) z u v := by
      intro v u
      have h3 : DifferentiableAt ℝ (fderiv ℝ (c x)) z := (sc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have := (h3.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
      rw [this]; simp
    have sy : fderiv ℝ (fderiv ℝ (c x)) z 1 I = fderiv ℝ (fderiv ℝ (c x)) z I 1 :=
      (sc.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)).eq 1 I
    have f1 : DifferentiableAt ℝ (fun y => fderiv ℝ (c x) y 1) z := cd_diff (cd_fd sc 1)
    have f2 : DifferentiableAt ℝ (fun y => fderiv ℝ (c x) y I) z := cd_diff (cd_fd sc I)
    have a1 : ∀ u, fderiv ℝ (db (c x)) z u = (1/2) * (fderiv ℝ (fderiv ℝ (c x)) z u 1 + I * fderiv ℝ (fderiv ℝ (c x)) z u I) := by
      intro u
      have : db (c x) = fun y => (1/2) * (fderiv ℝ (c x) y 1 + I * fderiv ℝ (c x) y I) := rfl
      rw [this, fderiv_const_mul (f1.fun_add (f2.const_mul I)), fderiv_fun_add f1 (f2.const_mul I), fderiv_const_mul f2]
      simp [sd]; ring
    have a2 : ∀ u, fderiv ℝ (dz (c x)) z u = (1/2) * (fderiv ℝ (fderiv ℝ (c x)) z u 1 - I * fderiv ℝ (fderiv ℝ (c x)) z u I) := by
      intro u
      have : dz (c x) = fun y => (1/2) * (fderiv ℝ (c x) y 1 - I * fderiv ℝ (c x) y I) := rfl
      rw [this, fderiv_const_mul (f1.fun_sub (f2.const_mul I)), fderiv_fun_sub f1 (f2.const_mul I), fderiv_const_mul f2]
      simp [sd]
    rw [dz, a1, a1, db, a2, a2, sy]; ring
  have kr : Lam g c x = g.E x z * db (c x) z := rfl
  rw [show Lam g (PP g c) x = g.E x z * db (PP g c x) z from rfl, show Lam g (QQ g c) x = g.E x z * db (QQ g c x) z from rfl, kr, h1, h2, comm,
    show g.K x = g.E x z * g.k x z from rfl]
  simp only [map_mul, map_add, conj_conj, g.E_conj]
  ring

variable [MeasurableSpace X] [BorelSpace X]

/-- The basic estimate. -/
theorem bochner [T2Space X] [CompactSpace X] [Nonempty X] {g : Met S} {μ : Measure X} (hμ : IsArea g μ) (hk : ∀ x, ∃ r : ℝ, 0 < r ∧ g.k x (S.a x x) = r) :
    ∃ C : ℝ, 0 < C ∧ ∀ c, IsForm S c → C * ∫ x, Nrm g c x ∂μ ≤ ∫ x, ‖Lam g c x‖ ^ 2 ∂μ := by
  haveI := area_finite hμ
  have hK : ∀ x, ∃ r : ℝ, 0 < r ∧ g.K x = r := by
    intro x
    obtain ⟨r, hr, h⟩ := hk x
    exact ⟨Real.exp (g.w x (S.a x x)) * r, by positivity, by rw [Met.K, h, Met.E]; push_cast; rfl⟩
  obtain ⟨x0, -, h0⟩ := isCompact_univ.exists_isMinOn univ_nonempty (continuous_re.comp g.K_cont).continuousOn
  have hp : 0 < (g.K x0).re := by obtain ⟨r, hr, h⟩ := hK x0; rw [h]; simpa using hr
  refine ⟨(g.K x0).re, hp, fun c hc => ?_⟩
  have ig : ∀ {f : X → ℝ}, Continuous f → Integrable f μ := fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ic : ∀ {f : X → ℂ}, Continuous f → Integrable f μ := fun hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cP := Lam_cont g (PP_form g hc)
  have cQ := Lam_cont g (QQ_form g hc)
  have z0 : ∫ x, (Lam g (PP g c) x - Lam g (QQ g c) x).re ∂μ = 0 := by
    have := (integral_re (𝕜 := ℂ) ((ic cP).sub (ic cQ)))
    simp only [Pi.sub_apply] at this
    refine Eq.trans this ?_
    rw [integral_sub (ic cP) (ic cQ), stokes hμ (PP_form g hc), stokes hμ (QQ_form g hc)]; simp
  have i1 : Integrable (fun x => ‖Lam g c x‖ ^ 2) μ := ig ((Lam_cont g hc).norm.pow 2)
  have i2 : Integrable (fun x => (g.K x0).re * Nrm g c x) μ := (ig (Nrm_cont g hc)).const_mul _
  rw [← integral_const_mul, ← sub_nonneg, ← integral_sub i1 i2, ← z0]
  refine integral_mono (ig (continuous_re.comp (cP.sub cQ))) (i1.sub i2) fun x => ?_
  obtain ⟨r, hr, h⟩ := hK x
  have h1 := congrArg Complex.re (boch_id g hc x)
  have h2 : (g.K x0).re ≤ r := by have := h0 (mem_univ x); simpa [h] using this
  set D := dz (c x) (S.a x x) + dz (g.W x) (S.a x x) * c x (S.a x x)
  have e3 : Lam g c x * conj (Lam g c x) - g.K x * (g.E x (S.a x x) * (c x (S.a x x) * conj (c x (S.a x x))))
      - g.E x (S.a x x) ^ 2 * (D * conj D) = ((‖Lam g c x‖ ^ 2 - r * Nrm g c x - Real.exp (g.w x (S.a x x)) ^ 2 * ‖D‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mul_conj, normSq_eq_norm_sq, h, Nrm, Met.E]; push_cast; ring
  rw [e3, ofReal_re, sub_re, conj_re] at h1
  have h4 : 0 ≤ Nrm g c x := by rw [Nrm]; positivity
  have h5 : 0 ≤ Real.exp (g.w x (S.a x x)) ^ 2 * ‖D‖ ^ 2 := by positivity
  simp only [sub_re]
  rw [h1]
  have := mul_le_mul_of_nonneg_right h2 h4
  linarith

end FanoC
end

/-! ### Part: Sol -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace FanoC

/-- Hahn-Banach and Riesz. -/
lemma riesz_ext {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : V →ₗ[ℂ] H) (l : V →ₗ[ℂ] ℂ) (C : ℝ) (h : ∀ v, ‖l v‖ ≤ C * ‖D v‖) : ∃ u : H, ∀ v, l v = ⟪u, D v⟫_ℂ := by
  have hk : LinearMap.ker D ≤ LinearMap.ker l := by
    intro v hv
    have := h v
    rw [LinearMap.mem_ker.1 hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let m0 : LinearMap.range D →ₗ[ℂ] ℂ := ((LinearMap.ker D).liftQ l hk).comp D.quotKerEquivRange.symm.toLinearMap
  have hm : ∀ v, m0 ⟨D v, v, rfl⟩ = l v := by
    intro v
    have : D.quotKerEquivRange.symm ⟨D v, v, rfl⟩ = (LinearMap.ker D).mkQ v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [m0, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    simp
  let m : LinearMap.range D →L[ℂ] ℂ := m0.mkContinuous C (by rintro ⟨_, v, rfl⟩; rw [hm]; exact h v)
  obtain ⟨M, hM, -⟩ := exists_extension_norm_eq (LinearMap.range D) m
  refine ⟨(InnerProductSpace.toDual ℂ H).symm M, fun v => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have := hM ⟨D v, v, rfl⟩
  rw [← hm v]; exact this.symm

lemma le_of_scale {L A B N : ℝ} (hA : 0 ≤ A) (hN : 0 ≤ N) (h : ∀ s : ℝ, 0 < s → L ≤ s * A + B * N ^ 2 / s) :
    L ≤ (A + B) * N := by
  rcases hN.eq_or_lt with rfl | hN
  · have h1 : ∀ s : ℝ, 0 < s → L ≤ s * A := fun s hs => by simpa using h s hs
    rw [mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := h1 (ε / (A + 1)) (by positivity)
    have h2 : ε / (A + 1) * A ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  · have := h N hN
    have e : N * A + B * N ^ 2 / N = (A + B) * N := by field_simp
    linarith

variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- The space of smooth forms. -/
def FormSp (S : RS X) : Submodule ℂ (X → ℂ → ℂ) where
  carrier := {c | IsForm S c}
  add_mem' h1 h2 := IsForm.add h1 h2
  zero_mem' := IsForm.zero
  smul_mem' k _ h := IsForm.smul h k

lemma Lam_add (g : Met S) {c d : X → ℂ → ℂ} (hc : IsForm S c) (hd : IsForm S d) (x : X) :
    Lam g (c + d) x = Lam g c x + Lam g d x := by
  have hz := (S.a x).map_source (S.mem x)
  rw [Lam, show (c + d) x = fun y => c x y + d x y from rfl, db_add (cd_diff (hc.sm x _ hz)) (cd_diff (hd.sm x _ hz)), Lam, Lam]; ring
lemma Lam_smul (g : Met S) {c : X → ℂ → ℂ} (hc : IsForm S c) (k : ℂ) (x : X) : Lam g (k • c) x = k * Lam g c x := by
  have hz := (S.a x).map_source (S.mem x)
  rw [Lam, show (k • c) x = fun y => k * c x y from rfl, db_smul _ _ _ (cd_diff (hc.sm x _ hz)), Lam]; ring

variable [MeasurableSpace X] [BorelSpace X]

lemma Nrm_chart {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] [CompactSpace X] (hμ : IsArea g μ) {c : X → ℂ → ℂ} (hc : IsForm S c) (p : X) :
    IntegrableOn (fun z => ‖c p z‖ ^ 2) (S.a p).target ∧ ∫ z in (S.a p).target, ‖c p z‖ ^ 2 ≤ ∫ x, Nrm g c x ∂μ := by
  have iN : Integrable (Nrm g c) μ := (Nrm_cont g hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iN' : Integrable (fun x => (Nrm g c x : ℂ)) μ := iN.ofReal
  have e : ∀ z ∈ (S.a p).target, (Real.exp (-g.w p z) : ℂ) * (Nrm g c ((S.a p).symm z) : ℂ) = ((‖c p z‖ ^ 2 : ℝ) : ℂ) := by
    intro z hz
    rw [Nrm_eq g hc ((S.a p).map_target hz), (S.a p).right_inv hz, ← ofReal_mul, ← mul_assoc, ← Real.exp_add]; simp
  have hT := (S.a p).open_target.measurableSet
  have h1 := (nu_integrable g p (f := fun x => (Nrm g c x : ℂ)) (by rw [← hμ p]; exact iN'.aestronglyMeasurable.restrict)).1
    (by rw [← hμ p]; exact iN'.restrict)
  have h2 : IntegrableOn (fun z => ((‖c p z‖ ^ 2 : ℝ) : ℂ)) (S.a p).target := h1.congr_fun e hT
  have h3 : IntegrableOn (fun z => ‖c p z‖ ^ 2) (S.a p).target :=
    (Integrable.re h2).congr (Eventually.of_forall fun z => ofReal_re _)
  refine ⟨h3, ?_⟩
  have h4 := area_int hμ p iN'.aestronglyMeasurable
  rw [setIntegral_congr_fun hT e, integral_complex_ofReal, integral_complex_ofReal, ofReal_inj] at h4
  rw [← h4]
  exact setIntegral_le_integral iN (Eventually.of_forall fun x => by rw [Nrm]; positivity)

/-- The operator `*∂̄` into `L²`. -/
lemma formD [CompactSpace X] (g : Met S) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ D : FormSp S →ₗ[ℂ] Lp ℂ 2 μ, (∀ c, (D c : X → ℂ) =ᵐ[μ] Lam g c.1) ∧ ∀ c, ‖D c‖ ^ 2 = ∫ x, ‖Lam g c.1 x‖ ^ 2 ∂μ := by
  have mL : ∀ c : FormSp S, MemLp (Lam g c.1) 2 μ := fun c =>
    (Lam_cont g c.2).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D : FormSp S →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun c => (mL c).toLp _
      map_add' := fun c d => by
        rw [← MemLp.toLp_add]; congr 1; funext x; exact Lam_add g c.2 d.2 x
      map_smul' := fun k c => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; congr 1; funext x; exact Lam_smul g c.2 k x }
  have hD : ∀ c, (D c : X → ℂ) =ᵐ[μ] Lam g c.1 := fun c => (mL c).coeFn_toLp
  refine ⟨D, hD, fun c => ?_⟩
  have h1 : ((‖D c‖ ^ 2 : ℝ) : ℂ) = ⟪D c, D c⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [L2.inner_def] at h1
  rw [← ofReal_inj, h1, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hD c] with x hx
  rw [hx, RCLike.inner_apply, mul_conj, normSq_eq_norm_sq]

lemma sq_bd (s a b : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ s * a ^ 2 + s⁻¹ * b ^ 2 := by
  have h3 : 0 ≤ s⁻¹ * (s * a - b) ^ 2 := mul_nonneg (inv_pos.2 hs).le (sq_nonneg _)
  have h4 : s⁻¹ * (s * a - b) ^ 2 = s * a ^ 2 + s⁻¹ * b ^ 2 - 2 * (a * b) := by field_simp; ring
  have h5 := mul_nonneg ha hb
  linarith

lemma cs_bd {α c : ℂ → ℂ} {T : Set ℂ} (hα : Continuous α) (hαc : HasCompactSupport α) (hs : tsupport α ⊆ T)
    (h1 : Integrable fun z => α z * c z) (h2 : IntegrableOn (fun z => ‖c z‖ ^ 2) T) (s : ℝ) (hs0 : 0 < s) :
    ‖∫ z, α z * c z‖ ≤ s * (∫ z, ‖α z‖ ^ 2) + s⁻¹ * ∫ z in T, ‖c z‖ ^ 2 := by
  have cA : HasCompactSupport fun z => ‖α z‖ ^ 2 := HasCompactSupport.intro hαc fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz]; simp
  have iA : Integrable fun z => ‖α z‖ ^ 2 := (hα.norm.pow 2).integrable_of_hasCompactSupport cA
  have hz : ∀ z ∉ T, α z * c z = 0 := fun z hz => by rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), zero_mul]
  have j1 : IntegrableOn (fun z => s * ‖α z‖ ^ 2) T := (iA.const_mul s).integrableOn
  have j2 : IntegrableOn (fun z => s⁻¹ * ‖c z‖ ^ 2) T := h2.const_mul s⁻¹
  have a1 : ‖∫ z, α z * c z‖ ≤ ∫ z in T, ‖α z * c z‖ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]; exact norm_integral_le_integral_norm _
  have a2 : ∫ z in T, ‖α z * c z‖ ≤ ∫ z in T, (s * ‖α z‖ ^ 2 + s⁻¹ * ‖c z‖ ^ 2) :=
    integral_mono h1.integrableOn.norm (j1.add j2) fun z => by
      simp only [norm_mul]; exact sq_bd s _ _ hs0 (norm_nonneg _) (norm_nonneg _)
  have a3 : ∫ z in T, (s * ‖α z‖ ^ 2 + s⁻¹ * ‖c z‖ ^ 2) = (∫ z in T, s * ‖α z‖ ^ 2) + ∫ z in T, s⁻¹ * ‖c z‖ ^ 2 := integral_add j1 j2
  have a4 : ∫ z in T, s * ‖α z‖ ^ 2 ≤ ∫ z, s * ‖α z‖ ^ 2 :=
    setIntegral_le_integral (iA.const_mul s) (Eventually.of_forall fun z => mul_nonneg hs0.le (sq_nonneg _))
  rw [integral_const_mul s, integral_const_mul s] at a4
  rw [integral_const_mul s, integral_const_mul s⁻¹] at a3
  linarith

lemma form_int {p : X} {α : ℂ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α) (hαs : tsupport α ⊆ (S.a p).target)
    {c : X → ℂ → ℂ} (hc : IsForm S c) : Integrable fun z => α z * c p z := by
  have h1 : IntegrableOn (fun z => α z * c p z) (tsupport α) :=
    ContinuousOn.integrableOn_compact hαc fun z hz => (hα.continuousAt.mul (hc.sm p z (hαs hz)).continuousAt).continuousWithinAt
  have h2 : support (fun z => α z * c p z) ⊆ tsupport α := fun z hz => subset_tsupport _ (left_ne_zero_of_mul hz)
  exact (integrableOn_iff_integrable_of_support_subset h2).1 h1

/-- The functional given by the data. -/
lemma formL {p : X} {α : ℂ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α) (hαs : tsupport α ⊆ (S.a p).target) :
    ∃ l : FormSp S →ₗ[ℂ] ℂ, ∀ c, l c = ∫ z, α z * c.1 p z := by
  refine ⟨{ toFun := fun c => ∫ z, α z * c.1 p z, map_add' := fun c d => ?_, map_smul' := fun k c => ?_ }, fun _ => rfl⟩
  · rw [← integral_add (form_int hα hαc hαs c.2) (form_int hα hαc hαs d.2)]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_add (α z) (c.1 p z) (d.1 p z))
  · rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_left_comm (α z) k (c.1 p z))

/-- Weak solutions of the Cauchy-Riemann equation with data in one chart. -/
theorem weak_sol [T2Space X] [CompactSpace X] [Nonempty X] {g : Met S} {μ : Measure X} (hμ : IsArea g μ)
    (hk : ∀ x, ∃ r : ℝ, 0 < r ∧ g.k x (S.a x x) = r) (p : X) {α : ℂ → ℂ} (hα : Continuous α) (hαc : HasCompactSupport α)
    (hαs : tsupport α ⊆ (S.a p).target) :
    ∃ u : X → ℂ, Measurable u ∧ Integrable u μ ∧ ∀ c, IsForm S c → ∫ x, u x * Lam g c x ∂μ = ∫ z, α z * c p z := by
  haveI := area_finite hμ
  obtain ⟨C, hC, hB⟩ := bochner hμ hk
  obtain ⟨D, hD, nD⟩ := formD g μ
  obtain ⟨l, hl⟩ := formL (S := S) hα hαc hαs
  set A := ∫ z, ‖α z‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hlA : ∀ c, ∀ s : ℝ, 0 < s → ‖l c‖ ≤ s * A + s⁻¹ * ∫ x, Nrm g c.1 x ∂μ := fun c s hs => by
    obtain ⟨i1, i2⟩ := Nrm_chart hμ c.2 p
    rw [hl]
    exact (cs_bd hα hαc hαs (form_int hα hαc hαs c.2) i1 s hs).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left i2 (inv_pos.2 hs).le))
  have bound : ∀ c, ‖l c‖ ≤ (A + C⁻¹) * ‖D c‖ := by
    intro c
    refine le_of_scale hA (norm_nonneg _) fun s hs => (hlA c s hs).trans ?_
    have h6 : ∫ x, Nrm g c.1 x ∂μ ≤ C⁻¹ * ‖D c‖ ^ 2 := by
      rw [nD, inv_mul_eq_div, le_div_iff₀ hC, mul_comm]; exact hB _ c.2
    have h7 : s⁻¹ * ∫ x, Nrm g c.1 x ∂μ ≤ s⁻¹ * (C⁻¹ * ‖D c‖ ^ 2) := by gcongr
    have h9 : s⁻¹ * (C⁻¹ * ‖D c‖ ^ 2) = C⁻¹ * ‖D c‖ ^ 2 / s := by ring
    linarith
  obtain ⟨v, hv⟩ := riesz_ext D l _ bound
  have mv : Measurable fun x => conj (v x) := Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable v).measurable
  have iv : Integrable (v : X → ℂ) μ := (Lp.memLp v).integrable (by norm_num)
  refine ⟨fun x => conj (v x), mv, iv.norm.mono' mv.aestronglyMeasurable (Eventually.of_forall fun x => by simp), fun c hc => ?_⟩
  have h1 := hv ⟨c, hc⟩
  rw [L2.inner_def, hl] at h1
  refine Eq.trans ?_ h1.symm
  refine integral_congr_ae ?_
  filter_upwards [hD ⟨c, hc⟩] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

end FanoC
end

/-! ### Part: Pol -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace FanoC
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Holomorphic near a point. -/
def HolAt (S : RS X) (f : X → ℂ) (x : X) : Prop := AnalyticAt ℂ (fun z => f ((S.a x).symm z)) (S.a x x)

lemma T_an {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : AnalyticAt ℂ (S.T i j) z :=
  analyticAt_iff_eventually_differentiableAt.2 (by filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy using RS.T_hol hy)

lemma an_chart {f : X → ℂ} {i j x : X} (hi : x ∈ (S.a i).source) (hj : x ∈ (S.a j).source)
    (h : AnalyticAt ℂ (fun z => f ((S.a i).symm z)) (S.a i x)) : AnalyticAt ℂ (fun z => f ((S.a j).symm z)) (S.a j x) := by
  have hd := RS.mem_dom (S := S) hj hi
  have h1 : AnalyticAt ℂ ((fun z => f ((S.a i).symm z)) ∘ S.T j i) (S.a j x) := by
    refine AnalyticAt.comp ?_ (T_an hd)
    rwa [RS.T_ap i hj]
  refine h1.congr ?_
  filter_upwards [(RS.dom_open j i).mem_nhds hd] with y hy
  simp only [comp_apply, RS.T_symm hy]

lemma holAt_iff {f : X → ℂ} {j x : X} (hj : x ∈ (S.a j).source) : HolAt S f x ↔ AnalyticAt ℂ (fun z => f ((S.a j).symm z)) (S.a j x) :=
  ⟨an_chart (S.mem x) hj, an_chart hj (S.mem x)⟩

lemma ev_chart {P : X → Prop} {j x : X} (hj : x ∈ (S.a j).source) : (∀ᶠ y in 𝓝 x, P y) ↔ ∀ᶠ z in 𝓝 (S.a j x), P ((S.a j).symm z) := by
  constructor
  · intro h
    have := (S.a j).symm.continuousAt ((S.a j).map_source hj)
    rw [ContinuousAt, (S.a j).left_inv hj] at this
    exact this.eventually h
  · intro h
    filter_upwards [((S.a j).continuousAt hj).eventually h, (S.a j).open_source.mem_nhds hj] with y hy hy2
    rwa [(S.a j).left_inv hy2] at hy

lemma HolAt.congr {f h : X → ℂ} {x : X} (hf : HolAt S f x) (e : f =ᶠ[𝓝 x] h) : HolAt S h x :=
  AnalyticAt.congr hf ((ev_chart (S.mem x)).1 e)

lemma HolAt.cont {f : X → ℂ} {x : X} (hf : HolAt S f x) : ContinuousAt f x := by
  have h1 := (ContinuousAt.comp (f := S.a x) (AnalyticAt.continuousAt hf) ((S.a x).continuousAt (S.mem x)))
  refine h1.congr ?_
  filter_upwards [(S.a x).open_source.mem_nhds (S.mem x)] with y hy
  simp [(S.a x).left_inv hy]

lemma HolAt.ev {f : X → ℂ} {x : X} (hf : HolAt S f x) : ∀ᶠ y in 𝓝 x, HolAt S f y := by
  have h1 := ((S.a x).continuousAt (S.mem x)).eventually (AnalyticAt.eventually_analyticAt hf)
  filter_upwards [h1, (S.a x).open_source.mem_nhds (S.mem x)] with y hy hy2
  exact (holAt_iff hy2).2 hy

/-- The chart function composed with a holomorphic function. -/
lemma holAt_of_chart {h : ℂ → ℂ} {j x : X} (hj : x ∈ (S.a j).source) (hh : AnalyticAt ℂ h (S.a j x)) :
    HolAt S (fun y => h (S.a j y)) x := by
  rw [holAt_iff hj]
  refine hh.congr ?_
  filter_upwards [(S.a j).open_target.mem_nhds ((S.a j).map_source hj)] with z hz
  rw [(S.a j).right_inv hz]

variable [MeasurableSpace X] [BorelSpace X]

lemma pre_meas (S : RS X) (j : X) {M : Set ℂ} (hM : MeasurableSet M) : MeasurableSet ((S.a j).source ∩ S.a j ⁻¹' M) := by
  have h := (continuousOn_iff_continuous_restrict.1 (S.a j).continuousOn).measurable hM
  have := (S.a j).open_source.measurableSet.subtype_image h
  convert this using 1
  ext z; simp [and_comm]

/-- Null sets in a chart are null on the surface. -/
lemma null_chart {g : Met S} {μ : Measure X} (hμ : IsArea g μ) (j : X) {N : Set ℂ} (hN : volume N = 0) :
    μ ((S.a j).source ∩ S.a j ⁻¹' N) = 0 := by
  let M := toMeasurable volume N
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hB := pre_meas S j hM
  refine measure_mono_null (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable volume N))) ?_
  have h1 : μ ((S.a j).source ∩ S.a j ⁻¹' M) = nu g j ((S.a j).source ∩ S.a j ⁻¹' M) := by
    rw [← hμ j, Measure.restrict_apply hB, inter_eq_left.2 inter_subset_left]
  rw [h1, nu_apply g j hB inter_subset_left]
  refine setLIntegral_measure_zero _ _ (measure_mono_null (t := M) ?_ (by rw [measure_toMeasurable, hN]))
  rintro _ ⟨y, hy, rfl⟩; exact hy.2

/-- Nonempty open sets have positive area. -/
lemma open_pos {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) : μ U ≠ 0 := by
  intro h
  let V := U ∩ (S.a x).source
  have hV : IsOpen V := hU.inter (S.a x).open_source
  have h1 : nu g x V = 0 := by
    rw [← hμ x, Measure.restrict_apply hV.measurableSet]
    exact measure_mono_null (fun y hy => hy.1.1) h
  have hVs : V ⊆ (S.a x).source := inter_subset_right
  rw [nu_apply g x hV.measurableSet hVs] at h1
  have hsub : S.a x '' V ⊆ (S.a x).target := by rintro _ ⟨y, hy, rfl⟩; exact (S.a x).map_source (hVs hy)
  rw [lintegral_eq_zero_iff' ((dens_meas g x).mono_measure (Measure.restrict_mono hsub le_rfl))] at h1
  have h2 : volume (S.a x '' V) = 0 := by
    have h3 : ∀ᵐ z ∂(volume.restrict (S.a x '' V)), False := by
      filter_upwards [h1] with z hz
      have : 0 < ENNReal.ofReal (Real.exp (-g.w x z)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
      exact this.ne' hz
    simpa [ae_iff] using h3
  have ho : IsOpen (S.a x '' V) := (S.a x).isOpen_image_of_subset_source hV hVs
  exact (ho.measure_pos volume ⟨_, mem_image_of_mem _ ⟨hx, S.mem x⟩⟩).ne' h2

/-- Two continuous functions which agree almost everywhere near a point. -/
lemma eq_of_ae {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {f h : X → ℂ} {x : X} {U : Set X} (hU : U ∈ 𝓝 x)
    (hf : ContinuousAt f x) (hh : ContinuousAt h x) (e : μ {y | y ∈ U ∧ f y ≠ h y} = 0) : f x = h x := by
  by_contra hne
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ U ∧ f y ≠ h y := (eventually_mem_set.2 hU).and (((hf.sub hh).eventually_ne (sub_ne_zero.2 hne)).mono fun y hy => sub_ne_zero.1 hy)
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 h1
  exact open_pos hμ hVo hxV (measure_mono_null hV e)

/-- Local regularity of weakly holomorphic functions. -/
lemma loc_reg [T2Space X] {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {f : X → ℂ} (q : X) {R : ℝ} (hR : 0 < R)
    (hs : ball (S.a q q) R ⊆ (S.a q).target) (hi : IntegrableOn (fun z => f ((S.a q).symm z)) (ball (S.a q q) R))
    (hw : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (S.a q q) R → ∫ z, f ((S.a q).symm z) * db φ z = 0) :
    ∃ (h : X → ℂ) (O : Set X), IsOpen O ∧ q ∈ O ∧ (∀ x ∈ O, HolAt S h x) ∧ O ⊆ (S.a q).source ∩ S.a q ⁻¹' ball (S.a q q) R ∧
      μ {y | y ∈ O ∧ f y ≠ h y} = 0 := by
  obtain ⟨G, hG, hGe⟩ := weyl hR hi hw
  refine ⟨fun y => G (S.a q y), (S.a q).source ∩ S.a q ⁻¹' ball (S.a q q) (R / 4), (S.a q).isOpen_inter_preimage isOpen_ball,
    ⟨S.mem q, mem_ball_self (by positivity)⟩, fun x hx => ?_, ?_, ?_⟩
  · exact holAt_of_chart hx.1 (hG.analyticAt (isOpen_ball.mem_nhds hx.2))
  · exact inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by linarith)))
  · rw [ae_restrict_iff' measurableSet_ball] at hGe
    refine measure_mono_null ?_ (null_chart hμ q (ae_iff.1 hGe))
    rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    refine ⟨hy1, ?_⟩
    simp only [mem_preimage, mem_setOf_eq, Classical.not_imp]
    exact ⟨hy2, by rwa [(S.a q).left_inv hy1]⟩

/-- The pairing with an extended test function. -/
lemma pair_test [T2Space X] {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (q : X) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (S.a q).target) :
    ∫ x, f x * Lam g (ext1 S q φ) x ∂μ = ∫ z, f ((S.a q).symm z) * db φ z := by
  have hF := ext1_form hφ hc hs
  have hT := (S.a q).open_target.measurableSet
  have e0 : ∀ z ∈ (S.a q).target, ext1 S q φ q =ᶠ[𝓝 z] φ := by
    intro z hz
    filter_upwards [(S.a q).open_target.mem_nhds hz] with y hy
    have hd : y ∈ S.dom q q := ⟨hy, (S.a q).map_target hy⟩
    have h2 : ∀ᶠ t in 𝓝 y, S.T q q t = t := by
      filter_upwards [(S.a q).open_target.mem_nhds hy] with t ht using (S.a q).right_inv ht
    rw [ext1, if_pos (show (S.a q).symm y ∈ (S.a q).source from hd.2), h2.self_of_nhds, EventuallyEq.deriv_eq (f := fun t => t) h2]; simp
  have z1 : ∀ x ∉ (S.a q).source, f x * Lam g (ext1 S q φ) x = 0 := by
    intro x hx
    have hz := (S.a x).map_source (S.mem x)
    have h1 := (ev_chart (S.mem x)).1 (ext_far (S := S) hc hs hx)
    have h2 : ext1 S q φ x =ᶠ[𝓝 (S.a x x)] fun _ => 0 := by
      filter_upwards [h1] with y hy
      rw [ext1]; split_ifs with h
      · rw [RS.T, hy h, zero_mul]
      · rfl
    rw [Lam, db_congr h2, db_const]; simp
  have z2 : ∀ z ∉ (S.a q).target, f ((S.a q).symm z) * db φ z = 0 := by
    intro z hz
    have : db φ z = 0 := by by_contra h; exact hz (hs (db_supp h))
    rw [this, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z1, ← setIntegral_eq_integral_of_forall_compl_eq_zero z2,
    area_int hμ q (f := fun x => f x * Lam g (ext1 S q φ) x) (hf.mul (Lam_cont g hF).aestronglyMeasurable)]
  refine setIntegral_congr_fun hT fun z hz => ?_
  rw [Lam_eq g hF ((S.a q).map_target hz), (S.a q).right_inv hz, db_congr (e0 z hz), Met.E]
  have : (Real.exp (-g.w q z) : ℂ) * (Real.exp (g.w q z) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  linear_combination (f ((S.a q).symm z) * db φ z) * this

lemma int_ball {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {f : X → ℂ} (hf : Integrable f μ) (q : X) {R : ℝ}
    (hs : closedBall (S.a q q) R ⊆ (S.a q).target) : IntegrableOn (fun z => f ((S.a q).symm z)) (ball (S.a q q) R) := by
  have h1 := (nu_integrable g q (by rw [← hμ q]; exact hf.aestronglyMeasurable.restrict)).1 (by rw [← hμ q]; exact hf.restrict)
  have h2 := h1.mono_set hs
  have h3 : ContinuousOn (fun z => g.E q z) (closedBall (S.a q q) R) := fun z hz => (g.E_sm (hs hz)).continuousAt.continuousWithinAt
  have h4 := h2.continuousOn_mul h3 (isCompact_closedBall _ _)
  refine (h4.mono_set ball_subset_closedBall).congr_fun (fun z _ => ?_) measurableSet_ball
  have : (Real.exp (-g.w q z) : ℂ) * (Real.exp (g.w q z) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  simp only [Met.E]
  linear_combination (f ((S.a q).symm z)) * this

/-- For every point there is a function with a simple pole there and no other pole. -/
theorem pole [T2Space X] [CompactSpace X] (g : Met S) (hk : ∀ x, ∃ r : ℝ, 0 < r ∧ g.k x (S.a x x) = r) (p : X) :
    ∃ (F : X → ℂ) (h : ℂ → ℂ), (∀ x, x ≠ p → HolAt S F x) ∧ AnalyticAt ℂ h (S.a p p) ∧
      ∀ᶠ y in 𝓝 p, y ≠ p → F y = (S.a p y - S.a p p)⁻¹ + h (S.a p y) := by
  haveI : Nonempty X := ⟨p⟩
  obtain ⟨μ, hμ⟩ := area g
  haveI := area_finite (S := S) (g := g) hμ
  set z0 := S.a p p
  have hz0 : z0 ∈ (S.a p).target := (S.a p).map_source (S.mem p)
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (S.a p).open_target _ hz0
  let β : ContDiffBump z0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ : ℂ → ℂ := fun z => (β z : ℂ)
  have sχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp β.contDiff
  have tχ : tsupport χ ⊆ closedBall z0 (r / 2) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have : z ∈ support β := fun h => hz (by simp [χ, h])
    rw [β.support_eq] at this; exact ball_subset_closedBall this
  have tχ' : tsupport χ ⊆ (S.a p).target := tχ.trans ((closedBall_subset_ball (by linarith)).trans hrs)
  have cχ : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) tχ
  have oχ : ∀ z ∈ ball z0 (r / 4), χ z = 1 := fun z hz => by
    simp only [χ]; rw [β.one_of_mem_closedBall (ball_subset_closedBall hz)]; simp
  let α : ℂ → ℂ := fun z => db χ z * (z - z0)⁻¹
  have α0 : ∀ z ∈ ball z0 (r / 4), α z = 0 := by
    intro z hz
    have : χ =ᶠ[𝓝 z] fun _ => 1 := by filter_upwards [isOpen_ball.mem_nhds hz] with y hy using oχ y hy
    simp only [α]; rw [db_congr this, db_const, zero_mul]
  have inv_cd : ∀ z, z ≠ z0 → ContDiffAt ℝ ∞ (fun y => (y - z0)⁻¹) z := fun z hz =>
    (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hz)
  have cα : Continuous α := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z = z0
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball z0 (r / 4) by rw [hz]; exact mem_ball_self (by positivity))] with y hy
      exact (α0 y hy).symm
    · exact ((cd_db sχ.contDiffAt).mul (inv_cd z hz)).continuousAt
  have tα : tsupport α ⊆ tsupport χ := closure_minimal (fun z hz => db_supp (left_ne_zero_of_mul hz)) (isClosed_tsupport _)
  obtain ⟨u, mu, iu, hu⟩ := weak_sol hμ hk p cα (cχ.of_isClosed_subset (isClosed_tsupport _) tα) (tα.trans tχ')
  let b : X → ℂ := ext0 S p fun z => χ z * (z - z0)⁻¹
  have bsm : ∀ x, x ≠ p → ∀ᶠ y in 𝓝 x, ContinuousAt b y := by
    intro x hx
    have far : ∀ y, y ≠ p → ContinuousAt b y := by
      intro y hy
      by_cases h : y ∈ (S.a p).source
      · have h1 : S.a p y ≠ z0 := fun h2 => hy ((S.a p).injOn h (S.mem p) h2)
        have h2 : ContinuousAt (fun z => χ z * (z - z0)⁻¹) (S.a p y) := (sχ.contDiffAt.mul (inv_cd _ h1)).continuousAt
        refine (ContinuousAt.comp (f := S.a p) h2 ((S.a p).continuousAt h)).congr ?_
        filter_upwards [(S.a p).open_source.mem_nhds h] with t ht
        simp only [b, ext0, if_pos ht, comp_apply]
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [ext_far (S := S) cχ tχ' h] with t ht
        simp only [b, ext0]; split_ifs with h2
        · rw [ht h2, zero_mul]
        · rfl
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using far y hy
  have bm : Measurable b := by
    refine measurable_of_continuousOn_compl_singleton p fun x hx => ?_
    exact (bsm x hx).self_of_nhds.continuousWithinAt
  -- regularity away from the pole
  have reg1 : ∀ q, q ≠ p → ∃ (h : X → ℂ) (O : Set X), IsOpen O ∧ q ∈ O ∧ (∀ x ∈ O, HolAt S h x) ∧ p ∉ O ∧
      μ {y | y ∈ O ∧ u y + b y ≠ h y} = 0 := by
    intro q hq
    have hq0 := (S.a q).map_source (S.mem q)
    obtain ⟨U, V, hU, hV, hqU, hpV, hUV⟩ := t2_separation hq
    have hW : IsOpen ((S.a q).target ∩ (S.a q).symm ⁻¹' U) := (S.a q).isOpen_inter_preimage_symm hU
    obtain ⟨R0, hR0, hRs⟩ := Metric.isOpen_iff.1 hW _ ⟨hq0, by rw [mem_preimage, (S.a q).left_inv (S.mem q)]; exact hqU⟩
    have hR : 0 < R0 / 2 := by positivity
    have cs : closedBall (S.a q q) (R0 / 2) ⊆ (S.a q).target ∩ (S.a q).symm ⁻¹' U := (closedBall_subset_ball (by linarith)).trans hRs
    have ib : IntegrableOn (fun z => b ((S.a q).symm z)) (ball (S.a q q) (R0 / 2)) := by
      refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun z hz => ?_) ball_subset_closedBall
      have h1 : (S.a q).symm z ≠ p := fun h => hUV.le_bot ⟨(cs hz).2, h ▸ hpV⟩
      exact (ContinuousAt.comp (f := (S.a q).symm) (bsm _ h1).self_of_nhds ((S.a q).symm.continuousAt (cs hz).1)).continuousWithinAt
    have hw : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (S.a q q) (R0 / 2) →
        ∫ z, (u ((S.a q).symm z) + b ((S.a q).symm z)) * db φ z = 0 := by
      intro φ hφ hc hs
      have hsT : tsupport φ ⊆ (S.a q).target := hs.trans (ball_subset_closedBall.trans (cs.trans inter_subset_left))
      have hF := ext1_form (S := S) hφ hc hsT
      set c := ext1 S q φ
      have cV : ∀ i z, (S.a i).symm z ∈ V → c i z = 0 := by
        intro i z hz
        simp only [c, ext1]; split_ifs with h
        · have : S.T i q z ∉ tsupport φ := by
            intro h2
            have h3 := (cs (ball_subset_closedBall (hs h2))).2
            rw [mem_preimage, RS.T, (S.a q).left_inv h] at h3
            exact hUV.le_bot ⟨h3, hz⟩
          rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
        · rfl
      have cz0 : ∀ᶠ z in 𝓝 z0, c p z = 0 := by
        have := (ev_chart (S := S) (P := fun y => y ∈ V) (S.mem p)).1 (hV.mem_nhds hpV)
        filter_upwards [this] with z hz using cV p z hz
      -- planar Stokes
      let ψ : ℂ → ℂ := fun z => χ z * ((z - z0)⁻¹ * c p z)
      have zψ : ∀ z ∉ tsupport χ, ψ z = 0 := fun z hz => by simp only [ψ]; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      have ψs : ContDiff ℝ ∞ ψ := by
        refine contDiff_iff_contDiffAt.2 fun z => ?_
        by_cases hz : z = z0
        · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          rw [hz]; filter_upwards [cz0] with y hy; simp [ψ, hy]
        by_cases hz2 : z ∈ tsupport χ
        · exact sχ.contDiffAt.mul ((inv_cd z hz).mul (hF.sm p z (tχ' hz2)))
        · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz2] with y hy using zψ y hy
      have ψc : HasCompactSupport ψ := HasCompactSupport.intro cχ zψ
      have st := int_db ψs ψc
      have dψ : ∀ z ∈ (S.a p).target, db ψ z = α z * c p z + χ z * ((z - z0)⁻¹ * db (c p) z) := by
        intro z hz
        by_cases hz1 : z = z0
        · have h1 : ψ =ᶠ[𝓝 z] fun _ => 0 := by rw [hz1]; filter_upwards [cz0] with y hy; simp [ψ, hy]
          rw [db_congr h1, db_const, α0 z (by rw [hz1]; exact mem_ball_self (by positivity)), hz1]; simp
        · have hi : DifferentiableAt ℂ (fun y => (y - z0)⁻¹) z := (differentiableAt_id.sub_const z0).inv (sub_ne_zero.2 hz1)
          have hcp := cd_diff (hF.sm p z hz)
          rw [show ψ = fun y => χ y * ((y - z0)⁻¹ * c p y) from rfl, db_mul (cd_diff sχ.contDiffAt) ((hi.restrictScalars ℝ).fun_mul hcp),
            db_mul (hi.restrictScalars ℝ) hcp, db_hol hi]
          simp only [α]; ring
      have bz : ∀ x ∉ (S.a p).source, b x * Lam g c x = 0 := fun x hx => by simp only [b, ext0, if_neg hx, zero_mul]
      have I1 : ∫ x, b x * Lam g c x ∂μ = ∫ z in (S.a p).target, χ z * ((z - z0)⁻¹ * db (c p) z) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero bz, area_int hμ p (f := fun x => b x * Lam g c x) (bm.aestronglyMeasurable.mul (Lam_cont g hF).aestronglyMeasurable)]
        refine setIntegral_congr_fun (S.a p).open_target.measurableSet fun z hz => ?_
        have hm := (S.a p).map_target hz
        have : (Real.exp (-g.w p z) : ℂ) * (Real.exp (g.w p z) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
        simp only [b, ext0, if_pos hm]
        rw [Lam_eq g hF hm, (S.a p).right_inv hz, Met.E]
        linear_combination (χ z * ((z - z0)⁻¹ * db (c p) z)) * this
      have zT : ∀ z ∉ (S.a p).target, α z * c p z = 0 := fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (tχ' (tα h)), zero_mul]
      have zT' : ∀ z ∉ (S.a p).target, db ψ z = 0 := fun z hz => by
        by_contra h
        have hsub : support ψ ⊆ tsupport χ := fun y hy => by_contra fun h3 => hy (zψ y h3)
        exact hz (tχ' (closure_minimal hsub (isClosed_tsupport χ) (db_supp h)))
      have iψ : Integrable (db ψ) := (continuous_iff_continuousAt.2 fun z => (cd_db ψs.contDiffAt).continuousAt).integrable_of_hasCompactSupport
        (HasCompactSupport.intro ψc fun z hz => by by_contra h; exact hz (db_supp h))
      have iαc : IntegrableOn (fun z => α z * c p z) (S.a p).target := by
        exact (form_int cα (cχ.of_isClosed_subset (isClosed_tsupport _) tα) (tα.trans tχ') hF).integrableOn
      have I2 : ∫ z in (S.a p).target, χ z * ((z - z0)⁻¹ * db (c p) z) = - ∫ z, α z * c p z := by
        have e1 : ∀ z ∈ (S.a p).target, χ z * ((z - z0)⁻¹ * db (c p) z) = db ψ z - α z * c p z := fun z hz => by rw [dψ z hz]; ring
        rw [setIntegral_congr_fun (S.a p).open_target.measurableSet e1, integral_sub iψ.integrableOn iαc,
          setIntegral_eq_integral_of_forall_compl_eq_zero zT', setIntegral_eq_integral_of_forall_compl_eq_zero zT, st, zero_sub]
      have iuL : Integrable (fun x => u x * Lam g c x) μ :=
        iu.mul_bdd (c := ‖(⟨Lam g c, Lam_cont g hF⟩ : C(X, ℂ))‖) (Lam_cont g hF).aestronglyMeasurable
          (Eventually.of_forall fun x => (⟨Lam g c, Lam_cont g hF⟩ : C(X, ℂ)).norm_coe_le_norm x)
      have cbL : Continuous fun x => b x * Lam g c x := by
        refine continuous_iff_continuousAt.2 fun x => ?_
        by_cases hx : x = p
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          rw [hx]
          filter_upwards [hV.mem_nhds hpV] with y hy
          have h1 : c y =ᶠ[𝓝 (S.a y y)] fun _ => 0 := by
            filter_upwards [(ev_chart (S := S) (P := fun y => y ∈ V) (S.mem y)).1 (hV.mem_nhds hy)] with z hz using cV y z hz
          rw [Lam, db_congr h1, db_const]; simp
        · exact (bsm x hx).self_of_nhds.mul (Lam_cont g hF).continuousAt
      have ibL : Integrable (fun x => b x * Lam g c x) μ := cbL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← pair_test hμ (f := fun x => u x + b x) (mu.add bm).aestronglyMeasurable q hφ hc hsT]
      simp only [add_mul]
      rw [integral_add iuL ibL, hu c hF, I1, I2, add_neg_cancel]
    obtain ⟨h, O, hO, hqO, hh, hOs, he⟩ := loc_reg hμ (f := fun y => u y + b y) q hR (ball_subset_closedBall.trans (cs.trans inter_subset_left))
      ((int_ball hμ iu q (cs.trans inter_subset_left)).add ib) hw
    refine ⟨h, O, hO, hqO, hh, fun hp => ?_, he⟩
    have h1 := hOs hp
    have h2 := (cs (ball_subset_closedBall h1.2)).2
    rw [mem_preimage, (S.a q).left_inv h1.1] at h2
    exact hUV.le_bot ⟨h2, hpV⟩
  -- regularity at the pole
  obtain ⟨hp, Op, hOp, hpO, hhp, hOps, hep⟩ : ∃ (h : X → ℂ) (O : Set X), IsOpen O ∧ p ∈ O ∧ (∀ x ∈ O, HolAt S h x) ∧
      O ⊆ (S.a p).source ∩ S.a p ⁻¹' ball (S.a p p) (r / 4) ∧ μ {y | y ∈ O ∧ u y ≠ h y} = 0 := by
    have hT : closedBall z0 (r / 4) ⊆ (S.a p).target := (closedBall_subset_ball (by linarith)).trans hrs
    refine loc_reg hμ p (by positivity) (ball_subset_closedBall.trans hT) (int_ball hμ iu p hT) fun φ hφ hc hs => ?_
    have hsT := hs.trans (ball_subset_closedBall.trans hT)
    rw [← pair_test hμ mu.aestronglyMeasurable p hφ hc hsT, hu _ (ext1_form hφ hc hsT)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball z0 (r / 4)
    · simp only [α0 z hz, zero_mul, Pi.zero_apply]
    · by_cases h2 : z ∈ (S.a p).target
      · have : ext1 S p φ p z = 0 := by
          rw [ext1, if_pos ((S.a p).map_target h2), RS.T, (S.a p).right_inv h2, image_eq_zero_of_notMem_tsupport fun h => hz (hs h), zero_mul]
        simp only [this, mul_zero, Pi.zero_apply]
      · simp only [Pi.zero_apply]
        rw [image_eq_zero_of_notMem_tsupport fun h => h2 (tχ' (tα h)), zero_mul]
  choose! H O hO hqO hH hpO' hHe using reg1
  refine ⟨fun x => H x x, fun z => hp ((S.a p).symm z), fun q hq => ?_, hhp p hpO, ?_⟩
  · refine (hH q hq q (hqO q hq)).congr ?_
    filter_upwards [(hO q hq).mem_nhds (hqO q hq)] with x hx
    have hxp : x ≠ p := fun h => hpO' q hq (h ▸ hx)
    refine eq_of_ae hμ (((hO q hq).inter (hO x hxp)).mem_nhds ⟨hx, hqO x hxp⟩) (hH q hq x hx).cont (hH x hxp x (hqO x hxp)).cont ?_
    refine measure_mono_null ?_ (measure_union_null (hHe q hq) (hHe x hxp))
    rintro y ⟨⟨h1, h2⟩, h3⟩
    by_cases h4 : u y + b y = H q y
    · exact Or.inr ⟨h2, by rw [h4]; exact h3⟩
    · exact Or.inl ⟨h1, h4⟩
  · filter_upwards [hOp.mem_nhds hpO] with x hx hxp
    have hxs := hOps hx
    have hbx : b x = (S.a p x - z0)⁻¹ := by
      simp only [b, ext0, if_pos hxs.1]; rw [oχ _ hxs.2, one_mul]
    rw [(S.a p).left_inv hxs.1, ← hbx]
    refine eq_of_ae hμ (h := fun y => b y + hp y) ((hOp.inter (hO x hxp)).mem_nhds ⟨hx, hqO x hxp⟩) (hH x hxp x (hqO x hxp)).cont
      ((bsm x hxp).self_of_nhds.add (hhp x hx).cont) ?_
    refine measure_mono_null ?_ (measure_union_null hep (hHe x hxp))
    rintro y ⟨⟨h1, h2⟩, h3⟩
    by_cases h4 : u y = hp y
    · exact Or.inr ⟨h2, by rw [h4, add_comm]; exact h3.symm⟩
    · exact Or.inl ⟨h1, h4⟩

end FanoC
end

/-! ### Part: Sph -/
section
open Set Topology Filter Function Complex
open scoped ContDiff
namespace FanoC
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma HolAt.const (c : ℂ) (x : X) : HolAt S (fun _ => c) x := analyticAt_const
lemma HolAt.mul {f h : X → ℂ} {x : X} (hf : HolAt S f x) (hh : HolAt S h x) : HolAt S (fun y => f y * h y) x := AnalyticAt.mul hf hh
lemma HolAt.sub {f h : X → ℂ} {x : X} (hf : HolAt S f x) (hh : HolAt S h x) : HolAt S (fun y => f y - h y) x := AnalyticAt.sub hf hh
lemma HolAt.inv {f : X → ℂ} {x : X} (hf : HolAt S f x) (h : f x ≠ 0) : HolAt S (fun y => (f y)⁻¹) x :=
  AnalyticAt.inv hf (by rwa [(S.a x).left_inv (S.mem x)])

/-- Holomorphic functions on a compact connected surface are constant. -/
lemma hol_const [CompactSpace X] [ConnectedSpace X] {f : X → ℂ} (hf : ∀ x, HolAt S f x) : ∀ x y, f x = f y := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).cont
  obtain ⟨x0, -, h0⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.norm.continuousOn
  have hA : IsClopen {x | f x = f x0} := by
    refine ⟨isClosed_eq hc continuous_const, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    have hx : f x = f x0 := hx
    have e : f ((S.a x).symm (S.a x x)) = f x0 := by rw [(S.a x).left_inv (S.mem x), hx]
    have hm : IsLocalMax (norm ∘ fun z => f ((S.a x).symm z)) (S.a x x) :=
      Eventually.of_forall fun z => by simp only [comp_apply, e]; exact h0 (mem_univ _)
    have := Complex.eventually_eq_of_isLocalMax_norm ((AnalyticAt.eventually_analyticAt (hf x)).mono fun _ h => h.differentiableAt) hm
    simp only [e] at this
    exact (ev_chart (S := S) (P := fun y => f y = f x0) (S.mem x)).2 this
  have hu := hA.eq_univ ⟨x0, rfl⟩
  have : ∀ x, f x = f x0 := fun x => by have := hu ▸ mem_univ x; exact this
  intro x y; rw [this x, this y]

/-- A simple pole, written through a local coordinate. -/
def PoleAt (S : RS X) (F : X → ℂ) (p : X) : Prop := ∃ r : ℂ → ℂ, AnalyticAt ℂ r (S.a p p) ∧ r (S.a p p) = 0 ∧ deriv r (S.a p p) = 1 ∧
  ∀ᶠ y in 𝓝 p, y ≠ p → r (S.a p y) ≠ 0 ∧ F y = (r (S.a p y))⁻¹

lemma poleAt_of {F : X → ℂ} {p : X} {h : ℂ → ℂ} (hh : AnalyticAt ℂ h (S.a p p))
    (e : ∀ᶠ y in 𝓝 p, y ≠ p → F y = (S.a p y - S.a p p)⁻¹ + h (S.a p y)) : PoleAt S F p := by
  set z0 := S.a p p
  have hz : AnalyticAt ℂ (fun z : ℂ => z - z0) z0 := analyticAt_id.sub analyticAt_const
  have hd : AnalyticAt ℂ (fun z => 1 + (z - z0) * h z) z0 := analyticAt_const.add (hz.mul hh)
  have hd0 : (1 + (z0 - z0) * h z0) ≠ 0 := by simp
  refine ⟨fun z => (z - z0) * (1 + (z - z0) * h z)⁻¹, hz.mul (hd.inv hd0), by simp [z0], ?_, ?_⟩
  · have h1 : HasDerivAt (fun z : ℂ => z - z0) 1 z0 := (hasDerivAt_id z0).sub_const z0
    have h3 : AnalyticAt ℂ (fun z => (1 + (z - z0) * h z)⁻¹) z0 := hd.inv hd0
    have h2 := h1.fun_mul h3.differentiableAt.hasDerivAt
    refine h2.deriv.trans ?_; simp
  · have h1 : ∀ᶠ y in 𝓝 p, 1 + (S.a p y - z0) * h (S.a p y) ≠ 0 :=
      ((S.a p).continuousAt (S.mem p)).eventually (hd.continuousAt.eventually_ne hd0)
    filter_upwards [e, h1, (S.a p).open_source.mem_nhds (S.mem p)] with y hy h1 h2 hne
    have h3 : S.a p y - z0 ≠ 0 := sub_ne_zero.2 fun h => hne ((S.a p).injOn h2 (S.mem p) h)
    refine ⟨mul_ne_zero h3 (inv_ne_zero h1), ?_⟩
    rw [hy hne]; field_simp

lemma punct (S : RS X) (p : X) {P : X → Prop} (h : ∀ᶠ y in 𝓝 p, P y) : ∃ y, y ≠ p ∧ P y := by
  have h1 := (ev_chart (S := S) (S.mem p)).1 h
  have h2 := (S.a p).open_target.mem_nhds ((S.a p).map_source (S.mem p))
  have h3 : ∀ᶠ z in 𝓝[≠] (S.a p p), (P ((S.a p).symm z) ∧ z ∈ (S.a p).target) ∧ z ≠ S.a p p :=
    (eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and eventually_mem_nhdsWithin
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := h3.exists
  exact ⟨_, fun h => hz3 (by have h4 := (S.a p).right_inv hz2; rw [h] at h4; exact h4.symm), hz1⟩

lemma PoleAt.ne {F : X → ℂ} {p : X} (h : PoleAt S F p) (c : ℂ) : ∀ᶠ y in 𝓝 p, y ≠ p → F y ≠ c := by
  obtain ⟨r, hr, r0, -, he⟩ := h
  have h1 : ContinuousAt (fun z => r z * c) (S.a p p) := hr.continuousAt.mul continuousAt_const
  have h2 : ∀ᶠ y in 𝓝 p, r (S.a p y) * c ≠ 1 := ((S.a p).continuousAt (S.mem p)).eventually (h1.eventually_ne (by simp [r0]))
  filter_upwards [he, h2] with y hy h2 hne hc
  obtain ⟨a, b⟩ := hy hne
  exact h2 (by rw [← hc, b, mul_inv_cancel₀ a])

/-- The product of a function with a simple pole and a function with a zero. -/
lemma rem_prod {F U : X → ℂ} {p : X} (h : PoleAt S F p) (hU : HolAt S U p) (h0 : U p = 0) (c : ℂ) :
    ∃ m : X → ℂ, HolAt S m p ∧ m p = deriv (fun z => U ((S.a p).symm z)) (S.a p p) ∧ ∀ᶠ y in 𝓝 p, y ≠ p → (F y - c) * U y = m y := by
  obtain ⟨r, hr, r0, r1, he⟩ := h
  set z0 := S.a p p
  let V : ℂ → ℂ := fun z => U ((S.a p).symm z)
  have hV : AnalyticAt ℂ V z0 := hU
  have V0 : V z0 = 0 := by simp only [V, z0, (S.a p).left_inv (S.mem p), h0]
  have aV : AnalyticAt ℂ (dslope V z0) z0 := by
    obtain ⟨q, hq⟩ := hV; exact ⟨_, hq.has_fpower_series_dslope_fslope⟩
  have ar : AnalyticAt ℂ (dslope r z0) z0 := by
    obtain ⟨q, hq⟩ := hr; exact ⟨_, hq.has_fpower_series_dslope_fslope⟩
  have r2 : dslope r z0 z0 ≠ 0 := by rw [dslope_same, r1]; exact one_ne_zero
  have hm : AnalyticAt ℂ (fun z => dslope V z0 z * (dslope r z0 z)⁻¹ - c * V z) z0 :=
    (aV.mul (ar.inv r2)).sub (analyticAt_const.mul hV)
  refine ⟨_, holAt_of_chart (S.mem p) hm, ?_, ?_⟩
  · change dslope V z0 z0 * (dslope r z0 z0)⁻¹ - c * V z0 = _
    rw [dslope_same, dslope_same, r1, V0]; simp [V]
  · filter_upwards [he, (S.a p).open_source.mem_nhds (S.mem p)] with y hy hs hne
    obtain ⟨a, b⟩ := hy hne
    have h3 : S.a p y ≠ z0 := fun h => hne ((S.a p).injOn hs (S.mem p) h)
    have h4 : S.a p y - z0 ≠ 0 := sub_ne_zero.2 h3
    have e : V (S.a p y) = U y := by simp only [V, (S.a p).left_inv hs]
    rw [dslope_of_ne _ h3, dslope_of_ne _ h3, slope_def_field, slope_def_field, V0, r0, sub_zero, sub_zero, e, b]
    field_simp

lemma glue_hol [DecidableEq X] {f m : X → ℂ} {p : X} (hm : HolAt S m p) (e : ∀ᶠ y in 𝓝 p, y ≠ p → f y = m y) :
    HolAt S (update f p (m p)) p := by
  refine hm.congr ?_
  filter_upwards [e] with y hy
  by_cases h : y = p
  · rw [h, update_self]
  · rw [update_of_ne h, hy h]

lemma upd_far [T1Space X] [DecidableEq X] {f : X → ℂ} {p x : X} (c : ℂ) (hx : x ≠ p) (hf : HolAt S f x) : HolAt S (update f p c) x := by
  refine hf.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  rw [update_of_ne hy]

section
variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- A function with one simple pole does not take a value on an open set. -/
lemma not_loc {F : X → ℂ} {p : X} (hF : ∀ x, x ≠ p → HolAt S F x) (hp : PoleAt S F p) {a : X} (c : ℂ) (ha : a ≠ p)
    (h : ∀ᶠ y in 𝓝 a, F y = c) : False := by
  let W : Set X := {x | x ≠ p ∧ ∀ᶠ y in 𝓝 x, F y = c}
  have hW : IsClopen W := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      by_cases hxp : x = p
      · rw [hxp]
        filter_upwards [hp.ne c] with y hy hyW
        exact hy hyW.1 hyW.2.self_of_nhds
      · have h1 : AnalyticAt ℂ (fun z => F ((S.a x).symm z) - c) (S.a x x) := AnalyticAt.sub (hF x hxp) analyticAt_const
        rcases h1.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
        · exact absurd ⟨hxp, (ev_chart (S := S) (P := fun y => F y = c) (S.mem x)).2 (h2.mono fun z hz => sub_eq_zero.1 hz)⟩ hx
        · have h3 : ∀ᶠ z in 𝓝 (S.a x x), z ≠ S.a x x → F ((S.a x).symm z) ≠ c :=
            (eventually_nhdsWithin_iff.1 h2).mono fun z hz hne => sub_ne_zero.1 (hz hne)
          have h4 := ((S.a x).continuousAt (S.mem x)).eventually h3
          filter_upwards [h4, (S.a x).open_source.mem_nhds (S.mem x)] with y hy hs hyW
          by_cases hyx : y = x
          · exact hx (hyx ▸ hyW)
          · have := hy fun h => hyx ((S.a x).injOn hs (S.mem x) h)
            rw [(S.a x).left_inv hs] at this
            exact this hyW.2.self_of_nhds
    · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      filter_upwards [isOpen_ne.mem_nhds hx.1, hx.2.eventually_nhds] with y h1 h2 using ⟨h1, h2⟩
  have := hW.eq_univ ⟨a, ha, h⟩
  exact (this ▸ mem_univ p : p ∈ W).1 rfl

/-- The key identity: a function with one simple pole is injective with nonzero derivative. -/
lemma key {F G : X → ℂ} {p a : X} (hap : a ≠ p) (hF : ∀ x, x ≠ p → HolAt S F x) (hp : PoleAt S F p)
    (hG : ∀ x, x ≠ a → HolAt S G x) (ha : PoleAt S G a) :
    (∀ b, b ≠ p → b ≠ a → F b ≠ F a) ∧ deriv (fun z => F ((S.a a).symm z)) (S.a a a) ≠ 0 := by
  classical
  have hFa := (hF a hap).sub (HolAt.const (F a) a)
  have hGp := (hG p hap.symm).sub (HolAt.const (G p) p)
  obtain ⟨m1, hm1, -, e1⟩ := rem_prod hp hGp (sub_self _) (F a)
  obtain ⟨m2, hm2, v2, e2⟩ := rem_prod ha hFa (sub_self _) (G p)
  let f : X → ℂ := fun x => (F x - F a) * (G x - G p)
  let f1 := update f p (m1 p)
  let f2 := update f1 a (m2 a)
  have hf2 : ∀ x, HolAt S f2 x := by
    intro x
    by_cases hxa : x = a
    · rw [hxa]
      refine glue_hol hm2 ?_
      filter_upwards [e2, isOpen_ne.mem_nhds hap] with y hy h1 h2
      rw [← hy h2]; simp only [f1, f]; rw [update_of_ne h1]; ring
    · refine upd_far _ hxa ?_
      by_cases hxp : x = p
      · rw [hxp]; exact glue_hol hm1 e1
      · exact upd_far _ hxp (((hF x hxp).sub (HolAt.const _ x)).mul ((hG x hxa).sub (HolAt.const _ x)))
  have hk : ∀ x, f2 x = f2 a := fun x => hol_const hf2 x a
  have fa : f2 a = m2 a := update_self _ _ _
  have hf : ∀ x, x ≠ p → x ≠ a → (F x - F a) * (G x - G p) = m2 a := by
    intro x h1 h2
    rw [← fa, ← hk x]; simp only [f2, f1, f]; rw [update_of_ne h2, update_of_ne h1]
  have hk0 : m2 a ≠ 0 := by
    intro h0
    refine not_loc hF hp (F a) hap ?_
    filter_upwards [ha.ne (G p), isOpen_ne.mem_nhds hap] with y h1 h2
    by_cases hya : y = a
    · rw [hya]
    · have := hf y h2 hya
      rw [h0] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (h1 hya)))
  refine ⟨fun b h1 h2 h3 => hk0 (by rw [← hf b h1 h2, h3]; simp), ?_⟩
  rw [v2] at hk0
  have : deriv (fun z => F ((S.a a).symm z) - F a) (S.a a a) = deriv (fun z => F ((S.a a).symm z)) (S.a a a) := deriv_sub_const _
  rwa [this] at hk0

lemma onto {F : X → ℂ} {p : X} (hF : ∀ x, x ≠ p → HolAt S F x) (hp : PoleAt S F p) (c : ℂ) : ∃ x, x ≠ p ∧ F x = c := by
  classical
  by_contra! h
  obtain ⟨r, hr, r0, -, he⟩ := id hp
  let R : X → ℂ := fun x => (F x - c)⁻¹
  have hR : ∀ x, HolAt S (update R p 0) x := by
    intro x
    by_cases hx : x = p
    · rw [hx]
      have h1 : AnalyticAt ℂ (fun z => r z * (1 - c * r z)⁻¹) (S.a p p) :=
        hr.mul ((analyticAt_const.sub (analyticAt_const.mul hr)).inv (by simp [r0]))
      have h2 := glue_hol (S := S) (f := R) (holAt_of_chart (S.mem p) h1) ?_
      · simpa [r0] using h2
      · filter_upwards [he] with y hy hne
        obtain ⟨a, b⟩ := hy hne
        have h3 : F y - c ≠ 0 := sub_ne_zero.2 (h y hne)
        have h4 : 1 - c * r (S.a p y) = r (S.a p y) * (F y - c) := by rw [b]; field_simp
        simp only [R]; rw [h4]; field_simp
    · exact upd_far _ hx (((hF x hx).sub (HolAt.const c x)).inv (sub_ne_zero.2 (h x hx)))
  obtain ⟨y, hy, -⟩ := punct S p (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have h1 := hol_const hR y p
  rw [update_self, update_of_ne hy] at h1
  exact inv_ne_zero (sub_ne_zero.2 (h y hy)) h1

open Classical in
/-- The map to the Riemann sphere. -/
noncomputable def hat (F : X → ℂ) (p x : X) : OnePoint ℂ := if x = p then OnePoint.infty else (F x : OnePoint ℂ)

lemma hat_homeo {F : X → ℂ} {p : X} (hF : ∀ x, x ≠ p → HolAt S F x) (hp : PoleAt S F p) (hi : ∀ a b, a ≠ p → b ≠ p → F a = F b → a = b) :
    ∃ e : X ≃ₜ OnePoint ℂ, ∀ x, e x = hat F p x := by
  have bij : Bijective (hat F p) := by
    constructor
    · intro a b h
      simp only [hat] at h
      split_ifs at h with h1 h2 h2
      · rw [h1, h2]
      · exact absurd h.symm (OnePoint.coe_ne_infty _)
      · exact absurd h (OnePoint.coe_ne_infty _)
      · exact hi a b h1 h2 (OnePoint.coe_injective h)
    · intro y
      induction y using OnePoint.rec with
      | infty => exact ⟨p, by simp [hat]⟩
      | coe c =>
        obtain ⟨x, hx, h⟩ := onto hF hp c
        exact ⟨x, by simp [hat, hx, h]⟩
  have cont : Continuous (hat F p) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = p
    · rw [hx, ContinuousAt, show hat F p p = OnePoint.infty by simp [hat]]
      obtain ⟨r, hr, r0, -, he⟩ := hp
      rw [OnePoint.nhds_infty_eq, ← nhdsNE_sup_pure p, tendsto_sup]
      refine ⟨?_, tendsto_pure_left.2 fun s hs => ?_⟩
      · have t1 : Tendsto (fun y => r (S.a p y)) (𝓝[≠] p) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := ContinuousAt.comp (f := S.a p) hr.continuousAt ((S.a p).continuousAt (S.mem p))
            rw [ContinuousAt, comp_apply, r0] at this
            exact this.mono_left nhdsWithin_le_nhds
          · exact (eventually_nhdsWithin_iff.2 (he.mono fun y hy hne => (hy hne).1))
        have t2 := tendsto_inv₀_nhdsNE_zero.comp t1
        rw [Metric.cobounded_eq_cocompact] at t2
        have t3 : Tendsto F (𝓝[≠] p) (cocompact ℂ) :=
          t2.congr' (eventually_nhdsWithin_iff.2 (he.mono fun y hy hne => (hy hne).2.symm))
        have t4 : Tendsto (fun y => (F y : OnePoint ℂ)) (𝓝[≠] p) (map (fun c : ℂ => (c : OnePoint ℂ)) (coclosedCompact ℂ)) := by
          rw [coclosedCompact_eq_cocompact]; exact tendsto_map.comp t3
        refine (t4.congr' ?_).mono_right le_sup_left
        exact eventually_nhdsWithin_iff.2 (Eventually.of_forall fun y hne => by
          have : y ≠ p := hne
          simp [hat, this])
      · simp only [hat, if_pos]; exact mem_of_mem_nhds (by rw [OnePoint.nhds_infty_eq]; exact hs)
    · refine ((OnePoint.continuous_coe.continuousAt).comp (hF x hx).cont).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      have : y ≠ p := hy
      simp [hat, this]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bij) cont, fun x => rfl⟩
end

/-- Local coordinates. -/
def LC (S : RS X) (f : X → ℂ) (x : X) : Prop := HolAt S f x ∧ deriv (fun z => f ((S.a x).symm z)) (S.a x x) ≠ 0

lemma LC.chart {f : X → ℂ} {x j : X} (h : LC S f x) (hj : x ∈ (S.a j).source) :
    AnalyticAt ℂ (fun z => f ((S.a j).symm z)) (S.a j x) ∧ deriv (fun z => f ((S.a j).symm z)) (S.a j x) ≠ 0 := by
  refine ⟨(holAt_iff hj).1 h.1, ?_⟩
  have hd := RS.mem_dom (S := S) hj (S.mem x)
  have e : (fun z => f ((S.a j).symm z)) =ᶠ[𝓝 (S.a j x)] (fun z => f ((S.a x).symm z)) ∘ S.T j x := by
    filter_upwards [(RS.dom_open j x).mem_nhds hd] with y hy
    simp only [comp_apply, RS.T_symm hy]
  have h1 : DifferentiableAt ℂ (fun z => f ((S.a x).symm z)) (S.T j x (S.a j x)) := by
    rw [RS.T_ap x hj]; exact AnalyticAt.differentiableAt h.1
  rw [e.deriv_eq, deriv_comp _ h1 (RS.T_hol hd), RS.T_ap x hj]
  exact mul_ne_zero h.2 (RS.T_ne hd)

/-- A continuous lift through a local coordinate is smooth. -/
lemma lift_sm {G H w : ℂ → ℂ} {z0 : ℂ} (hG : AnalyticAt ℂ G (w z0)) (hd : deriv G (w z0) ≠ 0) (hH : AnalyticAt ℂ H z0)
    (hw : ContinuousAt w z0) (e : ∀ᶠ z in 𝓝 z0, G (w z) = H z) : ContDiffAt ℝ ∞ w z0 := by
  have hc : ContDiffAt ℂ ∞ G (w z0) := hG.contDiffAt
  have hs : HasStrictDerivAt G (deriv G (w z0)) (w z0) := hG.hasStrictDerivAt
  have hf := hs.hasDerivAt.hasFDerivAt_equiv hd
  have h1 := hc.to_localInverse hf (by simp)
  have h2 := (hc.hasStrictFDerivAt' hf (by simp)).eventually_left_inverse
  have h3 : ContDiffAt ℂ ∞ (fun z => hc.localInverse hf (by simp) (H z)) z0 := by
    refine ContDiffAt.comp z0 ?_ hH.contDiffAt
    rw [← e.self_of_nhds]; exact h1
  refine (h3.restrict_scalars ℝ).congr_of_eventuallyEq ?_
  filter_upwards [hw.eventually h2, e] with z hz he
  rw [← he]; exact hz.symm

lemma trans_sm {S' : RS X} {h : X → X} {f f' : X → ℂ} {x i j : X} (hc : Continuous h) (hf : HolAt S f x) (hf' : LC S' f' (h x))
    (e : ∀ᶠ y in 𝓝 x, f' (h y) = f y) (hi : x ∈ (S.a i).source) (hj : h x ∈ (S'.a j).source) :
    ContDiffAt ℝ ∞ (fun z => S'.a j (h ((S.a i).symm z))) (S.a i x) := by
  obtain ⟨g1, g2⟩ := hf'.chart hj
  have ev : S'.a j (h ((S.a i).symm (S.a i x))) = S'.a j (h x) := by rw [(S.a i).left_inv hi]
  have c1 : ContinuousAt (fun z => h ((S.a i).symm z)) (S.a i x) :=
    hc.continuousAt.comp ((S.a i).symm.continuousAt ((S.a i).map_source hi))
  have c2 : ContinuousAt (S'.a j) (h ((S.a i).symm (S.a i x))) := by rw [(S.a i).left_inv hi]; exact (S'.a j).continuousAt hj
  refine lift_sm (G := fun z => f' ((S'.a j).symm z)) (H := fun z => f ((S.a i).symm z)) ?_ ?_ ((holAt_iff hi).1 hf)
    (ContinuousAt.comp (f := fun z => h ((S.a i).symm z)) c2 c1) ?_
  · simp only [ev]; exact g1
  · simp only [ev]; exact g2
  · have h1 := (ev_chart (S := S) hi).1 e
    have h2 : ∀ᶠ z in 𝓝 (S.a i x), h ((S.a i).symm z) ∈ (S'.a j).source :=
      c1.eventually ((S'.a j).open_source.mem_nhds (by simpa only [(S.a i).left_inv hi] using hj))
    filter_upwards [h1, h2] with z h1 h2
    simp only [(S'.a j).left_inv h2, h1]

/-- Existence of functions with a single simple pole. -/
def Poles (S : RS X) : Prop := ∀ p, ∃ F : X → ℂ, (∀ x, x ≠ p → HolAt S F x) ∧ PoleAt S F p

/-- Both structures are the sphere, so they are diffeomorphic. -/
theorem diffeo [T2Space X] [CompactSpace X] [ConnectedSpace X] {S S' : RS X} (hS : Poles S) (hS' : Poles S') :
    ∃ h : X ≃ₜ X, (∀ i j x, x ∈ (S.a i).source → h x ∈ (S'.a j).source → ContDiffAt ℝ ∞ (fun z => S'.a j (h ((S.a i).symm z))) (S.a i x)) ∧
      ∀ i j x, x ∈ (S'.a i).source → h.symm x ∈ (S.a j).source → ContDiffAt ℝ ∞ (fun z => S.a j (h.symm ((S'.a i).symm z))) (S'.a i x) := by
  obtain ⟨p⟩ : Nonempty X := inferInstance
  have inj : ∀ {S : RS X}, Poles S → ∀ {F : X → ℂ}, (∀ x, x ≠ p → HolAt S F x) → PoleAt S F p →
      (∀ a b, a ≠ p → b ≠ p → F a = F b → a = b) ∧ ∀ a, a ≠ p → LC S F a := by
    intro S hS F hF hp
    refine ⟨fun a b ha hb h => ?_, fun a ha => ?_⟩
    · by_contra hne
      obtain ⟨G, hG, hGa⟩ := hS a
      exact (key ha hF hp hG hGa).1 b hb (Ne.symm hne) h.symm
    · obtain ⟨G, hG, hGa⟩ := hS a
      exact ⟨hF a ha, (key ha hF hp hG hGa).2⟩
  obtain ⟨F, hF, hp⟩ := hS p
  obtain ⟨F', hF', hp'⟩ := hS' p
  obtain ⟨i1, l1⟩ := inj hS hF hp
  obtain ⟨i2, l2⟩ := inj hS' hF' hp'
  obtain ⟨e, he⟩ := hat_homeo hF hp i1
  obtain ⟨e', he'⟩ := hat_homeo hF' hp' i2
  have main : ∀ {S S' : RS X} {F F' : X → ℂ} (e e' : X ≃ₜ OnePoint ℂ), (∀ x, e x = hat F p x) → (∀ x, e' x = hat F' p x) →
      (∀ x, x ≠ p → HolAt S F x) → PoleAt S F p → PoleAt S' F' p → (∀ a, a ≠ p → LC S' F' a) →
      ∀ i j x, x ∈ (S.a i).source → (e.trans e'.symm) x ∈ (S'.a j).source →
        ContDiffAt ℝ ∞ (fun z => S'.a j ((e.trans e'.symm) ((S.a i).symm z))) (S.a i x) := by
    intro S S' F F' e e' he he' hF hp hp' l2 i j x hi hj
    set h := e.trans e'.symm
    have hh : ∀ y, hat F' p (h y) = hat F p y := fun y => by rw [← he', ← he]; exact e'.apply_symm_apply _
    have hpp : h p = p := by
      have := hh p
      by_contra hne
      simp only [hat, if_neg hne, if_true] at this
      exact OnePoint.coe_ne_infty _ this
    have hnp : ∀ y, y ≠ p → h y ≠ p := fun y hy h1 => hy (h.injective (h1.trans hpp.symm))
    have hFF : ∀ y, y ≠ p → F' (h y) = F y := by
      intro y hy
      have := hh y
      simp only [hat, if_neg hy, if_neg (hnp y hy)] at this
      exact OnePoint.coe_injective this
    by_cases hx : x = p
    · obtain ⟨r, hr, r0, -, hre⟩ := hp
      obtain ⟨r', hr', r0', r1', hre'⟩ := hp'
      have hL : LC S' (fun y => r' (S'.a p y)) p := by
        refine ⟨holAt_of_chart (S'.mem p) hr', ?_⟩
        have : (fun z => r' (S'.a p ((S'.a p).symm z))) =ᶠ[𝓝 (S'.a p p)] r' := by
          filter_upwards [(S'.a p).open_target.mem_nhds ((S'.a p).map_source (S'.mem p))] with z hz
          rw [(S'.a p).right_inv hz]
        rw [this.deriv_eq, r1']; exact one_ne_zero
      refine trans_sm (S := S) (S' := S') (f := fun y => r (S.a p y)) (f' := fun y => r' (S'.a p y)) h.continuous ?_ ?_ ?_ hi hj
      · rw [hx]; exact holAt_of_chart (S.mem p) hr
      · rw [hx, hpp]; exact hL
      · rw [hx]
        have c : ∀ᶠ y in 𝓝 p, h y ≠ p → r' (S'.a p (h y)) ≠ 0 ∧ F' (h y) = (r' (S'.a p (h y)))⁻¹ := by
          have := h.continuous.continuousAt (x := p)
          rw [ContinuousAt, hpp] at this
          exact this.eventually hre'
        filter_upwards [hre, c] with y h1 h2
        by_cases hy : y = p
        · rw [hy, hpp, r0, r0']
        · obtain ⟨a1, a2⟩ := h1 hy
          obtain ⟨b1, b2⟩ := h2 (hnp y hy)
          rw [hFF y hy, a2] at b2
          exact (inv_injective b2).symm
    · refine trans_sm (S := S) (S' := S') (f := F) (f' := F') h.continuous (hF x hx) (l2 _ (hnp x hx)) ?_ hi hj
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hFF y hy
  refine ⟨e.trans e'.symm, main e e' he he' hF hp hp' l2, ?_⟩
  have := main e' e he' he hF' hp' hp l1
  exact this

end FanoC
end

/-! ### Part: Fin -/
section
open Set Topology Filter Function Complex
open scoped ContDiff ComplexConjugate
namespace FanoC
open OMA.S_mo_373218 (Coord Atlas LocalFunctions ComplexAtlas AnticanonicalSection Fano SmoothMap)
variable {X : Type} [TopologicalSpace X]

/-- The line as a one-dimensional coordinate space. -/
def ln : Coord 1 ≃ₜ ℂ where
  toFun v := v 0
  invFun z := fun _ => z
  left_inv v := by funext i; rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ => continuous_id

/-- The inclusion as a linear map. -/
noncomputable def cL : ℂ →L[ℂ] Coord 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
lemma cL_ap (z : ℂ) : cL z = fun _ => z := rfl
lemma cL_eta (v : Coord 1) : cL (v 0) = v := by funext i; rw [Subsingleton.elim i 0]; rfl

/-- The surface of an atlas. -/
noncomputable def toRS (A : Atlas 1 X) (h : ComplexAtlas A) : RS X where
  a i := (A i).transHomeomorph ln
  mem x := h.1 x
  hol i j x hi hj := by
    have h1 := h.2 i j x hi hj
    have h2 : DifferentiableAt ℂ (fun z => A j ((A i).symm z)) (cL (A i x 0)) := by rw [cL_eta]; exact h1
    have h3 := h2.comp (A i x 0) cL.differentiableAt
    exact (differentiableAt_pi.1 h3) 0

variable {A : Atlas 1 X} {h : ComplexAtlas A}
lemma toRS_ap (i x : X) : (toRS A h).a i x = A i x 0 := rfl
lemma toRS_symm (i : X) (z : ℂ) : ((toRS A h).a i).symm z = (A i).symm (cL z) := rfl
lemma toRS_src (i : X) : ((toRS A h).a i).source = (A i).source := rfl
lemma toRS_tgt {i : X} {z : ℂ} : z ∈ ((toRS A h).a i).target ↔ cL z ∈ (A i).target := Iff.rfl

lemma det_line (L : Coord 1 →L[ℂ] Coord 1) : LinearMap.det L.toLinearMap = L (cL 1) 0 := by
  have e : L.toLinearMap = (L (cL 1) 0) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have h1 : v = v 0 • cL 1 := by funext i; rw [Subsingleton.elim i 0]; simp [cL_ap]
    funext i
    rw [Subsingleton.elim i 0]
    change L v 0 = L (cL 1) 0 * v 0
    conv_lhs => rw [h1, map_smul]
    simp [mul_comm]
  rw [e, LinearMap.det_smul]; simp

lemma T_det {i j : X} {z : ℂ} (hz : z ∈ (toRS A h).dom i j) :
    LinearMap.det (fderiv ℂ (fun y => A j ((A i).symm y)) (cL z)).toLinearMap = deriv ((toRS A h).T i j) z := by
  have hx := (A i).map_target hz.1
  have h1 := h.2 i j _ hx hz.2
  have h0 : A i ((A i).symm (cL z)) = cL z := (A i).right_inv hz.1
  have h1' : DifferentiableAt ℂ (fun y => A j ((A i).symm y)) (cL z) := by rw [← h0]; exact h1
  have h2 := h1'.hasFDerivAt.comp_hasDerivAt z cL.hasDerivAt
  have h3 := (hasDerivAt_pi.1 h2) 0
  rw [det_line]
  exact (HasDerivAt.deriv h3).symm

/-- A section in line coordinates. -/
noncomputable def sec (s : LocalFunctions 1 X) (i : X) (z : ℂ) : ℂ := s i (cL z)

lemma sec_hol {m : ℕ} {s : LocalFunctions 1 X} (hs : AnticanonicalSection A m s) {i : X} {z : ℂ} (hz : z ∈ ((toRS A h).a i).target) :
    AnalyticAt ℂ (sec s i) z := by
  refine analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [((toRS A h).a i).open_target.mem_nhds hz] with y hy
  exact ((hs.1 i).differentiableAt ((A i).open_target.mem_nhds hy)).comp y cL.differentiableAt

lemma sec_tr {m : ℕ} {s : LocalFunctions 1 X} (hs : AnticanonicalSection A m s) {i j : X} {z : ℂ} (hz : z ∈ (toRS A h).dom i j) :
    sec s j ((toRS A h).T i j z) = sec s i z * deriv ((toRS A h).T i j) z ^ m := by
  have h1 : s j (A j ((A i).symm (cL z))) = s i (A i ((A i).symm (cL z))) *
      LinearMap.det (fderiv ℂ (fun y => A j ((A i).symm y)) (A i ((A i).symm (cL z)))).toLinearMap ^ m :=
    hs.2.2 i j _ ((A i).map_target hz.1) hz.2
  have h0 : A i ((A i).symm (cL z)) = cL z := (A i).right_inv hz.1
  rw [h0, T_det hz] at h1
  rw [sec, sec, ← h1]
  congr 1
  exact cL_eta _

variable {m r : ℕ} {s : Fin (r + 1) → LocalFunctions 1 X}

/-- The sum of the squares of the sections. -/
noncomputable def sq (s : Fin (r + 1) → LocalFunctions 1 X) (i : X) (z : ℂ) : ℝ := ∑ k, ‖sec (s k) i z‖ ^ 2

lemma sq_tr (hs : ∀ k, AnticanonicalSection A m (s k)) {i j : X} {z : ℂ} (hz : z ∈ (toRS A h).dom i j) :
    sq s j ((toRS A h).T i j z) = sq s i z * (‖deriv ((toRS A h).T i j) z‖ ^ 2) ^ m := by
  rw [sq, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sec_tr (hs k) hz, norm_mul, norm_pow]; ring

lemma sq_pos (hs : ∀ k, AnticanonicalSection A m (s k)) (h0 : ∀ x, ∃ k, s k x (A x x) ≠ 0) {i : X} {z : ℂ}
    (hz : z ∈ ((toRS A h).a i).target) : 0 < sq s i z := by
  set x := ((toRS A h).a i).symm z
  have hx : x ∈ ((toRS A h).a i).source := ((toRS A h).a i).map_target hz
  have hd := RS.mem_dom (S := toRS A h) hx ((toRS A h).mem x)
  rw [((toRS A h).a i).right_inv hz] at hd
  have h1 := sq_tr hs hd
  have h2 : (toRS A h).T i x z = A x x 0 := rfl
  have h3 : 0 < sq s x ((toRS A h).T i x z) := by
    obtain ⟨k, hk⟩ := h0 x
    rw [h2]
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ k, ?_⟩
    have : sec (s k) x (A x x 0) ≠ 0 := by rw [sec, cL_eta]; exact hk
    have := norm_pos_iff.2 this; positivity
  rw [h1] at h3
  exact pos_of_mul_pos_left h3 (by positivity)

lemma nsq_sm {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) : ContDiffAt ℝ ∞ (fun y => ‖f y‖ ^ 2) z :=
  ((hf.contDiffAt (n := ∞)).restrict_scalars ℝ).norm_sq ℝ

/-- The metric of the sections. -/
noncomputable def toMet (hm : 0 < m) (hs : ∀ k, AnticanonicalSection A m (s k)) (h0 : ∀ x, ∃ k, s k x (A x x) ≠ 0) : Met (toRS A h) where
  w i z := (m : ℝ)⁻¹ * Real.log (sq s i z)
  sm i z hz := by
    refine contDiffAt_const.mul (ContDiffAt.log ?_ (sq_pos hs h0 hz).ne')
    exact ContDiffAt.sum fun k _ => nsq_sm (sec_hol (hs k) hz)
  tr i j z hz := by
    have h1 := sq_pos hs h0 hz.1
    have h2 : 0 < ‖deriv ((toRS A h).T i j) z‖ ^ 2 := by have := norm_pos_iff.2 (RS.T_ne hz); positivity
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [sq_tr hs hz, Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow, mul_add, Real.exp_add, ← mul_assoc, inv_mul_cancel₀ hm', one_mul,
      Real.exp_log h2]

/-- Positivity of the curvature. -/
lemma curv (hm : 0 < m) (hs : ∀ k, AnticanonicalSection A m (s k)) (h0 : ∀ x, ∃ k, s k x (A x x) ≠ 0)
    (hi : ∀ x, ∃ j, s j x (A x x) ≠ 0 ∧ Injective (fderiv ℂ (fun z : Coord 1 => fun k => s k x z / s j x z) (A x x))) (x : X) :
    ∃ q : ℝ, 0 < q ∧ (toMet (h := h) hm hs h0).k x ((toRS A h).a x x) = q := by
  set z := (toRS A h).a x x
  have hz : z ∈ ((toRS A h).a x).target := ((toRS A h).a x).map_source ((toRS A h).mem x)
  let f : Fin (r + 1) → ℂ → ℂ := fun k => sec (s k) x
  have hf : ∀ k, AnalyticAt ℂ (f k) z := fun k => sec_hol (hs k) hz
  let P : ℂ → ℂ := fun y => ∑ k, f k y * conj (f k y)
  have eP : ∀ y, P y = (sq s x y : ℂ) := fun y => by
    simp only [P, sq, mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  have near : ∀ᶠ y in 𝓝 z, (∀ k, AnalyticAt ℂ (f k) y) ∧ 0 < sq s x y :=
    (eventually_all.2 fun k => (hf k).eventually_analyticAt).and
      (by filter_upwards [((toRS A h).a x).open_target.mem_nhds hz] with y hy using sq_pos hs h0 hy)
  have rd : ∀ {k y}, AnalyticAt ℂ (f k) y → DifferentiableAt ℝ (f k) y := fun h => h.differentiableAt.restrictScalars ℝ
  have rd' : ∀ {k y}, AnalyticAt ℂ (f k) y → DifferentiableAt ℝ (deriv (f k)) y := fun h => h.deriv.differentiableAt.restrictScalars ℝ
  have dP : ∀ {y}, (∀ k, AnalyticAt ℂ (f k) y) → DifferentiableAt ℝ P y := fun hy =>
    DifferentiableAt.fun_sum fun k _ => (rd (hy k)).fun_mul (diff_conj (rd (hy k)))
  have dzP : ∀ {y}, (∀ k, AnalyticAt ℂ (f k) y) → dz P y = ∑ k, deriv (f k) y * conj (f k y) := by
    intro y hy
    rw [show P = fun y => ∑ k, f k y * conj (f k y) from rfl, dz_sum _ fun k _ => (rd (hy k)).fun_mul (diff_conj (rd (hy k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dz_mul (rd (hy k)) (diff_conj (rd (hy k))), dz_conj (rd (hy k)), db_hol (hy k).differentiableAt, dz_hol (hy k).differentiableAt]; simp
  have dbP : ∀ {y}, (∀ k, AnalyticAt ℂ (f k) y) → db P y = ∑ k, f k y * conj (deriv (f k) y) := by
    intro y hy
    rw [show P = fun y => ∑ k, f k y * conj (f k y) from rfl, db_sum _ fun k _ => (rd (hy k)).fun_mul (diff_conj (rd (hy k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [db_mul (rd (hy k)) (diff_conj (rd (hy k))), db_conj (rd (hy k)), db_hol (hy k).differentiableAt, dz_hol (hy k).differentiableAt]; simp
  let Q : ℂ → ℂ := fun y => ∑ k, deriv (f k) y * conj (f k y)
  have hzA : ∀ k, AnalyticAt ℂ (f k) z := hf
  have dQ : DifferentiableAt ℝ Q z := DifferentiableAt.fun_sum fun k _ => (rd' (hzA k)).fun_mul (diff_conj (rd (hzA k)))
  have dbQ : db Q z = ∑ k, deriv (f k) z * conj (deriv (f k) z) := by
    rw [show Q = fun y => ∑ k, deriv (f k) y * conj (f k y) from rfl, db_sum _ fun k _ => (rd' (hzA k)).fun_mul (diff_conj (rd (hzA k)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [db_mul (rd' (hzA k)) (diff_conj (rd (hzA k))), db_conj (rd (hzA k)), db_hol (hzA k).deriv.differentiableAt,
      dz_hol (hzA k).differentiableAt]; simp
  have hW : (toMet (h := h) hm hs h0).W x = fun y => (m : ℂ)⁻¹ * Complex.log (P y) := by
    funext y
    have : 0 ≤ sq s x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [eP, ← ofReal_log this, Met.W]; simp [toMet]
  have slit : ∀ {y}, 0 < sq s x y → P y ∈ slitPlane := fun hy => by rw [eP]; exact Or.inl (by simpa using hy)
  have hdz : dz ((toMet (h := h) hm hs h0).W x) =ᶠ[𝓝 z] fun y => (m : ℂ)⁻¹ * ((P y)⁻¹ * Q y) := by
    filter_upwards [near] with y hy
    have l1 := Complex.differentiableAt_log (slit hy.2)
    have l2 : DifferentiableAt ℝ (fun y => Complex.log (P y)) y := (l1.restrictScalars ℝ).comp y (dP hy.1)
    rw [hW, dz_mul (differentiableAt_const _) l2, dz_outer l1 (dP hy.1), dzP hy.1, (Complex.hasDerivAt_log (slit hy.2)).deriv,
      dz_hol (differentiableAt_const _)]
    simp [Q]
  have pz := near.self_of_nhds.2
  have nz : P z ≠ 0 := by rw [eP]; exact_mod_cast pz.ne'
  have i1 : DifferentiableAt ℂ (fun t : ℂ => t⁻¹) (P z) := differentiableAt_inv nz
  have i2 : DifferentiableAt ℝ (fun y => (P y)⁻¹) z := (i1.restrictScalars ℝ).comp z (dP hzA)
  have hk : (toMet (h := h) hm hs h0).k x z = (m : ℂ)⁻¹ * ((P z)⁻¹ * (∑ k, deriv (f k) z * conj (deriv (f k) z)) - (P z ^ 2)⁻¹ * (Q z * conj (Q z))) := by
    have cQ : ∑ k, f k z * conj (deriv (f k) z) = conj (Q z) := by
      simp only [Q, map_sum, map_mul, conj_conj]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [Met.k, db_congr hdz, db_smul _ _ _ (i2.fun_mul dQ), db_mul i2 dQ, db_outer i1 (dP hzA), dbP hzA, dbQ, cQ, deriv_inv]
    ring
  -- the curvature is a sum of squares
  set t : ℂ := Q z / P z
  let D : Fin (r + 1) → ℂ := fun k => deriv (f k) z - t * f k z
  have cP : conj (P z) = P z := by rw [eP]; exact conj_ofReal _
  have id1 : ∑ k, D k * conj (D k) = (∑ k, deriv (f k) z * conj (deriv (f k) z)) - (P z)⁻¹ * (Q z * conj (Q z)) := by
    have e1 : ∑ k, D k * conj (D k) = (∑ k, deriv (f k) z * conj (deriv (f k) z)) - conj t * Q z - t * conj (Q z) + t * conj t * P z := by
      have cQ : conj (Q z) = ∑ k, f k z * conj (deriv (f k) z) := by
        simp only [Q, map_sum, map_mul, conj_conj]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [cQ]
      simp only [P, Q, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [D, map_sub, map_mul]; ring
    have ct : conj t = conj (Q z) / P z := by simp only [t, map_div₀, cP]
    rw [e1, ct]; simp only [t]; field_simp; ring
  have val : (toMet (h := h) hm hs h0).k x z = (((m : ℝ)⁻¹ * (sq s x z)⁻¹ * ∑ k, ‖D k‖ ^ 2 : ℝ) : ℂ) := by
    have e2 : ((∑ k, ‖D k‖ ^ 2 : ℝ) : ℂ) = ∑ k, D k * conj (D k) := by
      simp only [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
    rw [hk, ofReal_mul, e2, id1]; push_cast; rw [← eP]; field_simp
  refine ⟨_, ?_, val⟩
  have hsum : 0 < ∑ k, ‖D k‖ ^ 2 := by
    by_contra hn
    have h1 : ∑ k, ‖D k‖ ^ 2 = 0 := le_antisymm (not_lt.1 hn) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h2 : ∀ k, deriv (f k) z = t * f k z := by
      intro k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 k (Finset.mem_univ k)
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 this))
    obtain ⟨j, hj, hinj⟩ := hi x
    have ez : cL z = A x x := cL_eta _
    have hj' : f j z ≠ 0 := by simp only [f, sec, ez]; exact hj
    set R : Coord 1 → Fin (r + 1) → ℂ := fun v k => s k x v / s j x v
    have hT : A x x ∈ (A x).target := (A x).map_source (h.1 x)
    have dR : DifferentiableAt ℂ R (cL z) := by
      rw [ez]
      refine differentiableAt_pi.2 fun k => ?_
      have d1 := ((hs k).1 x).differentiableAt ((A x).open_target.mem_nhds hT)
      have d2 := ((hs j).1 x).differentiableAt ((A x).open_target.mem_nhds hT)
      simp only [R, div_eq_mul_inv]
      exact d1.fun_mul (d2.fun_inv hj)
    have c1 := dR.hasFDerivAt.comp_hasDerivAt z cL.hasDerivAt
    have c2 : fderiv ℂ R (cL z) (cL 1) = 0 := by
      funext k
      have c3 := (hasDerivAt_pi.1 c1) k
      have c4 := (hf k).differentiableAt.hasDerivAt.fun_div (hf j).differentiableAt.hasDerivAt hj'
      have c5 := HasDerivAt.unique c3 c4
      rw [h2 k, h2 j] at c5
      refine Eq.trans c5 ?_
      simp only [Pi.zero_apply]
      rw [div_eq_zero_iff]; left; ring
    rw [ez] at c2
    have c6 : cL 1 = 0 := hinj (by rw [c2, map_zero])
    exact one_ne_zero (congrFun c6 0)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

lemma fano_poles [T2Space X] [CompactSpace X] (hA : Fano A) : Poles (toRS A hA.1) := by
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨hc, m, r, s, hm, hs, -, hi⟩ := hA
  have h0 : ∀ x, ∃ k, s k x (A x x) ≠ 0 := fun x => by obtain ⟨j, hj, -⟩ := hi x; exact ⟨j, hj⟩
  intro p
  obtain ⟨F, e, hF, he, hp⟩ := pole (toMet (h := hc) hm hs h0) (curv hm hs h0 hi) p
  exact ⟨F, hF, poleAt_of he hp⟩

/-- Smoothness in line coordinates gives smoothness in the original coordinates. -/
lemma sm_back {B : Atlas 1 X} {hA : ComplexAtlas A} {hB : ComplexAtlas B} {f : X → X}
    (hf : ∀ i j x, x ∈ ((toRS A hA).a i).source → f x ∈ ((toRS B hB).a j).source →
      ContDiffAt ℝ ∞ (fun z => (toRS B hB).a j (f (((toRS A hA).a i).symm z))) ((toRS A hA).a i x)) : SmoothMap A B f := by
  intro i j x hx hfx
  have h1 := hf i j x hx hfx
  refine contDiffAt_pi.2 fun k => ?_
  rw [Subsingleton.elim k 0]
  have h2 : ContDiffAt ℝ ∞ (fun v : Coord 1 => v 0) (A i x) := contDiffAt_pi.1 contDiffAt_id 0
  have h3 := ContDiffAt.comp (A i x) (g := fun z => (toRS B hB).a j (f (((toRS A hA).a i).symm z))) (f := fun v : Coord 1 => v 0) h1 h2
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  simp only [comp_apply, toRS_symm, cL_eta, toRS_ap]

/-- Fano structures of dimension one on the same space are diffeomorphic. -/
theorem fano_curves [T2Space X] [CompactSpace X] [ConnectedSpace X] (A B : Atlas 1 X) (hA : Fano A) (hB : Fano B) :
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm := by
  obtain ⟨f, h1, h2⟩ := diffeo (fano_poles hA) (fano_poles hB)
  exact ⟨f, sm_back h1, sm_back h2⟩

end FanoC
end

/-- Fano structures of complex dimension one on the same space are diffeomorphic. -/
theorem OMA.solution : OMA.R_mo_373218_R1_H2_R1_H1_R1.H1 := by
  intro X _ _ _ _ A B _ hA hB _
  exact FanoC.fano_curves A B hA hB
