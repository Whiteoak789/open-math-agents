import OMAReductions.R_mo_293768_R1
import Mathlib

/-!
# The hyperelliptic model of a surface of genus two, and quadratic graphs on it

Target: `mo-293768.R1.H1`, a step of the reduction `reductions/mo-293768.R1.lean`.
Question: https://mathoverflow.net/questions/293768

**The result is known.** A compact Riemann surface of genus two is the curve `y² = h(x)` with a monic squarefree quintic `h`, and a
root of a quadratic equation over `ℂ[x]` with discriminant `h G²` is a meromorphic function on it. No novelty is claimed. This step
alone does not construct the map asked for in the question, which also needs the steps H2 and H3 of the reduction.

Write `Om` for the space of holomorphic forms and `H₁` for the first rational homology. Triangulations and the Riemann-Roch theorem
are not used.

1. The operator `∂̄` has closed range. Hence a principal part comes from a meromorphic function as soon as its residue pairing with
   every holomorphic form vanishes (`Hyp2.mit`), and residues add up to zero (`Hyp2.resid`).
2. Every real functional on `H₁` is the real part of the periods of a holomorphic form (`Hyp2.per_surj`): a singular cocycle has local
   potentials, a partition of unity makes their differences smooth, and a Hodge decomposition does the rest (`Hyp2.hodge1`).
   So `dim H₁ = 2 dim Om` (`Hyp2.betti`). Here `dim Om = 2`. The sphere has no holomorphic forms, so its `H₁` vanishes (`Hyp2.sp_h1`).
3. Some nonzero form vanishes twice at some point `p`. Otherwise the Wronskian of a basis has no zero, and the cube of a form divided by
   it is a holomorphic function with a zero (`Hyp2.wst`).
4. At `p` the pole orders one and three do not occur, by the residue theorem. By counting dimensions there are functions `x` and `y` with
   their only pole at `p`, of orders two and five (`Hyp2.xy_ex`).
5. Comparing pole orders gives `y² = h(x)` after completing the square (`Hyp2.eqn`). A double root of `h`, or a missing point
   `(a, b)` with `b ≠ 0`, would give a function with pole order three. The residues of `dx / (x - a)` show that `x` takes each value at
   most twice. So `(x, y)` is injective where `y ≠ 0` (`Hyp2.model`).
6. The root `(-B + y G) / (2 A)` extends to a holomorphic map to the sphere (`Hyp2.ext_map`). The map is open. So if a fibre had `n + 1`
   points, a nearby general fibre would too, and the quadratic equation would be a polynomial of degree at most `n` in `x`
   with `n + 1` roots (`Hyp2.Ext.deg`). The graph points and the local equations follow from the two forms of the quadratic formula
   (`Hyp2.Ext.fin_pt`, `Hyp2.Ext.inf_pt`).

The proof does not use the second countability hypothesis.

The parts marked "shared (1)" were written for the proof of `mo-373218.R1.H2.R1.H1.R1.H1`, and the parts marked "shared (2)" for the proof
of the step `mo-293768.R1.H2`. They are repeated here without the declarations that are not needed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-373218.R1.H2.R1.H1.R1.H1.lean
-/

/-! ### Part: Pln (shared (1)) -/
section
open Set Topology Filter Function MeasureTheory Complex
open scoped ContDiff ComplexConjugate
namespace Hyp2

/-- The operator `∂/∂z̄`. -/
noncomputable def db (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)
/-- The operator `∂/∂z`. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

lemma db_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : db f z = db g z := by simp only [db, h.fderiv_eq]
lemma dz_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by simp only [dz, h.fderiv_eq]

lemma db_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y * g y) z = db f z * g z + f z * db g z := by
  simp only [db, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
lemma db_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y + g y) z = db f z + db g z := by
  simp only [db, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring
lemma dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun y => f y + g y) z = dz f z + dz g z := by
  simp only [dz, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring
lemma db_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    db (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, db (f i) z := by
  simp only [db, fderiv_fun_sum hf, ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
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


lemma fderiv_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun y => conj (f y)) z v = conj (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun y => conj (f y)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]; simp
lemma db_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) : db (fun y => conj (f y)) z = conj (dz f z) := by
  simp only [db, dz, fderiv_conj hf, map_mul, map_sub, conj_I, map_div₀, map_one, map_ofNat]; ring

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

end Hyp2
end

/-! ### Part: Wey (shared (1)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate Convolution
namespace Hyp2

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

end Hyp2
end

/-! ### Part: Mea (shared (1)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace Hyp2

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

end Hyp2
end

/-! ### Part: Frm (shared (1)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace Hyp2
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

end Hyp2
end

/-! ### Part: Boc (shared (1)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}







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





variable [MeasurableSpace X] [BorelSpace X]


end Hyp2
end

/-! ### Part: Sol (shared (1)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Hyp2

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


end Hyp2
end

/-! ### Part: Pol (shared (1)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace Hyp2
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


end Hyp2
end

/-! ### Part: Pom (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate Convolution ENNReal
namespace Hyp2

lemma inv_li : LocallyIntegrable (fun z : ℂ => z⁻¹) := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) ?_ ?_
  · exact Eventually.of_forall fun z => by rw [Real.rpow_neg (norm_nonneg z), Real.rpow_one, one_mul, norm_inv]
  · exact measurable_inv.aestronglyMeasurable

lemma db_cont {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : Continuous (db f) :=
  continuous_iff_continuousAt.2 fun z => (cd_db hf.contDiffAt).continuousAt
lemma db_cs {f : ℂ → ℂ} (hs : HasCompactSupport f) : HasCompactSupport (db f) :=
  HasCompactSupport.intro hs fun z hz => by by_contra h; exact hz (db_supp h)

lemma pol_int {G : ℂ → ℂ} (h : Integrable G) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • G (Complex.polarCoord.symm p)) Complex.polarCoord.target := by
  have h1 : Integrable (fun p : ℝ × ℝ => G (measurableEquivRealProd.symm p)) :=
    (Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_of_integrable h
  have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn
    (fun p : ℝ × ℝ => G (measurableEquivRealProd.symm p))).1 h1.integrableOn
  rw [Complex.polarCoord_target, ← polarCoord_target]
  refine h2.congr_fun (fun p hp => ?_) polarCoord.open_target.measurableSet
  simp only [det_fderivPolarCoordSymm]
  rw [abs_of_pos hp.1]; rfl

/-- The Cauchy-Pompeiu formula at the origin. -/
theorem pompeiu {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : ∫ z, db f z * z⁻¹ = -(Real.pi : ℂ) * f 0 := by
  have iG : Integrable fun z => db f z * z⁻¹ := by
    have := inv_li.integrable_smul_left_of_hasCompactSupport (db_cont hf) (db_cs hs)
    simpa [smul_eq_mul] using this
  set e : ℝ → ℂ := fun t => Complex.exp (t * I) with he
  have hde : ∀ t, HasDerivAt e (e t * I) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I t := by simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const I
    exact h1.cexp
  have ce : Continuous e := by fun_prop
  have df : Differentiable ℝ f := hf.differentiable (by simp)
  let P : ℝ × ℝ → ℂ := fun p => (1 / 2) * fderiv ℝ f (p.1 * e p.2) (e p.2)
  let Q : ℝ → ℝ → ℂ := fun r t => (1 / 2) * (I * (r : ℂ)⁻¹) * fderiv ℝ f (r * e t) (r * (e t * I))
  have cP : Continuous P := by
    have h1 := hf.continuous_fderiv (by simp)
    have h2 : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ) * e p.2) := by fun_prop
    exact continuous_const.mul ((h1.comp h2).clm_apply (by fun_prop))
  have tgt : Complex.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := Complex.polarCoord_target
  have symm_eq : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = p.1 * e p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply, he]; simp only [exp_mul_I]
    push_cast; rfl
  have key : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (db f (Complex.polarCoord.symm p) * (Complex.polarCoord.symm p)⁻¹) = P p + Q p.1 p.2 := by
    rintro ⟨r, t⟩ ⟨hr, -⟩
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hr)
    have hee : e t ≠ 0 := Complex.exp_ne_zero _
    have hcc : conj (e t) = (e t)⁻¹ := by
      rw [he]; simp only; rw [← Complex.exp_conj, ← Complex.exp_neg]; simp
    rw [symm_eq]
    simp only [P, Q, real_smul]
    rw [fderiv_eq f _ (e t), fderiv_eq f _ (r * (e t * I))]
    simp only [map_mul, conj_ofReal, conj_I, hcc]
    field_simp
    linear_combination (db f (r * e t) - e t ^ 2 * dz f (r * e t)) * I_sq
  have hT : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := measurableSet_Ioi.prod measurableSet_Ioo
  have iPol : IntegrableOn (fun p : ℝ × ℝ => P p + Q p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have h1 := pol_int iG
    rw [tgt] at h1
    exact h1.congr_fun key hT
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ ball 0 R := by
    obtain ⟨R, h⟩ := hs.isBounded.subset_ball_lt 0 0
    exact ⟨R, h.1, h.2⟩
  have ne : ∀ t, ‖e t‖ = 1 := fun t => by rw [he]; exact norm_exp_ofReal_mul_I t
  have far : ∀ r : ℝ, R ≤ r → ∀ t, (r : ℂ) * e t ∉ tsupport f := fun r hr t h => by
    have := hR h
    rw [mem_ball_zero_iff, norm_mul, ne, mul_one, norm_real, Real.norm_of_nonneg (hR0.le.trans hr)] at this
    linarith
  have Pfar : ∀ p : ℝ × ℝ, R ≤ p.1 → P p = 0 := fun p hp => by
    simp only [P]
    rw [image_eq_zero_of_notMem_tsupport (fun h => far p.1 hp p.2 (tsupport_fderiv_subset ℝ h))]; simp
  have iP : IntegrableOn P (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have h1 : IntegrableOn P (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := cP.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 : IntegrableOn P (Ioi R ×ˢ Ioo (-Real.pi) Real.pi) :=
      (integrableOn_zero).congr_fun (fun p hp => (Pfar p (le_of_lt hp.1)).symm) (measurableSet_Ioi.prod measurableSet_Ioo)
    refine (h1.union h2).mono_set ?_
    rintro ⟨r, t⟩ ⟨h3, h4⟩
    by_cases h : r ≤ R
    · exact Or.inl ⟨⟨le_of_lt h3, h⟩, Ioo_subset_Icc_self h4⟩
    · exact Or.inr ⟨not_le.1 h, h4⟩
  have iQ : IntegrableOn (fun p : ℝ × ℝ => Q p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    refine (iPol.sub iP).congr_fun (fun p _ => ?_) hT
    simp
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have Q0 : ∀ r : ℝ, ∫ t in Ioo (-Real.pi) Real.pi, Q r t = 0 := by
    intro r
    have hd : ∀ t ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (fun t : ℝ => f (r * e t)) (fderiv ℝ f (r * e t) (r * (e t * I))) t := fun t _ =>
      (df _).hasFDerivAt.comp_hasDerivAt t ((hde t).const_mul (r : ℂ))
    have hi : IntervalIntegrable (fun t => fderiv ℝ f (r * e t) (r * (e t * I))) volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((hf.continuous_fderiv (by simp)).comp (by fun_prop : Continuous fun t => (r : ℂ) * e t)).clm_apply (by fun_prop)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    have h2 : e Real.pi = e (-Real.pi) := by rw [he]; simp [Complex.exp_neg]
    rw [h2, sub_self, intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo] at h1
    simp only [Q]
    rw [integral_const_mul, h1, mul_zero]
  have P0 : ∀ t : ℝ, ∫ r in Ioi (0 : ℝ), P (r, t) = -(1 / 2) * f 0 := by
    intro t
    have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => (1 / 2) * f (r * e t)) (P (r, t)) r := fun r _ => by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * e t) (e t) r := by simpa using (ofRealCLM.hasDerivAt (x := r)).mul_const (e t)
      exact ((df _).hasFDerivAt.comp_hasDerivAt r h1).const_mul (1 / 2 : ℂ)
    have hi : IntegrableOn (fun r => P (r, t)) (Ioi 0) := by
      have c1 : Continuous fun r => P (r, t) := cP.comp (by fun_prop)
      have h1 : IntegrableOn (fun r => P (r, t)) (Icc 0 R) := c1.continuousOn.integrableOn_compact isCompact_Icc
      have h2 : IntegrableOn (fun r => P (r, t)) (Ioi R) :=
        (integrableOn_zero).congr_fun (fun r hr => (Pfar (r, t) (le_of_lt hr)).symm) measurableSet_Ioi
      refine (h1.union h2).mono_set fun r hr => ?_
      by_cases h : r ≤ R
      · exact Or.inl ⟨le_of_lt hr, h⟩
      · exact Or.inr (not_le.1 h)
    have hl : Tendsto (fun r : ℝ => (1 / 2) * f (r * e t)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop R] with r hr
      rw [image_eq_zero_of_notMem_tsupport (far r hr t), mul_zero]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl]; simp
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, setIntegral_congr_fun hT key, integral_add iP iQ]
  have e1 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, Q p.1 p.2 = 0 := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact iQ)]
    simp [Q0]
  have e2 : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, P p = -(Real.pi : ℂ) * f 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm]
    · simp only [P0]
      rw [integral_const]; simp [hpi]
      rw [max_eq_left (by positivity)]; push_cast; ring
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact iP
  rw [e1, e2, add_zero]

/-- The Cauchy transform. -/
noncomputable def cau (f : ℂ → ℂ) : ℂ → ℂ := fun x => (Real.pi : ℂ)⁻¹ * ∫ y, y⁻¹ * f (x - y)

lemma cau_eq (f : ℂ → ℂ) : cau f = fun x => (Real.pi : ℂ)⁻¹ * ((fun z : ℂ => z⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x := by
  funext x; rw [cau, convolution_def]; rfl

lemma cau_sm {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : ContDiff ℝ ∞ (cau f) := by
  rw [cau_eq]
  exact contDiff_const.mul (hs.contDiff_convolution_right _ inv_li hf)

lemma cau_db {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (x : ℂ) : db (cau f) x = f x := by
  have h1 := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) inv_li (hf.of_le (by simp)) x
  have ex : ConvolutionExistsAt (fun z : ℂ => z⁻¹) (fderiv ℝ f) x ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ) volume :=
    (hs.fderiv (𝕜 := ℝ)).convolutionExists_right _ inv_li (hf.continuous_fderiv (by simp)) x
  have h2 : ∀ v : ℂ, fderiv ℝ ((fun z : ℂ => z⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x v = ∫ y, y⁻¹ * fderiv ℝ f (x - y) v := by
    intro v
    rw [h1.fderiv, convolution_def, ContinuousLinearMap.integral_apply ex]
    simp [ContinuousLinearMap.precompR_apply]
  have h3 : ∀ v : ℂ, Integrable fun y => y⁻¹ * fderiv ℝ f (x - y) v := by
    intro v
    refine (ContinuousLinearMap.integrable_comp (ContinuousLinearMap.apply ℝ ℂ v) ex).congr (Eventually.of_forall fun y => ?_)
    simp [ContinuousLinearMap.precompR_apply]
  have h4 : ∀ y, db (fun y => f (x - y)) y = - db f (x - y) := by
    intro y
    have a : HasFDerivAt (fun y => x - y) (-(ContinuousLinearMap.id ℝ ℂ)) y := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have c : HasFDerivAt (fun y => f (x - y)) _ y := ((hf.differentiable (by simp) (x - y)).hasFDerivAt).comp y a
    rw [db, db, c.fderiv]; simp; ring
  have cs : HasCompactSupport fun y => f (x - y) := hs.comp_homeomorph (Homeomorph.subLeft x)
  have p := pompeiu (f := fun y => f (x - y)) (hf.comp (contDiff_const.sub contDiff_id)) cs
  simp only [h4, sub_zero] at p
  have hd : DifferentiableAt ℝ ((fun z : ℂ => z⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x := h1.differentiableAt
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : db (cau f) x = (Real.pi : ℂ)⁻¹ * db ((fun z : ℂ => z⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x := by
    rw [cau_eq, db_mul (differentiableAt_const _) hd, db_hol (differentiableAt_const _)]; ring
  have e2 : db ((fun z : ℂ => z⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) x = ∫ y, y⁻¹ * db f (x - y) := by
    rw [db, h2, h2, ← integral_const_mul, ← integral_add (h3 1) ((h3 I).const_mul I), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [db]; ring
  have e3 : ∫ y, -db f (x - y) * y⁻¹ = -∫ y, y⁻¹ * db f (x - y) := by
    rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun y => ?_); simp only; ring
  rw [e1, e2, eq_neg_iff_add_eq_zero.2 (show (∫ y, y⁻¹ * db f (x - y)) + -((Real.pi : ℂ) * f x) = 0 by rw [e3] at p; linear_combination -p), neg_neg]
  field_simp

/-- The square bound for the Cauchy transform. -/
lemma cau_L2 (ρ : ℝ) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ (f : ℂ → ℂ) (c : ℂ), Continuous f → support f ⊆ ball c ρ →
    ∫⁻ x in ball c ρ, ‖cau f x‖ₑ ^ 2 ≤ A * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let k : ℂ → ℝ≥0∞ := (ball (0 : ℂ) (2 * ρ)).indicator fun z => ‖z⁻¹‖ₑ
  have mk : Measurable k := (measurable_inv.enorm).indicator measurableSet_ball
  set B := ∫⁻ z, k z with hB
  have hBf : B ≠ ⊤ := by
    rw [hB, lintegral_indicator measurableSet_ball]
    exact ((inv_li.integrableOn_isCompact (isCompact_closedBall 0 (2 * ρ))).mono_set ball_subset_closedBall).2.ne
  have hn : ‖(Real.pi : ℂ)⁻¹‖ₑ ≠ ⊤ := enorm_ne_top
  refine ⟨‖(Real.pi : ℂ)⁻¹‖ₑ ^ 2 * (B * B), by finiteness, fun f c hf hs => ?_⟩
  have mf : Measurable fun x => ‖f x‖ₑ := hf.measurable.enorm
  have pt : ∀ x ∈ ball c ρ, ‖cau f x‖ₑ ^ 2 ≤ ‖(Real.pi : ℂ)⁻¹‖ₑ ^ 2 * (B * ∫⁻ y, k y * ‖f (x - y)‖ₑ ^ 2) := by
    intro x hx
    rw [cau, enorm_mul, mul_pow]
    gcongr
    have h1 : ‖∫ y, y⁻¹ * f (x - y)‖ₑ ≤ ∫⁻ y, k y * ‖f (x - y)‖ₑ := by
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
      by_cases h : x - y ∈ ball c ρ
      · have : y ∈ ball (0 : ℂ) (2 * ρ) := by
          rw [mem_ball_zero_iff, show y = (x - c) - (x - y - c) by ring]
          rw [mem_ball, dist_eq_norm] at h hx
          exact (norm_sub_le _ _).trans_lt (by linarith)
        simp only [k, indicator_of_mem this, enorm_mul, le_refl]
      · rw [notMem_support.1 fun h2 => h (hs h2)]; simp
    have ms : Measurable fun y => ‖f (x - y)‖ₑ := mf.comp (measurable_const.sub measurable_id)
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      (f := fun y => k y ^ (1 / 2 : ℝ)) (g := fun y => k y ^ (1 / 2 : ℝ) * ‖f (x - y)‖ₑ)
      (mk.pow_const _).aemeasurable ((mk.pow_const _).mul ms).aemeasurable
    have hk : ∀ y, k y ^ (1 / 2 : ℝ) * k y ^ (1 / 2 : ℝ) = k y := fun y => by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    have hk2 : ∀ y, (k y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = k y := fun y => by rw [← ENNReal.rpow_mul]; norm_num
    simp only [Pi.mul_apply, ← mul_assoc, hk, hk2, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two (α := ℝ))] at h2
    calc ‖∫ y, y⁻¹ * f (x - y)‖ₑ ^ 2 ≤ (B ^ (1 / 2 : ℝ) * (∫⁻ y, k y * ‖f (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr; exact h1.trans h2
      _ = B * ∫⁻ y, k y * ‖f (x - y)‖ₑ ^ 2 := by
          rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
  calc ∫⁻ x in ball c ρ, ‖cau f x‖ₑ ^ 2
      ≤ ∫⁻ x in ball c ρ, ‖(Real.pi : ℂ)⁻¹‖ₑ ^ 2 * (B * ∫⁻ y, k y * ‖f (x - y)‖ₑ ^ 2) := setLIntegral_mono' measurableSet_ball pt
    _ ≤ ∫⁻ x, ‖(Real.pi : ℂ)⁻¹‖ₑ ^ 2 * (B * ∫⁻ y, k y * ‖f (x - y)‖ₑ ^ 2) := setLIntegral_le_lintegral _ _
    _ = ‖(Real.pi : ℂ)⁻¹‖ₑ ^ 2 * (B * B) * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
      have mm : Measurable (Function.uncurry fun x y : ℂ => k y * ‖f (x - y)‖ₑ ^ 2) :=
        (mk.comp measurable_snd).mul ((mf.comp (measurable_fst.sub measurable_snd)).pow_const 2)
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ hBf, lintegral_lintegral_swap mm.aemeasurable]
      have : ∀ y, ∫⁻ x, k y * ‖f (x - y)‖ₑ ^ 2 = k y * ∫⁻ x, ‖f x‖ₑ ^ 2 := fun y => by
        have m : Measurable fun x => ‖f (x - y)‖ₑ ^ 2 := (hf.measurable.comp (measurable_id.sub_const y)).enorm.pow_const 2
        rw [lintegral_const_mul _ m,
          lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ 2) y]
      simp only [this]
      rw [lintegral_mul_const _ mk]; ring

end Hyp2
end

/-! ### Part: Mex (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma nsq_sm' {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) : ContDiffAt ℝ ∞ (fun y => ‖f y‖ ^ 2) z :=
  ((hf.contDiffAt (n := ∞)).restrict_scalars ℝ).norm_sq ℝ

lemma T_ne0 {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : deriv (S.T i j) z ≠ 0 := RS.T_ne hz

/-- Cocycle rule for the derivatives. -/
lemma T_coc {i j k : X} {z : ℂ} (hj : z ∈ S.dom i j) (hk : z ∈ S.dom i k) :
    S.T i j z ∈ S.dom j k ∧ S.T j k (S.T i j z) = S.T i k z ∧
      deriv (S.T i k) z = deriv (S.T j k) (S.T i j z) * deriv (S.T i j) z := by
  have e : ∀ y ∈ S.dom i j, (S.a j).symm (S.T i j y) = (S.a i).symm y := fun y hy => (S.a j).left_inv hy.2
  have m : S.T i j z ∈ S.dom j k := ⟨(S.a j).map_source hj.2, by rw [mem_preimage, e z hj]; exact hk.2⟩
  have h : ∀ y ∈ S.dom i j, S.T j k (S.T i j y) = S.T i k y := fun y hy => by
    change S.a k ((S.a j).symm (S.T i j y)) = S.a k ((S.a i).symm y); rw [e y hy]
  refine ⟨m, h z hj, ?_⟩
  have h1 : S.T i k =ᶠ[𝓝 z] fun y => S.T j k (S.T i j y) := by
    filter_upwards [(RS.dom_open i j).mem_nhds hj] with y hy using (h y hy).symm
  rw [h1.deriv_eq]
  exact deriv_comp z (RS.T_hol m) (RS.T_hol hj)

/-- Every compact surface has a conformal metric. -/
theorem met_ex [T2Space X] [CompactSpace X] : Nonempty (Met S) := by
  choose b K sb cK hK b0 b1 br using bump (S := S)
  have op : ∀ x, IsOpen {y | b x y ≠ 0} := fun x => isOpen_ne_fun (sb x).cont continuous_const
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ op (fun y _ => mem_iUnion.2 ⟨y, by simp [b1]⟩)
  have cov : ∀ y, ∃ x ∈ t, b x y ≠ 0 := fun y => by simpa using ht (mem_univ y)
  have rb : ∀ x y, 0 ≤ (b x y).re := fun x y => by obtain ⟨r, h, e⟩ := br x y; rw [e]; simpa using h
  let q : X → ℂ → ℝ := fun i z => ∑ k ∈ t, (b k ((S.a i).symm z)).re * ‖deriv (S.T i k) z‖ ^ 2
  have src : ∀ k y, b k y ≠ 0 → y ∈ (S.a k).source := fun k y h => hK k (by by_contra h2; exact h (b0 k y h2))
  have qpos : ∀ i, ∀ z ∈ (S.a i).target, 0 < q i z := by
    intro i z hz
    obtain ⟨k, hk, hb⟩ := cov ((S.a i).symm z)
    refine Finset.sum_pos' (fun x _ => mul_nonneg (rb _ _) (sq_nonneg _)) ⟨k, hk, ?_⟩
    have h1 := norm_pos_iff.2 (T_ne0 (S := S) (i := i) (j := k) ⟨hz, src k _ hb⟩)
    obtain ⟨r, h, e⟩ := br k ((S.a i).symm z)
    have h2 : 0 < (b k ((S.a i).symm z)).re := by
      refine lt_of_le_of_ne (rb _ _) fun h3 => hb ?_
      rw [e] at h3 ⊢; simp at h3; simp [← h3]
    positivity
  refine ⟨⟨fun i z => -Real.log (q i z), fun i z hz => (ContDiffAt.log ?_ (qpos i z hz).ne').neg, ?_⟩⟩
  · refine ContDiffAt.sum fun k _ => ?_
    by_cases h : (S.a i).symm z ∈ (S.a k).source
    · have hd : z ∈ S.dom i k := ⟨hz, h⟩
      exact (reCLM.contDiff.contDiffAt.comp z (sb k i z hz)).mul (nsq_sm' (T_an hd).deriv)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h1 : (S.a i).symm z ∈ (K k)ᶜ := fun h2 => h (hK k h2)
      filter_upwards [((S.a i).symm.continuousAt hz).preimage_mem_nhds ((cK k).isClosed.isOpen_compl.mem_nhds h1)] with y hy
      rw [b0 k _ hy]; simp
  · intro i j z hz
    have hj : S.T i j z ∈ (S.a j).target := (S.a j).map_source hz.2
    have hq : q i z = q j (S.T i j z) * ‖deriv (S.T i j) z‖ ^ 2 := by
      simp only [q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e : (S.a j).symm (S.T i j z) = (S.a i).symm z := (S.a j).left_inv hz.2
      rw [e]
      by_cases h : b k ((S.a i).symm z) = 0
      · rw [h]; simp
      · rw [(T_coc hz ⟨hz.1, src k _ h⟩).2.2, norm_mul, mul_pow]; ring
    have h1 := qpos j _ hj
    have h2 : 0 < ‖deriv (S.T i j) z‖ ^ 2 := by have := norm_pos_iff.2 (T_ne0 hz); positivity
    rw [Real.exp_neg, Real.exp_neg, Real.exp_log h1, Real.exp_log (qpos i z hz.1), hq,
      mul_inv, mul_assoc, inv_mul_cancel₀ h2.ne', mul_one]

end Hyp2
end

/-! ### Part: Loc (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace Hyp2

/-- Local decomposition: a smooth function is holomorphic up to an error controlled by `∂̄`. -/
lemma loc_dec (c0 : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ f : ℂ → ℂ, (∀ z ∈ closedBall c0 ρ, ContDiffAt ℝ ∞ f z) →
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c0 (ρ / 2)) ∧
      ∫⁻ z in ball c0 (ρ / 2), ‖f z - h z‖ₑ ^ 2 ≤ A * ∫⁻ z in ball c0 ρ, ‖db f z‖ₑ ^ 2 := by
  obtain ⟨A, hA, hL⟩ := cau_L2 ρ
  refine ⟨A, hA, fun f hf => ?_⟩
  let β : ContDiffBump c0 := ⟨ρ / 2, 3 * ρ / 4, by positivity, by linarith⟩
  let F : ℂ → ℂ := fun z => (β z : ℂ) * db f z
  have tβ : tsupport β ⊆ closedBall c0 (3 * ρ / 4) := by rw [β.tsupport_eq]
  have z0 : ∀ z ∉ tsupport β, F z = 0 := fun z hz => by simp only [F]; rw [image_eq_zero_of_notMem_tsupport hz]; simp
  have sF : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport β
    · exact (ofRealCLM.contDiff.contDiffAt.comp z β.contDiffAt).mul (cd_db (hf z (closedBall_subset_closedBall (by linarith) (tβ hz))))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hz] with y hy using z0 y hy
  have cF : HasCompactSupport F := HasCompactSupport.intro β.hasCompactSupport z0
  have hs : support F ⊆ ball c0 ρ := fun z hz => by
    have : z ∈ tsupport β := by by_contra h; exact hz (z0 z h)
    exact closedBall_subset_ball (by linarith) (tβ this)
  refine ⟨fun z => f z - cau F z, fun z hz => ?_, ?_⟩
  · have hz' : z ∈ closedBall c0 ρ := ball_subset_closedBall (ball_subset_ball (by linarith) hz)
    have d1 := cd_diff (hf z hz')
    have d2 : DifferentiableAt ℝ (cau F) z := (cau_sm sF cF).differentiable (by simp) z
    have h1 : db (fun z => f z - cau F z) z = 0 := by
      have e : db (fun z => f z - cau F z) z = db f z - db (cau F) z := by
        simp only [db]; rw [fderiv_fun_sub d1 d2]; simp; ring
      rw [e, cau_db sF cF]; simp only [F]
      rw [β.one_of_mem_closedBall (ball_subset_closedBall hz)]; simp
    exact (hol_of_db (d1.sub d2) h1).differentiableWithinAt
  · simp only [sub_sub_cancel]
    calc ∫⁻ z in ball c0 (ρ / 2), ‖cau F z‖ₑ ^ 2 ≤ ∫⁻ z in ball c0 ρ, ‖cau F z‖ₑ ^ 2 :=
          lintegral_mono_set (ball_subset_ball (by linarith))
      _ ≤ A * ∫⁻ z, ‖F z‖ₑ ^ 2 := hL F c0 sF.continuous hs
      _ ≤ A * ∫⁻ z in ball c0 ρ, ‖db f z‖ₑ ^ 2 := by
          refine mul_le_mul_right ?_ A
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun z => ?_
          by_cases hz : z ∈ ball c0 ρ
          · rw [indicator_of_mem hz]; gcongr
            simp only [F]; rw [enorm_mul]
            refine mul_le_of_le_one_left (by positivity) ?_
            rw [← ofReal_norm_eq_enorm, norm_real, Real.norm_of_nonneg β.nonneg]
            exact ENNReal.ofReal_le_one.2 β.le_one
          · rw [notMem_support.1 fun h => hz (hs h)]; simp

/-- Montel's theorem for square-integrable holomorphic functions. -/
lemma montel {c0 : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {h : ℕ → ℂ → ℂ} (hh : ∀ n, DifferentiableOn ℂ (h n) (ball c0 ρ)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ n, ∫⁻ z in ball c0 ρ, ‖h n z‖ₑ ^ 2 ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g (ball c0 (ρ / 4)) ∧
      TendstoUniformlyOn (fun n => h (φ n)) g atTop (ball c0 (ρ / 4)) := by
  set A : ℝ := Real.pi * (ρ / 4) ^ 2
  have hA : 0 < A := by positivity
  set B : ℝ := A⁻¹ * (A + M.toReal) with hB
  have bd : ∀ n, ∀ z ∈ ball c0 (3 * ρ / 4), ‖h n z‖ ≤ B := by
    intro n z hz
    have sub : closedBall z (ρ / 4) ⊆ ball c0 ρ := closedBall_subset_ball' (by have := mem_ball.1 hz; linarith)
    have hz2 : ball z (ρ / 4) ⊆ ball c0 ρ := ball_subset_closedBall.trans sub
    obtain ⟨S, hS1, hS2⟩ : ∃ S, ρ / 4 < S ∧ ball z S ⊆ ball c0 ρ := by
      refine ⟨ρ - dist z c0, by have := mem_ball.1 hz; linarith, ball_subset_ball' (by linarith)⟩
    have h1 := area_mean (by positivity) hS1 ((hh n).mono hS2)
    have i1 : IntegrableOn (h n) (ball z (ρ / 4)) :=
      (((hh n).continuousOn.mono sub).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have i2 : IntegrableOn (fun w => ‖h n w‖ ^ 2) (ball z (ρ / 4)) :=
      ((((hh n).continuousOn.mono sub).norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have i3 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball z (ρ / 4)) := integrableOn_const (measure_ball_lt_top).ne
    have vol : ∫ _ in ball z (ρ / 4), (1 : ℝ) = A := by
      have := area_mean (g := fun _ => 1) (c := z) (s := ρ / 4) (S := ρ) (by positivity) (by linarith) (differentiableOn_const _)
      have h2 : ((∫ _ in ball z (ρ / 4), (1 : ℝ) : ℝ) : ℂ) = (A : ℂ) := by
        rw [← integral_complex_ofReal]; simpa [A] using this
      exact_mod_cast h2
    have h2 : ∫ w in ball z (ρ / 4), ‖h n w‖ ^ 2 ≤ M.toReal := by
      have e : ∫ w in ball z (ρ / 4), ‖h n w‖ ^ 2 = (∫⁻ w in ball z (ρ / 4), ‖h n w‖ₑ ^ 2).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) i2.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun w => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      rw [e]
      exact ENNReal.toReal_mono hM ((lintegral_mono_set hz2).trans (hb n))
    have h3 : ‖∫ w in ball z (ρ / 4), h n w‖ ≤ A + M.toReal := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have : ∫ w in ball z (ρ / 4), ‖h n w‖ ≤ ∫ w in ball z (ρ / 4), (1 + ‖h n w‖ ^ 2) :=
        integral_mono i1.norm (i3.add i2) fun w => by simp only; nlinarith [sq_nonneg (‖h n w‖ - 1), norm_nonneg (h n w)]
      have e : ∫ w in ball z (ρ / 4), (1 + ‖h n w‖ ^ 2) = (∫ _ in ball z (ρ / 4), (1 : ℝ)) + ∫ w in ball z (ρ / 4), ‖h n w‖ ^ 2 :=
        integral_add i3 i2
      rw [e, vol] at this; linarith
    rw [h1, norm_smul, Real.norm_of_nonneg hA.le] at h3
    rw [hB, ← div_eq_inv_mul, le_div_iff₀ hA]; linarith
  have hB0 : 0 ≤ B := by positivity
  set L : ℝ := B / (ρ / 4)
  have hL0 : 0 ≤ L := by positivity
  have der : ∀ n, ∀ z ∈ closedBall c0 (ρ / 4), ‖deriv (h n) z‖ ≤ L := by
    intro n z hz
    have sub : closedBall z (ρ / 4) ⊆ ball c0 (3 * ρ / 4) := closedBall_subset_ball' (by have := mem_closedBall.1 hz; linarith)
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun w hw => bd n w (sub (sphere_subset_closedBall hw))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ (by positivity)]
    exact (hh n).mono (sub.trans (ball_subset_ball (by linarith)))
  have lip : ∀ n, ∀ z ∈ closedBall c0 (ρ / 4), ∀ w ∈ closedBall c0 (ρ / 4), ‖h n w - h n z‖ ≤ L * ‖w - z‖ := fun n z hz w hw =>
    (convex_closedBall c0 (ρ / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (hh n).differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hy))) (der n) hz hw
  let K := closedBall c0 (ρ / 4)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have ss : K ⊆ ball c0 ρ := closedBall_subset_ball (by linarith)
  let F : ℕ → BoundedContinuousFunction K ℂ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun z => h n z, continuousOn_iff_continuous_restrict.1 ((hh n).continuousOn.mono ss)⟩
  have cpt : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) B) (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ z ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact bd n z (closedBall_subset_ball (by linarith) z.2)
    · have : UniformEquicontinuous ((↑) : range F → K → ℂ) := by
        refine LipschitzWith.uniformEquicontinuous _ ⟨L, hL0⟩ ?_
        rintro ⟨_, n, rfl⟩
        refine LipschitzWith.of_dist_le_mul fun z w => ?_
        rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
        exact lip n w w.2 z z.2
      exact this.equicontinuous
  obtain ⟨G, -, φ, hφ, hG⟩ := cpt.tendsto_subseq (x := F) fun n => subset_closure ⟨n, rfl⟩
  have un := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hG
  classical
  let g : ℂ → ℂ := fun z => if hz : z ∈ K then G ⟨z, hz⟩ else 0
  have ug : TendstoUniformlyOn (fun n => h (φ n)) g atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have e : g ∘ ((↑) : K → ℂ) = G := by funext z; simp only [g, comp_apply, dif_pos z.2]
    rw [e]; exact un
  have ug' := ug.mono (ball_subset_closedBall (x := c0) (ε := ρ / 4))
  exact ⟨φ, g, hφ, ug'.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (hh _).mono (ball_subset_ball (by linarith))) isOpen_ball, ug'⟩

/-- Montel for finitely many sequences. -/
lemma montel_fin {ι : Type*} (t : Finset ι) {c0 : ι → ℂ} {ρ : ι → ℝ} (hρ : ∀ j, 0 < ρ j) (h : ι → ℕ → ℂ → ℂ)
    (hh : ∀ j n, DifferentiableOn ℂ (h j n) (ball (c0 j) (ρ j))) {M : ι → ℝ≥0∞} (hM : ∀ j, M j ≠ ⊤)
    (hb : ∀ j n, ∫⁻ z in ball (c0 j) (ρ j), ‖h j n z‖ₑ ^ 2 ≤ M j) :
    ∃ (φ : ℕ → ℕ) (g : ι → ℂ → ℂ), StrictMono φ ∧ ∀ j ∈ t, DifferentiableOn ℂ (g j) (ball (c0 j) (ρ j / 4)) ∧
      TendstoUniformlyOn (fun n => h j (φ n)) (g j) atTop (ball (c0 j) (ρ j / 4)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨id, fun _ => 0, strictMono_id, by simp⟩
  | insert a t ha ih =>
    obtain ⟨φ, g, hφ, hg⟩ := ih
    obtain ⟨ψ, k, hψ, hk1, hk2⟩ := montel (hρ a) (h := fun n => h a (φ n)) (fun n => hh a _) (hM a) (fun n => hb a _)
    refine ⟨φ ∘ ψ, fun j => if j = a then k else g j, hφ.comp hψ, fun j hj => ?_⟩
    by_cases hja : j = a
    · subst hja; simp only [if_true]; exact ⟨hk1, hk2⟩
    · simp only [if_neg hja]
      obtain ⟨h1, h2⟩ := hg j (Finset.mem_of_mem_insert_of_ne hj hja)
      refine ⟨h1, fun u hu => ?_⟩
      exact hψ.tendsto_atTop.eventually (h2 u hu)

variable {X : Type} [TopologicalSpace X] {S : RS X} [MeasurableSpace X] [BorelSpace X]

/-- Area integrals in a chart. -/
lemma lint_chart {g : Met S} {μ : Measure X} (hμ : IsArea g μ) (j : X) {B : Set ℂ} (hB : MeasurableSet B) (hs : B ⊆ (S.a j).target)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in (S.a j).source ∩ S.a j ⁻¹' B, F x ∂μ = ∫⁻ z in B, ENNReal.ofReal (Real.exp (-g.w j z)) * F ((S.a j).symm z) := by
  have mB := pre_meas S j hB
  have e1 : μ.restrict ((S.a j).source ∩ S.a j ⁻¹' B) = (nu g j).restrict ((S.a j).source ∩ S.a j ⁻¹' B) := by
    rw [← hμ j, Measure.restrict_restrict mB, inter_eq_left.2 inter_subset_left]
  have key := lintegral_withDensity_eq_lintegral_mul₀' (dens_meas g j) ((hF.indicator mB).comp_aemeasurable (symm_meas' g j))
  simp only [comp_def] at key
  rw [e1, ← lintegral_indicator mB, nu, lintegral_map' ((hF.indicator mB).aemeasurable) (symm_meas' g j), key]
  · have hT := (S.a j).open_target.measurableSet
    rw [← lintegral_indicator hT, ← lintegral_indicator hB]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ (S.a j).target
    · by_cases hzB : z ∈ B
      · have : (S.a j).symm z ∈ (S.a j).source ∩ S.a j ⁻¹' B := ⟨(S.a j).map_target hz, by rw [mem_preimage, (S.a j).right_inv hz]; exact hzB⟩
        rw [indicator_of_mem hz, indicator_of_mem hzB]; simp only [Pi.mul_apply, comp_apply]; rw [indicator_of_mem this]
      · have : (S.a j).symm z ∉ (S.a j).source ∩ S.a j ⁻¹' B := fun h => hzB (by have := h.2; rwa [mem_preimage, (S.a j).right_inv hz] at this)
        rw [indicator_of_mem hz, indicator_of_notMem hzB]; simp only [Pi.mul_apply, comp_apply]; rw [indicator_of_notMem this, mul_zero]
    · rw [indicator_of_notMem hz, indicator_of_notMem fun h => hz (hs h)]

end Hyp2
end

/-! ### Part: Clo (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace Hyp2
variable {X : Type} [TopologicalSpace X]

/-- Holomorphic forms, normalized to vanish outside the charts. -/
def Om (S : RS X) : Submodule ℂ (X → ℂ → ℂ) where
  carrier := {c | IsForm S c ∧ (∀ i, ∀ z ∈ (S.a i).target, DifferentiableAt ℂ (c i) z) ∧ ∀ i, ∀ z ∉ (S.a i).target, c i z = 0}
  add_mem' h1 h2 := ⟨h1.1.add h2.1, fun i z hz => (h1.2.1 i z hz).add (h2.2.1 i z hz), fun i z hz => by
    simp [h1.2.2 i z hz, h2.2.2 i z hz]⟩
  zero_mem' := ⟨IsForm.zero, fun i z _ => differentiableAt_const (0 : ℂ), fun _ _ _ => rfl⟩
  smul_mem' k _ h := ⟨h.1.smul k, fun i z hz => (h.2.1 i z hz).const_smul k, fun i z hz => by simp [h.2.2 i z hz]⟩

variable {S : RS X}

lemma sq4 (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ 2 ≤ (b + b) ^ 2 := by gcongr
      _ = 4 * b ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (a + b) ^ 2 ≤ (a + a) ^ 2 := by gcongr
      _ = 4 * a ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_self_add

lemma sq_sub (a b c : ℂ) : ‖a - c‖ₑ ^ 2 ≤ 4 * (‖a - b‖ₑ ^ 2 + ‖b - c‖ₑ ^ 2) := by
  refine le_trans ?_ (sq4 _ _)
  gcongr
  rw [show a - c = (a - b) + (b - c) by ring]; exact enorm_add_le _ _

lemma int_sq_sub {u v w : ℂ → ℂ} {B : Set ℂ} (h : AEMeasurable (fun z => ‖u z - v z‖ₑ ^ 2) (volume.restrict B)) :
    ∫⁻ z in B, ‖u z - w z‖ₑ ^ 2 ≤ 4 * ((∫⁻ z in B, ‖u z - v z‖ₑ ^ 2) + ∫⁻ z in B, ‖v z - w z‖ₑ ^ 2) := by
  rw [← lintegral_add_left' h, ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_mono fun z => sq_sub _ _ _

lemma unif_L2 {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : TendstoUniformlyOn F g atTop (ball c r)) :
    Tendsto (fun n => ∫⁻ z in ball c r, ‖F n z - g z‖ₑ ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ⨆ z ∈ ball c r, ‖F n z - g z‖ₑ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [EMetric.tendstoUniformlyOn_iff.1 h ε hε] with n hn
    refine iSup₂_le fun z hz => ?_
    have := hn z hz
    rw [edist_comm, edist_eq_enorm_sub] at this; exact this.le
  have h2 : Tendsto (fun n => (⨆ z ∈ ball c r, ‖F n z - g z‖ₑ) ^ 2 * volume (ball c r)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := volume (ball c r)) (ENNReal.Tendsto.pow (n := 2) h1) (Or.inr measure_ball_lt_top.ne)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun n => ?_
  refine (setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans (setLIntegral_const _ _).le
  gcongr
  exact le_iSup₂ (f := fun z (_ : z ∈ ball c r) => ‖F n z - g z‖ₑ) z hz

variable [MeasurableSpace X] [BorelSpace X]

lemma nrm_l [CompactSpace X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] {c : X → ℂ → ℂ} (hc : IsForm S c) :
    ∫⁻ x, ENNReal.ofReal (Nrm g c x) ∂μ = ENNReal.ofReal (∫ x, Nrm g c x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal ((Nrm_cont g hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun x => by simp only [Nrm, Pi.zero_apply]; positivity)).symm

lemma lam_l [CompactSpace X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] {c : X → ℂ → ℂ} (hc : IsForm S c) :
    ∫⁻ x, ‖Lam g c x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖Lam g c x‖ ^ 2 ∂μ) := by
  have i : Integrable (fun x => ‖Lam g c x‖ ^ 2) μ := ((Lam_cont g hc).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

lemma chart_N {g : Met S} {μ : Measure X} (hμ : IsArea g μ) {c : X → ℂ → ℂ} (hc : IsForm S c) (j : X) {B : Set ℂ} (hB : MeasurableSet B)
    (hs : B ⊆ (S.a j).target) : ∫⁻ z in B, ‖c j z‖ₑ ^ 2 = ∫⁻ x in (S.a j).source ∩ S.a j ⁻¹' B, ENNReal.ofReal (Nrm g c x) ∂μ := by
  rw [lint_chart hμ j hB hs (Nrm_cont g hc).measurable.ennreal_ofReal]
  refine setLIntegral_congr_fun hB fun z hz => ?_
  rw [Nrm_eq g hc ((S.a j).map_target (hs hz)), (S.a j).right_inv (hs hz), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

lemma chart_L {g : Met S} {μ : Measure X} (hμ : IsArea g μ) (j : X) {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ (S.a j).target) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ c, IsForm S c → ∫⁻ z in K, ‖db (c j) z‖ₑ ^ 2 ≤ B * ∫⁻ x, ‖Lam g c x‖ₑ ^ 2 ∂μ := by
  obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn (f := g.w j) fun z hz => (g.sm j z (hs hz)).continuousAt.continuousWithinAt
  refine ⟨ENNReal.ofReal (Real.exp m), ENNReal.ofReal_ne_top, fun c hc => ?_⟩
  calc ∫⁻ z in K, ‖db (c j) z‖ₑ ^ 2
      ≤ ∫⁻ z in K, ENNReal.ofReal (Real.exp m) * (ENNReal.ofReal (Real.exp (-g.w j z)) * ‖Lam g c ((S.a j).symm z)‖ₑ ^ 2) := by
        refine setLIntegral_mono' hK.measurableSet fun z hz => ?_
        rw [Lam_eq g hc ((S.a j).map_target (hs hz)), (S.a j).right_inv (hs hz), enorm_mul, mul_pow, Met.E,
          ← ofReal_norm_eq_enorm (Real.exp (g.w j z) : ℂ), norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine le_mul_of_one_le_left (by positivity) ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have := abs_le.1 (hm z hz); push_cast; linarith [this.1]
    _ = ENNReal.ofReal (Real.exp m) * ∫⁻ x in (S.a j).source ∩ S.a j ⁻¹' K, ‖Lam g c x‖ₑ ^ 2 ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_chart hμ j hK.measurableSet hs ((Lam_cont g hc).measurable.enorm.pow_const 2)]
    _ ≤ _ := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

omit [BorelSpace X] [TopologicalSpace X] in
lemma lint_fin {μ : Measure X} (t : Finset X) (U : X → Set X) (f : X → ℝ≥0∞) : ∫⁻ x in ⋃ j ∈ t, U j, f x ∂μ ≤ ∑ j ∈ t, ∫⁻ x in U j, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- Change of variables for forms. -/
lemma form_cv {j k : X} {O : Set ℂ} (hO : MeasurableSet O) (hd : O ⊆ S.dom j k) (u : ℂ → ℂ) :
    ∫⁻ z in O, ‖u (S.T j k z) * deriv (S.T j k) z‖ₑ ^ 2 = ∫⁻ z in S.T j k '' O, ‖u z‖ₑ ^ 2 := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hO
    (fun z hz => (((RS.T_hol (hd hz)).restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt) ((RS.T_inj j k).mono hd)]
  refine setLIntegral_congr_fun hO fun z hz => ?_
  rw [det_hol (RS.T_hol (hd hz)), abs_of_nonneg (sq_nonneg _), enorm_mul, mul_pow, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, mul_comm]

/-- Compactness: bounded forms with small `∂̄` converge to a holomorphic form. -/
theorem extract [T2Space X] [CompactSpace X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsArea g μ) {d : ℕ → X → ℂ → ℂ}
    (hd : ∀ n, IsForm S (d n)) (h1 : ∀ n, ∫ x, Nrm g (d n) x ∂μ ≤ 1) (h2 : ∀ n : ℕ, ∫ x, ‖Lam g (d n) x‖ ^ 2 ∂μ ≤ 1 / ((n : ℝ) + 1)) :
    ∃ om ∈ Om S, ∃ φ : ℕ → ℕ, Tendsto (fun n => ∫ x, Nrm g (d (φ n) - om) x ∂μ) atTop (𝓝 0) := by
  have exR : ∀ x, ∃ r : ℝ, 0 < r ∧ closedBall (S.a x x) r ⊆ (S.a x).target := fun x => by
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (S.a x).open_target _ ((S.a x).map_source (S.mem x))
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hs⟩
  choose R hR sub using exR
  have subB : ∀ x (r : ℝ), r ≤ R x → ball (S.a x x) r ⊆ (S.a x).target := fun x r h =>
    (ball_subset_ball h).trans (ball_subset_closedBall.trans (sub x))
  let U : X → Set X := fun x => (S.a x).source ∩ S.a x ⁻¹' ball (S.a x x) (R x / 2 / 4)
  have oU : ∀ x, IsOpen (U x) := fun x => (S.a x).isOpen_inter_preimage isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U oU fun x _ => mem_iUnion.2 ⟨x, S.mem x, mem_ball_self (by have := hR x; positivity)⟩
  choose A hA hdec using fun x => loc_dec (S.a x x) (hR x)
  choose B hB hLB using fun x => chart_L hμ x (isCompact_closedBall _ _) (sub x)
  have sm : ∀ n x, ∀ z ∈ closedBall (S.a x x) (R x), ContDiffAt ℝ ∞ (d n x) z := fun n x z hz => (hd n).sm x z (sub x hz)
  choose h hh he using fun x n => hdec x (d n x) (sm n x)
  have e1 : ∀ x n, ∫⁻ z in ball (S.a x x) (R x / 2), ‖d n x z - h x n z‖ₑ ^ 2 ≤ A x * (B x * ENNReal.ofReal (1 / ((n : ℝ) + 1))) := fun x n => by
    refine (he x n).trans ?_
    gcongr
    refine (lintegral_mono_set ball_subset_closedBall).trans ((hLB x _ (hd n)).trans ?_)
    gcongr
    rw [lam_l (hd n)]; exact ENNReal.ofReal_le_ofReal (h2 n)
  have mdh : ∀ x n (r : ℝ), r ≤ R x / 2 → AEMeasurable (fun z => ‖d n x z - h x n z‖ₑ ^ 2) (volume.restrict (ball (S.a x x) r)) := fun x n r hr => by
    have c1 : ContinuousOn (fun z => d n x z - h x n z) (ball (S.a x x) r) := by
      have := hR x
      refine ContinuousOn.sub (fun z hz => (sm n x z (ball_subset_closedBall (ball_subset_ball (by linarith) hz))).continuousAt.continuousWithinAt) ?_
      exact (hh x n).continuousOn.mono (ball_subset_ball hr)
    exact (c1.aemeasurable measurableSet_ball).enorm.pow_const 2
  have bN : ∀ x n, ∫⁻ z in ball (S.a x x) (R x / 2), ‖d n x z‖ₑ ^ 2 ≤ 1 := fun x n => by
    have := hR x
    rw [chart_N hμ (hd n) x measurableSet_ball (subB x _ (by linarith))]
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [nrm_l (hd n)]; exact ENNReal.ofReal_le_one.2 (h1 n)
  have bM : ∀ x n, ∫⁻ z in ball (S.a x x) (R x / 2), ‖h x n z‖ₑ ^ 2 ≤ 4 * (A x * (B x * 1) + 1) := fun x n => by
    have k1 : ∀ z, ‖h x n z‖ₑ ^ 2 ≤ 4 * (‖d n x z - h x n z‖ₑ ^ 2 + ‖d n x z‖ₑ ^ 2) := fun z => by
      have := sq_sub (h x n z) (d n x z) 0
      rwa [sub_zero, sub_zero, enorm_sub_rev] at this
    refine (lintegral_mono k1).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' (mdh x n _ le_rfl)]
    gcongr
    · refine (e1 x n).trans ?_
      gcongr
      refine ENNReal.ofReal_le_one.2 ?_
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    · exact bN x n
  obtain ⟨φ, G, hφ, hG⟩ := montel_fin t (c0 := fun x => S.a x x) (ρ := fun x => R x / 2) (fun x => half_pos (hR x)) h hh
    (M := fun x => 4 * (A x * (B x * 1) + 1)) (fun x => by have := hA x; have := hB x; finiteness) bM
  have conv : ∀ j ∈ t, Tendsto (fun n => ∫⁻ z in ball (S.a j j) (R j / 2 / 4), ‖d (φ n) j z - G j z‖ₑ ^ 2) atTop (𝓝 0) := by
    intro j hj
    have hRj := hR j
    have l1 : Tendsto (fun n : ℕ => A j * (B j * ENNReal.ofReal (1 / (((φ n : ℕ) : ℝ) + 1)))) atTop (𝓝 0) := by
      have a1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / (((φ n : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
        simpa using this
      have a2 := ENNReal.Tendsto.const_mul a1 (Or.inr (hB j))
      have a3 := ENNReal.Tendsto.const_mul a2 (Or.inr (hA j))
      simpa using a3
    have l2 := unif_L2 (hG j hj).2
    have l3 := ENNReal.Tendsto.const_mul (a := 4) (l1.add l2) (Or.inr (by norm_num))
    rw [add_zero, mul_zero] at l3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l3 (fun _ => bot_le) fun n => ?_
    refine (int_sq_sub (mdh j (φ n) _ (by linarith))).trans ?_
    gcongr
    exact (lintegral_mono_set (ball_subset_ball (by linarith))).trans (e1 j (φ n))
  -- agreement on overlaps
  have agree : ∀ j ∈ t, ∀ k ∈ t, ∀ x ∈ U j, x ∈ U k → G j (S.a j x) = G k (S.a k x) * deriv (S.T j k) (S.a j x) := by
    intro j hj k hk x hxj hxk
    have hRj := hR j; have hRk := hR k
    let O : Set ℂ := (S.a j).target ∩ (S.a j).symm ⁻¹' (U j ∩ U k)
    have oO : IsOpen O := (S.a j).isOpen_inter_preimage_symm ((oU j).inter (oU k))
    have Od : O ⊆ S.dom j k := fun z hz => ⟨hz.1, hz.2.2.1⟩
    have Oj : O ⊆ ball (S.a j j) (R j / 2 / 4) := fun z hz => by
      have := hz.2.1.2; rwa [mem_preimage, (S.a j).right_inv hz.1] at this
    have Ok : S.T j k '' O ⊆ ball (S.a k k) (R k / 2 / 4) := by rintro _ ⟨z, hz, rfl⟩; exact hz.2.2.2
    have cj : ContinuousOn (G j) O := (hG j hj).1.continuousOn.mono Oj
    have ck : ContinuousOn (fun z => G k (S.T j k z) * deriv (S.T j k) z) O :=
      ((hG k hk).1.continuousOn.comp (fun z hz => (RS.T_hol (Od hz)).continuousAt.continuousWithinAt) (fun z hz => Ok ⟨z, hz, rfl⟩)).mul
        fun z hz => (RS.T_hol' (Od hz)).continuousAt.continuousWithinAt
    have cd : ∀ n, ContinuousOn (d n j) O := fun n z hz => ((hd n).sm j z hz.1).continuousAt.continuousWithinAt
    have bound : ∀ n, ∫⁻ z in O, ‖G j z - G k (S.T j k z) * deriv (S.T j k) z‖ₑ ^ 2 ≤
        4 * ((∫⁻ z in ball (S.a j j) (R j / 2 / 4), ‖d (φ n) j z - G j z‖ₑ ^ 2) + ∫⁻ z in ball (S.a k k) (R k / 2 / 4), ‖d (φ n) k z - G k z‖ₑ ^ 2) := by
      intro n
      refine (int_sq_sub (v := d (φ n) j) (((cj.sub (cd _)).aemeasurable oO.measurableSet).enorm.pow_const 2)).trans ?_
      gcongr 4 * (?_ + ?_)
      · refine le_trans (lintegral_mono fun z => ?_) (lintegral_mono_set Oj)
        simp only; rw [enorm_sub_rev]
      · refine le_trans (le_of_eq ?_) (lintegral_mono_set Ok)
        rw [← form_cv oO.measurableSet Od fun z => d (φ n) k z - G k z]
        refine setLIntegral_congr_fun oO.measurableSet fun z hz => ?_
        rw [(hd (φ n)).tr j k z (Od hz), sub_mul]
    have l3 := ENNReal.Tendsto.const_mul (a := 4) ((conv j hj).add (conv k hk)) (Or.inr (by norm_num))
    rw [add_zero, mul_zero] at l3
    have z0 := le_antisymm (ge_of_tendsto l3 (Eventually.of_forall bound)) bot_le
    have m0 : AEMeasurable (fun z => ‖G j z - G k (S.T j k z) * deriv (S.T j k) z‖ₑ ^ 2) (volume.restrict O) :=
      ((cj.sub ck).aemeasurable oO.measurableSet).enorm.pow_const 2
    have ae := (lintegral_eq_zero_iff' m0).1 z0
    have eo := Measure.eqOn_open_of_ae_eq (μ := volume) (f := G j) (g := fun z => G k (S.T j k z) * deriv (S.T j k) z)
      (by filter_upwards [ae] with z hz; simpa [sub_eq_zero] using hz) oO cj ck
    have := eo (show S.a j x ∈ O from ⟨(S.a j).map_source hxj.1, by rw [mem_preimage, (S.a j).left_inv hxj.1]; exact ⟨hxj, hxk⟩⟩)
    simpa [RS.T_ap k hxj.1] using this
  have cov : ∀ x, ∃ j, j ∈ t ∧ x ∈ U j := fun x => by simpa using ht (mem_univ x)
  choose J Jt JU using cov
  classical
  let om : X → ℂ → ℂ := fun i z => if z ∈ (S.a i).target then G (J ((S.a i).symm z)) (S.T i (J ((S.a i).symm z)) z) * deriv (S.T i (J ((S.a i).symm z))) z else 0
  have key : ∀ i, ∀ z ∈ (S.a i).target, ∀ k ∈ t, (S.a i).symm z ∈ U k → om i z = G k (S.T i k z) * deriv (S.T i k) z := by
    intro i z hz k hk hx
    have a1 := agree _ (Jt ((S.a i).symm z)) k hk _ (JU _) hx
    obtain ⟨-, a2, a3⟩ := T_coc (S := S) (i := i) (j := J ((S.a i).symm z)) (k := k) (z := z) ⟨hz, (JU _).1⟩ ⟨hz, hx.1⟩
    simp only [om, if_pos hz]
    rw [a3, show G (J ((S.a i).symm z)) (S.T i (J ((S.a i).symm z)) z) = _ from a1]
    simp only [RS.T]; ring
  have hol : ∀ i, ∀ z ∈ (S.a i).target, DifferentiableAt ℂ (om i) z := by
    intro i z hz
    set k := J ((S.a i).symm z)
    have hk := JU ((S.a i).symm z)
    have hzd : z ∈ S.dom i k := ⟨hz, hk.1⟩
    have h3 : om i =ᶠ[𝓝 z] fun y => G k (S.T i k y) * deriv (S.T i k) y := by
      filter_upwards [((S.a i).isOpen_inter_preimage_symm (oU k)).mem_nhds ⟨hz, hk⟩] with y hy using key i y hy.1 k (Jt _) hy.2
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h3
    exact (((hG k (Jt _)).1.differentiableAt (isOpen_ball.mem_nhds hk.2)).comp z (RS.T_hol hzd)).mul (RS.T_hol' hzd)
  have form : IsForm S om := by
    refine ⟨fun i z hz => cd_hol (by filter_upwards [(S.a i).open_target.mem_nhds hz] with y hy using hol i y hy), fun i j z hz => ?_⟩
    have hk := JU ((S.a i).symm z)
    have e : (S.a j).symm (S.T i j z) = (S.a i).symm z := (S.a j).left_inv hz.2
    obtain ⟨-, a2, a3⟩ := T_coc (S := S) (i := i) (j := j) (k := J ((S.a i).symm z)) hz ⟨hz.1, hk.1⟩
    have tj : S.T i j z ∈ (S.a j).target := (S.a j).map_source hz.2
    rw [key i z hz.1 _ (Jt _) hk, key j (S.T i j z) tj (J ((S.a i).symm z)) (Jt _) (by rw [e]; exact hk), a2, a3]; ring
  refine ⟨om, ⟨form, hol, fun i z hz => by simp only [om, if_neg hz]⟩, φ, ?_⟩
  have hdw : ∀ n, IsForm S (d (φ n) - om) := fun n => by
    have := (hd (φ n)).add (form.smul (-1)); rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have up : ∀ n, ∫⁻ x, ENNReal.ofReal (Nrm g (d (φ n) - om) x) ∂μ ≤ ∑ j ∈ t, ∫⁻ z in ball (S.a j j) (R j / 2 / 4), ‖d (φ n) j z - G j z‖ₑ ^ 2 := by
    intro n
    have a1 : ∀ j ∈ t, ∫⁻ x in U j, ENNReal.ofReal (Nrm g (d (φ n) - om) x) ∂μ = ∫⁻ z in ball (S.a j j) (R j / 2 / 4), ‖d (φ n) j z - G j z‖ₑ ^ 2 := by
      intro j hj
      have sj := subB j (R j / 2 / 4) (by have := hR j; linarith)
      rw [← chart_N hμ (hdw n) j measurableSet_ball sj]
      refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
      have hzt := sj hz
      have hzU : (S.a j).symm z ∈ U j := ⟨(S.a j).map_target hzt, by rw [mem_preimage, (S.a j).right_inv hzt]; exact hz⟩
      have b1 : S.T j j =ᶠ[𝓝 z] id := by filter_upwards [(S.a j).open_target.mem_nhds hzt] with y hy using (S.a j).right_inv hy
      simp only [Pi.sub_apply]
      rw [key j z hzt j hj hzU, b1.deriv_eq, b1.eq_of_nhds]; simp
    rw [← Finset.sum_congr rfl a1, ← setLIntegral_univ]
    refine (lintegral_mono_set ht).trans ?_
    exact lint_fin t U _
  have l0 : Tendsto (fun n => ∑ j ∈ t, ∫⁻ z in ball (S.a j j) (R j / 2 / 4), ‖d (φ n) j z - G j z‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum t conv
  have l1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l0 (fun _ => bot_le) up
  have l2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp l1
  refine l2.congr fun n => ?_
  rw [comp_apply, nrm_l (hdw n), ENNReal.toReal_ofReal (integral_nonneg fun x => by rw [Nrm]; positivity)]

end Hyp2
end

/-! ### Part: Wks (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma Lam_om (g : Met S) {w : X → ℂ → ℂ} (hw : w ∈ Om S) (x : X) : Lam g w x = 0 := by
  rw [Lam, db_hol (hw.2.1 x _ ((S.a x).map_source (S.mem x))), mul_zero]

/-- A smooth form with vanishing `∂̄` is holomorphic. -/
lemma trunc {c : X → ℂ → ℂ} (hc : IsForm S c) (h : ∀ i, ∀ z ∈ (S.a i).target, DifferentiableAt ℂ (c i) z) :
    ∃ w ∈ Om S, ∀ i, ∀ z ∈ (S.a i).target, w i z = c i z := by
  classical
  have e : ∀ i, ∀ z ∈ (S.a i).target, (fun y => if y ∈ (S.a i).target then c i y else 0) =ᶠ[𝓝 z] c i := fun i z hz => by
    filter_upwards [(S.a i).open_target.mem_nhds hz] with y hy; rw [if_pos hy]
  refine ⟨fun i z => if z ∈ (S.a i).target then c i z else 0, ⟨⟨fun i z hz => (hc.sm i z hz).congr_of_eventuallyEq (e i z hz), fun i j z hz => ?_⟩,
    fun i z hz => (h i z hz).congr_of_eventuallyEq (e i z hz), fun i z hz => if_neg hz⟩, fun i z hz => if_pos hz⟩
  have tj : S.T i j z ∈ (S.a j).target := (S.a j).map_source hz.2
  rw [if_pos hz.1, if_pos tj, hc.tr i j z hz]

lemma Nrm_smul (g : Met S) (c : X → ℂ → ℂ) (k : ℂ) (x : X) : Nrm g (k • c) x = ‖k‖ ^ 2 * Nrm g c x := by
  simp only [Nrm, Pi.smul_apply, smul_eq_mul, norm_mul]; ring

variable [MeasurableSpace X] [BorelSpace X]

/-- The closed range estimate. -/
theorem closed_range [T2Space X] [CompactSpace X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsArea g μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c, IsForm S c → ∃ w ∈ Om S, ∫ x, Nrm g (c - w) x ∂μ ≤ C * ∫ x, ‖Lam g c x‖ ^ 2 ∂μ := by
  by_contra hcon
  push Not at hcon
  have step : ∀ n : ℕ, ∃ d, IsForm S d ∧ ∫ x, Nrm g d x ∂μ ≤ 1 ∧ ∫ x, ‖Lam g d x‖ ^ 2 ∂μ ≤ 1 / ((n : ℝ) + 1) ∧
      ∀ w ∈ Om S, 1 / 2 ≤ ∫ x, Nrm g (d - w) x ∂μ := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨c, hc, hlt⟩ := hcon ((n : ℝ) + 1) hn
    set L := ∫ x, ‖Lam g c x‖ ^ 2 ∂μ with hL
    have L0 : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
    have Lpos : 0 < L := by
      refine lt_of_le_of_ne L0 fun h => ?_
      haveI : μ.IsOpenPosMeasure := ⟨fun V hV ⟨x, hx⟩ => open_pos hμ hV hx⟩
      have cL : Continuous fun x => ‖Lam g c x‖ ^ 2 := (Lam_cont g hc).norm.pow 2
      have h1 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
        (cL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h.symm
      have h2 := (Continuous.ae_eq_iff_eq μ cL continuous_const).1 h1
      have h3 : ∀ x, Lam g c x = 0 := fun x => by have h7 : ‖Lam g c x‖ ^ 2 = 0 := congrFun h2 x; exact norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h7)
      have h4 : ∀ i, ∀ z ∈ (S.a i).target, DifferentiableAt ℂ (c i) z := fun i z hz => by
        have h5 := h3 ((S.a i).symm z)
        rw [Lam_eq g hc ((S.a i).map_target hz), (S.a i).right_inv hz] at h5
        exact hol_of_db (cd_diff (hc.sm i z hz)) ((mul_eq_zero.1 h5).resolve_left (g.E_ne i z))
      obtain ⟨w, hw, he⟩ := trunc hc h4
      have h5 := hlt w hw
      have h6 : ∀ x, Nrm g (c - w) x = 0 := fun x => by
        simp [Nrm, Pi.sub_apply, he x _ ((S.a x).map_source (S.mem x))]
      simp only [h6, integral_zero, ← h, mul_zero, lt_irrefl] at h5
    set N : (X → ℂ → ℂ) → ℝ := fun w => ∫ x, Nrm g (c - w) x ∂μ with hN
    set V := N '' (Om S : Set (X → ℂ → ℂ))
    have Vne : V.Nonempty := ⟨N 0, 0, (Om S).zero_mem, rfl⟩
    have Vlb : ∀ v ∈ V, ((n : ℝ) + 1) * L ≤ v := by rintro _ ⟨w, hw, rfl⟩; exact (hlt w hw).le
    have Vb : BddBelow V := ⟨_, Vlb⟩
    have dpos : 0 < sInf V := lt_of_lt_of_le (mul_pos hn Lpos) (le_csInf Vne Vlb)
    obtain ⟨_, ⟨w0, hw0, rfl⟩, h2⟩ := exists_lt_of_csInf_lt Vne (show sInf V < 2 * sInf V by linarith)
    have hN0 : ((n : ℝ) + 1) * L < N w0 := hlt w0 hw0
    have Np : 0 < N w0 := lt_trans (mul_pos hn Lpos) hN0
    let k : ℂ := ((Real.sqrt (N w0))⁻¹ : ℝ)
    have hk : ‖k‖ ^ 2 = (N w0)⁻¹ := by
      simp only [k]; rw [norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt Np.le]
    have hk0 : k ≠ 0 := fun h => by rw [h] at hk; simp at hk; linarith
    have hcw : IsForm S (c - w0) := (FormSp S).sub_mem hc hw0.1
    refine ⟨k • (c - w0), hcw.smul k, ?_, ?_, fun w hw => ?_⟩
    · simp only [Nrm_smul, integral_const_mul, hk]
      exact (inv_mul_cancel₀ Np.ne').le
    · have h3 : ∀ x, ‖Lam g (k • (c - w0)) x‖ ^ 2 = (N w0)⁻¹ * ‖Lam g c x‖ ^ 2 := fun x => by
        have h4 : Lam g (c - w0) x = Lam g c x := by
          have := Lam_add g hcw hw0.1 x
          rw [sub_add_cancel, Lam_om g hw0, add_zero] at this; exact this.symm
        rw [Lam_smul g hcw k x, norm_mul, mul_pow, hk, h4]
      simp only [h3, integral_const_mul]
      rw [inv_mul_eq_div, div_le_div_iff₀ Np hn]; linarith
    · have h3 : k • (c - w0) - w = k • (c - (w0 + k⁻¹ • w)) := by
        rw [← sub_sub, smul_sub k (c - w0), smul_smul, mul_inv_cancel₀ hk0, one_smul]
      have h4 : w0 + k⁻¹ • w ∈ Om S := (Om S).add_mem hw0 ((Om S).smul_mem _ hw)
      have h5 : sInf V ≤ N (w0 + k⁻¹ • w) := csInf_le Vb ⟨_, h4, rfl⟩
      simp only [h3, Nrm_smul, integral_const_mul, hk]
      change 1 / 2 ≤ (N w0)⁻¹ * N (w0 + k⁻¹ • w)
      rw [inv_mul_eq_div, le_div_iff₀ Np]; linarith
  choose d h1 h2 h3 h4 using step
  obtain ⟨w, hw, φ, hφ⟩ := extract hμ h1 h2 h3
  have := ge_of_tendsto hφ (Eventually.of_forall fun n => h4 (φ n) w hw)
  norm_num at this

/-- Weak solutions of the Cauchy-Riemann equation, for data orthogonal to the holomorphic forms. -/
theorem weak_sol' [T2Space X] [CompactSpace X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsArea g μ)
    (l : FormSp S →ₗ[ℂ] ℂ) {A : ℝ} (hA : 0 ≤ A) (hlA : ∀ c, ∀ s : ℝ, 0 < s → ‖l c‖ ≤ s * A + s⁻¹ * ∫ x, Nrm g c.1 x ∂μ)
    (h0 : ∀ c : FormSp S, c.1 ∈ Om S → l c = 0) :
    ∃ u : X → ℂ, Measurable u ∧ Integrable u μ ∧ ∀ c (hc : IsForm S c), ∫ x, u x * Lam g c x ∂μ = l ⟨c, hc⟩ := by
  obtain ⟨C, hC, hB⟩ := closed_range hμ
  obtain ⟨D, hD, nD⟩ := formD g μ
  have bound : ∀ c, ‖l c‖ ≤ (A + C) * ‖D c‖ := by
    intro c
    refine le_of_scale hA (norm_nonneg _) fun s hs => ?_
    obtain ⟨w, hw, h1⟩ := hB c.1 c.2
    have h2 := hlA (c - ⟨w, hw.1⟩) s hs
    rw [map_sub, h0 ⟨w, hw.1⟩ hw, sub_zero] at h2
    refine h2.trans ?_
    have h3 : s⁻¹ * ∫ x, Nrm g (c.1 - w) x ∂μ ≤ s⁻¹ * (C * ‖D c‖ ^ 2) := by rw [nD]; gcongr
    have h9 : s⁻¹ * (C * ‖D c‖ ^ 2) = C * ‖D c‖ ^ 2 / s := by ring
    have h10 : ((c - ⟨w, hw.1⟩ : FormSp S) : X → ℂ → ℂ) = c.1 - w := rfl
    rw [h10]; linarith
  obtain ⟨v, hv⟩ := riesz_ext D l _ bound
  have mv : Measurable fun x => conj (v x) := Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable v).measurable
  have iv : Integrable (v : X → ℂ) μ := (Lp.memLp v).integrable (by norm_num)
  refine ⟨fun x => conj (v x), mv, iv.norm.mono' mv.aestronglyMeasurable (Eventually.of_forall fun x => by simp), fun c hc => ?_⟩
  have h1 := hv ⟨c, hc⟩
  rw [L2.inner_def] at h1
  refine Eq.trans ?_ h1.symm
  refine integral_congr_ae ?_
  filter_upwards [hD ⟨c, hc⟩] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

end Hyp2
end

/-! ### Part: Mit (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- A cutoff function near a point, in its chart. -/
structure Cut (S : RS X) (p : X) where
  χ : ℂ → ℂ
  sm : ContDiff ℝ ∞ χ
  cs : HasCompactSupport χ
  sub : tsupport χ ⊆ (S.a p).target
  one : ∀ᶠ z in 𝓝 (S.a p p), χ z = 1

lemma cut_ex (S : RS X) (p : X) {U : Set X} (hU : U ∈ 𝓝 p) : ∃ K : Cut S p, ∀ z ∈ tsupport K.χ, (S.a p).symm z ∈ U := by
  have h1 : ∀ᶠ z in 𝓝 (S.a p p), (S.a p).symm z ∈ U := (ev_chart (S := S) (P := fun y => y ∈ U) (S.mem p)).1 hU
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 ((S.a p).open_target.mem_nhds ((S.a p).map_source (S.mem p))))
  let β : ContDiffBump (S.a p p) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have tβ : tsupport (fun z => (β z : ℂ)) ⊆ closedBall (S.a p p) (r / 2) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have : z ∈ support β := fun h => hz (by simp [h])
    rw [β.support_eq] at this; exact ball_subset_closedBall this
  have tb : tsupport (fun z => (β z : ℂ)) ⊆ ball (S.a p p) r := tβ.trans (closedBall_subset_ball (by linarith))
  refine ⟨⟨fun z => β z, ofRealCLM.contDiff.comp β.contDiff, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) tβ,
    fun z hz => (hs (tb hz)).2, ?_⟩, fun z hz => (hs (tb hz)).1⟩
  filter_upwards [ball_mem_nhds _ (show 0 < r / 4 by positivity)] with z hz
  rw [β.one_of_mem_closedBall (ball_subset_closedBall hz)]; simp

/-- Functions holomorphic in the plane outside the center of the chart. -/
def Pun (S : RS X) (p : X) (η : ℂ → ℂ) : Prop := ∀ z, z ≠ S.a p p → AnalyticAt ℂ η z

lemma Pun.cd {p : X} {η : ℂ → ℂ} (h : Pun S p η) {z : ℂ} (hz : z ≠ S.a p p) : ContDiffAt ℝ ∞ η z :=
  ((h z hz).contDiffAt (n := ∞)).restrict_scalars ℝ

variable {p : X} (K : Cut S p) {η : ℂ → ℂ}

/-- The data of a principal part. -/
noncomputable def al (η : ℂ → ℂ) (z : ℂ) : ℂ := db K.χ z * η z

lemma al_zero : ∀ᶠ z in 𝓝 (S.a p p), al K η z = 0 := by
  filter_upwards [K.one.eventually_nhds] with z hz
  rw [al, db_congr (g := fun _ => 1) hz, db_const, zero_mul]

lemma al_cont (h : Pun S p η) : Continuous (al K η) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = S.a p p
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    rw [hz]; filter_upwards [al_zero K (η := η)] with y hy using hy.symm
  · exact ((cd_db K.sm.contDiffAt).mul (h.cd hz)).continuousAt

lemma al_sub : tsupport (al K η) ⊆ tsupport K.χ :=
  closure_minimal (fun z hz => db_supp (left_ne_zero_of_mul hz)) (isClosed_tsupport _)
lemma al_cs : HasCompactSupport (al K η) := K.cs.of_isClosed_subset (isClosed_tsupport _) (al_sub K)

/-- The cut off principal part as a function on the surface. -/
noncomputable def bb (η : ℂ → ℂ) : X → ℂ := ext0 S p fun z => K.χ z * η z

lemma bb_cont [T2Space X] (h : Pun S p η) {y : X} (hy : y ≠ p) : ContinuousAt (bb K η) y := by
  by_cases h1 : y ∈ (S.a p).source
  · have h2 : S.a p y ≠ S.a p p := fun h2 => hy ((S.a p).injOn h1 (S.mem p) h2)
    have h3 : ContinuousAt (fun z => K.χ z * η z) (S.a p y) := (K.sm.contDiffAt.mul (h.cd h2)).continuousAt
    refine (ContinuousAt.comp (f := S.a p) h3 ((S.a p).continuousAt h1)).congr ?_
    filter_upwards [(S.a p).open_source.mem_nhds h1] with t ht
    simp only [bb, ext0, if_pos ht, comp_apply]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [ext_far (S := S) K.cs K.sub h1] with t ht
    simp only [bb, ext0]; split_ifs with h2
    · rw [ht h2, zero_mul]
    · rfl

lemma bb_near : ∀ᶠ y in 𝓝 p, bb K η y = η (S.a p y) := by
  have h1 := (ev_chart (S := S) (P := fun y => K.χ (S.a p y) = 1) (S.mem p)).2 (by
    filter_upwards [K.one, (S.a p).open_target.mem_nhds ((S.a p).map_source (S.mem p))] with z hz h2
    rw [(S.a p).right_inv h2]; exact hz)
  filter_upwards [h1, (S.a p).open_source.mem_nhds (S.mem p)] with y h2 h3
  simp only [bb, ext0, if_pos h3]; rw [h2, one_mul]

variable [MeasurableSpace X] [BorelSpace X]

lemma bb_meas [T2Space X] (h : Pun S p η) : Measurable (bb K η) :=
  measurable_of_continuousOn_compl_singleton p fun _ hx => (bb_cont K h hx).continuousWithinAt

/-- Stokes for a principal part and a form vanishing near the pole. -/
lemma bb_stokes [T2Space X] [CompactSpace X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsArea g μ) (h : Pun S p η) {c : X → ℂ → ℂ}
    (hF : IsForm S c) {V : Set X} (hV : IsOpen V) (hpV : p ∈ V) (cV : ∀ i z, (S.a i).symm z ∈ V → c i z = 0) :
    Integrable (fun x => bb K η x * Lam g c x) μ ∧ ∫ x, bb K η x * Lam g c x ∂μ = - ∫ z, al K η z * c p z := by
  set z0 := S.a p p
  have cz0 : ∀ᶠ z in 𝓝 z0, c p z = 0 := by
    have := (ev_chart (S := S) (P := fun y => y ∈ V) (S.mem p)).1 (hV.mem_nhds hpV)
    filter_upwards [this] with z hz using cV p z hz
  let ψ : ℂ → ℂ := fun z => K.χ z * (η z * c p z)
  have zψ : ∀ z ∉ tsupport K.χ, ψ z = 0 := fun z hz => by simp only [ψ]; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have ψs : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z = z0
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      rw [hz]; filter_upwards [cz0] with y hy; simp [ψ, hy]
    by_cases hz2 : z ∈ tsupport K.χ
    · exact K.sm.contDiffAt.mul ((h.cd hz).mul (hF.sm p z (K.sub hz2)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport K.χ).isOpen_compl.mem_nhds hz2] with y hy using zψ y hy
  have ψc : HasCompactSupport ψ := HasCompactSupport.intro K.cs zψ
  have st := int_db ψs ψc
  have dψ : ∀ z ∈ (S.a p).target, db ψ z = al K η z * c p z + K.χ z * (η z * db (c p) z) := by
    intro z hz
    by_cases hz1 : z = z0
    · have h1 : ψ =ᶠ[𝓝 z] fun _ => 0 := by rw [hz1]; filter_upwards [cz0] with y hy; simp [ψ, hy]
      have h2 : c p =ᶠ[𝓝 z] fun _ => 0 := by rw [hz1]; exact cz0
      rw [db_congr h1, db_congr h2, db_const, h2.eq_of_nhds]; simp
    · have hi : DifferentiableAt ℂ η z := (h z hz1).differentiableAt
      have hcp := cd_diff (hF.sm p z hz)
      rw [show ψ = fun y => K.χ y * (η y * c p y) from rfl, db_mul (cd_diff K.sm.contDiffAt) ((hi.restrictScalars ℝ).fun_mul hcp),
        db_mul (hi.restrictScalars ℝ) hcp, db_hol hi]
      simp only [al]; ring
  have bz : ∀ x ∉ (S.a p).source, bb K η x * Lam g c x = 0 := fun x hx => by simp only [bb, ext0, if_neg hx, zero_mul]
  have I1 : ∫ x, bb K η x * Lam g c x ∂μ = ∫ z in (S.a p).target, K.χ z * (η z * db (c p) z) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero bz,
      area_int hμ p (f := fun x => bb K η x * Lam g c x) ((bb_meas K h).aestronglyMeasurable.mul (Lam_cont g hF).aestronglyMeasurable)]
    refine setIntegral_congr_fun (S.a p).open_target.measurableSet fun z hz => ?_
    have hm := (S.a p).map_target hz
    have : (Real.exp (-g.w p z) : ℂ) * (Real.exp (g.w p z) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
    simp only [bb, ext0, if_pos hm]
    rw [Lam_eq g hF hm, (S.a p).right_inv hz, Met.E]
    linear_combination (K.χ z * (η z * db (c p) z)) * this
  have zT : ∀ z ∉ (S.a p).target, al K η z * c p z = 0 := fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (K.sub (al_sub K h)), zero_mul]
  have zT' : ∀ z ∉ (S.a p).target, db ψ z = 0 := fun z hz => by
    by_contra h
    have hsub : support ψ ⊆ tsupport K.χ := fun y hy => by_contra fun h3 => hy (zψ y h3)
    exact hz (K.sub (closure_minimal hsub (isClosed_tsupport K.χ) (db_supp h)))
  have iψ : Integrable (db ψ) := (db_cont ψs).integrable_of_hasCompactSupport (db_cs ψc)
  have iαc : IntegrableOn (fun z => al K η z * c p z) (S.a p).target :=
    (form_int (al_cont K h) (al_cs K) ((al_sub K).trans K.sub) hF).integrableOn
  have I2 : ∫ z in (S.a p).target, K.χ z * (η z * db (c p) z) = - ∫ z, al K η z * c p z := by
    have e1 : ∀ z ∈ (S.a p).target, K.χ z * (η z * db (c p) z) = db ψ z - al K η z * c p z := fun z hz => by rw [dψ z hz]; ring
    rw [setIntegral_congr_fun (S.a p).open_target.measurableSet e1, integral_sub iψ.integrableOn iαc,
      setIntegral_eq_integral_of_forall_compl_eq_zero zT', setIntegral_eq_integral_of_forall_compl_eq_zero zT, st, zero_sub]
  have cbL : Continuous fun x => bb K η x * Lam g c x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = p
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      rw [hx]
      filter_upwards [hV.mem_nhds hpV] with y hy
      have h1 : c y =ᶠ[𝓝 (S.a y y)] fun _ => 0 := by
        filter_upwards [(ev_chart (S := S) (P := fun y => y ∈ V) (S.mem y)).1 (hV.mem_nhds hy)] with z hz using cV y z hz
      rw [Lam, db_congr h1, db_const]; simp
    · exact (bb_cont K h hx).mul (Lam_cont g hF).continuousAt
  exact ⟨cbL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), I1.trans I2⟩

end Hyp2
end

/-! ### Part: Mlt (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- The pairing of a principal part with a form. -/
noncomputable def pr {p : X} (K : Cut S p) (η : ℂ → ℂ) (c : X → ℂ → ℂ) : ℂ := ∫ z, al K η z * c p z

/-- Separation of a point from finitely many others. -/
lemma sep [T2Space X] (q : X) (P : Finset X) (hq : q ∉ P) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ q ∈ U ∧ (∀ p ∈ P, p ∈ V) ∧ Disjoint U V := by
  obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := q)) P.finite_toSet.isCompact
    (by simpa using hq)
  exact ⟨U, V, h1, h2, h3 rfl, fun p hp => h4 hp, h5⟩

/-- **Mittag-Leffler** on a compact surface. -/
theorem mit [T2Space X] [CompactSpace X] (P : Finset X) (K : ∀ p, Cut S p) (η : X → ℂ → ℂ) (hη : ∀ p, Pun S p (η p))
    (h0 : ∀ w ∈ Om S, ∑ p ∈ P, pr (K p) (η p) w = 0) :
    ∃ F : X → ℂ, (∀ x ∉ P, HolAt S F x) ∧ ∀ p ∈ P, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (S.a p p) ∧
      ∀ᶠ y in 𝓝 p, y ≠ p → F y = η p (S.a p y) + h (S.a p y) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, fun x => (hX.false x).elim, fun x => (hX.false x).elim⟩
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨g⟩ := met_ex (S := S)
  obtain ⟨μ, hμ⟩ := area g
  haveI := area_finite (S := S) (g := g) hμ
  have αs : ∀ p, tsupport (al (K p) (η p)) ⊆ (S.a p).target := fun p => (al_sub (K p)).trans (K p).sub
  choose l hl using fun p => formL (S := S) (al_cont (K p) (hη p)) (al_cs (K p)) (αs p)
  let A : X → ℝ := fun p => ∫ z, ‖al (K p) (η p) z‖ ^ 2
  have hA : ∀ p, 0 ≤ A p := fun p => integral_nonneg fun _ => sq_nonneg _
  let L : FormSp S →ₗ[ℂ] ℂ := ∑ p ∈ P, l p
  have hL : ∀ c, L c = ∑ p ∈ P, pr (K p) (η p) c.1 := fun c => by
    simp only [L, LinearMap.sum_apply, hl]; rfl
  let m : ℝ := P.card + 1
  have hm : 0 < m := by positivity
  have hLA : ∀ c, ∀ s : ℝ, 0 < s → ‖L c‖ ≤ s * (m * ∑ p ∈ P, A p) + s⁻¹ * ∫ x, Nrm g c.1 x ∂μ := by
    intro c s hs
    have N0 : 0 ≤ ∫ x, Nrm g c.1 x ∂μ := integral_nonneg fun x => by rw [Nrm]; positivity
    have h1 : ∀ p ∈ P, ‖l p c‖ ≤ (m * s) * A p + (m * s)⁻¹ * ∫ x, Nrm g c.1 x ∂μ := fun p _ => by
      obtain ⟨i1, i2⟩ := Nrm_chart hμ c.2 p
      rw [hl]
      exact (cs_bd (al_cont (K p) (hη p)) (al_cs _) (αs p) (form_int (al_cont (K p) (hη p)) (al_cs _) (αs p) c.2) i1 _ (by positivity)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left i2 (by positivity)))
    have h2 : ‖L c‖ ≤ ∑ p ∈ P, ((m * s) * A p + (m * s)⁻¹ * ∫ x, Nrm g c.1 x ∂μ) := by
      simp only [L, LinearMap.sum_apply]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum h1)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (P.card : ℝ) * ((m * s)⁻¹ * ∫ x, Nrm g c.1 x ∂μ) ≤ s⁻¹ * ∫ x, Nrm g c.1 x ∂μ := by
      rw [mul_inv, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ N0
      refine mul_le_of_le_one_left (by positivity) ?_
      rw [← div_eq_mul_inv, div_le_one hm]; simp [m]
    nlinarith
  obtain ⟨u, mu, iu, hu⟩ := weak_sol' hμ L (by have := Finset.sum_nonneg fun p (_ : p ∈ P) => hA p; positivity) hLA
    (fun c hc => by rw [hL]; exact h0 _ hc)
  let b : X → X → ℂ := fun p => bb (K p) (η p)
  let Bq : X → X → ℂ := fun q x => ∑ p ∈ P.erase q, b p x
  have Bc : ∀ q x, x ∉ P.erase q → ContinuousAt (Bq q) x := fun q x hx =>
    tendsto_finset_sum _ fun p hp => bb_cont (K p) (hη p) fun h => hx (h ▸ hp)
  have Bm : ∀ q, Measurable (Bq q) := fun q => Finset.measurable_sum _ fun p _ => bb_meas (K p) (hη p)
  have reg : ∀ q, ∃ (h : X → ℂ) (O : Set X), IsOpen O ∧ q ∈ O ∧ (∀ x ∈ O, HolAt S h x) ∧ (∀ x ∈ O, x ∉ P.erase q) ∧
      μ {y | y ∈ O ∧ u y + Bq q y ≠ h y} = 0 := by
    intro q
    have hq0 := (S.a q).map_source (S.mem q)
    obtain ⟨U, V, hU, hV, hqU, hpV, hUV⟩ := sep q (P.erase q) (by simp)
    have hW : IsOpen ((S.a q).target ∩ (S.a q).symm ⁻¹' U) := (S.a q).isOpen_inter_preimage_symm hU
    have h1a : ∀ᶠ z in 𝓝 (S.a q q), z ∈ (S.a q).target ∩ (S.a q).symm ⁻¹' U :=
      hW.mem_nhds ⟨hq0, by rw [mem_preimage, (S.a q).left_inv (S.mem q)]; exact hqU⟩
    have h1 := h1a.and (al_zero (K q) (η := η q))
    obtain ⟨R0, hR0, hRs⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have hR : 0 < R0 / 2 := by positivity
    have cs0 : closedBall (S.a q q) (R0 / 2) ⊆ ball (S.a q q) R0 := closedBall_subset_ball (by linarith)
    have cs : closedBall (S.a q q) (R0 / 2) ⊆ (S.a q).target ∩ (S.a q).symm ⁻¹' U := fun z hz => (hRs z (cs0 hz)).1
    have nP : ∀ x ∈ U, x ∉ P.erase q := fun x hx hp => hUV.le_bot ⟨hx, hpV x hp⟩
    have ib : IntegrableOn (fun z => Bq q ((S.a q).symm z)) (ball (S.a q q) (R0 / 2)) := by
      refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun z hz => ?_) ball_subset_closedBall
      exact (ContinuousAt.comp (f := (S.a q).symm) (Bc q _ (nP _ (cs hz).2)) ((S.a q).symm.continuousAt (cs hz).1)).continuousWithinAt
    have hw : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (S.a q q) (R0 / 2) →
        ∫ z, (u ((S.a q).symm z) + Bq q ((S.a q).symm z)) * db φ z = 0 := by
      intro φ hφ hc hs
      have hsT : tsupport φ ⊆ (S.a q).target := hs.trans (ball_subset_closedBall.trans (cs.trans inter_subset_left))
      have hF := ext1_form (S := S) hφ hc hsT
      set c := ext1 S q φ with hcdef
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
      have st := fun p (hp : p ∈ P.erase q) => bb_stokes (K p) hμ (hη p) hF hV (hpV p hp) cV
      have iuL : Integrable (fun x => u x * Lam g c x) μ :=
        iu.mul_bdd (c := ‖(⟨Lam g c, Lam_cont g hF⟩ : C(X, ℂ))‖) (Lam_cont g hF).aestronglyMeasurable
          (Eventually.of_forall fun x => (⟨Lam g c, Lam_cont g hF⟩ : C(X, ℂ)).norm_coe_le_norm x)
      have zq : pr (K q) (η q) c = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ ball (S.a q q) R0
        · simp only [(hRs z hz).2, zero_mul, Pi.zero_apply]
        · by_cases h2 : z ∈ (S.a q).target
          · have : c q z = 0 := by
              rw [hcdef, ext1, if_pos ((S.a q).map_target h2), RS.T, (S.a q).right_inv h2,
                image_eq_zero_of_notMem_tsupport fun h => hz (ball_subset_ball (by linarith) (hs h)), zero_mul]
            simp only [this, mul_zero, Pi.zero_apply]
          · simp only [Pi.zero_apply]
            rw [image_eq_zero_of_notMem_tsupport fun h => h2 (αs q h), zero_mul]
      have e1 : ∑ p ∈ P, pr (K p) (η p) c = ∑ p ∈ P.erase q, pr (K p) (η p) c := by
        by_cases hqP : q ∈ P
        · rw [← Finset.add_sum_erase _ _ hqP, zq, zero_add]
        · rw [Finset.erase_eq_of_notMem hqP]
      rw [← pair_test hμ (f := fun x => u x + Bq q x) (mu.add (Bm q)).aestronglyMeasurable q hφ hc hsT]
      simp only [add_mul]
      have iB : Integrable (fun x => Bq q x * Lam g c x) μ := by
        simp only [Bq, Finset.sum_mul]; exact integrable_finset_sum _ fun p hp => (st p hp).1
      have IB : ∫ x, Bq q x * Lam g c x ∂μ = - ∑ p ∈ P.erase q, pr (K p) (η p) c := by
        simp only [Bq, Finset.sum_mul]
        rw [integral_finset_sum _ fun p hp => (st p hp).1, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun p hp => (st p hp).2
      rw [integral_add iuL iB, hu c hF, hL, IB, e1, add_neg_cancel]
    obtain ⟨h, O, hO, hqO, hh, hOs, he⟩ := loc_reg hμ (f := fun y => u y + Bq q y) q hR (ball_subset_closedBall.trans (cs.trans inter_subset_left))
      ((int_ball hμ iu q (cs.trans inter_subset_left)).add ib) hw
    refine ⟨h, O, hO, hqO, hh, fun x hx => nP x ?_, he⟩
    have h1 := hOs hx
    have h2 := (cs (ball_subset_closedBall h1.2)).2
    rwa [mem_preimage, (S.a q).left_inv h1.1] at h2
  choose H O hO hqO hH hPO hHe using reg
  refine ⟨fun x => H x x, fun q hq => ?_, fun q hq => ⟨fun z => H q ((S.a q).symm z), hH q q (hqO q), ?_⟩⟩
  · refine (hH q q (hqO q)).congr ?_
    filter_upwards [(hO q).mem_nhds (hqO q)] with x hx
    have hxP : x ∉ P := fun h => hPO q x hx (Finset.mem_erase.2 ⟨fun h2 => hq (h2 ▸ h), h⟩)
    refine eq_of_ae hμ (((hO q).inter (hO x)).mem_nhds ⟨hx, hqO x⟩) (hH q x hx).cont (hH x x (hqO x)).cont ?_
    refine measure_mono_null ?_ (measure_union_null (hHe q) (hHe x))
    rintro y ⟨⟨h1, h2⟩, h3⟩
    have e : Bq q y = Bq x y := by simp only [Bq]; rw [Finset.erase_eq_of_notMem hq, Finset.erase_eq_of_notMem hxP]
    by_cases h4 : u y + Bq q y = H q y
    · exact Or.inr ⟨h2, by rw [← e, h4]; exact h3⟩
    · exact Or.inl ⟨h1, h4⟩
  · filter_upwards [(hO q).mem_nhds (hqO q), bb_near (K q) (η := η q), (S.a q).open_source.mem_nhds (S.mem q)] with x hx hbx hxs hxq
    have hxP : x ∉ P := fun h => hPO q x hx (Finset.mem_erase.2 ⟨hxq, h⟩)
    rw [(S.a q).left_inv hxs, ← hbx]
    refine eq_of_ae hμ (h := fun y => b q y + H q y) (((hO q).inter (hO x)).mem_nhds ⟨hx, hqO x⟩) (hH x x (hqO x)).cont
      ((bb_cont (K q) (hη q) hxq).add (hH q x hx).cont) ?_
    refine measure_mono_null ?_ (measure_union_null (hHe q) (hHe x))
    rintro y ⟨⟨h1, h2⟩, h3⟩
    have e : Bq x y = b q y + Bq q y := by
      simp only [Bq]; rw [Finset.erase_eq_of_notMem hxP, ← Finset.add_sum_erase _ _ hq]
    by_cases h4 : u y + Bq q y = H q y
    · exact Or.inr ⟨h2, fun h5 => h3 (by rw [← h5, e, ← h4]; ring)⟩
    · exact Or.inl ⟨h1, h4⟩

end Hyp2
end

/-! ### Part: Res (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- **Residue theorem**: a form which is holomorphic outside finitely many points and has given principal parts there. -/
theorem resid [T2Space X] [CompactSpace X] (P : Finset X) (K : ∀ p, Cut S p)
    (hK : ∀ p ∈ P, ∀ z ∈ tsupport (K p).χ, (S.a p).symm z ∈ P → (S.a p).symm z = p)
    (η : X → ℂ → ℂ) (hη : ∀ p, Pun S p (η p)) (W : X → ℂ → ℂ)
    (tr : ∀ i j z, z ∈ S.dom i j → (S.a i).symm z ∉ P → W i z = W j (S.T i j z) * deriv (S.T i j) z)
    (hol : ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ P → DifferentiableAt ℂ (W i) z)
    (pp : ∀ p ∈ P, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (S.a p p) ∧ ∀ᶠ z in 𝓝 (S.a p p), z ≠ S.a p p → W p z = η p z + h z) :
    ∑ p ∈ P, ∫ z, al (K p) (η p) z = 0 := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Finset.sum_eq_zero fun p _ => (hX.false p).elim]
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨g⟩ := met_ex (S := S)
  obtain ⟨μ, hμ⟩ := area g
  haveI := area_finite (S := S) (g := g) hμ
  have oP : ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ P → ∀ᶠ y in 𝓝 z, y ∈ (S.a i).target ∧ (S.a i).symm y ∉ P := fun i z hz h => by
    filter_upwards [(S.a i).open_target.mem_nhds hz, ((S.a i).symm.continuousAt hz).eventually (P.finite_toSet.isClosed.isOpen_compl.mem_nhds h)]
      with y h1 h2 using ⟨h1, h2⟩
  have Wan : ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ P → AnalyticAt ℂ (W i) z := fun i z hz h =>
    analyticAt_iff_eventually_differentiableAt.2 ((oP i z hz h).mono fun y hy => hol i y hy.1 hy.2)
  let e : X → X → ℂ := fun p => ext0 S p (K p).χ
  have es : ∀ p, SmF S (e p) := fun p => ext0_sm (K p).sm (K p).cs (K p).sub
  -- the cutoffs near the poles
  have near1 : ∀ p, ∀ᶠ x in 𝓝 p, e p x = 1 := fun p => by
    have h1 := (ev_chart (S := S) (P := fun y => (K p).χ (S.a p y) = 1) (S.mem p)).2 (by
      filter_upwards [(K p).one, (S.a p).open_target.mem_nhds ((S.a p).map_source (S.mem p))] with z hz h2
      rw [(S.a p).right_inv h2]; exact hz)
    filter_upwards [h1, (S.a p).open_source.mem_nhds (S.mem p)] with y h2 h3
    simp only [e, ext0, if_pos h3, h2]
  have notT : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → q ∈ (S.a p).source → S.a p q ∉ tsupport (K p).χ := fun p hp q hq hqp hs h => by
    have := hK p hp _ h (by rw [(S.a p).left_inv hs]; exact hq)
    rw [(S.a p).left_inv hs] at this; exact hqp this
  have near0 : ∀ p ∈ P, ∀ q ∈ P, q ≠ p → ∀ᶠ x in 𝓝 q, e p x = 0 := fun p hp q hq hqp => by
    by_cases hs : q ∈ (S.a p).source
    · have h1 := ((S.a p).continuousAt hs).eventually ((isClosed_tsupport (K p).χ).isOpen_compl.mem_nhds (notT p hp q hq hqp hs))
      filter_upwards [h1] with x hx
      simp only [e, ext0]; split_ifs
      · exact image_eq_zero_of_notMem_tsupport hx
      · rfl
    · filter_upwards [ext_far (S := S) (K p).cs (K p).sub hs] with x hx
      simp only [e, ext0]; split_ifs with h
      · exact hx h
      · rfl
  let s : X → ℂ := fun x => 1 - ∑ p ∈ P, e p x
  have s0 : ∀ q ∈ P, ∀ᶠ x in 𝓝 q, s x = 0 := fun q hq => by
    have h1 : ∀ᶠ x in 𝓝 q, ∀ p ∈ P.erase q, e p x = 0 := (Filter.eventually_all_finset _).2 fun p hp =>
      near0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm
    filter_upwards [h1, near1 q] with x h2 h3
    simp only [s]; rw [← Finset.add_sum_erase _ _ hq, h3, Finset.sum_eq_zero h2]; simp
  have ss : SmF S s := fun i z hz => contDiffAt_const.sub (ContDiffAt.sum fun p _ => es p i z hz)
  let C : X → ℂ → ℂ := fun i z => s ((S.a i).symm z) * W i z
  have C0 : ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∈ P → ∀ᶠ y in 𝓝 z, s ((S.a i).symm y) = 0 := fun i z hz h =>
    ((S.a i).symm.continuousAt hz).eventually (s0 _ h)
  have hC : IsForm S C := by
    refine ⟨fun i z hz => ?_, fun i j z hz => ?_⟩
    · by_cases h : (S.a i).symm z ∈ P
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [C0 i z hz h] with y hy; simp only [C, hy, zero_mul]
      · exact (ss i z hz).mul (((Wan i z hz h).contDiffAt (n := ∞)).restrict_scalars ℝ)
    · have e1 : (S.a j).symm (S.T i j z) = (S.a i).symm z := (S.a j).left_inv hz.2
      simp only [C, e1]
      by_cases h : (S.a i).symm z ∈ P
      · rw [(s0 _ h).self_of_nhds]; simp
      · rw [tr i j z hz h]; ring
  let L : X → X → ℂ := fun p x => if x ∈ (S.a p).source then g.E p (S.a p x) * (db (K p).χ (S.a p x) * W p (S.a p x)) else 0
  have dz0 : ∀ p, ∀ z ∉ tsupport (K p).χ, db (K p).χ z = 0 := fun p z hz => by by_contra h; exact hz (db_supp h)
  have dP : ∀ p ∈ P, ∀ z ∈ (S.a p).target, (S.a p).symm z ∈ P → ∀ᶠ y in 𝓝 z, db (K p).χ y = 0 := fun p hp z hz h => by
    by_cases h1 : z ∈ tsupport (K p).χ
    · have h2 := hK p hp z h1 h
      have h3 : z = S.a p p := by rw [← (S.a p).right_inv hz, h2]
      rw [h3]; filter_upwards [(K p).one.eventually_nhds] with y hy
      rw [db_congr (g := fun _ => 1) hy, db_const]
    · filter_upwards [(isClosed_tsupport (K p).χ).isOpen_compl.mem_nhds h1] with y hy using dz0 p y hy
  have Lc : ∀ p ∈ P, Continuous (L p) := fun p hp => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ (S.a p).source
    · have h1 : ContinuousAt (fun z => g.E p z * (db (K p).χ z * W p z)) (S.a p x) := by
        have hz := (S.a p).map_source hx
        by_cases h : (S.a p).symm (S.a p x) ∈ P
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          filter_upwards [dP p hp _ hz h] with y hy; rw [hy]; simp
        · exact (g.E_sm hz).continuousAt.mul ((db_cont (K p).sm).continuousAt.mul (Wan p _ hz h).continuousAt)
      refine (ContinuousAt.comp (f := S.a p) h1 ((S.a p).continuousAt hx)).congr ?_
      filter_upwards [(S.a p).open_source.mem_nhds hx] with t ht
      simp only [L, if_pos ht, comp_apply]
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [ext_far (S := S) (db_cs (K p).cs) ((closure_minimal db_supp (isClosed_tsupport _)).trans (K p).sub) hx] with t ht
      simp only [L]; split_ifs with h2
      · rw [ht h2]; simp
      · rfl
  have LamC : ∀ x, Lam g C x = - ∑ p ∈ P, L p x := by
    intro x
    have hx0 := (S.a x).map_source (S.mem x)
    have hxx := (S.a x).left_inv (S.mem x)
    by_cases h : x ∈ P
    · have h1 : C x =ᶠ[𝓝 (S.a x x)] fun _ => 0 := by
        filter_upwards [C0 x _ hx0 (by rw [hxx]; exact h)] with y hy; simp only [C, hy, zero_mul]
      rw [Lam, db_congr h1, db_const, mul_zero, Finset.sum_eq_zero, neg_zero]
      intro p hp
      simp only [L]; split_ifs with h2
      · rw [(dP p hp _ ((S.a p).map_source h2) (by rw [(S.a p).left_inv h2]; exact h)).self_of_nhds]; simp
      · rfl
    · have h' : (S.a x).symm (S.a x x) ∉ P := by rw [hxx]; exact h
      have hW := Wan x _ hx0 h'
      have de : ∀ p, DifferentiableAt ℝ (fun z => e p ((S.a x).symm z)) (S.a x x) := fun p => cd_diff (es p x _ hx0)
      have ds : db (fun z => s ((S.a x).symm z)) (S.a x x) = - ∑ p ∈ P, db (fun z => e p ((S.a x).symm z)) (S.a x x) := by
        have h3 : ∀ v, fderiv ℝ (fun z => s ((S.a x).symm z)) (S.a x x) v = - ∑ p ∈ P, fderiv ℝ (fun z => e p ((S.a x).symm z)) (S.a x x) v := fun v => by
          simp only [s]
          rw [fderiv_const_sub, fderiv_fun_sum fun p _ => de p]; simp
        simp only [db, h3]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have h4 : Lam g C x = g.E x (S.a x x) * (db (fun z => s ((S.a x).symm z)) (S.a x x) * W x (S.a x x)) := by
        rw [Lam, show C x = fun z => s ((S.a x).symm z) * W x z from rfl,
          db_mul (cd_diff (ss x _ hx0)) (hW.differentiableAt.restrictScalars ℝ), db_hol hW.differentiableAt]; ring
      rw [h4, ds, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [L]
      split_ifs with h2
      · have hd : S.a x x ∈ S.dom x p := RS.mem_dom (S.mem x) h2
        have h5 : (fun z => e p ((S.a x).symm z)) =ᶠ[𝓝 (S.a x x)] fun z => (K p).χ (S.T x p z) := by
          filter_upwards [(RS.dom_open x p).mem_nhds hd] with z hz
          simp only [e, ext0]; rw [if_pos (show (S.a x).symm z ∈ (S.a p).source from hz.2)]; rfl
        have h6 : S.T x p (S.a x x) = S.a p x := RS.T_ap p (S.mem x)
        have h7 := g.E_tr hd
        rw [db_congr h5, db_comp ((K p).sm.differentiable (by simp) _) (RS.T_hol hd), tr x p _ hd h', h6]
        rw [h6] at h7; rw [h7]; ring
      · have h5 : (fun z => e p ((S.a x).symm z)) =ᶠ[𝓝 (S.a x x)] fun _ => 0 := by
          have h6 := (ev_chart (S := S) (S.mem x)).1 (ext_far (S := S) (K p).cs (K p).sub h2)
          filter_upwards [h6] with z hz
          simp only [e, ext0]; split_ifs with h
          · exact hz h
          · rfl
        rw [db_congr h5, db_const]; simp
  have st := stokes hμ hC
  simp only [LamC] at st
  rw [integral_neg, neg_eq_zero, integral_finset_sum _ fun p hp => (Lc p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)] at st
  rw [← st]
  refine Finset.sum_congr rfl fun p hp => ?_
  have L0 : ∀ x ∉ (S.a p).source, L p x = 0 := fun x hx => if_neg hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero L0, area_int hμ p (Lc p hp).aestronglyMeasurable]
  have h1 : ∀ z ∈ (S.a p).target, (Real.exp (-g.w p z) : ℂ) * L p ((S.a p).symm z) = db (K p).χ z * W p z := fun z hz => by
    simp only [L]; rw [if_pos ((S.a p).map_target hz), (S.a p).right_inv hz, Met.E]
    have : (Real.exp (-g.w p z) : ℂ) * (Real.exp (g.w p z) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
    linear_combination (db (K p).χ z * W p z) * this
  rw [setIntegral_congr_fun (S.a p).open_target.measurableSet h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [dz0 p z fun h => hz ((K p).sub h), zero_mul]]
  -- the regular part contributes nothing
  obtain ⟨h, ha, he⟩ := pp p hp
  set z0 := S.a p p
  let k : ℂ → ℂ := fun z => if z = z0 then h z0 else W p z - η p z
  have kn : k =ᶠ[𝓝 z0] h := by
    filter_upwards [he] with z hz
    simp only [k]; split_ifs with h2
    · rw [h2]
    · rw [hz h2]; ring
  have kan : ∀ z ∈ tsupport (K p).χ, AnalyticAt ℂ k z := fun z hz => by
    by_cases h2 : z = z0
    · rw [h2]; exact ha.congr kn.symm
    · have hzt := (K p).sub hz
      have h3 : (S.a p).symm z ∉ P := fun h4 => h2 (by rw [← (S.a p).right_inv hzt, hK p hp z hz h4])
      refine ((Wan p z hzt h3).sub (hη p z h2)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds h2] with y hy
      simp only [k, if_neg (show ¬ y = z0 from hy), Pi.sub_apply]
  let ψ : ℂ → ℂ := fun z => (K p).χ z * k z
  have zψ : ∀ z ∉ tsupport (K p).χ, ψ z = 0 := fun z hz => by simp only [ψ]; rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have ψs : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz2 : z ∈ tsupport (K p).χ
    · exact (K p).sm.contDiffAt.mul (((kan z hz2).contDiffAt (n := ∞)).restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport (K p).χ).isOpen_compl.mem_nhds hz2] with y hy using zψ y hy
  have ψc : HasCompactSupport ψ := HasCompactSupport.intro (K p).cs zψ
  have i1 : Integrable (al (K p) (η p)) := (al_cont (K p) (hη p)).integrable_of_hasCompactSupport (al_cs (K p))
  have i2 : Integrable (db ψ) := (db_cont ψs).integrable_of_hasCompactSupport (db_cs ψc)
  have h3 : ∀ z, db (K p).χ z * W p z = al (K p) (η p) z + db ψ z := fun z => by
    by_cases hz2 : z ∈ tsupport (K p).χ
    · have h4 : db ψ z = db (K p).χ z * k z := by
        rw [show ψ = fun y => (K p).χ y * k y from rfl, db_mul ((K p).sm.differentiable (by simp) z) ((kan z hz2).differentiableAt.restrictScalars ℝ),
          db_hol (kan z hz2).differentiableAt]; ring
      rw [h4, al]
      by_cases h2 : z = z0
      · have h5 : db (K p).χ z = 0 := by rw [h2, db_congr (g := fun _ => 1) (K p).one, db_const]
        rw [h5]; ring
      · simp only [k, if_neg h2]; ring
    · have h4 : db ψ z = 0 := by
        have h5 : ψ =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport (K p).χ).isOpen_compl.mem_nhds hz2] with y hy using zψ y hy
        rw [db_congr h5, db_const]
      rw [h4, al, dz0 p z hz2]; ring
  simp only [h3]
  rw [integral_add i1 i2, int_db ψs ψc, add_zero]

end Hyp2
end

/-! ### Part: Prm (shared (2)) -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Local primitives of a form. -/
structure Prim (S : RS X) (w : X → ℂ → ℂ) where
  r : X → ℝ
  Q : X → ℂ → ℂ
  hr : ∀ x, 0 < r x
  sub : ∀ x, ball (S.a x x) (r x) ⊆ (S.a x).target
  der : ∀ x, ∀ z ∈ ball (S.a x x) (r x), HasDerivAt (Q x) (w x z) z

lemma prim_loc {w : X → ℂ → ℂ} (hw : w ∈ Om S) : Nonempty (Prim S w) := by
  have h : ∀ x, ∃ (r : ℝ) (Q : ℂ → ℂ), 0 < r ∧ ball (S.a x x) r ⊆ (S.a x).target ∧ ∀ z ∈ ball (S.a x x) r, HasDerivAt Q (w x z) z := fun x => by
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (S.a x).open_target _ ((S.a x).map_source (S.mem x))
    have hd : DifferentiableOn ℂ (w x) (ball (S.a x x) r) := fun z hz => (hw.2.1 x z (hs hz)).differentiableWithinAt
    obtain ⟨Q, hQ⟩ := hd.isExactOn_ball
    exact ⟨r, Q, hr, hs, hQ⟩
  choose r Q h1 h2 h3 using h
  exact ⟨⟨r, Q, h1, h2, h3⟩⟩

namespace Prim
variable {w : X → ℂ → ℂ} (D : Prim S w)

/-- The domain of a local primitive. -/
noncomputable def V (x : X) : Set X := (S.a x).source ∩ S.a x ⁻¹' ball (S.a x x) (D.r x)
/-- The local primitive on the surface. -/
noncomputable def Pl (x y : X) : ℂ := D.Q x (S.a x y)

lemma oV (x : X) : IsOpen (D.V x) := (S.a x).isOpen_inter_preimage isOpen_ball
lemma mV (x : X) : x ∈ D.V x := ⟨S.mem x, mem_ball_self (D.hr x)⟩

lemma ovl (hw : w ∈ Om S) {x y b : X} (hx : b ∈ D.V x) (hy : b ∈ D.V y) : ∀ᶠ c in 𝓝 b, D.Pl x c - D.Pl y c = D.Pl x b - D.Pl y b := by
  have hbx := (S.a x).map_source hx.1
  have h1 : ∀ᶠ z in 𝓝 (S.a x b), (S.a x).symm z ∈ D.V x ∩ D.V y := (ev_chart (S := S) hx.1).1 (((D.oV x).inter (D.oV y)).mem_nhds ⟨hx, hy⟩)
  obtain ⟨e, he, hs⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and ((S.a x).open_target.mem_nhds hbx))
  let d : ℂ → ℂ := fun z => D.Q x z - D.Q y (S.T x y z)
  have hd : ∀ z ∈ ball (S.a x b) e, HasDerivAt d 0 z := fun z hz => by
    obtain ⟨⟨h2, h3⟩, h4⟩ := hs z hz
    have dom : z ∈ S.dom x y := ⟨h4, h3.1⟩
    have zb : z ∈ ball (S.a x x) (D.r x) := by have := h2.2; rwa [mem_preimage, (S.a x).right_inv h4] at this
    have h5 := (D.der x z zb).sub ((D.der y (S.T x y z) h3.2).comp z (RS.T_hol dom).hasDerivAt)
    rwa [← hw.1.tr x y z dom, sub_self] at h5
  have h6 : ∀ᶠ c in 𝓝 b, c ∈ (S.a x).source ∧ S.a x c ∈ ball (S.a x b) e := by
    filter_upwards [(S.a x).open_source.mem_nhds hx.1, ((S.a x).continuousAt hx.1).eventually (ball_mem_nhds _ he)] with c h7 h8 using ⟨h7, h8⟩
  filter_upwards [h6] with c hc
  have h7 := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (S.a x b) e).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hc.2 (mem_ball_self he)
  have h8 : ∀ c, c ∈ (S.a x).source → d (S.a x c) = D.Pl x c - D.Pl y c := fun c hc => by simp only [d, Pl]; rw [RS.T_ap y hc]
  rw [← h8 c hc.1, ← h8 b hx.1, h7]

end Prim

/-- The complex numbers with the discrete topology. -/
def Dc : Type := ℂ
instance : TopologicalSpace Dc := ⊥
instance : DiscreteTopology Dc := ⟨rfl⟩

variable {w : X → ℂ → ℂ} (D : Prim S w)

/-- The covering of germs of primitives. -/
noncomputable def cor (hw : w ∈ Om S) : FiberBundleCore X X Dc where
  baseSet := D.V
  isOpen_baseSet := D.oV
  indexAt := id
  mem_baseSet_at := D.mV
  coordChange x y b v := (show ℂ from v) + (D.Pl x b - D.Pl y b)
  coordChange_self i x _ v := by change (show ℂ from v) + _ = (show ℂ from v); ring
  continuousOn_coordChange x y := by
    rintro ⟨b, (v : Dc)⟩ ⟨⟨h1, h2⟩, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.congr (f := fun _ : X × Dc => (show Dc from ((show ℂ from v) + (D.Pl x b - D.Pl y b) : ℂ))) continuousAt_const ?_
    have h3 : ∀ᶠ p : X × Dc in 𝓝 (b, v), (D.Pl x p.1 - D.Pl y p.1 = D.Pl x b - D.Pl y b) ∧ p.2 = v := by
      refine ((D.ovl hw h1 h2).prod_inl_nhds v).and ?_
      exact (continuous_snd.continuousAt (x := ((b, v) : X × Dc))).eventually (show ∀ᶠ u : Dc in 𝓝 v, u = v from isOpen_discrete {v} |>.mem_nhds rfl)
    filter_upwards [h3] with p hp
    rw [hp.1, hp.2]
  coordChange_comp i j k x _ v := by
    change ((show ℂ from v) + _) + _ = (show ℂ from v) + _
    ring

/-- A primitive of the form along a map. -/
def IsPrim {A : Type*} [TopologicalSpace A] (s : A → X) (f : A → ℂ) : Prop :=
  ∀ a, ∃ k : ℂ, ∀ᶠ b in 𝓝 a, f b = D.Pl (s a) (s b) + k

/-- Primitives exist along maps from simply connected spaces. -/
theorem prim_ex (hw : w ∈ Om S) {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (s : C(A, X)) :
    ∃ f : A → ℂ, IsPrim D s f := by
  let Z := cor D hw
  have cov : IsCoveringMap Z.proj := IsFiberBundle.isCoveringMap fun x => ⟨Z.localTriv x, D.mV x⟩
  obtain ⟨a0⟩ : Nonempty A := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts s a0 (⟨s a0, (show Dc from (0 : ℂ))⟩ : Z.TotalSpace) rfl
  have hF' : ∀ a, (F a).1 = s a := fun a => congrFun hF a
  refine ⟨fun a => (show ℂ from (F a).2) + D.Pl (F a).1 (F a).1, fun a => ?_⟩
  have h1 : ∀ᶠ b in 𝓝 a, F b ∈ (Z.localTriv (s a)).source := by
    refine F.continuous.continuousAt.eventually ((Z.localTriv (s a)).open_source.mem_nhds ?_)
    rw [Z.mem_localTriv_source, hF' a]; exact D.mV _
  have h2 : ContinuousAt (fun b => (Z.localTriv (s a) (F b)).2) a := by
    have h3 := (Z.localTriv (s a)).toOpenPartialHomeomorph.continuousAt h1.self_of_nhds
    exact continuous_snd.continuousAt.comp (h3.comp F.continuous.continuousAt)
  have h4 : ∀ᶠ b in 𝓝 a, (Z.localTriv (s a) (F b)).2 = (Z.localTriv (s a) (F a)).2 :=
    h2.eventually (show ∀ᶠ u : Dc in 𝓝 (Z.localTriv (s a) (F a)).2, u = (Z.localTriv (s a) (F a)).2 from (isOpen_discrete {_}).mem_nhds rfl)
  refine ⟨(show ℂ from (Z.localTriv (s a) (F a)).2), ?_⟩
  filter_upwards [h4] with b hb
  have h5 : (show ℂ from (Z.localTriv (s a) (F b)).2) = (show ℂ from (F b).2) + (D.Pl (F b).1 (F b).1 - D.Pl (s a) (F b).1) := rfl
  rw [← hb, h5, hF' b]; ring

variable {D}
lemma IsPrim.comp {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {s : A → X} {f : A → ℂ} (h : IsPrim D s f) {t : B → A} (ht : Continuous t) :
    IsPrim D (s ∘ t) (f ∘ t) := fun b => by
  obtain ⟨k, hk⟩ := h (t b)
  exact ⟨k, ht.continuousAt.eventually hk⟩

lemma IsPrim.uniq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {s : A → X} {f g : A → ℂ} (hf : IsPrim D s f) (hg : IsPrim D s g) (a b : A) :
    f b - f a = g b - g a := by
  have h : IsLocallyConstant fun a => f a - g a := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    obtain ⟨k, hk⟩ := hf a
    obtain ⟨l, hl⟩ := hg a
    have h1 := hk.self_of_nhds; have h2 := hl.self_of_nhds
    filter_upwards [hk, hl] with b h3 h4
    rw [h1, h2, h3, h4]; ring
  have := h.apply_eq_of_preconnectedSpace a b
  linear_combination -this

/-- The local primitive is a primitive along maps into its domain. -/
lemma IsPrim.loc (hw : w ∈ Om S) {A : Type*} [TopologicalSpace A] {s : A → X} (hs : Continuous s) {x : X} (h : ∀ a, s a ∈ D.V x) :
    IsPrim D s fun a => D.Pl x (s a) := fun a => by
  refine ⟨D.Pl x (s a) - D.Pl (s a) (s a), ?_⟩
  filter_upwards [hs.continuousAt.eventually (D.ovl hw (h a) (D.mV (s a)))] with b hb
  linear_combination hb

end Hyp2
end

/-! ### Part: Hom (shared (2)) -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Simplicial
namespace Hyp2

/-- The standard simplex as a space. -/
noncomputable abbrev Sx (n : ℕ) : TopCat.{0} := SimplexCategory.toTop.{0}.obj ⦋n⦌

lemma sx_homeo (n : ℕ) : Nonempty (Sx n ≃ₜ stdSimplex ℝ (Fin (n + 1))) := ⟨Homeomorph.ulift⟩
instance (n : ℕ) : ContractibleSpace (Sx n) := by
  obtain ⟨e⟩ := sx_homeo n
  haveI : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (inferInstance : Nonempty (stdSimplex ℝ (Fin (n + 1)))).some.2⟩
  exact e.contractibleSpace
instance (n : ℕ) : LocallyPathConnectedSpace (Sx n) := by
  obtain ⟨e⟩ := sx_homeo n
  haveI : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  exact e.isOpenEmbedding.locallyPathConnectedSpace

/-- The vertices of the interval. -/
noncomputable def vt (i : Fin 2) : Sx 1 := SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (default : Sx 0)

variable {X : Type} [TopologicalSpace X] {S : RS X} {w : X → ℂ → ℂ} (D : Prim S w)

/-- Singular simplices. -/
abbrev Sg (X : Type) [TopologicalSpace X] (n : ℕ) := (TopCat.toSSet.{0}.obj (TopCat.of X)) _⦋n⦌
/-- The map of a singular simplex. -/
noncomputable def mp {n : ℕ} (x : Sg X n) : C(Sx n, X) := x.down.hom

/-- The period of a form over a singular simplex. -/
noncomputable def per (hw : w ∈ Om S) (x : Sg X 1) : ℂ := (prim_ex D hw (mp x)).choose (vt 0) - (prim_ex D hw (mp x)).choose (vt 1)

lemma per_eq (hw : w ∈ Om S) (x : Sg X 1) {f : Sx 1 → ℂ} (hf : IsPrim D (mp x) f) : per D hw x = f (vt 0) - f (vt 1) :=
  IsPrim.uniq (prim_ex D hw (mp x)).choose_spec hf _ _

lemma per_face (hw : w ∈ Om S) (x : Sg X 2) :
    per D hw (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 0 x) - per D hw (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 1 x)
      + per D hw (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 2 x) = 0 := by
  obtain ⟨f, hf⟩ := prim_ex D hw (mp x)
  have h : ∀ i : Fin 3, per D hw (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) i x) =
      f (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (vt 0)) - f (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (vt 1)) := fun i =>
    per_eq D hw (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) i x) (f := f ∘ SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)) (hf.comp (t := SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)) (SimplexCategory.toTop.{0}.map (SimplexCategory.δ i)).hom.continuous)
  have c : ∀ (i : Fin 3) (j : Fin 2), SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) (vt j) =
      SimplexCategory.toTop.{0}.map (SimplexCategory.δ j ≫ SimplexCategory.δ i) (default : Sx 0) := fun i j => by
    rw [vt, Functor.map_comp]; rfl
  have e1 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
    ext i; fin_cases i; rfl
  have e2 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) = SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
    ext i; fin_cases i; rfl
  have e3 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) = SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
    ext i; fin_cases i; rfl
  rw [h, h, h]; simp only [c]; rw [e1, e2, e3]; ring

/-- Coefficients. -/
abbrev Rq : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ULift.{0} ℚ)
/-- The chain complex. -/
noncomputable abbrev Kc (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℚ) ℕ := (TopCat.toSSet.{0}.obj (TopCat.of X)).chainComplex Rq
/-- First homology with rational coefficients. -/
noncomputable abbrev H1q (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ := (Kc X).homology 1

/-- The real numbers as a rational vector space. -/
noncomputable abbrev Rr : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℝ
/-- A real number as a map of coefficients. -/
noncomputable def mr (r : ℝ) : Rq ⟶ Rr := ModuleCat.ofHom ((LinearMap.toSpanSingleton ℚ ℝ r).comp ULift.moduleEquiv.toLinearMap)
lemma mr_one (r : ℝ) : (mr r).hom (ULift.up 1) = r := by
  change ((1 : ℚ) • r : ℝ) = r
  rw [one_smul]
lemma mr_add (r s : ℝ) : mr (r + s) = mr r + mr s := by ext; simp [mr, ULift.moduleEquiv]
lemma mr_zero : mr 0 = 0 := by ext; simp [mr]
lemma mr_neg (r : ℝ) : mr (-r) = - mr r := by rw [eq_neg_iff_add_eq_zero, ← mr_add, neg_add_cancel, mr_zero]

/-- A real cochain as a map on chains. -/
noncomputable def coch (u : Sg X 1 → ℝ) : (Kc X).X 1 ⟶ Rr :=
  Limits.Cofan.IsColimit.desc ((TopCat.toSSet.{0}.obj (TopCat.of X)).isColimitChainComplexXCofan Rq 1) fun x => mr (u x)

lemma coch_ι (u : Sg X 1 → ℝ) (x : Sg X 1) : SSet.ιChainComplex (R := Rq) _ x ≫ coch u = mr (u x) :=
  Limits.Cofan.IsColimit.fac ((TopCat.toSSet.{0}.obj (TopCat.of X)).isColimitChainComplexXCofan Rq 1) _ x

/-- The cocycle condition. -/
def Coc (u : Sg X 1 → ℝ) : Prop := ∀ x : Sg X 2, u (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 0 x)
  - u (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 1 x) + u (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 2 x) = 0

lemma coch_d {u : Sg X 1 → ℝ} (hu : Coc u) : (Kc X).d 2 1 ≫ coch u = 0 := by
  refine SSet.chainComplex_hom_ext fun x => ?_
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, Limits.comp_zero, Fin.sum_univ_three]
  simp only [Preadditive.zsmul_comp, coch_ι]
  have := hu x
  rw [show u (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 1 x) = u (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 0 x)
    + u (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 2 x) by linarith, mr_add]
  simp

/-- The functional on homology given by a cocycle. -/
noncomputable def fnl (u : Sg X 1 → ℝ) (hu : Coc u) : H1q X ⟶ Rr :=
  (Kc X).homologyι 1 ≫ (Kc X).descOpcycles (coch u) 2 (by simp) (coch_d hu)

lemma fnl_add {u v : Sg X 1 → ℝ} (hu : Coc u) (hv : Coc v) (h : Coc (u + v)) : fnl (u + v) h = fnl u hu + fnl v hv := by
  have e : coch (u + v) = coch u + coch v := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    rw [Preadditive.comp_add, coch_ι, coch_ι, coch_ι, ← mr_add]; rfl
  rw [fnl, fnl, fnl, ← Preadditive.comp_add]
  congr 1
  rw [← cancel_epi ((Kc X).pOpcycles 1)]
  simp [e]

/-- Multiplication by a real number. -/
noncomputable def mulr (r : ℝ) : Rr ⟶ Rr := ModuleCat.ofHom (LinearMap.mulLeft ℚ r)

lemma fnl_smul {u : Sg X 1 → ℝ} (hu : Coc u) (r : ℝ) (h : Coc (r • u)) : fnl (r • u) h = fnl u hu ≫ mulr r := by
  have e : coch (r • u) = coch u ≫ mulr r := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    rw [← Category.assoc, coch_ι, coch_ι]
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    change q.down • (r * u x) = r * (q.down • u x)
    rw [mul_smul_comm]
  rw [fnl, fnl, Category.assoc]
  congr 1
  rw [← cancel_epi ((Kc X).pOpcycles 1)]
  simp [e]

/-- The class of a loop, and the value of a functional on it. -/
lemma loop_cls (x : Sg X 1) (hx : SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 0 x = SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 1 x) :
    ∃ c : H1q X, ∀ u (hu : Coc u), (fnl u hu).hom c = u x := by
  have h0 : SSet.ιChainComplex (R := Rq) _ x ≫ (Kc X).d 1 0 = 0 := by
    rw [SSet.ιChainComplex_d, Fin.sum_univ_two, hx]; simp
  let l : Rq ⟶ H1q X := (Kc X).liftCycles (SSet.ιChainComplex (R := Rq) _ x) 0 (by simp) h0 ≫ (Kc X).homologyπ 1
  refine ⟨l.hom (ULift.up 1), fun u hu => ?_⟩
  have h1 : l ≫ fnl u hu = mr (u x) := by
    simp only [l, fnl]
    rw [Category.assoc, HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_descOpcycles, HomologicalComplex.liftCycles_i_assoc, coch_ι]
  have h2 := congrArg (fun m : Rq ⟶ Rr => m.hom (ULift.up 1)) h1
  exact h2.trans (mr_one _)

end Hyp2
end

/-! ### Part: Inj (shared (2)) -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Simplicial unitInterval
namespace Hyp2

instance : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
instance : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

/-- The point of the standard simplex. -/
def dn {n : ℕ} (x : Sx n) : stdSimplex ℝ (Fin (n + 1)) := x.down
lemma dn_cont {n : ℕ} : Continuous (dn (n := n)) := continuous_uliftDown
/-- The coordinate on the one-simplex. -/
noncomputable def tht (x : Sx 1) : I := ⟨(dn x).1 1, mem_Icc_of_mem_stdSimplex (dn x).2 1⟩
lemma tht_cont : Continuous tht := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_apply (1 : Fin 2)).comp (continuous_subtype_val.comp dn_cont)
lemma vt_down (i : Fin 2) : dn (vt i) = stdSimplex.vertex (S := ℝ) ((SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) (0 : Fin 1)) := by
  have h : dn (default : Sx 0) = stdSimplex.vertex (S := ℝ) (0 : Fin 1) :=
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  have h1 : dn (vt i) = stdSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) (dn (default : Sx 0)) := rfl
  rw [h1, h, stdSimplex.map_vertex]
lemma tht0 : tht (vt 0) = 1 := by
  refine Subtype.ext ?_
  change (dn (vt 0)).1 1 = 1
  rw [vt_down]; rfl
lemma tht1 : tht (vt 1) = 0 := by
  refine Subtype.ext ?_
  change (dn (vt 1)).1 1 = 0
  rw [vt_down]; rfl

variable {X : Type} [TopologicalSpace X] {S : RS X} {w : X → ℂ → ℂ} (D : Prim S w)

/-- The singular simplex of a path. -/
noncomputable def sx {a b : X} (γ : Path a b) : Sg X 1 := ⟨TopCat.ofHom ⟨fun x => γ (tht x), γ.continuous.comp tht_cont⟩⟩

/-- The period along a path. -/
noncomputable def pp (hw : w ∈ Om S) {a b : X} (γ : Path a b) : ℂ := per D hw (sx γ)

lemma pp_eq (hw : w ∈ Om S) {a b : X} (γ : Path a b) {f : I → ℂ} (hf : IsPrim D γ f) : pp D hw γ = f 1 - f 0 := by
  have h := per_eq D hw (sx γ) (f := f ∘ tht) (hf.comp tht_cont)
  rw [pp, h, Function.comp_apply, Function.comp_apply, tht0, tht1]

lemma pp_ex (hw : w ∈ Om S) {a b : X} (γ : Path a b) : ∃ f : I → ℂ, IsPrim D γ f := prim_ex D hw γ.toContinuousMap

lemma pp_symm (hw : w ∈ Om S) {a b : X} (γ : Path a b) : pp D hw γ.symm = - pp D hw γ := by
  obtain ⟨f, hf⟩ := pp_ex D hw γ
  rw [pp_eq D hw γ hf, pp_eq D hw γ.symm (f := f ∘ unitInterval.symm) (hf.comp unitInterval.continuous_symm)]
  simp

lemma pp_trans (hw : w ∈ Om S) {a b c : X} (γ : Path a b) (δ : Path b c) : pp D hw (γ.trans δ) = pp D hw γ + pp D hw δ := by
  obtain ⟨f, hf⟩ := pp_ex D hw (γ.trans δ)
  let l : I → I := fun t => ⟨(t : ℝ) / 2, by have := t.2.1; positivity, by have := t.2.2; linarith⟩
  let r : I → I := fun t => ⟨(1 + (t : ℝ)) / 2, by have := t.2.1; positivity, by have := t.2.2; linarith⟩
  have cl : Continuous l := Continuous.subtype_mk (by fun_prop) _
  have cr : Continuous r := Continuous.subtype_mk (by fun_prop) _
  have e1 : (γ.trans δ : I → X) ∘ l = γ := by
    funext t
    rw [Function.comp_apply, Path.trans_apply, dif_pos (show ((l t : I) : ℝ) ≤ 1 / 2 by simp only [l]; have := t.2.2; linarith)]
    congr 1; exact Subtype.ext (by simp only [l]; ring)
  have e2 : (γ.trans δ : I → X) ∘ r = δ := by
    funext t
    rw [Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · have ht : t = 0 := Subtype.ext (by have h1 := t.2.1; simp only [r] at h; simp only [Icc.coe_zero]; linarith)
      subst ht
      rw [δ.source]; convert γ.target using 2; exact Subtype.ext (by simp [r])
    · congr 1; exact Subtype.ext (by simp only [r]; ring)
  have p1 := hf.comp cl; rw [e1] at p1
  have p2 := hf.comp cr; rw [e2] at p2
  rw [pp_eq D hw _ hf, pp_eq D hw _ p1, pp_eq D hw _ p2]
  have a1 : l 0 = 0 := Subtype.ext (by simp [l])
  have a2 : l 1 = r 0 := Subtype.ext (by simp [l, r])
  have a3 : r 1 = 1 := Subtype.ext (by simp [r])
  simp only [Function.comp_apply, a1, a2, a3]; ring

/-- Short paths inside the domain of a local primitive. -/
lemma pp_arc (hw : w ∈ Om S) {x y : X} (hy : y ∈ D.V x) : ∃ γ : Path x y, pp D hw γ = D.Pl x y - D.Pl x x := by
  let L : I → ℂ := fun t => S.a x x + ((t : ℝ) : ℂ) * (S.a x y - S.a x x)
  have hL : ∀ t, L t ∈ ball (S.a x x) (D.r x) := fun t => by
    have h1 := hy.2
    rw [mem_preimage, mem_ball, dist_eq_norm] at h1
    simp only [L]; rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt h1
  have cL : Continuous L := by fun_prop
  have hV : ∀ t, (S.a x).symm (L t) ∈ D.V x := fun t =>
    ⟨(S.a x).map_target (D.sub x (hL t)), by rw [mem_preimage, (S.a x).right_inv (D.sub x (hL t))]; exact hL t⟩
  let γ : Path x y :=
    { toFun := fun t => (S.a x).symm (L t)
      continuous_toFun := continuous_iff_continuousAt.2 fun t => ((S.a x).symm.continuousAt (D.sub x (hL t))).comp cL.continuousAt
      source' := by simp [L, (S.a x).left_inv (S.mem x)]
      target' := by simp [L, (S.a x).left_inv hy.1] }
  refine ⟨γ, ?_⟩
  rw [pp_eq D hw γ (IsPrim.loc hw γ.continuous (x := x) fun t => hV t), γ.source, γ.target]

lemma sx_loop {a : X} (γ : Path a a) : SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 0 (sx γ) = SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 1 (sx γ) := by
  refine ULift.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun y => ?_))
  have hy : y = (default : Sx 0) := Unique.eq_default (α := Sx 0) y
  subst hy
  change γ (tht (vt 0)) = γ (tht (vt 1))
  rw [tht0, tht1, γ.source, γ.target]

/-- A holomorphic form without real periods vanishes. -/
theorem per_inj [T2Space X] [CompactSpace X] [ConnectedSpace X] (hw : w ∈ Om S) (h : ∀ (a : X) (γ : Path a a), (pp D hw γ).re = 0) : w = 0 := by
  haveI : LocallyPathConnectedSpace X := by
    refine LocallyPathConnectedSpace.of_bases (ι := ℝ) (p := fun x r => 0 < r ∧ ball (S.a x x) r ⊆ (S.a x).target)
      (s := fun x r => (S.a x).source ∩ S.a x ⁻¹' ball (S.a x x) r) (fun x => ?_) (fun x r hr => ?_)
    · refine ⟨fun U => ⟨fun hU => ?_, ?_⟩⟩
      · have h1 : ∀ᶠ z in 𝓝 (S.a x x), (S.a x).symm z ∈ U := (ev_chart (S := S) (P := fun y => y ∈ U) (S.mem x)).1 hU
        obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 ((S.a x).open_target.mem_nhds ((S.a x).map_source (S.mem x))))
        refine ⟨r, ⟨hr, fun z hz => (hs hz).2⟩, fun y hy => ?_⟩
        have := (hs hy.2).1; rwa [mem_setOf_eq, (S.a x).left_inv hy.1] at this
      · rintro ⟨r, ⟨hr, -⟩, hs⟩
        exact mem_of_superset (((S.a x).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨S.mem x, mem_ball_self hr⟩) hs
    · rw [← (S.a x).symm_image_eq_source_inter_preimage hr.2]
      exact ((convex_ball _ _).isPathConnected ⟨_, mem_ball_self hr.1⟩).image' ((S.a x).continuousOn_symm.mono hr.2)
  haveI : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x0⟩ : Nonempty X := inferInstance
  let pa : ∀ x, Path x0 x := fun x => PathConnectedSpace.somePath x0 x
  let u : X → ℝ := fun x => (pp D hw (pa x)).re
  have hu : ∀ x, ∀ y ∈ D.V x, u y = u x + (D.Pl x y - D.Pl x x).re := fun x y hy => by
    obtain ⟨γ, hγ⟩ := pp_arc D hw hy
    have h1 := h x0 (((pa x).trans γ).trans (pa y).symm)
    rw [pp_trans, pp_trans, pp_symm, hγ] at h1
    simp only [add_re, neg_re] at h1
    simp only [u]; linarith
  have Qc : ∀ x, ContinuousAt (fun y => D.Pl x y) x := fun x =>
    ContinuousAt.comp (f := S.a x) (D.der x _ (mem_ball_self (D.hr x))).continuousAt ((S.a x).continuousAt (S.mem x))
  have cu : Continuous u := continuous_iff_continuousAt.2 fun x => by
    have h1 : ContinuousAt (fun y => u x + (D.Pl x y - D.Pl x x).re) x :=
      continuousAt_const.add (continuous_re.continuousAt.comp ((Qc x).sub continuousAt_const))
    refine h1.congr ?_
    filter_upwards [(D.oV x).mem_nhds (D.mV x)] with y hy using (hu x y hy).symm
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cu.continuousOn
  have hm' : ∀ y, u y ≤ u m := fun y => hm (mem_univ y)
  have key : ∀ x, u x = u m → (∀ᶠ y in 𝓝 x, u y = u m) ∧ w x (S.a x x) = 0 := by
    intro x hx
    have hx0 := mem_ball_self (x := S.a x x) (D.hr x)
    have loc : ∀ᶠ z in 𝓝 (S.a x x), z ∈ ball (S.a x x) (D.r x) := isOpen_ball.mem_nhds hx0
    let F : ℂ → ℂ := fun z => Complex.exp (D.Q x z)
    have dF : ∀ᶠ z in 𝓝 (S.a x x), DifferentiableAt ℂ F z := by
      filter_upwards [loc] with z hz using (D.der x z hz).differentiableAt.cexp
    have mx : IsLocalMax (norm ∘ F) (S.a x x) := by
      filter_upwards [loc] with z hz
      have hzV : (S.a x).symm z ∈ D.V x := ⟨(S.a x).map_target (D.sub x hz), by rw [mem_preimage, (S.a x).right_inv (D.sub x hz)]; exact hz⟩
      have h1 := hu x _ hzV
      have h2 := hm' ((S.a x).symm z)
      simp only [Prim.Pl, (S.a x).right_inv (D.sub x hz), sub_re] at h1
      simp only [Function.comp_apply, F, Complex.norm_exp]
      exact Real.exp_le_exp.2 (by linarith)
    have cst := Complex.eventually_eq_of_isLocalMax_norm dF mx
    constructor
    · have h1 := ((S.a x).continuousAt (S.mem x)).eventually cst
      filter_upwards [h1, (D.oV x).mem_nhds (D.mV x)] with y h2 hy
      have h3 := congrArg norm h2
      simp only [F, Complex.norm_exp] at h3
      have h4 := Real.exp_injective h3
      rw [hu x y hy, sub_re]; simp only [Prim.Pl]; linarith
    · have h1 : HasDerivAt F (F (S.a x x) * w x (S.a x x)) (S.a x x) := (D.der x _ hx0).cexp
      have h2 : deriv F (S.a x x) = 0 := by
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => F (S.a x x)) cst, deriv_const]
      rw [h1.deriv] at h2
      exact (mul_eq_zero.1 h2).resolve_left (Complex.exp_ne_zero _)
  have all : ∀ x, u x = u m := by
    have cl : IsClopen {x | u x = u m} := ⟨isClosed_eq cu continuous_const, isOpen_iff_mem_nhds.2 fun x hx => (key x hx).1⟩
    intro x
    have := cl.eq_univ ⟨m, rfl⟩
    exact (this ▸ mem_univ x : x ∈ {x | u x = u m})
  funext i z
  by_cases hz : z ∈ (S.a i).target
  · have hd : z ∈ S.dom i ((S.a i).symm z) := ⟨hz, S.mem _⟩
    rw [hw.1.tr i _ z hd]
    have : w ((S.a i).symm z) (S.T i ((S.a i).symm z) z) = 0 := (key _ (all _)).2
    rw [this, zero_mul]; rfl
  · exact hw.2.2 i z hz

end Hyp2
end

/-! ### Part: Dim (shared (2)) -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Simplicial
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma pl_rel {w w' w'' : X → ℂ → ℂ} (D : Prim S w) (D' : Prim S w') (D'' : Prim S w'') {a b : ℂ} (h : w'' = a • w + b • w') (x : X) :
    ∀ᶠ c in 𝓝 x, D''.Pl x c - (a * D.Pl x c + b * D'.Pl x c) = D''.Pl x x - (a * D.Pl x x + b * D'.Pl x x) := by
  have hR : 0 < min (D.r x) (min (D'.r x) (D''.r x)) := lt_min (D.hr x) (lt_min (D'.hr x) (D''.hr x))
  set R := min (D.r x) (min (D'.r x) (D''.r x))
  have hd : ∀ z ∈ ball (S.a x x) R, HasDerivAt (fun z => D''.Q x z - (a * D.Q x z + b * D'.Q x z)) 0 z := fun z hz => by
    have h1 := D.der x z (ball_subset_ball (min_le_left _ _) hz)
    have h2 := D'.der x z (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
    have h3 := D''.der x z (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
    have h4 := h3.sub ((h1.const_mul a).add (h2.const_mul b))
    have h5 : w'' x z - (a * w x z + b * w' x z) = 0 := by simp [h]
    rw [h5] at h4
    exact h4
  filter_upwards [((S.a x).continuousAt (S.mem x)).eventually (ball_mem_nhds _ hR)] with c hc
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (S.a x x) R).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hc (mem_ball_self hR)

lemma per_lin {w w' w'' : X → ℂ → ℂ} (D : Prim S w) (D' : Prim S w') (D'' : Prim S w'') (hw : w ∈ Om S) (hw' : w' ∈ Om S) (hw'' : w'' ∈ Om S)
    {a b : ℂ} (h : w'' = a • w + b • w') (x : Sg X 1) : per D'' hw'' x = a * per D hw x + b * per D' hw' x := by
  obtain ⟨f, hf⟩ := prim_ex D hw (mp x)
  obtain ⟨f', hf'⟩ := prim_ex D' hw' (mp x)
  have h1 : IsPrim D'' (mp x) fun y => a * f y + b * f' y := fun y => by
    obtain ⟨k, hk⟩ := hf y
    obtain ⟨k', hk'⟩ := hf' y
    refine ⟨a * k + b * k' - (D''.Pl (mp x y) (mp x y) - (a * D.Pl (mp x y) (mp x y) + b * D'.Pl (mp x y) (mp x y))), ?_⟩
    filter_upwards [hk, hk', (mp x).continuous.continuousAt.eventually (pl_rel D D' D'' h (mp x y))] with z h2 h3 h4
    rw [h2, h3]; linear_combination -h4
  rw [per_eq D hw x hf, per_eq D' hw' x hf', per_eq D'' hw'' x h1]; ring

/-- The real period cochain. -/
noncomputable def rp (w : Om S) (x : Sg X 1) : ℝ := (per (prim_loc w.2).some w.2 x).re

lemma rp_coc (w : Om S) : Coc (rp w) := fun x => by
  have := congrArg re (per_face (prim_loc w.2).some w.2 x)
  simpa [rp] using this

/-- The period map. -/
noncomputable def Pmap (S : RS X) : Om S →ₗ[ℝ] (H1q X →ₗ[ℚ] ℝ) where
  toFun w := (fnl (rp w) (rp_coc w)).hom
  map_add' w v := by
    have e : rp (w + v) = rp w + rp v := by
      funext x
      have := per_lin (prim_loc w.2).some (prim_loc v.2).some (prim_loc (w + v).2).some w.2 v.2 (w + v).2 (a := 1) (b := 1) (by simp) x
      simp only [rp, this, Pi.add_apply]; simp
    have h : ∀ u (hu : Coc u), u = rp w + rp v → fnl u hu = fnl (rp w) (rp_coc w) + fnl (rp v) (rp_coc v) := by
      rintro u hu rfl; exact fnl_add _ _ hu
    rw [h _ _ e]; rfl
  map_smul' r w := by
    have e : rp (r • w) = r • rp w := by
      funext x
      have := per_lin (prim_loc w.2).some (prim_loc w.2).some (prim_loc (r • w).2).some w.2 w.2 (r • w).2 (a := r) (b := 0) (by
        funext i z; simp) x
      simp only [rp, this, Pi.smul_apply]; simp
    have h : ∀ u (hu : Coc u), u = r • rp w → fnl u hu = fnl (rp w) (rp_coc w) ≫ mulr r := by
      rintro u hu rfl; exact fnl_smul _ r hu
    rw [h _ _ e]; rfl

/-- The space of holomorphic forms has at most half the dimension of the first homology. -/
theorem om_dim [T2Space X] [CompactSpace X] [ConnectedSpace X] (S : RS X) {n : ℕ} (h : Module.rank ℚ (H1q X) = n) :
    Module.Finite ℂ (Om S) ∧ 2 * Module.finrank ℂ (Om S) ≤ n := by
  haveI : Module.Finite ℚ (H1q X) := Module.finite_of_rank_eq_nat h
  have inj : Injective (Pmap S) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    refine Subtype.ext (per_inj (prim_loc w.2).some w.2 fun a γ => ?_)
    obtain ⟨c, hc⟩ := loop_cls (sx γ) (sx_loop γ)
    have h1 := hc (rp w) (rp_coc w)
    have h2 : (fnl (rp w) (rp_coc w)).hom c = (Pmap S w) c := rfl
    rw [h2, hw] at h1
    exact h1.symm
  haveI : Module.Finite ℝ (Om S) := Module.Finite.of_injective _ inj
  refine ⟨Module.Finite.right ℝ ℂ _, ?_⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one, finrank_real_of_complex, Module.finrank_eq_of_rank_eq h] at h1
  exact h1


end Hyp2
end

/-! ### Part: Cnt (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff
namespace Hyp2



variable {X : Type} [TopologicalSpace X] {S : RS X}


/-- The differential of a function in the charts. -/
noncomputable def dd (S : RS X) (F : X → ℂ) (i : X) (z : ℂ) : ℂ := deriv (fun y => F ((S.a i).symm y)) z

lemma hol_symm {F : X → ℂ} {i : X} {z : ℂ} (hz : z ∈ (S.a i).target) (h : HolAt S F ((S.a i).symm z)) :
    AnalyticAt ℂ (fun y => F ((S.a i).symm y)) z := by
  have := (holAt_iff ((S.a i).map_target hz)).1 h; rwa [(S.a i).right_inv hz] at this

lemma dd_tr {F : X → ℂ} {i j : X} {z : ℂ} (hz : z ∈ S.dom i j) (h : HolAt S F ((S.a i).symm z)) :
    dd S F i z = dd S F j (S.T i j z) * deriv (S.T i j) z := by
  have tj : S.T i j z ∈ (S.a j).target := (S.a j).map_source hz.2
  have h1 : AnalyticAt ℂ (fun y => F ((S.a j).symm y)) (S.T i j z) := hol_symm tj (by rw [RS.T_symm hz]; exact h)
  have e : (fun y => F ((S.a i).symm y)) =ᶠ[𝓝 z] fun y => (fun y => F ((S.a j).symm y)) (S.T i j y) := by
    filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy; rw [RS.T_symm hy]
  rw [dd, e.deriv_eq]
  exact deriv_comp z h1.differentiableAt (RS.T_hol hz)

/-- The elementary principal parts. -/
noncomputable def ep (S : RS X) (x : X) (k : ℕ) (z : ℂ) : ℂ := ((z - S.a x x) ^ (k + 1))⁻¹
lemma ep_pun (x : X) (k : ℕ) : Pun S x (ep S x k) := fun z hz => by
  refine AnalyticAt.inv (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hz))

lemma pun_sum {ι : Type*} (t : Finset ι) (x : X) (c : ι → ℂ) (e : ι → ℂ → ℂ) (h : ∀ i, Pun S x (e i)) : Pun S x fun z => ∑ i ∈ t, c i * e i z := fun z hz =>
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (h i z hz)

lemma pr_sum {ι : Type*} (t : Finset ι) {x : X} (K : Cut S x) (c : ι → ℂ) (e : ι → ℂ → ℂ) (h : ∀ i, Pun S x (e i)) {w : X → ℂ → ℂ} (hw : IsForm S w) :
    pr K (fun z => ∑ i ∈ t, c i * e i z) w = ∑ i ∈ t, c i * pr K (e i) w := by
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have hi : ∀ i, Integrable fun z => al K (e i) z * w x z := fun i => form_int (al_cont K (h i)) (al_cs K) ((al_sub K).trans K.sub) hw
  have h1 : ∀ z, al K (fun z => ∑ i ∈ t, c i * e i z) z * w x z = ∑ i ∈ t, c i * (al K (e i) z * w x z) := fun z => by
    simp only [al]; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [pr, h1]
  rw [integral_finset_sum _ fun i _ => (hi i).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

lemma al_simple {x : X} (K : Cut S x) : ∫ z, al K (ep S x 0) z = -(Real.pi : ℂ) := by
  have h := pompeiu (f := fun z => K.χ (z + S.a x x)) (K.sm.comp (contDiff_id.add contDiff_const))
    (K.cs.comp_homeomorph (Homeomorph.addRight (S.a x x)))
  have h1 : ∀ z, db (fun z => K.χ (z + S.a x x)) z = db K.χ (z + S.a x x) := fun z => by
    simp only [db]; rw [fderiv_comp_add_right]
  simp only [h1, zero_add, K.one.self_of_nhds, mul_one] at h
  rw [← h, ← integral_add_right_eq_self (μ := (volume : Measure ℂ)) _ (S.a x x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [al, ep]

end Hyp2
end

/-! ### Part: Cou (shared (2)) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}



end Hyp2
end

/-! ### Part: Rhf (shared (2)) -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff
namespace Hyp2

/-- A property which near each point holds or fails outside the point does the same everywhere. -/
lemma dich {X : Type*} [TopologicalSpace X] [T1Space X] [PreconnectedSpace X] (Q : X → Prop)
    (h : ∀ v, (∀ᶠ x in 𝓝[≠] v, Q x) ∨ ∀ᶠ x in 𝓝[≠] v, ¬ Q x) : (∀ v, ∀ᶠ x in 𝓝[≠] v, Q x) ∨ ∀ v, ∀ᶠ x in 𝓝[≠] v, ¬ Q x := by
  have op : ∀ R : X → Prop, IsOpen {v | ∀ᶠ x in 𝓝[≠] v, R x} := fun R => by
    refine isOpen_iff_mem_nhds.2 fun v hv => ?_
    have h1 : ∀ᶠ w in 𝓝 v, w ≠ v → R w := eventually_nhdsWithin_iff.1 hv
    filter_upwards [h1.eventually_nhds] with w hw
    by_cases hwv : w = v
    · rw [hwv]; exact hv
    · refine nhdsWithin_le_nhds ?_
      filter_upwards [hw, isOpen_ne.mem_nhds hwv] with x h2 h3 using h2 h3
  by_cases hA : ∃ v, ∀ᶠ x in 𝓝[≠] v, ¬ Q x
  · obtain ⟨v, hv⟩ := hA
    right; intro w
    by_contra hw
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_univ _ _ (op Q) (op fun x => ¬ Q x)
      (fun x _ => h x) ⟨w, mem_univ _, (h w).resolve_right hw⟩ ⟨v, mem_univ _, hv⟩
    have hz1' : ∀ᶠ x in 𝓝[≠] z, Q x := hz1
    have hz2' : ∀ᶠ x in 𝓝[≠] z, ¬ Q x := hz2
    by_cases hb : (𝓝[≠] z).NeBot
    · obtain ⟨x, h1, h2⟩ := (hz1'.and hz2').exists; exact h2 h1
    · rw [not_neBot] at hb
      have hzo : IsOpen ({z} : Set X) := by rwa [isOpen_singleton_iff_punctured_nhds]
      have hcl : ({z} : Set X) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hzo⟩ ⟨z, rfl⟩
      have e1 : w ∈ ({z} : Set X) := hcl ▸ mem_univ w
      exact hw (by rw [mem_singleton_iff.1 e1, hb]; exact eventually_bot)
  · left; intro v; exact (h v).resolve_right fun h1 => hA ⟨v, h1⟩

lemma fin_iso {X : Type*} [TopologicalSpace X] [CompactSpace X] (A : Set X) (h : ∀ v, ∀ᶠ x in 𝓝[≠] v, x ∉ A) : A.Finite := by
  have h1 : ∀ v, {x | x ≠ v → x ∉ A} ∈ 𝓝 v := fun v => eventually_nhdsWithin_iff.1 (h v)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun v _ => h1 v
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  by_cases e : x = v
  · rw [e]; exact hv
  · exact absurd hx (hxv e)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : RS X} {S' : RS Y}

lemma ev_chart' {P : X → Prop} (x : X) : (∀ᶠ y in 𝓝[≠] x, P y) ↔ ∀ᶠ z in 𝓝[≠] (S.a x x), P ((S.a x).symm z) := by
  rw [eventually_nhdsWithin_iff, eventually_nhdsWithin_iff, ev_chart (S := S) (S.mem x)]
  have hx := (S.a x).map_source (S.mem x)
  have e : ∀ᶠ z in 𝓝 (S.a x x), ((S.a x).symm z ∈ ({x}ᶜ : Set X) ↔ z ∈ ({S.a x x}ᶜ : Set ℂ)) := by
    filter_upwards [(S.a x).open_target.mem_nhds hx] with z hz
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · have h7 := (S.a x).right_inv hz
      rw [mem_singleton_iff.1 h] at h7; exact h7.symm
    · rw [mem_singleton_iff.1 h]; exact (S.a x).left_inv (S.mem x)
  constructor
  · intro h; filter_upwards [h, e] with z h1 h2 h3 using h1 (h2.2 h3)
  · intro h; filter_upwards [h, e] with z h1 h2 h3 using h1 (h2.1 h3)


variable {f : X → Y}




end Hyp2
end

/-! ### Part: Rhm (shared (2)) -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff
namespace Hyp2


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : RS X} {S' : RS Y}


end Hyp2
end

/-! ### Part: Mrs (shared (2)) -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff Manifold
namespace Hyp2
open OMA.S_mo_293768 (CModel)

noncomputable def mRS (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [h : IsManifold CModel (⊤ : WithTop ℕ∞) M] : RS M where
  a x := chartAt ℂ x
  mem x := mem_chart_source ℂ x
  hol i j x hi hj := by
    have h1 := contMDiffAt_iff.1 (((contMDiffOn_chart (I := CModel) (n := (⊤ : WithTop ℕ∞)) (x := j)).contMDiffAt ((chartAt ℂ j).open_source.mem_nhds hj)).comp_of_eq
      (x := chartAt ℂ i x) ((contMDiffOn_chart_symm (I := CModel) (n := (⊤ : WithTop ℕ∞)) (x := i)).contMDiffAt ((chartAt ℂ i).open_target.mem_nhds ((chartAt ℂ i).map_source hi))) ((chartAt ℂ i).left_inv hi))
    have h2 := h1.2
    simp only [mfld_simps] at h2
    exact (contDiffWithinAt_univ.1 h2).differentiableAt (by simp)

end Hyp2
end

/-! ### Part: Cch -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology unitInterval
open scoped ContDiff Simplicial
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Every functional on first homology comes from a cocycle. -/
lemma coc_ex (φ : H1q X →ₗ[ℚ] ℝ) : ∃ (u : Sg X 1 → ℝ) (hu : Coc u), (fnl u hu).hom = φ := by
  have hm : Mono ((Kc X).homologyι 1) := inferInstance
  have hi : Injective ((Kc X).homologyι 1).hom := (ModuleCat.mono_iff_injective _).1 hm
  obtain ⟨l, hl⟩ := ((Kc X).homologyι 1).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let ψ : (Kc X).opcycles 1 ⟶ Rr := ModuleCat.ofHom (φ.comp l)
  let u : Sg X 1 → ℝ := fun x => (SSet.ιChainComplex (R := Rq) _ x ≫ (Kc X).pOpcycles 1 ≫ ψ).hom (ULift.up 1)
  have hmr : ∀ f : Rq ⟶ Rr, mr (f.hom (ULift.up 1)) = f := fun f => by
    refine ModuleCat.hom_ext (LinearMap.ext fun q => ?_)
    change q.down • f.hom (ULift.up 1) = f.hom q
    rw [← map_smul]; congr 1
    refine ULift.ext _ _ ?_
    change q.down * 1 = q.down
    rw [mul_one]
  have hc : coch u = (Kc X).pOpcycles 1 ≫ ψ := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    rw [coch_ι]; exact hmr _
  have hu : Coc u := fun x => by
    have h1 : (Kc X).d 2 1 ≫ coch u = 0 := by rw [hc, HomologicalComplex.d_pOpcycles_assoc, Limits.zero_comp]
    have h2 : SSet.ιChainComplex (R := Rq) _ x ≫ (Kc X).d 2 1 ≫ coch u = 0 := by rw [h1, Limits.comp_zero]
    rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, Fin.sum_univ_three] at h2
    simp only [Preadditive.zsmul_comp, coch_ι] at h2
    have h3 := congrArg (fun m : Rq ⟶ Rr => m.hom (ULift.up 1)) h2
    have h4 : ∀ a b c : ℝ, (((-1 : ℤ) ^ ((0 : Fin 3) : ℕ)) • mr a + ((-1 : ℤ) ^ ((1 : Fin 3) : ℕ)) • mr b + ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) • mr c).hom (ULift.up 1) = a - b + c := by
      intro a b c
      have : ((-1 : ℤ) ^ ((0 : Fin 3) : ℕ)) • mr a + ((-1 : ℤ) ^ ((1 : Fin 3) : ℕ)) • mr b + ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) • mr c = mr (a - b + c) := by
        rw [sub_eq_add_neg, mr_add, mr_add, mr_neg]; simp
      rw [this]; exact mr_one _
    exact (h4 _ _ _).symm.trans h3
  refine ⟨u, hu, ?_⟩
  have h5 : (Kc X).descOpcycles (coch u) 2 (by simp) (coch_d hu) = ψ := by
    rw [← cancel_epi ((Kc X).pOpcycles 1)]; simp [hc]
  rw [fnl, h5]
  refine LinearMap.ext fun c => ?_
  change φ (l (((Kc X).homologyι 1).hom c)) = φ c
  exact congrArg φ (LinearMap.congr_fun hl c)

/-- A coboundary gives the zero functional. -/
lemma fnl_cob {u : Sg X 1 → ℝ} (hu : Coc u) (E : Sg X 0 → ℝ)
    (h : ∀ x : Sg X 1, u x = E (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 0 x) - E (SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) 1 x)) :
    fnl u hu = 0 := by
  let e : (Kc X).X 0 ⟶ Rr :=
    Limits.Cofan.IsColimit.desc ((TopCat.toSSet.{0}.obj (TopCat.of X)).isColimitChainComplexXCofan Rq 0) fun x => mr (E x)
  have he : ∀ x, SSet.ιChainComplex (R := Rq) _ x ≫ e = mr (E x) := fun x =>
    Limits.Cofan.IsColimit.fac ((TopCat.toSSet.{0}.obj (TopCat.of X)).isColimitChainComplexXCofan Rq 0) _ x
  have hc : coch u = (Kc X).d 1 0 ≫ e := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, Fin.sum_univ_two, coch_ι]
    simp only [Preadditive.zsmul_comp, he]
    rw [h x, sub_eq_add_neg, mr_add, mr_neg]; simp
  have h5 : (Kc X).descOpcycles (coch u) 2 (by simp) (coch_d hu) = (Kc X).fromOpcycles 1 0 ≫ e := by
    rw [← cancel_epi ((Kc X).pOpcycles 1)]; simp [hc]
  rw [fnl, h5, ← Category.assoc, HomologicalComplex.homologyι_comp_fromOpcycles, Limits.zero_comp]

/-- A singular simplex from a map of the standard simplex. -/
noncomputable def sm {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), X)) : Sg X n := ⟨TopCat.ofHom ⟨fun x => f (dn x), f.continuous.comp dn_cont⟩⟩

lemma sm_face {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 2)), X)) (g : C(stdSimplex ℝ (Fin (n + 1)), X)) (i : Fin (n + 2))
    (h : ∀ x, f (stdSimplex.map i.succAbove x) = g x) : SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) i (sm f) = sm g := by
  refine ULift.ext _ _ (TopCat.hom_ext (ContinuousMap.ext fun y => ?_))
  exact h (dn y)


end Hyp2
end

/-! ### Part: Cpl -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology unitInterval
open scoped ContDiff Simplicial
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- The singular simplex of a parametrized path. -/
noncomputable def ed (γ : C(I, X)) : Sg X 1 := ⟨TopCat.ofHom ⟨fun x => γ (tht x), γ.continuous.comp tht_cont⟩⟩


/-- Every singular one-simplex is a parametrized path. -/
lemma ed_surj (x : Sg X 1) : ∃ γ : C(I, X), x = ed γ ∧ (mp x) (vt 0) = γ 1 ∧ (mp x) (vt 1) = γ 0 := by
  have hc : ∀ t : I, (fun i : Fin 2 => if i = 0 then 1 - (t : ℝ) else t) ∈ stdSimplex ℝ (Fin 2) := fun t => by
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    have := t.2.1; have := t.2.2
    dsimp only; split_ifs <;> linarith
  let c : I → stdSimplex ℝ (Fin 2) := fun t => ⟨_, hc t⟩
  have cc : Continuous c := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · simp only [Fin.zero_eta, if_true]; fun_prop
    · simp only [Fin.mk_one, one_ne_zero, if_false]; fun_prop
  let γ : C(I, X) := ⟨fun t => mp x (ULift.up (c t)), (mp x).continuous.comp (continuous_uliftUp.comp cc)⟩
  have h : ∀ y : Sx 1, mp x y = γ (tht y) := fun y => by
    change mp x y = mp x (ULift.up (c (tht y)))
    congr 1
    refine ULift.ext _ _ (Subtype.ext (funext fun i => ?_))
    have h1 := (dn y).2.2
    rw [Fin.sum_univ_two] at h1
    change (dn y).1 i = if i = 0 then 1 - (dn y).1 1 else (dn y).1 1
    fin_cases i
    · simp; linarith
    · simp
  refine ⟨γ, ULift.ext _ _ (TopCat.hom_ext (ContinuousMap.ext h)), ?_, ?_⟩
  · rw [h, tht0]
  · rw [h, tht1]

/-- The plane triangle. -/
def Tr : Set (ℝ × ℝ) := setOf fun p => 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1

/-- The cocycle condition on a triangle with given edges. -/
lemma tri {u : Sg X 1 → ℝ} (hu : Coc u) (G : ℝ × ℝ → X) (hG : ContinuousOn G Tr) (e0 e1 e2 : C(I, X))
    (h0 : ∀ t : I, G (1 - t, t) = e0 t) (h1 : ∀ t : I, G (0, t) = e1 t) (h2 : ∀ t : I, G (t, 0) = e2 t) : u (ed e0) - u (ed e1) + u (ed e2) = 0 := by
  have hm : ∀ x : stdSimplex ℝ (Fin 3), ((x.1 1, x.1 2) : ℝ × ℝ) ∈ Tr := fun x => by
    have h := x.2.2
    rw [Fin.sum_univ_three] at h
    have := x.2.1 0
    exact ⟨x.2.1 1, x.2.1 2, by simp only; linarith⟩
  have cF : Continuous fun x : stdSimplex ℝ (Fin 3) => G (x.1 1, x.1 2) := by
    refine hG.comp_continuous ?_ hm
    exact ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).prodMk ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
  let F : C(stdSimplex ℝ (Fin 3), X) := ⟨_, cF⟩
  have th : Continuous fun x : stdSimplex ℝ (Fin 2) => (⟨x.1 1, mem_Icc_of_mem_stdSimplex x.2 1⟩ : I) :=
    Continuous.subtype_mk ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) _
  have es : ∀ e : C(I, X), ed e = sm ⟨fun x => e ⟨x.1 1, mem_Icc_of_mem_stdSimplex x.2 1⟩, e.continuous.comp th⟩ := fun e => rfl
  have key := hu (sm F)
  have mapv : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)) (j : Fin 3), (stdSimplex.map i.succAbove x).1 j = ∑ k with i.succAbove k = j, x.1 k := fun i x j => by
    simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply]; rfl
  have fc : ∀ (i : Fin 3) (e : C(I, X)), (∀ x : stdSimplex ℝ (Fin 2), G ((stdSimplex.map i.succAbove x).1 1, (stdSimplex.map i.succAbove x).1 2) = e ⟨x.1 1, mem_Icc_of_mem_stdSimplex x.2 1⟩) →
      SimplicialObject.δ (TopCat.toSSet.obj (TopCat.of X)) i (sm F) = ed e := fun i e h => by
    rw [es]; exact sm_face F _ i h
  rw [fc 0 e0 ?_, fc 1 e1 ?_, fc 2 e2 ?_] at key
  · exact key
  all_goals
    intro x
    have hx := x.2.2
    rw [Fin.sum_univ_two] at hx
    rw [mapv, mapv]
    simp only [Finset.sum_filter, Fin.sum_univ_two]
  · rw [← h2]; congr 1; simp [Fin.succAbove, Fin.ext_iff, Fin.lt_def]
  · rw [← h1]; congr 1; simp [Fin.succAbove, Fin.ext_iff, Fin.lt_def]
  · rw [← h0]; congr 1; simp [Fin.succAbove, Fin.ext_iff, Fin.lt_def]; linarith

/-- A cocycle which is locally a coboundary of one function is a coboundary on paths. -/
lemma coc_glob {u : Sg X 1 → ℝ} (hu : Coc u) (E : X → ℝ) (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ γ : C(I, X), (∀ t, γ t ∈ V) → u (ed γ) = E (γ 1) - E (γ 0)) (γ : C(I, X)) :
    u (ed γ) = E (γ 1) - E (γ 0) := by
  let g : ℝ → X := fun t => γ (projIcc 0 1 zero_le_one t)
  have cg : Continuous g := γ.continuous.comp continuous_projIcc
  let sg : ℝ → ℝ → C(I, X) := fun a b => ⟨fun s => g (a + s * (b - a)), cg.comp (by fun_prop)⟩
  have add : ∀ a b c, u (ed (sg b c)) - u (ed (sg a c)) + u (ed (sg a b)) = 0 := fun a b c => by
    refine tri hu (fun p => g (a + p.1 * (b - a) + p.2 * (c - a))) (cg.comp (by fun_prop)).continuousOn _ _ _ (fun t => ?_) (fun t => ?_) fun t => ?_
    · change g _ = g _; congr 1; simp only; ring
    · change g _ = g _; congr 1; simp only; ring
    · change g _ = g _; congr 1; simp only; ring
  have z : ∀ a, u (ed (sg a a)) = 0 := fun a => by have := add a a a; linarith
  let H : ℝ → ℝ := fun t => u (ed (sg 0 t)) - E (g t)
  have lc : IsLocallyConstant H := by
    refine (IsLocallyConstant.iff_eventually_eq H).2 fun τ => ?_
    obtain ⟨V, hV, hVe⟩ := h (g τ)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (cg.continuousAt.preimage_mem_nhds hV)
    filter_upwards [ball_mem_nhds τ hr] with t ht
    have h1 := hVe (sg τ t) fun s => by
      refine hb ?_
      rw [mem_ball, Real.dist_eq] at ht ⊢
      have : τ + (s : ℝ) * (t - τ) - τ = s * (t - τ) := by ring
      rw [this, abs_mul, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt ht
    have h2 := add 0 τ t
    have e1 : sg τ t 1 = g t := by change g _ = g _; congr 1; simp
    have e0 : sg τ t 0 = g τ := by change g _ = g _; congr 1; simp
    rw [e1, e0] at h1
    simp only [H]; linarith
  have h3 := lc.apply_eq_of_preconnectedSpace 1 0
  simp only [H] at h3
  rw [z] at h3
  have e : sg 0 1 = γ := ContinuousMap.ext fun s => by
    change γ (projIcc 0 1 zero_le_one (0 + (s : ℝ) * (1 - 0))) = γ s
    congr 1; rw [show (0 : ℝ) + s * (1 - 0) = s by ring]; exact projIcc_val zero_le_one s
  have g1 : g 1 = γ 1 := by change γ _ = γ _; congr 1; exact projIcc_right zero_le_one
  have g0 : g 0 = γ 0 := by change γ _ = γ _; congr 1; exact projIcc_left zero_le_one
  rw [e, g1, g0] at h3; linarith

/-- Local potentials of a cocycle in coordinate discs. -/
lemma coc_loc {u : Sg X 1 → ℝ} (hu : Coc u) (S : RS X) (x : X) {r : ℝ} (hr : 0 < r) (hs : ball (S.a x x) r ⊆ (S.a x).target) :
    ∃ k : X → ℝ, ∀ γ : C(I, X), (∀ t, γ t ∈ (S.a x).source ∩ S.a x ⁻¹' ball (S.a x x) r) → u (ed γ) = k (γ 1) - k (γ 0) := by
  classical
  set c := S.a x x
  let V := (S.a x).source ∩ S.a x ⁻¹' ball c r
  have inb : ∀ z ∈ ball c r, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → c + s * (z - c) ∈ ball c r := fun z hz s h0 h1 => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hz
  have cs : ContinuousOn (S.a x).symm (ball c r) := (S.a x).continuousOn_symm.mono hs
  have arcC : ∀ b : V, Continuous fun t : I => (S.a x).symm (c + ((t : ℝ) : ℂ) * (S.a x b - c)) := fun b =>
    cs.comp_continuous (by fun_prop) fun t => inb _ b.2.2 _ t.2.1 t.2.2
  let arc : V → C(I, X) := fun b => ⟨_, arcC b⟩
  refine ⟨fun b => if h : b ∈ V then u (ed (arc ⟨b, h⟩)) else 0, fun γ hγ => ?_⟩
  simp only
  rw [dif_pos (hγ 1), dif_pos (hγ 0)]
  let L : ℝ → ℂ := fun t => S.a x (γ (projIcc 0 1 zero_le_one t))
  have Lb : ∀ t, L t ∈ ball c r := fun t => (hγ _).2
  have cL : Continuous L := (S.a x).continuousOn.comp_continuous (γ.continuous.comp continuous_projIcc) fun t => (hγ _).1
  let P : ℝ × ℝ → ℂ := fun p => c + ((p.1 + p.2 : ℝ) : ℂ) * (L (p.2 / (p.1 + p.2)) - c)
  have cP : Continuous P := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.1 + p.2 = 0
    · have h1 : Tendsto (fun q : ℝ × ℝ => ((q.1 + q.2 : ℝ) : ℂ) * (L (q.2 / (q.1 + q.2)) - c)) (𝓝 p) (𝓝 0) := by
        refine squeeze_zero_norm (a := fun q : ℝ × ℝ => |q.1 + q.2| * r) (fun q => ?_) ?_
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          have := Lb (q.2 / (q.1 + q.2)); rw [mem_ball, dist_eq_norm] at this
          exact mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
        · have h2 : Continuous fun q : ℝ × ℝ => |q.1 + q.2| * r := by fun_prop
          have := h2.tendsto p; simpa [hp] using this
      have h3 : P p = c + 0 := by simp only [P, hp]; simp
      rw [ContinuousAt, h3]; exact tendsto_const_nhds.add h1
    · have h1 : ContinuousAt (fun q : ℝ × ℝ => q.2 / (q.1 + q.2)) p := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) hp
      have h2 : ContinuousAt (fun q : ℝ × ℝ => L (q.2 / (q.1 + q.2))) p := ContinuousAt.comp (f := fun q : ℝ × ℝ => q.2 / (q.1 + q.2)) cL.continuousAt h1
      exact continuousAt_const.add ((Continuous.continuousAt (by fun_prop)).mul (h2.sub continuousAt_const))
  have Lt : ∀ t : I, L t = S.a x (γ t) := fun t => by simp only [L]; rw [projIcc_val zero_le_one t]
  have key := tri hu (fun p => (S.a x).symm (P p)) (cs.comp cP.continuousOn fun p hp => inb _ (Lb _) _ (add_nonneg hp.1 hp.2.1) hp.2.2)
    γ (arc ⟨γ 1, hγ 1⟩) (arc ⟨γ 0, hγ 0⟩) (fun t => ?_) (fun t => ?_) fun t => ?_
  · linarith
  · simp only [P]
    rw [show (1 - (t : ℝ) + t) = 1 by ring, div_one, Lt]; simp [(S.a x).left_inv (hγ t).1]
  · change (S.a x).symm _ = (S.a x).symm _
    congr 1
    simp only [P, zero_add]
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · rw [div_self ht, show L 1 = S.a x (γ 1) from Lt 1]
  · change (S.a x).symm _ = (S.a x).symm _
    congr 1
    simp only [P, add_zero, zero_div]
    rw [show L 0 = S.a x (γ 0) from Lt 0]

end Hyp2
end

/-! ### Part: Pot -/
section
open Set Topology Filter Function MeasureTheory Complex Metric unitInterval
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Local real potentials with locally constant differences. -/
structure Pot (S : RS X) where
  V : X → Set X
  k : X → X → ℝ
  oV : ∀ x, IsOpen (V x)
  mV : ∀ x, x ∈ V x
  ovl : ∀ x y b, b ∈ V x → b ∈ V y → ∀ᶠ c in 𝓝 b, k x c - k y c = k x b - k y b

/-- The potentials of a cocycle. -/
lemma pot_ex {u : Sg X 1 → ℝ} (hu : Coc u) (S : RS X) : ∃ P : Pot S, ∀ x, ∀ γ : C(I, X), (∀ t, γ t ∈ P.V x) → u (ed γ) = P.k x (γ 1) - P.k x (γ 0) := by
  choose r hr hs using fun x => Metric.isOpen_iff.1 (S.a x).open_target _ ((S.a x).map_source (S.mem x))
  choose k hk using fun x => coc_loc hu S x (hr x) (hs x)
  let V : X → Set X := fun x => (S.a x).source ∩ S.a x ⁻¹' ball (S.a x x) (r x)
  have oV : ∀ x, IsOpen (V x) := fun x => (S.a x).isOpen_inter_preimage isOpen_ball
  refine ⟨⟨V, k, oV, fun x => ⟨S.mem x, mem_ball_self (hr x)⟩, fun x y b hx hy => ?_⟩, hk⟩
  have h1 : ∀ᶠ z in 𝓝 (S.a x b), (S.a x).symm z ∈ V x ∩ V y := (ev_chart (S := S) hx.1).1 (((oV x).inter (oV y)).mem_nhds ⟨hx, hy⟩)
  obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and ((S.a x).open_target.mem_nhds ((S.a x).map_source hx.1)))
  filter_upwards [(S.a x).open_source.mem_nhds hx.1, ((S.a x).continuousAt hx.1).eventually (ball_mem_nhds _ he)] with c h7 h8
  have inb : ∀ t : I, S.a x b + ((t : ℝ) : ℂ) * (S.a x c - S.a x b) ∈ ball (S.a x b) e := fun t => by
    rw [dist_eq_norm] at h8
    rw [mem_ball, dist_eq_norm]
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt h8
  let γ : C(I, X) := ⟨fun t => (S.a x).symm (S.a x b + ((t : ℝ) : ℂ) * (S.a x c - S.a x b)),
    continuous_iff_continuousAt.2 fun t => ((S.a x).symm.continuousAt (hb _ (inb t)).2).comp (f := fun t : I => S.a x b + ((t : ℝ) : ℂ) * (S.a x c - S.a x b)) (by fun_prop)⟩
  have g1 : γ 1 = c := by simp [γ, (S.a x).left_inv h7]
  have g0 : γ 0 = b := by simp [γ, (S.a x).left_inv hx.1]
  have e1 := hk x γ fun t => (hb _ (inb t)).1.1
  have e2 := hk y γ fun t => (hb _ (inb t)).1.2
  rw [g1, g0] at e1 e2; linarith

/-- A bump function supported in a given neighbourhood. -/
lemma bump2 [T2Space X] (x : X) {U : Set X} (hU : U ∈ 𝓝 x) : ∃ (b : X → ℂ) (K : Set X), SmF S b ∧ IsCompact K ∧ K ⊆ U ∧ (∀ y ∉ K, b y = 0) ∧
    b x = 1 ∧ ∀ y, ∃ r : ℝ, 0 ≤ r ∧ b y = r := by
  have h1 : ∀ᶠ z in 𝓝 (S.a x x), (S.a x).symm z ∈ U := (ev_chart (S := S) (P := fun y => y ∈ U) (S.mem x)).1 hU
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 ((S.a x).open_target.mem_nhds ((S.a x).map_source (S.mem x))))
  let β : ContDiffBump (S.a x x) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : ℂ → ℂ := fun z => (β z : ℂ)
  have sub : tsupport φ ⊆ closedBall (S.a x x) (r / 2) := by
    refine closure_minimal (fun z hz => ?_) isClosed_closedBall
    have : z ∈ support β := fun h => hz (by simp [φ, h])
    rw [β.support_eq] at this; exact ball_subset_closedBall this
  have hc : HasCompactSupport φ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub
  have hs2 : tsupport φ ⊆ ball (S.a x x) r := sub.trans (closedBall_subset_ball (by linarith))
  have hs' : tsupport φ ⊆ (S.a x).target := fun z hz => (hs (hs2 hz)).2
  refine ⟨ext0 S x φ, (S.a x).symm '' tsupport φ, ext0_sm (ofRealCLM.contDiff.comp β.contDiff) hc hs', chart_cpt hc hs', ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hs (hs2 hz)).1
  · intro y hy
    rw [ext0]; split_ifs with h
    · by_contra h2; exact hy ⟨_, subset_tsupport _ h2, (S.a x).left_inv h⟩
    · rfl
  · rw [ext0, if_pos (S.mem x)]; simp only [φ]
    rw [β.one_of_mem_closedBall (mem_closedBall_self (by positivity))]; simp
  · intro y; rw [ext0]; split_ifs
    · exact ⟨_, β.nonneg, rfl⟩
    · exact ⟨0, le_rfl, by simp⟩

/-- One function with smooth differences to all potentials. -/
lemma Pot.smooth [T2Space X] [CompactSpace X] (P : Pot S) : ∃ m : X → ℝ, ∀ x i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∈ P.V x →
    ContDiffAt ℝ ∞ (fun y => ((P.k x ((S.a i).symm y) - m ((S.a i).symm y) : ℝ) : ℂ)) z := by
  choose b K sb cK hK b0 b1 br using fun x => bump2 (S := S) x ((P.oV x).mem_nhds (P.mV x))
  have op : ∀ x, IsOpen {y | b x y ≠ 0} := fun x => isOpen_ne_fun (sb x).cont continuous_const
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ op (fun y _ => mem_iUnion.2 ⟨y, by simp [b1]⟩)
  have cov : ∀ y, ∃ x ∈ t, b x y ≠ 0 := fun y => by simpa using ht (mem_univ y)
  have rb : ∀ x y, 0 ≤ (b x y).re := fun x y => by obtain ⟨r, h, e⟩ := br x y; rw [e]; simpa using h
  let s : X → ℝ := fun y => ∑ j ∈ t, (b j y).re
  have spos : ∀ y, 0 < s y := fun y => by
    obtain ⟨j, hj, hb⟩ := cov y
    refine Finset.sum_pos' (fun x _ => rb _ _) ⟨j, hj, lt_of_le_of_ne (rb _ _) fun h3 => hb ?_⟩
    obtain ⟨r, h, e⟩ := br j y
    rw [e] at h3 ⊢; simp at h3; simp [← h3]
  refine ⟨fun y => (∑ j ∈ t, (b j y).re * P.k j y) / s y, fun x i z hz hx => ?_⟩
  have e : ∀ y, P.k x y - (∑ j ∈ t, (b j y).re * P.k j y) / s y = (∑ j ∈ t, (b j y).re * (P.k x y - P.k j y)) / s y := fun y => by
    have := (spos y).ne'
    rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
    simp only [mul_sub, Finset.sum_sub_distrib, s, ← Finset.sum_mul]; ring
  simp only [e]
  have sre : ∀ j, ContDiffAt ℝ ∞ (fun y => (b j ((S.a i).symm y)).re) z := fun j => reCLM.contDiff.contDiffAt.comp z (sb j i z hz)
  refine ofRealCLM.contDiff.contDiffAt.comp z (ContDiffAt.div (ContDiffAt.sum fun j _ => ?_) (ContDiffAt.sum fun j _ => sre j) (spos _).ne')
  by_cases h : (S.a i).symm z ∈ P.V j
  · refine ((sre j).mul (contDiffAt_const (c := P.k x ((S.a i).symm z) - P.k j ((S.a i).symm z)))).congr_of_eventuallyEq ?_
    filter_upwards [((S.a i).symm.continuousAt hz).eventually (P.ovl x j _ hx h)] with y hy
    rw [hy]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have h1 : (S.a i).symm z ∈ (K j)ᶜ := fun h2 => h (hK j h2)
    filter_upwards [((S.a i).symm.continuousAt hz).preimage_mem_nhds ((cK j).isClosed.isOpen_compl.mem_nhds h1)] with y hy
    rw [b0 j _ hy]; simp

end Hyp2
end

/-! ### Part: Ipr -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- The density of the inner product of two forms. -/
noncomputable def Ipd (g : Met S) (β c : X → ℂ → ℂ) (x : X) : ℂ := g.E x (S.a x x) * (conj (β x (S.a x x)) * c x (S.a x x))

lemma Ipd_eq (g : Met S) {β c : X → ℂ → ℂ} (hβ : IsForm S β) (hc : IsForm S c) {j x : X} (hx : x ∈ (S.a j).source) :
    Ipd g β c x = g.E j (S.a j x) * (conj (β j (S.a j x)) * c j (S.a j x)) := by
  have hz := RS.mem_dom (S := S) (S.mem x) hx
  have h1 := g.E_tr hz
  have h2 := hc.tr _ _ _ hz
  have h3 := hβ.tr _ _ _ hz
  rw [RS.T_ap j (S.mem x)] at h1 h2 h3
  rw [Ipd, h1, h2, h3, map_mul]; ring

lemma Ipd_cont (g : Met S) {β c : X → ℂ → ℂ} (hβ : IsForm S β) (hc : IsForm S c) : Continuous (Ipd g β c) := by
  refine cont_of_charts (S := S) fun x => ?_
  have hz := (S.a x).map_source (S.mem x)
  have h : ContinuousAt (fun z => g.E x z * (conj (β x z) * c x z)) (S.a x x) :=
    ((g.E_sm hz).mul ((cd_conj (hβ.sm x _ hz)).mul (hc.sm x _ hz))).continuousAt
  refine h.congr ?_
  filter_upwards [(S.a x).open_target.mem_nhds hz] with z hz
  rw [Ipd_eq g hβ hc ((S.a x).map_target hz), (S.a x).right_inv hz]

lemma Ipd_norm (g : Met S) (β c : X → ℂ → ℂ) (x : X) {s : ℝ} (hs : 0 < s) : ‖Ipd g β c x‖ ≤ s * Nrm g β x + s⁻¹ * Nrm g c x := by
  rw [Ipd, norm_mul, norm_mul, RCLike.norm_conj, Met.E, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Nrm, Nrm]
  have := mul_le_mul_of_nonneg_left (sq_bd s _ _ hs (norm_nonneg (β x (S.a x x))) (norm_nonneg (c x (S.a x x)))) (Real.exp_pos (g.w x (S.a x x))).le
  linarith

lemma Ipd_self (g : Met S) (c : X → ℂ → ℂ) (x : X) : Ipd g c c x = (Nrm g c x : ℂ) := by
  rw [Ipd, mul_comm (conj _), mul_conj, normSq_eq_norm_sq, Nrm, Met.E]; push_cast; rfl

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

lemma cint {μ : Measure X} [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] {f : X → E} [SecondCountableTopologyEither X E] (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The inner product with a form, as a functional. -/
noncomputable def ipl (g : Met S) (μ : Measure X) [IsFiniteMeasure μ] {β : X → ℂ → ℂ} (hβ : IsForm S β) : FormSp S →ₗ[ℂ] ℂ where
  toFun c := ∫ x, Ipd g β c.1 x ∂μ
  map_add' c d := by
    rw [← integral_add (cint (Ipd_cont g hβ c.2)) (cint (Ipd_cont g hβ d.2))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change g.E x _ * (_ * (c.1 x _ + d.1 x _)) = g.E x _ * (_ * c.1 x _) + g.E x _ * (_ * d.1 x _); ring
  map_smul' k c := by
    rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change g.E x _ * (_ * (k * c.1 x _)) = k * (g.E x _ * (_ * c.1 x _)); ring

lemma ipl_bd (g : Met S) (μ : Measure X) [IsFiniteMeasure μ] {β : X → ℂ → ℂ} (hβ : IsForm S β) (c : FormSp S) {s : ℝ} (hs : 0 < s) :
    ‖ipl g μ hβ c‖ ≤ s * (∫ x, Nrm g β x ∂μ) + s⁻¹ * ∫ x, Nrm g c.1 x ∂μ := by
  have i1 : Integrable (fun x => s * Nrm g β x) μ := (cint (Nrm_cont g hβ)).const_mul s
  have i2 : Integrable (fun x => s⁻¹ * Nrm g c.1 x) μ := (cint (Nrm_cont g c.2)).const_mul s⁻¹
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  exact norm_integral_le_of_norm_le (i1.add i2) (Eventually.of_forall fun x => Ipd_norm g β c.1 x hs)

/-- The projection to holomorphic forms. -/
lemma proj [T2Space X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsArea g μ) [Module.Finite ℂ (Om S)] {β : X → ℂ → ℂ} (hβ : IsForm S β) :
    ∃ η ∈ Om S, ∀ c ∈ Om S, ∫ x, Ipd g β c x ∂μ = ∫ x, Ipd g η c x ∂μ := by
  let inc : Om S →ₗ[ℂ] FormSp S := { toFun := fun c => ⟨c.1, c.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let J : Om S →ₗ[ℝ] (Om S →ₗ[ℂ] ℂ) :=
    { toFun := fun η => (ipl g μ η.2.1).comp inc
      map_add' := fun η ζ => by
        refine LinearMap.ext fun c => ?_
        change ∫ x, Ipd g (η.1 + ζ.1) c.1 x ∂μ = (∫ x, Ipd g η.1 c.1 x ∂μ) + ∫ x, Ipd g ζ.1 c.1 x ∂μ
        rw [← integral_add (cint (Ipd_cont g η.2.1 c.2.1)) (cint (Ipd_cont g ζ.2.1 c.2.1))]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Ipd, Pi.add_apply, map_add]; ring
      map_smul' := fun r η => by
        refine LinearMap.ext fun c => ?_
        change ∫ x, Ipd g (r • η.1) c.1 x ∂μ = (r : ℂ) * ∫ x, Ipd g η.1 c.1 x ∂μ
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Ipd, Pi.smul_apply, real_smul, map_mul, conj_ofReal]; ring }
  have inj : Injective J := by
    rw [injective_iff_map_eq_zero]
    intro η h
    have h1 : ∫ x, Ipd g η.1 η.1 x ∂μ = 0 := LinearMap.congr_fun h η
    simp only [Ipd_self] at h1
    rw [integral_complex_ofReal, ofReal_eq_zero] at h1
    have n0 : ∀ x, 0 ≤ Nrm g η.1 x := fun x => by rw [Nrm]; positivity
    have cN := Nrm_cont g η.2.1
    rw [integral_eq_zero_iff_of_nonneg n0 (cint cN)] at h1
    have h2 : ∀ x, Nrm g η.1 x = 0 := fun x => by
      have := eq_of_ae hμ (f := fun x => (Nrm g η.1 x : ℂ)) (h := fun _ => 0) (x := x) (U := univ) univ_mem (continuous_ofReal.comp cN).continuousAt continuousAt_const (by
        refine measure_mono_null ?_ (ae_iff.1 h1)
        rintro y ⟨-, hy⟩; simpa using hy)
      exact_mod_cast this
    refine Subtype.ext (funext fun i => funext fun z => ?_)
    by_cases hz : z ∈ (S.a i).target
    · have h3 := h2 ((S.a i).symm z)
      rw [Nrm_eq g η.2.1 ((S.a i).map_target hz), (S.a i).right_inv hz] at h3
      simpa [(Real.exp_pos _).ne'] using h3
    · exact η.2.2.2 i z hz
  haveI : Module.Finite ℝ (Om S) := Module.Finite.trans ℂ _
  haveI : Module.Finite ℝ (Om S →ₗ[ℂ] ℂ) := Module.Finite.trans ℂ _
  have hd : Module.finrank ℝ (Om S) = Module.finrank ℝ (Om S →ₗ[ℂ] ℂ) := by
    rw [finrank_real_of_complex, finrank_real_of_complex]; congr 1; exact (Subspace.dual_finrank_eq (K := ℂ) (V := Om S)).symm
  obtain ⟨η, hη⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 inj ((ipl g μ hβ).comp inc)
  exact ⟨η.1, η.2, fun c hc => (LinearMap.congr_fun hη ⟨c, hc⟩).symm⟩

/-- The inner product with a test form in a chart. -/
lemma ip_test [T2Space X] {g : Met S} {μ : Measure X} [IsFiniteMeasure μ] (hμ : IsArea g μ) {β : X → ℂ → ℂ} (hβ : IsForm S β) (q : X) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ (S.a q).target) :
    ∫ x, Ipd g β (ext1 S q φ) x ∂μ = ∫ z, conj (β q z) * φ z := by
  have hF := ext1_form (S := S) hφ hc hs
  have hT := (S.a q).open_target.measurableSet
  have e0 : ∀ z ∈ (S.a q).target, ext1 S q φ q z = φ z := by
    intro z hz
    have h2 : ∀ᶠ t in 𝓝 z, S.T q q t = t := by
      filter_upwards [(S.a q).open_target.mem_nhds hz] with t ht using (S.a q).right_inv ht
    rw [ext1, if_pos ((S.a q).map_target hz), h2.self_of_nhds, EventuallyEq.deriv_eq (f := fun t => t) h2]; simp
  have z1 : ∀ x ∉ (S.a q).source, Ipd g β (ext1 S q φ) x = 0 := by
    intro x hx
    rw [Ipd, ext1, (S.a x).left_inv (S.mem x), if_neg hx]; simp
  have z2 : ∀ z ∉ (S.a q).target, conj (β q z) * φ z = 0 := by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z1, ← setIntegral_eq_integral_of_forall_compl_eq_zero z2,
    area_int hμ q (Ipd_cont g hβ hF).aestronglyMeasurable]
  refine setIntegral_congr_fun hT fun z hz => ?_
  rw [Ipd_eq g hβ hF ((S.a q).map_target hz), (S.a q).right_inv hz, e0 z hz, Met.E]
  have : (Real.exp (-g.w q z) : ℂ) * (Real.exp (g.w q z) : ℂ) = 1 := by rw [← ofReal_mul, ← Real.exp_add]; simp
  linear_combination (conj (β q z) * φ z) * this

end Hyp2
end

/-! ### Part: Hdg -/
section
open Set Topology Filter Function MeasureTheory Complex Metric unitInterval
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Local functions with locally constant differences. -/
structure Fam (S : RS X) where
  V : X → Set X
  f : X → X → ℂ
  oV : ∀ x, IsOpen (V x)
  mV : ∀ x, x ∈ V x
  ovl : ∀ x y b, b ∈ V x → b ∈ V y → ∀ᶠ c in 𝓝 b, f x c - f y c = f x b - f y b
  sm : ∀ x i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∈ V x → ContDiffAt ℝ ∞ (fun y => f x ((S.a i).symm y)) z

namespace Fam
variable (F : Fam S)

/-- The `z`-derivative of the conjugates, as a form. -/
noncomputable def bt (i : X) (z : ℂ) : ℂ := conj (db (fun y => F.f ((S.a i).symm z) ((S.a i).symm y)) z)
/-- The `z`-derivative, as a form. -/
noncomputable def al' (i : X) (z : ℂ) : ℂ := dz (fun y => F.f ((S.a i).symm z) ((S.a i).symm y)) z

lemma rel {x x' i : X} {z : ℂ} (hz : z ∈ (S.a i).target) (h : (S.a i).symm z ∈ F.V x) (h' : (S.a i).symm z ∈ F.V x') :
    ∃ k : ℂ, (fun y => F.f x ((S.a i).symm y)) =ᶠ[𝓝 z] fun y => F.f x' ((S.a i).symm y) + k := by
  refine ⟨F.f x ((S.a i).symm z) - F.f x' ((S.a i).symm z), ?_⟩
  filter_upwards [((S.a i).symm.continuousAt hz).eventually (F.ovl x x' _ h h')] with y hy
  rw [← hy]; ring

lemma bt_eq {x i : X} {z : ℂ} (hz : z ∈ (S.a i).target) (h : (S.a i).symm z ∈ F.V x) : F.bt i z = conj (db (fun y => F.f x ((S.a i).symm y)) z) := by
  obtain ⟨k, hk⟩ := F.rel hz (F.mV ((S.a i).symm z)) h
  rw [bt, db_congr hk, db_add (cd_diff (F.sm x i z hz h)) (differentiableAt_const k), db_const, add_zero]
lemma al'_eq {x i : X} {z : ℂ} (hz : z ∈ (S.a i).target) (h : (S.a i).symm z ∈ F.V x) : F.al' i z = dz (fun y => F.f x ((S.a i).symm y)) z := by
  obtain ⟨k, hk⟩ := F.rel hz (F.mV ((S.a i).symm z)) h
  rw [al', dz_congr hk, dz_add (cd_diff (F.sm x i z hz h)) (differentiableAt_const k)]
  have : dz (fun _ => k) z = 0 := by simp [dz]
  rw [this, add_zero]

lemma near {x i : X} {z : ℂ} (hz : z ∈ (S.a i).target) (h : (S.a i).symm z ∈ F.V x) : ∀ᶠ y in 𝓝 z, y ∈ (S.a i).target ∧ (S.a i).symm y ∈ F.V x := by
  filter_upwards [(S.a i).open_target.mem_nhds hz, ((S.a i).symm.continuousAt hz).eventually ((F.oV x).mem_nhds h)] with y h1 h2 using ⟨h1, h2⟩

lemma chg {x i j : X} {z : ℂ} (hz : z ∈ S.dom i j) : (fun y => F.f x ((S.a i).symm y)) =ᶠ[𝓝 z] fun y => (fun t => F.f x ((S.a j).symm t)) (S.T i j y) := by
  filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy
  simp only [RS.T_symm hy]

lemma bt_form : IsForm S F.bt where
  sm i z hz := by
    refine (cd_conj (cd_db (F.sm ((S.a i).symm z) i z hz (F.mV _)))).congr_of_eventuallyEq ?_
    filter_upwards [F.near hz (F.mV _)] with y hy using F.bt_eq hy.1 hy.2
  tr i j z hz := by
    have tj := (RS.T_mem hz).1
    have hx : (S.a j).symm (S.T i j z) ∈ F.V ((S.a i).symm z) := by rw [RS.T_symm hz]; exact F.mV _
    rw [F.bt_eq tj hx, F.bt_eq hz.1 (F.mV _), db_congr (F.chg hz), db_comp (cd_diff (F.sm _ j _ tj hx)) (RS.T_hol hz), map_mul, conj_conj]

lemma al'_form : IsForm S F.al' where
  sm i z hz := by
    refine (cd_dz (F.sm ((S.a i).symm z) i z hz (F.mV _))).congr_of_eventuallyEq ?_
    filter_upwards [F.near hz (F.mV _)] with y hy using F.al'_eq hy.1 hy.2
  tr i j z hz := by
    have tj := (RS.T_mem hz).1
    have hx : (S.a j).symm (S.T i j z) ∈ F.V ((S.a i).symm z) := by rw [RS.T_symm hz]; exact F.mV _
    rw [F.al'_eq tj hx, F.al'_eq hz.1 (F.mV _), dz_congr (F.chg hz), dz_comp (cd_diff (F.sm _ j _ tj hx)) (RS.T_hol hz)]
end Fam

/-- Integration by parts in the plane. -/
lemma parts {G φ : ℂ → ℂ} (hG : ∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ G z) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun z => G z * db φ z) ∧ ∫ z, G z * db φ z = - ∫ z, db G z * φ z := by
  have sub : ∀ K : ℂ → ℂ, tsupport (fun z => K z * φ z) ⊆ tsupport φ := fun K => closure_mono fun z hz => right_ne_zero_of_mul hz
  have smo : ∀ K ψ : ℂ → ℂ, (∀ z ∈ tsupport φ, ContDiffAt ℝ ∞ K z) → ContDiff ℝ ∞ ψ → (∀ z ∉ tsupport φ, ∀ᶠ y in 𝓝 z, ψ y = 0) → ContDiff ℝ ∞ fun z => K z * ψ z := by
    intro K ψ hK hψ h0
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport φ
    · exact (hK z hz).mul hψ.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [h0 z hz] with y hy; rw [hy, mul_zero]
  have z0 : ∀ z ∉ tsupport φ, ∀ᶠ y in 𝓝 z, φ y = 0 := fun z hz => notMem_tsupport_iff_eventuallyEq.1 hz
  have z1 : ∀ z ∉ tsupport φ, ∀ᶠ y in 𝓝 z, db φ y = 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
    by_contra h; exact hy (db_supp h)
  have sdb : ContDiff ℝ ∞ (db φ) := contDiff_iff_contDiffAt.2 fun z => cd_db hφ.contDiffAt
  have s1 := smo G φ hG hφ z0
  have s2 := smo G (db φ) hG sdb z1
  have s3 := smo (db G) φ (fun z hz => cd_db (hG z hz)) hφ z0
  have c1 : HasCompactSupport fun z => G z * φ z := hc.mul_left
  have c2 : HasCompactSupport fun z => G z * db φ z := HasCompactSupport.mul_left (db_cs hc)
  have c3 : HasCompactSupport fun z => db G z * φ z := hc.mul_left
  have i2 := s2.continuous.integrable_of_hasCompactSupport (μ := volume) c2
  have i3 := s3.continuous.integrable_of_hasCompactSupport (μ := volume) c3
  refine ⟨i2, ?_⟩
  have h := int_db s1 c1
  have e : ∀ z, db (fun z => G z * φ z) z = db G z * φ z + G z * db φ z := fun z => by
    by_cases hz : z ∈ tsupport φ
    · exact db_mul (cd_diff (hG z hz)) (cd_diff hφ.contDiffAt)
    · rw [db_congr (g := fun _ => 0) (by filter_upwards [z0 z hz] with y hy; rw [hy, mul_zero]), db_const, (z0 z hz).self_of_nhds, (z1 z hz).self_of_nhds]; ring
  simp only [e] at h
  rw [integral_add i3 i2] at h
  linear_combination h

end Hyp2
end

/-! ### Part: Hod -/
section
open Set Topology Filter Function MeasureTheory Complex Metric unitInterval
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma Prim.Pl_an (hw : w ∈ Om S) (D : Prim S w) {x y : X} (hy : y ∈ D.V x) : HolAt S (D.Pl x) y := by
  refine (holAt_iff hy.1).2 ?_
  have h1 : AnalyticAt ℂ (D.Q x) (S.a x y) := by
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [isOpen_ball.mem_nhds hy.2] with z hz using (D.der x z hz).differentiableAt
  refine h1.congr ?_
  filter_upwards [(S.a x).open_target.mem_nhds ((S.a x).map_source hy.1)] with z hz
  simp only [Prim.Pl, (S.a x).right_inv hz]

/-- Every family is, up to one global function, antiholomorphic plus holomorphic. -/
theorem hodge1 [T2Space X] [CompactSpace X] [Nonempty X] [Module.Finite ℂ (Om S)] (F : Fam S) : ∃ η ∈ Om S, ∀ D : Prim S η,
    ∃ (U : X → ℂ) (O : X → Set X) (h : X → X → ℂ), (∀ q, IsOpen (O q) ∧ q ∈ O q ∧ O q ⊆ F.V q ∩ D.V q) ∧ (∀ q, ∀ y ∈ O q, HolAt S (h q) y) ∧
      ∀ q, ∀ y ∈ O q, U y + F.f q y - conj (D.Pl q y) = h q y := by
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨g⟩ := met_ex (S := S)
  obtain ⟨μ, hμ⟩ := area g
  haveI := area_finite (S := S) (g := g) hμ
  obtain ⟨η, hη, hp⟩ := proj hμ F.bt_form
  refine ⟨η, hη, fun D => ?_⟩
  have hβ : IsForm S (F.bt + (-1 : ℂ) • η) := F.bt_form.add (hη.1.smul _)
  have N0 : 0 ≤ ∫ x, Nrm g (F.bt + (-1 : ℂ) • η) x ∂μ := integral_nonneg fun x => by rw [Nrm]; positivity
  obtain ⟨u, mu, iu, hu⟩ := weak_sol' hμ (ipl g μ hβ) N0 (fun c s hs => ipl_bd g μ hβ c hs) fun c hc => by
    have h1 := hp _ hc
    change ∫ x, Ipd g _ c.1 x ∂μ = 0
    have e : ∀ x, Ipd g (F.bt + (-1 : ℂ) • η) c.1 x = Ipd g F.bt c.1 x - Ipd g η c.1 x := fun x => by
      simp only [Ipd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_neg, map_one]; ring
    simp only [e]
    rw [integral_sub (cint (Ipd_cont g F.bt_form c.2)) (cint (Ipd_cont g hη.1 c.2)), h1, sub_self]
  have reg : ∀ q, ∃ (h : X → ℂ) (O : Set X), IsOpen O ∧ q ∈ O ∧ (∀ x ∈ O, HolAt S h x) ∧ O ⊆ F.V q ∩ D.V q ∧
      μ {y | y ∈ O ∧ u y + (F.f q y - conj (D.Pl q y)) ≠ h y} = 0 := by
    intro q
    have h1 : ∀ᶠ z in 𝓝 (S.a q q), (S.a q).symm z ∈ F.V q ∩ D.V q :=
      (ev_chart (S := S) (P := fun y => y ∈ F.V q ∩ D.V q) (S.mem q)).1 (((F.oV q).inter (D.oV q)).mem_nhds ⟨F.mV q, D.mV q⟩)
    obtain ⟨R0, hR0, hRs⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and ((S.a q).open_target.mem_nhds ((S.a q).map_source (S.mem q))))
    have hR : 0 < R0 / 2 := by positivity
    have cs : ∀ z ∈ closedBall (S.a q q) (R0 / 2), (S.a q).symm z ∈ F.V q ∩ D.V q ∧ z ∈ (S.a q).target := fun z hz =>
      hRs z (closedBall_subset_ball (by linarith) hz)
    let G : ℂ → ℂ := fun z => F.f q ((S.a q).symm z) - conj (D.Pl q ((S.a q).symm z))
    have pan : ∀ z ∈ closedBall (S.a q q) (R0 / 2), AnalyticAt ℂ (fun z => D.Pl q ((S.a q).symm z)) z := fun z hz =>
      hol_symm (cs z hz).2 (D.Pl_an hη (cs z hz).1.2)
    have psm : ∀ z ∈ closedBall (S.a q q) (R0 / 2), ContDiffAt ℝ ∞ (fun z => D.Pl q ((S.a q).symm z)) z := fun z hz =>
      ((pan z hz).contDiffAt (n := ∞)).restrict_scalars ℝ
    have Gsm : ∀ z ∈ closedBall (S.a q q) (R0 / 2), ContDiffAt ℝ ∞ G z := fun z hz =>
      (F.sm q q z (cs z hz).2 (cs z hz).1.1).sub (cd_conj (psm z hz))
    have Gdb : ∀ z ∈ closedBall (S.a q q) (R0 / 2), db G z = conj ((F.bt + (-1 : ℂ) • η) q z) := fun z hz => by
      have e1 : D.Pl q ∘ (S.a q).symm =ᶠ[𝓝 z] D.Q q := by
        filter_upwards [(S.a q).open_target.mem_nhds (cs z hz).2] with y hy
        simp only [comp_apply, Prim.Pl, (S.a q).right_inv hy]
      have e2 : dz (fun z => D.Pl q ((S.a q).symm z)) z = η q z := by
        rw [dz_hol (pan z hz).differentiableAt, EventuallyEq.deriv_eq (show (fun z => D.Pl q ((S.a q).symm z)) =ᶠ[𝓝 z] D.Q q from e1)]
        have h3 := (cs z hz).1.2.2
        rw [mem_preimage, (S.a q).right_inv (cs z hz).2] at h3
        exact (D.der q z h3).deriv
      have e3 := F.bt_eq (cs z hz).2 (cs z hz).1.1
      have d1 := cd_diff (F.sm q q z (cs z hz).2 (cs z hz).1.1)
      have d2 := cd_diff (psm z hz)
      have e4 : db G z = db (fun y => F.f q ((S.a q).symm y)) z + db (fun y => (-1 : ℂ) * conj (D.Pl q ((S.a q).symm y))) z := by
        rw [← db_add (g := fun y => (-1 : ℂ) * conj (D.Pl q ((S.a q).symm y))) d1 ((differentiableAt_const _).mul (diff_conj d2))]
        congr 1; funext y; simp only [G]; ring
      rw [e4, db_smul _ _ _ (diff_conj d2), db_conj d2, e2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_neg, map_one, e3, conj_conj]
    have ib : IntegrableOn G (ball (S.a q q) (R0 / 2)) :=
      (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun z hz => (Gsm z hz).continuousAt.continuousWithinAt).mono_set ball_subset_closedBall
    have cT : closedBall (S.a q q) (R0 / 2) ⊆ (S.a q).target := fun z hz => (cs z hz).2
    have iub := int_ball hμ iu q cT
    have hw : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball (S.a q q) (R0 / 2) →
        ∫ z, (u ((S.a q).symm z) + G z) * db φ z = 0 := by
      intro φ hφ hc hs
      have hsT : tsupport φ ⊆ (S.a q).target := hs.trans (ball_subset_closedBall.trans cT)
      obtain ⟨i1, e1⟩ := parts (G := G) (fun z hz => Gsm z (ball_subset_closedBall (hs hz))) hφ hc
      have e2 := pair_test hμ (f := u) mu.aestronglyMeasurable q hφ hc hsT
      rw [hu _ (ext1_form hφ hc hsT)] at e2
      have e3 : ∫ z, conj ((F.bt + (-1 : ℂ) • η) q z) * φ z = ∫ z, u ((S.a q).symm z) * db φ z :=
        (ip_test hμ hβ q hφ hc hsT).symm.trans e2
      have i2 : Integrable fun z => u ((S.a q).symm z) * db φ z := by
        have hb : Integrable (fun z => u ((S.a q).symm z) * db φ z) (volume.restrict (ball (S.a q q) (R0 / 2))) := by
          have cd : Continuous (db φ) := db_cont hφ
          obtain ⟨C, hC⟩ := cd.bounded_above_of_compact_support (db_cs hc)
          exact iub.mul_bdd (c := C) cd.aestronglyMeasurable (Eventually.of_forall hC)
        refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 hb
        exact hs (db_supp (right_ne_zero_of_mul hz))
      simp only [add_mul]
      rw [integral_add i2 i1, ← e3, e1, ← sub_eq_add_neg, sub_eq_zero]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ tsupport φ
      · simp only [Gdb z (ball_subset_closedBall (hs hz))]
      · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    obtain ⟨h, O, hO, hqO, hh, hOs, he⟩ := loc_reg hμ (f := fun y => u y + (F.f q y - conj (D.Pl q y))) q hR (ball_subset_closedBall.trans cT)
      (iub.add ib) hw
    refine ⟨h, O, hO, hqO, hh, fun x hx => ?_, he⟩
    have h2 := (cs _ (ball_subset_closedBall (hOs hx).2)).1
    rwa [(S.a q).left_inv (hOs hx).1] at h2
  choose h O hO hqO hh hOs he using reg
  refine ⟨fun y => h y y - F.f y y + conj (D.Pl y y), O, h, fun q => ⟨hO q, hqO q, hOs q⟩, hh, fun q y hy => ?_⟩
  have hk : ∀ᶠ c in 𝓝 y, (F.f q c - conj (D.Pl q c)) - (F.f y c - conj (D.Pl y c)) = (F.f q y - conj (D.Pl q y)) - (F.f y y - conj (D.Pl y y)) := by
    filter_upwards [F.ovl q y y (hOs q hy).1 (F.mV y), D.ovl hη (hOs q hy).2 (D.mV y)] with c h1 h2
    have h3 := congrArg conj h2
    simp only [map_sub] at h3
    linear_combination h1 - h3
  have := eq_of_ae hμ (f := h q) (h := fun c => h y c + ((F.f q y - conj (D.Pl q y)) - (F.f y y - conj (D.Pl y y)))) (x := y)
    (inter_mem (((hO q).inter (hO y)).mem_nhds ⟨hy, hqO y⟩) hk) (hh q y hy).cont ((hh y y (hqO y)).cont.add continuousAt_const) (by
      refine measure_mono_null ?_ (measure_union_null (he q) (he y))
      rintro c ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have h3 : (F.f q c - conj (D.Pl q c)) - (F.f y c - conj (D.Pl y c)) = (F.f q y - conj (D.Pl q y)) - (F.f y y - conj (D.Pl y y)) := h3
      by_cases h5 : u c + (F.f q c - conj (D.Pl q c)) = h q c
      · refine Or.inr ⟨h2, fun h6 => h4 ?_⟩
        rw [← h3, ← h5, ← h6]; ring
      · exact Or.inl ⟨h1, h5⟩)
  rw [this]; ring

/-- **Every cocycle is the real part of the periods of a holomorphic form**, up to a coboundary. -/
theorem per_surj [T2Space X] [CompactSpace X] [Nonempty X] [Module.Finite ℂ (Om S)] : Surjective (Pmap S) := by
  intro φ
  obtain ⟨u, hu, rfl⟩ := coc_ex φ
  obtain ⟨P, hP⟩ := pot_ex hu S
  obtain ⟨m, hm⟩ := P.smooth
  let F : Fam S := ⟨P.V, fun x y => ((P.k x y - m y : ℝ) : ℂ), P.oV, P.mV, fun x y b hx hy => by
    filter_upwards [P.ovl x y b hx hy] with c hc
    rw [← ofReal_sub, ← ofReal_sub, ofReal_inj]; linarith, fun x i z hz hx => hm x i z hz hx⟩
  obtain ⟨η, hη, H⟩ := hodge1 F
  obtain ⟨D⟩ := prim_loc hη
  obtain ⟨U, O, h, hO, hh, hU⟩ := H D
  let G : Fam S := ⟨O, h, fun q => (hO q).1, fun q => (hO q).2.1, fun x y b hx hy => by
    filter_upwards [F.ovl x y b ((hO x).2.2 hx).1 ((hO y).2.2 hy).1, D.ovl hη ((hO x).2.2 hx).2 ((hO y).2.2 hy).2, (hO x).1.mem_nhds hx, (hO y).1.mem_nhds hy] with c h1 h2 h3 h4
    have h5 := congrArg conj h2
    simp only [map_sub] at h5
    rw [← hU x c h3, ← hU y c h4, ← hU x b hx, ← hU y b hy]
    linear_combination h1 - h5, fun x i z hz hx => ((hol_symm hz (hh x _ hx)).contDiffAt (n := ∞)).restrict_scalars ℝ⟩
  have Gd : ∀ x i z, z ∈ (S.a i).target → (S.a i).symm z ∈ O x → G.al' i z = deriv (fun y => h x ((S.a i).symm y)) z := fun x i z hz hx => by
    rw [G.al'_eq hz (x := x) hx]; exact dz_hol (hol_symm hz (hh x _ hx)).differentiableAt
  obtain ⟨ζ, hζ, hζe⟩ := trunc G.al'_form fun i z hz => by
    have h1 := (hol_symm hz (hh _ _ (hO ((S.a i).symm z)).2.1)).deriv.differentiableAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [G.near hz (G.mV _)] with y hy using Gd _ i y hy.1 hy.2
  let w : Om S := ⟨η + ζ, (Om S).add_mem hη hζ⟩
  refine ⟨w, ?_⟩
  set Dw : Prim S w.1 := (prim_loc w.2).some with hDw
  have hv : Coc (u - rp w) := fun x => by have h1 := hu x; have h2 := rp_coc w x; simp only [Pi.sub_apply]; linarith
  let E : X → ℝ := fun y => m y - (U y).re
  have key : ∀ x, ∃ V ∈ 𝓝 x, ∀ γ : C(I, X), (∀ t, γ t ∈ V) → (u - rp w) (ed γ) = E (γ 1) - E (γ 0) := fun x => by
    have hz := (S.a x).map_source (S.mem x)
    have e0 : ∀ᶠ z in 𝓝 (S.a x x), z ∈ (S.a x).target ∧ (S.a x).symm z ∈ O x ∧ z ∈ ball (S.a x x) (D.r x) ∧ z ∈ ball (S.a x x) (Dw.r x) := by
      filter_upwards [G.near (x := x) hz (by rw [(S.a x).left_inv (S.mem x)]; exact G.mV x), ball_mem_nhds _ (D.hr x), ball_mem_nhds _ (Dw.hr x)] with z h1 h2 h3
        using ⟨h1.1, h1.2, h2, h3⟩
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 e0
    let d : ℂ → ℂ := fun z => Dw.Q x z - (D.Q x z + h x ((S.a x).symm z))
    have hd : ∀ z ∈ ball (S.a x x) r, HasDerivAt d 0 z := fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hb z hz
      have h5 := (hol_symm h1 (hh x _ h2)).differentiableAt.hasDerivAt
      rw [← Gd x x z h1 h2, ← hζe x z h1] at h5
      have h6 := (Dw.der x z h4).sub ((D.der x z h3).add h5)
      have h7 : w.1 x z - (η x z + ζ x z) = 0 := sub_self _
      rwa [h7] at h6
    have hconst : ∀ z ∈ ball (S.a x x) r, d z = d (S.a x x) := fun z hz => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ r).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hz (mem_ball_self hr)
    refine ⟨(S.a x).source ∩ S.a x ⁻¹' ball (S.a x x) r, ((S.a x).isOpen_inter_preimage isOpen_ball).mem_nhds ⟨S.mem x, mem_ball_self hr⟩, fun γ hγ => ?_⟩
    have hOγ : ∀ t, γ t ∈ O x := fun t => by have := (hb _ (hγ t).2).2.1; rwa [(S.a x).left_inv (hγ t).1] at this
    have h1 := hP x γ fun t => ((hO x).2.2 (hOγ t)).1
    have h2 : per Dw w.2 (ed γ) = Dw.Pl x (γ 1) - Dw.Pl x (γ 0) := by
      have h3 := IsPrim.loc (D := Dw) w.2 γ.continuous (x := x) fun t => ⟨(hγ t).1, (hb _ (hγ t).2).2.2.2⟩
      have h4 := per_eq Dw w.2 (ed γ) (f := (fun a => Dw.Pl x (γ a)) ∘ tht) (h3.comp tht_cont)
      rw [h4, comp_apply, comp_apply, tht0, tht1]
    have h3 : ∀ t, (Dw.Pl x (γ t)).re = P.k x (γ t) - E (γ t) + (d (S.a x x)).re := fun t => by
      have h4 := hconst _ (hγ t).2
      simp only [d, (S.a x).left_inv (hγ t).1] at h4
      have h5 := congrArg re (hU x _ (hOγ t))
      have h6 := congrArg re h4
      simp only [F, add_re, sub_re, conj_re, ofReal_re, Prim.Pl] at h5 h6 ⊢
      simp only [d, E, sub_re, add_re]; linarith
    have h4 : rp w (ed γ) = (Dw.Pl x (γ 1) - Dw.Pl x (γ 0)).re := by rw [← h2]; rfl
    rw [Pi.sub_apply, h1, h4, sub_re, h3, h3]; ring
  have hz := fnl_cob hv (fun p => E (mp p default)) fun x => by
    obtain ⟨γ, h1, h2, h3⟩ := ed_surj x
    have h4 := coc_glob hv E key γ
    rw [← h1] at h4
    rw [h4, ← h2, ← h3]; rfl
  have hr : Coc ((u - rp w) + rp w) := by rw [sub_add_cancel]; exact hu
  have h5 := fnl_add hv (rp_coc w) hr
  rw [hz, zero_add] at h5
  have h6 : ∀ v (hv' : Coc v), v = u → fnl v hv' = fnl u hu := by rintro v hv' rfl; rfl
  rw [h6 _ hr (sub_add_cancel _ _)] at h5
  change (fnl (rp w) (rp_coc w)).hom = _
  rw [h5]

/-- The first Betti number is twice the number of holomorphic forms. -/
theorem betti [T2Space X] [CompactSpace X] [ConnectedSpace X] (S : RS X) {n : ℕ} (h : Module.rank ℚ (H1q X) = n) :
    Module.Finite ℂ (Om S) ∧ 2 * Module.finrank ℂ (Om S) = n := by
  obtain ⟨h1, h2⟩ := om_dim S h
  haveI := h1
  haveI : Module.Finite ℚ (H1q X) := Module.finite_of_rank_eq_nat h
  haveI : Module.Finite ℝ (Om S) := Module.Finite.trans ℂ _
  refine ⟨h1, le_antisymm h2 ?_⟩
  have h3 := LinearMap.finrank_le_finrank_of_surjective (per_surj (S := S))
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one, finrank_real_of_complex, Module.finrank_eq_of_rank_eq h] at h3
  exact h3

/-- Without holomorphic forms the first homology vanishes. -/
theorem h1_zero [T2Space X] [CompactSpace X] [ConnectedSpace X] (S : RS X) (h : ∀ w ∈ Om S, w = 0) : Module.rank ℚ (H1q X) = 0 := by
  haveI : Subsingleton (Om S) := ⟨fun a b => Subtype.ext (by rw [h _ a.2, h _ b.2])⟩
  have hs := per_surj (S := S)
  rw [rank_zero_iff_forall_zero]
  intro c
  refine (Module.forall_dual_apply_eq_zero_iff ℚ c).1 fun l => ?_
  obtain ⟨w, hw⟩ := hs ((Algebra.linearMap ℚ ℝ).comp l)
  have h0 : w = 0 := Subsingleton.elim _ _
  rw [h0, map_zero] at hw
  have := LinearMap.congr_fun hw c
  simpa using this.symm

end Hyp2
end

/-! ### Part: Sph (shared (1)) -/
section
open Set Topology Filter Function Complex
open scoped ContDiff
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma HolAt.const (c : ℂ) (x : X) : HolAt S (fun _ => c) x := analyticAt_const
lemma HolAt.mul {f h : X → ℂ} {x : X} (hf : HolAt S f x) (hh : HolAt S h x) : HolAt S (fun y => f y * h y) x := AnalyticAt.mul hf hh
lemma HolAt.sub {f h : X → ℂ} {x : X} (hf : HolAt S f x) (hh : HolAt S h x) : HolAt S (fun y => f y - h y) x := AnalyticAt.sub hf hh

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




open Classical in

end







end Hyp2
end

/-! ### Part: Lev -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma om_an {w : X → ℂ → ℂ} (hw : w ∈ Om S) {i : X} {z : ℂ} (hz : z ∈ (S.a i).target) : AnalyticAt ℂ (w i) z :=
  analyticAt_iff_eventually_differentiableAt.2 (by filter_upwards [(S.a i).open_target.mem_nhds hz] with y hy using hw.2.1 i y hy)

lemma om_zero {w : X → ℂ → ℂ} (hw : w ∈ Om S) (h : ∀ x, w x (S.a x x) = 0) : w = 0 := by
  funext i z
  by_cases hz : z ∈ (S.a i).target
  · rw [hw.1.tr i _ z ⟨hz, S.mem ((S.a i).symm z)⟩]
    have : S.T i ((S.a i).symm z) z = S.a ((S.a i).symm z) ((S.a i).symm z) := rfl
    rw [this, h, zero_mul]; rfl
  · exact hw.2.2 i z hz

lemma nb (S : RS X) (p : X) : (𝓝[≠] p).NeBot := by
  by_contra hb
  rw [not_neBot] at hb
  have h5 : ∀ᶠ z in 𝓝[≠] (S.a p p), False := (ev_chart' (S := S) (P := fun _ => False) p).1 (by rw [hb]; exact eventually_bot)
  exact h5.exists.choose_spec

/-- The order of vanishing of a nonzero form is finite at every point. -/
lemma om_ord [T2Space X] [ConnectedSpace X] {w : X → ℂ → ℂ} (hw : w ∈ Om S) (h0 : w ≠ 0) (p : X) :
    ∃ (m : ℕ) (v : ℂ → ℂ), AnalyticAt ℂ v (S.a p p) ∧ v (S.a p p) ≠ 0 ∧ ∀ᶠ z in 𝓝 (S.a p p), w p z = (z - S.a p p) ^ m * v z := by
  have rel : ∀ v, ∀ᶠ z in 𝓝 (S.a v v), (w v z = 0 ↔ w ((S.a v).symm z) (S.a ((S.a v).symm z) ((S.a v).symm z)) = 0) := fun v => by
    filter_upwards [(S.a v).open_target.mem_nhds ((S.a v).map_source (S.mem v))] with z hz
    have hd : z ∈ S.dom v ((S.a v).symm z) := ⟨hz, S.mem _⟩
    rw [hw.1.tr v _ z hd]; simp only [mul_eq_zero, RS.T_ne hd, or_false]; rfl
  have han := fun v => om_an hw ((S.a v).map_source (S.mem v))
  have hd := (dich (fun x => w x (S.a x x) = 0) fun v => by
    rcases (han v).eventually_eq_zero_or_eventually_ne_zero with h | h
    · left; rw [ev_chart' (S := S)]; filter_upwards [nhdsWithin_le_nhds h, nhdsWithin_le_nhds (rel v)] with z h2 h3 using h3.1 h2
    · right; rw [ev_chart' (S := S)]; filter_upwards [h, nhdsWithin_le_nhds (rel v)] with z h2 h3 using fun h4 => h2 (h3.2 h4)).resolve_left fun hall => h0 (om_zero hw fun x => by
      have h1 := (ev_chart' (S := S) x).1 (hall x)
      have h2 : ∀ᶠ z in 𝓝[≠] (S.a x x), w x z = 0 := by filter_upwards [h1, nhdsWithin_le_nhds (rel x)] with z h3 h4 using h4.2 h3
      exact (((han x).frequently_zero_iff_eventually_zero).1 h2.frequently).self_of_nhds)
  have ht : analyticOrderAt (w p) (S.a p p) ≠ ⊤ := fun h => by
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨z, h1, h2, h3⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (((rel p).filter_mono nhdsWithin_le_nhds).and ((ev_chart' (S := S) p).1 (hd p)))).exists
    exact h3 (h2.1 h1)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
  obtain ⟨v, h1, h2, h3⟩ := ((han p).analyticOrderAt_eq_natCast).1 hm.symm
  exact ⟨m, v, h1, h2, by simpa [smul_eq_mul] using h3⟩

/-- Some form vanishes twice at some point, in genus two. -/
lemma wst [T2Space X] [CompactSpace X] [ConnectedSpace X] (hd : Module.finrank ℂ (Om S) = 2) :
    ∃ p, ∃ w ∈ Om S, w ≠ 0 ∧ w p (S.a p p) = 0 ∧ deriv (w p) (S.a p p) = 0 := by
  by_contra! hcon
  haveI : Module.Finite ℂ (Om S) := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq ℂ (Om S) hd
  let w : Fin 2 → X → ℂ → ℂ := fun i => (b i).1
  have hw : ∀ i, w i ∈ Om S := fun i => (b i).2
  have li : ∀ s t : ℂ, s • w 0 + t • w 1 = 0 → s = 0 ∧ t = 0 := fun s t h => by
    have h1 := Fintype.linearIndependent_iff.1 b.linearIndependent ![s, t] (by rw [Fin.sum_univ_two]; exact Subtype.ext h)
    exact ⟨h1 0, h1 1⟩
  let Wr : X → ℂ → ℂ := fun i z => w 0 i z * deriv (w 1 i) z - w 1 i z * deriv (w 0 i) z
  have an := fun k i z (hz : z ∈ (S.a i).target) => om_an (hw k) hz
  have Wne : ∀ x, Wr x (S.a x x) ≠ 0 := fun x h => by
    have hz := (S.a x).map_source (S.mem x)
    have test : ∀ s t : ℂ, s * w 0 x (S.a x x) + t * w 1 x (S.a x x) = 0 → s * deriv (w 0 x) (S.a x x) + t * deriv (w 1 x) (S.a x x) = 0 → s = 0 ∧ t = 0 := fun s t h1 h2 => by
      refine li s t ?_
      by_contra h3
      refine hcon x _ ((Om S).add_mem ((Om S).smul_mem s (hw 0)) ((Om S).smul_mem t (hw 1))) h3 h1 ?_
      have e : (s • w 0 + t • w 1) x = fun z => s * w 0 x z + t * w 1 x z := rfl
      rw [e, deriv_fun_add ((an 0 x _ hz).differentiableAt.const_mul s) ((an 1 x _ hz).differentiableAt.const_mul t), deriv_const_mul _ (an 0 x _ hz).differentiableAt,
        deriv_const_mul _ (an 1 x _ hz).differentiableAt]
      exact h2
    simp only [Wr] at h
    have t1 := test (w 1 x (S.a x x)) (- w 0 x (S.a x x)) (by ring) (by linear_combination -h)
    have t2 := test (deriv (w 1 x) (S.a x x)) (- deriv (w 0 x) (S.a x x)) (by linear_combination h) (by ring)
    have t3 := test 1 0 (by rw [neg_eq_zero.1 t1.2]; ring) (by rw [neg_eq_zero.1 t2.2]; ring)
    exact one_ne_zero t3.1
  have Wtr : ∀ i j z, z ∈ S.dom i j → Wr i z = Wr j (S.T i j z) * deriv (S.T i j) z ^ 3 := fun i j z hz => by
    have tj := (RS.T_mem hz).1
    have e : ∀ k, deriv (w k i) z = deriv (w k j) (S.T i j z) * deriv (S.T i j) z * deriv (S.T i j) z + w k j (S.T i j z) * deriv (deriv (S.T i j)) z := fun k => by
      have h1 : w k i =ᶠ[𝓝 z] fun y => w k j (S.T i j y) * deriv (S.T i j) y := by
        filter_upwards [(RS.dom_open i j).mem_nhds hz] with y hy using (hw k).1.tr i j y hy
      rw [h1.deriv_eq]
      exact (((an k j _ tj).differentiableAt.hasDerivAt.comp z (RS.T_hol hz).hasDerivAt).fun_mul (RS.T_hol' hz).hasDerivAt).deriv
    simp only [Wr]
    rw [e, e, (hw 0).1.tr i j z hz, (hw 1).1.tr i j z hz]; ring
  obtain ⟨q⟩ : Nonempty X := inferInstance
  obtain ⟨s, t, hst, hz⟩ : ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s * w 0 q (S.a q q) + t * w 1 q (S.a q q) = 0 := by
    by_cases h : w 0 q (S.a q q) = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h]; ring⟩
    · exact ⟨w 1 q (S.a q q), - w 0 q (S.a q q), Or.inr (neg_ne_zero.2 h), by ring⟩
  let v := s • w 0 + t • w 1
  have hv : v ∈ Om S := (Om S).add_mem ((Om S).smul_mem s (hw 0)) ((Om S).smul_mem t (hw 1))
  let f : X → ℂ := fun x => v x (S.a x x) ^ 3 / Wr x (S.a x x)
  have hf : ∀ x, HolAt S f x := fun x => by
    have hx := (S.a x).map_source (S.mem x)
    have h1 : AnalyticAt ℂ (fun z => v x z ^ 3 / Wr x z) (S.a x x) :=
      ((om_an hv hx).pow 3).div (((an 0 x _ hx).mul (an 1 x _ hx).deriv).sub ((an 1 x _ hx).mul (an 0 x _ hx).deriv)) (Wne x)
    refine h1.congr ?_
    filter_upwards [(S.a x).open_target.mem_nhds hx] with z hz
    have hd : z ∈ S.dom x ((S.a x).symm z) := ⟨hz, S.mem _⟩
    have h2 : S.T x ((S.a x).symm z) z = S.a ((S.a x).symm z) ((S.a x).symm z) := rfl
    have h3 := RS.T_ne hd
    simp only [f]
    rw [Wtr _ _ _ hd, hv.1.tr _ _ _ hd, h2, mul_pow, mul_div_mul_right _ _ (pow_ne_zero 3 h3)]
  have hq : f q = 0 := by
    have : v q (S.a q q) = 0 := hz
    simp only [f, this]; simp
  have hv0 : v = 0 := om_zero hv fun x => by
    have h1 := hol_const hf x q
    rw [hq] at h1
    simpa [f, Wne x] using h1
  have := li s t hv0
  rcases hst with h | h
  · exact h this.1
  · exact h this.2

end Hyp2
end

/-! ### Part: Gap -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- The function has a pole of order at most `n` at `p`, and `a` is the coefficient of order `n`. -/
def Lv (S : RS X) (p : X) (F : X → ℂ) (n : ℕ) (a : ℂ) : Prop :=
  ∃ u : ℂ → ℂ, AnalyticAt ℂ u (S.a p p) ∧ u (S.a p p) = a ∧ ∀ᶠ z in 𝓝[≠] (S.a p p), F ((S.a p).symm z) * (z - S.a p p) ^ n = u z

namespace Lv
variable {p : X} {F G : X → ℂ} {n m : ℕ} {a b : ℂ}

lemma mul (h : Lv S p F n a) (h' : Lv S p G m b) : Lv S p (fun x => F x * G x) (n + m) (a * b) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  obtain ⟨v, k1, k2, k3⟩ := h'
  refine ⟨fun z => u z * v z, h1.mul k1, by simp only [h2, k2], ?_⟩
  filter_upwards [h3, k3] with z e1 e2
  rw [← e1, ← e2]; ring
lemma add (h : Lv S p F n a) (h' : Lv S p G n b) : Lv S p (fun x => F x + G x) n (a + b) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  obtain ⟨v, k1, k2, k3⟩ := h'
  refine ⟨fun z => u z + v z, h1.add k1, by simp only [h2, k2], ?_⟩
  filter_upwards [h3, k3] with z e1 e2
  rw [← e1, ← e2]; ring
lemma const (S : RS X) (p : X) (c : ℂ) : Lv S p (fun _ => c) 0 c := ⟨fun _ => c, analyticAt_const, rfl, Eventually.of_forall fun z => by simp⟩
lemma smul (c : ℂ) (h : Lv S p F n a) : Lv S p (fun x => c * F x) n (c * a) := by simpa using (const S p c).mul h
lemma pow (h : Lv S p F n a) (k : ℕ) : Lv S p (fun x => F x ^ k) (k * n) (a ^ k) := by
  induction k with
  | zero => simpa using const S p 1
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h
lemma up (h : Lv S p F n a) : Lv S p F (n + 1) 0 := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨fun z => u z * (z - S.a p p), h1.mul (by fun_prop), by simp, ?_⟩
  filter_upwards [h3] with z e1; rw [← e1]; ring
lemma ups (h : Lv S p F n a) (k : ℕ) (hk : n < k) : Lv S p F k 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact h.up
  | succ k _ ih => exact ih.up
lemma down (h : Lv S p F (n + 1) 0) : ∃ a, Lv S p F n a := by
  obtain ⟨u, h1, h2, h3⟩ := h
  have h4 : AnalyticAt ℂ (dslope u (S.a p p)) (S.a p p) := by obtain ⟨q, hq⟩ := h1; exact hq.has_fpower_series_dslope_fslope.analyticAt
  refine ⟨_, dslope u (S.a p p), h4, rfl, ?_⟩
  filter_upwards [h3, self_mem_nhdsWithin] with z e1 e2
  have h5 : z - S.a p p ≠ 0 := sub_ne_zero.2 e2
  rw [dslope_of_ne _ e2, slope_def_field, h2, sub_zero, ← e1, eq_div_iff h5]; ring
end Lv

/-- A function without pole is constant. -/
lemma lv_const [T2Space X] [CompactSpace X] [ConnectedSpace X] {p : X} {F : X → ℂ} (hF : ∀ x, x ≠ p → HolAt S F x) {a : ℂ} (h : Lv S p F 0 a) : ∀ x, x ≠ p → F x = a := by
  classical
  obtain ⟨u, h1, h2, h3⟩ := h
  have h4 : HolAt S (fun y => u (S.a p y)) p := holAt_of_chart (S.mem p) h1
  have h5 : ∀ᶠ y in 𝓝 p, y ≠ p → F y = u (S.a p y) := by
    refine eventually_nhdsWithin_iff.1 ((ev_chart' (S := S) p).2 ?_)
    filter_upwards [h3, nhdsWithin_le_nhds ((S.a p).open_target.mem_nhds ((S.a p).map_source (S.mem p)))] with z e1 e2
    rw [(S.a p).right_inv e2, ← e1, pow_zero, mul_one]
  have h6 : ∀ x, HolAt S (update F p (u (S.a p p))) x := fun x => by
    by_cases hx : x = p
    · rw [hx]; exact glue_hol h4 h5
    · exact upd_far _ hx (hF x hx)
  intro x hx
  have := hol_const h6 x p
  rwa [update_of_ne hx, update_self, h2] at this

/-- **Gaps**: the residue theorem excludes some pole orders. -/
lemma gap [T2Space X] [CompactSpace X] {p : X} {F : X → ℂ} (hF : ∀ x, x ≠ p → HolAt S F x) {w : X → ℂ → ℂ} (hw : w ∈ Om S) {m : ℕ} {v : ℂ → ℂ}
    (h1 : AnalyticAt ℂ v (S.a p p)) (h2 : v (S.a p p) ≠ 0) (h3 : ∀ᶠ z in 𝓝 (S.a p p), w p z = (z - S.a p p) ^ m * v z) {a : ℂ} (h : Lv S p F (m + 1) a) : a = 0 := by
  classical
  obtain ⟨u, k1, k2, k3⟩ := h
  have cu : ∀ x, ∃ K : Cut S x, True := fun x => by obtain ⟨K, -⟩ := cut_ex S x (univ_mem); exact ⟨K, trivial⟩
  choose K _ using cu
  have h5 : AnalyticAt ℂ (fun z => u z * v z) (S.a p p) := k1.mul h1
  have h4 : AnalyticAt ℂ (dslope (fun z => u z * v z) (S.a p p)) (S.a p p) := by obtain ⟨q, hq⟩ := h5; exact hq.has_fpower_series_dslope_fslope.analyticAt
  have key := resid {p} K (fun q hq z _ hz => by rw [Finset.mem_singleton] at hq hz; rw [hz, hq]) (fun x z => (a * v (S.a p p)) * ep S x 0 z)
    (fun x z hz => analyticAt_const.mul (ep_pun x 0 z hz)) (fun i z => F ((S.a i).symm z) * w i z)
    (fun i j z hz _ => by rw [RS.T_symm hz, hw.1.tr i j z hz]; ring)
    (fun i z hz hp => ((hol_symm hz (hF _ (by simpa using hp))).mul (om_an hw hz)).differentiableAt) (fun q hq => by
      rw [Finset.mem_singleton] at hq; subst hq
      refine ⟨_, h4, ?_⟩
      have h6 := eventually_nhdsWithin_iff.1 k3
      filter_upwards [h3, h6] with z e1 e2 e3
      have h7 : z - S.a q q ≠ 0 := sub_ne_zero.2 e3
      rw [dslope_of_ne _ e3, slope_def_field, ← e2 e3, e1, k2, ep]
      field_simp; ring)
  rw [Finset.sum_singleton] at key
  have e : (fun z => al (K p) (fun z => (a * v (S.a p p)) * ep S p 0 z) z) = fun z => (a * v (S.a p p)) * al (K p) (ep S p 0) z := by funext z; simp only [al]; ring
  rw [e, integral_const_mul, al_simple] at key
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simpa [h2, this] using key

end Hyp2
end

/-! ### Part: Prin -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma HolAt.pow {f : X → ℂ} {x : X} (hf : HolAt S f x) (n : ℕ) : HolAt S (fun y => f y ^ n) x := AnalyticAt.pow hf n
lemma HolAt.add {f h : X → ℂ} {x : X} (hf : HolAt S f x) (hh : HolAt S h x) : HolAt S (fun y => f y + h y) x := AnalyticAt.add hf hh

/-- Functions with one pole and a given principal part. -/
lemma prin [T2Space X] [CompactSpace X] (K : ∀ x, Cut S x) (p : X) (r : ℕ) (j : ℕ → ℂ)
    (h0 : ∀ w ∈ Om S, ∑ k ∈ Finset.range r, j k * pr (K p) (ep S p k) w = 0) :
    ∃ F : X → ℂ, (∀ x, x ≠ p → HolAt S F x) ∧ ∀ n < r, (∀ k, n < k → k < r → j k = 0) → Lv S p F (n + 1) (j n) := by
  obtain ⟨F, h1, h2⟩ := mit {p} K (fun x z => ∑ k ∈ Finset.range r, j k * ep S x k z) (fun x => pun_sum _ x j (fun k => ep S x k) fun k => ep_pun x k)
    fun w hw => by rw [Finset.sum_singleton, pr_sum _ (K p) j (fun k => ep S p k) (fun k => ep_pun p k) hw.1]; exact h0 w hw
  refine ⟨F, fun x hx => h1 x (by simpa using hx), fun n hn hj => ?_⟩
  obtain ⟨h, k1, k2⟩ := h2 p (by simp)
  refine ⟨fun z => ∑ k ∈ Finset.range r, (if k ≤ n then j k * (z - S.a p p) ^ (n - k) else 0) + h z * (z - S.a p p) ^ (n + 1), ?_, ?_, ?_⟩
  · refine (Finset.analyticAt_fun_sum _ fun k _ => ?_).add (k1.mul (by fun_prop))
    split_ifs
    · fun_prop
    · exact analyticAt_const
  · simp only [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
    rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hk
      split_ifs with h3
      · rw [zero_pow (by omega), mul_zero]
      · rfl
    · intro h3; exact absurd (Finset.mem_range.2 hn) h3
  · have h3 := (ev_chart' (S := S) (P := fun y => F y = ∑ k ∈ Finset.range r, j k * ep S p k (S.a p y) + h (S.a p y)) p).1 (eventually_nhdsWithin_iff.2 k2)
    filter_upwards [h3, nhdsWithin_le_nhds ((S.a p).open_target.mem_nhds ((S.a p).map_source (S.mem p))), self_mem_nhdsWithin] with z e1 e2 e3
    have h7 : z - S.a p p ≠ 0 := sub_ne_zero.2 e3
    rw [(S.a p).right_inv e2] at e1
    rw [e1, add_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    split_ifs with h4
    · rw [ep, mul_assoc]; congr 1
      rw [inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h7), ← pow_add]; congr 1; omega
    · rw [hj k (by omega) (Finset.mem_range.1 hk)]; ring

/-- Forms vanishing to high order do not see a principal part. -/
lemma pr_zero {p : X} (K : Cut S p) {w : X → ℂ → ℂ} (hw : w ∈ Om S) {k : ℕ} {v : ℂ → ℂ} (h1 : AnalyticAt ℂ v (S.a p p))
    (h3 : ∀ᶠ z in 𝓝 (S.a p p), w p z = (z - S.a p p) ^ (k + 1) * v z) : pr K (ep S p k) w = 0 := by
  classical
  let G : ℂ → ℂ := fun z => if z = S.a p p then v z else ep S p k z * w p z
  have hG : ∀ z ∈ (S.a p).target, AnalyticAt ℂ G z := fun z hz => by
    by_cases h : z = S.a p p
    · rw [h]
      refine h1.congr ?_
      filter_upwards [h3] with y hy
      simp only [G]; split_ifs with h4
      · rfl
      · have h7 : y - S.a p p ≠ 0 := sub_ne_zero.2 h4
        rw [hy, ep]; field_simp
    · refine ((ep_pun p k z h).mul (om_an hw hz)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with y hy
      simp only [G, if_neg hy, Pi.mul_apply]
  have h4 := (parts (G := G) (φ := K.χ) (fun z hz => ((hG z (K.sub hz)).contDiffAt (n := ∞)).restrict_scalars ℝ) K.sm K.cs).2
  have h5 : ∫ z, db G z * K.χ z = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun z => by
    by_cases hz : z ∈ tsupport K.χ
    · simp only [db_hol (hG z (K.sub hz)).differentiableAt, zero_mul, Pi.zero_apply]
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, Pi.zero_apply])
  rw [h5, neg_zero] at h4
  rw [pr, ← h4]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases h : z = S.a p p
  · have h8 : db K.χ z = 0 := by rw [db_congr (g := fun _ => 1) (by rw [h]; exact K.one), db_const]
    simp only [al, h8]; ring
  · simp only [al, G, if_neg h]; ring

end Hyp2
end

/-! ### Part: Xyf -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- **The two functions** on a surface of genus two. -/
theorem xy_ex [T2Space X] [CompactSpace X] [ConnectedSpace X] (hd : Module.finrank ℂ (Om S) = 2) :
    ∃ (p : X) (x y : X → ℂ), (∀ q, q ≠ p → HolAt S x q) ∧ (∀ q, q ≠ p → HolAt S y q) ∧ Lv S p x 2 1 ∧ Lv S p y 5 1 ∧
      (∀ F : X → ℂ, (∀ q, q ≠ p → HolAt S F q) → ∀ a, Lv S p F 1 a → a = 0) ∧ ∀ F : X → ℂ, (∀ q, q ≠ p → HolAt S F q) → ∀ a, Lv S p F 3 a → a = 0 := by
  haveI : Module.Finite ℂ (Om S) := Module.finite_of_finrank_pos (by omega)
  obtain ⟨p, w, hw, hw0, hp0, hp1⟩ := wst hd
  obtain ⟨m, v, v1, v2, v3⟩ := om_ord hw hw0 p
  have hm : 2 ≤ m := by
    by_contra hm
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · have := v3.self_of_nhds; rw [hp0] at this; simp at this; exact v2 this.symm
    · have h1 : w p =ᶠ[𝓝 (S.a p p)] fun z => (z - S.a p p) * v z := by filter_upwards [v3] with z hz; rw [hz, pow_one]
      rw [h1.deriv_eq, (((hasDerivAt_id' _).sub_const (S.a p p)).fun_mul v1.differentiableAt.hasDerivAt).deriv] at hp1
      simp at hp1; exact v2 hp1
  have cu : ∀ x, ∃ K : Cut S x, True := fun x => by obtain ⟨K, -⟩ := cut_ex S x (univ_mem); exact ⟨K, trivial⟩
  choose K _ using cu
  have gap1 : ∀ F : X → ℂ, (∀ q, q ≠ p → HolAt S F q) → ∀ a, Lv S p F 1 a → a = 0 := fun F hF a h => by
    have h1 := h.pow (m + 1)
    rw [mul_one] at h1
    exact pow_eq_zero_iff (Nat.succ_ne_zero m) |>.1 (gap (F := fun x => F x ^ (m + 1)) (fun q hq => AnalyticAt.pow (hF q hq) _) hw v1 v2 v3 h1)
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have tau_ex : ∀ k : ℕ, ∃ t : Om S →ₗ[ℂ] ℂ, ∀ w, t w = pr (K p) (ep S p k) w.1 := fun k => by
    obtain ⟨l, hl⟩ := formL (S := S) (al_cont (K p) (ep_pun p k)) (al_cs _) ((al_sub _).trans (K p).sub)
    exact ⟨l.comp (Submodule.inclusion (show Om S ≤ FormSp S from fun w hw => hw.1)), fun w => hl _⟩
  choose τ hτ using tau_ex
  let T : ∀ r, (Fin r → ℂ) →ₗ[ℂ] (Om S →ₗ[ℂ] ℂ) := fun r => Fintype.linearCombination ℂ fun k : Fin r => τ k
  have hT : ∀ r (j : Fin r → ℂ) w, T r j w = ∑ k : Fin r, j k * τ k w := fun r j w => by
    have h0 : T r j = ∑ i, j i • τ i := rfl
    rw [h0, LinearMap.sum_apply]; rfl
  have dd' : Module.finrank ℂ (Om S →ₗ[ℂ] ℂ) = 2 := (Subspace.dual_finrank_eq (K := ℂ) (V := Om S)).trans hd
  have fn : ∀ r (j : Fin r → ℂ), T r j = 0 → ∃ F : X → ℂ, (∀ x, x ≠ p → HolAt S F x) ∧ ∀ n : Fin r, (∀ k, n < k → j k = 0) → Lv S p F (n + 1) (j n) := fun r j hj => by
    obtain ⟨F, h1, h2⟩ := prin K p r (fun k => if h : k < r then j ⟨k, h⟩ else 0) fun w hw => by
      have h1 := LinearMap.congr_fun hj ⟨w, hw⟩
      rw [hT] at h1
      rw [Finset.sum_range]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
      rw [dif_pos k.2, hτ]
    refine ⟨F, h1, fun n hn => ?_⟩
    have := h2 n n.2 fun k h3 h4 => by rw [dif_pos h4]; exact hn ⟨k, h4⟩ h3
    rwa [dif_pos n.2] at this
  -- order two
  obtain ⟨j, hj, hj0⟩ : ∃ j : Fin 2 → ℂ, T 2 j = 0 ∧ j ≠ 0 := by
    by_contra! hcon
    have inj : Injective (T 2) := (injective_iff_map_eq_zero _).2 hcon
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [dd']; simp)).1 inj
    have : (⟨w, hw⟩ : Om S) = 0 := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => by
      obtain ⟨j, rfl⟩ := sur l
      rw [hT]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 := pr_zero (K p) hw (k := k) (v := fun z => (z - S.a p p) ^ (m - (k + 1)) * v z) ((by fun_prop : AnalyticAt ℂ (fun z => (z - S.a p p) ^ (m - (k + 1))) _).mul v1) (by
        filter_upwards [v3] with z hz
        rw [hz, ← mul_assoc, ← pow_add]; congr 2; have := k.2; omega)
      rw [hτ, h1, mul_zero]
    exact hw0 (congrArg Subtype.val this)
  obtain ⟨x0, hx, hx1⟩ := fn 2 j hj
  have hj1 : j 1 ≠ 0 := fun h => by
    have h1 := hx1 0 fun k hk => by have : k = 1 := by omega
                                    rw [this, h]
    have h2 := gap1 x0 hx _ h1
    exact hj0 (funext fun k => by fin_cases k; exacts [h2, h])
  have lx0 : Lv S p x0 2 (j 1) := hx1 1 fun k hk => by omega
  have lx : Lv S p (fun q => (j 1)⁻¹ * x0 q) 2 1 := by have := lx0.smul (j 1)⁻¹; rwa [inv_mul_cancel₀ hj1] at this
  have gap3 : ∀ F : X → ℂ, (∀ q, q ≠ p → HolAt S F q) → ∀ a, Lv S p F 3 a → a = 0 := fun F hF a h => by
    by_contra ha
    obtain ⟨i, l, hil⟩ : ∃ i l : ℕ, i * 2 + l * 3 = m + 1 := by
      rcases Nat.even_or_odd' (m + 1) with ⟨c, hc | hc⟩
      · exact ⟨c, 0, by omega⟩
      · exact ⟨c - 1, 1, by omega⟩
    have h1 := (lx.pow i).mul (h.pow l)
    rw [hil] at h1
    have h2 := gap (fun q hq => (((HolAt.const _ q).mul (hx q hq)).pow i).mul ((hF q hq).pow l)) hw v1 v2 v3 h1
    simp [ha] at h2
  -- order five
  obtain ⟨t, ht, ht4⟩ : ∃ t : Fin 5 → ℂ, T 5 t = 0 ∧ t 4 ≠ 0 := by
    by_contra! hcon
    let R : LinearMap.ker (T 5) →ₗ[ℂ] (Fin 2 → ℂ) :=
      { toFun := fun t => ![t.1 1, t.1 3], map_add' := fun a b => by ext k; fin_cases k <;> rfl, map_smul' := fun c a => by ext k; fin_cases k <;> rfl }
    have inj : Injective R := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨t, ht⟩ h
      have ht := LinearMap.mem_ker.1 ht
      have a1 : t 1 = 0 := congrFun h 0
      have a3 : t 3 = 0 := congrFun h 1
      have a4 := hcon t ht
      obtain ⟨F, f1, f2⟩ := fn 5 t ht
      have a2 : t 2 = 0 := gap3 F f1 _ (f2 2 fun k hk => by
        have : k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl <;> assumption)
      have a0 : t 0 = 0 := gap1 F f1 _ (f2 0 fun k hk => by
        have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> assumption)
      exact Subtype.ext (funext fun k => by fin_cases k <;> assumption)
    have h1 := LinearMap.finrank_le_finrank_of_injective inj
    have h2 := LinearMap.finrank_range_add_finrank_ker (T 5)
    have h3 := Submodule.finrank_le (LinearMap.range (T 5))
    rw [dd'] at h3
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
    omega
  obtain ⟨y0, hy, hy1⟩ := fn 5 t ht
  have ly0 : Lv S p y0 5 (t 4) := hy1 4 fun k hk => by omega
  have ly : Lv S p (fun q => (t 4)⁻¹ * y0 q) 5 1 := by have := ly0.smul (t 4)⁻¹; rwa [inv_mul_cancel₀ ht4] at this
  exact ⟨p, _, _, fun q hq => (HolAt.const _ q).mul (hx q hq), fun q hq => (HolAt.const _ q).mul (hy q hq), lx, ly, gap1, gap3⟩

end Hyp2
end

/-! ### Part: Alg -/
section
open Set Topology Filter Function MeasureTheory Complex Metric Polynomial
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma HolAt.poly {f : X → ℂ} {x : X} (hf : HolAt S f x) (P : ℂ[X]) : HolAt S (fun y => P.eval (f y)) x := by
  have h1 : AnalyticAt ℂ (fun t : ℂ => P.eval t) (f ((S.a x).symm (S.a x x))) := by
    simpa [Polynomial.aeval_def] using (AnalyticAt.aeval_polynomial (analyticAt_id (𝕜 := ℂ) (z := f ((S.a x).symm (S.a x x)))) P)
  exact h1.comp (f := fun z => f ((S.a x).symm z)) hf

lemma Lv.sub {p : X} {F G : X → ℂ} {n : ℕ} {a b : ℂ} (h : Lv S p F n a) (h' : Lv S p G n b) : Lv S p (fun x => F x - G x) n (a - b) := by
  have := h.add (h'.smul (-1))
  exact (by simpa [sub_eq_add_neg] using this)

/-- One step of the reduction: subtract a multiple of a function with the same pole order. -/
lemma Lv.red {p : X} {F B : X → ℂ} {n : ℕ} (h : Lv S p F (n + 1) 0) (hB : Lv S p B n 1) : ∃ c, Lv S p (fun x => F x - c * B x) n 0 := by
  obtain ⟨c, hc⟩ := h.down
  refine ⟨c, ?_⟩
  have := hc.sub (hB.smul c)
  simpa using this

/-- **The equation**: after a change of the second function the square is a quintic in the first. -/
theorem eqn [T2Space X] [CompactSpace X] [ConnectedSpace X] {p : X} {x y : X → ℂ} (hx : ∀ q, q ≠ p → HolAt S x q) (hy : ∀ q, q ≠ p → HolAt S y q)
    (lx : Lv S p x 2 1) (ly : Lv S p y 5 1) (g1 : ∀ F : X → ℂ, (∀ q, q ≠ p → HolAt S F q) → ∀ a, Lv S p F 1 a → a = 0)
    (g3 : ∀ F : X → ℂ, (∀ q, q ≠ p → HolAt S F q) → ∀ a, Lv S p F 3 a → a = 0) :
    ∃ (y' : X → ℂ) (h : ℂ[X]), (∀ q, q ≠ p → HolAt S y' q) ∧ Lv S p y' 5 1 ∧ h.Monic ∧ h.natDegree = 5 ∧ ∀ q, q ≠ p → y' q ^ 2 = h.eval (x q) := by
  have b : ∀ i, Lv S p (fun q => x q ^ i) (i * 2) 1 := fun i => by simpa using lx.pow i
  have by' : ∀ i, Lv S p (fun q => x q ^ i * y q) (i * 2 + 5) 1 := fun i => by simpa using (b i).mul ly
  have l10 : Lv S p (fun q => y q ^ 2 - x q ^ 5) 10 0 := by have := (ly.pow 2).sub (b 5); simpa using this
  obtain ⟨c9, l9⟩ := l10.red (by' 2)
  obtain ⟨c8, l8⟩ := l9.red (b 4)
  obtain ⟨c7, l7⟩ := l8.red (by' 1)
  obtain ⟨c6, l6⟩ := l7.red (b 3)
  obtain ⟨c5, l5⟩ := l6.red (by' 0)
  obtain ⟨c4, l4⟩ := l5.red (b 2)
  have hol4 : ∀ q, q ≠ p → HolAt S (fun q => y q ^ 2 - x q ^ 5 - c9 * (x q ^ 2 * y q) - c8 * x q ^ 4 - c7 * (x q ^ 1 * y q) - c6 * x q ^ 3 - c5 * (x q ^ 0 * y q) - c4 * x q ^ 2) q := fun q hq => by
    have h1 := hx q hq; have h2 := hy q hq
    exact (((((((h2.pow 2).sub (h1.pow 5)).sub ((HolAt.const c9 q).mul ((h1.pow 2).mul h2))).sub ((HolAt.const c8 q).mul (h1.pow 4))).sub ((HolAt.const c7 q).mul ((h1.pow 1).mul h2))).sub ((HolAt.const c6 q).mul (h1.pow 3))).sub
      ((HolAt.const c5 q).mul ((h1.pow 0).mul h2))).sub ((HolAt.const c4 q).mul (h1.pow 2))
  obtain ⟨a3, l3⟩ := l4.down
  rw [g3 _ hol4 _ l3] at l3
  obtain ⟨c2, l2⟩ := l3.red (b 1)
  have hol2 := fun q hq => (hol4 q hq).sub ((HolAt.const c2 q).mul ((hx q hq).pow 1))
  obtain ⟨a1, l1⟩ := l2.down
  rw [g1 _ hol2 _ l1] at l1
  obtain ⟨c0, l0⟩ := l1.down
  have rel := lv_const hol2 l0
  let Q : ℂ[X] := C (c9 / 2) * Polynomial.X ^ 2 + C (c7 / 2) * Polynomial.X + C (c5 / 2)
  let R : ℂ[X] := C c8 * Polynomial.X ^ 4 + C c6 * Polynomial.X ^ 3 + C c4 * Polynomial.X ^ 2 + C c2 * Polynomial.X + C c0 + Q ^ 2
  have dR : R.natDegree ≤ 4 := by simp only [R, Q]; compute_degree
  have dR' : R.degree < (5 : ℕ) := (Polynomial.degree_le_of_natDegree_le dR).trans_lt (by norm_num)
  refine ⟨fun q => y q - Q.eval (x q), Polynomial.X ^ 5 + R, fun q hq => (hy q hq).sub ((hx q hq).poly Q), ?_, monic_X_pow_add dR', ?_, fun q hq => ?_⟩
  · have h1 : Lv S p (fun q => c9 / 2 * x q ^ 2 + c7 / 2 * x q ^ 1 + c5 / 2) 5 0 := by
      have := ((((b 2).smul (c9 / 2)).ups 5 (by norm_num)).add (((b 1).smul (c7 / 2)).ups 5 (by norm_num))).add ((Lv.const S p (c5 / 2)).ups 5 (by norm_num))
      simpa using this
    have := ly.sub h1
    simpa [Q] using this
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact dR')]; exact natDegree_X_pow 5
  · have h1 := rel q hq
    simp only [R, Q, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    linear_combination h1

end Hyp2
end

/-! ### Part: Dvn -/
section
open Set Topology Filter Function MeasureTheory Complex Metric Polynomial
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Division of functions with one pole. -/
lemma quot {p : X} {P Q : X → ℂ} (hP : ∀ q, q ≠ p → HolAt S P q) {n m : ℕ} {b : ℂ}
    (lP : Lv S p P n 1) (lQ : Lv S p Q m b) (hb : b ≠ 0) (hmn : m ≤ n) (hQ : ∀ q, q ≠ p → HolAt S Q q)
    (nz : ∀ q, q ≠ p → ∀ᶠ z in 𝓝[≠] (S.a q q), Q ((S.a q).symm z) ≠ 0)
    (od : ∀ q, q ≠ p → ∃ k : ℂ → ℂ, AnalyticAt ℂ k (S.a q q) ∧ ∀ᶠ z in 𝓝 (S.a q q), P ((S.a q).symm z) = Q ((S.a q).symm z) * k z) :
    ∃ R : X → ℂ, (∀ q, q ≠ p → HolAt S R q) ∧ Lv S p R (n - m) b⁻¹ := by
  classical
  choose! k k1 k2 using od
  let R : X → ℂ := fun q => if Q q = 0 then k q (S.a q q) else P q / Q q
  refine ⟨R, fun q hq => ?_, ?_⟩
  · refine (k1 q hq).congr ?_
    filter_upwards [k2 q hq, eventually_nhdsWithin_iff.1 (nz q hq), (S.a q).open_target.mem_nhds ((S.a q).map_source (S.mem q))] with z h1 h2 h3
    by_cases hz : z = S.a q q
    · subst hz
      simp only [R]; rw [(S.a q).left_inv (S.mem q)] at h1 ⊢
      split_ifs with h
      · rfl
      · rw [h1, mul_div_cancel_left₀ _ h]
    · have h4 := h2 hz
      simp only [R, if_neg h4]; rw [h1, mul_div_cancel_left₀ _ h4]
  · obtain ⟨u, u1, u2, u3⟩ := lP
    obtain ⟨v, v1, v2, v3⟩ := lQ
    have hv : v (S.a p p) ≠ 0 := by rw [v2]; exact hb
    refine ⟨fun z => u z / v z, u1.div v1 hv, by simp only [u2, v2, one_div], ?_⟩
    filter_upwards [u3, v3, nhdsWithin_le_nhds (v1.continuousAt.eventually_ne hv), self_mem_nhdsWithin] with z h1 h2 h3 h4
    have h5 : z - S.a p p ≠ 0 := sub_ne_zero.2 h4
    have h6 : Q ((S.a p).symm z) ≠ 0 := fun h => h3 (by rw [← h2, h, zero_mul])
    simp only [R, if_neg h6]
    rw [eq_div_iff h3, ← h1, ← h2, show n = (n - m) + m by omega, pow_add, Nat.add_sub_cancel]
    field_simp

/-- A nonconstant function takes each value at isolated points. -/
lemma iso_val [T2Space X] [ConnectedSpace X] {p : X} {x : X → ℂ} (hx : ∀ q, q ≠ p → HolAt S x q) {n : ℕ} (lx : Lv S p x (n + 1) 1) (a : ℂ) :
    ∀ v, ∀ᶠ q in 𝓝[≠] v, x q ≠ a := by
  have hp : ∀ᶠ q in 𝓝[≠] p, x q ≠ a := by
    rw [ev_chart' (S := S)]
    obtain ⟨u, u1, u2, u3⟩ := lx
    have h1 : ContinuousAt (fun z => u z - a * (z - S.a p p) ^ (n + 1)) (S.a p p) := u1.continuousAt.sub (Continuous.continuousAt (by fun_prop))
    filter_upwards [u3, nhdsWithin_le_nhds (h1.eventually_ne (show u (S.a p p) - a * (S.a p p - S.a p p) ^ (n + 1) ≠ 0 by simp [u2]))] with z h2 h3 h4
    rw [h4] at h2; exact h3 (by rw [← h2, sub_self])
  refine (dich (fun q => x q = a) fun v => ?_).resolve_left fun h => ?_
  · by_cases hv : v = p
    · rw [hv]; exact Or.inr hp
    · have h1 : AnalyticAt ℂ (fun z => x ((S.a v).symm z) - a) (S.a v v) := AnalyticAt.sub (hx v hv) analyticAt_const
      rcases h1.eventually_eq_zero_or_eventually_ne_zero with h | h
      · left; rw [ev_chart' (S := S)]; filter_upwards [nhdsWithin_le_nhds h] with z hz using sub_eq_zero.1 hz
      · right; rw [ev_chart' (S := S)]; filter_upwards [h] with z hz using sub_ne_zero.1 hz
  · haveI := nb S p
    obtain ⟨q, h1, h2⟩ := ((h p).and hp).exists; exact h2 h1

/-- Divisibility of germs by comparison of orders. -/
lemma germ_div {f g : ℂ → ℂ} {z0 : ℂ} (hf : AnalyticAt ℂ f z0) (hg : AnalyticAt ℂ g z0) (h0 : ∀ᶠ z in 𝓝[≠] z0, g z ≠ 0)
    (h : analyticOrderAt g z0 ≤ analyticOrderAt f z0) : ∃ k : ℂ → ℂ, AnalyticAt ℂ k z0 ∧ ∀ᶠ z in 𝓝 z0, f z = g z * k z := by
  have ht : analyticOrderAt g z0 ≠ ⊤ := fun h1 => by
    rw [analyticOrderAt_eq_top] at h1
    obtain ⟨z, h2, h3⟩ := (h0.and (h1.filter_mono nhdsWithin_le_nhds)).exists; exact h2 h3
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
  obtain ⟨u, u1, u2, u3⟩ := (hg.analyticOrderAt_eq_natCast).1 hm.symm
  obtain ⟨v, v1, v3⟩ := (natCast_le_analyticOrderAt hf).1 (hm ▸ h)
  refine ⟨fun z => v z / u z, v1.div u1 u2, ?_⟩
  filter_upwards [u3, v3, u1.continuousAt.eventually_ne u2] with z h1 h2 h3
  rw [h1, h2, smul_eq_mul, smul_eq_mul]; field_simp

end Hyp2
end

/-! ### Part: Two -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- The logarithmic derivative at a zero or a pole. -/
lemma logd {f U : ℂ → ℂ} {z0 : ℂ} {e : ℤ} (hU : AnalyticAt ℂ U z0) (h0 : U z0 ≠ 0) (h : ∀ᶠ z in 𝓝[≠] z0, f z = (z - z0) ^ e * U z) :
    ∀ᶠ z in 𝓝[≠] z0, deriv f z / f z = e * (z - z0)⁻¹ + deriv U z / U z := by
  filter_upwards [eventually_eventually_nhdsWithin.2 h, h, nhdsWithin_le_nhds hU.eventually_analyticAt, nhdsWithin_le_nhds (hU.continuousAt.eventually_ne h0),
    self_mem_nhdsWithin] with z h1 h2 h3 h4 h5
  have h6 : z - z0 ≠ 0 := sub_ne_zero.2 h5
  have h7 : f =ᶠ[𝓝 z] fun y => (y - z0) ^ e * U y := by rwa [(isOpen_compl_singleton).nhdsWithin_eq h5] at h1
  have h8 : HasDerivAt (fun y => (y - z0) ^ e) (e * (z - z0) ^ (e - 1) * 1) z :=
    HasDerivAt.comp (h₂ := fun t : ℂ => t ^ e) (h := fun y => y - z0) z (hasDerivAt_zpow e (z - z0) (Or.inl h6)) ((hasDerivAt_id' z).sub_const z0)
  rw [h7.deriv_eq, (h8.fun_mul h3.differentiableAt.hasDerivAt).deriv, h2, zpow_sub_one₀ h6]
  have h9 := zpow_ne_zero e h6
  field_simp

/-- **Two sheets**: a function whose only pole is double takes each value at most twice. -/
theorem two [T2Space X] [CompactSpace X] [ConnectedSpace X] {p : X} {x : X → ℂ} (hx : ∀ q, q ≠ p → HolAt S x q) (lx : Lv S p x 2 1) (a : ℂ)
    (s : Finset X) (hs : ∀ q ∈ s, q ≠ p ∧ x q = a) : s.card ≤ 2 := by
  classical
  have iso := iso_val hx lx a
  have fin : {q | q ≠ p ∧ x q = a}.Finite := fin_iso _ fun v => (iso v).mono fun q h1 h2 => h1 h2.2
  let B : Finset X := fin.toFinset
  have mB : ∀ q, q ∈ B ↔ q ≠ p ∧ x q = a := fun q => by simp [B]
  have hpB : p ∉ B := fun h => ((mB p).1 h).1 rfl
  let P : Finset X := insert p B
  have mP : ∀ q, q ∉ P → q ≠ p ∧ x q ≠ a := fun q hq => by
    have h1 : q ≠ p := fun h => hq (h ▸ Finset.mem_insert_self _ _)
    exact ⟨h1, fun h2 => hq (Finset.mem_insert_of_mem ((mB q).2 ⟨h1, h2⟩))⟩
  have cuts : ∀ q, ∃ K : Cut S q, ∀ z ∈ tsupport K.χ, (S.a q).symm z ∈ ((P.erase q : Finset X) : Set X)ᶜ := fun q =>
    cut_ex S q ((P.erase q).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  choose K hK using cuts
  have hK' : ∀ q ∈ P, ∀ z ∈ tsupport (K q).χ, (S.a q).symm z ∈ P → (S.a q).symm z = q := fun q _ z hz h1 => by
    by_contra h2; exact hK q z hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h2, h1⟩))
  -- local forms
  have lf : ∀ q ∈ P, ∃ (e : ℤ) (U : ℂ → ℂ), AnalyticAt ℂ U (S.a q q) ∧ U (S.a q q) ≠ 0 ∧
      (∀ᶠ z in 𝓝[≠] (S.a q q), x ((S.a q).symm z) - a = (z - S.a q q) ^ e * U z) ∧ (q = p → e = -2) ∧ (q ≠ p → 1 ≤ e) := fun q hq => by
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨u, u1, u2, u3⟩ := lx
      refine ⟨-2, fun z => u z - a * (z - S.a q q) ^ 2, u1.sub (by fun_prop), by simp [u2], ?_, fun _ => rfl, fun h => (h rfl).elim⟩
      filter_upwards [u3, self_mem_nhdsWithin] with z h1 h2
      have h6 : z - S.a q q ≠ 0 := sub_ne_zero.2 h2
      rw [← h1, zpow_neg]
      have : (z - S.a q q) ^ (2 : ℤ) = (z - S.a q q) ^ 2 := by norm_cast
      rw [this]; field_simp
    · have hqB : x q = a := ((mB q).1 ((Finset.mem_insert.1 hq).resolve_left hqp)).2
      have an : AnalyticAt ℂ (fun z => x ((S.a q).symm z) - a) (S.a q q) := AnalyticAt.sub (hx q hqp) analyticAt_const
      have nz := (ev_chart' (S := S) q).1 (iso q)
      have ht : analyticOrderAt (fun z => x ((S.a q).symm z) - a) (S.a q q) ≠ ⊤ := fun h1 => by
        rw [analyticOrderAt_eq_top] at h1
        obtain ⟨z, h2, h3⟩ := (nz.and (h1.filter_mono nhdsWithin_le_nhds)).exists; exact h2 (sub_eq_zero.1 h3)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
      obtain ⟨u, u1, u2, u3⟩ := (an.analyticOrderAt_eq_natCast).1 hm.symm
      refine ⟨m, u, u1, u2, ?_, fun h => (hqp h).elim, fun _ => ?_⟩
      · filter_upwards [nhdsWithin_le_nhds u3] with z hz; rw [hz, smul_eq_mul, zpow_natCast]
      · have : m ≠ 0 := fun h => by
          have h1 := u3.self_of_nhds
          rw [h, (S.a q).left_inv (S.mem q), hqB] at h1; simp at h1; exact u2 h1.symm
        omega
  choose! e U U1 U2 U3 ep' eq' using lf
  have key := resid P K hK' (fun q z => (e q : ℂ) * ep S q 0 z) (fun q z hz => analyticAt_const.mul (ep_pun q 0 z hz))
    (fun i z => dd S x i z / (x ((S.a i).symm z) - a))
    (fun i j z hz hP => by rw [RS.T_symm hz, dd_tr hz (hx _ (mP _ hP).1)]; ring)
    (fun i z hz hP => by
      have h1 := hol_symm hz (hx _ (mP _ hP).1)
      exact (h1.deriv.div (h1.sub analyticAt_const) (sub_ne_zero.2 (mP _ hP).2)).differentiableAt)
    (fun q hq => by
      refine ⟨fun z => deriv (U q) z / U q z, (U1 q hq).deriv.div (U1 q hq) (U2 q hq), ?_⟩
      have h1 := eventually_nhdsWithin_iff.1 (logd (U1 q hq) (U2 q hq) (U3 q hq))
      filter_upwards [h1] with z h2 h3
      have h4 := h2 h3
      rw [deriv_sub_const] at h4
      rw [dd, h4, ep]; simp)
  have e1 : ∀ q, (∫ z, al (K q) (fun z => (e q : ℂ) * ep S q 0 z) z) = (e q : ℂ) * -(Real.pi : ℂ) := fun q => by
    rw [← al_simple (K q), ← integral_const_mul]; congr 1; funext z; simp only [al]; ring
  simp only [e1] at key
  rw [← Finset.sum_mul] at key
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : ∑ q ∈ P, (e q : ℂ) = 0 := (mul_eq_zero.1 key).resolve_right (neg_ne_zero.2 hpi)
  have h3 : ∑ q ∈ P, e q = 0 := by exact_mod_cast h2
  rw [Finset.sum_insert hpB, ep' p (Finset.mem_insert_self _ _) rfl] at h3
  have h4 : ∑ _q ∈ B, (1 : ℤ) ≤ ∑ q ∈ B, e q := Finset.sum_le_sum fun q hq => eq' q (Finset.mem_insert_of_mem hq) ((mB q).1 hq).1
  have h5 : s.card ≤ B.card := Finset.card_le_card fun q hq => (mB q).2 (hs q hq)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h4
  have : (B.card : ℤ) ≤ 2 := by linarith
  omega

end Hyp2
end

/-! ### Part: Crv -/
section
open Set Topology Filter Function MeasureTheory Complex Metric Polynomial
open scoped ContDiff ComplexConjugate
namespace Hyp2
variable {M : Type} [TopologicalSpace M] {S : RS M}


lemma ord_sq {f g k : ℂ → ℂ} {z0 : ℂ} (hf : AnalyticAt ℂ f z0) (hg : AnalyticAt ℂ g z0) (hk : AnalyticAt ℂ k z0) (h : ∀ᶠ z in 𝓝 z0, f z ^ 2 = g z ^ 2 * k z) :
    analyticOrderAt g z0 ≤ analyticOrderAt f z0 := by
  have h1 : analyticOrderAt (f ^ 2) z0 = analyticOrderAt (g ^ 2 * k) z0 := analyticOrderAt_congr h
  rw [analyticOrderAt_pow hf, analyticOrderAt_mul (hg.pow 2) hk, analyticOrderAt_pow hg] at h1
  have h2 : 2 • analyticOrderAt g z0 ≤ 2 • analyticOrderAt f z0 := by rw [h1]; exact le_self_add
  revert h2
  cases hA : analyticOrderAt f z0 with
  | top => intro _; exact le_top
  | coe m =>
    cases hB : analyticOrderAt g z0 with
    | top => intro h2; simp at h2; exact absurd h2 (by exact ENat.coe_ne_top (2 * m) |> fun h => by simpa using h)
    | coe n => intro h2; rw [nsmul_eq_mul, nsmul_eq_mul] at h2; norm_cast at h2 ⊢; omega

/-- **The hyperelliptic model** of a surface of genus two. -/
theorem model [T2Space M] [CompactSpace M] [ConnectedSpace M] (hd : Module.finrank ℂ (Om S) = 2) :
    ∃ (p : M) (x y : M → ℂ) (h : ℂ[X]), (∀ q, q ≠ p → HolAt S x q) ∧ (∀ q, q ≠ p → HolAt S y q) ∧ Lv S p x 2 1 ∧ Lv S p y 5 1 ∧
      h.Monic ∧ h.natDegree = 5 ∧ Squarefree h ∧ (∀ q, q ≠ p → y q ^ 2 = h.eval (x q)) ∧
      (∀ a b : ℂ, b ^ 2 = h.eval a → b ≠ 0 → ∃ q, q ≠ p ∧ x q = a ∧ y q = b) ∧
      ∀ q q', q ≠ p → q' ≠ p → x q = x q' → y q = y q' → y q ≠ 0 → q = q' := by
  classical
  obtain ⟨p, x, y0, hx, hy0, lx, ly0, g1, g3⟩ := xy_ex hd
  obtain ⟨y, h, hy, ly, hm, hdeg, rel⟩ := eqn hx hy0 lx ly0 g1 g3
  have nz : ∀ a q, q ≠ p → ∀ᶠ z in 𝓝[≠] (S.a q q), x ((S.a q).symm z) - a ≠ 0 := fun a q _ =>
    ((ev_chart' (S := S) q).1 (iso_val hx lx a q)).mono fun z hz => sub_ne_zero.2 hz
  have hxa : ∀ a q, q ≠ p → HolAt S (fun q => x q - a) q := fun a q hq => (hx q hq).sub (HolAt.const a q)
  have lxa : ∀ a, Lv S p (fun q => x q - a) 2 1 := fun a => by have := lx.sub ((Lv.const S p a).ups 2 (by norm_num)); simpa using this
  have near : ∀ q, q ≠ p → ∀ᶠ z in 𝓝 (S.a q q), (S.a q).symm z ≠ p := fun q hq =>
    (ev_chart (S := S) (P := fun t => t ≠ p) (S.mem q)).1 (isOpen_ne.mem_nhds hq)
  have sqf : Squarefree h := by
    by_contra hns
    simp only [Squarefree, not_forall] at hns
    obtain ⟨d, hd1, hd2⟩ := hns
    have hd0 : d.degree ≠ 0 := fun h0 => hd2 (isUnit_iff_degree_eq_zero.2 h0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root d hd0
    obtain ⟨d', rfl⟩ := dvd_iff_isRoot.2 ha
    obtain ⟨g, hg⟩ := hd1
    have e : ∀ t : ℂ, h.eval t = (t - a) ^ 2 * (d' * d' * g).eval t := fun t => by rw [hg]; simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
    obtain ⟨R, r1, r2⟩ := quot hy ly (lxa a) one_ne_zero (by norm_num) (hxa a) (nz a) fun q hq => by
      refine germ_div (hy q hq) (hxa a q hq) (nz a q hq) ?_
      have k1 : AnalyticAt ℂ (fun z => (d' * d' * g).eval (x ((S.a q).symm z))) (S.a q q) := (hx q hq).poly _
      exact ord_sq (hy q hq) (hxa a q hq) k1 (by filter_upwards [near q hq] with z hz; rw [rel _ hz, e])
    have := g3 R r1 _ r2
    norm_num at this
  have sur : ∀ a b : ℂ, b ^ 2 = h.eval a → b ≠ 0 → ∃ q, q ≠ p ∧ x q = a ∧ y q = b := fun a b hb hb0 => by
    by_contra! hcon
    have neg : ∀ q, q ≠ p → x q = a → y q = -b := fun q hq hqa => by
      have h1 := rel q hq
      rw [hqa, ← hb] at h1
      exact (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_left (hcon q hq hqa)
    have hyb : ∀ q, q ≠ p → HolAt S (fun q => y q + b) q := fun q hq => (hy q hq).add (HolAt.const b q)
    have lyb : Lv S p (fun q => y q + b) 5 1 := by have := ly.add ((Lv.const S p b).ups 5 (by norm_num)); simpa using this
    obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := h)
    have e : ∀ t : ℂ, h.eval t - h.eval a = (t - a) * k.eval t := fun t => by
      have := congrArg (Polynomial.eval t) hk
      simpa using this
    obtain ⟨R, r1, r2⟩ := quot hyb lyb (lxa a) one_ne_zero (by norm_num) (hxa a) (nz a) fun q hq => by
      by_cases hqa : x q = a
      · have h1 : y q - b ≠ 0 := by rw [neg q hq hqa]; intro h; apply hb0; linear_combination (-1 / 2 : ℂ) * h
        have h2 : AnalyticAt ℂ (fun z => y ((S.a q).symm z) - b) (S.a q q) := (hy q hq).sub (HolAt.const b q)
        have h3 : (fun z => y ((S.a q).symm z) - b) (S.a q q) ≠ 0 := by simpa only [(S.a q).left_inv (S.mem q)] using h1
        refine ⟨fun z => k.eval (x ((S.a q).symm z)) / (y ((S.a q).symm z) - b), AnalyticAt.div ((hx q hq).poly k) h2 h3, ?_⟩
        filter_upwards [near q hq, h2.continuousAt.eventually_ne h3] with z h4 h5
        have h6 := rel _ h4
        have h7 := e (x ((S.a q).symm z))
        rw [← mul_div_assoc, eq_div_iff h5, ← h7, ← h6, ← hb]; ring
      · have h2 := hxa a q hq
        have h3 : (fun z => x ((S.a q).symm z) - a) (S.a q q) ≠ 0 := by simpa only [(S.a q).left_inv (S.mem q)] using sub_ne_zero.2 hqa
        refine ⟨fun z => (y ((S.a q).symm z) + b) / (x ((S.a q).symm z) - a), AnalyticAt.div (hyb q hq) h2 h3, ?_⟩
        filter_upwards [(AnalyticAt.continuousAt h2).eventually_ne h3] with z h5
        rw [mul_div_cancel₀ _ h5]
    have := g3 R r1 _ r2
    norm_num at this
  refine ⟨p, x, y, h, hx, hy, lx, ly, hm, hdeg, sqf, rel, sur, fun q q' hq hq' h1 h2 h3 => ?_⟩
  by_contra hne
  obtain ⟨r, r1, r2, r3⟩ := sur (x q) (- y q) (by rw [neg_sq]; exact rel q hq) (neg_ne_zero.2 h3)
  have n1 : r ≠ q := fun h => h3 (by rw [h] at r3; linear_combination (1 / 2 : ℂ) * r3)
  have n2 : r ≠ q' := fun h => h3 (by rw [h, ← h2] at r3; linear_combination (1 / 2 : ℂ) * r3)
  have := two hx lx (x q) {r, q, q'} (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [⟨r1, r2⟩, ⟨hq, rfl⟩, ⟨hq', h1.symm⟩])
  rw [Finset.card_insert_of_notMem (by simp [n1, n2]), Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton] at this
  omega

end Hyp2
end

/-! ### Part: Sphr -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff Manifold
namespace Hyp2
open OMA.S_mo_293768 (CModel)

/-- The sphere. -/
abbrev Sp := OnePoint ℂ

open Classical in
/-- Inversion of the sphere. -/
noncomputable def iv : Sp → Sp := fun t => Option.elim (show Option ℂ from t) ((0 : ℂ) : Sp) (fun z => if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : Sp))

lemma iv_inf : iv OnePoint.infty = ((0 : ℂ) : Sp) := rfl
lemma iv_zero : iv ((0 : ℂ) : Sp) = OnePoint.infty := if_pos rfl
lemma iv_coe {z : ℂ} (h : z ≠ 0) : iv (z : Sp) = ((z⁻¹ : ℂ) : Sp) := if_neg h
lemma iv_iv (t : Sp) : iv (iv t) = t := by
  induction t using OnePoint.rec with
  | infty => rw [iv_inf, iv_zero]
  | coe z =>
    by_cases h : z = 0
    · rw [h, iv_zero, iv_inf]
    · rw [iv_coe h, iv_coe (inv_ne_zero h), inv_inv]

lemma iv_cont : Continuous iv := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hc : Filter.coclosedCompact ℂ = Bornology.cobounded ℂ := by rw [Filter.coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  induction t using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', iv_inf, hc]
    have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : Sp)) (Bornology.cobounded ℂ) (𝓝 ((0 : ℂ) : Sp)) :=
      (OnePoint.continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
    refine h1.congr' ?_
    filter_upwards [(Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ))) : ({0}ᶜ : Set ℂ) ∈ Bornology.cobounded ℂ)] with z hz
    exact (iv_coe hz).symm
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases h : z = 0
    · subst h
      have h1 : Tendsto (fun z : ℂ => ((z⁻¹ : ℂ) : Sp)) (𝓝[≠] 0) (𝓝 OnePoint.infty) :=
        (OnePoint.tendsto_coe_infty (X := ℂ)).comp (hc ▸ tendsto_inv₀_nhdsNE_zero)
      rw [ContinuousAt, ← nhdsNE_sup_pure, tendsto_sup]
      refine ⟨?_, tendsto_pure_nhds _ _⟩
      rw [comp_apply, iv_zero]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (iv_coe hz).symm
    · have h1 : ContinuousAt (fun z : ℂ => ((z⁻¹ : ℂ) : Sp)) z := OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds h] with y hy using (iv_coe hy).symm

noncomputable def ivh : Sp ≃ₜ Sp := ⟨⟨iv, iv, iv_iv, iv_iv⟩, iv_cont, iv_cont⟩

/-- The finite chart. -/
noncomputable def c0 : OpenPartialHomeomorph Sp ℂ := ((OnePoint.isOpenEmbedding_coe (X := ℂ)).toOpenPartialHomeomorph ((↑) : ℂ → Sp)).symm
/-- The chart at infinity. -/
noncomputable def c1 : OpenPartialHomeomorph Sp ℂ := ivh.transOpenPartialHomeomorph c0

lemma c0_symm (z : ℂ) : c0.symm z = (z : Sp) := rfl
lemma c0_coe (z : ℂ) : c0 (z : Sp) = z := ((OnePoint.isOpenEmbedding_coe (X := ℂ)).toOpenPartialHomeomorph ((↑) : ℂ → Sp)).left_inv (by simp)
lemma c0_tgt : c0.target = univ := by simp [c0]
lemma c0_src : c0.source = range ((↑) : ℂ → Sp) := by simp [c0]
lemma c1_app (t : Sp) : c1 t = c0 (iv t) := rfl
lemma c1_src (t : Sp) : t ∈ c1.source ↔ iv t ∈ c0.source := by simp [c1]; rfl
lemma c1_tgt : c1.target = univ := by simp [c1, c0_tgt]
lemma c0_ni {t : Sp} : t ∈ c0.source ↔ t ≠ OnePoint.infty := by
  rw [c0_src, OnePoint.ne_infty_iff_exists]; rfl

open Classical in
noncomputable instance spC : ChartedSpace ℂ Sp where
  atlas := {c0, c1}
  chartAt t := if t = OnePoint.infty then c1 else c0
  mem_chart_source t := by
    split_ifs with h
    · rw [c1_src, h, iv_inf, c0_ni]; exact OnePoint.coe_ne_infty 0
    · exact c0_ni.2 h
  chart_mem_atlas t := by split_ifs <;> simp

lemma ch_inf : chartAt ℂ (OnePoint.infty : Sp) = c1 := if_pos rfl
lemma ch_coe (z : ℂ) : chartAt ℂ (z : Sp) = c0 := if_neg (OnePoint.coe_ne_infty z)

lemma tr01 {z : ℂ} (h : z ≠ 0) : c0 (iv (z : Sp)) = z⁻¹ := by rw [iv_coe h, c0_coe]

instance spM : IsManifold CModel (⊤ : WithTop ℕ∞) Sp := by
  have hinv : ∀ s : Set ℂ, (∀ z ∈ s, z ≠ 0) → ContDiffOn ℂ (⊤ : WithTop ℕ∞) (fun z : ℂ => z⁻¹) s := fun s hs z hz =>
    (contDiffAt_inv ℂ (hs z hz)).contDiffWithinAt
  refine isManifold_of_contDiffOn _ _ _ ?_
  intro e e' he he'
  have hne : ∀ z : ℂ, iv (z : Sp) ∈ c0.source → z ≠ 0 := fun z h h0 => c0_ni.1 h (by rw [h0, iv_zero])
  simp only [CModel, mfld_simps]
  rcases he with rfl | he <;> rcases he' with rfl | he'
  · refine contDiffOn_id.congr fun z _ => ?_
    simp [c0_symm, c0_coe]
  · rw [mem_singleton_iff.1 he']
    have hs : ∀ z ∈ c0.target ∩ c0.symm ⁻¹' c1.source, z ≠ 0 := fun z hz => hne z ((c1_src _).1 hz.2)
    exact (hinv _ hs).congr fun z hz => tr01 (hs z hz)
  · rw [mem_singleton_iff.1 he]
    have hs : ∀ z ∈ c1.target ∩ c1.symm ⁻¹' c0.source, z ≠ 0 := fun z hz => hne z hz.2
    exact (hinv _ hs).congr fun z hz => tr01 (hs z hz)
  · rw [mem_singleton_iff.1 he, mem_singleton_iff.1 he']
    refine contDiffOn_id.congr fun z _ => ?_
    change c0 (iv (iv (z : Sp))) = z
    rw [iv_iv, c0_coe]

/-- The sphere has no holomorphic forms. -/
lemma sp_om : ∀ w ∈ Om (mRS Sp), w = 0 := fun w hw => by
  have a0 : ∀ z : ℂ, (mRS Sp).a (z : Sp) = c0 := ch_coe
  have a1 : (mRS Sp).a OnePoint.infty = c1 := ch_inf
  have t0 : ∀ z : ℂ, ∀ y : ℂ, y ∈ ((mRS Sp).a (z : Sp)).target := fun z y => by rw [a0, c0_tgt]; trivial
  have t1 : ∀ y : ℂ, y ∈ ((mRS Sp).a OnePoint.infty).target := fun y => by rw [a1, c1_tgt]; trivial
  have tr : ∀ z : ℂ, z ≠ 0 → w ((0 : ℂ) : Sp) z = w OnePoint.infty z⁻¹ * -(z ^ 2)⁻¹ := fun z hz => by
    have hd : z ∈ (mRS Sp).dom ((0 : ℂ) : Sp) OnePoint.infty := ⟨t0 0 z, by
      rw [mem_preimage, a0, a1, c1_src, c0_symm, iv_coe hz, c0_ni]; exact OnePoint.coe_ne_infty _⟩
    have e : ∀ y : ℂ, y ≠ 0 → (mRS Sp).T ((0 : ℂ) : Sp) OnePoint.infty y = y⁻¹ := fun y hy => by rw [RS.T, a0, a1]; exact tr01 hy
    rw [hw.1.tr _ _ z hd, e z hz]
    have h2 : (mRS Sp).T ((0 : ℂ) : Sp) OnePoint.infty =ᶠ[𝓝 z] fun y => y⁻¹ := by filter_upwards [isOpen_ne.mem_nhds hz] with y hy using e y hy
    rw [h2.deriv_eq, deriv_inv]
  have an1 := om_an hw (t1 0)
  have f0 : ∀ z, w ((0 : ℂ) : Sp) z = 0 := by
    have hd : Differentiable ℂ (w ((0 : ℂ) : Sp)) := fun z => (om_an hw (t0 0 z)).differentiableAt
    intro z
    refine hd.apply_eq_of_tendsto_cocompact z ?_
    rw [← Metric.cobounded_eq_cocompact]
    have h1 : Tendsto (fun z : ℂ => w OnePoint.infty z⁻¹ * -((z⁻¹) ^ 2)) (Bornology.cobounded ℂ) (𝓝 (w OnePoint.infty 0 * -(0 ^ 2))) :=
      (Tendsto.mul an1.continuousAt (((continuous_pow 2).neg.tendsto (0 : ℂ)))).comp tendsto_inv₀_cobounded
    rw [show w OnePoint.infty 0 * -((0 : ℂ) ^ 2) = 0 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [(Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ))) : ({0}ᶜ : Set ℂ) ∈ Bornology.cobounded ℂ)] with z hz
    rw [tr z hz, inv_pow]
  have f1 : w OnePoint.infty 0 = 0 := by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), w OnePoint.infty z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h2 := tr z⁻¹ (inv_ne_zero hz)
      rw [f0, inv_inv] at h2
      have h3 : -((z⁻¹) ^ 2)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 (inv_ne_zero hz)))
      exact (mul_eq_zero.1 h2.symm).resolve_right h3
    exact (an1.frequently_zero_iff_eventually_zero.1 h1.frequently).self_of_nhds
  refine om_zero hw fun t => ?_
  induction t using OnePoint.rec with
  | infty => rw [a1, c1_app, iv_inf, c0_coe]; exact f1
  | coe z =>
    have hd : (mRS Sp).a (z : Sp) (z : Sp) ∈ (mRS Sp).dom (z : Sp) ((0 : ℂ) : Sp) := ⟨t0 z _, by
      rw [mem_preimage, a0, a0, c0_symm, c0_ni]; exact OnePoint.coe_ne_infty _⟩
    rw [hw.1.tr _ _ _ hd, f0, zero_mul]

/-- The first homology of the sphere vanishes. -/
theorem sp_h1 : Module.rank ℚ (H1q Sp) = 0 := h1_zero (mRS Sp) sp_om

end Hyp2
end

/-! ### Part: Mer -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff
namespace Hyp2
variable {M : Type} [TopologicalSpace M] {S : RS M}

lemma mer_poly {φ : ℂ → ℂ} {z0 : ℂ} (h : MeromorphicAt φ z0) (P : Polynomial ℂ) : MeromorphicAt (fun z => P.eval (φ z)) z0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n c => simp only [Polynomial.eval_monomial]; exact (MeromorphicAt.const c z0).mul (h.pow n)

/-- A meromorphic germ is holomorphic or the inverse of a holomorphic germ. -/
lemma mer_alt {φ : ℂ → ℂ} {z0 : ℂ} (h : MeromorphicAt φ z0) : (∃ m : ℂ → ℂ, AnalyticAt ℂ m z0 ∧ ∀ᶠ z in 𝓝[≠] z0, φ z = m z) ∨
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s z0 ∧ s z0 = 0 ∧ ∀ᶠ z in 𝓝[≠] z0, s z ≠ 0 ∧ φ z = (s z)⁻¹ := by
  by_cases ht : meromorphicOrderAt φ z0 = ⊤
  · exact Or.inl ⟨fun _ => 0, analyticAt_const, meromorphicOrderAt_eq_top_iff.1 ht⟩
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ht
    obtain ⟨g, g1, g2, g3⟩ := (meromorphicOrderAt_eq_int_iff h).1 hn.symm
    rcases le_or_gt 0 n with h0 | h0
    · lift n to ℕ using h0
      refine Or.inl ⟨fun z => (z - z0) ^ n * g z, AnalyticAt.mul (by fun_prop) g1, ?_⟩
      filter_upwards [g3] with z hz; rw [hz, smul_eq_mul, zpow_natCast]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have hk0 : k ≠ 0 := by rintro rfl; omega
      refine Or.inr ⟨fun z => (z - z0) ^ k / g z, AnalyticAt.div (by fun_prop) g1 g2, by simp [hk0], ?_⟩
      filter_upwards [g3, nhdsWithin_le_nhds (g1.continuousAt.eventually_ne g2), self_mem_nhdsWithin] with z hz h1 h2
      have h6 : z - z0 ≠ 0 := sub_ne_zero.2 h2
      refine ⟨div_ne_zero (pow_ne_zero _ h6) h1, ?_⟩
      rw [hz, smul_eq_mul, show n = -(k : ℤ) by omega, zpow_neg, zpow_natCast, inv_div, mul_comm, div_eq_mul_inv]

/-- **Extension** of a meromorphic function to a map to the sphere. -/
lemma ext_map {g : M → ℂ} (h : ∀ v, MeromorphicAt (fun z => g ((S.a v).symm z)) (S.a v v)) :
    ∃ f : M → Sp, (∀ q, HolAt S g q → f q = (g q : Sp)) ∧ ∀ v,
      (∃ m : ℂ → ℂ, AnalyticAt ℂ m (S.a v v) ∧ (∀ᶠ z in 𝓝 (S.a v v), f ((S.a v).symm z) = (m z : Sp)) ∧ ∀ᶠ z in 𝓝[≠] (S.a v v), g ((S.a v).symm z) = m z) ∨
      ∃ s : ℂ → ℂ, AnalyticAt ℂ s (S.a v v) ∧ s (S.a v v) = 0 ∧ (∀ᶠ z in 𝓝 (S.a v v), f ((S.a v).symm z) = iv (s z : Sp)) ∧
        ∀ᶠ z in 𝓝[≠] (S.a v v), s z ≠ 0 ∧ g ((S.a v).symm z) = (s z)⁻¹ := by
  classical
  let A : M → Prop := fun v => ∃ m : ℂ → ℂ, AnalyticAt ℂ m (S.a v v) ∧ ∀ᶠ z in 𝓝[≠] (S.a v v), g ((S.a v).symm z) = m z
  let f : M → Sp := fun v => if hv : A v then ((hv.choose (S.a v v) : ℂ) : Sp) else OnePoint.infty
  have val : ∀ v (m : ℂ → ℂ), AnalyticAt ℂ m (S.a v v) → (∀ᶠ z in 𝓝[≠] (S.a v v), g ((S.a v).symm z) = m z) → f v = (m (S.a v v) : Sp) := fun v m h1 h2 => by
    have hv : A v := ⟨m, h1, h2⟩
    simp only [f, dif_pos hv]; congr 1
    have h3 : ∀ᶠ z in 𝓝[≠] (S.a v v), hv.choose z = m z := by filter_upwards [hv.choose_spec.2, h2] with z e1 e2; rw [← e1, e2]
    exact ((hv.choose_spec.1.frequently_eq_iff_eventually_eq h1).1 h3.frequently).self_of_nhds
  have fh : ∀ q, HolAt S g q → f q = (g q : Sp) := fun q hq => by
    rw [val q _ hq (Eventually.of_forall fun _ => rfl), (S.a q).left_inv (S.mem q)]
  have pun : ∀ v (φ : ℂ → ℂ), (∀ᶠ z in 𝓝[≠] (S.a v v), AnalyticAt ℂ φ z) → (∀ᶠ z in 𝓝[≠] (S.a v v), g ((S.a v).symm z) = φ z) →
      ∀ᶠ z in 𝓝[≠] (S.a v v), f ((S.a v).symm z) = (φ z : Sp) := fun v φ h1 h2 => by
    filter_upwards [h1, h2, eventually_eventually_nhdsWithin.2 h2, self_mem_nhdsWithin, nhdsWithin_le_nhds ((S.a v).open_target.mem_nhds ((S.a v).map_source (S.mem v)))] with z e1 e2 e3 e4 e5
    rw [(isOpen_compl_singleton).nhdsWithin_eq e4] at e3
    have h3 : HolAt S g ((S.a v).symm z) := by
      refine (holAt_iff ((S.a v).map_target e5)).2 ?_
      rw [(S.a v).right_inv e5]
      exact e1.congr (e3.mono fun y hy => hy.symm)
    rw [fh _ h3, e2]
  have full : ∀ (v : M) (P : ℂ → Prop), (∀ᶠ z in 𝓝[≠] (S.a v v), P z) → P (S.a v v) → ∀ᶠ z in 𝓝 (S.a v v), P z := fun v P h1 h2 => by
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz
    by_cases hc : z = S.a v v
    · rw [hc]; exact h2
    · exact hz hc
  refine ⟨f, fh, fun v => ?_⟩
  rcases mer_alt (h v) with ⟨m, m1, m2⟩ | ⟨s, s1, s2, s3⟩
  · refine Or.inl ⟨m, m1, full v _ (pun v m (nhdsWithin_le_nhds m1.eventually_analyticAt) m2) ?_, m2⟩
    rw [(S.a v).left_inv (S.mem v)]; exact val v m m1 m2
  · refine Or.inr ⟨s, s1, s2, full v _ ?_ ?_, s3⟩
    · have h1 := pun v (fun z => (s z)⁻¹) (by
        filter_upwards [nhdsWithin_le_nhds s1.eventually_analyticAt, s3] with z e1 e2 using e1.inv e2.1) (s3.mono fun z hz => hz.2)
      filter_upwards [h1, s3] with z e1 e2
      rw [e1, iv_coe e2.1]
    · rw [(S.a v).left_inv (S.mem v), s2, iv_zero]
      refine dif_neg ?_
      rintro ⟨m, m1, m2⟩
      have h1 : Tendsto (fun z => m z * s z) (𝓝[≠] (S.a v v)) (𝓝 (m (S.a v v) * s (S.a v v))) := (m1.continuousAt.mul s1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : ∀ᶠ z in 𝓝[≠] (S.a v v), m z * s z = 1 := by
        filter_upwards [m2, s3] with z e1 e2; rw [← e1, e2.2, inv_mul_cancel₀ e2.1]
      have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
      rw [s2, mul_zero] at h3; exact zero_ne_one h3

end Hyp2
end

/-! ### Part: Fnl -/
section
open Set Topology Filter Function Complex Metric Polynomial
open scoped ContDiff Manifold
namespace Hyp2
open OMA.S_mo_293768 (CModel)
variable {M : Type} [TopologicalSpace M] {S : RS M}

/-- A square is not an odd polynomial times a square. -/
lemma parity {h G T : ℂ[X]} (hd : h.natDegree = 5) (hG : G ≠ 0) : T ^ 2 ≠ h * G ^ 2 := fun e => by
  have h0 : h ≠ 0 := fun h0 => by rw [h0] at hd; simp at hd
  have := congrArg natDegree e
  rw [natDegree_pow, natDegree_mul h0 (pow_ne_zero 2 hG), natDegree_pow, hd] at this
  omega

/-- A nonzero polynomial in a nonconstant function has isolated zeros. -/
lemma poly_iso [T2Space M] [ConnectedSpace M] {p : M} {x : M → ℂ} (hx : ∀ q, q ≠ p → HolAt S x q) (lx : Lv S p x 2 1) {T : ℂ[X]} (hT : T ≠ 0) (v : M) :
    ∀ᶠ q in 𝓝[≠] v, T.eval (x q) ≠ 0 := by
  have h1 : ∀ᶠ q in 𝓝[≠] v, ∀ a ∈ T.roots.toFinset, x q ≠ a := (Filter.eventually_all_finset _).2 fun a _ => iso_val hx lx a v
  filter_upwards [h1] with q hq h0
  exact hq (x q) (by rw [Multiset.mem_toFinset, mem_roots hT]; exact h0) rfl

lemma lv_mer {p : M} {x : M → ℂ} {n : ℕ} {a : ℂ} (lx : Lv S p x n a) : MeromorphicAt (fun z => x ((S.a p).symm z)) (S.a p p) := by
  obtain ⟨u, u1, -, u3⟩ := lx
  have h1 : MeromorphicAt (fun z => u z / (z - S.a p p) ^ n) (S.a p p) :=
    u1.meromorphicAt.div (AnalyticAt.meromorphicAt (by fun_prop))
  refine h1.congr ?_
  filter_upwards [u3, self_mem_nhdsWithin] with z h2 h3
  rw [← h2, mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.2 h3))]

/-- The graph function, with its algebra. -/
structure Dat (S : RS M) where
  p : M
  x : M → ℂ
  y : M → ℂ
  h : ℂ[X]
  hx : ∀ q, q ≠ p → HolAt S x q
  hy : ∀ q, q ≠ p → HolAt S y q
  lx : Lv S p x 2 1
  ly : Lv S p y 5 1
  hd : h.natDegree = 5
  rel : ∀ q, q ≠ p → y q ^ 2 = h.eval (x q)
  sur : ∀ a b : ℂ, b ^ 2 = h.eval a → b ≠ 0 → ∃ q, q ≠ p ∧ x q = a ∧ y q = b
  inj : ∀ q q', q ≠ p → q' ≠ p → x q = x q' → y q = y q' → y q ≠ 0 → q = q'
  A : ℂ[X]
  B : ℂ[X]
  D : ℂ[X]
  G : ℂ[X]
  hA : A ≠ 0
  hG : G ≠ 0
  disc : B ^ 2 - 4 * A * D = h * G ^ 2

namespace Dat
variable (E : Dat S)

/-- The root of the quadratic equation. -/
noncomputable def g (q : M) : ℂ := (-E.B.eval (E.x q) + E.y q * E.G.eval (E.x q)) / (2 * E.A.eval (E.x q))

lemma disc' (a : ℂ) : E.B.eval a ^ 2 - 4 * E.A.eval a * E.D.eval a = E.h.eval a * E.G.eval a ^ 2 := by
  have := congrArg (Polynomial.eval a) E.disc
  simpa using this

lemma root {q : M} (hq : q ≠ E.p) (hA : E.A.eval (E.x q) ≠ 0) :
    2 * E.A.eval (E.x q) * E.g q + E.B.eval (E.x q) = E.y q * E.G.eval (E.x q) ∧
      E.A.eval (E.x q) * E.g q ^ 2 + E.B.eval (E.x q) * E.g q + E.D.eval (E.x q) = 0 := by
  have h1 : 2 * E.A.eval (E.x q) * E.g q + E.B.eval (E.x q) = E.y q * E.G.eval (E.x q) := by
    rw [g, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hA)]; ring
  refine ⟨h1, ?_⟩
  have h2 := E.disc' (E.x q)
  rw [← E.rel q hq] at h2
  have h3 : 4 * E.A.eval (E.x q) * (E.A.eval (E.x q) * E.g q ^ 2 + E.B.eval (E.x q) * E.g q + E.D.eval (E.x q)) = 0 := by
    linear_combination (2 * E.A.eval (E.x q) * E.g q + E.B.eval (E.x q) + E.y q * E.G.eval (E.x q)) * h1 - h2
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (by norm_num) hA)

lemma mer (v : M) : MeromorphicAt (fun z => E.g ((S.a v).symm z)) (S.a v v) := by
  have hxm : MeromorphicAt (fun z => E.x ((S.a v).symm z)) (S.a v v) := by
    by_cases hv : v = E.p
    · rw [hv]; exact lv_mer E.lx
    · exact AnalyticAt.meromorphicAt (E.hx v hv)
  have hym : MeromorphicAt (fun z => E.y ((S.a v).symm z)) (S.a v v) := by
    by_cases hv : v = E.p
    · rw [hv]; exact lv_mer E.ly
    · exact AnalyticAt.meromorphicAt (E.hy v hv)
  exact ((mer_poly hxm E.B).neg.add (hym.mul (mer_poly hxm E.G))).div ((MeromorphicAt.const 2 _).mul (mer_poly hxm E.A))

lemma pne (t : ℂ) : E.D + C t * E.B + C (t ^ 2) * E.A ≠ 0 := fun h => by
  refine parity (T := E.B + C (2 * t) * E.A) E.hd E.hG ?_
  rw [← E.disc]
  have h1 : E.D = -(C t * E.B + C (t ^ 2) * E.A) := by linear_combination h
  rw [h1]; simp only [C_mul, C_pow, map_ofNat]; ring

/-- The graph function is nowhere locally constant. -/
lemma nonc [T2Space M] [ConnectedSpace M] (c : ℂ) (v : M) : ∀ᶠ q in 𝓝[≠] v, E.g q ≠ c := by
  have hp : ∀ᶠ q in 𝓝[≠] v, q ≠ E.p := by
    by_cases hv : v = E.p
    · rw [hv]; exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hv)
  filter_upwards [hp, poly_iso E.hx E.lx E.hA v, poly_iso E.hx E.lx (E.pne c) v] with q h1 h2 h3 h4
  have h5 := (E.root h1 h2).2
  rw [h4] at h5
  refine h3 ?_
  simp only [eval_add, eval_mul, eval_C]; linear_combination h5
end Dat

/-- The map to the sphere. -/
structure Ext (E : Dat S) where
  f : M → Sp
  fh : ∀ q, HolAt S E.g q → f q = (E.g q : Sp)
  alt : ∀ v, (∃ m : ℂ → ℂ, AnalyticAt ℂ m (S.a v v) ∧ (∀ᶠ z in 𝓝 (S.a v v), f ((S.a v).symm z) = (m z : Sp)) ∧ ∀ᶠ z in 𝓝[≠] (S.a v v), E.g ((S.a v).symm z) = m z) ∨
      ∃ s : ℂ → ℂ, AnalyticAt ℂ s (S.a v v) ∧ s (S.a v v) = 0 ∧ (∀ᶠ z in 𝓝 (S.a v v), f ((S.a v).symm z) = iv (s z : Sp)) ∧
        ∀ᶠ z in 𝓝[≠] (S.a v v), s z ≠ 0 ∧ E.g ((S.a v).symm z) = (s z)⁻¹

lemma ext_ex (E : Dat S) : Nonempty (Ext E) := by
  obtain ⟨f, h1, h2⟩ := ext_map E.mer
  exact ⟨⟨f, h1, h2⟩⟩

namespace Ext
variable {E : Dat S} (F : Ext E)

lemma at_pt {v : M} {φ : ℂ → Sp} (h : ∀ᶠ z in 𝓝 (S.a v v), F.f ((S.a v).symm z) = φ z) : F.f v = φ (S.a v v) := by
  have := h.self_of_nhds; rwa [(S.a v).left_inv (S.mem v)] at this

/-- The map is open. -/
lemma op [T2Space M] [ConnectedSpace M] (v : M) : 𝓝 (F.f v) ≤ map F.f (𝓝 v) := by
  have hz := (S.a v).map_source (S.mem v)
  have e : map F.f (𝓝 v) = map (fun z => F.f ((S.a v).symm z)) (𝓝 (S.a v v)) := by
    have h1 := (S.a v).symm.map_nhds_eq (x := S.a v v) hz
    rw [(S.a v).left_inv (S.mem v)] at h1
    rw [← h1, map_map]; rfl
  have cst : ∀ m : ℂ → ℂ, AnalyticAt ℂ m (S.a v v) → (∀ c, ¬ ∀ᶠ z in 𝓝 (S.a v v), m z = c) → 𝓝 (m (S.a v v)) ≤ map m (𝓝 (S.a v v)) := fun m hm h =>
    hm.eventually_constant_or_nhds_le_map_nhds.resolve_left (h _)
  rcases F.alt v with ⟨m, m1, m2, m3⟩ | ⟨s, s1, s2, s3, s4⟩
  · rw [e, map_congr (m2 : (fun z => F.f ((S.a v).symm z)) =ᶠ[𝓝 (S.a v v)] fun z => (m z : Sp)), F.at_pt m2, OnePoint.nhds_coe_eq]
    have h1 := cst m m1 fun c hc => by
      have h2 := (ev_chart' (S := S) v).1 (E.nonc c v)
      obtain ⟨z, a1, a2, a3⟩ := (h2.and (m3.and (hc.filter_mono nhdsWithin_le_nhds))).exists
      exact a1 (a2.trans a3)
    exact (map_mono h1).trans (by rw [map_map]; rfl)
  · rw [e, map_congr (s3 : (fun z => F.f ((S.a v).symm z)) =ᶠ[𝓝 (S.a v v)] fun z => iv (s z : Sp)), F.at_pt s3]
    have h1 := cst s s1 fun c hc => by
      have h0 := hc.self_of_nhds
      obtain ⟨z, a1, a2⟩ := (s4.and (hc.filter_mono nhdsWithin_le_nhds)).exists
      exact a1.1 (by rw [a2, ← h0, s2])
    have h2 : 𝓝 (iv (s (S.a v v) : Sp)) = map iv (𝓝 (s (S.a v v) : Sp)) := (ivh.map_nhds_eq ((s (S.a v v) : ℂ) : Sp)).symm
    rw [h2, OnePoint.nhds_coe_eq]
    exact (map_mono (map_mono h1)).trans (by rw [map_map, map_map]; rfl)

/-- **The degree bound.** -/
lemma deg [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ} (nA : E.A.natDegree ≤ n) (nB : E.B.natDegree ≤ n) (nD : E.D.natDegree ≤ n) (y0 : Sp) :
    {z | F.f z = y0}.ncard ≤ n := by
  classical
  by_contra! hlt
  obtain ⟨T, hT, hTc⟩ := Set.exists_subset_card_eq (show n + 1 ≤ {z | F.f z = y0}.ncard from hlt)
  have hTf : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨U, hU, hUd⟩ := hTf.t2_separation
  have hT0 : E.A * E.G * E.h ≠ 0 := mul_ne_zero (mul_ne_zero E.hA E.hG) fun h => by have := E.hd; rw [h] at this; simp at this
  let F0 : Set M := {q | q = E.p ∨ (E.A * E.G * E.h).eval (E.x q) = 0}
  have F0f : F0.Finite := fin_iso _ fun v => by
    have hp : ∀ᶠ q in 𝓝[≠] v, q ≠ E.p := by
      by_cases hv : v = E.p
      · rw [hv]; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hv)
    filter_upwards [hp, poly_iso E.hx E.lx hT0 v] with q h1 h2 h3
    exact h3.elim h1 h2
  let Bd : Set Sp := F.f '' F0 ∪ {OnePoint.infty}
  have Bf : Bd.Finite := (F0f.image _).union (finite_singleton _)
  have N : ⋂ q ∈ T, F.f '' U q ∈ 𝓝 y0 := (biInter_mem hTf).2 fun q hq => by
    have h1 := F.op q (image_mem_map ((hU q).2.mem_nhds (hU q).1))
    rwa [show F.f q = y0 from hT hq] at h1
  have N2 : ∀ᶠ t in 𝓝[≠] y0, t ∉ Bd := by
    have h1 : (Bd \ {y0})ᶜ ∈ 𝓝 y0 := (Bf.subset diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t h2 h3 h4 using h2 ⟨h4, h3⟩
  haveI := nb (mRS Sp) y0
  obtain ⟨t, h1, h2⟩ := ((show ∀ᶠ t in 𝓝[≠] y0, t ∈ ⋂ q ∈ T, F.f '' U q from nhdsWithin_le_nhds N).and N2).exists
  have h3 : ∀ q ∈ T, ∃ r ∈ U q, F.f r = t := fun q hq => mem_iInter₂.1 h1 q hq
  choose! r r1 r2 using h3
  have ht : t ≠ OnePoint.infty := fun h => h2 (Or.inr h)
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ht
  have good : ∀ q ∈ T, r q ≠ E.p ∧ E.A.eval (E.x (r q)) ≠ 0 ∧ E.G.eval (E.x (r q)) ≠ 0 ∧ E.h.eval (E.x (r q)) ≠ 0 ∧ E.g (r q) = c := fun q hq => by
    have k1 : r q ∉ F0 := fun h => h2 (Or.inl ⟨r q, h, r2 q hq⟩)
    have k2 : r q ≠ E.p := fun h => k1 (Or.inl h)
    have k3 : (E.A * E.G * E.h).eval (E.x (r q)) ≠ 0 := fun h => k1 (Or.inr h)
    rw [eval_mul, eval_mul] at k3
    have k4 := left_ne_zero_of_mul (left_ne_zero_of_mul k3)
    refine ⟨k2, k4, right_ne_zero_of_mul (left_ne_zero_of_mul k3), right_ne_zero_of_mul k3, ?_⟩
    have k5 : HolAt S E.g (r q) := by
      have hx := E.hx _ k2
      have hD : HolAt S (fun q => 2 * E.A.eval (E.x q)) (r q) := (HolAt.const 2 _).mul (hx.poly E.A)
      have hN : HolAt S (fun q => -E.B.eval (E.x q) + E.y q * E.G.eval (E.x q)) (r q) := (AnalyticAt.neg (hx.poly E.B)).add ((E.hy _ k2).mul (hx.poly E.G))
      refine AnalyticAt.div hN hD ?_
      simp only [(S.a (r q)).left_inv (S.mem (r q))]
      exact mul_ne_zero two_ne_zero k4
    have k6 := (F.fh _ k5).symm.trans (r2 q hq)
    exact OnePoint.coe_injective k6
  let P : ℂ[X] := E.D + C c * E.B + C (c ^ 2) * E.A
  have P0 : P ≠ 0 := E.pne c
  have Pd : P.natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le nD ?_)) ?_)
    · exact (natDegree_C_mul_le _ _).trans nB
    · exact (natDegree_C_mul_le _ _).trans nA
  have mp : ∀ q ∈ hTf.toFinset, E.x (r q) ∈ P.roots.toFinset := fun q hq => by
    obtain ⟨g1, g2, -, -, g5⟩ := good q (by simpa using hq)
    have := (E.root g1 g2).2
    rw [g5] at this
    rw [Multiset.mem_toFinset, mem_roots P0, IsRoot.def]
    simp only [P, eval_add, eval_mul, eval_C]; linear_combination this
  have inj : Set.InjOn (fun q => E.x (r q)) (hTf.toFinset : Set M) := fun q hq q' hq' he => by
    have hq : q ∈ T := by simpa using hq
    have hq' : q' ∈ T := by simpa using hq'
    have he : E.x (r q) = E.x (r q') := he
    obtain ⟨g1, g2, g3, g4, g5⟩ := good q hq
    obtain ⟨k1, k2, k3, k4, k5⟩ := good q' hq'
    have l1 := (E.root g1 g2).1
    have l2 := (E.root k1 k2).1
    rw [g5] at l1; rw [k5, ← he, l1] at l2
    have l3 := mul_right_cancel₀ g3 l2
    have l4 : E.y (r q) ≠ 0 := fun h => g4 (by rw [← E.rel _ g1, h]; ring)
    have l5 := E.inj _ _ g1 k1 he l3 l4
    by_contra hne
    exact (Set.disjoint_left.1 (hUd hq hq' hne) (r1 q hq)) (by rw [l5]; exact r1 q' hq')
  have c1 := Finset.card_le_card_of_injOn _ mp inj
  have c2 : hTf.toFinset.card = n + 1 := by rw [← Set.ncard_eq_toFinset_card T hTf]; exact hTc
  have c3 := (Multiset.toFinset_card_le P.roots).trans (card_roots' P)
  omega

end Ext
end Hyp2
end

/-! ### Part: Grf -/
section
open Set Topology Filter Function Complex Metric Polynomial
open scoped ContDiff Manifold
namespace Hyp2
open OMA.S_mo_293768 (CModel)

lemma pt_eq {f g : ℂ → ℂ} {z0 : ℂ} (hf : ContinuousAt f z0) (hg : ContinuousAt g z0) (h : ∀ᶠ z in 𝓝[≠] z0, f z = g z) : f z0 = g z0 :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h) (hg.tendsto.mono_left nhdsWithin_le_nhds)

lemma full_of {z0 : ℂ} {P : ℂ → Prop} (h1 : ∀ᶠ z in 𝓝[≠] z0, P z) (h2 : P z0) : ∀ᶠ z in 𝓝 z0, P z := by
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz
  by_cases hc : z = z0
  · rw [hc]; exact h2
  · exact hz hc

variable {M : Type} [TopologicalSpace M]

namespace Ext
variable {S : RS M} {E : Dat S} (F : Ext E)

/-- The equations near a point. -/
lemma loc [T2Space M] [ConnectedSpace M] {q : M} (hq : q ≠ E.p) : ∀ᶠ z in 𝓝[≠] (S.a q q),
    2 * E.A.eval (E.x ((S.a q).symm z)) * E.g ((S.a q).symm z) + E.B.eval (E.x ((S.a q).symm z)) = E.y ((S.a q).symm z) * E.G.eval (E.x ((S.a q).symm z)) ∧
      E.A.eval (E.x ((S.a q).symm z)) * E.g ((S.a q).symm z) ^ 2 + E.B.eval (E.x ((S.a q).symm z)) * E.g ((S.a q).symm z) + E.D.eval (E.x ((S.a q).symm z)) = 0 := by
  have h1 := (ev_chart' (S := S) q).1 (poly_iso E.hx E.lx E.hA q)
  have h2 := (ev_chart (S := S) (P := fun t => t ≠ E.p) (S.mem q)).1 (isOpen_ne.mem_nhds hq)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with z h3 h4 using E.root h4 h3

/-- Values and local equation at a finite point of the graph. -/
lemma fin_pt [T2Space M] [ConnectedSpace M] {q : M} (hq : q ≠ E.p) {v : ℂ} (hP : (E.D + C v * E.B + C (v ^ 2) * E.A).eval (E.x q) = 0)
    (hQ : (E.B + C (2 * v) * E.A).eval (E.x q) ≠ 0) (hy : E.y q * E.G.eval (E.x q) = (E.B + C (2 * v) * E.A).eval (E.x q)) :
    F.f q = (v : Sp) ∧ ∃ m : ℂ → ℂ, AnalyticAt ℂ m (S.a q q) ∧ m (S.a q q) = v ∧ (∀ᶠ z in 𝓝 (S.a q q), F.f ((S.a q).symm z) = (m z : Sp)) ∧
      ∀ᶠ z in 𝓝 (S.a q q), E.A.eval (E.x ((S.a q).symm z)) * m z ^ 2 + E.B.eval (E.x ((S.a q).symm z)) * m z + E.D.eval (E.x ((S.a q).symm z)) = 0 := by
  have aA := ((E.hx q hq).poly E.A).continuousAt
  have aB := ((E.hx q hq).poly E.B).continuousAt
  have aD := ((E.hx q hq).poly E.D).continuousAt
  have aG := ((E.hx q hq).poly E.G).continuousAt
  have ay := (E.hy q hq).continuousAt
  have L := E |> fun _ => loc (E := E) hq
  simp only [eval_add, eval_mul, eval_C] at hP hQ hy
  rcases F.alt q with ⟨m, m1, m2, m3⟩ | ⟨s, s1, s2, s3, s4⟩
  · have e1 := pt_eq ((((continuousAt_const (y := (2 : ℂ))).mul aA).mul m1.continuousAt).add aB) (ay.mul aG) (by
      filter_upwards [L, m3] with z h1 h2
      have := h1.1; rw [h2] at this; exact this)
    have h2 : ∀ᶠ z in 𝓝[≠] (S.a q q), E.A.eval (E.x ((S.a q).symm z)) * m z ^ 2 + E.B.eval (E.x ((S.a q).symm z)) * m z + E.D.eval (E.x ((S.a q).symm z)) = 0 := by
      filter_upwards [L, m3] with z h1 h2
      have := h1.2; rwa [h2] at this
    have e2 := pt_eq (((aA.mul (m1.continuousAt.pow 2)).add (aB.mul m1.continuousAt)).add aD) (continuousAt_const (y := (0 : ℂ))) h2
    have e2' := e2
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, (S.a q).left_inv (S.mem q)] at e1 e2
    have hm : m (S.a q q) = v := by
      have h3 : E.A.eval (E.x q) * (m (S.a q q) - v) = 0 := by linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * hy
      rcases mul_eq_zero.1 h3 with h4 | h4
      · rw [h4] at e2 hP hQ
        have h5 : (m (S.a q q) - v) * E.B.eval (E.x q) = 0 := by linear_combination e2 - hP
        exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right fun h => hQ (by rw [h]; ring))
      · exact sub_eq_zero.1 h4
    exact ⟨by rw [F.at_pt m2, hm], m, m1, hm, m2, full_of h2 e2'⟩
  · exfalso
    have e1 := pt_eq (ay.mul aG |>.add aB) (((continuousAt_const (y := (-2 : ℂ))).mul aD).mul s1.continuousAt) (by
      filter_upwards [L, s4] with z h1 h2
      obtain ⟨h3, h4⟩ := h1
      obtain ⟨h5, h6⟩ := h2
      rw [h6] at h3 h4
      change E.y _ * E.G.eval _ + E.B.eval _ = -2 * E.D.eval _ * s z
      rw [← h3]
      field_simp at h4 ⊢
      linear_combination 2 * h4)
    have e2 := pt_eq ((aA.add (aB.mul s1.continuousAt)).add (aD.mul (s1.continuousAt.pow 2))) (continuousAt_const (y := (0 : ℂ))) (by
      filter_upwards [L, s4] with z h1 h2
      obtain ⟨h3, h4⟩ := h1
      obtain ⟨h5, h6⟩ := h2
      rw [h6] at h4
      change E.A.eval _ + E.B.eval _ * s z + E.D.eval _ * s z ^ 2 = 0
      field_simp at h4
      linear_combination h4)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, (S.a q).left_inv (S.mem q), s2] at e1 e2
    refine hQ ?_
    linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * hy + v * e2

/-- Values and local equation at a point over infinity. -/
lemma inf_pt [T2Space M] [ConnectedSpace M] {q : M} (hq : q ≠ E.p) (hP : E.A.eval (E.x q) = 0) (hQ : E.B.eval (E.x q) ≠ 0)
    (hy : E.y q * E.G.eval (E.x q) = -E.B.eval (E.x q)) :
    F.f q = OnePoint.infty ∧ ∃ s : ℂ → ℂ, AnalyticAt ℂ s (S.a q q) ∧ s (S.a q q) = 0 ∧ (∀ᶠ z in 𝓝 (S.a q q), F.f ((S.a q).symm z) = iv (s z : Sp)) ∧
      ∀ᶠ z in 𝓝 (S.a q q), E.A.eval (E.x ((S.a q).symm z)) + s z * (E.B.eval (E.x ((S.a q).symm z)) + s z * E.D.eval (E.x ((S.a q).symm z))) = 0 := by
  have aA := ((E.hx q hq).poly E.A).continuousAt
  have aB := ((E.hx q hq).poly E.B).continuousAt
  have aG := ((E.hx q hq).poly E.G).continuousAt
  have ay := (E.hy q hq).continuousAt
  have L := loc (E := E) hq
  rcases F.alt q with ⟨m, m1, m2, m3⟩ | ⟨s, s1, s2, s3, s4⟩
  · exfalso
    have e1 := pt_eq ((((continuousAt_const (y := (2 : ℂ))).mul aA).mul m1.continuousAt).add aB) (ay.mul aG) (by
      filter_upwards [L, m3] with z h1 h2
      have := h1.1; rw [h2] at this; exact this)
    simp only [Pi.mul_apply, Pi.add_apply, (S.a q).left_inv (S.mem q)] at e1
    exact hQ (by linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * hy - m (S.a q q) * hP)
  · refine ⟨by rw [F.at_pt s3, s2, iv_zero], s, s1, s2, s3, full_of ?_ ?_⟩
    · filter_upwards [L, s4] with z h1 h2
      obtain ⟨h3, h4⟩ := h1
      obtain ⟨h5, h6⟩ := h2
      rw [h6] at h4
      field_simp at h4
      linear_combination h4
    · rw [s2, (S.a q).left_inv (S.mem q), hP]; ring

lemma cont : Continuous F.f := by
  refine cont_of_charts (S := S) fun v => ?_
  rcases F.alt v with ⟨m, m1, m2, -⟩ | ⟨s, s1, s2, s3, -⟩
  · exact (OnePoint.continuous_coe.continuousAt.comp m1.continuousAt).congr (m2.mono fun z hz => hz.symm)
  · exact ((iv_cont.comp OnePoint.continuous_coe).continuousAt.comp (f := s) s1.continuousAt).congr (s3.mono fun z hz => hz.symm)
end Ext

lemma ext_smooth [ChartedSpace ℂ M] [IsManifold CModel (⊤ : WithTop ℕ∞) M] {E : Dat (mRS M)} (F : Ext E) : ContMDiff CModel CModel (⊤ : WithTop ℕ∞) F.f := fun v => by
  rw [contMDiffAt_iff]
  refine ⟨F.cont.continuousAt, ?_⟩
  simp only [CModel, mfld_simps]
  rw [contDiffWithinAt_univ]
  rcases F.alt v with ⟨m, m1, m2, -⟩ | ⟨s, s1, s2, s3, -⟩
  · refine m1.contDiffAt.congr_of_eventuallyEq ?_
    have h1 := F.at_pt m2
    filter_upwards [m2] with z hz
    rw [h1, ch_coe]
    exact (congrArg c0 hz).trans (c0_coe _)
  · refine s1.contDiffAt.congr_of_eventuallyEq ?_
    have h1 := F.at_pt s3
    filter_upwards [s3] with z hz
    rw [h1, s2, iv_zero, ch_inf]
    refine (congrArg c1 hz).trans ?_
    rw [c1_app, iv_iv, c0_coe]

end Hyp2

open Hyp2 OMA.S_mo_293768 in
/-- **H1**: the hyperelliptic model and the realization of quadratic graphs. -/
theorem OMA.solution : OMA.R_mo_293768_R1.H1 := by
  intro M _ _ _ _ _ _ _ hM
  have hM' : Module.rank ℚ (H1q M) = 4 := hM
  obtain ⟨hf, hd⟩ := betti (mRS M) (n := 4) (by simpa using hM')
  obtain ⟨p, x, y, h, hx, hy, lx, ly, hm, hdeg, sqf, rel, sur, inj⟩ := model (S := mRS M) (by omega)
  refine ⟨h, hm, hdeg, sqf, fun n A B D G hA nA nB nD hG disc => ?_⟩
  let E : Dat (mRS M) := ⟨p, x, y, h, hx, hy, lx, ly, hdeg, rel, sur, inj, A, B, D, G, hA, hG, disc⟩
  obtain ⟨F⟩ := ext_ex E
  haveI : SecondCountableTopology Sp := ChartedSpace.secondCountable_of_sigmaCompact ℂ Sp
  refine ⟨Sp, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, spC, spM, F.f,
    fun o => o.elim OnePoint.infty ((↑) : ℂ → Sp), x, sp_h1, ext_smooth F, ?_, fun y0 => F.deg nA nB nD y0, ?_⟩
  · rintro (_ | a) (_ | b) hab
    · rfl
    · exact absurd hab.symm (OnePoint.coe_ne_infty b)
    · exact absurd hab (OnePoint.coe_ne_infty a)
    · exact congrArg some (OnePoint.coe_injective hab)
  · intro t a P Q R hP hQ
    have hdisc := E.disc' a
    change B.eval a ^ 2 - 4 * A.eval a * D.eval a = h.eval a * G.eval a ^ 2 at hdisc
    rcases t with _ | v
    · change A.eval a = 0 at hP
      change B.eval a ≠ 0 at hQ
      rw [hP] at hdisc
      have g0 : G.eval a ≠ 0 := fun h0 => hQ (by rw [h0] at hdisc; simpa using hdisc)
      obtain ⟨q, q1, q2, q3⟩ := sur a (-B.eval a / G.eval a) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 g0)]; linear_combination hdisc) (div_ne_zero (neg_ne_zero.2 hQ) g0)
      obtain ⟨f1, s, s1, s2, s3, s4⟩ := F.inf_pt (q := q) q1 (by change A.eval (x q) = 0; rw [q2, hP]) (by change B.eval (x q) ≠ 0; rwa [q2])
        (by change y q * G.eval (x q) = -B.eval (x q); rw [q2, q3, div_mul_cancel₀ _ g0])
      have hw : (fun b => chartAt ℂ (F.f q) (F.f ((chartAt ℂ q).symm b)) - chartAt ℂ (F.f q) (F.f q)) =ᶠ[𝓝 (chartAt ℂ q q)] s := by
        filter_upwards [s3] with z hz
        have h1 : F.f ((chartAt ℂ q).symm z) = iv (s z : Sp) := hz
        rw [h1, f1, ch_inf, c1_app, c1_app, iv_iv, iv_inf, c0_coe, c0_coe, sub_zero]
      refine ⟨q, q2, f1, fun b => x ((chartAt ℂ q).symm b), hx q q1, ?_, s1.congr hw.symm, by simp, ?_⟩
      · change x ((chartAt ℂ q).symm (chartAt ℂ q q)) = a
        rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]; exact q2
      · filter_upwards [hw, s4] with z h1 h2
        rw [h1]; exact h2
    · change (D + C v * B + C (v ^ 2) * A).eval a = 0 at hP
      change (B + C (2 * v) * A).eval a ≠ 0 at hQ
      have hQ2 : (B + C (2 * v) * A).eval a ^ 2 = h.eval a * G.eval a ^ 2 := by
        simp only [eval_add, eval_mul, eval_C] at hP ⊢
        linear_combination hdisc + 4 * A.eval a * hP
      have g0 : G.eval a ≠ 0 := fun h0 => hQ (by rw [h0] at hQ2; simpa using hQ2)
      obtain ⟨q, q1, q2, q3⟩ := sur a ((B + C (2 * v) * A).eval a / G.eval a) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 g0)]; exact hQ2) (div_ne_zero hQ g0)
      obtain ⟨f1, m, m1, m0, m2, m3⟩ := F.fin_pt (q := q) q1 (v := v) (by change (D + C v * B + C (v ^ 2) * A).eval (x q) = 0; rw [q2, hP]) (by change (B + C (2 * v) * A).eval (x q) ≠ 0; rwa [q2])
        (by change y q * G.eval (x q) = (B + C (2 * v) * A).eval (x q); rw [q2, q3, div_mul_cancel₀ _ g0])
      have hw : (fun b => chartAt ℂ (F.f q) (F.f ((chartAt ℂ q).symm b)) - chartAt ℂ (F.f q) (F.f q)) =ᶠ[𝓝 (chartAt ℂ q q)] fun z => m z - v := by
        filter_upwards [m2] with z hz
        have h1 : F.f ((chartAt ℂ q).symm z) = (m z : Sp) := hz
        rw [h1, f1, ch_coe, c0_coe, c0_coe]
      refine ⟨q, q2, f1, fun b => x ((chartAt ℂ q).symm b), hx q q1, ?_, (m1.sub analyticAt_const).congr hw.symm, by simp, ?_⟩
      · change x ((chartAt ℂ q).symm (chartAt ℂ q q)) = a
        rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]; exact q2
      · filter_upwards [hw, m3] with z h1 h2
        rw [h1]
        have h3 : A.eval (x ((chartAt ℂ q).symm z)) * m z ^ 2 + B.eval (x ((chartAt ℂ q).symm z)) * m z + D.eval (x ((chartAt ℂ q).symm z)) = 0 := h2
        change (D + C v * B + C (v ^ 2) * A).eval (x ((chartAt ℂ q).symm z)) + (m z - v) * ((B + C (2 * v) * A).eval (x ((chartAt ℂ q).symm z)) + (m z - v) * A.eval (x ((chartAt ℂ q).symm z))) = 0
        simp only [eval_add, eval_mul, eval_C]
        linear_combination h3
end
