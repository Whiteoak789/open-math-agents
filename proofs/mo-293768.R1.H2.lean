import OMAReductions.R_mo_293768_R1
import Mathlib

/-!
# Riemann-Hurwitz bound for maps from genus two to genus zero

Target: `mo-293768.R1.H2`, a step of the reduction `reductions/mo-293768.R1.lean`.
Question: https://mathoverflow.net/questions/293768

**The result is known.** It is the regular fibre theorem together with the upper bound in the Riemann-Hurwitz formula,
for a nonconstant holomorphic map from a compact Riemann surface with first Betti number 4 to one with first Betti
number 0. No novelty is claimed. This step alone does not construct the map asked for in the question, which also needs
the other two steps H1 and H3 of the reduction.

The proof does not use triangulations, degree theory or an Euler characteristic. Write `Om` for the space of
holomorphic forms and `h` for its dimension.

1. The operator `∂̄` has closed range. This uses the Cauchy transform in charts, normal families and Weyl's lemma
   (`RHz.closed_range`, `RHz.weak_sol'`).
2. Hence a family of principal parts comes from a meromorphic function as soon as its residue pairing with every
   holomorphic form vanishes (`RHz.mit`).
3. A holomorphic form whose periods have zero real part is zero, and a homomorphism on loops is determined by first homology.
   So `2 h` is at most the first Betti number (`RHz.per_inj`, `RHz.om_dim`). Here this gives `h ≤ 2` on the source and
   `h = 0` on the target.
4. Let `F` have simple poles at `d` points and no others, and let `dF` vanish to order at least `r x` at the points of a
   finite set. Counting linear conditions on principal parts gives `∑ r x + 2 ≤ 2 h + 2 d` (`RHz.count`).
5. The critical points are isolated, so there is a regular value `y` with a finite nonempty fibre. By 2 and `h = 0` the
   target carries a function `G` whose only pole is a simple pole at `y`. Apply 4 to `F = G ∘ f` (`RHz.rh`).

The proof does not use the second countability hypotheses.

The parts marked as shared were written for the proof of `mo-373218.R1.H2.R1.H1.R1.H1` and are repeated here
without the lemmas that are not needed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-373218.R1.H2.R1.H1.R1.H1.lean
-/

/-! ### Part: Pln (shared) -/
section
open Set Topology Filter Function MeasureTheory Complex
open scoped ContDiff ComplexConjugate
namespace RHz

/-- The operator `∂/∂z̄`. -/
noncomputable def db (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2) * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)
/-- The operator `∂/∂z`. -/
noncomputable def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := (1/2) * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)

lemma db_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : db f z = db g z := by simp only [db, h.fderiv_eq]

lemma db_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y * g y) z = db f z * g z + f z * db g z := by
  simp only [db, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
lemma db_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    db (fun y => f y + g y) z = db f z + db g z := by
  simp only [db, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring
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




lemma cd_fd {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (v : ℂ) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
lemma cd_db {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (db f) z :=
  contDiffAt_const.mul ((cd_fd hf 1).add (contDiffAt_const.mul (cd_fd hf I)))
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

end RHz
end

/-! ### Part: Wey (shared) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate Convolution
namespace RHz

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

end RHz
end

/-! ### Part: Mea (shared) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace RHz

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

end RHz
end

/-! ### Part: Frm (shared) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace RHz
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

end RHz
end

/-! ### Part: Boc (shared) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace RHz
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


end RHz
end

/-! ### Part: Sol (shared) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace RHz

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


end RHz
end

/-! ### Part: Pol (shared) -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace RHz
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


end RHz
end

/-! ### Part: Pom -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate Convolution ENNReal
namespace RHz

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

end RHz
end

/-! ### Part: Mex -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace RHz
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

end RHz
end

/-! ### Part: Loc -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace RHz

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

end RHz
end

/-! ### Part: Clo -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal
namespace RHz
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

end RHz
end

/-! ### Part: Wks -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace
namespace RHz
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

end RHz
end

/-! ### Part: Mit -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace RHz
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

end RHz
end

/-! ### Part: Mlt -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace RHz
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

end RHz
end

/-! ### Part: Res -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff ComplexConjugate
namespace RHz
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

end RHz
end

/-! ### Part: Prm -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff
namespace RHz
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

end RHz
end

/-! ### Part: Hom -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Simplicial
namespace RHz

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

end RHz
end

/-! ### Part: Inj -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Simplicial unitInterval
namespace RHz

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

end RHz
end

/-! ### Part: Dim -/
section
open Set Topology Filter Function Complex Metric CategoryTheory AlgebraicTopology
open scoped ContDiff Simplicial
namespace RHz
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

/-- Extension of forms across finitely many points. -/
lemma glue [T2Space X] (B : Finset X) (W : X → ℂ → ℂ)
    (tr : ∀ i j z, z ∈ S.dom i j → (S.a i).symm z ∉ B → W i z = W j (S.T i j z) * deriv (S.T i j) z)
    (hol : ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ B → DifferentiableAt ℂ (W i) z)
    (ex : ∀ x ∈ B, ∃ k : ℂ → ℂ, AnalyticAt ℂ k (S.a x x) ∧ ∀ᶠ z in 𝓝 (S.a x x), z ≠ S.a x x → W x z = k z) :
    ∃ w ∈ Om S, ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ B → w i z = W i z := by
  classical
  choose! k hk1 hk2 using ex
  let v : X → ℂ := fun x => if x ∈ B then k x (S.a x x) else W x (S.a x x)
  let w : X → ℂ → ℂ := fun i z => if z ∈ (S.a i).target then v ((S.a i).symm z) * deriv (S.T i ((S.a i).symm z)) z else 0
  have self : ∀ i, ∀ z ∈ (S.a i).target, z ∈ S.dom i ((S.a i).symm z) := fun i z hz => ⟨hz, S.mem _⟩
  have out : ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ B → w i z = W i z := fun i z hz h => by
    simp only [w, v, if_pos hz, if_neg h]
    rw [tr i _ z (self i z hz) h]; rfl
  have near : ∀ i, ∀ z ∈ (S.a i).target, ∀ᶠ y in 𝓝 z, y ∈ (S.a i).target ∧ (y ≠ z → (S.a i).symm y ∉ B) := fun i z hz => by
    have h1 : ∀ᶠ x in 𝓝 ((S.a i).symm z), x ∉ B.erase ((S.a i).symm z) :=
      (B.erase ((S.a i).symm z)).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [(S.a i).open_target.mem_nhds hz, ((S.a i).symm.continuousAt hz).eventually h1] with y h2 h3
    refine ⟨h2, fun h4 h5 => h3 (Finset.mem_erase.2 ⟨fun h6 => h4 ?_, h5⟩)⟩
    exact (S.a i).symm.injOn h2 hz h6
  have hol' : ∀ i, ∀ z ∈ (S.a i).target, DifferentiableAt ℂ (w i) z := by
    intro i z hz
    by_cases h : (S.a i).symm z ∈ B
    · set x := (S.a i).symm z with hx
      have hd := self i z hz
      have hT : S.T i x z = S.a x x := rfl
      have e : w i =ᶠ[𝓝 z] fun y => k x (S.T i x y) * deriv (S.T i x) y := by
        have h1 : ∀ᶠ y in 𝓝 z, S.T i x y ≠ S.a x x → W x (S.T i x y) = k x (S.T i x y) :=
          (RS.T_hol hd).continuousAt.eventually (by rw [hT]; exact hk2 x h)
        filter_upwards [near i z hz, h1, (RS.dom_open i x).mem_nhds hd] with y h2 h3 h4
        by_cases hy : y = z
        · rw [hy]; simp only [w, v, if_pos hz, ← hx, if_pos h]; rw [hT]
        · rw [out i y h2.1 (h2.2 hy), tr i x y h4 (h2.2 hy), h3 fun h5 => hy (RS.T_inj i x h4 hd (by rw [h5, hT]))]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ e
      exact ((show DifferentiableAt ℂ (k x) (S.T i x z) by rw [hT]; exact (hk1 x h).differentiableAt).comp z (RS.T_hol hd)).mul (RS.T_hol' hd)
    · refine (hol i z hz h).congr_of_eventuallyEq ?_
      filter_upwards [near i z hz] with y h2
      refine out i y h2.1 ?_
      by_cases hy : y = z
      · rw [hy]; exact h
      · exact h2.2 hy
  refine ⟨w, ⟨⟨fun i z hz => cd_hol (by filter_upwards [(S.a i).open_target.mem_nhds hz] with y hy using hol' i y hy), fun i j z hz => ?_⟩, hol',
    fun i z hz => if_neg hz⟩, out⟩
  have tj : S.T i j z ∈ (S.a j).target := (S.a j).map_source hz.2
  have e : (S.a j).symm (S.T i j z) = (S.a i).symm z := (S.a j).left_inv hz.2
  simp only [w, if_pos hz.1, if_pos tj, e]
  rw [(T_coc hz (self i z hz.1)).2.2]; ring

end RHz
end

/-! ### Part: Cnt -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff
namespace RHz

/-- The coefficients of a principal part are determined. -/
lemma coef_zero {z0 : ℂ} (r : ℕ) : ∀ (j : ℕ → ℂ) (h : ℂ → ℂ), ContinuousAt h z0 →
    (∀ᶠ z in 𝓝[≠] z0, ∑ k ∈ Finset.range r, j k * ((z - z0) ^ (k + 1))⁻¹ + h z = 0) → ∀ k < r, j k = 0 := by
  induction r with
  | zero => intro j h _ _ k hk; omega
  | succ r ih =>
    intro j h hh he
    have key : j r = 0 := by
      let m : ℂ → ℂ := fun z => ∑ k ∈ Finset.range r, j k * (z - z0) ^ (r - k) + j r + (z - z0) ^ (r + 1) * h z
      have cm : ContinuousAt m z0 := by
        refine ContinuousAt.add (Continuous.continuousAt (by fun_prop)) (ContinuousAt.mul (Continuous.continuousAt (by fun_prop)) hh)
      have m0 : m z0 = j r := by
        simp only [m, sub_self]
        rw [Finset.sum_eq_zero fun k hk => by rw [zero_pow (by have := Finset.mem_range.1 hk; omega), mul_zero]]; simp
      have e : ∀ᶠ z in 𝓝[≠] z0, m z = 0 := by
        filter_upwards [he, self_mem_nhdsWithin] with z hz hne
        have hne' : z - z0 ≠ 0 := sub_ne_zero.2 hne
        rw [Finset.sum_range_succ] at hz
        have h1 : m z = (z - z0) ^ (r + 1) * (∑ k ∈ Finset.range r, j k * ((z - z0) ^ (k + 1))⁻¹ + j r * ((z - z0) ^ (r + 1))⁻¹ + h z) := by
          simp only [m]
          rw [mul_add, mul_add, Finset.mul_sum]
          congr 2
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.1 hk
            rw [show r + 1 = (r - k) + (k + 1) by omega, pow_add]; field_simp
          · field_simp
        rw [h1, hz, mul_zero]
      have t1 : Tendsto m (𝓝[≠] z0) (𝓝 (m z0)) := cm.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto m (𝓝[≠] z0) (𝓝 0) := tendsto_const_nhds.congr' (by filter_upwards [e] with z hz using hz.symm)
      rw [← m0]; exact tendsto_nhds_unique t1 t2
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | h1
    · refine ih j h hh ?_ k h1
      filter_upwards [he] with z hz
      rw [Finset.sum_range_succ, key] at hz; simpa using hz
    · rw [h1]; exact key

lemma taylor2 {f : ℂ → ℂ} {z0 : ℂ} (hf : AnalyticAt ℂ f z0) :
    ∃ m : ℂ → ℂ, AnalyticAt ℂ m z0 ∧ ∀ z, f z = f z0 + deriv f z0 * (z - z0) + (z - z0) ^ 2 * m z := by
  have ds : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g z0 → AnalyticAt ℂ (dslope g z0) z0 := fun {g} hg => by
    obtain ⟨p, hp⟩ := hg; exact hp.has_fpower_series_dslope_fslope.analyticAt
  refine ⟨dslope (dslope f z0) z0, ds (ds hf), fun z => ?_⟩
  have h1 := sub_smul_dslope f z0 z
  have h2 := sub_smul_dslope (dslope f z0) z0 z
  rw [dslope_same] at h2
  simp only [smul_eq_mul] at h1 h2
  linear_combination -h1 - (z - z0) * h2

variable {X : Type} [TopologicalSpace X] {S : RS X}

lemma ev_out [T2Space X] (B : Finset X) (x : X) : ∀ᶠ z in 𝓝[≠] (S.a x x), z ∈ (S.a x).target ∧ (S.a x).symm z ∉ B := by
  classical
  have h1 : ∀ᶠ y in 𝓝 ((S.a x).symm (S.a x x)), y ∉ B.erase x := by
    rw [(S.a x).left_inv (S.mem x)]
    exact (B.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  have hx := (S.a x).map_source (S.mem x)
  filter_upwards [nhdsWithin_le_nhds ((S.a x).open_target.mem_nhds hx), nhdsWithin_le_nhds (((S.a x).symm.continuousAt hx).eventually h1),
    self_mem_nhdsWithin] with z h2 h3 h4
  refine ⟨h2, fun h5 => h3 (Finset.mem_erase.2 ⟨fun h6 => h4 ?_, h5⟩)⟩
  have h7 := (S.a x).right_inv h2
  rw [h6] at h7; exact h7.symm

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

end RHz
end

/-! ### Part: Cou -/
section
open Set Topology Filter Function MeasureTheory Complex Metric
open scoped ContDiff
namespace RHz
variable {X : Type} [TopologicalSpace X] {S : RS X}

/-- Linear algebra of the last step. -/
lemma lin_count {U V : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (L : U →ₗ[ℂ] V) (ρ : V →ₗ[ℂ] ℂ) (h0 : ∀ u, ρ (L u) = 0) (hρ : ρ ≠ 0) :
    Module.finrank ℂ U + 1 ≤ Module.finrank ℂ (LinearMap.ker L) + Module.finrank ℂ V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := LinearMap.finrank_range_add_finrank_ker ρ
  have h3 : LinearMap.range L ≤ LinearMap.ker ρ := by rintro _ ⟨u, rfl⟩; exact h0 u
  have h4 := Submodule.finrank_mono h3
  have h5 : LinearMap.range ρ = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective hρ)
  rw [h5, finrank_top, Module.finrank_self] at h2
  omega

theorem count [T2Space X] [CompactSpace X] {h : ℕ} (hfin : Module.Finite ℂ (Om S)) (hh : Module.finrank ℂ (Om S) ≤ h)
    (P Z : Finset X) (hPZ : Disjoint P Z) (hPne : P.Nonempty) (F : X → ℂ) (r : X → ℕ) (hF : ∀ x ∉ P, HolAt S F x)
    (hP : ∀ p ∈ P, ∃ (c : ℂ) (q : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ q (S.a p p) ∧ ∀ᶠ z in 𝓝[≠] (S.a p p), F ((S.a p).symm z) = c * (z - S.a p p)⁻¹ + q z)
    (hZ : ∀ x ∈ Z, ∃ k : ℂ → ℂ, AnalyticAt ℂ k (S.a x x) ∧ ∀ᶠ z in 𝓝 (S.a x x), dd S F x z = (z - S.a x x) ^ r x * k z)
    (nz : ∀ x, ∀ᶠ z in 𝓝[≠] (S.a x x), dd S F x z ≠ 0) :
    ∑ x ∈ Z, r x + 2 ≤ 2 * h + 2 * P.card := by
  classical
  let B : Finset X := P ∪ Z
  have hBP : ∀ {x}, x ∉ B → x ∉ P := fun h1 h2 => h1 (Finset.mem_union_left _ h2)
  have hBZ : ∀ {x}, x ∉ B → x ∉ Z := fun h1 h2 => h1 (Finset.mem_union_right _ h2)
  have cuts : ∀ x, ∃ K : Cut S x, ∀ z ∈ tsupport K.χ, (S.a x).symm z ∈ ((B.erase x : Finset X) : Set X)ᶜ := fun x =>
    cut_ex S x ((B.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  choose K hK using cuts
  have hK' : ∀ p ∈ B, ∀ z ∈ tsupport (K p).χ, (S.a p).symm z ∈ B → (S.a p).symm z = p := fun p _ z hz h1 => by
    by_contra h2; exact hK p z hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h2, h1⟩))
  -- principal parts on `Z`
  let J := (Σ x : {x // x ∈ Z}, Fin (r x.1)) → ℂ
  let eta : J → X → ℂ → ℂ := fun j x z => if hx : x ∈ Z then ∑ k : Fin (r x), j ⟨⟨x, hx⟩, k⟩ * ep S x k z else 0
  have eta_pun : ∀ j x, Pun S x (eta j x) := fun j x => by
    by_cases hx : x ∈ Z
    · simp only [eta, dif_pos hx]
      exact pun_sum Finset.univ x (fun k : Fin (r x) => j ⟨⟨x, hx⟩, k⟩) (fun k => ep S x k) fun k => ep_pun x k
    · simp only [eta, dif_neg hx]; exact fun z _ => analyticAt_const
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  have tau_ex : ∀ i : (Σ x : {x // x ∈ Z}, Fin (r x.1)), ∃ t : Om S →ₗ[ℂ] ℂ, ∀ w, t w = pr (K i.1.1) (ep S i.1.1 i.2) w.1 := fun i => by
    obtain ⟨l, hl⟩ := formL (S := S) (al_cont (K i.1.1) (ep_pun i.1.1 i.2)) (al_cs _) ((al_sub _).trans (K i.1.1).sub)
    exact ⟨l.comp (Submodule.inclusion (show Om S ≤ FormSp S from fun w hw => hw.1)), fun w => hl _⟩
  choose tau htau using tau_ex
  let T : J →ₗ[ℂ] (Om S →ₗ[ℂ] ℂ) := Fintype.linearCombination ℂ tau
  have hT : ∀ j w, T j w = ∑ x ∈ Z, pr (K x) (eta j x) w.1 := fun j w => by
    have h0 : T j = ∑ i, j i • tau i := rfl
    have h1 : T j w = ∑ i, j i * tau i w := by rw [h0, LinearMap.sum_apply]; rfl
    rw [h1, Fintype.sum_sigma, ← Finset.sum_coe_sort Z]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : eta j x.1 = fun z => ∑ k : Fin (r x.1), j ⟨x, k⟩ * ep S x.1 k z := by
      funext z; simp only [eta, dif_pos x.2]
    rw [h2, pr_sum Finset.univ (K x.1) (fun k => j ⟨x, k⟩) (fun k => ep S x.1 k) (fun k => ep_pun x.1 k) w.2.1]
    exact Finset.sum_congr rfl fun k _ => by rw [htau]
  let N := Module.finrank ℂ (LinearMap.ker T)
  have hN : ∑ x ∈ Z, r x ≤ h + N := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 : Module.finrank ℂ J = ∑ x ∈ Z, r x := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]; simp only [Fintype.card_fin]
      exact Finset.sum_coe_sort Z r
    have h3 : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (Om S) := by
      refine (Submodule.finrank_le _).trans ?_
      exact (Subspace.dual_finrank_eq (K := ℂ) (V := Om S)).le
    omega
  let b := Module.finBasis ℂ (LinearMap.ker T)
  have gex : ∀ i : Fin N, ∃ g : X → ℂ, (∀ x ∉ Z, HolAt S g x) ∧ ∀ x ∈ Z, ∃ m : ℂ → ℂ, AnalyticAt ℂ m (S.a x x) ∧
      ∀ᶠ y in 𝓝 x, y ≠ x → g y = eta (b i).1 x (S.a x y) + m (S.a x y) := fun i =>
    mit Z K (eta (b i).1) (eta_pun _) fun w hw => by
      have h1 := hT (b i).1 ⟨w, hw⟩
      rw [LinearMap.mem_ker.1 (b i).2] at h1; exact h1.symm
  choose g hg1 hg2 using gex
  choose! mm hm1 hm2 using hg2
  have hg3 : ∀ i, ∀ x ∈ Z, ∀ᶠ z in 𝓝[≠] (S.a x x), g i ((S.a x).symm z) = eta (b i).1 x z + mm i x z := fun i x hx => by
    have h1 := (ev_chart (S := S) (S.mem x)).1 (hm2 i x hx)
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds ((S.a x).open_target.mem_nhds ((S.a x).map_source (S.mem x))), self_mem_nhdsWithin] with z h2 h3 h4
    rw [(S.a x).right_inv h3] at h2
    exact h2 fun h5 => h4 (by have h7 := (S.a x).right_inv h3; rw [h5] at h7; exact h7.symm)
  let U := Option (Fin N) → ℂ
  let G : U →ₗ[ℂ] (X → ℂ) := Fintype.linearCombination ℂ fun o : Option (Fin N) => o.elim (fun _ => 1) g
  have hG : ∀ c x, G c x = ∑ i, c (some i) * g i x + c none := fun c x => by
    have h0 : G c = ∑ o : Option (Fin N), c o • (o.elim (fun _ => 1) g : X → ℂ) := rfl
    rw [h0, Finset.sum_apply, Fintype.sum_option]; simp [add_comm]
  have Ghol : ∀ c, ∀ x ∉ Z, HolAt S (G c) x := fun c x hx => by
    have h1 : AnalyticAt ℂ (fun z => ∑ i, c (some i) * g i ((S.a x).symm z) + c none) (S.a x x) :=
      (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hg1 i x hx)).add analyticAt_const
    exact h1.congr (Eventually.of_forall fun z => (hG c _).symm)
  have pZ : ∀ p ∈ P, p ∉ Z := fun p hp hz => (Finset.disjoint_left.1 hPZ hp) hz
  choose! cc qq hc hq1 hq2 using hP
  -- values of `G` at the poles
  let L : U →ₗ[ℂ] (({p // p ∈ P} → ℂ) × ({p // p ∈ P} → ℂ)) :=
    { toFun := fun c => (fun p => G c p.1, fun p => deriv (fun z => G c ((S.a p.1).symm z)) (S.a p.1 p.1))
      map_add' := fun c d => by
        refine Prod.ext (funext fun p => by simp) (funext fun p => ?_)
        have h1 := (Ghol c p.1 (pZ _ p.2)).differentiableAt
        have h2 := (Ghol d p.1 (pZ _ p.2)).differentiableAt
        simp only [map_add, Pi.add_apply]
        exact deriv_fun_add h1 h2
      map_smul' := fun a c => by
        refine Prod.ext (funext fun p => by simp) (funext fun p => ?_)
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        exact deriv_const_mul_field a }
  let W : U → X → ℂ → ℂ := fun c i z => G c ((S.a i).symm z) * dd S F i z
  have Wtr : ∀ c i j z, z ∈ S.dom i j → (S.a i).symm z ∉ B → W c i z = W c j (S.T i j z) * deriv (S.T i j) z := fun c i j z hz h1 => by
    simp only [W]; rw [RS.T_symm hz, dd_tr hz (hF _ (hBP h1))]; ring
  have Whol : ∀ c i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ B → DifferentiableAt ℂ (W c i) z := fun c i z hz h1 =>
    ((hol_symm hz (Ghol c _ (hBZ h1))).mul (hol_symm hz (hF _ (hBP h1))).deriv).differentiableAt
  -- expansions at the poles
  have expP : ∀ c, ∀ p ∈ P, ∃ m : ℂ → ℂ, AnalyticAt ℂ m (S.a p p) ∧ ∀ᶠ z in 𝓝[≠] (S.a p p),
      W c p z = (-cc p * G c p * ep S p 1 z + -cc p * deriv (fun z => G c ((S.a p).symm z)) (S.a p p) * ep S p 0 z) + m z := fun c p hp => by
    obtain ⟨m, hm, hm'⟩ := taylor2 (Ghol c p (pZ p hp))
    refine ⟨fun z => -cc p * m z + G c ((S.a p).symm z) * deriv (qq p) z, (analyticAt_const.mul hm).add ((Ghol c p (pZ p hp)).mul (hq1 p hp).deriv), ?_⟩
    have h1 : ∀ᶠ z in 𝓝[≠] (S.a p p), dd S F p z = -cc p * ((z - S.a p p) ^ 2)⁻¹ + deriv (qq p) z := by
      filter_upwards [(eventually_eventually_nhdsWithin.2 (hq2 p hp)), nhdsWithin_le_nhds (hq1 p hp).eventually_analyticAt, self_mem_nhdsWithin] with z h2 h3 h4
      have h5 : (fun y => F ((S.a p).symm y)) =ᶠ[𝓝 z] fun y => cc p * (y - S.a p p)⁻¹ + qq p y := by
        rwa [(isOpen_compl_singleton).nhdsWithin_eq h4] at h2
      have h6 : z - S.a p p ≠ 0 := sub_ne_zero.2 h4
      have h7 : HasDerivAt (fun y => (y - S.a p p)⁻¹) (-1 / (z - S.a p p) ^ 2) z := ((hasDerivAt_id z).sub_const (S.a p p)).fun_inv h6
      rw [dd, h5.deriv_eq, ((h7.const_mul (cc p)).fun_add h3.differentiableAt.hasDerivAt).deriv]
      ring
    filter_upwards [h1, self_mem_nhdsWithin] with z h2 h3
    have h6 : z - S.a p p ≠ 0 := sub_ne_zero.2 h3
    have h7 := hm' z
    simp only [(S.a p).left_inv (S.mem p)] at h7
    simp only [W, h2, ep]
    rw [mul_add, h7]; field_simp; ring
  -- expansions at the zeros
  have expZ : ∀ c, ∀ x ∈ Z, ∃ m : ℂ → ℂ, AnalyticAt ℂ m (S.a x x) ∧ ∀ᶠ z in 𝓝[≠] (S.a x x), W c x z = m z := fun c x hx => by
    obtain ⟨k, hk, hk'⟩ := hZ x hx
    let A : Fin N → ℂ → ℂ := fun i z => ∑ l : Fin (r x), (b i).1 ⟨⟨x, hx⟩, l⟩ * (z - S.a x x) ^ (r x - 1 - l) + (z - S.a x x) ^ r x * mm i x z
    have hA : ∀ i, AnalyticAt ℂ (A i) (S.a x x) := fun i =>
      (Finset.analyticAt_fun_sum _ fun l _ => by fun_prop).add ((by fun_prop : AnalyticAt ℂ (fun z => (z - S.a x x) ^ r x) (S.a x x)).mul (hm1 i x hx))
    refine ⟨fun z => (∑ i, c (some i) * A i z + c none * (z - S.a x x) ^ r x) * k z,
      ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hA i)).add (by fun_prop)).mul hk, ?_⟩
    have h1 : ∀ᶠ z in 𝓝[≠] (S.a x x), ∀ i, g i ((S.a x).symm z) = eta (b i).1 x z + mm i x z := eventually_all.2 fun i => hg3 i x hx
    filter_upwards [h1, nhdsWithin_le_nhds hk', self_mem_nhdsWithin] with z h2 h3 h4
    have h6 : z - S.a x x ≠ 0 := sub_ne_zero.2 h4
    have h7 : ∀ i, (z - S.a x x) ^ r x * g i ((S.a x).symm z) = A i z := fun i => by
      rw [h2 i]; simp only [A, eta, dif_pos hx]
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      have hl := l.2
      simp only [ep]
      have : (z - S.a x x) ^ r x = (z - S.a x x) ^ (r x - 1 - l) * (z - S.a x x) ^ ((l : ℕ) + 1) := by rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    simp only [W, h3, hG, ← h7]
    rw [show (∑ i, c (some i) * ((z - S.a x x) ^ r x * g i ((S.a x).symm z))) = (z - S.a x x) ^ r x * ∑ i, c (some i) * g i ((S.a x).symm z) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  -- the residue relation
  let ρ : (({p // p ∈ P} → ℂ) × ({p // p ∈ P} → ℂ)) →ₗ[ℂ] ℂ :=
    (Fintype.linearCombination ℂ fun p : {p // p ∈ P} => -cc p.1 * ∫ z, al (K p.1) (ep S p.1 1) z).comp (LinearMap.fst ℂ _ _) +
    (Fintype.linearCombination ℂ fun p : {p // p ∈ P} => -cc p.1 * ∫ z, al (K p.1) (ep S p.1 0) z).comp (LinearMap.snd ℂ _ _)
  have ρ0 : ∀ c, ρ (L c) = 0 := fun c => by
    let e : X → ℂ → ℂ := fun p z => if p ∈ P then -cc p * G c p * ep S p 1 z + -cc p * deriv (fun z => G c ((S.a p).symm z)) (S.a p p) * ep S p 0 z else 0
    have he : ∀ p, Pun S p (e p) := fun p => by
      by_cases hp : p ∈ P
      · simp only [e, if_pos hp]
        exact fun z hz => (analyticAt_const.mul (ep_pun p 1 z hz)).add (analyticAt_const.mul (ep_pun p 0 z hz))
      · simp only [e, if_neg hp]; exact fun z _ => analyticAt_const
    have h1 := resid B K hK' e he (W c) (Wtr c) (Whol c) fun p hp => by
      by_cases hpP : p ∈ P
      · obtain ⟨m, h2, h3⟩ := expP c p hpP
        exact ⟨m, h2, by simp only [e, if_pos hpP]; exact eventually_nhdsWithin_iff.1 h3⟩
      · obtain ⟨m, h2, h3⟩ := expZ c p ((Finset.mem_union.1 hp).resolve_left hpP)
        exact ⟨m, h2, by simp only [e, if_neg hpP, zero_add]; exact eventually_nhdsWithin_iff.1 h3⟩
    have h2 : ∑ p ∈ Z, ∫ z, al (K p) (e p) z = 0 := Finset.sum_eq_zero fun p hp => by
      have : p ∉ P := fun h => pZ p h hp
      simp [al, e, this]
    rw [Finset.sum_union hPZ, h2, add_zero, ← Finset.sum_coe_sort P] at h1
    rw [← h1]
    simp only [ρ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, Fintype.linearCombination_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have i1 : ∀ k, Integrable (al (K p.1) (ep S p.1 k)) := fun k => (al_cont _ (ep_pun p.1 k)).integrable_of_hasCompactSupport (al_cs _)
    have h3 : ∀ z, al (K p.1) (e p.1) z = (-cc p.1 * G c p.1) * al (K p.1) (ep S p.1 1) z +
        (-cc p.1 * deriv (fun z => G c ((S.a p.1).symm z)) (S.a p.1 p.1)) * al (K p.1) (ep S p.1 0) z := fun z => by
      simp only [al, e, if_pos p.2]; ring
    simp only [h3]
    rw [integral_add ((i1 1).const_mul _) ((i1 0).const_mul _), integral_const_mul, integral_const_mul]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have ρne : ρ ≠ 0 := fun h1 => by
    obtain ⟨p, hp⟩ := hPne
    have h2 := LinearMap.congr_fun h1 (0, Pi.single ⟨p, hp⟩ 1)
    simp only [ρ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, map_zero, zero_add,
      Fintype.linearCombination_apply_single, LinearMap.zero_apply, al_simple] at h2
    simp [hc p hp, Real.pi_ne_zero] at h2
  have cnt := lin_count L ρ ρ0 ρne
  have fU : Module.finrank ℂ U = N + 1 := by rw [Module.finrank_fintype_fun_eq_card]; simp
  have fV : Module.finrank ℂ (({p // p ∈ P} → ℂ) × ({p // p ∈ P} → ℂ)) = P.card + P.card := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]; simp
  rw [fU, fV] at cnt
  -- forms from the kernel
  let u := Module.finBasis ℂ (LinearMap.ker L)
  have wex : ∀ l, ∃ w ∈ Om S, ∀ i, ∀ z ∈ (S.a i).target, (S.a i).symm z ∉ B → w i z = W (u l).1 i z := fun l =>
    glue B (W (u l).1) (Wtr _) (Whol _) fun x hx => by
      by_cases hxP : x ∈ P
      · obtain ⟨m, h2, h3⟩ := expP (u l).1 x hxP
        have h4 := LinearMap.mem_ker.1 (u l).2
        have h5 : G (u l).1 x = 0 := congrFun (congrArg Prod.fst h4) ⟨x, hxP⟩
        have h6 : deriv (fun z => G (u l).1 ((S.a x).symm z)) (S.a x x) = 0 := congrFun (congrArg Prod.snd h4) ⟨x, hxP⟩
        rw [h5, h6] at h3
        exact ⟨m, h2, eventually_nhdsWithin_iff.1 (h3.mono fun z hz => by rw [hz]; ring)⟩
      · obtain ⟨m, h2, h3⟩ := expZ (u l).1 x ((Finset.mem_union.1 hx).resolve_left hxP)
        exact ⟨m, h2, eventually_nhdsWithin_iff.1 h3⟩
  choose ww hw1 hw2 using wex
  have li : LinearIndependent ℂ fun l => (⟨ww l, hw1 l⟩ : Om S) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha' : ∑ l, a l • ww l = 0 := by
      have := congrArg Subtype.val ha
      simpa using this
    let c : U := ∑ l, a l • (u l).1
    have Gc : ∀ x, G c x = ∑ l, a l * G (u l).1 x := fun x => by simp [c, map_sum]
    have van : ∀ x, ∀ᶠ z in 𝓝[≠] (S.a x x), G c ((S.a x).symm z) = 0 := fun x => by
      filter_upwards [ev_out B x, nz x] with z h1 h2
      have h3 := congrFun (congrFun ha' x) z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
      have h4 : G c ((S.a x).symm z) * dd S F x z = 0 := by
        rw [Gc, Finset.sum_mul, ← h3]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hw2 l x z h1.1 h1.2]; simp only [W]; ring
      exact (mul_eq_zero.1 h4).resolve_right h2
    have bz : ∑ i, c (some i) • b i = 0 := by
      refine Subtype.ext (funext fun ⟨⟨x, hx⟩, k⟩ => ?_)
      let jj : ℕ → ℂ := fun k => if hk : k < r x then ∑ i, c (some i) * (b i).1 ⟨⟨x, hx⟩, ⟨k, hk⟩⟩ else 0
      have h1 : ∀ᶠ z in 𝓝[≠] (S.a x x), ∀ i, g i ((S.a x).symm z) = eta (b i).1 x z + mm i x z := eventually_all.2 fun i => hg3 i x hx
      have h2 := coef_zero (z0 := S.a x x) (r x) jj (fun z => ∑ i, c (some i) * mm i x z + c none)
        ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hm1 i x hx)).add analyticAt_const).continuousAt (by
          filter_upwards [van x, h1] with z h3 h4
          rw [hG] at h3
          rw [← h3, ← add_assoc]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range (fun k => jj k * ((z - S.a x x) ^ (k + 1))⁻¹) (r x)]
          simp only [h4, mul_add, Finset.sum_add_distrib]
          congr 1
          simp only [jj, eta, dif_pos hx, Fin.is_lt, dif_pos, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [ep]; ring) k k.2
      simp only [jj, dif_pos k.2] at h2
      have h5 : ((∑ i, c (some i) • b i : LinearMap.ker T) : J) = ∑ i, c (some i) • (b i).1 := by simp
      rw [h5, Finset.sum_apply]; exact h2
    have c1 : ∀ i, c (some i) = 0 := Fintype.linearIndependent_iff.1 b.linearIndependent _ bz
    have c2 : c none = 0 := by
      obtain ⟨p, -⟩ := hPne
      obtain ⟨z, hz⟩ := (van p).exists
      rw [hG] at hz; simpa [c1] using hz
    have c0 : c = 0 := funext fun o => by cases o with
      | none => exact c2
      | some i => exact c1 i
    have h9 : ∑ l, a l • u l = 0 := Subtype.ext (by simpa using c0)
    exact Fintype.linearIndependent_iff.1 u.linearIndependent a h9
  have h1 := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  omega

end RHz
end

/-! ### Part: Rhf -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff
namespace RHz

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

/-- A map in the charts at a point and its image. -/
noncomputable def psi (S : RS X) (S' : RS Y) (f : X → Y) (x : X) (z : ℂ) : ℂ := S'.a (f x) (f ((S.a x).symm z))

variable {f : X → Y}

lemma psi_rel (hf : Continuous f) (hol : ∀ x, AnalyticAt ℂ (psi S S' f x) (S.a x x)) {v x : X} (hx : x ∈ (S.a v).source) (hfx : f x ∈ (S'.a (f v)).source) :
    deriv (psi S S' f v) (S.a v x) = 0 ↔ deriv (psi S S' f x) (S.a x x) = 0 := by
  have hz : S.a v x ∈ S.dom v x := RS.mem_dom hx (S.mem x)
  have hT : S.T v x (S.a v x) = S.a x x := RS.T_ap x hx
  have hp : psi S S' f x (S.a x x) = S'.a (f x) (f x) := by rw [psi, (S.a x).left_inv (S.mem x)]
  have hy : psi S S' f x (S.a x x) ∈ S'.dom (f x) (f v) := by rw [hp]; exact RS.mem_dom (S'.mem _) hfx
  have hc : ContinuousAt (fun z => f ((S.a v).symm z)) (S.a v x) :=
    hf.continuousAt.comp ((S.a v).symm.continuousAt ((S.a v).map_source hx))
  have e : psi S S' f v =ᶠ[𝓝 (S.a v x)] fun z => S'.T (f x) (f v) (psi S S' f x (S.T v x z)) := by
    filter_upwards [(RS.dom_open v x).mem_nhds hz, hc.eventually ((S'.a (f x)).open_source.mem_nhds (by simp only [(S.a v).left_inv hx]; exact S'.mem _))] with z h1 h2
    simp only [psi]
    rw [RS.T_symm h1, RS.T_ap _ h2]
  have d1 : HasDerivAt (fun z => S'.T (f x) (f v) (psi S S' f x (S.T v x z)))
      (deriv (S'.T (f x) (f v)) (psi S S' f x (S.a x x)) * (deriv (psi S S' f x) (S.a x x) * deriv (S.T v x) (S.a v x))) (S.a v x) := by
    have h1 := (RS.T_hol hz).hasDerivAt
    have h2 : HasDerivAt (psi S S' f x) (deriv (psi S S' f x) (S.a x x)) (S.T v x (S.a v x)) := by rw [hT]; exact (hol x).differentiableAt.hasDerivAt
    have h3 : HasDerivAt (S'.T (f x) (f v)) (deriv (S'.T (f x) (f v)) (psi S S' f x (S.a x x))) (psi S S' f x (S.T v x (S.a v x))) := by
      rw [hT]; exact (RS.T_hol hy).hasDerivAt
    have h4 : HasDerivAt (fun z => psi S S' f x (S.T v x z)) (deriv (psi S S' f x) (S.a x x) * deriv (S.T v x) (S.a v x)) (S.a v x) := h2.comp _ h1
    exact HasDerivAt.comp (h₂ := S'.T (f x) (f v)) (h := fun z => psi S S' f x (S.T v x z)) (S.a v x) h3 h4
  rw [e.deriv_eq, d1.deriv]
  simp [RS.T_ne hy, RS.T_ne hz]

/-- Either the derivative is nonzero outside isolated points, or the map is constant. -/
lemma psi_dich [T2Space X] [ConnectedSpace X] [T2Space Y] (hf : Continuous f) (hol : ∀ x, AnalyticAt ℂ (psi S S' f x) (S.a x x)) (hne : ∃ p q, f p ≠ f q) :
    ∀ v, ∀ᶠ x in 𝓝[≠] v, deriv (psi S S' f x) (S.a x x) ≠ 0 := by
  have tr : ∀ v, ∀ᶠ x in 𝓝 v, (deriv (psi S S' f v) (S.a v x) = 0 ↔ deriv (psi S S' f x) (S.a x x) = 0) := fun v => by
    filter_upwards [(S.a v).open_source.mem_nhds (S.mem v), hf.continuousAt.eventually ((S'.a (f v)).open_source.mem_nhds (S'.mem _))] with x h1 h2
      using psi_rel hf hol h1 h2
  have dz : ∀ v, (∀ᶠ x in 𝓝[≠] v, deriv (psi S S' f v) (S.a v x) = 0) ∨ ∀ᶠ x in 𝓝[≠] v, deriv (psi S S' f v) (S.a v x) ≠ 0 := fun v => by
    have r : ∀ᶠ z in 𝓝[≠] (S.a v v), z ∈ (S.a v).target := nhdsWithin_le_nhds ((S.a v).open_target.mem_nhds ((S.a v).map_source (S.mem v)))
    rcases (hol v).deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · left; rw [ev_chart' (S := S)]
      filter_upwards [nhdsWithin_le_nhds h, r] with z h1 h2; rw [(S.a v).right_inv h2]; exact h1
    · right; rw [ev_chart' (S := S)]
      filter_upwards [h, r] with z h1 h2; rw [(S.a v).right_inv h2]; exact h1
  refine (dich (fun x => deriv (psi S S' f x) (S.a x x) = 0) fun v => ?_).resolve_left fun hall => ?_
  · rcases dz v with h | h
    · left; filter_upwards [h, nhdsWithin_le_nhds (tr v)] with x h1 h2 using h2.1 h1
    · right; filter_upwards [h, nhdsWithin_le_nhds (tr v)] with x h1 h2 using fun h3 => h1 (h2.2 h3)
  · have lc : IsLocallyConstant f := by
      refine (IsLocallyConstant.iff_eventually_eq f).2 fun v => ?_
      have h1 : ∀ᶠ x in 𝓝[≠] v, deriv (psi S S' f v) (S.a v x) = 0 := by
        filter_upwards [hall v, nhdsWithin_le_nhds (tr v)] with x h1 h2 using h2.2 h1
      rw [ev_chart' (S := S)] at h1
      have r : ∀ᶠ z in 𝓝[≠] (S.a v v), z ∈ (S.a v).target := nhdsWithin_le_nhds ((S.a v).open_target.mem_nhds ((S.a v).map_source (S.mem v)))
      have h2 : ∀ᶠ z in 𝓝[≠] (S.a v v), deriv (psi S S' f v) z = 0 := by
        filter_upwards [h1, r] with z h3 h4; rwa [(S.a v).right_inv h4] at h3
      have h3 : ∀ᶠ z in 𝓝 (S.a v v), deriv (psi S S' f v) z = 0 :=
        ((hol v).deriv.frequently_zero_iff_eventually_zero).1 h2.frequently
      obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and (hol v).eventually_analyticAt)
      have h4 : ∀ z ∈ ball (S.a v v) e, psi S S' f v z = psi S S' f v (S.a v v) := fun z hz =>
        isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (S.a v v) e).isPreconnected
          (fun z hz => (hb z hz).2.differentiableAt.differentiableWithinAt) (fun z hz => (hb z hz).1) hz (mem_ball_self he)
      filter_upwards [((S.a v).continuousAt (S.mem v)).eventually (ball_mem_nhds _ he), (S.a v).open_source.mem_nhds (S.mem v),
        hf.continuousAt.eventually ((S'.a (f v)).open_source.mem_nhds (S'.mem _))] with x h5 h6 h7
      have h8 := h4 _ h5
      simp only [psi, (S.a v).left_inv h6, (S.a v).left_inv (S.mem v)] at h8
      exact (S'.a (f v)).injOn h7 (S'.mem _) h8
    obtain ⟨p, q, hpq⟩ := hne
    exact hpq (lc.apply_eq_of_preconnectedSpace p q)

/-- The normal form at a point. -/
lemma nform (hol : ∀ x, AnalyticAt ℂ (psi S S' f x) (S.a x x)) {x : X} (hnc : ∀ᶠ y in 𝓝[≠] x, deriv (psi S S' f y) (S.a y y) ≠ 0) (hf : Continuous f) :
    ∃ (n : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u (S.a x x) ∧ u (S.a x x) ≠ 0 ∧
      (∀ᶠ z in 𝓝 (S.a x x), psi S S' f x z - S'.a (f x) (f x) = (z - S.a x x) ^ (n + 1) * u z) ∧
      analyticOrderAt (fun z => psi S S' f x z - S'.a (f x) (f x)) (S.a x x) = ((n + 1 : ℕ) : ℕ∞) := by
  have ha : AnalyticAt ℂ (fun z => psi S S' f x z - S'.a (f x) (f x)) (S.a x x) := (hol x).sub analyticAt_const
  have h0 : psi S S' f x (S.a x x) - S'.a (f x) (f x) = 0 := by rw [psi, (S.a x).left_inv (S.mem x), sub_self]
  have ht : analyticOrderAt (fun z => psi S S' f x z - S'.a (f x) (f x)) (S.a x x) ≠ ⊤ := fun h => by
    rw [analyticOrderAt_eq_top] at h
    have h1 : ∀ᶠ z in 𝓝 (S.a x x), deriv (psi S S' f x) z = 0 := by
      filter_upwards [h.eventually_nhds] with z hz
      have h2 : psi S S' f x =ᶠ[𝓝 z] fun _ => S'.a (f x) (f x) := hz.mono fun y hy => sub_eq_zero.1 hy
      rw [h2.deriv_eq, deriv_const]
    have h2 : ∀ᶠ y in 𝓝 x, deriv (psi S S' f x) (S.a x y) = 0 := ((S.a x).continuousAt (S.mem x)).eventually h1
    haveI : (𝓝[≠] x).NeBot := by
      by_contra hb
      rw [not_neBot] at hb
      have h5 : ∀ᶠ z in 𝓝[≠] (S.a x x), False := (ev_chart' (S := S) (P := fun _ => False) x).1 (by rw [hb]; exact eventually_bot)
      exact h5.exists.choose_spec
    have h7 : ∀ᶠ y in 𝓝[≠] x, False := by
      filter_upwards [hnc, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds ((S.a x).open_source.mem_nhds (S.mem x)),
        nhdsWithin_le_nhds (hf.continuousAt.eventually ((S'.a (f x)).open_source.mem_nhds (S'.mem _)))] with y h3 h4 h5 h6
      exact h3 ((psi_rel hf hol h5 h6).1 h4)
    exact h7.exists.choose_spec
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
  have hm0 : m ≠ 0 := fun h => by
    rw [h] at hm
    exact (ha.analyticOrderAt_ne_zero.2 h0) hm.symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  obtain ⟨u, h1, h2, h3⟩ := (ha.analyticOrderAt_eq_natCast).1 hm.symm
  exact ⟨n, u, h1, h2, by simpa [smul_eq_mul] using h3, hm.symm⟩

end RHz
end

/-! ### Part: Rhm -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff
namespace RHz

/-- The derivative near a simple pole does not vanish. -/
lemma pole_dd {φ q : ℂ → ℂ} {z0 c : ℂ} (hc : c ≠ 0) (hq : AnalyticAt ℂ q z0) (h : ∀ᶠ z in 𝓝[≠] z0, φ z = c * (z - z0)⁻¹ + q z) :
    ∀ᶠ z in 𝓝[≠] z0, deriv φ z ≠ 0 := by
  have h1 : ContinuousAt (fun z => -c + (z - z0) ^ 2 * deriv q z) z0 :=
    continuousAt_const.add ((Continuous.continuousAt (by fun_prop)).mul hq.deriv.continuousAt)
  have h2 : ∀ᶠ z in 𝓝 z0, -c + (z - z0) ^ 2 * deriv q z ≠ 0 := h1.eventually_ne (by simpa using hc)
  filter_upwards [eventually_eventually_nhdsWithin.2 h, nhdsWithin_le_nhds hq.eventually_analyticAt, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z h3 h4 h5 h6
  have h7 : φ =ᶠ[𝓝 z] fun y => c * (y - z0)⁻¹ + q y := by rwa [(isOpen_compl_singleton).nhdsWithin_eq h6] at h3
  have h8 : z - z0 ≠ 0 := sub_ne_zero.2 h6
  have h9 : HasDerivAt (fun y => (y - z0)⁻¹) (-1 / (z - z0) ^ 2) z := ((hasDerivAt_id z).sub_const z0).fun_inv h8
  rw [h7.deriv_eq, ((h9.const_mul c).fun_add h4.differentiableAt.hasDerivAt).deriv]
  intro h10
  refine h5 ?_
  field_simp at h10
  linear_combination h10

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : RS X} {S' : RS Y}

/-- **Riemann-Hurwitz**, upper bound, for a source of genus two and a target of genus zero. -/
theorem rh [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] (S : RS X) (S' : RS Y) {f : X → Y} (hf : Continuous f)
    (hol : ∀ x, AnalyticAt ℂ (psi S S' f x) (S.a x x)) (hne : ∃ p q, f p ≠ f q)
    (hX : Module.rank ℚ (H1q X) = 4) (hY : Module.rank ℚ (H1q Y) = 0) :
    ∃ (y : Y) (d : ℕ) (r : X → ℕ), ({z | f z = y}.Finite ∧ {z | f z = y}.ncard = d) ∧
      (∀ z, f z = y → analyticOrderAt (fun t => psi S S' f z t - S'.a (f z) (f z)) (S.a z z) = 1) ∧
      (∀ z, analyticOrderAt (fun t => psi S S' f z t - S'.a (f z) (f z)) (S.a z z) = ((r z + 1 : ℕ) : ℕ∞)) ∧
      ∀ s : Finset X, ∑ z ∈ s, r z ≤ 2 * d + 2 := by
  classical
  have hnc := psi_dich hf hol hne
  choose r u hu1 hu2 hu3 hu4 using fun x => nform hol (hnc x) hf
  have psi0 : ∀ x, psi S S' f x (S.a x x) = S'.a (f x) (f x) := fun x => by rw [psi, (S.a x).left_inv (S.mem x)]
  have ud : ∀ x, ∀ᶠ z in 𝓝 (S.a x x), deriv (psi S S' f x) z = (z - S.a x x) ^ r x * ((r x + 1) * u x z + (z - S.a x x) * deriv (u x) z) := fun x => by
    filter_upwards [(hu3 x).eventually_nhds, (hu1 x).eventually_analyticAt] with z h1 h2
    have h3 : psi S S' f x =ᶠ[𝓝 z] fun t => (t - S.a x x) ^ (r x + 1) * u x t + S'.a (f x) (f x) := h1.mono fun t ht => by simp only; rw [← ht]; ring
    have h4 : HasDerivAt (fun t => (t - S.a x x) ^ (r x + 1)) (((r x + 1 : ℕ) : ℂ) * (z - S.a x x) ^ r x * 1) z := by
      simpa using ((hasDerivAt_id z).sub_const (S.a x x)).fun_pow (r x + 1)
    rw [h3.deriv_eq, ((h4.fun_mul h2.differentiableAt.hasDerivAt).add_const _).deriv]
    push_cast; ring
  have reg : ∀ x, deriv (psi S S' f x) (S.a x x) ≠ 0 → r x = 0 := fun x h => by
    by_contra h1
    refine h ?_
    rw [(ud x).self_of_nhds, sub_self, zero_pow h1, zero_mul]
  let Cr : Set X := {x | deriv (psi S S' f x) (S.a x x) = 0}
  have fCr : Cr.Finite := fin_iso Cr hnc
  have inf : (range f).Infinite := by
    refine (isPreconnected_range hf).infinite_of_nontrivial ?_
    obtain ⟨p, q, hpq⟩ := hne
    exact ⟨f p, ⟨p, rfl⟩, f q, ⟨q, rfl⟩, hpq⟩
  obtain ⟨y, ⟨p0, hp0⟩, hyC⟩ := (inf.diff (fCr.image f)).nonempty
  have hr0 : ∀ z, f z = y → r z = 0 := fun z hz => reg z fun h => hyC ⟨z, h, hz⟩
  have near : ∀ x, ∀ᶠ z in 𝓝 (S.a x x), z ∈ (S.a x).target ∧ f ((S.a x).symm z) ∈ (S'.a (f x)).source := fun x => by
    have hx := (S.a x).map_source (S.mem x)
    have hc : ContinuousAt (fun z => f ((S.a x).symm z)) (S.a x x) := hf.continuousAt.comp ((S.a x).symm.continuousAt hx)
    filter_upwards [(S.a x).open_target.mem_nhds hx, hc.eventually ((S'.a (f x)).open_source.mem_nhds (by simp only [(S.a x).left_inv (S.mem x)]; exact S'.mem _))] with z h1 h2 using ⟨h1, h2⟩
  have leave : ∀ x, ∀ᶠ z in 𝓝[≠] (S.a x x), f ((S.a x).symm z) ≠ f x := fun x => by
    filter_upwards [nhdsWithin_le_nhds (hu3 x), nhdsWithin_le_nhds ((hu1 x).continuousAt.eventually_ne (hu2 x)), self_mem_nhdsWithin] with z h1 h2 h3 h4
    have h5 : psi S S' f x z = S'.a (f x) (f x) := by rw [psi, h4]
    rw [h5, sub_self] at h1
    exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h3)) h2) h1.symm
  have ffin : {z | f z = y}.Finite := fin_iso _ fun v => by
    by_cases hv : f v = y
    · rw [ev_chart' (S := S)]
      filter_upwards [leave v] with z h1 h2; exact h1 (by rw [hv]; exact h2)
    · exact nhdsWithin_le_nhds (hf.continuousAt.eventually (isOpen_ne.mem_nhds hv))
  let P : Finset X := ffin.toFinset
  have mP : ∀ z, z ∈ P ↔ f z = y := fun z => by simp [P]
  -- a function on the target with one simple pole
  have omY : ∀ w ∈ Om S', w = 0 := fun w hw => by
    obtain ⟨h1, h2⟩ := om_dim S' (n := 0) (by simpa using hY)
    have h3 : Module.finrank ℂ (Om S') = 0 := by omega
    haveI := Module.finrank_zero_iff.1 h3
    exact congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : Om S') 0)
  obtain ⟨G, hG1, hG2⟩ := mit {y} (fun p => (cut_ex S' p univ_mem).choose) (fun p => ep S' p 0) (fun p => ep_pun p 0) fun w hw => by
    rw [omY w hw]; simp [pr]
  have hG2' : ∀ v, v = y → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (S'.a v v) ∧ ∀ᶠ t in 𝓝 v, t ≠ v → G t = (S'.a v t - S'.a v v)⁻¹ + h (S'.a v t) := by
    rintro v rfl
    obtain ⟨h, h1, h2⟩ := hG2 v (by simp)
    exact ⟨h, h1, h2.mono fun t h3 h4 => by rw [h3 h4, ep]; simp⟩
  let F : X → ℂ := fun x => G (f x)
  have comp : ∀ x, ∀ᶠ z in 𝓝 (S.a x x), F ((S.a x).symm z) = G ((S'.a (f x)).symm (psi S S' f x z)) := fun x => by
    filter_upwards [near x] with z hz
    simp only [F, psi]; rw [(S'.a (f x)).left_inv hz.2]
  have Ga : ∀ x, f x ≠ y → AnalyticAt ℂ (fun z => G ((S'.a (f x)).symm z)) (psi S S' f x (S.a x x)) := fun x hx => by
    rw [psi0]; exact hG1 (f x) (by simpa using hx)
  have hF : ∀ x ∉ P, HolAt S F x := fun x hx => by
    have h1 := (Ga x fun h => hx ((mP x).2 h)).comp (hol x)
    exact h1.congr ((comp x).mono fun z hz => hz.symm)
  have hP : ∀ p ∈ P, ∃ (c : ℂ) (q : ℂ → ℂ), c ≠ 0 ∧ AnalyticAt ℂ q (S.a p p) ∧
      ∀ᶠ z in 𝓝[≠] (S.a p p), F ((S.a p).symm z) = c * (z - S.a p p)⁻¹ + q z := fun p hp => by
    have hpy := (mP p).1 hp
    obtain ⟨h, h1, h2⟩ := hG2' (f p) hpy
    have hui : AnalyticAt ℂ (fun z => (u p z)⁻¹) (S.a p p) := (hu1 p).fun_inv (hu2 p)
    obtain ⟨m, hm1, hm2⟩ := taylor2 hui
    have h3 : AnalyticAt ℂ h (psi S S' f p (S.a p p)) := by rw [psi0]; exact h1
    refine ⟨(u p (S.a p p))⁻¹, fun z => deriv (fun z => (u p z)⁻¹) (S.a p p) + (z - S.a p p) * m z + h (psi S S' f p z), inv_ne_zero (hu2 p),
      (analyticAt_const.add ((by fun_prop : AnalyticAt ℂ (fun z => z - S.a p p) (S.a p p)).mul hm1)).add (h3.comp (hol p)), ?_⟩
    have hx := (S.a p).map_source (S.mem p)
    have hc : Tendsto (fun z => f ((S.a p).symm z)) (𝓝 (S.a p p)) (𝓝 (f p)) := by
      have h4 : ContinuousAt (fun z => f ((S.a p).symm z)) (S.a p p) := hf.continuousAt.comp ((S.a p).symm.continuousAt hx)
      simpa only [ContinuousAt, (S.a p).left_inv (S.mem p)] using h4
    filter_upwards [nhdsWithin_le_nhds (hc.eventually h2), leave p, nhdsWithin_le_nhds (hu3 p), self_mem_nhdsWithin] with z h4 h5 h6 h7
    have h8 : z - S.a p p ≠ 0 := sub_ne_zero.2 h7
    have h9 := h4 h5
    have h10 : S'.a (f p) (f ((S.a p).symm z)) = psi S S' f p z := rfl
    rw [h10, h6, hr0 p hpy, zero_add, pow_one, mul_inv, hm2 z] at h9
    simp only [F]; rw [h9]; field_simp; ring
  have hddP : ∀ p ∈ P, ∀ᶠ z in 𝓝[≠] (S.a p p), dd S F p z ≠ 0 := fun p hp => by
    obtain ⟨c, q, h1, h2, h3⟩ := hP p hp
    exact pole_dd h1 h2 h3
  have rel : ∀ v, ∀ᶠ z in 𝓝[≠] (S.a v v), (dd S F v z = 0 ↔ dd S F ((S.a v).symm z) (S.a ((S.a v).symm z) ((S.a v).symm z)) = 0) := fun v => by
    filter_upwards [ev_out P v] with z hz
    have hd : z ∈ S.dom v ((S.a v).symm z) := ⟨hz.1, S.mem _⟩
    rw [dd_tr hd (hF _ hz.2)]
    simp only [mul_eq_zero, RS.T_ne hd, or_false]; rfl
  have nz : ∀ x, ∀ᶠ z in 𝓝[≠] (S.a x x), dd S F x z ≠ 0 := by
    have hd := (dich (fun x => dd S F x (S.a x x) = 0) fun v => by
      have h1 : (∀ᶠ z in 𝓝[≠] (S.a v v), dd S F v z = 0) ∨ ∀ᶠ z in 𝓝[≠] (S.a v v), dd S F v z ≠ 0 := by
        by_cases hv : v ∈ P
        · exact Or.inr (hddP v hv)
        · rcases (AnalyticAt.deriv (hF v hv)).eventually_eq_zero_or_eventually_ne_zero with h | h
          · exact Or.inl (nhdsWithin_le_nhds h)
          · exact Or.inr h
      rcases h1 with h | h
      · left; rw [ev_chart' (S := S)]; filter_upwards [h, rel v] with z h2 h3 using h3.1 h2
      · right; rw [ev_chart' (S := S)]; filter_upwards [h, rel v] with z h2 h3 using fun h4 => h2 (h3.2 h4)).resolve_left fun hall => by
        have h1 := (ev_chart' (S := S) p0).1 (hall p0)
        obtain ⟨z, h2, h3, h4⟩ := (h1.and ((rel p0).and (hddP p0 ((mP p0).2 hp0)))).exists
        exact h4 (h3.2 h2)
    intro x
    have h1 := (ev_chart' (S := S) x).1 (hd x)
    filter_upwards [h1, rel x] with z h2 h3 using fun h4 => h2 (h3.1 h4)
  obtain ⟨fin, dim⟩ := om_dim S (n := 4) (by simpa using hX)
  refine ⟨y, P.card, r, ⟨ffin, ncard_eq_toFinset_card _ ffin⟩, fun z hz => by rw [hu4, hr0 z hz]; rfl, hu4, fun s => ?_⟩
  let Z := s.filter fun z => z ∉ P
  have hZ : ∀ x ∈ Z, ∃ k : ℂ → ℂ, AnalyticAt ℂ k (S.a x x) ∧ ∀ᶠ z in 𝓝 (S.a x x), dd S F x z = (z - S.a x x) ^ r x * k z := fun x hx => by
    have hxy : f x ≠ y := fun h => (Finset.mem_filter.1 hx).2 ((mP x).2 h)
    have g1 := Ga x hxy
    refine ⟨fun z => deriv (fun z => G ((S'.a (f x)).symm z)) (psi S S' f x z) * ((r x + 1) * u x z + (z - S.a x x) * deriv (u x) z),
      (AnalyticAt.comp (g := deriv fun z => G ((S'.a (f x)).symm z)) g1.deriv (hol x)).mul ((analyticAt_const.mul (hu1 x)).add ((by fun_prop : AnalyticAt ℂ (fun z => z - S.a x x) (S.a x x)).mul (hu1 x).deriv)), ?_⟩
    filter_upwards [(comp x).eventually_nhds, ud x, (hol x).eventually_analyticAt, (hol x).continuousAt.eventually g1.eventually_analyticAt] with z h1 h2 h3 h4
    have h5 : (fun t => F ((S.a x).symm t)) =ᶠ[𝓝 z] (fun t => G ((S'.a (f x)).symm t)) ∘ psi S S' f x := h1
    rw [dd, h5.deriv_eq, deriv_comp z h4.differentiableAt h3.differentiableAt, h2]; ring
  have cnt := count fin (h := 2) (by omega) P Z (Finset.disjoint_left.2 fun x h1 h2 => (Finset.mem_filter.1 h2).2 h1) ⟨p0, (mP p0).2 hp0⟩ F r hF hP hZ nz
  have e : ∑ z ∈ s, r z = ∑ z ∈ Z, r z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with h
    · exact hr0 z ((mP z).1 h)
    · rfl
  omega

end RHz
end

/-! ### Part: Fin -/
section
open Set Topology Filter Function Complex Metric
open scoped ContDiff Manifold
namespace RHz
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

end RHz

/-- **H2**: the regular fibre theorem and the Riemann-Hurwitz upper bound. -/
theorem OMA.solution : OMA.R_mo_293768_R1.H2 := by
  intro M Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hM hY hf hne
  have hol : ∀ x, AnalyticAt ℂ (RHz.psi (RHz.mRS M) (RHz.mRS Y) f x) ((RHz.mRS M).a x x) := fun x => by
    have h2 := (contMDiffAt_iff.1 (hf x)).2
    simp only [mfld_simps] at h2
    exact (contDiffWithinAt_univ.1 h2).analyticAt
  exact RHz.rh (RHz.mRS M) (RHz.mRS Y) hf.continuous hol hne hM hY
end
