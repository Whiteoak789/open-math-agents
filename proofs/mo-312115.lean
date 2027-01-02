import OMAStatements.S_mo_312115

/-!
Proof of MathOverflow 312115 (mo-312115): the inequality
`∫∫ |u(y) - u(x)| ρ_δ(y - x) dx dy ≤ δ |u|_{BV}`.

1. `translation`: `∫ |u(x) - u(x - h)| dx ≤ |h| |u|_{BV}`. Let `s` be the sign of `u - u(· - h)`. The
   functions `ψ_k = χ_k (φ_k ⋆ s)` (cutoff times mollification) are `C¹` with compact support,
   `|ψ_k| ≤ 1`, and `ψ_k → s` a.e., so it suffices to bound `∫ (u(x) - u(x - h)) ψ_k(x) dx`.
   With `v = h / |h|` and `F(t) = ∫ ψ_k(w) u(w - t v) dw`, the field `y ↦ -ψ_k(y + t v) v` is a test
   field, which gives `F' ≥ -|u|_{BV}`. By the mean value theorem `F(0) - F(|h|) ≤ |h| |u|_{BV}`.
2. `OMA.solution`: substitute `x = y - z`, swap the integrals, use `|z| ≤ δ` on the support of `ρ_δ`
   and `∫ ρ_δ = 1`.
-/

namespace OMA.P312115

open MeasureTheory Filter ContinuousLinearMap OMA.S_mo_312115
open scoped Convolution

variable {n : ℕ}

/-- The `L¹` translation estimate `∫ |u(x) - u(x - h)| dx ≤ |h| |u|_{BV}`. -/
lemma translation (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Integrable u) (hbv : bvSeminorm u ≠ ⊤)
    (h : EuclideanSpace ℝ (Fin n)) : ∫⁻ x, ‖u x - u (x - h)‖ₑ ≤ ‖h‖ₑ * bvSeminorm u := by
  have hf : Integrable fun x => u x - u (x - h) := hu.sub (hu.comp_sub_right h)
  have hg : LocallyIntegrable fun x => u (-x) := hu.comp_neg.locallyIntegrable
  rw [← ofReal_integral_norm_eq_lintegral_enorm hf, ← ofReal_norm, ← ENNReal.ofReal_toReal hbv,
    ← ENNReal.ofReal_mul (norm_nonneg h)]
  refine ENNReal.ofReal_le_ofReal ?_
  let s x := ‖u x - u (x - h)‖ / (u x - u (x - h))
  have hsm : AEStronglyMeasurable s :=
    (hf.norm.aemeasurable.div hf.aemeasurable).aestronglyMeasurable
  have hs1 x : ‖s x‖ ≤ 1 := by simp [s, div_self_le_one]
  have hs := (memLp_top_of_bound hsm 1 (.of_forall hs1)).locallyIntegrable le_top
  let b (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨r, 2 * r, hr, by linarith⟩
  let φ (k : ℕ) := b (1 / (k + 1)) (by positivity)
  let χ (k : ℕ) := b (k + 1) (by positivity)
  let ψ (k : ℕ) x := χ k x * ((φ k).normed volume ⋆[lsmul ℝ ℝ] s) x
  have hψ k : ContDiff ℝ 1 (ψ k) := (χ k).contDiff.mul
    ((φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed hs)
  have hψc k : HasCompactSupport (ψ k) := (χ k).hasCompactSupport.mul_right
  have hψ1 k x : ‖ψ k x‖ ≤ 1 := by
    have := dist_convolution_le (z₀ := (0:ℝ)) (x₀ := x) zero_le_one (φ k).support_normed_eq.subset
      (φ k).nonneg_normed (φ k).integral_normed hsm (fun y _ => by simpa using hs1 y)
    rw [dist_zero_right] at this
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((Real.norm_of_nonneg (χ k).nonneg).trans_le (χ k).le_one) (norm_nonneg _) this)
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence _
    (fun k => hf.1.mul (hψ k).continuous.aestronglyMeasurable) hf.norm
    (fun k => .of_forall fun x => (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hψ1 k x))) ?_) fun k => ?_
  · filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ) (K := 2)
      (l := atTop) (by simpa [φ, b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      (.of_forall fun _ => le_rfl) hs] with x hx
    have e : (u x - u (x - h)) * s x = ‖u x - u (x - h)‖ := mul_div_cancel_of_imp' fun c => by simp [c]
    rw [← e]
    refine (hx.congr' ?_).const_mul _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with k hk
    have : χ k x = 1 := (χ k).one_of_mem_closedBall (by simp [χ, b]; linarith)
    simp [ψ, this]
  let v := ‖h‖⁻¹ • h
  have hv : ‖h‖ • v = h := NormedSpace.norm_smul_normalize h
  let F (t : ℝ) := (ψ k ⋆[mul ℝ ℝ] fun x => u (-x)) (t • v)
  have hE (t : ℝ) := (hψc k).convolutionExists_left (mul ℝ ℝ) (hψ k).continuous hg (t • v)
  have hF t : HasDerivAt F (∫ y, u y * fderiv ℝ (ψ k) (y + t • v) v) t := by
    refine (((hψc k).hasFDerivAt_convolution_left (mul ℝ ℝ) (hψ k) hg (t • v)).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const v)).congr_deriv ?_
    rw [one_smul, convolution_def, ContinuousLinearMap.integral_apply,
      ← integral_add_right_eq_self _ (t • v)]
    · simp [mul_comm]
    exact ((hψc k).fderiv ℝ).convolutionExists_left _ ((hψ k).continuous_fderiv one_ne_zero) hg _
  have hV t : -(bvSeminorm u).toReal ≤ deriv F t := by
    have hc : ContDiff ℝ 1 fun y => ψ k (y + t • v) := (hψ k).comp (contDiff_id.add contDiff_const)
    have e x w : divergence (fun y => ψ k (y + t • v) • w) x = fderiv ℝ (ψ k) (x + t • v) w := by
      unfold divergence
      rw [fderiv_smul_const (hc.differentiable one_ne_zero x), fderiv_comp_add_right]
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
      simp [mul_comm]
    have : ∫ x, u x * divergence (fun y => ψ k (y + t • v) • -v) x ≤ (bvSeminorm u).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hbv).1 <| le_iSup₂_of_le (fun y => ψ k (y + t • v) • -v)
        ⟨hc.smul contDiff_const, ((hψc k).comp_homeomorph (Homeomorph.addRight (t • v))).smul_right,
          fun x => by
            rw [norm_smul, norm_neg]
            exact mul_le_one₀ (hψ1 k _) (norm_nonneg _) (by simp [v, norm_smul, inv_mul_le_one])⟩ le_rfl
    simp only [e, map_neg, mul_neg, integral_neg] at this
    rw [(hF t).deriv]
    exact neg_le.1 this
  have := mul_sub_le_image_sub_of_le_deriv (fun t => (hF t).differentiableAt) hV (norm_nonneg h)
  have e : F 0 - F ‖h‖ = ∫ x, (u x - u (x - h)) * ψ k x := by
    refine (integral_sub (hE 0) (hE ‖h‖)).symm.trans ?_
    congr
    ext x
    simp [hv]
    ring
  exact e.symm.trans_le (by linarith)

end OMA.P312115

open MeasureTheory OMA.S_mo_312115 in
theorem OMA.solution : type_of% @OMA.S_mo_312115.main := by
  intro n u hu hbv ρ hρ hρ0 hρs hρ1 δ hδ
  have hm : Continuous (rhoDelta ρ δ) :=
    continuous_const.mul (hρ.continuous.comp (continuous_const_smul _))
  set r := rhoDelta ρ δ
  have h0 z : 0 ≤ r z := mul_nonneg (by positivity) (hρ0 _)
  have h1 : ∫ z, r z = 1 := by
    simp only [r, rhoDelta]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ hδ.le,
      finrank_euclideanSpace_fin, hρ1, smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_pos hδ n).ne']
  have h2 : ∫⁻ z, ENNReal.ofReal (r z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one h1) (.of_forall h0), h1,
      ENNReal.ofReal_one]
  have hsub y : ∫⁻ x, ENNReal.ofReal (|u y - u x| * r (y - x)) =
      ∫⁻ z, ENNReal.ofReal (|u y - u (y - z)| * r z) := by
    rw [← lintegral_sub_left_eq_self _ y]
    simp
  simp_rw [hsub]
  rw [lintegral_lintegral_swap]
  · calc _ ≤ ∫⁻ z, ENNReal.ofReal (r z) * (ENNReal.ofReal δ * bvSeminorm u) := lintegral_mono fun z => ?_
      _ = _ := by rw [lintegral_mul_const _ hm.measurable.ennreal_ofReal, h2, one_mul]
    by_cases hz : r z = 0
    · simp [hz]
    simp_rw [ENNReal.ofReal_mul (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
    gcongr
    refine (OMA.P312115.translation u hu hbv.ne z).trans ?_
    gcongr
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hρs (subset_tsupport _ (right_ne_zero_of_mul hz))
    rwa [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_one₀ hδ]
      at this
  exact ((hu.aemeasurable.comp_fst.sub (hu.aemeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub _ _))).norm.mul (hm.measurable.comp measurable_snd).aemeasurable).ennreal_ofReal
