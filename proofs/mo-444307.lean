import OMAStatements.S_mo_444307
import Mathlib

-- Problem: mo-444307
-- Upstream: https://mathoverflow.net/questions/444307
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set MeasureTheory Filter Metric OMA.S_mo_444307
open scoped ContDiff ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_444307.main := by
  intro α β γ c a hα _ hγ hγ' _ ha p hp
  let m : ℝ × ℝ := (0, 1 / 2)
  have hm : m ∈ modelDomain α a :=
    ⟨mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg zero_lt_one (sub_neg.2 hα)) (Real.rpow_pos_of_pos ha _), by norm_num [m], by norm_num [m]⟩
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 (isOpen_Ioi.prod isOpen_Ioo) m hm
  let r := δ / 4
  have hr : 0 < r := by positivity
  let b : ContDiffBump m := ⟨r, 2 * r, hr, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport,
    fun z hz => hδD ((mem_closedBall.1 (b.tsupport_eq ▸ hz)).trans_lt (by change 2 * r < δ; dsimp [r]; linarith)), fun hpD => ?_⟩
  let s := Ioo (0 : ℝ) r; let t := Ioo (m.2 - r) (m.2 + r)
  have hrect : s ×ˢ t ⊆ ball m r := by
    change s ×ˢ t ⊆ ball (m.1, m.2) r; rw [← ball_prod_same]
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨by rw [mem_ball, Real.dist_eq, show m.1 = 0 from rfl, sub_zero, abs_of_pos hx.1]; exact hx.2,
      by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hprod : MemLp (perturbed α β γ c b) p (((volume : Measure ℝ).restrict s).prod ((volume : Measure ℝ).restrict t)) := by
    rw [Measure.prod_restrict]
    exact hpD.mono_measure (Measure.restrict_mono (fun z hz => hδD ((mem_ball.1 (hrect hz)).trans (by dsimp [r]; linarith))) le_rfl)
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict s) := by dsimp [s]; infer_instance
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict t) := by dsimp [t]; infer_instance
  have hInt := memLp_one_iff_integrable.1 (hprod.mono_exponent hp)
  have : (ae ((volume : Measure ℝ).restrict t)).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨y, hyInt, hyt⟩ := (hInt.prod_left_ae.and (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo)).exists
  let A := γ * (γ + 1); let B := -(α * c ^ (-1 / β) * γ)
  have hA : A ≠ 0 := mul_ne_zero hγ fun h => hγ' (by linarith)
  have hpole : IntegrableOn (fun x : ℝ => A / x ^ 2 + B / x) s := by
    refine hyInt.congr ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    have hz : (x, y) ∈ ball m b.rIn := hrect ⟨hx, hyt⟩
    have hball : ball m b.rIn ∈ 𝓝 (x, y) := isOpen_ball.mem_nhds hz
    have hdx : dx b =ᶠ[𝓝 (x, y)] fun _ => 0 := by filter_upwards [hball] with w hw; simp [dx, (b.eventuallyEq_one_of_mem_ball hw).fderiv_eq (𝕜 := ℝ)]
    have hdy : dy b =ᶠ[𝓝 (x, y)] fun _ => 0 := by filter_upwards [hball] with w hw; simp [dy, (b.eventuallyEq_one_of_mem_ball hw).fderiv_eq (𝕜 := ℝ)]
    have hxx : dx (dx b) (x, y) = 0 := by simp [dx, hdx.fderiv_eq (𝕜 := ℝ)]
    have hxy : dx (dy b) (x, y) = 0 := by simp [dx, hdy.fderiv_eq (𝕜 := ℝ)]
    have hyy : dy (dy b) (x, y) = 0 := by simp [dy, hdy.fderiv_eq (𝕜 := ℝ)]
    simp only [perturbed, hxx, hxy, hyy, hdx.eq_of_nhds, hdy.eq_of_nhds, (b.eventuallyEq_one_of_mem_ball hz).eq_of_nhds,
      Pi.one_apply, mul_zero, zero_mul, mul_one, zero_add, sub_zero, zero_sub, add_zero, div_eq_mul_inv, A, B]
    ring
  let μ := (volume : Measure ℝ).restrict s
  have hmem : ∀ᵐ x ∂μ, x ∈ s := ae_restrict_mem measurableSet_Ioo
  have hmul : Integrable (fun x : ℝ => x * (A / x ^ 2 + B / x)) μ :=
    hpole.bdd_mul (continuous_id.aestronglyMeasurable (μ := μ))
      (by filter_upwards [hmem] with x hx; exact (Real.norm_of_nonneg hx.1.le).trans_le hx.2.le)
  have hInv : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) s := by
    simp only [Real.rpow_neg_one]
    refine ((hmul.sub (integrable_const (μ := μ) B)).const_mul A⁻¹).congr ?_
    filter_upwards [hmem] with x hx
    change A⁻¹ * (x * (A / x ^ 2 + B / x) - B) = x⁻¹; field_simp [hx.1.ne', hA]; ring
  exact lt_irrefl (-1 : ℝ) ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).1 hInv)
