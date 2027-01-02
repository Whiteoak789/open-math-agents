import OMAStatements.S_arxiv_2609_15157_c2
import Mathlib

namespace P2609L
open OMA.S_arxiv_2609_15157_c2 MeasureTheory

variable {N : ℕ}

lemma scale_meas : Measurable fun u : Metric.sphere (0 : E N) 1 => √(N : ℝ) • (u : E N) := by fun_prop

lemma nu_prob (hN : 1 ≤ N) : IsProbabilityMeasure (nu N) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (E N) := inferInstance
  constructor
  unfold nu
  rw [Measure.smul_apply, Measure.map_apply scale_meas MeasurableSet.univ, Set.preimage_univ, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  rw [Measure.toSphere_apply_univ]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  exact mul_ne_zero (by simpa using (by omega : N ≠ 0)) (Metric.measure_ball_pos _ _ one_pos).ne'

lemma nu_ae : ∀ᵐ σ ∂(nu N), ‖σ‖ = √(N : ℝ) := by
  unfold nu
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff scale_meas.aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  refine Filter.Eventually.of_forall fun u => ?_
  have : ‖(u : E N)‖ = 1 := by simpa using u.2
  rw [norm_smul, this, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma intg [IsFiniteMeasure (nu N)] {g : E N → ℝ} (hg : Continuous g) : Integrable g (nu N) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E N) (√(N : ℝ))).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [nu_ae] with σ h
  exact hC σ (by simpa using h)

lemma H_cont (P : Finset ℕ) (γ : ℕ → ℝ) (J : (p : ℕ) → (Fin p → Fin N) → ℝ) : Continuous (H P γ J) := by
  unfold H; fun_prop

lemma grad_cont {f : E N → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (sphereGrad f) := by
  have : Continuous (gradient f) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (E N)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  unfold sphereGrad
  fun_prop

lemma gibbs_zero (hN : 1 ≤ N) (P : Finset ℕ) (γ : ℕ → ℝ) (J : (p : ℕ) → (Fin p → Fin N) → ℝ) : gibbs P γ J 0 = nu N := by
  have := nu_prob hN
  unfold gibbs
  simp only [zero_mul, neg_zero]
  exact tilted_zero _

end P2609L

open OMA.S_arxiv_2609_15157_c2 P2609L MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157_c2.main := by
  intro N P γ J β a b hN hβ hab
  have := nu_prob hN
  have Hc := H_cont P γ J
  have ec : Continuous fun σ => Real.exp (-(β * H P γ J σ)) := by fun_prop
  have ei := intg ec
  have : IsProbabilityMeasure (gibbs P γ J β) := isProbabilityMeasure_tilted ei
  set Z := ∫ σ, Real.exp (-(β * H P γ J σ)) ∂(nu N) with hZ
  have Zpos : 0 < Z := integral_exp_pos ei
  have int : ∀ g : E N → ℝ, ∫ σ, g σ ∂(gibbs P γ J β) = ∫ σ, Real.exp (-(β * H P γ J σ)) / Z * g σ ∂(nu N) := by
    intro g
    unfold gibbs
    rw [integral_tilted]; rfl
  have ig : ∀ g : E N → ℝ, Continuous g → Integrable g (gibbs P γ J β) := by
    intro g hg
    unfold gibbs
    rw [integrable_tilted_iff ei]
    exact intg (ec.smul hg)
  have up : ∀ g : E N → ℝ, Continuous g → (∀ σ, 0 ≤ g σ) →
      ∫ σ, g σ ∂(gibbs P γ J β) ≤ Real.exp (-(β * a)) / Z * ∫ σ, g σ ∂(nu N) := by
    intro g hg h0
    rw [int, ← integral_const_mul]
    refine integral_mono_ae (intg (by fun_prop)) (intg (by fun_prop)) ?_
    filter_upwards [nu_ae] with σ h
    have := (hab σ h).1
    refine mul_le_mul_of_nonneg_right ?_ (h0 σ)
    gcongr
  have lo : ∀ g : E N → ℝ, Continuous g → (∀ σ, 0 ≤ g σ) →
      Real.exp (-(β * b)) / Z * ∫ σ, g σ ∂(nu N) ≤ ∫ σ, g σ ∂(gibbs P γ J β) := by
    intro g hg h0
    rw [int, ← integral_const_mul]
    refine integral_mono_ae (intg (by fun_prop)) (intg (by fun_prop)) ?_
    filter_upwards [nu_ae] with σ h
    have := (hab σ h).2
    refine mul_le_mul_of_nonneg_right ?_ (h0 σ)
    gcongr
  unfold gap
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hv => ?_
  have fc := hf.continuous
  set c := ∫ τ, f τ ∂(nu N) with hc
  have v1 : var (gibbs P γ J β) f ≤ ∫ σ, (f σ - c) ^ 2 ∂(gibbs P γ J β) := by
    unfold var
    set e := ∫ τ, f τ ∂(gibbs P γ J β) with he
    have id : ∀ σ, (f σ - c) ^ 2 = (f σ - e) ^ 2 + (2 * (e - c) * (f σ - e) + (e - c) ^ 2) := fun σ => by ring
    have z : ∫ σ, (f σ - e) ∂(gibbs P γ J β) = 0 := by
      rw [integral_sub (ig f fc) (integrable_const _)]; simp [he]
    simp only [id]
    rw [integral_add (ig _ (by fun_prop)) (ig _ (by fun_prop)), integral_add (ig _ (by fun_prop)) (integrable_const _),
      integral_const_mul, z]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith [sq_nonneg (e - c)]
  have v2 : var (gibbs P γ J β) f ≤ Real.exp (-(β * a)) / Z * var (nu N) f :=
    v1.trans (up _ (by fun_prop) fun σ => sq_nonneg _)
  have gc := grad_cont hf
  have d := lo (fun σ => ‖sphereGrad f σ‖ ^ 2) (by fun_prop) fun σ => sq_nonneg _
  have w1 : 0 < Real.exp (-(β * a)) / Z := by positivity
  have hv0 : 0 < var (nu N) f := by
    by_contra! h
    nlinarith [mul_nonneg w1.le (neg_nonneg.2 h)]
  have g0 : (⨅ (f : E N → ℝ) (_ : ContDiff ℝ 1 f) (_ : 0 < var (gibbs P γ J 0) f),
      ENNReal.ofReal ((∫ σ, ‖sphereGrad f σ‖ ^ 2 ∂(gibbs P γ J 0)) / var (gibbs P γ J 0) f)) ≤
      ENNReal.ofReal ((∫ σ, ‖sphereGrad f σ‖ ^ 2 ∂(nu N)) / var (nu N) f) := by
    rw [gibbs_zero hN]
    exact iInf_le_of_le f (iInf_le_of_le hf (iInf_le _ hv0))
  refine (mul_le_mul_right g0 _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set D := ∫ σ, ‖sphereGrad f σ‖ ^ 2 ∂(nu N)
  have D0 : 0 ≤ D := integral_nonneg fun σ => sq_nonneg _
  rw [le_div_iff₀ hv]
  have ex : Real.exp (-(β * (b - a))) * Real.exp (-(β * a)) = Real.exp (-(β * b)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(β * (b - a))) * (D / var (nu N) f) * var (gibbs P γ J β) f
      ≤ Real.exp (-(β * (b - a))) * (D / var (nu N) f) * (Real.exp (-(β * a)) / Z * var (nu N) f) := by gcongr
    _ = Real.exp (-(β * (b - a))) * Real.exp (-(β * a)) / Z * D := by field_simp
    _ = Real.exp (-(β * b)) / Z * D := by rw [ex]
    _ ≤ _ := d
