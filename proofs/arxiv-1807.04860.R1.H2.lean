import OMAReductions.R_arxiv_1807_04860_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Upper tail of the recentered maximum of the Gaussian prime field.
-- Route: Gaussian comparison with a binary tree field (variances from the zeta function near one),
-- then an explicit supersolution with a logarithmic boundary for the branching recursion.

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace OMA.P_arxiv_1807_04860_R1_H2
/-! ### Gaussian comparison -/

noncomputable def gP (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

instance (κ : Type*) [Fintype κ] : IsProbabilityMeasure (gP κ) := by
  unfold gP; infer_instance

noncomputable def rho {κ : Type*} [Fintype κ] (g : κ → ℝ) : ℝ :=
  ∏ k, gaussianPDFReal 0 1 (g k)

lemma rho_nonneg {κ : Type*} [Fintype κ] (g : κ → ℝ) : 0 ≤ rho g :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma rho_meas {κ : Type*} [Fintype κ] : Measurable (rho : (κ → ℝ) → ℝ) := by
  unfold rho
  exact Finset.measurable_prod _ fun k _ =>
    (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply k)

lemma gP_eq (κ : Type*) [Fintype κ] :
    gP κ = (volume : Measure (κ → ℝ)).withDensity (fun g => ENNReal.ofReal (rho g)) := by
  unfold gP
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  have hint : ∀ i, Integrable (fun x => gaussianPDFReal 0 1 x) (volume.restrict (s i)) :=
    fun i => (integrable_gaussianPDFReal 0 1).restrict
  change ∫⁻ g : κ → ℝ, ENNReal.ofReal (∏ k, gaussianPDFReal 0 1 (g k)) ∂_ = _
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hint)
    (ae_of_all _ fun g => rho_nonneg g)]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i x => gaussianPDFReal 0 1 x),
    ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]

lemma gP_integral {κ : Type*} [Fintype κ] (F : (κ → ℝ) → ℝ) :
    ∫ g, F g ∂(gP κ) = ∫ g, rho g * F g := by
  rw [gP_eq, integral_withDensity_eq_integral_toReal_smul
    (rho_meas.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (rho_nonneg _)]

lemma gP_integrable {κ : Type*} [Fintype κ] {F : (κ → ℝ) → ℝ} (h : Integrable F (gP κ)) :
    Integrable (fun g => rho g * F g) := by
  rw [gP_eq, integrable_withDensity_iff_integrable_smul' (rho_meas.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa [ENNReal.toReal_ofReal (rho_nonneg _)] using h

lemma coord_integrable {κ : Type*} [Fintype κ] (k : κ) :
    Integrable (fun g : κ → ℝ => g k) (gP κ) := by
  unfold gP
  exact integrable_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1))

lemma lin_integrable {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    Integrable (fun g : κ → ℝ => ∑ k, v k * g k) (gP κ) :=
  integrable_finset_sum _ fun k _ => (coord_integrable k).const_mul _

lemma rho_deriv {κ : Type*} [Fintype κ] (g v : κ → ℝ) :
    HasLineDerivAt ℝ (rho : (κ → ℝ) → ℝ) (-(rho g * ∑ k, v k * g k)) g v := by
  have e : ∀ g : κ → ℝ, rho g =
      (∏ _k : κ, (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹) * Real.exp (-(∑ k, g k ^ 2) / 2) := by
    intro g
    unfold rho gaussianPDFReal
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [neg_div]
  unfold HasLineDerivAt
  have h1 : HasDerivAt (fun t : ℝ => ∑ k, (g + t • v) k ^ 2) (∑ k, 2 * (v k * g k)) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (g k)).fun_pow 2
    exact (this.congr_deriv (by simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp)
  have h2 := ((h1.fun_neg.div_const 2).exp).const_mul (∏ _k : κ, (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹)
  rw [show (rho : (κ → ℝ) → ℝ) = _ from funext e]
  refine h2.congr_deriv ?_
  simp only [zero_smul, add_zero, ← Finset.mul_sum]
  ring

lemma stein {κ : Type*} [Fintype κ] (v : κ → ℝ) (H H' : (κ → ℝ) → ℝ) (C : ℝ)
    (hd : ∀ g, HasLineDerivAt ℝ H (H' g) g v) (hc : Continuous H) (hc' : Continuous H')
    (hb : ∀ g, |H g| ≤ C) (hb' : ∀ g, |H' g| ≤ C) :
    ∫ g, (∑ k, v k * g k) * H g ∂(gP κ) = ∫ g, H' g ∂(gP κ) := by
  have i1 : Integrable H (gP κ) :=
    Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ hb)
  have i2 : Integrable H' (gP κ) :=
    Integrable.of_bound hc'.aestronglyMeasurable C (ae_of_all _ hb')
  have i3 : Integrable (fun g => (∑ k, v k * g k) * H g) (gP κ) :=
    (lin_integrable v).mul_bdd hc.aestronglyMeasurable (ae_of_all _ hb)
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (κ → ℝ))) (f := rho)
    (f' := fun g => -(rho g * ∑ k, v k * g k)) (g := H) (g' := H') (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (by
      have := (gP_integrable i3).neg
      refine this.congr (ae_of_all _ fun g => ?_)
      simp; ring)
    (by simpa using gP_integrable i2) (by simpa using gP_integrable i1)
    (fun g _ => rho_deriv g v) (fun g _ => hd g)
  rw [gP_integral, gP_integral]
  simp only [ContinuousLinearMap.mul_apply'] at key
  rw [key, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only; ring

lemma slepian_smooth {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (A B : ι → κ → ℝ) (orth : ∀ i j, ∑ k, A i k * B j k = 0)
    (diag : ∀ i, ∑ k, A i k * A i k = ∑ k, B i k * B i k)
    (cov : ∀ i j, ∑ k, B i k * B j k ≤ ∑ k, A i k * A j k)
    (φ φ1 φ2 : ℝ → ℝ) (C : ℝ) (h1 : ∀ x, HasDerivAt φ (φ1 x) x)
    (h2 : ∀ x, HasDerivAt φ1 (φ2 x) x) (hc2 : Continuous φ2) (h0 : ∀ x, 0 ≤ φ x)
    (hle : ∀ x, φ x ≤ 1) (hn : ∀ x, φ1 x ≤ 0) (hb1 : ∀ x, |φ1 x| ≤ C) (hb2 : ∀ x, |φ2 x| ≤ C) :
    ∫ g, ∏ i, φ (∑ k, B i k * g k) ∂(gP κ) ≤ ∫ g, ∏ i, φ (∑ k, A i k * g k) ∂(gP κ) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb1 0)
  have hcφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hcφ1 : Continuous φ1 := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  let c : ℝ → ι → κ → ℝ := fun θ i k => Real.cos θ * A i k + Real.sin θ * B i k
  let c' : ℝ → ι → κ → ℝ := fun θ i k => -Real.sin θ * A i k + Real.cos θ * B i k
  let Z : ℝ → ι → (κ → ℝ) → ℝ := fun θ i g => ∑ k, c θ i k * g k
  have hZc : ∀ θ i, Continuous (Z θ i) := fun θ i => by
    change Continuous fun g : κ → ℝ => ∑ k, c θ i k * g k
    fun_prop
  let F : ℝ → ℝ := fun θ => ∫ g, ∏ i, φ (Z θ i g) ∂(gP κ)
  let D : ℝ → (κ → ℝ) → ℝ := fun θ g =>
    ∑ i, (∏ j ∈ Finset.univ.erase i, φ (Z θ j g)) • (φ1 (Z θ i g) * ∑ k, c' θ i k * g k)
  have prodle : ∀ (s : Finset ι) (f : ι → ℝ), |∏ j ∈ s, φ (f j)| ≤ 1 := fun s f => by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => h0 _)]
    exact Finset.prod_le_one (fun _ _ => h0 _) (fun _ _ => hle _)
  have hDc : ∀ θ, Continuous (D θ) := fun θ => by
    refine continuous_finset_sum _ fun i _ => ?_
    refine Continuous.smul (continuous_finset_prod _ fun j _ => hcφ.comp (hZc θ j)) ?_
    exact (hcφ1.comp (hZc θ i)).mul (by fun_prop)
  have hder : ∀ θ, HasDerivAt F (∫ g, D θ g ∂(gP κ)) θ := by
    intro θ
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (bound := fun g => ∑ i, C * ∑ k, (|A i k| + |B i k|) * |g k|) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun θ =>
        (continuous_finset_prod _ fun j _ => hcφ.comp (hZc θ j)).aestronglyMeasurable
    · exact Integrable.of_bound
        (continuous_finset_prod _ fun j _ => hcφ.comp (hZc θ j)).aestronglyMeasurable 1
        (ae_of_all _ fun g => prodle _ _)
    · exact (hDc θ).aestronglyMeasurable
    · refine ae_of_all _ fun g θ _ => ?_
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have a1 := prodle (Finset.univ.erase i) (fun j => Z θ j g)
      have a2 : |∑ k, c' θ i k * g k| ≤ ∑ k, (|A i k| + |B i k|) * |g k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
        · rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      calc _ ≤ 1 * (C * ∑ k, (|A i k| + |B i k|) * |g k|) :=
            mul_le_mul a1 (mul_le_mul (hb1 _) a2 (abs_nonneg _) hC)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        _ = _ := one_mul _
    · exact integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun k _ =>
        ((coord_integrable k).abs).const_mul _).const_mul _
    · refine ae_of_all _ fun g θ _ => ?_
      refine HasDerivAt.fun_finset_prod fun i _ => ?_
      refine (h1 _).comp θ ?_
      refine HasDerivAt.fun_sum fun k _ => ?_
      refine HasDerivAt.mul_const ?_ _
      have := ((Real.hasDerivAt_cos θ).mul_const (A i k)).add
        ((Real.hasDerivAt_sin θ).mul_const (B i k))
      exact this
  have hcov : ∀ θ i j, ∑ k, c' θ i k * c θ j k =
      Real.sin θ * Real.cos θ * (∑ k, B i k * B j k - ∑ k, A i k * A j k) := by
    intro θ i j
    have o1 := orth i j
    have o2 := orth j i
    have : ∑ k, c' θ i k * c θ j k = Real.sin θ * Real.cos θ * (∑ k, B i k * B j k - ∑ k, A i k * A j k)
        - Real.sin θ ^ 2 * ∑ k, A i k * B j k + Real.cos θ ^ 2 * ∑ k, A j k * B i k := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c, c']; ring
    rw [this, o1, o2]; ring
  have hneg : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2), ∫ g, D θ g ∂(gP κ) ≤ 0 := by
    intro θ hθ
    have hsc : 0 ≤ Real.sin θ * Real.cos θ := mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos]))
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, Real.pi_pos]) hθ.2.le)
    have hint : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun g =>
        (∏ j ∈ Finset.univ.erase i, φ (Z θ j g)) • (φ1 (Z θ i g) * ∑ k, c' θ i k * g k)) (gP κ) := by
      intro i _
      have : Integrable (fun g => (∑ k, c' θ i k * g k) *
          (φ1 (Z θ i g) * ∏ j ∈ Finset.univ.erase i, φ (Z θ j g))) (gP κ) := by
        refine (lin_integrable (c' θ i)).mul_bdd (c := C) ((hcφ1.comp (hZc θ i)).mul
          (continuous_finset_prod _ fun j _ => hcφ.comp (hZc θ j))).aestronglyMeasurable
          (ae_of_all _ fun g => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc _ ≤ C * 1 := mul_le_mul (hb1 _) (prodle _ _) (abs_nonneg _) hC
          _ = C := mul_one _
      refine this.congr (ae_of_all _ fun g => ?_)
      simp only [smul_eq_mul]; ring
    change ∫ g, ∑ i, _ ∂(gP κ) ≤ 0
    rw [integral_finset_sum _ hint]
    refine Finset.sum_nonpos fun i _ => ?_
    let w : ι → ℝ := fun j => ∑ k, c' θ i k * c θ j k
    let H : (κ → ℝ) → ℝ := fun g => φ1 (Z θ i g) * ∏ j ∈ Finset.univ.erase i, φ (Z θ j g)
    let H' : (κ → ℝ) → ℝ := fun g =>
      φ2 (Z θ i g) * w i * ∏ j ∈ Finset.univ.erase i, φ (Z θ j g) +
      φ1 (Z θ i g) * ∑ j ∈ Finset.univ.erase i,
        (∏ l ∈ (Finset.univ.erase i).erase j, φ (Z θ l g)) • (φ1 (Z θ j g) * w j)
    have wi : w i = 0 := by
      simp only [w]; rw [hcov, diag i]; simp
    have hZl : ∀ j g, HasDerivAt (fun t : ℝ => Z θ j (g + t • c' θ i)) (w j) 0 := by
      intro j g
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (c' θ i k)).const_add (g k)).const_mul (c θ j k)
      exact (this.congr_deriv (by simp [mul_comm])).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp)
    have hst : ∫ g, (∑ k, c' θ i k * g k) * H g ∂(gP κ) = ∫ g, H' g ∂(gP κ) := by
      refine stein (c' θ i) H H' (C + C * ∑ j ∈ Finset.univ.erase i, (C * |w j|)) ?_ ?_ ?_ ?_ ?_
      · intro g
        unfold HasLineDerivAt
        have a1 : HasDerivAt (fun t : ℝ => φ1 (Z θ i (g + t • c' θ i))) (φ2 (Z θ i g) * w i) 0 := by
          have := (h2 (Z θ i (g + (0 : ℝ) • c' θ i))).comp (0 : ℝ) (hZl i g)
          simp only [zero_smul, add_zero] at this
          exact this
        have a2 : HasDerivAt (fun t : ℝ => ∏ j ∈ Finset.univ.erase i, φ (Z θ j (g + t • c' θ i)))
            (∑ j ∈ Finset.univ.erase i,
              (∏ l ∈ (Finset.univ.erase i).erase j, φ (Z θ l g)) • (φ1 (Z θ j g) * w j)) 0 := by
          have := HasDerivAt.fun_finset_prod (u := Finset.univ.erase i) (x := (0 : ℝ))
            (f := fun j t => φ (Z θ j (g + t • c' θ i))) (f' := fun j => φ1 (Z θ j g) * w j)
            (fun j _ => by
              have := (h1 (Z θ j (g + (0 : ℝ) • c' θ i))).comp (0 : ℝ) (hZl j g)
              simp only [zero_smul, add_zero] at this
              exact this)
          simpa using this
        have := a1.fun_mul a2
        simp only [zero_smul, add_zero] at this
        exact this
      · exact (hcφ1.comp (hZc θ i)).mul (continuous_finset_prod _ fun j _ => hcφ.comp (hZc θ j))
      · refine Continuous.add (((hc2.comp (hZc θ i)).mul continuous_const).mul
          (continuous_finset_prod _ fun j _ => hcφ.comp (hZc θ j)))
          ((hcφ1.comp (hZc θ i)).mul (continuous_finset_sum _ fun j _ => Continuous.smul
            (continuous_finset_prod _ fun j _ => hcφ.comp (hZc θ j))
            ((hcφ1.comp (hZc θ j)).mul continuous_const)))
      · intro g
        have : |H g| ≤ C * 1 := by
          rw [abs_mul]; exact mul_le_mul (hb1 _) (prodle _ _) (abs_nonneg _) hC
        have h3 : 0 ≤ C * ∑ j ∈ Finset.univ.erase i, (C * |w j|) := by positivity
        linarith
      · intro g
        have e : H' g = φ1 (Z θ i g) * ∑ j ∈ Finset.univ.erase i,
            (∏ l ∈ (Finset.univ.erase i).erase j, φ (Z θ l g)) • (φ1 (Z θ j g) * w j) := by
          simp only [H', wi]; ring
        rw [e, abs_mul]
        have : |∑ j ∈ Finset.univ.erase i,
            (∏ l ∈ (Finset.univ.erase i).erase j, φ (Z θ l g)) • (φ1 (Z θ j g) * w j)|
            ≤ ∑ j ∈ Finset.univ.erase i, (C * |w j|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [smul_eq_mul, abs_mul, abs_mul]
          calc _ ≤ 1 * (C * |w j|) := mul_le_mul (prodle _ _)
                (mul_le_mul_of_nonneg_right (hb1 _) (abs_nonneg _)) (by positivity) zero_le_one
            _ = _ := one_mul _
        have := mul_le_mul (hb1 (Z θ i g)) this (abs_nonneg _) hC
        linarith
    have e1 : ∫ g, (∏ j ∈ Finset.univ.erase i, φ (Z θ j g)) •
        (φ1 (Z θ i g) * ∑ k, c' θ i k * g k) ∂(gP κ) = ∫ g, H' g ∂(gP κ) := by
      rw [← hst]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [H, smul_eq_mul]; ring
    rw [e1]
    refine integral_nonpos fun g => ?_
    simp only [H', wi, mul_zero, zero_mul, zero_add, Pi.zero_apply]
    refine mul_nonpos_of_nonpos_of_nonneg (hn _) (Finset.sum_nonneg fun j _ => ?_)
    have wj : w j ≤ 0 := by
      simp only [w]; rw [hcov]
      exact mul_nonpos_of_nonneg_of_nonpos hsc (by linarith [cov i j])
    exact smul_nonneg (Finset.prod_nonneg fun _ _ => h0 _) (mul_nonneg_of_nonpos_of_nonpos (hn _) wj)
  have hanti : AntitoneOn F (Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun θ _ => (hder θ).continuousAt.continuousWithinAt)
      (fun θ _ => (hder θ).differentiableAt.differentiableWithinAt) ?_
    intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hder θ).deriv]
    exact hneg θ hθ
  have hp : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have := hanti (left_mem_Icc.2 hp) (right_mem_Icc.2 hp) hp
  simpa [F, Z, c] using this

/-- smooth cut-off -/
lemma cutoff (m w : ℝ) (hm : 0 < m) : ∃ φ1 φ2 : ℝ → ℝ, ∃ C : ℝ,
    (∀ x, HasDerivAt (fun x => 1 / (1 + Real.exp (m * (x - w)))) (φ1 x) x) ∧
    (∀ x, HasDerivAt φ1 (φ2 x) x) ∧ Continuous φ2 ∧ (∀ x, φ1 x ≤ 0) ∧
    (∀ x, |φ1 x| ≤ C) ∧ (∀ x, |φ2 x| ≤ C) := by
  let e : ℝ → ℝ := fun x => Real.exp (m * (x - w))
  have he : ∀ x, 0 < e x := fun x => Real.exp_pos _
  have hd : ∀ x, HasDerivAt e (m * e x) x := fun x => by
    have := (((hasDerivAt_id x).sub_const w).const_mul m).exp
    refine this.congr_deriv ?_
    simp [e]; ring
  have hec : Continuous e := by fun_prop
  refine ⟨fun x => -m * e x / (1 + e x) ^ 2, fun x => -m ^ 2 * (e x * (1 - e x)) / (1 + e x) ^ 3,
    m + m ^ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := ((hd x).const_add 1).inv (by have := he x; positivity)
    simp only [one_div]
    refine h.congr_deriv ?_
    ring
  · intro x
    have hx := he x
    have h := ((hd x).const_mul (-m)).div (((hd x).const_add 1).fun_pow 2) (by positivity)
    refine h.congr_deriv ?_
    field_simp
    push_cast
    ring
  · exact Continuous.div (by fun_prop) (by fun_prop) fun x => by have := he x; positivity
  · intro x
    have hx := he x
    have : 0 ≤ m * e x / (1 + e x) ^ 2 := by positivity
    have e1 : -m * e x / (1 + e x) ^ 2 = -(m * e x / (1 + e x) ^ 2) := by ring
    simp only [e1]; linarith
  · intro x
    have hx := he x
    have e1 : -m * e x / (1 + e x) ^ 2 = -(m * e x / (1 + e x) ^ 2) := by ring
    simp only [e1]
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hm hx, sq_nonneg m, mul_pos hm (mul_pos hx hx), sq_nonneg (m * (1 + e x))]
  · intro x
    have hx := he x
    simp only
    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ m ^ 2), abs_mul,
      abs_of_pos hx, abs_of_pos (by positivity : 0 < (1 + e x) ^ 3), div_le_iff₀ (by positivity)]
    have h1 : |1 - e x| ≤ 1 + e x := by rw [abs_le]; constructor <;> linarith
    have h2 : e x * |1 - e x| ≤ (1 + e x) ^ 3 := by
      calc _ ≤ e x * (1 + e x) := by gcongr
        _ ≤ _ := by nlinarith [mul_pos hx hx, mul_pos hx (mul_pos hx hx)]
    calc _ ≤ m ^ 2 * (1 + e x) ^ 3 := by gcongr
      _ ≤ _ := by gcongr; linarith

lemma slepian_pi {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A B : ι → κ → ℝ) (orth : ∀ i j, ∑ k, A i k * B j k = 0)
    (diag : ∀ i, ∑ k, A i k * A i k = ∑ k, B i k * B i k)
    (cov : ∀ i j, ∑ k, B i k * B j k ≤ ∑ k, A i k * A j k) (u' u : ℝ) (hu : u' < u) :
    (gP κ).real {g | ∃ i, u < ∑ k, A i k * g k} ≤ (gP κ).real {g | ∃ i, u' < ∑ k, B i k * g k} := by
  classical
  set w := (u + u') / 2 with hw
  let φ : ℕ → ℝ → ℝ := fun m x => 1 / (1 + Real.exp ((m + 1 : ℝ) * (x - w)))
  have φ0 : ∀ m x, 0 ≤ φ m x := fun m x => by simp only [φ]; positivity
  have φle : ∀ m x, φ m x ≤ 1 := fun m x => by
    simp only [φ]; rw [div_le_one (by positivity)]; linarith [Real.exp_pos ((m + 1 : ℝ) * (x - w))]
  have φanti : ∀ m x y, x ≤ y → φ m y ≤ φ m x := fun m x y h => by
    simp only [φ]; gcongr
  have φc : ∀ m, Continuous (φ m) := fun m => by
    refine Continuous.div continuous_const (by fun_prop) fun x => by positivity
  have hlin : ∀ (Q : ι → κ → ℝ) i, Continuous fun g : κ → ℝ => ∑ k, Q i k * g k := by
    intro Q i; fun_prop
  have hmeas : ∀ (Q : ι → κ → ℝ) a, MeasurableSet {g : κ → ℝ | ∃ i, a < ∑ k, Q i k * g k} := by
    intro Q a
    have : {g : κ → ℝ | ∃ i, a < ∑ k, Q i k * g k} = ⋃ i, {g | a < ∑ k, Q i k * g k} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (hlin Q i).measurable
  have hpint : ∀ (Q : ι → κ → ℝ) m, Integrable (fun g => ∏ i, φ m (∑ k, Q i k * g k)) (gP κ) := by
    intro Q m
    refine Integrable.of_bound (continuous_finset_prod _ fun i _ =>
      (φc m).comp (hlin Q i)).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => φ0 _ _)]
    exact Finset.prod_le_one (fun _ _ => φ0 _ _) (fun _ _ => φle _ _)
  have key : ∀ m : ℕ, (gP κ).real {g | ∃ i, u < ∑ k, A i k * g k} * (1 - φ m u) ≤
      1 - (1 - (gP κ).real {g | ∃ i, u' < ∑ k, B i k * g k}) * φ m u' ^ Fintype.card ι := by
    intro m
    obtain ⟨φ1, φ2, C, a1, a2, a3, a4, a5, a6⟩ := cutoff (m + 1 : ℝ) w (by positivity)
    have hs := slepian_smooth A B orth diag cov (φ m) φ1 φ2 C a1 a2 a3 (φ0 m) (φle m) a4 a5 a6
    have b1 : (gP κ).real {g | ∃ i, u < ∑ k, A i k * g k} * (1 - φ m u) ≤
        1 - ∫ g, ∏ i, φ m (∑ k, A i k * g k) ∂(gP κ) := by
      have : ∫ g, ({g | ∃ i, u < ∑ k, A i k * g k}.indicator (fun _ => 1 - φ m u) g) ∂(gP κ) ≤
          ∫ g, (1 - ∏ i, φ m (∑ k, A i k * g k)) ∂(gP κ) := by
        refine integral_mono ((integrable_const _).indicator (hmeas A u))
          ((integrable_const _).sub (hpint A m)) fun g => ?_
        by_cases hg : g ∈ {g | ∃ i, u < ∑ k, A i k * g k}
        · rw [indicator_of_mem hg]
          obtain ⟨i, hi⟩ := hg
          have : ∏ i, φ m (∑ k, A i k * g k) ≤ φ m (∑ k, A i k * g k) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            exact mul_le_of_le_one_right (φ0 _ _)
              (Finset.prod_le_one (fun _ _ => φ0 _ _) (fun _ _ => φle _ _))
          linarith [φanti m _ _ hi.le]
        · rw [indicator_of_notMem hg]
          linarith [Finset.prod_le_one (s := Finset.univ) (f := fun i => φ m (∑ k, A i k * g k))
            (fun _ _ => φ0 _ _) (fun _ _ => φle _ _)]
      rw [integral_indicator_const _ (hmeas A u), integral_sub (integrable_const _) (hpint A m)] at this
      simpa using this
    have b2 : (1 - (gP κ).real {g | ∃ i, u' < ∑ k, B i k * g k}) * φ m u' ^ Fintype.card ι ≤
        ∫ g, ∏ i, φ m (∑ k, B i k * g k) ∂(gP κ) := by
      have : ∫ g, ({g | ∃ i, u' < ∑ k, B i k * g k}ᶜ.indicator
          (fun _ => φ m u' ^ Fintype.card ι) g) ∂(gP κ) ≤
          ∫ g, ∏ i, φ m (∑ k, B i k * g k) ∂(gP κ) := by
        refine integral_mono ((integrable_const _).indicator (hmeas B u').compl) (hpint B m) fun g => ?_
        by_cases hg : g ∈ {g | ∃ i, u' < ∑ k, B i k * g k}ᶜ
        · rw [indicator_of_mem hg]
          simp only [mem_compl_iff, mem_setOf_eq, not_exists, not_lt] at hg
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => φ0 _ _) fun i _ => φanti m _ _ (hg i)
        · rw [indicator_of_notMem hg]
          exact Finset.prod_nonneg fun _ _ => φ0 _ _
      rw [integral_indicator_const _ (hmeas B u').compl, probReal_compl_eq_one_sub (hmeas B u')] at this
      simpa using this
    linarith
  have hm : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun m => φ m u) atTop (𝓝 0) := by
    have : Tendsto (fun m : ℕ => 1 + Real.exp ((m + 1 : ℝ) * (u - w))) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp
        (hm.atTop_mul_const (by rw [hw]; linarith)))
    simpa [φ, Pi.inv_def] using this.inv_tendsto_atTop
  have t2 : Tendsto (fun m => φ m u') atTop (𝓝 1) := by
    have h3 : Tendsto (fun m : ℕ => Real.exp ((m + 1 : ℝ) * (u' - w))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hm.atTop_mul_const_of_neg (by rw [hw]; linarith))
    have := (h3.const_add 1).inv₀ (by norm_num)
    simpa [φ] using this
  have l1 := (tendsto_const_nhds (x := (gP κ).real {g | ∃ i, u < ∑ k, A i k * g k})).mul
    (t1.const_sub 1)
  have l2 := ((t2.pow (Fintype.card ι)).const_mul
    (1 - (gP κ).real {g | ∃ i, u' < ∑ k, B i k * g k})).const_sub 1
  have := le_of_tendsto_of_tendsto' l1 l2 key
  simpa using this

lemma law_fin {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : I → Ω → ℝ) (hi : iIndepFun g P) (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) P)
    {κ : Type*} [Fintype κ] (e : κ → I) (he : Function.Injective e) :
    P.map (fun ω k => g (e k) ω) = gP κ := by
  have h := hi.precomp he
  rw [h.map_fun_eq_pi_map fun k => (hl (e k)).aemeasurable]
  unfold gP
  congr 1
  funext k
  exact (hl (e k)).map_eq

lemma law_fin_real {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : I → Ω → ℝ) (hi : iIndepFun g P) (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) P)
    {κ : Type*} [Fintype κ] (e : κ → I) (he : Function.Injective e) {S : Set (κ → ℝ)}
    (hS : MeasurableSet S) :
    P.real {ω | (fun k => g (e k) ω) ∈ S} = (gP κ).real S := by
  rw [← law_fin g hi hl e he, measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable
    (aemeasurable_pi_lambda _ fun k => (hl (e k)).aemeasurable) hS]
  rfl

theorem slepian {Ω₁ Ω₂ I₁ I₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (g₁ : I₁ → Ω₁ → ℝ) (hi₁ : iIndepFun g₁ P₁) (hl₁ : ∀ i, HasLaw (g₁ i) (gaussianReal 0 1) P₁)
    (g₂ : I₂ → Ω₂ → ℝ) (hi₂ : iIndepFun g₂ P₂) (hl₂ : ∀ i, HasLaw (g₂ i) (gaussianReal 0 1) P₂)
    [Fintype ι] (K₁ : Finset I₁) (K₂ : Finset I₂) (a : ι → I₁ → ℝ) (b : ι → I₂ → ℝ)
    (diag : ∀ i, ∑ k ∈ K₁, a i k * a i k = ∑ k ∈ K₂, b i k * b i k)
    (cov : ∀ i j, ∑ k ∈ K₂, b i k * b j k ≤ ∑ k ∈ K₁, a i k * a j k) (u' u : ℝ) (hu : u' < u) :
    P₁.real {ω | ∃ i, u < ∑ k ∈ K₁, a i k * g₁ k ω} ≤
      P₂.real {ω | ∃ i, u' < ∑ k ∈ K₂, b i k * g₂ k ω} := by
  have hmeas : ∀ {κ : Type _} [Fintype κ] (Q : ι → κ → ℝ) a,
      MeasurableSet {g : κ → ℝ | ∃ i, a < ∑ k, Q i k * g k} := by
    intro κ _ Q a
    have : {g : κ → ℝ | ∃ i, a < ∑ k, Q i k * g k} = ⋃ i, {g | a < ∑ k, Q i k * g k} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (by fun_prop)
  have hmeas' : ∀ {κ : Type _} [Fintype κ] (Q : ι → κ → ℝ) a,
      MeasurableSet {g : κ → ℝ | ∃ i, a < ∑ k, Q i k * g k} := by
    intro κ _ Q a
    have : {g : κ → ℝ | ∃ i, a < ∑ k, Q i k * g k} = ⋃ i, {g | a < ∑ k, Q i k * g k} := by
      ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (by fun_prop)
  have hmix := slepian_pi (κ := K₁ ⊕ K₂) (fun i => Sum.elim (fun k => a i k) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (fun k => b i k)) (by intro i j; simp)
    (by
      intro i; simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_coe_sort K₁ (fun k => a i k * a i k),
        Finset.sum_coe_sort K₂ (fun k => b i k * b i k)]
      exact diag i)
    (by
      intro i j; simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add]
      rw [Finset.sum_coe_sort K₁ (fun k => a i k * a j k),
        Finset.sum_coe_sort K₂ (fun k => b i k * b j k)]
      exact cov i j) u' u hu
  have hself : ∀ (κ : Type _) [Fintype κ], iIndepFun (fun (k : κ) (ω : κ → ℝ) => ω k) (gP κ) ∧
      ∀ k : κ, HasLaw (fun ω : κ → ℝ => ω k) (gaussianReal 0 1) (gP κ) := by
    intro κ _
    refine ⟨iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id, fun k => ⟨(measurable_pi_apply k).aemeasurable, ?_⟩⟩
    unfold gP
    exact (measurePreserving_eval (fun _ : κ => gaussianReal 0 1) k).map_eq
  obtain ⟨s1, s2⟩ := hself (K₁ ⊕ K₂)
  have e1 := law_fin_real _ s1 s2 (Sum.inl : K₁ → K₁ ⊕ K₂) Sum.inl_injective
    (hmeas (fun i (k : K₁) => a i k) u)
  have e2 := law_fin_real _ s1 s2 (Sum.inr : K₂ → K₁ ⊕ K₂) Sum.inr_injective
    (hmeas' (fun i (k : K₂) => b i k) u')
  have e3 := law_fin_real g₁ hi₁ hl₁ (Subtype.val : K₁ → I₁) Subtype.val_injective
    (hmeas (fun i (k : K₁) => a i k) u)
  have e4 := law_fin_real g₂ hi₂ hl₂ (Subtype.val : K₂ → I₂) Subtype.val_injective
    (hmeas' (fun i (k : K₂) => b i k) u')
  simp only [mem_setOf_eq] at e1 e2 e3 e4
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add] at hmix
  rw [e1, e2, ← e3, ← e4] at hmix
  have c1 : ∀ i ω, ∑ k : K₁, a i k * g₁ k ω = ∑ k ∈ K₁, a i k * g₁ k ω := fun i ω =>
    Finset.sum_coe_sort K₁ (fun k => a i k * g₁ k ω)
  have c2 : ∀ i ω, ∑ k : K₂, b i k * g₂ k ω = ∑ k ∈ K₂, b i k * g₂ k ω := fun i ω =>
    Finset.sum_coe_sort K₂ (fun k => b i k * g₂ k ω)
  simpa only [c1, c2] using hmix
/-! ### Prime sums from the zeta function near one -/

lemma zeta_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ σ δ : ℝ, 0 < σ → σ ≤ 1 → 0 ≤ δ → δ ≤ 1 →
    c / (σ + δ) ≤ ‖riemannZeta (1 + σ + δ * Complex.I)‖ ∧
    (‖riemannZeta (1 + σ : ℂ)‖ ≤ C / σ) := by
  let f : ℝ × ℝ → ℝ := fun p => ‖riemannZeta₁ (1 + p.1 + p.2 * Complex.I)‖
  have hf : Continuous f := by
    have := differentiable_riemannZeta₁.continuous
    exact (this.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (1 + p.1 + p.2 * Complex.I : ℂ))).norm
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), by simp⟩
  have hpos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 < f p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine norm_pos_iff.2 ?_
    by_cases h1 : (1 + x + y * Complex.I : ℂ) = 1
    · simp only [h1, riemannZeta₁_one]; exact one_ne_zero
    · intro h0
      have := riemannZeta_eq_inv_sub_mul h1
      rw [h0, mul_zero] at this
      exact riemannZeta_ne_zero_of_one_le_re (by simpa using hx.1) this
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne hf.continuousOn
  refine ⟨f p, f q, hpos p hp, hpos q hq, fun σ δ h1 h2 h3 h4 => ⟨?_, ?_⟩⟩
  · have hs : (1 + σ + δ * Complex.I : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    rw [riemannZeta_eq_inv_sub_mul hs, norm_mul, norm_inv, div_eq_inv_mul]
    have hm : f p ≤ f (σ, δ) := hmin (show (σ, δ) ∈ _ from ⟨⟨h1.le, h2⟩, ⟨h3, h4⟩⟩)
    have hn : ‖(1 + σ + δ * Complex.I : ℂ) - 1‖ ≤ σ + δ := by
      have : (1 + σ + δ * Complex.I : ℂ) - 1 = σ + δ * Complex.I := by ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      simp [abs_of_pos h1, abs_of_nonneg h3]
    have hn0 : 0 < ‖(1 + σ + δ * Complex.I : ℂ) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hs)
    exact mul_le_mul (inv_anti₀ hn0 hn) hm (hpos p hp).le (by positivity)
  · have hs : (1 + σ : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this; linarith
    rw [riemannZeta_eq_inv_sub_mul hs, norm_mul, norm_inv, div_eq_inv_mul]
    have hm : f (σ, 0) ≤ f q := hmax (show (σ, (0 : ℝ)) ∈ _ from ⟨⟨h1.le, h2⟩, by simp⟩)
    have hn : ‖(1 + σ : ℂ) - 1‖ = σ := by simp [abs_of_pos h1]
    rw [hn]
    have : f (σ, 0) = ‖riemannZeta₁ (1 + σ : ℂ)‖ := by simp [f]
    rw [this] at hm
    gcongr

noncomputable def La (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / Real.log n

lemma La_nonneg (n : ℕ) : 0 ≤ La n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)

lemma La_prime {p : ℕ} (hp : p.Prime) : La p = 1 := by
  unfold La
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact div_self (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'

lemma La_le (n : ℕ) : La n ≤ 1 := by
  unfold La
  exact div_le_one_of_le₀ ArithmeticFunction.vonMangoldt_le_log (Real.log_natCast_nonneg n)

/-- log of the modulus of zeta as a cosine series. -/
lemma zeta_series (σ δ : ℝ) (hσ : 0 < σ) :
    Summable (fun n : ℕ => La n * ((n : ℝ) ^ (-(1 + σ)) * Real.cos (δ * Real.log n))) ∧
    Real.log ‖riemannZeta (1 + σ + δ * Complex.I)‖ =
      ∑' n : ℕ, La n * ((n : ℝ) ^ (-(1 + σ)) * Real.cos (δ * Real.log n)) := by
  set s : ℂ := 1 + σ + δ * Complex.I with hs
  have hre : s.re = 1 + σ := by simp [hs]
  have h1 : 1 < s.re := by rw [hre]; linarith
  have hsum : LSeriesSummable (fun n : ℕ => ((La n : ℝ) : ℂ)) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) h1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (La_nonneg n)]
    exact La_le n
  have hterm : ∀ n : ℕ, (LSeries.term (fun n : ℕ => ((La n : ℝ) : ℂ)) s n).re =
      La n * ((n : ℝ) ^ (-(1 + σ)) * Real.cos (δ * Real.log n)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [La]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← Complex.cpow_neg, Complex.re_ofReal_mul]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), Complex.exp_re,
        ← Complex.natCast_log, Real.rpow_def_of_pos hn']
      have a1 : ((Real.log n : ℂ) * -s).re = Real.log n * -(1 + σ) := by
        rw [Complex.re_ofReal_mul]; simp [hs]
      have a2 : ((Real.log n : ℂ) * -s).im = -(δ * Real.log n) := by
        rw [Complex.im_ofReal_mul]; simp [hs]; ring
      rw [a1, a2, Real.cos_neg]
  constructor
  · have := (Complex.hasSum_re hsum.hasSum).summable
    exact this.congr fun n => hterm n
  · have he := riemannZeta_eq_exp_LSeries h1
    have h2 : LSeries (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) / (Real.log n : ℝ)) s
        = LSeries (fun n : ℕ => ((La n : ℝ) : ℂ)) s := by
      congr 1; funext n; simp [La]
    rw [h2] at he
    rw [← he, Complex.norm_exp, Real.log_exp]
    unfold LSeries
    rw [Complex.re_tsum hsum]
    exact tsum_congr hterm

lemma zeta_series0 (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun n : ℕ => La n * (n : ℝ) ^ (-(1 + σ))) ∧
    Real.log ‖riemannZeta (1 + σ : ℂ)‖ = ∑' n : ℕ, La n * (n : ℝ) ^ (-(1 + σ)) := by
  simpa using zeta_series σ 0 hσ

theorem prime_sums : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ Real.log p ≤ L) →
    (∑ p ∈ S, 1 / (p : ℝ) ≤ Real.log L + C) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∑ p ∈ S, (1 - Real.cos (δ * Real.log p)) / (p : ℝ) ≤ Real.log (1 + δ * L) + C) ∧
    (∀ δ : ℝ, 0 ≤ δ →
      ∑ p ∈ S, (1 - Real.cos (δ * Real.log p)) / (p : ℝ) ≤ C * (δ * L) ^ 2) := by
  obtain ⟨c, C, hc, hC, hb⟩ := zeta_bounds
  let D : ℝ := Real.log 2 + |Real.log c| + |Real.log C|
  have hD0 : 0 < D := by
    have := Real.log_pos one_lt_two
    have := abs_nonneg (Real.log c)
    have := abs_nonneg (Real.log C)
    simp only [D]; linarith
  let M : ℝ := Real.exp 1 * 2 * D
  have hM : 0 < M := by positivity
  refine ⟨D + 2 * M, by positivity, fun L hL S hS => ?_⟩
  set σ : ℝ := 1 / L with hσ
  have hL0 : 0 < L := by linarith
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := by rw [hσ, div_le_one hL0]; exact hL
  have hlogσ : Real.log σ = -Real.log L := by rw [hσ, one_div, Real.log_inv]
  have up : ∀ s : ℝ, 0 < s → s ≤ 1 → ∑' n : ℕ, La n * (n : ℝ) ^ (-(1 + s)) ≤
      -Real.log s + |Real.log C| := by
    intro s h0 h1
    have h := (hb s 0 h0 h1 le_rfl zero_le_one)
    rw [← (zeta_series0 s h0).2]
    have hz : 0 < ‖riemannZeta (1 + s : ℂ)‖ := by
      have := h.1
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact lt_of_lt_of_le (by positivity) this
    have := Real.log_le_log hz h.2
    rw [Real.log_div hC.ne' h0.ne'] at this
    linarith [le_abs_self (Real.log C)]
  have lo : ∀ s δ : ℝ, 0 < s → s ≤ 1 → 0 ≤ δ → δ ≤ 1 →
      -Real.log (s + δ) - |Real.log c| ≤
        ∑' n : ℕ, La n * ((n : ℝ) ^ (-(1 + s)) * Real.cos (δ * Real.log n)) := by
    intro s δ h0 h1 h2 h3
    have h := (hb s δ h0 h1 h2 h3).1
    rw [← (zeta_series s δ h0).2]
    have := Real.log_le_log (by positivity) h
    rw [Real.log_div hc.ne' (by positivity)] at this
    linarith [neg_abs_le (Real.log c)]
  have hpp : ∀ p ∈ S, (0 : ℝ) < p ∧ 0 ≤ Real.log p := fun p hp =>
    ⟨by exact_mod_cast (hS p hp).1.pos, Real.log_natCast_nonneg p⟩
  have hpow : ∀ p ∈ S, (p : ℝ) ^ (-(1 + σ)) = 1 / p * Real.exp (-(σ * Real.log p)) := by
    intro p hp
    have h := (hpp p hp).1
    rw [neg_add, Real.rpow_add h, Real.rpow_neg_one, Real.rpow_def_of_pos h (-σ), one_div]
    congr 2; ring
  have hσL : ∀ p ∈ S, σ * Real.log p ≤ 1 := by
    intro p hp
    calc σ * Real.log p ≤ σ * L := by gcongr; exact (hS p hp).2
      _ = 1 := by rw [hσ]; field_simp
  -- first Mertens type bound
  have m1 : ∑ p ∈ S, Real.log p / p ≤ M * L := by
    have hs2 : Summable (fun n : ℕ => La n * (n : ℝ) ^ (-(1 + σ / 2)) - La n * (n : ℝ) ^ (-(1 + σ))) :=
      (zeta_series0 (σ / 2) (by positivity)).1.sub (zeta_series0 σ hσ0).1
    have hd : ∑' n : ℕ, (La n * (n : ℝ) ^ (-(1 + σ / 2)) - La n * (n : ℝ) ^ (-(1 + σ))) ≤ D := by
      rw [((zeta_series0 (σ / 2) (by positivity)).1).tsum_sub (zeta_series0 σ hσ0).1]
      have a := up (σ / 2) (by positivity) (by linarith)
      have b := lo σ 0 hσ0 hσ1 le_rfl zero_le_one
      simp only [zero_mul, Real.cos_zero, mul_one, add_zero] at b
      rw [Real.log_div hσ0.ne' two_ne_zero] at a
      simp only [D]; linarith
    have hnn : ∀ n : ℕ, 0 ≤ La n * (n : ℝ) ^ (-(1 + σ / 2)) - La n * (n : ℝ) ^ (-(1 + σ)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [La]
      · rw [← mul_sub]
        refine mul_nonneg (La_nonneg n) (sub_nonneg.2 ?_)
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hfin := (hs2.sum_le_tsum S fun n _ => hnn n).trans hd
    have hterm : ∀ p ∈ S, Real.log p / p * (σ / 2 * Real.exp (-1)) ≤
        La p * (p : ℝ) ^ (-(1 + σ / 2)) - La p * (p : ℝ) ^ (-(1 + σ)) := by
      intro p hp
      obtain ⟨h0, hl⟩ := hpp p hp
      rw [La_prime (hS p hp).1, one_mul, one_mul, hpow p hp]
      have : (p : ℝ) ^ (-(1 + σ / 2)) = 1 / p * Real.exp (-(σ * Real.log p)) *
          Real.exp (σ / 2 * Real.log p) := by
        rw [neg_add, Real.rpow_add h0, Real.rpow_neg_one, Real.rpow_def_of_pos h0 (-(σ / 2)),
          one_div, mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [this]
      have e1 : σ / 2 * Real.log p ≤ Real.exp (σ / 2 * Real.log p) - 1 := by
        linarith [Real.add_one_le_exp (σ / 2 * Real.log p)]
      have e2 : Real.exp (-1) ≤ Real.exp (-(σ * Real.log p)) :=
        Real.exp_le_exp.2 (by linarith [hσL p hp])
      calc _ = 1 / p * (Real.exp (-1) * (σ / 2 * Real.log p)) := by ring
        _ ≤ 1 / p * (Real.exp (-(σ * Real.log p)) * (Real.exp (σ / 2 * Real.log p) - 1)) := by
          gcongr
        _ = _ := by ring
    have h3 := (Finset.sum_le_sum hterm).trans hfin
    rw [← Finset.sum_mul] at h3
    have h4 : 0 < σ / 2 * Real.exp (-1) := by positivity
    rw [← le_div_iff₀ h4] at h3
    refine h3.trans (le_of_eq ?_)
    simp only [M]
    rw [hσ, Real.exp_neg]
    field_simp
  have m1' : σ * ∑ p ∈ S, Real.log p / p ≤ M := by
    calc _ ≤ σ * (M * L) := by gcongr
      _ = M := by rw [hσ]; field_simp
  have hinv : ∀ p ∈ S, 1 / (p : ℝ) ≤ (p : ℝ) ^ (-(1 + σ)) + σ * (Real.log p / p) := by
    intro p hp
    obtain ⟨h0, hl⟩ := hpp p hp
    rw [hpow p hp]
    have := Real.add_one_le_exp (-(σ * Real.log p))
    have h5 : 1 / (p : ℝ) * 1 ≤ 1 / p * (Real.exp (-(σ * Real.log p)) + σ * Real.log p) := by
      gcongr; linarith
    calc _ = 1 / (p : ℝ) * 1 := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ ∑ p ∈ S, ((p : ℝ) ^ (-(1 + σ)) + σ * (Real.log p / p)) := Finset.sum_le_sum hinv
      _ = ∑ p ∈ S, La p * (p : ℝ) ^ (-(1 + σ)) + σ * ∑ p ∈ S, Real.log p / p := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun p hp => by rw [La_prime (hS p hp).1, one_mul]
      _ ≤ (-Real.log σ + |Real.log C|) + M := by
        refine add_le_add (((zeta_series0 σ hσ0).1.sum_le_tsum S fun n _ =>
          mul_nonneg (La_nonneg n) (by positivity)).trans (up σ hσ0 hσ1)) m1'
      _ ≤ _ := by
        rw [hlogσ]
        have := Real.log_pos one_lt_two
        have := abs_nonneg (Real.log c)
        simp only [D]; linarith
  · intro δ h0 h1
    have hcos : ∀ x : ℝ, 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ 2 := fun x =>
      ⟨by linarith [Real.cos_le_one x], by linarith [Real.neg_one_le_cos x]⟩
    have hsd : Summable (fun n : ℕ => La n * (n : ℝ) ^ (-(1 + σ)) -
        La n * ((n : ℝ) ^ (-(1 + σ)) * Real.cos (δ * Real.log n))) :=
      (zeta_series0 σ hσ0).1.sub (zeta_series σ δ hσ0).1
    have ht : ∑' n : ℕ, (La n * (n : ℝ) ^ (-(1 + σ)) -
        La n * ((n : ℝ) ^ (-(1 + σ)) * Real.cos (δ * Real.log n))) ≤ Real.log (1 + δ * L) + D := by
      rw [(zeta_series0 σ hσ0).1.tsum_sub (zeta_series σ δ hσ0).1]
      have a := up σ hσ0 hσ1
      have b := lo σ δ hσ0 hσ1 h0 h1
      have e : Real.log (1 + δ * L) = Real.log (σ + δ) - Real.log σ := by
        rw [← Real.log_div (by positivity) hσ0.ne']
        congr 1; rw [hσ]; field_simp
      have := Real.log_pos one_lt_two
      rw [e]; simp only [D]; linarith
    calc _ ≤ ∑ p ∈ S, ((La p * (p : ℝ) ^ (-(1 + σ)) -
        La p * ((p : ℝ) ^ (-(1 + σ)) * Real.cos (δ * Real.log p))) + 2 * (σ * (Real.log p / p))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨k0, k2⟩ := hcos (δ * Real.log p)
          obtain ⟨hp0, hl⟩ := hpp p hp
          rw [La_prime (hS p hp).1]
          have h5 := mul_le_mul_of_nonneg_left (hinv p hp) k0
          have h6 : 0 ≤ σ * (Real.log p / p) := by positivity
          have h7 := mul_le_mul_of_nonneg_right k2 h6
          calc _ = (1 - Real.cos (δ * Real.log p)) * (1 / p) := by ring
            _ ≤ _ := h5
            _ ≤ _ := by linarith
      _ ≤ (Real.log (1 + δ * L) + D) + 2 * M := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          refine add_le_add ((hsd.sum_le_tsum S fun n _ => ?_).trans ht) (by linarith)
          have := mul_nonneg (mul_nonneg (La_nonneg n)
            (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-(1 + σ)))) (hcos (δ * Real.log n)).1
          linarith
      _ = _ := by ring
  · intro δ h0
    calc _ ≤ ∑ p ∈ S, δ ^ 2 * L * (Real.log p / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp0, hl⟩ := hpp p hp
          have h5 := Real.one_sub_sq_div_two_le_cos (x := δ * Real.log p)
          have h6 : (δ * Real.log p) ^ 2 ≤ δ ^ 2 * L * Real.log p := by
            have := mul_le_mul_of_nonneg_left (hS p hp).2 (by positivity : 0 ≤ δ ^ 2 * Real.log p)
            nlinarith
          rw [← mul_div_assoc]
          have h7 : 0 ≤ δ ^ 2 * L * Real.log p := by positivity
          gcongr
          linarith
      _ ≤ δ ^ 2 * L * (M * L) := by rw [← Finset.mul_sum]; gcongr
      _ = M * (δ * L) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
/-! ### The tree recursion -/

noncomputable def cell (j : ℕ) (h : ℝ) : ℕ := ⌊(2 : ℝ) ^ j * h⌋₊

lemma cell_succ (j : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    cell (j + 1) h = 2 * cell j h ∨ cell (j + 1) h = 2 * cell j h + 1 := by
  have h0 : 0 ≤ (2 : ℝ) ^ j * h := by positivity
  have e : (2 : ℝ) ^ (j + 1) * h = 2 * ((2 : ℝ) ^ j * h) := by ring
  have a1 : 2 * cell j h ≤ cell (j + 1) h := by
    unfold cell
    refine Nat.le_floor ?_
    rw [e]; push_cast
    linarith [Nat.floor_le h0]
  have a2 : cell (j + 1) h < 2 * cell j h + 2 := by
    unfold cell
    rw [Nat.floor_lt (by positivity), e]
    push_cast
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ j * h)]
  omega

section tree
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (γ : ℕ × ℕ → Ω → ℝ) (σ : ℕ → ℝ) (N : ℕ) (H : Finset ℝ)

noncomputable def Rt (j : ℕ) (h : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Ioc j N, σ i * γ (i, cell i h) ω

def Ev (j a : ℕ) (x : ℝ) : Set Ω := {ω | ∃ h ∈ H, cell j h = a ∧ x < Rt γ σ N j h ω}

noncomputable def qt (j : ℕ) (x : ℝ) : ℝ := ⨆ a : ℕ, P.real (Ev γ σ N H j a x)

lemma qt_bdd (j : ℕ) (x : ℝ) : BddAbove (range fun a : ℕ => P.real (Ev γ σ N H j a x)) :=
  ⟨1, by rintro _ ⟨a, rfl⟩; exact measureReal_le_one⟩

lemma qt_ge (j a : ℕ) (x : ℝ) : P.real (Ev γ σ N H j a x) ≤ qt P γ σ N H j x :=
  le_ciSup (qt_bdd P γ σ N H j x) a

lemma qt_nonneg (j : ℕ) (x : ℝ) : 0 ≤ qt P γ σ N H j x :=
  measureReal_nonneg.trans (qt_ge P γ σ N H j 0 x)

lemma qt_le_one (j : ℕ) (x : ℝ) : qt P γ σ N H j x ≤ 1 :=
  ciSup_le fun _ => measureReal_le_one

lemma qt_anti (j : ℕ) : Antitone (qt P γ σ N H j) := by
  intro x y hxy
  refine ciSup_le fun a => (measureReal_mono ?_).trans (qt_ge P γ σ N H j a x)
  rintro ω ⟨h, hh, h1, h2⟩
  exact ⟨h, hh, h1, hxy.trans_lt h2⟩

lemma qt_end (x : ℝ) (hx : 0 ≤ x) : qt P γ σ N H N x = 0 := by
  refine le_antisymm (ciSup_le fun a => ?_) (qt_nonneg P γ σ N H N x)
  have : Ev γ σ N H N a x = ∅ := by
    ext ω
    simp only [Ev, Rt, Finset.Ioc_self, Finset.sum_empty, mem_setOf_eq, mem_empty_iff_false,
      iff_false, not_exists, not_and, not_lt]
    exact fun _ _ _ => hx
  rw [this]; simp

variable {P γ}

lemma qt_step (hi : iIndepFun γ P) (hl : ∀ i, HasLaw (γ i) (gaussianReal 0 1) P)
    (hH : ∀ h ∈ H, 0 ≤ h) (j : ℕ) (hj : j < N) (x : ℝ) :
    qt P γ σ N H j x ≤ 2 * ∫ g, qt P γ σ N H (j + 1) (x - σ (j + 1) * g) ∂(gaussianReal 0 1) := by
  have hqm : Measurable fun g : ℝ => qt P γ σ N H (j + 1) (x - σ (j + 1) * g) :=
    (qt_anti P γ σ N H (j + 1)).measurable.comp (by fun_prop)
  have hqi : Integrable (fun g : ℝ => qt P γ σ N H (j + 1) (x - σ (j + 1) * g)) (gaussianReal 0 1) := by
    refine Integrable.of_bound hqm.aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (qt_nonneg _ _ _ _ _ _ _)]
    exact qt_le_one _ _ _ _ _ _ _
  have key : ∀ b : ℕ, P.real {ω | ∃ h ∈ H, cell (j + 1) h = b ∧ x < Rt γ σ N j h ω} ≤
      ∫ g, qt P γ σ N H (j + 1) (x - σ (j + 1) * g) ∂(gaussianReal 0 1) := by
    intro b
    classical
    let S : Finset (ℕ × ℕ) := {(j + 1, b)}
    let T : Finset (ℕ × ℕ) := (Finset.Ioc (j + 1) N ×ˢ H).image fun p => (p.1, cell p.1 p.2)
    have hST : Disjoint S T := by
      rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨⟨i, h'⟩, hm, he⟩ := Finset.mem_image.1 h
      have h1 := (Finset.mem_Ioc.1 (Finset.mem_product.1 hm).1).1
      have h2 := congrArg Prod.fst he
      simp only at h1 h2
      omega
    have hind := hi.indepFun_finset₀ S T hST fun i => (hl i).aemeasurable
    let pS : (S → ℝ) → ℝ := fun f => f ⟨(j + 1, b), Finset.mem_singleton_self _⟩
    have hpS : Measurable pS := measurable_pi_apply _
    have hind2 := hind.comp hpS measurable_id
    have hU : AEMeasurable (γ (j + 1, b)) P := (hl _).aemeasurable
    have hV : AEMeasurable (fun ω (i : T) => γ i ω) P :=
      aemeasurable_pi_lambda _ fun i => (hl i).aemeasurable
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hU hV).1 hind2
    let rT : ℝ → (T → ℝ) → ℝ := fun h f =>
      ∑ i ∈ Finset.Ioc (j + 1) N, σ i * (if hh : (i, cell i h) ∈ T then f ⟨_, hh⟩ else 0)
    have hrT : ∀ h, Measurable (rT h) := by
      intro h
      refine Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _
      by_cases hh : (i, cell i h) ∈ T
      · simp only [hh, dif_pos]; exact measurable_pi_apply _
      · simp only [hh, dif_neg, not_false_iff]; exact measurable_const
    have hrTe : ∀ h ∈ H, ∀ ω, rT h (fun i => γ i ω) = Rt γ σ N (j + 1) h ω := by
      intro h hh ω
      refine Finset.sum_congr rfl fun i hi' => ?_
      have : (i, cell i h) ∈ T := Finset.mem_image.2 ⟨(i, h), Finset.mem_product.2 ⟨hi', hh⟩, rfl⟩
      rw [dif_pos this]
    let G : Set (ℝ × (T → ℝ)) := {p | ∃ h ∈ H, cell (j + 1) h = b ∧ x - σ (j + 1) * p.1 < rT h p.2}
    have hG : MeasurableSet G := by
      have : G = ⋃ h ∈ H, {p : ℝ × (T → ℝ) | cell (j + 1) h = b ∧ x - σ (j + 1) * p.1 < rT h p.2} := by
        ext p; simp only [G, mem_setOf_eq, mem_iUnion, exists_prop]
      rw [this]
      refine Finset.measurableSet_biUnion _ fun h _ => ?_
      refine (MeasurableSet.const _).inter (measurableSet_lt (by fun_prop) ((hrT h).comp measurable_snd))
    have hE : {ω | ∃ h ∈ H, cell (j + 1) h = b ∧ x < Rt γ σ N j h ω} =
        (fun ω => (γ (j + 1, b) ω, fun i : T => γ i ω)) ⁻¹' G := by
      ext ω
      simp only [mem_setOf_eq, mem_preimage, G]
      refine exists_congr fun h => and_congr_right fun hh => and_congr_right fun hb => ?_
      rw [hrTe h hh ω]
      have : Rt γ σ N j h ω = σ (j + 1) * γ (j + 1, b) ω + Rt γ σ N (j + 1) h ω := by
        unfold Rt
        rw [← hb, ← Finset.sum_Ioc_consecutive _ (Nat.le_succ j) hj, Nat.Ioc_succ_singleton,
          Finset.sum_singleton]
      rw [this]
      constructor <;> intro h <;> linarith
    have hae : AEMeasurable (fun ω => (γ (j + 1, b) ω, fun i : T => γ i ω)) P := hU.prodMk hV
    have : IsProbabilityMeasure (P.map fun ω (i : T) => γ i ω) := Measure.isProbabilityMeasure_map hV
    rw [hE, measureReal_def, ← Measure.map_apply_of_aemeasurable hae hG]
    have hprod' : P.map (fun ω => (γ (j + 1, b) ω, fun i : T => γ i ω)) =
        (gaussianReal 0 1).prod (P.map fun ω (i : T) => γ i ω) := by
      rw [← (hl (j + 1, b)).map_eq]; exact hprod
    rw [hprod', Measure.prod_apply hG, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun g => qt_nonneg _ _ _ _ _ _ _) hqm.aestronglyMeasurable]
    refine ENNReal.toReal_mono ?_ (lintegral_mono fun g => ?_)
    · have := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => qt_nonneg _ _ _ _ _ _ _)).1
        hqi.hasFiniteIntegral
      exact this.ne
    · rw [Measure.map_apply_of_aemeasurable hV (measurable_prodMk_left hG)]
      have : (fun ω (i : T) => γ i ω) ⁻¹' (Prod.mk g ⁻¹' G) =
          Ev γ σ N H (j + 1) b (x - σ (j + 1) * g) := by
        ext ω
        simp only [mem_preimage, G, mem_setOf_eq, Ev]
        refine exists_congr fun h => and_congr_right fun hh => and_congr_right fun hb => ?_
        rw [hrTe h hh ω]
      rw [this, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (qt_ge P γ σ N H (j + 1) b _)
  refine ciSup_le fun a => ?_
  have hsub : Ev γ σ N H j a x ⊆
      {ω | ∃ h ∈ H, cell (j + 1) h = 2 * a ∧ x < Rt γ σ N j h ω} ∪
      {ω | ∃ h ∈ H, cell (j + 1) h = 2 * a + 1 ∧ x < Rt γ σ N j h ω} := by
    rintro ω ⟨h, hh, h1, h2⟩
    rcases cell_succ j h (hH h hh) with h3 | h3
    · exact Or.inl ⟨h, hh, by rw [h3, h1], h2⟩
    · exact Or.inr ⟨h, hh, by rw [h3, h1], h2⟩
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith [key (2 * a), key (2 * a + 1)]

lemma qt_root (hH : ∀ h ∈ H, 0 ≤ h ∧ h ≤ 1) (x : ℝ) :
    P.real {ω | ∃ h ∈ H, x < Rt γ σ N 0 h ω} ≤ 2 * qt P γ σ N H 0 x := by
  have hsub : {ω | ∃ h ∈ H, x < Rt γ σ N 0 h ω} ⊆ Ev γ σ N H 0 0 x ∪ Ev γ σ N H 0 1 x := by
    rintro ω ⟨h, hh, h2⟩
    have h3 : cell 0 h < 2 := by
      unfold cell
      rw [Nat.floor_lt (by have := (hH h hh).1; positivity)]
      have := (hH h hh).2
      norm_num; linarith
    interval_cases hc : cell 0 h
    · exact Or.inl ⟨h, hh, hc, h2⟩
    · exact Or.inr ⟨h, hh, hc, h2⟩
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith [qt_ge P γ σ N H 0 0 x, qt_ge P γ σ N H 0 1 x]
end tree
/-! ### The supersolution -/

lemma g0_integral (F : ℝ → ℝ) :
    ∫ g, F g ∂(gaussianReal 0 1) = ∫ g, gaussianPDFReal 0 1 g * F g := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simp

lemma g_integrable_iff (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (F : ℝ → ℝ) :
    Integrable F (gaussianReal m v) ↔ Integrable (fun g => gaussianPDFReal m v g * F g) := by
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [toReal_gaussianPDF]

lemma g0_id : Integrable (fun g : ℝ => g) (gaussianReal 0 1) :=
  memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)

lemma g0_sq : Integrable (fun g : ℝ => g ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

lemma pdf0 (g : ℝ) : gaussianPDFReal 0 1 g = (√(2 * Real.pi))⁻¹ * Real.exp (-g ^ 2 / 2) := by
  simp [gaussianPDFReal]

lemma closed_form (s t a : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∫ g, (a - s * g) * Real.exp (-(a - s * g) ^ 2 / (2 * s ^ 2 * t)) ∂(gaussianReal 0 1) =
      √(t / (t + 1)) * (t / (t + 1)) * a * Real.exp (-a ^ 2 / (2 * s ^ 2 * (t + 1))) := by
  have hr : 0 < t / (t + 1) := by positivity
  let r : ℝ≥0 := ⟨t / (t + 1), hr.le⟩
  have hr0 : r ≠ 0 := by
    intro h; exact hr.ne' (congrArg NNReal.toReal h)
  let m : ℝ := a / (s * (t + 1))
  have hid : ∀ g, gaussianPDFReal 0 1 g *
      ((a - s * g) * Real.exp (-(a - s * g) ^ 2 / (2 * s ^ 2 * t))) =
      (√(t / (t + 1)) * Real.exp (-a ^ 2 / (2 * s ^ 2 * (t + 1)))) *
        (gaussianPDFReal m r g * (a - s * g)) := by
    intro g
    rw [pdf0]
    unfold gaussianPDFReal
    have e1 : ((r : ℝ≥0) : ℝ) = t / (t + 1) := rfl
    rw [e1, Real.sqrt_mul (by positivity) (t / (t + 1))]
    have hsq : √(t / (t + 1)) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    have e2 : Real.exp (-g ^ 2 / 2) * Real.exp (-(a - s * g) ^ 2 / (2 * s ^ 2 * t)) =
        Real.exp (-a ^ 2 / (2 * s ^ 2 * (t + 1))) *
          Real.exp (-(g - m) ^ 2 / (2 * (t / (t + 1)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [m]
      field_simp
      ring
    calc _ = (√(2 * Real.pi))⁻¹ * (a - s * g) *
          (Real.exp (-g ^ 2 / 2) * Real.exp (-(a - s * g) ^ 2 / (2 * s ^ 2 * t))) := by ring
      _ = _ := by rw [e2]; field_simp
  have hm : ∫ g, (a - s * g) ∂(gaussianReal m r) = a - s * m := by
    have hi : Integrable (fun g : ℝ => g) (gaussianReal m r) :=
      memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
      integral_id_gaussianReal]
    simp
  rw [integral_gaussianReal_eq_integral_smul hr0] at hm
  simp only [smul_eq_mul] at hm
  rw [g0_integral]
  simp_rw [hid]
  rw [integral_const_mul, hm]
  simp only [m]
  field_simp
  ring

section
variable (c s : ℝ) (hc : c = Real.log 2) (hs0 : 0 < s) (hs : 2 * s ^ 2 = c)
include hc hs

lemma tilt_id (z g : ℝ) (f : ℝ → ℝ) :
    gaussianPDFReal 0 1 g * (2 * (Real.exp (-2 * (z + c - s * g)) * f (z + c - s * g))) =
      (fun g' => Real.exp (-2 * z) * (gaussianPDFReal 0 1 g' * f (z - s * g'))) (g - 2 * s) := by
  simp only [pdf0]
  have e0 : z - s * (g - 2 * s) = z + c - s * g := by linear_combination hs
  rw [e0]
  have h2 : (2 : ℝ) = Real.exp c := by rw [hc, Real.exp_log two_pos]
  have e1 : Real.exp c * (Real.exp (-2 * (z + c - s * g)) * Real.exp (-g ^ 2 / 2)) =
      Real.exp (-2 * z) * Real.exp (-(g - 2 * s) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination hs
  rw [← h2] at e1
  linear_combination ((√(2 * Real.pi))⁻¹ * f (z + c - s * g)) * e1

lemma tilt_integral (z : ℝ) (f : ℝ → ℝ) :
    2 * ∫ g, Real.exp (-2 * (z + c - s * g)) * f (z + c - s * g) ∂(gaussianReal 0 1) =
      Real.exp (-2 * z) * ∫ g, f (z - s * g) ∂(gaussianReal 0 1) := by
  rw [← integral_const_mul, g0_integral, g0_integral]
  simp_rw [tilt_id c s hc hs z _ f]
  rw [integral_sub_right_eq_self
    (fun g' => Real.exp (-2 * z) * (gaussianPDFReal 0 1 g' * f (z - s * g'))) (2 * s),
    integral_const_mul]

lemma tilt_integrable (z : ℝ) (f : ℝ → ℝ)
    (h : Integrable (fun g => f (z - s * g)) (gaussianReal 0 1)) :
    Integrable (fun g => Real.exp (-2 * (z + c - s * g)) * f (z + c - s * g)) (gaussianReal 0 1) := by
  have h1 := ((g_integrable_iff 0 1 one_ne_zero _).1 h).const_mul (Real.exp (-2 * z))
  have h2 := h1.comp_sub_right (2 * s)
  have h3 : Integrable (fun g => 2 * (Real.exp (-2 * (z + c - s * g)) * f (z + c - s * g)))
      (gaussianReal 0 1) := by
    rw [g_integrable_iff 0 1 one_ne_zero]
    exact h2.congr (ae_of_all _ fun g => (tilt_id c s hc hs z g f).symm)
  have := h3.const_mul (1 / 2)
  exact this.congr (ae_of_all _ fun g => by simp only; ring)

include hs0 in
lemma tail_nonneg (ζ : ℝ) (hζ : -(1 / 5) ≤ ζ) :
    0 ≤ ∫ g, (if ζ - s * g < 0 then 1 + (ζ - s * g) else 0) ∂(gaussianReal 0 1) := by
  have hc1 : 0.69 < c := by rw [hc]; linarith [Real.log_two_gt_d9]
  have hc2 : c < 0.7 := by rw [hc]; linarith [Real.log_two_lt_d9]
  let F : ℝ → ℝ := fun g => 1 / (2 * s) * (s * g - ζ) * gaussianPDFReal 0 1 g
  let F' : ℝ → ℝ := fun g => 1 / (2 * s) * (s - (s * g - ζ) * g) * gaussianPDFReal 0 1 g
  have hF : ∀ g, HasDerivAt F (F' g) g := by
    intro g
    have h1 : HasDerivAt (fun g => gaussianPDFReal 0 1 g) (-g * gaussianPDFReal 0 1 g) g := by
      have : (fun g => gaussianPDFReal 0 1 g) =
          fun g => (√(2 * Real.pi))⁻¹ * Real.exp (-g ^ 2 / 2) := funext pdf0
      rw [this, pdf0]
      have h := ((((hasDerivAt_id g).fun_pow 2).fun_neg.div_const 2).exp).const_mul (√(2 * Real.pi))⁻¹
      refine h.congr_deriv ?_
      simp; ring
    have h2 : HasDerivAt (fun g => 1 / (2 * s) * (s * g - ζ)) (1 / (2 * s) * s) g := by
      have := (((hasDerivAt_id g).const_mul s).sub_const ζ).const_mul (1 / (2 * s))
      simpa using this
    refine (h2.fun_mul h1).congr_deriv ?_
    simp only [F']; ring
  have hFi : Integrable F := by
    have h := (((g0_id.const_mul s).sub (integrable_const ζ)).const_mul (1 / (2 * s)))
    exact ((g_integrable_iff 0 1 one_ne_zero _).1 h).congr (ae_of_all _ fun g => by
      simp only [F, Pi.sub_apply]; ring)
  have hFi' : Integrable F' := by
    have h := (((integrable_const s).sub ((g0_sq.const_mul s).sub (g0_id.const_mul ζ))).const_mul
      (1 / (2 * s)))
    exact ((g_integrable_iff 0 1 one_ne_zero _).1 h).congr (ae_of_all _ fun g => by
      simp only [F', Pi.sub_apply]; ring)
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := ζ / s) (fun x _ => hF x)
    hFi'.integrableOn hFi.integrableOn
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (a := ζ / s) (fun x _ => hF x)
    hFi'.integrableOn ht
  have hF0 : F (ζ / s) = 0 := by simp only [F]; field_simp; ring
  rw [hF0, sub_zero] at hI
  rw [g0_integral]
  have he : (fun g => gaussianPDFReal 0 1 g * (if ζ - s * g < 0 then 1 + (ζ - s * g) else 0)) =
      (Ioi (ζ / s)).indicator (fun g => gaussianPDFReal 0 1 g * (1 + (ζ - s * g))) := by
    funext g
    have : g ∈ Ioi (ζ / s) ↔ ζ - s * g < 0 := by
      rw [mem_Ioi, div_lt_iff₀ hs0]; constructor <;> intro h <;> linarith
    by_cases h : ζ - s * g < 0
    · rw [if_pos h, indicator_of_mem (this.2 h)]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (this.1 h')), mul_zero]
  rw [he, integral_indicator measurableSet_Ioi]
  refine hI.ge.trans ?_
  have hi2 : Integrable (fun g => gaussianPDFReal 0 1 g * (1 + (ζ - s * g))) :=
    (g_integrable_iff 0 1 one_ne_zero _).1
      ((integrable_const 1).add ((integrable_const ζ).sub (g0_id.const_mul s)))
  refine setIntegral_mono_on hFi'.integrableOn hi2.integrableOn measurableSet_Ioi fun g hg => ?_
  simp only [F']
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _)
  have hu : 0 < s * g - ζ := by
    rw [mem_Ioi, div_lt_iff₀ hs0] at hg; linarith
  set u := s * g - ζ with hud
  have hgs : g = (u + ζ) / s := by rw [hud]; field_simp; ring
  have e1 : 1 / (2 * s) * (s - u * g) = 1 / 2 - u * (u + ζ) / c := by
    rw [hgs, ← hs]; field_simp
  have e2 : 1 + (ζ - s * g) = 1 - u := by rw [hud]; ring
  rw [e1, e2, sub_le_sub_iff, ← sub_nonneg]
  have : 1 - u + u * (u + ζ) / c - (1 / 2 + 0) = (c * (1 / 2 - u) + u * (u + ζ)) / c := by
    field_simp; ring
  have h3 : 0 ≤ (c * (1 / 2 - u) + u * (u + ζ)) / c := by
    refine div_nonneg ?_ (by linarith)
    nlinarith [sq_nonneg (u - 0.45), mul_nonneg hu.le (by linarith : 0 ≤ ζ + 1 / 5)]
  have hc0 : 0 < c := by linarith
  have e3 : 1 - u + u * (u + ζ) / c - 1 / 2 = (c * (1 / 2 - u) + u * (u + ζ)) / c := by
    field_simp; ring
  linarith

include hs0 in
lemma step_lemma (t t' β A : ℝ) (ht : 100 ≤ t) (ht' : t + 1 < t') (hβ : 1 ≤ β)
    (hδ : 3 / 4 * Real.log (t' / t) ≤ 1 / 5) (u : ℝ → ℝ) (hu0 : ∀ x, 0 ≤ u x)
    (hu1 : ∀ x, u x ≤ 1)
    (hu : ∀ z, 0 ≤ z → u (A - 3 / 4 * Real.log t + z) ≤
      β * Real.exp (-2 * z) * (z + 4) * Real.exp (-(z + 4) ^ 2 / (c * t))) (z : ℝ) (hz : 0 ≤ z) :
    2 * ∫ g, u (A + c - 3 / 4 * Real.log t' + z - s * g) ∂(gaussianReal 0 1) ≤
      (β * (√(t' / (t + 1)) * (t' / (t + 1)) *
        Real.exp ((3 / 4 * Real.log (t' / t)) ^ 2 / (c * (t' - t - 1))))) *
      Real.exp (-2 * z) * (z + 4) * Real.exp (-(z + 4) ^ 2 / (c * t')) := by
  have hc1 : 0.69 < c := by rw [hc]; linarith [Real.log_two_gt_d9]
  have hc2 : c < 0.7 := by rw [hc]; linarith [Real.log_two_lt_d9]
  have ht0 : 0 < t := by linarith
  have ht0' : 0 < t' := by linarith
  set δ := 3 / 4 * Real.log (t' / t) with hδd
  have hδ0 : 0 ≤ δ := by
    have : 1 ≤ t' / t := by rw [le_div_iff₀ ht0]; linarith
    have := Real.log_nonneg this
    positivity
  have hlog : 3 / 4 * Real.log t' = δ + 3 / 4 * Real.log t := by
    rw [hδd, Real.log_div ht0'.ne' ht0.ne']; ring
  let f1 : ℝ → ℝ := fun w => (w + 4) * Real.exp (-(w + 4) ^ 2 / (c * t))
  let f2 : ℝ → ℝ := fun w => if w < 0 then 1 + w else 0
  let f : ℝ → ℝ := fun w => β * (f1 w - f2 w)
  have hpt : ∀ w, u (A - 3 / 4 * Real.log t + w) ≤ Real.exp (-2 * w) * f w := by
    intro w
    by_cases hw : w < 0
    · refine (hu1 _).trans ?_
      have h1 : 1 ≤ Real.exp (-2 * w) := Real.one_le_exp (by linarith)
      have h2 : w + 2 ≤ f1 w := by
        simp only [f1]
        by_cases h4 : 0 ≤ w + 4
        · have hE : 1 / 2 ≤ Real.exp (-(w + 4) ^ 2 / (c * t)) := by
            have a1 : (w + 4) ^ 2 / (c * t) ≤ 1 / 2 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith
            have a2 := Real.add_one_le_exp (-(w + 4) ^ 2 / (c * t))
            rw [neg_div] at a2 ⊢
            linarith
          nlinarith
        · have hE : Real.exp (-(w + 4) ^ 2 / (c * t)) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_div]
            have : 0 ≤ (w + 4) ^ 2 / (c * t) := by positivity
            linarith
          nlinarith
      have h3 : 1 ≤ f w := by
        simp only [f, f2, if_pos hw]
        nlinarith
      nlinarith
    · refine (hu w (not_lt.1 hw)).trans (le_of_eq ?_)
      simp only [f, f1, f2, if_neg hw]; ring
  have hf1m : Measurable f1 := by fun_prop
  have hf2m : Measurable f2 := Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have hlin : ∀ a : ℝ, Integrable (fun g : ℝ => a - s * g) (gaussianReal 0 1) := fun a =>
    (integrable_const a).sub (g0_id.const_mul s)
  have hi1 : Integrable (fun g => f1 (z - δ - s * g)) (gaussianReal 0 1) := by
    refine (hlin (z - δ + 4)).mono (hf1m.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    simp only [f1, norm_mul]
    have e : z - δ - s * g + 4 = z - δ + 4 - s * g := by ring
    rw [e]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_div]
    have : 0 ≤ (z - δ + 4 - s * g) ^ 2 / (c * t) := by positivity
    linarith
  have hi2 : Integrable (fun g => f2 (z - δ - s * g)) (gaussianReal 0 1) := by
    refine (hlin (1 + (z - δ))).mono (hf2m.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    simp only [f2]
    split_ifs
    · exact le_of_eq (by congr 1; ring)
    · simp
  have hif : Integrable (fun g => f (z - δ - s * g)) (gaussianReal 0 1) :=
    (hi1.sub hi2).const_mul β
  have hm : ∫ g, u (A + c - 3 / 4 * Real.log t' + z - s * g) ∂(gaussianReal 0 1) ≤
      ∫ g, Real.exp (-2 * (z - δ + c - s * g)) * f (z - δ + c - s * g) ∂(gaussianReal 0 1) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun g => hu0 _)
      (tilt_integrable c s hc hs (z - δ) f hif) (ae_of_all _ fun g => ?_)
    have := hpt (z - δ + c - s * g)
    have e : A + c - 3 / 4 * Real.log t' + z - s * g =
        A - 3 / 4 * Real.log t + (z - δ + c - s * g) := by rw [hlog]; ring
    simp only [e]
    exact this
  have hT := tail_nonneg c s hc hs0 hs (z - δ) (by linarith)
  have hcl := closed_form s t (z - δ + 4) hs0 ht0
  have hI : ∫ g, f (z - δ - s * g) ∂(gaussianReal 0 1) ≤
      β * (√(t / (t + 1)) * (t / (t + 1)) * (z - δ + 4) *
        Real.exp (-(z - δ + 4) ^ 2 / (c * (t + 1)))) := by
    simp only [f]
    rw [integral_const_mul, integral_sub hi1 hi2]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have e : ∫ g, f1 (z - δ - s * g) ∂(gaussianReal 0 1) =
        √(t / (t + 1)) * (t / (t + 1)) * (z - δ + 4) *
        Real.exp (-(z - δ + 4) ^ 2 / (c * (t + 1))) := by
      rw [hs] at hcl
      rw [← hcl]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only [f1]
      have e : z - δ - s * g + 4 = z - δ + 4 - s * g := by ring
      rw [e]
    rw [e]
    linarith
  have hexpδ : Real.exp (2 * δ) = √(t' / t) * (t' / t) := by
    have hp : 0 < t' / t := by positivity
    have : 2 * δ = Real.log (t' / t) / 2 + Real.log (t' / t) := by rw [hδd]; ring
    rw [this, Real.exp_add, Real.exp_log hp, ← Real.log_sqrt hp.le,
      Real.exp_log (Real.sqrt_pos.2 hp)]
  have hroot : √(t' / t) * (t' / t) * (√(t / (t + 1)) * (t / (t + 1))) =
      √(t' / (t + 1)) * (t' / (t + 1)) := by
    have e1 : t' / (t + 1) = t' / t * (t / (t + 1)) := by field_simp
    rw [e1, Real.sqrt_mul (by positivity)]; ring
  have hτ : 0 < t' - t - 1 := by linarith
  have hquad : -(z - δ + 4) ^ 2 / (c * (t + 1)) ≤
      δ ^ 2 / (c * (t' - t - 1)) + -(z + 4) ^ 2 / (c * t') := by
    have hc0 : 0 < c := by linarith
    have hsos : δ ^ 2 / (c * (t' - t - 1)) + -(z + 4) ^ 2 / (c * t') + (z - δ + 4) ^ 2 / (c * (t + 1))
        = ((z - δ + 4) * (t' - t - 1) - δ * (t + 1)) ^ 2 / (c * (t' - t - 1) * t' * (t + 1)) := by
      field_simp
      ring
    have h0 : 0 ≤ ((z - δ + 4) * (t' - t - 1) - δ * (t + 1)) ^ 2 /
        (c * (t' - t - 1) * t' * (t + 1)) := by positivity
    rw [neg_div (c * (t + 1))]
    linarith
  calc _ ≤ 2 * ∫ g, Real.exp (-2 * (z - δ + c - s * g)) * f (z - δ + c - s * g)
        ∂(gaussianReal 0 1) := by linarith
    _ = Real.exp (-2 * (z - δ)) * ∫ g, f (z - δ - s * g) ∂(gaussianReal 0 1) :=
        tilt_integral c s hc hs (z - δ) f
    _ ≤ Real.exp (-2 * (z - δ)) * (β * (√(t / (t + 1)) * (t / (t + 1)) * (z - δ + 4) *
        Real.exp (-(z - δ + 4) ^ 2 / (c * (t + 1))))) := by gcongr
    _ ≤ Real.exp (-2 * (z - δ)) * (β * (√(t / (t + 1)) * (t / (t + 1)) * (z + 4) *
        (Real.exp (δ ^ 2 / (c * (t' - t - 1))) * Real.exp (-(z + 4) ^ 2 / (c * t'))))) := by
        rw [← Real.exp_add]
        have : z - δ + 4 ≤ z + 4 := by linarith
        gcongr
    _ = _ := by
        have : Real.exp (-2 * (z - δ)) = Real.exp (-2 * z) * (√(t' / t) * (t' / t)) := by
          rw [← hexpδ, ← Real.exp_add]; congr 1; ring
        rw [this, ← hroot]; ring
end
section
variable (c s : ℝ) (hc : c = Real.log 2) (hs0 : 0 < s) (hs : 2 * s ^ 2 = c)

lemma integral_exp_g0 (a : ℝ) : Integrable (fun g : ℝ => Real.exp (a * g)) (gaussianReal 0 1) ∧
    ∫ g, Real.exp (a * g) ∂(gaussianReal 0 1) = Real.exp (a ^ 2 / 2) := by
  refine ⟨integrable_exp_mul_gaussianReal a, ?_⟩
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
  simpa [mgf] using this

include hc in
lemma fine_part (C' : ℝ) (hC' : 0 < C') (n N : ℕ) (hnN : n ≤ N) (σ : ℕ → ℝ)
    (hσ : ∀ i, σ (n + i + 1) ^ 2 = C' * (1 / 2) ^ (i + 1)) (q : ℕ → ℝ → ℝ)
    (hq0 : ∀ j x, 0 ≤ q j x) (hq1 : ∀ j x, q j x ≤ 1)
    (hqN : ∀ x, 0 ≤ x → q N x = 0)
    (hstep : ∀ j, j < N → ∀ x, q j x ≤ 2 * ∫ g, q (j + 1) (x - σ (j + 1) * g) ∂(gaussianReal 0 1))
    (l : ℝ) (hl : 0 < l) (x : ℝ) :
    q n x ≤ Real.exp (2 * c + 3 * C' / 2 * l ^ 2 - l * x) := by
  have hc0 : 0 < c := by rw [hc]; exact Real.log_pos one_lt_two
  have main : ∀ m i : ℕ, n + i + m = N → ∀ x, q (n + i) x ≤
      Real.exp (2 * c + 3 * C' / 2 * l ^ 2 * (((3 / 2 : ℝ) ^ i) ^ 2 * (1 / 2) ^ i) -
        l * (3 / 2) ^ i * x) := by
    intro m
    induction m with
    | zero =>
      intro i hi x
      have hi' : n + i = N := by omega
      rw [hi']
      by_cases hx : 0 ≤ x
      · rw [hqN x hx]; exact (Real.exp_pos _).le
      · refine (hq1 _ _).trans (Real.one_le_exp ?_)
        have h1 : 0 ≤ l * (3 / 2) ^ i * (-x) := by
          have : 0 ≤ -x := by linarith
          positivity
        have h2 : 0 ≤ 3 * C' / 2 * l ^ 2 * (((3 / 2 : ℝ) ^ i) ^ 2 * (1 / 2) ^ i) := by positivity
        linarith
    | succ m ih =>
      intro i hi x
      have ih' := ih (i + 1) (by omega)
      set p : ℝ := (3 / 2) ^ i with hp
      set h : ℝ := (1 / 2) ^ i with hh
      have hp1 : ((3 : ℝ) / 2) ^ (i + 1) = p * (3 / 2) := pow_succ _ _
      have hh1 : ((1 : ℝ) / 2) ^ (i + 1) = h * (1 / 2) := pow_succ _ _
      rw [hp1, hh1] at ih'
      set E : ℝ := 2 * c + 3 * C' / 2 * l ^ 2 * (p ^ 2 * h) - l * p * x with hE
      have hσi := hσ i
      rw [hh1] at hσi
      have hb : q (n + i) x ≤ Real.exp (3 / 2 * E) := by
        refine (hstep (n + i) (by omega) x).trans ?_
        let K : ℝ := 2 * c + 3 * C' / 2 * l ^ 2 * ((p * (3 / 2)) ^ 2 * (h * (1 / 2))) -
          l * (p * (3 / 2)) * x
        let a : ℝ := l * (p * (3 / 2)) * σ (n + i + 1)
        have hle : ∫ g, q (n + i + 1) (x - σ (n + i + 1) * g) ∂(gaussianReal 0 1) ≤
            ∫ g, Real.exp K * Real.exp (a * g) ∂(gaussianReal 0 1) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun g => hq0 _ _)
            ((integral_exp_g0 a).1.const_mul _) (ae_of_all _ fun g => ?_)
          refine (ih' _).trans (le_of_eq ?_)
          simp only
          rw [← Real.exp_add]
          congr 1
          simp only [K, a]; ring
        rw [integral_const_mul, (integral_exp_g0 a).2] at hle
        calc _ ≤ 2 * (Real.exp K * Real.exp (a ^ 2 / 2)) := by linarith
          _ = Real.exp (3 / 2 * E) := by
            have h2 : ∀ y : ℝ, 2 * y = Real.exp c * y := fun y => by rw [hc, Real.exp_log two_pos]
            rw [h2, ← Real.exp_add, ← Real.exp_add]
            congr 1
            have ha : a ^ 2 = (l * (p * (3 / 2))) ^ 2 * (C' * (h * (1 / 2))) := by
              rw [← hσi]; simp only [a]; ring
            rw [ha]
            simp only [K, hE]; ring
      by_cases hE0 : 0 ≤ E
      · exact (hq1 _ _).trans (Real.one_le_exp hE0)
      · exact hb.trans (Real.exp_le_exp.2 (by linarith))
  have := main (N - n) 0 (by omega) x
  simpa using this

include hc in
lemma base_lemma (B : ℝ) (hB : 0 < B) (t0 : ℝ) (h100 : 100 ≤ t0) (h16 : 16 * B ≤ t0) :
    ∃ β0 : ℝ, 1 ≤ β0 ∧ ∀ u : ℝ → ℝ,
      (∀ l, 0 < l → ∀ x, u x ≤ Real.exp (2 * c + B * l ^ 2 - l * x)) →
      ∀ z, 0 ≤ z → u (0 - 3 / 4 * Real.log t0 + z) ≤
        β0 * Real.exp (-2 * z) * (z + 4) * Real.exp (-(z + 4) ^ 2 / (c * t0)) := by
  have hc1 : 0.69 < c := by rw [hc]; linarith [Real.log_two_gt_d9]
  set L := 3 / 4 * Real.log t0 with hL
  have hL0 : 0 ≤ L := by
    have := Real.log_nonneg (by linarith : 1 ≤ t0); positivity
  let A : ℝ := L / (2 * B) + 2 + 1 / B
  let D : ℝ := 2 * c + B + L + 2 / B
  refine ⟨Real.exp (D + 2 * B * A ^ 2), Real.one_le_exp (by positivity), fun u hu z hz => ?_⟩
  refine (hu (z / (2 * B) + 1) (by positivity) _).trans ?_
  have h1 : (z + 4) ^ 2 / (c * t0) ≤ (z + 4) ^ 2 / (8 * B) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  have h2 : Real.exp (2 * c + B * (z / (2 * B) + 1) ^ 2 - (z / (2 * B) + 1) * (0 - L + z)) ≤
      Real.exp (D + 2 * B * A ^ 2) * Real.exp (-2 * z) * Real.exp (-(z + 4) ^ 2 / (c * t0)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [neg_div]
    have h3 : D + 2 * B * A ^ 2 + -2 * z + -((z + 4) ^ 2 / (8 * B)) -
        (2 * c + B * (z / (2 * B) + 1) ^ 2 - (z / (2 * B) + 1) * (0 - L + z)) =
        (z - 4 * B * A) ^ 2 / (8 * B) := by
      simp only [D, A]
      field_simp
      ring
    have h4 : 0 ≤ (z - 4 * B * A) ^ 2 / (8 * B) := by positivity
    linarith
  refine h2.trans ?_
  have h5 : Real.exp (D + 2 * B * A ^ 2) * Real.exp (-2 * z) * 1 ≤
      Real.exp (D + 2 * B * A ^ 2) * Real.exp (-2 * z) * (z + 4) := by
    gcongr; linarith
  calc _ = Real.exp (D + 2 * B * A ^ 2) * Real.exp (-2 * z) * 1 *
        Real.exp (-(z + 4) ^ 2 / (c * t0)) := by ring
    _ ≤ _ := by gcongr

noncomputable def tt (t0 : ℝ) : ℕ → ℝ
  | 0 => t0
  | k + 1 => tt t0 k + 1 + 1 / √(tt t0 k)

lemma tt_ge (t0 : ℝ) (h : 100 ≤ t0) (k : ℕ) : t0 + k ≤ tt t0 k := by
  induction k with
  | zero => simp [tt]
  | succ k ih =>
    have : 0 ≤ 1 / √(tt t0 k) := by positivity
    simp only [tt]; push_cast; linarith

include hc in
lemma ratio_bound (t : ℝ) (ht : 100 ≤ t) :
    3 / 4 * Real.log ((t + 1 + 1 / √t) / t) ≤ 1 / 5 ∧
    √((t + 1 + 1 / √t) / (t + 1)) * ((t + 1 + 1 / √t) / (t + 1)) *
      Real.exp ((3 / 4 * Real.log ((t + 1 + 1 / √t) / t)) ^ 2 / (c * (t + 1 + 1 / √t - t - 1))) ≤
      Real.exp (4 * (1 / (t * √t))) := by
  have hc1 : 0.69 < c := by rw [hc]; linarith [Real.log_two_gt_d9]
  have ht0 : 0 < t := by linarith
  set r := √t with hr
  have hr10 : 10 ≤ r := by
    rw [hr]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hr0 : 0 < r := by linarith
  have hrt : r * r = t := Real.mul_self_sqrt ht0.le
  have hir : 1 / r ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hr10
  have hir0 : 0 < 1 / r := by positivity
  set y := (t + 1 + 1 / r) / (t + 1) with hy
  set δ := 3 / 4 * Real.log ((t + 1 + 1 / r) / t) with hδ
  have hδ0 : 0 ≤ δ := by
    have : 1 ≤ (t + 1 + 1 / r) / t := by rw [le_div_iff₀ ht0]; linarith
    have := Real.log_nonneg this
    positivity
  have hδ1 : δ ≤ 1 / t := by
    have h1 : Real.log ((t + 1 + 1 / r) / t) ≤ (t + 1 + 1 / r) / t - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : (t + 1 + 1 / r) / t - 1 = (1 + 1 / r) * (1 / t) := by field_simp; ring
    rw [h2] at h1
    have h3 : 0 < 1 / t := by positivity
    nlinarith
  have h1t : 1 / t ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) ht
  refine ⟨by linarith, ?_⟩
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; linarith
  have hy2 : y ≤ Real.exp (1 / (t * r)) := by
    have h1 : y ≤ 1 / (t * r) + 1 := by
      have : y = 1 / ((t + 1) * r) + 1 := by rw [hy]; field_simp; ring
      rw [this]
      gcongr; linarith
    exact h1.trans (Real.add_one_le_exp _)
  have hy3 : √y ≤ y := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h4 : δ ^ 2 / (c * (t + 1 + 1 / r - t - 1)) ≤ 2 * (1 / (t * r)) := by
    have e : t + 1 + 1 / r - t - 1 = 1 / r := by ring
    rw [e]
    calc δ ^ 2 / (c * (1 / r)) ≤ (1 / t) ^ 2 / (c * (1 / r)) := by gcongr
      _ = (1 / c) * (1 / (t * r)) := by
        rw [← hrt]; field_simp
      _ ≤ 2 * (1 / (t * r)) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]; linarith
  calc _ ≤ Real.exp (1 / (t * r)) * Real.exp (1 / (t * r)) * Real.exp (2 * (1 / (t * r))) := by
        have := hy3.trans hy2
        gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma sum_aux : Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * √((k : ℝ) + 1))) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  refine ((summable_nat_add_iff 1).2 h).congr fun k => ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one, Real.sqrt_eq_rpow]

include hc hs0 hs in
/-- Upper tail for the branching recursion. -/
theorem brw_tail (C' : ℝ) (hC' : 0 < C') : ∃ Kb : ℝ, 0 < Kb ∧ ∀ n N : ℕ, n ≤ N →
    ∀ σ : ℕ → ℝ, (∀ i, i < n → σ (i + 1) = s) →
    (∀ i, σ (n + i + 1) ^ 2 = C' * (1 / 2) ^ (i + 1)) → ∀ q : ℕ → ℝ → ℝ,
    (∀ j x, 0 ≤ q j x) → (∀ j x, q j x ≤ 1) → (∀ x, 0 ≤ x → q N x = 0) →
    (∀ j, j < N → ∀ x, q j x ≤ 2 * ∫ g, q (j + 1) (x - σ (j + 1) * g) ∂(gaussianReal 0 1)) →
    ∃ t : ℝ, (n : ℝ) + 1 ≤ t ∧ ∀ z, 0 ≤ z →
      q 0 (n * c - 3 / 4 * Real.log t + z) ≤ Kb * (z + 4) * Real.exp (-2 * z) := by
  have hc1 : 0.69 < c := by rw [hc]; linarith [Real.log_two_gt_d9]
  let t0 : ℝ := 100 + 16 * (3 * C' / 2)
  have h100 : 100 ≤ t0 := by simp only [t0]; linarith
  obtain ⟨β0, hβ0, hbase⟩ := base_lemma c hc (3 * C' / 2) (by positivity) t0 h100
    (by simp only [t0]; linarith)
  let a : ℕ → ℝ := fun k => 1 / (((k : ℝ) + 1) * √((k : ℝ) + 1))
  have ha0 : ∀ k, 0 ≤ a k := fun k => by simp only [a]; positivity
  refine ⟨β0 * Real.exp (4 * ∑' k, a k), by positivity, ?_⟩
  intro n N hnN σ hσ1 hσ2 q hq0 hq1 hqN hstep
  have hf := fine_part c hc C' hC' n N hnN σ hσ2 q hq0 hq1 hqN hstep
  have main : ∀ k : ℕ, k ≤ n → ∀ z, 0 ≤ z →
      q (n - k) (k * c - 3 / 4 * Real.log (tt t0 k) + z) ≤
      (β0 * Real.exp (4 * ∑ j ∈ Finset.range k, a j)) * Real.exp (-2 * z) * (z + 4) *
        Real.exp (-(z + 4) ^ 2 / (c * tt t0 k)) := by
    intro k
    induction k with
    | zero =>
      intro _ z hz
      have := hbase (q n) (fun l hl x => hf l hl x) z hz
      simpa [tt] using this
    | succ k ih =>
      intro hk z hz
      have ih' := ih (by omega)
      have hT := tt_ge t0 h100 k
      have hT1 : 100 ≤ tt t0 k := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      obtain ⟨r1, r2⟩ := ratio_bound c hc (tt t0 k) hT1
      have hpos : 0 < 1 / √(tt t0 k) := by
        have : 0 < tt t0 k := by linarith
        positivity
      have hβ : 1 ≤ β0 * Real.exp (4 * ∑ j ∈ Finset.range k, a j) := by
        have : 1 ≤ Real.exp (4 * ∑ j ∈ Finset.range k, a j) :=
          Real.one_le_exp (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ha0 j))
        nlinarith
      have hs1 := step_lemma c s hc hs0 hs (tt t0 k) (tt t0 (k + 1)) _ (k * c) hT1
        (by simp only [tt]; linarith) hβ (by simpa only [tt] using r1) (q (n - k)) (hq0 _) (hq1 _)
        ih' z hz
      have hj := hstep (n - (k + 1)) (by omega)
        (((k + 1 : ℕ) : ℝ) * c - 3 / 4 * Real.log (tt t0 (k + 1)) + z)
      have e1 : n - (k + 1) + 1 = n - k := by omega
      rw [hσ1 _ (by omega), e1] at hj
      have e2 : ((k + 1 : ℕ) : ℝ) * c = k * c + c := by push_cast; ring
      rw [e2] at hj ⊢
      refine hj.trans (hs1.trans ?_)
      have hak : 1 / (tt t0 k * √(tt t0 k)) ≤ a k := by
        have : (k : ℝ) + 1 ≤ tt t0 k := by linarith
        simp only [a]
        have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        gcongr
      have hfac : √(tt t0 (k + 1) / (tt t0 k + 1)) * (tt t0 (k + 1) / (tt t0 k + 1)) *
          Real.exp ((3 / 4 * Real.log (tt t0 (k + 1) / tt t0 k)) ^ 2 /
            (c * (tt t0 (k + 1) - tt t0 k - 1))) ≤ Real.exp (4 * a k) := by
        refine r2.trans (Real.exp_le_exp.2 (by linarith))
      have e3 : Real.exp (4 * (∑ j ∈ Finset.range k, a j + a k)) =
          Real.exp (4 * ∑ j ∈ Finset.range k, a j) * Real.exp (4 * a k) := by
        rw [mul_add, Real.exp_add]
      rw [Finset.sum_range_succ, e3, ← mul_assoc β0]
      have hβ' : 0 ≤ β0 * Real.exp (4 * ∑ j ∈ Finset.range k, a j) := by linarith
      gcongr
  refine ⟨tt t0 n, by linarith [tt_ge t0 h100 n], fun z hz => ?_⟩
  have h := main n le_rfl z hz
  rw [Nat.sub_self] at h
  refine h.trans ?_
  have h1 : Real.exp (-(z + 4) ^ 2 / (c * tt t0 n)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have : 0 < tt t0 n := by
      have := tt_ge t0 h100 n
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have : 0 ≤ (z + 4) ^ 2 / (c * tt t0 n) := by positivity
    linarith
  have h2 : ∑ j ∈ Finset.range n, a j ≤ ∑' k, a k := sum_aux.sum_le_tsum _ fun j _ => ha0 j
  calc _ ≤ (β0 * Real.exp (4 * ∑' k, a k)) * Real.exp (-2 * z) * (z + 4) * 1 := by gcongr
    _ = _ := by ring
end
/-! ### Assembly -/

section assembly
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (g : Bool × ℕ → Ω → ℝ)

noncomputable def XX (S : Finset ℕ) (h : ℝ) (ω : Ω) : ℝ :=
  ∑ p ∈ S, (g (false, p) ω * Real.cos (h * Real.log p) +
    g (true, p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ))

noncomputable def p0 : ℝ := (gaussianReal 0 1).real (Ici 0)

lemma p0_pos : 0 < p0 := by
  unfold p0
  rw [measureReal_def]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at this

variable {g}

lemma half_event (hi : iIndepFun g P) (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) P)
    (S : Finset ℕ) (hS : 0 ∉ S) (H : Finset ℝ) (κ u : ℝ) (hκ : 0 ≤ κ) :
    P.real {ω | ∃ h ∈ H, u < XX g S h ω} * p0 ≤
      P.real {ω | ∃ h ∈ H, u < κ * g (false, 0) ω + XX g S h ω} := by
  classical
  let A : Finset (Bool × ℕ) := {(false, 0)}
  let T : Finset (Bool × ℕ) := Finset.univ ×ˢ S
  have hAT : Disjoint A T := by
    rw [Finset.disjoint_singleton_left]
    intro h; exact hS (Finset.mem_product.1 h).2
  have hind := hi.indepFun_finset₀ A T hAT fun i => (hl i).aemeasurable
  let U : Set (A → ℝ) := {f | 0 ≤ f ⟨(false, 0), Finset.mem_singleton_self _⟩}
  have hU : MeasurableSet U := measurableSet_le measurable_const
    (measurable_pi_apply (⟨(false, 0), Finset.mem_singleton_self _⟩ : A))
  let G : ℝ → (T → ℝ) → ℝ := fun h f => ∑ p : S,
    (f ⟨(false, p), Finset.mem_product.2 ⟨Finset.mem_univ _, p.2⟩⟩ * Real.cos (h * Real.log p) +
      f ⟨(true, p), Finset.mem_product.2 ⟨Finset.mem_univ _, p.2⟩⟩ * Real.sin (h * Real.log p)) /
      Real.sqrt (2 * (p : ℝ))
  have hG : ∀ h, Measurable (G h) := fun h => by
    refine Finset.measurable_sum _ fun p _ => ?_
    have hq : ∀ q : T, Measurable fun f : T → ℝ => f q := fun q => measurable_pi_apply q
    exact (((hq _).mul_const _).add ((hq _).mul_const _)).div_const _
  have hGe : ∀ h ω, G h (fun i => g i ω) = XX g S h ω := by
    intro h ω
    exact Finset.sum_coe_sort S (fun p => (g (false, p) ω * Real.cos (h * Real.log p) +
      g (true, p) ω * Real.sin (h * Real.log p)) / Real.sqrt (2 * (p : ℝ)))
  let V : Set (T → ℝ) := {f | ∃ h ∈ H, u < G h f}
  have hV : MeasurableSet V := by
    have : V = ⋃ h ∈ H, {f | u < G h f} := by
      ext p; simp only [V, mem_setOf_eq, mem_iUnion, exists_prop]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun h _ => measurableSet_lt measurable_const (hG h)
  have hm := hind.measure_inter_preimage_eq_mul U V hU hV
  have e1 : (fun ω (i : T) => g i ω) ⁻¹' V = {ω | ∃ h ∈ H, u < XX g S h ω} := by
    ext ω; simp only [V, mem_preimage, mem_setOf_eq, hGe]
  have e2 : P.real ((fun ω (i : A) => g i ω) ⁻¹' U) = p0 := by
    have : (fun ω (i : A) => g i ω) ⁻¹' U = g (false, 0) ⁻¹' Ici 0 := rfl
    rw [this, measureReal_def, ← Measure.map_apply_of_aemeasurable (hl _).aemeasurable
      measurableSet_Ici, (hl _).map_eq]
    rfl
  have hm' : P.real ((fun ω (i : A) => g i ω) ⁻¹' U ∩ (fun ω (i : T) => g i ω) ⁻¹' V) =
      p0 * P.real {ω | ∃ h ∈ H, u < XX g S h ω} := by
    rw [← e2, ← e1, measureReal_def, hm, ENNReal.toReal_mul]; rfl
  rw [mul_comm, ← hm', e1]
  refine measureReal_mono ?_
  rintro ω ⟨h1, h, hh, h2⟩
  have h1' : 0 ≤ g (false, 0) ω := h1
  exact ⟨h, hh, by have := mul_nonneg hκ h1'; linarith⟩

lemma compare {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    (γ : ℕ × ℕ → Ω₂ → ℝ) (hi₂ : iIndepFun γ P₂) (hl₂ : ∀ i, HasLaw (γ i) (gaussianReal 0 1) P₂)
    (hi : iIndepFun g P) (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) P)
    (S : Finset ℕ) (hS : 0 ∉ S) (H : Finset ℝ) (hH : ∀ h ∈ H, 0 ≤ h ∧ h ≤ 1) (σ : ℕ → ℝ) (N : ℕ)
    (hvar : 1 / 2 * ∑ p ∈ S, 1 / (p : ℝ) ≤ ∑ i ∈ Finset.Ioc 0 N, σ i ^ 2)
    (hcov : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' →
      ∑ p ∈ S, (1 - Real.cos (|h - h'| * Real.log p)) / (p : ℝ) ≤
        2 * ∑ i ∈ Finset.Ioc 0 N, if cell i h = cell i h' then 0 else σ i ^ 2) (u : ℝ) :
    P.real {ω | ∃ h ∈ H, u < XX g S h ω} * p0 ≤
      P₂.real {ω | ∃ h ∈ H, u - 1 < Rt γ σ N 0 h ω} := by
  classical
  set c0 := ∑ i ∈ Finset.Ioc 0 N, σ i ^ 2 - 1 / 2 * ∑ p ∈ S, 1 / (p : ℝ) with hc0
  have hc0' : 0 ≤ c0 := by rw [hc0]; linarith
  refine (half_event hi hl S hS H (√c0) u (Real.sqrt_nonneg _)).trans ?_
  let T : Finset (Bool × ℕ) := Finset.univ ×ˢ S
  let K₁ : Finset (Bool × ℕ) := insert (false, 0) T
  have hnT : ((false, 0) : Bool × ℕ) ∉ T := fun h => hS (Finset.mem_product.1 h).2
  let K₂ : Finset (ℕ × ℕ) := Finset.Ioc 0 N ×ˢ Finset.range (2 ^ N + 1)
  let a : H → Bool × ℕ → ℝ := fun h k => if k.2 = 0 then √c0 else
    (if k.1 then Real.sin (h * Real.log k.2) else Real.cos (h * Real.log k.2)) / √(2 * (k.2 : ℝ))
  let b : H → ℕ × ℕ → ℝ := fun h k => if k.2 = cell k.1 h then σ k.1 else 0
  have hp0 : ∀ p ∈ S, p ≠ 0 := fun p hp h => hS (h ▸ hp)
  have sumK1 : ∀ f : Bool × ℕ → ℝ, ∑ k ∈ K₁, f k = f (false, 0) + ∑ p ∈ S, (f (false, p) + f (true, p)) := by
    intro f
    rw [Finset.sum_insert hnT, Finset.sum_product]
    simp only [Fintype.sum_bool]
    rw [add_comm (∑ p ∈ S, f (true, p)), ← Finset.sum_add_distrib]
  have hcell : ∀ h : H, ∀ i ∈ Finset.Ioc 0 N, cell i h ∈ Finset.range (2 ^ N + 1) := by
    intro h i hi'
    rw [Finset.mem_range, Nat.lt_succ_iff]
    unfold cell
    refine Nat.floor_le_of_le ?_
    have h1 := hH h h.2
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ N := pow_le_pow_right₀ one_le_two (Finset.mem_Ioc.1 hi').2
    push_cast
    calc (2 : ℝ) ^ i * h ≤ 2 ^ N * 1 := mul_le_mul h2 h1.2 h1.1 (by positivity)
      _ = _ := mul_one _
  have ina : ∀ h h' : H, ∑ k ∈ K₁, a h k * a h' k =
      c0 + 1 / 2 * ∑ p ∈ S, Real.cos (|(h : ℝ) - h'| * Real.log p) / p := by
    intro h h'
    rw [sumK1]
    have e1 : a h (false, 0) * a h' (false, 0) = c0 := by simp [a, Real.mul_self_sqrt hc0']
    rw [e1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (hp0 p hp)
    have hsq : √(2 * (p : ℝ)) * √(2 * (p : ℝ)) = 2 * p := Real.mul_self_sqrt (by positivity)
    have hsq0 : √(2 * (p : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have e2 : Real.cos (|(h : ℝ) - h'| * Real.log p) =
        Real.cos (h * Real.log p) * Real.cos (h' * Real.log p) +
        Real.sin (h * Real.log p) * Real.sin (h' * Real.log p) := by
      rw [← Real.cos_sub, ← sub_mul]
      rcases abs_choice ((h : ℝ) - h') with h1 | h1 <;> rw [h1]
      rw [neg_mul, Real.cos_neg]
    simp only [a, hp0 p hp, if_false, if_true, Bool.false_eq_true]
    rw [e2, div_mul_div_comm, div_mul_div_comm, hsq]
    field_simp
  have inb : ∀ h h' : H, ∑ k ∈ K₂, b h k * b h' k =
      ∑ i ∈ Finset.Ioc 0 N, if cell i h = cell i h' then σ i ^ 2 else 0 := by
    intro h h'
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi' => ?_
    simp only [b]
    rw [Finset.sum_eq_single_of_mem _ (hcell h i hi')]
    · by_cases hq : cell i h = cell i h'
      · simp [hq, sq]
      · simp [hq]
    · intro m _ hm; simp [hm]
  have hmain := slepian g hi hl γ hi₂ hl₂ K₁ K₂ a b
    (by
      intro h
      rw [ina, inb]
      simp only [sub_self, abs_zero, zero_mul, Real.cos_zero, if_true]
      rw [hc0]; ring)
    (by
      intro h h'
      rw [ina, inb]
      by_cases hh : h = h'
      · subst hh
        simp only [sub_self, abs_zero, zero_mul, Real.cos_zero, if_true]
        rw [hc0]; linarith
      · have h1 := hcov h h.2 h' h'.2 (fun h2 => hh (Subtype.ext h2))
        have h2 : ∑ p ∈ S, (1 - Real.cos (|(h : ℝ) - h'| * Real.log p)) / (p : ℝ) =
            ∑ p ∈ S, 1 / (p : ℝ) - ∑ p ∈ S, Real.cos (|(h : ℝ) - h'| * Real.log p) / p := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        have h3 : ∑ i ∈ Finset.Ioc 0 N, (if cell i h = cell i h' then σ i ^ 2 else 0) =
            ∑ i ∈ Finset.Ioc 0 N, σ i ^ 2 -
            ∑ i ∈ Finset.Ioc 0 N, (if cell i h = cell i h' then 0 else σ i ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [h2] at h1
        rw [h3, hc0]; linarith) (u - 1) u (by linarith)
  have c1 : {ω | ∃ h ∈ H, u < √c0 * g (false, 0) ω + XX g S h ω} =
      {ω | ∃ h : H, u < ∑ k ∈ K₁, a h k * g k ω} := by
    have e : ∀ (h : H) ω, ∑ k ∈ K₁, a h k * g k ω = √c0 * g (false, 0) ω + XX g S h ω := by
      intro h ω
      rw [sumK1]
      unfold XX
      refine congrArg₂ (· + ·) (by simp [a]) (Finset.sum_congr rfl fun p hp => ?_)
      simp only [a, hp0 p hp, if_false, if_true, Bool.false_eq_true]; ring
    ext ω
    simp only [mem_setOf_eq, e, Subtype.exists, exists_prop]
  have c2 : {ω | ∃ h ∈ H, u - 1 < Rt γ σ N 0 h ω} =
      {ω | ∃ h : H, u - 1 < ∑ k ∈ K₂, b h k * γ k ω} := by
    have e : ∀ (h : H) ω, ∑ k ∈ K₂, b h k * γ k ω = Rt γ σ N 0 h ω := by
      intro h ω
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi' => ?_
      simp only [b]
      rw [Finset.sum_eq_single_of_mem _ (hcell h i hi')]
      · simp
      · intro m _ hm; simp [hm]
    ext ω
    simp only [mem_setOf_eq, e, Subtype.exists, exists_prop]
  rw [c1, c2]
  exact hmain
end assembly

noncomputable def grid (N : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ N + 1)).image fun i : ℕ => (i : ℝ) / 2 ^ N

lemma grid_mem (N : ℕ) : ∀ h ∈ grid N, 0 ≤ h ∧ h ≤ 1 := by
  intro h hh
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hh
  have : (i : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact ⟨by positivity, div_le_one_of_le₀ this (by positivity)⟩

lemma grid_mono (N : ℕ) : grid N ⊆ grid (N + 1) := by
  intro h hh
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hh
  have := Finset.mem_range.1 hi
  refine Finset.mem_image.2 ⟨2 * i, Finset.mem_range.2 (by rw [pow_succ]; omega), ?_⟩
  push_cast; rw [pow_succ]; field_simp

lemma grid_sep (N : ℕ) : ∀ h ∈ grid N, ∀ h' ∈ grid N, h ≠ h' → (1 / 2 : ℝ) ^ N ≤ |h - h'| := by
  intro h hh h' hh' hne
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hh
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hh'
  have hij : (i : ℤ) - j ≠ 0 := by
    intro h; apply hne
    have : i = j := by omega
    rw [this]
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    have := Int.one_le_abs hij
    exact_mod_cast this
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N), one_div, inv_pow,
    ← one_div]
  gcongr

lemma cell_ne (i : ℕ) (h h' : ℝ) (h0 : 0 ≤ h) (h0' : 0 ≤ h') (hd : (1 / 2 : ℝ) ^ i ≤ |h - h'|) :
    cell i h ≠ cell i h' := by
  intro he
  unfold cell at he
  have a1 := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ i * h)
  have a2 := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ i * h')
  have a3 := Nat.lt_floor_add_one ((2 : ℝ) ^ i * h)
  have a4 := Nat.lt_floor_add_one ((2 : ℝ) ^ i * h')
  rw [he] at a1 a3
  have a5 : |(2 : ℝ) ^ i * h - 2 ^ i * h'| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i)] at a5
  have a6 : (2 : ℝ) ^ i * (1 / 2) ^ i = 1 := by rw [← mul_pow]; norm_num
  have a7 : (0 : ℝ) < 2 ^ i := by positivity
  nlinarith

/-- The variance comparison between the prime field and the tree field. -/
lemma var_compare (c s C : ℝ) (hc : c = Real.log 2) (hs : 2 * s ^ 2 = c) (hC : 0 < C)
    (L : ℝ) (hL : 1 ≤ L) (S : Finset ℕ)
    (h1 : ∑ p ∈ S, 1 / (p : ℝ) ≤ Real.log L + C)
    (h2 : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      ∑ p ∈ S, (1 - Real.cos (δ * Real.log p)) / (p : ℝ) ≤ Real.log (1 + δ * L) + C)
    (h3 : ∀ δ : ℝ, 0 ≤ δ →
      ∑ p ∈ S, (1 - Real.cos (δ * Real.log p)) / (p : ℝ) ≤ C * (δ * L) ^ 2)
    (n N : ℕ) (hn : Real.log L ≤ (n + 1) * c) (hN : n + 1 ≤ N) (σ : ℕ → ℝ)
    (hσ1 : ∀ i, i < n → σ (i + 1) = s)
    (hσ2 : ∀ i, σ (n + i + 1) ^ 2 = (8 * C + 3) * (1 / 2) ^ (i + 1)) :
    1 / 2 * ∑ p ∈ S, 1 / (p : ℝ) ≤ ∑ i ∈ Finset.Ioc 0 N, σ i ^ 2 ∧
    ∀ h ∈ grid N, ∀ h' ∈ grid N, h ≠ h' →
      ∑ p ∈ S, (1 - Real.cos (|h - h'| * Real.log p)) / (p : ℝ) ≤
        2 * ∑ i ∈ Finset.Ioc 0 N, if cell i h = cell i h' then 0 else σ i ^ 2 := by
  have hc0 : 0 < c := by rw [hc]; exact Real.log_pos one_lt_two
  have hc2 : c < 0.7 := by rw [hc]; linarith [Real.log_two_lt_d9]
  have hL2 : L ≤ 2 * 2 ^ n := by
    rw [← Real.exp_log (by linarith : 0 < L)]
    refine (Real.exp_le_exp.2 hn).trans (le_of_eq ?_)
    have : ((n : ℝ) + 1) * c = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [hc]; push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log two_pos, pow_succ]; ring
  have hsum : ∀ m, m ≤ n → ∑ i ∈ Finset.Ioc m (n + 1), σ i ^ 2 =
      ((n : ℝ) - m) * (c / 2) + (8 * C + 3) / 2 := by
    intro m hm
    rw [Finset.sum_Ioc_succ_top hm]
    have e1 : ∑ i ∈ Finset.Ioc m n, σ i ^ 2 = ∑ i ∈ Finset.Ioc m n, c / 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_Ioc.1 hi
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [hσ1 k (by omega), ← hs]; ring
    have e2 := hσ2 0
    simp only [add_zero, zero_add, pow_one] at e2
    rw [e1, e2, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hm]; ring
  constructor
  · have a1 := hsum 0 (Nat.zero_le n)
    have a2 : ∑ i ∈ Finset.Ioc 0 (n + 1), σ i ^ 2 ≤ ∑ i ∈ Finset.Ioc 0 N, σ i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hN)
        fun _ _ _ => sq_nonneg _
    push_cast at a1
    linarith
  · intro h hh h' hh' hne
    have hsep := grid_sep N h hh h' hh' hne
    have b1 := grid_mem N h hh
    have b2 := grid_mem N h' hh'
    set δ := |h - h'| with hδ
    have hδ0 : 0 ≤ δ := abs_nonneg _
    have hδ1 : δ ≤ 1 := by rw [hδ, abs_le]; constructor <;> linarith
    classical
    have hex : ∃ m, (1 / 2 : ℝ) ^ m ≤ δ := ⟨N, hsep⟩
    let m := Nat.find hex
    have hm1 : (1 / 2 : ℝ) ^ m ≤ δ := Nat.find_spec hex
    have hmN : m ≤ N := Nat.find_min' hex hsep
    have hm2 : δ ≤ 2 * (1 / 2) ^ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]; norm_num; linarith
      · have := Nat.find_min hex (show m - 1 < Nat.find hex by change m - 1 < m; omega)
        have e : (1 / 2 : ℝ) ^ m = (1 / 2) ^ (m - 1) * (1 / 2) := by
          rw [← pow_succ]; congr 1; omega
        rw [e]; linarith
    have hlev : ∀ i, m ≤ i → cell i h ≠ cell i h' := fun i hi =>
      cell_ne i h h' b1.1 b2.1
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hi).trans hm1)
    have hsub : ∀ U ⊆ Finset.Ioc 0 N, (∀ i ∈ U, m ≤ i) → ∑ i ∈ U, σ i ^ 2 ≤
        ∑ i ∈ Finset.Ioc 0 N, if cell i h = cell i h' then 0 else σ i ^ 2 := by
      intro U hU hUm
      calc _ = ∑ i ∈ U, (if cell i h = cell i h' then 0 else σ i ^ 2) :=
            Finset.sum_congr rfl fun i hi => by rw [if_neg (hlev i (hUm i hi))]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hU fun i _ _ => by
            split_ifs <;> positivity
    have hpm : (0 : ℝ) < (1 / 2) ^ m := by positivity
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    have hδL : δ * L ≤ 4 * ((1 / 2) ^ m * 2 ^ n) := by
      calc δ * L ≤ (2 * (1 / 2) ^ m) * (2 * 2 ^ n) := by gcongr
        _ = _ := by ring
    rcases le_or_gt m n with hmn | hmn
    · have a1 := hsub (Finset.Ioc m (n + 1)) (Finset.Ioc_subset_Ioc (Nat.zero_le _) hN)
        (fun i hi => (Finset.mem_Ioc.1 hi).1.le)
      rw [hsum m hmn] at a1
      have e : ((1 : ℝ) / 2) ^ m * 2 ^ n = 2 ^ (n - m) := by
        have : (2 : ℝ) ^ n = 2 ^ m * 2 ^ (n - m) := by rw [← pow_add]; congr 1; omega
        rw [this, ← mul_assoc, ← mul_pow]; norm_num
      rw [e] at hδL
      have h1n : (1 : ℝ) ≤ 2 ^ (n - m) := one_le_pow₀ one_le_two
      have a2 : Real.log (1 + δ * L) ≤ ((n : ℝ) - m) * c + 3 * c := by
        have : 1 + δ * L ≤ 2 ^ (n - m + 3) := by rw [pow_add]; linarith
        have h4 := Real.log_le_log (by positivity) this
        rw [Real.log_pow, ← hc] at h4
        push_cast [Nat.cast_sub hmn] at h4
        linarith
      have a3 := h2 δ hδ0 hδ1
      linarith
    · have a1 := hsub {m} (Finset.singleton_subset_iff.2 (Finset.mem_Ioc.2 ⟨by omega, hmN⟩))
        (fun i hi => (Finset.mem_singleton.1 hi).ge)
      rw [Finset.sum_singleton] at a1
      obtain ⟨k, hk⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
      have a2 := hσ2 k
      rw [← hk] at a2
      have e : ((1 : ℝ) / 2) ^ m * 2 ^ n = (1 / 2) ^ (k + 1) := by
        rw [hk, show n + k + 1 = n + (k + 1) by ring, pow_add, mul_right_comm, ← mul_pow]; norm_num
      rw [e] at hδL
      set w : ℝ := (1 / 2) ^ (k + 1) with hw
      have hw0 : 0 < w := by positivity
      have hw1 : w ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have a3 := h3 δ hδ0
      have a4 : (δ * L) ^ 2 ≤ 16 * w := by
        have : 0 ≤ δ * L := by positivity
        calc (δ * L) ^ 2 ≤ (4 * w) ^ 2 := by gcongr
          _ ≤ _ := by nlinarith
      have a5 : C * (δ * L) ^ 2 ≤ C * (16 * w) := by gcongr
      rw [a2] at a1
      nlinarith [mul_pos hC hw0]
lemma grid_event {X : ℝ → ℝ} (hX : Continuous X) (x : ℝ) (k0 : ℕ)
    (h : x < sSup (X '' Icc (0 : ℝ) 1)) : ∃ k : ℕ, ∃ h ∈ grid (k0 + k), x < X h := by
  obtain ⟨_, ⟨h, hh, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (by simp) h
  have h2 : Tendsto (fun N : ℕ => (2 : ℝ) ^ (k0 + N)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat k0 |>.congr
      fun N => by omega)
  have h1 := (tendsto_nat_floor_mul_div_atTop hh.1).comp h2
  have h3 := (hX.tendsto h).comp h1
  obtain ⟨N, hN⟩ := (h3.eventually (lt_mem_nhds hx)).exists
  refine ⟨N, _, Finset.mem_image.2 ⟨⌊h * 2 ^ (k0 + N)⌋₊, ?_, rfl⟩, hN⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  refine Nat.floor_le_of_le ?_
  push_cast
  have : (0 : ℝ) < 2 ^ (k0 + N) := by positivity
  nlinarith [hh.2]

theorem final {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (g : Bool × ℕ → Ω → ℝ) (hi : iIndepFun g P) (hl : ∀ i, HasLaw (g i) (gaussianReal 0 1) P)
    (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ K T₀ : ℝ, ∀ T, T₀ ≤ T →
      P {ω | K < sSup ((fun h => XX g ((Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime) h ω) ''
        Icc (0 : ℝ) 1) -
        (Real.log (Real.log T) - 3 / 4 * Real.log (Real.log (Real.log T)))} ≤ ε := by
  set c := Real.log 2 with hc
  have hc0 : 0 < c := Real.log_pos one_lt_two
  have hc1 : c < 1 := by linarith [Real.log_two_lt_d9]
  let s := √(c / 2)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs : 2 * s ^ 2 = c := by
    simp only [s]; rw [Real.sq_sqrt (by positivity)]; ring
  obtain ⟨C, hC, hprime⟩ := prime_sums
  obtain ⟨Kb, hKb, hbrw⟩ := brw_tail c s hc hs0 hs (8 * C + 3) (by positivity)
  have hp0 := p0_pos
  obtain ⟨ε', hε', hεε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ENNReal.ofReal ε' ≤ ε := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    exact ⟨r, by exact_mod_cast hr0, by simpa using hr.le⟩
  let M : ℝ := 2 * Kb / p0
  have hM : 0 < M := by positivity
  let z : ℝ := 4 * M / ε'
  have hz : 0 < z := by positivity
  have hzM : M * ((z + 4) * Real.exp (-2 * z)) ≤ ε' := by
    have h1 : (1 + z) * (1 + z) ≤ Real.exp (2 * z) := by
      rw [two_mul, Real.exp_add]
      have := Real.add_one_le_exp z
      gcongr <;> linarith
    have h2 : (z + 4) * Real.exp (-2 * z) ≤ 4 / z := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hz]
      nlinarith
    calc _ ≤ M * (4 / z) := by gcongr
      _ = ε' := by simp only [z]; field_simp
  refine ⟨z + 1, Real.exp (Real.exp 1), fun T hT => ?_⟩
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have hL : Real.exp 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
  set L := Real.log T with hLd
  have hL0 : 0 < L := (Real.exp_pos _).trans_le hL
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hll : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  set S := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime with hSd
  have hS : ∀ p ∈ S, p.Prime ∧ Real.log p ≤ L := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    refine ⟨h2, Real.log_le_log (by exact_mod_cast h2.pos) ?_⟩
    exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h1))).trans (Nat.floor_le hT0.le)
  have hS0 : 0 ∉ S := fun h => Nat.not_prime_zero (hS 0 h).1
  obtain ⟨p1, p2, p3⟩ := hprime L hL1 S hS
  set n := ⌊Real.log L / c⌋₊ with hn
  have hn1 : n * c ≤ Real.log L := by
    have := Nat.floor_le (by positivity : 0 ≤ Real.log L / c)
    rwa [le_div_iff₀ hc0] at this
  have hn2 : Real.log L ≤ (n + 1) * c := by
    have := (Nat.lt_floor_add_one (Real.log L / c)).le
    rwa [div_le_iff₀ hc0] at this
  let σ : ℕ → ℝ := fun i => if i ≤ n then s else √((8 * C + 3) * (1 / 2) ^ (i - n))
  have hσ1 : ∀ i, i < n → σ (i + 1) = s := fun i hi => by
    simp only [σ]; rw [if_pos (by omega)]
  have hσ2 : ∀ i, σ (n + i + 1) ^ 2 = (8 * C + 3) * (1 / 2) ^ (i + 1) := fun i => by
    simp only [σ]
    rw [if_neg (by omega), Real.sq_sqrt (by positivity)]
    congr 2; omega
  let x : ℝ := z + 1 + (Real.log L - 3 / 4 * Real.log (Real.log L))
  have hgrid : ∀ k : ℕ, P.real {ω | ∃ h ∈ grid (n + 1 + k), x < XX g S h ω} ≤ ε' := by
    intro k
    set N := n + 1 + k with hN
    let P₂ : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
    let γ : ℕ × ℕ → (ℕ × ℕ → ℝ) → ℝ := fun i ω => ω i
    have hi₂ : iIndepFun γ P₂ := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
    have hl₂ : ∀ i, HasLaw (γ i) (gaussianReal 0 1) P₂ := fun i =>
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
    obtain ⟨v1, v2⟩ := var_compare c s C hc hs hC L hL1 S p1 p2 p3 n N hn2 (by omega) σ hσ1 hσ2
    have hcmp := compare γ hi₂ hl₂ hi hl S hS0 (grid N) (grid_mem N) σ N v1 v2 x
    have hroot := qt_root (P := P₂) (γ := γ) σ N (grid N) (grid_mem N) (x - 1)
    obtain ⟨t, ht, hq⟩ := hbrw n N (by omega) σ hσ1 hσ2 (qt P₂ γ σ N (grid N))
      (qt_nonneg P₂ γ σ N (grid N)) (qt_le_one P₂ γ σ N (grid N)) (qt_end P₂ γ σ N (grid N))
      (fun j hj y => qt_step σ N (grid N) hi₂ hl₂ (fun h hh => (grid_mem N h hh).1) j hj y)
    have hle : n * c - 3 / 4 * Real.log t + z ≤ x - 1 := by
      have : Real.log (Real.log L) ≤ Real.log t := by
        refine Real.log_le_log (by linarith) ?_
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      simp only [x]; linarith
    have h1 := (qt_anti P₂ γ σ N (grid N) 0 hle).trans (hq z hz.le)
    have h2 : P.real {ω | ∃ h ∈ grid N, x < XX g S h ω} * p0 ≤
        2 * (Kb * (z + 4) * Real.exp (-2 * z)) := by linarith
    rw [← le_div_iff₀ hp0] at h2
    refine h2.trans (le_trans (le_of_eq ?_) hzM)
    simp only [M]; ring
  have hcont : ∀ ω, Continuous fun h => XX g S h ω := fun ω => by
    unfold XX; fun_prop
  have hsub : {ω | z + 1 < sSup ((fun h => XX g S h ω) '' Icc (0 : ℝ) 1) -
      (Real.log L - 3 / 4 * Real.log (Real.log L))} ⊆
      ⋃ k : ℕ, {ω | ∃ h ∈ grid (n + 1 + k), x < XX g S h ω} := by
    intro ω hω
    have h1 : x < sSup ((fun h => XX g S h ω) '' Icc (0 : ℝ) 1) := by
      simp only [x]; rw [mem_setOf_eq] at hω; linarith
    exact mem_iUnion.2 (grid_event (hcont ω) x (n + 1) h1)
  have hmono : Monotone fun k : ℕ => {ω | ∃ h ∈ grid (n + 1 + k), x < XX g S h ω} := by
    refine monotone_nat_of_le_succ fun k => ?_
    rintro ω ⟨h, hh, h1⟩
    exact ⟨h, grid_mono _ hh, h1⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun k => le_trans ?_ hεε
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (hgrid k)

end OMA.P_arxiv_1807_04860_R1_H2

theorem OMA.solution : OMA.R_arxiv_1807_04860_R1.H2 := by
  intro Ω _ _ g hi hl G ε hε
  obtain ⟨K, T₀, h⟩ := OMA.P_arxiv_1807_04860_R1_H2.final g hi hl ε hε
  exact ⟨K, T₀, fun T hT => h T hT⟩
