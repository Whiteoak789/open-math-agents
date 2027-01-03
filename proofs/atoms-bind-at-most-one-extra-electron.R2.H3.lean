-- Credit: @CainMinami
import OMAReductions.R_atoms_bind_at_most_one_extra_electron_R2
import Mathlib

namespace AtomsBindR2H3

open OMA.S_atoms_bind_at_most_one_extra_electron
open scoped BigOperators
open MeasureTheory

-- ============================================================
-- Section 1: Basic E3, insertNth Fubini, and Coulomb Integrability
-- ============================================================

/-- Standard basis vector in `E3`. -/
noncomputable def eVec (a : Fin 3) : E3 := EuclideanSpace.single a (1 : ℝ)

/-- Non-dependent wrapper around `Fin.insertNth`. -/
def ins {α : Type*} {n : ℕ} (k : Fin (n + 1)) (y : α) (x' : Fin n → α) : Fin (n + 1) → α :=
  k.insertNth (α := fun _ => α) y x'

@[simp] lemma ins_same {α : Type*} {n : ℕ} (k : Fin (n + 1)) (y : α) (x' : Fin n → α) :
    ins k y x' k = y :=
  Fin.insertNth_apply_same (α := fun _ => α) k y x'

@[simp] lemma ins_succAbove {α : Type*} {n : ℕ} (k : Fin (n + 1)) (y : α) (x' : Fin n → α)
    (j : Fin n) : ins k y x' (k.succAbove j) = x' j :=
  Fin.insertNth_apply_succAbove (α := fun _ => α) k y x' j

/-- Volume-preserving equivalence `Fin 3 → ℝ ≃ᵐ E3`. -/
noncomputable def e3Equiv : (Fin 3 → ℝ) ≃ᵐ E3 :=
  MeasurableEquiv.toLp 2 (Fin 3 → ℝ)

lemma volume_preserving_e3Equiv : MeasurePreserving e3Equiv volume volume :=
  PiLp.volume_preserving_toLp (Fin 3)

lemma integral_ins {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    {n : ℕ} (k : Fin (n + 1)) {F : (Fin (n + 1) → α) → ℝ} (hF : Integrable F) :
    Integrable (fun y : α => ∫ x' : Fin n → α, F (ins k y x')) ∧
    ∫ y : α, (∫ x' : Fin n → α, F (ins k y x')) = ∫ x : Fin (n + 1) → α, F x := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) k).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => α) k).symm
  have hprod : Integrable (fun p : α × (Fin n → α) => F (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF
  refine ⟨hprod.integral_prod_left, ?_⟩
  have h1 : ∫ y : α, ∫ x' : Fin n → α, F (e (y, x')) =
      ∫ p : α × (Fin n → α), F (e p) ∂(volume.prod volume) :=
    (integral_prod _ hprod).symm
  rw [← Measure.volume_eq_prod] at h1
  exact h1.trans (hmp.integral_comp e.measurableEmbedding F)

lemma integral_ins_symm {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    {n : ℕ} (k : Fin (n + 1)) {F : (Fin (n + 1) → α) → ℝ} (hF : Integrable F) :
    Integrable (fun x' : Fin n → α => ∫ y : α, F (ins k y x')) ∧
    ∫ x' : Fin n → α, (∫ y : α, F (ins k y x')) = ∫ x : Fin (n + 1) → α, F x := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) k).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => α) k).symm
  have hprod : Integrable (fun p : α × (Fin n → α) => F (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF
  refine ⟨hprod.integral_prod_right, ?_⟩
  have h1 : ∫ x' : Fin n → α, ∫ y : α, F (e (y, x')) =
      ∫ p : α × (Fin n → α), F (e p) ∂(volume.prod volume) :=
    (integral_prod_symm _ hprod).symm
  rw [← Measure.volume_eq_prod] at h1
  exact h1.trans (hmp.integral_comp e.measurableEmbedding F)

/-- 1D integrability of `|t|^(-1/2)` on `[-R, R]`. -/
lemma lintegral_inv_sqrt_abs_lt_top (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ t : ℝ, (Set.Icc (-R) R).indicator
      (fun t => if t = 0 then ⊤ else ENNReal.ofReal ((Real.sqrt |t|)⁻¹)) t < ⊤ := by
  have h_ae :
      (fun t : ℝ => (Set.Icc (-R) R).indicator
        (fun t => if t = 0 then ⊤ else ENNReal.ofReal ((Real.sqrt |t|)⁻¹)) t) =ᵐ[volume]
      (fun t : ℝ => (Set.Icc (-R) R).indicator
        (fun t => ENNReal.ofReal ((Real.sqrt |t|)⁻¹)) t) := by
    have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with t ht
    by_cases hmem : t ∈ Set.Icc (-R) R
    · simp [hmem, ht]
    · simp [hmem]
  rw [lintegral_congr_ae h_ae]
  have hint_pos : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 R) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (r := -(1 / 2 : ℝ))
      (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp h
  have hpos_eq : Set.EqOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (fun t : ℝ => (Real.sqrt |t|)⁻¹)
      (Set.Ioc 0 R) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht.1
    rw [abs_of_pos ht0, Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le]
  have hint_pos' : IntegrableOn (fun t : ℝ => (Real.sqrt |t|)⁻¹) (Set.Ioc 0 R) :=
    hint_pos.congr_fun hpos_eq measurableSet_Ioc
  have hint_neg : IntegrableOn (fun t : ℝ => (Real.sqrt |t|)⁻¹) (Set.Ico (-R) 0) := by
    have h1 : IntegrableOn (fun t : ℝ => (Real.sqrt |-t|)⁻¹) (Neg.neg ⁻¹' Set.Ioc 0 R) :=
      hint_pos'.comp_neg
    have hset : Neg.neg ⁻¹' Set.Ioc (0 : ℝ) R = Set.Ico (-R) 0 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset] at h1
    exact h1.congr_fun (fun t _ => by simp [abs_neg]) measurableSet_Ico
  have hint_union : IntegrableOn (fun t : ℝ => (Real.sqrt |t|)⁻¹) (Set.Ico (-R) 0 ∪ Set.Ioc 0 R) :=
    hint_neg.union hint_pos'
  have hdiff : (Set.Icc (-R) R : Set ℝ) =ᵐ[volume] (Set.Ico (-R) 0 ∪ Set.Ioc 0 R : Set ℝ) := by
    have hsub : Set.Ico (-R) 0 ∪ Set.Ioc 0 R ⊆ Set.Icc (-R) R := by
      intro t ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hdiff_sub : Set.Icc (-R) R \ (Set.Ico (-R) 0 ∪ Set.Ioc 0 R) ⊆ ({0} : Set ℝ) := by
      intro t ⟨⟨h1, h2⟩, hnot⟩
      simp only [Set.mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨h1, hlt⟩)
      · exact hnot (Or.inr ⟨hgt, h2⟩)
    have hmeas0 : volume (Set.Icc (-R) R \ (Set.Ico (-R) 0 ∪ Set.Ioc 0 R)) = 0 :=
      measure_mono_null hdiff_sub (by simp)
    have hempty : (Set.Ico (-R) 0 ∪ Set.Ioc 0 R) \ Set.Icc (-R) R = ∅ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hx => hsub hx
    exact ae_eq_set.mpr ⟨hmeas0, by rw [hempty]; simp⟩
  have hint_Icc : IntegrableOn (fun t : ℝ => (Real.sqrt |t|)⁻¹) (Set.Icc (-R) R) :=
    hint_union.congr_set_ae hdiff
  have hfin := hint_Icc.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun t => by positivity)] at hfin
  rw [← lintegral_indicator measurableSet_Icc] at hfin
  exact hfin

/-- 3D Coulomb kernel `‖y‖⁻¹` has finite integral on `closedBall 0 R`. -/
lemma lintegral_inv_norm_closedBall_lt_top (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ y : E3, ENNReal.ofReal (‖y‖⁻¹) * (Metric.closedBall (0 : E3) R).indicator 1 y < ⊤ := by
  let g : ℝ → ENNReal := (Set.Icc (-R) R).indicator
    (fun t => if t = 0 then ⊤ else ENNReal.ofReal ((Real.sqrt |t|)⁻¹))
  let h : ℝ → ENNReal := (Set.Icc (-R) R).indicator 1
  have hg_meas : Measurable g := by
    refine Measurable.indicator ?_ measurableSet_Icc
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.comp continuous_abs).measurable.inv))
  have hh_meas : Measurable h := measurable_const.indicator measurableSet_Icc
  have hmp := volume_preserving_e3Equiv
  rw [← hmp.lintegral_comp_emb e3Equiv.measurableEmbedding]
  have hle : ∀ z : Fin 3 → ℝ,
      ENNReal.ofReal (‖e3Equiv z‖⁻¹) * (Metric.closedBall (0 : E3) R).indicator 1 (e3Equiv z) ≤
      g (z 0) * (g (z 1) * h (z 2)) := by
    intro z
    by_cases hz : e3Equiv z ∈ Metric.closedBall (0 : E3) R
    · simp only [Set.indicator_of_mem hz, Pi.one_apply, mul_one]
      have hnorm : ‖e3Equiv z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hcoord : ∀ a : Fin 3, z a ∈ Set.Icc (-R) R := by
        intro a
        have ha : |z a| ≤ ‖e3Equiv z‖ := by
          have := PiLp.norm_apply_le (e3Equiv z) a
          simpa [e3Equiv, Real.norm_eq_abs] using this
        exact ⟨by linarith [neg_abs_le (z a)], by linarith [le_abs_self (z a)]⟩
      have h2mem : h (z 2) = 1 := by simp [h, hcoord 2]
      rw [h2mem, mul_one]
      by_cases h0 : z 0 = 0
      · have hg0 : g (z 0) = ⊤ := by
          dsimp only [g]; rw [Set.indicator_of_mem (hcoord 0), if_pos h0]
        rw [hg0]
        by_cases h1 : z 1 = 0
        · have hg1 : g (z 1) = ⊤ := by
            dsimp only [g]; rw [Set.indicator_of_mem (hcoord 1), if_pos h1]
          rw [hg1]; simp
        · have hg1_pos : 0 < g (z 1) := by
            dsimp only [g]; rw [Set.indicator_of_mem (hcoord 1), if_neg h1]
            exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr h1)))
          rw [ENNReal.top_mul hg1_pos.ne']
          exact le_top
      · by_cases h1 : z 1 = 0
        · have hg0_pos : 0 < g (z 0) := by
            dsimp only [g]; rw [Set.indicator_of_mem (hcoord 0), if_neg h0]
            exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr h0)))
          have hg1 : g (z 1) = ⊤ := by
            dsimp only [g]; rw [Set.indicator_of_mem (hcoord 1), if_pos h1]
          rw [hg1, ENNReal.mul_top hg0_pos.ne']
          exact le_top
        · dsimp only [g]
          rw [Set.indicator_of_mem (hcoord 0), Set.indicator_of_mem (hcoord 1),
            if_neg h0, if_neg h1, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hsq : ‖e3Equiv z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Fin.sum_univ_three, e3Equiv, Real.norm_eq_abs]
          have hprod_pos : 0 < Real.sqrt |z 0| * Real.sqrt |z 1| :=
            mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr h0)) (Real.sqrt_pos.mpr (abs_pos.mpr h1))
          have hprod_le : Real.sqrt |z 0| * Real.sqrt |z 1| ≤ ‖e3Equiv z‖ := by
            rw [← Real.sqrt_mul (abs_nonneg _)]
            have h1' : |z 0| * |z 1| ≤ ‖e3Equiv z‖ ^ 2 := by
              have ha0 : |z 0| ^ 2 = (z 0) ^ 2 := sq_abs (z 0)
              have ha1 : |z 1| ^ 2 = (z 1) ^ 2 := sq_abs (z 1)
              nlinarith [sq_nonneg (|z 0| - |z 1|), sq_nonneg (z 2), hsq, ha0, ha1]
            calc Real.sqrt (|z 0| * |z 1|)
                ≤ Real.sqrt (‖e3Equiv z‖ ^ 2) := Real.sqrt_le_sqrt h1'
              _ = ‖e3Equiv z‖ := Real.sqrt_sq (norm_nonneg _)
          rw [← mul_inv]
          exact inv_anti₀ hprod_pos hprod_le
    · simp [Set.indicator_of_notMem hz]
  refine (lintegral_mono hle).trans_lt ?_
  have hmp0 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hmp1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
  have hstep1 : ∫⁻ z : Fin 3 → ℝ, g (z 0) * (g (z 1) * h (z 2)) =
      (∫⁻ t : ℝ, g t) * ∫⁻ w : Fin 2 → ℝ, g (w 0) * h (w 1) := by
    rw [← hmp0.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.measurableEmbedding]
    have hfun : ∀ p : ℝ × (Fin 2 → ℝ),
        g (ins (0 : Fin 3) p.1 p.2 0) * (g (ins (0 : Fin 3) p.1 p.2 1) * h (ins (0 : Fin 3) p.1 p.2 2)) =
        g p.1 * (g (p.2 0) * h (p.2 1)) := by
      intro p
      have h0' : ins (0 : Fin 3) p.1 p.2 0 = p.1 := ins_same 0 p.1 p.2
      have h1' : ins (0 : Fin 3) p.1 p.2 1 = p.2 0 := ins_succAbove 0 p.1 p.2 0
      have h2' : ins (0 : Fin 3) p.1 p.2 2 = p.2 1 := ins_succAbove 0 p.1 p.2 1
      rw [h0', h1', h2']
    change ∫⁻ p : ℝ × (Fin 2 → ℝ),
      g (ins (0 : Fin 3) p.1 p.2 0) * (g (ins (0 : Fin 3) p.1 p.2 1) * h (ins (0 : Fin 3) p.1 p.2 2)) = _
    simp_rw [hfun]
    have hm_w : Measurable (fun w : Fin 2 → ℝ => g (w 0) * h (w 1)) :=
      (hg_meas.comp (measurable_pi_apply (0 : Fin 2))).mul (hh_meas.comp (measurable_pi_apply (1 : Fin 2)))
    rw [Measure.volume_eq_prod, lintegral_prod (fun p : ℝ × (Fin 2 → ℝ) => g p.1 * (g (p.2 0) * h (p.2 1)))
      ((hg_meas.comp measurable_fst).mul (hm_w.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const_mul _ hm_w]
    rw [lintegral_mul_const _ hg_meas]
  have hstep2 : ∫⁻ w : Fin 2 → ℝ, g (w 0) * h (w 1) =
      (∫⁻ t : ℝ, g t) * (∫⁻ t : ℝ, h t) := by
    rw [← hmp1.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm.measurableEmbedding]
    have hfun : ∀ p : ℝ × (Fin 1 → ℝ),
        g (ins (0 : Fin 2) p.1 p.2 0) * h (ins (0 : Fin 2) p.1 p.2 1) =
        g p.1 * h (p.2 0) := by
      intro p
      have h0' : ins (0 : Fin 2) p.1 p.2 0 = p.1 := ins_same 0 p.1 p.2
      have h1' : ins (0 : Fin 2) p.1 p.2 1 = p.2 0 := ins_succAbove 0 p.1 p.2 0
      rw [h0', h1']
    change ∫⁻ p : ℝ × (Fin 1 → ℝ),
      g (ins (0 : Fin 2) p.1 p.2 0) * h (ins (0 : Fin 2) p.1 p.2 1) = _
    simp_rw [hfun]
    have hm_u : Measurable (fun u : Fin 1 → ℝ => h (u 0)) :=
      hh_meas.comp (measurable_pi_apply (0 : Fin 1))
    rw [Measure.volume_eq_prod, lintegral_prod (fun p : ℝ × (Fin 1 → ℝ) => g p.1 * h (p.2 0))
      ((hg_meas.comp measurable_fst).mul (hm_u.comp measurable_snd)).aemeasurable]
    simp_rw [lintegral_const_mul _ hm_u]
    rw [lintegral_mul_const _ hg_meas]
    congr 1
    have hmp2 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    exact hmp2.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding h
  rw [hstep1, hstep2]
  have hg_fin : ∫⁻ t : ℝ, g t < ⊤ := lintegral_inv_sqrt_abs_lt_top R hR
  have hh_fin : ∫⁻ t : ℝ, h t < ⊤ := by
    simp [h, lintegral_indicator measurableSet_Icc]
  exact ENNReal.mul_lt_top hg_fin (ENNReal.mul_lt_top hg_fin hh_fin)

/-- Bound a continuous compactly supported function on a ball. -/
lemma exists_bound_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℂ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∃ R ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ),
      (∀ x, x ∉ Metric.closedBall (0 : E) R → f x = 0) ∧
      (∀ x, ‖f x‖ ^ 2 ≤ M) := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : E)
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hzero : ∀ x, x ∉ Metric.closedBall (0 : E) R → f x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : E) R₀ := hR₀ (subset_tsupport f hne)
    exact hx (Metric.closedBall_subset_closedBall (le_max_left R₀ 0) hmem)
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn (hf.norm.pow 2).continuousOn
  refine ⟨R, hR, max M₀ 0, le_max_right _ _, hzero, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · have h1 : ‖‖f x‖ ^ 2‖ ≤ M₀ := by simpa using hM₀ x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · rw [hzero x hx]; simp

/-- `‖y‖⁻¹ * ‖g y‖^2` is integrable on `E3` for `g` continuous with compact support. -/
lemma integrable_inv_norm_mul_sq_E3 {g : E3 → ℂ} (hg : Continuous g) (hcs : HasCompactSupport g) :
    Integrable (fun y : E3 => (dist y 0)⁻¹ * ‖g y‖ ^ 2) := by
  obtain ⟨R, hR, M, hM, hzero, hbd⟩ := exists_bound_closedBall hg hcs
  have hmeas : AEStronglyMeasurable (fun y : E3 => (dist y 0)⁻¹ * ‖g y‖ ^ 2) volume :=
    ((continuous_id.dist continuous_const).measurable.inv.mul (hg.norm.pow 2).measurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => by positivity)]
  have hle : ∀ y : E3,
      ENNReal.ofReal ((dist y 0)⁻¹ * ‖g y‖ ^ 2) ≤
      ENNReal.ofReal M * (ENNReal.ofReal (‖y‖⁻¹) * (Metric.closedBall (0 : E3) R).indicator 1 y) := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : E3) R
    · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one, dist_zero_right]
      rw [← ENNReal.ofReal_mul hM]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd y) (by positivity)
    · rw [hzero y hy]; simp
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_inv_norm_closedBall_lt_top R hR)

/-- `(dist (x i) 0)⁻¹ * ‖f x‖^2` is integrable on `Fin (m + 1) → E3`. -/
lemma integrable_inv_dist_zero_mul {m : ℕ} {f : (Fin (m + 1) → E3) → ℂ}
    (hf : Continuous f) (hcs : HasCompactSupport f) (i : Fin (m + 1)) :
    Integrable (fun x : Fin (m + 1) → E3 => (dist (x i) 0)⁻¹ * ‖f x‖ ^ 2) := by
  obtain ⟨R, hR, M, hM, hzero, hbd⟩ := exists_bound_closedBall hf hcs
  have hmeas : AEStronglyMeasurable (fun x : Fin (m + 1) → E3 => (dist (x i) 0)⁻¹ * ‖f x‖ ^ 2) volume :=
    (((continuous_apply i).dist continuous_const).measurable.inv.mul
      (hf.norm.pow 2).measurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)]
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) i).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) i).symm.measurableEmbedding]
  change ∫⁻ p : E3 × (Fin m → E3),
    ENNReal.ofReal ((dist (ins i p.1 p.2 i) 0)⁻¹ * ‖f (ins i p.1 p.2)‖ ^ 2) < ⊤
  let F1 : E3 → ENNReal := fun y => ENNReal.ofReal (‖y‖⁻¹) * (Metric.closedBall (0 : E3) R).indicator 1 y
  let F2 : (Fin m → E3) → ENNReal := fun x' => (Metric.closedBall (0 : Fin m → E3) R).indicator 1 x'
  have hle : ∀ p : E3 × (Fin m → E3),
      ENNReal.ofReal ((dist (ins i p.1 p.2 i) 0)⁻¹ * ‖f (ins i p.1 p.2)‖ ^ 2) ≤
      ENNReal.ofReal M * (F1 p.1 * F2 p.2) := by
    intro p
    rw [ins_same]
    by_cases hp : ins i p.1 p.2 ∈ Metric.closedBall (0 : Fin (m + 1) → E3) R
    · have hpR : ‖ins i p.1 p.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      have hp1 : p.1 ∈ Metric.closedBall (0 : E3) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_le_pi_norm (ins i p.1 p.2) i
        simpa [ins_same] using this.trans hpR
      have hp2 : p.2 ∈ Metric.closedBall (0 : Fin m → E3) R := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
        intro j
        have := norm_le_pi_norm (ins i p.1 p.2) (i.succAbove j)
        simpa [ins_succAbove] using this.trans hpR
      simp only [F1, F2, Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, Pi.one_apply, mul_one,
        dist_zero_right]
      rw [← ENNReal.ofReal_mul hM]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd _) (by positivity)
    · rw [hzero _ hp]; simp
  refine (lintegral_mono hle).trans_lt ?_
  have hm1 : Measurable F1 :=
    (ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv).mul
      (measurable_const.indicator measurableSet_closedBall)
  have hm2 : Measurable F2 := measurable_const.indicator measurableSet_closedBall
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [Measure.volume_eq_prod, lintegral_prod (fun p : E3 × (Fin m → E3) => F1 p.1 * F2 p.2)
    ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
  simp_rw [lintegral_const_mul _ hm2]
  rw [lintegral_mul_const _ hm1]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (lintegral_inv_norm_closedBall_lt_top R hR) ?_)
  simp [F2, lintegral_indicator measurableSet_closedBall, measure_closedBall_lt_top]

/-- `(dist (x i) (x j))⁻¹ * ‖f x‖^2` is integrable on `Fin (m + 1) → E3` for `i ≠ j`. -/
lemma integrable_inv_dist_pair_mul {m : ℕ} {f : (Fin (m + 1) → E3) → ℂ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {i j : Fin (m + 1)} (hij : i ≠ j) :
    Integrable (fun x : Fin (m + 1) → E3 => (dist (x i) (x j))⁻¹ * ‖f x‖ ^ 2) := by
  obtain ⟨R, hR, M, hM, hzero, hbd⟩ := exists_bound_closedBall hf hcs
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  have hmeas : AEStronglyMeasurable
      (fun x : Fin (m + 1) → E3 => (dist (x i) (x (i.succAbove j')))⁻¹ * ‖f x‖ ^ 2) volume :=
    (((continuous_apply i).dist (continuous_apply (i.succAbove j'))).measurable.inv.mul
      (hf.norm.pow 2).measurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)]
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => E3) i).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E3) i).symm.measurableEmbedding]
  change ∫⁻ p : E3 × (Fin m → E3),
    ENNReal.ofReal ((dist (ins i p.1 p.2 i) (ins i p.1 p.2 (i.succAbove j')))⁻¹ * ‖f (ins i p.1 p.2)‖ ^ 2) < ⊤
  let F1 : E3 → ENNReal := fun z => ENNReal.ofReal (‖z‖⁻¹) * (Metric.closedBall (0 : E3) (2 * R)).indicator 1 z
  let F2 : (Fin m → E3) → ENNReal := fun x' => (Metric.closedBall (0 : Fin m → E3) R).indicator 1 x'
  have hle : ∀ p : E3 × (Fin m → E3),
      ENNReal.ofReal ((dist (ins i p.1 p.2 i) (ins i p.1 p.2 (i.succAbove j')))⁻¹ * ‖f (ins i p.1 p.2)‖ ^ 2) ≤
      ENNReal.ofReal M * (F1 (p.1 - p.2 j') * F2 p.2) := by
    intro p
    rw [ins_same, ins_succAbove]
    by_cases hp : ins i p.1 p.2 ∈ Metric.closedBall (0 : Fin (m + 1) → E3) R
    · have hpR : ‖ins i p.1 p.2‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      have hp1 : ‖p.1‖ ≤ R := by
        have := norm_le_pi_norm (ins i p.1 p.2) i
        simpa [ins_same] using this.trans hpR
      have hp2 : p.2 ∈ Metric.closedBall (0 : Fin m → E3) R := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
        intro k
        have := norm_le_pi_norm (ins i p.1 p.2) (i.succAbove k)
        simpa [ins_succAbove] using this.trans hpR
      have hpj : ‖p.2 j'‖ ≤ R := by
        have := norm_le_pi_norm (ins i p.1 p.2) (i.succAbove j')
        simpa [ins_succAbove] using this.trans hpR
      have hdiff_mem : p.1 - p.2 j' ∈ Metric.closedBall (0 : E3) (2 * R) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc ‖p.1 - p.2 j'‖ ≤ ‖p.1‖ + ‖p.2 j'‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hp1 hpj
          _ = 2 * R := by ring
      simp only [F1, F2, Set.indicator_of_mem hdiff_mem, Set.indicator_of_mem hp2, Pi.one_apply,
        mul_one, dist_eq_norm]
      rw [← ENNReal.ofReal_mul hM]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd _) (by positivity)
    · rw [hzero _ hp]; simp
  refine (lintegral_mono hle).trans_lt ?_
  have hm_sub : Measurable (fun p : E3 × (Fin m → E3) => p.1 - p.2 j') :=
    measurable_fst.sub ((measurable_pi_apply j').comp measurable_snd)
  have hm1 : Measurable F1 :=
    (ENNReal.measurable_ofReal.comp continuous_norm.measurable.inv).mul
      (measurable_const.indicator measurableSet_closedBall)
  have hm2 : Measurable F2 := measurable_const.indicator measurableSet_closedBall
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [Measure.volume_eq_prod, lintegral_prod_symm (fun p : E3 × (Fin m → E3) => F1 (p.1 - p.2 j') * F2 p.2)
    ((hm1.comp hm_sub).mul (hm2.comp measurable_snd)).aemeasurable]
  have hinner : ∀ x' : Fin m → E3,
      ∫⁻ y : E3, F1 (y - x' j') * F2 x' = (∫⁻ z : E3, F1 z) * F2 x' := by
    intro x'
    have hms : Measurable (fun y : E3 => F1 (y - x' j')) := hm1.comp (measurable_id.sub measurable_const)
    rw [lintegral_mul_const _ hms]
    congr 1
    exact lintegral_sub_right_eq_self F1 (x' j')
  simp_rw [hinner]
  rw [lintegral_const_mul _ hm2]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (lintegral_inv_norm_closedBall_lt_top (2 * R) (by linarith)) ?_)
  simp [F2, lintegral_indicator measurableSet_closedBall, measure_closedBall_lt_top]

/-- Integrability of `coulomb Z 0 x * ‖ψ s x‖^2` for any `Admissible ψ`. -/
lemma integrable_coulomb_mul {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : Admissible ψ) (s : Fin N → Fin 2) (c : ℝ) :
    Integrable (fun x : Fin N → E3 => coulomb (fun _ : Fin 1 => c) (fun _ => 0) x * ‖ψ s x‖ ^ 2) := by
  cases N with
  | zero =>
    simp [coulomb]
  | succ m =>
    have hf : Continuous (ψ s) := (hψ.1 s).1.continuous
    have hcs : HasCompactSupport (ψ s) := (hψ.1 s).2
    have hfun : (fun x : Fin (m + 1) → E3 =>
        coulomb (fun _ : Fin 1 => c) (fun _ => 0) x * ‖ψ s x‖ ^ 2) =
      fun x => (∑ i : Fin (m + 1), (-c) * ((dist (x i) 0)⁻¹ * ‖ψ s x‖ ^ 2)) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (if i < j then (dist (x i) (x j))⁻¹ * ‖ψ s x‖ ^ 2 else 0) := by
      ext x
      simp only [coulomb, Fin.sum_univ_one, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_eq_mul_inv]; ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [one_div]
    rw [hfun]
    refine Integrable.add ?_ ?_
    · refine integrable_finsetSum _ fun i _ => ?_
      exact (integrable_inv_dist_zero_mul hf hcs i).const_mul (-c)
    · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      by_cases hij : i < j
      · simp only [if_pos hij]
        exact integrable_inv_dist_pair_mul hf hcs hij.ne
      · simp [if_neg hij]

-- ============================================================
-- Section 2: 3D Regularized Hardy Inequality and BddBelow
-- ============================================================

/-- `∫ deriv g = 0` for `g : ℝ → ℝ` `C¹` with compact support. -/
lemma integral_deriv_eq_zero_of_compact {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) : ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M := max R₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hzero : ∀ t : ℝ, max R₀ 0 < |t| → g t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport g hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left R₀ 0]
  have hderiv_zero : ∀ t : ℝ, max R₀ 0 < |t| → deriv g t = 0 := by
    intro t ht
    have hε : 0 < (|t| - max R₀ 0) / 2 := by linarith
    have hev : g =ᶠ[nhds t] 0 := by
      filter_upwards [Metric.ball_mem_nhds t hε] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      apply hzero
      have htri : |t| - |u| ≤ |u - t| := by
        have := abs_sub_abs_le_abs_sub t u
        rw [abs_sub_comm] at this
        exact this
      linarith
    simpa using hev.deriv_eq
  have hset : ∫ t : ℝ, deriv g t = ∫ t in Set.Ioc (-M) M, deriv g t := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hderiv_zero
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h1 | h2
    · have : M ≤ -t := by linarith
      exact lt_of_lt_of_le (by linarith : max R₀ 0 < M) (this.trans (neg_le_abs t))
    · exact lt_of_lt_of_le (by linarith : max R₀ 0 < M) (h2.le.trans (le_abs_self t))
  rw [hset, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  have hint : IntervalIntegrable (deriv g) volume (-M) M :=
    (hg.continuous_deriv le_rfl).intervalIntegrable _ _
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hg.differentiable one_ne_zero x) hint]
  have hgM : g M = 0 := hzero M (by rw [abs_of_pos hM_pos]; linarith)
  have hgN : g (-M) = 0 := hzero (-M) (by rw [abs_neg, abs_of_pos hM_pos]; linarith)
  rw [hgM, hgN, sub_self]

/-- Divergence theorem on `E3` for a single coordinate derivative of a `C¹_c` function. -/
lemma integral_fderiv_eVec_eq_zero {f : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hcs : HasCompactSupport f) (a : Fin 3) :
    ∫ y : E3, fderiv ℝ f y (eVec a) = 0 := by
  have hcont : Continuous (fun y : E3 => fderiv ℝ f y (eVec a)) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcs_fd : HasCompactSupport (fun y : E3 => fderiv ℝ f y (eVec a)) := by
    refine (hcs.fderiv ℝ).mono ?_
    intro y hy
    simp only [Function.mem_support, ne_eq] at hy ⊢
    intro h0; exact hy (by simp [h0])
  have hint : Integrable (fun y : E3 => fderiv ℝ f y (eVec a)) :=
    hcont.integrable_of_hasCompactSupport hcs_fd
  have hmp := volume_preserving_e3Equiv
  rw [← hmp.integral_comp e3Equiv.measurableEmbedding]
  have hint_pi : Integrable (fun z : Fin 3 → ℝ => fderiv ℝ f (e3Equiv z) (eVec a)) :=
    (hmp.integrable_comp_emb e3Equiv.measurableEmbedding).mpr hint
  rw [← (integral_ins_symm a hint_pi).2]
  have hinner : ∀ w : Fin 2 → ℝ, ∫ t : ℝ, fderiv ℝ f (e3Equiv (ins a t w)) (eVec a) = 0 := by
    intro w
    let γ : ℝ → E3 := fun t => e3Equiv (ins a t w)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • eVec a := by
      intro t
      ext b
      dsimp only [γ, e3Equiv, eVec]
      simp only [MeasurableEquiv.toLp_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      refine Fin.succAboveCases a ?_ ?_ b
      · simp [ins_same]
      · intro j
        simp [ins_succAbove, Fin.succAbove_ne]
    have hγ_cd : ContDiff ℝ 1 γ := by
      have : γ = fun t => γ 0 + t • eVec a := funext hγ_eq
      rw [this]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hcomp_cd : ContDiff ℝ 1 (f ∘ γ) := hf.comp hγ_cd
    have hcomp_cs : HasCompactSupport (f ∘ γ) := by
      obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : E3)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -|R| - ‖γ 0‖) (b := |R| + ‖γ 0‖)) ?_
      intro t ht
      have hmem : γ t ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport f ht)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hev : ‖eVec a‖ = 1 := by simp [eVec]
      have hnorm : |t| ≤ ‖γ t‖ + ‖γ 0‖ := by
        have h1 : ‖t • eVec a‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hev, mul_one]
        have h2 : t • eVec a = γ t - γ 0 := by rw [hγ_eq t]; abel
        rw [← h1, h2]
        exact norm_sub_le _ _
      have hle : |t| ≤ |R| + ‖γ 0‖ := by linarith [le_abs_self R]
      exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hderiv_eq : ∀ t : ℝ, deriv (f ∘ γ) t = fderiv ℝ f (γ t) (eVec a) := by
      intro t
      have hγ_deriv : HasDerivAt γ (eVec a) t := by
        have h1 : HasDerivAt (fun u : ℝ => γ 0 + u • eVec a) (eVec a) t := by
          simpa using ((hasDerivAt_id t).smul_const (eVec a)).const_add (γ 0)
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_eq)
      exact ((hf.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hγ_deriv).deriv
    change ∫ t : ℝ, fderiv ℝ f (γ t) (eVec a) = 0
    simp_rw [← hderiv_eq]
    exact integral_deriv_eq_zero_of_compact hcomp_cd hcomp_cs
  have h0 : (fun w : Fin 2 → ℝ => ∫ t : ℝ, fderiv ℝ f (e3Equiv (ins a t w)) (eVec a)) = fun _ => 0 :=
    funext hinner
  change ∫ w : Fin 2 → ℝ, (∫ t : ℝ, fderiv ℝ f (e3Equiv (ins a t w)) (eVec a)) = 0
  rw [h0, integral_zero]

/-- 3D regularized Hardy inequality for `C¹_c` `g : E3 → ℂ`. -/
lemma hardy_3d_reg {g : E3 → ℂ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g)
    (Z : ℝ) (hZ : 0 < Z) (δ : ℝ) (hδ : 0 < δ) :
    Z * (∫ y : E3, ‖g y‖ ^ 2 / Real.sqrt (‖y‖ ^ 2 + δ ^ 2)) ≤
      (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) +
      (Z ^ 2 / 2) * (∫ y : E3, ‖g y‖ ^ 2) := by
  let q : E3 → ℝ := fun y => ‖y‖ ^ 2 + δ ^ 2
  let r : E3 → ℝ := fun y => Real.sqrt (q y)
  let u : Fin 3 → E3 → ℝ := fun a y => y a / r y
  let ns : E3 → ℝ := fun y => ‖g y‖ ^ 2
  let F : Fin 3 → E3 → ℝ := fun a y => u a y * ns y
  have hq_pos : ∀ y, 0 < q y := fun y => by positivity
  have hr_pos : ∀ y, 0 < r y := fun y => Real.sqrt_pos.mpr (hq_pos y)
  have hq_cd : ContDiff ℝ 1 q := by
    have : q = fun y : E3 => (∑ b : Fin 3, (y b) ^ 2) + δ ^ 2 := by
      ext y; dsimp [q]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [this]
    refine (ContDiff.sum fun b _ => ?_).add contDiff_const
    exact (((EuclideanSpace.proj (𝕜 := ℝ) b : E3 →L[ℝ] ℝ).contDiff).of_le le_top).pow 2
  have hr_cd : ContDiff ℝ 1 r := hq_cd.sqrt fun y => (hq_pos y).ne'
  have hns_cd : ContDiff ℝ 1 ns := by
    have : ns = fun y => (g y).re ^ 2 + (g y).im ^ 2 := by
      ext y; dsimp [ns]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this]
    exact ((Complex.reCLM.contDiff.of_le le_top).comp hg |>.pow 2).add
      ((Complex.imCLM.contDiff.of_le le_top).comp hg |>.pow 2)
  have hu_cd : ∀ a : Fin 3, ContDiff ℝ 1 (u a) := fun a =>
    (((EuclideanSpace.proj (𝕜 := ℝ) a : E3 →L[ℝ] ℝ).contDiff).of_le le_top).div
      hr_cd fun y => (hr_pos y).ne'
  have hF_cd : ∀ a : Fin 3, ContDiff ℝ 1 (F a) := fun a => (hu_cd a).mul hns_cd
  have hns_cs : HasCompactSupport ns := by
    refine hcs.mono ?_
    intro y hy
    simp only [Function.mem_support, ne_eq, ns] at hy ⊢
    intro h0; exact hy (by simp [h0])
  have hF_cs : ∀ a : Fin 3, HasCompactSupport (F a) := fun a => hns_cs.mul_left
  have hF_deriv : ∀ (a : Fin 3) (y : E3),
      fderiv ℝ (F a) y (eVec a) =
        (1 / r y - (y a) ^ 2 / (r y) ^ 3) * ‖g y‖ ^ 2 +
        u a y * (2 * ((g y).re * (fderiv ℝ g y (eVec a)).re +
                      (g y).im * (fderiv ℝ g y (eVec a)).im)) := by
    intro a y
    have hline : HasDerivAt (fun t : ℝ => y + t • eVec a) (eVec a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec a)).const_add y
    have hcoord : ∀ b : Fin 3,
        HasDerivAt (fun t : ℝ => (y + t • eVec a) b) (if b = a then 1 else 0) 0 := by
      intro b
      have heq : (fun t : ℝ => (y + t • eVec a) b) =
          fun t => y b + t * (if b = a then 1 else 0) := by
        ext t
        simp [eVec, PiLp.single_apply]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if b = a then (1 : ℝ) else 0)).const_add (y b)
    have hq_d : HasDerivAt (fun t : ℝ => q (y + t • eVec a)) (2 * y a) 0 := by
      have hsum : HasDerivAt (fun t : ℝ => (∑ b : Fin 3, ((y + t • eVec a) b) ^ 2) + δ ^ 2)
          (∑ b : Fin 3, 2 * y b * (if b = a then 1 else 0)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ∑ b : Fin 3, ((y + t • eVec a) b) ^ 2)
            (∑ b : Fin 3, (2 : ℕ) * ((y + (0 : ℝ) • eVec a) b) ^ (2 - 1) * (if b = a then 1 else 0)) 0 :=
          HasDerivAt.fun_sum fun b _ => (hcoord b).pow 2
        simpa using h1.add_const (δ ^ 2)
      have hval : (∑ b : Fin 3, 2 * y b * (if b = a then 1 else 0)) = 2 * y a := by simp
      rw [hval] at hsum
      refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      dsimp [q]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hr_d : HasDerivAt (fun t : ℝ => r (y + t • eVec a)) (y a / r y) 0 := by
      have h1 := hq_d.sqrt (by simpa [q] using (hq_pos y).ne')
      have hval : 2 * y a / (2 * Real.sqrt (q (y + (0 : ℝ) • eVec a))) = y a / r y := by
        simp only [zero_smul, add_zero, r]
        field_simp [(hr_pos y).ne']
      rwa [hval] at h1
    have hu_d : HasDerivAt (fun t : ℝ => u a (y + t • eVec a)) (1 / r y - (y a) ^ 2 / (r y) ^ 3) 0 := by
      have h1 := (by simpa using hcoord a : HasDerivAt (fun t : ℝ => (y + t • eVec a) a) 1 0).div
        hr_d (by simpa [r] using (hr_pos y).ne')
      have hval : (1 * r (y + (0 : ℝ) • eVec a) - (y + (0 : ℝ) • eVec a) a * (y a / r y)) /
          r (y + (0 : ℝ) • eVec a) ^ 2 = 1 / r y - (y a) ^ 2 / (r y) ^ 3 := by
        simp only [zero_smul, add_zero]
        field_simp [(hr_pos y).ne']
      rwa [hval] at h1
    have hg_at : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • eVec a) := by
      simpa using (hg.differentiable one_ne_zero y).hasFDerivAt
    have hg_d : HasDerivAt (fun t : ℝ => g (y + t • eVec a)) (fderiv ℝ g y (eVec a)) 0 :=
      hg_at.comp_hasDerivAt 0 hline
    have hre_d : HasDerivAt (fun t : ℝ => (g (y + t • eVec a)).re) (fderiv ℝ g y (eVec a)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg_d
    have him_d : HasDerivAt (fun t : ℝ => (g (y + t • eVec a)).im) (fderiv ℝ g y (eVec a)).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg_d
    have hns_d : HasDerivAt (fun t : ℝ => ns (y + t • eVec a))
        (2 * ((g y).re * (fderiv ℝ g y (eVec a)).re + (g y).im * (fderiv ℝ g y (eVec a)).im)) 0 := by
      have h1 := (hre_d.pow 2).add (him_d.pow 2)
      simp only [Nat.cast_ofNat, zero_smul, add_zero, Nat.reduceSub, pow_one] at h1
      have hval : 2 * (g y).re * (fderiv ℝ g y (eVec a)).re +
          2 * (g y).im * (fderiv ℝ g y (eVec a)).im =
          2 * ((g y).re * (fderiv ℝ g y (eVec a)).re + (g y).im * (fderiv ℝ g y (eVec a)).im) := by ring
      rw [hval] at h1
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      dsimp [ns]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hF_d := hu_d.mul hns_d
    have hF_at : HasFDerivAt (F a) (fderiv ℝ (F a) y) (y + (0 : ℝ) • eVec a) := by
      simpa using ((hF_cd a).differentiable one_ne_zero y).hasFDerivAt
    have hF_d' : HasDerivAt (fun t : ℝ => F a (y + t • eVec a)) (fderiv ℝ (F a) y (eVec a)) 0 := by
      simpa [Function.comp_def] using hF_at.comp_hasDerivAt 0 hline
    have heq := hF_d'.unique hF_d
    simpa [ns] using heq
  have hpt : ∀ y : E3,
      2 * (‖g y‖ ^ 2 / r y) -
        ((1 / Z) * (∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) + Z * ‖g y‖ ^ 2) ≤
      ∑ a : Fin 3, fderiv ℝ (F a) y (eVec a) := by
    intro y
    have hsum_y : ∑ a : Fin 3, (y a) ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hr_sq : (r y) ^ 2 = ‖y‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (hq_pos y).le
    have hdiv_ge : 2 / r y ≤ ∑ a : Fin 3, (1 / r y - (y a) ^ 2 / (r y) ^ 3) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_div, hsum_y]
      have hrp := hr_pos y
      have h1 : ‖y‖ ^ 2 / (r y) ^ 3 ≤ 1 / r y := by
        rw [div_le_div_iff₀ (pow_pos hrp 3) hrp]
        nlinarith [hr_sq, sq_nonneg δ]
      have h32 : (3 : ℝ) * (1 / r y) - 1 / r y = 2 / r y := by ring
      push_cast; linarith
    have hu_sq_sum : ∑ a : Fin 3, (u a y) ^ 2 ≤ 1 := by
      have : ∑ a : Fin 3, (u a y) ^ 2 = ‖y‖ ^ 2 / (r y) ^ 2 := by
        simp only [u, div_pow, ← Finset.sum_div, hsum_y]
      rw [this, div_le_one (pow_pos (hr_pos y) 2)]
      nlinarith [hr_sq, sq_nonneg δ]
    have hcross : ∀ a : Fin 3,
        -(Z * (u a y) ^ 2 * ‖g y‖ ^ 2 + (1 / Z) * ‖fderiv ℝ g y (eVec a)‖ ^ 2) ≤
        u a y * (2 * ((g y).re * (fderiv ℝ g y (eVec a)).re +
                      (g y).im * (fderiv ℝ g y (eVec a)).im)) := by
      intro a
      set v := fderiv ℝ g y (eVec a)
      have hcs_c : ((g y).re * v.re + (g y).im * v.im) ^ 2 ≤ ‖g y‖ ^ 2 * ‖v‖ ^ 2 := by
        have h1 : ‖g y‖ ^ 2 = (g y).re ^ 2 + (g y).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have h2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [h1, h2]
        nlinarith [sq_nonneg ((g y).re * v.im - (g y).im * v.re)]
      have hcs_abs : |(g y).re * v.re + (g y).im * v.im| ≤ ‖g y‖ * ‖v‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
        exact Real.sqrt_le_sqrt hcs_c
      have habs : |u a y * (2 * ((g y).re * v.re + (g y).im * v.im))| ≤
          2 * |u a y| * (‖g y‖ * ‖v‖) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul_of_nonneg_left hcs_abs
          (mul_nonneg (abs_nonneg (u a y)) (by norm_num : (0 : ℝ) ≤ 2))
        linarith
      have hamgm : 2 * |u a y| * (‖g y‖ * ‖v‖) ≤
          Z * (u a y) ^ 2 * ‖g y‖ ^ 2 + (1 / Z) * ‖v‖ ^ 2 := by
        have hsq := sq_nonneg (Real.sqrt Z * (|u a y| * ‖g y‖) - (1 / Real.sqrt Z) * ‖v‖)
        have hZsq : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hZ.le
        have hZp : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ
        have habs_sq : |u a y| ^ 2 = (u a y) ^ 2 := sq_abs _
        have hexp : (Real.sqrt Z * (|u a y| * ‖g y‖) - (1 / Real.sqrt Z) * ‖v‖) ^ 2 =
            Z * (u a y) ^ 2 * ‖g y‖ ^ 2 + (1 / Z) * ‖v‖ ^ 2 - 2 * |u a y| * (‖g y‖ * ‖v‖) := by
          have h1 : (Real.sqrt Z * (|u a y| * ‖g y‖)) ^ 2 = Z * (u a y) ^ 2 * ‖g y‖ ^ 2 := by
            rw [mul_pow, mul_pow, hZsq, habs_sq]; ring
          have h2 : ((1 / Real.sqrt Z) * ‖v‖) ^ 2 = (1 / Z) * ‖v‖ ^ 2 := by
            rw [mul_pow, div_pow, one_pow, hZsq]
          have h3 : 2 * (Real.sqrt Z * (|u a y| * ‖g y‖)) * ((1 / Real.sqrt Z) * ‖v‖) =
              2 * |u a y| * (‖g y‖ * ‖v‖) := by
            field_simp [hZp.ne']
          linarith [show (Real.sqrt Z * (|u a y| * ‖g y‖) - (1 / Real.sqrt Z) * ‖v‖) ^ 2 =
            (Real.sqrt Z * (|u a y| * ‖g y‖)) ^ 2 + ((1 / Real.sqrt Z) * ‖v‖) ^ 2 -
            2 * (Real.sqrt Z * (|u a y| * ‖g y‖)) * ((1 / Real.sqrt Z) * ‖v‖) by ring]
        linarith
      have hneg := neg_le_of_abs_le (habs.trans hamgm)
      linarith
    have hsum_F : ∑ a : Fin 3, fderiv ℝ (F a) y (eVec a) =
        (∑ a : Fin 3, (1 / r y - (y a) ^ 2 / (r y) ^ 3)) * ‖g y‖ ^ 2 +
        ∑ a : Fin 3, u a y * (2 * ((g y).re * (fderiv ℝ g y (eVec a)).re +
                                   (g y).im * (fderiv ℝ g y (eVec a)).im)) := by
      simp_rw [hF_deriv, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hsum_F]
    have h1 : 2 * (‖g y‖ ^ 2 / r y) ≤
        (∑ a : Fin 3, (1 / r y - (y a) ^ 2 / (r y) ^ 3)) * ‖g y‖ ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖g y‖)
      linarith [show 2 / r y * ‖g y‖ ^ 2 = 2 * (‖g y‖ ^ 2 / r y) by ring]
    have h2 : -(Z * ‖g y‖ ^ 2 + (1 / Z) * ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) ≤
        ∑ a : Fin 3, u a y * (2 * ((g y).re * (fderiv ℝ g y (eVec a)).re +
                                   (g y).im * (fderiv ℝ g y (eVec a)).im)) := by
      calc -(Z * ‖g y‖ ^ 2 + (1 / Z) * ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2)
          ≤ -(Z * (∑ a : Fin 3, (u a y) ^ 2) * ‖g y‖ ^ 2 +
              (1 / Z) * ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_left hu_sq_sum hZ.le
            have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖g y‖)
            linarith
        _ = ∑ a : Fin 3, -(Z * (u a y) ^ 2 * ‖g y‖ ^ 2 +
              (1 / Z) * ‖fderiv ℝ g y (eVec a)‖ ^ 2) := by
            rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun a _ => hcross a
    linarith
  have hint_ns : Integrable (fun y : E3 => ‖g y‖ ^ 2) :=
    (hg.continuous.norm.pow 2).integrable_of_hasCompactSupport hns_cs
  have hint_r : Integrable (fun y : E3 => ‖g y‖ ^ 2 / r y) := by
    refine ((hg.continuous.norm.pow 2).div hr_cd.continuous
      fun y => (hr_pos y).ne').integrable_of_hasCompactSupport ?_
    refine hns_cs.mono ?_
    intro y hy; simp only [Function.mem_support, ne_eq, ns] at hy ⊢
    intro h0; exact hy (by simp [h0])
  have hint_kin : Integrable (fun y : E3 => ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) := by
    refine integrable_finsetSum _ fun a _ => ?_
    refine (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport ?_
    refine (hcs.fderiv ℝ).mono ?_
    intro y hy; simp only [Function.mem_support, ne_eq] at hy ⊢
    intro h0; exact hy (by simp [h0])
  have hint_F : ∀ a : Fin 3, Integrable (fun y : E3 => fderiv ℝ (F a) y (eVec a)) := fun a => by
    refine (((hF_cd a).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport ?_
    refine ((hF_cs a).fderiv ℝ).mono ?_
    intro y hy; simp only [Function.mem_support, ne_eq] at hy ⊢
    intro h0; exact hy (by simp [h0])
  have hint_lhs : Integrable (fun y : E3 =>
      2 * (‖g y‖ ^ 2 / r y) - ((1 / Z) * (∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) + Z * ‖g y‖ ^ 2)) :=
    (hint_r.const_mul 2).sub ((hint_kin.const_mul (1 / Z)).add (hint_ns.const_mul Z))
  have hint_rhs : Integrable (fun y : E3 => ∑ a : Fin 3, fderiv ℝ (F a) y (eVec a)) :=
    integrable_finsetSum _ fun a _ => hint_F a
  have hmono := integral_mono hint_lhs hint_rhs hpt
  have hrhs_zero : ∫ y : E3, ∑ a : Fin 3, fderiv ℝ (F a) y (eVec a) = 0 := by
    rw [integral_finsetSum _ fun a _ => hint_F a]
    simp [integral_fderiv_eVec_eq_zero (hF_cd _) (hF_cs _)]
  have hsub1 : (∫ y : E3, 2 * (‖g y‖ ^ 2 / r y) -
      ((1 / Z) * (∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) + Z * ‖g y‖ ^ 2)) =
      (∫ y : E3, 2 * (‖g y‖ ^ 2 / r y)) -
      (∫ y : E3, (1 / Z) * (∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) + Z * ‖g y‖ ^ 2) :=
    integral_sub (hint_r.const_mul 2) ((hint_kin.const_mul (1 / Z)).add (hint_ns.const_mul Z))
  have hadd1 : (∫ y : E3, (1 / Z) * (∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) + Z * ‖g y‖ ^ 2) =
      (∫ y : E3, (1 / Z) * (∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2)) +
      (∫ y : E3, Z * ‖g y‖ ^ 2) :=
    integral_add (hint_kin.const_mul (1 / Z)) (hint_ns.const_mul Z)
  rw [hrhs_zero, hsub1, hadd1, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ Z / 2)
  have hZne : Z ≠ 0 := hZ.ne'
  have heq1 : (Z / 2) * (2 * (∫ y : E3, ‖g y‖ ^ 2 / r y) -
      ((1 / Z) * (∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) +
       Z * (∫ y : E3, ‖g y‖ ^ 2))) =
      Z * (∫ y : E3, ‖g y‖ ^ 2 / r y) -
      ((1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) +
       (Z ^ 2 / 2) * (∫ y : E3, ‖g y‖ ^ 2)) := by
    field_simp [hZne]
  linarith [hmul, heq1]

/-- 3D unregularized Coulomb Hardy inequality for `C¹_c` `g : E3 → ℂ`. -/
lemma hardy_3d {g : E3 → ℂ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g)
    (Z : ℝ) (hZ : 0 < Z) :
    Z * (∫ y : E3, (dist y 0)⁻¹ * ‖g y‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ g y (eVec a)‖ ^ 2) +
      (Z ^ 2 / 2) * (∫ y : E3, ‖g y‖ ^ 2) := by
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m => by dsimp [δ]; positivity
  let fn : ℕ → E3 → ℝ := fun m y => ‖g y‖ ^ 2 / Real.sqrt (‖y‖ ^ 2 + (δ m) ^ 2)
  let bound : E3 → ℝ := fun y => (dist y 0)⁻¹ * ‖g y‖ ^ 2
  have hbound_int : Integrable bound := integrable_inv_norm_mul_sq_E3 hg.continuous hcs
  have hfn_meas : ∀ m : ℕ, AEStronglyMeasurable (fn m) volume := fun m => by
    have hcont : Continuous (fn m) :=
      (hg.continuous.norm.pow 2).div
        (Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const))
        fun y => (Real.sqrt_pos.mpr (by have := hδ_pos m; positivity)).ne'
    exact hcont.aestronglyMeasurable
  have hfn_le : ∀ m : ℕ, ∀ᵐ y : E3 ∂volume, ‖fn m y‖ ≤ bound y := by
    intro m
    have hne0 : ∀ᵐ y : E3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hrp : 0 < Real.sqrt (‖y‖ ^ 2 + (δ m) ^ 2) :=
      Real.sqrt_pos.mpr (by have := hδ_pos m; positivity)
    dsimp only [fn, bound]
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hrp.le), dist_zero_right, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine inv_anti₀ hny ?_
    calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq hny.le).symm
      _ ≤ Real.sqrt (‖y‖ ^ 2 + (δ m) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ m)])
  have hfn_lim : ∀ᵐ y : E3 ∂volume, Filter.Tendsto (fun m => fn m y) Filter.atTop (nhds (bound y)) := by
    have hne0 : ∀ᵐ y : E3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    dsimp only [fn, bound]
    rw [dist_zero_right, inv_mul_eq_div]
    have hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsq : Filter.Tendsto (fun m => ‖y‖ ^ 2 + (δ m) ^ 2) Filter.atTop (nhds (‖y‖ ^ 2)) := by
      simpa using tendsto_const_nhds.add (hδ0.pow 2)
    have hrt : Filter.Tendsto (fun m => Real.sqrt (‖y‖ ^ 2 + (δ m) ^ 2)) Filter.atTop (nhds ‖y‖) := by
      simpa [Function.comp_def, Real.sqrt_sq hny.le] using (Real.continuous_sqrt.tendsto _).comp hsq
    exact tendsto_const_nhds.div hrt hny.ne'
  have htend := tendsto_integral_of_dominated_convergence bound hfn_meas hbound_int hfn_le hfn_lim
  have hmul_tend := htend.const_mul Z
  exact le_of_tendsto hmul_tend (Filter.Eventually.of_forall fun m =>
    hardy_3d_reg hg hcs Z hZ (δ m) (hδ_pos m))

/-- Helper: `ins i y x'` is affine in `y`, with derivative `Pi.single i v`. -/
lemma hasFDerivAt_ins_left {m : ℕ} (i : Fin (m + 1)) (x' : Fin m → E3) (y : E3) :
    HasFDerivAt (fun z : E3 => ins i z x') (ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => E3) i) y := by
  have heq : (fun z : E3 => ins i z x') =
      fun z => ins i 0 x' + ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => E3) i z := by
    ext z j
    refine Fin.succAboveCases i ?_ ?_ j
    · simp [ins_same]
    · intro k
      simp [ins_succAbove, Fin.succAbove_ne]
  rw [heq]
  simpa using (ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => E3) i).hasFDerivAt.const_add (ins i 0 x')

/-- Lower bound for the atomic energy set, giving `BddBelow`. -/
lemma atomEnergy_bddBelow (n Z : ℕ) (hZ : 1 ≤ Z) :
    BddBelow {e | ∃ φ : (Fin n → Fin 2) → (Fin n → E3) → ℂ, Admissible φ ∧ normSq φ ≠ 0 ∧
      e = (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ} := by
  refine ⟨-((n : ℝ) * ((Z : ℝ) ^ 2 / 2)), ?_⟩
  rintro e ⟨φ, hφ, hN, rfl⟩
  have hnorm_nonneg : 0 ≤ normSq φ :=
    Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _
  have hnorm_pos : 0 < normSq φ := lt_of_le_of_ne hnorm_nonneg (Ne.symm hN)
  rw [le_div_iff₀ hnorm_pos]
  cases n with
  | zero =>
    simp [kinetic, potential, coulomb]
  | succ m =>
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
    have hcoord : ∀ (s : Fin (m + 1) → Fin 2) (i : Fin (m + 1)),
        (Z : ℝ) * (∫ x : Fin (m + 1) → E3, (dist (x i) 0)⁻¹ * ‖φ s x‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∫ x : Fin (m + 1) → E3, ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single i (eVec a))‖ ^ 2) +
        ((Z : ℝ) ^ 2 / 2) * (∫ x : Fin (m + 1) → E3, ‖φ s x‖ ^ 2) := by
      intro s i
      have hcd := (hφ.1 s).1
      have hcs := (hφ.1 s).2
      have hI1 := integral_ins_symm i (integrable_inv_dist_zero_mul hcd.continuous hcs i)
      have hint_kin_i : Integrable (fun x : Fin (m + 1) → E3 =>
          ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single i (eVec a))‖ ^ 2) := by
        refine integrable_finsetSum _ fun a _ => ?_
        refine (((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport ?_
        refine (hcs.fderiv ℝ).mono ?_
        intro x hx; simp only [Function.mem_support, ne_eq] at hx ⊢
        intro h0; exact hx (by simp [h0])
      have hI2 := integral_ins_symm i hint_kin_i
      have hint_ns : Integrable (fun x : Fin (m + 1) → E3 => ‖φ s x‖ ^ 2) :=
        (hcd.continuous.norm.pow 2).integrable_of_hasCompactSupport (hcs.mono fun x hx => by
          simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
      have hI3 := integral_ins_symm i hint_ns
      rw [← hI1.2, ← hI2.2, ← hI3.2, ← integral_const_mul, ← integral_const_mul,
        ← integral_const_mul, ← integral_add (hI2.1.const_mul _) (hI3.1.const_mul _)]
      refine integral_mono (hI1.1.const_mul _) ((hI2.1.const_mul _).add (hI3.1.const_mul _)) fun x' => ?_
      let g : E3 → ℂ := fun y => φ s (ins i y x')
      have hins_cd : ContDiff ℝ 1 (fun y : E3 => ins i y x') := by
        have heq : (fun y : E3 => ins i y x') = fun y => ins i 0 x' +
            ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => E3) i y := by
          ext y j
          refine Fin.succAboveCases i ?_ ?_ j
          · simp [ins_same]
          · intro k; simp [ins_succAbove, Fin.succAbove_ne]
        rw [heq]
        exact contDiff_const.add ((ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) => E3) i).contDiff.of_le le_top)
      have hg_cd : ContDiff ℝ 1 g := hcd.comp hins_cd
      have hg_cs : HasCompactSupport g := by
        obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Fin (m + 1) → E3)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (max R 0)) ?_
        intro y hy
        have hmem : ins i y x' ∈ Metric.closedBall (0 : Fin (m + 1) → E3) R := hR (subset_tsupport (φ s) hy)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
        have := norm_le_pi_norm (ins i y x') i
        rw [ins_same] at this
        exact this.trans (hmem.trans (le_max_left R 0))
      have hfd : ∀ (y : E3) (a : Fin 3),
          fderiv ℝ g y (eVec a) = fderiv ℝ (φ s) (ins i y x') (Pi.single i (eVec a)) := by
        intro y a
        have h1 := ((hcd.differentiable one_ne_zero (ins i y x')).hasFDerivAt.comp y
          (hasFDerivAt_ins_left i x' y)).fderiv
        change fderiv ℝ (φ s ∘ fun z : E3 => ins i z x') y (eVec a) = _
        rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
      have hhardy := hardy_3d hg_cd hg_cs (Z : ℝ) hZ_pos
      simp only [g, hfd, ins_same] at hhardy ⊢
      exact hhardy
    have hpot_ge : ∀ s : Fin (m + 1) → Fin 2,
        -(∑ i : Fin (m + 1), (Z : ℝ) * (∫ x : Fin (m + 1) → E3, (dist (x i) 0)⁻¹ * ‖φ s x‖ ^ 2)) ≤
        ∫ x : Fin (m + 1) → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2 := by
      intro s
      have hcd := (hφ.1 s).1
      have hcs := (hφ.1 s).2
      have hint_nuc : ∀ i : Fin (m + 1),
          Integrable (fun x : Fin (m + 1) → E3 => (-(Z : ℝ)) * ((dist (x i) 0)⁻¹ * ‖φ s x‖ ^ 2)) :=
        fun i => (integrable_inv_dist_zero_mul hcd.continuous hcs i).const_mul (-(Z : ℝ))
      have hint_coul := integrable_coulomb_mul hφ s (Z : ℝ)
      have hsum_eq : -(∑ i : Fin (m + 1), (Z : ℝ) * (∫ x, (dist (x i) 0)⁻¹ * ‖φ s x‖ ^ 2)) =
          ∫ x, ∑ i : Fin (m + 1), (-(Z : ℝ)) * ((dist (x i) 0)⁻¹ * ‖φ s x‖ ^ 2) := by
        rw [integral_finsetSum _ fun i _ => hint_nuc i, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]; ring
      rw [hsum_eq]
      refine integral_mono (integrable_finsetSum _ fun i _ => hint_nuc i) hint_coul fun x => ?_
      simp only [coulomb, Fin.sum_univ_one, add_mul, Finset.sum_mul]
      have hrep_nonneg : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (if i < j then 1 / dist (x i) (x j) else 0) * ‖φ s x‖ ^ 2 := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        split_ifs <;> positivity
      have hnuc_eq : ∑ i : Fin (m + 1), (-(Z : ℝ)) * ((dist (x i) 0)⁻¹ * ‖φ s x‖ ^ 2) =
          ∑ i : Fin (m + 1), -((Z : ℝ) / dist (x i) 0) * ‖φ s x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_; rw [div_eq_mul_inv]; ring
      linarith
    have hkin_eq : ∀ s : Fin (m + 1) → Fin 2,
        ∫ x : Fin (m + 1) → E3, (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ a : Fin 3,
          ‖fderiv ℝ (φ s) x (Pi.single i (eVec a))‖ ^ 2 =
        ∑ i : Fin (m + 1), (1 / 2 : ℝ) * (∫ x : Fin (m + 1) → E3,
          ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single i (eVec a))‖ ^ 2) := by
      intro s
      have hcd := (hφ.1 s).1
      have hcs := (hφ.1 s).2
      have hint_i : ∀ i : Fin (m + 1), Integrable (fun x : Fin (m + 1) → E3 =>
          ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single i (eVec a))‖ ^ 2) := fun i =>
        integrable_finsetSum _ fun a _ =>
          (((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
            ((hcs.fderiv ℝ).mono fun x hx => by simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_i i, Finset.mul_sum]
    have hsum_s : ∀ s : Fin (m + 1) → Fin 2,
        -(((m + 1 : ℕ) : ℝ) * ((Z : ℝ) ^ 2 / 2)) * (∫ x, ‖φ s x‖ ^ 2) ≤
        (∫ x, (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ a : Fin 3,
          ‖fderiv ℝ (φ s) x (Pi.single i (eVec a))‖ ^ 2) +
        (∫ x, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2) := by
      intro s
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcoord s i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := hpot_ge s
      have h3 := hkin_eq s
      linarith
    have htot := Finset.sum_le_sum (s := Finset.univ) fun s _ => hsum_s s
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at htot
    simpa [normSq, kinetic, potential, eVec] using htot

-- ============================================================
-- Section 3: Electron Slicing and Variational Lower Bound
-- ============================================================

/-- The `n`-electron slice obtained by fixing electron `k` at spin `a` and position `y`. -/
def slice {n : ℕ} (ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ)
    (k : Fin (n + 1)) (a : Fin 2) (y : E3) : (Fin n → Fin 2) → (Fin n → E3) → ℂ :=
  fun s' x' => ψ (ins k a s') (ins k y x')

/-- Continuous linear map inserting `0` at index `k`. -/
noncomputable def insZeroLM {n : ℕ} (k : Fin (n + 1)) :
    (Fin n → E3) →L[ℝ] (Fin (n + 1) → E3) :=
  LinearMap.mkContinuous
    { toFun := fun x' => ins k 0 x'
      map_add' := fun x' y' => by
        ext j
        refine Fin.succAboveCases k ?_ ?_ j
        · simp [ins_same]
        · intro i; simp [ins_succAbove]
      map_smul' := fun c x' => by
        ext j
        refine Fin.succAboveCases k ?_ ?_ j
        · simp [ins_same]
        · intro i; simp [ins_succAbove] }
    1
    (fun x' => by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x')]
      intro j
      change ‖ins k 0 x' j‖ ≤ ‖x'‖
      refine Fin.succAboveCases k ?_ ?_ j
      · simp [ins_same]
      · intro i; rw [ins_succAbove]; exact norm_le_pi_norm x' i)

lemma ins_eq_add_insZeroLM {n : ℕ} (k : Fin (n + 1)) (y : E3) (x' : Fin n → E3) :
    ins k y x' = ins k y 0 + insZeroLM k x' := by
  ext j
  refine Fin.succAboveCases k ?_ ?_ j
  · simp [insZeroLM, ins_same]
  · intro i; simp [insZeroLM, ins_succAbove]

lemma insZeroLM_single {n : ℕ} (k : Fin (n + 1)) (i : Fin n) (v : E3) :
    insZeroLM k (Pi.single i v) = Pi.single (k.succAbove i) v := by
  ext j
  refine Fin.succAboveCases k ?_ ?_ j
  · simp [insZeroLM, ins_same, (Fin.succAbove_ne k i).symm]
  · intro i'
    simp only [insZeroLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ins_succAbove, Pi.single_apply, (Fin.succAbove_right_injective (p := k)).eq_iff]

lemma hasFDerivAt_ins_right {n : ℕ} (k : Fin (n + 1)) (y : E3) (x' : Fin n → E3) :
    HasFDerivAt (fun z : Fin n → E3 => ins k y z) (insZeroLM k) x' := by
  have heq : (fun z : Fin n → E3 => ins k y z) = fun z => ins k y 0 + insZeroLM k z :=
    funext (ins_eq_add_insZeroLM k y)
  rw [heq]
  simpa using (insZeroLM k).hasFDerivAt.const_add (ins k y 0)

/-- Equivalence `Fin n ≃ {j : Fin (n + 1) // j ≠ k}` via `k.succAbove`. -/
noncomputable def succAboveSubtypeEquiv {n : ℕ} (k : Fin (n + 1)) :
    Fin n ≃ {j : Fin (n + 1) // j ≠ k} :=
  Equiv.ofBijective (fun i => ⟨k.succAbove i, Fin.succAbove_ne k i⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨_, hj⟩ => let ⟨i, hi⟩ := Fin.exists_succAbove_eq hj; ⟨i, Subtype.ext hi⟩⟩

/-- Slicing preserves admissibility (`C¹`, compact support, antisymmetry). -/
lemma admissible_slice {n : ℕ} {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ}
    (hψ : Admissible ψ) (k : Fin (n + 1)) (a : Fin 2) (y : E3) :
    Admissible (slice ψ k a y) := by
  constructor
  · intro s'
    have hcd := (hψ.1 (ins k a s')).1
    have hcs := (hψ.1 (ins k a s')).2
    constructor
    · have hins_cd : ContDiff ℝ 1 (fun z : Fin n → E3 => ins k y z) := by
        have heq : (fun z : Fin n → E3 => ins k y z) = fun z => ins k y 0 + insZeroLM k z :=
          funext (ins_eq_add_insZeroLM k y)
        rw [heq]
        exact contDiff_const.add ((insZeroLM k).contDiff.of_le le_top)
      exact hcd.comp hins_cd
    · obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : Fin (n + 1) → E3)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin n → E3) (max R 0)) ?_
      intro x' hx'
      have hmem : ins k y x' ∈ Metric.closedBall (0 : Fin (n + 1) → E3) R :=
        hR (subset_tsupport (ψ (ins k a s')) hx')
      rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
      rw [pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      intro i
      have := norm_le_pi_norm (ins k y x') (k.succAbove i)
      rw [ins_succAbove] at this
      exact this.trans (hmem.trans (le_max_left R 0))
  · intro σ s' x'
    let e := succAboveSubtypeEquiv k
    let τ : Equiv.Perm (Fin (n + 1)) := σ.extendDomain e
    have hsign : Equiv.Perm.sign τ = Equiv.Perm.sign σ := Equiv.Perm.sign_extendDomain σ e
    have hτ_k : τ k = k := Equiv.Perm.extendDomain_apply_not_subtype σ e (by simp)
    have hτ_sa : ∀ i : Fin n, τ (k.succAbove i) = k.succAbove (σ i) := fun i =>
      Equiv.Perm.extendDomain_apply_image σ e i
    have hs_eq : (ins k a s') ∘ τ = ins k a (s' ∘ σ) := by
      ext j
      refine Fin.succAboveCases k ?_ ?_ j
      · simp [hτ_k, ins_same]
      · intro i; simp [hτ_sa i, ins_succAbove]
    have hx_eq : (ins k y x') ∘ τ = ins k y (x' ∘ σ) := by
      ext j
      refine Fin.succAboveCases k ?_ ?_ j
      · simp [hτ_k, ins_same]
      · intro i; simp [hτ_sa i, ins_succAbove]
    dsimp only [slice]
    rw [← hs_eq, ← hx_eq, hψ.2 τ (ins k a s') (ins k y x'), hsign]

/-- Partial derivative of `slice ψ k a y` along coordinate `i` equals that of `ψ` along `k.succAbove i`. -/
lemma fderiv_slice {n : ℕ} {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ}
    (hψ : Admissible ψ) (k : Fin (n + 1)) (a : Fin 2) (y : E3) (s' : Fin n → Fin 2)
    (x' : Fin n → E3) (i : Fin n) (d : Fin 3) :
    fderiv ℝ (slice ψ k a y s') x' (Pi.single i (eVec d)) =
      fderiv ℝ (ψ (ins k a s')) (ins k y x') (Pi.single (k.succAbove i) (eVec d)) := by
  have hcd := (hψ.1 (ins k a s')).1
  have h1 := ((hcd.differentiable one_ne_zero (ins k y x')).hasFDerivAt.comp x'
    (hasFDerivAt_ins_right k y x')).fderiv
  change fderiv ℝ ((ψ (ins k a s')) ∘ (fun z => ins k y z)) x' (Pi.single i (eVec d)) = _
  rw [h1, ContinuousLinearMap.comp_apply, insZeroLM_single]

/-- An admissible trial function with `normSq φ = 0` vanishes identically. -/
lemma eq_zero_of_normSq_eq_zero {n : ℕ} {φ : (Fin n → Fin 2) → (Fin n → E3) → ℂ}
    (hφ : Admissible φ) (h0 : normSq φ = 0) : ∀ s x, φ s x = 0 := by
  have hterm : ∀ s : Fin n → Fin 2, ∫ x : Fin n → E3, ‖φ s x‖ ^ 2 = 0 := by
    have hsum : ∑ s : Fin n → Fin 2, ∫ x : Fin n → E3, ‖φ s x‖ ^ 2 = 0 := h0
    exact fun s => (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
      integral_nonneg fun x => sq_nonneg _).mp hsum s (Finset.mem_univ s)
  intro s x
  have hcont : Continuous (fun z : Fin n → E3 => ‖φ s z‖ ^ 2) := (hφ.1 s).1.continuous.norm.pow 2
  have hcs : HasCompactSupport (fun z : Fin n → E3 => ‖φ s z‖ ^ 2) :=
    (hφ.1 s).2.mono fun z hz => by simp only [Function.mem_support, ne_eq] at hz ⊢; intro h; exact hz (by simp [h])
  have hint : Integrable (fun z : Fin n → E3 => ‖φ s z‖ ^ 2) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hae : (fun z : Fin n → E3 => ‖φ s z‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hint).mp (hterm s)
  by_contra hne
  have hpos : 0 < ‖φ s x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hopen : IsOpen {z : Fin n → E3 | (0 : ℝ) < ‖φ s z‖ ^ 2} :=
    isOpen_lt continuous_const hcont
  have hvol_pos : 0 < volume {z : Fin n → E3 | (0 : ℝ) < ‖φ s z‖ ^ 2} :=
    hopen.measure_pos volume ⟨x, hpos⟩
  have hsub : {z : Fin n → E3 | (0 : ℝ) < ‖φ s z‖ ^ 2} ⊆ {z : Fin n → E3 | ‖φ s z‖ ^ 2 ≠ 0} :=
    fun z hz => ne_of_gt hz
  have hnull : volume {z : Fin n → E3 | ‖φ s z‖ ^ 2 ≠ 0} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hae
  exact (ne_of_gt hvol_pos) (measure_mono_null hsub hnull)

/-- Variational bound `atomEnergy n Z * normSq φ ≤ kinetic φ + potential Z 0 φ` for ALL admissible `φ`. -/
lemma atomEnergy_mul_normSq_le {n Z : ℕ} (hZ : 1 ≤ Z)
    {φ : (Fin n → Fin 2) → (Fin n → E3) → ℂ} (hφ : Admissible φ) :
    atomEnergy n Z * normSq φ ≤
      kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ := by
  by_cases hN : normSq φ = 0
  · have hzero := eq_zero_of_normSq_eq_zero hφ hN
    have hfun0 : ∀ s, φ s = 0 := fun s => funext (hzero s)
    have hkin0 : kinetic φ = 0 := by simp [kinetic, hfun0]
    have hpot0 : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ = 0 := by
      simp [potential, hzero]
    rw [hN, hkin0, hpot0]; simp
  · have hnorm_nonneg : 0 ≤ normSq φ :=
      Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _
    have hnorm_pos : 0 < normSq φ := lt_of_le_of_ne hnorm_nonneg (Ne.symm hN)
    have hle : atomEnergy n Z ≤
        (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ :=
      csInf_le (atomEnergy_bddBelow n Z hZ) ⟨φ, hφ, hN, rfl⟩
    exact (le_div_iff₀ hnorm_pos).mp hle

-- ============================================================
-- Section 4: Fubini Summation Over (y, a, k) -> t = 1 Inequality
-- ============================================================

lemma sum_spin_ins {n : ℕ} (k : Fin (n + 1)) (g : (Fin (n + 1) → Fin 2) → ℝ) :
    ∑ a : Fin 2, ∑ s' : Fin n → Fin 2, g (ins k a s') = ∑ s : Fin (n + 1) → Fin 2, g s := by
  rw [← Fintype.sum_prod_type']
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin 2) k).symm.toEquiv
  exact Fintype.sum_equiv e (fun p => g (ins k p.1 p.2)) g (fun _ => rfl)

lemma sum_succAbove_single {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), ∑ i : Fin n, g (k.succAbove i) = (n : ℝ) * ∑ j : Fin (n + 1), g j := by
  have h1 : ∀ k : Fin (n + 1), ∑ i : Fin n, g (k.succAbove i) = (∑ j : Fin (n + 1), g j) - g k := by
    intro k
    have := Fin.sum_univ_succAbove g k
    linarith
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma sum_succAbove_double {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) (hdiag : ∀ p, f p p = 0) :
    ∑ k : Fin (n + 1), ∑ i : Fin n, ∑ j : Fin n, f (k.succAbove i) (k.succAbove j) =
      (n : ℝ) * (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), f p q) -
      (∑ p : Fin (n + 1), ∑ q : Fin (n + 1), f p q) := by
  have h1 : ∀ k : Fin (n + 1),
      ∑ i : Fin n, ∑ j : Fin n, f (k.succAbove i) (k.succAbove j) =
        (∑ p, ∑ q, f p q) - (∑ q, f k q) - (∑ p, f p k) := by
    intro k
    have hinner : ∀ i : Fin n, ∑ j : Fin n, f (k.succAbove i) (k.succAbove j) =
        (∑ q, f (k.succAbove i) q) - f (k.succAbove i) k := fun i => by
      have := Fin.sum_univ_succAbove (f (k.succAbove i)) k; linarith
    simp_rw [hinner, Finset.sum_sub_distrib]
    have ha := Fin.sum_univ_succAbove (fun p => ∑ q, f p q) k
    have hb := Fin.sum_univ_succAbove (fun p => f p k) k
    have hd := hdiag k
    linarith
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hswap : ∑ k : Fin (n + 1), ∑ p : Fin (n + 1), f p k =
      ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), f p q := Finset.sum_comm
  rw [hswap]
  push_cast; ring

/-- Any directional partial derivative norm-squared of a `C¹_c` function is integrable. -/
lemma integrable_fderiv_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hcs : HasCompactSupport f) (v : E) :
    Integrable (fun x : E => ‖fderiv ℝ f x v‖ ^ 2) := by
  refine (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport ?_
  refine (hcs.fderiv ℝ).mono ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro h0; exact hx (by simp [h0])

/-- Fubini evaluation of `y ↦ normSq (slice ψ k a y)`. -/
lemma integral_normSq_slice {n : ℕ}
    {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ} (hψ : Admissible ψ)
    (k : Fin (n + 1)) (a : Fin 2) :
    Integrable (fun y : E3 => normSq (slice ψ k a y)) ∧
    ∫ y : E3, normSq (slice ψ k a y) =
      ∑ s' : Fin n → Fin 2, ∫ x : Fin (n + 1) → E3, ‖ψ (ins k a s') x‖ ^ 2 := by
  have hI : ∀ s' : Fin n → Fin 2,
      Integrable (fun y : E3 => ∫ x' : Fin n → E3, ‖slice ψ k a y s' x'‖ ^ 2) ∧
      ∫ y : E3, (∫ x' : Fin n → E3, ‖slice ψ k a y s' x'‖ ^ 2) =
        ∫ x : Fin (n + 1) → E3, ‖ψ (ins k a s') x‖ ^ 2 := fun s' => by
    have hint : Integrable (fun x : Fin (n + 1) → E3 => ‖ψ (ins k a s') x‖ ^ 2) :=
      ((hψ.1 (ins k a s')).1.continuous.norm.pow 2).integrable_of_hasCompactSupport
        ((hψ.1 (ins k a s')).2.mono fun x hx => by
          simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
    exact integral_ins k hint
  refine ⟨integrable_finsetSum _ fun s' _ => (hI s').1, ?_⟩
  simp only [normSq]
  rw [integral_finsetSum _ fun s' _ => (hI s').1]
  exact Finset.sum_congr rfl fun s' _ => (hI s').2

/-- Pointwise rewrite of `kinetic (slice ψ k a y)`. -/
lemma kinetic_slice_eq {n : ℕ}
    {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ} (hψ : Admissible ψ)
    (k : Fin (n + 1)) (a : Fin 2) (y : E3) :
    kinetic (slice ψ k a y) =
      ∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∫ x' : Fin n → E3,
        (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (ψ (ins k a s')) (ins k y x') (Pi.single (k.succAbove i) (eVec d))‖ ^ 2 := by
  have hs_adm := admissible_slice hψ k a y
  unfold kinetic
  refine Finset.sum_congr rfl fun s' _ => ?_
  have hint_i : ∀ i : Fin n, Integrable (fun x' : Fin n → E3 =>
      (1 / 2 : ℝ) * ∑ d : Fin 3,
        ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (eVec d))‖ ^ 2) :=
    fun i => (integrable_finsetSum _ fun d _ =>
      integrable_fderiv_norm_sq (hs_adm.1 s').1 (hs_adm.1 s').2 (Pi.single i (eVec d))).const_mul _
  have h1 : ∀ x' : Fin n → E3,
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3,
        ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (EuclideanSpace.single d (1 : ℝ)))‖ ^ 2 =
      ∑ i : Fin n, (1 / 2 : ℝ) * ∑ d : Fin 3,
        ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (eVec d))‖ ^ 2 :=
    fun x' => Finset.mul_sum _ _ _
  have h2 :
      (∫ x' : Fin n → E3, ∑ i : Fin n, (1 / 2 : ℝ) * ∑ d : Fin 3,
        ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (eVec d))‖ ^ 2) =
      ∑ i : Fin n, ∫ x' : Fin n → E3, (1 / 2 : ℝ) * ∑ d : Fin 3,
        ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (eVec d))‖ ^ 2 :=
    integral_finsetSum Finset.univ fun i _ => hint_i i
  calc
    (∫ x' : Fin n → E3, (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3,
        ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (EuclideanSpace.single d (1 : ℝ)))‖ ^ 2)
      = ∫ x' : Fin n → E3, ∑ i : Fin n, (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (eVec d))‖ ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ∑ i : Fin n, ∫ x' : Fin n → E3, (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (slice ψ k a y s') x' (Pi.single i (eVec d))‖ ^ 2 := h2
    _ = ∑ i : Fin n, ∫ x' : Fin n → E3, (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (ψ (ins k a s')) (ins k y x') (Pi.single (k.succAbove i) (eVec d))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ =>
          integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
        refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun d _ => ?_)
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (fderiv_slice hψ k a y s' x' i d)

/-- Fubini evaluation of `y ↦ kinetic (slice ψ k a y)`. -/
lemma integral_kinetic_slice {n : ℕ}
    {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ} (hψ : Admissible ψ)
    (k : Fin (n + 1)) (a : Fin 2) :
    Integrable (fun y : E3 => kinetic (slice ψ k a y)) ∧
    ∫ y : E3, kinetic (slice ψ k a y) =
      ∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∫ x : Fin (n + 1) → E3,
        (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (ψ (ins k a s')) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2 := by
  have hfun : (fun y : E3 => kinetic (slice ψ k a y)) =
      fun y => ∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∫ x' : Fin n → E3,
        (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (ψ (ins k a s')) (ins k y x') (Pi.single (k.succAbove i) (eVec d))‖ ^ 2 :=
    funext (kinetic_slice_eq hψ k a)
  rw [hfun]
  have hI : ∀ (s' : Fin n → Fin 2) (i : Fin n),
      Integrable (fun y : E3 => ∫ x' : Fin n → E3,
        (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ (ins k a s')) (ins k y x') (Pi.single (k.succAbove i) (eVec d))‖ ^ 2) ∧
      ∫ y : E3, (∫ x' : Fin n → E3,
        (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ (ins k a s')) (ins k y x') (Pi.single (k.succAbove i) (eVec d))‖ ^ 2) =
      ∫ x : Fin (n + 1) → E3, (1 / 2 : ℝ) * ∑ d : Fin 3,
        ‖fderiv ℝ (ψ (ins k a s')) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2 := fun s' i => by
    have hint : Integrable (fun x : Fin (n + 1) → E3 =>
        (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ (ins k a s')) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2) :=
      (integrable_finsetSum _ fun d _ =>
        integrable_fderiv_norm_sq (hψ.1 (ins k a s')).1 (hψ.1 (ins k a s')).2
          (Pi.single (k.succAbove i) (eVec d))).const_mul _
    exact integral_ins k hint
  refine ⟨integrable_finsetSum _ fun s' _ => integrable_finsetSum _ fun i _ => (hI s' i).1, ?_⟩
  rw [integral_finsetSum _ fun s' _ => integrable_finsetSum _ fun i _ => (hI s' i).1]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [integral_finsetSum _ fun i _ => (hI s' i).1]
  exact Finset.sum_congr rfl fun i _ => (hI s' i).2

/-- Pointwise rewrite of `potential Z 0 (slice ψ k a y)`. -/
lemma potential_slice_eq {n Z : ℕ}
    {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ} (hψ : Admissible ψ)
    (k : Fin (n + 1)) (a : Fin 2) (y : E3) :
    potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (slice ψ k a y) =
      (∑ s' : Fin n → Fin 2, ∑ i : Fin n,
        ∫ x' : Fin n → E3, -((Z : ℝ) / dist (ins k y x' (k.succAbove i)) 0) * ‖ψ (ins k a s') (ins k y x')‖ ^ 2) +
      (∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∑ j : Fin n,
        ∫ x' : Fin n → E3,
          (if k.succAbove i < k.succAbove j
            then 1 / dist (ins k y x' (k.succAbove i)) (ins k y x' (k.succAbove j)) else 0) *
            ‖ψ (ins k a s') (ins k y x')‖ ^ 2) := by
  have hs_adm := admissible_slice hψ k a y
  unfold potential
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ => ?_
  cases n with
  | zero => simp [coulomb]
  | succ m =>
    have hcd := (hs_adm.1 s').1.continuous
    have hcs := (hs_adm.1 s').2
    have hn_i : ∀ i : Fin (m + 1), Integrable (fun x' : Fin (m + 1) → E3 =>
        -((Z : ℝ) / dist (x' i) 0) * ‖slice ψ k a y s' x'‖ ^ 2) := fun i =>
      ((integrable_inv_dist_zero_mul hcd hcs i).const_mul (-(Z : ℝ))).congr
        (Filter.Eventually.of_forall fun x' => by dsimp only; rw [div_eq_mul_inv]; ring)
    have hr_ij : ∀ i j : Fin (m + 1), Integrable (fun x' : Fin (m + 1) → E3 =>
        (if i < j then 1 / dist (x' i) (x' j) else 0) * ‖slice ψ k a y s' x'‖ ^ 2) := fun i j => by
      by_cases hij : i < j
      · simp only [if_pos hij, one_div]; exact integrable_inv_dist_pair_mul hcd hcs hij.ne
      · simp only [if_neg hij, zero_mul]; exact integrable_zero _ _ _
    have heq_f : (fun x' : Fin (m + 1) → E3 =>
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x' * ‖slice ψ k a y s' x'‖ ^ 2) =
      fun x' => (∑ i : Fin (m + 1), -((Z : ℝ) / dist (x' i) 0) * ‖slice ψ k a y s' x'‖ ^ 2) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (if i < j then 1 / dist (x' i) (x' j) else 0) * ‖slice ψ k a y s' x'‖ ^ 2 := by
      ext x'; simp [coulomb, add_mul, Finset.sum_mul]
    rw [heq_f, integral_add (integrable_finsetSum _ fun i _ => hn_i i)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hr_ij i j),
      integral_finsetSum _ fun i _ => hn_i i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hr_ij i j]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
      simp only [slice, ins_succAbove]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hr_ij i j]
      refine Finset.sum_congr rfl fun j _ => integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
      simp only [slice, ins_succAbove, Fin.succAbove_lt_succAbove_iff]

/-- Fubini evaluation of `y ↦ potential Z 0 (slice ψ k a y)`. -/
lemma integral_potential_slice {n Z : ℕ}
    {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ} (hψ : Admissible ψ)
    (k : Fin (n + 1)) (a : Fin 2) :
    Integrable (fun y : E3 => potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (slice ψ k a y)) ∧
    ∫ y : E3, potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (slice ψ k a y) =
      (∑ s' : Fin n → Fin 2, ∑ i : Fin n,
        ∫ x : Fin (n + 1) → E3, -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ (ins k a s') x‖ ^ 2) +
      (∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∑ j : Fin n,
        ∫ x : Fin (n + 1) → E3,
          (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
            ‖ψ (ins k a s') x‖ ^ 2) := by
  have hfun : (fun y : E3 => potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (slice ψ k a y)) =
      fun y =>
        (∑ s' : Fin n → Fin 2, ∑ i : Fin n,
          ∫ x' : Fin n → E3, -((Z : ℝ) / dist (ins k y x' (k.succAbove i)) 0) * ‖ψ (ins k a s') (ins k y x')‖ ^ 2) +
        (∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∑ j : Fin n,
          ∫ x' : Fin n → E3,
            (if k.succAbove i < k.succAbove j
              then 1 / dist (ins k y x' (k.succAbove i)) (ins k y x' (k.succAbove j)) else 0) *
              ‖ψ (ins k a s') (ins k y x')‖ ^ 2) :=
    funext (potential_slice_eq (Z := Z) hψ k a)
  rw [hfun]
  have hI_nuc : ∀ (s' : Fin n → Fin 2) (i : Fin n),
      Integrable (fun y : E3 => ∫ x' : Fin n → E3,
        -((Z : ℝ) / dist (ins k y x' (k.succAbove i)) 0) * ‖ψ (ins k a s') (ins k y x')‖ ^ 2) ∧
      ∫ y : E3, (∫ x' : Fin n → E3,
        -((Z : ℝ) / dist (ins k y x' (k.succAbove i)) 0) * ‖ψ (ins k a s') (ins k y x')‖ ^ 2) =
      ∫ x : Fin (n + 1) → E3, -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ (ins k a s') x‖ ^ 2 := fun s' i => by
    have hint : Integrable (fun x : Fin (n + 1) → E3 =>
        -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ (ins k a s') x‖ ^ 2) :=
      ((integrable_inv_dist_zero_mul (hψ.1 (ins k a s')).1.continuous (hψ.1 (ins k a s')).2
        (k.succAbove i)).const_mul (-(Z : ℝ))).congr
        (Filter.Eventually.of_forall fun x => by dsimp only; rw [div_eq_mul_inv]; ring)
    exact integral_ins k hint
  have hI_rep : ∀ (s' : Fin n → Fin 2) (i j : Fin n),
      Integrable (fun y : E3 => ∫ x' : Fin n → E3,
        (if k.succAbove i < k.succAbove j
          then 1 / dist (ins k y x' (k.succAbove i)) (ins k y x' (k.succAbove j)) else 0) *
          ‖ψ (ins k a s') (ins k y x')‖ ^ 2) ∧
      ∫ y : E3, (∫ x' : Fin n → E3,
        (if k.succAbove i < k.succAbove j
          then 1 / dist (ins k y x' (k.succAbove i)) (ins k y x' (k.succAbove j)) else 0) *
          ‖ψ (ins k a s') (ins k y x')‖ ^ 2) =
      ∫ x : Fin (n + 1) → E3,
        (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
          ‖ψ (ins k a s') x‖ ^ 2 := fun s' i j => by
    have hint : Integrable (fun x : Fin (n + 1) → E3 =>
        (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
          ‖ψ (ins k a s') x‖ ^ 2) := by
      by_cases hij : k.succAbove i < k.succAbove j
      · simp only [if_pos hij, one_div]
        exact integrable_inv_dist_pair_mul (hψ.1 (ins k a s')).1.continuous (hψ.1 (ins k a s')).2 hij.ne
      · simp only [if_neg hij, zero_mul]
        exact integrable_zero _ _ _
    exact integral_ins k hint
  have hint_n : Integrable (fun y : E3 => ∑ s' : Fin n → Fin 2, ∑ i : Fin n,
      ∫ x' : Fin n → E3, -((Z : ℝ) / dist (ins k y x' (k.succAbove i)) 0) * ‖ψ (ins k a s') (ins k y x')‖ ^ 2) :=
    integrable_finsetSum _ fun s' _ => integrable_finsetSum _ fun i _ => (hI_nuc s' i).1
  have hint_r : Integrable (fun y : E3 => ∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∑ j : Fin n,
      ∫ x' : Fin n → E3,
        (if k.succAbove i < k.succAbove j
          then 1 / dist (ins k y x' (k.succAbove i)) (ins k y x' (k.succAbove j)) else 0) *
          ‖ψ (ins k a s') (ins k y x')‖ ^ 2) :=
    integrable_finsetSum _ fun s' _ => integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hI_rep s' i j).1
  refine ⟨hint_n.add hint_r, ?_⟩
  rw [integral_add hint_n hint_r]
  congr 1
  · rw [integral_finsetSum _ fun s' _ => integrable_finsetSum _ fun i _ => (hI_nuc s' i).1]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [integral_finsetSum _ fun i _ => (hI_nuc s' i).1]
    exact Finset.sum_congr rfl fun i _ => (hI_nuc s' i).2
  · rw [integral_finsetSum _ fun s' _ => integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (hI_rep s' i j).1]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hI_rep s' i j).1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hI_rep s' i j).1]
    exact Finset.sum_congr rfl fun j _ => (hI_rep s' i j).2

/-- The `t = 1` electron-deletion inequality. -/
lemma slice_ineq_one {n Z : ℕ} (hZ : 1 ≤ Z)
    {ψ : (Fin (n + 1) → Fin 2) → (Fin (n + 1) → E3) → ℂ} (hψ : Admissible ψ) :
    ((n + 1 : ℕ) : ℝ) * atomEnergy n Z * normSq ψ ≤
      (n : ℝ) * (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) -
      potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ := by
  have hka : ∀ (k : Fin (n + 1)) (a : Fin 2),
      atomEnergy n Z * (∑ s' : Fin n → Fin 2, ∫ x : Fin (n + 1) → E3, ‖ψ (ins k a s') x‖ ^ 2) ≤
      (∑ s' : Fin n → Fin 2, ∑ i : Fin n,
        ∫ x : Fin (n + 1) → E3, (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (ψ (ins k a s')) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2) +
      ((∑ s' : Fin n → Fin 2, ∑ i : Fin n,
          ∫ x : Fin (n + 1) → E3, -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ (ins k a s') x‖ ^ 2) +
       (∑ s' : Fin n → Fin 2, ∑ i : Fin n, ∑ j : Fin n,
          ∫ x : Fin (n + 1) → E3,
            (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
              ‖ψ (ins k a s') x‖ ^ 2)) := by
    intro k a
    obtain ⟨hnorm_int, hnorm_val⟩ := integral_normSq_slice hψ k a
    obtain ⟨hkin_int, hkin_val⟩ := integral_kinetic_slice hψ k a
    obtain ⟨hpot_int, hpot_val⟩ := integral_potential_slice (Z := Z) hψ k a
    have hmono := integral_mono (hnorm_int.const_mul (atomEnergy n Z)) (hkin_int.add hpot_int)
      (fun y => atomEnergy_mul_normSq_le hZ (admissible_slice hψ k a y))
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add hkin_int hpot_int, hnorm_val, hkin_val, hpot_val] at hmono
    exact hmono
  have hk : ∀ k : Fin (n + 1),
      atomEnergy n Z * normSq ψ ≤
      (∑ s : Fin (n + 1) → Fin 2, ∑ i : Fin n,
        ∫ x : Fin (n + 1) → E3, (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2) +
      ((∑ s : Fin (n + 1) → Fin 2, ∑ i : Fin n,
          ∫ x : Fin (n + 1) → E3, -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ s x‖ ^ 2) +
       (∑ s : Fin (n + 1) → Fin 2, ∑ i : Fin n, ∑ j : Fin n,
          ∫ x : Fin (n + 1) → E3,
            (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
              ‖ψ s x‖ ^ 2)) := by
    intro k
    have hsum_a := Finset.sum_le_sum (s := Finset.univ) fun a _ => hka k a
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_a
    rw [sum_spin_ins k (fun s => ∫ x : Fin (n + 1) → E3, ‖ψ s x‖ ^ 2),
      sum_spin_ins k (fun s => ∑ i : Fin n, ∫ x : Fin (n + 1) → E3,
        (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2),
      sum_spin_ins k (fun s => ∑ i : Fin n, ∫ x : Fin (n + 1) → E3,
        -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ s x‖ ^ 2),
      sum_spin_ins k (fun s => ∑ i : Fin n, ∑ j : Fin n, ∫ x : Fin (n + 1) → E3,
        (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
          ‖ψ s x‖ ^ 2)] at hsum_a
    exact hsum_a
  have htot := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk k
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  have hint_kin_term : ∀ s (j : Fin (n + 1)),
      Integrable (fun x : Fin (n + 1) → E3 =>
        (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec d))‖ ^ 2) := fun s j =>
    (integrable_finsetSum _ fun d _ =>
      integrable_fderiv_norm_sq (hψ.1 s).1 (hψ.1 s).2 (Pi.single j (eVec d))).const_mul _
  have hint_nuc_term : ∀ s (j : Fin (n + 1)),
      Integrable (fun x : Fin (n + 1) → E3 => -((Z : ℝ) / dist (x j) 0) * ‖ψ s x‖ ^ 2) := fun s j =>
    ((integrable_inv_dist_zero_mul (hψ.1 s).1.continuous (hψ.1 s).2 j).const_mul (-(Z : ℝ))).congr
      (Filter.Eventually.of_forall fun x => by dsimp only; rw [div_eq_mul_inv]; ring)
  have hint_rep_term : ∀ s (p q : Fin (n + 1)),
      Integrable (fun x : Fin (n + 1) → E3 =>
        (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2) := fun s p q => by
    by_cases hpq : p < q
    · simp only [if_pos hpq, one_div]
      exact integrable_inv_dist_pair_mul (hψ.1 s).1.continuous (hψ.1 s).2 hpq.ne
    · simp only [if_neg hpq, zero_mul]; exact integrable_zero _ _ _
  have hkin_sum :
      (∑ k : Fin (n + 1), ∑ s : Fin (n + 1) → Fin 2, ∑ i : Fin n,
        ∫ x : Fin (n + 1) → E3, (1 / 2 : ℝ) * ∑ d : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2) =
      (n : ℝ) * kinetic ψ := by
    rw [Finset.sum_comm]
    have h1 : ∀ s : Fin (n + 1) → Fin 2,
        (∑ k : Fin (n + 1), ∑ i : Fin n, ∫ x : Fin (n + 1) → E3,
          (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single (k.succAbove i) (eVec d))‖ ^ 2) =
        (n : ℝ) * ∑ j : Fin (n + 1), ∫ x : Fin (n + 1) → E3,
          (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec d))‖ ^ 2 := fun s =>
      sum_succAbove_single fun j => ∫ x : Fin (n + 1) → E3,
        (1 / 2 : ℝ) * ∑ d : Fin 3, ‖fderiv ℝ (ψ s) x (Pi.single j (eVec d))‖ ^ 2
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    unfold kinetic
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_finsetSum _ fun j _ => hint_kin_term s j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [eVec, Finset.mul_sum]
  have hnuc_sum :
      (∑ k : Fin (n + 1), ∑ s : Fin (n + 1) → Fin 2, ∑ i : Fin n,
        ∫ x : Fin (n + 1) → E3, -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ s x‖ ^ 2) =
      (n : ℝ) * ∑ s : Fin (n + 1) → Fin 2, ∫ x : Fin (n + 1) → E3,
        ∑ j : Fin (n + 1), -((Z : ℝ) / dist (x j) 0) * ‖ψ s x‖ ^ 2 := by
    rw [Finset.sum_comm]
    have h1 : ∀ s : Fin (n + 1) → Fin 2,
        (∑ k : Fin (n + 1), ∑ i : Fin n, ∫ x : Fin (n + 1) → E3,
          -((Z : ℝ) / dist (x (k.succAbove i)) 0) * ‖ψ s x‖ ^ 2) =
        (n : ℝ) * ∑ j : Fin (n + 1), ∫ x : Fin (n + 1) → E3,
          -((Z : ℝ) / dist (x j) 0) * ‖ψ s x‖ ^ 2 := fun s =>
      sum_succAbove_single fun j => ∫ x : Fin (n + 1) → E3,
        -((Z : ℝ) / dist (x j) 0) * ‖ψ s x‖ ^ 2
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_finsetSum _ fun j _ => hint_nuc_term s j]
  have hrep_sum :
      (∑ k : Fin (n + 1), ∑ s : Fin (n + 1) → Fin 2, ∑ i : Fin n, ∑ j : Fin n,
        ∫ x : Fin (n + 1) → E3,
          (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
            ‖ψ s x‖ ^ 2) =
      (n : ℝ) * potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ -
      potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ := by
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin (n + 1) → Fin 2,
        (∑ k : Fin (n + 1), ∑ i : Fin n, ∑ j : Fin n,
          ∫ x : Fin (n + 1) → E3,
            (if k.succAbove i < k.succAbove j then 1 / dist (x (k.succAbove i)) (x (k.succAbove j)) else 0) *
              ‖ψ s x‖ ^ 2) =
        (n : ℝ) * (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          ∫ x : Fin (n + 1) → E3, (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2) -
        (∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          ∫ x : Fin (n + 1) → E3, (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2) := fun s =>
      sum_succAbove_double
        (fun p q => ∫ x : Fin (n + 1) → E3, (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2)
        (fun p => by simp)
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hrep_eq : (∑ s : Fin (n + 1) → Fin 2, ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
        ∫ x : Fin (n + 1) → E3, (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2) =
        potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ := by
      unfold potential
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs1 : ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
          ∫ x : Fin (n + 1) → E3, (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2 =
          ∫ x : Fin (n + 1) → E3, ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
            (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2 := by
        calc ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
              ∫ x : Fin (n + 1) → E3, (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2
            = ∑ p : Fin (n + 1), ∫ x : Fin (n + 1) → E3, ∑ q : Fin (n + 1),
                (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2 :=
              Finset.sum_congr rfl fun p _ => (integral_finsetSum _ fun q _ => hint_rep_term s p q).symm
          _ = ∫ x : Fin (n + 1) → E3, ∑ p : Fin (n + 1), ∑ q : Fin (n + 1),
                (if p < q then 1 / dist (x p) (x q) else 0) * ‖ψ s x‖ ^ 2 :=
              (integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint_rep_term s p q).symm
      rw [hs1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [coulomb, Finset.sum_mul]
    rw [hrep_eq]
  have hpot_split :
      (∑ s : Fin (n + 1) → Fin 2, ∫ x : Fin (n + 1) → E3,
        ∑ j : Fin (n + 1), -((Z : ℝ) / dist (x j) 0) * ‖ψ s x‖ ^ 2) +
      potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ =
      potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ := by
    unfold potential
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hint1 : Integrable (fun x : Fin (n + 1) → E3 =>
        ∑ j : Fin (n + 1), -((Z : ℝ) / dist (x j) 0) * ‖ψ s x‖ ^ 2) :=
      integrable_finsetSum _ fun j _ => hint_nuc_term s j
    have hint2 : Integrable (fun x : Fin (n + 1) → E3 =>
        coulomb (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) :=
      integrable_coulomb_mul hψ s 0
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [coulomb, add_mul, Finset.sum_mul]
  rw [hkin_sum, hnuc_sum, hrep_sum] at htot
  rw [← hpot_split]
  nlinarith [htot]

-- ============================================================
-- Section 5: Spatial Dilation
-- ============================================================

/-- Spatially dilated wave function `φ(s, x) = ψ(s, t • x)`. -/
def dilate {N : ℕ} (t : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) :
    (Fin N → Fin 2) → (Fin N → E3) → ℂ :=
  fun s x => ψ s (t • x)

lemma admissible_dilate {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : Admissible ψ) {t : ℝ} (ht : 0 < t) : Admissible (dilate t ψ) := by
  constructor
  · intro s
    constructor
    · exact (hψ.1 s).1.comp (contDiff_id.const_smul t)
    · exact (hψ.1 s).2.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne')
  · intro σ s x
    exact hψ.2 σ s (t • x)

lemma normSq_dilate {N : ℕ} (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ) (t : ℝ) :
    normSq (dilate t ψ) =
      |(t ^ Module.finrank ℝ (Fin N → E3))⁻¹| * normSq ψ := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simpa [dilate, smul_eq_mul] using Measure.integral_comp_smul (volume : Measure (Fin N → E3))
    (fun x => ‖ψ s x‖ ^ 2) t

lemma kinetic_dilate {N : ℕ} {ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ}
    (hψ : Admissible ψ) {t : ℝ} (ht : 0 < t) :
    kinetic (dilate t ψ) =
      t ^ 2 * (|(t ^ Module.finrank ℝ (Fin N → E3))⁻¹| * kinetic ψ) := by
  unfold kinetic
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfd : ∀ (x : Fin N → E3) (v : Fin N → E3),
      ‖fderiv ℝ (dilate t ψ s) x v‖ ^ 2 = t ^ 2 * ‖fderiv ℝ (ψ s) (t • x) v‖ ^ 2 := by
    intro x v
    have hsmul : HasFDerivAt (fun y : Fin N → E3 => t • y)
        (t • ContinuousLinearMap.id ℝ (Fin N → E3)) x := (hasFDerivAt_id x).const_smul t
    have hcomp := ((hψ.1 s).1.differentiable one_ne_zero (t • x)).hasFDerivAt.comp x hsmul
    have hf : fderiv ℝ (dilate t ψ s) x =
        (fderiv ℝ (ψ s) (t • x)).comp (t • ContinuousLinearMap.id ℝ (Fin N → E3)) := hcomp.fderiv
    rw [hf, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow]
  have hint_eq : (fun x : Fin N → E3 => (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
      ‖fderiv ℝ (dilate t ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) =
      fun x => t ^ 2 * ((1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ s) (t • x) (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) := by
    ext x
    simp_rw [hfd, ← Finset.mul_sum]
    ring
  rw [hint_eq, integral_const_mul]
  congr 1
  simpa [smul_eq_mul] using Measure.integral_comp_smul (volume : Measure (Fin N → E3))
    (fun x => (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3,
      ‖fderiv ℝ (ψ s) x (Pi.single i (EuclideanSpace.single a (1 : ℝ)))‖ ^ 2) t

lemma coulomb_scale {N : ℕ} (c : ℝ) {t : ℝ} (ht : 0 < t) (x : Fin N → E3) :
    coulomb (fun _ : Fin 1 => c) (fun _ => 0) x =
      t * coulomb (fun _ : Fin 1 => c) (fun _ => 0) (t • x) := by
  simp only [coulomb, Fin.sum_univ_one, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hd : dist (t • x i) 0 = t * dist (x i) 0 := by
      simp [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    simp only [Pi.smul_apply, hd]
    by_cases h0 : dist (x i) 0 = 0
    · simp [h0]
    · field_simp [ht.ne', h0]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hd : dist (t • x i) (t • x j) = t * dist (x i) (x j) := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
      simp only [Pi.smul_apply, hd]
      by_cases h0 : dist (x i) (x j) = 0
      · simp [h0]
      · field_simp [ht.ne', h0]
    · ring

lemma potential_dilate {N : ℕ} (c : ℝ) (ψ : (Fin N → Fin 2) → (Fin N → E3) → ℂ)
    {t : ℝ} (ht : 0 < t) :
    potential (fun _ : Fin 1 => c) (fun _ => 0) (dilate t ψ) =
      t * (|(t ^ Module.finrank ℝ (Fin N → E3))⁻¹| *
        potential (fun _ : Fin 1 => c) (fun _ => 0) ψ) := by
  unfold potential
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq : (fun x : Fin N → E3 =>
      coulomb (fun _ : Fin 1 => c) (fun _ => 0) x * ‖dilate t ψ s x‖ ^ 2) =
      fun x => t * (coulomb (fun _ : Fin 1 => c) (fun _ => 0) (t • x) * ‖ψ s (t • x)‖ ^ 2) := by
    ext x; dsimp [dilate]; rw [coulomb_scale c ht x, mul_assoc]
  rw [heq, integral_const_mul]
  congr 1
  simpa [smul_eq_mul] using Measure.integral_comp_smul (volume : Measure (Fin N → E3))
    (fun x => coulomb (fun _ : Fin 1 => c) (fun _ => 0) x * ‖ψ s x‖ ^ 2) t

-- ============================================================
-- Section 6: Final Proof of H3
-- ============================================================

theorem prove_H3 : OMA.R_atoms_bind_at_most_one_extra_electron_R2.H3 := by
  intro Z N hZ hN A T V B ψ hψ t ht
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub]
  rcases hψ with ⟨hψ_adm, hψ_ne⟩
  have hnorm_nonneg : 0 ≤ normSq ψ :=
    Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _
  have hnorm_pos : 0 < normSq ψ := lt_of_le_of_ne hnorm_nonneg (Ne.symm hψ_ne)
  let J : ℝ := |(t ^ Module.finrank ℝ (Fin (n + 1) → E3))⁻¹|
  have hJ_pos : 0 < J := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ht.ne'))
  have hφ_adm : Admissible (dilate t ψ) := admissible_dilate hψ_adm ht
  have hmain := slice_ineq_one hZ hφ_adm
  rw [normSq_dilate ψ t, kinetic_dilate hψ_adm ht,
    potential_dilate (Z : ℝ) ψ ht, potential_dilate 0 ψ ht] at hmain
  have hJn_pos : 0 < J * normSq ψ := mul_pos hJ_pos hnorm_pos
  have hdiv : ((n + 1 : ℕ) : ℝ) * atomEnergy n Z ≤
      ((n : ℝ) * (t ^ 2 * (J * kinetic ψ) + t * (J * potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ)) -
        t * (J * potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ)) / (J * normSq ψ) :=
    (le_div_iff₀ hJn_pos).mpr (by dsimp only [J]; linarith)
  have hrhs : ((n : ℝ) * (t ^ 2 * (J * kinetic ψ) +
        t * (J * potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ)) -
        t * (J * potential (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) ψ)) / (J * normSq ψ) =
      (n : ℝ) * (t ^ 2 * T ψ + t * V ψ) - t * B ψ := by
    dsimp only [T, V, B]
    field_simp [hJ_pos.ne', hnorm_pos.ne']
  rw [hrhs] at hdiv
  exact hdiv

end AtomsBindR2H3

theorem OMA.solution : OMA.R_atoms_bind_at_most_one_extra_electron_R2.H3 :=
  AtomsBindR2H3.prove_H3
