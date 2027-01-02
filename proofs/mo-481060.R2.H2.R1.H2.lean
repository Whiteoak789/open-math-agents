import OMAReductions.R_mo_481060_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_481060_R2_H2_R1_H2

open OMA.S_mo_481060 OMA.R_mo_481060_R2_H2_R1 MeasureTheory Set Topology Filter
open scoped ENNReal Topology BigOperators Real Classical

noncomputable section

/-- Real inner product on `ℂ`. -/
def cdot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

/-- 2D cross product on `ℂ`. -/
def ccross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma cdot_comm (z w : ℂ) : cdot z w = cdot w z := by simp only [cdot]; ring
lemma cdot_self (z : ℂ) : cdot z z = ‖z‖ ^ 2 := by
  simp only [cdot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
lemma cdot_add_left (z₁ z₂ w : ℂ) : cdot (z₁ + z₂) w = cdot z₁ w + cdot z₂ w := by
  simp only [cdot, Complex.add_re, Complex.add_im]; ring
lemma cdot_sub_left (z₁ z₂ w : ℂ) : cdot (z₁ - z₂) w = cdot z₁ w - cdot z₂ w := by
  simp only [cdot, Complex.sub_re, Complex.sub_im]; ring
lemma cdot_smul_left (t : ℝ) (z w : ℂ) : cdot ((t : ℂ) * z) w = t * cdot z w := by
  simp only [cdot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
lemma cdot_smul_right (t : ℝ) (z w : ℂ) : cdot z ((t : ℂ) * w) = t * cdot z w := by
  rw [cdot_comm, cdot_smul_left, cdot_comm]
lemma ccross_anti (z w : ℂ) : ccross w z = - ccross z w := by simp only [ccross]; ring
lemma cdot_le_norm_mul_norm (z w : ℂ) : cdot z w ≤ ‖z‖ * ‖w‖ := by
  have h1 : (cdot z w) ^ 2 ≤ ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← cdot_self z, ← cdot_self w]; simp only [cdot]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have h2 : 0 ≤ ‖z‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖z‖ * ‖w‖ - cdot z w)]

lemma continuous_cdot : Continuous (fun p : ℂ × ℂ => cdot p.1 p.2) := by
  unfold cdot; fun_prop

lemma continuous_ccross : Continuous (fun p : ℂ × ℂ => ccross p.1 p.2) := by
  unfold ccross; fun_prop

/-- Intersection of the two lines `cdot z w₁ = r₁` and `cdot z w₂ = r₂`. -/
def lineInter (w₁ : ℂ) (r₁ : ℝ) (w₂ : ℂ) (r₂ : ℝ) : ℂ :=
  ⟨(r₁ * w₂.im - w₁.im * r₂) / ccross w₁ w₂, (w₁.re * r₂ - r₁ * w₂.re) / ccross w₁ w₂⟩

lemma cdot_lineInter_left {w₁ w₂ : ℂ} {r₁ r₂ : ℝ} (h : ccross w₁ w₂ ≠ 0) :
    cdot (lineInter w₁ r₁ w₂ r₂) w₁ = r₁ := by
  simp only [cdot, lineInter, ccross] at h ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring

lemma cdot_lineInter_right {w₁ w₂ : ℂ} {r₁ r₂ : ℝ} (h : ccross w₁ w₂ ≠ 0) :
    cdot (lineInter w₁ r₁ w₂ r₂) w₂ = r₂ := by
  simp only [cdot, lineInter, ccross] at h ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]; ring

lemma eq_lineInter_of_cdot {z w₁ w₂ : ℂ} {r₁ r₂ : ℝ} (h : ccross w₁ w₂ ≠ 0)
    (h1 : cdot z w₁ = r₁) (h2 : cdot z w₂ = r₂) :
    z = lineInter w₁ r₁ w₂ r₂ := by
  apply Complex.ext
  · simp only [lineInter, ccross] at h ⊢
    simp only [cdot] at h1 h2
    rw [eq_div_iff h]; linear_combination w₂.im * h1 - w₁.im * h2
  · simp only [lineInter, ccross] at h ⊢
    simp only [cdot] at h1 h2
    rw [eq_div_iff h]; linear_combination w₁.re * h2 - w₂.re * h1

lemma lineInter_symm (w₁ : ℂ) (r₁ : ℝ) (w₂ : ℂ) (r₂ : ℝ) :
    lineInter w₂ r₂ w₁ r₁ = lineInter w₁ r₁ w₂ r₂ := by
  apply Complex.ext <;> simp only [lineInter, ccross] <;>
  · by_cases h : w₁.re * w₂.im - w₁.im * w₂.re = 0
    · have h' : w₂.re * w₁.im - w₂.im * w₁.re = 0 := by linarith
      simp [h, h']
    · have h' : w₂.re * w₁.im - w₂.im * w₁.re ≠ 0 := by intro he; apply h; linarith
      rw [div_eq_div_iff h' h]; ring

lemma norm_sq_lineInter_unit {w₁ w₂ : ℂ} {r₁ r₂ : ℝ}
    (h1 : ‖w₁‖ = 1) (h2 : ‖w₂‖ = 1) (hc : ccross w₁ w₂ ≠ 0) :
    ‖lineInter w₁ r₁ w₂ r₂‖ ^ 2 =
      (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * cdot w₁ w₂) / (ccross w₁ w₂) ^ 2 := by
  have hw1 : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
    have := cdot_self w₁; rw [h1] at this; simp only [cdot] at this; linarith
  have hw2 : w₂.re ^ 2 + w₂.im ^ 2 = 1 := by
    have := cdot_self w₂; rw [h2] at this; simp only [cdot] at this; linarith
  rw [← cdot_self]
  simp only [cdot, lineInter, ccross] at hc ⊢
  rw [← sq, ← sq, div_pow, div_pow, ← add_div]
  congr 1; nlinarith [hw1, hw2]

lemma norm_pt (θ : Angle) : ‖pt θ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (AddCircle.toCircle θ).2

def foot (a b : Angle) : ℂ := (pt a + pt b) / 2
def footOf {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n) : ℂ := foot (c i).1 (c i).2

lemma cdot_pt_foot_left (a b : Angle) : cdot (pt a) (foot a b) = ‖foot a b‖ ^ 2 := by
  have ha : ‖pt a‖ ^ 2 = 1 := by rw [norm_pt]; ring
  have hb : ‖pt b‖ ^ 2 = 1 := by rw [norm_pt]; ring
  rw [← cdot_self (pt a)] at ha; rw [← cdot_self (pt b)] at hb; rw [← cdot_self (foot a b)]
  simp only [foot, cdot, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im] at ha hb ⊢
  nlinarith

lemma cdot_pt_foot_right (a b : Angle) : cdot (pt b) (foot a b) = ‖foot a b‖ ^ 2 := by
  have h := cdot_pt_foot_left b a
  have hf : foot b a = foot a b := by simp [foot, add_comm]
  rwa [hf] at h

lemma chord_eq_disk_inter_line {a b : Angle} (hab : pt a ≠ pt b) (hm : foot a b ≠ 0) :
    chord a b = {z ∈ disk | cdot z (foot a b) = ‖foot a b‖ ^ 2} := by
  ext z
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨(convex_closedBall (0 : ℂ) 1) (by simp [disk, norm_pt])
      (by simp [disk, norm_pt]) hs ht hst, ?_⟩
    simp only [Complex.real_smul]
    rw [cdot_add_left, cdot_smul_left, cdot_smul_left, cdot_pt_foot_left, cdot_pt_foot_right]
    nlinarith
  · rintro ⟨hzd, hzc⟩
    set m := foot a b
    set d := (pt b - pt a) / 2
    have hdm : cdot d m = 0 := by
      have ha : ‖pt a‖ ^ 2 = 1 := by rw [norm_pt]; ring
      have hb : ‖pt b‖ ^ 2 = 1 := by rw [norm_pt]; ring
      rw [← cdot_self] at ha hb
      simp only [d, m, foot, cdot, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at ha hb ⊢
      nlinarith
    have hd_norm : ‖d‖ ^ 2 = 1 - ‖m‖ ^ 2 := by
      have ha : ‖pt a‖ ^ 2 = 1 := by rw [norm_pt]; ring
      have hb : ‖pt b‖ ^ 2 = 1 := by rw [norm_pt]; ring
      rw [← cdot_self] at ha hb; rw [← cdot_self d, ← cdot_self m]
      simp only [d, m, foot, cdot, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at ha hb ⊢
      nlinarith
    have hd_ne : d ≠ 0 := by
      intro h0; apply hab
      have : pt b - pt a = 0 := by linear_combination 2 * h0
      exact (sub_eq_zero.mp this).symm
    have hd_pos : 0 < ‖d‖ ^ 2 := by positivity
    set w := z - m
    have hwm : cdot w m = 0 := by rw [cdot_sub_left, hzc, cdot_self, sub_self]
    set s := cdot w d / ‖d‖ ^ 2
    have hw_eq : w = (s : ℂ) * d := by
      have hm_pos : 0 < m.re ^ 2 + m.im ^ 2 := by
        have h1 : 0 < ‖m‖ ^ 2 := by have := norm_pos_iff.mpr hm; positivity
        rw [← cdot_self, cdot] at h1; linarith
      have hcross : ccross w d = 0 := by
        simp only [cdot, ccross] at hdm hwm ⊢
        have h3 : (m.re ^ 2 + m.im ^ 2) * (w.re * d.im - w.im * d.re) = 0 := by
          linear_combination (m.re * d.im - m.im * d.re) * hwm - (m.re * w.im - m.im * w.re) * hdm
        exact (mul_eq_zero.mp h3).resolve_left hm_pos.ne'
      have hd2 : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by rw [← cdot_self]; simp [cdot]; ring
      apply Complex.ext
      · simp only [s, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']
        simp only [cdot, ccross] at hcross ⊢
        linear_combination -w.re * hd2 + d.im * hcross
      · simp only [s, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [div_mul_eq_mul_div, eq_div_iff hd_pos.ne']
        simp only [cdot, ccross] at hcross ⊢
        linear_combination -w.im * hd2 - d.re * hcross
    have hz_norm : ‖z‖ ^ 2 ≤ 1 := by
      have : ‖z‖ ≤ 1 := by simpa [disk] using hzd
      nlinarith [norm_nonneg z]
    have hs_sq : s ^ 2 ≤ 1 := by
      have hzw : ‖z‖ ^ 2 = ‖m‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [← cdot_self z, ← cdot_self m, ← cdot_self w]
        have hzm : z = m + w := by simp [w]
        rw [hzm]; simp only [cdot, Complex.add_re, Complex.add_im] at hwm ⊢; nlinarith
      have hwn : ‖w‖ ^ 2 = s ^ 2 * ‖d‖ ^ 2 := by
        rw [hw_eq, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith
    refine ⟨(1 - s) / 2, (1 + s) / 2, by nlinarith, by nlinarith, by ring, ?_⟩
    simp only [Complex.real_smul]
    have : z = m + (s : ℂ) * d := by rw [← hw_eq]; ring
    rw [this]; simp only [m, d, foot]; push_cast; ring

def centralCell {n : ℕ} (c : Fin n → Angle × Angle) : Set ℂ :=
  disk ∩ ⋂ i : Fin n, {z : ℂ | cdot z (footOf c i) < ‖footOf c i‖ ^ 2}

def centralPoly {n : ℕ} (c : Fin n → Angle × Angle) : Set ℂ :=
  ⋂ i : Fin n, {z : ℂ | cdot z (footOf c i) ≤ ‖footOf c i‖ ^ 2}

lemma zero_mem_centralCell {n : ℕ} {c : Fin n → Angle × Angle}
    (hm : ∀ i, footOf c i ≠ 0) : (0 : ℂ) ∈ centralCell c := by
  refine ⟨by simp [disk], mem_iInter.mpr fun i => ?_⟩
  simp only [mem_setOf_eq, cdot, Complex.zero_re, Complex.zero_im, zero_mul, add_zero]
  have : 0 < ‖footOf c i‖ := norm_pos_iff.mpr (hm i)
  positivity

lemma convex_centralCell {n : ℕ} (c : Fin n → Angle × Angle) :
    Convex ℝ (centralCell c) := by
  refine (convex_closedBall (0 : ℂ) 1).inter (convex_iInter fun i => ?_)
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq, Complex.real_smul] at hx hy ⊢
  rw [cdot_add_left, cdot_smul_left, cdot_smul_left]
  rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith

lemma connectedComponentIn_zero_eq_centralCell {n : ℕ} {c : Fin n → Angle × Angle}
    (hab : ∀ i, pt (c i).1 ≠ pt (c i).2) (hm : ∀ i, footOf c i ≠ 0) :
    connectedComponentIn (region c) (0 : ℂ) = centralCell c := by
  have hsub : centralCell c ⊆ region c := by
    rintro z ⟨hzd, hzi⟩
    refine ⟨hzd, ?_⟩
    simp only [chordUnion, mem_iUnion, not_exists]
    intro i hzc
    rw [chord_eq_disk_inter_line (hab i) (hm i)] at hzc
    have hlt := mem_iInter.mp hzi i
    simp only [mem_setOf_eq, footOf] at hlt hzc
    linarith [hzc.2]
  have h0 : (0 : ℂ) ∈ centralCell c := zero_mem_centralCell hm
  apply Subset.antisymm
  · have hopen : IsOpen (⋂ i : Fin n, {z : ℂ | cdot z (footOf c i) < ‖footOf c i‖ ^ 2}) :=
      isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_cdot.comp (continuous_id.prodMk continuous_const)) continuous_const
    have hcomp_open : IsOpen (⋃ i : Fin n, {z : ℂ | ‖footOf c i‖ ^ 2 < cdot z (footOf c i)}) :=
      isOpen_iUnion fun i =>
        isOpen_lt continuous_const (continuous_cdot.comp (continuous_id.prodMk continuous_const))
    have hcov : connectedComponentIn (region c) (0 : ℂ) ⊆
        (⋂ i : Fin n, {z : ℂ | cdot z (footOf c i) < ‖footOf c i‖ ^ 2}) ∪
        (⋃ i : Fin n, {z : ℂ | ‖footOf c i‖ ^ 2 < cdot z (footOf c i)}) := by
      intro z hz
      have hzr : z ∈ region c := connectedComponentIn_subset _ _ hz
      by_cases hall : ∀ i : Fin n, cdot z (footOf c i) < ‖footOf c i‖ ^ 2
      · exact Or.inl (mem_iInter.mpr hall)
      · push_neg at hall; rcases hall with ⟨i, hi⟩
        refine Or.inr (mem_iUnion.mpr ⟨i, ?_⟩)
        have hnot : z ∉ chordOf c i := fun hc => hzr.2 (mem_iUnion.mpr ⟨i, hc⟩)
        rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at hnot
        exact lt_of_le_of_ne hi (fun heq => hnot ⟨hzr.1, heq.symm⟩)
    have hdisj : Disjoint
        (⋂ i : Fin n, {z : ℂ | cdot z (footOf c i) < ‖footOf c i‖ ^ 2})
        (⋃ i : Fin n, {z : ℂ | ‖footOf c i‖ ^ 2 < cdot z (footOf c i)}) := by
      rw [Set.disjoint_left]; intro z h1 h2
      rcases mem_iUnion.mp h2 with ⟨i, hi⟩
      have h1i := mem_iInter.mp h1 i; simp only [mem_setOf_eq] at h1i hi; linarith
    have hne1 : (connectedComponentIn (region c) (0 : ℂ) ∩
        ⋂ i : Fin n, {z : ℂ | cdot z (footOf c i) < ‖footOf c i‖ ^ 2}).Nonempty :=
      ⟨0, mem_connectedComponentIn (hsub h0), h0.2⟩
    intro z hz
    refine ⟨(connectedComponentIn_subset _ _ hz).1, ?_⟩
    rcases hcov hz with h1 | h2
    · exact h1
    · exfalso
      rcases isPreconnected_connectedComponentIn _ _ hopen hcomp_open hcov hne1 ⟨z, hz, h2⟩ with
        ⟨w, _, hw1, hw2⟩
      exact Set.disjoint_left.mp hdisj hw1 hw2
  · exact (convex_centralCell c).isPreconnected.subset_connectedComponentIn h0 hsub

lemma closure_centralCell {n : ℕ} {c : Fin n → Angle × Angle}
    (hm : ∀ i, footOf c i ≠ 0) :
    closure (centralCell c) = disk ∩ centralPoly c := by
  apply Subset.antisymm
  · refine closure_minimal (fun z ⟨hzd, hzi⟩ =>
      ⟨hzd, mem_iInter.mpr fun i =>
        show cdot z (footOf c i) ≤ ‖footOf c i‖ ^ 2 from le_of_lt (mem_iInter.mp hzi i)⟩) ?_
    exact Metric.isClosed_closedBall.inter (isClosed_iInter fun i =>
      isClosed_le (continuous_cdot.comp (continuous_id.prodMk continuous_const)) continuous_const)
  · rintro z ⟨hzd, hzp⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hz0 : z = 0
    · exact ⟨0, zero_mem_centralCell hm, by simp [hz0, hε]⟩
    · set δ := min (1 / 2 : ℝ) (ε / (2 * ‖z‖))
      have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set t : ℝ := 1 - δ
      have ht0 : 0 ≤ t := by linarith
      refine ⟨(t : ℂ) * z, ⟨?_, mem_iInter.mpr fun i => ?_⟩, ?_⟩
      · simp only [disk, Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht0] at hzd ⊢
        nlinarith [norm_nonneg z]
      · simp only [mem_setOf_eq]; rw [cdot_smul_left]
        have hi := mem_iInter.mp hzp i; simp only [mem_setOf_eq] at hi
        have hpos : 0 < ‖footOf c i‖ ^ 2 := by have := norm_pos_iff.mpr (hm i); positivity
        nlinarith
      · rw [dist_eq_norm]
        have hsub : z - (t : ℂ) * z = (δ : ℂ) * z := by simp [t]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδpos.le]
        have hδle : δ ≤ ε / (2 * ‖z‖) := min_le_right _ _
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have : δ * ‖z‖ ≤ ε / 2 := by
          calc δ * ‖z‖ ≤ (ε / (2 * ‖z‖)) * ‖z‖ := by nlinarith
          _ = ε / 2 := by field_simp [hzn.ne']
        linarith

lemma isInner_iff_centralPoly_subset_ball {n : ℕ} {c : Fin n → Angle × Angle}
    (hm : ∀ i, footOf c i ≠ 0) :
    Disjoint (closure (centralCell c)) (Metric.sphere (0 : ℂ) 1) ↔
      centralPoly c ⊆ Metric.ball (0 : ℂ) 1 := by
  rw [closure_centralCell hm, Set.disjoint_left]
  constructor
  · intro h z hz
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge; push_neg at hge
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hge
    set z' : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hz'norm : ‖z'‖ = 1 := by simp [z', norm_mul, inv_mul_cancel₀ hzpos.ne']
    have hz'mem : z' ∈ disk ∩ centralPoly c := by
      refine ⟨by simp [disk, hz'norm], mem_iInter.mpr fun i => ?_⟩
      simp only [mem_setOf_eq, z']; rw [cdot_smul_left]
      have hi := mem_iInter.mp hz i; simp only [mem_setOf_eq] at hi
      have hinv_le : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      have hinv_pos : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr hzpos.le
      nlinarith [sq_nonneg ‖footOf c i‖]
    exact h hz'mem (by simp [Metric.mem_sphere, hz'norm])
  · intro h z ⟨_, hzp⟩ hzs
    have hlt := h hzp
    simp only [Metric.mem_ball, Metric.mem_sphere, dist_zero_right] at hlt hzs
    linarith

/-- General-position condition on a configuration of `n` chords. -/
def IsGood {n : ℕ} (c : Fin n → Angle × Angle) : Prop :=
  (∀ i, pt (c i).1 ≠ pt (c i).2) ∧
  (∀ i, footOf c i ≠ 0) ∧
  (∀ i j, i ≠ j → ccross (footOf c i) (footOf c j) ≠ 0) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    cdot (lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c j) (‖footOf c j‖ ^ 2))
      (footOf c k) ≠ ‖footOf c k‖ ^ 2)

/-- Vertex pair predicate for a good configuration. -/
def IsVertexPair {n : ℕ} (c : Fin n → Angle × Angle) (i k : Fin n) : Prop :=
  i ≠ k ∧
  let z := lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c k) (‖footOf c k‖ ^ 2)
  ‖z‖ < 1 ∧ ∀ j : Fin n, j ≠ i → j ≠ k → cdot z (footOf c j) < ‖footOf c j‖ ^ 2

/-- Strict interior characterization of `supportsEdge` for the central cell. -/
lemma supportsEdge_centralCell_iff {n : ℕ} {c : Fin n → Angle × Angle} (hg : IsGood c)
    (i : Fin n) :
    supportsEdge c i (centralCell c) ↔
      ∃ z : ℂ, ‖z‖ < 1 ∧ cdot z (footOf c i) = ‖footOf c i‖ ^ 2 ∧
        ∀ j : Fin n, j ≠ i → cdot z (footOf c j) < ‖footOf c j‖ ^ 2 := by
  rcases hg with ⟨hab, hm, hcc, _⟩
  constructor
  · rintro ⟨x, y, hxy, hseg⟩
    -- For each `j ≠ i`, the affine function `t ↦ cdot ((1-t)x + ty) m_j - ‖m_j‖^2` has at most one root
    have hseg_in : ∀ t ∈ Ioo (0 : ℝ) 1,
        (1 - t) • x + t • y ∈ chordOf c i ∩ closure (centralCell c) :=
      fun t ht => hseg ⟨1 - t, t, by linarith [ht.2], ht.1.le, by ring, rfl⟩
    have hnorm_lt : ∀ t ∈ Ioo (0 : ℝ) 1, ‖(1 - t) • x + t • y‖ < 1 := by
      intro t ht
      have hx : x ∈ disk := by
        have h1 := (hseg (left_mem_segment ℝ x y)).1
        rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at h1; exact h1.1
      have hy : y ∈ disk := by
        have h1 := (hseg (right_mem_segment ℝ x y)).1
        rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at h1; exact h1.1
      have hx1 : ‖x‖ ^ 2 ≤ 1 := by
        have : ‖x‖ ≤ 1 := by simpa [disk] using hx
        nlinarith [norm_nonneg x]
      have hy1 : ‖y‖ ^ 2 ≤ 1 := by
        have : ‖y‖ ≤ 1 := by simpa [disk] using hy
        nlinarith [norm_nonneg y]
      have hdiff_pos : 0 < ‖x - y‖ ^ 2 := by
        have : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        positivity
      have hsq : ‖(1 - t) • x + t • y‖ ^ 2 =
          (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (1 - t) * t * ‖x - y‖ ^ 2 := by
        rw [← cdot_self, ← cdot_self x, ← cdot_self y, ← cdot_self (x - y)]
        simp only [Complex.real_smul, cdot, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hlt1 : ‖(1 - t) • x + t • y‖ ^ 2 < 1 := by
        have h0 : 0 ≤ 1 - t := by linarith [ht.2]
        have h1 : 0 ≤ t := ht.1.le
        have hprod : 0 < (1 - t) * t := mul_pos (by linarith [ht.2]) ht.1
        nlinarith
      nlinarith [norm_nonneg ((1 - t) • x + t • y)]
    have hnot_const : ∀ j : Fin n, j ≠ i →
        ∃ t₀ : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ t₀ →
          cdot ((1 - t) • x + t • y) (footOf c j) < ‖footOf c j‖ ^ 2 := by
      intro j hji
      have hle : ∀ t ∈ Icc (0 : ℝ) 1,
          cdot ((1 - t) • x + t • y) (footOf c j) ≤ ‖footOf c j‖ ^ 2 := by
        intro t ht
        have hmem := hseg ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
        rw [closure_centralCell hm] at hmem
        exact mem_iInter.mp hmem.2.2 j
      set fx := cdot x (footOf c j) - ‖footOf c j‖ ^ 2
      set fy := cdot y (footOf c j) - ‖footOf c j‖ ^ 2
      have hfx : fx ≤ 0 := by simpa [fx] using hle 0 ⟨le_rfl, zero_le_one⟩
      have hfy : fy ≤ 0 := by simpa [fy] using hle 1 ⟨zero_le_one, le_rfl⟩
      have hlin : ∀ t : ℝ, cdot ((1 - t) • x + t • y) (footOf c j) - ‖footOf c j‖ ^ 2 =
          (1 - t) * fx + t * fy := by
        intro t; simp only [Complex.real_smul, fx, fy]
        rw [cdot_add_left, cdot_smul_left, cdot_smul_left]; ring
      by_cases hboth : fx = 0 ∧ fy = 0
      · exfalso
        have hxi : cdot x (footOf c i) = ‖footOf c i‖ ^ 2 := by
          have h1 := (hseg (left_mem_segment ℝ x y)).1
          rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at h1; exact h1.2
        have hyi : cdot y (footOf c i) = ‖footOf c i‖ ^ 2 := by
          have h1 := (hseg (right_mem_segment ℝ x y)).1
          rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at h1; exact h1.2
        have hxj : cdot x (footOf c j) = ‖footOf c j‖ ^ 2 := by linarith [hboth.1]
        have hyj : cdot y (footOf c j) = ‖footOf c j‖ ^ 2 := by linarith [hboth.2]
        have hx_eq := eq_lineInter_of_cdot (hcc i j hji.symm) hxi hxj
        have hy_eq := eq_lineInter_of_cdot (hcc i j hji.symm) hyi hyj
        exact hxy (hx_eq.trans hy_eq.symm)
      · refine ⟨0, fun t ht _ => ?_⟩
        have hlt : (1 - t) * fx + t * fy < 0 := by
          rcases not_and_or.mp hboth with hfxne | hfyne
          · have : fx < 0 := lt_of_le_of_ne hfx hfxne
            nlinarith [ht.1, ht.2]
          · have : fy < 0 := lt_of_le_of_ne hfy hfyne
            nlinarith [ht.1, ht.2]
        linarith [hlin t]
    -- Wait: in fact `t = 1/2` works for ALL `j ≠ i` simultaneously!
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y, ?_, ?_, fun j hji => ?_⟩
    · have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have heq : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by norm_num
      rw [← heq]; exact hnorm_lt (1 / 2) h12
    · have hmem := hseg_in (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at hmem
      have heq : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by norm_num
      rw [← heq]; exact hmem.1.2
    · rcases hnot_const j hji with ⟨t₀, ht₀⟩
      have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      -- Note: our `t₀` was `0`, which is `≠ 1/2`!
      -- Wait: let's prove directly with `t = 1/2` without `t₀`!
      have hle : ∀ t ∈ Icc (0 : ℝ) 1,
          cdot ((1 - t) • x + t • y) (footOf c j) ≤ ‖footOf c j‖ ^ 2 := by
        intro t ht
        have hmem := hseg ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩
        rw [closure_centralCell hm] at hmem
        exact mem_iInter.mp hmem.2.2 j
      have hxle : cdot x (footOf c j) ≤ ‖footOf c j‖ ^ 2 := by
        simpa using hle 0 ⟨le_rfl, zero_le_one⟩
      have hyle : cdot y (footOf c j) ≤ ‖footOf c j‖ ^ 2 := by
        simpa using hle 1 ⟨zero_le_one, le_rfl⟩
      have hmid : cdot ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) (footOf c j) =
          (cdot x (footOf c j) + cdot y (footOf c j)) / 2 := by
        simp only [Complex.real_smul]; rw [cdot_add_left, cdot_smul_left, cdot_smul_left]; ring
      rw [hmid]
      by_contra hge
      push_neg at hge
      have hxj : cdot x (footOf c j) = ‖footOf c j‖ ^ 2 := by linarith
      have hyj : cdot y (footOf c j) = ‖footOf c j‖ ^ 2 := by linarith
      have hxi : cdot x (footOf c i) = ‖footOf c i‖ ^ 2 := by
        have h1 := (hseg (left_mem_segment ℝ x y)).1
        rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at h1; exact h1.2
      have hyi : cdot y (footOf c i) = ‖footOf c i‖ ^ 2 := by
        have h1 := (hseg (right_mem_segment ℝ x y)).1
        rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)] at h1; exact h1.2
      exact hxy ((eq_lineInter_of_cdot (hcc i j hji.symm) hxi hxj).trans
        (eq_lineInter_of_cdot (hcc i j hji.symm) hyi hyj).symm)
  · rintro ⟨z, hz1, hzi, hzj⟩
    -- Take direction `d = I * footOf c i` (orthogonal to `footOf c i`)
    set d : ℂ := Complex.I * footOf c i
    have hd_ne : d ≠ 0 := mul_ne_zero Complex.I_ne_zero (hm i)
    have hdm : cdot d (footOf c i) = 0 := by
      simp only [d, cdot, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
    have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩
        ⋂ j ∈ (Finset.univ.erase i), {w : ℂ | cdot w (footOf c j) < ‖footOf c j‖ ^ 2}) := by
      refine Metric.isOpen_ball.inter (isOpen_biInter_finset fun j _ => ?_)
      exact isOpen_lt (continuous_cdot.comp (continuous_id.prodMk continuous_const)) continuous_const
    have hz_in : z ∈ Metric.ball (0 : ℂ) 1 ∩
        ⋂ j ∈ (Finset.univ.erase i), {w : ℂ | cdot w (footOf c j) < ‖footOf c j‖ ^ 2} := by
      refine ⟨by simpa [Metric.mem_ball] using hz1, mem_iInter₂.mpr fun j hj => ?_⟩
      exact hzj j (Finset.ne_of_mem_erase hj)
    rcases Metric.isOpen_iff.mp hopen z hz_in with ⟨ε, hε, hball⟩
    set δ : ℝ := ε / (2 * ‖d‖)
    have hδpos : 0 < δ := div_pos hε (by have := norm_pos_iff.mpr hd_ne; positivity)
    refine ⟨z, z + (δ : ℂ) * d, ?_, ?_⟩
    · intro heq
      have : (δ : ℂ) * d = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hδpos.ne' (Complex.ofReal_eq_zero.mp h1)
      · exact hd_ne h2
    · rintro w ⟨s, t, hs, ht, hst, rfl⟩
      have hw_eq : s • z + t • (z + (δ : ℂ) * d) = z + ((t * δ : ℝ) : ℂ) * d := by
        have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
        simp only [Complex.real_smul]; push_cast; linear_combination hstC * z
      rw [hw_eq]
      have hdist : dist (z + ((t * δ : ℝ) : ℂ) * d) z < ε := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg ht hδpos.le)]
        have ht1 : t ≤ 1 := by linarith
        have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        calc t * δ * ‖d‖ ≤ 1 * δ * ‖d‖ := by nlinarith [mul_nonneg hδpos.le hdn.le]
          _ = ε / 2 := by simp only [δ]; field_simp [hdn.ne']
          _ < ε := by linarith
      have hw_open := hball hdist
      have hwi : cdot (z + ((t * δ : ℝ) : ℂ) * d) (footOf c i) = ‖footOf c i‖ ^ 2 := by
        rw [cdot_add_left, cdot_smul_left, hdm, mul_zero, add_zero, hzi]
      have hwdisk : z + ((t * δ : ℝ) : ℂ) * d ∈ disk := by
        have hlt : ‖z + ((t * δ : ℝ) : ℂ) * d‖ < 1 := by simpa using hw_open.1
        simpa [disk] using hlt.le
      refine ⟨?_, ?_⟩
      · rw [chordOf, chord_eq_disk_inter_line (hab i) (hm i)]
        exact ⟨hwdisk, hwi⟩
      · rw [closure_centralCell hm]
        refine ⟨hwdisk, mem_iInter.mpr fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; exact hwi.le
        · exact show cdot (z + ((t * δ : ℝ) : ℂ) * d) (footOf c j) ≤ ‖footOf c j‖ ^ 2 from
            le_of_lt (mem_iInter₂.mp hw_open.2 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩))

/-- For an inner good configuration, each supporting chord has exactly 2 incident vertices,
and each non-supporting chord has 0. -/
lemma card_vertex_neighbors {n : ℕ} {c : Fin n → Angle × Angle} (hg : IsGood c)
    (hinner : centralPoly c ⊆ Metric.ball (0 : ℂ) 1) (i : Fin n) :
    (Finset.univ.filter (fun k : Fin n => IsVertexPair c i k)).card =
      if supportsEdge c i (centralCell c) then 2 else 0 := by
  rcases hg with ⟨hab, hm, hcc, hconc⟩
  set m := footOf c i
  set d : ℂ := Complex.I * m
  have hdm : cdot d m = 0 := by
    simp only [d, cdot, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hd_norm : ‖d‖ = ‖m‖ := by simp [d]
  have hm_pos : 0 < ‖m‖ := norm_pos_iff.mpr (hm i)
  -- Parametrize the line `L_i` by `p t = m + t * d`
  let p : ℝ → ℂ := fun t => m + (t : ℂ) * d
  have hp_line : ∀ t : ℝ, cdot (p t) m = ‖m‖ ^ 2 := fun t => by
    simp only [p]; rw [cdot_add_left, cdot_smul_left, cdot_self, hdm, mul_zero, add_zero]
  have hp_norm_sq : ∀ t : ℝ, ‖p t‖ ^ 2 = (1 + t ^ 2) * ‖m‖ ^ 2 := fun t => by
    rw [← cdot_self, ← cdot_self m]
    simp only [p, d, cdot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hp_surj : ∀ z : ℂ, cdot z m = ‖m‖ ^ 2 → ∃! t : ℝ, p t = z := by
    intro z hzm
    refine ⟨cdot (z - m) d / ‖m‖ ^ 2, ?_, ?_⟩
    · apply Complex.ext
      · simp only [p, d, cdot, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
          zero_mul, mul_zero, sub_zero, add_zero, one_mul, zero_sub] at hzm ⊢
        have hm2 : m.re ^ 2 + m.im ^ 2 = ‖m‖ ^ 2 := by rw [← cdot_self]; simp [cdot]; ring
        rw [div_mul_eq_mul_div, add_div' _ _ _ (pow_ne_zero 2 hm_pos.ne'), div_eq_iff (pow_ne_zero 2 hm_pos.ne')]
        rw [← hm2] at hzm ⊢; linear_combination -m.re * hzm
      · simp only [p, d, cdot, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
          zero_mul, mul_zero, sub_zero, add_zero, one_mul, zero_sub] at hzm ⊢
        have hm2 : m.re ^ 2 + m.im ^ 2 = ‖m‖ ^ 2 := by rw [← cdot_self]; simp [cdot]; ring
        rw [div_mul_eq_mul_div, add_div' _ _ _ (pow_ne_zero 2 hm_pos.ne'), div_eq_iff (pow_ne_zero 2 hm_pos.ne')]
        rw [← hm2] at hzm ⊢; linear_combination -m.im * hzm
    · intro t ht
      have h1 : cdot (z - m) d = t * ‖m‖ ^ 2 := by
        rw [← ht]; simp only [p, add_sub_cancel_left]
        rw [cdot_smul_left, cdot_self, hd_norm]
      rw [h1]; field_simp [hm_pos.ne']
  -- Slope of `t ↦ cdot (p t) (footOf c j)` is `cdot d (footOf c j) = ccross m (footOf c j)`
  have hslope : ∀ j : Fin n, cdot d (footOf c j) = ccross m (footOf c j) := fun j => by
    simp only [d, cdot, ccross, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hval : ∀ j : Fin n, ∀ t : ℝ,
      cdot (p t) (footOf c j) - ‖footOf c j‖ ^ 2 =
        (cdot m (footOf c j) - ‖footOf c j‖ ^ 2) + t * ccross m (footOf c j) := fun j t => by
    simp only [p]; rw [cdot_add_left, cdot_smul_left, hslope]; ring
  -- For `j ≠ i`, the unique root `t_j` where `p (t_j) = lineInter m ‖m‖^2 m_j ‖m_j‖^2`
  let root (j : Fin n) : ℝ :=
    (‖footOf c j‖ ^ 2 - cdot m (footOf c j)) / ccross m (footOf c j)
  have hp_root : ∀ j : Fin n, j ≠ i →
      p (root j) = lineInter m (‖m‖ ^ 2) (footOf c j) (‖footOf c j‖ ^ 2) := by
    intro j hji
    have hne : ccross m (footOf c j) ≠ 0 := hcc i j hji.symm
    apply eq_lineInter_of_cdot hne (hp_line _)
    have := hval j (root j)
    simp only [root] at this
    have : (cdot m (footOf c j) - ‖footOf c j‖ ^ 2) +
        (‖footOf c j‖ ^ 2 - cdot m (footOf c j)) / ccross m (footOf c j) *
          ccross m (footOf c j) = 0 := by field_simp [hne]; ring
    linarith
  have hval_root : ∀ j : Fin n, j ≠ i → ∀ t : ℝ,
      cdot (p t) (footOf c j) - ‖footOf c j‖ ^ 2 = (t - root j) * ccross m (footOf c j) := by
    intro j hji t
    have hne : ccross m (footOf c j) ≠ 0 := hcc i j hji.symm
    rw [hval j t]; simp only [root]; field_simp [hne]; ring
  -- Check vertex characterization in terms of `root k`:
  have hvp_iff : ∀ k : Fin n, IsVertexPair c i k ↔
      k ≠ i ∧ ∀ j : Fin n, j ≠ i → j ≠ k →
        (root k - root j) * ccross m (footOf c j) < 0 := by
    intro k
    constructor
    · rintro ⟨hik, _, hall⟩
      refine ⟨hik.symm, fun j hji hjk => ?_⟩
      have hlt := hall j hji hjk
      rw [← hp_root k hik.symm] at hlt
      linarith [hval_root j hji (root k)]
    · rintro ⟨hki, hall⟩
      have hpk_poly : p (root k) ∈ centralPoly c := by
        refine mem_iInter.mpr fun j => ?_
        simp only [mem_setOf_eq]
        by_cases hji : j = i
        · subst hji; exact (hp_line _).le
        · by_cases hjk : j = k
          · subst hjk
            have := hval_root j hki (root j); simp at this; linarith
          · linarith [hall j hji hjk, hval_root j hji (root k)]
      have hpk_ball : ‖p (root k)‖ < 1 := by
        simpa [Metric.mem_ball] using hinner hpk_poly
      refine ⟨hki.symm, ?_, fun j hji hjk => ?_⟩
      · rwa [← hp_root k hki]
      · rw [← hp_root k hki]
        linarith [hall j hji hjk, hval_root j hji (root k)]
  -- Split cases on `supportsEdge c i (centralCell c)`
  split_ifs with hsup
  · -- Case 1: `supportsEdge` holds: find strict interior point `t0`
    rw [supportsEdge_centralCell_iff ⟨hab, hm, hcc, hconc⟩] at hsup
    rcases hsup with ⟨z0, _, hz0i, hz0j⟩
    rcases hp_surj z0 hz0i with ⟨t0, ht0, _⟩
    -- Partition `j ≠ i` into right constraints (`ccross > 0`, giving `t < root j`)
    -- and left constraints (`ccross < 0`, giving `root j < t`)
    let R := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ 0 < ccross m (footOf c j))
    let L := Finset.univ.filter (fun j : Fin n => j ≠ i ∧ ccross m (footOf c j) < 0)
    have ht0_lt : ∀ j ∈ R, t0 < root j := by
      intro j hj
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlt : (t0 - root j) * ccross m (footOf c j) < 0 := by
        rw [← hval_root j hj.1 t0, ht0]; linarith [hz0j j hj.1]
      nlinarith [hj.2]
    have ht0_gt : ∀ j ∈ L, root j < t0 := by
      intro j hj
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hlt : (t0 - root j) * ccross m (footOf c j) < 0 := by
        rw [← hval_root j hj.1 t0, ht0]; linarith [hz0j j hj.1]
      nlinarith [hj.2]
    -- Both `R` and `L` must be nonempty because `centralPoly c ⊆ ball 0 1` is bounded!
    have hR_ne : R.Nonempty := by
      by_contra hR_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hR_empty
      -- Take `t` very large (`t > t0` and `‖p t‖ ≥ 1`)
      set t := max t0 (1 / ‖m‖)
      have hpt_poly : p t ∈ centralPoly c := by
        refine mem_iInter.mpr fun j => ?_
        simp only [mem_setOf_eq]
        by_cases hji : j = i
        · subst hji; exact (hp_line t).le
        · have hne : ccross m (footOf c j) ≠ 0 := hcc i j (Ne.symm hji)
          have hneg : ccross m (footOf c j) < 0 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hlt
            · exfalso
              have : j ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hgt⟩
              rw [hR_empty] at this; exact Finset.notMem_empty _ this
          have hlt0 : root j < t0 := ht0_gt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hneg⟩)
          have hle : t0 ≤ t := le_max_left _ _
          have : (t - root j) * ccross m (footOf c j) < 0 := by nlinarith
          linarith [hval_root j hji t]
      have hlt1 : ‖p t‖ < 1 := by simpa [Metric.mem_ball] using hinner hpt_poly
      have hge1 : 1 ≤ ‖p t‖ ^ 2 := by
        rw [hp_norm_sq t]
        have htge : 1 / ‖m‖ ≤ t := le_max_right _ _
        have h1 : 1 ≤ t * ‖m‖ := by
          have : (1 / ‖m‖) * ‖m‖ ≤ t * ‖m‖ := by nlinarith
          rwa [one_div_mul_cancel hm_pos.ne'] at this
        nlinarith [sq_nonneg ‖m‖]
      nlinarith [norm_nonneg (p t)]
    have hL_ne : L.Nonempty := by
      by_contra hL_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hL_empty
      set t := min t0 (-(1 / ‖m‖))
      have hpt_poly : p t ∈ centralPoly c := by
        refine mem_iInter.mpr fun j => ?_
        simp only [mem_setOf_eq]
        by_cases hji : j = i
        · subst hji; exact (hp_line t).le
        · have hne : ccross m (footOf c j) ≠ 0 := hcc i j (Ne.symm hji)
          have hpos : 0 < ccross m (footOf c j) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exfalso
              have : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hlt⟩
              rw [hL_empty] at this; exact Finset.notMem_empty _ this
            · exact hgt
          have hgt0 : t0 < root j := ht0_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hpos⟩)
          have hle : t ≤ t0 := min_le_left _ _
          have : (t - root j) * ccross m (footOf c j) < 0 := by nlinarith
          linarith [hval_root j hji t]
      have hlt1 : ‖p t‖ < 1 := by simpa [Metric.mem_ball] using hinner hpt_poly
      have hge1 : 1 ≤ ‖p t‖ ^ 2 := by
        rw [hp_norm_sq t]
        have htle : t ≤ -(1 / ‖m‖) := min_le_right _ _
        have h1 : 1 ≤ (-t) * ‖m‖ := by
          have : (1 / ‖m‖) * ‖m‖ ≤ (-t) * ‖m‖ := by nlinarith
          rwa [one_div_mul_cancel hm_pos.ne'] at this
        nlinarith [sq_nonneg ‖m‖]
      nlinarith [norm_nonneg (p t)]
    -- Roots of distinct `j, k ≠ i` are distinct by `hconc`!
    have hroot_inj : ∀ j k : Fin n, j ≠ i → k ≠ i → j ≠ k → root j ≠ root k := by
      intro j k hji hki hjk heq
      have hpk := hp_root j hji
      rw [heq] at hpk
      have hck : cdot (p (root k)) (footOf c k) = ‖footOf c k‖ ^ 2 := by
        have := hval_root k hki (root k); simp at this; linarith
      rw [hpk] at hck
      exact hconc i j k hji.symm hki.symm hjk hck
    -- Pick `kR ∈ R` minimizing `root` and `kL ∈ L` maximizing `root`
    rcases Finset.exists_min_image R root hR_ne with ⟨kR, hkR_mem, hkR_min⟩
    rcases Finset.exists_max_image L root hL_ne with ⟨kL, hkL_mem, hkL_max⟩
    have hkR_ne : kR ≠ i := (Finset.mem_filter.mp hkR_mem).2.1
    have hkR_pos : 0 < ccross m (footOf c kR) := (Finset.mem_filter.mp hkR_mem).2.2
    have hkL_ne : kL ≠ i := (Finset.mem_filter.mp hkL_mem).2.1
    have hkL_neg : ccross m (footOf c kL) < 0 := (Finset.mem_filter.mp hkL_mem).2.2
    have hkRL : kR ≠ kL := fun h => by subst h; linarith
    -- Show the filter equals `{kR, kL}`!
    have hset : Finset.univ.filter (fun k : Fin n => IsVertexPair c i k) = {kR, kL} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hvp_iff]
      constructor
      · rintro ⟨hki, hall⟩
        rcases lt_or_gt_of_ne (hcc i k hki.symm) with hneg | hpos
        · right
          by_contra hkne
          have hkL_lt := hall kL hkL_ne (Ne.symm hkne)
          have hle := hkL_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hneg⟩)
          nlinarith [hkL_neg]
        · left
          by_contra hkne
          have hkR_lt := hall kR hkR_ne (Ne.symm hkne)
          have hle := hkR_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hpos⟩)
          nlinarith [hkR_pos]
      · rintro (hk | hk)
        · rw [hk]
          refine ⟨hkR_ne, fun j hji hjk => ?_⟩
          rcases lt_or_gt_of_ne (hcc i j (Ne.symm hji)) with hneg | hpos
          · change ccross m (footOf c j) < 0 at hneg
            have h1 : root j < t0 := ht0_gt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hneg⟩)
            have h2 : t0 < root kR := ht0_lt kR hkR_mem
            exact mul_neg_of_pos_of_neg (sub_pos.mpr (lt_trans h1 h2)) hneg
          · change 0 < ccross m (footOf c j) at hpos
            have hle := hkR_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hpos⟩)
            have hne := hroot_inj kR j hkR_ne hji (Ne.symm hjk)
            have hlt : root kR < root j := lt_of_le_of_ne hle hne
            exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
        · rw [hk]
          refine ⟨hkL_ne, fun j hji hjk => ?_⟩
          rcases lt_or_gt_of_ne (hcc i j (Ne.symm hji)) with hneg | hpos
          · change ccross m (footOf c j) < 0 at hneg
            have hle := hkL_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hneg⟩)
            have hne := hroot_inj kL j hkL_ne hji (Ne.symm hjk)
            have hgt : root j < root kL := lt_of_le_of_ne hle hne.symm
            exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hneg
          · change 0 < ccross m (footOf c j) at hpos
            have h1 : root kL < t0 := ht0_gt kL hkL_mem
            have h2 : t0 < root j := ht0_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hpos⟩)
            exact mul_neg_of_neg_of_pos (sub_neg.mpr (lt_trans h1 h2)) hpos
    rw [hset, Finset.card_pair hkRL]
  · -- Case 2: `¬ supportsEdge`: show no vertex pair exists
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ hvp
    apply hsup
    rw [supportsEdge_centralCell_iff ⟨hab, hm, hcc, hconc⟩]
    rw [hvp_iff] at hvp
    rcases hvp with ⟨hki, hall⟩
    -- Perturb `t = root k` slightly in the direction making `(t - root k) * ccross m m_k < 0`
    have hck : ccross m (footOf c k) ≠ 0 := hcc i k hki.symm
    have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩
        ⋂ j ∈ (Finset.univ.erase i).erase k, {w : ℂ | cdot w (footOf c j) < ‖footOf c j‖ ^ 2}) := by
      refine Metric.isOpen_ball.inter (isOpen_biInter_finset fun j _ => ?_)
      exact isOpen_lt (continuous_cdot.comp (continuous_id.prodMk continuous_const)) continuous_const
    have hpk_poly : p (root k) ∈ centralPoly c := by
      refine mem_iInter.mpr fun j => ?_
      simp only [mem_setOf_eq]
      by_cases hji : j = i
      · subst hji; exact (hp_line _).le
      · by_cases hjk : j = k
        · subst hjk; have := hval_root j hki (root j); simp at this; linarith
        · linarith [hall j hji hjk, hval_root j hji (root k)]
    have hpk_in : p (root k) ∈ Metric.ball (0 : ℂ) 1 ∩
        ⋂ j ∈ (Finset.univ.erase i).erase k, {w : ℂ | cdot w (footOf c j) < ‖footOf c j‖ ^ 2} := by
      refine ⟨hinner hpk_poly, mem_iInter₂.mpr fun j hj => ?_⟩
      simp only [mem_setOf_eq]
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      have hji : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      linarith [hall j hji hjk, hval_root j hji (root k)]
    have hcont : Continuous p := by unfold p; fun_prop
    rcases Metric.isOpen_iff.mp (hopen.preimage hcont) (root k) hpk_in with ⟨ε, hε, hball⟩
    set sgn : ℝ := if 0 < ccross m (footOf c k) then -1 else 1
    set t := root k + sgn * (ε / 2)
    have ht_in : p t ∈ Metric.ball (0 : ℂ) 1 ∩
        ⋂ j ∈ (Finset.univ.erase i).erase k, {w : ℂ | cdot w (footOf c j) < ‖footOf c j‖ ^ 2} := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [t, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hε)]
      have hsgn : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
      rw [hsgn, one_mul]; linarith
    refine ⟨p t, by simpa [Metric.mem_ball] using ht_in.1, hp_line t, fun j hji => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      have h1 := hval_root j hki t
      have hdiff : t - root j = sgn * (ε / 2) := by simp [t]
      rw [hdiff] at h1
      have hneg : sgn * (ε / 2) * ccross m (footOf c j) < 0 := by
        simp only [sgn]
        rcases lt_or_gt_of_ne hck with hlt | hgt
        · rw [if_neg (not_lt.mpr hlt.le)]; nlinarith
        · rw [if_pos hgt]; nlinarith
      linarith
    · exact mem_iInter₂.mp ht_in.2 j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩)

/-- Vertex count (unordered pairs `i < k`). -/
def vertexCount {n : ℕ} (c : Fin n → Angle × Angle) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ IsVertexPair c p.1 p.2)).card

lemma isVertexPair_symm {n : ℕ} {c : Fin n → Angle × Angle} {i k : Fin n} :
    IsVertexPair c i k ↔ IsVertexPair c k i := by
  simp only [IsVertexPair, ne_comm, lineInter_symm]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, fun j hj1 hj2 => h3 j hj2 hj1⟩

/-- For an inner good configuration, `sideCount` equals `vertexCount`. -/
lemma sideCount_eq_vertexCount {n : ℕ} {c : Fin n → Angle × Angle} (hg : IsGood c)
    (hinner : centralPoly c ⊆ Metric.ball (0 : ℂ) 1)
    (F : Face c) (hF : F.val = centralCell c) :
    sideCount c F = vertexCount c := by
  have hsc : sideCount c F = (Finset.univ.filter (fun i : Fin n => supportsEdge c i (centralCell c))).card := by
    simp only [sideCount, hF]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsc]
  have hsum : 2 * (Finset.univ.filter (fun i : Fin n => supportsEdge c i (centralCell c))).card =
      ∑ i : Fin n, (Finset.univ.filter (fun k : Fin n => IsVertexPair c i k)).card := by
    simp_rw [card_vertex_neighbors hg hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  have hord : ∑ i : Fin n, (Finset.univ.filter (fun k : Fin n => IsVertexPair c i k)).card =
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => IsVertexPair c p.1 p.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    congr 1; ext i; rw [Finset.card_filter]
  have hsplit : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => IsVertexPair c p.1 p.2)).card =
      2 * vertexCount c := by
    set S := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => IsVertexPair c p.1 p.2)
    set S1 := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ IsVertexPair c p.1 p.2)
    set S2 := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ IsVertexPair c p.1 p.2)
    have hunion : S = S1 ∪ S2 := by
      ext ⟨i, k⟩
      simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h.1 with hlt | hgt
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨hgt, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [S1, S2, Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2.1 hp2.2.1
    have hcard2 : S2.card = S1.card := by
      refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
      · intro ⟨i, k⟩ hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Prod.swap_prod_mk] at hp ⊢
        exact ⟨hp.1, isVertexPair_symm.mp hp.2⟩
      · intro ⟨i₁, k₁⟩ _ ⟨i₂, k₂⟩ _ heq
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
      · intro ⟨i, k⟩ hp
        refine ⟨(k, i), ?_, rfl⟩
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, isVertexPair_symm.mp hp.2⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard2, two_mul]
    rfl
  omega


def chordParam (u : ℝ) (θ : Angle) : Angle × Angle :=
  (θ + (((1 - u) / 4 : ℝ) : Angle), θ - (((1 - u) / 4 : ℝ) : Angle))

def chordFlip : Bool × (ℝ × Angle) → Angle × Angle
  | (false, u, θ) => chordParam u θ
  | (true, u, θ) => (chordParam u θ).swap

def μBool : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
def μU : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
def μPair : Measure (ℝ × Angle) := μU.prod (AddCircle.haarAddCircle (T := 1))

instance : IsProbabilityMeasure μBool := by
  constructor
  simp only [μBool, Measure.smul_apply, smul_eq_mul]
  rw [Measure.count_univ]
  have : ENat.card Bool = 2 := by simp
  rw [this]; norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

instance : IsProbabilityMeasure μU := by
  constructor; simp [μU, Real.volume_Ioo]

instance : IsProbabilityMeasure μPair := by
  unfold μPair; infer_instance

lemma measurable_chordParam : Measurable (fun p : ℝ × Angle => chordParam p.1 p.2) := by
  unfold chordParam
  have hq : Continuous ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.continuous_mk
  exact (measurable_snd.add (hq.measurable.comp (by fun_prop))).prodMk
    (measurable_snd.sub (hq.measurable.comp (by fun_prop)))

lemma measurable_chordFlip : Measurable chordFlip := by
  refine measurable_from_prod_countable_right fun b => ?_
  cases b
  · exact measurable_chordParam
  · exact measurable_swap.comp measurable_chordParam

lemma pt_coe (x : ℝ) : pt (x : Angle) = Complex.exp (2 * π * x * Complex.I) := by
  simp only [pt, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  congr 1; push_cast; ring

lemma pt_add (a b : Angle) : pt (a + b) = pt a * pt b := by
  simp [pt, AddCircle.toCircle_add]

lemma pt_sub (a b : Angle) : pt (a - b) = pt a * (pt b)⁻¹ := by
  rw [sub_eq_add_neg, pt_add]; simp [pt, AddCircle.toCircle_neg]

lemma foot_chordParam (u : ℝ) (θ : Angle) :
    foot (chordParam u θ).1 (chordParam u θ).2 = (Real.sin (π / 2 * u) : ℂ) * pt θ := by
  simp only [foot, chordParam, pt_add, pt_sub, pt_coe]
  have h1 : (Complex.exp (2 * π * ((1 - u) / 4 : ℝ) * Complex.I) +
      (Complex.exp (2 * π * ((1 - u) / 4 : ℝ) * Complex.I))⁻¹) / 2 =
      (Real.cos (2 * π * ((1 - u) / 4)) : ℂ) := by
    rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    congr 1; push_cast; ring_nf
  have h2 : Real.cos (2 * π * ((1 - u) / 4)) = Real.sin (π / 2 * u) := by
    have : 2 * π * ((1 - u) / 4) = π / 2 - π / 2 * u := by ring
    rw [this, Real.cos_pi_div_two_sub]
  rw [← h2, ← h1]; ring

lemma haarAddCircle_eq_volume : (AddCircle.haarAddCircle (T := 1) : Measure UnitAddCircle) = volume := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simp at h; exact h.symm

/-- 1D lintegral affine scaling on `ℝ`. -/
lemma lintegral_comp_mul_left_real {a : ℝ} (ha : a ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (a * x) = ENNReal.ofReal |a⁻¹| * ∫⁻ y, g y := by
  have hmap := Real.map_volume_mul_left ha
  have h1 : ∫⁻ y, g y ∂(Measure.map (a * ·) volume) = ∫⁻ x, g (a * x) :=
    lintegral_map hg (measurable_const_mul a)
  rw [← h1, hmap, lintegral_smul_measure, smul_eq_mul]

lemma lintegral_Ioo_half_left {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Ioo (0 : ℝ) (1 / 2), g t = (2⁻¹ : ℝ≥0∞) * ∫⁻ u in Ioo (0 : ℝ) 1, g ((1 - u) / 2) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have h1 : ∫⁻ u, (Ioo (0 : ℝ) 1).indicator (fun u => g ((1 - u) / 2)) u =
      ∫⁻ x, (Ioo (0 : ℝ) (1 / 2)).indicator g (-(1 / 2 : ℝ) * x + 1 / 2) := by
    refine lintegral_congr fun u => ?_
    have heq : -(1 / 2 : ℝ) * u + 1 / 2 = (1 - u) / 2 := by ring
    rw [heq]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · have ht : (1 - u) / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [indicator_of_mem hu, indicator_of_mem ht]
    · have ht : (1 - u) / 2 ∉ Ioo (0 : ℝ) (1 / 2) := by
        intro h; apply hu; exact ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hu, indicator_of_notMem ht]
  rw [h1]
  have h2 := lintegral_comp_mul_left_real (a := -(1 / 2 : ℝ)) (by norm_num)
    (g := fun y => (Ioo (0 : ℝ) (1 / 2)).indicator g (y + 1 / 2))
    ((hg.indicator measurableSet_Ioo).comp (measurable_id.add measurable_const))
  rw [h2, lintegral_add_right_eq_self]
  have hc : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal |(-(1 / 2 : ℝ))⁻¹| = 1 := by
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← mul_assoc, hc, one_mul]

lemma lintegral_Ioo_half_right {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Ioo (1 / 2 : ℝ) 1, g t = (2⁻¹ : ℝ≥0∞) * ∫⁻ u in Ioo (0 : ℝ) 1, g ((1 + u) / 2) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have h1 : ∫⁻ u, (Ioo (0 : ℝ) 1).indicator (fun u => g ((1 + u) / 2)) u =
      ∫⁻ x, (Ioo (1 / 2 : ℝ) 1).indicator g ((1 / 2 : ℝ) * x + 1 / 2) := by
    refine lintegral_congr fun u => ?_
    have heq : (1 / 2 : ℝ) * u + 1 / 2 = (1 + u) / 2 := by ring
    rw [heq]
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · have ht : (1 + u) / 2 ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [indicator_of_mem hu, indicator_of_mem ht]
    · have ht : (1 + u) / 2 ∉ Ioo (1 / 2 : ℝ) 1 := by
        intro h; apply hu; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_notMem hu, indicator_of_notMem ht]
  rw [h1]
  have h2 := lintegral_comp_mul_left_real (a := (1 / 2 : ℝ)) (by norm_num)
    (g := fun y => (Ioo (1 / 2 : ℝ) 1).indicator g (y + 1 / 2))
    ((hg.indicator measurableSet_Ioo).comp (measurable_id.add measurable_const))
  rw [h2, lintegral_add_right_eq_self]
  have hc : (2⁻¹ : ℝ≥0∞) * ENNReal.ofReal |(1 / 2 : ℝ)⁻¹| = 1 := by
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [← mul_assoc, hc, one_mul]

lemma measurePreserving_chordFlip :
    MeasurePreserving chordFlip (μBool.prod μPair) chordLaw := by
  refine ⟨measurable_chordFlip, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_chordFlip hs]
  have hvol : (AddCircle.haarAddCircle (T := 1) : Measure UnitAddCircle) = volume :=
    haarAddCircle_eq_volume
  set f : Angle × Angle → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have hRHS : chordLaw s = ∫⁻ p, f p ∂chordLaw := by
    rw [lintegral_indicator_one hs]
  have hLHS : (μBool.prod μPair) (chordFlip ⁻¹' s) =
      ∫⁻ x, f (chordFlip x) ∂(μBool.prod μPair) := by
    rw [← lintegral_indicator_one (measurable_chordFlip hs)]
    refine lintegral_congr fun x => ?_
    simp only [f]
    by_cases hx : chordFlip x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ chordFlip ⁻¹' s from hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ chordFlip ⁻¹' s from hx)]
  rw [hRHS, hLHS]
  -- Evaluate RHS via shear `(t, b) ↦ (b + t, b)` and lifting `t` to `Ioc 0 1`
  have h1 : ∫⁻ p, f p ∂chordLaw =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ b, f (b + (t : Angle), b) ∂(AddCircle.haarAddCircle (T := 1)) := by
    unfold chordLaw
    rw [lintegral_prod_symm _ hf.aemeasurable]
    have hshift : ∀ b : Angle, ∫⁻ a, f (a, b) ∂(AddCircle.haarAddCircle (T := 1)) =
        ∫⁻ t, f (b + t, b) ∂(AddCircle.haarAddCircle (T := 1)) := by
      intro b; rw [hvol]
      exact (lintegral_add_left_eq_self (fun a => f (a, b)) b).symm
    simp_rw [hshift]
    rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry fun b t : Angle => f (b + t, b))
      ((AddCircle.haarAddCircle (T := 1)).prod (AddCircle.haarAddCircle (T := 1))) from
      (hf.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)).aemeasurable)]
    have hmp := UnitAddCircle.measurePreserving_mk (0 : ℝ)
    rw [zero_add] at hmp
    rw [hvol, ← hmp.map_eq, lintegral_map _ hmp.measurable]
    exact Measurable.lintegral_prod_left' (hf.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst))
  -- Split `Ioc 0 1` into `Ioo 0 (1/2)` and `Ioo (1/2) 1`
  set G : ℝ → ℝ≥0∞ := fun t => ∫⁻ b, f (b + (t : Angle), b) ∂(AddCircle.haarAddCircle (T := 1))
  have hq : Measurable ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.continuous_mk.measurable
  have hG : Measurable G :=
    Measurable.lintegral_prod_left' (hf.comp ((measurable_fst.add (hq.comp measurable_snd)).prodMk measurable_fst))
  have hsplit : ∫⁻ t in Ioc (0 : ℝ) 1, G t =
      (∫⁻ t in Ioo (0 : ℝ) (1 / 2), G t) + (∫⁻ t in Ioo (1 / 2 : ℝ) 1, G t) := by
    let S_u : Set ℝ := Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1
    have hae : (Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] S_u := by
      rw [MeasureTheory.ae_eq_set]
      constructor
      · refine measure_mono_null (t := ({1 / 2, 1} : Set ℝ)) (fun t ht => ?_) ((Set.toFinite _).measure_zero volume)
        rcases ht with ⟨⟨h0, h1⟩, hnot⟩
        simp only [S_u, mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases hnot.1 with hle | hge
        · linarith
        · rcases hnot.2 with hle2 | hge2
          · left; linarith
          · right; linarith
      · refine measure_mono_null (t := ∅) (fun t ht => ?_) (by simp)
        rcases ht with ⟨h1 | h2, hnot⟩
        · exact hnot ⟨h1.1, by linarith [h1.2]⟩
        · exact hnot ⟨by linarith [h2.1], h2.2.le⟩
    rw [setLIntegral_congr hae, show S_u = Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 from rfl,
      lintegral_union measurableSet_Ioo (Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1])]
  -- Evaluate LHS by expanding `μBool`
  have h2 : ∫⁻ x, f (chordFlip x) ∂(μBool.prod μPair) =
      (2⁻¹ : ℝ≥0∞) * (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ θ, f (chordParam u θ) ∂(AddCircle.haarAddCircle (T := 1))) +
      (2⁻¹ : ℝ≥0∞) * (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ θ, f (chordParam u θ).swap ∂(AddCircle.haarAddCircle (T := 1))) := by
    rw [lintegral_prod (fun x => f (chordFlip x)) (hf.comp measurable_chordFlip).aemeasurable]
    simp only [μBool, lintegral_smul_measure, smul_eq_mul, lintegral_count, tsum_bool]
    rw [mul_add]
    congr 1 <;> congr 1 <;>
      exact lintegral_prod _ (hf.comp (by first | exact measurable_chordParam | exact measurable_swap.comp measurable_chordParam)).aemeasurable
  -- Match the two halves using translation invariance of `haarAddCircle`
  have hleft : ∀ u : ℝ, G ((1 - u) / 2) =
      ∫⁻ θ, f (chordParam u θ) ∂(AddCircle.haarAddCircle (T := 1)) := by
    intro u
    simp only [G, hvol]
    have hs1 := lintegral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
      (fun b => f (b + (((1 - u) / 2 : ℝ) : Angle), b)) (-(((1 - u) / 4 : ℝ) : Angle))
    rw [← hs1]
    refine lintegral_congr fun θ => ?_
    congr 1
    simp only [chordParam, Prod.mk.injEq]
    constructor
    · rw [add_assoc]
      have : -(((1 - u) / 4 : ℝ) : Angle) + (((1 - u) / 2 : ℝ) : Angle) = (((1 - u) / 4 : ℝ) : Angle) := by
        rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]; congr 1; ring
      rw [this]
    · exact (sub_eq_add_neg _ _).symm
  have hright : ∀ u : ℝ, G ((1 + u) / 2) =
      ∫⁻ θ, f (chordParam u θ).swap ∂(AddCircle.haarAddCircle (T := 1)) := by
    intro u
    simp only [G, hvol]
    have hs1 := lintegral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
      (fun b => f (b + (((1 + u) / 2 : ℝ) : Angle), b)) ((((1 - u) / 4 : ℝ) : Angle))
    rw [← hs1]
    refine lintegral_congr fun θ => ?_
    congr 1
    simp only [chordParam, Prod.swap_prod_mk, Prod.mk.injEq, and_true]
    rw [add_assoc]
    have hmod : ((((1 - u) / 4 : ℝ) : Angle) + (((1 + u) / 2 : ℝ) : Angle)) =
        -((((1 - u) / 4 : ℝ) : Angle)) := by
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_neg]
      rw [QuotientAddGroup.eq]
      show (-( (1 - u) / 4 + (1 + u) / 2 ) + -((1 - u) / 4)) ∈ AddSubgroup.zmultiples (1 : ℝ)
      refine ⟨-1, ?_⟩
      simp; ring
    rw [hmod, ← sub_eq_add_neg]
  rw [h1, hsplit, lintegral_Ioo_half_left hG, lintegral_Ioo_half_right hG, h2]
  simp_rw [hleft, hright]

/-- Separation probability for a point at radius `ρ ∈ [0, 1]`. -/
def pSep (ρ : ℝ) : ℝ :=
  (2 / π ^ 2) * ∫ ψ in (0 : ℝ)..(π / 2), Real.arcsin (ρ * Real.cos ψ)

lemma pSep_ge {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : 2 / π ^ 2 * ρ ≤ pSep ρ := by
  unfold pSep
  have hle : ∫ ψ in (0 : ℝ)..(π / 2), ρ * Real.cos ψ ≤
      ∫ ψ in (0 : ℝ)..(π / 2), Real.arcsin (ρ * Real.cos ψ) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun ψ hψ => ?_
    · exact (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    · exact (Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
    · have hc0 : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
      have hrc0 : 0 ≤ ρ * Real.cos ψ := mul_nonneg hρ0 hc0
      have hrc1 : ρ * Real.cos ψ ≤ 1 := by nlinarith [Real.cos_le_one ψ]
      have hsin : Real.sin (ρ * Real.cos ψ) ≤ ρ * Real.cos ψ := Real.sin_le hrc0
      have hle_pi2 : ρ * Real.cos ψ ≤ π / 2 := by linarith [Real.pi_gt_three]
      calc ρ * Real.cos ψ = Real.arcsin (Real.sin (ρ * Real.cos ψ)) :=
            (Real.arcsin_sin (by linarith [Real.pi_pos]) hle_pi2).symm
        _ ≤ Real.arcsin (ρ * Real.cos ψ) := Real.monotone_arcsin hsin
  have hint : ∫ ψ in (0 : ℝ)..(π / 2), ρ * Real.cos ψ = ρ := by
    rw [intervalIntegral.integral_const_mul, integral_cos]
    simp
  rw [hint] at hle
  have hpos : 0 ≤ 2 / π ^ 2 := by positivity
  nlinarith

lemma tendsto_pSep_div : Tendsto (fun ρ => pSep ρ / ρ) (𝓝[>] 0) (𝓝 (2 / π ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Since `HasDerivAt Real.arcsin 1 0`, near 0 we have `|arcsin x - x| ≤ (ε * π^2 / 2) * x`
  have hd : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun x : ℝ => (Real.arcsin x - x) / x) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x⁻¹ * Real.arcsin x) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field, Real.arcsin_zero] using hd.tendsto_slope_zero
    have h2 : Tendsto (fun x : ℝ => x⁻¹ * Real.arcsin x - 1) (𝓝[≠] 0) (𝓝 0) := by
      simpa using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine h2.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    have hx' : x ≠ 0 := hx
    field_simp [hx']
  rw [Metric.tendsto_nhds] at hlim
  have hε' : 0 < ε * π ^ 2 / 4 := by positivity
  rcases eventually_nhdsWithin_iff.mp (hlim (ε * π ^ 2 / 4) hε') |> Metric.eventually_nhds_iff.mp with
    ⟨δ, hδ, hball⟩
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨min δ 1, lt_min hδ zero_lt_one, fun ρ hρ hρ0 => ?_⟩)
  have hρpos : 0 < ρ := hρ0
  have hρltδ : ρ < δ := by
    have : |ρ| < min δ 1 := by simpa [Real.dist_eq] using hρ
    exact lt_of_le_of_lt (le_abs_self ρ) (lt_of_lt_of_le this (min_le_left _ _))
  have hdiff : pSep ρ / ρ - 2 / π ^ 2 =
      (2 / π ^ 2) * (∫ ψ in (0 : ℝ)..(π / 2), (Real.arcsin (ρ * Real.cos ψ) - ρ * Real.cos ψ)) / ρ := by
    unfold pSep
    have hint : ∫ ψ in (0 : ℝ)..(π / 2), ρ * Real.cos ψ = ρ := by
      rw [intervalIntegral.integral_const_mul, integral_cos]; simp
    have hsub := intervalIntegral.integral_sub
      (f := fun ψ => Real.arcsin (ρ * Real.cos ψ)) (g := fun ψ => ρ * Real.cos ψ)
      ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 (π / 2) (μ := volume))
      ((continuous_const.mul Real.continuous_cos).intervalIntegrable 0 (π / 2) (μ := volume))
    rw [hsub, hint]
    field_simp [hρpos.ne']
  rw [Real.dist_eq, hdiff]
  have hbound : |∫ ψ in (0 : ℝ)..(π / 2), (Real.arcsin (ρ * Real.cos ψ) - ρ * Real.cos ψ)| ≤
      (ε * π ^ 2 / 4) * ρ := by
    have h1 : |∫ ψ in (0 : ℝ)..(π / 2), (Real.arcsin (ρ * Real.cos ψ) - ρ * Real.cos ψ)| ≤
        ∫ ψ in (0 : ℝ)..(π / 2), |Real.arcsin (ρ * Real.cos ψ) - ρ * Real.cos ψ| :=
      intervalIntegral.abs_integral_le_integral_abs (by positivity)
    refine h1.trans ?_
    have h2 : ∫ ψ in (0 : ℝ)..(π / 2), |Real.arcsin (ρ * Real.cos ψ) - ρ * Real.cos ψ| ≤
        ∫ ψ in (0 : ℝ)..(π / 2), (ε * π ^ 2 / 4) * (ρ * Real.cos ψ) := by
      refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun ψ hψ => ?_
      · exact ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).sub
          (continuous_const.mul Real.continuous_cos)).abs.intervalIntegrable _ _
      · exact (continuous_const.mul (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
      · set x := ρ * Real.cos ψ
        have hc0 : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
        have hx0 : 0 ≤ x := mul_nonneg hρpos.le hc0
        by_cases hx : x = 0
        · simp [hx]
        · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
          have hxδ : dist x 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]
            calc ρ * Real.cos ψ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one ψ) hρpos.le
              _ = ρ := mul_one _
              _ < δ := hρltδ
          have hb := hball hxδ hx
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hxpos, div_lt_iff₀ hxpos] at hb
          exact hb.le
    refine h2.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos]
    simp
  rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π ^ 2), abs_of_pos hρpos]
  calc (2 / π ^ 2) * |∫ ψ in (0 : ℝ)..(π / 2), (Real.arcsin (ρ * Real.cos ψ) - ρ * Real.cos ψ)| / ρ
      ≤ (2 / π ^ 2) * ((ε * π ^ 2 / 4) * ρ) / ρ := by
        gcongr
    _ = ε / 2 := by
      rw [mul_div_assoc, mul_div_cancel_right₀ _ hρpos.ne']
      field_simp [Real.pi_ne_zero]; ring
    _ < ε := by linarith

/-- The exact evaluation of the inner 2D integral `I(α)` for `α ∈ (0, π)`. -/
lemma innerIntegral_eq {α : ℝ} (hα0 : 0 < α) (hαπ : α < π) :
    ∫ v₁ in Ioi (0 : ℝ), ∫ v₂ in Ioi (0 : ℝ),
      Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos α) / Real.sin α) =
    π ^ 2 * (π - α) * Real.sin α := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  -- For fixed `v₁ > 0`, substitute `v₂ = v₁ * t`
  have hinner : ∀ v₁ : ℝ, 0 < v₁ →
      (∫ v₂ in Ioi (0 : ℝ),
        Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos α) / Real.sin α)) =
      ∫ t in Ioi (0 : ℝ),
        v₁ * Real.exp (-(v₁ / (π * Real.sin α)) * Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos α)) := by
    intro v₁ hv₁
    have h1 : ∫ v₂ in Ioi (0 : ℝ),
        Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos α) / Real.sin α) =
        v₁ * ∫ t in Ioi (0 : ℝ),
          Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + (v₁ * t) ^ 2 - 2 * v₁ * (v₁ * t) * Real.cos α) / Real.sin α) := by
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi'
        (fun v₂ => Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos α) / Real.sin α))
        (0 : ℝ) hv₁
      simpa [mul_zero, smul_eq_mul] using hsub.symm
    rw [h1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 2
    have hsq : v₁ ^ 2 + (v₁ * t) ^ 2 - 2 * v₁ * (v₁ * t) * Real.cos α =
        v₁ ^ 2 * (1 + t ^ 2 - 2 * t * Real.cos α) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg v₁), Real.sqrt_sq hv₁.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  -- Swap `v₁` and `t` via Fubini (nonneg measurable integrand!)
  set F : ℝ × ℝ → ℝ := fun p =>
    p.1 * Real.exp (-(p.1 / (π * Real.sin α)) * Real.sqrt (1 + p.2 ^ 2 - 2 * p.2 * Real.cos α))
  have hrad_pos : ∀ t : ℝ, 0 < Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos α) := by
    intro t
    refine Real.sqrt_pos.mpr ?_
    have : 1 + t ^ 2 - 2 * t * Real.cos α = (t - Real.cos α) ^ 2 + Real.sin α ^ 2 := by
      have := Real.sin_sq_add_cos_sq α; nlinarith
    rw [this]; positivity
  -- Compute `∫ v₁ in Ioi 0, v₁ * exp (-c * v₁) = 1 / c^2` for `c > 0`
  have hint_v : ∀ c : ℝ, 0 < c →
      ∫ v₁ in Ioi (0 : ℝ), v₁ * Real.exp (-(c * v₁)) = 1 / c ^ 2 := by
    intro c hc
    have hderiv : ∀ x : ℝ, HasDerivAt (fun x => -((c * x + 1) / c ^ 2) * Real.exp (-(c * x)))
        (x * Real.exp (-(c * x))) x := by
      intro x
      have h1 : HasDerivAt (fun x => -((c * x + 1) / c ^ 2)) (-(1 / c)) x := by
        have h0 := (((hasDerivAt_id x).const_mul c).add_const 1).div_const (c ^ 2) |>.neg
        have heq : -(c * 1 / c ^ 2) = -(1 / c) := by
          rw [mul_one, sq, div_mul_eq_div_div, div_self hc.ne']
        rwa [heq] at h0
      have h2 : HasDerivAt (fun x => Real.exp (-(c * x))) (-c * Real.exp (-(c * x))) x := by
        have h0 : HasDerivAt (fun y : ℝ => Real.exp (-(c * y))) (Real.exp (-(c * x)) * -(c * 1)) x :=
          ((hasDerivAt_id x).const_mul c).neg.exp
        have heq : Real.exp (-(c * x)) * -(c * 1) = -c * Real.exp (-(c * x)) := by ring
        rwa [heq] at h0
      have h3 := h1.mul h2
      have heq : -(1 / c) * Real.exp (-(c * x)) + -((c * x + 1) / c ^ 2) * (-c * Real.exp (-(c * x))) =
          x * Real.exp (-(c * x)) := by
        have : -((c * x + 1) / c ^ 2) * (-c) = (c * x + 1) / c := by
          rw [neg_mul_neg, sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hc.ne']
        have hmul : -((c * x + 1) / c ^ 2) * (-c * Real.exp (-(c * x))) =
            ((c * x + 1) / c) * Real.exp (-(c * x)) := by rw [← mul_assoc, this]
        rw [hmul]
        have hadd : -(1 / c) + (c * x + 1) / c = x := by
          rw [neg_add_eq_sub, ← sub_div, add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne']
        linear_combination Real.exp (-(c * x)) * hadd
      rwa [heq] at h3
    have htend : Tendsto (fun x : ℝ => -((c * x + 1) / c ^ 2) * Real.exp (-(c * x))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => y ^ 1 * Real.exp (-y)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun x : ℝ => c * x) atTop atTop :=
        Tendsto.const_mul_atTop hc tendsto_id
      have h3 : Tendsto (fun x : ℝ => (c * x) * Real.exp (-(c * x))) atTop (𝓝 0) := by
        exact (h1.comp h2).congr fun x => by simp
      have h4 : Tendsto (fun x : ℝ => Real.exp (-(c * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
      have h5 : Tendsto (fun x : ℝ => -(1 / c ^ 2) * ((c * x) * Real.exp (-(c * x))) -
          (1 / c ^ 2) * Real.exp (-(c * x))) atTop (𝓝 0) := by
        have := (h3.const_mul (-(1 / c ^ 2))).sub (h4.const_mul (1 / c ^ 2))
        simp only [mul_zero, sub_zero] at this
        exact this
      refine h5.congr fun x => by ring
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => hderiv x)
      (by
        -- Integrability of `v₁ * exp (-c * v₁)` on `Ioi 0`
        have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.exp (-(c * x)) :=
          fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le
        exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop)
          (fun x _ => hderiv x) hpos htend)
      htend
    simpa using hint
  -- Compute `∫ t in Ioi 0, 1 / (1 + t^2 - 2*t*cos α) = (π - α) / sin α`
  have hint_t : ∫ t in Ioi (0 : ℝ), (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ = (π - α) / Real.sin α := by
    have hderiv : ∀ t : ℝ, HasDerivAt
        (fun t => (Real.sin α)⁻¹ * Real.arctan ((t - Real.cos α) / Real.sin α))
        (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ t := by
      intro t
      have h1 : HasDerivAt (fun t => (t - Real.cos α) / Real.sin α) (1 / Real.sin α) t := by
        simpa using ((hasDerivAt_id t).sub_const (Real.cos α)).div_const (Real.sin α)
      have h2 := (Real.hasDerivAt_arctan ((t - Real.cos α) / Real.sin α)).comp t h1
      have h3 := ((Real.hasDerivAt_arctan ((t - Real.cos α) / Real.sin α)).comp t h1).const_mul (Real.sin α)⁻¹
      have hsc := Real.sin_sq_add_cos_sq α
      have heq1 : (1 + ((t - Real.cos α) / Real.sin α) ^ 2) * Real.sin α ^ 2 =
          1 + t ^ 2 - 2 * t * Real.cos α := by
        rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsin.ne')]
        nlinarith [hsc]
      have heq2 : (Real.sin α)⁻¹ * (1 / (1 + ((t - Real.cos α) / Real.sin α) ^ 2) * (1 / Real.sin α)) =
          (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ := by
        rw [← heq1, one_div, one_div, mul_inv]
        have hsq : (Real.sin α ^ 2)⁻¹ = (Real.sin α)⁻¹ * (Real.sin α)⁻¹ := by rw [sq, mul_inv]
        rw [hsq]; ring
      exact h3.congr_deriv heq2
    have htend : Tendsto (fun t : ℝ => (Real.sin α)⁻¹ * Real.arctan ((t - Real.cos α) / Real.sin α))
        atTop (𝓝 ((Real.sin α)⁻¹ * (π / 2))) := by
      refine Tendsto.const_mul _ ?_
      refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
      have h1 : Tendsto (fun t : ℝ => t - Real.cos α) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_id
      exact Filter.Tendsto.atTop_div_const hsin h1
    have hval0 : Real.arctan ((0 - Real.cos α) / Real.sin α) = α - π / 2 := by
      have htan : Real.tan (α - π / 2) = (0 - Real.cos α) / Real.sin α := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
        ring
      rw [← htan, Real.arctan_tan (by linarith) (by linarith)]
    have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ := by
      intro t _
      have : 1 + t ^ 2 - 2 * t * Real.cos α = (t - Real.cos α) ^ 2 + Real.sin α ^ 2 := by
        have := Real.sin_sq_add_cos_sq α; nlinarith
      rw [this]; positivity
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ => hderiv t)
      (integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun t _ => hderiv t) hpos htend)
      htend
    rw [hI, hval0]
    field_simp [hsin.ne']; ring
  -- Apply Tonelli (`integral_integral_swap`) using `IntegrableOn` on `Ioi 0 × Ioi 0`
  have hF_nonneg : ∀ p ∈ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), 0 ≤ F p :=
    fun p hp => mul_nonneg (le_of_lt hp.1) (Real.exp_pos _).le
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' (by unfold F; fun_prop : Continuous F).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => ?_, ?_⟩
    · set c := Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos α) / (π * Real.sin α)
      have hc : 0 < c := div_pos (hrad_pos t) (by positivity)
      have hderiv : ∀ x : ℝ, HasDerivAt (fun x => -((c * x + 1) / c ^ 2) * Real.exp (-(c * x)))
          (x * Real.exp (-(c * x))) x := by
        intro x
        have h1 : HasDerivAt (fun x => -((c * x + 1) / c ^ 2)) (-(1 / c)) x := by
          have h0 := (((hasDerivAt_id x).const_mul c).add_const 1).div_const (c ^ 2) |>.neg
          have heq : -(c * 1 / c ^ 2) = -(1 / c) := by
            rw [mul_one, sq, div_mul_eq_div_div, div_self hc.ne']
          rwa [heq] at h0
        have h2 : HasDerivAt (fun x => Real.exp (-(c * x))) (-c * Real.exp (-(c * x))) x := by
          have h0 : HasDerivAt (fun y : ℝ => Real.exp (-(c * y))) (Real.exp (-(c * x)) * -(c * 1)) x :=
            ((hasDerivAt_id x).const_mul c).neg.exp
          have heq : Real.exp (-(c * x)) * -(c * 1) = -c * Real.exp (-(c * x)) := by ring
          rwa [heq] at h0
        have h3 := h1.mul h2
        have heq : -(1 / c) * Real.exp (-(c * x)) + -((c * x + 1) / c ^ 2) * (-c * Real.exp (-(c * x))) =
            x * Real.exp (-(c * x)) := by
          have : -((c * x + 1) / c ^ 2) * (-c) = (c * x + 1) / c := by
            rw [neg_mul_neg, sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hc.ne']
          have hmul : -((c * x + 1) / c ^ 2) * (-c * Real.exp (-(c * x))) =
              ((c * x + 1) / c) * Real.exp (-(c * x)) := by rw [← mul_assoc, this]
          rw [hmul]
          have hadd : -(1 / c) + (c * x + 1) / c = x := by
            rw [neg_add_eq_sub, ← sub_div, add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne']
          linear_combination Real.exp (-(c * x)) * hadd
        rwa [heq] at h3
      have htend : Tendsto (fun x : ℝ => -((c * x + 1) / c ^ 2) * Real.exp (-(c * x))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun x : ℝ => c * x) atTop atTop := Tendsto.const_mul_atTop hc tendsto_id
        have h3 : Tendsto (fun x : ℝ => (c * x) * Real.exp (-(c * x))) atTop (𝓝 0) :=
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h2).congr fun x => by simp
        have h4 : Tendsto (fun x : ℝ => Real.exp (-(c * x))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
        have h5 : Tendsto (fun x : ℝ => -(1 / c ^ 2) * ((c * x) * Real.exp (-(c * x))) -
            (1 / c ^ 2) * Real.exp (-(c * x))) atTop (𝓝 0) := by
          have := (h3.const_mul (-(1 / c ^ 2))).sub (h4.const_mul (1 / c ^ 2))
          simp only [mul_zero, sub_zero] at this; exact this
        exact h5.congr fun x => by ring
      have hi := integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun x _ => hderiv x)
        (fun x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) htend
      refine hi.congr (ae_of_all _ fun v₁ => ?_)
      simp only [F, c]; congr 2; ring
    · have hnorm_eq : ∀ t : ℝ, ∫ v₁ in Ioi (0 : ℝ), ‖F (v₁, t)‖ =
          (π * Real.sin α) ^ 2 * (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ := by
        intro t
        set c := Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos α) / (π * Real.sin α)
        have hc : 0 < c := div_pos (hrad_pos t) (by positivity)
        have hcongr : ∫ v₁ in Ioi (0 : ℝ), ‖F (v₁, t)‖ = ∫ v₁ in Ioi (0 : ℝ), v₁ * Real.exp (-(c * v₁)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v₁ hv₁ => ?_
          rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hv₁) (Real.exp_pos _).le)]
          simp only [F, c]; congr 2; ring
        rw [hcongr, hint_v c hc]
        have hrad_nonneg : 0 ≤ 1 + t ^ 2 - 2 * t * Real.cos α := by
          have := Real.sin_sq_add_cos_sq α
          have : 1 + t ^ 2 - 2 * t * Real.cos α = (t - Real.cos α) ^ 2 + Real.sin α ^ 2 := by nlinarith
          rw [this]; positivity
        simp only [c, div_pow, Real.sq_sqrt hrad_nonneg]
        field_simp [(hrad_pos t).ne', hsin.ne', Real.pi_ne_zero]
      simp_rw [hnorm_eq]
      have hderiv_t : ∀ t : ℝ, HasDerivAt
          (fun t => (Real.sin α)⁻¹ * Real.arctan ((t - Real.cos α) / Real.sin α))
          (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ t := by
        intro t
        have h1 : HasDerivAt (fun t => (t - Real.cos α) / Real.sin α) (1 / Real.sin α) t := by
          simpa using ((hasDerivAt_id t).sub_const (Real.cos α)).div_const (Real.sin α)
        have h3 := ((Real.hasDerivAt_arctan _).comp t h1).const_mul (Real.sin α)⁻¹
        have hsc := Real.sin_sq_add_cos_sq α
        have heq1 : (1 + ((t - Real.cos α) / Real.sin α) ^ 2) * Real.sin α ^ 2 =
            1 + t ^ 2 - 2 * t * Real.cos α := by
          rw [add_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hsin.ne')]
          nlinarith [hsc]
        have heq2 : (Real.sin α)⁻¹ * (1 / (1 + ((t - Real.cos α) / Real.sin α) ^ 2) * (1 / Real.sin α)) =
            (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ := by
          rw [← heq1, one_div, one_div, mul_inv]
          have hsq : (Real.sin α ^ 2)⁻¹ = (Real.sin α)⁻¹ * (Real.sin α)⁻¹ := by rw [sq, mul_inv]
          rw [hsq]; ring
        exact h3.congr_deriv heq2
      have htend_t : Tendsto (fun t : ℝ => (Real.sin α)⁻¹ * Real.arctan ((t - Real.cos α) / Real.sin α))
          atTop (𝓝 ((Real.sin α)⁻¹ * (π / 2))) :=
        Tendsto.const_mul _ ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (Filter.Tendsto.atTop_div_const hsin (tendsto_atTop_add_const_right _ _ tendsto_id)))
      have hi_t := integrableOn_Ioi_deriv_of_nonneg (a := (0 : ℝ))
        ((continuous_const.mul (Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const _))).continuousWithinAt)
        (fun t _ => hderiv_t t)
        (fun t _ => by
          have : 1 + t ^ 2 - 2 * t * Real.cos α = (t - Real.cos α) ^ 2 + Real.sin α ^ 2 := by
            have := Real.sin_sq_add_cos_sq α; nlinarith
          rw [this]; positivity)
        htend_t
      exact hi_t.const_mul _
  rw [integral_integral_swap hF_int]
  have heval : ∀ t : ℝ, ∫ v₁ in Ioi (0 : ℝ), F (v₁, t) =
      (π * Real.sin α) ^ 2 * (1 + t ^ 2 - 2 * t * Real.cos α)⁻¹ := by
    intro t
    set c := Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos α) / (π * Real.sin α)
    have hc : 0 < c := div_pos (hrad_pos t) (by positivity)
    have hcongr : ∫ v₁ in Ioi (0 : ℝ), F (v₁, t) = ∫ v₁ in Ioi (0 : ℝ), v₁ * Real.exp (-(c * v₁)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v₁ _ => ?_
      simp only [F, c]; congr 2; ring
    rw [hcongr, hint_v c hc]
    have hrad_nonneg : 0 ≤ 1 + t ^ 2 - 2 * t * Real.cos α := by
      have : 1 + t ^ 2 - 2 * t * Real.cos α = (t - Real.cos α) ^ 2 + Real.sin α ^ 2 := by
        have := Real.sin_sq_add_cos_sq α; nlinarith
      rw [this]; positivity
    simp only [c, div_pow, Real.sq_sqrt hrad_nonneg]
    rw [one_div, inv_div, div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => heval t)]
  rw [integral_const_mul, hint_t]
  rw [mul_pow, ← mul_div_assoc, div_eq_iff hsin.ne']
  ring

lemma outerIntegral_eq :
    (1 / (2 * π)) * ∫ α in (0 : ℝ)..π, π ^ 2 * (π - α) * Real.sin α = π ^ 2 / 2 := by
  have hderiv : ∀ α : ℝ, HasDerivAt (fun α => -((π - α) * Real.cos α + Real.sin α))
      ((π - α) * Real.sin α) α := by
    intro α
    have h1 : HasDerivAt (fun x : ℝ => π - x) (-1) α := by
      have h0 : HasDerivAt (fun x : ℝ => π - x) (0 - 1) α := (hasDerivAt_const α π).sub (hasDerivAt_id α)
      simpa using h0
    have h2 := h1.mul (Real.hasDerivAt_cos α)
    have h3 := (h2.add (Real.hasDerivAt_sin α)).neg
    have heq : -(-1 * Real.cos α + (π - α) * -Real.sin α + Real.cos α) = (π - α) * Real.sin α := by ring
    rwa [heq] at h3
  have hint : ∫ α in (0 : ℝ)..π, (π - α) * Real.sin α = π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun α _ => hderiv α)
      (((continuous_const.sub continuous_id).mul Real.continuous_sin).intervalIntegrable _ _)]
    simp [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  have h2 : ∫ α in (0 : ℝ)..π, π ^ 2 * (π - α) * Real.sin α =
      π ^ 2 * ∫ α in (0 : ℝ)..π, (π - α) * Real.sin α := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext α; ring
  rw [h2, hint]
  field_simp [Real.pi_ne_zero]


lemma cdot_pt_coe (x : ℝ) : cdot (1 : ℂ) (pt (x : Angle)) = Real.cos (2 * π * x) := by
  rw [pt_coe, cdot]
  have hre : (Complex.exp (2 * π * x * Complex.I)).re = Real.cos (2 * π * x) := by
    have : (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  simp [hre]

lemma cdot_mul_unit (w z₁ z₂ : ℂ) (hw : ‖w‖ = 1) :
    cdot (w * z₁) (w * z₂) = cdot z₁ z₂ := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hw] at this; linarith
  simp only [cdot, Complex.mul_re, Complex.mul_im]
  linear_combination (z₁.re * z₂.re + z₁.im * z₂.im) * hw2

lemma exists_angle_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ∃ φ : Angle, z = (‖z‖ : ℂ) * pt φ := by
  refine ⟨((Complex.arg z / (2 * π) : ℝ) : Angle), ?_⟩
  rw [pt_coe]
  have h1 : (2 * π * (Complex.arg z / (2 * π)) : ℝ) = Complex.arg z := by
    field_simp [Real.pi_ne_zero]
  have h2 : (2 * π * ((Complex.arg z / (2 * π) : ℝ) : ℂ) * Complex.I) =
      (Complex.arg z : ℂ) * Complex.I := by
    have : (2 * π * ((Complex.arg z / (2 * π) : ℝ) : ℂ)) = (Complex.arg z : ℂ) := by
      exact_mod_cast h1
    rw [this]
  rw [h2]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Key integral: `∫ θ : UnitAddCircle, ofReal (volume (Ioo 0 1 ∩ {u | sin(π/2 * u) ≤ ρ * cos(2πθ)})) = ofReal (pSep ρ)`. -/
lemma lintegral_sep_eq_pSep {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∫⁻ θ : Angle, (volume.restrict (Ioo (0 : ℝ) 1))
        {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt θ)} ∂(AddCircle.haarAddCircle (T := 1)) =
      ENNReal.ofReal (pSep ρ) := by
  have hvol : (AddCircle.haarAddCircle (T := 1) : Measure UnitAddCircle) = volume := by
    have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    simp at h; exact h.symm
  have hmp := UnitAddCircle.measurePreserving_mk (-(1 / 2 : ℝ))
  have hadd : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hadd] at hmp
  rw [hvol, ← hmp.map_eq]
  have hmeas_g : Measurable (fun θ : Angle =>
      (volume.restrict (Ioo (0 : ℝ) 1)) {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt θ)}) := by
    have hset : MeasurableSet {p : Angle × ℝ | Real.sin (π / 2 * p.2) ≤ ρ * cdot (1 : ℂ) (pt p.1)} := by
      refine measurableSet_le (by fun_prop) ?_
      have hpt : Continuous pt := by
        unfold pt; exact continuous_subtype_val.comp AddCircle.continuous_toCircle
      have hcd : Continuous (fun θ : Angle => cdot (1 : ℂ) (pt θ)) := by
        unfold cdot; fun_prop
      exact measurable_const.mul (hcd.measurable.comp measurable_fst)
    have heq : (fun θ : Angle =>
        (volume.restrict (Ioo (0 : ℝ) 1)) {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt θ)}) =
        fun θ => ∫⁻ u in Ioo (0 : ℝ) 1,
          ({p : Angle × ℝ | Real.sin (π / 2 * p.2) ≤ ρ * cdot (1 : ℂ) (pt p.1)}).indicator (fun _ => (1 : ℝ≥0∞)) (θ, u) := by
      ext θ
      have hsec : MeasurableSet {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt θ)} :=
        measurableSet_le (by fun_prop) measurable_const
      rw [← lintegral_indicator_one hsec]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      by_cases hu : Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt θ)
      · rw [indicator_of_mem (show u ∈ {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt θ)} from hu),
          indicator_of_mem (show (θ, u) ∈ {p : Angle × ℝ | Real.sin (π / 2 * p.2) ≤ ρ * cdot (1 : ℂ) (pt p.1)} from hu)]; rfl
      · rw [indicator_of_notMem (show u ∉ {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt θ)} from hu),
          indicator_of_notMem (show (θ, u) ∉ {p : Angle × ℝ | Real.sin (π / 2 * p.2) ≤ ρ * cdot (1 : ℂ) (pt p.1)} from hu)]
    rw [heq]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator hset)
  rw [lintegral_map hmeas_g hmp.measurable]
  -- Evaluate the inner measure for each `t ∈ Ioc (-1/2) (1/2)`
  have heval : ∀ t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2),
      (volume.restrict (Ioo (0 : ℝ) 1)) {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * cdot (1 : ℂ) (pt (t : Angle))} =
        if |t| < 1 / 4 then ENNReal.ofReal ((2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t))) else 0 := by
    intro t ht
    rw [cdot_pt_coe]
    split_ifs with hlt
    · have hcos_pos : 0 < Real.cos (2 * π * t) := by
        rw [abs_lt] at hlt
        exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      set a := (2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t))
      have ha0 : 0 ≤ a := by
        have : 0 ≤ ρ * Real.cos (2 * π * t) := mul_nonneg hρ0 hcos_pos.le
        have : 0 ≤ Real.arcsin (ρ * Real.cos (2 * π * t)) := Real.arcsin_nonneg.mpr this
        positivity
      have ha1 : a < 1 := by
        have hlt1 : ρ * Real.cos (2 * π * t) < 1 := by
          calc ρ * Real.cos (2 * π * t) ≤ ρ * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hρ0
            _ = ρ := mul_one _
            _ < 1 := hρ1
        have hasin : Real.arcsin (ρ * Real.cos (2 * π * t)) < π / 2 := by
          rw [← Real.arcsin_one]
          exact Real.strictMonoOn_arcsin ⟨by linarith [mul_nonneg hρ0 hcos_pos.le], hlt1.le⟩
            ⟨by norm_num, le_rfl⟩ hlt1
        have : (2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t)) < (2 / π) * (π / 2) :=
          mul_lt_mul_of_pos_left hasin (by positivity)
        have h1 : (2 / π) * (π / 2) = 1 := by field_simp [Real.pi_ne_zero]
        linarith
      have hset : Ioo (0 : ℝ) 1 ∩ {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * Real.cos (2 * π * t)} = Ioc 0 a := by
        ext u
        simp only [mem_inter_iff, mem_Ioo, mem_setOf_eq, mem_Ioc]
        constructor
        · rintro ⟨⟨hu0, hu1⟩, hle⟩
          refine ⟨hu0, ?_⟩
          have h1 : Real.arcsin (Real.sin (π / 2 * u)) ≤ Real.arcsin (ρ * Real.cos (2 * π * t)) :=
            Real.arcsin_le_arcsin hle
          rw [Real.arcsin_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])] at h1
          have h2 : (2 / π) * (π / 2 * u) ≤ (2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : (2 / π) * (π / 2 * u) = u := by field_simp [Real.pi_ne_zero]
          linarith
        · rintro ⟨hu0, hua⟩
          refine ⟨⟨hu0, lt_of_le_of_lt hua ha1⟩, ?_⟩
          have h1 : π / 2 * u ≤ Real.arcsin (ρ * Real.cos (2 * π * t)) := by
            have : π / 2 * u ≤ π / 2 * a := by nlinarith [Real.pi_pos]
            have h2 : π / 2 * a = Real.arcsin (ρ * Real.cos (2 * π * t)) := by
              simp only [a]; field_simp [Real.pi_ne_zero]
            linarith
          have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by nlinarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two _) h1
          rwa [Real.sin_arcsin (by linarith [mul_nonneg hρ0 hcos_pos.le])
            (by nlinarith [Real.cos_le_one (2 * π * t)])] at h2
      rw [Measure.restrict_apply (measurableSet_le (by fun_prop) measurable_const),
        inter_comm, hset, Real.volume_Ioc, sub_zero]
    · -- `|t| ≥ 1/4` and `t ∈ (-1/2, 1/2]`: `cos(2πt) ≤ 0`!
      have hcos_le : Real.cos (2 * π * t) ≤ 0 := by
        rw [not_lt, le_abs] at hlt
        rcases hlt with hge | hle
        · have h1 : π / 2 ≤ 2 * π * t := by nlinarith [Real.pi_pos]
          have h2 : 2 * π * t ≤ π := by nlinarith [Real.pi_pos, ht.2]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
        · have h1 : π / 2 ≤ -(2 * π * t) := by nlinarith [Real.pi_pos]
          have h2 : -(2 * π * t) ≤ π := by nlinarith [Real.pi_pos, ht.1]
          rw [← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
      have hempty : Ioo (0 : ℝ) 1 ∩ {u : ℝ | Real.sin (π / 2 * u) ≤ ρ * Real.cos (2 * π * t)} = ∅ := by
        ext u; simp only [mem_inter_iff, mem_Ioo, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro ⟨hu0, hu1⟩
        have hsp : 0 < Real.sin (π / 2 * u) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        have hnp : ρ * Real.cos (2 * π * t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0 hcos_le
        linarith
      rw [Measure.restrict_apply (measurableSet_le (by fun_prop) measurable_const),
        inter_comm, hempty, measure_empty]
  rw [setLIntegral_congr_fun measurableSet_Ioc heval]
  -- Integrate `ofReal ((2/π) * arcsin(ρ * cos(2πt)))` over `t ∈ Ioo (-1/4) (1/4)`
  have hcont : Continuous (fun t : ℝ => (2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t))) := by fun_prop
  have hnonneg : ∀ t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4),
      0 ≤ (2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t)) := by
    intro t ht
    have hc : 0 ≤ Real.cos (2 * π * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
    exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (mul_nonneg hρ0 hc))
  have hsub_eq : ∫⁻ t in Ioc (-(1 / 2 : ℝ)) (1 / 2),
      (if |t| < 1 / 4 then ENNReal.ofReal ((2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t))) else 0) =
      ∫⁻ t in Ioo (-(1 / 4 : ℝ)) (1 / 4), ENNReal.ofReal ((2 / π) * Real.arcsin (ρ * Real.cos (2 * π * t))) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)
    · have h1 : |t| < 1 / 4 := abs_lt.mpr ht
      have h2 : t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [indicator_of_mem ht, indicator_of_mem h2, if_pos h1]
    · rw [indicator_of_notMem ht]
      by_cases h2 : t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [indicator_of_mem h2, if_neg (fun h => ht (abs_lt.mp h))]
      · rw [indicator_of_notMem h2]
  rw [hsub_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg)]
  congr 1
  -- Convert `∫ t in Ioo (-1/4) (1/4), ...` to `pSep ρ`
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_const_mul]
  -- Substitute `ψ = 2 * π * t`
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun ψ => Real.arcsin (ρ * Real.cos ψ)) (a := -(1 / 4 : ℝ)) (b := 1 / 4) (c := 2 * π)
  have hleft : (2 * π) * (-(1 / 4 : ℝ)) = -(π / 2) := by ring
  have hright : (2 * π) * (1 / 4 : ℝ) = π / 2 := by ring
  rw [hleft, hright] at hsub
  -- Split `[-π/2, π/2]` into `[-π/2, 0]` and `[0, π/2]` using evenness of `cos`
  have heven : ∫ ψ in (-(π / 2))..(π / 2), Real.arcsin (ρ * Real.cos ψ) =
      2 * ∫ ψ in (0 : ℝ)..(π / 2), Real.arcsin (ρ * Real.cos ψ) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (f := fun ψ => Real.arcsin (ρ * Real.cos ψ)) (a := -(π / 2)) (b := 0) (c := π / 2)
      ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable (μ := volume) _ _)
      ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable (μ := volume) _ _)
    have hneg : ∫ ψ in (-(π / 2))..(0 : ℝ), Real.arcsin (ρ * Real.cos ψ) =
        ∫ ψ in (0 : ℝ)..(π / 2), Real.arcsin (ρ * Real.cos ψ) := by
      have h1 := intervalIntegral.integral_comp_neg (f := fun ψ => Real.arcsin (ρ * Real.cos ψ))
        (a := (0 : ℝ)) (b := π / 2)
      simp only [neg_zero, Real.cos_neg] at h1
      exact h1.symm
    linarith
  rw [hsub (by positivity), heven]
  unfold pSep
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]


lemma tendsto_one_sub_pow_exp {x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto (fun n : ℕ => (n : ℝ) * x n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (1 - x n) ^ (n - 2)) atTop (𝓝 (Real.exp (-a))) := by
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) * x n) / (n : ℝ)) atTop (𝓝 0) :=
      hx.div_atTop tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hne]
  have hlog_div : Tendsto (fun t : ℝ => Real.log (1 - t) / t) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
        have h0 : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) 0 := (hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)
        simpa using h0
      have h2 := h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
      simpa using h2
    have h3 : Tendsto (fun t : ℝ => t⁻¹ * Real.log (1 - t)) (𝓝[≠] 0) (𝓝 (-1)) := by
      simpa [slope_def_field, Real.log_one] using hd.tendsto_slope_zero
    exact h3.congr fun t => by ring
  -- Show `(n - 2) * log (1 - x n) → -a`!
  have hexp_arg : Tendsto (fun n : ℕ => ((n - 2 : ℕ) : ℝ) * Real.log (1 - x n)) atTop (𝓝 (-a)) := by
    -- Handle `x n = 0` or `x n ≠ 0` cleanly via `Real.log (1 - t) = -t + o(t)`
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlog_cont : Tendsto (fun t : ℝ => if t = 0 then (-1 : ℝ) else Real.log (1 - t) / t) (𝓝 0) (𝓝 (-1)) := by
      rw [Metric.tendsto_nhds] at hlog_div ⊢
      intro δ hδ
      rcases eventually_nhdsWithin_iff.mp (hlog_div δ hδ) |> Metric.eventually_nhds_iff.mp with ⟨r, hr, hball⟩
      refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun t ht => ?_⟩
      by_cases ht0 : t = 0
      · simp [ht0, hδ]
      · simp only [if_neg ht0]
        exact hball ht ht0
    have hprod : Tendsto (fun n : ℕ =>
        (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * x n) *
        (if x n = 0 then (-1 : ℝ) else Real.log (1 - x n) / x n)) atTop (𝓝 (1 * a * (-1))) := by
      refine (Tendsto.mul ?_ hx).mul (hlog_cont.comp hx0)
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn]; push_cast; field_simp [hne]
    rw [one_mul, mul_neg_one] at hprod
    filter_upwards [Metric.tendsto_nhds.mp hprod ε hε, eventually_ge_atTop 2] with n hn hge
    have heq : ((n - 2 : ℕ) : ℝ) * Real.log (1 - x n) =
        (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * x n) *
        (if x n = 0 then (-1 : ℝ) else Real.log (1 - x n) / x n) := by
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hxn : x n = 0
      · simp [hxn]
      · rw [if_neg hxn]; field_simp [hne, hxn]
    rwa [heq]
  have hexp := (Real.continuous_exp.tendsto (-a)).comp hexp_arg
  refine hexp.congr' ?_
  filter_upwards [hx0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with n hn
  have h1x : 0 < 1 - x n := by
    have : |x n| < 1 := by simpa [Real.dist_eq] using hn
    linarith [(abs_lt.mp this).2]
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1x, mul_comm]

/-- Helper: `1 - pSep ρ` is in `[0, 1]` and bounded by `exp (-2/π^2 * ρ)`. -/
lemma one_sub_pow_le_exp {p ρ : ℝ} {n : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hge : 2 / π ^ 2 * ρ ≤ p) :
    0 ≤ (1 - p) ^ (n - 2) ∧ (1 - p) ^ (n - 2) ≤ Real.exp (-((n - 2 : ℕ) : ℝ) * (2 / π ^ 2 * ρ)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  refine ⟨pow_nonneg h1p _, ?_⟩
  have hle : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow : (1 - p) ^ (n - 2) ≤ (Real.exp (-p)) ^ (n - 2) := pow_le_pow_left₀ h1p hle _
  rw [← Real.exp_nat_mul] at hpow
  refine hpow.trans (Real.exp_le_exp.mpr ?_)
  have hn0 : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Helper: `exp (-(c * v))` is integrable on `Ioi 0` for `c > 0`. -/
lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun v : ℝ => Real.exp (-(c * v))) (Ioi (0 : ℝ)) volume := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -c⁻¹ * Real.exp (-(c * y))) (Real.exp (-(c * x))) x := by
    intro x
    have h0 : HasDerivAt (fun y : ℝ => Real.exp (-(c * y))) (Real.exp (-(c * x)) * -(c * 1)) x :=
      ((hasDerivAt_id x).const_mul c).neg.exp
    have h1 := h0.const_mul (-c⁻¹)
    have heq : -c⁻¹ * (Real.exp (-(c * x)) * -(c * 1)) = Real.exp (-(c * x)) := by
      have : -c⁻¹ * -c = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ hc.ne']
      linear_combination Real.exp (-(c * x)) * this
    rwa [heq] at h1
  have htend : Tendsto (fun y : ℝ => -c⁻¹ * Real.exp (-(c * y))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.exp (-(c * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hc tendsto_id)
    simpa using h1.const_mul (-c⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg (a := (0 : ℝ))
    (by fun_prop : Continuous (fun y : ℝ => -c⁻¹ * Real.exp (-(c * y)))).continuousWithinAt
    (fun x _ => hderiv x) (fun x _ => (Real.exp_pos _).le) htend


lemma continuous_pt : Continuous pt :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

/-- 8-sector covering of the circle via Euclidean chord ball of radius `1/2`. -/
def dir8 (s : Fin 8) : ℂ := pt (((s.val : ℝ) / 8 : ℝ) : Angle)

def sector8 (s : Fin 8) : Set Angle := {θ : Angle | ‖pt θ - dir8 s‖ ≤ 1 / 2}

lemma measurableSet_sector8 (s : Fin 8) : MeasurableSet (sector8 s) :=
  (isClosed_le ((continuous_pt.sub continuous_const).norm) continuous_const).measurableSet

/-- Every unit complex number lies within `1/2` of some `dir8 s`. -/
lemma exists_dir8_close {u : ℂ} (hu : ‖u‖ = 1) : ∃ s : Fin 8, ‖u - dir8 s‖ ≤ 1 / 2 := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  set t : ℝ := Complex.arg u / (2 * π)
  have hu_eq : u = pt (t : Angle) := by
    rw [pt_coe]
    have h1 : (2 * π * t : ℝ) = Complex.arg u := by simp only [t]; field_simp [Real.pi_ne_zero]
    have h2 : (2 * π * (t : ℂ) * Complex.I) = (Complex.arg u : ℂ) * Complex.I := by
      have : (2 * π * (t : ℂ)) = (Complex.arg u : ℂ) := by exact_mod_cast h1
      rw [this]
    rw [h2]
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this
    exact this.symm
  -- Take `x := Int.fract t ∈ [0, 1)`, so `(x : Angle) = (t : Angle)` and pick `s = ⌊8 * x + 1/2⌋ % 8`
  set x : ℝ := Int.fract t
  have hx0 : 0 ≤ x := Int.fract_nonneg t
  have hx1 : x < 1 := Int.fract_lt_one t
  have hx_ang : (x : Angle) = (t : Angle) := by
    rw [QuotientAddGroup.eq]
    show (-x + t) ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨⌊t⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, x, Int.fract]; ring
  set k : ℕ := Nat.floor (8 * x + 1 / 2)
  have hk_le : k ≤ 8 := by
    have : 8 * x + 1 / 2 < 9 := by linarith
    have hlt : k < 9 := (Nat.floor_lt (by linarith)).mpr this
    omega
  set s : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩
  refine ⟨s, ?_⟩
  rw [hu_eq, ← hx_ang]
  -- Distance on `ℝ / ℤ` between `x` and `k / 8` is `≤ 1 / 16`!
  have hdist_k : |x - (k : ℝ) / 8| ≤ 1 / 16 := by
    have h1 : (k : ℝ) ≤ 8 * x + 1 / 2 := Nat.floor_le (by linarith)
    have h2 : 8 * x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith
  have hs_ang : (((s.val : ℝ) / 8 : ℝ) : Angle) = (((k : ℝ) / 8 : ℝ) : Angle) := by
    rw [QuotientAddGroup.eq]
    show (-((s.val : ℝ) / 8) + (k : ℝ) / 8) ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨(k / 8 : ℕ), ?_⟩
    have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
    have hdivR : (k : ℝ) = 8 * ((k / 8 : ℕ) : ℝ) + ((k % 8 : ℕ) : ℝ) := by exact_mod_cast hdiv
    simp only [s, zsmul_eq_mul, mul_one, Int.cast_natCast]; linarith
  have hnorm_diff : ∀ a b : ℝ, ‖pt (a : Angle) - pt (b : Angle)‖ ≤ 2 * π * |a - b| := by
    intro a b
    have hmul : pt (a : Angle) - pt (b : Angle) =
        pt (b : Angle) * (pt ((a - b : ℝ) : Angle) - 1) := by
      have : (a : Angle) = (b : Angle) + ((a - b : ℝ) : Angle) := by
        rw [← QuotientAddGroup.mk_add]; congr 1; ring
      rw [this, pt_add]; ring
    rw [hmul, norm_mul, norm_pt, one_mul, pt_coe]
    have h1 : (2 * π * ((a - b : ℝ) : ℂ) * Complex.I) = ((2 * π * (a - b) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1]
    have h3 : ‖Complex.exp ((2 * π * (a - b) : ℝ) * Complex.I) - 1‖ ≤ |2 * π * (a - b)| := by
      have hsq : ‖Complex.exp ((2 * π * (a - b) : ℝ) * Complex.I) - 1‖ ^ 2 =
          (2 * Real.sin (π * (a - b))) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
        have hcos : Real.cos (2 * π * (a - b)) = 1 - 2 * Real.sin (π * (a - b)) ^ 2 := by
          have : 2 * π * (a - b) = 2 * (π * (a - b)) := by ring
          rw [this, Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (π * (a - b))]
        have hsc := Real.sin_sq_add_cos_sq (2 * π * (a - b))
        nlinarith [hcos, hsc]
      have habs : ‖Complex.exp ((2 * π * (a - b) : ℝ) * Complex.I) - 1‖ =
          2 * |Real.sin (π * (a - b))| := by
        have hnonneg : 0 ≤ 2 * |Real.sin (π * (a - b))| := by positivity
        nlinarith [sq_abs (Real.sin (π * (a - b))), norm_nonneg (Complex.exp ((2 * π * (a - b) : ℝ) * Complex.I) - 1)]
      rw [habs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have hsin : |Real.sin (π * (a - b))| ≤ |π * (a - b)| := Real.abs_sin_le_abs
      rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
      linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h3
    exact h3
  unfold dir8
  rw [hs_ang]
  calc ‖pt (x : Angle) - pt (((k : ℝ) / 8 : ℝ) : Angle)‖
      ≤ 2 * π * |x - (k : ℝ) / 8| := hnorm_diff x ((k : ℝ) / 8)
    _ ≤ 2 * π * (1 / 16) := by nlinarith [Real.pi_pos]
    _ ≤ 1 / 2 := by linarith [Real.pi_lt_four]

/-- If `u` is unit, `‖u - dir8 s‖ ≤ 1/2`, and `θ ∈ sector8 s`, then `1/2 ≤ cdot u (pt θ)`. -/
lemma half_le_cdot_of_mem_sector8 {u : ℂ} {s : Fin 8} {θ : Angle}
    (hu : ‖u‖ = 1) (hus : ‖u - dir8 s‖ ≤ 1 / 2) (hθ : θ ∈ sector8 s) :
    1 / 2 ≤ cdot u (pt θ) := by
  have htri : ‖u - pt θ‖ ≤ 1 := by
    calc ‖u - pt θ‖ = ‖(u - dir8 s) - (pt θ - dir8 s)‖ := by ring_nf
      _ ≤ ‖u - dir8 s‖ + ‖pt θ - dir8 s‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hus hθ
      _ = 1 := by norm_num
  have hsq : ‖u - pt θ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u - pt θ)]
  have hexp : ‖u - pt θ‖ ^ 2 = ‖u‖ ^ 2 + ‖pt θ‖ ^ 2 - 2 * cdot u (pt θ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cdot]; ring
  rw [hexp, hu, norm_pt] at hsq
  linarith

/-- Each `sector8 s` has Haar measure at least `1/8`. -/
lemma haar_sector8_ge (s : Fin 8) : (8⁻¹ : ℝ≥0∞) ≤ AddCircle.haarAddCircle (T := 1) (sector8 s) := by
  have hvol : (AddCircle.haarAddCircle (T := 1) : Measure UnitAddCircle) = volume := by
    have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    simp at h; exact h.symm
  set a : ℝ := (s.val : ℝ) / 8 - 1 / 16
  have hmp := UnitAddCircle.measurePreserving_mk a
  rw [hvol, ← hmp.measure_preimage (measurableSet_sector8 s).nullMeasurableSet]
  have hsub : Ioc a (a + 1 / 8) ⊆ ((↑) : ℝ → Angle) ⁻¹' sector8 s := by
    intro x hx
    simp only [mem_preimage, sector8, mem_setOf_eq, dir8]
    have hdist : |x - (s.val : ℝ) / 8| ≤ 1 / 16 := by
      simp only [a, mem_Ioc] at hx
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hmul : pt (x : Angle) - pt (((s.val : ℝ) / 8 : ℝ) : Angle) =
        pt (((s.val : ℝ) / 8 : ℝ) : Angle) * (pt ((x - (s.val : ℝ) / 8 : ℝ) : Angle) - 1) := by
      have : (x : Angle) = (((s.val : ℝ) / 8 : ℝ) : Angle) + ((x - (s.val : ℝ) / 8 : ℝ) : Angle) := by
        rw [← QuotientAddGroup.mk_add]; congr 1; ring
      rw [this, pt_add]; ring
    rw [hmul, norm_mul, norm_pt, one_mul, pt_coe]
    have h1 : (2 * π * ((x - (s.val : ℝ) / 8 : ℝ) : ℂ) * Complex.I) =
        ((2 * π * (x - (s.val : ℝ) / 8) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1]
    have hsq : ‖Complex.exp ((2 * π * (x - (s.val : ℝ) / 8) : ℝ) * Complex.I) - 1‖ ^ 2 =
        (2 * Real.sin (π * (x - (s.val : ℝ) / 8))) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
      have hcos : Real.cos (2 * π * (x - (s.val : ℝ) / 8)) =
          1 - 2 * Real.sin (π * (x - (s.val : ℝ) / 8)) ^ 2 := by
        have : 2 * π * (x - (s.val : ℝ) / 8) = 2 * (π * (x - (s.val : ℝ) / 8)) := by ring
        rw [this, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (π * (x - (s.val : ℝ) / 8))]
      have hsc := Real.sin_sq_add_cos_sq (2 * π * (x - (s.val : ℝ) / 8))
      nlinarith [hcos, hsc]
    have habs : ‖Complex.exp ((2 * π * (x - (s.val : ℝ) / 8) : ℝ) * Complex.I) - 1‖ =
        2 * |Real.sin (π * (x - (s.val : ℝ) / 8))| := by
      have hnonneg : 0 ≤ 2 * |Real.sin (π * (x - (s.val : ℝ) / 8))| := by positivity
      nlinarith [sq_abs (Real.sin (π * (x - (s.val : ℝ) / 8))),
        norm_nonneg (Complex.exp ((2 * π * (x - (s.val : ℝ) / 8) : ℝ) * Complex.I) - 1)]
    rw [habs]
    have hsin : |Real.sin (π * (x - (s.val : ℝ) / 8))| ≤ |π * (x - (s.val : ℝ) / 8)| := Real.abs_sin_le_abs
    rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
    calc 2 * |Real.sin (π * (x - (s.val : ℝ) / 8))|
        ≤ 2 * (π * |x - (s.val : ℝ) / 8|) := by linarith
      _ ≤ 2 * (π * (1 / 16)) := by nlinarith [Real.pi_pos]
      _ ≤ 1 / 2 := by linarith [Real.pi_lt_four]
  have hsub2 : Ioc a (a + 1 / 8) ⊆ Ioc a (a + 1) := Ioc_subset_Ioc_right (by linarith)
  calc (8⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    _ = volume (Ioc a (a + 1 / 8)) := by rw [Real.volume_Ioc]; ring_nf
    _ = (volume.restrict (Ioc a (a + 1))) (Ioc a (a + 1 / 8)) := by
        rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub2]
    _ ≤ (volume.restrict (Ioc a (a + 1))) (((↑) : ℝ → Angle) ⁻¹' sector8 s) :=
        measure_mono hsub



-- =========================================================================
-- Glue A: Connecting Geometry, Chord Reparametrization, and the π²/2 Limit
-- =========================================================================

instance : IsProbabilityMeasure chordLaw := by unfold chordLaw; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (configLaw n) := by unfold configLaw; infer_instance

lemma measurable_complex_mk_pair : Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
  have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext ⟨a, b⟩; apply Complex.ext <;> simp
  rw [this]
  exact (Complex.continuous_ofReal.measurable.comp measurable_fst).add
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const)

lemma piFinSuccAbove_symm_apply_same {m : ℕ} {α : Type*} [MeasurableSpace α]
    (j : Fin (m + 1)) (x : α) (rest : Fin m → α) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) j).symm (x, rest) j = x :=
  Fin.insertNth_apply_same (α := fun _ => α) j x rest

lemma piFinSuccAbove_symm_apply_succAbove {m : ℕ} {α : Type*} [MeasurableSpace α]
    (j : Fin (m + 1)) (x : α) (rest : Fin m → α) (i' : Fin m) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) j).symm (x, rest) (j.succAbove i') = rest i' :=
  Fin.insertNth_apply_succAbove (α := fun _ => α) j x rest i'

lemma continuous_foot : Continuous (fun p : Angle × Angle => foot p.1 p.2) := by
  unfold foot; exact ((continuous_pt.comp continuous_fst).add (continuous_pt.comp continuous_snd)).div_const 2

lemma foot_chordFlip (x : Bool × (ℝ × Angle)) :
    foot (chordFlip x).1 (chordFlip x).2 = (Real.sin (π / 2 * x.2.1) : ℂ) * pt x.2.2 := by
  rcases x with ⟨b, u, θ⟩
  cases b
  · exact foot_chordParam u θ
  · simp only [chordFlip, Prod.fst_swap, Prod.snd_swap]
    have hswap : foot (chordParam u θ).2 (chordParam u θ).1 = foot (chordParam u θ).1 (chordParam u θ).2 := by
      simp [foot, add_comm]
    rw [hswap, foot_chordParam]

lemma lineInter_scale {w₁ w₂ : ℂ} {r₁ r₂ a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ccross w₁ w₂ ≠ 0) :
    lineInter ((a : ℂ) * w₁) (a * r₁) ((b : ℂ) * w₂) (b * r₂) = lineInter w₁ r₁ w₂ r₂ := by
  have hcc : ccross ((a : ℂ) * w₁) ((b : ℂ) * w₂) = a * b * ccross w₁ w₂ := by
    simp only [ccross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hcc_ne : ccross ((a : ℂ) * w₁) ((b : ℂ) * w₂) ≠ 0 := by
    rw [hcc]; exact mul_ne_zero (mul_ne_zero ha hb) hc
  symm
  refine eq_lineInter_of_cdot hcc_ne ?_ ?_
  · rw [cdot_smul_right, cdot_lineInter_left hc]
  · rw [cdot_smul_right, cdot_lineInter_right hc]

lemma ccross_smul (a b : ℝ) (w₁ w₂ : ℂ) :
    ccross ((a : ℂ) * w₁) ((b : ℂ) * w₂) = a * b * ccross w₁ w₂ := by
  simp only [ccross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

lemma cdot_pt_sub (θ₁ θ₂ : Angle) :
    cdot (pt θ₁) (pt θ₂) = cdot (1 : ℂ) (pt (θ₂ - θ₁)) := by
  calc cdot (pt θ₁) (pt θ₂)
      = cdot (pt θ₁ * 1) (pt θ₁ * pt (θ₂ - θ₁)) := by rw [mul_one, ← pt_add, add_sub_cancel]
    _ = cdot (1 : ℂ) (pt (θ₂ - θ₁)) := cdot_mul_unit (pt θ₁) 1 (pt (θ₂ - θ₁)) (norm_pt θ₁)

lemma ccross_pt_sub (θ₁ θ₂ : Angle) :
    ccross (pt θ₁) (pt θ₂) = (pt (θ₂ - θ₁)).im := by
  have hmul : ∀ (w z₁ z₂ : ℂ), ‖w‖ = 1 → ccross (w * z₁) (w * z₂) = ccross z₁ z₂ := by
    intro w z₁ z₂ hw
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hw] at this; linarith
    simp only [ccross, Complex.mul_re, Complex.mul_im]
    linear_combination (z₁.re * z₂.im - z₁.im * z₂.re) * hw2
  calc ccross (pt θ₁) (pt θ₂)
      = ccross (pt θ₁ * 1) (pt θ₁ * pt (θ₂ - θ₁)) := by rw [mul_one, ← pt_add, add_sub_cancel]
    _ = ccross (1 : ℂ) (pt (θ₂ - θ₁)) := hmul (pt θ₁) 1 (pt (θ₂ - θ₁)) (norm_pt θ₁)
    _ = (pt (θ₂ - θ₁)).im := by simp [ccross]

lemma pt_im_coe (x : ℝ) : (pt (x : Angle)).im = Real.sin (2 * π * x) := by
  rw [pt_coe]
  have : (2 * π * (x : ℂ) * Complex.I) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

lemma haar_ccross_slice_eq_zero (θ₁ : Angle) :
    AddCircle.haarAddCircle (T := 1) {θ₂ : Angle | ccross (pt θ₁) (pt θ₂) = 0} = 0 := by
  have hvol := haarAddCircle_eq_volume
  rw [hvol]
  have hmeas0 : MeasurableSet {τ : Angle | (pt τ).im = 0} :=
    (isClosed_eq (Complex.continuous_im.comp continuous_pt) continuous_const).measurableSet
  have hset : {θ₂ : Angle | ccross (pt θ₁) (pt θ₂) = 0} =
      (fun τ : Angle => -θ₁ + τ) ⁻¹' {τ : Angle | (pt τ).im = 0} := by
    ext θ₂
    simp only [mem_setOf_eq, mem_preimage, ccross_pt_sub, sub_eq_add_neg, add_comm]
  rw [hset]
  have hmp_add := MeasureTheory.measurePreserving_add_left (volume : Measure UnitAddCircle) (-θ₁)
  rw [hmp_add.measure_preimage hmeas0.nullMeasurableSet]
  have hmp := UnitAddCircle.measurePreserving_mk (0 : ℝ)
  rw [zero_add] at hmp
  rw [← hmp.measure_preimage hmeas0.nullMeasurableSet]
  rw [Measure.restrict_apply (hmeas0.preimage QuotientAddGroup.continuous_mk.measurable)]
  refine measure_mono_null (t := ({1 / 2, 1} : Set ℝ)) (fun t ht => ?_) (Set.Finite.measure_zero (by simp) _)
  rcases ht with ⟨hsin, ht0, ht1⟩
  simp only [mem_preimage, mem_setOf_eq, pt_im_coe] at hsin
  simp only [mem_insert_iff, mem_singleton_iff]
  by_contra hne
  push Not at hne
  rcases lt_or_gt_of_ne hne.1 with hlt | hgt
  · have hpos : 0 < Real.sin (2 * π * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos zero_lt_two Real.pi_pos) ht0) (by nlinarith [Real.pi_pos])
    linarith
  · have hlt1 : t < 1 := lt_of_le_of_ne ht1 hne.2
    have hneg : Real.sin (2 * π * t) < 0 := by
      have : Real.sin (2 * π * t) = -Real.sin (2 * π * t - π) := by
        rw [← Real.sin_add_pi]; congr 1; ring
      rw [this]
      have hpos : 0 < Real.sin (2 * π * t - π) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      linarith
    linarith

lemma measurePreserving_chordFlip_pi (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → Bool × (ℝ × Angle)) (i : Fin n) => chordFlip (x i))
      (Measure.pi fun _ : Fin n => μBool.prod μPair) (configLaw n) := by
  refine ⟨measurable_pi_lambda _ fun i => measurable_chordFlip.comp (measurable_pi_apply i), ?_⟩
  unfold configLaw
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => μBool.prod μPair)
    (f := fun _ => chordFlip) (fun _ => measurable_chordFlip.aemeasurable)
  rw [h1]
  congr 1; funext i; exact measurePreserving_chordFlip.map_eq

lemma pSep_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) : 0 ≤ pSep ρ := by
  unfold pSep
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun ψ hψ => ?_)
  have hc : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_pos], hψ.2⟩
  exact Real.arcsin_nonneg.mpr (mul_nonneg hρ0 hc)

lemma pSep_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : pSep ρ ≤ 1 := by
  unfold pSep
  have hle : ∫ ψ in (0 : ℝ)..(π / 2), Real.arcsin (ρ * Real.cos ψ) ≤
      ∫ ψ in (0 : ℝ)..(π / 2), (π / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((Real.continuous_arcsin.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun ψ _ => Real.arcsin_le_pi_div_two _
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have h1 : (2 / π ^ 2) * (π / 2 * (π / 2)) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hpos : 0 ≤ 2 / π ^ 2 := by positivity
  nlinarith

lemma sin_pi_div_two_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (π / 2 * u) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos (half_pos Real.pi_pos) hu.1) (by nlinarith [Real.pi_pos, hu.2])

lemma sin_pi_div_two_lt_one_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.sin (π / 2 * u) < 1 := by
  rw [← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [Real.pi_pos, hu.1])
    le_rfl (by nlinarith [Real.pi_pos, hu.2])

/-- Separation probability under `chordLaw` for any point `z` with `‖z‖ < 1`. -/
lemma chordLaw_sep_eq {z : ℂ} (hz : ‖z‖ < 1) :
    chordLaw {ab : Angle × Angle | foot ab.1 ab.2 ≠ 0 ∧ cdot z (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2} =
      ENNReal.ofReal (1 - pSep ‖z‖) := by
  set S : Set (Angle × Angle) := {ab | foot ab.1 ab.2 ≠ 0 ∧ cdot z (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {ab : Angle × Angle | foot ab.1 ab.2 ≠ 0} :=
      (isOpen_ne.preimage continuous_foot).measurableSet
    have h2 : MeasurableSet {ab : Angle × Angle | cdot z (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2} :=
      (isOpen_lt (continuous_cdot.comp (continuous_const.prodMk continuous_foot))
        ((continuous_foot.norm).pow 2)).measurableSet
    exact h1.inter h2
  rw [← measurePreserving_chordFlip.measure_preimage hS_meas.nullMeasurableSet]
  set T : Set (ℝ × Angle) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ cdot z (pt p.2) < Real.sin (π / 2 * p.1)}
  have hT_meas : MeasurableSet T :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (measurableSet_lt (continuous_cdot.comp (continuous_const.prodMk (continuous_pt.comp continuous_snd))).measurable
        (by fun_prop))
  have hae_pair : ∀ᵐ p : ℝ × Angle ∂μPair, p.1 ∈ Ioo (0 : ℝ) 1 :=
    MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
  have hae_u : ∀ᵐ x : Bool × (ℝ × Angle) ∂(μBool.prod μPair), x.2.1 ∈ Ioo (0 : ℝ) 1 :=
    MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hae_pair
  have hae_set : (chordFlip ⁻¹' S : Set (Bool × (ℝ × Angle))) =ᵐ[μBool.prod μPair] (univ : Set Bool) ×ˢ T := by
    filter_upwards [hae_u] with ⟨b, u, θ⟩ hu
    refine propext ?_
    change chordFlip (b, u, θ) ∈ S ↔ (b, u, θ) ∈ (univ : Set Bool) ×ˢ T
    simp only [S, mem_setOf_eq, foot_chordFlip, mem_prod, mem_univ, true_and, T]
    have hsp : 0 < Real.sin (π / 2 * u) := sin_pi_div_two_pos_of_mem_Ioo hu
    have hne : ((Real.sin (π / 2 * u) : ℂ) * pt θ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hsp.ne') (by intro h0; have := norm_pt θ; simp [h0] at this)
    rw [cdot_smul_right, norm_mul, Complex.norm_real, norm_pt, mul_one, Real.norm_eq_abs, sq_abs]
    constructor
    · rintro ⟨_, hlt⟩; exact ⟨hu, by nlinarith⟩
    · rintro ⟨_, hlt⟩; exact ⟨hne, by nlinarith⟩
  rw [measure_congr hae_set, Measure.prod_prod, measure_univ, one_mul]
  -- Complement in probability space `μPair`: `μPair T = 1 - μPair Tᶜ`
  have hcomp : μPair T = 1 - μPair {p : ℝ × Angle | Real.sin (π / 2 * p.1) ≤ cdot z (pt p.2)} := by
    set B : Set (ℝ × Angle) := {p | Real.sin (π / 2 * p.1) ≤ cdot z (pt p.2)}
    have hB_meas : MeasurableSet B :=
      measurableSet_le (by fun_prop)
        (continuous_cdot.comp (continuous_const.prodMk (continuous_pt.comp continuous_snd))).measurable
    have hT_eq : (T : Set (ℝ × Angle)) =ᵐ[μPair] Bᶜ := by
      filter_upwards [hae_pair] with p hp
      refine propext ?_
      change p ∈ T ↔ p ∈ Bᶜ
      simp only [T, B, mem_setOf_eq, mem_compl_iff, hp, true_and, not_le]
    have hc : μPair Bᶜ = 1 - μPair B := by
      have := measure_compl hB_meas (measure_ne_top μPair B)
      rwa [measure_univ] at this
    exact (measure_congr hT_eq).trans hc
  rw [hcomp]
  -- Compute `μPair {p | sin (π/2 * p.1) ≤ cdot z (pt p.2)} = ENNReal.ofReal (pSep ‖z‖)`
  have hsep : μPair {p : ℝ × Angle | Real.sin (π / 2 * p.1) ≤ cdot z (pt p.2)} =
      ENNReal.ofReal (pSep ‖z‖) := by
    set B : Set (ℝ × Angle) := {p | Real.sin (π / 2 * p.1) ≤ cdot z (pt p.2)}
    have hB_meas : MeasurableSet B :=
      measurableSet_le (by fun_prop)
        (continuous_cdot.comp (continuous_const.prodMk (continuous_pt.comp continuous_snd))).measurable
    rw [μPair, Measure.prod_apply_symm hB_meas]
    by_cases hz0 : z = 0
    · subst hz0
      have hp0 : pSep 0 = 0 := by simp [pSep]
      rw [norm_zero, hp0, ENNReal.ofReal_zero]
      have hzero_fn : ∀ θ : Angle, μU ((Prod.mk · θ) ⁻¹' B) = 0 := by
        intro θ
        have hsec : MeasurableSet ((Prod.mk · θ) ⁻¹' B) :=
          hB_meas.preimage (measurable_id.prodMk measurable_const)
        have hempty : Ioo (0 : ℝ) 1 ∩ (Prod.mk · θ) ⁻¹' B = ∅ := by
          ext u; simp only [mem_inter_iff, mem_Ioo, mem_preimage, B, mem_setOf_eq,
            cdot, Complex.zero_re, Complex.zero_im, zero_mul, add_zero,
            mem_empty_iff_false, iff_false, not_and, not_le]
          intro hu; exact sin_pi_div_two_pos_of_mem_Ioo hu
        rw [μU, Measure.restrict_apply hsec, inter_comm, hempty, measure_empty]
      simp_rw [hzero_fn, lintegral_zero]
    · rcases exists_angle_of_ne_zero hz0 with ⟨φ, hφ⟩
      have hcd : ∀ θ : Angle, cdot z (pt θ) = ‖z‖ * cdot (1 : ℂ) (pt (θ - φ)) := by
        intro θ; conv_lhs => rw [hφ]
        rw [cdot_smul_left, cdot_pt_sub]
      have hset_eq : ∀ θ : Angle, μU ((Prod.mk · θ) ⁻¹' B) =
          μU {u : ℝ | Real.sin (π / 2 * u) ≤ ‖z‖ * cdot (1 : ℂ) (pt (θ - φ))} := by
        intro θ; congr 1; ext u; simp [B, hcd]
      simp_rw [hset_eq]
      have hvol := haarAddCircle_eq_volume
      rw [hvol]
      have hshift := lintegral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
        (fun θ => μU {u : ℝ | Real.sin (π / 2 * u) ≤ ‖z‖ * cdot (1 : ℂ) (pt (θ - φ))}) φ
      have hcongr : ∀ θ : Angle, (θ + φ) - φ = θ := fun θ => add_sub_cancel_right θ φ
      rw [← hshift]
      simp_rw [hcongr]
      rw [← hvol]
      exact lintegral_sep_eq_pSep (norm_nonneg z) hz
  rw [hsep, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pSep_nonneg (norm_nonneg z))]

/-- General position holds almost surely under `configLaw n`. -/
lemma configLaw_isGood_compl_eq_zero (n : ℕ) : configLaw n {c | ¬ IsGood c} = 0 := by
  let μF := Measure.pi (fun _ : Fin n => μBool.prod μPair)
  let Φ : (Fin n → Bool × (ℝ × Angle)) → (Fin n → Angle × Angle) := fun x i => chordFlip (x i)
  have hmp := measurePreserving_chordFlip_pi n
  -- Suffices to show `μF {x | ¬ IsGood (Φ x)} = 0`!
  have hsub_u : μF {x | ¬ ∀ i : Fin n, (x i).2.1 ∈ Ioo (0 : ℝ) 1} = 0 := by
    have heq : {x : Fin n → Bool × (ℝ × Angle) | ¬ ∀ i : Fin n, (x i).2.1 ∈ Ioo (0 : ℝ) 1} =
        ⋃ i : Fin n, {x | (x i).2.1 ∉ Ioo (0 : ℝ) 1} := by ext x; simp
    rw [heq]
    refine measure_iUnion_null fun i => ?_
    have hproj := MeasureTheory.measurePreserving_eval (fun _ : Fin n => μBool.prod μPair) i
    have hset_m : MeasurableSet {p : Bool × (ℝ × Angle) | p.2.1 ∉ Ioo (0 : ℝ) 1} :=
      (measurableSet_Ioo.compl).preimage (measurable_fst.comp measurable_snd)
    rw [show {x : Fin n → Bool × (ℝ × Angle) | (x i).2.1 ∉ Ioo (0 : ℝ) 1} =
        Function.eval i ⁻¹' {p | p.2.1 ∉ Ioo (0 : ℝ) 1} from rfl]
    rw [hproj.measure_preimage hset_m.nullMeasurableSet]
    have heq2 : {p : Bool × (ℝ × Angle) | p.2.1 ∉ Ioo (0 : ℝ) 1} =
        (univ : Set Bool) ×ˢ ((Ioo (0 : ℝ) 1)ᶜ ×ˢ (univ : Set Angle)) := by ext ⟨b, u, θ⟩; simp
    rw [heq2, Measure.prod_prod, μPair, Measure.prod_prod, μU,
      Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty, zero_mul, mul_zero]
  -- Pairwise non-parallel chords have probability 1
  have hcc0 : ∀ i j : Fin n, i ≠ j →
      μF {x | ccross (pt (x i).2.2) (pt (x j).2.2) = 0} = 0 := by
    intro i j hij
    let S : Set (Fin n → Bool × (ℝ × Angle)) := {x | ccross (pt (x i).2.2) (pt (x j).2.2) = 0}
    have hS : MeasurableSet S :=
      (isClosed_eq (continuous_ccross.comp
        ((continuous_pt.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply i)))).prodMk
         (continuous_pt.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply j))))))
        continuous_const).measurableSet
    rw [← lintegral_indicator_one hS]
    -- Wait: `Fin n` requires `n = m + 1` for `piFinSuccAbove`; get `n = m + 1` from `i : Fin n`!
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hsplit := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μBool.prod μPair) j
      have hS_ind : Measurable (S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)) :=
        measurable_const.indicator hS
      change ∫⁻ a, S.indicator 1 a ∂(Measure.pi fun _ : Fin (m + 1) => μBool.prod μPair) = 0
      rw [← hsplit.symm.map_eq, lintegral_map hS_ind hsplit.symm.measurable]
      rw [lintegral_prod_symm (fun p => S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)
            ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) j).symm p))
        (hS_ind.comp hsplit.symm.measurable).aemeasurable]
      refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun rest => ?_)
      · exact (Measurable.lintegral_prod_left' (hS_ind.comp hsplit.symm.measurable)).aemeasurable
      · -- For fixed `rest`, the `j`-th coordinate `p` only satisfies `ccross (pt θ_i) (pt p.2.2) = 0` on a measure-0 set!
        have hi_ne : ∃ i' : Fin m, j.succAbove i' = i := Fin.exists_succAbove_eq hij
        rcases hi_ne with ⟨i', hi'⟩
        set θ₁ := (rest i').2.2
        have hslice : ∀ p : Bool × (ℝ × Angle),
            S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)
              ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) j).symm (p, rest)) =
              ((univ : Set Bool) ×ˢ ((univ : Set ℝ) ×ˢ {θ₂ : Angle | ccross (pt θ₁) (pt θ₂) = 0})).indicator
                (1 : (Bool × (ℝ × Angle)) → ℝ≥0∞) p := by
          intro ⟨b, u, θ⟩
          have hxi : ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) j).symm ((b, u, θ), rest)) i = rest i' := by
            rw [← hi']; exact piFinSuccAbove_symm_apply_succAbove j (b, u, θ) rest i'
          have hxj : ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) j).symm ((b, u, θ), rest)) j = (b, u, θ) :=
            piFinSuccAbove_symm_apply_same j (b, u, θ) rest
          by_cases hc : ccross (pt θ₁) (pt θ) = 0
          · have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) j).symm ((b, u, θ), rest) ∈ S := by
              simp only [S, mem_setOf_eq, hxi, hxj]; exact hc
            rw [indicator_of_mem h1, indicator_of_mem (show (b, u, θ) ∈ _ by simp [hc])]; rfl
          · have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) j).symm ((b, u, θ), rest) ∉ S := by
              simp only [S, mem_setOf_eq, hxi, hxj]; exact hc
            rw [indicator_of_notMem h1, indicator_of_notMem (show (b, u, θ) ∉ _ by simp [hc])]
        dsimp only
        simp_rw [hslice]
        have hmset : MeasurableSet ((univ : Set Bool) ×ˢ ((univ : Set ℝ) ×ˢ {θ₂ : Angle | ccross (pt θ₁) (pt θ₂) = 0})) :=
          MeasurableSet.univ.prod (MeasurableSet.univ.prod
            (isClosed_eq (continuous_ccross.comp (continuous_const.prodMk continuous_pt)) continuous_const).measurableSet)
        rw [lintegral_indicator_one hmset, Measure.prod_prod, μPair, Measure.prod_prod,
          haar_ccross_slice_eq_zero θ₁, mul_zero, mul_zero]
        rfl
  -- No three chords concurrent has probability 1
  have hconc0 : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      μF {x | (∀ l, (x l).2.1 ∈ Ioo (0 : ℝ) 1) ∧ ccross (pt (x i).2.2) (pt (x j).2.2) ≠ 0 ∧
        cdot (lineInter (pt (x i).2.2) (Real.sin (π / 2 * (x i).2.1))
          (pt (x j).2.2) (Real.sin (π / 2 * (x j).2.1))) (pt (x k).2.2) =
        Real.sin (π / 2 * (x k).2.1)} = 0 := by
    intro i j k hij hik hjk
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      set S : Set (Fin (m + 1) → Bool × (ℝ × Angle)) :=
        {x | (∀ l, (x l).2.1 ∈ Ioo (0 : ℝ) 1) ∧ ccross (pt (x i).2.2) (pt (x j).2.2) ≠ 0 ∧
          cdot (lineInter (pt (x i).2.2) (Real.sin (π / 2 * (x i).2.1))
            (pt (x j).2.2) (Real.sin (π / 2 * (x j).2.1))) (pt (x k).2.2) =
          Real.sin (π / 2 * (x k).2.1)}
      have hS_meas : MeasurableSet S := by
        have h1 : MeasurableSet {x : Fin (m + 1) → Bool × (ℝ × Angle) | ∀ l, (x l).2.1 ∈ Ioo (0 : ℝ) 1} := by
          rw [setOf_forall]; exact MeasurableSet.iInter fun l =>
            measurableSet_Ioo.preimage (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply l)))
        have h2 : MeasurableSet {x : Fin (m + 1) → Bool × (ℝ × Angle) | ccross (pt (x i).2.2) (pt (x j).2.2) ≠ 0} :=
          (isOpen_ne.preimage (continuous_ccross.comp
            ((continuous_pt.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply i)))).prodMk
             (continuous_pt.comp (continuous_snd.comp (continuous_snd.comp (continuous_apply j))))))).measurableSet
        have hmeas_z : Measurable (fun x : Fin (m + 1) → Bool × (ℝ × Angle) =>
            lineInter (pt (x i).2.2) (Real.sin (π / 2 * (x i).2.1))
              (pt (x j).2.2) (Real.sin (π / 2 * (x j).2.1))) := by
          unfold lineInter ccross
          have hwi : Measurable (fun x : Fin (m + 1) → Bool × (ℝ × Angle) => pt (x i).2.2) :=
            continuous_pt.measurable.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))
          have hwj : Measurable (fun x : Fin (m + 1) → Bool × (ℝ × Angle) => pt (x j).2.2) :=
            continuous_pt.measurable.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply j)))
          have hri : Measurable (fun x : Fin (m + 1) → Bool × (ℝ × Angle) => Real.sin (π / 2 * (x i).2.1)) :=
            Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))))
          have hrj : Measurable (fun x : Fin (m + 1) → Bool × (ℝ × Angle) => Real.sin (π / 2 * (x j).2.1)) :=
            Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply j))))
          exact measurable_complex_mk_pair.comp
            ((((hri.mul (Complex.measurable_im.comp hwj)).sub ((Complex.measurable_im.comp hwi).mul hrj)).div
              (((Complex.measurable_re.comp hwi).mul (Complex.measurable_im.comp hwj)).sub
               ((Complex.measurable_im.comp hwi).mul (Complex.measurable_re.comp hwj)))).prodMk
             ((((Complex.measurable_re.comp hwi).mul hrj).sub (hri.mul (Complex.measurable_re.comp hwj))).div
              (((Complex.measurable_re.comp hwi).mul (Complex.measurable_im.comp hwj)).sub
               ((Complex.measurable_im.comp hwi).mul (Complex.measurable_re.comp hwj)))))
        have h3 : MeasurableSet {x : Fin (m + 1) → Bool × (ℝ × Angle) |
            cdot (lineInter (pt (x i).2.2) (Real.sin (π / 2 * (x i).2.1))
              (pt (x j).2.2) (Real.sin (π / 2 * (x j).2.1))) (pt (x k).2.2) =
            Real.sin (π / 2 * (x k).2.1)} :=
          measurableSet_eq_fun
            (continuous_cdot.measurable.comp (hmeas_z.prodMk
              (continuous_pt.measurable.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k))))))
            (Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k)))))
        exact h1.inter (h2.inter h3)
      have hsplit := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μBool.prod μPair) k
      have hS_ind : Measurable (S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)) :=
        measurable_const.indicator hS_meas
      change Measure.pi (fun _ : Fin (m + 1) => μBool.prod μPair) S = 0
      rw [← lintegral_indicator_one hS_meas, ← hsplit.symm.map_eq,
        lintegral_map hS_ind hsplit.symm.measurable]
      rw [lintegral_prod_symm (fun p => S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)
            ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm p))
        (hS_ind.comp hsplit.symm.measurable).aemeasurable]
      refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun rest => ?_)
      · exact (Measurable.lintegral_prod_left' (hS_ind.comp hsplit.symm.measurable)).aemeasurable
      · rcases Fin.exists_succAbove_eq hik with ⟨i', hi'⟩
        rcases Fin.exists_succAbove_eq hjk with ⟨j', hj'⟩
        set z := lineInter (pt (rest i').2.2) (Real.sin (π / 2 * (rest i').2.1))
          (pt (rest j').2.2) (Real.sin (π / 2 * (rest j').2.1))
        have hrest_meas : Measurable (fun p : Bool × (ℝ × Angle) =>
            S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)
              ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm (p, rest))) :=
          hS_ind.comp (hsplit.symm.measurable.comp (measurable_id.prodMk measurable_const))
        dsimp only
        rw [lintegral_prod (fun p : Bool × (ℝ × Angle) =>
            S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)
              ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm (p, rest)))
          hrest_meas.aemeasurable]
        refine (lintegral_eq_zero_iff' (Measurable.lintegral_prod_right' hrest_meas).aemeasurable).mpr (ae_of_all _ fun b => ?_)
        have hb_meas : Measurable (fun q : ℝ × Angle =>
            S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)
              ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, q), rest))) :=
          hrest_meas.comp (measurable_const.prodMk measurable_id)
        dsimp only
        rw [μPair, lintegral_prod_symm (fun q : ℝ × Angle =>
            S.indicator (1 : (Fin (m + 1) → Bool × (ℝ × Angle)) → ℝ≥0∞)
              ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, q), rest)))
          hb_meas.aemeasurable]
        refine (lintegral_eq_zero_iff' (Measurable.lintegral_prod_left' hb_meas).aemeasurable).mpr (ae_of_all _ fun θ => ?_)
        have hsub_u1 : {u : ℝ | (MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest) ∈ S} ⊆
              {u ∈ Ioo (0 : ℝ) 1 | Real.sin (π / 2 * u) = cdot z (pt θ)} := by
            intro u hu
            have hxi : ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest)) i = rest i' := by
              rw [← hi']; exact piFinSuccAbove_symm_apply_succAbove k (b, u, θ) rest i'
            have hxj : ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest)) j = rest j' := by
              rw [← hj']; exact piFinSuccAbove_symm_apply_succAbove k (b, u, θ) rest j'
            have hxk : ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest)) k = (b, u, θ) :=
              piFinSuccAbove_symm_apply_same k (b, u, θ) rest
            have hu1 := hu.1 k; rw [hxk] at hu1
            have hu3 := hu.2.2; rw [hxi, hxj, hxk] at hu3
            exact ⟨hu1, hu3.symm⟩
        have hsubsing : ({u ∈ Ioo (0 : ℝ) 1 | Real.sin (π / 2 * u) = cdot z (pt θ)} : Set ℝ).Subsingleton := by
            intro u₁ h1 u₂ h2
            have heq : Real.sin (π / 2 * u₁) = Real.sin (π / 2 * u₂) := h1.2.trans h2.2.symm
            have hinj := Real.strictMonoOn_sin.injOn
              (show π / 2 * u₁ ∈ Icc (-(π / 2)) (π / 2) from ⟨by nlinarith [Real.pi_pos, h1.1.1], by nlinarith [Real.pi_pos, h1.1.2]⟩)
              (show π / 2 * u₂ ∈ Icc (-(π / 2)) (π / 2) from ⟨by nlinarith [Real.pi_pos, h2.1.1], by nlinarith [Real.pi_pos, h2.1.2]⟩)
              heq
            exact mul_left_cancel₀ (by positivity : (π / 2 : ℝ) ≠ 0) hinj
        have hzero : μU {u ∈ Ioo (0 : ℝ) 1 | Real.sin (π / 2 * u) = cdot z (pt θ)} = 0 :=
            le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hsubsing.measure_zero volume)) bot_le
        have hle : ∫⁻ u, S.indicator 1
              ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest)) ∂μU ≤
              μU {u ∈ Ioo (0 : ℝ) 1 | Real.sin (π / 2 * u) = cdot z (pt θ)} := by
            have hmeas_sec : MeasurableSet {u : ℝ | (MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest) ∈ S} :=
              hS_meas.preimage (hsplit.symm.measurable.comp ((measurable_const.prodMk (measurable_id.prodMk measurable_const)).prodMk measurable_const))
            rw [show ∫⁻ u, S.indicator 1 ((MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest)) ∂μU =
                μU {u : ℝ | (MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest) ∈ S} by
              rw [← lintegral_indicator_one hmeas_sec]
              refine lintegral_congr fun u => ?_
              by_cases hu : (MeasurableEquiv.piFinSuccAbove (fun _ => Bool × (ℝ × Angle)) k).symm ((b, u, θ), rest) ∈ S
              · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ _ from hu)]; rfl
              · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ _ from hu)]]
            exact measure_mono hsub_u1
        exact le_antisymm (hle.trans_eq hzero) bot_le
  -- Now combine via `measurePreserving_chordFlip_pi`!
  have hsub_all : Φ ⁻¹' {c | ¬ IsGood c} ⊆
      {x | ¬ ∀ i : Fin n, (x i).2.1 ∈ Ioo (0 : ℝ) 1} ∪
      (⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {x | ccross (pt (x i).2.2) (pt (x j).2.2) = 0}) ∪
      (⋃ i : Fin n, ⋃ j : Fin n, ⋃ k : Fin n, ⋃ (_ : i ≠ j), ⋃ (_ : i ≠ k), ⋃ (_ : j ≠ k),
        {x | (∀ l, (x l).2.1 ∈ Ioo (0 : ℝ) 1) ∧ ccross (pt (x i).2.2) (pt (x j).2.2) ≠ 0 ∧
          cdot (lineInter (pt (x i).2.2) (Real.sin (π / 2 * (x i).2.1))
            (pt (x j).2.2) (Real.sin (π / 2 * (x j).2.1))) (pt (x k).2.2) =
          Real.sin (π / 2 * (x k).2.1)}) := by
    intro x hx
    by_contra hnot
    simp only [mem_union, mem_iUnion, mem_setOf_eq, not_or, not_exists, not_not] at hnot
    rcases hnot with ⟨⟨hu_all, hcc_all⟩, hconc_all⟩
    apply hx
    have hfoot_eq : ∀ i : Fin n, footOf (Φ x) i = (Real.sin (π / 2 * (x i).2.1) : ℂ) * pt (x i).2.2 :=
      fun i => foot_chordFlip (x i)
    have hr_pos : ∀ i : Fin n, 0 < Real.sin (π / 2 * (x i).2.1) :=
      fun i => sin_pi_div_two_pos_of_mem_Ioo (hu_all i)
    have hr_lt1 : ∀ i : Fin n, Real.sin (π / 2 * (x i).2.1) < 1 :=
      fun i => sin_pi_div_two_lt_one_of_mem_Ioo (hu_all i)
    have hfoot_norm : ∀ i : Fin n, ‖footOf (Φ x) i‖ = Real.sin (π / 2 * (x i).2.1) := by
      intro i; rw [hfoot_eq i, norm_mul, Complex.norm_real, norm_pt, mul_one,
        Real.norm_of_nonneg (hr_pos i).le]
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j k hij hik hjk => ?_⟩
    · intro heq
      have h1 : footOf (Φ x) i = pt (Φ x i).1 := by simp [footOf, foot, heq]
      have h2 : ‖footOf (Φ x) i‖ = 1 := by rw [h1, norm_pt]
      linarith [hfoot_norm i, hr_lt1 i]
    · rw [hfoot_eq i]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hr_pos i).ne')
        (by intro h0; have := norm_pt (x i).2.2; simp [h0] at this)
    · rw [hfoot_eq i, hfoot_eq j, ccross_smul]
      exact mul_ne_zero (mul_ne_zero (hr_pos i).ne' (hr_pos j).ne') (hcc_all i j hij)
    · have hli : lineInter (footOf (Φ x) i) (‖footOf (Φ x) i‖ ^ 2)
          (footOf (Φ x) j) (‖footOf (Φ x) j‖ ^ 2) =
          lineInter (pt (x i).2.2) (Real.sin (π / 2 * (x i).2.1))
            (pt (x j).2.2) (Real.sin (π / 2 * (x j).2.1)) := by
        rw [hfoot_norm i, hfoot_norm j, hfoot_eq i, hfoot_eq j, sq, sq]
        exact lineInter_scale (hr_pos i).ne' (hr_pos j).ne' (hcc_all i j hij)
      rw [hli, hfoot_norm k, hfoot_eq k, cdot_smul_right, sq]
      intro heq
      have heq2 : cdot (lineInter (pt (x i).2.2) (Real.sin (π / 2 * (x i).2.1))
          (pt (x j).2.2) (Real.sin (π / 2 * (x j).2.1))) (pt (x k).2.2) =
          Real.sin (π / 2 * (x k).2.1) := mul_left_cancel₀ (hr_pos k).ne' heq
      exact hconc_all i j k hij hik hjk ⟨hu_all, hcc_all i j hij, heq2⟩
  -- Use `Measure.map` directly (no measurability of `{c | ¬ IsGood c}` needed!)
  rw [← hmp.map_eq, Measure.map_apply_of_aemeasurable hmp.measurable.aemeasurable ?_]
  · refine measure_mono_null hsub_all ?_
    refine measure_union_null (measure_union_null hsub_u ?_) ?_
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => hcc0 i j hij
    · exact measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun k =>
        measure_iUnion_null fun hij => measure_iUnion_null fun hik => measure_iUnion_null fun hjk =>
          hconc0 i j k hij hik hjk
  · -- Show `{c | ¬ IsGood c}` is measurable (its complement `IsGood` is a finite intersection of open sets!)
    have hgood : MeasurableSet {c : Fin n → Angle × Angle | IsGood c} := by
      unfold IsGood
      have h1 : MeasurableSet {c : Fin n → Angle × Angle | ∀ i, pt (c i).1 ≠ pt (c i).2} := by
        rw [setOf_forall]; exact MeasurableSet.iInter fun i =>
          (measurableSet_eq_fun
            (continuous_pt.measurable.comp (measurable_fst.comp (measurable_pi_apply i)))
            (continuous_pt.measurable.comp (measurable_snd.comp (measurable_pi_apply i)))).compl
      have h2 : MeasurableSet {c : Fin n → Angle × Angle | ∀ i, footOf c i ≠ 0} := by
        rw [setOf_forall]; exact MeasurableSet.iInter fun i =>
          (measurableSet_eq_fun (continuous_foot.measurable.comp (measurable_pi_apply i)) measurable_const).compl
      have h3 : MeasurableSet {c : Fin n → Angle × Angle | ∀ i j, i ≠ j → ccross (footOf c i) (footOf c j) ≠ 0} := by
        have : {c : Fin n → Angle × Angle | ∀ i j, i ≠ j → ccross (footOf c i) (footOf c j) ≠ 0} =
            ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {c | ccross (footOf c i) (footOf c j) ≠ 0} := by ext c; simp
        rw [this]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          (isOpen_ne.preimage (continuous_ccross.comp
            ((continuous_foot.comp (continuous_apply i)).prodMk (continuous_foot.comp (continuous_apply j))))).measurableSet
      have h4 : MeasurableSet {c : Fin n → Angle × Angle | ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          cdot (lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c j) (‖footOf c j‖ ^ 2))
            (footOf c k) ≠ ‖footOf c k‖ ^ 2} := by
        have : {c : Fin n → Angle × Angle | ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
            cdot (lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c j) (‖footOf c j‖ ^ 2))
              (footOf c k) ≠ ‖footOf c k‖ ^ 2} =
            ⋂ i, ⋂ j, ⋂ k, ⋂ (_ : i ≠ j), ⋂ (_ : i ≠ k), ⋂ (_ : j ≠ k),
              {c | cdot (lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c j) (‖footOf c j‖ ^ 2))
                (footOf c k) ≠ ‖footOf c k‖ ^ 2} := by ext c; simp
        rw [this]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
          MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
        have hfi : Measurable (fun c : Fin n → Angle × Angle => footOf c i) :=
          continuous_foot.measurable.comp (measurable_pi_apply i)
        have hfj : Measurable (fun c : Fin n → Angle × Angle => footOf c j) :=
          continuous_foot.measurable.comp (measurable_pi_apply j)
        have hfk : Measurable (fun c : Fin n → Angle × Angle => footOf c k) :=
          continuous_foot.measurable.comp (measurable_pi_apply k)
        have hli : Measurable (fun c : Fin n → Angle × Angle =>
            lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c j) (‖footOf c j‖ ^ 2)) := by
          unfold lineInter ccross
          have hri : Measurable (fun c : Fin n → Angle × Angle => ‖footOf c i‖ ^ 2) := (hfi.norm).pow_const 2
          have hrj : Measurable (fun c : Fin n → Angle × Angle => ‖footOf c j‖ ^ 2) := (hfj.norm).pow_const 2
          exact measurable_complex_mk_pair.comp
            ((((hri.mul (Complex.measurable_im.comp hfj)).sub ((Complex.measurable_im.comp hfi).mul hrj)).div
              (((Complex.measurable_re.comp hfi).mul (Complex.measurable_im.comp hfj)).sub
               ((Complex.measurable_im.comp hfi).mul (Complex.measurable_re.comp hfj)))).prodMk
             ((((Complex.measurable_re.comp hfi).mul hrj).sub (hri.mul (Complex.measurable_re.comp hfj))).div
              (((Complex.measurable_re.comp hfi).mul (Complex.measurable_im.comp hfj)).sub
               ((Complex.measurable_im.comp hfi).mul (Complex.measurable_re.comp hfj)))))
        exact (measurableSet_eq_fun (continuous_cdot.measurable.comp (hli.prodMk hfk))
          ((hfk.norm).pow_const 2)).compl
      exact h1.inter (h2.inter (h3.inter h4))
    exact hgood.compl

/-- Exponential tail bound on non-inner central cells: `configLaw n {¬ inner} ≤ 8 * (23/24)^n`. -/
lemma configLaw_not_inner_le (n : ℕ) :
    configLaw n {c | ¬ (centralPoly c ⊆ Metric.ball (0 : ℂ) 1)} ≤
      8 * ((23 : ℝ≥0∞) / 24) ^ n := by
  let μF := Measure.pi (fun _ : Fin n => μBool.prod μPair)
  let Φ : (Fin n → Bool × (ℝ × Angle)) → (Fin n → Angle × Angle) := fun x i => chordFlip (x i)
  have hmp := measurePreserving_chordFlip_pi n
  -- Measurable superset `bad'` of `{¬ inner}` in `Fin n → Angle × Angle`:
  -- some sector `s : Fin 8` is missed by all chords with `0 < ‖foot‖ < 1/2` and `‖foot/‖foot‖ - dir8 s‖ ≤ 1/2`
  let hitC (s : Fin 8) : Set (Angle × Angle) :=
    {ab | 0 < ‖foot ab.1 ab.2‖ ∧ ‖foot ab.1 ab.2‖ < 1 / 2 ∧
      ‖((‖foot ab.1 ab.2‖⁻¹ : ℝ) : ℂ) * foot ab.1 ab.2 - dir8 s‖ ≤ 1 / 2}
  have hhitC_meas : ∀ s : Fin 8, MeasurableSet (hitC s) := fun s =>
    (measurableSet_lt measurable_const continuous_foot.measurable.norm).inter
      ((measurableSet_lt continuous_foot.measurable.norm measurable_const).inter
        (measurableSet_le (((Complex.continuous_ofReal.measurable.comp
          (continuous_foot.measurable.norm.inv)).mul continuous_foot.measurable).sub measurable_const).norm
          measurable_const))
  let bad' : Set (Fin n → Angle × Angle) := ⋃ s : Fin 8, Set.univ.pi (fun _ : Fin n => (hitC s)ᶜ)
  have hbad'_meas : MeasurableSet bad' :=
    MeasurableSet.iUnion fun s => MeasurableSet.univ_pi fun _ => (hhitC_meas s).compl
  have hsub_bad : {c : Fin n → Angle × Angle | ¬ (centralPoly c ⊆ Metric.ball (0 : ℂ) 1)} ⊆ bad' := by
    intro c hc
    by_contra hnot
    simp only [bad', mem_iUnion, Set.mem_pi, mem_univ, true_imp_iff, mem_compl_iff, not_exists, not_forall, not_not] at hnot
    apply hc
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge; push Not at hge
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hge
    set u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hunorm : ‖u‖ = 1 := by simp [u, norm_mul, inv_mul_cancel₀ hzpos.ne']
    rcases exists_dir8_close hunorm with ⟨s, hs⟩
    rcases hnot s with ⟨i, hi_pos, hi_lt, hi_sec⟩
    change 0 < ‖footOf c i‖ at hi_pos
    change ‖footOf c i‖ < 1 / 2 at hi_lt
    change ‖((‖footOf c i‖⁻¹ : ℝ) : ℂ) * footOf c i - dir8 s‖ ≤ 1 / 2 at hi_sec
    set w : ℂ := ((‖footOf c i‖⁻¹ : ℝ) : ℂ) * footOf c i
    have hwnorm : ‖w‖ = 1 := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hi_pos.le)]
      exact inv_mul_cancel₀ hi_pos.ne'
    have htri : ‖u - w‖ ≤ 1 := by
      calc ‖u - w‖ = ‖(u - dir8 s) - (w - dir8 s)‖ := by ring_nf
        _ ≤ ‖u - dir8 s‖ + ‖w - dir8 s‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hs hi_sec
        _ = 1 := by norm_num
    have hsq : ‖u - w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u - w)]
    have hexp : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * cdot u w := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, cdot]; ring
    rw [hexp, hunorm, hwnorm] at hsq
    have hcd_uw : 1 / 2 ≤ cdot u w := by linarith
    have hcd_eq : cdot u w = ‖z‖⁻¹ * (‖footOf c i‖⁻¹ * cdot z (footOf c i)) := by
      simp only [u, w]; rw [cdot_smul_left, cdot_smul_right]
    rw [hcd_eq] at hcd_uw
    have h1 : (1 / 2) * (‖z‖ * ‖footOf c i‖) ≤ cdot z (footOf c i) := by
      have hm := mul_le_mul_of_nonneg_left hcd_uw (mul_nonneg hzpos.le hi_pos.le)
      have hcancel : ‖z‖ * ‖footOf c i‖ * (‖z‖⁻¹ * (‖footOf c i‖⁻¹ * cdot z (footOf c i))) =
          cdot z (footOf c i) := by
        calc ‖z‖ * ‖footOf c i‖ * (‖z‖⁻¹ * (‖footOf c i‖⁻¹ * cdot z (footOf c i)))
            = (‖z‖ * ‖z‖⁻¹) * (‖footOf c i‖ * ‖footOf c i‖⁻¹) * cdot z (footOf c i) := by ring
          _ = cdot z (footOf c i) := by rw [mul_inv_cancel₀ hzpos.ne', mul_inv_cancel₀ hi_pos.ne', one_mul, one_mul]
      linarith
    have hle := mem_iInter.mp hz i
    simp only [mem_setOf_eq] at hle
    have hlt_sq : ‖footOf c i‖ ^ 2 < (1 / 2) * (‖z‖ * ‖footOf c i‖) := by
      have h1' : ‖footOf c i‖ * ‖footOf c i‖ < (1 / 2) * ‖footOf c i‖ := by nlinarith
      have h2' : (1 / 2) * ‖footOf c i‖ ≤ (1 / 2) * (‖z‖ * ‖footOf c i‖) := by nlinarith
      nlinarith
    linarith
  refine (measure_mono hsub_bad).trans ?_
  rw [← hmp.measure_preimage hbad'_meas.nullMeasurableSet]
  let hit (s : Fin 8) : Set (Bool × (ℝ × Angle)) :=
    (univ : Set Bool) ×ˢ (Ioo (0 : ℝ) (1 / 3) ×ˢ sector8 s)
  have hhit_meas : ∀ s : Fin 8, MeasurableSet (hit s) := fun s =>
    MeasurableSet.univ.prod (measurableSet_Ioo.prod (measurableSet_sector8 s))
  have hsub : Φ ⁻¹' bad' ⊆ ⋃ s : Fin 8, Set.univ.pi (fun _ : Fin n => (hit s)ᶜ) := by
    intro x hx
    simp only [bad', mem_preimage, mem_iUnion, Set.mem_pi, mem_univ, true_imp_iff, mem_compl_iff] at hx ⊢
    rcases hx with ⟨s, hs⟩
    refine ⟨s, fun i hi => hs i ?_⟩
    have hui : (x i).2.1 ∈ Ioo (0 : ℝ) (1 / 3) := hi.2.1
    have hθi : (x i).2.2 ∈ sector8 s := hi.2.2
    have hr_pos : 0 < Real.sin (π / 2 * (x i).2.1) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (half_pos Real.pi_pos) hui.1) (by nlinarith [Real.pi_pos, hui.2])
    have hr_lt : Real.sin (π / 2 * (x i).2.1) < 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [Real.pi_pos, hui.1])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hui.2])
    have hfi : foot (Φ x i).1 (Φ x i).2 = (Real.sin (π / 2 * (x i).2.1) : ℂ) * pt (x i).2.2 := foot_chordFlip (x i)
    have hni : ‖foot (Φ x i).1 (Φ x i).2‖ = Real.sin (π / 2 * (x i).2.1) := by
      rw [hfi, norm_mul, Complex.norm_real, norm_pt, mul_one, Real.norm_of_nonneg hr_pos.le]
    refine ⟨by rw [hni]; exact hr_pos, by rw [hni]; exact hr_lt, ?_⟩
    rw [hni, hfi, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr_pos.ne', Complex.ofReal_one, one_mul]
    exact hθi
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hterm : ∀ s : Fin 8, μF (Set.univ.pi fun _ : Fin n => (hit s)ᶜ) ≤ ((23 : ℝ≥0∞) / 24) ^ n := by
    intro s
    rw [Measure.pi_pi]
    have h1 : (μBool.prod μPair) (hit s)ᶜ ≤ (23 : ℝ≥0∞) / 24 := by
      rw [prob_compl_eq_one_sub (hhit_meas s)]
      have hge : (24⁻¹ : ℝ≥0∞) ≤ (μBool.prod μPair) (hit s) := by
        simp only [hit, Measure.prod_prod, measure_univ, one_mul, μPair, μU]
        have hu3 : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) (1 / 3)) = (3⁻¹ : ℝ≥0∞) := by
          rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.mpr (Ioo_subset_Ioo_right (by norm_num)), Real.volume_Ioo, sub_zero,
            one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          simp
        rw [hu3]
        calc (24⁻¹ : ℝ≥0∞) = (3⁻¹ : ℝ≥0∞) * (8⁻¹ : ℝ≥0∞) := by
              rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
          _ ≤ (3⁻¹ : ℝ≥0∞) * AddCircle.haarAddCircle (T := 1) (sector8 s) := by
              gcongr; exact haar_sector8_ge s
      calc (1 : ℝ≥0∞) - (μBool.prod μPair) (hit s) ≤ 1 - 24⁻¹ := tsub_le_tsub_left hge 1
        _ = (23 : ℝ≥0∞) / 24 := by
            rw [ENNReal.div_eq_inv_mul]
            have h24 : (24 : ℝ≥0∞) ≠ 0 := by norm_num
            have h24t : (24 : ℝ≥0∞) ≠ ∞ := by norm_num
            have : (1 : ℝ≥0∞) = 24 * 24⁻¹ := (ENNReal.mul_inv_cancel h24 h24t).symm
            rw [this, show (24 : ℝ≥0∞) = 23 + 1 by norm_num, add_mul, one_mul,
              ENNReal.add_sub_cancel_right (by simp), mul_comm]
    calc ∏ _ : Fin n, (μBool.prod μPair) (hit s)ᶜ
        ≤ ∏ _ : Fin n, ((23 : ℝ≥0∞) / 24) := Finset.prod_le_prod' fun _ _ => h1
      _ = ((23 : ℝ≥0∞) / 24) ^ n := by simp
  calc ∑' s : Fin 8, μF (Set.univ.pi fun _ : Fin n => (hit s)ᶜ)
      ≤ ∑' _ : Fin 8, ((23 : ℝ≥0∞) / 24) ^ n := ENNReal.tsum_le_tsum hterm
    _ = 8 * ((23 : ℝ≥0∞) / 24) ^ n := by simp [tsum_fintype]

/-- Exact formula for `∫⁻ c, vertexCount c ∂configLaw n` for `n ≥ 2`. -/
lemma lintegral_vertexCount_eq (n : ℕ) (hn : 2 ≤ n) :
    ∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n =
      ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) *
      ∫⁻ p₁, ∫⁻ p₂,
        (if ccross (pt p₁.2) (pt p₂.2) ≠ 0 ∧
            ‖lineInter (pt p₁.2) (Real.sin (π / 2 * p₁.1)) (pt p₂.2) (Real.sin (π / 2 * p₂.1))‖ < 1
         then ENNReal.ofReal ((1 - pSep ‖lineInter (pt p₁.2) (Real.sin (π / 2 * p₁.1))
           (pt p₂.2) (Real.sin (π / 2 * p₂.1))‖) ^ (n - 2))
         else 0) ∂μPair ∂μPair := by
  have hvp_meas : ∀ i k : Fin n, MeasurableSet {c : Fin n → Angle × Angle | IsVertexPair c i k} := by
    intro i k
    unfold IsVertexPair
    have hfi : Measurable (fun c : Fin n → Angle × Angle => footOf c i) :=
      continuous_foot.measurable.comp (measurable_pi_apply i)
    have hfk : Measurable (fun c : Fin n → Angle × Angle => footOf c k) :=
      continuous_foot.measurable.comp (measurable_pi_apply k)
    have hli : Measurable (fun c : Fin n → Angle × Angle =>
        lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c k) (‖footOf c k‖ ^ 2)) := by
      unfold lineInter ccross
      have hri := (hfi.norm).pow_const 2
      have hrk := (hfk.norm).pow_const 2
      exact measurable_complex_mk_pair.comp
        ((((hri.mul (Complex.measurable_im.comp hfk)).sub ((Complex.measurable_im.comp hfi).mul hrk)).div
          (((Complex.measurable_re.comp hfi).mul (Complex.measurable_im.comp hfk)).sub
           ((Complex.measurable_im.comp hfi).mul (Complex.measurable_re.comp hfk)))).prodMk
         ((((Complex.measurable_re.comp hfi).mul hrk).sub (hri.mul (Complex.measurable_re.comp hfk))).div
          (((Complex.measurable_re.comp hfi).mul (Complex.measurable_im.comp hfk)).sub
           ((Complex.measurable_im.comp hfi).mul (Complex.measurable_re.comp hfk)))))
    have h1 : MeasurableSet {c : Fin n → Angle × Angle | i ≠ k} := MeasurableSet.const _
    have h2 : MeasurableSet {c : Fin n → Angle × Angle | ‖lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c k) (‖footOf c k‖ ^ 2)‖ < 1} :=
      measurableSet_lt hli.norm measurable_const
    have h3 : MeasurableSet {c : Fin n → Angle × Angle | ∀ j : Fin n, j ≠ i → j ≠ k →
        cdot (lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c k) (‖footOf c k‖ ^ 2)) (footOf c j) < ‖footOf c j‖ ^ 2} := by
      have : {c : Fin n → Angle × Angle | ∀ j : Fin n, j ≠ i → j ≠ k →
          cdot (lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c k) (‖footOf c k‖ ^ 2)) (footOf c j) < ‖footOf c j‖ ^ 2} =
          ⋂ j, ⋂ (_ : j ≠ i), ⋂ (_ : j ≠ k),
            {c | cdot (lineInter (footOf c i) (‖footOf c i‖ ^ 2) (footOf c k) (‖footOf c k‖ ^ 2)) (footOf c j) < ‖footOf c j‖ ^ 2} := by
        ext c; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_lt (continuous_cdot.measurable.comp (hli.prodMk (continuous_foot.measurable.comp (measurable_pi_apply j))))
          (((continuous_foot.measurable.comp (measurable_pi_apply j)).norm).pow_const 2)
    exact h1.inter (h2.inter h3)
  -- Expand `vertexCount c` as finite sum of indicators over `p.1 < p.2`
  let pairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  have hvc_sum : ∀ c : Fin n → Angle × Angle,
      (vertexCount c : ℝ≥0∞) = ∑ p ∈ pairs, ({c | IsVertexPair c p.1 p.2}).indicator 1 c := by
    intro c
    unfold vertexCount
    rw [Finset.card_filter, Nat.cast_sum]
    rw [show (Finset.univ ×ˢ Finset.univ).sum (fun p : Fin n × Fin n => ((if p.1 < p.2 ∧ IsVertexPair c p.1 p.2 then 1 else 0 : ℕ) : ℝ≥0∞)) =
        ∑ p ∈ pairs, ({c | IsVertexPair c p.1 p.2}).indicator 1 c by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hlt : p.1 < p.2
      · by_cases hv : IsVertexPair c p.1 p.2
        · simp [hlt, hv]
        · simp [hlt, hv]
      · simp [hlt]]
  simp_rw [hvc_sum]
  have hm_pairs : ∀ p ∈ pairs, Measurable (({c | IsVertexPair c p.1 p.2}).indicator (1 : (Fin n → Angle × Angle) → ℝ≥0∞)) :=
    fun p _ => measurable_const.indicator (hvp_meas p.1 p.2)
  rw [lintegral_finset_sum pairs hm_pairs]
  -- Symmetry: every `p ∈ pairs` has the same measure as `(0, 1)`!
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hsymm : ∀ p ∈ pairs,
      ∫⁻ c, ({c | IsVertexPair c p.1 p.2}).indicator 1 c ∂configLaw n =
        configLaw n {c | IsVertexPair c i0 i1} := by
    intro p hp
    rw [lintegral_indicator_one (hvp_meas p.1 p.2)]
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := hlt.ne
    -- Build a permutation `σ` with `σ i0 = p.1` and `σ i1 = p.2`
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 p.1
    let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ i1) p.2
    let σ : Equiv.Perm (Fin n) := σ₁.trans σ₂
    have hσ0 : σ i0 = p.1 := by
      simp only [σ, Equiv.trans_apply, σ₁, σ₂, Equiv.swap_apply_left]
      have h1 : σ₁ i1 ≠ p.1 := by
        intro heq; apply hi01.symm
        exact σ₁.injective (by simpa [σ₁] using heq)
      exact Equiv.swap_apply_of_ne_of_ne h1.symm hne
    have hσ1 : σ i1 = p.2 := by
      simp only [σ, Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
    have hmp_perm := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => chordLaw) σ.symm
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Angle × Angle) σ.symm) ⁻¹'
        {c | IsVertexPair c i0 i1} = {c | IsVertexPair c p.1 p.2} := by
      ext c
      have heval : ∀ j : Fin n, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Angle × Angle) σ.symm) c j = c (σ j) := by
        intro j
        simpa only [Equiv.symm_apply_apply] using
          MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Angle × Angle) σ.symm c (σ j)
      simp only [mem_preimage, mem_setOf_eq, IsVertexPair, footOf, heval, hσ0, hσ1]
      constructor
      · rintro ⟨_, hnorm, hall⟩
        refine ⟨hne, hnorm, fun j hj1 hj2 => ?_⟩
        have h1 : σ.symm j ≠ i0 := fun h => hj1 (by rw [← hσ0, ← h, Equiv.apply_symm_apply])
        have h2 : σ.symm j ≠ i1 := fun h => hj2 (by rw [← hσ1, ← h, Equiv.apply_symm_apply])
        simpa [Equiv.apply_symm_apply] using hall (σ.symm j) h1 h2
      · rintro ⟨_, hnorm, hall⟩
        refine ⟨hi01, hnorm, fun j hj1 hj2 => ?_⟩
        exact hall (σ j) (fun h => hj1 (σ.injective (h.trans hσ0.symm)))
          (fun h => hj2 (σ.injective (h.trans hσ1.symm)))
    unfold configLaw
    rw [← hpre, hmp_perm.measure_preimage (hvp_meas i0 i1).nullMeasurableSet]
  rw [Finset.sum_congr rfl hsymm, Finset.sum_const, nsmul_eq_mul]
  -- Count `pairs.card = n * (n - 1) / 2`!
  have hcard : pairs.card = n * (n - 1) / 2 := by
    have h2 : 2 * pairs.card = n * (n - 1) := by
      let pairs2 : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.2 < p.1)
      let diag : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 = p.2)
      have hcard_swap : pairs2.card = pairs.card := by
        refine Finset.card_bij (fun p _ => p.swap)
          (fun p hp => by simp only [pairs, pairs2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp)
          (fun p₁ _ p₂ _ h => Prod.swap_injective h)
          (fun p hp => ⟨p.swap, by simp only [pairs, pairs2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢; exact hp, Prod.swap_swap p⟩)
      have hcard_diag : diag.card = n := by
        refine (Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p₁ h1 p₂ h2 heq => Prod.ext heq (by
            have e1 := (Finset.mem_filter.mp h1).2
            have e2 := (Finset.mem_filter.mp h2).2
            rw [← e1, ← e2, heq]))
          (fun i _ => ⟨(i, i), by simp [diag], rfl⟩)).trans (by simp)
      have hdisj1 : Disjoint pairs pairs2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hdisj2 : Disjoint (pairs ∪ pairs2) diag := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have heq := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with hlt | hgt
        · exact (Finset.mem_filter.mp hlt).2.ne heq
        · exact (Finset.mem_filter.mp hgt).2.ne heq.symm
      have hunion : (pairs ∪ pairs2) ∪ diag = Finset.univ ×ˢ Finset.univ := by
        ext ⟨a, b⟩; simp only [pairs, pairs2, diag, Finset.mem_union, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy a b with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hcard_swap, hcard_diag, Finset.card_product, Finset.card_univ, Fintype.card_fin] at htot
      have hmul : n * n = n * (n - 1) + n := by
        cases n with | zero => omega | succ k => simp [Nat.mul_succ, add_comm]
      omega
    omega
  rw [hcard]
  congr 1
  -- Compute `configLaw n {c | IsVertexPair c i0 i1}` by splitting off indices `0` and `1`!
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmp0 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => chordLaw) (0 : Fin (m + 2))
  have hmp1 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => chordLaw) (0 : Fin (m + 1))
  -- Split `Fin (m + 2)` into `(c₀, (c₁, rest))`
  let S := {c : Fin (m + 2) → Angle × Angle | IsVertexPair c i0 i1}
  have hS : MeasurableSet S := hvp_meas i0 i1
  have hS_ind : Measurable (S.indicator (1 : (Fin (m + 2) → Angle × Angle) → ℝ≥0∞)) :=
    measurable_const.indicator hS
  unfold configLaw
  rw [← lintegral_indicator_one hS, ← hmp0.symm.map_eq,
    lintegral_map hS_ind hmp0.symm.measurable,
    lintegral_prod (fun p => S.indicator (1 : (Fin (m + 2) → Angle × Angle) → ℝ≥0∞)
      ((MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm p))
      (hS_ind.comp hmp0.symm.measurable).aemeasurable]
  have hinner1 : ∀ c₀ : Angle × Angle,
      ∫⁻ v : Fin (m + 1) → Angle × Angle,
        S.indicator 1 ((MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm (c₀, v))
          ∂(Measure.pi fun _ : Fin (m + 1) => chordLaw) =
      ∫⁻ c₁ : Angle × Angle, ∫⁻ w : Fin m → Angle × Angle,
        S.indicator 1 ((MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm
          (c₀, (MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm (c₁, w)))
          ∂(Measure.pi fun _ : Fin m => chordLaw) ∂chordLaw := by
    intro c₀
    have hm1 : Measurable (fun v : Fin (m + 1) → Angle × Angle =>
        S.indicator (1 : (Fin (m + 2) → Angle × Angle) → ℝ≥0∞)
          ((MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm (c₀, v))) :=
      hS_ind.comp (hmp0.symm.measurable.comp (measurable_const.prodMk measurable_id))
    rw [← hmp1.symm.map_eq, lintegral_map hm1 hmp1.symm.measurable,
      lintegral_prod (fun p => S.indicator (1 : (Fin (m + 2) → Angle × Angle) → ℝ≥0∞)
        ((MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm
          (c₀, (MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm p)))
        (hm1.comp hmp1.symm.measurable).aemeasurable]
  simp_rw [hinner1]
  -- Evaluate the inner `Fin m` integral for fixed `(c₀, c₁)`!
  have hinner_w : ∀ c₀ c₁ : Angle × Angle,
      ∫⁻ w : Fin m → Angle × Angle,
        S.indicator 1 ((MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm
          (c₀, (MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm (c₁, w)))
          ∂(Measure.pi fun _ : Fin m => chordLaw) =
      if ‖lineInter (foot c₀.1 c₀.2) (‖foot c₀.1 c₀.2‖ ^ 2) (foot c₁.1 c₁.2) (‖foot c₁.1 c₁.2‖ ^ 2)‖ < 1 then
        (chordLaw {ab : Angle × Angle | cdot (lineInter (foot c₀.1 c₀.2) (‖foot c₀.1 c₀.2‖ ^ 2)
          (foot c₁.1 c₁.2) (‖foot c₁.1 c₁.2‖ ^ 2)) (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2}) ^ m
      else 0 := by
    intro c₀ c₁
    set z := lineInter (foot c₀.1 c₀.2) (‖foot c₀.1 c₀.2‖ ^ 2) (foot c₁.1 c₁.2) (‖foot c₁.1 c₁.2‖ ^ 2)
    have hmem_iff : ∀ w : Fin m → Angle × Angle,
        (MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm
          (c₀, (MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm (c₁, w)) ∈ S ↔
        ‖z‖ < 1 ∧ ∀ j : Fin m, cdot z (foot (w j).1 (w j).2) < ‖foot (w j).1 (w j).2‖ ^ 2 := by
      intro w
      set c := (MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm
        (c₀, (MeasurableEquiv.piFinSuccAbove (fun _ => Angle × Angle) 0).symm (c₁, w))
      have hc0 : c i0 = c₀ := piFinSuccAbove_symm_apply_same (0 : Fin (m + 2)) c₀ _
      have hc1 : c i1 = c₁ := by
        have : i1 = (0 : Fin (m + 2)).succAbove (0 : Fin (m + 1)) := by ext; simp [i1]
        rw [this]
        exact (piFinSuccAbove_symm_apply_succAbove (0 : Fin (m + 2)) c₀ _ (0 : Fin (m + 1))).trans
          (piFinSuccAbove_symm_apply_same (0 : Fin (m + 1)) c₁ w)
      have hcw : ∀ j : Fin m, c ((0 : Fin (m + 2)).succAbove ((0 : Fin (m + 1)).succAbove j)) = w j := by
        intro j
        exact (piFinSuccAbove_symm_apply_succAbove (0 : Fin (m + 2)) c₀ _ ((0 : Fin (m + 1)).succAbove j)).trans
          (piFinSuccAbove_symm_apply_succAbove (0 : Fin (m + 1)) c₁ w j)
      simp only [S, mem_setOf_eq, IsVertexPair, footOf, hc0, hc1]
      constructor
      · rintro ⟨_, hz1, hall⟩
        exact ⟨hz1, fun j => by
          have hj0 : (0 : Fin (m + 2)).succAbove ((0 : Fin (m + 1)).succAbove j) ≠ i0 := Fin.succAbove_ne 0 _
          have hj1 : (0 : Fin (m + 2)).succAbove ((0 : Fin (m + 1)).succAbove j) ≠ i1 := by
            intro heq
            have h1 : i1 = (0 : Fin (m + 2)).succAbove (0 : Fin (m + 1)) := by ext; simp [i1]
            rw [h1] at heq
            exact Fin.succAbove_ne 0 j (Fin.succAbove_right_injective heq)
          have := hall _ hj0 hj1
          rwa [hcw j] at this⟩
      · rintro ⟨hz1, hall⟩
        refine ⟨hi01, hz1, fun l hl0 hl1 => ?_⟩
        have hi0_eq : i0 = (0 : Fin (m + 2)) := by ext; rfl
        rw [hi0_eq] at hl0
        rcases Fin.exists_succAbove_eq hl0 with ⟨l', hl'⟩
        have hl'0 : l' ≠ 0 := by
          intro h0; subst h0; apply hl1; rw [← hl']; ext; simp [i1]
        rcases Fin.exists_succAbove_eq hl'0 with ⟨j, hj⟩
        rw [← hl', ← hj, hcw j]; exact hall j
    split_ifs with hz1
    · have hmeas_w : MeasurableSet (Set.univ.pi fun _ : Fin m =>
          {ab : Angle × Angle | cdot z (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2}) :=
        MeasurableSet.univ_pi fun _ =>
          (isOpen_lt (continuous_cdot.comp (continuous_const.prodMk continuous_foot))
            ((continuous_foot.norm).pow 2)).measurableSet
      rw [show ∫⁻ w, S.indicator 1 _ ∂(Measure.pi fun _ : Fin m => chordLaw) =
          (Measure.pi fun _ : Fin m => chordLaw)
            (Set.univ.pi fun _ : Fin m => {ab : Angle × Angle | cdot z (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2}) by
        rw [← lintegral_indicator_one hmeas_w]
        refine lintegral_congr fun w => ?_
        by_cases hw : ∀ j : Fin m, cdot z (foot (w j).1 (w j).2) < ‖foot (w j).1 (w j).2‖ ^ 2
        · rw [indicator_of_mem ((hmem_iff w).mpr ⟨hz1, hw⟩),
            indicator_of_mem (show w ∈ Set.univ.pi _ by simp [hw])]; rfl
        · rw [indicator_of_notMem (fun h => hw ((hmem_iff w).mp h).2),
            indicator_of_notMem (show w ∉ Set.univ.pi _ by simp [hw])]]
      rw [Measure.pi_pi]; simp
    · refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun w => ?_)
      · exact ((measurable_const.indicator hS).comp
          (hmp0.symm.measurable.comp (measurable_const.prodMk
            (hmp1.symm.measurable.comp (measurable_const.prodMk measurable_id))))).aemeasurable
      · dsimp only
        rw [indicator_of_notMem (fun h => hz1 ((hmem_iff w).mp h).1)]
        rfl
  simp_rw [hinner_w]
  -- Now replace `chordLaw {ab | cdot z (foot ab) < ‖foot ab‖^2}` by `ENNReal.ofReal (1 - pSep ‖z‖)`
  -- (note `foot ab ≠ 0` holds a.s. under `chordLaw`!)
  have hfoot_ne0 : chordLaw {ab : Angle × Angle | foot ab.1 ab.2 = 0} = 0 := by
    have hm0 : MeasurableSet {ab : Angle × Angle | foot ab.1 ab.2 = 0} :=
      (isClosed_eq continuous_foot continuous_const).measurableSet
    rw [← measurePreserving_chordFlip.measure_preimage hm0.nullMeasurableSet]
    refine measure_mono_null (t := (univ : Set Bool) ×ˢ ((Ioo (0 : ℝ) 1)ᶜ ×ˢ (univ : Set Angle))) (fun ⟨b, u, θ⟩ h => ?_) ?_
    · simp only [mem_preimage, mem_setOf_eq, foot_chordFlip] at h
      simp only [mem_prod, mem_univ, true_and, and_true, mem_compl_iff]
      intro hu
      have hsp := sin_pi_div_two_pos_of_mem_Ioo hu
      have hne : ((Real.sin (π / 2 * u) : ℂ) * pt θ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hsp.ne') (by intro h0; have := norm_pt θ; simp [h0] at this)
      exact hne h
    · rw [Measure.prod_prod, μPair, Measure.prod_prod, μU,
        Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty, zero_mul, mul_zero]
  have hsep_clean : ∀ z : ℂ, ‖z‖ < 1 →
      chordLaw {ab : Angle × Angle | cdot z (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2} =
        ENNReal.ofReal (1 - pSep ‖z‖) := by
    intro z hz
    rw [← chordLaw_sep_eq hz]
    refine measure_congr ?_
    have hae : ∀ᵐ ab : Angle × Angle ∂chordLaw, foot ab.1 ab.2 ≠ 0 :=
      ae_iff.mpr (by simpa using hfoot_ne0)
    filter_upwards [hae] with ab hab
    exact propext ⟨fun h => ⟨hab, h⟩, fun h => h.2⟩
  -- Push `(c₀, c₁)` to `(μBool × μPair) × (μBool × μPair)` via `measurePreserving_chordFlip`!
  let G : (Angle × Angle) → (Angle × Angle) → ℝ≥0∞ := fun c₀ c₁ =>
    if ‖lineInter (foot c₀.1 c₀.2) (‖foot c₀.1 c₀.2‖ ^ 2) (foot c₁.1 c₁.2) (‖foot c₁.1 c₁.2‖ ^ 2)‖ < 1 then
      (chordLaw {ab : Angle × Angle | cdot (lineInter (foot c₀.1 c₀.2) (‖foot c₀.1 c₀.2‖ ^ 2)
        (foot c₁.1 c₁.2) (‖foot c₁.1 c₁.2‖ ^ 2)) (foot ab.1 ab.2) < ‖foot ab.1 ab.2‖ ^ 2}) ^ m
    else 0
  have hG_eq : ∀ c₀ c₁, G c₀ c₁ =
      if ‖lineInter (foot c₀.1 c₀.2) (‖foot c₀.1 c₀.2‖ ^ 2) (foot c₁.1 c₁.2) (‖foot c₁.1 c₁.2‖ ^ 2)‖ < 1 then
        ENNReal.ofReal ((1 - pSep ‖lineInter (foot c₀.1 c₀.2) (‖foot c₀.1 c₀.2‖ ^ 2)
          (foot c₁.1 c₁.2) (‖foot c₁.1 c₁.2‖ ^ 2)‖) ^ m)
      else 0 := by
    intro c₀ c₁
    simp only [G]
    split_ifs with hz1
    · rw [hsep_clean _ hz1, ENNReal.ofReal_pow (by linarith [pSep_le_one (norm_nonneg _) hz1.le])]
    · rfl
  change ∫⁻ c₀, ∫⁻ c₁, G c₀ c₁ ∂chordLaw ∂chordLaw = _
  simp_rw [hG_eq]
  -- Map both `chordLaw` integrals to `μBool.prod μPair` and drop `Bool`!
  have hmeas_F : Measurable (fun p : (Angle × Angle) × (Angle × Angle) =>
      if ‖lineInter (foot p.1.1 p.1.2) (‖foot p.1.1 p.1.2‖ ^ 2) (foot p.2.1 p.2.2) (‖foot p.2.1 p.2.2‖ ^ 2)‖ < 1 then
        ENNReal.ofReal ((1 - pSep ‖lineInter (foot p.1.1 p.1.2) (‖foot p.1.1 p.1.2‖ ^ 2)
          (foot p.2.1 p.2.2) (‖foot p.2.1 p.2.2‖ ^ 2)‖) ^ m)
      else 0) := by
    have hf1 : Measurable (fun p : (Angle × Angle) × (Angle × Angle) => foot p.1.1 p.1.2) :=
      continuous_foot.measurable.comp measurable_fst
    have hf2 : Measurable (fun p : (Angle × Angle) × (Angle × Angle) => foot p.2.1 p.2.2) :=
      continuous_foot.measurable.comp measurable_snd
    have hli : Measurable (fun p : (Angle × Angle) × (Angle × Angle) =>
        lineInter (foot p.1.1 p.1.2) (‖foot p.1.1 p.1.2‖ ^ 2) (foot p.2.1 p.2.2) (‖foot p.2.1 p.2.2‖ ^ 2)) := by
      unfold lineInter ccross
      have hr1 := (hf1.norm).pow_const 2
      have hr2 := (hf2.norm).pow_const 2
      exact measurable_complex_mk_pair.comp
        ((((hr1.mul (Complex.measurable_im.comp hf2)).sub ((Complex.measurable_im.comp hf1).mul hr2)).div
          (((Complex.measurable_re.comp hf1).mul (Complex.measurable_im.comp hf2)).sub
           ((Complex.measurable_im.comp hf1).mul (Complex.measurable_re.comp hf2)))).prodMk
         ((((Complex.measurable_re.comp hf1).mul hr2).sub (hr1.mul (Complex.measurable_re.comp hf2))).div
          (((Complex.measurable_re.comp hf1).mul (Complex.measurable_im.comp hf2)).sub
           ((Complex.measurable_im.comp hf1).mul (Complex.measurable_re.comp hf2)))))
    have hpSep_cont : Continuous pSep := by
      unfold pSep
      refine continuous_const.mul ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun ρ ψ => Real.arcsin (ρ * Real.cos ψ))
        (Real.continuous_arcsin.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))) 0 (π / 2)
    exact Measurable.ite (measurableSet_lt hli.norm measurable_const)
      (((measurable_const.sub (hpSep_cont.measurable.comp hli.norm)).pow_const m).ennreal_ofReal)
      measurable_const
  rw [← lintegral_prod _ hmeas_F.aemeasurable]
  have hmp2 := measurePreserving_chordFlip.prod measurePreserving_chordFlip
  rw [← hmp2.map_eq, lintegral_map hmeas_F hmp2.measurable]
  -- Drop both `Bool` coordinates and simplify `lineInter (foot ...) = lineInter (pt ...) (sin ...)` a.e.!
  have hmp_snd : MeasurePreserving (fun p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) => (p.1.2, p.2.2))
      ((μBool.prod μPair).prod (μBool.prod μPair)) (μPair.prod μPair) := by
    have hs1 : MeasurePreserving (Prod.snd : Bool × (ℝ × Angle) → ℝ × Angle) (μBool.prod μPair) μPair :=
      MeasureTheory.measurePreserving_snd
    exact hs1.prod hs1
  have hmeas_H : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) =>
      if ccross (pt q.1.2) (pt q.2.2) ≠ 0 ∧
          ‖lineInter (pt q.1.2) (Real.sin (π / 2 * q.1.1)) (pt q.2.2) (Real.sin (π / 2 * q.2.1))‖ < 1
      then ENNReal.ofReal ((1 - pSep ‖lineInter (pt q.1.2) (Real.sin (π / 2 * q.1.1))
        (pt q.2.2) (Real.sin (π / 2 * q.2.1))‖) ^ m)
      else 0) := by
    have hw1 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => pt q.1.2) :=
      continuous_pt.measurable.comp (measurable_snd.comp measurable_fst)
    have hw2 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => pt q.2.2) :=
      continuous_pt.measurable.comp (measurable_snd.comp measurable_snd)
    have hr1 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => Real.sin (π / 2 * q.1.1)) :=
      Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_fst.comp measurable_fst))
    have hr2 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => Real.sin (π / 2 * q.2.1)) :=
      Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_fst.comp measurable_snd))
    have hli : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) =>
        lineInter (pt q.1.2) (Real.sin (π / 2 * q.1.1)) (pt q.2.2) (Real.sin (π / 2 * q.2.1))) := by
      unfold lineInter ccross
      exact measurable_complex_mk_pair.comp
        ((((hr1.mul (Complex.measurable_im.comp hw2)).sub ((Complex.measurable_im.comp hw1).mul hr2)).div
          (((Complex.measurable_re.comp hw1).mul (Complex.measurable_im.comp hw2)).sub
           ((Complex.measurable_im.comp hw1).mul (Complex.measurable_re.comp hw2)))).prodMk
         ((((Complex.measurable_re.comp hw1).mul hr2).sub (hr1.mul (Complex.measurable_re.comp hw2))).div
          (((Complex.measurable_re.comp hw1).mul (Complex.measurable_im.comp hw2)).sub
           ((Complex.measurable_im.comp hw1).mul (Complex.measurable_re.comp hw2)))))
    have hpSep_cont : Continuous pSep := by
      unfold pSep
      refine continuous_const.mul ?_
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun ρ ψ => Real.arcsin (ρ * Real.cos ψ))
        (Real.continuous_arcsin.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))) 0 (π / 2)
    have hcc_m : MeasurableSet {q : (ℝ × Angle) × (ℝ × Angle) | ccross (pt q.1.2) (pt q.2.2) ≠ 0} :=
      (isOpen_ne.preimage (continuous_ccross.comp
        ((continuous_pt.comp (continuous_snd.comp continuous_fst)).prodMk
         (continuous_pt.comp (continuous_snd.comp continuous_snd))))).measurableSet
    exact Measurable.ite (hcc_m.inter (measurableSet_lt hli.norm measurable_const))
      (((measurable_const.sub (hpSep_cont.measurable.comp hli.norm)).pow_const m).ennreal_ofReal)
      measurable_const
  rw [← lintegral_prod _ hmeas_H.aemeasurable, ← hmp_snd.map_eq, lintegral_map hmeas_H hmp_snd.measurable]
  -- Pointwise a.e. equality on `(μBool × μPair)^2` (where `u₁, u₂ ∈ Ioo 0 1` and `ccross ≠ 0`)!
  have hae_good : ∀ᵐ p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) ∂((μBool.prod μPair).prod (μBool.prod μPair)),
      p.1.2.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2.1 ∈ Ioo (0 : ℝ) 1 ∧ ccross (pt p.1.2.2) (pt p.2.2.2) ≠ 0 := by
    have h1 : ∀ᵐ x : Bool × (ℝ × Angle) ∂(μBool.prod μPair), x.2.1 ∈ Ioo (0 : ℝ) 1 := by
      have h1u : ∀ᵐ u : ℝ ∂μU, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
      have h1p : ∀ᵐ q : ℝ × Angle ∂μPair, q.1 ∈ Ioo (0 : ℝ) 1 :=
        MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae h1u
      exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae h1p
    have h3 : ∀ᵐ p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) ∂((μBool.prod μPair).prod (μBool.prod μPair)),
        ccross (pt p.1.2.2) (pt p.2.2.2) ≠ 0 := by
      rw [ae_iff]
      have hm0 : MeasurableSet {p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) | ¬ ccross (pt p.1.2.2) (pt p.2.2.2) ≠ 0} := by
        simp_rw [not_not]
        exact (isClosed_eq (continuous_ccross.comp
          ((continuous_pt.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
           (continuous_pt.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
          continuous_const).measurableSet
      have hm0_ind : Measurable ({p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) | ¬ ccross (pt p.1.2.2) (pt p.2.2.2) ≠ 0}.indicator
          (1 : ((Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle))) → ℝ≥0∞)) :=
        measurable_const.indicator hm0
      rw [← lintegral_indicator_one hm0, lintegral_prod _ hm0_ind.aemeasurable]
      refine (lintegral_eq_zero_iff (Measurable.lintegral_prod_right' hm0_ind)).mpr (ae_of_all _ fun x₁ => ?_)
      have hsec : ∀ x₂ : Bool × (ℝ × Angle),
          ({p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) | ¬ ccross (pt p.1.2.2) (pt p.2.2.2) ≠ 0}).indicator
            (1 : ((Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle))) → ℝ≥0∞) (x₁, x₂) =
          ((univ : Set Bool) ×ˢ ((univ : Set ℝ) ×ˢ {θ₂ : Angle | ccross (pt x₁.2.2) (pt θ₂) = 0})).indicator
            (1 : (Bool × (ℝ × Angle)) → ℝ≥0∞) x₂ := by
        intro ⟨b, u, θ⟩
        by_cases hc : ccross (pt x₁.2.2) (pt θ) = 0
        · rw [indicator_of_mem (show (x₁, (b, u, θ)) ∈ _ by simp [hc]),
            indicator_of_mem (show (b, u, θ) ∈ _ by simp [hc])]; rfl
        · rw [indicator_of_notMem (show (x₁, (b, u, θ)) ∉ _ by simp [hc]),
            indicator_of_notMem (show (b, u, θ) ∉ _ by simp [hc])]
      dsimp only
      simp_rw [hsec]
      have hm_sl : MeasurableSet ((univ : Set Bool) ×ˢ ((univ : Set ℝ) ×ˢ {θ₂ : Angle | ccross (pt x₁.2.2) (pt θ₂) = 0})) :=
        MeasurableSet.univ.prod (MeasurableSet.univ.prod
          (isClosed_eq (continuous_ccross.comp (continuous_const.prodMk continuous_pt)) continuous_const).measurableSet)
      rw [lintegral_indicator_one hm_sl, Measure.prod_prod, μPair, Measure.prod_prod, haar_ccross_slice_eq_zero x₁.2.2, mul_zero, mul_zero]
      rfl
    have h1' : ∀ᵐ p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) ∂((μBool.prod μPair).prod (μBool.prod μPair)),
        p.1.2.1 ∈ Ioo (0 : ℝ) 1 := MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae h1
    have h2' : ∀ᵐ p : (Bool × (ℝ × Angle)) × (Bool × (ℝ × Angle)) ∂((μBool.prod μPair).prod (μBool.prod μPair)),
        p.2.2.1 ∈ Ioo (0 : ℝ) 1 := MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae h1
    filter_upwards [h1', h2', h3] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩
  refine lintegral_congr_ae ?_
  filter_upwards [hae_good] with ⟨p₁, p₂⟩ ⟨hu1, hu2, hcc⟩
  have hr1 : 0 < Real.sin (π / 2 * p₁.2.1) := sin_pi_div_two_pos_of_mem_Ioo hu1
  have hr2 : 0 < Real.sin (π / 2 * p₂.2.1) := sin_pi_div_two_pos_of_mem_Ioo hu2
  have hf1 : foot (chordFlip p₁).1 (chordFlip p₁).2 = (Real.sin (π / 2 * p₁.2.1) : ℂ) * pt p₁.2.2 := foot_chordFlip p₁
  have hf2 : foot (chordFlip p₂).1 (chordFlip p₂).2 = (Real.sin (π / 2 * p₂.2.1) : ℂ) * pt p₂.2.2 := foot_chordFlip p₂
  have hn1 : ‖foot (chordFlip p₁).1 (chordFlip p₁).2‖ = Real.sin (π / 2 * p₁.2.1) := by
    rw [hf1, norm_mul, Complex.norm_real, norm_pt, mul_one, Real.norm_of_nonneg hr1.le]
  have hn2 : ‖foot (chordFlip p₂).1 (chordFlip p₂).2‖ = Real.sin (π / 2 * p₂.2.1) := by
    rw [hf2, norm_mul, Complex.norm_real, norm_pt, mul_one, Real.norm_of_nonneg hr2.le]
  have hli : lineInter (foot (chordFlip p₁).1 (chordFlip p₁).2) (‖foot (chordFlip p₁).1 (chordFlip p₁).2‖ ^ 2)
      (foot (chordFlip p₂).1 (chordFlip p₂).2) (‖foot (chordFlip p₂).1 (chordFlip p₂).2‖ ^ 2) =
      lineInter (pt p₁.2.2) (Real.sin (π / 2 * p₁.2.1)) (pt p₂.2.2) (Real.sin (π / 2 * p₂.2.1)) := by
    rw [hn1, hn2, hf1, hf2, sq, sq]
    exact lineInter_scale hr1.ne' hr2.ne' hcc
  simp only [Prod.map_apply, hli]
  simp [hcc]

abbrev μV : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
abbrev μA : Measure (Angle × Angle) := (AddCircle.haarAddCircle (T := 1)).prod (AddCircle.haarAddCircle (T := 1))
abbrev μAll : Measure ((ℝ × ℝ) × (Angle × Angle)) := μV.prod μA

def vcH (n : ℕ) (x : (ℝ × ℝ) × (Angle × Angle)) : ℝ :=
  let v₁ := x.1.1; let v₂ := x.1.2; let θ₁ := x.2.1; let θ₂ := x.2.2
  let z := lineInter (pt θ₁) (Real.sin (π / 2 * (v₁ / (n : ℝ)))) (pt θ₂) (Real.sin (π / 2 * (v₂ / (n : ℝ))))
  if v₁ < (n : ℝ) ∧ v₂ < (n : ℝ) ∧ ccross (pt θ₁) (pt θ₂) ≠ 0 ∧ ‖z‖ < 1 then
    (1 - pSep ‖z‖) ^ (n - 2)
  else 0

def vcHlim (x : (ℝ × ℝ) × (Angle × Angle)) : ℝ :=
  let v₁ := x.1.1; let v₂ := x.1.2; let θ₁ := x.2.1; let θ₂ := x.2.2
  if ccross (pt θ₁) (pt θ₂) ≠ 0 then
    Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * cdot (pt θ₁) (pt θ₂)) / |ccross (pt θ₁) (pt θ₂)|)
  else 0

def vcB (x : (ℝ × ℝ) × (Angle × Angle)) : ℝ :=
  Real.exp (-(1 / (2 * π ^ 2) * x.1.1)) * Real.exp (-(1 / (2 * π ^ 2) * x.1.2))

def vcF (n : ℕ) (u₁ u₂ : ℝ) (θ₁ θ₂ : Angle) : ℝ≥0∞ :=
  if ccross (pt θ₁) (pt θ₂) ≠ 0 ∧
      ‖lineInter (pt θ₁) (Real.sin (π / 2 * u₁)) (pt θ₂) (Real.sin (π / 2 * u₂))‖ < 1
  then ENNReal.ofReal ((1 - pSep ‖lineInter (pt θ₁) (Real.sin (π / 2 * u₁))
    (pt θ₂) (Real.sin (π / 2 * u₂))‖) ^ (n - 2))
  else 0

lemma vcB_integrable : Integrable vcB μAll := by
  have h1 : Integrable (fun v : ℝ => Real.exp (-(1 / (2 * π ^ 2) * v))) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_neg_mul_Ioi (by positivity)
  have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (-(1 / (2 * π ^ 2) * p.1)) * Real.exp (-(1 / (2 * π ^ 2) * p.2))) μV :=
    h1.mul_prod h1
  have h3 : Integrable (fun _ : Angle × Angle => (1 : ℝ)) μA := integrable_const 1
  exact (h2.mul_prod h3).congr (ae_of_all _ fun ⟨⟨v₁, v₂⟩, _⟩ => by simp [vcB])
lemma vcH_meas : ∀ n : ℕ, AEStronglyMeasurable (vcH n) μAll := by
  intro n
  have hw1 : Measurable (fun x : (ℝ × ℝ) × (Angle × Angle) => pt x.2.1) :=
    continuous_pt.measurable.comp (measurable_fst.comp measurable_snd)
  have hw2 : Measurable (fun x : (ℝ × ℝ) × (Angle × Angle) => pt x.2.2) :=
    continuous_pt.measurable.comp (measurable_snd.comp measurable_snd)
  have hr1 : Measurable (fun x : (ℝ × ℝ) × (Angle × Angle) => Real.sin (π / 2 * (x.1.1 / (n : ℝ)))) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul ((measurable_fst.comp measurable_fst).div_const _))
  have hr2 : Measurable (fun x : (ℝ × ℝ) × (Angle × Angle) => Real.sin (π / 2 * (x.1.2 / (n : ℝ)))) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul ((measurable_snd.comp measurable_fst).div_const _))
  have hli : Measurable (fun x : (ℝ × ℝ) × (Angle × Angle) =>
      lineInter (pt x.2.1) (Real.sin (π / 2 * (x.1.1 / (n : ℝ)))) (pt x.2.2) (Real.sin (π / 2 * (x.1.2 / (n : ℝ))))) := by
    unfold lineInter ccross
    exact measurable_complex_mk_pair.comp
      ((((hr1.mul (Complex.measurable_im.comp hw2)).sub ((Complex.measurable_im.comp hw1).mul hr2)).div
        (((Complex.measurable_re.comp hw1).mul (Complex.measurable_im.comp hw2)).sub
         ((Complex.measurable_im.comp hw1).mul (Complex.measurable_re.comp hw2)))).prodMk
       ((((Complex.measurable_re.comp hw1).mul hr2).sub (hr1.mul (Complex.measurable_re.comp hw2))).div
        (((Complex.measurable_re.comp hw1).mul (Complex.measurable_im.comp hw2)).sub
         ((Complex.measurable_im.comp hw1).mul (Complex.measurable_re.comp hw2)))))
  have hpSep_cont : Continuous pSep := by
    unfold pSep
    refine continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ ψ => Real.arcsin (ρ * Real.cos ψ))
      (Real.continuous_arcsin.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))) 0 (π / 2)
  have hcond : MeasurableSet {x : (ℝ × ℝ) × (Angle × Angle) |
      x.1.1 < (n : ℝ) ∧ x.1.2 < (n : ℝ) ∧ ccross (pt x.2.1) (pt x.2.2) ≠ 0 ∧
      ‖lineInter (pt x.2.1) (Real.sin (π / 2 * (x.1.1 / (n : ℝ)))) (pt x.2.2) (Real.sin (π / 2 * (x.1.2 / (n : ℝ))))‖ < 1} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const).inter
      ((measurableSet_lt (measurable_snd.comp measurable_fst) measurable_const).inter
        (((isOpen_ne.preimage (continuous_ccross.comp
          ((continuous_pt.comp (continuous_fst.comp continuous_snd)).prodMk
           (continuous_pt.comp (continuous_snd.comp continuous_snd))))).measurableSet).inter
          (measurableSet_lt hli.norm measurable_const)))
  exact (Measurable.ite hcond ((measurable_const.sub (hpSep_cont.measurable.comp hli.norm)).pow_const (n - 2))
    measurable_const).aestronglyMeasurable
lemma vcH_dom : ∀ n : ℕ, 4 ≤ n → ∀ᵐ x ∂μAll, ‖vcH n x‖ ≤ vcB x := by
  intro n hn
  have hv_pos' : ∀ᵐ x : (ℝ × ℝ) × (Angle × Angle) ∂μAll, 0 < x.1.1 ∧ 0 < x.1.2 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂μV, 0 < p.1 ∧ 0 < p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p h1 h2
      exact ⟨h1, h2⟩
    exact Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [hv_pos'] with ⟨⟨v₁, v₂⟩, ⟨θ₁, θ₂⟩⟩ ⟨hv₁, hv₂⟩
  simp only [vcH, vcB]
  split_ifs with hc
  · rcases hc with ⟨hv1n, hv2n, hcc, hz1⟩
    set z := lineInter (pt θ₁) (Real.sin (π / 2 * (v₁ / (n : ℝ)))) (pt θ₂) (Real.sin (π / 2 * (v₂ / (n : ℝ))))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr1_ge : v₁ / (n : ℝ) ≤ Real.sin (π / 2 * (v₁ / (n : ℝ))) := by
      have h1 := Real.mul_le_sin (x := π / 2 * (v₁ / (n : ℝ))) (by positivity)
        (by have : v₁ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hv1n.le; nlinarith [Real.pi_pos])
      have h2 : 2 / π * (π / 2 * (v₁ / (n : ℝ))) = v₁ / (n : ℝ) := by field_simp [Real.pi_ne_zero]
      linarith
    have hr2_ge : v₂ / (n : ℝ) ≤ Real.sin (π / 2 * (v₂ / (n : ℝ))) := by
      have h1 := Real.mul_le_sin (x := π / 2 * (v₂ / (n : ℝ))) (by positivity)
        (by have : v₂ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hv2n.le; nlinarith [Real.pi_pos])
      have h2 : 2 / π * (π / 2 * (v₂ / (n : ℝ))) = v₂ / (n : ℝ) := by field_simp [Real.pi_ne_zero]
      linarith
    have hz_ge1 : Real.sin (π / 2 * (v₁ / (n : ℝ))) ≤ ‖z‖ := by
      have := cdot_le_norm_mul_norm z (pt θ₁)
      rw [cdot_lineInter_left hcc, norm_pt, mul_one] at this; exact this
    have hz_ge2 : Real.sin (π / 2 * (v₂ / (n : ℝ))) ≤ ‖z‖ := by
      have := cdot_le_norm_mul_norm z (pt θ₂)
      rw [cdot_lineInter_right hcc, norm_pt, mul_one] at this; exact this
    have hz_avg : (v₁ + v₂) / (2 * (n : ℝ)) ≤ ‖z‖ := by
      have : v₁ / (n : ℝ) + v₂ / (n : ℝ) ≤ 2 * ‖z‖ := by linarith
      rw [← add_div] at this
      have : (v₁ + v₂) / (2 * (n : ℝ)) = ((v₁ + v₂) / (n : ℝ)) / 2 := by ring
      linarith
    have hp_ge := pSep_ge (norm_nonneg z) hz1.le
    have hbd := one_sub_pow_le_exp (n := n) (pSep_nonneg (norm_nonneg z)) (pSep_le_one (norm_nonneg z) hz1.le) hp_ge
    rw [Real.norm_of_nonneg hbd.1]
    refine hbd.2.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hn2 : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : (1 / (2 * π ^ 2)) * (v₁ + v₂) ≤ ((n - 2 : ℕ) : ℝ) * (2 / π ^ 2 * ‖z‖) := by
      have hstep1 : (1 / (2 * π ^ 2)) * (v₁ + v₂) = ((n : ℝ) / 2) * (2 / π ^ 2 * ((v₁ + v₂) / (2 * (n : ℝ)))) := by
        field_simp [Real.pi_ne_zero, hn_pos.ne']
      rw [hstep1]
      refine mul_le_mul hn2 (mul_le_mul_of_nonneg_left hz_avg (by positivity))
        (by positivity) (Nat.cast_nonneg _)
    linarith
  · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
lemma vc_scale_1d (n : ℕ) (hn_pos : (0 : ℝ) < (n : ℝ)) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u in Ioo (0 : ℝ) 1, g u =
      ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ v in Ioi (0 : ℝ), if v < (n : ℝ) then g (v / (n : ℝ)) else 0 := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
  have hcomp := lintegral_comp_mul_left_real (a := (n : ℝ)⁻¹) (inv_ne_zero hn_pos.ne')
    (g := (Ioo (0 : ℝ) 1).indicator g) (hg.indicator measurableSet_Ioo)
  rw [inv_inv, abs_of_pos hn_pos] at hcomp
  have hinv_cancel : ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (n : ℝ) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]
  have hstep : ∫⁻ u, (Ioo (0 : ℝ) 1).indicator g u =
      ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ v, (Ioo (0 : ℝ) 1).indicator g ((n : ℝ)⁻¹ * v) := by
    rw [hcomp, ← mul_assoc, hinv_cancel, one_mul]
  rw [hstep]
  congr 1
  refine lintegral_congr fun v => ?_
  have hdiv : (n : ℝ)⁻¹ * v = v / (n : ℝ) := by ring
  rw [hdiv]
  by_cases hv0 : v ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hv0]
    by_cases hvn : v < (n : ℝ)
    · have hmem : v / (n : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hv0 hn_pos, (div_lt_one hn_pos).mpr hvn⟩
      rw [if_pos hvn, indicator_of_mem hmem]
    · have hnot : v / (n : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => hvn ((div_lt_one hn_pos).mp h.2)
      rw [if_neg hvn, indicator_of_notMem hnot]
  · have hnot : v / (n : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => hv0 ((div_pos_iff_of_pos_right hn_pos).mp h.1)
    rw [indicator_of_notMem hv0, indicator_of_notMem hnot]

lemma vcF_measurable (n : ℕ) : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => (vcF n) q.1.1 q.2.1 q.1.2 q.2.2) := by
  unfold vcF
  have hw1 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => pt q.1.2) :=
    continuous_pt.measurable.comp (measurable_snd.comp measurable_fst)
  have hw2 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => pt q.2.2) :=
    continuous_pt.measurable.comp (measurable_snd.comp measurable_snd)
  have hr1 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => Real.sin (π / 2 * q.1.1)) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_fst.comp measurable_fst))
  have hr2 : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) => Real.sin (π / 2 * q.2.1)) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_fst.comp measurable_snd))
  have hli : Measurable (fun q : (ℝ × Angle) × (ℝ × Angle) =>
      lineInter (pt q.1.2) (Real.sin (π / 2 * q.1.1)) (pt q.2.2) (Real.sin (π / 2 * q.2.1))) := by
    unfold lineInter ccross
    exact measurable_complex_mk_pair.comp
      ((((hr1.mul (Complex.measurable_im.comp hw2)).sub ((Complex.measurable_im.comp hw1).mul hr2)).div
        (((Complex.measurable_re.comp hw1).mul (Complex.measurable_im.comp hw2)).sub
         ((Complex.measurable_im.comp hw1).mul (Complex.measurable_re.comp hw2)))).prodMk
       ((((Complex.measurable_re.comp hw1).mul hr2).sub (hr1.mul (Complex.measurable_re.comp hw2))).div
        (((Complex.measurable_re.comp hw1).mul (Complex.measurable_im.comp hw2)).sub
         ((Complex.measurable_im.comp hw1).mul (Complex.measurable_re.comp hw2)))))
  have hpSep_cont : Continuous pSep := by
    unfold pSep
    refine continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ ψ => Real.arcsin (ρ * Real.cos ψ))
      (Real.continuous_arcsin.comp (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))) 0 (π / 2)
  have hcc_m : MeasurableSet {q : (ℝ × Angle) × (ℝ × Angle) | ccross (pt q.1.2) (pt q.2.2) ≠ 0} :=
    (isOpen_ne.preimage (continuous_ccross.comp
      ((continuous_pt.comp (continuous_snd.comp continuous_fst)).prodMk
       (continuous_pt.comp (continuous_snd.comp continuous_snd))))).measurableSet
  exact Measurable.ite (hcc_m.inter (measurableSet_lt hli.norm measurable_const))
    (((measurable_const.sub (hpSep_cont.measurable.comp hli.norm)).pow_const (n - 2)).ennreal_ofReal)
    measurable_const

lemma vcF_measurable_g (n : ℕ) : Measurable (fun x : (ℝ × ℝ) × (Angle × Angle) => (vcF n) x.1.1 x.1.2 x.2.1 x.2.2) :=
  (vcF_measurable n).comp (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

lemma vcF_fubini (n : ℕ) :
    ∫⁻ q₁ : ℝ × Angle, ∫⁻ q₂ : ℝ × Angle, (vcF n) q₁.1 q₂.1 q₁.2 q₂.2 ∂μPair ∂μPair =
      ∫⁻ a : Angle × Angle, ∫⁻ u : ℝ × ℝ, (vcF n) u.1 u.2 a.1 a.2 ∂(μU.prod μU) ∂μA := by
  rw [μPair, lintegral_prod_symm _ (Measurable.lintegral_prod_right' (vcF_measurable n)).aemeasurable]
  have hL1 : ∀ θ₁ : Angle, ∫⁻ u₁ : ℝ, ∫⁻ q₂ : ℝ × Angle, (vcF n) u₁ q₂.1 θ₁ q₂.2 ∂(μU.prod (AddCircle.haarAddCircle (T := 1))) ∂μU =
      ∫⁻ θ₂ : Angle, ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, (vcF n) u₁ u₂ θ₁ θ₂ ∂μU ∂μU ∂(AddCircle.haarAddCircle (T := 1)) := by
    intro θ₁
    have hm1 : Measurable (fun p : ℝ × (ℝ × Angle) => (vcF n) p.1 p.2.1 θ₁ p.2.2) :=
      (vcF_measurable n).comp ((measurable_fst.prodMk (measurable_const (a := θ₁))).prodMk measurable_snd)
    have hstep : ∀ u₁ : ℝ, ∫⁻ q₂ : ℝ × Angle, (vcF n) u₁ q₂.1 θ₁ q₂.2 ∂(μU.prod (AddCircle.haarAddCircle (T := 1))) =
        ∫⁻ θ₂ : Angle, ∫⁻ u₂ : ℝ, (vcF n) u₁ u₂ θ₁ θ₂ ∂μU ∂(AddCircle.haarAddCircle (T := 1)) := fun u₁ =>
      lintegral_prod_symm _ (hm1.comp ((measurable_const (a := u₁)).prodMk measurable_id)).aemeasurable
    simp_rw [hstep]
    have hm_in : Measurable (fun p : ℝ × Angle => ∫⁻ u₂ : ℝ, (vcF n) p.1 u₂ θ₁ p.2 ∂μU) :=
      Measurable.lintegral_prod_left' ((vcF_measurable n).comp
        (((measurable_fst.comp measurable_snd).prodMk (measurable_const (a := θ₁))).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    exact lintegral_lintegral_swap hm_in.aemeasurable
  dsimp only
  simp_rw [hL1]
  have hm_A : Measurable (fun a : Angle × Angle => ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, (vcF n) u₁ u₂ a.1 a.2 ∂μU ∂μU) := by
    have heq : (fun a : Angle × Angle => ∫⁻ u₁ : ℝ, ∫⁻ u₂ : ℝ, (vcF n) u₁ u₂ a.1 a.2 ∂μU ∂μU) =
        fun a => ∫⁻ u : ℝ × ℝ, (vcF n) u.1 u.2 a.1 a.2 ∂(μU.prod μU) :=
      funext fun a => (lintegral_prod _ ((vcF_measurable_g n).comp (measurable_id.prodMk (measurable_const (a := a)))).aemeasurable).symm
    rw [heq]; exact Measurable.lintegral_prod_left' (vcF_measurable_g n)
  rw [← lintegral_prod _ hm_A.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact (lintegral_prod _ ((vcF_measurable_g n).comp (measurable_id.prodMk (measurable_const (a := a)))).aemeasurable).symm

lemma vcH_ofReal_eq_vcF (n : ℕ) (v₁ v₂ : ℝ) (θ₁ θ₂ : Angle) :
    ENNReal.ofReal (vcH n ((v₁, v₂), (θ₁, θ₂))) =
      if v₁ < (n : ℝ) ∧ v₂ < (n : ℝ) then vcF n (v₁ / (n : ℝ)) (v₂ / (n : ℝ)) θ₁ θ₂ else 0 := by
  by_cases h1 : v₁ < (n : ℝ)
  · by_cases h2 : v₂ < (n : ℝ)
    · by_cases h3 : ccross (pt θ₁) (pt θ₂) ≠ 0 ∧
          ‖lineInter (pt θ₁) (Real.sin (π / 2 * (v₁ / (n : ℝ)))) (pt θ₂) (Real.sin (π / 2 * (v₂ / (n : ℝ))))‖ < 1
      · rcases h3 with ⟨h3a, h3b⟩
        dsimp only [vcH, vcF]
        rw [if_pos ⟨h1, h2, h3a, h3b⟩, if_pos ⟨h1, h2⟩, if_pos ⟨h3a, h3b⟩]
      · simp only [vcH, vcF, h1, h2, h3, and_self, true_and, and_false, ite_true, ite_false, ENNReal.ofReal_zero]
    · simp only [vcH, vcF, h1, h2, and_false, false_and, true_and, ite_false, ENNReal.ofReal_zero]
  · simp only [vcH, vcF, h1, false_and, ite_false, ENNReal.ofReal_zero]

lemma lintegral_Ioo_prod_scale (n : ℕ) (hn_pos : (0 : ℝ) < (n : ℝ))
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u : ℝ × ℝ, g u ∂(μU.prod μU) =
      ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹ *
        ∫⁻ v : ℝ × ℝ, (if v.1 < (n : ℝ) ∧ v.2 < (n : ℝ) then g (v.1 / (n : ℝ), v.2 / (n : ℝ)) else 0) ∂μV := by
  rw [lintegral_prod _ hg.aemeasurable]
  have hstep2 : ∀ u₁ : ℝ, ∫⁻ u₂ in Ioo (0 : ℝ) 1, g (u₁, u₂) =
      ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ v₂ in Ioi (0 : ℝ), if v₂ < (n : ℝ) then g (u₁, v₂ / (n : ℝ)) else 0 :=
    fun u₁ => vc_scale_1d n hn_pos (fun u₂ => g (u₁, u₂))
      (hg.comp (Measurable.prodMk (f := fun _ : ℝ => u₁) (g := id) measurable_const measurable_id))
  simp_rw [μU, hstep2]
  have hm_outer : Measurable (fun u₁ : ℝ => ∫⁻ v₂ in Ioi (0 : ℝ), if v₂ < (n : ℝ) then g (u₁, v₂ / (n : ℝ)) else 0) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const)
        (hg.comp (measurable_fst.prodMk (measurable_snd.div_const _))) measurable_const)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, vc_scale_1d n hn_pos _ hm_outer, ← mul_assoc]
  have hsq_inv : ENNReal.ofReal (n : ℝ)⁻¹ * ENNReal.ofReal (n : ℝ)⁻¹ = ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹ := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le), sq, mul_inv]
  rw [hsq_inv]
  congr 1
  have hm_rhs : Measurable (fun v : ℝ × ℝ => if v.1 < (n : ℝ) ∧ v.2 < (n : ℝ) then g (v.1 / (n : ℝ), v.2 / (n : ℝ)) else 0) :=
    Measurable.ite ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_snd measurable_const))
      (hg.comp ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))) measurable_const
  rw [lintegral_prod _ hm_rhs.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun v₁ _ => ?_
  by_cases h1 : v₁ < (n : ℝ)
  · rw [if_pos h1]
    refine setLIntegral_congr_fun measurableSet_Ioi fun v₂ _ => ?_
    by_cases h2 : v₂ < (n : ℝ)
    · rw [if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, setLIntegral_congr_fun measurableSet_Ioi (fun v₂ _ => if_neg (fun h => h1 h.1)), lintegral_zero]

lemma vcF_slice_scale (n : ℕ) (hn_pos : (0 : ℝ) < (n : ℝ)) (a : Angle × Angle) :
    ∫⁻ u : ℝ × ℝ, (vcF n) u.1 u.2 a.1 a.2 ∂(μU.prod μU) =
      ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹ * ∫⁻ v : ℝ × ℝ, ENNReal.ofReal (vcH n (v, a)) ∂μV := by
  rcases a with ⟨θ₁, θ₂⟩
  have hm_u : Measurable (fun u : ℝ × ℝ => (vcF n) u.1 u.2 θ₁ θ₂) :=
    (vcF_measurable_g n).comp (measurable_id.prodMk (measurable_const (a := (θ₁, θ₂))))
  rw [lintegral_Ioo_prod_scale n hn_pos (fun u : ℝ × ℝ => (vcF n) u.1 u.2 θ₁ θ₂) hm_u]
  congr 1
  exact lintegral_congr fun ⟨v₁, v₂⟩ => (vcH_ofReal_eq_vcF n v₁ v₂ θ₁ θ₂).symm

lemma vc_toReal_eq_integral : ∀ n : ℕ, 4 ≤ n →
    (∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n).toReal =
      (((n * (n - 1) / 2 : ℕ) : ℝ) / (n : ℝ) ^ 2) * ∫ x, vcH n x ∂μAll := by
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [lintegral_vertexCount_eq n hn2]
  -- Rewrite the `μPair × μPair` lintegral as `(1 / n^2) * ∫⁻ x, ENNReal.ofReal (vcH n x) ∂μAll`
  have hH_nonneg : ∀ x, 0 ≤ vcH n x := by
    intro x; simp only [vcH]; split_ifs with hc
    · exact pow_nonneg (by linarith [pSep_le_one (norm_nonneg _) hc.2.2.2.le]) _
    · exact le_rfl
  have hH_int : Integrable (vcH n) μAll := vcB_integrable.mono' (vcH_meas n) (vcH_dom n hn)
  have hofReal : ∫⁻ x, ENNReal.ofReal (vcH n x) ∂μAll = ENNReal.ofReal (∫ x, vcH n x ∂μAll) :=
    (ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ hH_nonneg)).symm
  -- Show `∫⁻ p₁, ∫⁻ p₂, (vcF n) p₁.1 p₂.1 p₁.2 p₂.2 ∂μPair ∂μPair = ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹ * ∫⁻ x, ENNReal.ofReal (vcH n x) ∂μAll`
  have hscale : ∫⁻ p₁, ∫⁻ p₂, (vcF n) p₁.1 p₂.1 p₁.2 p₂.2 ∂μPair ∂μPair =
      ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹ * ∫⁻ x, ENNReal.ofReal (vcH n x) ∂μAll := by
    rw [vcF_fubini n, lintegral_prod_symm _ ((vcH_meas n).aemeasurable.ennreal_ofReal)]
    simp_rw [vcF_slice_scale n hn_pos]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ((((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * ∫⁻ p₁, ∫⁻ p₂, (vcF n) p₁.1 p₂.1 p₁.2 p₂.2 ∂μPair ∂μPair).toReal) = _
  rw [hscale, hofReal, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (integral_nonneg hH_nonneg)]
  ring
lemma vcH_pointwise : ∀ᵐ x : (ℝ × ℝ) × (Angle × Angle) ∂μAll, Tendsto (fun n => vcH n x) atTop (𝓝 (vcHlim x)) := by
  have hv_pos' : ∀ᵐ x : (ℝ × ℝ) × (Angle × Angle) ∂μAll, 0 < x.1.1 ∧ 0 < x.1.2 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂μV, 0 < p.1 ∧ 0 < p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p h1 h2
      exact ⟨h1, h2⟩
    exact Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [hv_pos'] with ⟨⟨v₁, v₂⟩, ⟨θ₁, θ₂⟩⟩ ⟨hv₁, hv₂⟩
  simp only [vcH, vcHlim]
  by_cases hcc : ccross (pt θ₁) (pt θ₂) ≠ 0
  · simp only [if_pos hcc]
    -- Compute `n * ‖z_n‖ → (π / 2) * sqrt(v₁^2 + v₂^2 - 2 v₁ v₂ cdot) / |ccross|`!
    set R := Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * cdot (pt θ₁) (pt θ₂)) / |ccross (pt θ₁) (pt θ₂)|
    have hsin_lim : ∀ v : ℝ, 0 < v →
        Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (π / 2 * (v / (n : ℝ)))) atTop (𝓝 (π / 2 * v)) := by
      intro v hv
      have h1 : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
        have hd := Real.hasDerivAt_sin 0
        have h0 : Tendsto (fun t : ℝ => t⁻¹ * Real.sin t) (𝓝[≠] 0) (𝓝 1) := by
          simpa [slope_def_field, Real.sin_zero, Real.cos_zero] using hd.tendsto_slope_zero
        exact h0.congr fun t => by ring
      have harg : Tendsto (fun n : ℕ => π / 2 * (v / (n : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul (π / 2)
      have hne : ∀ᶠ n : ℕ in atTop, π / 2 * (v / (n : ℝ)) ≠ 0 := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        positivity
      have h2 := (h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg hne)).const_mul (π / 2 * v)
      rw [mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      calc (π / 2 * v) * (Real.sin (π / 2 * (v / (n : ℝ))) / (π / 2 * (v / (n : ℝ))))
          = ((π / 2 * v) / (π / 2 * (v / (n : ℝ)))) * Real.sin (π / 2 * (v / (n : ℝ))) := by ring
        _ = (n : ℝ) * Real.sin (π / 2 * (v / (n : ℝ))) := by
            congr 1; field_simp [Real.pi_ne_zero, hv.ne', hn0]
    set z : ℕ → ℂ := fun n =>
      lineInter (pt θ₁) (Real.sin (π / 2 * (v₁ / (n : ℝ)))) (pt θ₂) (Real.sin (π / 2 * (v₂ / (n : ℝ))))
    have hnz_lim : Tendsto (fun n : ℕ => (n : ℝ) * ‖z n‖) atTop (𝓝 (π / 2 * R)) := by
      have hsq_eq : ∀ n : ℕ, 0 < n → ((n : ℝ) * ‖z n‖) ^ 2 =
          (((n : ℝ) * Real.sin (π / 2 * (v₁ / (n : ℝ)))) ^ 2 +
           ((n : ℝ) * Real.sin (π / 2 * (v₂ / (n : ℝ)))) ^ 2 -
           2 * ((n : ℝ) * Real.sin (π / 2 * (v₁ / (n : ℝ)))) *
             ((n : ℝ) * Real.sin (π / 2 * (v₂ / (n : ℝ)))) * cdot (pt θ₁) (pt θ₂)) /
          (ccross (pt θ₁) (pt θ₂)) ^ 2 := by
        intro n _
        rw [mul_pow, norm_sq_lineInter_unit (norm_pt θ₁) (norm_pt θ₂) hcc]
        ring
      have hsq_lim : Tendsto (fun n : ℕ => ((n : ℝ) * ‖z n‖) ^ 2) atTop (𝓝 ((π / 2 * R) ^ 2)) := by
        have hl1 := hsin_lim v₁ hv₁
        have hl2 := hsin_lim v₂ hv₂
        have hnum : Tendsto (fun n : ℕ =>
            (((n : ℝ) * Real.sin (π / 2 * (v₁ / (n : ℝ)))) ^ 2 +
             ((n : ℝ) * Real.sin (π / 2 * (v₂ / (n : ℝ)))) ^ 2 -
             2 * ((n : ℝ) * Real.sin (π / 2 * (v₁ / (n : ℝ)))) *
               ((n : ℝ) * Real.sin (π / 2 * (v₂ / (n : ℝ)))) * cdot (pt θ₁) (pt θ₂)) /
            (ccross (pt θ₁) (pt θ₂)) ^ 2) atTop
            (𝓝 (((π / 2 * v₁) ^ 2 + (π / 2 * v₂) ^ 2 - 2 * (π / 2 * v₁) * (π / 2 * v₂) * cdot (pt θ₁) (pt θ₂)) /
              (ccross (pt θ₁) (pt θ₂)) ^ 2)) := by
          refine (((hl1.pow 2).add (hl2.pow 2)).sub (((hl1.const_mul 2).mul hl2).mul_const _)).div_const _
        have hrhs : ((π / 2 * v₁) ^ 2 + (π / 2 * v₂) ^ 2 - 2 * (π / 2 * v₁) * (π / 2 * v₂) * cdot (pt θ₁) (pt θ₂)) /
            (ccross (pt θ₁) (pt θ₂)) ^ 2 = (π / 2 * R) ^ 2 := by
          have hdisc : 0 ≤ v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * cdot (pt θ₁) (pt θ₂) := by
            have hc : cdot (pt θ₁) (pt θ₂) ≤ 1 := by
              have := cdot_le_norm_mul_norm (pt θ₁) (pt θ₂); rw [norm_pt, norm_pt, mul_one] at this; exact this
            nlinarith [sq_nonneg (v₁ - v₂), mul_nonneg hv₁.le hv₂.le]
          simp only [R, mul_pow, div_pow, Real.sq_sqrt hdisc, sq_abs]
          ring
        rw [hrhs] at hnum
        exact hnum.congr' (by filter_upwards [eventually_gt_atTop 0] with n hn using (hsq_eq n hn).symm)
      have hR_nonneg : 0 ≤ π / 2 * R := by unfold R; positivity
      have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq_lim
      rw [Real.sqrt_sq hR_nonneg] at hsqrt
      refine hsqrt.congr fun n => ?_
      exact Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg (z n)))
    have hz0 : Tendsto (fun n : ℕ => ‖z n‖) atTop (𝓝 0) := by
      have h1 := hnz_lim.div_atTop tendsto_natCast_atTop_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn0]
    have hz_pos : ∀ᶠ n : ℕ in atTop, 0 < ‖z n‖ := by
      filter_upwards [eventually_gt_atTop (Nat.floor v₁ + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hv1n : v₁ < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one v₁) (by exact_mod_cast hn.le)
      have hu1 : v₁ / (n : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hv₁ hn_pos, (div_lt_one hn_pos).mpr hv1n⟩
      have hsp := sin_pi_div_two_pos_of_mem_Ioo hu1
      have := cdot_le_norm_mul_norm (z n) (pt θ₁)
      rw [cdot_lineInter_left hcc, norm_pt, mul_one] at this
      linarith
    have hnp : Tendsto (fun n : ℕ => (n : ℝ) * pSep ‖z n‖) atTop (𝓝 (R / π)) := by
      have hdiv : Tendsto (fun n : ℕ => pSep ‖z n‖ / ‖z n‖) atTop (𝓝 (2 / π ^ 2)) :=
        tendsto_pSep_div.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz0 hz_pos)
      have hmul := hnz_lim.mul hdiv
      have hrhs : (π / 2 * R) * (2 / π ^ 2) = R / π := by field_simp [Real.pi_ne_zero]
      rw [hrhs] at hmul
      refine hmul.congr' ?_
      filter_upwards [hz_pos] with n hn
      field_simp [hn.ne']
    have hpow := tendsto_one_sub_pow_exp hnp
    have hexp_eq : Real.exp (-(R / π)) =
        Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * cdot (pt θ₁) (pt θ₂)) / |ccross (pt θ₁) (pt θ₂)|) := by
      congr 1; simp only [R]; ring
    rw [hexp_eq] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.floor v₁ + 1), eventually_gt_atTop (Nat.floor v₂ + 1),
      hz0.eventually (Iio_mem_nhds zero_lt_one)] with n hn1 hn2 hzn1
    have hv1n : v₁ < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one v₁) (by exact_mod_cast hn1.le)
    have hv2n : v₂ < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one v₂) (by exact_mod_cast hn2.le)
    simp [hv1n, hv2n, hcc, hzn1, z]
  · simp only [if_neg hcc]
    refine tendsto_const_nhds.congr fun n => ?_
    simp [hcc]
lemma vcHlim_integral_eval : (1 / 2 : ℝ) * ∫ x, vcHlim x ∂μAll = π ^ 2 / 2 := by
  have hHlim_int : Integrable vcHlim μAll := by
    refine vcB_integrable.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n => vcH_meas n) vcH_pointwise) ?_
    have hall_dom : ∀ᵐ x ∂μAll, ∀ k : ℕ, ‖vcH (k + 4) x‖ ≤ vcB x :=
      ae_all_iff.mpr fun k => vcH_dom (k + 4) (by omega)
    filter_upwards [vcH_pointwise, hall_dom] with x hx hd
    exact le_of_tendsto (hx.comp (tendsto_add_atTop_nat 4)).norm (Eventually.of_forall hd)
  rw [integral_prod_symm vcHlim hHlim_int]
  -- Show the inner integral depends only on `θ₂ - θ₁`!
  let J (τ : Angle) : ℝ := ∫ v : ℝ × ℝ, vcHlim (v, (0, τ)) ∂μV
  have hinv : ∀ θ₁ θ₂ : Angle, ∫ v : ℝ × ℝ, vcHlim (v, (θ₁, θ₂)) ∂μV = J (θ₂ - θ₁) := by
    intro θ₁ θ₂
    refine integral_congr_ae (ae_of_all _ fun ⟨v₁, v₂⟩ => ?_)
    simp only [vcHlim, cdot_pt_sub, ccross_pt_sub, sub_zero]
  have hJ_int : Integrable (fun a : Angle × Angle => ∫ v : ℝ × ℝ, vcHlim (v, a) ∂μV) μA :=
    hHlim_int.integral_prod_right
  rw [integral_prod _ hJ_int]
  simp_rw [hinv]
  have hvol := haarAddCircle_eq_volume
  have hshift : ∀ θ₁ : Angle, ∫ θ₂ : Angle, J (θ₂ - θ₁) ∂(AddCircle.haarAddCircle (T := 1)) =
      ∫ τ : Angle, J τ ∂(AddCircle.haarAddCircle (T := 1)) := by
    intro θ₁; rw [hvol]
    exact integral_sub_right_eq_self J θ₁
  simp_rw [hshift, integral_const, probReal_univ, one_smul]
  -- Lift `τ : Angle` to `t ∈ Ioc (0 : ℝ) 1` via `UnitAddCircle.measurePreserving_mk 0`
  have hmp := UnitAddCircle.measurePreserving_mk (0 : ℝ)
  rw [zero_add] at hmp
  have hHlim_meas : StronglyMeasurable (fun p : (ℝ × ℝ) × Angle => vcHlim (p.1, (0, p.2))) := by
    have hm_cc : MeasurableSet {p : (ℝ × ℝ) × Angle | ccross (pt (0 : Angle)) (pt p.2) ≠ 0} :=
      (isOpen_ne.preimage (continuous_ccross.comp (continuous_const.prodMk (continuous_pt.comp continuous_snd)))).measurableSet
    have hmeas_body : Measurable (fun p : (ℝ × ℝ) × Angle =>
        Real.exp (-(1 / π) * Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 - 2 * p.1.1 * p.1.2 * cdot (pt (0 : Angle)) (pt p.2)) /
          |ccross (pt (0 : Angle)) (pt p.2)|)) := by
      have h1 : Measurable (fun p : (ℝ × ℝ) × Angle => cdot (pt (0 : Angle)) (pt p.2)) :=
        (continuous_cdot.comp (continuous_const.prodMk (continuous_pt.comp continuous_snd))).measurable
      have h2 : Measurable (fun p : (ℝ × ℝ) × Angle => ccross (pt (0 : Angle)) (pt p.2)) :=
        (continuous_ccross.comp (continuous_const.prodMk (continuous_pt.comp continuous_snd))).measurable
      have hv1 : Measurable (fun p : (ℝ × ℝ) × Angle => p.1.1) := measurable_fst.comp measurable_fst
      have hv2 : Measurable (fun p : (ℝ × ℝ) × Angle => p.1.2) := measurable_snd.comp measurable_fst
      have hrad : Measurable (fun p : (ℝ × ℝ) × Angle =>
          Real.sqrt (p.1.1 ^ 2 + p.1.2 ^ 2 - 2 * p.1.1 * p.1.2 * cdot (pt (0 : Angle)) (pt p.2))) :=
        Real.continuous_sqrt.measurable.comp
          (((hv1.pow_const 2).add (hv2.pow_const 2)).sub (((measurable_const.mul hv1).mul hv2).mul h1))
      exact Real.continuous_exp.measurable.comp (((measurable_const.mul hrad).div h2.abs))
    exact (Measurable.ite hm_cc hmeas_body measurable_const).stronglyMeasurable
  have hJ_meas : StronglyMeasurable J := hHlim_meas.integral_prod_left
  rw [hvol, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hJ_meas.aestronglyMeasurable]
  -- Compute `J (t : Angle)` on `Ioo 0 (1/2)` and `Ioo (1/2) 1` using `innerIntegral_eq`!
  have hJ_left : ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
      J (t : Angle) = π ^ 2 * (π - 2 * π * t) * Real.sin (2 * π * t) := by
    intro t ht
    have hα0 : 0 < 2 * π * t := mul_pos (mul_pos zero_lt_two Real.pi_pos) ht.1
    have hαπ : 2 * π * t < π := by nlinarith [Real.pi_pos, ht.2]
    have hsin_pos : 0 < Real.sin (2 * π * t) := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
    have hcc_ne : ccross (pt (0 : Angle)) (pt (t : Angle)) ≠ 0 := by
      rw [ccross_pt_sub, sub_zero, pt_im_coe]; exact hsin_pos.ne'
    have hF_int : Integrable (fun v : ℝ × ℝ => vcHlim (v, (0, (t : Angle)))) μV := by
      have h1 : Integrable (fun v : ℝ => Real.exp (-(1 / (2 * π ^ 2) * v))) (volume.restrict (Ioi (0 : ℝ))) :=
        integrableOn_exp_neg_mul_Ioi (by positivity)
      have hB2 : Integrable (fun v : ℝ × ℝ => Real.exp (-(1 / (2 * π ^ 2) * v.1)) * Real.exp (-(1 / (2 * π ^ 2) * v.2))) μV :=
        h1.mul_prod h1
      refine hB2.mono' ?_ ?_
      · have : (fun v : ℝ × ℝ => vcHlim (v, (0, (t : Angle)))) =
            fun v => Real.exp (-(1 / π) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2 - 2 * v.1 * v.2 * Real.cos (2 * π * t)) / Real.sin (2 * π * t)) := by
          ext ⟨v₁, v₂⟩
          simp only [vcHlim, cdot_pt_sub, ccross_pt_sub, sub_zero,
            cdot_pt_coe, pt_im_coe, abs_of_pos hsin_pos, if_pos hsin_pos.ne']
        rw [this]
        exact (Real.continuous_exp.comp
          ((continuous_const.mul (Real.continuous_sqrt.comp
            (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub
              (((continuous_const.mul continuous_fst).mul continuous_snd).mul continuous_const)))).div_const _)).aestronglyMeasurable
      · have hv_pos : ∀ᵐ v : ℝ × ℝ ∂μV, 0 < v.1 ∧ 0 < v.2 := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p h1 h2
          exact ⟨h1, h2⟩
        filter_upwards [hv_pos] with ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
        dsimp only
        simp only [vcHlim, cdot_pt_sub, ccross_pt_sub, sub_zero,
          cdot_pt_coe, pt_im_coe, abs_of_pos hsin_pos, if_pos hsin_pos.ne']
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        -- Notice `sqrt (v₁^2 + v₂^2 - 2 v₁ v₂ cos α) / sin α ≥ (v₁ + v₂) / 2`!
        have hge1 : v₁ * Real.sin (2 * π * t) ≤ Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (2 * π * t)) := by
          refine Real.le_sqrt_of_sq_le ?_
          have hsc := Real.sin_sq_add_cos_sq (2 * π * t)
          nlinarith [sq_nonneg (v₂ - v₁ * Real.cos (2 * π * t))]
        have hge2 : v₂ * Real.sin (2 * π * t) ≤ Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (2 * π * t)) := by
          refine Real.le_sqrt_of_sq_le ?_
          have hsc := Real.sin_sq_add_cos_sq (2 * π * t)
          nlinarith [sq_nonneg (v₁ - v₂ * Real.cos (2 * π * t))]
        have hdiv_ge : (v₁ + v₂) / 2 ≤ Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (2 * π * t)) / Real.sin (2 * π * t) := by
          rw [le_div_iff₀ hsin_pos]; linarith
        have hpi_gt : 1 < π := by linarith [Real.pi_gt_three]
        have h1pi : 1 / (2 * π ^ 2) ≤ 1 / (2 * π) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos]
        have hmul : (1 / π) * ((v₁ + v₂) / 2) ≤
            (1 / π) * (Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (2 * π * t)) / Real.sin (2 * π * t)) :=
          mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
        have hsum_pos : 0 ≤ v₁ + v₂ := by linarith
        have hcomp : (1 / (2 * π ^ 2)) * (v₁ + v₂) ≤ (1 / (2 * π)) * (v₁ + v₂) :=
          mul_le_mul_of_nonneg_right h1pi hsum_pos
        have heq_l : -(1 / (2 * π ^ 2) * v₁) + -(1 / (2 * π ^ 2) * v₂) = -(1 / (2 * π ^ 2) * (v₁ + v₂)) := by ring
        have heq_r : (1 / π) * ((v₁ + v₂) / 2) = (1 / (2 * π)) * (v₁ + v₂) := by ring
        have heq_s : -(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (2 * π * t)) / Real.sin (2 * π * t) =
            -((1 / π) * (Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (2 * π * t)) / Real.sin (2 * π * t))) := by ring
        linarith
    unfold J
    rw [integral_prod _ hF_int]
    have hcongr : ∀ v₁ v₂ : ℝ, vcHlim ((v₁, v₂), (0, (t : Angle))) =
        Real.exp (-(1 / π) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2 - 2 * v₁ * v₂ * Real.cos (2 * π * t)) / Real.sin (2 * π * t)) := by
      intro v₁ v₂
      simp only [vcHlim, cdot_pt_sub, ccross_pt_sub, sub_zero,
        cdot_pt_coe, pt_im_coe, abs_of_pos hsin_pos, if_pos hsin_pos.ne']
    simp_rw [hcongr]
    exact innerIntegral_eq hα0 hαπ
  have hJ_symm : ∀ t : ℝ, J (((1 - t : ℝ) : Angle)) = J (t : Angle) := by
    intro t
    unfold J
    refine integral_congr_ae (ae_of_all _ fun ⟨v₁, v₂⟩ => ?_)
    simp only [vcHlim, cdot_pt_sub, ccross_pt_sub, sub_zero, cdot_pt_coe, pt_im_coe]
    have hcos : Real.cos (2 * π * (1 - t)) = Real.cos (2 * π * t) := by
      have : 2 * π * (1 - t) = 2 * π - 2 * π * t := by ring
      rw [this, Real.cos_two_pi_sub]
    have hsin : Real.sin (2 * π * (1 - t)) = -Real.sin (2 * π * t) := by
      have : 2 * π * (1 - t) = 2 * π - 2 * π * t := by ring
      rw [this, Real.sin_two_pi_sub]
    simp only [hcos, hsin, neg_ne_zero, abs_neg]
  -- Split `Ioc 0 1` into `Ioo 0 (1/2)` and `Ioo (1/2) 1`!
  let S_split : Set ℝ := Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1
  have hae_split : (Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] S_split := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (t := ({1 / 2, 1} : Set ℝ)) (fun t ht => ?_) ((Set.toFinite _).measure_zero volume)
      rcases ht with ⟨⟨h0, h1⟩, hnot⟩
      simp only [S_split, mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
      simp only [mem_insert_iff, mem_singleton_iff]
      rcases hnot.1 with hle | hge
      · linarith
      · rcases hnot.2 with hle2 | hge2
        · left; linarith
        · right; linarith
    · refine measure_mono_null (t := ∅) (fun t ht => ?_) (by simp)
      rcases ht with ⟨h1 | h2, hnot⟩
      · exact hnot ⟨h1.1, by linarith [h1.2]⟩
      · exact hnot ⟨by linarith [h2.1], h2.2.le⟩
  have hcont_poly : Continuous (fun t : ℝ => π ^ 2 * (π - 2 * π * t) * Real.sin (2 * π * t)) := by fun_prop
  have hint_left : IntegrableOn (fun t : ℝ => J (t : Angle)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    (hcont_poly.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun t ht => (hJ_left t ht).symm) measurableSet_Ioo
  have hint_right : IntegrableOn (fun t : ℝ => J (t : Angle)) (Ioo (1 / 2 : ℝ) 1) volume := by
    have h1 : IntegrableOn (fun t : ℝ => π ^ 2 * (π - 2 * π * (1 - t)) * Real.sin (2 * π * (1 - t))) (Ioo (1 / 2 : ℝ) 1) volume :=
      (by fun_prop : Continuous _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioo
    have h1t : 1 - t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    dsimp only
    rw [← hJ_left (1 - t) h1t, hJ_symm]
  rw [setIntegral_congr_set hae_split, show S_split = Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2 : ℝ) 1 from rfl,
    setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Ioo hint_left hint_right]
  have heq_right : ∫ t in Ioo (1 / 2 : ℝ) 1, J (t : Angle) = ∫ t in Ioo (0 : ℝ) (1 / 2), J (t : Angle) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_of_le (by norm_num)]
    have hsub := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => J (t : Angle)) (a := (0 : ℝ)) (b := 1 / 2) (1 : ℝ)
    norm_num at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ => hJ_symm t
  rw [heq_right, setIntegral_congr_fun measurableSet_Ioo hJ_left, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun α : ℝ => π ^ 2 * (π - α) * Real.sin α) (a := (0 : ℝ)) (b := 1 / 2) (c := 2 * π) (by positivity)
  have h0 : 2 * π * (0 : ℝ) = 0 := by ring
  have h1 : 2 * π * (1 / 2 : ℝ) = π := by ring
  rw [h0, h1, smul_eq_mul] at hsub
  rw [hsub]
  have hcancel : (1 / 2 : ℝ) * (((2 * π)⁻¹ * ∫ α in (0 : ℝ)..π, π ^ 2 * (π - α) * Real.sin α) +
      ((2 * π)⁻¹ * ∫ α in (0 : ℝ)..π, π ^ 2 * (π - α) * Real.sin α)) =
      (1 / (2 * π)) * ∫ α in (0 : ℝ)..π, π ^ 2 * (π - α) * Real.sin α := by
    simp only [one_div]; ring
  rw [hcancel]
  exact outerIntegral_eq
/-- Main analytic limit: `(∫⁻ c, vertexCount c ∂configLaw n).toReal → π^2 / 2`. -/
lemma tendsto_expected_vertexCount :
    Tendsto (fun n : ℕ => (∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n).toReal)
      atTop (𝓝 (π ^ 2 / 2)) := by
  have hlim_int : Tendsto (fun n : ℕ => ∫ x, vcH n x ∂μAll) atTop (𝓝 (∫ x, vcHlim x ∂μAll)) := by
    have hlim4 : Tendsto (fun k : ℕ => ∫ x, vcH (k + 4) x ∂μAll) atTop (𝓝 (∫ x, vcHlim x ∂μAll)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence vcB (fun k => vcH_meas (k + 4)) vcB_integrable
        (fun k => vcH_dom (k + 4) (by omega))
        (by filter_upwards [vcH_pointwise] with x hx using hx.comp (tendsto_add_atTop_nat 4))
    exact (tendsto_add_atTop_iff_nat 4).mp hlim4
  have hpref : Tendsto (fun n : ℕ => (((n * (n - 1) / 2 : ℕ) : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 - 1 / (n : ℝ))) atTop (𝓝 ((1 / 2 : ℝ) * (1 - 0))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul _
    rw [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have hdiv : ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
      have h1 : (2 : ℕ) * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
      have h2 : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2
      linarith
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hdiv]; field_simp [hn0]
  have hprod := hpref.mul hlim_int
  rw [vcHlim_integral_eval] at hprod
  exact hprod.congr' (by filter_upwards [eventually_ge_atTop 4] with n hn using (vc_toReal_eq_integral n hn).symm)


/-- For any good configuration, `centralSideCount` equals `vertexCount` when inner, and `0` otherwise. -/
lemma centralSideCount_of_isGood {n : ℕ} {c : Fin n → Angle × Angle} (hg : IsGood c) :
    (∑' (F : Face c), if (0 : ℂ) ∈ F.val ∧ IsInner F then (sideCount c F : ℝ≥0∞) else 0) =
      if centralPoly c ⊆ Metric.ball (0 : ℂ) 1 then (vertexCount c : ℝ≥0∞) else 0 := by
  have h0_cell : (0 : ℂ) ∈ centralCell c := zero_mem_centralCell hg.2.1
  have h0_reg : (0 : ℂ) ∈ region c := by
    have hcc := connectedComponentIn_zero_eq_centralCell hg.1 hg.2.1
    refine ⟨by simp [disk], ?_⟩
    simp only [chordUnion, mem_iUnion, not_exists]
    intro i hzc
    rw [chord_eq_disk_inter_line (hg.1 i) (hg.2.1 i)] at hzc
    have h0dot : cdot (0 : ℂ) (footOf c i) = 0 := by simp [cdot]
    have hnorm : 0 < ‖footOf c i‖ ^ 2 := by have := norm_pos_iff.mpr (hg.2.1 i); positivity
    simp only [footOf] at h0dot hnorm
    linarith [hzc.2]
  let F₀ : Face c := ⟨connectedComponentIn (region c) (0 : ℂ), ⟨0, h0_reg, rfl⟩⟩
  have hF₀_val : F₀.val = centralCell c := connectedComponentIn_zero_eq_centralCell hg.1 hg.2.1
  have huniq : ∀ F : Face c, (0 : ℂ) ∈ F.val → F = F₀ := by
    intro F h0F
    rcases F.property with ⟨x, _, hx⟩
    apply Subtype.ext
    rw [hx] at h0F ⊢
    exact connectedComponentIn_eq h0F
  rw [tsum_eq_single F₀ (fun F hF => by
    have hnot : ¬ ((0 : ℂ) ∈ F.val ∧ IsInner F) := fun h => hF (huniq F h.1)
    rw [if_neg hnot])]
  have h0in : (0 : ℂ) ∈ F₀.val := by rw [hF₀_val]; exact h0_cell
  have hinner_iff : IsInner F₀ ↔ centralPoly c ⊆ Metric.ball (0 : ℂ) 1 := by
    unfold IsInner
    rw [hF₀_val]
    exact isInner_iff_centralPoly_subset_ball hg.2.1
  by_cases hi : centralPoly c ⊆ Metric.ball (0 : ℂ) 1
  · rw [if_pos ⟨h0in, hinner_iff.mpr hi⟩, if_pos hi, sideCount_eq_vertexCount hg hi F₀ hF₀_val]
  · rw [if_neg (fun h => hi (hinner_iff.mp h.2)), if_neg hi]

/-- Final Step 2 theorem: expected inner central side count converges to `π^2 / 2`. -/
lemma tendsto_centralSideCount :
    Tendsto (fun n : ℕ =>
      (∫⁻ c, (∑' (F : Face c), if (0 : ℂ) ∈ F.val ∧ IsInner F then (sideCount c F : ℝ≥0∞) else 0)
        ∂configLaw n).toReal)
      atTop (𝓝 (π ^ 2 / 2)) := by
  let S (n : ℕ) (c : Fin n → Angle × Angle) : ℝ≥0∞ :=
    ∑' (F : Face c), if (0 : ℂ) ∈ F.val ∧ IsInner F then (sideCount c F : ℝ≥0∞) else 0
  have hvc_le_sq : ∀ (n : ℕ) (c : Fin n → Angle × Angle), (vertexCount c : ℝ≥0∞) ≤ (n * n : ℕ) := by
    intro n c
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])
  have hvc_fin : ∀ n : ℕ, ∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n ≠ ∞ := by
    intro n
    have hle : ∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n ≤ ((n * n : ℕ) : ℝ≥0∞) := by
      calc ∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n
          ≤ ∫⁻ _, ((n * n : ℕ) : ℝ≥0∞) ∂configLaw n := lintegral_mono (hvc_le_sq n)
        _ = ((n * n : ℕ) : ℝ≥0∞) := by simp
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hle
  have hS_le : ∀ n : ℕ, ∫⁻ c, S n c ∂configLaw n ≤ ∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n := by
    intro n
    refine lintegral_mono_ae ?_
    have hae : ∀ᵐ c ∂configLaw n, IsGood c := ae_iff.mpr (configLaw_isGood_compl_eq_zero n)
    filter_upwards [hae] with c hc
    simp only [S, centralSideCount_of_isGood hc]
    split_ifs <;> simp
  have hvc_le_S_add : ∀ n : ℕ,
      ∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n ≤
        (∫⁻ c, S n c ∂configLaw n) + ((n * n : ℕ) : ℝ≥0∞) * (8 * ((23 : ℝ≥0∞) / 24) ^ n) := by
    intro n
    let bad : Set (Fin n → Angle × Angle) := {c | ¬ (centralPoly c ⊆ Metric.ball (0 : ℂ) 1)}
    let badM : Set (Fin n → Angle × Angle) := toMeasurable (configLaw n) bad
    have hbadM_meas : MeasurableSet badM := measurableSet_toMeasurable _ _
    have hbadM_ind : Measurable (badM.indicator (1 : (Fin n → Angle × Angle) → ℝ≥0∞)) :=
      measurable_const.indicator hbadM_meas
    have hae : ∀ᵐ c ∂configLaw n,
        (vertexCount c : ℝ≥0∞) ≤ S n c + ((n * n : ℕ) : ℝ≥0∞) * badM.indicator 1 c := by
      have hg : ∀ᵐ c ∂configLaw n, IsGood c := ae_iff.mpr (configLaw_isGood_compl_eq_zero n)
      filter_upwards [hg] with c hc
      simp only [S, centralSideCount_of_isGood hc]
      by_cases hi : centralPoly c ⊆ Metric.ball (0 : ℂ) 1
      · simp [hi]
      · rw [if_neg hi, zero_add, indicator_of_mem (subset_toMeasurable _ _ (show c ∈ bad from hi)), Pi.one_apply, mul_one]
        exact hvc_le_sq n c
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_add_right _ (hbadM_ind.const_mul ((n * n : ℕ) : ℝ≥0∞))]
    refine add_le_add le_rfl ?_
    rw [lintegral_const_mul _ hbadM_ind, lintegral_indicator_one hbadM_meas, measure_toMeasurable]
    gcongr
    exact configLaw_not_inner_le n
  -- Error term `n^2 * 8 * (23/24)^n → 0`
  have herr_lim : Tendsto (fun n : ℕ => ((n * n : ℕ) : ℝ) * (8 * ((23 : ℝ) / 24) ^ n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * ((23 : ℝ) / 24) ^ n) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 2) (r := (23 : ℝ) / 24) (by norm_num) (by norm_num)
      exact h1
    have h2 := hpow.const_mul 8
    rw [mul_zero] at h2
    refine h2.congr fun n => by push_cast; ring
  have hlower : Tendsto (fun n : ℕ =>
      (∫⁻ c, (vertexCount c : ℝ≥0∞) ∂configLaw n).toReal -
        ((n * n : ℕ) : ℝ) * (8 * ((23 : ℝ) / 24) ^ n)) atTop (𝓝 (π ^ 2 / 2)) := by
    simpa using tendsto_expected_vertexCount.sub herr_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_expected_vertexCount (fun n => ?_) (fun n => ?_)
  · have h23_nt : ((23 : ℝ≥0∞) / 24) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have herr_nt : ((n * n : ℕ) : ℝ≥0∞) * (8 * ((23 : ℝ≥0∞) / 24) ^ n) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h23_nt))
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (hvc_fin n) (hS_le n), herr_nt⟩)
      (hvc_le_S_add n)
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top (hvc_fin n) (hS_le n)) herr_nt,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_pow] at h1
    have h8 : (8 : ℝ≥0∞).toReal = 8 := by norm_num
    have h23 : ((23 : ℝ≥0∞) / 24).toReal = (23 : ℝ) / 24 := by
      rw [ENNReal.toReal_div]; norm_num
    rw [h8, h23] at h1
    linarith
  · exact ENNReal.toReal_mono (hvc_fin n) (hS_le n)

end
end OMA.P_mo_481060_R2_H2_R1_H2

theorem OMA.solution : OMA.R_mo_481060_R2_H2_R1.H2 :=
  OMA.P_mo_481060_R2_H2_R1_H2.tendsto_centralSideCount
