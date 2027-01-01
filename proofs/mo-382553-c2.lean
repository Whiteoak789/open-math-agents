import OMAStatements.S_mo_382553_c2
import Mathlib

namespace CL382553

open OMA.S_mo_382553_c2 Filter Topology

lemma front {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : Plane) :
    z ∈ frontier (ellipse a b) ↔ z 0 ^ 2 / a ^ 2 + z 1 ^ 2 / b ^ 2 = 1 := by
  have hc : Continuous fun x : Plane => x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 := by fun_prop
  have ho : IsOpen (ellipse a b) := isOpen_lt hc continuous_const
  constructor
  · intro h; exact frontier_lt_subset_eq hc continuous_const h
  · intro h
    rw [frontier, ho.interior_eq]
    refine ⟨?_, fun h' => absurd h (ne_of_lt h')⟩
    have ht : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
      have : Continuous fun t : ℝ => t • z := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    show (t • z) 0 ^ 2 / a ^ 2 + (t • z) 1 ^ 2 / b ^ 2 < 1
    have : (t • z) 0 ^ 2 / a ^ 2 + (t • z) 1 ^ 2 / b ^ 2 = t ^ 2 * 1 := by
      rw [← h]; simp; ring
    rw [this]; nlinarith [ht.1, ht.2]

lemma near {F : Set Plane} {x z : Plane} (hz : z ∈ F) :
    dist x z = Metric.infDist x F ↔
      ∀ w ∈ F, (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 ≤ (x 0 - w 0) ^ 2 + (x 1 - w 1) ^ 2 := by
  have e : ∀ w : Plane, dist x w = √((x 0 - w 0) ^ 2 + (x 1 - w 1) ^ 2) := fun w => by
    rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  constructor
  · intro h w hw
    have := h ▸ Metric.infDist_le_dist_of_mem (x := x) hw
    rw [e, e] at this
    exact (Real.sqrt_le_sqrt_iff (by positivity)).1 this
  · intro h
    refine le_antisymm ((Metric.le_infDist ⟨z, hz⟩).2 fun w hw => ?_) (Metric.infDist_le_dist_of_mem hz)
    rw [e, e]; exact Real.sqrt_le_sqrt (h w hw)

set_option maxHeartbeats 1600000 in
lemma core {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (x : Plane) :
    x ∈ cutLocus (ellipse a b) ↔
      ∃ t, |t| < a ∧ x 0 = (1 - b ^ 2 / a ^ 2) * t ∧ x 1 = 0 := by
  have ha : 0 < a := hb.trans_le hab
  obtain ⟨k, hk⟩ : ∃ k, k = b ^ 2 / a ^ 2 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ 1 := by
    rw [hk, div_le_one (by positivity)]; exact pow_le_pow_left₀ hb.le hab 2
  have hF : ∀ z : Plane, z ∈ frontier (ellipse a b) ↔ z 1 ^ 2 = b ^ 2 - k * z 0 ^ 2 := fun z => by
    rw [front ha hb, hk]
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · field_simp at h ⊢; linarith
  have hkb : k * a ^ 2 = b ^ 2 := by rw [hk]; field_simp
  -- a boundary point above each abscissa
  have hpt : ∀ t, |t| ≤ a → (!₂[t, √(b ^ 2 - k * t ^ 2)] : Plane) ∈ frontier (ellipse a b) ∧
      (!₂[t, -√(b ^ 2 - k * t ^ 2)] : Plane) ∈ frontier (ellipse a b) := fun t ht => by
    have h0 : 0 ≤ b ^ 2 - k * t ^ 2 := by
      have : t ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [(abs_le.1 ht).1]) (abs_le.1 ht).2
      nlinarith
    constructor <;> rw [hF] <;> simp [Real.sq_sqrt h0]
  have habs : ∀ z ∈ frontier (ellipse a b), |z 0| ≤ a := fun z hz => by
    have := (hF z).1 hz
    refine abs_le_of_sq_le_sq ?_ ha.le
    have h2 : k * z 0 ^ 2 ≤ k * a ^ 2 := by nlinarith [sq_nonneg (z 1)]
    exact le_of_mul_le_mul_left h2 hk0
  rw [← hk]
  constructor
  · rintro ⟨-, z, hz, w, hw, hne, h1, h2⟩
    rw [near hz] at h1; rw [near hw] at h2
    have ez := (hF z).1 hz; have ew := (hF w).1 hw
    have hzw := h1 w hw; have hwz := h2 z hz
    by_cases h0 : z 0 = w 0
    · -- same abscissa: the two points are mirror images
      have h3 : z 1 = -w 1 ∧ w 1 ≠ 0 := by
        have h4 : z 1 ≠ w 1 := fun h => hne (by ext i; fin_cases i <;> simp [h0, h])
        have h5 : z 1 = -w 1 := by
          have : z 1 ^ 2 = w 1 ^ 2 := by rw [ez, ew, h0]
          exact (sq_eq_sq_iff_eq_or_eq_neg.1 this).resolve_left h4
        exact ⟨h5, fun h => h4 (by rw [h5, h]; simp)⟩
      have hx1 : x 1 = 0 := by
        have : x 1 * w 1 = 0 := by rw [h3.1, h0] at hzw hwz; nlinarith
        exact (mul_eq_zero.1 this).resolve_right h3.2
      have hlt : |w 0| < a := by
        refine abs_lt_of_sq_lt_sq ?_ ha.le
        have : 0 < w 1 ^ 2 := by have := h3.2; positivity
        have h2 : k * w 0 ^ 2 < k * a ^ 2 := by nlinarith
        exact lt_of_mul_lt_mul_left h2 hk0.le
      refine ⟨w 0, hlt, ?_, hx1⟩
      by_contra hc
      obtain ⟨c, hcd⟩ : ∃ c, c = (1 - k) * w 0 - x 0 := ⟨_, rfl⟩
      have hc0 : c ≠ 0 := fun h => hc (by linarith)
      obtain ⟨h, hh⟩ : ∃ h, h = min 1 ((a - |w 0|) / |c|) := ⟨_, rfl⟩
      have hp : 0 < h := by
        rw [hh]; exact lt_min one_pos (div_pos (by linarith) (abs_pos.2 hc0))
      have hle : h * |c| ≤ a - |w 0| := by
        rw [← le_div_iff₀ (abs_pos.2 hc0), hh]; exact min_le_right _ _
      have hh1 : h ≤ 1 := hh ▸ min_le_left _ _
      have hta : |w 0 - h * c| ≤ a := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hp]; linarith
      have hq := (hpt _ hta).1
      have eq := (hF _).1 hq
      have := h2 _ hq
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at this eq
      have hcc : 0 < c ^ 2 := by positivity
      have h7 : 0 ≤ h * (c ^ 2 * ((1 - k) * h - 2)) := by
        rw [hx1] at this
        have e1 : x 0 = (1 - k) * w 0 - c := by linarith
        rw [e1] at this
        linear_combination this + eq - ew
      have h8 : (1 - k) * h - 2 < 0 := by nlinarith
      nlinarith [mul_pos hp hcc]
    · -- different abscissas: compare with a point above the midpoint
      have hm : |(z 0 + w 0) / 2| ≤ a := by
        have := habs z hz; have := habs w hw
        rw [abs_div, abs_two]; linarith [abs_add_le (z 0) (w 0)]
      have hd : 0 < (z 0 - w 0) ^ 2 := by have := sub_ne_zero.2 h0; positivity
      have hS : ((z 1 + w 1) / 2) ^ 2 < b ^ 2 - k * ((z 0 + w 0) / 2) ^ 2 := by
        nlinarith [sq_nonneg (z 1 - w 1), mul_pos hk0 hd]
      have hr : |(z 1 + w 1) / 2| < √(b ^ 2 - k * ((z 0 + w 0) / 2) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hS
      obtain ⟨hq1, hq2⟩ := hpt _ hm
      have e1 := (hF _).1 hq1; have e2 := (hF _).1 hq2
      have c1 := h1 _ hq1; have c2 := h1 _ hq2
      have c3 := h2 _ hq1; have c4 := h2 _ hq2
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at c1 c2 c3 c4 e1 e2
      generalize √(b ^ 2 - k * ((z 0 + w 0) / 2) ^ 2) = R at *
      obtain ⟨l1, l2⟩ := abs_lt.1 hr
      have hx1 : x 1 = 0 := by
        rcases lt_trichotomy (x 1) 0 with h | h | h
        · exfalso
          have := mul_pos (neg_pos.2 h) (show 0 < (z 1 + w 1) / 2 + R by linarith)
          nlinarith [mul_nonneg (sub_nonneg.2 hk1) hd.le]
        · exact h
        · exfalso
          have := mul_pos h (show 0 < R - (z 1 + w 1) / 2 by linarith)
          nlinarith [mul_nonneg (sub_nonneg.2 hk1) hd.le]
      rw [hx1] at c1 c3 hzw hwz
      have hk2 : (1 - k) * (z 0 - w 0) ^ 2 ≤ 0 := by nlinarith
      have hk3 : 1 - k = 0 := by nlinarith
      refine ⟨0, by simpa using ha, ?_, hx1⟩
      have : x 0 * (z 0 - w 0) = 0 := by
        have : k = 1 := by linarith
        subst this
        nlinarith
      simpa using (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h0)
  · rintro ⟨t, ht, h0, h1⟩
    obtain ⟨hq1, hq2⟩ := hpt t ht.le
    have e1 := (hF _).1 hq1; have e2 := (hF _).1 hq2
    have ht2 : t ^ 2 < a ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 ht).1]) (abs_lt.1 ht).2
    have hpos : 0 < √(b ^ 2 - k * t ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    refine ⟨?_, _, hq1, _, hq2, fun h => ?_, (near hq1).2 fun w hw => ?_, (near hq2).2 fun w hw => ?_⟩
    · show x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 < 1
      rw [h1, h0]
      have : ((1 - k) * t) ^ 2 < a ^ 2 := by
        have : (1 - k) ^ 2 ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg t), mul_pow (1 - k) t 2]
      simpa using (div_lt_one (by positivity)).2 this
    · have := congrArg (fun z : Plane => z 1) h
      simp at this; linarith
    · have ew := (hF w).1 hw
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 ⊢
      rw [h0, h1]
      nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sq_nonneg (w 0 - t))]
    · have ew := (hF w).1 hw
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e2 ⊢
      rw [h0, h1]
      nlinarith [mul_nonneg (sub_nonneg.2 hk1) (sq_nonneg (w 0 - t))]

end CL382553

open CL382553 OMA.S_mo_382553_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_382553_c2.main := by
  intro a b hb
  constructor
  · intro h
    have ha := hb.trans h
    have hk : 0 < 1 - b ^ 2 / a ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; exact pow_lt_pow_left₀ h hb.le two_ne_zero
    have e : (a ^ 2 - b ^ 2) / a = (1 - b ^ 2 / a ^ 2) * a := by field_simp
    ext x
    rw [core hb h.le]
    show _ ↔ |x 0| < (a ^ 2 - b ^ 2) / a ∧ x 1 = 0
    rw [e]
    constructor
    · rintro ⟨t, h1, h2, h3⟩
      refine ⟨?_, h3⟩
      rw [h2, abs_mul, abs_of_pos hk]; exact mul_lt_mul_of_pos_left h1 hk
    · rintro ⟨h1, h2⟩
      refine ⟨x 0 / (1 - b ^ 2 / a ^ 2), ?_, by rw [mul_div_cancel₀ _ hk.ne'], h2⟩
      rw [abs_div, abs_of_pos hk, div_lt_iff₀ hk]; linarith
  · rintro rfl
    ext x
    rw [core hb le_rfl, div_self (by positivity)]
    constructor
    · rintro ⟨t, -, h2, h3⟩
      ext i; fin_cases i <;> simp_all
    · rintro rfl
      exact ⟨0, by simpa using hb, by simp, rfl⟩
