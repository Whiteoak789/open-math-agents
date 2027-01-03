import OMAStatements.S_mo_371425_c2
import Mathlib

namespace DiamRatio
open Set Metric

private lemma conv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {p : E}
    (hp : p ∈ K) : AntitoneOn (fun r : ℝ => diam (K ∩ ball p r) / r) (Ioi 0) := by
  intro r hr R hR hrR
  have hr : 0 < r := hr
  have hR : 0 < R := hR
  have hb : Bornology.IsBounded (K ∩ ball p r) := isBounded_ball.subset inter_subset_right
  have hl : 0 < r / R := div_pos hr hR
  have hl1 : r / R ≤ 1 := (div_le_one hR).2 hrR
  have hin : ∀ x ∈ K ∩ ball p R, p + (r / R) • (x - p) ∈ K ∩ ball p r := by
    intro x hx
    refine ⟨hK.add_smul_sub_mem hp hx.1 ⟨hl.le, hl1⟩, ?_⟩
    have h := hx.2
    rw [mem_ball, dist_eq_norm] at h ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    calc r / R * ‖x - p‖ < r / R * R := by gcongr
      _ = r := div_mul_cancel₀ _ hR.ne'
  show diam (K ∩ ball p R) / R ≤ diam (K ∩ ball p r) / r
  have key : diam (K ∩ ball p R) ≤ diam (K ∩ ball p r) / (r / R) := by
    refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    rw [le_div_iff₀ hl]
    have h := dist_le_diam_of_mem hb (hin x hx) (hin y hy)
    rwa [dist_add_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg hl.le, mul_comm] at h
  rw [div_le_iff₀ hR]
  calc _ ≤ _ := key
    _ = _ := by field_simp

private lemma two {X : Type} [MetricSpace X] [ConnectedSpace X] (p : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    diam (ball p R) / R ≤ 2 * (diam (ball p r) / r) := by
  have hR : 0 < R := hr.trans_le hrR
  by_cases h : ∃ y, r ≤ dist y p
  · obtain ⟨y, hy⟩ := h
    have h1 : r ≤ diam (ball p r) := by
      refine le_of_forall_lt fun s hs => ?_
      have hs' : max s 0 < r := max_lt hs hr
      obtain ⟨s', h1, h2⟩ := exists_between hs'
      obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge (c := s') (f := fun z : X => dist z p)
        (by fun_prop) ⟨p, by simpa using (le_max_right s 0).trans h1.le⟩ ⟨y, h2.le.trans hy⟩
      have hz : dist z p = s' := hz
      have := dist_le_diam_of_mem isBounded_ball (show z ∈ ball p r by rw [mem_ball, hz]; exact h2)
        (mem_ball_self hr)
      rw [hz] at this
      exact ((le_max_left s 0).trans_lt h1).trans_le this
    have h2 : diam (ball p R) ≤ 2 * R := diam_ball hR.le
    have h3 : diam (ball p R) / R ≤ 2 := (div_le_iff₀ hR).2 h2
    have h4 : 1 ≤ diam (ball p r) / r := (one_le_div hr).2 h1
    linarith
  · push Not at h
    have e1 : ball p r = univ := eq_univ_of_forall h
    have e2 : ball p R = univ := eq_univ_of_forall fun y => (h y).trans_le hrR
    rw [e1, e2]
    have h5 : 0 ≤ diam (univ : Set X) / r := div_nonneg diam_nonneg hr.le
    have h6 : diam (univ : Set X) / R ≤ diam (univ : Set X) / r := by
      have : 0 ≤ diam (univ : Set X) := diam_nonneg
      gcongr
    linarith

/-- The tripod, in the plane with the maximum norm. -/
private def T : Set (ℝ × ℝ) := {q | -1 ≤ q.1 ∧ |q.2| = max q.1 0}

private lemma T_conn : IsConnected T := by
  have e : T = (fun x : ℝ => (x, max x 0)) '' Ici (-1) ∪ (fun x : ℝ => (x, -max x 0)) '' Ici (-1) := by
    ext ⟨x, y⟩
    simp only [T, mem_setOf_eq, mem_union, mem_image, mem_Ici, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases abs_choice y with h | h
      · exact Or.inl ⟨x, h1, rfl, by rw [← h2, h]⟩
      · exact Or.inr ⟨x, h1, rfl, by rw [← h2, h, neg_neg]⟩
    · rintro (⟨z, h1, rfl, rfl⟩ | ⟨z, h1, rfl, rfl⟩)
      · exact ⟨h1, abs_of_nonneg (le_max_right _ _)⟩
      · exact ⟨h1, by rw [abs_neg, abs_of_nonneg (le_max_right _ _)]⟩
  rw [e]
  refine IsConnected.union ⟨((-1 : ℝ), (0 : ℝ)), ⟨-1, by simp, by simp⟩, ⟨-1, by simp, by simp⟩⟩ ?_ ?_
  · exact isConnected_Ici.image _ (by fun_prop)
  · exact isConnected_Ici.image _ (by fun_prop)

private lemma sharp {c : ℝ} (hc : c < 2) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ConnectedSpace X) (p : X) (r R : ℝ),
      0 < r ∧ r ≤ R ∧ c * (diam (ball p r) / r) < diam (ball p R) / R := by
  have hc' : 0 < 2 - c := by linarith
  let p : T := ⟨((-1 : ℝ), (0 : ℝ)), by simp [T]⟩
  let s : ℝ := (2 * |c| + 1) / (2 - c)
  have hs : 0 < s := by positivity
  have hs2 : (2 - c) * s = 2 * |c| + 1 := by simp only [s]; field_simp
  refine ⟨T, inferInstance, Subtype.connectedSpace T_conn, p, 1, s + 2, one_pos, by linarith, ?_⟩
  have h1 : diam (ball p 1) ≤ 1 := by
    have hz : ∀ a : T, a ∈ ball p 1 → -1 ≤ a.1.1 ∧ a.1.1 ≤ 0 ∧ a.1.2 = 0 := by
      intro a ha
      have h2 : dist a.1.1 (-1) < 1 := lt_of_le_of_lt (le_max_left _ _) ha
      rw [Real.dist_eq, abs_lt] at h2
      have h3 : a.1.1 ≤ 0 := by linarith
      refine ⟨a.2.1, h3, ?_⟩
      have := a.2.2
      rw [max_eq_right h3] at this
      exact abs_eq_zero.1 this
    refine diam_le_of_forall_dist_le zero_le_one fun a ha b hb => ?_
    obtain ⟨a1, a2, a3⟩ := hz a ha
    obtain ⟨b1, b2, b3⟩ := hz b hb
    show max (dist a.1.1 b.1.1) (dist a.1.2 b.1.2) ≤ 1
    rw [a3, b3, dist_self, Real.dist_eq]
    refine max_le (abs_le.2 ⟨by linarith, by linarith⟩) zero_le_one
  let u : T := ⟨(s, s), by simp only [T, mem_setOf_eq]; rw [max_eq_left hs.le, abs_of_pos hs]; exact ⟨by linarith, rfl⟩⟩
  let v : T := ⟨(s, -s), by
    simp only [T, mem_setOf_eq]; rw [max_eq_left hs.le, abs_neg, abs_of_pos hs]; exact ⟨by linarith, rfl⟩⟩
  have hu : u ∈ ball p (s + 2) := by
    show max (dist s (-1)) (dist s 0) < s + 2
    rw [Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hv : v ∈ ball p (s + 2) := by
    show max (dist s (-1)) (dist (-s) 0) < s + 2
    rw [Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h2 : 2 * s ≤ diam (ball p (s + 2)) := by
    have h3 := dist_le_diam_of_mem isBounded_ball hu hv
    have h4 : dist s (-s) ≤ dist u v := le_max_right (dist s s) (dist s (-s))
    rw [Real.dist_eq, abs_of_pos (by linarith)] at h4
    linarith
  rw [div_one, lt_div_iff₀ (by linarith)]
  have h0 : 0 ≤ diam (ball p 1) := diam_nonneg
  rcases le_or_gt c 0 with h | h
  · have : c * diam (ball p 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h0
    nlinarith
  · rw [abs_of_pos h] at hs2
    have : c * diam (ball p 1) ≤ c := by nlinarith
    nlinarith

end DiamRatio

open DiamRatio in
theorem OMA.solution : type_of% @OMA.S_mo_371425_c2.main :=
  ⟨fun _ _ _ _ hK _ hp => conv hK hp, fun _ _ _ p _ _ h1 h2 => two p h1 h2, fun _ hc => sharp hc⟩
