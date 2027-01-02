import OMAStatements.S_arxiv_2207_10072_c2
import Mathlib

namespace GW2207

open Topology Set Metric Filter OMA.S_arxiv_2207_10072_c2
open scoped Gradient

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The slab around the critical level, cut by a ball, once its sphere misses the level and it is convex. -/
theorem core {f : E → ℝ} {x₀ : E} (hf : Continuous f) (h : IsIsolatedCritical f x₀) {r : ℝ} (hr : 0 < r)
    (H : ∀ R > 0, closedBall x₀ R ⊆ ball x₀ r → (∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀) →
      (∀ y ∈ sphere x₀ R, f y ≠ f x₀) ∧ ∀ ε > 0, Convex ℝ ({x | dist (f x) (f x₀) ≤ ε} ∩ closedBall x₀ R)) :
    AdmitsCylindricalBallNhds f x₀ := by
  intro W hW δ hδ
  obtain ⟨R, hR, hs⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hW (ball_mem_nhds x₀ hr)) (eventually_nhdsWithin_iff.1 h.2))
  have hcrit : ∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀ :=
    fun x hx h0 => by_contra fun hne => (hs hx).2 hne h0
  obtain ⟨hne, hconv⟩ := H R hR (fun x hx => (hs hx).1.2) hcrit
  obtain ⟨c, hc, hcle⟩ := (isCompact_sphere x₀ R).exists_forall_le' (a := (0 : ℝ))
    (hf.dist (continuous_const (y := f x₀))).continuousOn fun y hy => dist_pos.2 (hne y hy)
  obtain ⟨ε, hε, hεc⟩ := exists_between (lt_min hδ hc)
  have hsph : ∀ y ∈ sphere x₀ R, ε < dist (f y) (f x₀) :=
    fun y hy => hεc.trans_le ((min_le_right _ _).trans (hcle y hy))
  have hcl : IsClosed {x | dist (f x) (f x₀) ≤ ε} := isClosed_closedBall.preimage hf
  have hcpt := (isCompact_closedBall x₀ R).inter_left hcl
  have hnhd : {x | dist (f x) (f x₀) ≤ ε} ∩ closedBall x₀ R ∈ 𝓝 x₀ :=
    inter_mem (hf.continuousAt (closedBall_mem_nhds _ hε)) (closedBall_mem_nhds _ hR)
  refine ⟨ε, hεc.trans_le (min_le_left _ _), _, fun x hx => (hs hx.2).1.1,
    hε, hcpt, hnhd, fun x hx => hcrit x hx.2, fun x hx => Real.closedBall_eq_Icc.subset hx.1, ?_, ?_, ?_⟩
  · rintro γ a b hγ hlev ⟨t₀, ht₀, h₀⟩ t ht
    rw [← Real.closedBall_eq_Icc] at hlev
    refine ⟨hlev t ht, mem_closedBall.2 <| le_of_not_gt fun hlt => ?_⟩
    obtain ⟨s, hs, hsR⟩ := isPreconnected_Icc.intermediate_value ht₀ ht
      ((continuous_id.dist continuous_const).comp_continuousOn (HasDerivWithinAt.continuousOn hγ)) ⟨h₀.2, hlt.le⟩
    exact (hsph _ hsR).not_ge (hlev s hs)
  · obtain ⟨e, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (hconv ε hε)
      ⟨x₀, mem_interior_iff_mem_nhds.2 hnhd⟩ hcpt.isBounded
    rw [hcpt.isClosed.closure_eq] at h2
    exact ⟨(e.image _).trans (.setCongr h2)⟩
  · intro x hx
    rcases frontier_inter_subset _ _ hx with ⟨h1, -⟩ | ⟨h1, h2⟩
    · have := hf.frontier_preimage_subset (closedBall (f x₀) ε) h1
      rwa [Real.closedBall_eq_Icc, frontier_Icc (by linarith)] at this
    · exact ((hsph x (frontier_closedBall_subset_sphere h2)).not_ge (hcl.closure_eq.subset h1)).elim

/-- the convex case, in a form that is invariant under `f ↦ -f` -/
theorem cvx {f : E → ℝ} {x₀ : E} (hf : Differentiable ℝ f) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hsub : closedBall x₀ R ⊆ ball x₀ r) (h0 : ∇ f x₀ = 0) (hcrit : ∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀)
    (hc : ConvexOn ℝ (ball x₀ r) f) :
    (∀ y ∈ sphere x₀ R, f y ≠ f x₀) ∧ ∀ ε > 0, Convex ℝ ({x | dist (f x) (f x₀) ≤ ε} ∩ closedBall x₀ R) := by
  have hmin : ∀ y ∈ ball x₀ r, f x₀ ≤ f y := fun y hy => by
    have h1 : HasFDerivAt f (0 : E →L[ℝ] ℝ) (AffineMap.lineMap x₀ y (0 : ℝ)) := by
      simpa [h0] using (hf x₀).hasGradientAt.hasFDerivAt
    simpa [slope] using (hc.comp_affineMap (AffineMap.lineMap x₀ y)).le_slope_of_hasDerivAt (x := 0) (y := 1)
      (by simpa using hr) (by simpa using hy) one_pos (h1.comp_hasDerivAt _ AffineMap.hasDerivAt_lineMap)
  refine ⟨fun y hy e => ?_, fun ε _ => ?_⟩
  · have h : IsMinOn f (ball x₀ r) y := fun z hz => e ▸ hmin z hz
    have hyR := sphere_subset_closedBall hy
    exact ne_of_mem_sphere hy hR.ne' <| hcrit y hyR <| by
      rw [gradient, (h.isLocalMin (isOpen_ball.mem_nhds (hsub hyR))).fderiv_eq_zero, map_zero]
  · convert (hc.subset hsub (convex_closedBall x₀ R)).convex_le (f x₀ + ε) using 1
    ext x
    rw [inter_comm]
    exact and_congr_right fun h => by
      rw [mem_ofPred, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmin x (hsub h))), sub_le_iff_le_add']

theorem line {f : ℝ → ℝ} {x₀ : ℝ} (hf : Differentiable ℝ f) {R : ℝ} (hR : 0 < R)
    (hcrit : ∀ x ∈ closedBall x₀ R, ∇ f x = 0 → x = x₀) :
    (∀ y ∈ sphere x₀ R, f y ≠ f x₀) ∧ ∀ ε > 0, Convex ℝ ({x | dist (f x) (f x₀) ≤ ε} ∩ closedBall x₀ R) := by
  have hb := (convex_closedBall x₀ R).ordConnected
  have hm : ∀ c ∈ closedBall x₀ R, StrictMonoOn f (uIcc c x₀) ∨ StrictAntiOn f (uIcc c x₀) := fun c hc => by
    have hne : ∀ x ∈ interior (uIcc c x₀), deriv f x ≠ 0 := fun x hx h => by
      rw [hcrit x (hb.uIcc_subset hc (mem_closedBall_self hR.le) (interior_subset hx))
        (by rwa [gradient_eq_deriv']), uIcc, interior_Icc] at hx
      simp at hx
      exact lt_asymm hx.1 hx.2
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_uIcc c x₀).interior
      (fun x _ => (hf x).hasDerivAt.hasDerivWithinAt) hne with h | h
    · exact .inr (strictAntiOn_of_deriv_neg (convex_uIcc _ _) hf.continuous.continuousOn h)
    · exact .inl (strictMonoOn_of_deriv_pos (convex_uIcc _ _) hf.continuous.continuousOn h)
  refine ⟨fun y hy e => ne_of_mem_sphere hy hR.ne' ?_,
    fun ε _ => OrdConnected.convex ⟨fun a ha b hb' x hx => ?_⟩⟩
  · exact (hm y (sphere_subset_closedBall hy)).elim (·.injOn) (·.injOn) left_mem_uIcc right_mem_uIcc e
  · have key : ∀ c ∈ closedBall x₀ R, x ∈ uIcc c x₀ → dist (f x) (f x₀) ≤ dist (f c) (f x₀) := fun c hc h =>
      Real.dist_right_le_of_mem_uIcc <| (hm c hc).elim (·.monotoneOn.mapsTo_uIcc h) (·.antitoneOn.mapsTo_uIcc h)
    refine ⟨?_, hb.out ha.2 hb'.2 hx⟩
    rcases uIcc_subset_uIcc_union_uIcc (b := x₀) (Icc_subset_uIcc hx) with h | h
    · exact (key a ha.2 h).trans ha.1
    · exact (key b hb'.2 (uIcc_comm x₀ b ▸ h)).trans hb'.1

end GW2207

open GW2207 Topology Set Metric OMA.S_arxiv_2207_10072_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_10072_c2.main := by
  constructor
  · rintro m - f x₀ hf hcr ⟨r, hr, hcc⟩
    have hd : Differentiable ℝ f := hf.differentiable (by simp)
    refine core hf.continuous hcr hr fun R hR hsub hcrit => ?_
    rcases hcc with h | h
    · exact cvx hd hr hR hsub hcr.1 hcrit h
    · simpa using cvx hd.neg hr hR hsub (by simpa [gradient, fderiv_neg] using hcr.1)
        (fun x hx h => hcrit x hx (by simpa [gradient, fderiv_neg] using h)) h.neg
  · intro f x₀ hf hcr
    exact core hf.continuous hcr one_pos fun R hR _ hcrit => line (hf.differentiable (by simp)) hR hcrit
