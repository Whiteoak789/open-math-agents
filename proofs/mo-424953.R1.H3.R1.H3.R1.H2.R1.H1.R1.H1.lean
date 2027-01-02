import OMAReductions.R_mo_424953_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Every closed surface has a formal immersion into three-space

Target: `mo-424953.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1`, a step of the reduction
`reductions/mo-424953.R1.H3.R1.H3.R1.H2.R1.H1.R1.lean`.
Question: https://mathoverflow.net/questions/424953

**The result is known.** For a closed surface `w₂ + w₁² = 0` (Wu's formula), so the tangent bundle plus its
determinant line bundle is trivial, which is the statement. No novelty is claimed. The proof below uses neither
characteristic classes nor the classification of surfaces:

1. A generic linear projection of an embedding gives `f : M → ℝ³` whose only singularities are transverse double
   points and cross-caps (`Surf.gen`).
2. The double points, closed up by the cross-caps, form a compact one-manifold in `M × M`. The swap of the two
   factors is an involution whose fixed points are the cross-caps, so their number is even (`Surf.even_caps`).
3. A diffeomorphism moves all cross-caps into one chart disc (`Surf.move`).
4. Over an annulus around them the frame given by `df` lifts to the unit quaternions, because their number is even.
   The lift misses a direction, so it extends over the disc (`Surf.core`).

Two parts are copied from other proofs of this project, with source links: a smooth Sard theorem with parametric
transversality, and the theorem that a compact connected one-manifold is a circle.
-/

/-! ### Part: Sard -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-442914.lean (via LTS Wiki)
section
open Set Filter Metric TopologicalSpace Function
open scoped Topology ContDiff NNReal ENNReal

namespace Jet

section Straighten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem straighten {f : E → F} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s)
    (h : Surjective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E (F × (fderiv ℝ f x).ker),
      x ∈ e.source ∧ e.source ⊆ s ∧ (∀ y, (e y).1 = f y) ∧
      (∀ y ∈ e.source, ∃ A : E ≃L[ℝ] (F × (fderiv ℝ f x).ker),
        HasFDerivAt e (A : E →L[ℝ] _) y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  let B := fderiv ℝ f x
  haveI : CompleteSpace B.ker := FiniteDimensional.complete ℝ B.ker
  have hfx := (hf x hx).contDiffAt (hs.mem_nhds hx)
  have hb : HasStrictFDerivAt f B x := hfx.hasStrictFDerivAt (by simp)
  let P := B.ker_closedComplemented_of_finiteDimensional_range
  let D := HasStrictFDerivAt.implicitFunctionDataOfComplemented f B hb
    (LinearMap.range_eq_top.2 h) P
  let e₀ := D.toOpenPartialHomeomorph
  have hprod : ContDiffOn ℝ ∞ e₀ s := by
    change ContDiffOn ℝ ∞ (fun y => (f y, (Classical.choose P) (y - x))) s
    exact hf.prodMk (((Classical.choose P).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hprodAt := (hprod x hx).contDiffAt (hs.mem_nhds hx)
  let A := D.leftDeriv.equivProdOfSurjectiveOfIsCompl D.rightDeriv D.range_leftDeriv
    D.range_rightDeriv D.isCompl_ker
  have hderiv : HasFDerivAt e₀ (A : E →L[ℝ] _) x := D.hasStrictFDerivAt.hasFDerivAt
  have hn : { y : E | ∃ A : E ≃L[ℝ] (F × B.ker), (A : E →L[ℝ] _) = fderiv ℝ e₀ y } ∈ 𝓝 x := by
    have ha := A.nhds
    rw [← hderiv.fderiv] at ha
    exact (hprodAt.continuousAt_fderiv (by simp)).preimage_mem_nhds ha
  rcases _root_.mem_nhds_iff.1 (inter_mem hn (hs.mem_nhds hx)) with ⟨u, hu, huopen, hxu⟩
  let e := e₀.restrOpen u huopen
  have hsub : e.source ⊆ s := fun y hy => (hu hy.2).2
  have hde : ∀ y ∈ e.source, ∃ A : E ≃L[ℝ] (F × B.ker), HasFDerivAt e (A : E →L[ℝ] _) y := by
    intro y hy
    obtain ⟨A, hA⟩ := (hu hy.2).1
    refine ⟨A, ?_⟩
    rw [hA]
    exact ((hprod y (hsub hy)).contDiffAt (hs.mem_nhds (hsub hy))).differentiableAt (by simp)
      |>.hasFDerivAt
  refine ⟨e, ⟨D.pt_mem_toOpenPartialHomeomorph_source, hxu⟩, hsub, fun _ => rfl,
    hde, hprod.mono hsub, ?_⟩
  intro y hy
  have hy' := e.map_target hy
  obtain ⟨A, hA⟩ := hde (e.symm y) hy'
  have hfwd : ContDiffAt ℝ ∞ e (e.symm y) :=
    (hprod _ (hsub hy')).contDiffAt (hs.mem_nhds (hsub hy'))
  exact (e.contDiffAt_symm hy hA hfwd).contDiffWithinAt

end Straighten
section Flat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem flat_estimate {f : E → F} {s K : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hKs : K ⊆ s) (hK : Convex ℝ K)
    {d : ℕ} (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ K, ‖iteratedFDeriv ℝ d f z‖ ≤ C)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hflat : ∀ j, 0 < j → j < d → iteratedFDeriv ℝ j f x = 0) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ d := by
  have aux (r j : ℕ) (hjd : j + r = d) (hr : 0 < r) (z : E) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ j f z - iteratedFDeriv ℝ j f x‖ ≤ C * ‖z - x‖ ^ r := by
    induction r generalizing j z with
    | zero => omega
    | succ r ih =>
      have hseg := hK.segment_subset hx hz
      have hball : segment ℝ x z ⊆ closedBall x ‖z - x‖ :=
        (convex_closedBall x _).segment_subset (mem_closedBall_self (norm_nonneg _))
          (by rw [mem_closedBall, dist_eq_norm])
      rw [pow_succ, ← mul_assoc]
      refine Convex.norm_image_sub_le_of_norm_fderiv_le
          (𝕜 := ℝ) (f := iteratedFDeriv ℝ j f) (s := segment ℝ x z) (fun w hw => ?_) (fun w hw => ?_)
          (convex_segment x z) (left_mem_segment ..) (right_mem_segment ..)
      · exact (hf w (hKs (hseg hw))).contDiffAt (hs.mem_nhds (hKs (hseg hw)))
          |>.differentiableAt_iteratedFDeriv (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
      · rw [norm_fderiv_iteratedFDeriv]
        by_cases hr₀ : r = 0
        · subst r
          have he : j + 1 = d := by omega
          rw [he, pow_zero, mul_one]
          exact hbound w (hseg hw)
        · have hw' := ih (j + 1) (by omega) (by omega) w (hseg hw)
          rw [hflat (j + 1) (by omega) (by omega), sub_zero] at hw'
          have hb : ‖w - x‖ ≤ ‖z - x‖ := by simpa [dist_eq_norm] using hball hw
          exact hw'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) hC)
  have h := aux d 0 (Nat.zero_add d) hd y hy
  rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map] at h

theorem isMeagre_image_flat {f : E → F} [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hF : 0 < Module.finrank ℝ F)
    {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    IsMeagre (f '' {x ∈ s | ∀ j : ℕ, 0 < j → iteratedFDeriv ℝ j f x = 0}) := by
  let A : Set E := {x ∈ s | ∀ j : ℕ, 0 < j → iteratedFDeriv ℝ j f x = 0}
  have hall (x : E) (hx : x ∈ A) : ∃ r > 0, closedBall x r ⊆ s := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hs.mem_nhds hx.1)
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose! r hr hsub using hall
  obtain ⟨t, htA, htc, ht⟩ := countable_cover_nhdsWithin
    (s := A) (f := fun x => closedBall x (r x))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (hr x hx)))
  change IsMeagre (f '' A)
  refine IsMeagre.mono (t := f '' A) (s := ⋃ x ∈ t, f '' (A ∩ closedBall x (r x))) ?_
    (isMeagre_biUnion htc (fun x hx => ?_))
  · rintro y ⟨z, hz, rfl⟩
    rcases mem_iUnion₂.1 (ht hz) with ⟨w, hw, hzw⟩
    exact mem_iUnion₂.2 ⟨w, hw, mem_image_of_mem f ⟨hz, hzw⟩⟩
  · let K := closedBall x (r x)
    have hKs : K ⊆ s := hsub x (htA hx)
    have hKc : IsCompact K := isCompact_closedBall _ _
    have hdcont (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) K := by
      intro y hy
      have hny := hs.mem_nhds (hKs hy)
      exact (((hf y (hKs hy)).contDiffAt hny).continuousAt_iteratedFDeriv
        (k := j) (WithTop.coe_le_coe.mpr le_top)).continuousWithinAt
    have hAc : IsCompact (A ∩ K) := by
      have hclosed : IsClosed ((↑) ⁻¹' A : Set K) := by
        have he : ((↑) ⁻¹' A : Set K) =
            ⋂ j : {j : ℕ // 0 < j}, (fun y : K => iteratedFDeriv ℝ j.val f y.val) ⁻¹' {0} := by
          ext y
          simp only [mem_preimage, mem_iInter, mem_singleton_iff, Subtype.forall]
          exact and_iff_right (hKs y.property)
        rw [he]
        exact isClosed_iInter (fun j => isClosed_singleton.preimage
          (continuousOn_iff_continuous_restrict.mp (hdcont j.val)))
      haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
      have him := hclosed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : K → E))
      simpa [image_preimage_eq_inter_range] using him
    have him : IsCompact (f '' (A ∩ K)) := hAc.image_of_continuousOn
      (hf.continuousOn.mono (inter_subset_right.trans hKs))
    let d := Module.finrank ℝ E + 1
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hdcont d)
    let Cpos : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
    have hco : ENNReal.ofReal (Cpos : ℝ) = (Cpos : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have hholder : HolderOnWith Cpos (d : ℝ≥0) f (A ∩ K) := by
      intro y hy z hz
      have h := flat_estimate hs hf hKs (convex_closedBall _ _) (d := d) (by dsimp [d]; omega)
        Cpos.property (fun w hw => (hC w hw).trans (le_max_left _ _)) hz.2 hy.2
        (fun j hj _ => hz.1.2 j hj)
      have hh := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul Cpos.property] at hh
      erw [hco, ENNReal.ofReal_pow (norm_nonneg _)] at hh
      simpa only [edist_dist, dist_eq_norm, NNReal.coe_natCast, ENNReal.rpow_natCast] using hh
    have hdim : dimH (f '' (A ∩ K)) < Module.finrank ℝ F := by
      refine (hholder.dimH_image_le (by norm_cast; dsimp [d]; omega)).trans_lt ?_
      refine ENNReal.div_lt_of_lt_mul ?_
      rw [ENNReal.coe_natCast, ← Nat.cast_mul]
      apply (dimH_mono (subset_univ _)).trans_lt
      rw [Real.dimH_univ_eq_finrank]
      exact_mod_cast (show Module.finrank ℝ E < Module.finrank ℝ F * d by
        have h := Nat.mul_le_mul_right d (show 1 ≤ Module.finrank ℝ F by omega)
        rw [one_mul] at h
        exact (Nat.lt_succ_self _).trans_le h)
    exact (him.isClosed.isNowhereDense_iff.mpr
      (interior_eq_empty_iff_dense_compl.mpr (dense_compl_of_dimH_lt_finrank hdim))).isMeagre

end Flat

universe u

open Function
open ContinuousLinearMap (fst snd inl inr)

def SardBelow (d : ℕ) : Prop :=
  ∀ (E F : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Module.finrank ℝ E < d →
    ∀ (s : Set E) (f : E → F), IsOpen s → ContDiffOn ℝ ∞ f s →
    IsMeagre (f '' {x ∈ s | ¬ Surjective (fderiv ℝ f x)})

theorem meagre_image_of_locally {E F : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [TopologicalSpace F] {f : E → F} {A : Set E}
    (h : ∀ x ∈ A, ∃ K ∈ 𝓝 x, IsMeagre (f '' (A ∩ K))) : IsMeagre (f '' A) := by
  classical
  choose! K hKn hK using h
  obtain ⟨t, htA, htc, ht⟩ := countable_cover_nhdsWithin (s := A) (f := K)
    (fun x hx => mem_nhdsWithin_of_mem_nhds (hKn x hx))
  refine IsMeagre.mono (t := f '' A) (s := ⋃ x ∈ t, f '' (A ∩ K x)) ?_
    (isMeagre_biUnion htc (fun x hx => hK x (htA hx)))
  rintro y ⟨z, hz, rfl⟩
  rcases mem_iUnion₂.1 (ht hz) with ⟨w, hw, hzw⟩
  exact mem_iUnion₂.2 ⟨w, hw, mem_image_of_mem f ⟨hz, hzw⟩⟩

theorem continuousLinear_surjective_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsOpen {L : E →L[ℝ] F | Surjective L} := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine isOpen_iff_mem_nhds.2 fun L hL => ?_
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hL)
  have hc : Continuous fun A : E →L[ℝ] F => A.comp R :=
    ((ContinuousLinearMap.compL ℝ F E F).flip R).continuous
  have hunit : IsUnit (L.comp R) := by rw [hR]; exact isUnit_one
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds (x := L.comp R) hunit)) ?_
  intro A hA
  change Surjective A
  intro y
  obtain ⟨z, hz⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hA).2 y
  exact ⟨R z, hz⟩

theorem critical_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s K : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hKc : IsCompact K) (hKs : K ⊆ s) :
    IsCompact ({x ∈ s | ¬ Surjective (fderiv ℝ f x)} ∩ K) := by
  let A := {x ∈ s | ¬ Surjective (fderiv ℝ f x)}
  have hcd : ContinuousOn (fderiv ℝ f) K :=
    (hf.fderiv_of_isOpen (m := 0) hs (by simp)).continuousOn.mono hKs
  have hclosed : IsClosed ((↑) ⁻¹' A : Set K) := by
    have he : ((↑) ⁻¹' A : Set K) =
        (fun y : K => fderiv ℝ f y.val) ⁻¹' {L : E →L[ℝ] F | Surjective L}ᶜ := by
      ext y
      exact and_iff_right (hKs y.property)
    rw [he]
    exact continuousLinear_surjective_open.isClosed_compl.preimage
      (continuousOn_iff_continuous_restrict.mp hcd)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have him := hclosed.isCompact.image (continuous_subtype_val : Continuous (Subtype.val : K → E))
  simpa [image_preimage_eq_inter_range] using him

theorem exists_detect_derivative {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E →L[ℝ] F} (hL : L ≠ 0) :
    ∃ p : F →L[ℝ] ℝ, Surjective p ∧ Surjective (p.comp L) := by
  have hy : ∃ y, L y ≠ 0 := by
    by_contra! h
    exact hL (ContinuousLinearMap.ext h)
  obtain ⟨y, hy⟩ := hy
  obtain ⟨p, _, hp⟩ := exists_dual_vector ℝ (L y) (norm_ne_zero_iff.mpr hy)
  have hp' : p (L y) ≠ 0 := hp ▸ norm_ne_zero_iff.mpr hy
  refine ⟨p, ?_, ?_⟩
  · exact LinearMap.surjective_iff_ne_zero.2 fun hz =>
      hp' (congrArg (fun A : F →ₗ[ℝ] ℝ => A (L y)) hz)
  · exact LinearMap.surjective_iff_ne_zero.2 fun hz =>
      hp' (congrArg (fun A : E →ₗ[ℝ] ℝ => A y) hz)

noncomputable def splitLinear {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (p : E →L[ℝ] F)
    (hp : Surjective p) : E ≃L[ℝ] (F × p.ker) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  letI : CompleteSpace p.ker := FiniteDimensional.complete ℝ p.ker
  let P := p.ker_closedComplemented_of_finiteDimensional_range
  exact p.equivProdOfSurjectiveOfIsCompl (Classical.choose P) (LinearMap.range_eq_top.2 hp)
    (LinearMap.range_eq_of_proj (Classical.choose_spec P))
    (LinearMap.isCompl_of_proj (Classical.choose_spec P))

theorem splitLinear_fst {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (p : E →L[ℝ] F)
    (hp : Surjective p) (x : E) : (splitLinear p hp x).1 = p x := rfl

theorem finrank_ker_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : E →L[ℝ] ℝ) (hp : Surjective p) :
    Module.finrank ℝ p.ker < Module.finrank ℝ E := by
  have h := (splitLinear p hp).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

theorem derivative_slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × E → ℝ × F} {s : Set (ℝ × E)}
    (hs : IsOpen s) (hG : ContDiffOn ℝ ∞ G s) (hfst : ∀ q ∈ s, (G q).1 = q.1)
    {q : ℝ × E} (hq : q ∈ s)
    (hslice : Surjective (fderiv ℝ (fun y => (G (q.1, y)).2) q.2)) :
    Surjective (fderiv ℝ G q) := by
  let D := fderiv ℝ G q
  have hD : HasFDerivAt G D q := ((hG q hq).contDiffAt (hs.mem_nhds hq)).differentiableAt
    (by simp) |>.hasFDerivAt
  have hfirst : (fst ℝ ℝ F).comp D = fst ℝ ℝ E := by
    refine HasFDerivAt.unique (x := q) ?_ (fst ℝ ℝ E).hasFDerivAt
    exact ((fst ℝ ℝ F).hasFDerivAt.comp q hD).congr_of_eventuallyEq
      (Filter.mem_of_superset (hs.mem_nhds hq) fun z hz => (hfst z hz).symm)
  have hsecond : fderiv ℝ (fun y => (G (q.1, y)).2) q.2 =
      (snd ℝ ℝ F).comp (D.comp (inr ℝ ℝ E)) := by
    have hin : HasFDerivAt (fun y : E => (q.1, y)) (inr ℝ ℝ E) q.2 := by
      exact (hasFDerivAt_const q.2 (c := q.1)).prodMk (hasFDerivAt_id q.2)
    have hcomp := ((snd ℝ ℝ F).hasFDerivAt.comp q.2 (hD.comp q.2 hin)).fderiv
    simpa only [Function.comp_def, Prod.mk.eta, ContinuousLinearMap.coe_snd'] using hcomp
  intro p
  obtain ⟨v, hv⟩ := hslice (p.2 - (D (p.1, 0)).2)
  rw [hsecond] at hv
  refine ⟨(p.1, 0) + (0, v), ?_⟩
  change D ((p.1, 0) + (0, v)) = p
  rw [map_add]
  apply Prod.ext
  · have h (x : ℝ × E) : (D x).1 = x.1 := DFunLike.congr_fun hfirst x
    simp only [Prod.fst_add, h, add_zero]
  · simp only [Prod.snd_add]
    have hv' : (D (0, v)).2 = p.2 - (D (p.1, 0)).2 := hv
    rw [hv', add_sub_cancel]

section SardSteps

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem sard_positive_rank (ih : SardBelow.{u} (Module.finrank ℝ E))
    {s : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    IsMeagre (f '' {x ∈ s | ¬ Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}) := by
  apply meagre_image_of_locally
  intro x hx
  obtain ⟨p, hp, hp'⟩ := exists_detect_derivative hx.2.2
  let A := {x ∈ s | ¬ Surjective (fderiv ℝ f x)}
  let g := p ∘ f
  have hg : ContDiffOn ℝ ∞ g s := p.contDiff.comp_contDiffOn hf
  have heq (z : E) (hz : z ∈ s) : fderiv ℝ g z = p.comp (fderiv ℝ f z) := by
    exact (p.hasFDerivAt.comp z
      (((hf z hz).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).fderiv
  obtain ⟨e, hxe, hes, hefst, hde, he, hesymm⟩ := straighten hs hg hx.1 (by rwa [heq x hx.1])
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds hxe)
  let K := closedBall x (r / 2)
  have hKe : K ⊆ e.source := (closedBall_subset_ball (by linarith)).trans hrsub
  refine ⟨K, closedBall_mem_nhds _ (by positivity), IsMeagre.mono (s := f '' (A ∩ K)) ?_ ?_⟩
  · exact image_mono (inter_subset_inter_left _ fun y hy => ⟨hy.1, hy.2.1⟩)
  let J := splitLinear p hp
  let B := (fderiv ℝ g x).ker
  let G : ℝ × B → ℝ × p.ker := J ∘ f ∘ e.symm
  have hG : ContDiffOn ℝ ∞ G e.target := J.contDiff.comp_contDiffOn
    (hf.comp hesymm (fun y hy => hes (e.map_target hy)))
  have hGfst (q : ℝ × B) (hq : q ∈ e.target) : (G q).1 = q.1 := by
    change (J (f (e.symm q))).1 = q.1
    rw [splitLinear_fst]
    change g (e.symm q) = q.1
    rw [← hefst (e.symm q), e.right_inv hq]
  have hcomp : IsCompact ((J ∘ f) '' (A ∩ K)) :=
    (critical_compact hs hf (isCompact_closedBall _ _) (hKe.trans hes)).image_of_continuousOn
      (J.continuous.comp_continuousOn (hf.continuousOn.mono (inter_subset_right.trans (hKe.trans hes))))
  have hmeagre : IsMeagre ((J ∘ f) '' (A ∩ K)) := by
    apply IsNowhereDense.isMeagre
    apply hcomp.isClosed.isNowhereDense_iff.mpr
    by_contra hnon
    obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hnon
    let W := (fun y : p.ker => (q.1, y)) ⁻¹' interior ((J ∘ f) '' (A ∩ K))
    have hW : IsOpen W := isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    have hWne : W.Nonempty := ⟨q.2, hq⟩
    let U := (fun y : B => (q.1, y)) ⁻¹' e.target
    have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
    let Gq := fun y : B => (G (q.1, y)).2
    have hGq : ContDiffOn ℝ ∞ Gq U := contDiff_snd.comp_contDiffOn
      (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy)
    have hBd : Module.finrank ℝ B < Module.finrank ℝ E :=
      finrank_ker_lt (fderiv ℝ g x) (by rwa [heq x hx.1])
    have hm := ih B p.ker hBd U Gq hU hGq
    have hsub : W ⊆ Gq '' {y ∈ U | ¬ Surjective (fderiv ℝ Gq y)} := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := interior_subset hy
      have hzs : z ∈ s := hz.1.1
      have hze := hKe hz.2
      have hq' := e.map_source hze
      have heq1 : (e z).1 = q.1 := by
        rw [hefst, show g z = (J (f z)).1 from (splitLinear_fst p hp (f z)).symm]
        have hfst := congrArg (fun w : ℝ × p.ker => w.1) hzy
        exact hfst
      have hqeq : (q.1, (e z).2) = e z := Prod.ext heq1.symm rfl
      have hGe : G (e z) = (q.1, y) := by
        change J (f (e.symm (e z))) = _
        rwa [e.left_inv hze]
      refine ⟨(e z).2, ⟨show (q.1, (e z).2) ∈ e.target by rwa [hqeq], ?_⟩,
        show (G (q.1, (e z).2)).2 = y by rw [hqeq, hGe]⟩
      intro hsurj
      have hsurjG : Surjective (fderiv ℝ G (e z)) := by
        apply derivative_slice e.open_target hG hGfst hq'
        simpa only [heq1, Gq] using hsurj
      obtain ⟨D, hD⟩ := hde z hze
      have hDs : HasFDerivAt e.symm (D.symm : _ →L[ℝ] _) (e z) := by
        apply e.hasFDerivAt_symm hq'
        rwa [e.left_inv hze]
      have hdf : HasFDerivAt f (fderiv ℝ f z) (e.symm (e z)) := by
        rw [e.left_inv hze]
        exact ((hf z hzs).contDiffAt (hs.mem_nhds hzs)).differentiableAt (by simp)
          |>.hasFDerivAt
      let Jlin : F →L[ℝ] ℝ × p.ker := J
      have heqD : fderiv ℝ G (e z) = Jlin.comp
          ((fderiv ℝ f z).comp (D.symm : _ →L[ℝ] _)) :=
        (Jlin.hasFDerivAt.comp (e z) (hdf.comp (e z) hDs)).fderiv
      apply hz.1.2
      intro w
      obtain ⟨v, hv⟩ := hsurjG (J w)
      rw [heqD] at hv
      exact ⟨D.symm v, J.injective hv⟩
    obtain ⟨y, hyW, hyc⟩ := (dense_of_mem_residual hm).inter_open_nonempty W hW hWne
    exact hyc (hsub hyW)
  have heqim : J '' (f '' (A ∩ K)) = (J ∘ f) '' (A ∩ K) := image_image _ _ _
  rw [← heqim] at hmeagre
  simpa [image_image] using J.symm.toHomeomorph.isInducing.isMeagre_image hmeagre

theorem sard_zero_rank_stratum (ih : SardBelow.{u} (Module.finrank ℝ E))
    [Nontrivial F] {s : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {j : ℕ} (hj : 0 < j) :
    IsMeagre (f '' {x ∈ s | (∀ l : ℕ, 0 < l → l ≤ j → iteratedFDeriv ℝ l f x = 0) ∧
      iteratedFDeriv ℝ (j + 1) f x ≠ 0}) := by
  apply meagre_image_of_locally
  intro x hx
  let H := iteratedFDeriv ℝ j f
  have hH : ContDiffOn ℝ ∞ H s := by
    intro y hy
    exact (((hf y hy).contDiffAt (hs.mem_nhds hy)).iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  have hn : fderiv ℝ H x ≠ 0 := by
    intro h
    apply hx.2.2
    have hn := norm_fderiv_iteratedFDeriv (𝕜 := ℝ) (f := f) (x := x) (n := j)
    apply norm_eq_zero.mp
    rw [← hn]
    change ‖fderiv ℝ H x‖ = 0
    rw [h]
    exact @norm_zero (E →L[ℝ] E [×j]→L[ℝ] F) _
  obtain ⟨p, hp, hp'⟩ := exists_detect_derivative hn
  let g := p ∘ H
  have hg : ContDiffOn ℝ ∞ g s := p.contDiff.comp_contDiffOn hH
  have hg' : fderiv ℝ g x = p.comp (fderiv ℝ H x) :=
    (p.hasFDerivAt.comp x
      (((hH x hx.1).contDiffAt (hs.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hsurg : Surjective (fderiv ℝ g x) := by rwa [hg']
  obtain ⟨e, hxe, hes, hefst, hde, he, hesymm⟩ := straighten hs hg hx.1 hsurg
  let B := (fderiv ℝ g x).ker
  let U := (fun y : B => ((0 : ℝ), y)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  let Ψ := fun y : B => e.symm (0, y)
  have hΨ : ContDiffOn ℝ ∞ Ψ U :=
    hesymm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy
  have hFΨ : ContDiffOn ℝ ∞ (f ∘ Ψ) U := hf.comp hΨ
    (fun _ hy => hes (e.map_target hy))
  have hm := ih B F (finrank_ker_lt _ hsurg) U (f ∘ Ψ) hU hFΨ
  refine ⟨e.source, e.open_source.mem_nhds hxe, hm.mono ?_⟩
  rintro y ⟨z, hz, rfl⟩
  have hz' : (e z).1 = 0 := by
    rw [hefst]
    change p (iteratedFDeriv ℝ j f z) = 0
    simp [hz.1.2.1 j hj le_rfl]
  have hze : (0, (e z).2) = e z := Prod.ext hz'.symm rfl
  have hzU : (e z).2 ∈ U := by
    change (0, (e z).2) ∈ e.target
    rw [hze]
    exact e.map_source hz.2
  have hΨz : Ψ (e z).2 = z := by change e.symm (0, (e z).2) = z; rw [hze, e.left_inv hz.2]
  refine ⟨(e z).2, ⟨hzU, ?_⟩, show f (Ψ (e z).2) = f z by rw [hΨz]⟩
  have hd : fderiv ℝ f z = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_one, hz.1.2.1 1 (by decide) (by omega), norm_zero]
  have hdf : HasFDerivAt f (0 : E →L[ℝ] F) (Ψ (e z).2) := by
    rw [hΨz, ← hd]
    exact ((hf z hz.1.1).contDiffAt (hs.mem_nhds hz.1.1)).differentiableAt (by simp)
      |>.hasFDerivAt
  have hdΨ := ((hΨ _ hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
    |>.hasFDerivAt
  rw [(hdf.comp _ hdΨ).fderiv, ContinuousLinearMap.zero_comp]
  intro hsur
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  obtain ⟨w, hw⟩ := hsur v
  exact hv hw.symm

end SardSteps

theorem sardBelow (d : ℕ) : SardBelow.{u} d := by
  classical
  induction d with
  | zero =>
    intro E F _ _ _ _ _ _ hd
    omega
  | succ d ih =>
    intro E F _ _ _ _ _ _ hd s f hs hf
    by_cases hlt : Module.finrank ℝ E < d
    · exact ih E F hlt s f hs hf
    have hdim : Module.finrank ℝ E = d := by omega
    rw [← hdim] at ih
    rcases subsingleton_or_nontrivial F with hF | hF
    · have hsurj (x : E) : Surjective (fderiv ℝ f x) :=
        fun y => ⟨0, Subsingleton.elim _ _⟩
      simpa only [hsurj, not_true, and_false, setOf_false, image_empty] using
        (IsMeagre.empty : IsMeagre (∅ : Set F))
    haveI : Nontrivial F := hF
    let A := {x ∈ s | ¬ Surjective (fderiv ℝ f x) ∧ fderiv ℝ f x ≠ 0}
    let B := {x ∈ s | ∀ l : ℕ, 0 < l → iteratedFDeriv ℝ l f x = 0}
    let C := fun j : {j : ℕ // 0 < j} =>
      {x ∈ s | (∀ l : ℕ, 0 < l → l ≤ j.val → iteratedFDeriv ℝ l f x = 0) ∧
        iteratedFDeriv ℝ (j.val + 1) f x ≠ 0}
    have hA : IsMeagre (f '' A) := sard_positive_rank ih hs hf
    have hB : IsMeagre (f '' B) := isMeagre_image_flat Module.finrank_pos hs hf
    have hC : IsMeagre (⋃ j, f '' C j) :=
      isMeagre_iUnion fun j => sard_zero_rank_stratum ih hs hf j.property
    refine ((hA.union hB).union hC).mono ?_
    rintro y ⟨x, hx, rfl⟩
    by_cases hz : fderiv ℝ f x = 0
    · by_cases hflat : ∀ l : ℕ, 0 < l → iteratedFDeriv ℝ l f x = 0
      · exact Or.inl (Or.inr (mem_image_of_mem f (show x ∈ B from ⟨hx.1, hflat⟩)))
      · have hex : ∃ l : ℕ, 0 < l ∧ iteratedFDeriv ℝ l f x ≠ 0 := by
          push_neg at hflat
          exact hflat
        have hone : iteratedFDeriv ℝ 1 f x = 0 := by
          apply norm_eq_zero.mp
          rw [norm_iteratedFDeriv_one, hz, norm_zero]
        let r := Nat.find hex
        have hr := Nat.find_spec hex
        change 0 < r ∧ iteratedFDeriv ℝ r f x ≠ 0 at hr
        have hr' : 1 < r := by
          by_contra! h
          have h : r = 1 := by omega
          exact hr.2 (h ▸ hone)
        let j : {j : ℕ // 0 < j} := ⟨r - 1, by omega⟩
        have hjs : j.val + 1 = r := by dsimp [j]; omega
        apply Or.inr
        refine mem_iUnion.mpr ⟨j, mem_image_of_mem f ?_⟩
        refine ⟨hx.1, ?_, ?_⟩
        ·
          intro l hl hlj
          by_contra hh
          exact Nat.find_min hex (show l < r by omega) ⟨hl, hh⟩
        · rw [hjs]
          exact hr.2
    · exact Or.inl (Or.inl (mem_image_of_mem f (show x ∈ A from ⟨hx.1, hx.2, hz⟩)))

theorem smooth_sard {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {s : Set E} {f : E → F} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) :
    IsMeagre (f '' {x ∈ s | ¬ Surjective (fderiv ℝ f x)}) :=
  sardBelow (Module.finrank ℝ E + 1) E F (Nat.lt_succ_self _) s f hs hf

section Parametric

open ContinuousLinearMap (fst inr)

variable {P E F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem meagre_bad_parameters {s : Set (P × E)} {H : P × E → F}
    (hs : IsOpen s) (hH : ContDiffOn ℝ ∞ H s)
    (hsub : ∀ q ∈ s, H q = 0 → Surjective (fderiv ℝ H q)) :
    IsMeagre (Prod.fst '' {q ∈ s | H q = 0 ∧
      ¬ Surjective (fderiv ℝ (fun x => H (q.1, x)) q.2)}) := by
  apply meagre_image_of_locally
  intro q hq
  obtain ⟨e, hqe, hes, hefst, hde, he, hesymm⟩ :=
    straighten hs hH hq.1 (hsub q hq.1 hq.2.1)
  let B := (fderiv ℝ H q).ker
  let U := (fun y : B => ((0 : F), y)) ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage (continuous_const.prodMk continuous_id)
  let Ψ := fun y : B => e.symm (0, y)
  have hΨ : ContDiffOn ℝ ∞ Ψ U :=
    hesymm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy => hy
  let Φ := fun y : B => (Ψ y).1
  have hΦ : ContDiffOn ℝ ∞ Φ U := contDiff_fst.comp_contDiffOn hΨ
  refine ⟨e.source, e.open_source.mem_nhds hqe, (smooth_sard hU hΦ).mono ?_⟩
  rintro p ⟨z, hz, rfl⟩
  have hze : (0, (e z).2) = e z := Prod.ext ((hefst z).trans hz.1.2.1).symm rfl
  have hzt := e.map_source hz.2
  have hzU : (e z).2 ∈ U := by change (0, (e z).2) ∈ e.target; rwa [hze]
  have hΨz : Ψ (e z).2 = z := by change e.symm (0, (e z).2) = z; rw [hze, e.left_inv hz.2]
  refine ⟨(e z).2, ⟨hzU, ?_⟩, congrArg Prod.fst hΨz⟩
  intro hsur
  obtain ⟨A, hA⟩ := hde z hz.2
  have hin (R S : Type u) [NormedAddCommGroup R] [NormedSpace ℝ R]
      [NormedAddCommGroup S] [NormedSpace ℝ S] (r : R) (y : S) :
      HasFDerivAt (fun y' : S => (r, y')) (inr ℝ R S) y :=
    (hasFDerivAt_const y (c := r)).prodMk (hasFDerivAt_id y)
  have hAinv : HasFDerivAt e.symm (A.symm : (F × B) →L[ℝ] P × E) (e z) := by
    apply e.hasFDerivAt_symm hzt
    rwa [e.left_inv hz.2]
  have hAinv' : HasFDerivAt e.symm (A.symm : (F × B) →L[ℝ] P × E) (0, (e z).2) :=
    hze.symm ▸ hAinv
  have hΦD : fderiv ℝ Φ (e z).2 =
      (fst ℝ P E).comp ((A.symm : (F × B) →L[ℝ] P × E).comp (inr ℝ F B)) :=
    ((fst ℝ P E).hasFDerivAt.comp (e z).2 (hAinv'.comp (e z).2 (hin F B 0 (e z).2))).fderiv
  have hHD : HasFDerivAt H ((fst ℝ F B).comp (A : P × E →L[ℝ] F × B)) z := by
    have heq : (fun y => (e y).1) = H := funext hefst
    exact ((fst ℝ F B).hasFDerivAt.comp z hA).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq heq.symm)
  have hslice : fderiv ℝ (fun x => H (z.1, x)) z.2 =
      ((fst ℝ F B).comp (A : P × E →L[ℝ] F × B)).comp (inr ℝ P E) :=
    (hHD.comp z.2 (hin P E z.1 z.2)).fderiv
  apply hz.1.2.2
  intro w
  let v := A.symm (w, 0)
  obtain ⟨t, ht⟩ := hsur v.1
  rw [hΦD] at ht
  let k := A.symm (0, t)
  have htk : k.1 = v.1 := ht
  have hinr : (0, (v - k).2) = v - k := by
    refine Prod.ext ?_ rfl
    change 0 = v.1 - k.1
    rw [htk, sub_self]
  use (v - k).2
  rw [hslice]
  change (A (0, (v - k).2)).1 = w
  rw [hinr, map_sub]
  have hv : A v = (w, 0) := A.apply_symm_apply _
  have hk : A k = (0, t) := A.apply_symm_apply _
  rw [hv, hk]
  exact sub_zero _

end Parametric
end Jet
end

/-! ### Part: Circ -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-424953.R1.H3.R1.H1.lean (via LTS Wiki)
section
open Set Topology Filter

namespace Circ

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def e1ToReal : E1 ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

structure GoodInterval (M : Type*) [TopologicalSpace M] where
  f : ℝ → M
  cont : ContinuousOn f (Icc 0 1)
  inj : InjOn f (Icc 0 1)
  open_img : IsOpen (f '' Ioo 0 1)

lemma GoodInterval.isEmbedding {M : Type*} [TopologicalSpace M] [T2Space M]
    (I : GoodInterval M) : IsEmbedding (fun t : Icc (0 : ℝ) 1 => I.f t) := by
  have hcont : Continuous (fun t : Icc (0 : ℝ) 1 => I.f t) := I.cont.comp_continuous continuous_subtype_val (fun t => t.2)
  have hinj : Function.Injective (fun t : Icc (0 : ℝ) 1 => I.f t) := fun a b h =>
    Subtype.ext (I.inj a.2 b.2 h)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma GoodInterval.open_subimage {M : Type*} [TopologicalSpace M] [T2Space M]
    (I : GoodInterval M) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    IsOpen (I.f '' Ioo a b) := by
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
  have hsub_icc : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
  let g : Icc (0 : ℝ) 1 → M := fun t => I.f t
  have hg_emb : IsEmbedding g := I.isEmbedding
  have hU_open : IsOpen (g ⁻¹' (I.f '' Ioo 0 1)) := I.open_img.preimage hg_emb.continuous
  let V : Set (Icc (0 : ℝ) 1) := {t | t.1 ∈ Ioo a b}
  have hV_open : IsOpen V := isOpen_Ioo.preimage continuous_subtype_val
  have hopen_in_range : ∃ W : Set M, IsOpen W ∧ g ⁻¹' W = V :=
    hg_emb.isInducing.isOpen_iff.mp hV_open
  obtain ⟨W, hW_open, hW_eq⟩ := hopen_in_range
  have heq : I.f '' Ioo a b = W ∩ (I.f '' Ioo 0 1) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := hsub ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := hsub_icc ht01
      have hmem : (⟨t, ht_icc⟩ : Icc (0 : ℝ) 1) ∈ g ⁻¹' W := by
        rw [hW_eq]
        exact ht
      exact ⟨hmem, ⟨t, ht01, rfl⟩⟩
    · rintro ⟨hyW, ⟨t, ht01, rfl⟩⟩
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := hsub_icc ht01
      have hmem : (⟨t, ht_icc⟩ : Icc (0 : ℝ) 1) ∈ V := by
        rw [← hW_eq]
        exact hyW
      exact ⟨t, hmem, rfl⟩
  rw [heq]
  exact hW_open.inter I.open_img

def GoodInterval.rev {M : Type*} [TopologicalSpace M]
    (I : GoodInterval M) : GoodInterval M where
  f := fun t => I.f (1 - t)
  cont := I.cont.comp (continuousOn_const.sub continuousOn_id) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  inj := fun a ha b hb h => by
    have h1 := I.inj ⟨by linarith [ha.2], by linarith [ha.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ h
    linarith
  open_img := by
    have heq : (fun t => I.f (1 - t)) '' Ioo (0 : ℝ) 1 = I.f '' Ioo (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring_nf⟩
    rw [heq]
    exact I.open_img

lemma GoodInterval.rev_img {M : Type*} [TopologicalSpace M] (I : GoodInterval M) :
    I.rev.f '' Ioo 0 1 = I.f '' Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [GoodInterval.rev]⟩

lemma exists_goodInterval_around {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E1 M] (x : M) :
    ∃ I : GoodInterval M, x ∈ I.f '' Ioo 0 1 := by
  let ψ : OpenPartialHomeomorph M ℝ := (chartAt E1 x).trans e1ToReal.toOpenPartialHomeomorph
  have hx : x ∈ ψ.source := by simp [ψ, mem_chart_source]
  have hψx : ψ x ∈ ψ.target := ψ.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ψ.open_target (ψ x) hψx
  let a : ℝ := ψ x - r / 2
  let b : ℝ := ψ x + r / 2
  have hsub : Icc a b ⊆ ψ.target := fun u hu => by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [a, b, mem_Icc] at hu
    constructor <;> linarith [hu.1, hu.2]
  let aff : ℝ → ℝ := fun t => a + t * (b - a)
  have haff_cont : Continuous aff := continuous_const.add (continuous_id.mul continuous_const)
  have haff_maps : MapsTo aff (Icc 0 1) (Icc a b) := fun t ht => by
    have hba : 0 ≤ b - a := by simp only [a, b]; linarith
    constructor <;> nlinarith [ht.1, ht.2]
  have haff_inj : InjOn aff (Icc 0 1) := fun s _ t _ h => by
    have hba : b - a ≠ 0 := by simp only [a, b]; linarith
    have : (s - t) * (b - a) = 0 := by simp only [aff] at h; linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact absurd h2 hba
  have haff_Ioo : aff '' Ioo (0 : ℝ) 1 = Ioo a b := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hba : 0 < b - a := by simp only [a, b]; linarith
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · intro hu
      have hba : 0 < b - a := by simp only [a, b]; linarith
      refine ⟨(u - a) / (b - a), ⟨by exact div_pos (by linarith [hu.1]) hba,
        (div_lt_one hba).mpr (by linarith [hu.2])⟩, ?_⟩
      simp only [aff]
      field_simp [hba.ne']
      ring
  refine ⟨{
    f := fun t => ψ.symm (aff t)
    cont := ψ.continuousOn_invFun.comp haff_cont.continuousOn (fun t ht => hsub (haff_maps ht))
    inj := fun s hs t ht h => haff_inj hs ht (ψ.symm.injOn (hsub (haff_maps hs)) (hsub (haff_maps ht)) h)
    open_img := by
      have heq : (fun t => ψ.symm (aff t)) '' Ioo (0 : ℝ) 1 = ψ.symm '' Ioo a b := by
        change (ψ.symm ∘ aff) '' Ioo (0 : ℝ) 1 = ψ.symm '' Ioo a b
        rw [image_comp, haff_Ioo]
      rw [heq]
      exact ψ.isOpen_image_symm_of_subset_target isOpen_Ioo (Ioo_subset_Icc_self.trans hsub)
  }, ?_⟩
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  change ψ.symm (aff (1 / 2)) = x
  have hhalf : aff (1 / 2) = ψ x := by simp only [aff, a, b]; ring
  rw [hhalf, ψ.left_inv hx]

lemma open_image_strictMono_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hmono : StrictMonoOn f (Ioo a b)) :
    IsOpen (f '' Ioo a b) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t, ht, rfl⟩
  let t₁ := (a + t) / 2
  let t₂ := (t + b) / 2
  have ht₁ : t₁ ∈ Ioo a b := ⟨by simp only [t₁]; linarith [ht.1], by simp only [t₁]; linarith [ht.1, ht.2]⟩
  have ht₂ : t₂ ∈ Ioo a b := ⟨by simp only [t₂]; linarith [ht.1, ht.2], by simp only [t₂]; linarith [ht.2]⟩
  have hlt1 : t₁ < t := by simp only [t₁]; linarith [ht.1]
  have hlt2 : t < t₂ := by simp only [t₂]; linarith [ht.2]
  have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun u hu =>
    ⟨lt_of_lt_of_le ht₁.1 hu.1, lt_of_le_of_lt hu.2 ht₂.2⟩
  have hmem : Ioo (f t₁) (f t₂) ∈ 𝓝 (f t) :=
    Ioo_mem_nhds (hmono ht₁ ht hlt1) (hmono ht ht₂ hlt2)
  refine Filter.mem_of_superset hmem fun z hz => ?_
  have hz' : z ∈ Icc (f t₁) (f t₂) := Ioo_subset_Icc_self hz
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (le_of_lt (hlt1.trans hlt2)) (hcont.mono hsub) hz'
  exact ⟨u, hsub hu, rfl⟩

lemma open_image_injOn_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo a b)) (hinj : InjOn f (Ioo a b)) :
    IsOpen (f '' Ioo a b) := by
  rcases hcont.strictMonoOn_of_injOn_Ioo hab hinj with hmono | hanti
  · exact open_image_strictMono_Ioo hab hcont hmono
  · have hmono : StrictMonoOn (fun t => -f t) (Ioo a b) :=
      fun x hx y hy hxy => neg_lt_neg (hanti hx hy hxy)
    have hopen : IsOpen ((fun t => -f t) '' Ioo a b) :=
      open_image_strictMono_Ioo hab hcont.neg hmono
    have heq : f '' Ioo a b = (fun y => -y) ⁻¹' ((fun t => -f t) '' Ioo a b) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, heq⟩
        exact ⟨t, ht, neg_inj.mp heq⟩
    rw [heq]
    exact hopen.preimage continuous_neg

lemma homeomorph_of_continuous_injective_addCircle {M : Type*}
    [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace E1 M]
    (γ : AddCircle (2 : ℝ) → M) (hcont : Continuous γ) (hinj : Function.Injective γ) :
    Nonempty (M ≃ₜ Circle) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hopen : IsOpen (Set.range γ) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨z, rfl⟩
    obtain ⟨t₀, rfl⟩ := QuotientAddGroup.mk_surjective z
    let ψ : OpenPartialHomeomorph M ℝ :=
      (chartAt E1 (γ (t₀ : AddCircle (2 : ℝ)))).trans e1ToReal.toOpenPartialHomeomorph
    have hx : γ (t₀ : AddCircle (2 : ℝ)) ∈ ψ.source := by simp [ψ, mem_chart_source]
    let mapR : ℝ → M := fun u => γ ((t₀ + u : ℝ) : AddCircle (2 : ℝ))
    have hmapR_cont : Continuous mapR :=
      hcont.comp ((continuous_quot_mk).comp (continuous_const.add continuous_id))
    have hpre : mapR ⁻¹' ψ.source ∈ 𝓝 (0 : ℝ) := by
      have h0 : mapR 0 ∈ ψ.source := by simpa [mapR] using hx
      exact (ψ.open_source.preimage hmapR_cont).mem_nhds h0
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let δ : ℝ := min ε (1 / 2)
    have hδ_pos : 0 < δ := lt_min hε_pos (by norm_num)
    have hδ_sub : Ioo (-δ) δ ⊆ mapR ⁻¹' ψ.source := fun u hu => by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hu.1,
        lt_of_lt_of_le hu.2 (min_le_left _ _)⟩
    have hmapR_inj : InjOn mapR (Ioo (-δ) δ) := fun u hu v hv heq => by
      have hq : ((t₀ + u : ℝ) : AddCircle (2 : ℝ)) = ((t₀ + v : ℝ) : AddCircle (2 : ℝ)) :=
        hinj heq
      rw [QuotientAddGroup.eq] at hq
      rcases hq with ⟨k, hk⟩
      have hdiff : (v - u : ℝ) = (k : ℝ) * 2 := by
        have hk' : (k : ℝ) * 2 = -(t₀ + u) + (t₀ + v) := by
          simpa [zsmul_eq_mul] using hk
        linarith
      have habs : |v - u| < 1 := by
        rw [abs_lt]
        have hδle : δ ≤ 1 / 2 := min_le_right _ _
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : (2 : ℝ) ≤ |(k : ℝ) * 2| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        rw [← hdiff] at h2
        linarith
      subst hk0
      simp only [Int.cast_zero, zero_mul] at hdiff
      linarith
    let α : ℝ → ℝ := fun u => ψ (mapR u)
    have hα_cont : ContinuousOn α (Ioo (-δ) δ) :=
      ψ.continuousOn_toFun.comp hmapR_cont.continuousOn hδ_sub
    have hα_inj : InjOn α (Ioo (-δ) δ) := fun u hu v hv heq =>
      hmapR_inj hu hv (ψ.injOn (hδ_sub hu) (hδ_sub hv) heq)
    have hα_open : IsOpen (α '' Ioo (-δ) δ) :=
      open_image_injOn_Ioo (by linarith) hα_cont hα_inj
    have hα_sub : α '' Ioo (-δ) δ ⊆ ψ.target := by
      rintro _ ⟨u, hu, rfl⟩
      exact ψ.map_source (hδ_sub hu)
    have hW_open : IsOpen (ψ.symm '' (α '' Ioo (-δ) δ)) :=
      ψ.isOpen_image_symm_of_subset_target hα_open hα_sub
    have hW_mem : γ (t₀ : AddCircle (2 : ℝ)) ∈ ψ.symm '' (α '' Ioo (-δ) δ) := by
      refine ⟨α 0, ⟨0, ⟨by linarith, hδ_pos⟩, rfl⟩, ?_⟩
      change ψ.symm (ψ (mapR 0)) = γ (t₀ : AddCircle (2 : ℝ))
      rw [ψ.left_inv (by simpa [mapR] using hx)]
      simp [mapR]
    refine Filter.mem_of_superset (hW_open.mem_nhds hW_mem) ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    change ψ.symm (ψ (mapR u)) ∈ Set.range γ
    rw [ψ.left_inv (hδ_sub hu)]
    exact ⟨((t₀ + u : ℝ) : AddCircle (2 : ℝ)), rfl⟩
  have hclosed : IsClosed (Set.range γ) := (isCompact_range hcont).isClosed
  have hne : (Set.range γ).Nonempty := ⟨γ 0, ⟨0, rfl⟩⟩
  have hrange : Set.range γ = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hsurj : Function.Surjective γ := Set.range_eq_univ.mp hrange
  let eqv : AddCircle (2 : ℝ) ≃ M := Equiv.ofBijective γ ⟨hinj, hsurj⟩
  let e1 : AddCircle (2 : ℝ) ≃ₜ M := Continuous.homeoOfEquivCompactToT2 (f := eqv) hcont
  exact ⟨e1.symm.trans (AddCircle.homeomorphCircle (by norm_num : (2 : ℝ) ≠ 0))⟩

lemma exists_component_Ioo {W : Set ℝ} (hW_open : IsOpen W)
    (hW_sub : W ⊆ Ioo 0 1) {t₀ : ℝ} (ht₀ : t₀ ∈ W) :
    ∃ p q : ℝ, 0 ≤ p ∧ p < t₀ ∧ t₀ < q ∧ q ≤ 1 ∧
      p ∉ W ∧ q ∉ W ∧ Ioo p q ⊆ W := by
  let S_left : Set ℝ := Icc 0 t₀ ∩ Wᶜ
  have h0_le : 0 ≤ t₀ := le_of_lt (hW_sub ht₀).1
  have ht₀_le : t₀ ≤ 1 := le_of_lt (hW_sub ht₀).2
  have hSL_ne : S_left.Nonempty := ⟨0, ⟨⟨le_rfl, h0_le⟩, fun h => lt_irrefl 0 (hW_sub h).1⟩⟩
  have hSL_bdd : BddAbove S_left := ⟨t₀, fun x hx => hx.1.2⟩
  have hSL_closed : IsClosed S_left := isClosed_Icc.inter hW_open.isClosed_compl
  let p := sSup S_left
  have hp_mem : p ∈ S_left := hSL_closed.csSup_mem hSL_ne hSL_bdd
  have hp_lt : p < t₀ := lt_of_le_of_ne hp_mem.1.2 fun heq => hp_mem.2 (heq ▸ ht₀)
  let S_right : Set ℝ := Icc t₀ 1 ∩ Wᶜ
  have hSR_ne : S_right.Nonempty := ⟨1, ⟨⟨ht₀_le, le_rfl⟩, fun h => lt_irrefl 1 (hW_sub h).2⟩⟩
  have hSR_bdd : BddBelow S_right := ⟨t₀, fun x hx => hx.1.1⟩
  have hSR_closed : IsClosed S_right := isClosed_Icc.inter hW_open.isClosed_compl
  let q := sInf S_right
  have hq_mem : q ∈ S_right := hSR_closed.csInf_mem hSR_ne hSR_bdd
  have hq_gt : t₀ < q := lt_of_le_of_ne hq_mem.1.1 fun heq => hq_mem.2 (heq.symm ▸ ht₀)
  refine ⟨p, q, hp_mem.1.1, hp_lt, hq_gt, hq_mem.1.2, hp_mem.2, hq_mem.2, ?_⟩
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · by_contra hnt
    have hmem : t ∈ S_left := ⟨⟨le_trans hp_mem.1.1 (le_of_lt ht.1), le_of_lt hlt⟩, hnt⟩
    exact not_le_of_gt ht.1 (le_csSup hSL_bdd hmem)
  · exact ht₀
  · by_contra hnt
    have hmem : t ∈ S_right := ⟨⟨le_of_lt hgt, le_trans (le_of_lt ht.2) hq_mem.1.2⟩, hnt⟩
    exact not_le_of_gt ht.2 (csInf_le hSR_bdd hmem)

lemma strictMono_Ioo_image_and_limits {M : Type*} [TopologicalSpace M] [T2Space M]
    (I J : GoodInterval M) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    {h : ℝ → ℝ} (hh_maps : ∀ t ∈ Ioo p q, h t ∈ Ioo (0 : ℝ) 1)
    (hh_eq : ∀ t ∈ Ioo p q, J.f (h t) = I.f t)
    (hh_cont : ContinuousOn h (Ioo p q))
    (hh_mono : StrictMonoOn h (Ioo p q)) :
    let L := sInf (h '' Ioo p q)
    let R := sSup (h '' Ioo p q)
    0 ≤ L ∧ L < R ∧ R ≤ 1 ∧ h '' Ioo p q = Ioo L R ∧ I.f p = J.f L ∧ I.f q = J.f R := by
  intro L R
  have hne : (h '' Ioo p q).Nonempty := ⟨h ((p + q) / 2), ⟨(p + q) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hbddL : BddBelow (h '' Ioo p q) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).1⟩
  have hbddR : BddAbove (h '' Ioo p q) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).2⟩
  have hL0 : 0 ≤ L := le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).1)
  have hR1 : R ≤ 1 := csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact le_of_lt (hh_maps t ht).2)
  have hLR : L < R := by
    let t₁ := p + (q - p) / 3
    let t₂ := p + 2 * (q - p) / 3
    have ht₁ : t₁ ∈ Ioo p q := ⟨by simp only [t₁]; linarith, by simp only [t₁]; linarith⟩
    have ht₂ : t₂ ∈ Ioo p q := ⟨by simp only [t₂]; linarith, by simp only [t₂]; linarith⟩
    have h1 : L ≤ h t₁ := csInf_le hbddL ⟨t₁, ht₁, rfl⟩
    have h2 : h t₁ < h t₂ := hh_mono ht₁ ht₂ (by simp only [t₁, t₂]; linarith)
    have h3 : h t₂ ≤ R := le_csSup hbddR ⟨t₂, ht₂, rfl⟩
    linarith
  have himg : h '' Ioo p q = Ioo L R := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      let t₁ := (p + t) / 2
      let t₂ := (t + q) / 2
      have ht₁ : t₁ ∈ Ioo p q := ⟨by simp only [t₁]; linarith [ht.1], by simp only [t₁]; linarith [ht.1, ht.2]⟩
      have ht₂ : t₂ ∈ Ioo p q := ⟨by simp only [t₂]; linarith [ht.1, ht.2], by simp only [t₂]; linarith [ht.2]⟩
      have h1 : L ≤ h t₁ := csInf_le hbddL ⟨t₁, ht₁, rfl⟩
      have h2 : h t₁ < h t := hh_mono ht₁ ht (by simp only [t₁]; linarith [ht.1])
      have h3 : h t < h t₂ := hh_mono ht ht₂ (by simp only [t₂]; linarith [ht.2])
      have h4 : h t₂ ≤ R := le_csSup hbddR ⟨t₂, ht₂, rfl⟩
      exact ⟨lt_of_le_of_lt h1 h2, lt_of_lt_of_le h3 h4⟩
    · intro hy
      obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt1⟩ := exists_lt_of_csInf_lt hne hy.1
      obtain ⟨_, ⟨t₂, ht₂, rfl⟩, hlt2⟩ := exists_lt_of_lt_csSup hne hy.2
      have ht12 : t₁ < t₂ := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · linarith [hh_mono ht₂ ht₁ hgt]
      have hsub : Icc t₁ t₂ ⊆ Ioo p q := fun u hu =>
        ⟨lt_of_lt_of_le ht₁.1 hu.1, lt_of_le_of_lt hu.2 ht₂.2⟩
      obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (le_of_lt ht12) (hh_cont.mono hsub)
        ⟨le_of_lt hlt1, le_of_lt hlt2⟩
      exact ⟨t, hsub ht, hty⟩
  have hfp : I.f p = J.f L := by
    let u : ℕ → ℝ := fun n => p + (q - p) / ((n : ℝ) + 2)
    have hu_mem (n : ℕ) : u n ∈ Ioo p q := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      constructor
      · simp only [u]; linarith [div_pos (sub_pos.mpr hpq) hpos]
      · simp only [u]
        have : (q - p) / ((n : ℝ) + 2) < q - p := by
          rw [div_lt_iff₀ hpos]; nlinarith
        linarith
    have hu_tendsto : Tendsto u atTop (𝓝 p) := by
      have h1 : Tendsto (fun n : ℕ => (q - p) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add h1
    have hhu_tendsto : Tendsto (fun n => h (u n)) atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
      have htp : 0 < t - p := sub_pos.mpr ht.1
      obtain ⟨N, hN⟩ := exists_nat_gt ((q - p) / (t - p))
      refine ⟨N, fun n hn => ?_⟩
      have hun_lt : u n < t := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hN_le : (q - p) / (t - p) < (n : ℝ) + 2 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hdiv : (q - p) / ((n : ℝ) + 2) < t - p := by
          rw [div_lt_iff₀ hpos]
          rw [div_lt_iff₀ htp] at hN_le
          linarith
        simp only [u]; linarith
      have hleL : L ≤ h (u n) := csInf_le hbddL ⟨u n, hu_mem n, rfl⟩
      have hlt_t : h (u n) < h t := hh_mono (hu_mem n) ht hun_lt
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleL)]
      linarith
    have hI_tendsto : Tendsto (fun n => I.f (u n)) atTop (𝓝 (I.f p)) := by
      have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨hp, le_of_lt (lt_of_lt_of_le hpq hq)⟩
      have hmem_nhds : Tendsto u atTop (𝓝[Icc 0 1] p) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
          (Eventually.of_forall fun n => ⟨le_trans hp (le_of_lt (hu_mem n).1),
            le_trans (le_of_lt (hu_mem n).2) hq⟩)
      exact (I.cont p hp_icc).tendsto.comp hmem_nhds
    have hJ_tendsto : Tendsto (fun n => J.f (h (u n))) atTop (𝓝 (J.f L)) := by
      have hL_icc : L ∈ Icc (0 : ℝ) 1 := ⟨hL0, le_trans (le_of_lt hLR) hR1⟩
      have hmem_nhds : Tendsto (fun n => h (u n)) atTop (𝓝[Icc 0 1] L) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhu_tendsto
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hh_maps (u n) (hu_mem n)))
      exact (J.cont L hL_icc).tendsto.comp hmem_nhds
    have hJ_eq : (fun n => J.f (h (u n))) = (fun n => I.f (u n)) :=
      funext fun n => hh_eq (u n) (hu_mem n)
    rw [hJ_eq] at hJ_tendsto
    exact tendsto_nhds_unique hI_tendsto hJ_tendsto
  have hfq : I.f q = J.f R := by
    let v : ℕ → ℝ := fun n => q - (q - p) / ((n : ℝ) + 2)
    have hv_mem (n : ℕ) : v n ∈ Ioo p q := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
      constructor
      · simp only [v]
        have : (q - p) / ((n : ℝ) + 2) < q - p := by
          rw [div_lt_iff₀ hpos]; nlinarith
        linarith
      · simp only [v]; linarith [div_pos (sub_pos.mpr hpq) hpos]
    have hv_tendsto : Tendsto v atTop (𝓝 q) := by
      have h1 : Tendsto (fun n : ℕ => (q - p) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [v] using tendsto_const_nhds.sub h1
    have hhv_tendsto : Tendsto (fun n => h (v n)) atTop (𝓝 R) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self R hε)
      have hqt : 0 < q - t := sub_pos.mpr ht.2
      obtain ⟨N, hN⟩ := exists_nat_gt ((q - p) / (q - t))
      refine ⟨N, fun n hn => ?_⟩
      have hvn_gt : t < v n := by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hN_le : (q - p) / (q - t) < (n : ℝ) + 2 := by
          have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hdiv : (q - p) / ((n : ℝ) + 2) < q - t := by
          rw [div_lt_iff₀ hpos]
          rw [div_lt_iff₀ hqt] at hN_le
          linarith
        simp only [v]; linarith
      have hleR : h (v n) ≤ R := le_csSup hbddR ⟨v n, hv_mem n, rfl⟩
      have hgt_t : h t < h (v n) := hh_mono ht (hv_mem n) hvn_gt
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleR)]
      linarith
    have hI_tendsto : Tendsto (fun n => I.f (v n)) atTop (𝓝 (I.f q)) := by
      have hq_icc : q ∈ Icc (0 : ℝ) 1 := ⟨le_trans hp (le_of_lt hpq), hq⟩
      have hmem_nhds : Tendsto v atTop (𝓝[Icc 0 1] q) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv_tendsto
          (Eventually.of_forall fun n => ⟨le_trans hp (le_of_lt (hv_mem n).1),
            le_trans (le_of_lt (hv_mem n).2) hq⟩)
      exact (I.cont q hq_icc).tendsto.comp hmem_nhds
    have hJ_tendsto : Tendsto (fun n => J.f (h (v n))) atTop (𝓝 (J.f R)) := by
      have hR_icc : R ∈ Icc (0 : ℝ) 1 := ⟨le_trans hL0 (le_of_lt hLR), hR1⟩
      have hmem_nhds : Tendsto (fun n => h (v n)) atTop (𝓝[Icc 0 1] R) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhv_tendsto
          (Eventually.of_forall fun n => Ioo_subset_Icc_self (hh_maps (v n) (hv_mem n)))
      exact (J.cont R hR_icc).tendsto.comp hmem_nhds
    have hJ_eq : (fun n => J.f (h (v n))) = (fun n => I.f (v n)) :=
      funext fun n => hh_eq (v n) (hv_mem n)
    rw [hJ_eq] at hJ_tendsto
    exact tendsto_nhds_unique hI_tendsto hJ_tendsto
  exact ⟨hL0, hLR, hR1, himg, hfp, hfq⟩

lemma merge_case3 {M : Type*} [TopologicalSpace M] [T2Space M]
    (I J : GoodInterval M) {p R : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hR0 : 0 < R) (hR1 : R < 1)
    (hfp : I.f p = J.f 0) (hf1 : I.f 1 = J.f R)
    (hoverlap : I.f '' Ioo p 1 = J.f '' Ioo 0 R) :
    (∃ γ : AddCircle (2 : ℝ) → M, Continuous γ ∧ Function.Injective γ) ∨
      (∃ K : GoodInterval M, K.f '' Ioo 0 1 = I.f '' Ioo 0 1 ∪ J.f '' Ioo 0 1) := by
  have : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  have hno_le_R : ∀ t ∈ Ico (0 : ℝ) p, ∀ s ∈ Icc (0 : ℝ) R, I.f t ≠ J.f s := by
    intro t ht s hs heq
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [← hfp] at heq
      have := I.inj ⟨ht.1, le_of_lt (ht.2.trans hp1)⟩ ⟨le_of_lt hp0, le_of_lt hp1⟩ heq
      linarith [ht.2]
    · rcases eq_or_lt_of_le hs.2 with rfl | hsR
      · rw [← hf1] at heq
        have := I.inj ⟨ht.1, le_of_lt (ht.2.trans hp1)⟩ ⟨by norm_num, le_rfl⟩ heq
        linarith [ht.2]
      · have hmem : J.f s ∈ I.f '' Ioo p 1 := by
          rw [hoverlap]
          exact ⟨s, ⟨hs0, hsR⟩, rfl⟩
        rcases hmem with ⟨t', ht', ht'eq⟩
        have := I.inj ⟨ht.1, le_of_lt (ht.2.trans hp1)⟩
          ⟨le_trans (le_of_lt hp0) (le_of_lt ht'.1), le_of_lt ht'.2⟩ (heq.trans ht'eq.symm)
        linarith [ht.2, ht'.1]
  by_cases hmeet : ∃ t ∈ Ico (0 : ℝ) p, ∃ s ∈ Ioc R 1, I.f t = J.f s
  · left
    let A : Set ℝ := Icc 0 p ∩ I.f ⁻¹' (J.f '' Icc R 1)
    have hA_ne : A.Nonempty := by
      rcases hmeet with ⟨t, ht, s, hs, heq⟩
      exact ⟨t, ⟨⟨ht.1, le_of_lt ht.2⟩, ⟨s, ⟨le_of_lt hs.1, hs.2⟩, heq.symm⟩⟩⟩
    have hA_bdd : BddAbove A := ⟨p, fun t ht => ht.1.2⟩
    have hA_closed : IsClosed A := by
      have hK_compact : IsCompact (J.f '' Icc R 1) :=
        isCompact_Icc.image_of_continuousOn (J.cont.mono fun s hs => ⟨le_trans (le_of_lt hR0) hs.1, hs.2⟩)
      have hA_eq : A = (fun t : Icc (0 : ℝ) p => (t : ℝ)) ''
          ((fun t : Icc (0 : ℝ) p => I.f t) ⁻¹' (J.f '' Icc R 1)) := by
        ext t
        constructor
        · intro ht
          exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
        · rintro ⟨⟨t, ht1⟩, ht2, rfl⟩
          exact ⟨ht1, ht2⟩
      have hcomp_pre : IsCompact ((fun t : Icc (0 : ℝ) p => I.f t) ⁻¹' (J.f '' Icc R 1)) := by
        have hcont_sub : Continuous (fun t : Icc (0 : ℝ) p => I.f t) :=
          I.cont.comp_continuous continuous_subtype_val (fun t => ⟨t.2.1, le_trans t.2.2 (le_of_lt hp1)⟩)
        exact IsClosed.isCompact (hK_compact.isClosed.preimage hcont_sub)
      rw [hA_eq]
      exact (hcomp_pre.image continuous_subtype_val).isClosed
    let q' := sSup A
    have hq'_mem : q' ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
    have hq'_lt_p : q' < p := by
      refine lt_of_le_of_ne hq'_mem.1.2 ?_
      intro heq
      rcases hq'_mem.2 with ⟨s, hs, hseq⟩
      rw [heq, hfp] at hseq
      have hs0 : s = 0 := J.inj ⟨le_trans (le_of_lt hR0) hs.1, hs.2⟩ ⟨le_rfl, by norm_num⟩ hseq
      linarith [hs.1]
    rcases hq'_mem.2 with ⟨s', hs', hs'eq⟩
    have hs'_eq_1 : s' = 1 := by
      by_contra hne1
      have hs'_lt_1 : s' < 1 := lt_of_le_of_ne hs'.2 hne1
      have hs'_gt_R : R < s' := by
        refine lt_of_le_of_ne hs'.1 ?_
        intro heqR
        rw [← heqR, ← hf1] at hs'eq
        have hq'1 := I.inj ⟨hq'_mem.1.1, le_trans hq'_mem.1.2 (le_of_lt hp1)⟩ ⟨by norm_num, le_rfl⟩ hs'eq.symm
        linarith
      have hmemV : I.f q' ∈ J.f '' Ioo 0 1 := ⟨s', ⟨hR0.trans hs'_gt_R, hs'_lt_1⟩, hs'eq⟩
      have hcont_at : ContinuousWithinAt I.f (Icc 0 1) q' :=
        I.cont q' ⟨hq'_mem.1.1, le_trans hq'_mem.1.2 (le_of_lt hp1)⟩
      have hpre : I.f ⁻¹' (J.f '' Ioo 0 1) ∈ 𝓝[Icc 0 1] q' :=
        hcont_at (J.open_img.mem_nhds hmemV)
      rw [Metric.mem_nhdsWithin_iff] at hpre
      obtain ⟨ε, hε, hball⟩ := hpre
      let t := q' + min (ε / 2) ((p - q') / 2)
      have ht_gt : q' < t := by
        have : 0 < min (ε / 2) ((p - q') / 2) := lt_min (by linarith) (by linarith)
        linarith
      have ht_lt : t < p := by
        have : min (ε / 2) ((p - q') / 2) ≤ (p - q') / 2 := min_le_right _ _
        linarith
      have ht_in : t ∈ Metric.ball q' ε ∩ Icc 0 1 := by
        refine ⟨?_, ⟨le_trans hq'_mem.1.1 (le_of_lt ht_gt), le_of_lt (ht_lt.trans hp1)⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
        have : min (ε / 2) ((p - q') / 2) ≤ ε / 2 := min_le_left _ _
        linarith
      obtain ⟨s_t, hs_t, hst_eq⟩ := hball ht_in
      have hs_t_gt_R : R < s_t := by
        by_contra hle
        push Not at hle
        exact hno_le_R t ⟨le_trans hq'_mem.1.1 (le_of_lt ht_gt), ht_lt⟩ s_t ⟨le_of_lt hs_t.1, hle⟩ hst_eq.symm
      have htA : t ∈ A :=
        ⟨⟨le_trans hq'_mem.1.1 (le_of_lt ht_gt), le_of_lt ht_lt⟩,
          ⟨s_t, ⟨le_of_lt hs_t_gt_R, le_of_lt hs_t.2⟩, hst_eq⟩⟩
      exact not_le_of_gt ht_gt (le_csSup hA_bdd htA)
    subst hs'_eq_1
    have hdisj : ∀ t ∈ Ioo q' p, ∀ s ∈ Icc (0 : ℝ) 1, I.f t ≠ J.f s := by
      intro t ht s hs heq
      by_cases hsR : s ≤ R
      · exact hno_le_R t ⟨le_trans hq'_mem.1.1 (le_of_lt ht.1), ht.2⟩ s ⟨hs.1, hsR⟩ heq
      · push Not at hsR
        have htA : t ∈ A :=
          ⟨⟨le_trans hq'_mem.1.1 (le_of_lt ht.1), le_of_lt ht.2⟩,
            ⟨s, ⟨le_of_lt hsR, hs.2⟩, heq.symm⟩⟩
        exact not_le_of_gt ht.1 (le_csSup hA_bdd htA)
    let F : ℝ → M := fun u => if u ≤ 1 then I.f (q' + (p - q') * u) else J.f (u - 1)
    have hF0 : F 0 = I.f q' := by simp [F]
    have hF2 : F 2 = J.f 1 := by
      simp only [F, show ¬(2 : ℝ) ≤ 1 by norm_num, ↓reduceIte]
      norm_num
    have hF02 : F 0 = F 2 := by rw [hF0, hF2, ← hs'eq]
    have hF_cont : ContinuousOn F (Icc 0 2) := by
      have h1 : ContinuousOn (fun u : ℝ => I.f (q' + (p - q') * u)) (Icc 0 1) :=
        I.cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          (fun u hu => ⟨by nlinarith [hq'_mem.1.1, hu.1, hu.2], by nlinarith [hp1, hu.1, hu.2]⟩)
      have h2 : ContinuousOn (fun u : ℝ => J.f (u - 1)) (Icc 1 2) :=
        J.cont.comp (continuousOn_id.sub continuousOn_const)
          (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hF1 : ContinuousOn F (Icc 0 1) := h1.congr fun u hu => by simp only [F, if_pos hu.2]
      have hF2' : ContinuousOn F (Icc 1 2) := h2.congr fun u hu => by
        by_cases hu1 : u ≤ 1
        · have heq1 : u = 1 := le_antisymm hu1 hu.1
          subst heq1
          simp only [F, if_pos le_rfl, mul_one, add_sub_cancel, sub_self, hfp]
        · simp only [F, if_neg hu1]
      have hunion : Icc (0 : ℝ) 2 = Icc 0 1 ∪ Icc 1 2 := by
        ext u
        simp only [mem_Icc, mem_union]
        constructor
        · intro hu
          rcases le_total u 1 with h | h
          · exact Or.inl ⟨hu.1, h⟩
          · exact Or.inr ⟨h, hu.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hunion]
      exact hF1.union_of_isClosed hF2' isClosed_Icc isClosed_Icc
    have hF_inj : InjOn F (Ico 0 2) := by
      intro u hu v hv heq
      have hcase : ∀ a ∈ Ico (0 : ℝ) 2, ∀ b ∈ Ico (0 : ℝ) 2, a ≤ 1 → ¬b ≤ 1 → F a = F b → False := by
        intro a ha b hb ha1 hb1 hfab
        simp only [F, if_pos ha1, if_neg hb1] at hfab
        rcases eq_or_lt_of_le ha.1 with rfl | ha0
        · simp only [mul_zero, add_zero] at hfab
          rw [← hs'eq] at hfab
          have := J.inj ⟨by norm_num, le_rfl⟩ ⟨by linarith, by linarith [hb.2]⟩ hfab
          linarith [hb.2]
        · rcases eq_or_lt_of_le ha1 with rfl | ha1'
          · simp only [mul_one, add_sub_cancel, hfp] at hfab
            have := J.inj ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith [hb.2]⟩ hfab
            linarith
          · exact hdisj (q' + (p - q') * a) ⟨by nlinarith, by nlinarith⟩ (b - 1)
              ⟨by linarith, by linarith [hb.2]⟩ hfab
      by_cases hu1 : u ≤ 1 <;> by_cases hv1 : v ≤ 1
      · simp only [F, if_pos hu1, if_pos hv1] at heq
        have h := I.inj ⟨by nlinarith [hq'_mem.1.1, hu.1, hu1], by nlinarith [hp1, hu.1, hu1]⟩
          ⟨by nlinarith [hq'_mem.1.1, hv.1, hv1], by nlinarith [hp1, hv.1, hv1]⟩ heq
        have hpq' : p - q' ≠ 0 := by linarith
        nlinarith
      · exact (hcase u hu v hv hu1 hv1 heq).elim
      · exact (hcase v hv u hu hv1 hu1 heq.symm).elim
      · simp only [F, if_neg hu1, if_neg hv1] at heq
        have h := J.inj ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hv.2]⟩ heq
        linarith
    refine ⟨AddCircle.liftIco (2 : ℝ) 0 F, AddCircle.liftIco_zero_continuous hF02 hF_cont, ?_⟩
    intro x y hxy
    have hx := (AddCircle.equivIco (2 : ℝ) 0 x).2
    have hy := (AddCircle.equivIco (2 : ℝ) 0 y).2
    simp only [zero_add] at hx hy
    have hval : F (AddCircle.equivIco (2 : ℝ) 0 x) = F (AddCircle.equivIco (2 : ℝ) 0 y) := hxy
    have heq_sub : AddCircle.equivIco (2 : ℝ) 0 x = AddCircle.equivIco (2 : ℝ) 0 y :=
      Subtype.ext (hF_inj hx hy hval)
    exact (AddCircle.equivIco (2 : ℝ) 0).injective heq_sub
  · right
    push Not at hmeet
    have hdisj_all : ∀ t ∈ Ico (0 : ℝ) p, ∀ s ∈ Icc (0 : ℝ) 1, I.f t ≠ J.f s := by
      intro t ht s hs
      by_cases hsR : s ≤ R
      · exact hno_le_R t ht s ⟨hs.1, hsR⟩
      · push Not at hsR
        exact hmeet t ht s ⟨hsR, hs.2⟩
    let F : ℝ → M := fun u => if u ≤ 1 / 2 then I.f (2 * p * u) else J.f (2 * u - 1)
    have hF_cont : ContinuousOn F (Icc 0 1) := by
      have h1 : ContinuousOn (fun u : ℝ => I.f (2 * p * u)) (Icc 0 (1 / 2)) :=
        I.cont.comp (continuousOn_const.mul continuousOn_id)
          (fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hp1, hu.2]⟩)
      have h2 : ContinuousOn (fun u : ℝ => J.f (2 * u - 1)) (Icc (1 / 2) 1) :=
        J.cont.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
          (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hF1 : ContinuousOn F (Icc 0 (1 / 2)) := h1.congr fun u hu => by simp only [F, if_pos hu.2]
      have hF2' : ContinuousOn F (Icc (1 / 2) 1) := h2.congr fun u hu => by
        by_cases hu1 : u ≤ 1 / 2
        · have heq : u = 1 / 2 := le_antisymm hu1 hu.1
          subst heq
          have hmul : 2 * p * (1 / 2) = p := by ring
          have hsub0 : 2 * (1 / 2 : ℝ) - 1 = 0 := by ring
          simp only [F, if_pos le_rfl, hmul, hsub0, hfp]
        · simp only [F, if_neg hu1]
      have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := by
        ext u
        simp only [mem_Icc, mem_union]
        constructor
        · intro hu
          rcases le_total u (1 / 2) with h | h
          · exact Or.inl ⟨hu.1, h⟩
          · exact Or.inr ⟨h, hu.2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
      rw [hunion]
      exact hF1.union_of_isClosed hF2' isClosed_Icc isClosed_Icc
    have hF_inj : InjOn F (Icc 0 1) := by
      intro u hu v hv heq
      have hcase : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ 1 / 2 → ¬b ≤ 1 / 2 → F a = F b → False := by
        intro a ha b hb ha1 hb1 hfab
        simp only [F, if_pos ha1, if_neg hb1] at hfab
        rcases eq_or_lt_of_le ha1 with rfl | ha1'
        · have : 2 * p * (1 / 2) = p := by ring
          rw [this, hfp] at hfab
          have := J.inj ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith [hb.2]⟩ hfab
          linarith
        · exact hdisj_all (2 * p * a) ⟨by nlinarith [ha.1], by nlinarith⟩ (2 * b - 1)
            ⟨by linarith, by linarith [hb.2]⟩ hfab
      by_cases hu1 : u ≤ 1 / 2 <;> by_cases hv1 : v ≤ 1 / 2
      · simp only [F, if_pos hu1, if_pos hv1] at heq
        have h := I.inj ⟨by nlinarith [hu.1], by nlinarith [hp1, hu1]⟩
          ⟨by nlinarith [hv.1], by nlinarith [hp1, hv1]⟩ heq
        nlinarith
      · exact (hcase u hu v hv hu1 hv1 heq).elim
      · exact (hcase v hv u hu hv1 hu1 heq.symm).elim
      · simp only [F, if_neg hu1, if_neg hv1] at heq
        have h := J.inj ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hv.2]⟩ heq
        linarith
    have hF_img : F '' Ioo 0 1 = I.f '' Ioo 0 1 ∪ J.f '' Ioo 0 1 := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hu1 : u ≤ 1 / 2
        · simp only [F, if_pos hu1]
          exact Or.inl ⟨2 * p * u, ⟨by nlinarith [hu.1], by nlinarith [hp1]⟩, rfl⟩
        · simp only [F, if_neg hu1]
          exact Or.inr ⟨2 * u - 1, ⟨by linarith, by linarith [hu.2]⟩, rfl⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
        · rcases lt_trichotomy t p with hlt | rfl | hgt
          · refine ⟨t / (2 * p), ⟨div_pos ht.1 (by linarith), ?_⟩, ?_⟩
            · rw [div_lt_one (by linarith)]; linarith
            · have hle : t / (2 * p) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              simp only [F, if_pos hle]
              congr 1; field_simp [hp0.ne']
          · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
            simp only [F, if_pos le_rfl]
            congr 1; ring
          · have hmem : I.f t ∈ J.f '' Ioo 0 R := by
              rw [← hoverlap]
              exact ⟨t, ⟨hgt, ht.2⟩, rfl⟩
            rcases hmem with ⟨s, hs, hseq⟩
            refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
            have hgt12 : ¬(s + 1) / 2 ≤ 1 / 2 := by linarith [hs.1]
            simp only [F, if_neg hgt12]
            have : 2 * ((s + 1) / 2) - 1 = s := by ring
            rw [this, hseq]
        · refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
          have hgt12 : ¬(s + 1) / 2 ≤ 1 / 2 := by linarith [hs.1]
          simp only [F, if_neg hgt12]
          have : 2 * ((s + 1) / 2) - 1 = s := by ring
          rw [this]
    exact ⟨⟨F, hF_cont, hF_inj, hF_img.symm ▸ I.open_img.union J.open_img⟩, hF_img⟩

lemma merge_or_circle {M : Type*} [TopologicalSpace M] [T2Space M]
    (I J : GoodInterval M)
    (hover : (I.f '' Ioo 0 1 ∩ J.f '' Ioo 0 1).Nonempty) :
    (∃ γ : AddCircle (2 : ℝ) → M, Continuous γ ∧ Function.Injective γ) ∨
      (∃ K : GoodInterval M, K.f '' Ioo 0 1 = I.f '' Ioo 0 1 ∪ J.f '' Ioo 0 1) := by
  classical
  let W : Set ℝ := Ioo 0 1 ∩ I.f ⁻¹' (J.f '' Ioo 0 1)
  have hW_sub : W ⊆ Ioo 0 1 := inter_subset_left
  have hW_open : IsOpen W := by
    have hcont_Ioo : ContinuousOn I.f (Ioo 0 1) := I.cont.mono Ioo_subset_Icc_self
    exact hcont_Ioo.isOpen_inter_preimage isOpen_Ioo J.open_img
  rcases hover with ⟨x₀, ⟨t₀, ht₀, rfl⟩, hx₀V⟩
  have ht₀W : t₀ ∈ W := ⟨ht₀, hx₀V⟩
  obtain ⟨p, q, hp0, hpt₀, ht₀q, hq1, hpW, hqW, hpqW⟩ := exists_component_Ioo hW_open hW_sub ht₀W
  have hpq : p < q := hpt₀.trans ht₀q
  have hex : ∀ t : Ioo p q, ∃ s : ℝ, s ∈ Ioo (0 : ℝ) 1 ∧ J.f s = I.f t.1 := fun t => (hpqW t.2).2
  let h : ℝ → ℝ := fun t => if ht : t ∈ Ioo p q then Classical.choose (hex ⟨t, ht⟩) else 0
  have hh_maps : ∀ t ∈ Ioo p q, h t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    simp only [h, dif_pos ht]
    exact (Classical.choose_spec (hex ⟨t, ht⟩)).1
  have hh_eq : ∀ t ∈ Ioo p q, J.f (h t) = I.f t := fun t ht => by
    simp only [h, dif_pos ht]
    exact (Classical.choose_spec (hex ⟨t, ht⟩)).2
  have hh_inj : InjOn h (Ioo p q) := fun a ha b hb heq => by
    have h1 : I.f a = I.f b := by rw [← hh_eq a ha, ← hh_eq b hb, heq]
    exact I.inj ⟨le_trans hp0 (le_of_lt ha.1), le_trans (le_of_lt ha.2) hq1⟩
      ⟨le_trans hp0 (le_of_lt hb.1), le_trans (le_of_lt hb.2) hq1⟩ h1
  have hh_cont : ContinuousOn h (Ioo p q) := by
    let gJ : Icc (0 : ℝ) 1 → M := fun s => J.f s
    have hgJ_emb : IsEmbedding gJ := J.isEmbedding
    let hSub : Ioo p q → Icc (0 : ℝ) 1 := fun t => ⟨h t.1, Ioo_subset_Icc_self (hh_maps t.1 t.2)⟩
    have hcomp_cont : Continuous (gJ ∘ hSub) := by
      have heq_f : gJ ∘ hSub = fun t : Ioo p q => I.f t.1 :=
        funext fun t => hh_eq t.1 t.2
      rw [heq_f]
      exact I.cont.comp_continuous continuous_subtype_val fun t =>
        ⟨le_trans hp0 (le_of_lt t.2.1), le_trans (le_of_lt t.2.2) hq1⟩
    have hhSub_cont : Continuous hSub := hgJ_emb.continuous_iff.mpr hcomp_cont
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp hhSub_cont
  have handle_mono : ∀ (I' J' : GoodInterval M) {p' q' : ℝ}
      (hp'0 : 0 ≤ p') (hp'q' : p' < q') (hq'1 : q' ≤ 1)
      (hp'W : p' = 0 ∨ I'.f p' ∉ J'.f '' Ioo 0 1)
      (hq'W : q' = 1 ∨ I'.f q' ∉ J'.f '' Ioo 0 1)
      (h' : ℝ → ℝ)
      (hh'_maps : ∀ t ∈ Ioo p' q', h' t ∈ Ioo (0 : ℝ) 1)
      (hh'_eq : ∀ t ∈ Ioo p' q', J'.f (h' t) = I'.f t)
      (hh'_cont : ContinuousOn h' (Ioo p' q'))
      (hh'_mono : StrictMonoOn h' (Ioo p' q')),
      (∃ γ : AddCircle (2 : ℝ) → M, Continuous γ ∧ Function.Injective γ) ∨
        (∃ K : GoodInterval M, K.f '' Ioo 0 1 = I'.f '' Ioo 0 1 ∪ J'.f '' Ioo 0 1) := by
    intro I' J' p' q' hp'0 hp'q' hq'1 hp'W hq'W h' hh'_maps hh'_eq hh'_cont hh'_mono
    obtain ⟨hL0, hLR, hR1, himg, hfp', hfq'⟩ :=
      strictMono_Ioo_image_and_limits I' J' hp'0 hp'q' hq'1 hh'_maps hh'_eq hh'_cont hh'_mono
    set L := sInf (h' '' Ioo p' q')
    set R := sSup (h' '' Ioo p' q')
    have hImgEq : I'.f '' Ioo p' q' = J'.f '' Ioo L R := by
      rw [← himg, image_image]
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hh'_eq t ht⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hh'_eq t ht).symm⟩
    have hp_or_L : p' = 0 ∨ L = 0 := by
      rcases hp'W with rfl | hnot
      · exact Or.inl rfl
      · right
        by_contra hLne
        have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLne)
        exact hnot ⟨L, ⟨hLpos, lt_of_lt_of_le hLR hR1⟩, hfp'.symm⟩
    have hq_or_R : q' = 1 ∨ R = 1 := by
      rcases hq'W with rfl | hnot
      · exact Or.inl rfl
      · right
        by_contra hRne
        have hRlt : R < 1 := lt_of_le_of_ne hR1 hRne
        exact hnot ⟨R, ⟨lt_of_le_of_lt hL0 hLR, hRlt⟩, hfq'.symm⟩
    by_cases hpz : p' = 0
    · by_cases hqo : q' = 1
      · right
        refine ⟨J', ?_⟩
        symm
        apply union_eq_right.mpr
        have hsub : I'.f '' Ioo 0 1 = J'.f '' Ioo L R := by
          rw [← hpz, ← hqo]
          exact hImgEq
        rw [hsub]
        exact image_mono fun s hs => ⟨lt_of_le_of_lt hL0 hs.1, lt_of_lt_of_le hs.2 hR1⟩
      · have hR_eq : R = 1 := hq_or_R.resolve_left hqo
        by_cases hLz : L = 0
        · right
          refine ⟨I', ?_⟩
          symm
          apply union_eq_left.mpr
          have hsub : J'.f '' Ioo 0 1 = I'.f '' Ioo p' q' := by
            rw [← hLz, ← hR_eq]
            exact hImgEq.symm
          rw [hsub]
          exact image_mono fun t ht => ⟨lt_of_le_of_lt hp'0 ht.1, lt_of_lt_of_le ht.2 hq'1⟩
        · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
          have hqlt : q' < 1 := lt_of_le_of_ne hq'1 hqo
          have hres := merge_case3 I'.rev J'.rev (p := 1 - q') (R := 1 - L)
            (by linarith) (by linarith) (by linarith) (by linarith)
            (by simp only [GoodInterval.rev, sub_sub_cancel, sub_zero, hfq', hR_eq])
            (by simp only [GoodInterval.rev, sub_self, sub_sub_cancel, ← hpz, hfp'])
            (by
              ext y
              constructor
              · rintro ⟨t, ht, rfl⟩
                have ht' : 1 - t ∈ Ioo p' q' := ⟨by linarith [ht.2], by linarith [ht.1]⟩
                have hy : I'.f (1 - t) ∈ J'.f '' Ioo L R := hImgEq ▸ ⟨1 - t, ht', rfl⟩
                rcases hy with ⟨s, hs, hseq⟩
                exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [GoodInterval.rev, hseq]⟩
              · rintro ⟨s, hs, rfl⟩
                have hs' : 1 - s ∈ Ioo L R := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                have hy : J'.f (1 - s) ∈ I'.f '' Ioo p' q' := hImgEq.symm ▸ ⟨1 - s, hs', rfl⟩
                rcases hy with ⟨t, ht, hteq⟩
                exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp [GoodInterval.rev, hteq]⟩)
          simpa only [GoodInterval.rev_img] using hres
    · have hL_eq : L = 0 := hp_or_L.resolve_left hpz
      have hppos : 0 < p' := lt_of_le_of_ne hp'0 (Ne.symm hpz)
      by_cases hRo : R = 1
      · right
        refine ⟨I', ?_⟩
        symm
        apply union_eq_left.mpr
        have hsub : J'.f '' Ioo 0 1 = I'.f '' Ioo p' q' := by
          rw [← hL_eq, ← hRo]
          exact hImgEq.symm
        rw [hsub]
        exact image_mono fun t ht => ⟨lt_of_le_of_lt hp'0 ht.1, lt_of_lt_of_le ht.2 hq'1⟩
      · have hq_eq : q' = 1 := hq_or_R.resolve_right hRo
        have hRlt : R < 1 := lt_of_le_of_ne hR1 hRo
        exact merge_case3 I' J' hppos (by linarith) (by linarith) hRlt
          (by rw [hfp', hL_eq]) (by rw [← hq_eq, hfq'])
          (by rw [← hq_eq, ← hL_eq, hImgEq])
  have hpW' : p = 0 ∨ I.f p ∉ J.f '' Ioo 0 1 := by
    by_cases hpz : p = 0
    · exact Or.inl hpz
    · right
      intro hmem
      exact hpW ⟨⟨lt_of_le_of_ne hp0 (Ne.symm hpz), hpq.trans_le hq1⟩, hmem⟩
  have hqW' : q = 1 ∨ I.f q ∉ J.f '' Ioo 0 1 := by
    by_cases hqo : q = 1
    · exact Or.inl hqo
    · right
      intro hmem
      exact hqW ⟨⟨hp0.trans_lt hpq, lt_of_le_of_ne hq1 hqo⟩, hmem⟩
  rcases hh_cont.strictMonoOn_of_injOn_Ioo hpq hh_inj with hmono | hanti
  · exact handle_mono I J hp0 hpq hq1 hpW' hqW' h hh_maps hh_eq hh_cont hmono
  · have hres := handle_mono I J.rev hp0 hpq hq1
      (by simpa [GoodInterval.rev_img] using hpW')
      (by simpa [GoodInterval.rev_img] using hqW')
      (fun t => 1 - h t)
      (fun t ht => ⟨by linarith [(hh_maps t ht).2], by linarith [(hh_maps t ht).1]⟩)
      (fun t ht => by simp [GoodInterval.rev, hh_eq t ht])
      (continuousOn_const.sub hh_cont)
      (fun a ha b hb hab => by linarith [hanti ha hb hab])
    simpa only [GoodInterval.rev_img] using hres

lemma cover_induction {M : Type*} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace E1 M] :
    ∀ k : ℕ, ∀ (L : List (GoodInterval M)), L.length = k →
      (⋃ I ∈ L, I.f '' Ioo 0 1) = univ →
      Nonempty (M ≃ₜ Circle) := by
  intro k
  induction k with
  | zero =>
    intro L hlen hcov
    have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hx : x ∈ (⋃ I ∈ ([] : List (GoodInterval M)), I.f '' Ioo 0 1) := hcov.symm ▸ mem_univ x
    simp at hx
  | succ k ih =>
    intro L hlen hcov
    rcases L with _ | ⟨I₀, rest⟩
    · simp at hlen
    · rcases rest with _ | ⟨I₁, rest'⟩
      · exfalso
        have hmem : I₀.f 0 ∈ (⋃ I ∈ [I₀], I.f '' Ioo 0 1) := hcov.symm ▸ mem_univ (I₀.f 0)
        simp only [List.mem_singleton, iUnion_iUnion_eq_left] at hmem
        rcases hmem with ⟨t, ht, heq⟩
        have ht0 : t = 0 := I₀.inj (Ioo_subset_Icc_self ht) ⟨le_rfl, by norm_num⟩ heq
        linarith [ht.1]
      · let U₀ : Set M := I₀.f '' Ioo 0 1
        let Urest : Set M := ⋃ I ∈ (I₁ :: rest'), I.f '' Ioo 0 1
        have hU₀_open : IsOpen U₀ := I₀.open_img
        have hUrest_open : IsOpen Urest :=
          isOpen_biUnion fun I _ => I.open_img
        have hU₀_ne : U₀.Nonempty := ⟨I₀.f (1 / 2), ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
        have hUrest_ne : Urest.Nonempty :=
          ⟨I₁.f (1 / 2), mem_biUnion (List.mem_cons_self ..) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
        have hunion : U₀ ∪ Urest = univ := by
          rw [← hcov]
          ext x
          simp only [U₀, Urest, mem_union, mem_iUnion, List.mem_cons, exists_prop]
          constructor
          · rintro (h | ⟨I, hI, hx⟩)
            · exact ⟨I₀, Or.inl rfl, h⟩
            · exact ⟨I, Or.inr hI, hx⟩
          · rintro ⟨I, rfl | hI, hx⟩
            · exact Or.inl hx
            · exact Or.inr ⟨I, hI, hx⟩
        have hinter : (U₀ ∩ Urest).Nonempty := by
          by_contra hdisj
          rw [not_nonempty_iff_eq_empty] at hdisj
          have hsub := isPreconnected_univ U₀ Urest hU₀_open hUrest_open
            (by rw [hunion]) (by simpa [hunion] using hU₀_ne) (by simpa [hunion] using hUrest_ne)
          rcases hsub with ⟨x, _, hx1, hx2⟩
          have : x ∈ (∅ : Set M) := hdisj ▸ ⟨hx1, hx2⟩
          exact this
        rcases hinter with ⟨x, hx0, hxrest⟩
        simp only [Urest, mem_iUnion, exists_prop] at hxrest
        rcases hxrest with ⟨J, hJmem, hxJ⟩
        have hover : (I₀.f '' Ioo 0 1 ∩ J.f '' Ioo 0 1).Nonempty := ⟨x, hx0, hxJ⟩
        rcases merge_or_circle I₀ J hover with ⟨γ, hγ_cont, hγ_inj⟩ | ⟨K, hK_img⟩
        · exact homeomorph_of_continuous_injective_addCircle γ hγ_cont hγ_inj
        · obtain ⟨L₁, L₂, hsplit⟩ := List.append_of_mem hJmem
          let L' : List (GoodInterval M) := K :: (L₁ ++ L₂)
          have hL'_len : L'.length = k := by
            have h1 : (I₁ :: rest').length = k := by simpa using hlen
            rw [hsplit] at h1
            simp only [L', List.length_cons, List.length_append] at h1 ⊢
            omega
          have hL'_cov : (⋃ I ∈ L', I.f '' Ioo 0 1) = univ := by
            have hmem_rest (I : GoodInterval M) :
                I ∈ I₁ :: rest' ↔ I ∈ L₁ ∨ I = J ∨ I ∈ L₂ := by
              rw [hsplit]
              simp only [List.mem_append, List.mem_cons]
            rw [← hcov]
            ext y
            simp only [L', mem_iUnion, exists_prop]
            constructor
            · rintro ⟨I, hI, hy⟩
              rcases List.mem_cons.mp hI with rfl | hI'
              · rw [hK_img] at hy
                rcases hy with hy0 | hyJ
                · exact ⟨I₀, List.mem_cons_self .., hy0⟩
                · exact ⟨J, List.mem_cons_of_mem _ hJmem, hyJ⟩
              · rcases List.mem_append.mp hI' with h1 | h2
                · exact ⟨I, List.mem_cons_of_mem _ ((hmem_rest I).mpr (Or.inl h1)), hy⟩
                · exact ⟨I, List.mem_cons_of_mem _ ((hmem_rest I).mpr (Or.inr (Or.inr h2))), hy⟩
            · rintro ⟨I, hI, hy⟩
              rcases List.mem_cons.mp hI with rfl | hI'
              · exact ⟨K, List.mem_cons_self .., hK_img.symm ▸ Or.inl hy⟩
              · rcases (hmem_rest I).mp hI' with h1 | rfl | h2
                · exact ⟨I, List.mem_cons_of_mem _ (List.mem_append_left _ h1), hy⟩
                · exact ⟨K, List.mem_cons_self .., hK_img.symm ▸ Or.inr hy⟩
                · exact ⟨I, List.mem_cons_of_mem _ (List.mem_append_right _ h2), hy⟩
          exact ih L' hL'_len hL'_cov

end Circ

theorem Circ.main (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] : Nonempty (M ≃ₜ Circle) := by
  classical
  choose I hI using fun x : M => Circ.exists_goodInterval_around x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (I x).f '' Ioo 0 1)
    (fun x => (I x).open_img) (fun x _ => mem_iUnion.mpr ⟨x, hI x⟩)
  let L := t.toList.map I
  have hcov : (⋃ J ∈ L, J.f '' Ioo 0 1) = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion, exists_prop]
    have hx := ht (mem_univ x)
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨y, hy, hxy⟩
    exact ⟨I y, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, hxy⟩
  exact Circ.cover_induction L.length L rfl hcov
end

/-! ### Part: Par -/
section
open Set Topology Filter
namespace Surf

/-- A continuous involution of the line is the identity or has exactly one fixed point. -/
lemma inv_line (s : ℝ → ℝ) (hs : Continuous s) (h : ∀ x, s (s x) = x) :
    (∀ x, s x = x) ∨ ∃! x, s x = x := by
  have inj : Function.Injective s := fun a b hab => by rw [← h a, hab, h b]
  rcases hs.strictMono_of_inj inj with hm | ha
  · left
    intro x
    rcases lt_trichotomy (s x) x with hx | hx | hx
    · have := hm hx; rw [h] at this; linarith
    · exact hx
    · have := hm hx; rw [h] at this; linarith
  · right
    have hc : Continuous fun x => s x - x := hs.sub continuous_id
    obtain ⟨x, hx⟩ : ∃ x, s x - x = 0 := by
      have h1 : ∃ a, 0 ≤ s a - a := by
        rcases le_total 0 (s 0) with h0 | h0
        · exact ⟨0, by simpa using h0⟩
        · exact ⟨s 0, by rw [h]; simpa using h0⟩
      have h2 : ∃ a, s a - a ≤ 0 := by
        obtain ⟨a, ha'⟩ := h1
        exact ⟨s a, by rw [h]; linarith⟩
      obtain ⟨a, ha'⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact mem_range_of_exists_le_of_exists_ge hc ⟨b, hb⟩ ⟨a, ha'⟩
    refine ⟨x, by linarith, fun y hy => ?_⟩
    rcases lt_trichotomy y x with hl | hl | hl
    · have := ha hl; simp only at hy; linarith
    · exact hl
    · have := ha hl; simp only at hy; linarith

/-- The circle minus a point is a line. -/
lemma punct (p : AddCircle Real.pi) : Nonempty (ℝ ≃ₜ {x : AddCircle Real.pi // x ≠ p}) := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let e := AddCircle.openPartialHomeomorphCoe Real.pi (-(Real.pi/2))
  have hs : e.source = Ioo (-(Real.pi/2)) (Real.pi/2) := by
    change Ioo _ _ = _; congr 1; ring
  have ht : e.target = {((-(Real.pi/2) : ℝ) : AddCircle Real.pi)}ᶜ := rfl
  let a := Real.tanOrderIso.toHomeomorph.symm
  let b : Ioo (-(Real.pi/2)) (Real.pi/2) ≃ₜ e.source := Homeomorph.setCongr hs.symm
  let c : e.source ≃ₜ e.target := e.toHomeomorphSourceTarget
  let T := Homeomorph.addRight (p - ((-(Real.pi/2) : ℝ) : AddCircle Real.pi))
  have hT : ∀ x, x ∈ e.target ↔ T x ≠ p := by
    intro x
    rw [ht]
    simp only [T, Homeomorph.coe_addRight, mem_compl_iff, mem_singleton_iff, ne_eq]
    rw [not_iff_not]
    constructor
    · rintro rfl; abel
    · intro h
      have := congrArg (fun z => z - (p - ((-(Real.pi/2) : ℝ) : AddCircle Real.pi))) h
      simpa using this
  exact ⟨a.trans (b.trans (c.trans (T.subtype hT)))⟩

/-- Fixed points of an involution of a circle: if finite and nonempty, there are two. -/
lemma inv_circle {C : Type*} [TopologicalSpace C] (e : C ≃ₜ Circle) (t : C → C) (ht : Continuous t)
    (h : ∀ x, t (t x) = x) (p : C) (hp : t p = p) (hf : {x | t x = x}.Finite) :
    ∃ q, q ≠ p ∧ {x | t x = x} = {p, q} := by
  haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let E : C ≃ₜ AddCircle Real.pi := e.trans (AddCircle.homeomorphCircle Real.pi_pos.ne').symm
  obtain ⟨L⟩ := punct (E p)
  let G : ℝ ≃ₜ {x : C // x ≠ p} := L.trans (E.symm.subtype (fun x => by
    rw [not_iff_not]
    constructor
    · rintro rfl; simp
    · rintro rfl; simp))
  have ht' : ∀ x : {x : C // x ≠ p}, t x ≠ p := fun x hx => x.2 (by rw [← h x, hx, hp])
  let t' : {x : C // x ≠ p} → {x : C // x ≠ p} := fun x => ⟨t x, ht' x⟩
  have ct' : Continuous t' := (ht.comp continuous_subtype_val).subtype_mk _
  let s : ℝ → ℝ := fun x => G.symm (t' (G x))
  have cs : Continuous s := G.symm.continuous.comp (ct'.comp G.continuous)
  have hs : ∀ x, s (s x) = x := by
    intro x
    simp only [s, Homeomorph.apply_symm_apply]
    have : t' (t' (G x)) = G x := Subtype.ext (h _)
    rw [this, G.symm_apply_apply]
  have key : ∀ x, s x = x ↔ t (G x) = G x := by
    intro x
    constructor
    · intro hx
      have : t' (G x) = G x := by rw [← G.apply_symm_apply (t' (G x))]; exact congrArg G hx
      exact congrArg Subtype.val this
    · intro hx
      have : t' (G x) = G x := Subtype.ext hx
      simp only [s, this, G.symm_apply_apply]
  rcases inv_line s cs hs with hid | ⟨x, hx, hu⟩
  · exfalso
    have : (range fun x : ℝ => (G x : C)) ⊆ {x | t x = x} := by
      rintro _ ⟨x, rfl⟩; exact (key x).1 (hid x)
    exact (infinite_range_of_injective (Subtype.val_injective.comp G.injective)) (hf.subset this)
  · refine ⟨G x, (G x).2, ?_⟩
    ext y
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hy
      by_cases hyp : y = p
      · exact Or.inl hyp
      · right
        have h1 := hu (G.symm ⟨y, hyp⟩) ((key _).2 (by simpa using hy))
        rw [← h1]; simp
    · rintro (rfl | rfl)
      · exact hp
      · exact (key x).1 hx

/-- An involution with finitely many fixed points on a compact one-manifold has an even number. -/
theorem parity {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source)
    (t : X → X) (ht : Continuous t) (h : ∀ x, t (t x) = x) (hf : {x | t x = x}.Finite) :
    Even {x | t x = x}.ncard := by
  classical
  let E1 := EuclideanSpace ℝ (Fin 1)
  let r : ℝ ≃ₜ E1 := ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)).symm
  choose e he using hX
  letI : ChartedSpace E1 X :=
    { atlas := range fun x => (e x).trans r.toOpenPartialHomeomorph
      chartAt := fun x => (e x).trans r.toOpenPartialHomeomorph
      mem_chart_source := fun x => by simpa using he x
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  haveI : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace E1 X
  rw [ncard_eq_toFinset_card _ hf]
  have hsum := Finset.card_eq_sum_card_image (fun x : X => (x : ConnectedComponents X)) hf.toFinset
  rw [hsum]
  refine Finset.even_sum _ fun c hc => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
  rw [Finite.mem_toFinset] at hp
  let C : Set X := connectedComponent p
  have Co : IsOpen C := isOpen_connectedComponent
  have Cc : IsClosed C := isClosed_connectedComponent
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 Cc.isCompact
  haveI : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  letI : ChartedSpace E1 C := (⟨C, Co⟩ : TopologicalSpace.Opens X).instChartedSpace
  obtain ⟨w⟩ := Circ.main C
  have hC : ∀ x ∈ C, t x ∈ C := by
    intro x hx
    have h1 : t '' C ⊆ connectedComponent (t p) :=
      (isPreconnected_connectedComponent.image t ht.continuousOn).subset_connectedComponent
        ⟨p, mem_connectedComponent, rfl⟩
    have h2 := h1 ⟨x, hx, rfl⟩
    rwa [show t p = p from hp] at h2
  let t' : C → C := fun x => ⟨t x, hC x x.2⟩
  have hfx : ∀ x : C, t' x = x ↔ t x = x := fun x => Subtype.ext_iff
  obtain ⟨q, hq, hq'⟩ := inv_circle w t' ((ht.comp continuous_subtype_val).subtype_mk _)
    (fun x => Subtype.ext (h x)) ⟨p, mem_connectedComponent⟩ (Subtype.ext hp)
    ((hf.preimage (Subtype.val_injective.injOn (s := Subtype.val ⁻¹' {x | t x = x}))).subset
      fun x hx => (hfx x).1 hx)
  have hpq : (hf.toFinset.filter fun x : X => ConnectedComponents.mk x = ConnectedComponents.mk p) = ({p, (q : X)} : Finset X) := by
    ext x
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_setOf_eq, Finset.mem_insert,
      Finset.mem_singleton]
    rw [ConnectedComponents.coe_eq_coe']
    constructor
    · rintro ⟨h1, h2⟩
      have : (⟨x, h2⟩ : C) ∈ {x | t' x = x} := (hfx _).2 h1
      rw [hq'] at this
      rcases this with h3 | h3
      · left; exact congrArg Subtype.val h3
      · right; exact congrArg Subtype.val h3
    · rintro (rfl | rfl)
      · exact ⟨hp, mem_connectedComponent⟩
      · refine ⟨(hfx q).1 ?_, q.2⟩
        have : q ∈ {x | t' x = x} := by rw [hq']; right; rfl
        exact this
  rw [hpq, Finset.card_pair (fun h => hq (Subtype.ext h.symm))]
  exact even_two
end Surf
end

/-! ### Part: Gen -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff
namespace Surf
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma eval_surj {N : ℕ} {u : E N} (hu : u ≠ 0) (y : E 3) : ∃ B : E N →L[ℝ] E 3, B u = y := by
  refine ⟨(innerSL ℝ ((‖u‖^2)⁻¹ • u)).smulRight y, ?_⟩
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
    real_inner_self_eq_norm_sq]
  have : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  simp [this]

/-- For generic `A`, the map `A ∘ w` is a submersion along its zero set. -/
lemma generic {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {N : ℕ}
    {W : Set X} (hW : IsOpen W) {w : X → E N} (hw : ContDiffOn ℝ ∞ w W) (h0 : ∀ z ∈ W, w z ≠ 0) :
    IsMeagre {A : E N →L[ℝ] E 3 | ∃ z ∈ W, A (w z) = 0 ∧ ¬ Surjective (A.comp (fderiv ℝ w z))} := by
  let H : (E N →L[ℝ] E 3) × X → E 3 := fun q => q.1 (w q.2)
  let s : Set ((E N →L[ℝ] E 3) × X) := univ ×ˢ W
  have hs : IsOpen s := isOpen_univ.prod hW
  have hw2 : ContDiffOn ℝ ∞ (fun q : (E N →L[ℝ] E 3) × X => w q.2) s :=
    hw.comp contDiffOn_snd fun q hq => hq.2
  have hH : ContDiffOn ℝ ∞ H s := contDiffOn_fst.clm_apply hw2
  have hd : ∀ z ∈ W, HasFDerivAt w (fderiv ℝ w z) z := fun z hz =>
    ((hw.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have key := Jet.meagre_bad_parameters hs hH (by
    rintro ⟨A, z⟩ hq - y
    obtain ⟨B, hB⟩ := eval_surj (h0 z hq.2) y
    have h1 : HasFDerivAt H _ (A, z) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (A, z))).clm_apply
        ((hd z hq.2).comp (A, z) (hasFDerivAt_snd (𝕜 := ℝ) (p := (A, z))))
    refine ⟨(B, 0), ?_⟩
    rw [h1.fderiv]
    simp [hB])
  refine key.mono ?_
  rintro A ⟨z, hz, h1, h2⟩
  refine ⟨(A, z), ⟨⟨trivial, hz⟩, h1, ?_⟩, rfl⟩
  have : fderiv ℝ (fun x => H (A, x)) z = A.comp (fderiv ℝ w z) :=
    (A.hasFDerivAt.comp z (hd z hz)).fderiv
  simpa only [this] using h2

/-- Two sheets cross transversely. -/
def Reg2 (g₁ g₂ : E 2 → E 3) (a b : E 2) : Prop :=
  Surjective fun p : E 2 × E 2 => fderiv ℝ g₁ a p.1 - fderiv ℝ g₂ b p.2

/-- The singular points are cross-caps. -/
def Nice (g : E 2 → E 3) (a : E 2) : Prop :=
  ∀ v ≠ 0, fderiv ℝ g a v = 0 →
    Surjective fun p : E 2 × E 2 => fderiv ℝ (fderiv ℝ g) a p.1 v + fderiv ℝ g a p.2

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E 2) M]

/-- Local parametrisation at `x`. -/
noncomputable def par (x : M) : E 2 → M := (extChartAt 𝓘(ℝ, E 2) x).symm
def dom (x : M) : Set (E 2) := (extChartAt 𝓘(ℝ, E 2) x).target

lemma dom_open (x : M) : IsOpen (dom x) := isOpen_extChartAt_target x

variable [IsManifold 𝓘(ℝ, E 2) ∞ M]

lemma par_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F}
    (hφ : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, F) ∞ φ) (x : M) : ContDiffOn ℝ ∞ (φ ∘ par x) (dom x) :=
  contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))

lemma par_imm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F}
    (hφ : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, F) ∞ φ) (hi : ∀ x, Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, F) φ x))
    (x : M) {a : E 2} (ha : a ∈ dom x) : Injective (fderiv ℝ (φ ∘ par x) a) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) (par x) a :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E 2)) (n := ∞) x).contMDiffAt
      ((dom_open x).mem_nhds ha)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp a ((hφ (par x a)).mdifferentiableAt (by simp)) h1
  rw [← mfderiv_eq_fderiv, h2]
  refine (hi _).comp ?_
  have h3 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E 2)) (x := x) ha
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h3
  exact h3.injective

theorem gen [SecondCountableTopology M] : ∃ (f : M → E 3) (t : Finset M), ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) ∞ f ∧
    (∀ y : M, ∃ x ∈ t, y ∈ (chartAt (E 2) x).source) ∧
    (∀ x ∈ t, ∀ y ∈ t, ∀ a ∈ dom x, ∀ b ∈ dom y, par x a ≠ par y b → f (par x a) = f (par y b) →
      Reg2 (f ∘ par x) (f ∘ par y) a b) ∧
    (∀ x ∈ t, ∀ a ∈ dom x, Nice (f ∘ par x) a) := by
  obtain ⟨N, φ, hφ, he, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E 2)) (M := M)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt (E 2) x).source)
    (fun x => (chartAt (E 2) x).open_source) (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩)
  let g : M → E 2 → E N := fun x => φ ∘ par x
  have hg : ∀ x, ContDiffOn ℝ ∞ (g x) (dom x) := par_smooth hφ
  have hgd : ∀ x : M, ∀ a ∈ dom x, HasFDerivAt (g x) (fderiv ℝ (g x) a) a := fun (x : M) a ha =>
    (((hg x).contDiffAt ((dom_open x).mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hg' : ∀ x : M, ContDiffOn ℝ ∞ (fderiv ℝ (g x)) (dom x) := fun x =>
    (hg x).fderiv_of_isOpen (dom_open x) (by simp)
  have hgd' : ∀ x : M, ∀ a ∈ dom x, HasFDerivAt (fderiv ℝ (g x)) (fderiv ℝ (fderiv ℝ (g x)) a) a :=
    fun (x : M) a ha => (((hg' x).contDiffAt ((dom_open x).mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hpc : ∀ x : M, ContinuousOn (par x) (dom x) := fun x => continuousOn_extChartAt_symm x
  let W1 : M → M → Set (E 2 × E 2) := fun x y =>
    (dom x ×ˢ dom y) ∩ (fun p => (par x p.1, par y p.2)) ⁻¹' (diagonal M)ᶜ
  have hW1 : ∀ x y, IsOpen (W1 x y) := fun x y =>
    ContinuousOn.isOpen_inter_preimage
      (((hpc x).comp continuousOn_fst fun p hp => hp.1).prodMk
        ((hpc y).comp continuousOn_snd fun p hp => hp.2))
      ((dom_open x).prod (dom_open y)) isClosed_diagonal.isOpen_compl
  let W2 : M → Set (E 2 × E 2) := fun x => dom x ×ˢ {0}ᶜ
  have hW2 : ∀ x : M, IsOpen (W2 x) := fun x => (dom_open x).prod isOpen_compl_singleton
  let w1 : M → M → E 2 × E 2 → E N := fun x y p => g x p.1 - g y p.2
  let w2 : M → E 2 × E 2 → E N := fun x p => fderiv ℝ (g x) p.1 p.2
  have m1 := fun x y => generic (hW1 x y) (w := w1 x y)
    ((((hg x).comp contDiffOn_fst fun p hp => hp.1.1).sub
      ((hg y).comp contDiffOn_snd fun p hp => hp.1.2)))
    (fun p hp h => hp.2 (he.injective (sub_eq_zero.1 h)))
  have m2 := fun x => generic (hW2 x) (w := w2 x)
    (((hg' x).comp contDiffOn_fst fun p hp => hp.1).clm_apply contDiffOn_snd)
    (fun p hp h => hp.2 (par_imm hφ hi x hp.1 (by rw [map_zero]; exact h)))
  have hm := (isMeagre_biUnion t.countable_toSet fun x _ =>
    isMeagre_biUnion t.countable_toSet fun y _ => m1 x y).union
    (isMeagre_biUnion t.countable_toSet fun x _ => m2 x)
  obtain ⟨A, hA⟩ := (dense_of_mem_residual hm).nonempty
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hA
  refine ⟨A ∘ φ, t, A.contDiff.contMDiff.comp hφ, fun y => by simpa using ht (mem_univ y), ?_, ?_⟩
  · intro x hx y hy a ha b hb hab hf
    have h1 := hA.1 x hx y hy
    simp only [mem_setOf_eq, not_exists, not_and, not_not] at h1
    have h2 := h1 (a, b) ⟨⟨ha, hb⟩, hab⟩ (by
      change A (φ (par x a) - φ (par y b)) = 0
      rw [map_sub]; exact sub_eq_zero.2 hf)
    have h3 : HasFDerivAt (w1 x y) _ (a, b) :=
      ((hgd x a ha).comp (a, b) (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, b)))).sub
        ((hgd y b hb).comp (a, b) (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, b))))
    rw [h3.fderiv] at h2
    intro z
    obtain ⟨p, hp⟩ := h2 z
    refine ⟨p, ?_⟩
    have e1 : fderiv ℝ ((A ∘ φ) ∘ par x) a = A.comp (fderiv ℝ (g x) a) :=
      (A.hasFDerivAt.comp a (hgd x a ha)).fderiv
    have e2 : fderiv ℝ ((A ∘ φ) ∘ par y) b = A.comp (fderiv ℝ (g y) b) :=
      (A.hasFDerivAt.comp b (hgd y b hb)).fderiv
    simp only [e1, e2]
    rw [← hp]; simp
  · intro x hx a ha v hv h0
    have h1 := hA.2 x hx
    simp only [mem_setOf_eq, not_exists, not_and, not_not] at h1
    have e1 : ∀ b ∈ dom x, fderiv ℝ ((A ∘ φ) ∘ par x) b = A.comp (fderiv ℝ (g x) b) := fun b hb =>
      (A.hasFDerivAt.comp b (hgd x b hb)).fderiv
    rw [e1 a ha] at h0
    have h2 := h1 (a, v) ⟨ha, hv⟩ h0
    have h3 : HasFDerivAt (w2 x) _ (a, v) :=
      ((hgd' x a ha).comp (a, v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (a, v)))).clm_apply
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, v)))
    rw [h3.fderiv] at h2
    have e2 : fderiv ℝ (fderiv ℝ ((A ∘ φ) ∘ par x)) a =
        (ContinuousLinearMap.compL ℝ (E 2) (E N) (E 3) A).comp (fderiv ℝ (fderiv ℝ (g x)) a) := by
      have : fderiv ℝ ((A ∘ φ) ∘ par x) =ᶠ[𝓝 a]
          fun b => ContinuousLinearMap.compL ℝ (E 2) (E N) (E 3) A (fderiv ℝ (g x) b) := by
        filter_upwards [(dom_open x).mem_nhds ha] with b hb using e1 b hb
      rw [this.fderiv_eq]
      exact ((ContinuousLinearMap.compL ℝ (E 2) (E N) (E 3) A).hasFDerivAt.comp a (hgd' x a ha)).fderiv
    intro z
    obtain ⟨p, hp⟩ := h2 z
    refine ⟨p, ?_⟩
    rw [e1 a ha, e2, ← hp]
    change A _ + A _ = A (_ + _)
    rw [map_add, add_comm]
    rfl
end Surf
end

/-! ### Part: Int -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff
namespace Surf

lemma strict_integral {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Φ : Y → F} {Φ' : Y →L[ℝ] F} {m n : X → Y} {m' n' : X →L[ℝ] Y} {p₀ : X}
    (hc : Continuous Φ) (hΦ : HasStrictFDerivAt Φ Φ' (m p₀)) (hm : HasStrictFDerivAt m m' p₀)
    (hn : HasStrictFDerivAt n n' p₀) (h0 : n p₀ = 0) :
    HasStrictFDerivAt (fun p => ∫ τ in (0:ℝ)..1, Φ (m p + (2*τ-1) • n p)) (Φ'.comp m') p₀ := by
  have e1 : HasStrictFDerivAt (fun p => Φ' (m p)) (Φ'.comp m') p₀ := Φ'.hasStrictFDerivAt.comp p₀ hm
  suffices h : HasStrictFDerivAt (fun p => (∫ τ in (0:ℝ)..1, Φ (m p + (2*τ-1) • n p)) - Φ' (m p))
      (0 : X →L[ℝ] F) p₀ by
    have h3 := h.add e1
    rw [zero_add] at h3
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp)
  obtain ⟨Km, sm, hsm, Lm⟩ := hm.exists_lipschitzOnWith
  obtain ⟨Kn, sn, hsn, Ln⟩ := hn.exists_lipschitzOnWith
  apply HasStrictFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc0
  set K : ℝ := Km + Kn + 1 with hK
  have hKp : 0 < K := by positivity
  have h1 := (Asymptotics.isLittleO_iff.1 hΦ.isLittleO) (div_pos hc0 hKp)
  rw [Metric.eventually_nhds_iff_ball] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  have hmc : ∀ᶠ p in 𝓝 p₀, ‖m p - m p₀‖ < ε/2 := by
    have := (hm.continuousAt.sub (continuousAt_const (y := m p₀))).norm
    exact this.eventually_lt continuousAt_const (by simpa using hε)
  have hnc : ∀ᶠ p in 𝓝 p₀, ‖n p‖ < ε/2 :=
    hn.continuousAt.norm.eventually_lt continuousAt_const (by simpa [h0] using hε)
  have hgood : ∀ᶠ p in 𝓝 p₀, p ∈ sm ∧ p ∈ sn ∧ ‖m p - m p₀‖ < ε/2 ∧ ‖n p‖ < ε/2 := by
    filter_upwards [hsm, hsn, hmc, hnc] with p a b c d using ⟨a, b, c, d⟩
  filter_upwards [hgood.prod_nhds hgood] with q hq
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hq
  have hi : ∀ p : X, IntervalIntegrable (fun τ : ℝ => Φ (m p + (2*τ-1) • n p)) MeasureTheory.volume 0 1 :=
    fun p => (hc.comp (by fun_prop)).intervalIntegrable _ _
  have hz : ∀ w : Y, ∫ τ in (0:ℝ)..1, (2*τ-1) • Φ' w = 0 := by
    intro w
    rw [intervalIntegral.integral_smul_const]
    have : ∫ τ in (0:ℝ)..1, (2*τ-1) = 0 := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        integral_id]
      norm_num
    rw [this, zero_smul]
  have hl : ∀ w : Y, IntervalIntegrable (fun τ : ℝ => (2*τ-1) • Φ' w) MeasureTheory.volume 0 1 :=
    fun w => Continuous.intervalIntegrable (by fun_prop) _ _
  have hconst : ∀ w : F, IntervalIntegrable (fun _ : ℝ => w) MeasureTheory.volume 0 1 :=
    fun w => Continuous.intervalIntegrable (by fun_prop) _ _
  have heq : (∫ τ in (0:ℝ)..1, Φ (m q.1 + (2*τ-1) • n q.1)) - Φ' (m q.1) -
      ((∫ τ in (0:ℝ)..1, Φ (m q.2 + (2*τ-1) • n q.2)) - Φ' (m q.2)) =
      ∫ τ in (0:ℝ)..1, (Φ (m q.1 + (2*τ-1) • n q.1) - Φ (m q.2 + (2*τ-1) • n q.2) -
        Φ' ((m q.1 + (2*τ-1) • n q.1) - (m q.2 + (2*τ-1) • n q.2))) := by
    have : ∀ τ : ℝ, Φ' ((m q.1 + (2*τ-1) • n q.1) - (m q.2 + (2*τ-1) • n q.2)) =
        Φ' (m q.1 - m q.2) + (2*τ-1) • Φ' (n q.1 - n q.2) := by
      intro τ; rw [← map_smul, ← map_add]; congr 1; module
    simp only [this]
    rw [intervalIntegral.integral_sub ((hi _).sub (hi _)) ((hconst _).add (hl _)),
      intervalIntegral.integral_sub (hi _) (hi _), intervalIntegral.integral_add (hconst _) (hl _), hz]
    simp; abel
  rw [heq]
  simp only [ContinuousLinearMap.zero_apply, sub_zero]
  have hb : ∀ τ ∈ uIoc (0:ℝ) 1, ‖Φ (m q.1 + (2*τ-1) • n q.1) - Φ (m q.2 + (2*τ-1) • n q.2) -
        Φ' ((m q.1 + (2*τ-1) • n q.1) - (m q.2 + (2*τ-1) • n q.2))‖ ≤ c * ‖q.1 - q.2‖ := by
    intro τ hτ
    rw [uIoc_of_le zero_le_one] at hτ
    have hτ' : ‖(2*τ-1 : ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hsm1 : ∀ w : Y, ‖(2*τ-1 : ℝ) • w‖ ≤ ‖w‖ := fun w => by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hτ'
    have hball : ∀ p, ‖m p - m p₀‖ < ε/2 → ‖n p‖ < ε/2 → m p + (2*τ-1) • n p ∈ Metric.ball (m p₀) ε := by
      intro p h3 h4
      rw [mem_ball_iff_norm]
      calc ‖m p + (2*τ-1) • n p - m p₀‖ = ‖(m p - m p₀) + (2*τ-1) • n p‖ := by congr 1; abel
        _ ≤ ‖m p - m p₀‖ + ‖(2*τ-1) • n p‖ := norm_add_le _ _
        _ < ε := by linarith [hsm1 (n p)]
    have h2 := h1 (m q.1 + (2*τ-1) • n q.1, m q.2 + (2*τ-1) • n q.2) (by
      rw [← ball_prod_same]; exact ⟨hball _ a3 a4, hball _ b3 b4⟩)
    refine h2.trans ?_
    have h5 : ‖(m q.1 + (2*τ-1) • n q.1) - (m q.2 + (2*τ-1) • n q.2)‖ ≤ K * ‖q.1 - q.2‖ := by
      calc _ = ‖(m q.1 - m q.2) + (2*τ-1) • (n q.1 - n q.2)‖ := by congr 1; module
        _ ≤ ‖m q.1 - m q.2‖ + ‖(2*τ-1) • (n q.1 - n q.2)‖ := norm_add_le _ _
        _ ≤ Km * ‖q.1 - q.2‖ + Kn * ‖q.1 - q.2‖ :=
          add_le_add (Lm.norm_sub_le a1 b1) ((hsm1 _).trans (Ln.norm_sub_le a2 b2))
        _ ≤ K * ‖q.1 - q.2‖ := by rw [hK]; nlinarith [norm_nonneg (q.1 - q.2)]
    calc c / K * _ ≤ c / K * (K * ‖q.1 - q.2‖) := by gcongr
      _ = c * ‖q.1 - q.2‖ := by field_simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

end Surf
end

/-! ### Part: Cur -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff
namespace Surf

/-- Averaged derivative over the segment `y - n, y + n`. -/
noncomputable def Psi (g : E 2 → E 3) (y n u : E 2) : E 3 :=
  ∫ τ in (0:ℝ)..1, fderiv ℝ g (y + (2*τ-1) • n) u

variable {g : E 2 → E 3} (hg : ContDiff ℝ ∞ g)
include hg

lemma cD : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)

lemma Psi_cont : Continuous fun p : E 2 × E 2 × E 2 => Psi g p.1 p.2.1 p.2.2 := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact ((cD hg).comp (by fun_prop)).clm_apply (by fun_prop)

lemma Psi_ftc (y n : E 2) : g (y + n) - g (y - n) = (2:ℝ) • Psi g y n n := by
  have h : ∀ τ ∈ uIcc (0:ℝ) 1, HasDerivAt (fun τ : ℝ => g (y + (2*τ-1) • n))
      ((2:ℝ) • fderiv ℝ g (y + (2*τ-1) • n) n) τ := by
    intro τ _
    have h1 : HasDerivAt (fun τ : ℝ => y + (2*τ-1) • n) ((2:ℝ) • n) τ := by
      have := ((((hasDerivAt_id τ).const_mul 2).sub_const 1).smul_const n).const_add y
      simpa using this
    have h5 := ((hg.differentiable (by simp)) (y + (2*τ-1) • n)).hasFDerivAt.comp_hasDerivAt τ h1
    rw [map_smul] at h5
    exact h5
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (((((cD hg).comp (by fun_prop : Continuous fun τ : ℝ => y + (2*τ-1) • n)).clm_apply
      (continuous_const (y := n))).const_smul (2:ℝ)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at h2
  rw [Psi, h2]
  congr 2
  · norm_num
  · norm_num; abel

omit hg in
lemma Psi_smul (y n u : E 2) (c : ℝ) : Psi g y n (c • u) = c • Psi g y n u := by
  simp only [Psi, map_smul]; exact intervalIntegral.integral_smul c _

omit hg in
lemma Psi_zero (y u : E 2) : Psi g y 0 u = fderiv ℝ g y u := by simp [Psi]

omit hg in
/-- Double points and singular points of `g`, as pairs (midpoint, half difference). -/
def Zg (g : E 2 → E 3) : Set (E 2 × E 2) :=
  {p | (p.2 ≠ 0 ∧ g (p.1 + p.2) = g (p.1 - p.2)) ∨ (p.2 = 0 ∧ ¬ Injective (fderiv ℝ g p.1))}

lemma Zg_iff (p : E 2 × E 2) : p ∈ Zg g ↔ ∃ u, ‖u‖ = 1 ∧ p.2 = ‖p.2‖ • u ∧ Psi g p.1 p.2 u = 0 := by
  obtain ⟨y, n⟩ := p
  by_cases hn : n = 0
  · subst hn
    simp only [Zg, mem_setOf_eq, ne_eq, not_true_eq_false, false_and, true_and, false_or, norm_zero,
      zero_smul, Psi_zero]
    rw [injective_iff_map_eq_zero]
    push Not
    constructor
    · rintro ⟨u, h1, h2⟩
      have hu := norm_ne_zero_iff.2 h2
      exact ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu], by rw [map_smul, h1, smul_zero]⟩
    · rintro ⟨u, h1, h2⟩
      exact ⟨u, h2, by rintro rfl; simp at h1⟩
  · have hn' := norm_ne_zero_iff.2 hn
    simp only [Zg, mem_setOf_eq, ne_eq, hn, not_false_eq_true, true_and, false_and, or_false]
    rw [← sub_eq_zero, Psi_ftc hg, smul_eq_zero, or_iff_right two_ne_zero]
    constructor
    · intro h
      refine ⟨‖n‖⁻¹ • n, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn'], ?_, ?_⟩
      · rw [smul_smul, mul_inv_cancel₀ hn', one_smul]
      · rw [Psi_smul, h, smul_zero]
    · rintro ⟨u, -, h2, h3⟩
      have : Psi g y n n = Psi g y n (‖n‖ • u) := by rw [← h2]
      rw [this, Psi_smul, h3, smul_zero]

lemma Zg_closed : IsClosed (Zg g) := by
  have hcl : IsClosed {q : (E 2 × E 2) × Metric.sphere (0 : E 2) 1 |
      q.1.2 = ‖q.1.2‖ • (q.2 : E 2) ∧ Psi g q.1.1 q.1.2 q.2 = 0} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq ((Psi_cont hg).comp (show Continuous fun q : (E 2 × E 2) × Metric.sphere (0 : E 2) 1 =>
        (q.1.1, q.1.2, (q.2 : E 2)) by fun_prop)) continuous_const)
  have h2 := isClosedMap_fst_of_compactSpace _ hcl
  convert h2 using 1
  ext p
  rw [Zg_iff hg]
  constructor
  · rintro ⟨u, h1, h2⟩; exact ⟨(p, ⟨u, by simpa using h1⟩), h2, rfl⟩
  · rintro ⟨⟨q, u⟩, h2, rfl⟩; exact ⟨u, by simpa using u.2, h2⟩
end Surf
end

/-! ### Part: Cap -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace Surf

lemma frame2 (v₀ : E 2) (h : ‖v₀‖ = 1) : ∃ v₁ : E 2, ⟪v₀, v₁⟫ = 0 ∧ ⟪v₀, v₀⟫ = 1 ∧
    ∀ u : E 2, u = ⟪v₀, u⟫ • v₀ + ⟪v₁, u⟫ • v₁ := by
  have h2 : v₀ 0 * v₀ 0 + v₀ 1 * v₀ 1 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq v₀
    rw [h, Fin.sum_univ_two] at this
    linear_combination -this
  refine ⟨!₂[-v₀ 1, v₀ 0], ?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  · rw [real_inner_self_eq_norm_sq, h]; norm_num
  · intro u
    ext i
    fin_cases i
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
      linear_combination (-(u 0)) * h2
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
      linear_combination (-(u 1)) * h2

variable {g : E 2 → E 3} (hg : ContDiff ℝ ∞ g) {k : E 2}
include hg

lemma nice_ne (hn : Nice g k) {v₀ v₁ : E 2} (h0 : v₀ ≠ 0) (hD : fderiv ℝ g k v₀ = 0)
    (hv : ∀ u : E 2, u = ⟪v₀, u⟫ • v₀ + ⟪v₁, u⟫ • v₁) : fderiv ℝ g k v₁ ≠ 0 := by
  intro h1
  have hz : ∀ u, fderiv ℝ g k u = 0 := fun u => by rw [hv u]; simp [hD, h1]
  have hs := hn v₀ h0 hD
  have : Surjective ((fderiv ℝ (fderiv ℝ g) k).flip v₀) := by
    intro z
    obtain ⟨p, hp⟩ := hs z
    exact ⟨p.1, by simpa [hz] using hp⟩
  have := LinearMap.finrank_le_finrank_of_surjective (f := ((fderiv ℝ (fderiv ℝ g) k).flip v₀).toLinearMap) this
  simp at this

/-- The blow-up map, with the third parameter kept. -/
noncomputable def Xi (g : E 2 → E 3) (v₀ v₁ : E 2) (q : E 2 × ℝ × ℝ) : E 3 × ℝ :=
  (Psi g q.1 (q.2.2 • (v₀ + q.2.1 • v₁)) (v₀ + q.2.1 • v₁), q.2.2)

lemma Xi_strict (hn : Nice g k) {v₀ v₁ : E 2} (h0 : v₀ ≠ 0) (hD : fderiv ℝ g k v₀ = 0)
    (hv : ∀ u : E 2, u = ⟪v₀, u⟫ • v₀ + ⟪v₁, u⟫ • v₁) :
    ∃ L : (E 2 × ℝ × ℝ) ≃L[ℝ] (E 3 × ℝ), HasStrictFDerivAt (Xi g v₀ v₁) (L : _ →L[ℝ] _) (k, 0, 0) := by
  let Φ : E 2 × E 2 → E 3 := fun q => fderiv ℝ g q.1 q.2
  have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hΦ : ContDiff ℝ ∞ Φ := (hg1.comp contDiff_fst).clm_apply contDiff_snd
  let m : E 2 × ℝ × ℝ → E 2 × E 2 := fun q => (q.1, v₀ + q.2.1 • v₁)
  let n : E 2 × ℝ × ℝ → E 2 × E 2 := fun q => (q.2.2 • (v₀ + q.2.1 • v₁), 0)
  have hm : ContDiff ℝ ∞ m := by fun_prop
  have hnn : ContDiff ℝ ∞ n := by fun_prop
  have hm0 : m (k, 0, 0) = (k, v₀) := by simp [m]
  have hΦd : fderiv ℝ Φ (k, v₀) = (fderiv ℝ g k).comp (.snd ℝ (E 2) (E 2)) +
      ((fderiv ℝ (fderiv ℝ g) k).comp (.fst ℝ (E 2) (E 2))).flip v₀ :=
    (((hg1.differentiable (by simp) k).hasFDerivAt.comp (k, v₀)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (k, v₀)))).clm_apply
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (k, v₀)))).fderiv
  have hmd : fderiv ℝ m (k, 0, 0) = (ContinuousLinearMap.fst ℝ (E 2) (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ (E 2) (ℝ × ℝ))).smulRight v₁) := by
    have h1 : HasFDerivAt (fun q : E 2 × ℝ × ℝ => q.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ (E 2) (ℝ × ℝ))) (k, 0, 0) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ (E 2) (ℝ × ℝ))).hasFDerivAt
    exact (hasFDerivAt_fst.prodMk ((h1.smul_const v₁).const_add v₀)).fderiv
  have h1 := strict_integral (Φ := Φ) (m := m) (n := n) (p₀ := (k, 0, 0)) hΦ.continuous
    ((hΦ.contDiffAt (x := m (k, 0, 0))).hasStrictFDerivAt (by simp))
    (hm.contDiffAt.hasStrictFDerivAt (by simp)) (hnn.contDiffAt.hasStrictFDerivAt (by simp)) (by simp [n])
  have h2 : HasStrictFDerivAt (fun q : E 2 × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ (E 2) (ℝ × ℝ))) (k, 0, 0) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ (E 2) (ℝ × ℝ))).hasStrictFDerivAt
  have h3 := h1.prodMk h2
  rw [hm0] at h3
  set T := ((fderiv ℝ Φ (k, v₀)).comp (fderiv ℝ m (k, 0, 0))).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ (E 2) (ℝ × ℝ))) with hT
  have hTa : ∀ a s r, T (a, s, r) = (s • fderiv ℝ g k v₁ + fderiv ℝ (fderiv ℝ g) k a v₀, r) := by
    intro a s r
    rw [hT, hΦd, hmd]
    simp
  have hsur : Surjective T := by
    rintro ⟨z, r⟩
    obtain ⟨p, hp⟩ := hn v₀ h0 hD z
    refine ⟨(p.1, ⟪v₁, p.2⟫, r), ?_⟩
    have h9 : fderiv ℝ g k p.2 = ⟪v₁, p.2⟫ • fderiv ℝ g k v₁ := by
      conv_lhs => rw [hv p.2]
      simp [hD]
    rw [hTa]
    refine Prod.ext ?_ rfl
    rw [← hp]
    change _ + _ = _ + _
    rw [h9, add_comm]
  have hinj : Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.toLinearMap) (by simp)).2 hsur
  refine ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsur), ?_⟩
  rw [ContinuousLinearEquiv.coe_ofBijective]
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  simp [Xi, Psi, Φ, m, n]

omit hg in
lemma tube_ne {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z]
    {F : X → Y → Z} (hF : Continuous fun z : X × Y => F z.1 z.2) {T : Set Y} (hT : IsCompact T) {x₀ : X}
    {z₀ : Z} (h : ∀ u ∈ T, F x₀ u ≠ z₀) : ∀ᶠ p in 𝓝 x₀, ∀ u ∈ T, F p u ≠ z₀ :=
  hT.eventually_forall_of_forall_eventually (P := fun p u => F p u ≠ z₀)
    fun u hu => hF.continuousAt.eventually_ne (h u hu)

omit hg in
lemma dir_zero {D : E 2 →L[ℝ] E 3} {v₀ v₁ u : E 2} (hD : D v₀ = 0) (hD1 : D v₁ ≠ 0)
    (hv : ∀ u : E 2, u = ⟪v₀, u⟫ • v₀ + ⟪v₁, u⟫ • v₁) {η : ℝ} (hη : 0 < η)
    (h2 : η * |⟪v₀, u⟫| ≤ |⟪v₁, u⟫|) (h : D u = 0) : u = 0 := by
  have h' : ⟪v₁, u⟫ • D v₁ = 0 := by
    rw [hv u, map_add, map_smul, map_smul, hD, smul_zero, zero_add] at h
    exact h
  have h1 := (smul_eq_zero.1 h').resolve_right hD1
  rw [h1, abs_zero] at h2
  have h3 : |⟪v₀, u⟫| ≤ 0 := by nlinarith [abs_nonneg ⟪v₀, u⟫]
  have h4 : ⟪v₀, u⟫ = 0 := abs_nonpos_iff.1 h3
  rw [hv u, h1, h4]; simp

/-- Directions of double points near a cross-cap are close to the kernel. -/
lemma dir_near (hn : Nice g k) {v₀ v₁ : E 2} (h0 : v₀ ≠ 0) (hD : fderiv ℝ g k v₀ = 0)
    (hv : ∀ u : E 2, u = ⟪v₀, u⟫ • v₀ + ⟪v₁, u⟫ • v₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 ((k, 0) : E 2 × E 2), ∀ u : E 2, ‖u‖ = 1 → η * |⟪v₀, u⟫| ≤ |⟪v₁, u⟫| →
      Psi g p.1 p.2 u ≠ 0 := by
  have hT : IsCompact (Metric.sphere (0 : E 2) 1 ∩ {u | η * |⟪v₀, u⟫| ≤ |⟪v₁, u⟫|}) :=
    (isCompact_sphere _ _).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hc : Continuous fun z : (E 2 × E 2) × E 2 => Psi g z.1.1 z.1.2 z.2 :=
    (Psi_cont hg).comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have h9 := tube_ne (F := fun (p : E 2 × E 2) u => Psi g p.1 p.2 u) hc hT (x₀ := (k, 0)) (z₀ := 0) (by
    intro u hu h
    have h' : fderiv ℝ g k u = 0 := by rw [← Psi_zero]; exact h
    have h5 := dir_zero hD (nice_ne hg hn h0 hD hv) hv hη hu.2 h'
    have h6 := hu.1
    simp [h5] at h6)
  filter_upwards [h9] with p hp u h1 h2 using hp u ⟨by simpa using h1, h2⟩

/-- Near a cross-cap the double points are, up to small parameters, in blow-up coordinates. -/
lemma Zg_near (hn : Nice g k) {v₀ v₁ : E 2} (h0 : v₀ ≠ 0) (hD : fderiv ℝ g k v₀ = 0) (h00 : ⟪v₀, v₀⟫ = 1)
    (hv : ∀ u : E 2, u = ⟪v₀, u⟫ • v₀ + ⟪v₁, u⟫ • v₁) {S : Set (E 2 × ℝ × ℝ)} (hS : S ∈ 𝓝 (k, 0, 0)) :
    ∀ᶠ p in 𝓝 ((k, 0) : E 2 × E 2), p ∈ Zg g → ∃ q ∈ S, p = (q.1, q.2.2 • (v₀ + q.2.1 • v₁)) ∧
      Psi g q.1 (q.2.2 • (v₀ + q.2.1 • v₁)) (v₀ + q.2.1 • v₁) = 0 := by
  have hv0n : ‖v₀‖ = 1 := by
    have := real_inner_self_eq_norm_sq v₀
    rw [h00] at this
    nlinarith [norm_nonneg v₀]
  obtain ⟨η, hη, hηS⟩ := Metric.mem_nhds_iff.1 hS
  have h2 := dir_near hg hn h0 hD hv hη
  have h3 : ∀ᶠ p : E 2 × E 2 in 𝓝 (k, 0), dist p (k, 0) < η := Metric.ball_mem_nhds _ hη
  filter_upwards [h2, h3] with p hp hd hpz
  obtain ⟨u, hu1, hu2, hu3⟩ := (Zg_iff hg p).1 hpz
  have hu4 : |⟪v₁, u⟫| < η * |⟪v₀, u⟫| := by
    by_contra hc
    exact hp u hu1 (not_lt.1 hc) hu3
  have ha : ⟪v₀, u⟫ ≠ 0 := by
    intro h; rw [h] at hu4; simp at hu4; linarith [abs_nonneg ⟪v₁, u⟫]
  have hu5 : u = ⟪v₀, u⟫ • (v₀ + (⟪v₁, u⟫ / ⟪v₀, u⟫) • v₁) := by
    conv_lhs => rw [hv u]
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ha]
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hn2 : p.2 = (‖p.2‖ * ⟪v₀, u⟫) • (v₀ + (⟪v₁, u⟫ / ⟪v₀, u⟫) • v₁) := by
    conv_lhs => rw [hu2, hu5]
    rw [smul_smul]
  refine ⟨(p.1, ⟪v₁, u⟫ / ⟪v₀, u⟫, ‖p.2‖ * ⟪v₀, u⟫), hηS ?_, Prod.ext rfl hn2, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt hd.1 (max_lt ?_ ?_)
    · rw [Real.dist_eq, sub_zero, abs_div, div_lt_iff₀ (abs_pos.2 ha)]; exact hu4
    · rw [Real.dist_eq, sub_zero, abs_mul, abs_norm]
      have h7 : |⟪v₀, u⟫| ≤ 1 := by
        have := abs_real_inner_le_norm v₀ u
        rwa [hv0n, hu1, mul_one] at this
      have h8 : ‖p.2‖ < η := by simpa using hd.2
      nlinarith [norm_nonneg p.2, abs_nonneg ⟪v₀, u⟫]
  · simp only
    rw [← hn2]
    have : Psi g p.1 p.2 u = ⟪v₀, u⟫ • Psi g p.1 p.2 (v₀ + (⟪v₁, u⟫ / ⟪v₀, u⟫) • v₁) := by
      rw [← Psi_smul, ← hu5]
    rw [hu3] at this
    exact (smul_eq_zero.1 this.symm).resolve_left ha

theorem cap (hn : Nice g k) (hk : ¬ Injective (fderiv ℝ g k)) {O : Set (E 2 × E 2)} (hO : IsOpen O)
    (hkO : (k, 0) ∈ O) :
    ∃ (N : Set (E 2 × E 2)) (δ : ℝ) (c : ℝ → E 2 × E 2) (π : E 2 × E 2 → ℝ), IsOpen N ∧ N ⊆ O ∧ (k, 0) ∈ N ∧
      0 < δ ∧ Continuous π ∧ (∀ y, π (y, 0) = 0) ∧ ContinuousOn c (Ioo (-δ) δ) ∧
      (∀ r ∈ Ioo (-δ) δ, c r ∈ N ∧ c r ∈ Zg g ∧ π (c r) = r) ∧
      (∀ p ∈ N, p ∈ Zg g → π p ∈ Ioo (-δ) δ ∧ c (π p) = p) := by
  have hz : ((k, 0) : E 2 × E 2) ∈ Zg g := Or.inr ⟨rfl, hk⟩
  obtain ⟨v₀, hv0, -, hD⟩ := (Zg_iff hg _).1 hz
  simp only [Psi_zero] at hD
  have h0 : v₀ ≠ 0 := by rintro rfl; simp at hv0
  obtain ⟨v₁, h01, h00, hv⟩ := frame2 v₀ hv0
  obtain ⟨L, hL⟩ := Xi_strict hg hn h0 hD hv
  let e := hL.toOpenPartialHomeomorph (Xi g v₀ v₁)
  have he : (k, 0, 0) ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
  have hee : ∀ q, e q = Xi g v₀ v₁ q := fun q => rfl
  have he0 : e (k, 0, 0) = (0, 0) := by rw [hee]; simp [Xi, Psi_zero, hD]
  have ht : ((0, 0) : E 3 × ℝ) ∈ e.target := he0 ▸ e.map_source he
  let j : ℝ → E 3 × ℝ := fun r => (0, r)
  have hj : Continuous j := by fun_prop
  let U := j ⁻¹' e.target
  have hU : IsOpen U := e.open_target.preimage hj
  let c : ℝ → E 2 × E 2 := fun r => ((e.symm (j r)).1, r • (v₀ + (e.symm (j r)).2.1 • v₁))
  have hes : ContinuousOn (fun r => e.symm (j r)) U := e.continuousOn_symm.comp hj.continuousOn fun r hr => hr
  have hc : ContinuousOn c U := by
    have h1 := continuous_fst.comp_continuousOn hes
    have h2 := (continuous_fst.comp continuous_snd).comp_continuousOn hes
    exact h1.prodMk (continuousOn_id.smul (continuousOn_const.add (h2.smul continuousOn_const)))
  let π : E 2 × E 2 → ℝ := fun p => ⟪v₀, p.2⟫
  have hπ : Continuous π := by fun_prop
  have hπc : ∀ (x : E 2) (s r : ℝ), π (x, r • (v₀ + s • v₁)) = r := by
    intro x s r
    simp only [π, inner_smul_right, inner_add_right, h00, h01]; ring
  have h2 := Zg_near hg hn h0 hD h00 hv (S := e.source ∩ {q | q.2.2 ∈ U})
    (((e.open_source.inter (hU.preimage (by fun_prop))).mem_nhds ⟨he, ht⟩))
  obtain ⟨N₁, hN₁, hN₁o, hkN₁⟩ := eventually_nhds_iff.1 (h2.and (hO.mem_nhds hkO))
  have hc0 : c 0 = (k, 0) := by
    simp only [c, j]; rw [← he0, e.left_inv he]; simp
  have hV : IsOpen (U ∩ c ⁻¹' N₁) := hc.isOpen_inter_preimage hU hN₁o
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV 0 ⟨ht, by rw [mem_preimage, hc0]; exact hkN₁⟩
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hδV
  refine ⟨N₁ ∩ π ⁻¹' Ioo (-δ) δ, δ, c, π, hN₁o.inter (isOpen_Ioo.preimage hπ),
    fun p hp => (hN₁ p hp.1).2, ⟨hkN₁, ?_⟩, hδ, hπ,
    fun y => by simp [π], hc.mono fun r hr => (hδV hr).1, ?_, ?_⟩
  · simp [π, hδ]
  · intro r hr
    have h3 : π (c r) = r := hπc _ _ _
    refine ⟨⟨(hδV hr).2, by rw [mem_preimage, h3]; exact hr⟩, ?_, h3⟩
    have h4 : Xi g v₀ v₁ (e.symm (j r)) = j r := by rw [← hee]; exact e.right_inv (hδV hr).1
    have h5 : (e.symm (j r)).2.2 = r := congrArg Prod.snd h4
    have h6 : Psi g (e.symm (j r)).1 ((e.symm (j r)).2.2 • (v₀ + (e.symm (j r)).2.1 • v₁))
      (v₀ + (e.symm (j r)).2.1 • v₁) = 0 := congrArg Prod.fst h4
    rw [h5] at h6
    set w := v₀ + (e.symm (j r)).2.1 • v₁ with hw
    have hw0 : w ≠ 0 := by
      intro h
      have : ⟪v₀, w⟫ = 1 := by rw [hw, inner_add_right, inner_smul_right, h00, h01]; ring
      rw [h] at this; simp at this
    by_cases hr0 : r = 0
    · right
      refine ⟨by simp [c, hr0], fun hi => hw0 (hi ?_)⟩
      rw [map_zero]
      have h7 := h6
      rw [hr0, zero_smul, Psi_zero] at h7
      simpa only [c, hr0] using h7
    · left
      refine ⟨smul_ne_zero hr0 hw0, ?_⟩
      rw [← sub_eq_zero, Psi_ftc hg]
      simp only [c]
      rw [← hw, Psi_smul, h6, smul_zero, smul_zero]
  · rintro p ⟨hp1, hp2⟩ hpz
    obtain ⟨⟨x, s, r⟩, ⟨hq1, hq2⟩, rfl, hq3⟩ := (hN₁ p hp1).1 hpz
    refine ⟨hp2, ?_⟩
    simp only at hq3 ⊢
    rw [hπc]
    have h3 : e (x, s, r) = j r := by rw [hee]; exact Prod.ext hq3 rfl
    have h4 : e.symm (j r) = (x, s, r) := by rw [← h3]; exact e.left_inv hq1
    simp only [c, h4]
end Surf
end

/-! ### Part: Dbl -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff
namespace Surf

lemma extend_smooth {h : E 2 → E 3} {U : Set (E 2)} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) {a : E 2}
    (ha : a ∈ U) : ∃ (g : E 2 → E 3) (ρ : ℝ), ContDiff ℝ ∞ g ∧ 0 < ρ ∧ Metric.ball a ρ ⊆ U ∧
      ∀ y ∈ Metric.ball a ρ, g y = h y := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  let χ : ContDiffBump a := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun y => χ y • h y, ε/2, ?_, half_pos hε,
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hεU, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact χ.contDiff.contDiffAt.smul (hh.contDiffAt (hU.mem_nhds hy))
    · have h1 : y ∉ tsupport χ := fun h2 => hy (hεU (by rwa [χ.tsupport_eq] at h2))
      have h2 : (fun y => χ y • h y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h1] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · intro y hy
    change χ y • h y = h y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]

lemma mkChart {X : Type} [TopologicalSpace X] {Z W : Set X} (hW : IsOpen W) {J : Set ℝ} (hJ : IsOpen J)
    {π : X → ℝ} {c : ℝ → X} (hπ : ContinuousOn π W) (hc : ContinuousOn c J)
    (h1 : ∀ r ∈ J, c r ∈ W ∧ c r ∈ Z ∧ π (c r) = r) (h2 : ∀ p ∈ W, p ∈ Z → π p ∈ J ∧ c (π p) = p)
    {z : X} (hz : z ∈ Z) (hzW : z ∈ W) : ∃ e : OpenPartialHomeomorph Z ℝ, (⟨z, hz⟩ : Z) ∈ e.source := by
  classical
  let inv : ℝ → Z := fun r => if h : r ∈ J then ⟨c r, (h1 r h).2.1⟩ else ⟨z, hz⟩
  have hinv : ∀ r ∈ J, (inv r : X) = c r := fun r hr => by simp [inv, hr]
  refine ⟨{ toFun := fun p => π p
            invFun := inv
            source := Subtype.val ⁻¹' W
            target := J
            map_source' := fun p hp => (h2 p hp p.2).1
            map_target' := fun r hr => by
              change (inv r : X) ∈ W; rw [hinv r hr]; exact (h1 r hr).1
            left_inv' := fun p hp => Subtype.ext (by rw [hinv _ (h2 p hp p.2).1]; exact (h2 p hp p.2).2)
            right_inv' := fun r hr => by rw [hinv r hr]; exact (h1 r hr).2.2
            open_source := hW.preimage continuous_subtype_val
            open_target := hJ
            continuousOn_toFun := hπ.comp continuous_subtype_val.continuousOn fun p hp => hp
            continuousOn_invFun := by
              rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
              exact hc.congr hinv }, hzW⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E 2) M] [IsManifold 𝓘(ℝ, E 2) ∞ M]

lemma par_inj_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F}
    (hφ : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, F) ∞ φ) (x : M) {a : E 2} (ha : a ∈ dom x) :
    Injective (fderiv ℝ (φ ∘ par x) a) ↔ Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, F) φ (par x a)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) (par x) a :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E 2)) (n := ∞) x).contMDiffAt
      ((dom_open x).mem_nhds ha)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp a ((hφ (par x a)).mdifferentiableAt (by simp)) h1
  rw [← mfderiv_eq_fderiv, h2]
  have h3 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E 2)) (x := x) ha
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h3
  exact Injective.of_comp_iff' (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, F) φ (par x a)) h3.bijective

/-- Singular points. -/
def Sing (f : M → E 3) : Set M := {k | ¬ Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) f k)}

/-- Double points off the diagonal, and singular points on it. -/
def ZZ (f : M → E 3) : Set (M × M) := {p | (p.1 ≠ p.2 ∧ f p.1 = f p.2) ∨ (p.1 = p.2 ∧ p.1 ∈ Sing f)}

lemma ZZ_swap {f : M → E 3} {p : M × M} (h : p ∈ ZZ f) : p.swap ∈ ZZ f := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, by change p.2 ∈ _; rwa [← h1]⟩

/-- Midpoint coordinates near a diagonal point. -/
lemma diag_coord {f : M → E 3} (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) ∞ f) (x : M) {k : M}
    (hk : k ∈ (chartAt (E 2) x).source) :
    ∃ (g : E 2 → E 3) (a : E 2) (W : Set (M × M)) (κ : M × M → E 2 × E 2) (θ : E 2 × E 2 → M × M)
      (O : Set (E 2 × E 2)),
      ContDiff ℝ ∞ g ∧ a ∈ dom x ∧ par x a = k ∧ g =ᶠ[𝓝 a] f ∘ par x ∧
      IsOpen W ∧ (k, k) ∈ W ∧ κ (k, k) = (a, 0) ∧ ContinuousOn κ W ∧ IsOpen O ∧ (a, 0) ∈ O ∧
      ContinuousOn θ O ∧ (∀ q ∈ O, θ q ∈ W ∧ κ (θ q) = q) ∧ (∀ p ∈ W, κ p ∈ O ∧ θ (κ p) = p) ∧
      (∀ p ∈ W, p ∈ ZZ f ↔ κ p ∈ Zg g) ∧ (∀ y, (κ (y, y)).2 = 0) := by
  let χ := extChartAt 𝓘(ℝ, E 2) x
  have hχs : χ.source = (chartAt (E 2) x).source := extChartAt_source _ _
  have hk' : k ∈ χ.source := by rwa [hχs]
  have hχo : IsOpen χ.source := isOpen_extChartAt_source x
  have hχc : ContinuousOn χ χ.source := continuousOn_extChartAt x
  have hpc : ContinuousOn (par x) (dom x) := continuousOn_extChartAt_symm x
  have ha : χ k ∈ dom x := χ.map_source hk'
  obtain ⟨g, ρ, hg, hρ, hρU, hgh⟩ := extend_smooth (dom_open x) (par_smooth hf x) ha
  let B := Metric.ball (χ k) ρ
  have hB : IsOpen B := Metric.isOpen_ball
  let W₀ := χ.source ∩ χ ⁻¹' B
  have hW₀ : IsOpen W₀ := hχc.isOpen_inter_preimage hχo hB
  let κ : M × M → E 2 × E 2 := fun p => ((1/2:ℝ) • (χ p.1 + χ p.2), (1/2:ℝ) • (χ p.1 - χ p.2))
  let θ : E 2 × E 2 → M × M := fun q => (par x (q.1 + q.2), par x (q.1 - q.2))
  let O : Set (E 2 × E 2) := {q | q.1 + q.2 ∈ B ∧ q.1 - q.2 ∈ B}
  have hplus : ∀ u v : E 2, (1/2:ℝ) • (u + v) + (1/2:ℝ) • (u - v) = u := by intro u v; module
  have hminus : ∀ u v : E 2, (1/2:ℝ) • (u + v) - (1/2:ℝ) • (u - v) = v := by intro u v; module
  have hmid : ∀ u : E 2, (1/2:ℝ) • (u + u) = u := by intro u; module
  have hpχ : ∀ y ∈ W₀, par x (χ y) = y := fun y hy => χ.left_inv hy.1
  have hχp : ∀ b ∈ B, χ (par x b) = b := fun b hb => χ.right_inv (hρU hb)
  have hinj : ∀ b ∈ B, Injective (fderiv ℝ g b) ↔ Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) f (par x b)) := by
    intro b hb
    have : g =ᶠ[𝓝 b] f ∘ par x := by filter_upwards [hB.mem_nhds hb] with y hy using hgh y hy
    rw [this.fderiv_eq]; exact par_inj_iff hf x (hρU hb)
  refine ⟨g, χ k, W₀ ×ˢ W₀, κ, θ, O, hg, ha, χ.left_inv hk', ?_, hW₀.prod hW₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hB.mem_nhds (Metric.mem_ball_self hρ)] with y hy using hgh y hy
  · exact ⟨⟨hk', Metric.mem_ball_self hρ⟩, ⟨hk', Metric.mem_ball_self hρ⟩⟩
  · exact Prod.ext (hmid _) (by simp [κ])
  · have c1 : ContinuousOn (fun p : M × M => χ p.1) (W₀ ×ˢ W₀) := hχc.comp continuousOn_fst fun p hp => hp.1.1
    have c2 : ContinuousOn (fun p : M × M => χ p.2) (W₀ ×ˢ W₀) := hχc.comp continuousOn_snd fun p hp => hp.2.1
    exact ((c1.add c2).const_smul (1/2:ℝ)).prodMk ((c1.sub c2).const_smul (1/2:ℝ))
  · exact (hB.preimage (by fun_prop : Continuous fun q : E 2 × E 2 => q.1 + q.2)).inter
      (hB.preimage (by fun_prop : Continuous fun q : E 2 × E 2 => q.1 - q.2))
  · constructor <;> simp [B, hρ]
  · exact (hpc.comp (by fun_prop) fun q hq => hρU hq.1).prodMk (hpc.comp (by fun_prop) fun q hq => hρU hq.2)
  · rintro ⟨m, n⟩ ⟨h1, h2⟩
    refine ⟨⟨⟨χ.map_target (hρU h1), ?_⟩, ⟨χ.map_target (hρU h2), ?_⟩⟩, ?_⟩
    · change χ (par x _) ∈ B; rw [hχp _ h1]; exact h1
    · change χ (par x _) ∈ B; rw [hχp _ h2]; exact h2
    · simp only [κ, θ, hχp _ h1, hχp _ h2]
      refine Prod.ext ?_ ?_ <;> simp only <;> module
  · rintro ⟨y, z⟩ ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [κ]; rw [hplus]; exact h1.2
    · simp only [κ]; rw [hminus]; exact h2.2
    · simp only [κ, θ]; rw [hplus, hminus, hpχ y h1, hpχ z h2]
  · rintro ⟨y, z⟩ ⟨h1, h2⟩
    simp only [ZZ, Zg, κ, mem_setOf_eq]
    rw [hplus, hminus, hgh _ h1.2, hgh _ h2.2]
    simp only [comp_apply, hpχ y h1, hpχ z h2]
    have hyz : (1/2:ℝ) • (χ y - χ z) = 0 ↔ y = z := by
      rw [smul_eq_zero, or_iff_right (by norm_num), sub_eq_zero]
      exact ⟨fun h => χ.injOn h1.1 h2.1 h, fun h => h ▸ rfl⟩
    simp only [ne_eq, hyz]
    refine or_congr Iff.rfl (and_congr_right fun h => ?_)
    subst h
    rw [hmid, hinj _ h1.2, hpχ y h1]; rfl
  · intro y; simp [κ]

end Surf
end

/-! ### Part: Evn -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff
namespace Surf
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E 2) M]
  [IsManifold 𝓘(ℝ, E 2) ∞ M]

/-- `f` has only transverse double points and cross-caps, as seen in the charts of `t`. -/
structure Gnr (f : M → E 3) (t : Finset M) : Prop where
  smooth : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) ∞ f
  cover : ∀ y : M, ∃ x ∈ t, y ∈ (chartAt (E 2) x).source
  reg : ∀ x ∈ t, ∀ y ∈ t, ∀ a ∈ dom x, ∀ b ∈ dom y, par x a ≠ par y b → f (par x a) = f (par y b) →
      Reg2 (f ∘ par x) (f ∘ par y) a b
  nice : ∀ x ∈ t, ∀ a ∈ dom x, Nice (f ∘ par x) a

variable {f : M → E 3} {t : Finset M}

lemma ZZ_closed (h : Gnr f t) : IsClosed (ZZ f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨y, z⟩ hp
  by_cases hyz : y = z
  · subst hyz
    obtain ⟨x, hx, hxy⟩ := h.cover y
    obtain ⟨g, a, W, κ, θ, O, hg, -, -, -, hW, hyW, hκ0, hκ, -, -, -, -, -, hiff, -⟩ := diag_coord h.smooth x hxy
    have h1 : κ (y, y) ∉ Zg g := fun h2 => hp ((hiff _ hyW).2 h2)
    have h2 := (hκ.continuousAt (hW.mem_nhds hyW)).preimage_mem_nhds ((Zg_closed hg).isOpen_compl.mem_nhds h1)
    filter_upwards [h2, hW.mem_nhds hyW] with p hp1 hp2 hp3
    exact hp1 ((hiff _ hp2).1 hp3)
  · have hf : f y ≠ f z := fun h1 => hp (Or.inl ⟨hyz, h1⟩)
    have c : Continuous f := h.smooth.continuous
    have h1 : ∀ᶠ p : M × M in 𝓝 (y, z), p.1 ≠ p.2 :=
      isClosed_diagonal.isOpen_compl.mem_nhds (show (y, z) ∈ (diagonal M)ᶜ from hyz)
    have h2 : ∀ᶠ p : M × M in 𝓝 (y, z), f p.1 ≠ f p.2 :=
      (isOpen_ne_fun (c.comp continuous_fst) (c.comp continuous_snd)).mem_nhds hf
    filter_upwards [h1, h2] with p hp1 hp2 hp3
    rcases hp3 with h4 | h4
    · exact hp2 h4.2
    · exact hp1 h4.1

lemma nice_congr {g h : E 2 → E 3} {a : E 2} (e : g =ᶠ[𝓝 a] h) (hh : Nice h a) : Nice g a := by
  have e1 : fderiv ℝ g a = fderiv ℝ h a := e.fderiv_eq
  have e2 : fderiv ℝ (fderiv ℝ g) a = fderiv ℝ (fderiv ℝ h) a := e.fderiv.fderiv_eq
  unfold Nice; rw [e1, e2]; exact hh

lemma chart_diag (h : Gnr f t) {k : M} (hk : k ∈ Sing f) (hz : (k, k) ∈ ZZ f) :
    (∃ e : OpenPartialHomeomorph (ZZ f) ℝ, (⟨(k, k), hz⟩ : ZZ f) ∈ e.source) ∧
    ∃ U ∈ 𝓝 k, ∀ y ∈ U, y ∈ Sing f → y = k := by
  obtain ⟨x, hx, hxy⟩ := h.cover k
  obtain ⟨g, a, W, κ, θ, O, hg, ha, hak, hgf, hW, hyW, hκ0, hκ, hO, haO, hθ, h1, h2, hiff, hd⟩ :=
    diag_coord h.smooth x hxy
  have hn : Nice g a := nice_congr hgf (h.nice x hx a ha)
  have hs : ¬ Injective (fderiv ℝ g a) := by
    rw [hgf.fderiv_eq, par_inj_iff h.smooth x ha, hak]; exact hk
  obtain ⟨N, δ, c, π, hN, hNO, hkN, hδ, hπ, hπ0, hc, h3, h4⟩ := cap hg hn hs hO haO
  have hW' : IsOpen (W ∩ κ ⁻¹' N) := hκ.isOpen_inter_preimage hW hN
  have hkW' : (k, k) ∈ W ∩ κ ⁻¹' N := ⟨hyW, by rw [mem_preimage, hκ0]; exact hkN⟩
  have h5 : ∀ p ∈ W ∩ κ ⁻¹' N, p ∈ ZZ f → π (κ p) ∈ Ioo (-δ) δ ∧ θ (c (π (κ p))) = p := by
    rintro p ⟨hp1, hp2⟩ hp3
    obtain ⟨h6, h7⟩ := h4 _ hp2 ((hiff p hp1).1 hp3)
    exact ⟨h6, by rw [h7]; exact (h2 p hp1).2⟩
  constructor
  · refine mkChart hW' isOpen_Ioo (π := fun p => π (κ p)) (c := fun r => θ (c r))
      (hπ.comp_continuousOn (hκ.mono inter_subset_left)) (hθ.comp hc fun r hr => hNO (h3 r hr).1) ?_ h5 hz hkW'
    intro r hr
    obtain ⟨h6, h7, h8⟩ := h3 r hr
    obtain ⟨h9, h10⟩ := h1 _ (hNO h6)
    refine ⟨⟨h9, by rw [mem_preimage, h10]; exact h6⟩, (hiff _ h9).2 (by rw [h10]; exact h7), by rw [h10]; exact h8⟩
  · have hdc : Continuous fun y : M => (y, y) := by fun_prop
    refine ⟨(fun y : M => (y, y)) ⁻¹' (W ∩ κ ⁻¹' N), hdc.continuousAt.preimage_mem_nhds (hW'.mem_nhds hkW'), ?_⟩
    intro y hy hyS
    have e0 : ∀ z, π (κ (z, z)) = 0 := fun z => by
      have : κ (z, z) = ((κ (z, z)).1, 0) := Prod.ext rfl (hd z)
      rw [this, hπ0]
    have e1 := (h5 _ hy (Or.inr ⟨rfl, hyS⟩)).2
    have e2 := (h5 _ hkW' hz).2
    rw [e0] at e1 e2
    exact congrArg Prod.fst (e1.symm.trans e2)

lemma chart_off (h : Gnr f t) {y z : M} (hyz : y ≠ z) (hz : (y, z) ∈ ZZ f) :
    ∃ e : OpenPartialHomeomorph (ZZ f) ℝ, (⟨(y, z), hz⟩ : ZZ f) ∈ e.source := by
  have hff : f y = f z := by
    rcases hz with h1 | h1
    · exact h1.2
    · exact absurd h1.1 hyz
  obtain ⟨x, hx, hxy⟩ := h.cover y
  obtain ⟨x', hx', hxz⟩ := h.cover z
  let χ := extChartAt 𝓘(ℝ, E 2) x
  let χ' := extChartAt 𝓘(ℝ, E 2) x'
  have hy : y ∈ χ.source := by rwa [extChartAt_source]
  have hz' : z ∈ χ'.source := by rwa [extChartAt_source]
  have ha : χ y ∈ dom x := χ.map_source hy
  have hb : χ' z ∈ dom x' := χ'.map_source hz'
  let H : E 2 × E 2 → E 3 := fun p => (f ∘ par x) p.1 - (f ∘ par x') p.2
  have s1 := par_smooth h.smooth x
  have s2 := par_smooth h.smooth x'
  have hH : ContDiffOn ℝ ∞ H (dom x ×ˢ dom x') :=
    (s1.comp contDiffOn_fst fun p hp => hp.1).sub (s2.comp contDiffOn_snd fun p hp => hp.2)
  have e1 : par x (χ y) = y := χ.left_inv hy
  have e2 : par x' (χ' z) = z := χ'.left_inv hz'
  have hr := h.reg x hx x' hx' _ ha _ hb (by rwa [e1, e2]) (by rwa [e1, e2])
  have d1 := ((s1.contDiffAt ((dom_open x).mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have d2 := ((s2.contDiffAt ((dom_open x').mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
  have dd1 : HasFDerivAt (fun p : E 2 × E 2 => (f ∘ par x) p.1) ((fderiv ℝ (f ∘ par x) (χ y)).comp
      (.fst ℝ (E 2) (E 2))) (χ y, χ' z) := HasFDerivAt.comp (χ y, χ' z) (f := Prod.fst) d1 hasFDerivAt_fst
  have dd2 : HasFDerivAt (fun p : E 2 × E 2 => (f ∘ par x') p.2) ((fderiv ℝ (f ∘ par x') (χ' z)).comp
      (.snd ℝ (E 2) (E 2))) (χ y, χ' z) := HasFDerivAt.comp (χ y, χ' z) (f := Prod.snd) d2 hasFDerivAt_snd
  have dH := dd1.fun_sub dd2
  change HasFDerivAt H _ _ at dH
  have hsur : Surjective (fderiv ℝ H (χ y, χ' z)) := by rw [dH.fderiv]; exact hr
  obtain ⟨e, he, hes, hef, -, -, -⟩ := Jet.straighten ((dom_open x).prod (dom_open x')) hH ⟨ha, hb⟩ hsur
  have hdim : Module.finrank ℝ (fderiv ℝ H (χ y, χ' z)).ker = Module.finrank ℝ ℝ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ H (χ y, χ' z)).toLinearMap
    have h2 : LinearMap.range (fderiv ℝ H (χ y, χ' z)).toLinearMap = ⊤ := LinearMap.range_eq_top.2 hsur
    rw [h2, finrank_top] at h1
    simp at h1 ⊢
    omega
  let ℓ := ContinuousLinearEquiv.ofFinrankEq hdim
  let X : M × M → E 2 × E 2 := fun p => (χ p.1, χ' p.2)
  let Y : E 2 × E 2 → M × M := fun q => (par x q.1, par x' q.2)
  have hX : ContinuousOn X (χ.source ×ˢ χ'.source) :=
    ((continuousOn_extChartAt x).comp continuousOn_fst fun p hp => hp.1).prodMk
      ((continuousOn_extChartAt x').comp continuousOn_snd fun p hp => hp.2)
  have hY : ContinuousOn Y (dom x ×ˢ dom x') :=
    ((continuousOn_extChartAt_symm x).comp continuousOn_fst fun p hp => hp.1).prodMk
      ((continuousOn_extChartAt_symm x').comp continuousOn_snd fun p hp => hp.2)
  let W := ((χ.source ×ˢ χ'.source) ∩ X ⁻¹' e.source) ∩ (diagonal M)ᶜ
  have hW : IsOpen W := (hX.isOpen_inter_preimage
    ((isOpen_extChartAt_source x).prod (isOpen_extChartAt_source x')) e.open_source).inter
      isClosed_diagonal.isOpen_compl
  let j : ℝ → E 3 × (fderiv ℝ H (χ y, χ' z)).ker := fun r => (0, ℓ.symm r)
  have hj : Continuous j := by fun_prop
  let c : ℝ → M × M := fun r => Y (e.symm (j r))
  have hc0 : ContinuousOn c (j ⁻¹' e.target) :=
    hY.comp (e.continuousOn_symm.comp hj.continuousOn fun r hr => hr) fun r hr => hes (e.map_target hr)
  have hJ : IsOpen (j ⁻¹' e.target ∩ c ⁻¹' (diagonal M)ᶜ) :=
    hc0.isOpen_inter_preimage (e.open_target.preimage hj) isClosed_diagonal.isOpen_compl
  have hYX : ∀ p ∈ χ.source ×ˢ χ'.source, Y (X p) = p := fun p hp =>
    Prod.ext (χ.left_inv hp.1) (χ'.left_inv hp.2)
  have hXY : ∀ q ∈ dom x ×ˢ dom x', X (Y q) = q := fun q hq =>
    Prod.ext (χ.right_inv hq.1) (χ'.right_inv hq.2)
  refine mkChart hW hJ (π := fun p => ℓ (e (X p)).2) (c := c) ?_ (hc0.mono inter_subset_left) ?_ ?_ hz ?_
  · exact ℓ.continuous.comp_continuousOn (continuous_snd.comp_continuousOn
      (e.continuousOn.comp (hX.mono fun p hp => hp.1.1) fun p hp => hp.1.2))
  · rintro r ⟨hr1, hr2⟩
    have h1 := e.map_target hr1
    have h2 := hes h1
    have h3 : X (c r) = e.symm (j r) := hXY _ h2
    have h4 : e (X (c r)) = j r := by rw [h3]; exact e.right_inv hr1
    refine ⟨⟨⟨⟨χ.map_target h2.1, χ'.map_target h2.2⟩, by rw [mem_preimage, h3]; exact h1⟩, hr2⟩, ?_, ?_⟩
    · refine Or.inl ⟨hr2, sub_eq_zero.1 ?_⟩
      have h5 : H (e.symm (j r)) = 0 := by rw [← hef, e.right_inv hr1]
      exact h5
    · simp only [h4, j, ContinuousLinearEquiv.apply_symm_apply]
  · rintro p ⟨⟨hp1, hp2⟩, hp3⟩ hpz
    have h1 : f p.1 = f p.2 := by
      rcases hpz with h1 | h1
      · exact h1.2
      · exact absurd h1.1 hp3
    have h2 : (e (X p)).1 = 0 := by
      rw [hef]
      have h3 := hYX p hp1
      have h4 : par x (X p).1 = p.1 := congrArg Prod.fst h3
      have h5 : par x' (X p).2 = p.2 := congrArg Prod.snd h3
      simp only [H, comp_apply, h4, h5, h1, sub_self]
    have h3 : j (ℓ (e (X p)).2) = e (X p) := by
      simp only [j, ContinuousLinearEquiv.symm_apply_apply]
      exact Prod.ext h2.symm rfl
    have h4 : c (ℓ (e (X p)).2) = p := by
      simp only [c]; rw [h3, e.left_inv hp2, hYX p hp1]
    refine ⟨⟨by rw [mem_preimage, h3]; exact e.map_source hp2, by rw [mem_preimage, h4]; exact hp3⟩, h4⟩
  · exact ⟨⟨⟨hy, hz'⟩, he⟩, hyz⟩

/-- The number of cross-caps is finite and even. -/
theorem even_caps (h : Gnr f t) : (Sing f).Finite ∧ Even (Sing f).ncard := by
  have hcl := ZZ_closed h
  haveI : CompactSpace (ZZ f) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hdg : ∀ k ∈ Sing f, (k, k) ∈ ZZ f := fun k hk => Or.inr ⟨rfl, hk⟩
  have hSc : IsClosed (Sing f) := by
    have : Sing f = (fun y : M => (y, y)) ⁻¹' ZZ f := by
      ext y; simp [ZZ]
    rw [this]; exact hcl.preimage (by fun_prop)
  have hfin : (Sing f).Finite := by
    choose! U hU hU' using fun k (hk : k ∈ Sing f) => (chart_diag h hk (hdg k hk)).2
    obtain ⟨s, hs, hs'⟩ := hSc.isCompact.elim_nhds_subcover U hU
    refine s.finite_toSet.subset fun y hy => ?_
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hs' hy)
    rw [hU' k (hs k hk) y hyk hy]; exact hk
  refine ⟨hfin, ?_⟩
  let τ : ZZ f → ZZ f := fun p => ⟨p.1.swap, ZZ_swap p.2⟩
  have hfix : {p : ZZ f | τ p = p} = range fun k : Sing f => (⟨((k : M), (k : M)), hdg k k.2⟩ : ZZ f) := by
    ext ⟨⟨y, z⟩, hp⟩
    constructor
    · intro hq
      have h1 : z = y := congrArg (fun q : ZZ f => q.1.1) hq
      subst h1
      rcases hp with h2 | h2
      · exact absurd rfl h2.1
      · exact ⟨⟨z, h2.2⟩, rfl⟩
    · rintro ⟨k, hk⟩
      rw [← hk]; rfl
  have hinj : Injective fun k : Sing f => (⟨((k : M), (k : M)), hdg k k.2⟩ : ZZ f) := fun a b hab =>
    Subtype.ext (congrArg (fun q : ZZ f => q.1.1) hab)
  haveI : Finite (Sing f) := hfin
  have hp := parity (X := ZZ f) (by
    rintro ⟨⟨y, z⟩, hp⟩
    by_cases hyz : y = z
    · subst hyz
      have hk : y ∈ Sing f := by
        rcases hp with h2 | h2
        · exact absurd rfl h2.1
        · exact h2.2
      exact (chart_diag h hk hp).1
    · exact chart_off h hyz hp) τ ((continuous_swap.comp continuous_subtype_val).subtype_mk _)
    (fun p => Subtype.ext (Prod.swap_swap _)) (by rw [hfix]; exact finite_range _)
  rw [hfix, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ] at hp
  exact hp
end Surf
end

/-! ### Part: Qua -/
section
open Set Topology Filter Function
open scoped Quaternion
namespace Surf
noncomputable section

def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

def qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
@[simp] lemma qI_re : qI.re = 0 := rfl
@[simp] lemma qI_imI : qI.imI = 1 := rfl
@[simp] lemma qI_imJ : qI.imJ = 0 := rfl
@[simp] lemma qI_imK : qI.imK = 0 := rfl
@[simp] lemma qJ_re : qJ.re = 0 := rfl
@[simp] lemma qJ_imI : qJ.imI = 0 := rfl
@[simp] lemma qJ_imJ : qJ.imJ = 1 := rfl
@[simp] lemma qJ_imK : qJ.imK = 0 := rfl
@[simp] lemma qK_re : qK.re = 0 := rfl
@[simp] lemma qK_imI : qK.imI = 0 := rfl
@[simp] lemma qK_imJ : qK.imJ = 0 := rfl
@[simp] lemma qK_imK : qK.imK = 1 := rfl

/-- Projection (up to a factor) onto the quaternions intertwining two frames. -/
def prj (u n m p : ℍ[ℝ]) : ℍ[ℝ] := p - u * p * qI - n * p * m - (u * n) * p * (qI * m)

lemma qI_sq : qI * qI = -1 := by ext <;> simp
lemma qJ_sq : qJ * qJ = -1 := by ext <;> simp

lemma im_sq {u : ℍ[ℝ]} (h : u.re = 0) : u * u = -((‖u‖^2 : ℝ) : ℍ[ℝ]) := by
  have h1 : star u = -u := by ext <;> simp [h]
  have h2 := Quaternion.self_mul_star u
  rw [h1, mul_neg, Quaternion.normSq_eq_norm_mul_self] at h2
  rw [sq, ← h2, neg_neg]

lemma prj_left {u n m : ℍ[ℝ]} (hu : u * u = -1) (hm : qI * m = -(m * qI)) (p : ℍ[ℝ]) :
    u * prj u n m p = prj u n m p * qI := by
  have e1 : u * prj u n m p = u * p - (u * u) * p * qI - u * n * p * m - (u * u) * n * p * (qI * m) := by
    unfold prj; noncomm_ring
  have e2 : prj u n m p * qI = p * qI - u * p * (qI * qI) - n * p * (m * qI) - u * n * p * (qI * (m * qI)) := by
    unfold prj; noncomm_ring
  have e3 : m * qI = -(qI * m) := by rw [hm, neg_neg]
  have e4 : qI * (m * qI) = m := by rw [e3, mul_neg, ← mul_assoc, qI_sq]; simp
  rw [e1, e2, e4, hu, qI_sq, e3]; noncomm_ring

lemma prj_right {u n m : ℍ[ℝ]} (hn : n * n = -1) (hun : u * n = -(n * u)) (hmm : m * m = -1)
    (p : ℍ[ℝ]) : n * prj u n m p = prj u n m p * m := by
  have e1 : n * prj u n m p = n * p - (n * u) * p * qI - (n * n) * p * m - (n * u) * n * p * (qI * m) := by
    unfold prj; noncomm_ring
  have e2 : prj u n m p * m = p * m - u * p * (qI * m) - n * p * (m * m) - u * n * p * (qI * (m * m)) := by
    unfold prj; noncomm_ring
  have e3 : n * u = -(u * n) := by rw [hun, neg_neg]
  have e4 : n * u * n = u := by rw [e3, neg_mul, mul_assoc, hn]; simp
  rw [e1, e2, e4, hn, hmm, e3]; noncomm_ring

lemma prj_ne (u n : ℍ[ℝ]) {m : ℍ[ℝ]} (h1 : m.re = 0) (h2 : m.imI = 0) : ∃ p, prj u n m p ≠ 0 := by
  by_contra! h
  have a1 := congrArg QuaternionAlgebra.re (h 1)
  have a2 := congrArg QuaternionAlgebra.imI (h qI)
  have a3 := congrArg QuaternionAlgebra.imJ (h qJ)
  have a4 := congrArg QuaternionAlgebra.imK (h qK)
  simp [prj, h1, h2] at a1 a2 a3 a4
  linarith

/-- Intertwiners are unique up to sign. -/
lemma twin {u n m q q' : ℍ[ℝ]} (h1 : m.re = 0) (h2 : m.imI = 0) (hm : m ≠ 0) (hu : u.re = 0) (hn : n.re = 0)
    (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (a : u * q = q * qI) (b : n * q = q * m) (a' : u * q' = q' * qI)
    (b' : n * q' = q' * m) : q' = q ∨ q' = -q := by
  have su : star u = -u := by ext <;> simp [hu]
  have sn : star n = -n := by ext <;> simp [hn]
  have sI : star qI = -qI := by ext <;> simp
  have sm : star m = -m := by ext <;> simp [h1]
  have c1 : star q * u = qI * star q := by
    have := congrArg star a
    rw [star_mul, star_mul, su, sI, mul_neg, neg_mul, neg_inj] at this; exact this
  have c2 : star q * n = m * star q := by
    have := congrArg star b
    rw [star_mul, star_mul, sn, sm, mul_neg, neg_mul, neg_inj] at this; exact this
  set r := star q * q' with hr
  have d1 : r * qI = qI * r := by rw [hr, mul_assoc, ← a', ← mul_assoc, c1, mul_assoc]
  have d2 : r * m = m * r := by rw [hr, mul_assoc, ← b', ← mul_assoc, c2, mul_assoc]
  have hqq : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]; simp
  have hq'r : q' = q * r := by rw [hr, ← mul_assoc, hqq, one_mul]
  have i1 := congrArg QuaternionAlgebra.imJ d1
  have i2 := congrArg QuaternionAlgebra.imK d1
  simp at i1 i2
  have j1 : r.imK = 0 := by linarith
  have j2 : r.imJ = 0 := by linarith
  have i3 := congrArg QuaternionAlgebra.imJ d2
  have i4 := congrArg QuaternionAlgebra.imK d2
  simp [h1, h2, j1, j2] at i3 i4
  have j3 : r.imI = 0 := by
    by_contra hne
    apply hm
    have k1 : m.imK = 0 := by
      have : r.imI * m.imK = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hne
    have k2 : m.imJ = 0 := by
      have : r.imI * m.imJ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hne
    ext <;> simp [h1, h2, k1, k2]
  have hre : r = (r.re : ℍ[ℝ]) := by ext <;> simp [j1, j2, j3]
  have hnr : ‖r‖ = 1 := by rw [hr, norm_mul, norm_star, hq, hq', one_mul]
  rw [hre, Quaternion.norm_coe, Real.norm_eq_abs] at hnr
  rcases (abs_eq zero_le_one).1 hnr with h | h
  · left; rw [hq'r, hre, h]; simp
  · right; rw [hq'r, hre, h]; simp

lemma prj_smul (u n m p : ℍ[ℝ]) (c : ℝ) : prj u n m (c • p) = c • prj u n m p := by
  simp only [prj, smul_sub, mul_smul_comm, smul_mul_assoc]

lemma norm_qI : ‖qI‖ = 1 := by
  have h1 : Quaternion.normSq qI = 1 := by rw [Quaternion.normSq_def']; simp
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg qI]

/-- If `q` intertwines nearby frames, its projection does not vanish. -/
lemma prj_near {u n u' n' m q : ℍ[ℝ]} (hq : ‖q‖ = 1) (hm : ‖m‖ = 1) (hmm : m * m = -1)
    (hIm : qI * m = -(m * qI)) (hn : ‖n‖ = 1) (hu' : ‖u'‖ = 1) (a : u' * q = q * qI) (b : n' * q = q * m)
    (h1 : ‖u - u'‖ < 1) (h2 : ‖n - n'‖ < 1) : prj u n m q ≠ 0 := by
  have e1 : u' * q * qI = -q := by rw [a, mul_assoc, qI_sq]; simp
  have e2 : n' * q * m = -q := by rw [b, mul_assoc, hmm]; simp
  have e5 : (qI * m) * (qI * m) = -1 := by
    rw [hIm, neg_mul_neg, mul_assoc, ← mul_assoc qI m, hIm, neg_mul, mul_assoc m qI, qI_sq]
    simp [hmm]
  have e3 : (u' * n') * q * (qI * m) = -q := by
    have : u' * (q * m) = q * (qI * m) := by rw [← mul_assoc, a, mul_assoc]
    rw [mul_assoc u' n' q, b, this, mul_assoc q, e5]; simp
  set R := (u - u') * q * qI + (n - n') * q * m +
      ((u - u') * n * q * (qI * m) + u' * (n - n') * q * (qI * m)) with hR
  have key : prj u n m q = (4:ℝ) • q - R := by
    have h3 : prj u n m q = q - (u' * q * qI) - (n' * q * m) - (u' * n') * q * (qI * m) - R := by
      rw [hR]; unfold prj; noncomm_ring
    rw [h3, e1, e2, e3]; module
  have hRn : ‖R‖ < 4 := by
    have t1 : ‖(u - u') * q * qI‖ = ‖u - u'‖ := by simp [norm_mul, hq, norm_qI]
    have t2 : ‖(n - n') * q * m‖ = ‖n - n'‖ := by simp [norm_mul, hq, hm]
    have t3 : ‖(u - u') * n * q * (qI * m)‖ = ‖u - u'‖ := by simp [norm_mul, hq, hm, hn, norm_qI]
    have t4 : ‖u' * (n - n') * q * (qI * m)‖ = ‖n - n'‖ := by simp [norm_mul, hq, hm, hu', norm_qI]
    have := norm_add_le ((u - u') * q * qI + (n - n') * q * m)
      ((u - u') * n * q * (qI * m) + u' * (n - n') * q * (qI * m))
    have s1 := norm_add_le ((u - u') * q * qI) ((n - n') * q * m)
    have s2 := norm_add_le ((u - u') * n * q * (qI * m)) (u' * (n - n') * q * (qI * m))
    linarith
  intro h0
  rw [key, sub_eq_zero] at h0
  rw [← h0, norm_smul, hq] at hRn
  norm_num at hRn
end
end Surf
end

/-! ### Part: Glu -/
section
open Set Topology Filter Function
namespace Surf

lemma icc_ind (Q : ℝ → Prop) (h0 : Q 0) (h : ∀ T ∈ Icc (0:ℝ) 1, ∃ ε > 0, ∀ t ∈ Icc (0:ℝ) 1,
    ∀ u ∈ Icc (0:ℝ) 1, |t - T| < ε → |u - T| < ε → t ≤ u → Q t → Q u) : Q 1 := by
  let S := {t | t ∈ Icc (0:ℝ) 1 ∧ Q t}
  have hne : S.Nonempty := ⟨0, by simp, h0⟩
  have hb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hT : sSup S ∈ Icc (0:ℝ) 1 := ⟨le_csSup hb ⟨by simp, h0⟩, csSup_le hne fun t ht => ht.1.2⟩
  obtain ⟨ε, hε, hh⟩ := h _ hT
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  have htT := le_csSup hb ht
  let u := min 1 (sSup S + ε / 2)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (by linarith [hT.1]), min_le_left _ _⟩
  have huT : sSup S ≤ u := le_min hT.2 (by linarith)
  have hQu : Q u := hh t ht.1 u hu (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith [min_le_right 1 (sSup S + ε / 2)]) (htT.trans huT) ht.2
  have h1 : u ≤ sSup S := le_csSup hb ⟨hu, hQu⟩
  have : u = 1 := by
    rcases min_choice 1 (sSup S + ε / 2) with h2 | h2
    · exact h2
    · change u = _ at h2; linarith
  rwa [this] at hQu

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [TopologicalSpace V] [T2Space V] [ContinuousNeg V]

/-- `A` has a neighbourhood with a continuous solution of `T` off `K`. -/
def Good (K : Set X) (T : X → V → Prop) (A : Set X) : Prop :=
  ∃ U, IsOpen U ∧ A ⊆ U ∧ ∃ q : X → V, ContinuousOn q (U \ K) ∧ ∀ x ∈ U \ K, T x (q x)

lemma Good.mono {K : Set X} {T : X → V → Prop} {A B : Set X} (h : Good K T B) (hAB : A ⊆ B) :
    Good K T A := by
  obtain ⟨U, hU, hBU, h⟩ := h; exact ⟨U, hU, hAB.trans hBU, h⟩

/-- Gluing over two open sets with connected overlap. -/
lemma glue2 {K : Set X} (hK : IsClosed K) {T : X → V → Prop} (hneg : ∀ x q, T x q → T x (-q))
    (h0 : ∀ x q, T x q → q ≠ -q) (hu : ∀ x ∉ K, ∀ q q', T x q → T x q' → q' = q ∨ q' = -q)
    {U₁ U₂ : Set X} (o1 : IsOpen U₁) (o2 : IsOpen U₂) (hc : IsPreconnected ((U₁ ∩ U₂) \ K)) {q₁ q₂ : X → V}
    (c1 : ContinuousOn q₁ (U₁ \ K)) (t1 : ∀ x ∈ U₁ \ K, T x (q₁ x))
    (c2 : ContinuousOn q₂ (U₂ \ K)) (t2 : ∀ x ∈ U₂ \ K, T x (q₂ x)) :
    ∃ q : X → V, ContinuousOn q ((U₁ ∪ U₂) \ K) ∧ ∀ x ∈ (U₁ ∪ U₂) \ K, T x (q x) := by
  classical
  -- after a change of sign the two solutions agree on the overlap
  obtain ⟨q₃, c3, t3, h3⟩ : ∃ q₃ : X → V, ContinuousOn q₃ (U₂ \ K) ∧ (∀ x ∈ U₂ \ K, T x (q₃ x)) ∧
      ∀ x ∈ (U₁ ∩ U₂) \ K, q₃ x = q₁ x := by
    have s1 : (U₁ ∩ U₂) \ K ⊆ U₁ \ K := fun x hx => ⟨hx.1.1, hx.2⟩
    have s2 : (U₁ ∩ U₂) \ K ⊆ U₂ \ K := fun x hx => ⟨hx.1.2, hx.2⟩
    have key : (∀ x ∈ (U₁ ∩ U₂) \ K, q₂ x = q₁ x) ∨ (∀ x ∈ (U₁ ∩ U₂) \ K, q₂ x = -q₁ x) := by
      haveI : PreconnectedSpace ↥((U₁ ∩ U₂) \ K) := isPreconnected_iff_preconnectedSpace.1 hc
      let S : Set ↥((U₁ ∩ U₂) \ K) := {x | q₂ x = q₁ x}
      have a1 : Continuous fun x : ↥((U₁ ∩ U₂) \ K) => q₁ x := continuousOn_iff_continuous_domRestrict.1 (c1.mono s1)
      have a2 : Continuous fun x : ↥((U₁ ∩ U₂) \ K) => q₂ x := continuousOn_iff_continuous_domRestrict.1 (c2.mono s2)
      have hS : IsClosed S := isClosed_eq a2 a1
      have hSc : Sᶜ = {x : ↥((U₁ ∩ U₂) \ K) | q₂ x = -q₁ x} := by
        ext x
        constructor
        · intro hx
          exact (hu x x.2.2 _ _ (t1 x (s1 x.2)) (t2 x (s2 x.2))).resolve_left hx
        · intro hx hx'
          exact h0 x _ (t1 x (s1 x.2)) (hx'.symm.trans hx)
      have hS' : IsOpen S := by
        rw [← isClosed_compl_iff, hSc]; exact isClosed_eq a2 a1.neg
      rcases isClopen_iff.1 ⟨hS, hS'⟩ with h | h
      · right
        intro x hx
        have : (⟨x, hx⟩ : ↥((U₁ ∩ U₂) \ K)) ∈ Sᶜ := by rw [h]; simp
        rw [hSc] at this; exact this
      · left
        intro x hx
        have : (⟨x, hx⟩ : ↥((U₁ ∩ U₂) \ K)) ∈ S := by rw [h]; trivial
        exact this
    rcases key with h | h
    · exact ⟨q₂, c2, t2, h⟩
    · exact ⟨fun x => -q₂ x, c2.neg, fun x hx => hneg _ _ (t2 x hx), fun x hx => by simp only [h x hx, neg_neg]⟩
  refine ⟨fun x => if x ∈ U₁ then q₁ x else q₃ x, ?_, ?_⟩
  · rintro x ⟨hx | hx, hxK⟩
    · refine ((c1.continuousAt ((o1.sdiff hK).mem_nhds ⟨hx, hxK⟩)).congr ?_).continuousWithinAt
      filter_upwards [o1.mem_nhds hx] with y hy
      simp [hy]
    · refine ((c3.continuousAt ((o2.sdiff hK).mem_nhds ⟨hx, hxK⟩)).congr ?_).continuousWithinAt
      filter_upwards [(o2.sdiff hK).mem_nhds ⟨hx, hxK⟩] with y hy
      by_cases hy1 : y ∈ U₁
      · simp only [hy1, if_true]; exact h3 y ⟨⟨hy1, hy.1⟩, hy.2⟩
      · simp [hy1]
  · rintro x ⟨hx | hx, hxK⟩
    · simp only [hx, if_true]; exact t1 x ⟨hx, hxK⟩
    · by_cases hx1 : x ∈ U₁
      · simp only [hx1, if_true]; exact t1 x ⟨hx1, hxK⟩
      · simp only [hx1, if_false]; exact t3 x ⟨hx, hxK⟩

/-- An injective continuous image of the plane stays connected without finitely many points. -/
lemma conn_image {X E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (hr : 1 < Module.rank ℝ E) {φ : E → X}
    (hφ : Continuous φ) (hi : Injective φ) {K : Set X} (hK : K.Finite) : IsPreconnected (range φ \ K) := by
  have h1 : range φ \ K = φ '' (φ ⁻¹' K)ᶜ := by
    ext y; constructor
    · rintro ⟨⟨x, rfl⟩, h⟩; exact ⟨x, h, rfl⟩
    · rintro ⟨x, h, rfl⟩; exact ⟨⟨x, rfl⟩, h⟩
  rw [h1]
  exact ((hK.preimage hi.injOn).countable.isConnected_compl_of_one_lt_rank hr).isPreconnected.image _ hφ.continuousOn

lemma interval_param {a b : ℝ} (h : a < b) : ∃ φ : ℝ → ℝ, Continuous φ ∧ Injective φ ∧ range φ = Ioo a b := by
  have hp := Real.pi_pos
  refine ⟨fun t => a + (b - a) * (Real.arctan t / Real.pi + 1/2), by fun_prop, ?_, ?_⟩
  · intro s t hst
    have h1 : (b - a) * (Real.arctan s / Real.pi + 1/2) = (b - a) * (Real.arctan t / Real.pi + 1/2) := by
      simpa using hst
    have h2 := mul_left_cancel₀ (sub_pos.2 h).ne' h1
    have h3 : Real.arctan s / Real.pi = Real.arctan t / Real.pi := by linarith
    exact Real.arctan_injective ((div_left_inj' hp.ne').1 h3)
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      have h3 : 0 < Real.arctan t / Real.pi + 1/2 := by
        have : -(1/2) < Real.arctan t / Real.pi := by rw [lt_div_iff₀ hp]; linarith
        linarith
      have h4 : Real.arctan t / Real.pi + 1/2 < 1 := by
        have : Real.arctan t / Real.pi < 1/2 := by rw [div_lt_iff₀ hp]; linarith
        linarith
      constructor <;> simp only <;> nlinarith
    · rintro ⟨h1, h2⟩
      have hba := sub_pos.2 h
      set y := (x - a) / (b - a) with hy
      have y0 : 0 < y := div_pos (by linarith) hba
      have y1 : y < 1 := by rw [hy, div_lt_one hba]; linarith
      refine ⟨Real.tan (Real.pi * (y - 1/2)), ?_⟩
      have h5 : Real.arctan (Real.tan (Real.pi * (y - 1/2))) = Real.pi * (y - 1/2) :=
        Real.arctan_tan (by nlinarith) (by nlinarith)
      simp only
      rw [h5, mul_div_cancel_left₀ _ hp.ne', hy]
      field_simp; ring

lemma box_conn {K : Set (ℝ × ℝ)} (hK : K.Finite) (a b c d : ℝ) :
    IsPreconnected ((Ioo a b ×ˢ Ioo c d) \ K) := by
  by_cases h1 : a < b
  · by_cases h2 : c < d
    · obtain ⟨φ, c1, i1, r1⟩ := interval_param h1
      obtain ⟨ψ, c2, i2, r2⟩ := interval_param h2
      have := conn_image (E := ℝ × ℝ) (by rw [rank_prod']; simp; exact_mod_cast one_lt_two) (φ := Prod.map φ ψ) (c1.prodMap c2)
        (i1.prodMap i2) hK
      rwa [range_prodMap, r1, r2] at this
    · rw [Ioo_eq_empty h2]; simpa using isPreconnected_empty
  · rw [Ioo_eq_empty h1]; simpa using isPreconnected_empty

lemma op3 {f₁ g₁ f₂ g₂ f₃ g₃ : ℝ × ℝ → ℝ} (a₁ : Continuous f₁) (b₁ : Continuous g₁) (a₂ : Continuous f₂)
    (b₂ : Continuous g₂) (a₃ : Continuous f₃) (b₃ : Continuous g₃) :
    IsOpen {p | f₁ p < g₁ p ∧ f₂ p < g₂ p ∧ f₃ p < g₃ p} :=
  (isOpen_lt a₁ b₁).inter ((isOpen_lt a₂ b₂).inter (isOpen_lt a₃ b₃))

lemma op5 {f₁ g₁ f₂ g₂ f₃ g₃ f₄ g₄ f₅ g₅ : ℝ × ℝ → ℝ} (a₁ : Continuous f₁) (b₁ : Continuous g₁)
    (a₂ : Continuous f₂) (b₂ : Continuous g₂) (a₃ : Continuous f₃) (b₃ : Continuous g₃) (a₄ : Continuous f₄)
    (b₄ : Continuous g₄) (a₅ : Continuous f₅) (b₅ : Continuous g₅) :
    IsOpen {p | f₁ p < g₁ p ∧ f₂ p < g₂ p ∧ f₃ p < g₃ p ∧ f₄ p < g₄ p ∧ f₅ p < g₅ p} :=
  (isOpen_lt a₁ b₁).inter ((isOpen_lt a₂ b₂).inter (op3 a₃ b₃ a₄ b₄ a₅ b₅))

/-- Local solutions of a two-valued problem on a square minus finitely many points glue to a global one. -/
theorem glue_sq {K : Set (ℝ × ℝ)} (hK : K.Finite) {T : ℝ × ℝ → V → Prop} (hneg : ∀ x q, T x q → T x (-q))
    (h0 : ∀ x q, T x q → q ≠ -q) (hu : ∀ x ∉ K, ∀ q q', T x q → T x q' → q' = q ∨ q' = -q)
    (hloc : ∀ x ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, Good K T {x}) : Good K T (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  have merge : ∀ (A B U₁ U₂ H₁ H₂ : Set (ℝ × ℝ)) (q₁ q₂ : ℝ × ℝ → V) (a b c d : ℝ), IsOpen U₁ → IsOpen U₂ →
      IsOpen H₁ → IsOpen H₂ → ContinuousOn q₁ (U₁ \ K) → (∀ x ∈ U₁ \ K, T x (q₁ x)) →
      ContinuousOn q₂ (U₂ \ K) → (∀ x ∈ U₂ \ K, T x (q₂ x)) →
      (U₁ ∩ H₁) ∩ (U₂ ∩ H₂) = Ioo a b ×ˢ Ioo c d → A ⊆ (U₁ ∩ H₁) ∪ (U₂ ∩ H₂) → Good K T A := by
    intro A B U₁ U₂ H₁ H₂ q₁ q₂ a b c d o1 o2 o3 o4 c1 t1 c2 t2 hR hA
    obtain ⟨q, hq⟩ := glue2 hK.isClosed hneg h0 hu (o1.inter o3) (o2.inter o4) (by rw [hR]; exact box_conn hK _ _ _ _)
      (c1.mono fun x hx => ⟨hx.1.1, hx.2⟩) (fun x hx => t1 x ⟨hx.1.1, hx.2⟩)
      (c2.mono fun x hx => ⟨hx.1.1, hx.2⟩) (fun x hx => t2 x ⟨hx.1.1, hx.2⟩)
    exact ⟨_, (o1.inter o3).union (o2.inter o4), hA, q, hq⟩
  have row : ∀ y ∈ Icc (0:ℝ) 1, Good K T (Icc (0:ℝ) 1 ×ˢ {y}) := by
    intro y hy
    refine icc_ind (fun s => Good K T (Icc (0:ℝ) s ×ˢ {y})) ?_ ?_
    · simpa using hloc (0, y) ⟨by simp, hy⟩
    · intro S hS
      obtain ⟨U₂, o2, hU2, q₂, c2, t2⟩ := hloc (S, y) ⟨hS, hy⟩
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 o2 (S, y) (hU2 rfl)
      refine ⟨ε, hε, fun t ht u hu htT huT htu hQ => ?_⟩
      obtain ⟨U₁, o1, hU1, q₁, c1, t1⟩ := hQ
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 o1 (t, y) (hU1 ⟨⟨ht.1, le_rfl⟩, rfl⟩)
      rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hεU hδU
      have hm1 : min δ ε ≤ δ := min_le_left _ _
      have hm2 : min δ ε ≤ ε := min_le_right _ _
      have hm0 : 0 < min δ ε := lt_min hδ hε
      rw [abs_lt] at htT huT
      refine merge _ ∅ U₁ U₂ {p | p.1 < t + min δ ε ∧ y - min δ ε < p.2 ∧ p.2 < y + min δ ε}
        {p | t - min δ ε < p.1 ∧ S - ε < p.1 ∧ p.1 < S + ε ∧ y - min δ ε < p.2 ∧ p.2 < y + min δ ε} q₁ q₂
        (max (t - min δ ε) (S - ε)) (min (t + min δ ε) (S + ε)) (y - min δ ε) (y + min δ ε) o1 o2 ?_ ?_ c1 t1 c2 t2 ?_ ?_
      · apply op3 <;> fun_prop
      · apply op5 <;> fun_prop
      · ext ⟨p, r⟩
        simp only [mem_inter_iff, mem_setOf_eq, mem_prod, mem_Ioo, max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨⟨-, h1, h2, h3⟩, -, h4, h5, h6, h7, h8⟩; exact ⟨⟨⟨h4, h5⟩, h1, h6⟩, h2, h3⟩
        · rintro ⟨⟨⟨h4, h5⟩, h1, h6⟩, h2, h3⟩
          refine ⟨⟨hδU ⟨⟨?_, ?_⟩, ?_, ?_⟩, h1, h2, h3⟩, hεU ⟨⟨?_, ?_⟩, ?_, ?_⟩, h4, h5, h6, h2, h3⟩ <;>
            simp only <;> linarith
      · rintro ⟨p, r⟩ ⟨⟨h1, h2⟩, h3⟩
        simp only [mem_singleton_iff] at h1 h2 h3
        subst h3
        by_cases hpt : p ≤ t
        · left; exact ⟨hU1 ⟨⟨h1, hpt⟩, rfl⟩, by simp only [mem_setOf_eq]; refine ⟨?_, ?_, ?_⟩ <;> linarith⟩
        · right
          push Not at hpt
          refine ⟨hεU ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
  refine icc_ind (fun s => Good K T (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) s)) ?_ ?_
  · simpa using row 0 (by simp)
  · intro S hS
    obtain ⟨U₂, o2, hU2, q₂, c2, t2⟩ := row S hS
    obtain ⟨ε, hε, hεU⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open o2 hU2
    refine ⟨ε, hε, fun t ht u hu htT huT htu hQ => ?_⟩
    obtain ⟨U₁, o1, hU1, q₁, c1, t1⟩ := hQ
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open o1 hU1
    have hthick : ∀ (A : Set ℝ) (r η : ℝ), r ∈ A → ∀ p s : ℝ, -η < p → p < 1 + η → r - η < s → s < r + η →
        (p, s) ∈ Metric.thickening η (Icc (0:ℝ) 1 ×ˢ A) := by
      intro A r η hr p s h1 h2 h3 h4
      rw [Metric.mem_thickening_iff]
      refine ⟨(max 0 (min p 1), r), ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, hr⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      refine ⟨?_, by constructor <;> simp only <;> linarith⟩
      simp only
      rcases le_total p 1 with h5 | h5
      · rw [min_eq_left h5]
        rcases le_total 0 p with h6 | h6
        · rw [max_eq_right h6]; constructor <;> linarith
        · rw [max_eq_left h6]; constructor <;> linarith
      · rw [min_eq_right h5, max_eq_right zero_le_one]; constructor <;> linarith
    have hm1 : min δ ε ≤ δ := min_le_left _ _
    have hm2 : min δ ε ≤ ε := min_le_right _ _
    have hm0 : 0 < min δ ε := lt_min hδ hε
    rw [abs_lt] at htT huT
    refine merge _ ∅ U₁ U₂ {p | -min δ ε < p.1 ∧ p.1 < 1 + min δ ε ∧ p.2 < t + min δ ε}
      {p | -min δ ε < p.1 ∧ p.1 < 1 + min δ ε ∧ t - min δ ε < p.2 ∧ S - ε < p.2 ∧ p.2 < S + ε} q₁ q₂
      (-min δ ε) (1 + min δ ε) (max (t - min δ ε) (S - ε)) (min (t + min δ ε) (S + ε)) o1 o2 ?_ ?_ c1 t1 c2 t2 ?_ ?_
    · apply op3 <;> fun_prop
    · apply op5 <;> fun_prop
    · ext ⟨p, r⟩
      simp only [mem_inter_iff, mem_setOf_eq, mem_prod, mem_Ioo, max_lt_iff, lt_min_iff]
      constructor
      · rintro ⟨⟨-, h1, h2, h3⟩, -, h4, h5, h6, h7, h8⟩; exact ⟨⟨h1, h2⟩, ⟨h6, h7⟩, h3, h8⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h6, h7⟩, h3, h8⟩
        refine ⟨⟨hδU (hthick (Icc 0 t) t δ ⟨ht.1, le_rfl⟩ p r ?_ ?_ ?_ ?_), h1, h2, h3⟩,
          hεU (hthick {S} S ε (mem_singleton S) p r ?_ ?_ h7 h8), h1, h2, h6, h7, h8⟩ <;> linarith
    · rintro ⟨p, r⟩ ⟨⟨h1, h2⟩, h3, h4⟩
      simp only at h1 h2 h3 h4
      by_cases hpt : r ≤ t
      · left; exact ⟨hU1 ⟨⟨h1, h2⟩, h3, hpt⟩, by simp only [mem_setOf_eq]; refine ⟨?_, ?_, ?_⟩ <;> linarith⟩
      · right
        push Not at hpt
        refine ⟨hεU (hthick {S} S ε (mem_singleton S) p r ?_ ?_ ?_ ?_), ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
end Surf
end

/-! ### Part: Cpx -/
section
open Set Topology Filter Function
open scoped ComplexConjugate
namespace Surf

/-- Unit complex number in the direction of `z`. -/
noncomputable def dir (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma norm_dir {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  have := norm_ne_zero_iff.2 hz
  simp [dir, this]

lemma dir_mul (z w : ℂ) : dir (z * w) = dir z * dir w := by
  simp only [dir, norm_mul, Complex.ofReal_mul]; ring

lemma dir_cont {z : ℂ} (hz : z ≠ 0) : ContinuousAt dir z := by
  unfold dir
  exact continuousAt_id.div (by fun_prop) (by simpa using hz)

/-- Principal square root on the right half plane. -/
noncomputable def rt (z : ℂ) : ℂ := z ^ (1/2 : ℂ)

lemma rt_sq (z : ℂ) : rt z ^ 2 = z := by
  unfold rt
  rw [← Complex.cpow_nat_mul]
  simp

lemma rt_ne {z : ℂ} (hz : z ≠ 0) : rt z ≠ 0 := fun h => hz (by rw [← rt_sq z, h]; simp)

lemma rt_cont {z : ℂ} (hz : 0 < z.re) : ContinuousAt rt z := by
  unfold rt
  exact (continuousAt_id.cpow continuousAt_const (Or.inl hz))

lemma re_pos_of_norm {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 + w).re := by
  have := (abs_le.1 (Complex.abs_re_le_norm w)).1
  simp; linarith

lemma dir_sq_rt {z : ℂ} (_hz : z ≠ 0) : dir (rt z) ^ 2 = dir z := by
  rw [sq, ← dir_mul, ← sq, rt_sq]

/-- Direction of a real-linear isomorphism of the plane, relative to the identity, has a square root. -/
lemma lin_root {l : ℂ →L[ℝ] ℂ} (hl : Injective l) : ∃ s : ℂ → ℂ, (∀ z ≠ 0, ContinuousAt s z) ∧
    ∀ z ≠ 0, ‖s z‖ = 1 ∧ s z ^ 2 * dir z = dir (l z) := by
  set α : ℂ := (l 1 - Complex.I * l Complex.I) / 2 with hα
  set β : ℂ := (l 1 + Complex.I * l Complex.I) / 2 with hβ
  have hab : ∀ z, l z = α * z + β * conj z := by
    intro z
    have h1 : z = z.re • (1:ℂ) + z.im • Complex.I := by
      simp [Complex.re_add_im]
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    have h2 : conj z = (z.re : ℂ) - z.im * Complex.I := by
      apply Complex.ext <;> simp
    have h3 : z = (z.re : ℂ) + z.im * Complex.I := (Complex.re_add_im z).symm
    rw [h2, hα, hβ]
    conv_rhs => enter [1, 2]; rw [h3]
    simp only [Complex.real_smul]
    linear_combination ((z.im : ℂ) * l Complex.I) * Complex.I_sq
  have hconj : ∀ z : ℂ, z ≠ 0 → conj z = z * (conj z / z) := fun z hz => by field_simp
  have hnc : ∀ z : ℂ, z ≠ 0 → ‖conj z / z‖ = 1 := fun z hz => by
    rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 hz)]
  have hnc' : ∀ z : ℂ, z ≠ 0 → ‖z / conj z‖ = 1 := fun z hz => by
    rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 hz)]
  have hcz : ∀ z : ℂ, z ≠ 0 → conj z ≠ 0 := fun z hz => by simpa using hz
  have hl0 : ∀ z, z ≠ 0 → l z ≠ 0 := fun z hz h => hz (hl (by rw [h, map_zero]))
  rcases lt_trichotomy ‖β‖ ‖α‖ with h | h | h
  · have hα0 : α ≠ 0 := by rintro h0; rw [h0, norm_zero] at h; linarith [norm_nonneg β]
    have hw : ∀ z : ℂ, z ≠ 0 → ‖β / α * (conj z / z)‖ < 1 := fun z hz => by
      rw [norm_mul, hnc z hz, mul_one, norm_div, div_lt_one (norm_pos_iff.2 hα0)]; exact h
    have hw0 : ∀ z : ℂ, z ≠ 0 → 1 + β / α * (conj z / z) ≠ 0 := fun z hz h0 => by
      have := re_pos_of_norm (hw z hz); rw [h0] at this; simp at this
    refine ⟨fun z => dir (rt α) * dir (rt (1 + β / α * (conj z / z))), fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
    · have c1 : ContinuousAt (fun z : ℂ => 1 + β / α * (conj z / z)) z :=
        continuousAt_const.add (continuousAt_const.mul (Complex.continuous_conj.continuousAt.div continuousAt_id hz))
      exact continuousAt_const.mul (ContinuousAt.comp (f := fun z : ℂ => rt (1 + β / α * (conj z / z)))
        (dir_cont (rt_ne (hw0 z hz)))
        (ContinuousAt.comp (f := fun z : ℂ => 1 + β / α * (conj z / z)) (rt_cont (re_pos_of_norm (hw z hz))) c1))
    · rw [norm_mul, norm_dir (rt_ne hα0), norm_dir (rt_ne (hw0 z hz)), one_mul]
    · simp only
      rw [mul_pow, dir_sq_rt hα0, dir_sq_rt (hw0 z hz), ← dir_mul, ← dir_mul, hab]
      congr 1; field_simp
  · exfalso
    by_cases hα0 : α = 0
    · have hβ0 : β = 0 := by rw [hα0, norm_zero] at h; exact norm_eq_zero.1 h
      exact hl0 1 one_ne_zero (by rw [hab, hα0, hβ0]; simp)
    · have hβ0 : β ≠ 0 := by rintro h0; rw [h0, norm_zero] at h; exact hα0 (norm_eq_zero.1 h.symm)
      set w := rt (-(β / α)) with hw
      have hq : -(β / α) ≠ 0 := neg_ne_zero.2 (div_ne_zero hβ0 hα0)
      have hw2 : w ^ 2 = -(β / α) := rt_sq _
      have hwn : ‖w‖ = 1 := by
        have : ‖w‖ ^ 2 = 1 := by
          rw [← norm_pow, hw2, norm_neg, norm_div, h, div_self (norm_ne_zero_iff.2 hα0)]
        nlinarith [norm_nonneg w]
      have hwc : w * conj w = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn]; simp
      refine hl0 w (rt_ne hq) ?_
      rw [hab]
      have h1 : α * w ^ 2 = -β := by rw [hw2]; field_simp
      linear_combination (conj w) * h1 - α * w * hwc
  · have hβ0 : β ≠ 0 := by rintro h0; rw [h0, norm_zero] at h; linarith [norm_nonneg α]
    have hw : ∀ z : ℂ, z ≠ 0 → ‖α / β * (z / conj z)‖ < 1 := fun z hz => by
      rw [norm_mul, hnc' z hz, mul_one, norm_div, div_lt_one (norm_pos_iff.2 hβ0)]; exact h
    have hw0 : ∀ z : ℂ, z ≠ 0 → 1 + α / β * (z / conj z) ≠ 0 := fun z hz h0 => by
      have := re_pos_of_norm (hw z hz); rw [h0] at this; simp at this
    refine ⟨fun z => dir (conj z) * (dir (rt β) * dir (rt (1 + α / β * (z / conj z)))), fun z hz => ?_,
      fun z hz => ⟨?_, ?_⟩⟩
    · have c1 : ContinuousAt (fun z : ℂ => 1 + α / β * (z / conj z)) z :=
        continuousAt_const.add (continuousAt_const.mul
          (continuousAt_id.div Complex.continuous_conj.continuousAt (hcz z hz)))
      have c2 : ContinuousAt (fun z : ℂ => dir (conj z)) z :=
        ContinuousAt.comp (f := fun z : ℂ => conj z) (dir_cont (hcz z hz)) Complex.continuous_conj.continuousAt
      exact c2.mul (continuousAt_const.mul (ContinuousAt.comp (f := fun z : ℂ => rt (1 + α / β * (z / conj z)))
        (dir_cont (rt_ne (hw0 z hz)))
        (ContinuousAt.comp (f := fun z : ℂ => 1 + α / β * (z / conj z)) (rt_cont (re_pos_of_norm (hw z hz))) c1)))
    · rw [norm_mul, norm_mul, norm_dir (hcz z hz), norm_dir (rt_ne hβ0), norm_dir (rt_ne (hw0 z hz))]; norm_num
    · simp only
      have h1 : dir (conj z) * dir z = 1 := by
        rw [← dir_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        unfold dir
        have := norm_ne_zero_iff.2 hz
        simp [this]
      calc _ = (dir (conj z) * dir z) * (dir (conj z) * (dir (rt β) ^ 2 * dir (rt (1 + α / β * (z / conj z))) ^ 2)) := by ring
        _ = dir (conj z * (β * (1 + α / β * (z / conj z)))) := by
          rw [h1, one_mul, dir_sq_rt hβ0, dir_sq_rt (hw0 z hz), ← dir_mul, ← dir_mul]
        _ = dir (l z) := by
          have := hcz z hz
          rw [hab]; congr 1; field_simp; ring
end Surf
end

/-! ### Part: Loc -/
section
open Set Topology Filter Function
open scoped ComplexConjugate Quaternion ContDiff
namespace Surf
noncomputable section

/-- Complex numbers inside the quaternions. -/
def cq (w : ℂ) : ℍ[ℝ] := ⟨w.re, w.im, 0, 0⟩
@[simp] lemma cq_re (w : ℂ) : (cq w).re = w.re := rfl
@[simp] lemma cq_imI (w : ℂ) : (cq w).imI = w.im := rfl
@[simp] lemma cq_imJ (w : ℂ) : (cq w).imJ = 0 := rfl
@[simp] lemma cq_imK (w : ℂ) : (cq w).imK = 0 := rfl

lemma cq_mul (z w : ℂ) : cq (z * w) = cq z * cq w := by ext <;> simp
lemma cq_qI (z : ℂ) : cq z * qI = qI * cq z := by ext <;> simp
lemma qJ_cq (z : ℂ) : qJ * cq z = cq (conj z) * qJ := by ext <;> simp
lemma norm_cq (z : ℂ) : ‖cq z‖ = ‖z‖ := by
  have h : Quaternion.normSq (cq z) = Complex.normSq z := by
    rw [Quaternion.normSq_def', Complex.normSq_apply]; simp; ring
  rw [Quaternion.normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq, ← sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
lemma cq_cont : Continuous cq := by
  have : cq = fun w => w.re • (1 : ℍ[ℝ]) + w.im • qI := by
    funext w; ext <;> simp
  rw [this]; fun_prop

/-- The twisted second unit. -/
def mm (w : ℂ) : ℍ[ℝ] := cq w * qJ
lemma mm_re (w : ℂ) : (mm w).re = 0 := by simp [mm]
lemma mm_imI (w : ℂ) : (mm w).imI = 0 := by simp [mm]
lemma mm_cont : Continuous mm := cq_cont.mul continuous_const
lemma norm_qJ : ‖qJ‖ = 1 := by
  have h1 : Quaternion.normSq qJ = 1 := by rw [Quaternion.normSq_def']; simp
  rw [Quaternion.normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg qJ]
lemma norm_mm {w : ℂ} (hw : ‖w‖ = 1) : ‖mm w‖ = 1 := by rw [mm, norm_mul, norm_cq, hw, norm_qJ, one_mul]
lemma mm_ne {w : ℂ} (hw : ‖w‖ = 1) : mm w ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_mm hw]; norm_num)
lemma mm_sq {w : ℂ} (hw : ‖w‖ = 1) : mm w * mm w = -1 := by
  rw [im_sq (mm_re w), norm_mm hw]; simp
lemma mm_anti (w : ℂ) : qI * mm w = -(mm w * qI) := by ext <;> simp [mm]

def Sol (u n m q : ℍ[ℝ]) : Prop := ‖q‖ = 1 ∧ u * q = q * qI ∧ n * q = q * m

lemma Sol.neg {u n m q : ℍ[ℝ]} (h : Sol u n m q) : Sol u n m (-q) := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨by rw [norm_neg, a], by rw [mul_neg, neg_mul, b], by rw [mul_neg, neg_mul, c]⟩

lemma Sol.ne {u n m q : ℍ[ℝ]} (h : Sol u n m q) : q ≠ -q := by
  intro h1
  have h2 : (2:ℝ) • q = 0 := by rw [two_smul]; nth_rw 2 [h1]; simp
  have h3 : q = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have := h.1
  simp [h3] at this

/-- Imaginary unit anticommuting pairs. -/
def Pair (u n : ℍ[ℝ]) : Prop := u.re = 0 ∧ n.re = 0 ∧ ‖u‖ = 1 ∧ ‖n‖ = 1 ∧ u * n = -(n * u)

lemma Pair.sqs {u n : ℍ[ℝ]} (h : Pair u n) : u * u = -1 ∧ n * n = -1 := by
  obtain ⟨a, b, c, d, -⟩ := h
  exact ⟨by rw [im_sq a, c]; simp, by rw [im_sq b, d]; simp⟩

lemma sol_prj {u n : ℍ[ℝ]} (h : Pair u n) {w : ℂ} (hw : ‖w‖ = 1) {p : ℍ[ℝ]} (hp : prj u n (mm w) p ≠ 0) :
    Sol u n (mm w) (‖prj u n (mm w) p‖⁻¹ • prj u n (mm w) p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
  · rw [mul_smul_comm, smul_mul_assoc, prj_left h.sqs.1 (mm_anti w)]
  · rw [mul_smul_comm, smul_mul_assoc, prj_right h.sqs.2 h.2.2.2.2 (mm_sq hw)]

lemma sol_unique {u n : ℍ[ℝ]} (h : Pair u n) {w : ℂ} (hw : ‖w‖ = 1) {q q' : ℍ[ℝ]}
    (a : Sol u n (mm w) q) (b : Sol u n (mm w) q') : q' = q ∨ q' = -q :=
  twin (mm_re w) (mm_imI w) (mm_ne hw) h.1 h.2.1 a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2

/-- Product of the directions to the points of `K`. -/
def PP (K : Finset ℂ) (x : ℂ) : ℂ := ∏ k ∈ K, dir (x - k)

lemma PP_norm {K : Finset ℂ} {x : ℂ} (hx : x ∉ K) : ‖PP K x‖ = 1 := by
  unfold PP
  rw [norm_prod]
  exact Finset.prod_eq_one fun k hk => norm_dir (sub_ne_zero.2 (by rintro rfl; exact hx hk))

lemma PP_cont {K : Finset ℂ} {x : ℂ} (hx : x ∉ K) : ContinuousAt (PP K) x := by
  unfold PP
  refine tendsto_finsetProd K fun k hk => ?_
  exact ContinuousAt.comp (f := fun x => x - k) (dir_cont (sub_ne_zero.2 (by rintro rfl; exact hx hk)))
    (by fun_prop)

structure Fld (K : Finset ℂ) (u v : ℂ → ℍ[ℝ]) (Ω : Set ℂ) : Prop where
  op : IsOpen Ω
  su : ContDiffOn ℝ ∞ u Ω
  sv : ContDiffOn ℝ ∞ v Ω
  re_u : ∀ x ∈ Ω, (u x).re = 0
  norm_u : ∀ x ∈ Ω, ‖u x‖ = 1
  re_v : ∀ x ∈ Ω, (v x).re = 0
  anti : ∀ x ∈ Ω, u x * v x = -(v x * u x)
  zero : ∀ x ∈ Ω, v x = 0 ↔ x ∈ K
  sub : ∀ k ∈ K, k ∈ Ω
  der : ∀ k ∈ K, Injective (fderiv ℝ v k)

def nn (v : ℂ → ℍ[ℝ]) (x : ℂ) : ℍ[ℝ] := ‖v x‖⁻¹ • v x

def TT (K : Finset ℂ) (u v : ℂ → ℍ[ℝ]) (x : ℂ) (q : ℍ[ℝ]) : Prop := Sol (u x) (nn v x) (mm (PP K x)) q

variable {K : Finset ℂ} {u v : ℂ → ℍ[ℝ]} {Ω : Set ℂ}

lemma Fld.pair (h : Fld K u v Ω) {x : ℂ} (hx : x ∈ Ω) (hxK : x ∉ K) : Pair (u x) (nn v x) := by
  have hv : v x ≠ 0 := fun h0 => hxK ((h.zero x hx).1 h0)
  refine ⟨h.re_u x hx, by simp [nn, h.re_v x hx], h.norm_u x hx, ?_, ?_⟩
  · rw [nn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  · rw [nn, mul_smul_comm, smul_mul_assoc, h.anti x hx, smul_neg]

lemma Fld.cu (h : Fld K u v Ω) {x : ℂ} (hx : x ∈ Ω) : ContinuousAt u x := h.su.continuousOn.continuousAt (h.op.mem_nhds hx)
lemma Fld.cv (h : Fld K u v Ω) {x : ℂ} (hx : x ∈ Ω) : ContinuousAt v x := h.sv.continuousOn.continuousAt (h.op.mem_nhds hx)
lemma Fld.cn (h : Fld K u v Ω) {x : ℂ} (hx : x ∈ Ω) (hxK : x ∉ K) : ContinuousAt (nn v) x := by
  have hv : v x ≠ 0 := fun h0 => hxK ((h.zero x hx).1 h0)
  exact ((h.cv hx).norm.inv₀ (norm_ne_zero_iff.2 hv)).smul (h.cv hx)

lemma prj_cont {X : Type*} [TopologicalSpace X] {a b c d : X → ℍ[ℝ]} {x : X} (ha : ContinuousAt a x)
    (hb : ContinuousAt b x) (hc : ContinuousAt c x) (hd : ContinuousAt d x) :
    ContinuousAt (fun x => prj (a x) (b x) (c x) (d x)) x := by
  unfold prj
  exact ((hd.sub ((ha.mul hd).mul continuousAt_const)).sub ((hb.mul hd).mul hc)).sub
    (((ha.mul hb).mul hd).mul (continuousAt_const.mul hc))

/-- Solutions obtained by projecting a nonvanishing field. -/
lemma Fld.good (h : Fld K u v Ω) {U : Set ℂ} (hU : IsOpen U) (hUΩ : U ⊆ Ω) {p : ℂ → ℍ[ℝ]}
    (hp : ∀ x ∈ U \ K, ContinuousAt p x) (hne : ∀ x ∈ U \ K, prj (u x) (nn v x) (mm (PP K x)) (p x) ≠ 0)
    {x : ℂ} (hx : x ∈ U) : Good (K : Set ℂ) (TT K u v) {x} := by
  refine ⟨U, hU, by simpa using hx, fun x => ‖prj (u x) (nn v x) (mm (PP K x)) (p x)‖⁻¹ •
    prj (u x) (nn v x) (mm (PP K x)) (p x), ?_, ?_⟩
  · intro y hy
    have hy' : y ∉ K := fun h => hy.2 h
    have c1 := prj_cont (h.cu (hUΩ hy.1)) (h.cn (hUΩ hy.1) hy') (mm_cont.continuousAt.comp (PP_cont hy')) (hp y hy)
    exact ((c1.norm.inv₀ (norm_ne_zero_iff.2 (hne y hy))).smul c1).continuousWithinAt
  · intro y hy
    have hy' : y ∉ K := fun h => hy.2 h
    exact sol_prj (h.pair (hUΩ hy.1) hy') (PP_norm hy') (hne y hy)

lemma Fld.good_reg (h : Fld K u v Ω) {x : ℂ} (hx : x ∈ Ω) (hxK : x ∉ K) : Good (K : Set ℂ) (TT K u v) {x} := by
  obtain ⟨p, hp⟩ := prj_ne (u x) (nn v x) (mm_re (PP K x)) (mm_imI (PP K x))
  have c1 := prj_cont (h.cu hx) (h.cn hx hxK) (mm_cont.continuousAt.comp (PP_cont hxK)) (continuousAt_const (y := p))
  have e1 := (c1.eventually_ne hp).and (h.op.mem_nhds hx)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 e1
  exact h.good hUo (fun y hy => (hU y hy).2) (p := fun _ => p) (fun _ _ => continuousAt_const)
    (fun y hy => (hU y hy.1).1) hxU

lemma norm_dir_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : V} (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have hb' := norm_pos_iff.2 hb
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, inv_zero, smul_zero, zero_sub, norm_neg, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ hb'.ne', mul_div_assoc, div_self hb'.ne']; norm_num
  have ha' := norm_pos_iff.2 ha
  have e1 : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by module
  have e2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ ≤ ‖a - b‖ / ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos ha' hb'), div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos ha' hb') hb']
    have := abs_norm_sub_norm_le b a
    rw [norm_sub_rev] at this
    nlinarith [mul_pos ha' hb']
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm]
  calc _ ≤ ‖b‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖b‖ := by gcongr
    _ = _ := by ring

lemma Fld.good_sing (h : Fld K u v Ω) {k : ℂ} (hk : k ∈ K) : Good (K : Set ℂ) (TT K u v) {k} := by
  have hkΩ := h.sub k hk
  have hvk : v k = 0 := (h.zero k hkΩ).2 hk
  set D := fderiv ℝ v k with hD
  have hdv : HasFDerivAt v D k := ((h.sv.contDiffAt (h.op.mem_nhds hkΩ)).differentiableAt (by simp)).hasFDerivAt
  have hdu : HasFDerivAt u (fderiv ℝ u k) k :=
    ((h.su.contDiffAt (h.op.mem_nhds hkΩ)).differentiableAt (by simp)).hasFDerivAt
  have hDi : Injective D := h.der k hk
  -- the derivative takes imaginary values orthogonal to `u k`
  have hDre : ∀ z, (D z).re = 0 := by
    let R : ℍ[ℝ] →ₗ[ℝ] ℝ := { toFun := fun q => q.re, map_add' := fun a b => by simp, map_smul' := fun a b => by simp }
    let R' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap R
    have h1 : HasFDerivAt (fun x => R' (v x)) (R'.comp D) k := R'.hasFDerivAt.comp k hdv
    have h2 : (fun x => R' (v x)) =ᶠ[𝓝 k] fun _ => 0 := by
      filter_upwards [h.op.mem_nhds hkΩ] with x hx using h.re_v x hx
    have h3 := h1.unique ((hasFDerivAt_const (0:ℝ) k).congr_of_eventuallyEq h2)
    intro z
    exact congrArg (fun L : ℂ →L[ℝ] ℝ => L z) h3
  have hDa : ∀ z, u k * D z = -(D z * u k) := by
    have h1 := (hdu.mul' hdv).add (hdv.mul' hdu)
    have h2 : (fun x => u x * v x + v x * u x) =ᶠ[𝓝 k] fun _ => 0 := by
      filter_upwards [h.op.mem_nhds hkΩ] with x hx
      rw [h.anti x hx]; simp
    have h3 := h1.unique ((hasFDerivAt_const (0:ℍ[ℝ]) k).congr_of_eventuallyEq h2)
    intro z
    have h4 := congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L z) h3
    simp [hvk] at h4
    exact eq_neg_of_add_eq_zero_left h4
  have hDne : ∀ z ≠ 0, D z ≠ 0 := fun z hz h0 => hz (hDi (by rw [h0, map_zero]))
  have hpair : ∀ z ≠ 0, Pair (u k) (‖D z‖⁻¹ • D z) := fun z hz => by
    refine ⟨h.re_u k hkΩ, by simp [hDre], h.norm_u k hkΩ, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hDne z hz))]
    · rw [mul_smul_comm, smul_mul_assoc, hDa, smul_neg]
  -- a unit quaternion taking `i` to `u k`
  obtain ⟨q₀, hq0, hq1⟩ : ∃ q₀ : ℍ[ℝ], ‖q₀‖ = 1 ∧ u k * q₀ = q₀ * qI := by
    obtain ⟨p, hp⟩ := prj_ne (u k) (‖D 1‖⁻¹ • D 1) (mm_re 1) (mm_imI 1)
    have := sol_prj (hpair 1 one_ne_zero) (w := 1) (by simp) hp
    exact ⟨_, this.1, this.2.1⟩
  have hqs : q₀ * star q₀ = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq0]; simp
  have hqs' : star q₀ * q₀ = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq0]; simp
  have hq2 : star q₀ * u k = qI * star q₀ := by
    calc star q₀ * u k = star q₀ * (u k * q₀) * star q₀ := by rw [mul_assoc, mul_assoc, hqs, mul_one]
      _ = qI * star q₀ := by rw [hq1, ← mul_assoc, hqs', one_mul]
  -- the derivative in the frame of `q₀`
  let Dq : ℂ → ℍ[ℝ] := fun z => star q₀ * D z * q₀
  have hDq1 : ∀ z, qI * Dq z = -(Dq z * qI) := fun z => by
    simp only [Dq]
    calc qI * (star q₀ * D z * q₀) = (qI * star q₀) * D z * q₀ := by noncomm_ring
      _ = star q₀ * (u k * D z) * q₀ := by rw [← hq2]; noncomm_ring
      _ = -(star q₀ * D z * (u k * q₀)) := by rw [hDa]; noncomm_ring
      _ = _ := by rw [hq1]; noncomm_ring
  have hDq2 : ∀ z, (Dq z).re = 0 ∧ (Dq z).imI = 0 := fun z => by
    have h1 := congrArg QuaternionAlgebra.re (hDq1 z)
    have h2 := congrArg QuaternionAlgebra.imI (hDq1 z)
    simp at h1 h2
    constructor <;> linarith
  let l₀ : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ⟨(Dq z).imJ, (Dq z).imK⟩
      map_add' := fun a b => by
        have : Dq (a + b) = Dq a + Dq b := by simp only [Dq, map_add]; noncomm_ring
        rw [this]; apply Complex.ext <;> simp
      map_smul' := fun c a => by
        have : Dq (c • a) = c • Dq a := by simp only [Dq, map_smul, mul_smul_comm, smul_mul_assoc]
        rw [this]; apply Complex.ext <;> simp }
  let l : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap l₀
  have hl : ∀ z, Dq z = cq (l z) * qJ := fun z => by
    have h1 : l z = ⟨(Dq z).imJ, (Dq z).imK⟩ := rfl
    rw [h1]
    ext <;> simp [(hDq2 z).1, (hDq2 z).2]
  have hDl : ∀ z, D z * q₀ = q₀ * (cq (l z) * qJ) := fun z => by
    rw [← hl]; simp only [Dq]
    rw [← mul_assoc, ← mul_assoc, hqs, one_mul]
  have hnl : ∀ z, ‖D z‖ = ‖l z‖ := fun z => by
    have := congrArg norm (hDl z)
    rwa [norm_mul, norm_mul, norm_mul, hq0, norm_cq, norm_qJ, mul_one, one_mul, mul_one] at this
  have hli : Injective l := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    exact hDne z hz0 (norm_eq_zero.1 (by rw [hnl, hz, norm_zero]))
  obtain ⟨s, hs, hs'⟩ := lin_root hli
  -- the remaining factors of `PP`
  let K' := K.erase k
  have hkK' : k ∉ K' := Finset.notMem_erase k K
  have hPP : ∀ x, PP K x = PP K' x * dir (x - k) := fun x => by
    unfold PP; rw [Finset.prod_erase_mul K _ hk]
  set ζ := PP K' k with hζ
  have hζn : ‖ζ‖ = 1 := PP_norm hkK'
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζn]; norm_num)
  let r : ℂ → ℂ := fun x => dir (rt ζ) * dir (rt (PP K' x / ζ))
  have hc' : ContinuousAt (fun x => PP K' x / ζ) k := (PP_cont hkK').div_const ζ
  have ev1 : ∀ᶠ x in 𝓝 k, 0 < (PP K' x / ζ).re := by
    have : ContinuousAt (fun x => (PP K' x / ζ).re) k := Complex.continuous_re.continuousAt.comp hc'
    exact continuousAt_const.eventually_lt this (by rw [← hζ, div_self hζ0]; simp)
  let y : ℂ → ℂ := fun x => s (x - k) * conj (r x)
  let n' : ℂ → ℍ[ℝ] := fun x => ‖D (x - k)‖⁻¹ • D (x - k)
  -- closeness of the two frames
  obtain ⟨c, hc, hcD⟩ : ∃ c > 0, ∀ z, c * ‖z‖ ≤ ‖D z‖ := by
    obtain ⟨C, hC0, hC⟩ := D.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hDi)
    refine ⟨(C : ℝ)⁻¹, by positivity, fun z => ?_⟩
    have := hC.le_mul_dist z 0
    simp only [map_zero, dist_zero_right] at this
    rw [inv_mul_le_iff₀ (by exact_mod_cast hC0)]; exact this
  have ev2 : ∀ᶠ x in 𝓝 k, ‖v x - D (x - k)‖ ≤ c / 4 * ‖x - k‖ := by
    have := (hdv.isLittleO.def (show 0 < c / 4 by positivity))
    filter_upwards [this] with x hx
    simpa [hvk] using hx
  have ev3 : ∀ᶠ x in 𝓝 k, ‖u x - u k‖ < 1 := by
    have := ((h.cu hkΩ).sub (continuousAt_const (y := u k))).norm
    exact this.eventually_lt continuousAt_const (by simp)
  have ev4 : ∀ᶠ x in 𝓝 k, x ∉ K' := K'.finite_toSet.isClosed.isOpen_compl.mem_nhds hkK'
  obtain ⟨U, hU, hUo, hkU⟩ := eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and (ev4.and (h.op.mem_nhds hkΩ)))))
  have hUK : ∀ x ∈ U \ (K : Set ℂ), x - k ≠ 0 := by
    rintro x ⟨-, hx⟩ h0; exact hx (by rw [sub_eq_zero.1 h0]; exact hk)
  have hr : ∀ x ∈ U, ‖r x‖ = 1 ∧ r x ^ 2 = PP K' x ∧ ContinuousAt r x := by
    intro x hx
    obtain ⟨h1, -, -, h4, -⟩ := hU x hx
    have h5 : PP K' x / ζ ≠ 0 := by intro h0; rw [h0] at h1; simp at h1
    have h6 : PP K' x ≠ 0 := by rintro h0; rw [h0, zero_div] at h5; exact h5 rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [r]; rw [norm_mul, norm_dir (rt_ne hζ0), norm_dir (rt_ne h5), one_mul]
    · simp only [r]
      rw [mul_pow, dir_sq_rt hζ0, dir_sq_rt h5, ← dir_mul, mul_div_cancel₀ _ hζ0]
      unfold dir; rw [PP_norm h4]; simp
    · refine continuousAt_const.mul (ContinuousAt.comp (f := fun x => rt (PP K' x / ζ)) (dir_cont (rt_ne h5))
        (ContinuousAt.comp (f := fun x => PP K' x / ζ) (rt_cont h1) ((PP_cont h4).div_const ζ)))
  refine h.good hUo (fun x hx => (hU x hx).2.2.2.2) (p := fun x => q₀ * cq (y x)) ?_ ?_ hkU
  · intro x hx
    have h1 := hUK x hx
    have c1 : ContinuousAt (fun x => s (x - k)) x :=
      ContinuousAt.comp (f := fun x => x - k) (hs _ h1) (by fun_prop)
    exact continuousAt_const.mul (cq_cont.continuousAt.comp
      (c1.mul (Complex.continuous_conj.continuousAt.comp (hr x hx.1).2.2)))
  · intro x hx
    have hxK : x ∉ K := fun h0 => hx.2 h0
    have h1 := hUK x hx
    obtain ⟨-, h2, h3, -, h5⟩ := hU x hx.1
    obtain ⟨r1, r2, -⟩ := hr x hx.1
    obtain ⟨s1, s2⟩ := hs' _ h1
    have hy1 : ‖y x‖ = 1 := by simp only [y]; rw [norm_mul, s1, RCLike.norm_conj, r1, one_mul]
    have hrc : r x * conj (r x) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, r1]; simp
    have hyc : y x * conj (y x) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hy1]; simp
    have hkey : dir (l (x - k)) * conj (y x) = y x * PP K x := by
      have e1 : y x ^ 2 * PP K x = dir (l (x - k)) := by
        rw [hPP, ← r2, ← s2]; simp only [y]
        linear_combination (s (x - k) ^ 2 * dir (x - k) * (r x * conj (r x) + 1)) * hrc
      rw [← e1]; linear_combination (y x * PP K x) * hyc
    refine prj_near (u' := u k) (n' := n' x) (by rw [norm_mul, hq0, norm_cq, hy1, one_mul]) (norm_mm (PP_norm hxK))
      (mm_sq (PP_norm hxK)) (mm_anti _) (h.pair h5 hxK).2.2.2.1 (h.norm_u k hkΩ) ?_ ?_ h3 ?_
    · rw [← mul_assoc, hq1, mul_assoc, ← cq_qI, mul_assoc]
    · have e2 : n' x * q₀ = q₀ * (cq (dir (l (x - k))) * qJ) := by
        simp only [n']
        rw [smul_mul_assoc, hDl, hnl, ← mul_smul_comm, ← smul_mul_assoc]
        congr 2
        ext <;> simp [dir, Complex.div_re, Complex.div_im, Complex.normSq_ofReal] <;> field_simp
      rw [← mul_assoc, e2]
      calc q₀ * (cq (dir (l (x - k))) * qJ) * cq (y x) = q₀ * (cq (dir (l (x - k))) * (qJ * cq (y x))) := by
            simp only [mul_assoc]
        _ = q₀ * (cq (dir (l (x - k)) * conj (y x)) * qJ) := by rw [qJ_cq, cq_mul]; simp only [mul_assoc]
        _ = _ := by rw [hkey, cq_mul, mm]; simp only [mul_assoc]
    · have h6 := hDne _ h1
      have h7 := norm_pos_iff.2 h6
      refine (norm_dir_sub (a := v x) h6).trans_lt ?_
      rw [div_lt_one h7]
      have h8 := hcD (x - k)
      have h9 := norm_pos_iff.2 h1
      nlinarith [mul_pos hc h9]
end
end Surf
end

/-! ### Part: Ann -/
section
open Set Topology Filter Function
open scoped ComplexConjugate Quaternion ContDiff
namespace Surf
noncomputable section
variable {K : Finset ℂ} {u v : ℂ → ℍ[ℝ]}

/-- Square root of `PP K` outside the unit disc when `K` is even. -/
lemma PP_root (hK : Even K.card) (hK1 : ∀ k ∈ K, ‖k‖ < 1) : ∃ W : ℂ → ℂ, ∀ x, 1 < ‖x‖ →
    ContinuousAt W x ∧ ‖W x‖ = 1 ∧ W x ^ 2 = PP K x := by
  obtain ⟨m, hm⟩ := hK
  refine ⟨fun x => dir x ^ m * ∏ k ∈ K, dir (rt (1 + -(k / x))), fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
  have h1 : ∀ k ∈ K, ‖-(k / x)‖ < 1 := fun k hk => by
    rw [norm_neg, norm_div, div_lt_one (by linarith)]; linarith [hK1 k hk]
  have h2 : ∀ k ∈ K, 1 + -(k / x) ≠ 0 := fun k hk h0 => by
    have := re_pos_of_norm (h1 k hk); rw [h0] at this; simp at this
  refine ⟨?_, ?_, ?_⟩
  · refine ((dir_cont hx0).pow m).mul (tendsto_finsetProd K fun k hk => ?_)
    have c1 : ContinuousAt (fun x : ℂ => 1 + -(k / x)) x :=
      continuousAt_const.add (continuousAt_const.div continuousAt_id hx0).neg
    exact ContinuousAt.comp (f := fun x : ℂ => rt (1 + -(k / x))) (dir_cont (rt_ne (h2 k hk)))
      (ContinuousAt.comp (f := fun x : ℂ => 1 + -(k / x)) (rt_cont (re_pos_of_norm (h1 k hk))) c1)
  · rw [norm_mul, norm_pow, norm_dir hx0, one_pow, one_mul, norm_prod]
    exact Finset.prod_eq_one fun k hk => norm_dir (rt_ne (h2 k hk))
  · rw [mul_pow, ← pow_mul, ← Finset.prod_pow, mul_two, ← hm, PP, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [dir_sq_rt (h2 k hk), ← dir_mul]
    congr 1; field_simp; ring

/-- The frame lifts on a neighbourhood of the annulus. -/
lemma annulus_lift (h : Fld K u v (Metric.ball 0 3)) (hK : Even K.card) (hK1 : ∀ k ∈ K, ‖k‖ < 1) :
    ∃ q : ℂ → ℍ[ℝ], ∀ x, 1 < ‖x‖ → ‖x‖ < 2 → ContinuousAt q x ∧ Sol (u x) (nn v x) (mm 1) (q x) := by
  let σ : ℝ × ℝ → ℂ := fun p => ((-2 + 4 * p.1 : ℝ) : ℂ) + ((-2 + 4 * p.2 : ℝ) : ℂ) * Complex.I
  let σ' : ℂ → ℝ × ℝ := fun z => ((z.re + 2) / 4, (z.im + 2) / 4)
  have hσ : Continuous σ := by fun_prop
  have hσ' : Continuous σ' := (((Complex.continuous_re.add continuous_const).div_const 4)).prodMk
    ((Complex.continuous_im.add continuous_const).div_const 4)
  have e1 : ∀ z, σ (σ' z) = z := fun z => by
    apply Complex.ext <;> simp [σ, σ'] <;> ring
  have e2 : ∀ p, σ' (σ p) = p := fun p => by
    refine Prod.ext ?_ ?_ <;> simp [σ, σ']
  have hσi : Injective σ := LeftInverse.injective e2
  have hKf : (σ ⁻¹' (K : Set ℂ)).Finite := K.finite_toSet.preimage hσi.injOn
  have hKc : IsClosed (K : Set ℂ) := K.finite_toSet.isClosed
  have hin : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, σ p ∈ Metric.ball (0:ℂ) 3 := by
    rintro ⟨a, b⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    simp only at h1 h2 h3 h4
    rw [mem_ball_zero_iff]
    have h5 : ‖σ (a, b)‖ ^ 2 < 3 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [σ]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h5
  let T : ℝ × ℝ → ℍ[ℝ] → Prop := fun p q => σ p ∈ Metric.ball (0:ℂ) 3 ∧ TT K u v (σ p) q
  have hg := glue_sq (V := ℍ[ℝ]) hKf (T := T) (fun p q hq => ⟨hq.1, hq.2.neg⟩) (fun p q hq => hq.2.ne)
    (fun p hp q q' hq hq' => sol_unique (h.pair hq.1 hp) (PP_norm hp) hq.2 hq'.2) (by
      intro p hp
      have h1 : Good (K : Set ℂ) (TT K u v) {σ p} := by
        by_cases hpK : σ p ∈ K
        · exact h.good_sing hpK
        · exact h.good_reg (hin p hp) hpK
      obtain ⟨U, hU, hpU, q, hq, hqT⟩ := h1
      refine ⟨σ ⁻¹' U ∩ σ ⁻¹' Metric.ball (0:ℂ) 3, (hU.preimage hσ).inter (Metric.isOpen_ball.preimage hσ), ?_,
        q ∘ σ, hq.comp hσ.continuousOn fun x hx => ⟨hx.1.1, hx.2⟩, fun x hx => ⟨hx.1.2, hqT _ ⟨hx.1.1, hx.2⟩⟩⟩
      rw [singleton_subset_iff]; exact ⟨hpU rfl, hin p hp⟩)
  obtain ⟨U, hU, hsU, q₀, hq₀, hqT⟩ := hg
  obtain ⟨W, hW⟩ := PP_root hK hK1
  refine ⟨fun x => q₀ (σ' x) * cq (W x), fun x hx1 hx2 => ?_⟩
  obtain ⟨w1, w2, w3⟩ := hW x hx1
  have hxK : x ∉ K := fun hk => by linarith [hK1 x hk]
  have hxU : σ' x ∈ U \ (σ ⁻¹' (K : Set ℂ)) := by
    refine ⟨hsU ?_, by rw [mem_preimage, e1]; exact hxK⟩
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm x).trans_lt hx2)
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm x).trans_lt hx2)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [σ'] <;> linarith
  constructor
  · have c1 : ContinuousAt q₀ (σ' x) :=
      hq₀.continuousAt ((hU.sdiff (hKc.preimage hσ)).mem_nhds hxU)
    exact (ContinuousAt.comp (f := σ') c1 hσ'.continuousAt).mul (cq_cont.continuousAt.comp w1)
  · obtain ⟨a, b, c⟩ := (hqT _ hxU).2
    rw [e1] at b c
    refine ⟨by rw [norm_mul, a, norm_cq, w2, one_mul], ?_, ?_⟩
    · rw [← mul_assoc, b, mul_assoc, ← cq_qI, mul_assoc]
    · have hwc : W x * conj (W x) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, w2]; simp
      have e3 : PP K x * conj (W x) = W x := by rw [← w3]; linear_combination W x * hwc
      calc nn v x * (q₀ (σ' x) * cq (W x)) = q₀ (σ' x) * (cq (PP K x) * (qJ * cq (W x))) := by
            rw [← mul_assoc, c, mm]; simp only [mul_assoc]
        _ = q₀ (σ' x) * (cq (PP K x * conj (W x)) * qJ) := by rw [qJ_cq, cq_mul]; simp only [mul_assoc]
        _ = _ := by
          rw [e3, mm]
          have : cq 1 = 1 := by ext <;> simp
          rw [this, one_mul, mul_assoc]

lemma prj_smooth {a b c d : ℂ → ℍ[ℝ]} {x : ℂ} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x)
    (hc : ContDiffAt ℝ ∞ c x) (hd : ContDiffAt ℝ ∞ d x) :
    ContDiffAt ℝ ∞ (fun x => prj (a x) (b x) (c x) (d x)) x := by
  unfold prj
  exact ((hd.sub ((ha.mul hd).mul contDiffAt_const)).sub ((hb.mul hd).mul hc)).sub
    (((ha.mul hb).mul hd).mul (contDiffAt_const.mul hc))

/-- Continuous lifts of smooth frames are smooth. -/
lemma lift_smooth {Ω A : Set ℂ} (h : Fld K u v Ω) (hA : IsOpen A) (hAΩ : A ⊆ Ω) (hAK : ∀ x ∈ A, x ∉ K)
    {q : ℂ → ℍ[ℝ]} (hq : ∀ x ∈ A, ContinuousAt q x ∧ Sol (u x) (nn v x) (mm 1) (q x)) :
    ∀ x ∈ A, ContDiffAt ℝ ∞ q x := by
  intro x hx
  have hxΩ := hAΩ hx
  have hv : v x ≠ 0 := fun h0 => hAK x hx ((h.zero x hxΩ).1 h0)
  have su : ContDiffAt ℝ ∞ u x := h.su.contDiffAt (h.op.mem_nhds hxΩ)
  have sv : ContDiffAt ℝ ∞ v x := h.sv.contDiffAt (h.op.mem_nhds hxΩ)
  have sn : ContDiffAt ℝ ∞ (nn v) x := ((sv.norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul sv
  obtain ⟨p, hp⟩ := prj_ne (u x) (nn v x) (mm_re 1) (mm_imI 1)
  have s1 := prj_smooth su sn (contDiffAt_const (c := mm 1)) (contDiffAt_const (c := p))
  let r : ℂ → ℍ[ℝ] := fun y => ‖prj (u y) (nn v y) (mm 1) p‖⁻¹ • prj (u y) (nn v y) (mm 1) p
  have sr : ContDiffAt ℝ ∞ r x := ((s1.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul s1
  have hr : ∀ᶠ y in 𝓝 x, y ∈ A ∧ Sol (u y) (nn v y) (mm 1) (r y) := by
    filter_upwards [hA.mem_nhds hx, s1.continuousAt.eventually_ne hp] with y h1 h2
    exact ⟨h1, sol_prj (h.pair (hAΩ h1) (hAK y h1)) (by simp) h2⟩
  have huniq : ∀ᶠ y in 𝓝 x, q y = r y ∨ q y = -r y := by
    filter_upwards [hr] with y hy
    exact sol_unique (h.pair (hAΩ hy.1) (hAK y hy.1)) (by simp) hy.2 (hq y hy.1).2
  have key : ∀ r' : ℂ → ℍ[ℝ], ContDiffAt ℝ ∞ r' x → q x = r' x →
      (∀ᶠ y in 𝓝 x, ‖r' y‖ = 1 ∧ (q y = r' y ∨ q y = -r' y)) → ContDiffAt ℝ ∞ q x := by
    intro r' s' h1 h2
    have h3 : ∀ᶠ y in 𝓝 x, ‖q y - r' y‖ < 1 := by
      have := ((hq x hx).1.sub s'.continuousAt).norm
      exact this.eventually_lt continuousAt_const (by simp [h1])
    refine s'.congr_of_eventuallyEq ?_
    filter_upwards [h2, h3] with y h4 h5
    rcases h4.2 with h6 | h6
    · exact h6
    · exfalso
      have : q y - r' y = (-2:ℝ) • r' y := by rw [h6]; module
      rw [this, norm_smul, h4.1] at h5
      norm_num at h5
  rcases huniq.self_of_nhds with h1 | h1
  · refine key r sr h1 ?_
    filter_upwards [hr, huniq] with y h2 h3 using ⟨h2.2.1, h3⟩
  · refine key (fun y => -r y) sr.neg h1 ?_
    filter_upwards [hr, huniq] with y h2 h3
    exact ⟨by rw [norm_neg]; exact h2.2.1, by rw [neg_neg]; exact h3.symm⟩

/-- A smooth family of lines over a planar set misses a direction. -/
lemma miss {A : Set ℂ} {q : ℂ → ℍ[ℝ]} (hq : ∀ x ∈ A, ContDiffAt ℝ ∞ q x) :
    ∃ c : ℍ[ℝ], ∀ x ∈ A, ∀ t : ℝ, t • q x ≠ c := by
  have h1 : ∀ p ∈ A ×ˢ (univ : Set ℝ), ∃ C : NNReal, ∃ t ∈ 𝓝[A ×ˢ univ] p,
      LipschitzOnWith C (fun p : ℂ × ℝ => p.2 • q p.1) t := fun p hp => by
    have h2 : ContDiffAt ℝ 1 (fun p : ℂ × ℝ => p.2 • q p.1) p :=
      contDiffAt_snd.smul (ContDiffAt.comp p ((hq p.1 hp.1).of_le (by simp)) contDiffAt_fst)
    obtain ⟨C, t, ht, hC⟩ := h2.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  have h2 : dimH ((fun p : ℂ × ℝ => p.2 • q p.1) '' (A ×ˢ univ)) < Module.finrank ℝ ℍ[ℝ] := by
    refine (dimH_image_le_of_locally_lipschitzOn h1).trans_lt ((dimH_mono (subset_univ _)).trans_lt ?_)
    rw [Real.dimH_univ_eq_finrank, Quaternion.finrank_eq_four, Module.finrank_prod, Complex.finrank_real_complex,
      Module.finrank_self]
    norm_num
  obtain ⟨c, hc⟩ := (dense_compl_of_dimH_lt_finrank h2).nonempty
  exact ⟨c, fun x hx t h => hc ⟨(x, t), ⟨hx, trivial⟩, h⟩⟩

lemma indep {Q : ℍ[ℝ]} (hQ : Q ≠ 0) {s t : ℝ} (h : s • (Q * qI * star Q) + t • (Q * qJ * star Q) = 0) :
    s = 0 ∧ t = 0 := by
  have h1 : Q * (s • qI + t • qJ) * star Q = 0 := by
    rw [← h]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have h2 : s • qI + t • qJ = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (mul_eq_zero.1 h2).resolve_left hQ
    · exact absurd (star_eq_zero.1 h2) hQ
  have h3 := congrArg QuaternionAlgebra.imI h2
  have h4 := congrArg QuaternionAlgebra.imJ h2
  simp at h3 h4
  exact ⟨h3, h4⟩

/-- Conjugation as a continuous real-linear map. -/
def starC : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := star, map_add' := star_add, map_smul' := fun c a => by ext <;> simp }

lemma conj_re (Q : ℍ[ℝ]) {p : ℍ[ℝ]} (hp : p.re = 0) : (Q * p * star Q).re = 0 := by
  simp [hp]; ring

/-- An even number of cross-caps in a disc can be removed by a change inside the disc. -/
theorem core (h : Fld K u v (Metric.ball 0 3)) (hK : Even K.card) (hK1 : ∀ k ∈ K, ‖k‖ < 1) {α β : ℂ → ℝ}
    (hα : ContDiffOn ℝ ∞ α (Metric.ball 0 3)) (hβ : ContDiffOn ℝ ∞ β (Metric.ball 0 3))
    (hα0 : ∀ x ∈ Metric.ball (0:ℂ) 3, 0 < α x) :
    ∃ a b : ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ a (Metric.ball 0 2) ∧ ContDiffOn ℝ ∞ b (Metric.ball 0 2) ∧
      (∀ x ∈ Metric.ball (0:ℂ) 2, (a x).re = 0 ∧ (b x).re = 0 ∧ ∀ s t : ℝ, s • a x + t • b x = 0 → s = 0 ∧ t = 0) ∧
      ∀ x ∈ Metric.ball (0:ℂ) 2, 7/4 < ‖x‖ → a x = α x • u x ∧ b x = β x • u x + v x := by
  obtain ⟨q, hq⟩ := annulus_lift h hK hK1
  let A : Set ℂ := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAΩ : A ⊆ Metric.ball 0 3 := fun x hx => by rw [mem_ball_zero_iff]; linarith [hx.2]
  have hAK : ∀ x ∈ A, x ∉ K := fun x hx hk => by linarith [hK1 x hk, hx.1]
  have sq := lift_smooth h hA hAΩ hAK fun x hx => hq x hx.1 hx.2
  obtain ⟨c, hc⟩ := miss sq
  let φ : ContDiffBump (0:ℂ) := ⟨5/4, 7/4, by norm_num, by norm_num⟩
  let χ : ℂ → ℝ := fun x => 1 - φ x
  have sχ : ContDiff ℝ ∞ χ := contDiff_const.sub φ.contDiff
  have χ0 : ∀ x, ‖x‖ < 5/4 → χ x = 0 := fun x hx => by
    simp only [χ]; rw [φ.one_of_mem_closedBall (by simpa using hx.le)]; ring
  have χ1 : ∀ x, 7/4 < ‖x‖ → χ x = 1 := fun x hx => by
    simp only [χ]; rw [φ.zero_of_le_dist (by simpa using hx.le)]; ring
  have χn : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨sub_nonneg.2 φ.le_one, by simp only [χ]; linarith [φ.nonneg (x := x)]⟩
  let Q : ℂ → ℍ[ℝ] := fun x => χ x • q x + (1 - χ x) • c
  let P : ℂ → ℝ := fun x => χ x * α x + (1 - χ x)
  let R : ℂ → ℝ := fun x => χ x * ‖v x‖ + (1 - χ x)
  let S : ℂ → ℝ := fun x => χ x * β x
  have hc0 : c ≠ 0 := by
    intro h0
    exact hc (3/2) ⟨by norm_num, by norm_num⟩ 0 (by rw [h0, zero_smul])
  have hQ0 : ∀ x ∈ Metric.ball (0:ℂ) 2, Q x ≠ 0 := by
    intro x hx h0
    rw [mem_ball_zero_iff] at hx
    by_cases h1 : ‖x‖ < 5/4
    · simp only [Q, χ0 x h1] at h0
      simp at h0; exact hc0 h0
    · have hxA : x ∈ A := ⟨by linarith, hx⟩
      by_cases h2 : 1 - χ x = 0
      · simp only [Q, h2, zero_smul, add_zero] at h0
        have h3 : χ x = 1 := by linarith
        rw [h3, one_smul] at h0
        have := (hq x hxA.1 hxA.2).2.1
        rw [h0, norm_zero] at this; norm_num at this
      · refine hc x hxA (-((1 - χ x)⁻¹ * χ x)) ?_
        have h3 : (1 - χ x) • c = -(χ x • q x) := eq_neg_of_add_eq_zero_right h0
        calc _ = (1 - χ x)⁻¹ • (-(χ x • q x)) := by module
          _ = c := by rw [← h3, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hP : ∀ x ∈ Metric.ball (0:ℂ) 2, 0 < P x := by
    intro x hx
    have h1 := hα0 x (Metric.ball_subset_ball (by norm_num) hx)
    obtain ⟨h2, h3⟩ := χn x
    rcases h2.eq_or_lt with h4 | h4
    · simp only [P, ← h4]; norm_num
    · simp only [P]; nlinarith [mul_pos h4 h1]
  have hR : ∀ x ∈ Metric.ball (0:ℂ) 2, 0 < R x := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    by_cases h1 : ‖x‖ < 5/4
    · simp only [R, χ0 x h1]; norm_num
    · have hxA : x ∈ A := ⟨by linarith, hx⟩
      have h1 : 0 < ‖v x‖ := norm_pos_iff.2 fun h0 => hAK x hxA ((h.zero x (hAΩ hxA)).1 h0)
      obtain ⟨h2, h3⟩ := χn x
      rcases h2.eq_or_lt with h4 | h4
      · simp only [R, ← h4]; norm_num
      · simp only [R]; nlinarith [mul_pos h4 h1]
  have hsm : ∀ x ∈ Metric.ball (0:ℂ) 2, ContDiffAt ℝ ∞ Q x ∧ ContDiffAt ℝ ∞ P x ∧ ContDiffAt ℝ ∞ R x ∧
      ContDiffAt ℝ ∞ S x := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    by_cases h1 : ‖x‖ < 5/4
    · have h2 : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with y hy using χ0 y hy
      refine ⟨(contDiffAt_const (c := c)).congr_of_eventuallyEq ?_, (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_,
        (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_, (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_⟩ <;>
      · filter_upwards [h2] with y hy
        simp [Q, P, R, S, hy]
    · have hxA : x ∈ A := ⟨by linarith, hx⟩
      have hO := Metric.isOpen_ball.mem_nhds (hAΩ hxA)
      have h3 : v x ≠ 0 := fun h0 => hAK x hxA ((h.zero x (hAΩ hxA)).1 h0)
      have sc : ContDiffAt ℝ ∞ χ x := sχ.contDiffAt
      have sc' : ContDiffAt ℝ ∞ (fun x => 1 - χ x) x := contDiffAt_const.sub sc
      exact ⟨(sc.smul (sq x hxA)).add (sc'.smul contDiffAt_const), (sc.mul (hα.contDiffAt hO)).add sc',
        (sc.mul ((h.sv.contDiffAt hO).norm ℝ h3)).add sc', sc.mul (hβ.contDiffAt hO)⟩
  have sst : ∀ x, ContDiffAt ℝ ∞ Q x → ContDiffAt ℝ ∞ (fun x => star (Q x)) x := fun x hx =>
    starC.contDiff.contDiffAt.comp x hx
  refine ⟨fun x => P x • (Q x * qI * star (Q x)), fun x => S x • (Q x * qI * star (Q x)) + R x • (Q x * qJ * star (Q x)),
    fun x hx => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_, fun s t hst => ?_⟩, fun x hx hx' => ?_⟩
  · obtain ⟨s1, s2, s3, s4⟩ := hsm x hx
    exact (s2.smul ((s1.mul contDiffAt_const).mul (sst x s1))).contDiffWithinAt
  · obtain ⟨s1, s2, s3, s4⟩ := hsm x hx
    exact ((s4.smul ((s1.mul contDiffAt_const).mul (sst x s1))).add
      (s3.smul ((s1.mul contDiffAt_const).mul (sst x s1)))).contDiffWithinAt
  · rw [Quaternion.re_smul, conj_re _ qI_re, smul_zero]
  · rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, conj_re _ qI_re, conj_re _ qJ_re]; simp
  · have h1 : (s * P x + t * S x) • (Q x * qI * star (Q x)) + (t * R x) • (Q x * qJ * star (Q x)) = 0 := by
      rw [← hst]; module
    obtain ⟨h2, h3⟩ := indep (hQ0 x hx) h1
    have ht : t = 0 := (mul_eq_zero.1 h3).resolve_right (hR x hx).ne'
    rw [ht, zero_mul, add_zero] at h2
    exact ⟨(mul_eq_zero.1 h2).resolve_right (hP x hx).ne', ht⟩
  · rw [mem_ball_zero_iff] at hx
    obtain ⟨-, a1, a2, a3⟩ := hq x (by linarith) hx
    have hqs : q x * star (q x) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, a1]; simp
    have hv : v x ≠ 0 := fun h0 => by
      have := hK1 x ((h.zero x (by rw [mem_ball_zero_iff]; linarith)).1 h0); linarith
    have hm1 : mm 1 = qJ := by
      have : cq 1 = 1 := by ext <;> simp
      rw [mm, this, one_mul]
    have hc1 := χ1 x hx'
    have b1 : Q x = q x := by simp [Q, hc1]
    have b2 : q x * qI * star (q x) = u x := by rw [← a2, mul_assoc, hqs, mul_one]
    have b3 : q x * qJ * star (q x) = nn v x := by rw [← hm1, ← a3, mul_assoc, hqs, mul_one]
    simp only [b1, b2, b3, P, R, S, hc1, nn]
    refine ⟨by simp, ?_⟩
    rw [smul_smul]
    simp [norm_ne_zero_iff.2 hv]
end
end Surf
end

/-! ### Part: Mov -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff
namespace Surf

/-- A small bump translation of the plane. -/
lemma nudge (a : E 2) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : E 2, ‖w‖ < δ → ∃ h : E 2 ≃ₜ E 2,
    ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm ∧ h a = a + w ∧ ∀ y ∉ Metric.ball a ε, h y = y := by
  let χ : ContDiffBump a := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC⟩ := (hχ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    χ.hasCompactSupport (by simp)
  refine ⟨1 / (2 * (C + 1)), by positivity, fun w hw => ?_⟩
  let f : E 2 → E 2 := fun y => y + χ y • w
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (hχ.smul contDiff_const)
  have hCw : (C : ℝ) * ‖w‖ ≤ 1/2 := by
    rw [lt_div_iff₀ (by positivity)] at hw
    nlinarith [norm_nonneg w, C.coe_nonneg]
  have hl : ∀ x y, ‖χ x • w - χ y • w‖ ≤ 1/2 * ‖x - y‖ := by
    intro x y
    rw [← sub_smul, norm_smul]
    have h1 := hC.norm_sub_le x y
    calc ‖χ x - χ y‖ * ‖w‖ ≤ (C * ‖x - y‖) * ‖w‖ := by gcongr
      _ = (C * ‖w‖) * ‖x - y‖ := by ring
      _ ≤ 1/2 * ‖x - y‖ := by gcongr
  have happ : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ (E 2) : E 2 ≃L[ℝ] E 2) : E 2 →L[ℝ] E 2)
      univ (1/2) := by
    intro x _ y _
    have : f x - f y - (x - y) = χ x • w - χ y • w := by simp only [f]; abel
    simpa [this] using hl x y
  have hc : Subsingleton (E 2) ∨ (1/2 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ (E 2)).symm : E 2 →L[ℝ] E 2)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ (E 2)).symm : E 2 →L[ℝ] E 2)‖₊ = 1 := by
      have : ((ContinuousLinearEquiv.refl ℝ (E 2)).symm : E 2 →L[ℝ] E 2) = ContinuousLinearMap.id ℝ (E 2) := rfl
      rw [this]; exact nnnorm_one
    rw [this, inv_one]; exact NNReal.half_lt_self one_ne_zero
  let h := happ.toHomeomorph f hc
  have hh : ∀ y, h y = f y := fun y => rfl
  have hd : ∀ y, ∃ L : E 2 ≃L[ℝ] E 2, HasFDerivAt h (L : E 2 →L[ℝ] E 2) y := by
    intro y
    have h1 : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by simp) y).hasFDerivAt
    have h2 : Injective (fderiv ℝ f y) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h3 : HasFDerivAt (fun y => χ y • w) (fderiv ℝ f y - ContinuousLinearMap.id ℝ (E 2)) y := by
        have := h1.sub (hasFDerivAt_id y)
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        simp [f]
      have h4 : ‖fderiv ℝ f y - ContinuousLinearMap.id ℝ (E 2)‖ ≤ (1/2 : NNReal) := by
        refine h3.le_of_lipschitz (LipschitzWith.of_dist_le_mul fun a b => ?_)
        rw [dist_eq_norm, dist_eq_norm]; simpa using hl a b
      have h5 := ContinuousLinearMap.le_of_opNorm_le _ h4 v
      simp [hv] at h5
      have : ‖v‖ ≤ 0 := by linarith
      exact norm_le_zero_iff.1 this
    have h3 : Surjective (fderiv ℝ f y) :=
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ f y).toLinearMap)).1 h2
    refine ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f y) (LinearMap.ker_eq_bot.2 h2) (LinearMap.range_eq_top.2 h3), ?_⟩
    rw [ContinuousLinearEquiv.coe_ofBijective]; exact h1
  choose L hL using hd
  refine ⟨h, hf, h.contDiff_symm hL hf, ?_, ?_⟩
  · rw [hh]; simp only [f]; rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul]
  · intro y hy
    rw [hh]; simp only [f]
    have : χ y = 0 := χ.zero_of_le_dist (by simpa using hy)
    rw [this, zero_smul, add_zero]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E 2) M]
  [IsManifold 𝓘(ℝ, E 2) ∞ M]

open Classical in
/-- Transplant a map of the plane supported in a chart ball. -/
noncomputable def trs (x : M) (a : E 2) (ε : ℝ) (h : E 2 → E 2) (m : M) : M :=
  if m ∈ par x '' Metric.closedBall a ε then par x (h (extChartAt 𝓘(ℝ, E 2) x m)) else m

lemma trs_par {x : M} {a : E 2} {ε : ℝ} {h : E 2 → E 2} (hU : Metric.closedBall a ε ⊆ dom x)
    (hh : ∀ y ∉ Metric.ball a ε, h y = y) {y : E 2} (hy : y ∈ dom x) :
    trs x a ε h (par x y) = par x (h y) := by
  have e1 : extChartAt 𝓘(ℝ, E 2) x (par x y) = y := (extChartAt 𝓘(ℝ, E 2) x).right_inv hy
  unfold trs
  split_ifs with h1
  · rw [e1]
  · have : y ∉ Metric.ball a ε := fun h2 => h1 ⟨y, Metric.ball_subset_closedBall h2, rfl⟩
    rw [hh y this]

lemma trs_smooth {x : M} {a : E 2} {ε : ℝ} {h : E 2 → E 2} (hU : Metric.closedBall a ε ⊆ dom x)
    (hh : ∀ y ∉ Metric.ball a ε, h y = y) (hs : ContDiff ℝ ∞ h) (hm : ∀ y ∈ dom x, h y ∈ dom x) :
    ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (trs x a ε h) := by
  intro m
  by_cases h1 : m ∈ (extChartAt 𝓘(ℝ, E 2) x).source
  · have h2 : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (fun m => par x (h (extChartAt 𝓘(ℝ, E 2) x m))) m := by
      have c1 : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (extChartAt 𝓘(ℝ, E 2) x) m :=
        contMDiffAt_extChartAt' (by rwa [extChartAt_source] at h1)
      have c2 := (hs.contMDiff (x := extChartAt 𝓘(ℝ, E 2) x m)).comp m c1
      have c3 := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E 2)) (n := ∞) x).contMDiffAt
        ((dom_open x).mem_nhds (hm _ ((extChartAt 𝓘(ℝ, E 2) x).map_source h1)))
      exact c3.comp m c2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E 2)) x).mem_nhds h1] with z hz
    have e1 : par x (extChartAt 𝓘(ℝ, E 2) x z) = z := (extChartAt 𝓘(ℝ, E 2) x).left_inv hz
    conv_lhs => rw [← e1]
    exact trs_par hU hh ((extChartAt 𝓘(ℝ, E 2) x).map_source hz)
  · have hc : IsCompact (par x '' Metric.closedBall a ε) :=
      (isCompact_closedBall a ε).image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hU)
    have h2 : m ∉ par x '' Metric.closedBall a ε := by
      rintro ⟨y, hy, rfl⟩; exact h1 ((extChartAt 𝓘(ℝ, E 2) x).map_target (hU hy))
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h2] with z hz
    exact if_neg hz

/-- Diffeomorphisms fixing `K` relate `y` and `z`. -/
def Rel (K : Set M) (y z : M) : Prop :=
  ∃ ψ : M ≃ₘ⟮𝓘(ℝ, E 2), 𝓘(ℝ, E 2)⟯ M, (∀ k ∈ K, ψ k = k) ∧ ψ y = z

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E 2) ∞ M] in
lemma Rel.trans {K : Set M} {x y z : M} (h1 : Rel K x y) (h2 : Rel K y z) : Rel K x z := by
  obtain ⟨ψ, a, b⟩ := h1
  obtain ⟨φ, c, d⟩ := h2
  exact ⟨ψ.trans φ, fun k hk => by simp [a k hk, c k hk], by simp [b, d]⟩

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E 2) ∞ M] in
lemma Rel.symm {K : Set M} {x y : M} (h1 : Rel K x y) : Rel K y x := by
  obtain ⟨ψ, a, b⟩ := h1
  refine ⟨ψ.symm, fun k hk => ?_, ?_⟩
  · conv_lhs => rw [← a k hk]
    exact ψ.symm_apply_apply k
  · rw [← b]; exact ψ.symm_apply_apply x

lemma rel_local {K : Set M} (hK : K.Finite) {p : M} (hp : p ∉ K) : ∀ᶠ z in 𝓝 p, Rel K p z := by
  let χ := extChartAt 𝓘(ℝ, E 2) p
  have hps : p ∈ χ.source := mem_extChartAt_source p
  have ha : χ p ∈ dom p := χ.map_source hps
  have hpa : par p (χ p) = p := χ.left_inv hps
  have h1 : dom p ∩ par p ⁻¹' Kᶜ ∈ 𝓝 (χ p) :=
    ((continuousOn_extChartAt_symm p).isOpen_inter_preimage (dom_open p) hK.isClosed.isOpen_compl).mem_nhds
      ⟨ha, by change par p (χ p) ∈ Kᶜ; rw [hpa]; exact hp⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  have hU : Metric.closedBall (χ p) ε ⊆ dom p := fun y hy => (hεU hy).1
  obtain ⟨δ, hδ, hδ'⟩ := nudge (χ p) hε
  have h2 : ∀ᶠ z in 𝓝 p, z ∈ χ.source ∧ ‖χ z - χ p‖ < δ := by
    have c1 : ContinuousAt χ p := continuousAt_extChartAt p
    have := (c1.sub (continuousAt_const (y := χ p))).norm
    have z1 : ∀ᶠ z in 𝓝 p, z ∈ χ.source := (isOpen_extChartAt_source p).mem_nhds hps
    exact z1.and (this.eventually_lt continuousAt_const (by simpa using hδ))
  filter_upwards [h2] with z hz
  obtain ⟨h, hs, hs', hha, hh⟩ := hδ' _ hz.2
  have hh' : ∀ y ∉ Metric.ball (χ p) ε, h.symm y = y := fun y hy => by
    conv_lhs => rw [← hh y hy]
    exact h.symm_apply_apply y
  have hm : ∀ h : E 2 ≃ₜ E 2, (∀ y ∉ Metric.ball (χ p) ε, h y = y) → ∀ y ∈ dom p, h y ∈ dom p := by
    intro h hh y hy
    by_cases h3 : h y ∈ Metric.ball (χ p) ε
    · exact hU (Metric.ball_subset_closedBall h3)
    · have := h.injective (hh _ h3); rwa [this]
  have inv : ∀ h : E 2 ≃ₜ E 2, (∀ y ∉ Metric.ball (χ p) ε, h y = y) → (∀ y ∉ Metric.ball (χ p) ε, h.symm y = y) →
      ∀ m, trs p (χ p) ε h.symm (trs p (χ p) ε h m) = m := by
    intro h hh hh' m
    by_cases h3 : m ∈ par p '' Metric.closedBall (χ p) ε
    · obtain ⟨y, hy, rfl⟩ := h3
      rw [trs_par hU hh (hU hy), trs_par hU hh' (hm h hh y (hU hy)), h.symm_apply_apply]
    · simp only [trs, h3, if_false]
  refine ⟨{ toFun := trs p (χ p) ε h
            invFun := trs p (χ p) ε h.symm
            left_inv := inv h hh hh'
            right_inv := inv h.symm hh' hh
            contMDiff_toFun := trs_smooth hU hh hs (hm h hh)
            contMDiff_invFun := trs_smooth hU hh' hs' (hm h.symm hh') }, ?_, ?_⟩
  · intro k hk
    have : k ∉ par p '' Metric.closedBall (χ p) ε := by
      rintro ⟨y, hy, rfl⟩; exact (hεU hy).2 hk
    change trs p (χ p) ε h k = k
    simp only [trs, this, if_false]
  · change trs p (χ p) ε h p = z
    have h4 := trs_par hU hh ha
    rw [hpa, hha, add_sub_cancel] at h4
    rw [h4]; exact χ.left_inv hz.1

lemma exists_off {K : Set M} (hK : K.Finite) {x : M} {V : Set M} (hV : V ∈ 𝓝 x) : ∃ y ∈ V, y ∉ K := by
  let χ := extChartAt 𝓘(ℝ, E 2) x
  have hx : x ∈ χ.source := mem_extChartAt_source x
  have hc : ContinuousAt (par x) (χ x) := continuousAt_extChartAt_symm x
  have e1 : par x (χ x) = x := χ.left_inv hx
  have h1 : par x ⁻¹' V ∩ dom x ∈ 𝓝 (χ x) :=
    inter_mem (hc.preimage_mem_nhds (by rw [e1]; exact hV)) ((dom_open x).mem_nhds (χ.map_source hx))
  have h2 : (par x '' (par x ⁻¹' V ∩ dom x)).Infinite :=
    (infinite_of_mem_nhds _ h1).image (χ.symm.injOn.mono inter_subset_right)
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := h2.exists_notMem_finite hK
  exact ⟨_, hz.1, hy⟩

lemma conn_nhds {K : Set M} (hK : K.Finite) (x : M) : ∃ V ∈ 𝓝 x, IsPreconnected (V \ K) := by
  let χ := extChartAt 𝓘(ℝ, E 2) x
  have hx : x ∈ χ.source := mem_extChartAt_source x
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (dom_open x) (χ x) (χ.map_source hx)
  let β : E 2 → E 2 := fun v => χ x + r • ((Homeomorph.unitBall v : Metric.ball (0 : E 2) 1) : E 2)
  have hβ : Continuous β := by fun_prop
  have hβi : Injective β := by
    intro u v h
    have h1 := smul_right_injective _ hr.ne' (add_left_cancel h)
    exact Homeomorph.unitBall.injective (Subtype.ext h1)
  have hβr : range β = Metric.ball (χ x) r := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      have h1 : ‖((Homeomorph.unitBall v : Metric.ball (0 : E 2) 1) : E 2)‖ < 1 := by
        exact mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
      rw [mem_ball_iff_norm]
      simp only [β, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    · intro hy
      rw [mem_ball_iff_norm] at hy
      have h1 : r⁻¹ • (y - χ x) ∈ Metric.ball (0 : E 2) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_lt_iff₀ hr]
        simpa using hy
      refine ⟨Homeomorph.unitBall.symm ⟨_, h1⟩, ?_⟩
      simp only [β, Homeomorph.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hβU : ∀ v, β v ∈ dom x := fun v => hrU (by rw [← hβr]; exact ⟨v, rfl⟩)
  have h1 := conn_image (E := E 2) (by rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]; simp) (φ := par x ∘ β)
    ((continuousOn_extChartAt_symm x).comp_continuous hβ hβU)
    (fun u v h => hβi (χ.symm.injOn (hβU u) (hβU v) h)) hK
  refine ⟨range (par x ∘ β), ?_, h1⟩
  have h2 : χ.source ∩ χ ⁻¹' Metric.ball (χ x) r ∈ 𝓝 x :=
    ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) Metric.isOpen_ball).mem_nhds
      ⟨hx, Metric.mem_ball_self hr⟩
  refine mem_of_superset h2 ?_
  rintro y ⟨hy1, hy2⟩
  rw [mem_preimage, ← hβr] at hy2
  obtain ⟨v, hv⟩ := hy2
  exact ⟨v, by rw [comp_apply, hv]; exact χ.left_inv hy1⟩

lemma rel_all [ConnectedSpace M] {K : Set M} (hK : K.Finite) {y z : M} (hy : y ∉ K) (hz : z ∉ K) :
    Rel K y z := by
  let P : M → M → Prop := fun x x' => ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x', ∀ u ∈ V, u ∉ K → ∀ w ∈ W, w ∉ K → Rel K u w
  have hP : P y z := by
    refine PreconnectedSpace.induction₂' P ?_ ⟨?_⟩ y z
    · intro x
      obtain ⟨V, hV, hVc⟩ := conn_nhds hK x
      have hr : ∀ u ∈ V, u ∉ K → ∀ w ∈ V, w ∉ K → Rel K u w := by
        intro u hu hu' w hw hw'
        refine hVc.induction₂' (Rel K) ?_ (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) ⟨hu, hu'⟩ ⟨hw, hw'⟩
        intro v hv
        filter_upwards [mem_nhdsWithin_of_mem_nhds (rel_local hK hv.2)] with a ha using ⟨ha, ha.symm⟩
      filter_upwards [eventually_mem_nhds_iff.2 hV] with x' hx'
      exact ⟨⟨V, hV, V, hx', hr⟩, ⟨V, hx', V, hV, hr⟩⟩
    · rintro a b c ⟨V, hV, W, hW, h1⟩ ⟨V', hV', W', hW', h2⟩
      obtain ⟨m, hm, hmK⟩ := exists_off hK (inter_mem hW hV')
      exact ⟨V, hV, W', hW', fun u hu hu' w hw hw' => (h1 u hu hu' m hm.1 hmK).trans (h2 m hm.2 hmK w hw hw')⟩
  obtain ⟨V, hV, W, hW, h⟩ := hP
  exact h y (mem_of_mem_nhds hV) hy z (mem_of_mem_nhds hW) hz

/-- A diffeomorphism moves any finite set into a given nonempty open set. -/
theorem move [ConnectedSpace M] {K : Set M} (hK : K.Finite) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ ψ : M ≃ₘ⟮𝓘(ℝ, E 2), 𝓘(ℝ, E 2)⟯ M, ∀ k ∈ K, ψ k ∈ U := by
  induction K, hK using Set.Finite.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, by simp⟩
  | @insert a S ha hS ih =>
    obtain ⟨ψ, hψ⟩ := ih
    have hf : (ψ '' S).Finite := hS.image _
    have h1 : ψ a ∉ ψ '' S := by
      rintro ⟨b, hb, hab⟩; exact ha (ψ.injective hab ▸ hb)
    obtain ⟨u, hu⟩ := hne
    obtain ⟨z, hz, hz'⟩ := exists_off hf (hU.mem_nhds hu)
    obtain ⟨φ, h2, h3⟩ := rel_all hf h1 hz'
    refine ⟨ψ.trans φ, ?_⟩
    rintro k (rfl | hk)
    · change φ (ψ k) ∈ U; rw [h3]; exact hz
    · change φ (ψ k) ∈ U; rw [h2 _ ⟨k, hk, rfl⟩]; exact hψ k hk
end Surf
end

/-! ### Part: Cor -/
section
open Set Topology Filter Function
open scoped Quaternion ContDiff RealInnerProductSpace
namespace Surf
noncomputable section

def em₀ (w : E 3) : ℍ[ℝ] := ⟨0, w 0, w 1, w 2⟩
@[simp] lemma em₀_re (w : E 3) : (em₀ w).re = 0 := rfl
@[simp] lemma em₀_imI (w : E 3) : (em₀ w).imI = w 0 := rfl
@[simp] lemma em₀_imJ (w : E 3) : (em₀ w).imJ = w 1 := rfl
@[simp] lemma em₀_imK (w : E 3) : (em₀ w).imK = w 2 := rfl

/-- Three-space as imaginary quaternions. -/
def em : E 3 →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := em₀
    map_add' := fun a b => by ext <;> simp
    map_smul' := fun c a => by ext <;> simp }
def prr : ℍ[ℝ] →L[ℝ] E 3 := LinearMap.toContinuousLinearMap
  { toFun := fun q => !₂[q.imI, q.imJ, q.imK]
    map_add' := fun a b => by ext i; fin_cases i <;> simp
    map_smul' := fun c a => by ext i; fin_cases i <;> simp }
lemma em_re (w : E 3) : (em w).re = 0 := rfl
lemma prr_em (w : E 3) : prr (em w) = w := by
  ext i; fin_cases i <;> rfl
lemma prr_inj {q : ℍ[ℝ]} (h : q.re = 0) (h0 : prr q = 0) : q = 0 := by
  have h1 := congrArg (fun w : E 3 => w 0) h0
  have h2 := congrArg (fun w : E 3 => w 1) h0
  have h3 := congrArg (fun w : E 3 => w 2) h0
  simp [prr] at h1 h2 h3
  ext <;> simp [h, h1, h2, h3]
lemma em_inj : Injective em := LeftInverse.injective prr_em

lemma nice_ne_zero {g : E 2 → E 3} {k : E 2} (hn : Nice g k) : fderiv ℝ g k ≠ 0 := by
  intro h0
  have hv : EuclideanSpace.single (0 : Fin 2) (1:ℝ) ≠ 0 := by simp
  have hs := hn _ hv (by rw [h0]; rfl)
  have : Surjective ((fderiv ℝ (fderiv ℝ g) k).flip (EuclideanSpace.single (0 : Fin 2) (1:ℝ))) := by
    intro z
    obtain ⟨p, hp⟩ := hs z
    exact ⟨p.1, by simpa [h0] using hp⟩
  have := LinearMap.finrank_le_finrank_of_surjective
    (f := ((fderiv ℝ (fderiv ℝ g) k).flip (EuclideanSpace.single (0 : Fin 2) (1:ℝ))).toLinearMap) this
  simp at this

/-- At a cross-cap the second derivative along the kernel is transverse to the image. -/
lemma nice_ker {g : E 2 → E 3} {k w₀ p₁ p₂ : E 2} (hn : Nice g k) (hw : w₀ ≠ 0) (h0 : fderiv ℝ g k w₀ = 0)
    (h : fderiv ℝ (fderiv ℝ g) k p₁ w₀ + fderiv ℝ g k p₂ = 0) : p₁ = 0 := by
  let L : (E 2 × E 2) →ₗ[ℝ] E 3 := (((fderiv ℝ (fderiv ℝ g) k).flip w₀).comp (.fst ℝ (E 2) (E 2)) +
    (fderiv ℝ g k).comp (.snd ℝ (E 2) (E 2))).toLinearMap
  have hL : ∀ p, L p = fderiv ℝ (fderiv ℝ g) k p.1 w₀ + fderiv ℝ g k p.2 := fun p => rfl
  have hs : Surjective L := hn w₀ hw h0
  have hr : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h1
    simp at h1; omega
  have m1 : ((0, w₀) : E 2 × E 2) ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, hL]; simp [h0]
  have m2 : ((p₁, p₂) : E 2 × E 2) ∈ LinearMap.ker L := by rw [LinearMap.mem_ker, hL]; exact h
  have hne : (⟨(0, w₀), m1⟩ : LinearMap.ker L) ≠ 0 := fun h1 => hw (congrArg (fun q : LinearMap.ker L => q.1.2) h1)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hr hne (⟨(p₁, p₂), m2⟩ : LinearMap.ker L)
  have := congrArg (fun q : LinearMap.ker L => q.1.1) hc
  simpa using this.symm

theorem cap_remove {g : E 2 → E 3} {D : Set (E 2)} (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) {a₀ : E 2} {ρ : ℝ}
    (hρ : 0 < ρ) (hρD : Metric.ball a₀ (3 * ρ) ⊆ D) {S : Set (E 2)} (hSf : S.Finite) (hSe : Even S.ncard)
    (hS : ∀ y ∈ Metric.ball a₀ (3 * ρ), y ∈ S ↔ ¬ Injective (fderiv ℝ g y)) (hSρ : S ⊆ Metric.ball a₀ ρ)
    (hn : ∀ y ∈ S, Nice g y) :
    ∃ G : E 2 → E 2 →L[ℝ] E 3, ContDiffOn ℝ ∞ G (Metric.ball a₀ (2 * ρ)) ∧
      ∀ y ∈ Metric.ball a₀ (2 * ρ), Injective (G y) ∧ (7/4 * ρ < ‖y - a₀‖ → G y = fderiv ℝ g y) := by
  classical
  let ι : ℂ ≃ₗᵢ[ℝ] E 2 := Complex.orthonormalBasisOneI.repr
  let γ : ℂ → E 2 := fun z => a₀ + ρ • ι z
  let δ : E 2 → ℂ := fun y => ι.symm (ρ⁻¹ • (y - a₀))
  have hδγ : ∀ z, δ (γ z) = z := fun z => by
    simp only [δ, γ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, LinearIsometryEquiv.symm_apply_apply]
  have hγδ : ∀ y, γ (δ y) = y := fun y => by
    simp only [δ, γ, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
  have hγn : ∀ z, ‖γ z - a₀‖ = ρ * ‖z‖ := fun z => by
    simp only [γ, add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos hρ]
  have hγb : ∀ z r, z ∈ Metric.ball (0:ℂ) r ↔ γ z ∈ Metric.ball a₀ (r * ρ) := fun z r => by
    rw [mem_ball_zero_iff, mem_ball_iff_norm, hγn, mul_comm r ρ]; exact (mul_lt_mul_iff_right₀ hρ).symm
  have sγ : ContDiff ℝ ∞ γ := contDiff_const.add (ι.contDiff.const_smul ρ)
  have sδ : ContDiff ℝ ∞ δ := ι.symm.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)
  have hγi : Injective γ := LeftInverse.injective hδγ
  have hγd : ∀ z, HasFDerivAt γ (ρ • (ι.toContinuousLinearEquiv : ℂ →L[ℝ] E 2)) z := fun z =>
    ((ι.toContinuousLinearEquiv : ℂ →L[ℝ] E 2).hasFDerivAt.const_smul ρ).const_add a₀
  have hKfin : (γ ⁻¹' S).Finite := hSf.preimage hγi.injOn
  let K : Finset ℂ := hKfin.toFinset
  have hK : ∀ z, z ∈ K ↔ γ z ∈ S := fun z => by simp [K]
  have hKc : Even K.card := by
    rw [← ncard_eq_toFinset_card _ hKfin, ncard_preimage_of_injective_subset_range hγi fun y _ => ⟨δ y, hγδ y⟩]
    exact hSe
  have hK1 : ∀ k ∈ K, ‖k‖ < 1 := fun k hk => by
    have := (hγb k 1).2 (by rw [one_mul]; exact hSρ ((hK k).1 hk)); simpa using this
  -- a direction that is in no kernel
  obtain ⟨d₁, hd1, hdK⟩ : ∃ d₁ : E 2, ‖d₁‖ = 1 ∧ ∀ y ∈ S, fderiv ℝ g y d₁ ≠ 0 := by
    let s : Finset (Subspace ℝ (E 2)) := insert ⊥ (hSf.toFinset.image fun y => LinearMap.ker (fderiv ℝ g y).toLinearMap)
    have h1 : (⊤ : Subspace ℝ (E 2)) ∉ s := by
      simp only [s, Finset.mem_insert, Finset.mem_image, Finite.mem_toFinset, not_or, not_exists, not_and]
      refine ⟨top_ne_bot, fun y hy h2 => nice_ne_zero (hn y hy) ?_⟩
      ext1 w
      have : w ∈ LinearMap.ker (fderiv ℝ g y).toLinearMap := by rw [h2]; trivial
      exact this
    have h2 := Subspace.biUnion_ne_univ_of_top_notMem h1
    obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 h2
    simp only [mem_iUnion, not_exists, SetLike.mem_coe] at hw
    have hw0 : w ≠ 0 := fun h => hw ⊥ (by simp [s]) (by simp [h])
    have hwn := norm_ne_zero_iff.2 hw0
    refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn], fun y hy h3 => ?_⟩
    rw [map_smul, smul_eq_zero] at h3
    exact hw (LinearMap.ker (fderiv ℝ g y).toLinearMap)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using hy))) (h3.resolve_left (inv_ne_zero hwn))
  obtain ⟨d₂, h12, h11, hb⟩ := frame2 d₁ hd1
  have hd10 : d₁ ≠ 0 := by rintro rfl; simp at hd1
  have hind : ∀ s t : ℝ, s • d₁ + t • d₂ = 0 → t = 0 := by
    intro s t hst
    have h1 := congrArg (fun w => ⟪d₁, w⟫) hst
    simp only [inner_add_right, inner_smul_right, h11, h12, inner_zero_right] at h1
    have hs : s = 0 := by linarith
    rw [hs, zero_smul, zero_add] at hst
    by_contra ht
    have h2 : d₂ = 0 := (smul_eq_zero.1 hst).resolve_left ht
    have h3 : Module.finrank ℝ (E 2) ≤ 1 := finrank_le_one d₁ fun w => ⟨⟪d₁, w⟫, by
      conv_rhs => rw [hb w, h2]
      simp⟩
    simp at h3
  -- the two columns
  have hg' : ContDiffOn ℝ ∞ (fderiv ℝ g) D := hg.fderiv_of_isOpen hD (by simp)
  have hγD : ∀ z ∈ Metric.ball (0:ℂ) 3, γ z ∈ D := fun z hz => hρD ((hγb z 3).1 hz)
  let col : E 2 → ℂ → ℍ[ℝ] := fun d z => em (fderiv ℝ g (γ z) d)
  have hcol : ∀ d, ContDiffOn ℝ ∞ (col d) (Metric.ball 0 3) := fun d =>
    em.contDiff.comp_contDiffOn ((hg'.comp sγ.contDiffOn hγD).clm_apply contDiffOn_const)
  have hinj : ∀ z ∈ Metric.ball (0:ℂ) 3, z ∉ K → Injective (fderiv ℝ g (γ z)) := fun z hz hzK => by
    by_contra h
    exact hzK ((hK z).2 ((hS _ ((hγb z 3).1 hz)).2 h))
  have ha0 : ∀ z ∈ Metric.ball (0:ℂ) 3, col d₁ z ≠ 0 := by
    intro z hz h0
    have h1 : fderiv ℝ g (γ z) d₁ = 0 := em_inj (by rw [map_zero]; exact h0)
    by_cases hzK : z ∈ K
    · exact hdK _ ((hK z).1 hzK) h1
    · exact hd10 (hinj z hz hzK (by rw [h1, map_zero]))
  let α : ℂ → ℝ := fun z => ‖col d₁ z‖
  let u : ℂ → ℍ[ℝ] := fun z => (α z)⁻¹ • col d₁ z
  let β : ℂ → ℝ := fun z => ⟪u z, col d₂ z⟫
  let v : ℂ → ℍ[ℝ] := fun z => col d₂ z - β z • u z
  have hα0 : ∀ z ∈ Metric.ball (0:ℂ) 3, 0 < α z := fun z hz => norm_pos_iff.2 (ha0 z hz)
  have sα : ContDiffOn ℝ ∞ α (Metric.ball 0 3) := (hcol d₁).norm ℝ ha0
  have su : ContDiffOn ℝ ∞ u (Metric.ball 0 3) := (sα.inv fun z hz => (hα0 z hz).ne').smul (hcol d₁)
  have sβ : ContDiffOn ℝ ∞ β (Metric.ball 0 3) := su.inner ℝ (hcol d₂)
  have sv : ContDiffOn ℝ ∞ v (Metric.ball 0 3) := (hcol d₂).sub (sβ.smul su)
  have hαu : ∀ z ∈ Metric.ball (0:ℂ) 3, α z • u z = col d₁ z := fun z hz => by
    simp only [u]; rw [smul_smul, mul_inv_cancel₀ (hα0 z hz).ne', one_smul]
  have hun : ∀ z ∈ Metric.ball (0:ℂ) 3, ‖u z‖ = 1 := fun z hz => by
    simp only [u]; rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hα0 z hz)]
    exact inv_mul_cancel₀ (hα0 z hz).ne'
  have hure : ∀ z, (u z).re = 0 := fun z => by simp only [u, Quaternion.re_smul, col, em_re, smul_zero]
  have hvre : ∀ z, (v z).re = 0 := fun z => by
    simp only [v, Quaternion.re_sub, Quaternion.re_smul, col, em_re, hure, smul_zero, sub_zero]
  have huv : ∀ z ∈ Metric.ball (0:ℂ) 3, ⟪u z, v z⟫ = 0 := fun z hz => by
    simp only [v, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hun z hz]
    simp only [β]; ring
  have hker : ∀ k ∈ K, ∃ c : ℝ, fderiv ℝ g (γ k) (d₂ - c • d₁) = 0 := by
    intro k hk
    have hkS := (hK k).1 hk
    have h1 := (hS _ (Metric.ball_subset_ball (by linarith) (hSρ hkS))).1 hkS
    rw [injective_iff_map_eq_zero] at h1
    push Not at h1
    obtain ⟨w, hw, hw0⟩ := h1
    have ht : ⟪d₂, w⟫ ≠ 0 := by
      intro ht
      rw [hb w, ht, zero_smul, add_zero, map_smul, smul_eq_zero] at hw
      have hs := hw.resolve_right (hdK _ hkS)
      exact hw0 (by rw [hb w, ht, hs]; simp)
    refine ⟨-(⟪d₁, w⟫ / ⟪d₂, w⟫), ?_⟩
    have : d₂ - (-(⟪d₁, w⟫ / ⟪d₂, w⟫)) • d₁ = ⟪d₂, w⟫⁻¹ • w := by
      have e : ⟪d₂, w⟫⁻¹ • w = ⟪d₂, w⟫⁻¹ • (⟪d₁, w⟫ • d₁ + ⟪d₂, w⟫ • d₂) :=
        congrArg (fun x => ⟪d₂, w⟫⁻¹ • x) (hb w)
      rw [e, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht]; module
    rw [this, map_smul, hw, smul_zero]
  have hK3 : ∀ k ∈ K, k ∈ Metric.ball (0:ℂ) 3 := fun k hk => by rw [mem_ball_zero_iff]; linarith [hK1 k hk]
  have hcolk : ∀ k c, fderiv ℝ g (γ k) (d₂ - c • d₁) = 0 → col d₂ k = c • col d₁ k := fun k c hc => by
    rw [map_sub, map_smul, sub_eq_zero] at hc
    simp only [col, hc, map_smul]
  have hF : Fld K u v (Metric.ball 0 3) := by
    refine ⟨Metric.isOpen_ball, su, sv, fun z _ => hure z, hun, fun z _ => hvre z, ?_, ?_, hK3, ?_⟩
    · intro z hz
      have h1 := huv z hz
      have h2 : (u z).imI * (v z).imI + (u z).imJ * (v z).imJ + (u z).imK * (v z).imK = 0 := by
        rw [Quaternion.inner_def] at h1
        simp [hure z, hvre z] at h1; linarith
      ext
      · simp [hure z, hvre z]; linarith
      all_goals simp [hure z, hvre z]; try ring
    · intro z hz
      constructor
      · intro h0
        by_contra hzK
        have h1 : col d₂ z = (β z * (α z)⁻¹) • col d₁ z := by
          rw [sub_eq_zero.1 h0]; simp only [u]; rw [smul_smul]
        have h2 : fderiv ℝ g (γ z) (d₂ - (β z * (α z)⁻¹) • d₁) = 0 := by
          refine em_inj ?_
          rw [map_sub, map_smul, map_sub, map_smul, map_zero]
          exact sub_eq_zero.2 h1
        have h3 := hinj z hz hzK (h2.trans (map_zero _).symm)
        have := hind (-(β z * (α z)⁻¹)) 1 (by rw [← h3]; module)
        norm_num at this
      · intro hzK
        obtain ⟨c, hc⟩ := hker z hzK
        have h1 : col d₂ z = (c * α z) • u z := by rw [hcolk z c hc, ← hαu z hz, smul_smul]
        simp only [v, β]
        rw [h1, inner_smul_right, real_inner_self_eq_norm_sq, hun z hz]; simp
    · intro k hk
      obtain ⟨c, hc⟩ := hker k hk
      have hk3 := hK3 k hk
      have hO := Metric.isOpen_ball.mem_nhds hk3
      set w₀ := d₂ - c • d₁ with hw₀
      have hw0 : w₀ ≠ 0 := fun h0 => by
        have := hind (-c) 1 (by rw [← h0, hw₀]; module); norm_num at this
      let V : ℂ → ℍ[ℝ] := col w₀
      have hV : ∀ z, V z = col d₂ z - c • col d₁ z := fun z => by simp only [V, col, hw₀, map_sub, map_smul]
      have hVk : V k = 0 := by simp only [V, col, hc, map_zero]
      have hdV : HasFDerivAt V (fderiv ℝ V k) k := (((hcol w₀).contDiffAt hO).differentiableAt (by simp)).hasFDerivAt
      have hdu : HasFDerivAt u (fderiv ℝ u k) k := ((su.contDiffAt hO).differentiableAt (by simp)).hasFDerivAt
      have hveq : v =ᶠ[𝓝 k] fun z => V z - ⟪u z, V z⟫ • u z := by
        filter_upwards [hO] with z hz
        have h1 : ⟪u z, col d₁ z⟫ = α z := by
          rw [← hαu z hz, inner_smul_right, real_inner_self_eq_norm_sq, hun z hz]; simp
        rw [hV, inner_sub_right, inner_smul_right, h1, ← hαu z hz]
        simp only [v, β]; module
      have hdv := (hdV.sub ((hdu.inner ℝ hdV).smul hdu)).congr_of_eventuallyEq hveq
      rw [hdv.fderiv, injective_iff_map_eq_zero]
      intro z hz
      have hz' : fderiv ℝ V k z = ⟪u k, fderiv ℝ V k z⟫ • u k := by
        simp [hVk] at hz
        exact sub_eq_zero.1 hz
      have hdV2 : fderiv ℝ V k z = em (fderiv ℝ (fderiv ℝ g) (γ k) (ρ • ι z) w₀) := by
        have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (γ k)) (γ k) :=
          ((hg'.contDiffAt (hD.mem_nhds (hγD k hk3))).differentiableAt (by simp)).hasFDerivAt
        have h2 := em.hasFDerivAt.comp k ((h1.comp k (hγd k)).clm_apply (hasFDerivAt_const w₀ k))
        rw [show V = em ∘ fun z => ((fderiv ℝ g) ∘ γ) z w₀ from rfl, h2.fderiv]
        simp
      set s := ⟪u k, fderiv ℝ V k z⟫ with hs
      have h3 : fderiv ℝ (fderiv ℝ g) (γ k) (ρ • ι z) w₀ + fderiv ℝ g (γ k) (-(s * (α k)⁻¹) • d₁) = 0 := by
        refine em_inj ?_
        rw [map_add, ← hdV2, hz', map_smul, map_smul, map_zero]
        change s • u k + (-(s * (α k)⁻¹)) • col d₁ k = 0
        have hu : u k = (α k)⁻¹ • col d₁ k := rfl
        rw [hu]; module
      have h4 := nice_ker (hn _ ((hK k).1 hk)) hw0 hc h3
      have h5 := (smul_eq_zero.1 h4).resolve_left hρ.ne'
      simpa using h5
  obtain ⟨a, b, sa, sb, hab, hab'⟩ := core hF hKc hK1 sα sβ hα0
  have hδb : ∀ y ∈ Metric.ball a₀ (2 * ρ), δ y ∈ Metric.ball (0:ℂ) 2 := fun y hy => by
    rw [hγb, hγδ]; exact hy
  let G : E 2 → E 2 →L[ℝ] E 3 := fun y =>
    ContinuousLinearMap.smulRightL ℝ (E 2) (E 3) (innerSL ℝ d₁) (prr (a (δ y))) +
    ContinuousLinearMap.smulRightL ℝ (E 2) (E 3) (innerSL ℝ d₂) (prr (b (δ y)))
  have hG : ∀ y w, G y w = prr (⟪d₁, w⟫ • a (δ y) + ⟪d₂, w⟫ • b (δ y)) := fun y w => by
    rw [map_add, map_smul, map_smul]; rfl
  refine ⟨G, ?_, fun y hy => ⟨?_, fun hy' => ?_⟩⟩
  · exact ((ContinuousLinearMap.contDiff _).comp_contDiffOn (prr.contDiff.comp_contDiffOn (sa.comp sδ.contDiffOn hδb))).add
      ((ContinuousLinearMap.contDiff _).comp_contDiffOn (prr.contDiff.comp_contDiffOn (sb.comp sδ.contDiffOn hδb)))
  · rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨r1, r2, r3⟩ := hab _ (hδb y hy)
    rw [hG] at hw
    obtain ⟨h1, h2⟩ := r3 _ _ (prr_inj (by simp [r1, r2]) hw)
    rw [hb w, h1, h2]; simp
  · have h1 : 7/4 < ‖δ y‖ := by
      have := hγn (δ y)
      rw [hγδ] at this
      rw [this] at hy'
      nlinarith
    obtain ⟨e1, e2⟩ := hab' _ (hδb y hy) h1
    have h3 : δ y ∈ Metric.ball (0:ℂ) 3 := Metric.ball_subset_ball (by norm_num) (hδb y hy)
    have e3 : b (δ y) = col d₂ (δ y) := by rw [e2]; simp only [v]; abel
    have e4 : a (δ y) = col d₁ (δ y) := by rw [e1, hαu _ h3]
    ext1 w
    rw [hG, e3, e4]
    conv_rhs => rw [hb w]
    simp only [col, hγδ, map_add, map_smul, prr_em]
end
end Surf
end

/-! ### Part: Fin -/
section
open Set Topology Filter Function
open scoped Manifold ContDiff
namespace Surf

lemma bij_of_inj {L : E 2 →L[ℝ] E 2} (h : Injective L) : Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h⟩

/-- The cross-cap condition does not depend on coordinates. -/
lemma nice_comp {h : E 2 → E 3} {θ : E 2 → E 2} {a : E 2} (hh : ContDiffAt ℝ ∞ h (θ a)) (hθ : ContDiffAt ℝ ∞ θ a)
    (hi : Injective (fderiv ℝ θ a)) (hn : Nice h (θ a)) : Nice (h ∘ θ) a := by
  have dh : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ h (θ b) ∧ DifferentiableAt ℝ θ b := by
    have h1 : ∀ᶠ y in 𝓝 (θ a), DifferentiableAt ℝ h y :=
      ((hh.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
    have h2 : ∀ᶠ b in 𝓝 a, DifferentiableAt ℝ θ b :=
      ((hθ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
    exact (hθ.continuousAt.eventually h1).and h2
  have e1 : ∀ᶠ b in 𝓝 a, fderiv ℝ (h ∘ θ) b = (fderiv ℝ h (θ b)).comp (fderiv ℝ θ b) := by
    filter_upwards [dh] with b hb using fderiv_comp b hb.1 hb.2
  have s1 : ContDiffAt ℝ ∞ (fderiv ℝ h) (θ a) := hh.fderiv_right (by simp)
  have s2 : ContDiffAt ℝ ∞ (fderiv ℝ θ) a := hθ.fderiv_right (by simp)
  have d1 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (θ a)) (θ a) := (s1.differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ θ) (fderiv ℝ (fderiv ℝ θ) a) a := (s2.differentiableAt (by simp)).hasFDerivAt
  have d3 : HasFDerivAt θ (fderiv ℝ θ a) a := (hθ.differentiableAt (by simp)).hasFDerivAt
  have hB := bij_of_inj hi
  intro v hv hv0
  rw [e1.self_of_nhds] at hv0
  have hw : fderiv ℝ θ a v ≠ 0 := fun h0 => hv (hi (by rw [h0, map_zero]))
  have hs := hn _ hw hv0
  have e2 : ∀ p, fderiv ℝ (fderiv ℝ (h ∘ θ)) a p v = fderiv ℝ h (θ a) (fderiv ℝ (fderiv ℝ θ) a p v) +
      fderiv ℝ (fderiv ℝ h) (θ a) (fderiv ℝ θ a p) (fderiv ℝ θ a v) := by
    intro p
    have h1 := ((d1.comp a d3).clm_comp d2).congr_of_eventuallyEq e1
    rw [h1.fderiv]
    simp
  intro z
  obtain ⟨⟨q₁, q₂⟩, hq⟩ := hs z
  obtain ⟨p₁, hp₁⟩ := hB.2 q₁
  obtain ⟨p₂, hp₂⟩ := hB.2 (q₂ - fderiv ℝ (fderiv ℝ θ) a p₁ v)
  refine ⟨(p₁, p₂), ?_⟩
  simp only at hq ⊢
  rw [e2, e1.self_of_nhds, ContinuousLinearMap.comp_apply, hp₁, hp₂, map_sub, ← hq]
  abel

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E 2) M]
  [IsManifold 𝓘(ℝ, E 2) ∞ M]

omit [T2Space M] [CompactSpace M] in
lemma dsmooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F} {s : Set M} (hs : IsOpen s)
    (hφ : ContMDiffOn 𝓘(ℝ, E 2) 𝓘(ℝ, F) ∞ φ s) {q : TangentBundle 𝓘(ℝ, E 2) M} (hq : q.1 ∈ s) :
    ContMDiffAt 𝓘(ℝ, E 2).tangent 𝓘(ℝ, F) ∞
      (fun p : TangentBundle 𝓘(ℝ, E 2) M => (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, F) φ p.1 p.2 : F)) q := by
  have h1 := hφ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  have ho : IsOpen (Bundle.TotalSpace.proj ⁻¹' s : Set (TangentBundle 𝓘(ℝ, E 2) M)) :=
    hs.preimage (FiberBundle.continuous_proj (E 2) (TangentSpace 𝓘(ℝ, E 2)))
  have h2 := h1.contMDiffAt (ho.mem_nhds hq)
  have h3 := ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) F 𝓘(ℝ, F)).contMDiffAt).comp q h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hq] with p hp
  change _ = mfderivWithin 𝓘(ℝ, E 2) 𝓘(ℝ, F) φ s p.1 p.2
  rw [mfderivWithin_of_isOpen hs hp]

omit [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, E 2) ∞ M] in
lemma diffeo_bij (ψ : M ≃ₘ⟮𝓘(ℝ, E 2), 𝓘(ℝ, E 2)⟯ M) (m : M) : Bijective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ψ m) := by
  have h1 := mfderiv_comp m ((ψ.symm.contMDiff (ψ m)).mdifferentiableAt (by simp))
    ((ψ.contMDiff m).mdifferentiableAt (by simp))
  have h2 : ψ.symm ∘ ψ = id := by funext x; exact ψ.symm_apply_apply x
  rw [h2, mfderiv_id] at h1
  refine bij_of_inj (L := mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ψ m) ?_
  intro a b hab
  have h3 := congrArg (fun L : E 2 →L[ℝ] E 2 => L a) h1
  have h4 := congrArg (fun L : E 2 →L[ℝ] E 2 => L b) h1
  have h5 : mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ψ.symm (ψ m) (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ψ m a) =
    mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ψ.symm (ψ m) (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ψ m b) := congrArg _ hab
  exact (h3.trans h5).trans h4.symm

lemma sing_comp {f : M → E 3} (hf : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) ∞ f) (ψ : M ≃ₘ⟮𝓘(ℝ, E 2), 𝓘(ℝ, E 2)⟯ M) (m : M) :
    Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) (f ∘ ψ) m) ↔ Injective (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) f (ψ m)) := by
  rw [mfderiv_comp m ((hf (ψ m)).mdifferentiableAt (by simp)) ((ψ.contMDiff m).mdifferentiableAt (by simp))]
  exact Injective.of_comp_iff' (mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) f (ψ m)) (diffeo_bij ψ m)

/-- `Nice` at a singular point, in any chart and after a diffeomorphism. -/
lemma nice_any {f : M → E 3} {t : Finset M} (h : Gnr f t) (φ : M ≃ₘ⟮𝓘(ℝ, E 2), 𝓘(ℝ, E 2)⟯ M) (p : M) {y : E 2}
    (hy : y ∈ dom p) : Nice ((f ∘ φ) ∘ par p) y := by
  obtain ⟨x, hx, hxm⟩ := h.cover (φ (par p y))
  have sp : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (par p) y :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E 2)) (n := ∞) p).contMDiffAt ((dom_open p).mem_nhds hy)
  have spp : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (φ ∘ par p) y := (φ.contMDiff _).comp y sp
  have hxs : φ (par p y) ∈ (extChartAt 𝓘(ℝ, E 2) x).source := by rwa [extChartAt_source]
  let θ : E 2 → E 2 := fun z => extChartAt 𝓘(ℝ, E 2) x (φ (par p z))
  have sθ : ContDiffAt ℝ ∞ θ y := by
    have h1 : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (extChartAt 𝓘(ℝ, E 2) x) ((φ ∘ par p) y) := contMDiffAt_extChartAt' hxm
    exact (h1.comp y spp).contDiffAt
  have hθy : θ y ∈ dom x := (extChartAt 𝓘(ℝ, E 2) x).map_source hxs
  have hback : par x (θ y) = φ (par p y) := (extChartAt 𝓘(ℝ, E 2) x).left_inv hxs
  let η : E 2 → E 2 := fun z => extChartAt 𝓘(ℝ, E 2) p (φ.symm (par x z))
  have hpy : par p y ∈ (extChartAt 𝓘(ℝ, E 2) p).source := (extChartAt 𝓘(ℝ, E 2) p).map_target hy
  have sη : ContDiffAt ℝ ∞ η (θ y) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (par x) (θ y) :=
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E 2)) (n := ∞) x).contMDiffAt ((dom_open x).mem_nhds hθy)
    have h2 : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (φ.symm ∘ par x) (θ y) := (φ.symm.contMDiff _).comp _ h1
    have h3 : (φ.symm ∘ par x) (θ y) = par p y := by
      change φ.symm (par x (θ y)) = _
      rw [hback]; exact φ.symm_apply_apply _
    have h4 : ContMDiffAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ (extChartAt 𝓘(ℝ, E 2) p) ((φ.symm ∘ par x) (θ y)) := by
      rw [h3]; exact contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hpy)
    exact (h4.comp _ h2).contDiffAt
  have near : ∀ᶠ z in 𝓝 y, z ∈ dom p ∧ φ (par p z) ∈ (extChartAt 𝓘(ℝ, E 2) x).source :=
    ((dom_open p).mem_nhds hy |> fun h : ∀ᶠ z in 𝓝 y, z ∈ dom p => h).and
      (spp.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hxs))
  have hinj : Injective (fderiv ℝ θ y) := by
    have h1 : (η ∘ θ) =ᶠ[𝓝 y] id := by
      filter_upwards [near] with z hz
      have h2 : par x (θ z) = φ (par p z) := (extChartAt 𝓘(ℝ, E 2) x).left_inv hz.2
      change extChartAt 𝓘(ℝ, E 2) p (φ.symm (par x (θ z))) = z
      rw [h2, φ.symm_apply_apply]
      exact (extChartAt 𝓘(ℝ, E 2) p).right_inv hz.1
    have h2 := fderiv_comp y (sη.differentiableAt (by simp)) (sθ.differentiableAt (by simp))
    rw [h1.fderiv_eq, fderiv_id] at h2
    intro a b hab
    have h3 := congrArg (fun L : E 2 →L[ℝ] E 2 => L a) h2
    have h4 := congrArg (fun L : E 2 →L[ℝ] E 2 => L b) h2
    simp only [ContinuousLinearMap.comp_apply, hab] at h3 h4
    exact h3.trans h4.symm
  refine nice_congr (h := (f ∘ par x) ∘ θ) ?_ (nice_comp ((par_smooth h.smooth x).contDiffAt ((dom_open x).mem_nhds hθy))
    sθ hinj (h.nice x hx _ hθy))
  filter_upwards [near] with z hz
  have h2 : par x (θ z) = φ (par p z) := (extChartAt 𝓘(ℝ, E 2) x).left_inv hz.2
  simp only [comp_apply, h2]

/-- Every closed surface has a formal immersion into three-space. -/
theorem formal_immersion [SecondCountableTopology M] [ConnectedSpace M] :
    ∃ F : ∀ x : M, TangentSpace 𝓘(ℝ, E 2) x →L[ℝ] E 3,
      ContMDiff 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 3) ∞ (fun p : TangentBundle 𝓘(ℝ, E 2) M => F p.1 p.2) ∧
      ∀ x, Injective (F x) := by
  classical
  obtain ⟨f, t, g1, g2, g3, g4⟩ := gen (M := M)
  have hG : Gnr f t := ⟨g1, g2, g3, g4⟩
  obtain ⟨hfin, heven⟩ := even_caps hG
  obtain ⟨p⟩ : Nonempty M := inferInstance
  let χ := extChartAt 𝓘(ℝ, E 2) p
  have hps : p ∈ χ.source := mem_extChartAt_source p
  set a₀ := χ p with ha₀
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 (dom_open p) a₀ (χ.map_source hps)
  let ρ := r / 3
  have hρ : 0 < ρ := by positivity
  have h3ρ : Metric.ball a₀ (3 * ρ) ⊆ dom p := by rw [show 3 * ρ = r by simp only [ρ]; ring]; exact hrD
  have hsub : ∀ s : ℝ, s ≤ 3 → Metric.ball a₀ (s * ρ) ⊆ dom p := fun s hs =>
    (Metric.ball_subset_ball (by nlinarith)).trans h3ρ
  have hχc : ContinuousOn χ χ.source := continuousOn_extChartAt p
  have hχo : IsOpen χ.source := isOpen_extChartAt_source p
  have hU : ∀ s : ℝ, IsOpen (χ.source ∩ χ ⁻¹' Metric.ball a₀ (s * ρ)) := fun s =>
    hχc.isOpen_inter_preimage hχo Metric.isOpen_ball
  obtain ⟨ψ, hψ⟩ := move hfin (hU 1) ⟨p, hps, by rw [mem_preimage, one_mul]; exact Metric.mem_ball_self hρ⟩
  let f' : M → E 3 := f ∘ ψ.symm
  have sf' : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) ∞ f' := g1.comp ψ.symm.contMDiff
  let g : E 2 → E 3 := f' ∘ par p
  have sg : ContDiffOn ℝ ∞ g (dom p) := par_smooth sf' p
  have hsing : ∀ y ∈ dom p, ¬ Injective (fderiv ℝ g y) ↔ ψ.symm (par p y) ∈ Sing f := fun y hy => by
    rw [par_inj_iff sf' p hy, sing_comp g1 ψ.symm]; rfl
  have hright : ∀ y ∈ dom p, χ (par p y) = y := fun y hy => χ.right_inv hy
  let S : Set (E 2) := {y | y ∈ Metric.ball a₀ (3 * ρ) ∧ ψ.symm (par p y) ∈ Sing f}
  have himg : (fun y => ψ.symm (par p y)) '' S = Sing f := by
    ext k
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hk
      obtain ⟨h1, h2⟩ := hψ k hk
      have h3 : par p (χ (ψ k)) = ψ k := χ.left_inv h1
      have h4 : ψ.symm (par p (χ (ψ k))) = k := by rw [h3]; exact ψ.symm_apply_apply k
      exact ⟨χ (ψ k), ⟨Metric.ball_subset_ball (by linarith) h2, by rw [h4]; exact hk⟩, h4⟩
  have hinjS : InjOn (fun y => ψ.symm (par p y)) S := fun a ha b hb hab => by
    have h1 : par p a = par p b := ψ.symm.injective hab
    rw [← hright a (h3ρ ha.1), h1, hright b (h3ρ hb.1)]
  have hSf : S.Finite := Finite.of_finite_image (by rw [himg]; exact hfin) hinjS
  have hSe : Even S.ncard := by rw [← ncard_image_of_injOn hinjS, himg]; exact heven
  have hSρ : S ⊆ Metric.ball a₀ ρ := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨-, h2⟩ := hψ _ hy2
    rw [ψ.apply_symm_apply, mem_preimage, hright y (h3ρ hy1), one_mul] at h2
    exact h2
  obtain ⟨G, sG, hGG⟩ := cap_remove (dom_open p) sg hρ h3ρ hSf hSe
    (fun y hy => ⟨fun h => (hsing y (h3ρ hy)).2 h.2, fun h => ⟨hy, (hsing y (h3ρ hy)).1 h⟩⟩) hSρ
    (fun y hy => nice_any hG ψ.symm p (h3ρ hy.1))
  let O : Set M := χ.source ∩ χ ⁻¹' Metric.ball a₀ (2 * ρ)
  have hO : IsOpen O := hU 2
  let dχ : ∀ m : M, E 2 →L[ℝ] E 2 := fun m => mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) χ m
  let df : ∀ m : M, E 2 →L[ℝ] E 3 := fun m => mfderiv 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) f' m
  let F : ∀ m : M, E 2 →L[ℝ] E 3 := fun m => if m ∈ O then (G (χ m)).comp (dχ m) else df m
  have sχ : ContMDiffOn 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) ∞ χ χ.source := by
    have := contMDiffOn_extChartAt (I := 𝓘(ℝ, E 2)) (n := ∞) (x := p)
    rwa [← extChartAt_source 𝓘(ℝ, E 2)] at this
  -- the two definitions agree on the collar
  have hcol : ∀ m ∈ O, 7/4 * ρ < ‖χ m - a₀‖ → (G (χ m)).comp (dχ m) = df m := by
    rintro m ⟨hm1, hm2⟩ hm3
    rw [(hGG _ hm2).2 hm3]
    have hd : χ m ∈ dom p := χ.map_source hm1
    have h1 : MDifferentiableAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 2) χ m := (sχ.contMDiffAt (hχo.mem_nhds hm1)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E 2) 𝓘(ℝ, E 3) g (χ m) :=
      ((sg.contDiffAt ((dom_open p).mem_nhds hd)).differentiableAt (by simp)).mdifferentiableAt
    have h3 := mfderiv_comp m h2 h1
    rw [mfderiv_eq_fderiv] at h3
    have h4 : g ∘ χ =ᶠ[𝓝 m] f' := by
      filter_upwards [hχo.mem_nhds hm1] with z hz
      exact congrArg f' (χ.left_inv hz)
    rw [h4.mfderiv_eq] at h3
    exact h3.symm
  refine ⟨F, ?_, ?_⟩
  · intro q
    by_cases hq : q.1 ∈ O
    · have h1 : ContMDiffAt 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 2) ∞ (fun z : TangentBundle 𝓘(ℝ, E 2) M => dχ z.1 z.2) q :=
        dsmooth hχo sχ hq.1
      have hpr : ContMDiffAt 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 2) ∞ (fun z : TangentBundle 𝓘(ℝ, E 2) M => z.1) q :=
        (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E 2))).contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 2 →L[ℝ] E 3) ∞
          (fun z : TangentBundle 𝓘(ℝ, E 2) M => G (χ z.1)) q := by
        have h3 : ContMDiffAt 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 2) ∞ (fun z : TangentBundle 𝓘(ℝ, E 2) M => χ z.1) q :=
          ContMDiffAt.comp q (sχ.contMDiffAt (hχo.mem_nhds hq.1)) hpr
        exact ContMDiffAt.comp (g := G) q ((sG.contDiffAt (Metric.isOpen_ball.mem_nhds hq.2)).contMDiffAt) h3
      refine (h2.clm_apply h1).congr_of_eventuallyEq ?_
      have ho : ∀ᶠ z : TangentBundle 𝓘(ℝ, E 2) M in 𝓝 q, z.1 ∈ O := hpr.continuousAt.preimage_mem_nhds (hO.mem_nhds hq)
      filter_upwards [ho] with z hz
      simp only [F, hz, if_true]; rfl
    · have h1 : ContMDiffAt 𝓘(ℝ, E 2).tangent 𝓘(ℝ, E 3) ∞ (fun z : TangentBundle 𝓘(ℝ, E 2) M => df z.1 z.2) q :=
        dsmooth isOpen_univ sf'.contMDiffOn (mem_univ _)
      have hpr : ContinuousAt (fun z : TangentBundle 𝓘(ℝ, E 2) M => z.1) q :=
        (FiberBundle.continuous_proj (E 2) (TangentSpace 𝓘(ℝ, E 2))).continuousAt
      have hC : IsCompact (par p '' Metric.closedBall a₀ (7/4 * ρ)) :=
        (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm p).mono
          ((Metric.closedBall_subset_ball (by linarith)).trans h3ρ))
      have hqC : q.1 ∉ par p '' Metric.closedBall a₀ (7/4 * ρ) := by
        rintro ⟨y, hy, hyq⟩
        have hyd : y ∈ dom p := h3ρ (Metric.closedBall_subset_ball (by linarith) hy)
        refine hq ⟨?_, ?_⟩
        · rw [← hyq]; exact χ.map_target hyd
        · rw [← hyq, mem_preimage, hright y hyd]; exact Metric.closedBall_subset_ball (by linarith) hy
      refine h1.congr_of_eventuallyEq ?_
      have ho : ∀ᶠ z : TangentBundle 𝓘(ℝ, E 2) M in 𝓝 q, z.1 ∉ par p '' Metric.closedBall a₀ (7/4 * ρ) :=
        hpr.preimage_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds hqC)
      filter_upwards [ho] with z hz
      by_cases hzO : z.1 ∈ O
      · have h2 : 7/4 * ρ < ‖χ z.1 - a₀‖ := by
          by_contra h3
          exact hz ⟨χ z.1, by rw [mem_closedBall_iff_norm]; exact not_lt.1 h3, χ.left_inv hzO.1⟩
        have h3 : F z.1 = df z.1 := by simp only [F, hzO, if_true]; exact hcol _ hzO h2
        exact congrArg (fun L : E 2 →L[ℝ] E 3 => L z.2) h3
      · have h3 : F z.1 = df z.1 := by simp only [F, hzO, if_false]
        exact congrArg (fun L : E 2 →L[ℝ] E 3 => L z.2) h3
  · intro m
    by_cases hm : m ∈ O
    · have h1 : Injective (dχ m) := (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E 2)) hm.1).injective
      have h2 : F m = (G (χ m)).comp (dχ m) := by simp only [F, hm, if_true]
      change Injective (F m)
      rw [h2]; exact (hGG _ hm.2).1.comp h1
    · have h2 : F m = df m := by simp only [F, hm, if_false]
      change Injective (F m)
      rw [h2]
      by_contra h3
      have h4 : ψ.symm m ∈ Sing f := fun h5 => h3 ((sing_comp g1 ψ.symm m).2 h5)
      obtain ⟨h5, h6⟩ := hψ _ h4
      rw [ψ.apply_symm_apply] at h5 h6
      exact hm ⟨h5, Metric.ball_subset_ball (by linarith) h6⟩
end Surf
end

/-- Every closed surface has a formal immersion into three-space. -/
theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro M _ _ _ _ _ _ _
  exact Surf.formal_immersion
