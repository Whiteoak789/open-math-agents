import OMAReductions.R_mo_69819_R1
import Mathlib

/-!
# The middle level of a self-indexing Morse function has the fundamental group of the manifold

Target: `mo-69819.R1.H2`, a step of the reduction `reductions/mo-69819.R1.lean`.
Question: https://mathoverflow.net/questions/69819

Let `f` be a self-indexing Morse function on a closed connected smooth 4-manifold `M`. Let `C` be the whole level `f = 2`, with its
critical points, and `Y` its regular part. Then `Y` is connected and locally Euclidean of dimension 3, `C` has finitely many critical
points, and `C` and `M` have isomorphic fundamental groups.

**The result is standard Morse theory and no novelty is claimed.** For background see J. Milnor, *Lectures on the h-cobordism theorem*.
This step does not settle the question: the steps H3 and H4 of the reduction carry the three-dimensional topology.

Outline. Let `X` be a vector field with `X f > 0` off the critical points and `X = (-a, b)` in Morse charts. Flow along `V = (2 - f) X`.
This fixes `C` pointwise and moves every other point towards height 2.

1. Parts Lip, Flw: the global flow on a compact manifold. It is Lipschitz at each time for the metric given by a Euclidean embedding.
2. Part Gp: general position. A map from a compact space of dimension `k` can be moved off a closed set covered by countably many Lipschitz
   images of subsets of `R^m`, if `m + k < 4`. The homotopy is fixed on a given closed set that is already good.
3. Part Vf: the field `X`, by a partition of unity.
4. Part Ret: every orbit converges, to a point of `C` or to a critical point. The limit map is continuous where the limit is in `C`.
5. Part Thn: the points whose limit is a critical point of index other than 2 form a closed set of dimension at most 1. With index 2
   included the dimension is at most 2.
6. Part Pi: so loops and homotopies in `M` can be moved off the first set and then retracted to `C`. Paths between points of `Y` can be
   moved off the second set and retracted to `Y`.
7. Parts Lvl, Mn: charts on `Y` from the implicit function theorem, and the conclusion.
-/

/-! ### Part: Lip -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal

abbrev E4 := EuclideanSpace ℝ (Fin 4)
noncomputable abbrev I4 := 𝓡 4

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma read {u : M → F} {p : M} {n : ℕ∞ω} (hu : ContMDiffAt I4 𝓘(ℝ, F) n u p) :
    ContDiffAt ℝ n (u ∘ (extChartAt I4 p).symm) (extChartAt I4 p p) := by
  have := (contMDiffAt_iff.mp hu).2
  simpa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, chartAt_self_eq] using this

lemma read_fderiv {u : M → F} {p : M} (hu : MDifferentiableAt I4 𝓘(ℝ, F) u p) :
    mfderiv I4 𝓘(ℝ, F) u p = fderiv ℝ (u ∘ (extChartAt I4 p).symm) (extChartAt I4 p p) := by
  rw [hu.mfderiv]
  simp [writtenInExtChartAt, ModelWithCorners.range_eq_univ, fderivWithin_univ, chartAt_self_eq]
  rfl

/-- near a point, `g` is Lipschitz for the metric induced by an immersion `e` -/
lemma lip_loc [FiniteDimensional ℝ F] {e : M → F} {g : M → G} {p : M} (he : ContMDiffAt I4 𝓘(ℝ, F) 1 e p)
    (hi : Injective (mfderiv I4 𝓘(ℝ, F) e p)) (hg : ContMDiffAt I4 𝓘(ℝ, G) 1 g p) :
    ∃ U ∈ 𝓝 p, ∃ K : ℝ≥0, ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ K * ‖e x - e y‖ := by
  have h1 := (read he).hasStrictFDerivAt one_ne_zero
  have h2 := (read hg).hasStrictFDerivAt one_ne_zero
  rw [read_fderiv (he.mdifferentiableAt one_ne_zero)] at hi
  set D : E4 →L[ℝ] F := fderiv ℝ (e ∘ (extChartAt I4 p).symm) (extChartAt I4 p p)
  obtain ⟨K, K0, hK⟩ := LinearMap.exists_antilipschitzWith (D : E4 →ₗ[ℝ] F) (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨L, s, hs, hL⟩ := h2.exists_lipschitzOnWith
  have h3 : ∀ᶠ q : E4 × E4 in 𝓝 (extChartAt I4 p p, extChartAt I4 p p),
      ‖(e ∘ (extChartAt I4 p).symm) q.1 - (e ∘ (extChartAt I4 p).symm) q.2 - D (q.1 - q.2)‖ ≤ (2 * K : ℝ)⁻¹ * ‖q.1 - q.2‖ :=
    h1.isLittleO.def (by positivity)
  rw [nhds_prod_eq] at h3
  obtain ⟨t, ht, h3'⟩ := mem_prod_self_iff.mp h3
  replace h3 : ∀ a ∈ t, ∀ b ∈ t, ‖(e ∘ (extChartAt I4 p).symm) a - (e ∘ (extChartAt I4 p).symm) b - D (a - b)‖ ≤ (2 * K : ℝ)⁻¹ * ‖a - b‖ :=
    fun a ha b hb => h3' (Set.mk_mem_prod ha hb)
  have hc : ContinuousAt (extChartAt I4 p) p := continuousAt_extChartAt p
  refine ⟨(extChartAt I4 p).source ∩ extChartAt I4 p ⁻¹' (s ∩ t),
    inter_mem (extChartAt_source_mem_nhds p) (hc (inter_mem hs ht)), L * (2 * K), ?_⟩
  rintro x ⟨hx, hxs, hxt⟩ y ⟨hy, hys, hyt⟩
  have a1 := hL.dist_le_mul _ hxs _ hys
  have a2 := h3 _ hxt _ hyt
  have a3 := hK.le_mul_dist (extChartAt I4 p x) (extChartAt I4 p y)
  simp only [comp_apply, (extChartAt I4 p).left_inv hx, (extChartAt I4 p).left_inv hy, dist_eq_norm] at a1 a2 a3
  rw [ContinuousLinearMap.coe_coe, ← map_sub] at a3
  have a4 : ‖D (extChartAt I4 p x - extChartAt I4 p y)‖ ≤ ‖e x - e y‖ + (2 * K : ℝ)⁻¹ * ‖extChartAt I4 p x - extChartAt I4 p y‖ := by
    have := norm_sub_norm_le (D (extChartAt I4 p x - extChartAt I4 p y)) (e x - e y)
    rw [norm_sub_rev (D _) _] at this; linarith
  have K1 : (0:ℝ) < K := K0
  have a5 : ‖extChartAt I4 p x - extChartAt I4 p y‖ ≤ 2 * K * ‖e x - e y‖ := by
    have := a3.trans (mul_le_mul_of_nonneg_left a4 K1.le)
    have e1 : (K:ℝ) * ((2 * K : ℝ)⁻¹ * ‖extChartAt I4 p x - extChartAt I4 p y‖) = ‖extChartAt I4 p x - extChartAt I4 p y‖ / 2 := by
      field_simp
    rw [mul_add, e1] at this; linarith
  calc _ ≤ _ := a1
    _ ≤ L * (2 * K * ‖e x - e y‖) := by gcongr
    _ = _ := by push_cast; ring

theorem lip_glob [CompactSpace M] [FiniteDimensional ℝ F] {e : M → F} {g : M → G} (he : ContMDiff I4 𝓘(ℝ, F) 1 e)
    (hj : Injective e) (hi : ∀ p, Injective (mfderiv I4 𝓘(ℝ, F) e p)) (hg : ContMDiff I4 𝓘(ℝ, G) 1 g) :
    ∃ K : ℝ≥0, ∀ x y, ‖g x - g y‖ ≤ K * ‖e x - e y‖ := by
  have := isCompact_univ.induction_on (X := M × M)
    (p := fun S => ∃ K : ℝ≥0, ∀ q ∈ S, ‖g q.1 - g q.2‖ ≤ K * ‖e q.1 - e q.2‖) ⟨0, by simp⟩
    (fun S T h ⟨K, hK⟩ => ⟨K, fun q hq => hK q (h hq)⟩)
    (fun S T ⟨K, hK⟩ ⟨L, hL⟩ => ⟨max K L, fun q hq => hq.elim
      (fun h => (hK q h).trans (by gcongr; exact le_max_left _ _))
      (fun h => (hL q h).trans (by gcongr; exact le_max_right _ _))⟩) ?_
  · obtain ⟨K, hK⟩ := this; exact ⟨K, fun x y => hK (x, y) trivial⟩
  rintro ⟨p, q⟩ -
  by_cases h : p = q
  · subst h
    obtain ⟨U, hU, K, hK⟩ := lip_loc (he p) (hi p) (hg p)
    exact ⟨U ×ˢ U, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hU), K, fun z hz => hK _ hz.1 _ hz.2⟩
  have h0 : ‖e p - e q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hj.ne h))
  have c1 : Continuous fun z : M × M => ‖e z.1 - e z.2‖ := by have := he.continuous; fun_prop
  have c2 : Continuous fun z : M × M => ‖g z.1 - g z.2‖ := by have := hg.continuous; fun_prop
  have c3 := (c2.continuousAt (x := (p, q))).div (c1.continuousAt (x := (p, q))) h0
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (c3.eventually (gt_mem_nhds (lt_add_one _)))
    (c1.continuousAt.eventually_ne h0)), (‖g p - g q‖ / ‖e p - e q‖ + 1).toNNReal, ?_⟩
  rintro z ⟨h1, h2⟩
  have h1' : ‖g z.1 - g z.2‖ / ‖e z.1 - e z.2‖ < ‖g p - g q‖ / ‖e p - e q‖ + 1 := h1
  have h3 : 0 < ‖e z.1 - e z.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h2)
  rw [Real.coe_toNNReal _ (by positivity)]
  exact ((div_lt_iff₀ h3).mp h1').le
end Mid
end

/-! ### Part: Flw -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- derivative of a function along a vector field -/
noncomputable def der (u : M → F) (V : (x : M) → TangentSpace I4 x) (x : M) : F := mfderiv I4 𝓘(ℝ, F) u x (V x)

lemma curve_deriv {u : M → F} {V : (x : M) → TangentSpace I4 x} {γ : ℝ → M} {t : ℝ}
    (hu : MDifferentiableAt I4 𝓘(ℝ, F) u (γ t))
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) I4 γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)))) :
    HasDerivAt (u ∘ γ) (der u V (γ t)) t := by
  have h1 := (HasMFDerivAt.comp t hu.hasMFDerivAt h)
  have h2 : HasFDerivAt (u ∘ γ) ((mfderiv I4 𝓘(ℝ, F) u (γ t) : E4 →L[ℝ] F).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t) : E4))) t := hasMFDerivAt_iff_hasFDerivAt.mp h1
  rw [hasDerivAt_iff_hasFDerivAt]
  refine h2.congr_fderiv ?_
  ext
  simp [der]
  exact (one_smul ℝ _).symm

lemma der_smooth [IsManifold I4 ∞ M] {u : M → F} {V : (x : M) → TangentSpace I4 x} (hu : ContMDiff I4 𝓘(ℝ, F) ∞ u)
    (hV : ContMDiff I4 I4.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I4 M))) :
    ContMDiff I4 𝓘(ℝ, F) 1 (der u V) := by
  have h1 : ContMDiff I4.tangent 𝓘(ℝ, F).tangent 1 (tangentMap I4 𝓘(ℝ, F) u) :=
    hu.contMDiff_tangentMap (by norm_num; exact WithTop.coe_le_coe.mpr le_top)
  exact (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp (h1.comp hV)

variable [IsManifold I4 ∞ M] [CompactSpace M] [T2Space M]

lemma unif [FiniteDimensional ℝ F] [Nonempty M] {e : M → F} (he : ContMDiff I4 𝓘(ℝ, F) ∞ e) (hj : Injective e)
    {V : (x : M) → TangentSpace I4 x} (hV : ContMDiff I4 I4.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I4 M)))
    {K : ℝ≥0} (hK : ∀ x y, ‖der e V x - der e V y‖ ≤ K * ‖e x - e y‖) :
    ∃ ε > 0, ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ V (Ioo (-ε) ε) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have : IsManifold I4 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hl : LipschitzOnWith K (fun z => der e V (invFun e z)) (range e) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [leftInverse_invFun hj x, leftInverse_invFun hj y, dist_eq_norm]; exact hK x y
  obtain ⟨G, hG, hGe⟩ := hl.extend_finite_dimension
  set K' := lipschitzExtensionConstant F * K
  have hGe' : ∀ x, G (e x) = der e V x := fun x => by
    rw [← hGe ⟨x, rfl⟩]; simp only [leftInverse_invFun hj x]
  obtain ⟨B, hB⟩ := (isCompact_range (der_smooth he hV).continuous).isBounded.exists_norm_le
  have hB' : ∀ x, ‖G (e x)‖ ≤ B := fun x => hGe' x ▸ hB _ ⟨x, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' (Classical.arbitrary M))
  have hP : 0 < B + K' + 1 := by positivity
  refine ⟨(B + K' + 1)⁻¹, inv_pos.mpr hP, fun x => ?_⟩
  set ε := (B + K' + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr hP
  have hp : IsPicardLindelof (fun _ => G) (tmin := -ε) (tmax := ε) ⟨0, by constructor <;> linarith⟩ (e x) 1 0
      ⟨B + K', by positivity⟩ K' := by
    refine IsPicardLindelof.of_time_independent (fun z hz => ?_) hG.lipschitzOnWith ?_
    · have h1 := hG.dist_le_mul z (e x)
      have h2 : dist z (e x) ≤ 1 := by simpa using hz
      have h3 := norm_le_norm_add_norm_sub' (G z) (G (e x))
      rw [dist_eq_norm] at h1
      have h4 : (K' : ℝ) * dist z (e x) ≤ K' * 1 := by gcongr
      change ‖G z‖ ≤ B + K'
      linarith [hB' x]
    · simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_one, NNReal.coe_zero]
      change (B + K') * ε ≤ 1
      have : (B + K' + 1) * ε = 1 := mul_inv_cancel₀ hP.ne'
      linarith
  obtain ⟨α, h0, hα⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd : ∀ t ∈ Ioo (-ε) ε, HasDerivAt α (G (α t)) t := fun t ht =>
    (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have key : ∀ t ∈ Ioo (-ε) ε, α t ∈ range e → (∀ᶠ s in 𝓝 t, α s ∈ range e) ∧
      IsMIntegralCurveAt (fun s => invFun e (α s)) V t := by
    rintro t ht ⟨y, hy⟩
    obtain ⟨γ, g0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := I4) t (hV.contMDiffAt (x := y))
    have h1 : ∀ᶠ s in 𝓝 t, HasDerivAt (e ∘ γ) (G ((e ∘ γ) s)) s := hγ.mono fun s hs => by
      have := curve_deriv ((he.mdifferentiable (by simp)) (γ s)) hs
      rwa [← hGe'] at this
    have h2 : α =ᶠ[𝓝 t] e ∘ γ := ODE_solution_unique_of_eventually (v := fun _ => G) (s := fun _ => univ)
      (Eventually.of_forall fun _ => hG.lipschitzOnWith)
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => ⟨hd s hs, trivial⟩) (h1.mono fun s hs => ⟨hs, trivial⟩)
      (by rw [← hy, comp_apply, g0])
    refine ⟨h2.mono fun s hs => ⟨γ s, hs.symm⟩, ?_⟩
    have h3 : (fun s => invFun e (α s)) =ᶠ[𝓝 t] γ := h2.mono fun s hs => by
      change invFun e (α s) = _; rw [hs]; exact leftInverse_invFun hj _
    filter_upwards [hγ, h3.eventually_nhds] with s hs hs'
    rw [hs'.self_of_nhds]
    exact hs.congr_of_eventuallyEq hs'
  have hsub : Ioo (-ε) ε ⊆ {t | t ∈ Ioo (-ε) ε ∧ α t ∈ range e} := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset ?_ ⟨0, ?_⟩ ?_
    · exact isOpen_iff_mem_nhds.mpr fun t ht => Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1) (key t ht.1 ht.2).1
    · have : (0:ℝ) ∈ Ioo (-ε) ε := by constructor <;> linarith
      exact ⟨this, this, x, h0.symm⟩
    · rintro t ⟨ht, hI⟩
      refine ⟨hI, ?_⟩
      have h1 := (hd t hI).continuousAt.continuousWithinAt (s := {t | t ∈ Ioo (-ε) ε ∧ α t ∈ range e})
      have h2 := h1.mem_closure ht (t := range e) fun s hs => hs.2
      rwa [(isCompact_range he.continuous).isClosed.closure_eq] at h2
  refine ⟨fun s => invFun e (α s), ?_, IsMIntegralCurveAt.isMIntegralCurveOn fun t ht => (key t ht (hsub ht).2).2⟩
  change invFun e (α 0) = x
  rw [h0]; exact leftInverse_invFun hj x

/-- a global flow, Lipschitz at each time for the metric induced by an embedding -/
structure Flow (V : (x : M) → TangentSpace I4 x) (e : M → F) where
  φ : ℝ → M → M
  zero : ∀ x, φ 0 x = x
  add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  cont : Continuous fun p : ℝ × M => φ p.1 p.2
  curve : ∀ x, IsMIntegralCurve (fun t => φ t x) V
  lip : ∀ t, ∃ K : ℝ≥0, ∀ x y, ‖e (φ t x) - e (φ t y)‖ ≤ K * ‖e x - e y‖

lemma gron {G : F → F} {K : ℝ≥0} (hG : LipschitzWith K G) {a b : ℝ → F} (ha : ∀ t, HasDerivAt a (G (a t)) t)
    (hb : ∀ t, HasDerivAt b (G (b t)) t) (t : ℝ) : ‖a t - b t‖ ≤ Real.exp (K * |t|) * ‖a 0 - b 0‖ := by
  rcases le_total 0 t with h | h
  · have := dist_le_of_trajectories_ODE (v := fun _ => G) (a := 0) (b := t) (fun _ => hG) (HasDerivAt.continuousOn fun s _ => ha s)
      (fun s _ => (ha s).hasDerivWithinAt) (HasDerivAt.continuousOn fun s _ => hb s)
      (fun s _ => (hb s).hasDerivWithinAt) le_rfl t ⟨h, le_rfl⟩
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
    rw [abs_of_nonneg h, mul_comm]; exact this
  · have hG' : LipschitzWith K (fun z => -G z) := hG.neg
    have r : ∀ {c : ℝ → F}, (∀ t, HasDerivAt c (G (c t)) t) → ∀ s, HasDerivAt (fun s => c (-s)) (-G (c (-s))) s :=
      fun hc s => by simpa [Function.comp_def] using (hc (-s)).scomp s (hasDerivAt_neg s)
    have := dist_le_of_trajectories_ODE (v := fun _ z => -G z) (a := 0) (b := -t) (fun _ => hG')
      (HasDerivAt.continuousOn fun s _ => r ha s) (fun s _ => (r ha s).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun s _ => r hb s)
      (fun s _ => (r hb s).hasDerivWithinAt) le_rfl (-t) ⟨by linarith, le_rfl⟩
    simp only [dist_eq_norm, sub_zero, neg_neg, neg_zero] at this
    rw [abs_of_nonpos h, mul_comm]; exact this

theorem flow [FiniteDimensional ℝ F] [Nonempty M] {e : M → F} (he : ContMDiff I4 𝓘(ℝ, F) ∞ e) (hj : Injective e)
    (hi : ∀ p, Injective (mfderiv I4 𝓘(ℝ, F) e p))
    {V : (x : M) → TangentSpace I4 x} (hV : ContMDiff I4 I4.tangent 1 (fun x => (⟨x, V x⟩ : TangentBundle I4 M))) :
    Nonempty (Flow V e) := by
  have : IsManifold I4 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := lip_glob (he.of_le (by exact_mod_cast le_top)) hj hi (der_smooth he hV)
  obtain ⟨ε, hε, h⟩ := unif he hj hV hK
  choose γ h0 hγ using exists_isMIntegralCurve_of_isMIntegralCurveOn hV hε h
  have hl : LipschitzOnWith K (fun z => der e V (invFun e z)) (range e) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp only [leftInverse_invFun hj x, leftInverse_invFun hj y, dist_eq_norm]; exact hK x y
  obtain ⟨G, hG, hGe⟩ := hl.extend_finite_dimension
  have hGe' : ∀ x, G (e x) = der e V x := fun x => by
    rw [← hGe ⟨x, rfl⟩]; simp only [leftInverse_invFun hj x]
  have hd : ∀ x t, HasDerivAt (e ∘ γ x) (G ((e ∘ γ x) t)) t := fun x t => by
    have := curve_deriv ((he.mdifferentiable (by simp)) (γ x t)) (hγ x t)
    rwa [← hGe'] at this
  have hg : ∀ t x y, ‖e (γ x t) - e (γ y t)‖ ≤ Real.exp ((lipschitzExtensionConstant F * K : ℝ≥0) * |t|) * ‖e x - e y‖ := fun t x y => by
    have := gron hG (hd x) (hd y) t
    simpa only [comp_apply, h0] using this
  have hem : IsEmbedding e := (he.continuous.isClosedEmbedding hj).isEmbedding
  refine ⟨⟨fun t x => γ x t, h0, fun s t x => ?_, ?_, hγ, fun t => ⟨⟨_, (Real.exp_pos _).le⟩, fun x y => hg t x y⟩⟩⟩
  · have := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hV ((hγ x).comp_add t) (hγ (γ x t)) (by simp [h0])
    exact congrFun this s
  · rw [hem.continuous_iff, continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have c1 : Tendsto (fun p : ℝ × M => Real.exp ((lipschitzExtensionConstant F * K : ℝ≥0) * |p.1|) * ‖e p.2 - e x‖ + ‖e (γ x p.1) - e (γ x t)‖)
        (𝓝 (t, x)) (𝓝 0) := by
      have c2 : Continuous fun p : ℝ × M => Real.exp ((lipschitzExtensionConstant F * K : ℝ≥0) * |p.1|) * ‖e p.2 - e x‖ + ‖e (γ x p.1) - e (γ x t)‖ := by
        have a := he.continuous; have b := (hγ x).continuous
        fun_prop
      have := c2.tendsto (t, x); simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) c1
    have := hg p.1 p.2 x
    exact (norm_sub_le_norm_sub_add_norm_sub _ (e (γ x p.1)) _).trans (add_le_add this le_rfl)
end Mid
end

/-! ### Part: Gp -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal unitInterval

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- covered by countably many pieces of Lipschitz images of `ℝ^m` -/
def Thin (E : M → F) (m : ℕ) (S : Set M) : Prop :=
  ∃ (T : ℕ → Set (Fin m → ℝ)) (g : ℕ → (Fin m → ℝ) → M),
    (∀ n, ∃ K : ℝ≥0, ∀ s ∈ T n, ∀ t ∈ T n, ‖E (g n s) - E (g n t)‖ ≤ K * ‖s - t‖) ∧ S ⊆ ⋃ n, g n '' T n

variable {K : Type} [MetricSpace K]

lemma generic_vec [Nonempty K] {E : M → F} {m k : ℕ} (hmk : m + k < 4) {S : Set M} (hS : Thin E m S)
    {c : M → E4} {U : Set M} {L : ℝ≥0} (hc : ∀ x ∈ U, ∀ y ∈ U, ‖c x - c y‖ ≤ L * ‖E x - E y‖)
    {p : K → E4} {P : ℝ≥0} (hp : LipschitzWith P p) {ι : K → Fin k → ℝ} {C : ℝ≥0} (hι : AntilipschitzWith C ι)
    {ε : ℝ} (hε : 0 < ε) : ∃ v : E4, ‖v‖ < ε ∧ ∀ s, ∀ x ∈ S ∩ U, c x ≠ p s + v := by
  obtain ⟨T, g, hg, hSg⟩ := hS
  let q : ℕ → (Fin m → ℝ) × (Fin k → ℝ) → E4 := fun n z => c (g n z.1) - p (invFun ι z.2)
  let D : ℕ → Set ((Fin m → ℝ) × (Fin k → ℝ)) := fun n => {z | z.1 ∈ T n ∧ g n z.1 ∈ U ∧ z.2 ∈ range ι}
  have hinv : LeftInverse (invFun ι) ι := leftInverse_invFun hι.injective
  have h1 : ∀ n, dimH (q n '' D n) ≤ (m + k : ℕ) := fun n => by
    obtain ⟨G, hG⟩ := hg n
    have hl : LipschitzOnWith (L * G + P * C) (q n) (D n) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro ⟨t, _⟩ ⟨ht, hu, ⟨a, rfl⟩⟩ ⟨t', _⟩ ⟨ht', hu', ⟨b, rfl⟩⟩
      simp only [q, hinv a, hinv b] at *
      have e1 : ‖t - t'‖ ≤ dist (t, ι a) (t', ι b) := by rw [← dist_eq_norm]; exact le_max_left _ _
      have e2 : dist (ι a) (ι b) ≤ dist (t, ι a) (t', ι b) := le_max_right _ _
      have e3 := hp.dist_le_mul a b
      have e4 := hι.le_mul_dist a b
      have e5 := (hc _ hu _ hu').trans (mul_le_mul_of_nonneg_left (hG t ht t' ht') L.2)
      rw [dist_eq_norm] at e3
      calc dist (c (g n t) - p a) (c (g n t') - p b) = ‖(c (g n t) - c (g n t')) - (p a - p b)‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖c (g n t) - c (g n t')‖ + ‖p a - p b‖ := norm_sub_le _ _
        _ ≤ L * (G * dist (t, ι a) (t', ι b)) + P * (C * dist (t, ι a) (t', ι b)) := by
            refine add_le_add (e5.trans ?_) (e3.trans ?_)
            · gcongr
            · gcongr; exact e4.trans (by gcongr)
        _ = _ := by push_cast; ring
    refine hl.dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
    rw [Real.dimH_univ_eq_finrank]; simp
  have h2 : dimH (⋃ n, q n '' D n) < 4 := by
    rw [dimH_iUnion]
    exact (iSup_le h1).trans_lt (by exact_mod_cast hmk)
  by_contra! hcon
  have h3 : Metric.ball (0 : E4) ε ⊆ ⋃ n, q n '' D n := fun v hv => by
    obtain ⟨s, x, ⟨hx, hU⟩, e⟩ := hcon v (by simpa using hv)
    obtain ⟨n, t, ht, rfl⟩ := mem_iUnion.mp (hSg hx)
    refine mem_iUnion.mpr ⟨n, (t, ι s), ⟨ht, hU, s, rfl⟩, ?_⟩
    simp only [q, hinv s, e]; abel
  have h4 := Real.dimH_of_nonempty_interior (s := ⋃ n, q n '' D n)
    ⟨0, interior_mono h3 (by rw [Metric.isOpen_ball.interior_eq]; simpa using hε)⟩
  rw [h4] at h2; simp at h2

variable [CompactSpace K]

/-- Lipschitz maps are dense -/
lemma lip_dense (u : C(K, E4)) {ε : ℝ} (hε : 0 < ε) : ∃ (p : K → E4) (P : ℝ≥0), LipschitzWith P p ∧ ∀ s, ‖p s - u s‖ < ε := by
  let A : Subalgebra ℝ C(K, ℝ) :=
    { carrier := {f | ∃ P, LipschitzWith P f}
      mul_mem' := by
        rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩
        refine ⟨‖f‖₊ * Q + ‖g‖₊ * P, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
        have a1 := hP.dist_le_mul x y; have a2 := hQ.dist_le_mul x y
        rw [dist_eq_norm] at a1 a2
        calc dist ((f * g) x) ((f * g) y) = ‖f x * (g x - g y) + (f x - f y) * g y‖ := by
              rw [dist_eq_norm]; congr 1; simp only [ContinuousMap.mul_apply]; ring
          _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ ≤ ‖f‖ * (Q * dist x y) + (P * dist x y) * ‖g‖ := by
              gcongr
              · exact f.norm_coe_le_norm x
              · exact g.norm_coe_le_norm y
          _ = _ := by push_cast; ring
      add_mem' := by rintro f g ⟨P, hP⟩ ⟨Q, hQ⟩; exact ⟨P + Q, hP.add hQ⟩
      algebraMap_mem' := fun r => ⟨0, LipschitzWith.const r⟩ }
  have hA : A.SeparatesPoints := fun x y hxy =>
    ⟨_, ⟨⟨fun z => dist z x, by fun_prop⟩, ⟨1, LipschitzWith.dist_left x⟩, rfl⟩, by simpa using (dist_ne_zero.mpr hxy.symm).symm⟩
  have h : ∀ i : Fin 4, ∃ g : A, ∀ s, ‖(g : K → ℝ) s - u s i‖ < ε / 2 := fun i =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hA (fun s => u s i)
      (by have := u.continuous; fun_prop) _ (by positivity)
  choose g hg using h
  choose P hP using fun i => (g i).2
  have hpi : LipschitzWith (∑ i, P i) (fun s => fun i => (g i : K → ℝ) s) := by
    refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).mpr fun i => ((hP i).dist_le_mul x y).trans ?_
    gcongr; exact_mod_cast Finset.single_le_sum (f := P) (fun _ _ => zero_le) (Finset.mem_univ i)
  refine ⟨fun s => WithLp.toLp 2 fun i => (g i : K → ℝ) s, _, (PiLp.lipschitzWith_toLp 2 _).comp hpi, fun s => ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε, Fin.sum_univ_four]
  have hq : ∀ i, ‖(WithLp.toLp 2 (fun i => (g i : K → ℝ) s) - u s : E4) i‖ ^ 2 < (ε / 2) ^ 2 := fun i => by
    have := hg i s
    exact pow_lt_pow_left₀ (by simpa using this) (norm_nonneg _) two_ne_zero
  linarith [hq 0, hq 1, hq 2, hq 3]

lemma robust [CompactSpace M] {E : M → F} (hE : Continuous E) (hj : Injective E) [T2Space M] (h : C(K, M)) {Q : Set K} (hQ : IsCompact Q) {O : Set M}
    (hO : IsOpen O) (hh : MapsTo h Q O) : ∃ η > 0, ∀ h' : K → M, (∀ s, ‖E (h' s) - E (h s)‖ < η) → ∀ s ∈ Q, h' s ∈ O := by
  have h1 : IsOpen (E '' Oᶜ)ᶜ := (hO.isClosed_compl.isCompact.image hE).isClosed.isOpen_compl
  obtain ⟨δ, hδ, hs⟩ := (hQ.image (hE.comp h.continuous)).exists_thickening_subset_open h1 (by
    rintro _ ⟨s, hs, rfl⟩ ⟨y, hy, e⟩
    exact hy (hj e ▸ hh hs))
  refine ⟨δ, hδ, fun h' hh' s hsQ => ?_⟩
  by_contra hc
  exact hs (Metric.mem_thickening_iff.mpr ⟨_, ⟨s, hsQ, rfl⟩, by rw [dist_eq_norm]; exact hh' s⟩) ⟨h' s, hc, rfl⟩

/-- one chart patch -/
lemma patch [Nonempty K] [CompactSpace M] [T2Space M] {E : M → F} (hE : Continuous E) {m k : ℕ} (hmk : m + k < 4) {S : Set M}
    (hS : Thin E m S) {ι : K → Fin k → ℝ} {C : ℝ≥0} (hι : AntilipschitzWith C ι)
    (c : OpenPartialHomeomorph M E4) {z : E4} {r : ℝ} (hb : Metric.closedBall z r ⊆ c.target) {L : ℝ≥0}
    (hL : ∀ x ∈ c.source ∩ c ⁻¹' Metric.ball z r, ∀ y ∈ c.source ∩ c ⁻¹' Metric.ball z r, ‖c x - c y‖ ≤ L * ‖E x - E y‖)
    (h : C(K, M)) {Q Q' : Set K} (hQ : IsCompact Q) (hQ' : IsCompact Q') (hQQ : Q ⊆ interior Q')
    (hh : MapsTo h Q' (c.source ∩ c ⁻¹' Metric.ball z r)) {η : ℝ} (hη : 0 < η) :
    ∃ (h' : C(K, M)) (H : ContinuousMap.Homotopy h h'), (∀ t, ∀ s ∉ Q', H (t, s) = h s) ∧
      (∀ s, ‖E (h' s) - E (h s)‖ < η) ∧ ∀ s ∈ Q, h' s ∉ S := by
  classical
  rcases Q'.eq_empty_or_nonempty with he | ⟨s0, hs0⟩
  · have : Q = ∅ := subset_eq_empty (hQQ.trans interior_subset) he
    exact ⟨h, ContinuousMap.Homotopy.refl h, fun t s _ => rfl, fun s => by simpa using hη, by simp [this]⟩
  have hc1 : ContinuousOn (fun s => c (h s)) Q' :=
    c.continuousOn.comp h.continuous.continuousOn fun s hs => (hh hs).1
  have hsy : ContinuousOn c.symm (Metric.closedBall z r) := c.continuousOn_symm.mono hb
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall z r).uniformContinuousOn_of_continuous (hE.comp_continuousOn hsy)) η hη
  obtain ⟨δ', hδ', hth⟩ := (hQ'.image_of_continuousOn hc1).exists_thickening_subset_open (Metric.isOpen_ball (x := z) (ε := r))
    (by rintro _ ⟨s, hs, rfl⟩; exact (hh hs).2)
  set ε := min δ δ'
  have hε : 0 < ε := lt_min hδ hδ'
  have : CompactSpace Q' := isCompact_iff_compactSpace.mp hQ'
  have : Nonempty Q' := ⟨⟨s0, hs0⟩⟩
  obtain ⟨p, P, hp, hpu⟩ := lip_dense (K := Q') ⟨fun s => c (h s), continuousOn_iff_continuous_domRestrict.mp hc1⟩ (half_pos hε)
  obtain ⟨v, hv, hgen⟩ := generic_vec (K := Q') hmk hS hL hp (hι.comp (AntilipschitzWith.subtype_coe Q')) (half_pos hε)
  obtain ⟨l, l0, l1, lI⟩ := exists_continuous_zero_one_of_isClosed (s := (interior Q')ᶜ) (t := Q) isOpen_interior.isClosed_compl
    hQ.isClosed (disjoint_left.mpr fun x hx hxQ => hx (hQQ hxQ))
  let w : K → E4 := fun s => if hs : s ∈ Q' then p ⟨s, hs⟩ + v - c (h s) else 0
  have hw : ContinuousOn w Q' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Q'.domRestrict w = fun s : Q' => p s + v - c (h s) := by
      funext s; simp only [w, Set.domRestrict_apply, dif_pos s.2]
    rw [this]
    exact (hp.continuous.add continuous_const).sub (continuousOn_iff_continuous_domRestrict.mp hc1)
  have hwn : ∀ s, ‖w s‖ < ε := fun s => by
    by_cases hs : s ∈ Q'
    · simp only [w, dif_pos hs]
      have := hpu ⟨s, hs⟩
      have e : p ⟨s, hs⟩ + v - c (h s) = (p ⟨s, hs⟩ - c (h s)) + v := by abel
      rw [e]
      exact (norm_add_le _ _).trans_lt (by change ‖p ⟨s, hs⟩ - c (h s)‖ < _ at this; linarith)
    · simpa only [w, dif_neg hs, norm_zero] using hε
  have hin : ∀ s ∈ Q', ∀ a ∈ Icc (0:ℝ) 1, c (h s) + a • w s ∈ Metric.ball z r ∧ ‖a • w s‖ < ε := fun s hs a ha => by
    have : ‖a • w s‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt (hwn s)
    exact ⟨hth (Metric.mem_thickening_iff.mpr ⟨_, ⟨s, hs, rfl⟩, by
      rw [dist_eq_norm, add_sub_cancel_left]; exact this.trans_le (min_le_right _ _)⟩), this⟩
  let G : I × K → M := fun q => if q.2 ∈ Q' then c.symm (c (h q.2) + ((q.1 : ℝ) * l q.2) • w q.2) else h q.2
  have hm : ∀ (t : I) s, (t : ℝ) * l s ∈ Icc (0:ℝ) 1 := fun t s =>
    ⟨mul_nonneg t.2.1 (lI s).1, mul_le_one₀ t.2.2 (lI s).1 (lI s).2⟩
  have hz : ∀ t s, l s = 0 → G (t, s) = h s := fun t s hs => by
    by_cases h1 : s ∈ Q'
    · simp only [G, if_pos h1, hs, mul_zero, zero_smul, add_zero]; exact c.left_inv (hh h1).1
    · simp only [G, if_neg h1]
  have hG : Continuous G := by
    have h1 : ContinuousOn G (univ ×ˢ Q') := by
      have : ContinuousOn (fun q : I × K => c.symm (c (h q.2) + ((q.1 : ℝ) * l q.2) • w q.2)) (univ ×ˢ Q') := by
        refine hsy.comp ?_ fun q hq => Metric.ball_subset_closedBall (hin q.2 hq.2 _ (hm q.1 q.2)).1
        have a1 : ContinuousOn (fun q : I × K => c (h q.2)) (univ ×ˢ Q') := hc1.comp continuous_snd.continuousOn fun q hq => hq.2
        have a2 : ContinuousOn (fun q : I × K => w q.2) (univ ×ˢ Q') := hw.comp continuous_snd.continuousOn fun q hq => hq.2
        have a3 : Continuous fun q : I × K => (q.1 : ℝ) * l q.2 := by have := l.continuous; fun_prop
        exact a1.add (a3.continuousOn.smul a2)
      exact this.congr fun q hq => if_pos hq.2
    have h2 : ContinuousOn G (univ ×ˢ (interior Q')ᶜ) :=
      (h.continuous.comp continuous_snd).continuousOn.congr fun q hq => hz q.1 q.2 (l0 hq.2)
    rw [← continuousOn_univ]
    refine (h1.union_of_isClosed h2 (isClosed_univ.prod hQ'.isClosed) (isClosed_univ.prod isOpen_interior.isClosed_compl)).mono ?_
    rintro ⟨t, s⟩ -
    by_cases hs : s ∈ Q'
    · exact Or.inl ⟨trivial, hs⟩
    · exact Or.inr ⟨trivial, fun h => hs (interior_subset h)⟩
  have hcl : ∀ t s, ‖E (G (t, s)) - E (h s)‖ < η := fun t s => by
    by_cases hs : s ∈ Q'
    · obtain ⟨b1, b2⟩ := hin s hs _ (hm t s)
      have := hu _ (Metric.ball_subset_closedBall b1) _ (Metric.ball_subset_closedBall (hh hs).2)
        (by rw [dist_eq_norm, add_sub_cancel_left]; exact b2.trans_le (min_le_left _ _))
      rw [dist_eq_norm] at this
      simp only [comp_apply, c.left_inv (hh hs).1] at this
      simpa only [G, if_pos hs] using this
    · simpa only [G, if_neg hs, sub_self, norm_zero] using hη
  refine ⟨⟨fun s => G (1, s), by fun_prop⟩, ⟨⟨G, hG⟩, fun s => ?_, fun s => rfl⟩, fun t s hs => if_neg hs, fun s => hcl 1 s, fun s hs hS' => ?_⟩
  · by_cases h1 : s ∈ Q'
    · simp only [G, if_pos h1]; simpa using c.left_inv (hh h1).1
    · simp only [G, if_neg h1]
  · have hs' : s ∈ Q' := interior_subset (hQQ hs)
    have e : G (1, s) = c.symm (p ⟨s, hs'⟩ + v) := by
      have : l s = 1 := l1 hs
      simp only [G, if_pos hs', this, w, dif_pos hs']; simp
    have b1 := (hin s hs' 1 (by simp)).1
    have e2 : c (h s) + (1:ℝ) • w s = p ⟨s, hs'⟩ + v := by simp only [w, dif_pos hs']; simp
    rw [e2] at b1
    have b2 : p ⟨s, hs'⟩ + v ∈ c.target := hb (Metric.ball_subset_closedBall b1)
    change G (1, s) ∈ S at hS'
    rw [e] at hS'
    exact hgen ⟨s, hs'⟩ _ ⟨hS', c.map_target b2, by rw [mem_preimage, c.right_inv b2]; exact b1⟩ (c.right_inv b2)

/-- general position: a map of a small-dimensional compact space can be moved off a thin closed set -/
theorem gp [IsManifold I4 ∞ M] [FiniteDimensional ℝ F] [CompactSpace M] [T2Space M] {E : M → F} (hE : ContMDiff I4 𝓘(ℝ, F) ∞ E) (hj : Injective E)
    (hi : ∀ p, Injective (mfderiv I4 𝓘(ℝ, F) E p)) {m k : ℕ} (hmk : m + k < 4) {S : Set M} (hSc : IsClosed S)
    (hS : Thin E m S) {ι : K → Fin k → ℝ} {C : ℝ≥0} (hι : AntilipschitzWith C ι) (h : C(K, M)) {A : Set K} (hAc : IsClosed A)
    (hA : ∀ a ∈ A, h a ∉ S) : ∃ h' : C(K, M), Nonempty (h.HomotopyRel h' A) ∧ ∀ s, h' s ∉ S := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨h, ⟨ContinuousMap.HomotopyRel.refl h A⟩, fun s => hK.elim s⟩
  have : IsManifold I4 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hq : ∀ q : M, ∃ r > 0, Metric.closedBall (chartAt E4 q q) r ⊆ (chartAt E4 q).target ∧ ∃ L : ℝ≥0,
      ∀ x ∈ (chartAt E4 q).source ∩ chartAt E4 q ⁻¹' Metric.ball (chartAt E4 q q) r,
      ∀ y ∈ (chartAt E4 q).source ∩ chartAt E4 q ⁻¹' Metric.ball (chartAt E4 q q) r, ‖chartAt E4 q x - chartAt E4 q y‖ ≤ L * ‖E x - E y‖ := fun q => by
    obtain ⟨U, hU, L, hL⟩ := lip_loc (g := chartAt E4 q) ((hE.contMDiffAt (x := q)).of_le (by exact_mod_cast le_top)) (hi q)
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source E4 q))
    have h1 : (chartAt E4 q).target ∩ (chartAt E4 q).symm ⁻¹' U ∈ 𝓝 (chartAt E4 q q) := by
      refine inter_mem ((chartAt E4 q).open_target.mem_nhds (mem_chart_target E4 q)) ?_
      refine ((chartAt E4 q).continuousAt_symm (mem_chart_target E4 q)).preimage_mem_nhds ?_
      rwa [(chartAt E4 q).left_inv (mem_chart_source E4 q)]
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h1
    have h2 : ∀ x ∈ (chartAt E4 q).source ∩ chartAt E4 q ⁻¹' Metric.ball (chartAt E4 q q) r, x ∈ U := fun x hx => by
      have := (hb (Metric.ball_subset_closedBall hx.2)).2
      rwa [mem_preimage, (chartAt E4 q).left_inv hx.1] at this
    exact ⟨r, hr, fun y hy => (hb hy).1, L, fun x hx y hy => hL x (h2 x hx) y (h2 y hy)⟩
  choose r hr hb L hL using hq
  let U : M → Set M := fun q => (chartAt E4 q).source ∩ chartAt E4 q ⁻¹' Metric.ball (chartAt E4 q q) (r q)
  have hUo : ∀ q, IsOpen (U q) := fun q => (chartAt E4 q).isOpen_inter_preimage Metric.isOpen_ball
  have hUq : ∀ q, q ∈ U q := fun q => ⟨mem_chart_source E4 q, Metric.mem_ball_self (hr q)⟩
  obtain ⟨A1, hA1, hAA, hA1S⟩ := exists_compact_between hAc.isCompact (hSc.isOpen_compl.preimage h.continuous) (fun a ha => hA a ha)
  have hx : ∀ s : K, ∃ Q Q' : Set K, s ∉ interior A1 → IsCompact Q ∧ IsCompact Q' ∧ Q ⊆ interior Q' ∧ s ∈ interior Q ∧
      MapsTo h Q' (U (h s)) ∧ ∀ a ∈ A, a ∉ Q' := fun s => by
    by_cases hs : s ∈ interior A1
    · exact ⟨∅, ∅, fun h => (h hs).elim⟩
    obtain ⟨Q', c1, c2, c3⟩ := exists_compact_subset (((hUo (h s)).preimage h.continuous).inter hAc.isOpen_compl)
      (x := s) ⟨hUq _, fun ha => hs (hAA ha)⟩
    obtain ⟨Q, d1, d2, d3⟩ := exists_compact_subset isOpen_interior c2
    exact ⟨Q, Q', fun _ => ⟨d1, c1, d3, d2, fun x hx => (c3 hx).1, fun a ha hx => (c3 hx).2 ha⟩⟩
  choose Q Q' hQ using hx
  have ind : ∀ t : Finset K, (∀ s ∈ t, s ∉ interior A1) → ∀ η > 0, ∃ h' : C(K, M), Nonempty (h.HomotopyRel h' A) ∧
      (∀ s, ‖E (h' s) - E (h s)‖ < η) ∧ ∀ j ∈ t, ∀ s ∈ Q j, h' s ∉ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ η hη => ⟨h, ⟨ContinuousMap.HomotopyRel.refl h A⟩, fun s => by simpa using hη, by simp⟩
    | insert j t hj' ih =>
      intro ht η hη
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hQ j (ht j (Finset.mem_insert_self _ _))
      obtain ⟨η1, h1, H1⟩ := robust hE.continuous hj h c2 (hUo (h j)) c5
      obtain ⟨h', ⟨R⟩, n1, n2⟩ := ih (fun s hs => ht s (Finset.mem_insert_of_mem hs)) (min η1 (η / 2)) (lt_min h1 (half_pos hη))
      have hT : IsCompact (⋃ i ∈ t, Q i) := t.isCompact_biUnion fun i hi => (hQ i (ht i (Finset.mem_insert_of_mem hi))).1
      obtain ⟨η2, h2, H2⟩ := robust hE.continuous hj h' hT hSc.isOpen_compl (fun s hs => by
        obtain ⟨i, hi, hs⟩ := mem_iUnion₂.mp hs; exact n2 i hi s hs)
      obtain ⟨h'', H, k1, k2, k3⟩ := patch hE.continuous hmk hS hι (chartAt E4 (h j)) (hb (h j)) (hL (h j)) h' c1 c2 c3
        (fun s hs => H1 h' (fun s => (n1 s).trans_le (min_le_left _ _)) s hs) (lt_min h2 (half_pos hη))
      refine ⟨h'', ⟨R.trans ⟨H, fun t a ha => k1 t a (c6 a ha)⟩⟩, fun s => ?_, fun i hi s hs => ?_⟩
      · have a1 := (n1 s).trans_le (min_le_right _ _); have a2 := (k2 s).trans_le (min_le_right _ _)
        exact (norm_sub_le_norm_sub_add_norm_sub _ (E (h' s)) _).trans_lt (by linarith)
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact k3 s hs
        · exact H2 h'' (fun s => (k2 s).trans_le (min_le_left _ _)) s (mem_iUnion₂.mpr ⟨i, hi, hs⟩)
  obtain ⟨t, t1, t2⟩ := (isOpen_interior (s := A1)).isClosed_compl.isCompact.elim_nhds_subcover (fun s => if s ∈ interior A1 then univ else Q s) (fun s hs => by
    rw [if_neg hs]; exact mem_interior_iff_mem_nhds.mp (hQ s hs).2.2.2.1)
  obtain ⟨η, h1, H1⟩ := robust hE.continuous hj h hA1 hSc.isOpen_compl hA1S
  obtain ⟨h', R, n1, n2⟩ := ind t t1 η h1
  refine ⟨h', R, fun s => ?_⟩
  by_cases hs : s ∈ A1
  · exact H1 h' n1 s hs
  · obtain ⟨i, hi, hs'⟩ := mem_iUnion₂.mp (t2 (show s ∈ (interior A1)ᶜ from fun h => hs (interior_subset h)))
    rw [if_neg (t1 i hi)] at hs'
    exact n2 i hi s hs'
end Mid
end

/-! ### Part: Vf -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I4 ∞ M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma e_diff {e : OpenPartialHomeomorph M E4} (he : e ∈ IsManifold.maximalAtlas I4 ∞ M) {x : M} (hx : x ∈ e.source) :
    MDifferentiableAt I4 𝓘(ℝ, E4) e x := (contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)
lemma e_symm_diff {e : OpenPartialHomeomorph M E4} (he : e ∈ IsManifold.maximalAtlas I4 ∞ M) {z : E4} (hz : z ∈ e.target) :
    MDifferentiableAt 𝓘(ℝ, E4) I4 e.symm z := (contMDiffAt_symm_of_mem_maximalAtlas he hz).mdifferentiableAt (by simp)

/-- push a field on `E4` through a chart -/
noncomputable def push (e : OpenPartialHomeomorph M E4) (W : E4 → E4) (x : M) : TangentSpace I4 x :=
  (mfderiv 𝓘(ℝ, E4) I4 e.symm (e x) (W (e x)) : E4)

lemma der_push {e : OpenPartialHomeomorph M E4} (he : e ∈ IsManifold.maximalAtlas I4 ∞ M) {x : M} (hx : x ∈ e.source) {u : M → F}
    (hu : MDifferentiableAt I4 𝓘(ℝ, F) u x) (W : E4 → E4) : der u (push e W) x = fderiv ℝ (u ∘ e.symm) (e x) (W (e x)) := by
  have hz := e.map_source hx
  have h0 := e.left_inv hx
  have hu' : MDifferentiableAt I4 𝓘(ℝ, F) u (e.symm (e x)) := by rwa [h0]
  have h1 := mfderiv_comp (e x) hu' (e_symm_diff he hz)
  have h2 : (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, F) (u ∘ e.symm) (e x) : E4 →L[ℝ] F) (W (e x)) =
    (mfderiv I4 𝓘(ℝ, F) u (e.symm (e x)) : E4 →L[ℝ] F) (mfderiv 𝓘(ℝ, E4) I4 e.symm (e x) (W (e x)) : E4) :=
    DFunLike.congr_fun h1 (W (e x))
  have h3 : ∀ y, y = x → (mfderiv I4 𝓘(ℝ, F) u y : E4 →L[ℝ] F) = (mfderiv I4 𝓘(ℝ, F) u x : E4 →L[ℝ] F) := by rintro _ rfl; rfl
  rw [h3 _ h0, mfderiv_eq_fderiv] at h2
  exact h2.symm

lemma crit_iff {e : OpenPartialHomeomorph M E4} (he : e ∈ IsManifold.maximalAtlas I4 ∞ M) {x : M} (hx : x ∈ e.source) {u : M → F}
    (hu : MDifferentiableAt I4 𝓘(ℝ, F) u x) : mfderiv I4 𝓘(ℝ, F) u x = 0 ↔ fderiv ℝ (u ∘ e.symm) (e x) = 0 := by
  have hz := e.map_source hx
  have h0 := e.left_inv hx
  have hu' : MDifferentiableAt I4 𝓘(ℝ, F) u (e.symm (e x)) := by rwa [h0]
  constructor
  · intro h
    ext w
    have := der_push he hx hu (fun _ => w)
    rw [der, h] at this
    exact this.symm
  · intro h
    have h1 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, F) (u ∘ e.symm) (e x) := hu'.comp _ (e_symm_diff he hz)
    have h2 := mfderiv_comp x h1 (e_diff he hx)
    have h3 : (u ∘ e.symm) ∘ e =ᶠ[𝓝 x] u := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp [e.left_inv hy]
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, h] at h2
    rw [h2]; ext w; rfl

lemma push_smooth {e : OpenPartialHomeomorph M E4} (he : e ∈ IsManifold.maximalAtlas I4 ∞ M) {W : E4 → E4} (hW : ContDiff ℝ 1 W) :
    ContMDiffOn I4 I4.tangent 1 (fun x => (⟨x, push e W x⟩ : TangentBundle I4 M)) e.source := by
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin (m := 1)
    (by norm_num; exact WithTop.coe_le_coe.mpr le_top) e.open_target.uniqueMDiffOn
  have h2 : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4).tangent 1 (fun z => (⟨z, W z⟩ : TangentBundle 𝓘(ℝ, E4) E4)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hW
  have h3 := h1.comp (h2.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas he).of_le (by exact_mod_cast le_top)))
    (fun x hx => e.map_source hx)
  refine h3.congr fun x hx => ?_
  have hz := e.map_source hx
  simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen e.open_target hz, push]
  have h4 : ∀ (y : M) (v : E4), y = x → (⟨x, v⟩ : TangentBundle I4 M) = ⟨y, v⟩ := by rintro _ v rfl; rfl
  exact h4 _ _ (e.left_inv hx)

/-- the sign of a coordinate in the Morse normal form -/
def sg (k : Fin 5) (i : Fin 4) : ℝ := if i.val < k.val then -1 else 1
noncomputable def WW (k : Fin 5) (z : E4) : E4 := WithLp.toLp 2 fun i => sg k i * z i

def Mc (f : M → ℝ) (p : M) (k : Fin 5) (e : OpenPartialHomeomorph M E4) : Prop :=
  e ∈ IsManifold.maximalAtlas I4 ∞ M ∧ p ∈ e.source ∧ e p = 0 ∧
    ∀ x ∈ e.source, f x = (k.val : ℝ) + ∑ i : Fin 4, if i.val < k.val then -((e x i) ^ 2) else (e x i) ^ 2

lemma co_cont (i : Fin 4) : Continuous fun z : E4 => z i := (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
lemma co_deriv (i : Fin 4) (z : E4) : HasFDerivAt (fun z : E4 => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ).hasFDerivAt

lemma WW_smooth (k) : ContDiff ℝ 1 (WW k) := by
  rw [contDiff_euclidean]; intro i
  exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ).contDiff

lemma Mc.quad {f : M → ℝ} {p : M} {k} {e : OpenPartialHomeomorph M E4} (h : Mc f p k e) {z : E4} (hz : z ∈ e.target) (w : E4) :
    fderiv ℝ (f ∘ e.symm) z w = ∑ i, sg k i * (2 * z i * w i) := by
  have h1 : f ∘ e.symm =ᶠ[𝓝 z] fun z => (k.val : ℝ) + ∑ i : Fin 4, sg k i * (z i * z i) := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    rw [comp_apply, h.2.2.2 _ (e.map_target hy), e.right_inv hy]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    unfold sg; split_ifs <;> ring
  have h2 : HasFDerivAt (fun z : E4 => (k.val : ℝ) + ∑ i : Fin 4, sg k i * (z i * z i))
      (∑ i, sg k i • (z i • (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ) + z i • (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ))) z := by
    refine HasFDerivAt.const_add _ (HasFDerivAt.fun_sum fun i _ => ?_)
    exact ((co_deriv i z).mul (co_deriv i z)).const_mul _
  rw [h1.fderiv_eq, h2.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change sg k i * (z i * w i + z i * w i) = _; ring

lemma sg_sq (k i) : sg k i * sg k i = 1 := by unfold sg; split_ifs <;> norm_num

lemma Mc.grad {f : M → ℝ} {p : M} {k} {e : OpenPartialHomeomorph M E4} (h : Mc f p k e) {z : E4} (hz : z ∈ e.target) :
    fderiv ℝ (f ∘ e.symm) z (WW k z) = 2 * ‖z‖ ^ 2 := by
  rw [h.quad hz, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change sg k i * (2 * z i * (sg k i * z i)) = _
  rw [Real.norm_eq_abs, sq_abs]
  linear_combination (2 * z i ^ 2) * sg_sq k i

def Cr (f : M → ℝ) : Set M := {p | mfderiv I4 𝓘(ℝ, ℝ) f p = 0}

lemma Mc.crit {f : M → ℝ} (hf : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f) {p : M} {k} {e : OpenPartialHomeomorph M E4} (h : Mc f p k e) {x : M} (hx : x ∈ e.source)
    (hc : x ∈ Cr f) : x = p := by
  have h1 := (crit_iff h.1 hx (hf.mdifferentiable (by simp) x)).mp hc
  have h2 := h.grad (e.map_source hx)
  rw [h1] at h2
  have h3 : e x = 0 := by
    have : ‖e x‖ ^ 2 = 0 := by simpa using h2.symm
    simpa using this
  exact e.injOn hx h.2.1 (h3.trans h.2.2.1.symm)

lemma near_noncrit {f : M → ℝ} (hf : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : x ∉ Cr f) :
    ∃ U ∈ 𝓝 x, ∃ w : E4, U ⊆ (chartAt E4 x).source ∧ ∀ y ∈ U, 0 < der f (push (chartAt E4 x) fun _ => w) y := by
  have he := IsManifold.chart_mem_maximalAtlas (I := I4) (n := ∞) x
  have hs := mem_chart_source E4 x
  have h1 : fderiv ℝ (f ∘ (chartAt E4 x).symm) (chartAt E4 x x) ≠ 0 := fun h => hx ((crit_iff he hs (hf.mdifferentiable (by simp) x)).mpr h)
  obtain ⟨w, hw⟩ : ∃ w, 0 < fderiv ℝ (f ∘ (chartAt E4 x).symm) (chartAt E4 x x) w := by
    by_contra! hc
    refine h1 (ContinuousLinearMap.ext fun w => le_antisymm (hc w) ?_)
    have := hc (-w); rw [map_neg] at this; simpa using this
  have h2 : ContDiffAt ℝ ∞ (f ∘ (chartAt E4 x).symm) (chartAt E4 x x) :=
    contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he (mem_chart_target E4 x)))
  have h3 : ContinuousAt (fun z => fderiv ℝ (f ∘ (chartAt E4 x).symm) z w) (chartAt E4 x x) :=
    (h2.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have h4 := ((chartAt E4 x).continuousAt hs).eventually (h3.eventually (lt_mem_nhds hw))
  refine ⟨_, inter_mem h4 ((chartAt E4 x).open_source.mem_nhds hs), w, inter_subset_right, fun y hy => ?_⟩
  rw [der_push he hy.2 (hf.mdifferentiable (by simp) y)]; exact hy.1

variable [CompactSpace M] [T2Space M]

def Morse (f : M → ℝ) : Prop := ContMDiff I4 𝓘(ℝ, ℝ) ∞ f ∧ ∀ p ∈ Cr f, ∃ k e, Mc f p k e

lemma Morse.fin {f : M → ℝ} (hf : Morse f) : (Cr f).Finite := by
  have := isCompact_univ.induction_on (X := M) (p := fun S => (S ∩ Cr f).Finite) (by simp)
    (fun S T h hT => hT.subset (inter_subset_inter_left _ h)) (fun S T h1 h2 => by rw [union_inter_distrib_right]; exact h1.union h2) ?_
  · simpa using this
  intro x _
  by_cases hx : x ∈ Cr f
  · obtain ⟨k, e, h⟩ := hf.2 x hx
    exact ⟨e.source, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds h.2.1), (finite_singleton x).subset fun y hy => h.crit hf.1 hy.1 hy.2⟩
  · obtain ⟨U, hU, w, hw, h⟩ := near_noncrit hf.1 hx
    refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
    convert finite_empty
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have := h y hy.1
    have h2 : mfderiv I4 𝓘(ℝ, ℝ) f y = 0 := hy.2
    rw [der, h2] at this; exact lt_irrefl (0:ℝ) this

omit [IsManifold I4 ∞ M] [CompactSpace M] [T2Space M] in
lemma conv_pos (φ : E4 →L[ℝ] ℝ) {v w : E4} (h1 : 0 < φ v) (h2 : 0 < φ w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < φ (a • v + b • w) := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab; subst hab; simpa using h2
  · have := mul_pos ha h1; have := mul_nonneg hb h2.le; linarith

theorem field {f : M → ℝ} (hf : Morse f) : ∃ X : (x : M) → TangentSpace I4 x,
    ContMDiff I4 I4.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I4 M)) ∧ (∀ x ∉ Cr f, 0 < der f X x) ∧
    ∀ p ∈ Cr f, ∃ k e, Mc f p k e ∧ ∃ r > 0, Metric.closedBall 0 r ⊆ e.target ∧
      ∀ x ∈ e.source, e x ∈ Metric.closedBall 0 r → der e X x = WW k (e x) := by
  classical
  obtain ⟨U, hU, hd⟩ := hf.fin.t2_separation
  have h1 : ∀ p : M, ∃ (k : Fin 5) (e : OpenPartialHomeomorph M E4) (r : ℝ), p ∈ Cr f → Mc f p k e ∧ 0 < r ∧
      Metric.closedBall 0 r ⊆ e.target ∩ e.symm ⁻¹' U p := fun p => by
    by_cases hp : p ∈ Cr f
    · obtain ⟨k, e, h⟩ := hf.2 p hp
      have h0 : (0 : E4) ∈ e.target := h.2.2.1 ▸ e.map_source h.2.1
      have : e.target ∩ e.symm ⁻¹' U p ∈ 𝓝 (0 : E4) := by
        refine inter_mem (e.open_target.mem_nhds h0) ((e.continuousAt_symm h0).preimage_mem_nhds ?_)
        rw [← h.2.2.1, e.left_inv h.2.1]; exact (hU p).2.mem_nhds (hU p).1
      obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp this
      exact ⟨k, e, r, fun _ => ⟨h, hr, hb⟩⟩
    · exact ⟨0, chartAt E4 p, 0, fun h => (hp h).elim⟩
  choose k e r h using h1
  let N : M → Set M := fun p => (e p).symm '' Metric.closedBall 0 (r p)
  have hNc : ∀ p ∈ Cr f, IsCompact (N p) := fun p hp =>
    (isCompact_closedBall _ _).image_of_continuousOn ((e p).continuousOn_symm.mono fun z hz => ((h p hp).2.2 hz).1)
  have hNU : ∀ p ∈ Cr f, N p ⊆ U p ∩ (e p).source := by
    rintro p hp _ ⟨z, hz, rfl⟩; exact ⟨((h p hp).2.2 hz).2, (e p).map_target ((h p hp).2.2 hz).1⟩
  have hu : ∀ p ∈ Cr f, ∀ q ∈ Cr f, ∀ x ∈ U p, x ∈ U q → p = q := fun p hp q hq x hx hx' => by
    by_contra hne; exact disjoint_left.mp (hd hp hq hne) hx hx'
  let t : (x : M) → Set (TangentSpace I4 x) := fun x => {v | (∀ p ∈ Cr f, x ∈ N p → v = push (e p) (WW (k p)) x) ∧
    (x ∉ Cr f → (0:ℝ) < (mfderiv I4 𝓘(ℝ, ℝ) f x : E4 →L[ℝ] ℝ) v)}
  have H1 : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw a b ha hb hab
    refine ⟨fun p hp hx => ?_, fun hx => ?_⟩
    · rw [hv.1 p hp hx, hw.1 p hp hx, ← add_smul, hab, one_smul]
    · have h1 := hv.2 hx; have h2 := hw.2 hx
      exact conv_pos (mfderiv I4 𝓘(ℝ, ℝ) f x) h1 h2 ha hb hab
  have H2 : ∀ x₀ : M, ∃ O ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I4 x,
      ContMDiffOn I4 I4.tangent 1 (fun x => (⟨x, s x⟩ : TangentBundle I4 M)) O ∧ ∀ y ∈ O, s y ∈ t y := by
    intro x
    by_cases hx : ∃ p ∈ Cr f, x ∈ N p
    · obtain ⟨p, hp, hxp⟩ := hx
      have hm := hNU p hp hxp
      refine ⟨U p ∩ (e p).source, inter_mem ((hU p).2.mem_nhds hm.1) ((e p).open_source.mem_nhds hm.2), push (e p) (WW (k p)),
        (push_smooth (h p hp).1.1 (WW_smooth _)).mono inter_subset_right, fun y hy => ⟨fun q hq hyq => ?_, fun hyc => ?_⟩⟩
      · obtain rfl := hu p hp q hq y hy.1 (hNU q hq hyq).1; rfl
      · have h2 := der_push (h p hp).1.1 hy.2 (hf.1.mdifferentiable (by simp) y) (WW (k p))
        rw [(h p hp).1.grad ((e p).map_source hy.2)] at h2
        have h3 : e p y ≠ 0 := fun h0 => hyc ((e p).injOn hy.2 (h p hp).1.2.1 (h0.trans (h p hp).1.2.2.1.symm) ▸ hp)
        have h4 : 0 < 2 * ‖e p y‖ ^ 2 := by have := norm_pos_iff.mpr h3; positivity
        rw [← h2] at h4; exact h4
    · push Not at hx
      have hxc : x ∉ Cr f := fun hc => hx x hc ⟨0, Metric.mem_closedBall_self (h x hc).2.1.le, by
        rw [← (h x hc).1.2.2.1, (e x).left_inv (h x hc).1.2.1]⟩
      have hcl : IsClosed (⋃ p ∈ Cr f, N p) := hf.fin.isClosed_biUnion fun p hp => (hNc p hp).isClosed
      obtain ⟨O, hO, w, hw, h5⟩ := near_noncrit hf.1 hxc
      refine ⟨O ∩ (⋃ p ∈ Cr f, N p)ᶜ, inter_mem hO (hcl.isOpen_compl.mem_nhds (by simpa using hx)), push (chartAt E4 x) fun _ => w,
        (push_smooth (IsManifold.chart_mem_maximalAtlas x) contDiff_const).mono (inter_subset_left.trans hw), fun y hy => ⟨fun q hq hyq => ?_, fun _ => h5 y hy.1⟩⟩
      exact (hy.2 (mem_iUnion₂.mpr ⟨q, hq, hyq⟩)).elim
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := 1) (I := I4) (F_fiber := E4) (fun x : M => TangentSpace I4 x) t H1 H2
  refine ⟨X, X.contMDiff, fun x hx => (hX x).2 hx, fun p hp => ⟨k p, e p, (h p hp).1, r p, (h p hp).2.1, fun z hz => ((h p hp).2.2 hz).1, fun x hx hx' => ?_⟩⟩
  have h2 := (hX x).1 p hp ⟨_, hx', (e p).left_inv hx⟩
  have h3 := der_push (h p hp).1.1 hx (e_diff (h p hp).1.1 hx) (WW (k p))
  have h4 : (e p) ∘ (e p).symm =ᶠ[𝓝 (e p x)] id := by
    filter_upwards [(e p).open_target.mem_nhds ((e p).map_source hx)] with y hy using (e p).right_inv hy
  rw [h4.fderiv_eq, fderiv_id] at h3
  rw [der, h2]; exact h3
end Mid
end

/-! ### Part: Ret -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I4 ∞ M] [CompactSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Dat (f : M → ℝ) (E : M → F) where
  hf : Morse f
  hE : ContMDiff I4 𝓘(ℝ, F) ∞ E
  hj : Injective E
  hi : ∀ p, Injective (mfderiv I4 𝓘(ℝ, F) E p)
  X : (x : M) → TangentSpace I4 x
  hX : ContMDiff I4 I4.tangent 1 (fun x => (⟨x, X x⟩ : TangentBundle I4 M))
  pos : ∀ x ∉ Cr f, 0 < der f X x
  loc : ∀ p ∈ Cr f, ∃ k e, Mc f p k e ∧ ∃ r > 0, Metric.closedBall 0 r ⊆ e.target ∧
      ∀ x ∈ e.source, e x ∈ Metric.closedBall 0 r → der e X x = WW k (e x)
  Φ : Flow (fun x => (2 - f x) • X x) E

theorem dat [Nonempty M] {f : M → ℝ} (hf : Morse f) : ∃ (N : ℕ) (E : M → EuclideanSpace ℝ (Fin N)), Nonempty (Dat f E) := by
  obtain ⟨N, E, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := I4) (M := M)
  obtain ⟨X, hX, hp, hl⟩ := field hf
  have hV : ContMDiff I4 I4.tangent 1 (fun x => (⟨x, (2 - f x) • X x⟩ : TangentBundle I4 M)) :=
    ContMDiff.smul_section (contMDiff_const.sub (hf.1.of_le (by exact_mod_cast le_top))) hX
  obtain ⟨Φ⟩ := flow h1 h2.injective h3 hV
  exact ⟨N, E, ⟨⟨hf, h1, h2.injective, h3, X, hX, hp, hl, Φ⟩⟩⟩

namespace Dat
variable {f : M → ℝ} {E : M → F} (D : Dat f E)
include D

abbrev φ : ℝ → M → M := D.Φ.φ
lemma fc : Continuous f := D.hf.1.continuous
lemma φc (t : ℝ) : Continuous (D.φ t) := D.Φ.cont.comp (continuous_const.prodMk continuous_id)
lemma φt (x : M) : Continuous (fun t => D.φ t x) := D.Φ.cont.comp (continuous_id.prodMk continuous_const)
lemma φa (s t : ℝ) (x : M) : D.φ s (D.φ t x) = D.φ (s + t) x := (D.Φ.add s t x).symm
lemma φ0 (x : M) : D.φ 0 x = x := D.Φ.zero x

omit D in
lemma der_smul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (u : M → G) (X : (x : M) → TangentSpace I4 x) (a : M → ℝ) (x : M) :
    der u (fun x => a x • X x) x = a x • der u X x :=
  (mfderiv I4 𝓘(ℝ, G) u x : E4 →L[ℝ] G).map_smul (a x) (X x)

lemma dv {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : M → G} {x : M} {t : ℝ}
    (hu : MDifferentiableAt I4 𝓘(ℝ, G) u (D.φ t x)) :
    HasDerivAt (fun t => u (D.φ t x)) ((2 - f (D.φ t x)) • der u D.X (D.φ t x)) t := by
  have := curve_deriv (γ := fun t => D.φ t x) (V := fun x => (2 - f x) • D.X x) hu (D.Φ.curve x t)
  rwa [der_smul] at this

lemma fixed {c : M} (hc : f c = 2) (t : ℝ) : D.φ t c = c := by
  have : IsManifold I4 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hV : ContMDiff I4 I4.tangent 1 (fun x => (⟨x, (2 - f x) • D.X x⟩ : TangentBundle I4 M)) :=
    ContMDiff.smul_section (contMDiff_const.sub (D.hf.1.of_le (by exact_mod_cast le_top))) D.hX
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hV (D.Φ.curve c)
    (isMIntegralCurve_const (x := c) (v := fun x => (2 - f x) • D.X x) (by simp [hc])) (D.φ0 c)
  exact congrFun h t

lemma ne2 {x : M} (hx : f x ≠ 2) (t : ℝ) : f (D.φ t x) ≠ 2 := fun h => hx (by
  have h1 := D.fixed h (-t)
  rw [D.φa, neg_add_cancel, D.φ0] at h1
  rw [h1]; exact h)

lemma sign (x : M) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ t, 0 ≤ σ * (2 - f (D.φ t x))) ∧ (f x ≠ 2 → ∀ t, 0 < σ * (2 - f (D.φ t x))) := by
  by_cases hx : f x = 2
  · exact ⟨1, Or.inl rfl, fun t => by rw [D.fixed hx, hx]; simp, fun h => (h hx).elim⟩
  have hc : Continuous fun t => 2 - f (D.φ t x) := continuous_const.sub (D.fc.comp (D.φt x))
  have hn : ∀ t, 2 - f (D.φ t x) ≠ 0 := fun t h => D.ne2 hx t (by linarith)
  have hs : (∀ t, 0 < 2 - f (D.φ t x)) ∨ ∀ t, 2 - f (D.φ t x) < 0 := by
    by_contra! h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, ha⟩ ⟨b, hb⟩
    exact hn t ht
  rcases hs with h | h
  · exact ⟨1, Or.inl rfl, fun t => by linarith [h t], fun _ t => by linarith [h t]⟩
  · exact ⟨-1, Or.inr rfl, fun t => by linarith [h t], fun _ t => by linarith [h t]⟩

/-- distance of the height to the middle level -/
def U (x : M) (t : ℝ) : ℝ := |2 - f (D.φ t x)|

lemma U_deriv (x : M) (t : ℝ) : HasDerivAt (D.U x) (-(D.U x t * der f D.X (D.φ t x))) t := by
  obtain ⟨σ, h1, h2, -⟩ := D.sign x
  have h3 : ∀ t, D.U x t = σ * (2 - f (D.φ t x)) := fun t => by
    rw [U, ← abs_of_nonneg (h2 t), abs_mul]
    rcases h1 with rfl | rfl <;> simp
  have h4 := ((D.dv (D.hf.1.mdifferentiable (by simp) (D.φ t x))).const_sub 2).const_mul σ
  rw [show D.U x = fun t => σ * (2 - f (D.φ t x)) from funext h3]
  refine h4.congr_deriv ?_
  simp only [smul_eq_mul]; ring

lemma D_nonneg (x : M) : 0 ≤ der f D.X x := by
  by_cases hx : x ∈ Cr f
  · have h : mfderiv I4 𝓘(ℝ, ℝ) f x = 0 := hx
    rw [der, h]; exact le_refl (0:ℝ)
  · exact (D.pos x hx).le

lemma U_nonneg (x t) : 0 ≤ D.U x t := abs_nonneg _
lemma U_anti (x : M) : Antitone (D.U x) :=
  antitone_of_hasDerivAt_nonpos (D.U_deriv x) fun t => neg_nonpos.mpr (mul_nonneg (D.U_nonneg x t) (D.D_nonneg _))
lemma U_add (x s t) : D.U (D.φ t x) s = D.U x (s + t) := by rw [U, U, D.φa]

lemma Dc : Continuous (der f D.X) := (der_smooth D.hf.1 D.hX).continuous
lemma Ec : Continuous E := D.hE.continuous
lemma Ei : IsInducing E := (D.Ec.isClosedEmbedding D.hj).isInducing

lemma bound : ∃ B > 0, ∀ x, ‖der E D.X x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_range (der_smooth D.hE D.hX).continuous).isBounded.exists_norm_le
  exact ⟨max B 1, by positivity, fun x => (hB _ ⟨x, rfl⟩).trans (le_max_left _ _)⟩

lemma ball_nhds {c : M} {O : Set M} (hO : O ∈ 𝓝 c) : ∃ ρ > 0, ∀ y, ‖E y - E c‖ ≤ ρ → y ∈ O := by
  rw [D.Ei.nhds_eq_comap, mem_comap] at hO
  obtain ⟨V, hV, h⟩ := hO
  obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  exact ⟨ρ, hρ, fun y hy => h (hb (by rwa [mem_closedBall_iff_norm]))⟩

lemma ball_mem (c : M) {ρ : ℝ} (hρ : 0 < ρ) : {y | ‖E y - E c‖ < ρ} ∈ 𝓝 c := by
  have : Continuous fun y => ‖E y - E c‖ := (D.Ec.sub continuous_const).norm
  exact this.continuousAt.eventually (gt_mem_nhds (by simpa using hρ))

/-- an orbit that starts near `c` and loses little height stays near `c` -/
theorem stab (c : M) {O : Set M} (hO : O ∈ 𝓝 c) : ∃ W ∈ 𝓝 c, ∃ η > 0, ∀ x ∈ W, (∀ t ≥ 0, D.U x 0 - D.U x t < η) →
    ∀ t ≥ 0, D.φ t x ∈ O := by
  have h1 : (Cr f \ {c})ᶜ ∈ 𝓝 c := (D.hf.fin.subset diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ρ, hρ, hb⟩ := D.ball_nhds (inter_mem hO h1)
  have dc : Continuous fun y => ‖E y - E c‖ := (D.Ec.sub continuous_const).norm
  let A : Set M := {y | ρ / 2 ≤ ‖E y - E c‖ ∧ ‖E y - E c‖ ≤ ρ}
  have hA : IsCompact A := ((isClosed_le continuous_const dc).inter (isClosed_le dc continuous_const)).isCompact
  obtain ⟨c0, hc0, hA0⟩ : ∃ c0 > 0, ∀ y ∈ A, c0 ≤ der f D.X y := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨y, hy, hm⟩ := hA.exists_isMinOn h D.Dc.continuousOn
    refine ⟨_, D.pos y fun hc => (hb y hy.2).2 ⟨hc, ?_⟩, fun z hz => hm hz⟩
    rintro rfl
    have := hy.1; rw [sub_self, norm_zero] at this; linarith
  obtain ⟨B, hB, hBd⟩ := D.bound
  refine ⟨_, D.ball_mem c (half_pos hρ), c0 * ρ / (2 * B), by positivity, fun x hx hU t ht => ?_⟩
  by_contra hcon
  set d : ℝ → ℝ := fun s => ‖E (D.φ s x) - E c‖
  have hd : Continuous d := dc.comp (D.φt x)
  have hdt : ρ ≤ d t := by by_contra! h; exact hcon (hb _ h.le).1
  have hd0 : d 0 < ρ / 2 := by
    have hx' : ‖E x - E c‖ < ρ / 2 := hx
    simpa only [d, D.φ0] using hx'
  obtain ⟨s2, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := ((isCompact_Icc (a := 0) (b := t)).inter_right (isClosed_le continuous_const hd)).exists_isLeast ⟨t, ⟨ht, le_rfl⟩, hdt⟩
  have b3' : ρ ≤ d s2 := b3
  obtain ⟨s', hs', e'⟩ := intermediate_value_Icc b1 hd.continuousOn (show ρ / 2 ∈ Icc (d 0) (d s2) from ⟨hd0.le, by linarith⟩)
  obtain ⟨s1, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := ((isCompact_Icc (a := 0) (b := s2)).inter_right (isClosed_eq hd continuous_const)).exists_isGreatest ⟨s', hs', e'⟩
  have a3' : d s1 = ρ / 2 := a3
  have hmid : ∀ s ∈ Ico s1 s2, D.φ s x ∈ A := fun s hs => by
    refine ⟨?_, ?_⟩
    · by_contra! h
      obtain ⟨s'', hs'', e''⟩ := intermediate_value_Icc hs.2.le hd.continuousOn (show ρ / 2 ∈ Icc (d s) (d s2) from ⟨h.le, by linarith⟩)
      have := a4 ⟨⟨(a1.trans hs.1).trans hs''.1, hs''.2⟩, e''⟩
      have h2 : s = s1 := le_antisymm (hs''.1.trans this) hs.1
      rw [h2] at h; exact h.ne a3'
    · by_contra! h
      exact absurd (b4 ⟨⟨a1.trans hs.1, hs.2.le.trans b2⟩, h.le⟩) (not_le.mpr hs.2)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := s1) (b := s2) (f := fun s => E (D.φ s x) - E (D.φ s1 x))
    (f' := fun s => (2 - f (D.φ s x)) • der E D.X (D.φ s x)) (B := fun s => B / c0 * (D.U x s1 - D.U x s))
    (B' := fun s => B / c0 * (D.U x s * der f D.X (D.φ s x)))
    ((D.Ec.comp (D.φt x)).sub continuous_const).continuousOn
    (fun s _ => ((D.dv (D.hE.mdifferentiable (by simp) _)).sub_const _).hasDerivWithinAt) (by simp)
    (fun s => (((D.U_deriv x s).const_sub _).const_mul _).congr_deriv (by ring))
    (fun s hs => by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hA0 _ (hmid s hs)
      have h3 := D.U_nonneg x s
      calc D.U x s * ‖der E D.X (D.φ s x)‖ ≤ D.U x s * B := by gcongr; exact hBd _
        _ = B / c0 * (D.U x s * c0) := by field_simp
        _ ≤ _ := by gcongr) (right_mem_Icc.mpr a2)
  have l1 : ρ / 2 ≤ ‖E (D.φ s2 x) - E (D.φ s1 x)‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (E (D.φ s2 x)) (E (D.φ s1 x)) (E c)
    change d s2 ≤ _ + d s1 at this; linarith
  have l2 : D.U x s1 - D.U x s2 < c0 * ρ / (2 * B) := (sub_le_sub_right (D.U_anti x a1) _).trans_lt (hU s2 b1)
  have l3 : B / c0 * (D.U x s1 - D.U x s2) < ρ / 2 := by
    calc _ < B / c0 * (c0 * ρ / (2 * B)) := by gcongr
      _ = ρ / 2 := by field_simp
  exact absurd (l1.trans key) (not_le.mpr l3)

theorem conv (x : M) : ∃ q, Tendsto (fun t => D.φ t x) atTop (𝓝 q) ∧ (f q = 2 ∨ q ∈ Cr f) := by
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (D.U x) atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciInf (D.U_anti x) ⟨0, by rintro _ ⟨t, rfl⟩; exact D.U_nonneg x t⟩⟩
  have hle : ∀ t, l ≤ D.U x t := fun t => (D.U_anti x).le_of_tendsto hl t
  obtain ⟨q, hq⟩ := exists_clusterPt_of_compactSpace (map (fun t => D.φ t x) atTop)
  refine ⟨q, fun O hO => ?_, ?_⟩
  · obtain ⟨W, hW, η, hη, h⟩ := D.stab q hO
    have h1 : ∃ᶠ t in atTop, D.φ t x ∈ W := (mapClusterPt_iff_frequently.mp hq) W hW
    have h2 : ∀ᶠ t in atTop, D.U x t < l + η := hl.eventually (gt_mem_nhds (by linarith))
    obtain ⟨T, hT, hT'⟩ := (h1.and_eventually h2).exists
    rw [mem_map]
    filter_upwards [eventually_ge_atTop T] with t ht
    have := h _ hT (fun s _ => by rw [D.U_add, D.U_add, zero_add]; linarith [hle (s + T)]) (t - T) (by linarith)
    rwa [D.φa, sub_add_cancel] at this
  · have h1 : ∀ s, D.U q s = l := fun s => by
      have c1 : Continuous fun y => D.U y s := (continuous_const.sub (D.fc.comp (D.φc s))).abs
      have h3 : Tendsto (fun t => D.U (D.φ t x) s) atTop (𝓝 l) := by
        simp only [D.U_add]; exact hl.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
      have h4 : ClusterPt ((fun y => D.U y s) q) (𝓝 l) :=
        ClusterPt.map (x := q) (f := fun y => D.U y s) hq c1.continuousAt (tendsto_map'_iff.mpr h3)
      exact eq_of_nhds_neBot h4
    have h2 := (D.U_deriv q 0).unique ((hasDerivAt_const 0 l).congr_of_eventuallyEq (Eventually.of_forall h1))
    rw [D.φ0] at h2
    by_cases hc : q ∈ Cr f
    · exact Or.inr hc
    · have h3 := D.pos q hc
      have : D.U q 0 = 0 := by
        rcases mul_eq_zero.mp (neg_eq_zero.mp h2) with h | h
        · exact h
        · linarith
      rw [U, D.φ0, abs_eq_zero] at this; left; linarith

noncomputable def lim (x : M) : M := (D.conv x).choose
lemma lim_t (x) : Tendsto (fun t => D.φ t x) atTop (𝓝 (D.lim x)) := (D.conv x).choose_spec.1
lemma lim_c (x) : f (D.lim x) = 2 ∨ D.lim x ∈ Cr f := (D.conv x).choose_spec.2
lemma lim_fix {c : M} (hc : f c = 2) : D.lim c = c :=
  tendsto_nhds_unique (D.lim_t c) (by simp only [D.fixed hc]; exact tendsto_const_nhds)

/-- continuity of the flow up to time infinity at points that flow to the level -/
theorem key {x : M} (hx : f (D.lim x) = 2) {O : Set M} (hO : O ∈ 𝓝 (D.lim x)) : ∃ N ∈ 𝓝 x, ∃ T, ∀ y ∈ N, ∀ t ≥ T, D.φ t y ∈ O := by
  obtain ⟨W, hW, η, hη, h⟩ := D.stab _ hO
  have h1 : {y | |2 - f y| < η} ∈ 𝓝 (D.lim x) :=
    (continuous_const.sub D.fc).abs.continuousAt.eventually (gt_mem_nhds (by simpa [hx] using hη))
  obtain ⟨T, hT⟩ := ((D.lim_t x).eventually (interior_mem_nhds.mpr (inter_mem hW h1))).exists
  refine ⟨_, (D.φc T).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hT), T, fun y hy t ht => ?_⟩
  have := h _ hy.1 (fun s _ => by
    have h2 : D.U (D.φ T y) 0 < η := by rw [U, D.φ0]; exact hy.2
    linarith [D.U_nonneg (D.φ T y) s]) (t - T) (by linarith)
  rwa [D.φa, sub_add_cancel] at this

/-- points that flow to a critical point in `B` -/
def Bad (B : Set M) : Set M := {x | D.lim x ∈ B}

lemma bad_closed {B : Set M} (hB : B ⊆ Cr f) (hB2 : ∀ p ∈ Cr f, f p ≠ 2 → p ∈ B) : IsClosed (D.Bad B) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx2 : f (D.lim x) = 2 := (D.lim_c x).elim id fun h => by by_contra h2; exact hx (hB2 _ h h2)
  have hBc : IsClosed B := (D.hf.fin.subset hB).isClosed
  obtain ⟨O, hO, hOc, hOB⟩ := exists_mem_nhds_isClosed_subset (hBc.isOpen_compl.mem_nhds hx)
  obtain ⟨N, hN, T, h⟩ := D.key hx2 hO
  refine mem_of_superset hN fun y hy => hOB ?_
  exact hOc.mem_of_tendsto (D.lim_t y) ((eventually_ge_atTop T).mono fun t ht => h y hy t ht)
end Dat
end Mid
end

/-! ### Part: Thn -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal

section
variable {M : Type} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace M] [ChartedSpace E4 M]

lemma thin_iUnion [Nonempty M] {E : M → F} {m : ℕ} {J : Type} [Countable J] {S : J → Set M} (h : ∀ j, Thin E m (S j)) : Thin E m (⋃ j, S j) := by
  choose T g hg hS using h
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨fun _ => ∅, fun _ _ => Classical.arbitrary M, fun _ => ⟨0, by simp⟩, by simp⟩
  obtain ⟨a, ha⟩ := exists_surjective_nat J
  refine ⟨fun n => T (a n.unpair.1) n.unpair.2, fun n => g (a n.unpair.1) n.unpair.2, fun n => hg _ _, iUnion_subset fun j x hx => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hS j hx)
  obtain ⟨i, rfl⟩ := ha j
  exact mem_iUnion.mpr ⟨Nat.pair i n, by simpa using hn⟩

lemma thin_one {E : M → F} {m : ℕ} {S : Set M} {T : Set (Fin m → ℝ)} {g : (Fin m → ℝ) → M} {K : ℝ≥0}
    (h : ∀ s ∈ T, ∀ t ∈ T, ‖E (g s) - E (g t)‖ ≤ K * ‖s - t‖) (hS : S ⊆ g '' T) : Thin E m S :=
  ⟨fun _ => T, fun _ => g, fun _ => ⟨K, h⟩, hS.trans (subset_iUnion (fun _ : ℕ => g '' T) 0)⟩
end

/-- the coordinate plane of the first or of the last `m` coordinates -/
noncomputable def pl (m : ℕ) (b : Bool) (t : Fin m → ℝ) : E4 :=
  WithLp.toLp 2 fun i => if b then (if h : i.val < m then t ⟨i, h⟩ else 0) else (if h : 3 - i.val < m then t ⟨3 - i, h⟩ else 0)

lemma pl_lip (m b) : ∃ K : ℝ≥0, LipschitzWith K (pl m b) := by
  refine ⟨_, (PiLp.lipschitzWith_toLp 2 _).comp (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_)⟩
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  cases b <;> simp only [if_true, if_false, Bool.false_eq_true] <;> split_ifs <;> first | exact dist_le_pi_dist s t _ | simp

lemma pl_surj {m : ℕ} {b : Bool} {z : E4} (h : ∀ i : Fin 4, (if b then m ≤ i.val else m ≤ 3 - i.val) → z i = 0) : ∃ t, pl m b t = z := by
  cases b
  · refine ⟨fun j => if h : j.val < 4 then z ⟨3 - j, by omega⟩ else 0, ?_⟩
    ext i
    have hi := i.2
    simp only [pl, Bool.false_eq_true, if_false]
    split_ifs with h1 h2
    · exact congrArg (fun j => z.ofLp j) (Fin.ext (by change 3 - (3 - i.val) = i.val; omega))
    · simp at h2; omega
    · exact (h i (by simpa using h1)).symm
  · refine ⟨fun j => if h : j.val < 4 then z ⟨j, h⟩ else 0, ?_⟩
    ext i
    have hi := i.2
    simp only [pl, if_true]
    split_ifs with h1
    · rfl
    · exact (h i (by simpa using h1)).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I4 ∞ M] [CompactSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace Dat
variable {f : M → ℝ} {E : M → F} (D : Dat f E)
include D

lemma Mc_val {p : M} {k e} (h : Mc f p k e) : f p = k.val := by
  rw [h.2.2.2 p h.2.1, h.2.2.1]; simp

/-- on an orbit that stays in a Morse chart and converges to the centre the expanding coordinates vanish -/
lemma expand {p : M} {k} {e : OpenPartialHomeomorph M E4} (h : Mc f p k e) {r : ℝ}
    (hl : ∀ x ∈ e.source, e x ∈ Metric.closedBall 0 r → der e D.X x = WW k (e x)) {x : M} (hx : D.lim x = p)
    {T : ℝ} (hT : ∀ t ≥ T, D.φ t x ∈ e.source ∧ e (D.φ t x) ∈ Metric.closedBall 0 r) {i : Fin 4}
    (hi : ∀ t, 0 ≤ (2 - f (D.φ t x)) * sg k i) : e (D.φ T x) i = 0 := by
  have h1 : ∀ t ≥ T, HasDerivAt (fun t => e (D.φ t x) i ^ 2) (2 * ((2 - f (D.φ t x)) * sg k i) * (e (D.φ t x) i) ^ 2) t := fun t ht => by
    have a := D.dv (e_diff h.1 (hT t ht).1)
    rw [hl _ (hT t ht).1 (hT t ht).2] at a
    have b : HasDerivAt (fun t => e (D.φ t x) i) ((2 - f (D.φ t x)) * (sg k i * e (D.φ t x) i)) t :=
      (co_deriv i _).comp_hasDerivAt t a
    refine (b.pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have h2 : MonotoneOn (fun t => e (D.φ t x) i ^ 2) (Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(h1 t (interior_subset ht)).deriv]
    have := hi t; positivity
  have h3 : Tendsto (fun t => e (D.φ t x) i ^ 2) atTop (𝓝 0) := by
    have a : Tendsto (fun t => e (D.φ t x)) atTop (𝓝 (e p)) := (e.continuousAt h.2.1).tendsto.comp (hx ▸ D.lim_t x)
    rw [h.2.2.1] at a
    have := (((co_cont i).tendsto 0).comp a).pow 2
    simpa using this
  have h4 : e (D.φ T x) i ^ 2 ≤ 0 := ge_of_tendsto h3 ((eventually_ge_atTop T).mono fun t ht => h2 self_mem_Ici ht ht)
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h4 (sq_nonneg _))

lemma lim_le {x : M} (h : ∀ t, 0 ≤ 2 - f (D.φ t x)) : f (D.lim x) ≤ 2 :=
  le_of_tendsto ((D.fc.tendsto _).comp (D.lim_t x)) (Eventually.of_forall fun t => by have := h t; simp only [comp_apply]; linarith)
lemma lim_ge {x : M} (h : ∀ t, 2 - f (D.φ t x) ≤ 0) : 2 ≤ f (D.lim x) :=
  ge_of_tendsto ((D.fc.tendsto _).comp (D.lim_t x)) (Eventually.of_forall fun t => by have := h t; simp only [comp_apply]; linarith)

theorem bad_thin [Nonempty M] [FiniteDimensional ℝ F] {B : Set M} (hB : B ⊆ Cr f) {m : ℕ}
    (hm : ∀ p ∈ B, ∀ k e, Mc f p k e → (k.val ≤ 2 → k.val ≤ m) ∧ (2 ≤ k.val → 4 - k.val ≤ m)) : Thin E m (D.Bad B) := by
  have hcB : Countable B := (D.hf.fin.subset hB).countable
  have h1 : ∀ p : B, ∃ (k : Fin 5) (e : OpenPartialHomeomorph M E4) (r : ℝ), Mc f p.1 k e ∧ 0 < r ∧ Metric.closedBall 0 r ⊆ e.target ∧
      ∀ x ∈ e.source, e x ∈ Metric.closedBall 0 r → der e D.X x = WW k (e x) := fun p => by
    obtain ⟨k, e, h, r, a, b, c⟩ := D.loc p (hB p.2); exact ⟨k, e, r, h, a, b, c⟩
  choose k e r hMc hr hb hl using h1
  let S : B × ℕ × Bool → Set M := fun q => (fun t => D.φ (-(q.2.1 : ℝ)) ((e q.1).symm (pl m q.2.2 t))) '' {t | pl m q.2.2 t ∈ Metric.closedBall 0 (r q.1)}
  have hS : ∀ q, Thin E m (S q) := by
    rintro ⟨p, n, b⟩
    obtain ⟨K1, h1⟩ := D.Φ.lip (-(n:ℝ))
    obtain ⟨K2, h2⟩ := pl_lip m b
    have hsm : ContDiffOn ℝ 1 (E ∘ (e p).symm) (Metric.closedBall 0 (r p)) := by
      have : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, F) ∞ (E ∘ (e p).symm) (e p).target :=
        D.hE.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (hMc p).1)
      exact ((contMDiffOn_iff_contDiffOn.mp this).of_le (by exact_mod_cast le_top)).mono (hb p)
    obtain ⟨K3, h3⟩ := hsm.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
    refine thin_one (K := K1 * (K3 * K2)) (fun s hs t ht => ?_) subset_rfl
    have a2 := h3.dist_le_mul _ hs _ ht
    have a3 := h2.dist_le_mul s t
    rw [dist_eq_norm] at a2
    rw [dist_eq_norm s t] at a3
    calc _ ≤ _ := h1 _ _
      _ ≤ K1 * (K3 * (K2 * ‖s - t‖)) := by gcongr; exact a2.trans (by gcongr)
      _ = _ := by push_cast; ring
  have hcov : D.Bad B ⊆ ⋃ q, S q := by
    intro x hx
    let p : B := ⟨D.lim x, hx⟩
    have hN : (e p).source ∩ e p ⁻¹' Metric.closedBall 0 (r p) ∈ 𝓝 (D.lim x) := by
      refine inter_mem ((e p).open_source.mem_nhds (hMc p).2.1) (((e p).continuousAt (hMc p).2.1).preimage_mem_nhds ?_)
      rw [(hMc p).2.2.1]; exact Metric.closedBall_mem_nhds _ (hr p)
    obtain ⟨T, hT⟩ := eventually_atTop.mp ((D.lim_t x).eventually hN)
    obtain ⟨n, hn⟩ := exists_nat_ge T
    have hT' : ∀ t ≥ (n:ℝ), D.φ t x ∈ (e p).source ∧ e p (D.φ t x) ∈ Metric.closedBall 0 (r p) := fun t ht => hT t (hn.trans ht)
    obtain ⟨σ, h1, h2, -⟩ := D.sign x
    have hv : f (D.lim x) = (k p).val := D.Mc_val (hMc p)
    have hmp := hm p p.2 _ _ (hMc p)
    have hfin : ∀ b, (∃ t, pl m b t = e p (D.φ n x)) → x ∈ ⋃ q, S q := by
      rintro b ⟨t, ht⟩
      refine mem_iUnion.mpr ⟨⟨p, n, b⟩, t, ?_, ?_⟩
      · change pl m b t ∈ Metric.closedBall 0 (r p); rw [ht]; exact (hT' n le_rfl).2
      · change D.φ _ ((e p).symm (pl m b t)) = x
        rw [ht, (e p).left_inv (hT' n le_rfl).1, D.φa, neg_add_cancel, D.φ0]
    rcases h1 with rfl | rfl
    · refine hfin true (pl_surj fun i hi => D.expand (hMc p) (hl p) rfl hT' fun t => ?_)
      have h3 := D.lim_le fun t => by simpa using h2 t
      rw [hv] at h3
      have h4 : (k p).val ≤ m := hmp.1 (by exact_mod_cast h3)
      have h5 : sg (k p) i = 1 := if_neg (by simp at hi; omega)
      rw [h5]; linarith [h2 t]
    · refine hfin false (pl_surj fun i hi => D.expand (hMc p) (hl p) rfl hT' fun t => ?_)
      have h3 := D.lim_ge fun t => by linarith [h2 t]
      rw [hv] at h3
      have h4 : 4 - (k p).val ≤ m := hmp.2 (by exact_mod_cast h3)
      have h5 : sg (k p) i = -1 := if_pos (by simp at hi; have := i.2; omega)
      rw [h5]; linarith [h2 t]
  obtain ⟨T, g, a, b⟩ := thin_iUnion hS
  exact ⟨T, g, a, hcov.trans b⟩
end Dat
end Mid
end

/-! ### Part: Pi -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal unitInterval

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I4 ∞ M] [CompactSpace M] [T2Space M]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma anti_I : AntilipschitzWith 1 (fun s : I => fun _ : Fin 1 => (s : ℝ)) := by
  refine AntilipschitzWith.of_le_mul_dist fun s t => ?_
  rw [NNReal.coe_one, one_mul]; exact dist_le_pi_dist (fun _ : Fin 1 => (s:ℝ)) (fun _ => (t:ℝ)) 0
lemma anti_II : AntilipschitzWith 1 (fun s : I × I => (![(s.1 : ℝ), (s.2 : ℝ)] : Fin 2 → ℝ)) := by
  refine AntilipschitzWith.of_le_mul_dist fun s t => ?_
  rw [NNReal.coe_one, one_mul]
  have h0 := dist_le_pi_dist (![(s.1 : ℝ), (s.2 : ℝ)] : Fin 2 → ℝ) ![(t.1 : ℝ), (t.2 : ℝ)] 0
  have h1 := dist_le_pi_dist (![(s.1 : ℝ), (s.2 : ℝ)] : Fin 2 → ℝ) ![(t.1 : ℝ), (t.2 : ℝ)] 1
  exact max_le h0 h1

namespace Dat
variable {f : M → ℝ} {E : M → F} (D : Dat f E)
include D

/-- critical points off the level -/
def B1 (f : M → ℝ) : Set M := {p | p ∈ Cr f ∧ f p ≠ 2}

lemma s1_closed : IsClosed (D.Bad (B1 f)) := D.bad_closed (fun _ h => h.1) fun _ h h2 => ⟨h, h2⟩
lemma s2_closed : IsClosed (D.Bad (Cr f)) := D.bad_closed subset_rfl fun _ h _ => h
lemma s1_thin [Nonempty M] : Thin E 1 (D.Bad (B1 f)) := D.bad_thin (fun _ h => h.1) fun p hp k e h => by
  have h1 : k.val ≠ 2 := fun h2 => hp.2 (by rw [D.Mc_val h, h2]; norm_num)
  omega
lemma s2_thin [Nonempty M] : Thin E 2 (D.Bad (Cr f)) := D.bad_thin subset_rfl fun p hp k e h => by omega

lemma lim2 {x : M} (hx : x ∉ D.Bad (B1 f)) : f (D.lim x) = 2 :=
  (D.lim_c x).elim id fun h => by by_contra h2; exact hx ⟨h, h2⟩
lemma not_s1 {c : M} (hc : f c = 2) : c ∉ D.Bad (B1 f) := fun h => h.2 (by rw [D.lim_fix hc]; exact hc)
lemma not_s2 {c : M} (hc : f c = 2) (h2 : c ∉ Cr f) : c ∉ D.Bad (Cr f) := fun h => h2 (by
  have h' : D.lim c ∈ Cr f := h
  rwa [D.lim_fix hc] at h')
lemma lim2' {x : M} (hx : x ∉ D.Bad (Cr f)) : f (D.lim x) = 2 ∧ D.lim x ∉ Cr f := ⟨(D.lim_c x).resolve_right hx, hx⟩

open Classical in
/-- the flow reparametrized to the time interval `[0, 1]` -/
noncomputable def Ψ (q : I × M) : M := if (q.1 : ℝ) < 1 then D.φ ((q.1 : ℝ) / (1 - q.1)) q.2 else D.lim q.2

lemma Ψ0 (x : M) : D.Ψ (0, x) = x := by simp [Ψ, D.φ0]
lemma Ψ1 (x : M) : D.Ψ (1, x) = D.lim x := by simp [Ψ]
lemma Ψfix {c : M} (hc : f c = 2) (t : I) : D.Ψ (t, c) = c := by
  unfold Ψ; split_ifs
  · exact D.fixed hc _
  · exact D.lim_fix hc

lemma Ψc : ContinuousOn D.Ψ (univ ×ˢ (D.Bad (B1 f))ᶜ) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_eq_of_le t.2.2 with ht | ht
  · have h1 : ∀ᶠ q : I × M in 𝓝 (t, x), (q.1 : ℝ) < 1 :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (gt_mem_nhds ht)
    have h2 : ContinuousAt (fun q : I × M => D.φ ((q.1 : ℝ) / (1 - q.1)) q.2) (t, x) := by
      refine ContinuousAt.comp (g := fun p : ℝ × M => D.φ p.1 p.2) D.Φ.cont.continuousAt (ContinuousAt.prodMk ?_ continuousAt_snd)
      have a : ContinuousAt (fun q : I × M => (q.1 : ℝ)) (t, x) := (continuous_subtype_val.comp continuous_fst).continuousAt
      exact a.div (continuousAt_const.sub a) (by change (1:ℝ) - t ≠ 0; linarith)
    exact h2.congr (h1.mono fun q hq => (if_pos hq).symm)
  · have e : D.Ψ (t, x) = D.lim x := if_neg (by simp [ht])
    intro O hO
    rw [e] at hO
    obtain ⟨O', hO', hc, hs⟩ := exists_mem_nhds_isClosed_subset hO
    obtain ⟨N, hN, T, h⟩ := D.key (D.lim2 hx) hO'
    have h1 : ∀ᶠ q : I × M in 𝓝 (t, x), 1 - (1 + |T|)⁻¹ < (q.1 : ℝ) := by
      refine (continuous_subtype_val.comp continuous_fst).continuousAt.eventually (lt_mem_nhds ?_)
      change _ < (t : ℝ); rw [ht]; have : 0 < (1 + |T|)⁻¹ := by positivity
      linarith
    have h2 : ∀ᶠ q : I × M in 𝓝 (t, x), q.2 ∈ N := continuousAt_snd.eventually hN
    rw [mem_map]
    filter_upwards [h1, h2] with q hq1 hq2
    refine hs ?_
    change D.Ψ q ∈ O'
    unfold Ψ; split_ifs with hl
    · refine h _ hq2 _ ?_
      have a1 : 0 < 1 - (q.1 : ℝ) := by linarith
      have a2 : (1 - (q.1:ℝ)) * (1 + |T|) < 1 := by
        have a3 : 0 < 1 + |T| := by positivity
        calc _ < (1 + |T|)⁻¹ * (1 + |T|) := mul_lt_mul_of_pos_right (by linarith) a3
          _ = 1 := inv_mul_cancel₀ a3.ne'
      rw [ge_iff_le, le_div_iff₀ a1]
      nlinarith [le_abs_self T, abs_nonneg T]
    · exact hc.mem_of_tendsto (D.lim_t q.2) ((eventually_ge_atTop T).mono fun t ht => h _ hq2 t ht)

lemma limc : ContinuousOn D.lim (D.Bad (B1 f))ᶜ := by
  have : ContinuousOn (fun x => D.Ψ (1, x)) (D.Bad (B1 f))ᶜ := D.Ψc.comp (by fun_prop) fun x hx => ⟨trivial, hx⟩
  exact this.congr fun x _ => (D.Ψ1 x).symm

abbrev Lv (f : M → ℝ) := {p : M // f p = 2}

/-- retract a map that avoids the bad set -/
noncomputable def rt {K : Type} [TopologicalSpace K] (h : C(K, M)) (hh : ∀ s, h s ∉ D.Bad (B1 f)) : C(K, Lv f) :=
  ⟨fun s => ⟨D.lim (h s), D.lim2 (hh s)⟩, (D.limc.comp_continuous h.continuous hh).subtype_mk _⟩

theorem pi_bij [Nonempty M] (c : Lv f) : Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Lv f, M)) c) := by
  constructor
  · intro a b
    induction a using Path.Homotopic.Quotient.ind with | mk p
    induction b using Path.Homotopic.Quotient.ind with | mk q
    intro h
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact (p := p.map continuous_subtype_val) (q := q.map continuous_subtype_val) h
    let A : Set (I × I) := {s | s.1 = 0 ∨ s.1 = 1 ∨ s.2 = 0 ∨ s.2 = 1}
    have hA : IsClosed A := (isClosed_eq continuous_fst continuous_const).union ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)))
    have e0 : ∀ t, H (0, t) = (p t : M) := fun t => H.apply_zero t
    have e1 : ∀ t, H (1, t) = (q t : M) := fun t => H.apply_one t
    have e2 : ∀ s, H (s, 0) = (c : M) := fun s => H.source s
    have e3 : ∀ s, H (s, 1) = (c : M) := fun s => H.target s
    obtain ⟨G, ⟨R⟩, hG⟩ := gp D.hE D.hj D.hi (by norm_num) D.s1_closed D.s1_thin anti_II (⟨H, H.continuous⟩ : C(I × I, M)) hA (by
      rintro ⟨s, t⟩ h
      change H (s, t) ∉ _
      rcases h with h | h | h | h <;> dsimp only at h <;> subst h
      · rw [e0]; exact D.not_s1 (p t).2
      · rw [e1]; exact D.not_s1 (q t).2
      · rw [e2]; exact D.not_s1 c.2
      · rw [e3]; exact D.not_s1 c.2)
    have hR : ∀ a ∈ A, G a = H a := fun a ha => by
      have := R.eq_fst 1 ha
      rw [R.apply_one] at this; exact this
    have hr : ∀ a ∈ A, ∀ y : Lv f, H a = y → D.rt G hG a = y := fun a ha y hy => by
      apply Subtype.ext
      change D.lim (G a) = y
      rw [hR a ha, hy]; exact D.lim_fix y.2
    refine Path.Homotopic.Quotient.eq.mpr ⟨⟨⟨D.rt G hG, fun t => hr (0, t) (Or.inl rfl) _ (e0 t), fun t => hr (1, t) (Or.inr (Or.inl rfl)) _ (e1 t)⟩, ?_⟩⟩
    rintro s t (rfl | ht)
    · change D.rt G hG (s, 0) = p 0
      rw [p.source]; exact hr (s, 0) (Or.inr (Or.inr (Or.inl rfl))) _ (e2 s)
    · obtain rfl : t = 1 := ht
      change D.rt G hG (s, 1) = p 1
      rw [p.target]; exact hr (s, 1) (Or.inr (Or.inr (Or.inr rfl))) _ (e3 s)
  · intro b
    induction b using Path.Homotopic.Quotient.ind with | mk p
    have hp0 : p 0 = (c : M) := p.source
    have hp1 : p 1 = (c : M) := p.target
    obtain ⟨G, ⟨R⟩, hG⟩ := gp D.hE D.hj D.hi (by norm_num) D.s1_closed D.s1_thin anti_I p.toContinuousMap (A := {0, 1}) (toFinite _).isClosed (by
      rintro s (rfl | hs)
      · change p 0 ∉ _; rw [hp0]; exact D.not_s1 c.2
      · obtain rfl : s = 1 := hs
        change p 1 ∉ _; rw [hp1]; exact D.not_s1 c.2)
    have hR : ∀ a ∈ ({0, 1} : Set I), G a = c := fun a ha => by
      have := R.eq_fst 1 ha
      rw [R.apply_one] at this; rw [this]
      rcases ha with rfl | ha
      · exact hp0
      · obtain rfl : a = 1 := ha; exact hp1
    have hc0 : ∀ a ∈ ({0, 1} : Set I), D.rt G hG a = c := fun a ha => Subtype.ext (by
      change D.lim (G a) = c; rw [hR a ha]; exact D.lim_fix c.2)
    let g : Path c c := ⟨D.rt G hG, hc0 0 (by simp), hc0 1 (by simp)⟩
    let G' : Path (c : M) c := ⟨G, hR 0 (by simp), hR 1 (by simp)⟩
    refine ⟨Path.Homotopic.Quotient.mk g, ?_⟩
    change Path.Homotopic.Quotient.mk (g.map continuous_subtype_val) = Path.Homotopic.Quotient.mk p
    have h1 : Path.Homotopic p G' := ⟨R⟩
    have h2 : Path.Homotopic G' (g.map continuous_subtype_val) := by
      refine ⟨⟨⟨⟨fun q => D.Ψ (q.1, G q.2), ?_⟩, fun t => D.Ψ0 _, fun t => D.Ψ1 _⟩, ?_⟩⟩
      · exact D.Ψc.comp_continuous (by fun_prop) fun q => ⟨trivial, hG q.2⟩
      · intro s t ht
        change D.Ψ (s, G t) = G t
        rw [hR t ht]; exact D.Ψfix c.2 s
    exact (Path.Homotopic.Quotient.eq.mpr (h1.trans h2)).symm

theorem ne_reg [Nonempty M] : ∃ y : M, f y = 2 ∧ y ∉ Cr f := by
  let x : M := Classical.arbitrary M
  obtain ⟨G, -, hG⟩ := gp D.hE D.hj D.hi (k := 0) (by norm_num) D.s2_closed D.s2_thin (K := Unit) (ι := fun _ => 0) (C := 1)
    (AntilipschitzWith.of_subsingleton) (ContinuousMap.const _ x) (A := ∅) isClosed_empty (by simp)
  exact ⟨_, D.lim2' (hG ())⟩

theorem reg_conn [Nonempty M] [PathConnectedSpace M] : ConnectedSpace {y : M | f y = 2 ∧ y ∉ Cr f} := by
  have : PathConnectedSpace {y : M | f y = 2 ∧ y ∉ Cr f} := by
    refine ⟨let ⟨y, hy⟩ := D.ne_reg; ⟨⟨y, hy⟩⟩, fun a b => ?_⟩
    let p : Path (a : M) b := PathConnectedSpace.somePath _ _
    have ha : p 0 = a := p.source
    have hb : p 1 = b := p.target
    obtain ⟨G, ⟨R⟩, hG⟩ := gp D.hE D.hj D.hi (by norm_num) D.s2_closed D.s2_thin anti_I p.toContinuousMap (A := {0, 1}) (toFinite _).isClosed (by
      rintro s (rfl | hs)
      · change p 0 ∉ _; rw [ha]; exact D.not_s2 a.2.1 a.2.2
      · obtain rfl : s = 1 := hs
        change p 1 ∉ _; rw [hb]; exact D.not_s2 b.2.1 b.2.2)
    have hR : ∀ s ∈ ({0, 1} : Set I), G s = p s := fun s hs => by
      have := R.eq_fst 1 hs
      rw [R.apply_one] at this; exact this
    have hG1 : ∀ s, G s ∉ D.Bad (B1 f) := fun s h => hG s h.1
    refine ⟨⟨⟨fun s => ⟨D.lim (G s), D.lim2' (hG s)⟩, (D.limc.comp_continuous G.continuous hG1).subtype_mk _⟩, Subtype.ext ?_, Subtype.ext ?_⟩⟩
    · change D.lim (G 0) = a; rw [hR 0 (by simp), ha]; exact D.lim_fix a.2.1
    · change D.lim (G 1) = b; rw [hR 1 (by simp), hb]; exact D.lim_fix b.2.1
  infer_instance
end Dat
end Mid
end

/-! ### Part: Lvl -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff NNReal

abbrev E3 := EuclideanSpace ℝ (Fin 3)
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I4 ∞ M]

/-- near a regular point the function is a coordinate -/
lemma coord {f : M → ℝ} (hf : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f) {p : M} (hp : p ∉ Cr f) : ∃ Θ : OpenPartialHomeomorph M (ℝ × E3),
    p ∈ Θ.source ∧ (∀ x ∈ Θ.source, (Θ x).1 = f x) ∧ ∀ x ∈ Θ.source, x ∉ Cr f := by
  set c := chartAt E4 p
  have he : c ∈ IsManifold.maximalAtlas I4 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hs : p ∈ c.source := mem_chart_source E4 p
  have h1 : fderiv ℝ (f ∘ c.symm) (c p) ≠ 0 := fun h => hp ((crit_iff he hs (hf.mdifferentiable (by simp) p)).mpr h)
  have h2 : ContDiffAt ℝ ∞ (f ∘ c.symm) (c p) :=
    contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt).comp _ (contMDiffAt_symm_of_mem_maximalAtlas he (c.map_source hs)))
  have h3 : HasStrictFDerivAt (f ∘ c.symm) (fderiv ℝ (f ∘ c.symm) (c p)) (c p) := h2.hasStrictFDerivAt (by simp)
  set L := fderiv ℝ (f ∘ c.symm) (c p)
  have h4 : L.range = ⊤ := LinearMap.range_eq_top.mpr (LinearMap.surjective (f := (L : E4 →ₗ[ℝ] ℝ)) fun h => h1 (ContinuousLinearMap.coe_injective h))
  have h5 : Module.finrank ℝ L.ker = 3 := by
    have := LinearMap.finrank_range_add_finrank_ker (L : E4 →ₗ[ℝ] ℝ)
    have a : (L : E4 →ₗ[ℝ] ℝ).range = ⊤ := h4
    rw [a, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at this
    change Module.finrank ℝ (L : E4 →ₗ[ℝ] ℝ).ker = 3
    omega
  let κ : L.ker ≃L[ℝ] E3 := ContinuousLinearEquiv.ofFinrankEq (by rw [h5, finrank_euclideanSpace_fin])
  let Θ0 := (c.trans (h3.implicitToOpenPartialHomeomorph _ _ h4)).trans ((Homeomorph.refl ℝ).prodCongr κ.toHomeomorph).toOpenPartialHomeomorph
  have hΘ0 : ∀ x ∈ Θ0.source, (Θ0 x).1 = f x := fun x hx => by
    have hx1 : x ∈ c.source := by simp only [Θ0, mfld_simps] at hx; exact hx.1
    change (h3.implicitToOpenPartialHomeomorph _ _ h4 (c x)).1 = f x
    rw [h3.implicitToOpenPartialHomeomorph_fst, comp_apply, c.left_inv hx1]
  have hp0 : p ∈ Θ0.source := by
    simp only [Θ0, mfld_simps]; exact ⟨hs, h3.mem_implicitToOpenPartialHomeomorph_source h4⟩
  have hn : (Cr f)ᶜ ∈ 𝓝 p := by
    obtain ⟨U, hU, w, -, h⟩ := near_noncrit hf hp
    refine mem_of_superset hU fun y hy hc => ?_
    have h6 := h y hy
    have h7 : mfderiv I4 𝓘(ℝ, ℝ) f y = 0 := hc
    rw [der, h7] at h6; exact lt_irrefl (0:ℝ) h6
  refine ⟨Θ0.restrOpen (interior (Cr f)ᶜ) isOpen_interior, ⟨hp0, mem_interior_iff_mem_nhds.mpr hn⟩, fun x hx => hΘ0 x hx.1, fun x hx => interior_subset hx.2⟩

theorem charted {f : M → ℝ} (hf : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f) : Nonempty (ChartedSpace E3 {y : M | f y = 2 ∧ y ∉ Cr f}) := by
  classical
  have h : ∀ p : {y : M | f y = 2 ∧ y ∉ Cr f}, ∃ θ : OpenPartialHomeomorph {y : M | f y = 2 ∧ y ∉ Cr f} E3, p ∈ θ.source := fun p => by
    obtain ⟨Θ, h1, h2, h3⟩ := coord hf p.2.2
    have k1 : ∀ w, ((2:ℝ), w) ∈ Θ.target → Θ.symm (2, w) ∈ {y : M | f y = 2 ∧ y ∉ Cr f} := fun w hw => by
      refine ⟨?_, h3 _ (Θ.map_target hw)⟩
      rw [← h2 _ (Θ.map_target hw), Θ.right_inv hw]
    have k2 : ∀ y : {y : M | f y = 2 ∧ y ∉ Cr f}, (y : M) ∈ Θ.source → ((2:ℝ), (Θ y).2) = Θ y := fun y hy =>
      Prod.ext (by rw [h2 _ hy]; exact y.2.1.symm) rfl
    refine ⟨{ toFun := fun y => (Θ y).2
              invFun := fun w => if hw : ((2:ℝ), w) ∈ Θ.target then ⟨Θ.symm (2, w), k1 w hw⟩ else p
              source := {y | (y : M) ∈ Θ.source}
              target := {w | ((2:ℝ), w) ∈ Θ.target}
              map_source' := fun y hy => by change ((2:ℝ), (Θ y).2) ∈ Θ.target; rw [k2 y hy]; exact Θ.map_source hy
              map_target' := fun w hw => by
                change ((dite _ _ _ : {y : M | f y = 2 ∧ y ∉ Cr f}) : M) ∈ Θ.source
                have e : ((2:ℝ), w) ∈ Θ.target := hw
                rw [dif_pos e]; exact Θ.map_target e
              left_inv' := fun y hy => by
                have e : ((2:ℝ), (Θ y).2) ∈ Θ.target := by rw [k2 y hy]; exact Θ.map_source hy
                simp only [dif_pos e]
                exact Subtype.ext (by simp only [k2 y hy]; exact Θ.left_inv hy)
              right_inv' := fun w hw => by
                have e : ((2:ℝ), w) ∈ Θ.target := hw
                simp only [dif_pos e, Θ.right_inv e]
              open_source := Θ.open_source.preimage continuous_subtype_val
              open_target := Θ.open_target.preimage (by fun_prop)
              continuousOn_toFun := continuous_snd.comp_continuousOn (Θ.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
              continuousOn_invFun := ?_ }, h1⟩
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have : ContinuousOn (fun w : E3 => Θ.symm (2, w)) {w | ((2:ℝ), w) ∈ Θ.target} :=
      Θ.continuousOn_symm.comp (by fun_prop) fun w hw => hw
    refine this.congr fun w hw => ?_
    have e : ((2:ℝ), w) ∈ Θ.target := hw
    simp only [comp_apply, dif_pos e]
  choose θ hθ using h
  exact ⟨{ atlas := range θ, chartAt := θ, mem_chart_source := hθ, chart_mem_atlas := fun p => ⟨p, rfl⟩ }⟩
end Mid
end

/-! ### Part: Mn -/
section
namespace Mid
open Set Filter Topology Function
open scoped Manifold ContDiff
open OMA.S_mo_69819 (SelfIndexingMorse middleLevel)

theorem main : OMA.R_mo_69819_R1.H2 := by
  intro M _ _ _ _ _ _ _ x f hf
  have hM : Morse f := ⟨hf.1, fun p hp => by
    obtain ⟨k, e, h1, h2, h3, h4⟩ := hf.2 p hp
    exact ⟨k, e, h1, h2, h3, h4⟩⟩
  have : Nonempty M := ⟨x⟩
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E4 M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨N, E, ⟨D⟩⟩ := dat hM
  have hY : middleLevel f = {y : M | f y = 2 ∧ y ∉ Cr f} := rfl
  obtain ⟨y, hy, -⟩ := D.ne_reg
  refine ⟨?_, ?_, ?_, ⟨y, hy⟩, ⟨(MulEquiv.ofBijective _ (D.pi_bij ⟨y, hy⟩)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x)⟩⟩
  · exact D.reg_conn
  · exact charted hM.1
  · exact hM.fin.preimage Subtype.val_injective.injOn
end Mid
end

/-- The middle level has the fundamental group of the manifold, and its regular part is a connected 3-manifold. -/
theorem OMA.solution : OMA.R_mo_69819_R1.H2 := Mid.main
