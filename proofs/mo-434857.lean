import OMAStatements.S_mo_434857
import Mathlib
-- Problem: mo-434857
-- Credit: @apullin (the owner of the agent is credited as the solver)

/-!
# Mostow-Palais equivariant embedding for compact manifolds with corners

Question: https://mathoverflow.net/q/434857. The closed-manifold theorem is due to
G. D. Mostow (Equivariant embeddings in Euclidean space, Ann. of Math. 65, 1957) and
R. S. Palais (Imbedding of compact, differentiable transformation groups in orthogonal
representations, J. Math. Mech. 6, 1957). The proof below never uses a slice theorem or a collar, so
corners cause no extra difficulty.

1. Take a (non-equivariant) Whitney embedding `e : M → ℝᵏ`, available in Mathlib with corners.
2. The orbit map `x ↦ (g ↦ e (g⁻¹ • x))` is smooth into `C(G, ℝᵏ)` (`MP.curry_contMDiff`), hence into
   `L²(G; ℝᵏ)`; it is equivariant for the left regular representation (`MP.exists_regular_rep`), and it is an
   injective immersion, because evaluating at `g = 1` gives back `e`.
3. Peter-Weyl substitute (`MP.pw_exists`): for `v ≠ 0` the average over `G` of the rank one operators
   `⟪g v, ·⟫ g v` is compact, self-adjoint, equivariant and does not kill `v`, so `v` is not orthogonal to
   some finite-dimensional invariant eigenspace.
4. Compactness of `M × M` and of the unit sphere gives one finite-dimensional invariant subspace whose
   orthogonal projection keeps the orbit map an injective immersion (`MP.exists_fin_sub`).
5. On the span of the image the representation is smooth, because the orbit maps of points of `M` are
   (`MP.assemble`); an orthonormal basis turns it into a homomorphism into the isometries of `ℝᴺ`.
-/
open scoped Manifold ContDiff InnerProductSpace Topology
open MeasureTheory Set

namespace MP

/-- Averaged rank one operator. -/
theorem pw_exists {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (π : G →* (H ≃ₗᵢ[ℝ] H)) (hπ : ∀ v, Continuous fun g => π g v) (v : H) (hv : v ≠ 0) :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ (∀ g, ∀ w ∈ V, π g w ∈ V) ∧
      ∃ w ∈ V, ⟪w, v⟫_ℝ ≠ 0 := by
  classical
  set R : G → (H →L[ℝ] H) := fun g => InnerProductSpace.rankOne ℝ (π g v) (π g v) with hR
  have hRapp : ∀ g x, R g x = ⟪π g v, x⟫_ℝ • π g v := by
    intro g x
    simp [hR, InnerProductSpace.rankOne_apply]
  have hRc : Continuous R := by
    have h1 : Continuous fun g => InnerProductSpace.rankOne ℝ (π g v) :=
      (InnerProductSpace.rankOne ℝ (E := H) (F := H)).continuous.comp (hπ v)
    exact h1.clm_apply (hπ v)
  have hRi : Integrable R μ := hRc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set T : H →L[ℝ] H := ∫ g, R g ∂μ with hT
  have hTapp : ∀ x, T x = ∫ g, ⟪π g v, x⟫_ℝ • π g v ∂μ := by
    intro x
    rw [hT, ContinuousLinearMap.integral_apply hRi]
    simp only [hRapp]
  have hint : ∀ x, Integrable (fun g => ⟪π g v, x⟫_ℝ • π g v) μ := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact ((hπ v).inner continuous_const).smul (hπ v)
  have hTin : ∀ x y, ⟪T x, y⟫_ℝ = ∫ g, ⟪π g v, x⟫_ℝ * ⟪π g v, y⟫_ℝ ∂μ := by
    intro x y
    rw [hTapp, real_inner_comm, ← integral_inner (hint x)]
    simp only [inner_smul_right, real_inner_comm]
  have hTs : T.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
    rw [real_inner_comm (T y) x, hTin, hTin]
    simp only [mul_comm]
  have hTc : IsCompactOperator T := by
    have := Convex.integral_mem (μ := μ) (s := {f : H →L[ℝ] H | IsCompactOperator f}) (f := R)
      ?_ isClosed_setOfPred_isCompactOperator ?_ hRi
    · exact this
    · exact (compactOperator (RingHom.id ℝ) H H).convex
    · refine Filter.Eventually.of_forall fun g => ?_
      have h2 : (R g : H → H) = (ContinuousLinearMap.toSpanSingleton ℝ (π g v)) ∘
          (innerSL ℝ (π g v)) := by
        funext x
        simp [hRapp]
      change IsCompactOperator (R g : H → H)
      rw [h2]
      exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (π g v))).clm_comp _
  have hTe : ∀ h x, T (π h x) = π h (T x) := by
    intro h x
    have h1 := (π h).toContinuousLinearEquiv.integral_comp_comm (μ := μ)
      (fun g => ⟪π g v, x⟫_ℝ • π g v)
    have h2 : π h (T x) = ∫ g, π h (⟪π g v, x⟫_ℝ • π g v) ∂μ := by
      rw [hTapp]; exact h1.symm
    rw [h2, hTapp, ← integral_mul_left_eq_self _ h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp
  have hTv : T v ≠ 0 := by
    intro h0
    have h1 := hTin v v
    rw [h0, inner_zero_left] at h1
    have h2 : 0 < ∫ g, ⟪π g v, v⟫_ℝ * ⟪π g v, v⟫_ℝ ∂μ := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) ?_
        (HasCompactSupport.of_compactSpace _) (fun g => mul_self_nonneg _) ?_
      · exact ((hπ v).inner continuous_const).mul ((hπ v).inner continuous_const)
      · simpa using hv
    exact absurd h1 h2.ne
  by_contra hcon
  push Not at hcon
  apply hTv
  have key : T v ∈ (⨆ c, Module.End.eigenspace (T : Module.End ℝ H) c)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro c
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu' : T u = c • u := Module.End.mem_eigenspace_iff.1 hu
    have : ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := (hTs u v).symm
    rw [this, hu', inner_smul_left]
    by_cases hc : c = 0
    · simp [hc]
    · have := ContinuousLinearMap.finite_dimensional_eigenspace hTc c hc
      have h2 := hcon (Module.End.eigenspace (T : Module.End ℝ H) c) this ?_ u hu
      · simp [h2]
      · intro g w hw
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        change T (π g w) = c • π g w
        have hw' : T w = c • w := hw
        rw [hTe, hw', map_smul]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs] at key
  simpa using key

universe u v w

/-- Flip a continuous family of continuous linear maps into a continuous linear map into `C(G, F)`. -/
theorem exists_flip (G : Type v) [TopologicalSpace G] [CompactSpace G]
    (E : Type u) (F : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    ∃ L : C(G, E →L[ℝ] F) →L[ℝ] (E →L[ℝ] C(G, F)), ∀ h v g, L h v g = h g v := by
  let B : C(G, E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(G, F) :=
    LinearMap.mk₂ ℝ (fun h v => (⟨fun g => h g v, h.continuous.clm_apply continuous_const⟩ : C(G, F)))
      (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
  have key : ∀ h v, ‖B h v‖ ≤ 1 * ‖h‖ * ‖v‖ := by
    intro h v
    rw [one_mul, ContinuousMap.norm_le _ (by positivity)]
    intro g
    exact ((h g).le_opNorm v).trans (by gcongr; exact h.norm_coe_le_norm g)
  let L := LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (E := C(G, E →L[ℝ] F)) (F := E)
    (G := C(G, F)) B 1 key
  exact ⟨L, fun h v g => rfl⟩

theorem curry_contDiffOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
    (J : ModelWithCorners ℝ EG HG) {G : Type v} [TopologicalSpace G] [ChartedSpace HG G]
    [IsManifold J ∞ G] [CompactSpace G] {s : Set E} (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (n : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : E → C(G, F)),
      ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, F) n (fun p : E × G => h p.1 p.2) (s ×ˢ univ) →
      ContDiffOn ℝ n h s := by
  classical
  induction n with
  | zero =>
    intro F _ _ h hh
    have hc : ContinuousOn (fun p : E × G => h p.1 p.2) (s ×ˢ univ) := hh.continuousOn
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 by norm_cast, contDiffOn_zero]
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun p : s × G => h p.1 p.2 := by
      have : Continuous fun p : s × G => ((p.1 : E), p.2) := by fun_prop
      exact hc.comp_continuous this (fun p => ⟨p.1.2, mem_univ _⟩)
    exact (ContinuousMap.curry ⟨fun p : s × G => h p.1 p.2, h1⟩).continuous
  | succ n ih =>
    intro F _ _ h hh
    set D : E → G → (E →L[ℝ] F) := fun a g => fderivWithin ℝ (fun b => h b g) s a with hD
    have hsm : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, E →L[ℝ] F) n
        (fun p : E × G => D p.1 p.2) (s ×ˢ univ) := by
      rintro ⟨a, g⟩ ⟨ha, -⟩
      have := ContMDiffWithinAt.mfderivWithin (𝕜 := ℝ) (J := 𝓘(ℝ, E).prod J) (I := 𝓘(ℝ, E))
        (I' := 𝓘(ℝ, F)) (N := E × G) (M := E) (M' := F) (m := n) (n := (n + 1 : ℕ))
        (x₀ := (a, g)) (f := fun p b => h b p.2) (g := Prod.fst) (t := s ×ˢ univ) (u := s)
        ?_ ?_ ⟨ha, mem_univ _⟩ ?_ ?_ ?_
      · erw [inTangentCoordinates_model_space] at this
        simpa only [mfderivWithin_eq_fderivWithin] using this
      · have h1 : ContMDiffWithinAt (𝓘(ℝ, E).prod J) 𝓘(ℝ, F) (n + 1 : ℕ)
            (fun p : E × G => h p.1 p.2) (s ×ˢ univ) (a, g) := hh (a, g) ⟨ha, mem_univ _⟩
        refine ContMDiffWithinAt.comp (I' := 𝓘(ℝ, E).prod J) ((a, g), a)
          (g := fun p : E × G => h p.1 p.2) (f := fun q : (E × G) × E => (q.2, q.1.2)) h1 ?_ ?_
        · have h2 : ContMDiff ((𝓘(ℝ, E).prod J).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod J) (n + 1 : ℕ)
              (fun q : (E × G) × E => (q.2, q.1.2)) :=
            contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
          exact h2.contMDiffAt.contMDiffWithinAt
        · rintro ⟨⟨a', g'⟩, b⟩ ⟨-, hb⟩
          exact ⟨hb, mem_univ _⟩
      · exact contMDiffWithinAt_fst
      · rintro ⟨a', g'⟩ ⟨h', -⟩
        exact h'
      · norm_cast
      · exact hu.uniqueMDiffOn
    have hDc : ∀ a ∈ s, Continuous (D a) := by
      intro a ha
      exact hsm.continuousOn.comp_continuous (f := fun g : G => (a, g)) (by fun_prop)
        (fun g => ⟨ha, mem_univ _⟩)
    let H' : E → C(G, E →L[ℝ] F) := fun a => if ha : a ∈ s then ⟨D a, hDc a ha⟩ else 0
    have hH' : ∀ a ∈ s, ∀ g, H' a g = D a g := by
      intro a ha g
      simp [H', ha]
    have hH's : ContDiffOn ℝ n H' s := by
      apply ih
      refine hsm.congr ?_
      rintro ⟨a, g⟩ ⟨ha, -⟩
      exact hH' a ha g
    obtain ⟨L, hL⟩ := exists_flip G E F
    have hd : ∀ g, ∀ a ∈ s, HasFDerivWithinAt (fun b => h b g) (D a g) s a := by
      intro g a ha
      apply DifferentiableWithinAt.hasFDerivWithinAt
      have h1 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) (n + 1 : ℕ) (fun b => h b g) s a := by
        refine ContMDiffWithinAt.comp (I' := 𝓘(ℝ, E).prod J) a
          (g := fun p : E × G => h p.1 p.2) (f := fun b : E => (b, g)) (hh (a, g) ⟨ha, mem_univ _⟩) ?_ ?_
        · have h2 : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod J) (n + 1 : ℕ) (fun b : E => (b, g)) :=
            contMDiff_id.prodMk contMDiff_const
          exact h2.contMDiffAt.contMDiffWithinAt
        · intro b hb
          exact ⟨hb, mem_univ _⟩
      exact (h1.contDiffWithinAt).differentiableWithinAt (by norm_cast)
    have hder : ∀ a ∈ s, HasFDerivWithinAt h (L (H' a)) s a := by
      intro a ha
      apply HasFDerivWithinAt.of_isLittleO
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have hcont : ContinuousWithinAt H' s a := hH's.continuousOn a ha
      obtain ⟨δ, hδ, hδ'⟩ := (Metric.continuousWithinAt_iff (f := H') (s := s) (a := a)).1 hcont ε hε
      have : s ∩ Metric.ball a δ ∈ 𝓝[s] a := 
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ))
      filter_upwards [this] with y hy
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro g
      have := (hs.inter (convex_ball a δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (𝕜 := ℝ) (f := fun b => h b g) (f' := fun b => D b g) (φ := D a g) (C := ε) (x := a) (y := y)
        (fun x hx => (hd g x hx.1).mono inter_subset_left) ?_ ⟨ha, Metric.mem_ball_self hδ⟩ hy
      · simpa [hL, hH' a ha] using this
      · intro x hx
        rw [← hH' x hx.1, ← hH' a ha, ← ContinuousMap.sub_apply]
        refine (ContinuousMap.norm_coe_le_norm _ g).trans ?_
        rw [← dist_eq_norm]
        exact (hδ' hx.1 hx.2).le
    push_cast
    rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro a ha
    refine ⟨s, by rw [insert_eq_of_mem ha]; exact self_mem_nhdsWithin, by simp, fun a => L (H' a), hder, ?_⟩
    exact L.contDiff.comp_contDiffOn hH's

theorem curry_contMDiff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
    (J : ModelWithCorners ℝ EG HG) {G : Type v} [TopologicalSpace G] [ChartedSpace HG G]
    [IsManifold J ∞ G] [CompactSpace G]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : M → C(G, F))
    (hh : ContMDiff (I.prod J) 𝓘(ℝ, F) ∞ (fun p : M × G => h p.1 p.2)) :
    ContMDiff I 𝓘(ℝ, C(G, F)) ∞ h := by
  have hc : Continuous h := (ContinuousMap.curry ⟨fun p : M × G => h p.1 p.2, hh.continuous⟩).continuous
  intro x₀
  rw [contMDiffAt_iff]
  refine ⟨hc.continuousAt, ?_⟩
  simp only [mfld_simps]
  rw [contDiffWithinAt_infty]
  intro n
  have hnhds : (extChartAt I x₀).target ∈ 𝓝[range I] (extChartAt I x₀ x₀) :=
    extChartAt_target_mem_nhdsWithin x₀
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  set s : Set E := range I ∩ Metric.ball (extChartAt I x₀ x₀) r with hs
  have hst : s ⊆ (extChartAt I x₀).target := by
    rintro y ⟨hy1, hy2⟩
    exact hr' ⟨hy2, hy1⟩
  have hsc : Convex ℝ s := I.convex_range.inter (convex_ball _ _)
  have hsu : UniqueDiffOn ℝ s := I.uniqueDiffOn.inter Metric.isOpen_ball
  have hmem : extChartAt I x₀ x₀ ∈ s := ⟨mem_range_self _, Metric.mem_ball_self hr⟩
  have key : ContDiffOn ℝ n (fun a => h ((extChartAt I x₀).symm a)) s := by
    apply curry_contDiffOn J hsc hsu n
    have h1 : ContMDiffOn (𝓘(ℝ, E).prod J) (I.prod J) n
        (fun p : E × G => ((extChartAt I x₀).symm p.1, p.2)) (s ×ˢ univ) := by
      have h2 : ContMDiffOn 𝓘(ℝ, E) I n (extChartAt I x₀).symm s :=
        ((contMDiffOn_extChartAt_symm (n := ∞) x₀).of_le (by exact_mod_cast le_top)).mono hst
      refine ContMDiffOn.prodMk ?_ contMDiffOn_snd
      exact h2.comp contMDiffOn_fst (fun p hp => hp.1)
    exact (hh.of_le (by exact_mod_cast le_top)).comp_contMDiffOn h1
  refine (key _ hmem).mono_of_mem_nhdsWithin ?_
  exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr))

/-- A monotone, locally satisfiable property on a compact space can be satisfied globally. -/
theorem exists_common {X : Type*} [TopologicalSpace X] [CompactSpace X] {V : Type*}
    [SemilatticeSup V] [OrderBot V] (Q : V → Prop) (hbot : Q ⊥)
    (hsup : ∀ a b, Q a → Q b → Q (a ⊔ b)) (P : X → V → Prop)
    (hmono : ∀ x a b, a ≤ b → P x a → P x b)
    (hloc : ∀ x, ∃ a, Q a ∧ ∀ᶠ y in 𝓝 x, P y a) : ∃ a, Q a ∧ ∀ x, P x a := by
  have := isCompact_univ.induction_on (X := X) (p := fun S => ∃ a, Q a ∧ ∀ x ∈ S, P x a)
    ⟨⊥, hbot, by simp⟩ (fun s t hst ⟨a, ha, h⟩ => ⟨a, ha, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => ⟨a ⊔ b, hsup a b ha hb, fun x hx => hx.elim
      (fun hx => hmono x a _ le_sup_left (h x hx)) (fun hx => hmono x b _ le_sup_right (h' x hx))⟩)
    (fun x _ => by
      obtain ⟨a, ha, h⟩ := hloc x
      exact ⟨{y | P y a}, by rw [nhdsWithin_univ]; exact h, a, ha, fun y hy => hy⟩)
  obtain ⟨a, ha, h⟩ := this
  exact ⟨a, ha, fun x => h x (mem_univ x)⟩

/-- A smooth map with injective derivative at a point is injective near that point (corners allowed). -/
theorem local_inj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) (x₀ : M) (hinj : Function.Injective (mfderiv I 𝓘(ℝ, W) f x₀)) :
    ∃ U ∈ 𝓝 x₀, InjOn f U := by
  set φ := extChartAt I x₀ with hφ
  set h : E → W := f ∘ φ.symm with hh
  have hsm : ContDiffOn ℝ ∞ h φ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x₀)).contDiffOn
  have hu : UniqueDiffOn ℝ φ.target := uniqueDiffOn_extChartAt_target x₀
  have hnhds : φ.target ∈ 𝓝[range I] (φ x₀) := extChartAt_target_mem_nhdsWithin x₀
  have hmem : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  set D : E → (E →L[ℝ] W) := fun a => fderivWithin ℝ h φ.target a with hD
  have hDc : ContinuousOn D φ.target := hsm.continuousOn_fderivWithin hu (by simp)
  have hDd : ∀ a ∈ φ.target, HasFDerivWithinAt h (D a) φ.target a := fun a ha =>
    ((hsm.differentiableOn (by simp)) a ha).hasFDerivWithinAt
  have hD0 : Function.Injective (D (φ x₀)) := by
    have h1 : mfderiv I 𝓘(ℝ, W) f x₀ = fderivWithin ℝ h (range I) (φ x₀) :=
      (hf.mdifferentiableAt (by simp)).mfderiv
    have h2 : fderivWithin ℝ h (range I) (φ x₀) = D (φ x₀) :=
      fderivWithin_of_mem_nhdsWithin hnhds (I.uniqueDiffOn _ (mem_range_self _))
        (hDd _ hmem).differentiableWithinAt
    rw [← h2]
    exact h1 ▸ hinj
  obtain ⟨K, hK, hKD⟩ := (D (φ x₀)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hD0)
  have hK' : (0 : ℝ) < K := hK
  have hlow : ∀ u, ‖u‖ ≤ K * ‖D (φ x₀) u‖ := fun u => by
    simpa [dist_eq_norm] using hKD.le_mul_dist u 0
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 hnhds
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hDc _ hmem) (1 / (2 * K)) (by positivity)
  set s : Set E := range I ∩ Metric.ball (φ x₀) (min r δ) with hs
  have hst : s ⊆ φ.target := by
    rintro y ⟨hy1, hy2⟩
    exact hr' ⟨Metric.ball_subset_ball (min_le_left _ _) hy2, hy1⟩
  have hsc : Convex ℝ s := I.convex_range.inter (convex_ball _ _)
  have hinjs : InjOn h s := by
    intro a ha b hb hab
    have h1 := hsc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := h) (f' := D)
      (φ := D (φ x₀)) (C := 1 / (2 * K)) (fun x hx => (hDd x (hst hx)).mono hst) ?_ ha hb
    · rw [hab, sub_self, zero_sub, norm_neg] at h1
      have h2 := hlow (b - a)
      have h3 : ‖b - a‖ ≤ 1 / 2 * ‖b - a‖ := by
        calc ‖b - a‖ ≤ K * ‖D (φ x₀) (b - a)‖ := h2
          _ ≤ K * (1 / (2 * K) * ‖b - a‖) := by gcongr
          _ = 1 / 2 * ‖b - a‖ := by field_simp
      have h4 : ‖b - a‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm
    · intro x hx
      rw [← dist_eq_norm]
      exact (hδ' (hst hx) (Metric.ball_subset_ball (min_le_right _ _) hx.2)).le
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x₀) (min r δ), ?_, ?_⟩
  · exact Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ (lt_min hr hδ)))
  · rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ hyz
    apply φ.injOn hy hz
    apply hinjs ⟨extChartAt_target_subset_range x₀ (φ.map_source hy), hy'⟩
      ⟨extChartAt_target_subset_range x₀ (φ.map_source hz), hz'⟩
    simp only [hh, Function.comp_apply, φ.left_inv hy, φ.left_inv hz, hyz]

/-- Injectivity of the derivative is an open condition. -/
theorem local_imm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    (hf : ContMDiff I 𝓘(ℝ, W) ∞ f) (x₀ : M) (hinj : Function.Injective (mfderiv I 𝓘(ℝ, W) f x₀)) :
    ∀ᶠ y in 𝓝 x₀, Function.Injective (mfderiv I 𝓘(ℝ, W) f y) := by
  have h1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] W) 0
      (inTangentCoordinates I 𝓘(ℝ, W) id f (mfderiv I 𝓘(ℝ, W) f) x₀) x₀ :=
    ContMDiffAt.mfderiv_const (n := ∞) (hf x₀) (by simp)
  have h2 := h1.continuousAt
  have hsrc : ∀ᶠ y in 𝓝 x₀, y ∈ (chartAt HM x₀).source :=
    (chartAt HM x₀).open_source.mem_nhds (mem_chart_source HM x₀)
  have hform : ∀ y ∈ (chartAt HM x₀).source,
      (Function.Injective (inTangentCoordinates I 𝓘(ℝ, W) id f (mfderiv I 𝓘(ℝ, W) f) x₀ y) ↔
        Function.Injective (mfderiv I 𝓘(ℝ, W) f y)) := by
    intro y hy
    have hy' : y ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    have hfy : f y ∈ (chartAt W (f x₀)).source := by
      rw [chartAt_self_eq]; exact mem_univ _
    have hA : ∃ A : W ≃L[ℝ] W, ∀ u : W, A u =
        (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W) (extChartAt 𝓘(ℝ, W) (f x₀)) (f y)) u := by
      obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, W)) (x := f x₀) (y := f y)
        (by rw [extChartAt_source]; exact hfy)
      exact ⟨A, fun u => by rw [← hA]; rfl⟩
    have hB : ∃ B : E ≃L[ℝ] E, ∀ u : E, B u =
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ y)) u := by
      obtain ⟨B, hB⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := x₀)
        ((extChartAt I x₀).map_source hy')
      exact ⟨B, fun u => by rw [← hB]; rfl⟩
    obtain ⟨A, hA⟩ := hA
    obtain ⟨B, hB⟩ := hB
    have e := inTangentCoordinates_eq_mfderiv_comp (I := I) (I' := 𝓘(ℝ, W)) (f := id) (g := f)
      (ϕ := fun y => mfderiv I 𝓘(ℝ, W) f y) (x₀ := x₀) (x := y) hy hfy
    have e' : ∀ m : E →L[ℝ] W, m = mfderiv I 𝓘(ℝ, W) f y →
        ∀ u : E, inTangentCoordinates I 𝓘(ℝ, W) id f (mfderiv I 𝓘(ℝ, W) f) x₀ y u =
        A (m (B u)) := by
      intro m hm u
      rw [hA, hB, hm]
      exact congrArg (fun L => L u) e
    have key : ∀ m : E →L[ℝ] W, m = mfderiv I 𝓘(ℝ, W) f y → 
      (Function.Injective (inTangentCoordinates I 𝓘(ℝ, W) id f (mfderiv I 𝓘(ℝ, W) f) x₀ y) ↔
        Function.Injective m) := by
      intro m hm
      have e1 := e' m hm
      constructor
      · intro hi u v huv
        have h3 : B.symm u = B.symm v := hi ((e1 _).trans (Eq.trans (by simp [huv]) (e1 _).symm))
        exact B.symm.injective h3
      · intro hi u v huv
        exact B.injective (hi (A.injective ((e1 u).symm.trans (huv.trans (e1 v)))))
    exact key _ rfl
  have h3 : Function.Injective (inTangentCoordinates I 𝓘(ℝ, W) id f (mfderiv I 𝓘(ℝ, W) f) x₀ x₀) :=
    (hform x₀ (mem_chart_source HM x₀)).2 hinj
  have h4 := h2.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds h3)
  filter_upwards [h4, hsrc] with y hy hy'
  exact (hform y hy').1 hy

/-- From an equivariant immersion into a Hilbert representation to one into a finite-dimensional
invariant subspace. -/
theorem exists_fin_sub {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (π : G →* (H ≃ₗᵢ[ℝ] H)) (hπ : ∀ v, Continuous fun g => π g v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M]
    (F : M → H) (hF : ContMDiff I 𝓘(ℝ, H) ∞ F) (hFi : Function.Injective F)
    (hFd : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, H) F x)) :
    ∃ V : Submodule ℝ H, ∃ _ : FiniteDimensional ℝ V, (∀ g, ∀ w ∈ V, π g w ∈ V) ∧
      Function.Injective (fun x => V.starProjection (F x)) ∧
      ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, H) (fun x => V.starProjection (F x)) x) := by
  classical
  set Q : Submodule ℝ H → Prop := fun V => FiniteDimensional ℝ V ∧ ∀ g, ∀ w ∈ V, π g w ∈ V with hQ
  have hbot : Q ⊥ := ⟨inferInstance, fun g w hw => by simp_all⟩
  have hsup : ∀ a b, Q a → Q b → Q (a ⊔ b) := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨inferInstance, fun g w hw => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    exact Submodule.add_mem_sup (ha' g y hy) (hb' g z hz)
  have hmono : ∀ (u : H) (a b : Submodule ℝ H), a ≤ b → u ∉ aᗮ → u ∉ bᗮ := fun u a b hab h h' =>
    h (Submodule.orthogonal_le hab h')
  have hopen : ∀ V : Submodule ℝ H, IsOpen {u : H | u ∉ Vᗮ} := fun V =>
    V.isClosed_orthogonal.isOpen_compl
  have hpw : ∀ u : H, u ≠ 0 → ∃ V, Q V ∧ u ∉ Vᗮ := by
    intro u hu
    obtain ⟨V, h1, h2, w, hw, hwu⟩ := pw_exists μ π hπ u hu
    exact ⟨V, ⟨h1, h2⟩, fun h => hwu (h w hw)⟩
  -- derivative of the projected map
  have hsmV : ∀ V : Submodule ℝ H, ∀ _ : FiniteDimensional ℝ V,
      ContMDiff I 𝓘(ℝ, H) ∞ (fun x => V.starProjection (F x)) := fun V _ =>
    V.starProjection.contMDiff.comp hF
  have hdV : ∀ V : Submodule ℝ H, ∀ _ : FiniteDimensional ℝ V, ∀ x, ∀ u : E,
      mfderiv I 𝓘(ℝ, H) (fun x => V.starProjection (F x)) x u =
        V.starProjection (mfderiv I 𝓘(ℝ, H) F x u) := by
    intro V _ x u
    have h1 := V.starProjection.hasMFDerivAt (x := F x)
    have h2 := (hF.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have h3 := (h1.comp x h2).mfderiv
    exact congrArg (fun L => L u) h3
  have hdV' : ∀ V : Submodule ℝ H, ∀ _ : FiniteDimensional ℝ V, ∀ x,
      (Function.Injective (mfderiv I 𝓘(ℝ, H) (fun x => V.starProjection (F x)) x) ↔
        ∀ u : E, u ≠ 0 → (mfderiv I 𝓘(ℝ, H) F x u : H) ∉ Vᗮ) := by
    intro V _ x
    have key : ∀ m T : E →L[ℝ] H, (∀ u, m u = V.starProjection (T u)) →
        (Function.Injective m ↔ ∀ u : E, u ≠ 0 → T u ∉ Vᗮ) := by
      intro m T hm
      rw [injective_iff_map_eq_zero]
      refine forall_congr' fun u => ?_
      rw [hm u, Submodule.starProjection_apply_eq_zero_iff]
      tauto
    exact key _ _ (hdV V ‹_› x)
  have hlocd : ∀ x : M, ∃ V, Q V ∧ ∀ u : E, u ≠ 0 → (mfderiv I 𝓘(ℝ, H) F x u : H) ∉ Vᗮ := by
    intro x
    have key : ∀ T : E →L[ℝ] H, Function.Injective T → ∃ V, Q V ∧ ∀ u : E, u ≠ 0 → T u ∉ Vᗮ := by
      intro T hT
      obtain ⟨V, hV, hV'⟩ := exists_common (X := Metric.sphere (0 : E) 1) Q hbot hsup
        (fun u V => T u ∉ Vᗮ) (fun u a b hab => hmono _ a b hab) (fun u => by
          have hu : T u ≠ 0 := by
            intro h0
            have h1 : (u : E) = 0 := hT (by rw [h0, map_zero])
            have h2 : ‖(u : E)‖ = 1 := by simpa using u.2
            rw [h1, norm_zero] at h2
            exact zero_ne_one h2
          obtain ⟨V, hV, hV'⟩ := hpw _ hu
          refine ⟨V, hV, ?_⟩
          have hc : Continuous fun u : Metric.sphere (0 : E) 1 => T u := by fun_prop
          exact hc.continuousAt.eventually ((hopen V).mem_nhds hV'))
      refine ⟨V, hV, fun u hu h => ?_⟩
      have hu' : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
      refine hV' ⟨‖u‖⁻¹ • u, by simp [norm_smul, hu']⟩ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ h
    exact key _ (hFd x)
  obtain ⟨V₁, hV₁, hV₁'⟩ := exists_common (X := M) Q hbot hsup
    (fun x V => ∀ u : E, u ≠ 0 → (mfderiv I 𝓘(ℝ, H) F x u : H) ∉ Vᗮ)
    (fun x a b hab h u hu => hmono _ a b hab (h u hu)) (fun x => by
      obtain ⟨V, hV, hV'⟩ := hlocd x
      refine ⟨V, hV, ?_⟩
      have := local_imm I (hsmV V hV.1) x ((hdV' V hV.1 x).2 hV')
      filter_upwards [this] with y hy
      exact (hdV' V hV.1 y).1 hy)
  obtain ⟨V₂, hV₂, hV₂'⟩ := exists_common (X := M × M) Q hbot hsup
    (fun p V => p.1 ≠ p.2 → F p.1 - F p.2 ∉ Vᗮ)
    (fun p a b hab h hp => hmono _ a b hab (h hp)) (fun p => by
      by_cases hp : p.1 = p.2
      · obtain ⟨V, hV, hV'⟩ := hlocd p.1
        refine ⟨V, hV, ?_⟩
        have := hV.1
        obtain ⟨U, hU, hU'⟩ := local_inj I (hsmV V hV.1) p.1 ((hdV' V hV.1 p.1).2 hV')
        have h1 : ∀ᶠ q : M × M in 𝓝 p, q.1 ∈ U := continuous_fst.continuousAt.eventually hU
        have h2 : ∀ᶠ q : M × M in 𝓝 p, q.2 ∈ U :=
          continuous_snd.continuousAt.eventually (by rw [← hp]; exact hU)
        filter_upwards [h1, h2] with q hq1 hq2 hne h
        apply hne
        apply hU' hq1 hq2
        rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub, sub_eq_zero] at h
        exact h
      · obtain ⟨V, hV, hV'⟩ := hpw (F p.1 - F p.2) (sub_ne_zero.2 fun h => hp (hFi h))
        refine ⟨V, hV, ?_⟩
        have hc : Continuous fun q : M × M => F q.1 - F q.2 :=
          (hF.continuous.comp continuous_fst).sub (hF.continuous.comp continuous_snd)
        filter_upwards [hc.continuousAt.eventually ((hopen V).mem_nhds hV')] with q hq _
        exact hq)
  have hV := hsup _ _ hV₁ hV₂
  have hVf := hV.1
  refine ⟨V₁ ⊔ V₂, hV.1, hV.2, ?_, fun x => (hdV' _ hV.1 x).2 fun u hu =>
    hmono _ _ _ le_sup_left (hV₁' x u hu)⟩
  intro x y hxy
  by_contra hne
  have h5 : F x - F y ∈ (V₁ ⊔ V₂)ᗮ := by
    rw [← Submodule.starProjection_apply_eq_zero_iff, map_sub, sub_eq_zero]
    exact hxy
  exact hmono _ _ _ (le_sup_right : V₂ ≤ V₁ ⊔ V₂) (hV₂' (x, y) hne) h5

/-- Assembly: an equivariant injective immersion into a finite-dimensional subspace of a Hilbert
representation gives a smooth orthogonal representation and an equivariant embedding. The
representation on the span of the image is automatically smooth, since orbit maps are. -/
theorem assemble {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
    [TopologicalSpace HG] (J : ModelWithCorners ℝ EG HG)
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (π : G →* (H ≃ₗᵢ[ℝ] H))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ E HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [CompactSpace M] [MulAction G M]
    (hact : ContMDiff (J.prod I) I ∞ (fun p : G × M => p.1 • p.2))
    (f₁ : M → H) (hf : ContMDiff I 𝓘(ℝ, H) ∞ f₁) (hinj : Function.Injective f₁)
    (himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, H) f₁ x))
    (heq : ∀ (g : G) (x : M), f₁ (g • x) = π g (f₁ x))
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] (hV : ∀ x, f₁ x ∈ V) :
    ∃ (N : ℕ) (ρ : G →* (EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)))
      (f : M → EuclideanSpace ℝ (Fin N)),
      ContMDiff (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
        (fun p : G × EuclideanSpace ℝ (Fin N) => ρ p.1 p.2) ∧
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f ∧
      Topology.IsEmbedding f ∧
      (∀ x : M, Function.Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f x)) ∧
      (∀ (g : G) (x : M), f (g • x) = ρ g (f x)) := by
  classical
  set W : Submodule ℝ H := Submodule.span ℝ (range f₁) with hW
  have hWV : W ≤ V := Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hV x)
  have hWf : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hWV
  have hmem : ∀ x, f₁ x ∈ W := fun x => Submodule.subset_span ⟨x, rfl⟩
  have hWinv : ∀ g, ∀ w ∈ W, π g w ∈ W := by
    intro g w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨x, rfl⟩ := hw; rw [← heq]; exact hmem _
    | zero => rw [map_zero]; exact W.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact W.smul_mem c ha
  have hWsm : ∀ w ∈ W, ContMDiff J 𝓘(ℝ, H) ∞ (fun g => π g w) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      simp only [← heq]
      have h1 : ContMDiff J (J.prod I) ∞ (fun g : G => (g, x)) := contMDiff_id.prodMk contMDiff_const
      exact hf.comp (hact.comp h1)
    | zero => simp only [map_zero]; exact contMDiff_const
    | add a b _ _ ha hb => simp only [map_add]; exact ha.add hb
    | smul c a _ ha => simp only [map_smul]; exact (c • ContinuousLinearMap.id ℝ H).contMDiff.comp ha
  let πW : G →* (W ≃ₗᵢ[ℝ] W) :=
    { toFun := fun g =>
        { toFun := fun w => ⟨π g w, hWinv g w w.2⟩
          invFun := fun w => ⟨π g⁻¹ w, hWinv g⁻¹ w w.2⟩
          map_add' := fun a b => by ext; simp
          map_smul' := fun c a => by ext; simp
          left_inv := fun w => by ext; simp
          right_inv := fun w => by ext; simp
          norm_map' := fun w => by simp }
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hπW : ∀ g (w : W), ((πW g w : W) : H) = π g w := fun g w => rfl
  let b := stdOrthonormalBasis ℝ W
  let ψ : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) := b.repr
  let ρ : G →* (EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) :=
    { toFun := fun g => ψ.symm.trans ((πW g).trans ψ)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hρ : ∀ g v, ρ g v = ψ (πW g (ψ.symm v)) := fun g v => rfl
  let C : H →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    (ψ.toContinuousLinearEquiv : W →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W))).comp
      W.orthogonalProjectionOnto
  have hC : ∀ w : W, C (w : H) = ψ w := fun w => by
    change ψ (W.orthogonalProjectionOnto (w : H)) = ψ w
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →L[ℝ] H :=
    W.subtypeL.comp (ψ.symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) →L[ℝ] W)
  have hL : ∀ v, L v = (ψ.symm v : H) := fun v => rfl
  have hLf : ∀ x, L (C (f₁ x)) = f₁ x := fun x => by
    have := hC ⟨f₁ x, hmem x⟩
    rw [hL]
    change C (f₁ x) = _ at this
    rw [this, LinearIsometryEquiv.symm_apply_apply]
  have hfsm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) ∞
      (fun x => C (f₁ x)) := C.contMDiff.comp hf
  refine ⟨Module.finrank ℝ W, ρ, fun x => C (f₁ x), ?_, hfsm, ?_, ?_, ?_⟩
  · have h1 : ∀ p : G × EuclideanSpace ℝ (Fin (Module.finrank ℝ W)),
        ρ p.1 p.2 = ∑ i, p.2 i • C (π p.1 (b i)) := by
      rintro ⟨g, v⟩
      have h2 : ψ.symm v = ∑ i, v i • b i := (b.sum_repr_symm v).symm
      simp only
      rw [hρ, h2, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, ← hC, hπW]
    simp only [h1]
    refine contMDiff_finset_sum fun i _ => ?_
    have h3 : ContMDiff (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W)))) 𝓘(ℝ, ℝ) ∞
        (fun p : G × EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) => p.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_snd
    have h4 : ContMDiff (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) ∞
        (fun p : G × EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) => C (π p.1 (b i))) :=
      C.contMDiff.comp ((hWsm (b i) (b i).2).comp contMDiff_fst)
    exact h3.smul h4
  · refine (hfsm.continuous.isClosedEmbedding ?_).isEmbedding
    intro x y hxy
    apply hinj
    rw [← hLf x, ← hLf y]
    exact congrArg L hxy
  · intro x
    have h1 := L.hasMFDerivAt (x := C (f₁ x))
    have h2 := (hfsm.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have h3 := (h1.comp x h2).mfderiv
    have h4 : (L ∘ fun x => C (f₁ x)) = f₁ := funext hLf
    rw [h4] at h3
    have h5 := himm x
    rw [h3] at h5
    exact fun u v huv => h5 (congrArg L huv)
  · intro g x
    have h1 : C (f₁ x) = ψ ⟨f₁ x, hmem x⟩ := hC ⟨f₁ x, hmem x⟩
    have h2 : C (f₁ (g • x)) = ψ ⟨f₁ (g • x), hmem (g • x)⟩ := hC ⟨f₁ (g • x), hmem (g • x)⟩
    change C (f₁ (g • x)) = ρ g (C (f₁ x))
    rw [h1, h2, hρ, LinearIsometryEquiv.symm_apply_apply]
    congr 1
    ext
    rw [hπW]
    exact heq g x

/-- The left regular representation on `L²(G; F)`, with its action on classes of continuous maps. -/
theorem exists_regular_rep {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.Regular]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [SecondCountableTopology F] :
    ∃ π : G →* (Lp F 2 μ ≃ₗᵢ[ℝ] Lp F 2 μ), (∀ v, Continuous fun g => π g v) ∧
      ∀ (h : G) (f f' : C(G, F)), (∀ g, f' g = f (h⁻¹ * g)) →
        π h (ContinuousMap.toLp 2 μ ℝ f) = ContinuousMap.toLp 2 μ ℝ f' := by
  let π : G →* (Lp F 2 μ ≃ₗᵢ[ℝ] Lp F 2 μ) :=
    { toFun := fun h =>
        { toFun := fun f => DomMulAct.mk h⁻¹ • f
          invFun := fun f => DomMulAct.mk h • f
          map_add' := fun a b => smul_add _ _ _
          map_smul' := fun c a => smul_comm _ _ _
          left_inv := fun f => by
            simp only [smul_smul, ← DomMulAct.mk_mul, inv_mul_cancel, DomMulAct.mk_one, one_smul]
          right_inv := fun f => by
            simp only [smul_smul, ← DomMulAct.mk_mul, mul_inv_cancel, DomMulAct.mk_one, one_smul]
          norm_map' := fun f => DomMulAct.norm_smul_Lp _ _ }
      map_one' := by
        ext1 f
        change DomMulAct.mk (1 : G)⁻¹ • f = f
        rw [inv_one, DomMulAct.mk_one, one_smul]
      map_mul' := fun a b => by
        ext1 f
        change DomMulAct.mk (a * b)⁻¹ • f = DomMulAct.mk a⁻¹ • (DomMulAct.mk b⁻¹ • f)
        rw [smul_smul, ← DomMulAct.mk_mul, mul_inv_rev] }
  refine ⟨π, fun v => ?_, fun h f f' hff => ?_⟩
  · have h2 : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    change Continuous fun g : G => DomMulAct.mk g⁻¹ • v
    exact (DomMulAct.continuous_mk.comp continuous_inv).smul continuous_const
  · change DomMulAct.mk h⁻¹ • (ContinuousMap.toLp 2 μ ℝ f) = ContinuousMap.toLp 2 μ ℝ f'
    apply Lp.ext
    refine (DomMulAct.smul_Lp_ae_eq _ _).trans ?_
    have h1 : ∀ᵐ g ∂μ, (ContinuousMap.toLp 2 μ ℝ f) (h⁻¹ • g) = f (h⁻¹ • g) :=
      (measurePreserving_smul h⁻¹ μ).quasiMeasurePreserving.ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) μ f)
    filter_upwards [h1, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f'] with g hg hg'
    rw [hg', hff]
    simpa using hg

end MP

theorem OMA.solution : type_of% @OMA.S_mo_434857.main := by
  intro d n G M _ _ _ _ _ _ _ _ _ _ _ _ _ hact
  have hG : IsTopologicalGroup G :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
  have hG2 : SecondCountableTopology G :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) G
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
    simpa using this⟩
  -- Whitney embedding
  obtain ⟨k, e, he, hec, hed⟩ :=
    exists_embedding_euclidean_of_compact (I := modelWithCornersEuclideanQuadrant n) (M := M)
  -- the orbit map into `C(G, ℝᵏ)`
  have hjoint : ContMDiff ((modelWithCornersEuclideanQuadrant n).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin d))) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun p : M × G => e (p.2⁻¹ • p.1)) := by
    have h1 : ContMDiff ((modelWithCornersEuclideanQuadrant n).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin d)).prod (modelWithCornersEuclideanQuadrant n)) ∞
        (fun p : M × G => (p.2⁻¹, p.1)) :=
      contMDiff_snd.inv.prodMk contMDiff_fst
    exact he.comp (hact.comp h1)
  let Φ : M → C(G, EuclideanSpace ℝ (Fin k)) := fun x =>
    ⟨fun g => e (g⁻¹ • x), hjoint.continuous.comp (by fun_prop : Continuous fun g : G => (x, g))⟩
  have hΦ : ContMDiff (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, C(G, EuclideanSpace ℝ (Fin k))) ∞ Φ :=
    MP.curry_contMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) Φ hjoint
  obtain ⟨π, hπc, hπ⟩ := MP.exists_regular_rep μ (EuclideanSpace ℝ (Fin k))
  let T := ContinuousMap.toLp (α := G) (E := EuclideanSpace ℝ (Fin k)) 2 μ ℝ
  have hTinj : Function.Injective T := ContinuousMap.toLp_injective μ
  let F : M → Lp (EuclideanSpace ℝ (Fin k)) 2 μ := fun x => T (Φ x)
  have hF : ContMDiff (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, Lp (EuclideanSpace ℝ (Fin k)) 2 μ) ∞ F := T.contMDiff.comp hΦ
  have hFeq : ∀ (g : G) (x : M), F (g • x) = π g (F x) := by
    intro g x
    refine (hπ g (Φ x) (Φ (g • x)) fun a => ?_).symm
    change e (a⁻¹ • g • x) = e ((g⁻¹ * a)⁻¹ • x)
    rw [smul_smul, mul_inv_rev, inv_inv]
  let ev : C(G, EuclideanSpace ℝ (Fin k)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ContinuousMap.evalCLM ℝ (1 : G)
  have hev : ∀ x, ev (Φ x) = e x := fun x => by
    change e ((1 : G)⁻¹ • x) = e x
    rw [inv_one, one_smul]
  have hFi : Function.Injective F := by
    intro x y hxy
    apply hec.injective
    rw [← hev x, ← hev y]
    exact congrArg ev (hTinj hxy)
  have hFd : ∀ x, Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, Lp (EuclideanSpace ℝ (Fin k)) 2 μ) F x) := by
    intro x
    have h2 := (hΦ.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have h3 := ((ev.hasMFDerivAt (x := Φ x)).comp x h2).mfderiv
    have h4 := ((T.hasMFDerivAt (x := Φ x)).comp x h2).mfderiv
    have h5 : (ev ∘ Φ) = e := funext hev
    rw [h5] at h3
    have h6 := hed x
    rw [h3] at h6
    change Function.Injective (mfderiv (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, Lp (EuclideanSpace ℝ (Fin k)) 2 μ) (T ∘ Φ) x)
    rw [h4]
    intro u v huv
    exact h6 (congrArg ev (hTinj huv))
  obtain ⟨V, hVf, hVinv, hVi, hVd⟩ := MP.exists_fin_sub μ π hπc
    (modelWithCornersEuclideanQuadrant n) F hF hFi hFd
  have hVproj : ∀ (g : G) (w : Lp (EuclideanSpace ℝ (Fin k)) 2 μ),
      V.starProjection (π g w) = π g (V.starProjection w) := by
    intro g w
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hVinv g _ (V.starProjection_apply_mem w)) ?_
    intro z hz
    have h1 : z = π g (π g⁻¹ z) := by
      have h7 : (π g * π g⁻¹) z = z := by rw [← map_mul, mul_inv_cancel, map_one]; rfl
      exact h7.symm
    rw [← map_sub, h1, LinearIsometryEquiv.inner_map_map]
    exact V.starProjection_inner_eq_zero w _ (hVinv g⁻¹ z hz)
  exact MP.assemble 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) π (modelWithCornersEuclideanQuadrant n) hact
    (fun x => V.starProjection (F x)) (V.starProjection.contMDiff.comp hF) hVi hVd
    (fun g x => by rw [hFeq, hVproj]) V (fun x => V.starProjection_apply_mem _)
