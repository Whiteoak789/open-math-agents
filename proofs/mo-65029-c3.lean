import OMAStatements.S_mo_65029_c3

/-!
# Proof of mo-65029-c3

We prove all six characterizations of exceptional sets in Egoroff's theorem for sequences
of smooth functions converging almost everywhere on a compact interval `[a, b]` to an
`L¹` limit, together with the Oxtoby-type smooth counterexample on `[0, 1]` whose
non-uniform convergence set is all of `[0, 1]`.
-/

open Filter MeasureTheory Set Topology

namespace OMA.Proof_mo_65029_c3

open OMA.S_mo_65029_c3

/-! ## General topological and uniform-convergence lemmas -/

private lemma tendstoUniformlyOn_of_uniformCauchySeqOn_of_tendsto
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ}
    (hc : UniformCauchySeqOn f atTop S)
    (ht : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (nhds (g x))) :
    TendstoUniformlyOn f g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.uniformCauchySeqOn_iff] at hc
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
  have hle : dist (g x) (f n x) ≤ ε / 2 := by
    have ht_dist : Tendsto (fun m => dist (f m x) (f n x)) atTop (nhds (dist (g x) (f n x))) :=
      (ht x hx).dist tendsto_const_nhds
    refine le_of_tendsto ht_dist ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
    exact (hN m hm n hn x hx).le
  linarith

private lemma uniformCauchySeqOn_closure
    {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hcont : ∀ n, Continuous (f n))
    (hc : UniformCauchySeqOn f atTop S) :
    UniformCauchySeqOn f atTop (closure S) := by
  rw [Metric.uniformCauchySeqOn_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have hclosed : IsClosed {y : ℝ | dist (f m y) (f n y) ≤ ε / 2} :=
    isClosed_le ((hcont m).dist (hcont n)) continuous_const
  have hsub : S ⊆ {y : ℝ | dist (f m y) (f n y) ≤ ε / 2} :=
    fun y hy => (hN m hm n hn y hy).le
  have hle : dist (f m x) (f n x) ≤ ε / 2 := closure_minimal hsub hclosed hx
  linarith

private lemma isClosed_nonUniformSet (I : Set ℝ) (hI : IsClosed I) (f : ℕ → ℝ → ℝ) :
    IsClosed (nonUniformSet I f) := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxI : x ∈ I
  · have : ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ UniformCauchySeqOn f atTop (I ∩ U) := by
      by_contra hall
      push Not at hall
      exact hx ⟨hxI, hall⟩
    obtain ⟨U, hUopen, hxU, hUc⟩ := this
    refine ⟨U, ?_, hUopen, hxU⟩
    intro y hyU hyK
    exact hyK.2 U hUopen hyU hUc
  · refine ⟨Iᶜ, ?_, hI.isOpen_compl, hxI⟩
    intro y hyI hyK
    exact hyI hyK.1

private lemma uniformCauchySeqOn_of_compact_subset_diff
    {I K : Set ℝ} {f : ℕ → ℝ → ℝ}
    (hK : IsCompact K) (hsub : K ⊆ I \ nonUniformSet I f) :
    UniformCauchySeqOn f atTop K := by
  classical
  have hcov : ∀ x ∈ K, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ UniformCauchySeqOn f atTop (I ∩ U) := by
    intro x hx
    have hx' := hsub hx
    by_contra hall
    push Not at hall
    exact hx'.2 ⟨hx'.1, hall⟩
  choose U hUopen hxU hUc using hcov
  let U' : ℝ → Set ℝ := fun x => if h : x ∈ K then U x h else ∅
  have hKcov : K ⊆ ⋃ x ∈ K, U' x := by
    intro x hx
    exact Set.mem_biUnion hx (by simp [U', hx, hxU x hx])
  obtain ⟨t, ht_sub, ht_fin, hfin⟩ :=
    hK.elim_finite_subcover_image (fun x hx => by simp [U', hx, hUopen x hx]) hKcov
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hN : ∀ x ∈ t, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ I ∩ U' x,
      dist (f m y) (f n y) < ε := by
    intro x hx
    have hxK : x ∈ K := ht_sub hx
    have := (Metric.uniformCauchySeqOn_iff.mp (hUc x hxK)) ε hε
    simpa [U', hxK] using this
  choose N hNprop using hN
  let Nmax : ℕ := ht_fin.toFinset.sup (fun x => if h : x ∈ t then N x h else 0)
  refine ⟨Nmax, fun m hm n hn y hy => ?_⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (hfin hy)
  have hle : N x hxt ≤ Nmax := by
    have hxmem : x ∈ ht_fin.toFinset := ht_fin.mem_toFinset.mpr hxt
    have := Finset.le_sup (f := fun x => if h : x ∈ t then N x h else 0) hxmem
    simpa [hxt] using this
  exact hNprop x hxt m (hle.trans hm) n (hle.trans hn) y ⟨(hsub hy).1, hyU⟩

private lemma finite_of_isCompact_of_isUnionOfIsolatedPoints {S : Set ℝ}
    (hS : IsCompact S) (hiso : IsUnionOfIsolatedPoints S) : S.Finite := by
  choose U hUopen hUeq using hiso
  have hsub : S ⊆ ⋃ x : S, U x.1 x.2 := by
    intro x hx
    have hmem : x ∈ U x hx ∩ S := by rw [hUeq x hx]; rfl
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem.1⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun x : S => U x.1 x.2)
    (fun x => hUopen x.1 x.2) hsub
  refine (t.finite_toSet.image Subtype.val).subset ?_
  intro x hx
  obtain ⟨y, hyt, hxU⟩ := Set.mem_iUnion₂.mp (ht hx)
  have hxy : x ∈ U y.1 y.2 ∩ S := ⟨hxU, hx⟩
  rw [hUeq y.1 y.2] at hxy
  exact ⟨y, hyt, hxy.symm⟩

private lemma countable_of_isUnionOfIsolatedPoints {S : Set ℝ}
    (hiso : IsUnionOfIsolatedPoints S) : S.Countable := by
  let B := TopologicalSpace.countableBasis ℝ
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis ℝ
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis ℝ
  have hchoose : ∀ x : S, ∃ V ∈ B, x.1 ∈ V ∧ V ∩ S = {x.1} := by
    intro x
    obtain ⟨U, hUopen, hUeq⟩ := hiso x.1 x.2
    have hxU : x.1 ∈ U := by
      have : x.1 ∈ U ∩ S := by rw [hUeq]; rfl
      exact this.1
    obtain ⟨V, hVB, hxV, hVU⟩ := hB_basis.mem_nhds_iff.mp (hUopen.mem_nhds hxU)
    refine ⟨V, hVB, hxV, ?_⟩
    apply Set.Subset.antisymm
    · intro y hy
      exact hUeq ▸ ⟨hVU hy.1, hy.2⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hxV, x.2⟩
  choose V hVB hxV hVeq using hchoose
  have hinj : Function.Injective (fun x : S => (⟨V x, hVB x⟩ : B)) := by
    intro x y hxy
    have hV : V x = V y := congrArg Subtype.val hxy
    have hxmem : x.1 ∈ V y ∩ S := ⟨hV ▸ hxV x, x.2⟩
    rw [hVeq y] at hxmem
    exact Subtype.ext hxmem
  have : Countable B := hB_count.to_subtype
  have : Countable S := hinj.countable
  exact Set.to_countable S

private lemma isUnionOfIsolatedPoints_subset {S T : Set ℝ}
    (hS : IsUnionOfIsolatedPoints S) (hsub : T ⊆ S) : IsUnionOfIsolatedPoints T := by
  intro x hx
  obtain ⟨U, hUopen, hUeq⟩ := hS x (hsub hx)
  refine ⟨U, hUopen, ?_⟩
  apply Set.Subset.antisymm
  · intro y hy
    exact hUeq ▸ ⟨hy.1, hsub hy.2⟩
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    have : y ∈ U ∩ S := by rw [hUeq]; rfl
    exact ⟨this.1, hx⟩

private lemma isUnionOfIsolatedPoints_of_finite {S : Set ℝ} (hS : S.Finite) :
    IsUnionOfIsolatedPoints S := by
  intro x hx
  have hclosed : IsClosed (S \ {x}) := (hS.subset Set.sdiff_subset).isClosed
  refine ⟨(S \ {x})ᶜ, hclosed.isOpen_compl, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
    not_not]
  constructor
  · rintro ⟨h, hyS⟩; exact h hyS
  · rintro rfl; exact ⟨fun _ => rfl, hx⟩

private lemma nonUniformSet_subset_of_closed_uniform
    {I E : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hEclosed : IsClosed E)
    (hunif : TendstoUniformlyOn f g atTop (I \ E)) :
    nonUniformSet I f ⊆ E := by
  intro x hx
  by_contra hxE
  have hUopen : IsOpen Eᶜ := hEclosed.isOpen_compl
  have hUc : UniformCauchySeqOn f atTop (I ∩ Eᶜ) := by
    have : I ∩ Eᶜ = I \ E := rfl
    rw [this]
    exact hunif.uniformCauchySeqOn
  exact hx.2 Eᶜ hUopen hxE hUc

private lemma tailSet_antitone {I : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (k : ℕ) :
    Antitone (tailSet I f g k) := by
  intro M N hMN x hx
  obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨i, hMN.trans hi, hix⟩

private lemma egoroffSet_mono_of_antitone_n
    {I : Set ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {n : ℕ → ℝ → ℕ}
    (hn : ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → ∀ k, n k ε₂ ≤ n k ε₁) :
    ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → egoroffSet I f g n ε₁ ⊆ egoroffSet I f g n ε₂ := by
  intro ε₁ ε₂ h₁ h₁₂ x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨k, tailSet_antitone k (hn ε₁ ε₂ h₁ h₁₂ k) hk⟩

private lemma tendsto_volume_tailSet_zero
    {a b : ℝ} {f : ℕ → ℝ → ℝ} {f₀ g : ℝ → ℝ}
    (hcont : ∀ n, Continuous (f n))
    (hint : IntegrableOn f₀ (Set.Icc a b) volume)
    (hae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), Tendsto (fun n => f n x) atTop (nhds (f₀ x)))
    (hg : g =ᵐ[volume.restrict (Set.Icc a b)] f₀)
    (k : ℕ) :
    Tendsto (fun N => volume (tailSet (Set.Icc a b) f g k N)) atTop (nhds 0) := by
  let I := Set.Icc a b
  have hm0 : AEMeasurable f₀ (volume.restrict I) := hint.aestronglyMeasurable.aemeasurable
  let g₀ : ℝ → ℝ := hm0.mk f₀
  have hg₀_meas : Measurable g₀ := hm0.measurable_mk
  have hg₀_ae : g =ᵐ[volume.restrict I] g₀ := hg.trans hm0.ae_eq_mk
  have hae_g₀ : ∀ᵐ x ∂(volume.restrict I), Tendsto (fun n => f n x) atTop (nhds (g₀ x)) := by
    filter_upwards [hae, hm0.ae_eq_mk] with x hx hxeq
    simpa [g₀, hxeq] using hx
  have hvol_eq : ∀ N, volume (tailSet I f g k N) = volume (tailSet I f g₀ k N) := by
    intro N
    refine measure_congr ?_
    have hbad : volume ({x ∈ I | g x ≠ g₀ x} : Set ℝ) = 0 := by
      have heq : ({x ∈ I | g x ≠ g₀ x} : Set ℝ) = {x : ℝ | g x ≠ g₀ x} ∩ I := by
        ext x; simp [and_comm]
      rw [heq, ← Measure.restrict_apply' measurableSet_Icc]
      exact ae_iff.mp hg₀_ae
    have hunion :
        (⋃ i ≥ N, {x ∈ I | 1 / ((k : ℝ) + 1) ≤ |f i x - g x|}) =ᵐ[volume]
        (⋃ i ≥ N, {x ∈ I | 1 / ((k : ℝ) + 1) ≤ |f i x - g₀ x|}) := by
      rw [ae_eq_set]
      constructor <;> refine measure_mono_null ?_ hbad
      · intro x ⟨hx1, hx2⟩
        obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hx1
        refine ⟨hix.1, fun heq => hx2 ?_⟩
        exact Set.mem_iUnion₂.mpr ⟨i, hi, hix.1, heq ▸ hix.2⟩
      · intro x ⟨hx1, hx2⟩
        obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hx1
        refine ⟨hix.1, fun heq => hx2 ?_⟩
        exact Set.mem_iUnion₂.mpr ⟨i, hi, hix.1, heq.symm ▸ hix.2⟩
    exact hunion
  have hvol_eq' : ∀ N, volume (tailSet (Set.Icc a b) f g k N) = volume (tailSet I f g₀ k N) :=
    hvol_eq
  simp_rw [hvol_eq']
  have hmeas : ∀ N, MeasurableSet (tailSet I f g₀ k N) := by
    intro N
    refine MeasurableSet.biUnion (Set.to_countable _) fun i _ => ?_
    exact measurableSet_Icc.inter
      (measurableSet_le measurable_const (((hcont i).measurable.sub hg₀_meas).abs))
  have hfin : volume (tailSet I f g₀ k 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := a) (b := b)).ne (measure_mono ?_)
    intro x hx
    obtain ⟨i, _, hix⟩ := Set.mem_iUnion₂.mp hx
    exact hix.1
  have hinter : volume (⋂ N : ℕ, tailSet I f g₀ k N) = 0 := by
    have hsub : (⋂ N : ℕ, tailSet I f g₀ k N) ⊆ I := by
      intro x hx
      have h0 := Set.mem_iInter.mp hx 0
      obtain ⟨i, _, hix⟩ := Set.mem_iUnion₂.mp h0
      exact hix.1
    have hnull : volume ((⋂ N : ℕ, tailSet I f g₀ k N) ∩ I) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Icc]
      refine measure_mono_null ?_ (ae_iff.mp hae_g₀)
      intro x hx htend
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hev := (Metric.tendsto_atTop.mp htend) (1 / ((k : ℝ) + 1)) hpos
      obtain ⟨N, hN⟩ := hev
      obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx N)
      have hlt := hN i hi
      rw [Real.dist_eq] at hlt
      linarith [hix.2]
    rwa [Set.inter_eq_left.mpr hsub] at hnull
  have ht := tendsto_measure_iInter_atTop
    (fun N => (hmeas N).nullMeasurableSet) (tailSet_antitone k) ⟨0, hfin⟩
  rwa [hinter] at ht

/-! ## Canonical pointwise-limit representative -/

open scoped Classical in
private noncomputable def canonLim (f : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ L : ℝ, Tendsto (fun n => f n x) atTop (nhds L) then h.choose else f₀ x

private lemma canonLim_tendsto {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {x : ℝ}
    (hx : ∃ L : ℝ, Tendsto (fun n => f n x) atTop (nhds L)) :
    Tendsto (fun n => f n x) atTop (nhds (canonLim f f₀ x)) := by
  simp only [canonLim, dif_pos hx]
  exact hx.choose_spec

private lemma canonLim_ae_eq {I : Set ℝ} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hae : ∀ᵐ x ∂(volume.restrict I), Tendsto (fun n => f n x) atTop (nhds (f₀ x))) :
    canonLim f f₀ =ᵐ[volume.restrict I] f₀ := by
  filter_upwards [hae] with x hx
  have hex : ∃ L : ℝ, Tendsto (fun n => f n x) atTop (nhds L) := ⟨f₀ x, hx⟩
  exact tendsto_nhds_unique (canonLim_tendsto hex) hx

private lemma tendsto_canonLim_of_uniformCauchySeqOn {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {S : Set ℝ}
    (hc : UniformCauchySeqOn f atTop S) :
    TendstoUniformlyOn f (canonLim f f₀) atTop S := by
  refine tendstoUniformlyOn_of_uniformCauchySeqOn_of_tendsto hc ?_
  intro x hx
  have hcs : CauchySeq (fun n => f n x) := hc.cauchySeq hx
  exact canonLim_tendsto (cauchySeq_tendsto_of_complete hcs)

/-! ## Conjunct 6 helper: countable cover by uniformly Cauchy sets -/

private lemma exists_countable_uniformCauchy_cover
    {I : Set ℝ} {f : ℕ → ℝ → ℝ} (hI : IsClosed I)
    (hnoP : ¬ ∃ P ⊆ I, IsClosed P ∧ P.Nonempty ∧
      (∀ x ∈ P, ¬ ∃ U, IsOpen U ∧ U ∩ P = {x}) ∧
      ∀ U, IsOpen U → (U ∩ P).Nonempty → ¬ UniformCauchySeqOn f atTop (U ∩ P)) :
    ∃ C : ℕ → Set ℝ,
      (∀ j, UniformCauchySeqOn f atTop (C j)) ∧
      I \ divergenceSet I f ⊆ ⋃ j : ℕ, C j := by
  let D := divergenceSet I f
  let Good : Set (Set ℝ) := fun V =>
    IsOpen V ∧ ∃ C : ℕ → Set ℝ, (∀ j, UniformCauchySeqOn f atTop (C j)) ∧
      V ∩ (I \ D) ⊆ ⋃ j : ℕ, C j
  let W : Set ℝ := ⋃₀ Good
  have hW_open : IsOpen W := isOpen_sUnion fun V hV => hV.1
  obtain ⟨S, hS_count, hS_sub, hS_eq⟩ :=
    TopologicalSpace.isOpen_sUnion_countable Good (fun V hV => hV.1)
  have hW_good : ∃ C : ℕ → Set ℝ, (∀ j, UniformCauchySeqOn f atTop (C j)) ∧
      W ∩ (I \ D) ⊆ ⋃ j : ℕ, C j := by
    by_cases hne : S.Nonempty
    · have : Nonempty S := hne.to_subtype
      have : Countable S := hS_count.to_subtype
      obtain ⟨e, he⟩ := exists_surjective_nat S
      have hCV : ∀ V : S, ∃ C : ℕ → Set ℝ, (∀ j, UniformCauchySeqOn f atTop (C j)) ∧
          V.1 ∩ (I \ D) ⊆ ⋃ j : ℕ, C j := fun V => (hS_sub V.2).2
      choose CV hCV_uc hCV_sub using hCV
      refine ⟨fun n => CV (e (Nat.unpair n).1) (Nat.unpair n).2,
        fun n => hCV_uc _ _, ?_⟩
      intro x hx
      have hxW : x ∈ ⋃₀ S := by rw [hS_eq]; exact hx.1
      obtain ⟨V, hVS, hxV⟩ := Set.mem_sUnion.mp hxW
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hCV_sub ⟨V, hVS⟩ ⟨hxV, hx.2⟩)
      obtain ⟨k, hk⟩ := he ⟨V, hVS⟩
      refine Set.mem_iUnion.mpr ⟨Nat.pair k j, ?_⟩
      simpa [Nat.unpair_pair, hk] using hj
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hW_empty : W = ∅ := by change ⋃₀ Good = ∅; rw [← hS_eq, hne, Set.sUnion_empty]
      refine ⟨fun _ => ∅, fun _ => ?_, by simp [hW_empty]⟩
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      exact ⟨0, fun _ _ _ _ _ hx => hx.elim⟩
  obtain ⟨CW, hCW_uc, hCW_sub⟩ := hW_good
  let P : Set ℝ := I \ W
  have hP_sub : P ⊆ I := Set.sdiff_subset
  have hP_closed : IsClosed P := hI.sdiff hW_open
  have hP_empty : P = ∅ := by
    by_contra hne
    apply hnoP
    refine ⟨P, hP_sub, hP_closed, Set.nonempty_iff_ne_empty.mpr hne, ?_, ?_⟩
    · intro x hxP ⟨U, hUopen, hUeq⟩
      have hU_good : U ∈ Good := by
        refine ⟨hUopen, fun n => match n with | 0 => {x} \ D | k + 1 => CW k, ?_, ?_⟩
        · intro n
          cases n with
          | zero =>
            rw [Metric.uniformCauchySeqOn_iff]
            intro ε hε
            by_cases hxD : x ∈ D
            · exact ⟨0, fun _ _ _ _ y hy => by
                have hyx : y = x := hy.1
                subst hyx
                exact (hy.2 hxD).elim⟩
            · have hex : ∃ L : ℝ, Tendsto (fun m => f m x) atTop (nhds L) := by
                by_contra h
                exact hxD ⟨hxP.1, h⟩
              obtain ⟨L, hL⟩ := hex
              obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (half_pos hε)
              refine ⟨N, fun m hm k hk y hy => ?_⟩
              have hyx : y = x := hy.1
              subst hyx
              calc dist (f m y) (f k y)
                  ≤ dist (f m y) L + dist L (f k y) := dist_triangle _ _ _
                _ = dist (f m y) L + dist (f k y) L := by rw [dist_comm L]
                _ < ε / 2 + ε / 2 := add_lt_add (hN m hm) (hN k hk)
                _ = ε := add_halves ε
          | succ k => exact hCW_uc k
        · intro y hy
          by_cases hyW : y ∈ W
          · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCW_sub ⟨hyW, hy.2⟩)
            exact Set.mem_iUnion.mpr ⟨k + 1, hk⟩
          · have hyP : y ∈ U ∩ P := ⟨hy.1, hy.2.1, hyW⟩
            rw [hUeq] at hyP
            exact Set.mem_iUnion.mpr ⟨0, hyP, hy.2.2⟩
      exact hxP.2 (Set.mem_sUnion.mpr ⟨U, hU_good, by
        have : x ∈ U ∩ P := by rw [hUeq]; rfl
        exact this.1⟩)
    · intro U hUopen hUne hUuc
      have hU_good : U ∈ Good := by
        refine ⟨hUopen, fun n => match n with | 0 => U ∩ P | k + 1 => CW k, ?_, ?_⟩
        · intro n
          cases n with
          | zero => exact hUuc
          | succ k => exact hCW_uc k
        · intro y hy
          by_cases hyW : y ∈ W
          · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hCW_sub ⟨hyW, hy.2⟩)
            exact Set.mem_iUnion.mpr ⟨k + 1, hk⟩
          · exact Set.mem_iUnion.mpr ⟨0, hy.1, hy.2.1, hyW⟩
      obtain ⟨x, hxU, hxP⟩ := hUne
      exact hxP.2 (Set.mem_sUnion.mpr ⟨U, hU_good, hxU⟩)
  have hI_sub_W : I ⊆ W := Set.sdiff_eq_empty.mp hP_empty
  exact ⟨CW, hCW_uc, fun x hx => hCW_sub ⟨hI_sub_W hx.1, hx⟩⟩

/-! ## Conjunct 7: Oxtoby smooth counterexample on `[0, 1]` -/

private lemma oxtoby_counterexample :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Tendsto (fun n => f n x) atTop (nhds (0 : ℝ))) ∧
      nonUniformSet (Set.Icc (0 : ℝ) 1) f = Set.Icc (0 : ℝ) 1 ∧
      ∀ g, g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun _ => (0 : ℝ)) →
        ∀ E ⊆ Set.Icc (0 : ℝ) 1,
          TendstoUniformlyOn f g atTop (Set.Icc (0 : ℝ) 1 \ E) →
            interior (closure (Set.Icc (0 : ℝ) 1 \ E)) = ∅ := by
  obtain ⟨eQ, heQ⟩ := exists_surjective_nat ℚ
  let r : ℕ → ℝ := fun n => (eQ (Nat.unpair n).1 : ℝ)
  let bump : ∀ n : ℕ, ContDiffBump (r n) := fun n =>
    { rIn := (1 / 2 : ℝ) ^ (n + 3)
      rOut := (1 / 2 : ℝ) ^ (n + 2)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 3) := by positivity
        have heq : (1 / 2 : ℝ) ^ (n + 2) = 2 * (1 / 2 : ℝ) ^ (n + 3) := by ring
        linarith }
  let f : ℕ → ℝ → ℝ := fun k x => if Even k then bump (k / 2) x else 0
  have hsmooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (f k) := by
    intro k
    by_cases hk : Even k
    · simp only [f, hk, ite_true]
      exact (bump (k / 2)).contDiff
    · simp only [f, hk, ite_false]
      exact contDiff_const
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto (fun k => f k x) atTop (nhds (0 : ℝ)) := by
    let S : ℕ → Set ℝ := fun k => {x : ℝ | f k x ≠ 0}
    have hsum_ne_top : ∑' k : ℕ, volume (S k) ≠ ⊤ := by
      have hterm : ∀ k : ℕ, volume (S k) ≤
          if Even k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k / 2 + 1)) else 0 := by
        intro k
        by_cases hk : Even k
        · simp only [hk, ite_true]
          have hsub : S k ⊆ Metric.ball (r (k / 2)) ((1 / 2 : ℝ) ^ (k / 2 + 2)) := by
            intro x hx
            have hne : bump (k / 2) x ≠ 0 := by simpa [S, f, hk] using hx
            have := (bump (k / 2)).support_eq ▸ (Function.mem_support.mpr hne)
            exact this
          calc volume (S k)
              ≤ volume (Metric.ball (r (k / 2)) ((1 / 2 : ℝ) ^ (k / 2 + 2))) := measure_mono hsub
            _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ (k / 2 + 2)) := Real.volume_ball _ _
            _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k / 2 + 1)) := by
                congr 1; ring
        · simp only [hk, ite_false, S, f, ne_eq, not_true_eq_false, Set.ofPred_false, measure_empty,
            le_refl]
      have hle : ∑' k : ℕ, volume (S k) ≤
          ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
        calc ∑' k : ℕ, volume (S k)
            ≤ ∑' k : ℕ, (if Even k then ENNReal.ofReal ((1 / 2 : ℝ) ^ (k / 2 + 1)) else 0) :=
              ENNReal.tsum_le_tsum hterm
          _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
              rw [← tsum_even_add_odd]
              · have hodd : ∑' n : ℕ,
                    (if Even (2 * n + 1) then
                      ENNReal.ofReal ((1 / 2 : ℝ) ^ ((2 * n + 1) / 2 + 1)) else 0) = 0 := by
                  simp [Nat.not_even_bit1]
                rw [hodd, add_zero]
                refine tsum_congr fun n => ?_
                have hev : Even (2 * n) := ⟨n, by ring⟩
                simp [hev, Nat.mul_div_right n (by norm_num : 0 < 2)]
              · exact ENNReal.summable
              · exact ENNReal.summable
      have hgeom : ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) < ⊤ := by
        have h1 : ∀ n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) =
            ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ n := by
          intro n
          rw [pow_succ', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
        simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        rw [ENNReal.inv_lt_top]
        refine tsub_pos_of_lt ?_
        rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
      exact ne_top_of_le_ne_top hgeom.ne hle
    have hbc : ∀ᵐ x ∂volume, ∀ᶠ k in atTop, x ∉ S k :=
      MeasureTheory.ae_eventually_notMem hsum_ne_top
    have hbc' : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ᶠ k in atTop, x ∉ S k :=
      ae_restrict_of_ae hbc
    filter_upwards [hbc'] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with k hk
    by_contra hne
    exact hk (Ne.symm hne)
  have hnonunif : nonUniformSet (Set.Icc (0 : ℝ) 1) f = Set.Icc (0 : ℝ) 1 := by
    apply Set.Subset.antisymm (fun _ hx => hx.1)
    intro x hx
    refine ⟨hx, fun U hUopen hxU hUc => ?_⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
    have hlo_lt_hi : max (0 : ℝ) (x - δ) < min (1 : ℝ) (x + δ) := by
      have h0 := hx.1
      have h1 := hx.2
      apply max_lt
      · exact lt_min (by norm_num) (by linarith)
      · exact lt_min (by linarith) (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt_hi
    have hqI : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩
    have hqU : (q : ℝ) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [(le_max_right (0 : ℝ) (x - δ)).trans_lt hq1]
      · linarith [hq2.trans_le (min_le_right (1 : ℝ) (x + δ))]
    obtain ⟨k0, hk0⟩ := heQ q
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hUc (1 / 2) (by norm_num)
    let n : ℕ := Nat.pair k0 N
    have hN_le_n : N ≤ n := Nat.right_le_pair k0 N
    have hrn : r n = (q : ℝ) := by simp [r, n, Nat.unpair_pair, hk0]
    have h2n_ge : N ≤ 2 * n := by omega
    have h2n1_ge : N ≤ 2 * n + 1 := by omega
    have hdist := hN (2 * n) h2n_ge (2 * n + 1) h2n1_ge (q : ℝ) ⟨hqI, hqU⟩
    have hf1 : f (2 * n) (q : ℝ) = 1 := by
      have hev : Even (2 * n) := ⟨n, by ring⟩
      have hdiv : 2 * n / 2 = n := Nat.mul_div_right n (by norm_num : 0 < 2)
      have hf_eq : f (2 * n) = (bump n : ℝ → ℝ) := by
        funext y
        simp only [f, hev, ite_true]
        rw [hdiv]
      rw [hf_eq, ← hrn]
      exact (bump n).one_of_mem_closedBall (Metric.mem_closedBall_self (bump n).rIn_pos.le)
    have hf2 : f (2 * n + 1) (q : ℝ) = 0 := by
      simp [f, Nat.not_even_bit1]
    rw [hf1, hf2, Real.dist_eq] at hdist
    norm_num at hdist
  refine ⟨f, hsmooth, hae, hnonunif, ?_⟩
  intro g _ E _ hunif
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hUc : UniformCauchySeqOn f atTop (closure (Set.Icc (0 : ℝ) 1 \ E)) :=
    uniformCauchySeqOn_closure (fun k => (hsmooth k).continuous) hunif.uniformCauchySeqOn
  have hsubI : closure (Set.Icc (0 : ℝ) 1 \ E) ⊆ Set.Icc (0 : ℝ) 1 :=
    closure_minimal Set.sdiff_subset isClosed_Icc
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := hsubI (interior_subset hx)
  have hxK : x ∈ nonUniformSet (Set.Icc (0 : ℝ) 1) f := by rwa [hnonunif]
  refine hxK.2 (interior (closure (Set.Icc (0 : ℝ) 1 \ E))) isOpen_interior hx ?_
  exact hUc.mono fun y hy => interior_subset hy.2

end OMA.Proof_mo_65029_c3

open OMA.S_mo_65029_c3 OMA.Proof_mo_65029_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_65029_c3.main := by
  refine ⟨?_, oxtoby_counterexample⟩
  intro a b _hab f f₀ hsmooth hint hae
  dsimp only
  let I := Set.Icc a b
  let K := nonUniformSet I f
  let g := canonLim f f₀
  have hcont : ∀ n, Continuous (f n) := fun n => (hsmooth n).continuous
  have hIclosed : IsClosed I := isClosed_Icc
  have hIcompact : IsCompact I := isCompact_Icc
  have hKclosed : IsClosed K := isClosed_nonUniformSet I hIclosed f
  have hg_ae : g =ᵐ[volume.restrict I] f₀ := canonLim_ae_eq hae
  have htail_zero : ∀ k, Tendsto (fun N => volume (tailSet I f g k N)) atTop (nhds 0) :=
    tendsto_volume_tailSet_zero hcont hint hae hg_ae
  -- Part 1
  have h1 : ∀ g', g' =ᵐ[volume.restrict I] f₀ →
      ∀ E ⊆ I, IsClosed E → TendstoUniformlyOn f g' atTop (I \ E) → K ⊆ E :=
    fun _ _ _ _ hEc hunif => nonUniformSet_subset_of_closed_uniform hEc hunif
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  -- Part 2
  · constructor
    · intro hKvol
      refine ⟨g, hg_ae, ?_⟩
      by_cases hKne : K.Nonempty
      · let E : ℝ → Set ℝ := fun ε => I ∩ {x : ℝ | Metric.infDist x K ≤ ε}
        have hE_closed : ∀ ε, IsClosed (E ε) := fun ε =>
          hIclosed.inter (isClosed_le (Metric.continuous_infDist_pt K) continuous_const)
        have hvol_tend : Tendsto (fun m : ℕ => volume (E (1 / ((m : ℝ) + 1)))) atTop (nhds 0) := by
          have hinter : (⋂ m : ℕ, E (1 / ((m : ℝ) + 1))) = K := by
            apply Set.Subset.antisymm
            · intro x hx
              have h0 : x ∈ I := (Set.mem_iInter.mp hx 0).1
              have hdist0 : Metric.infDist x K = 0 := by
                refine le_antisymm ?_ Metric.infDist_nonneg
                refine le_of_forall_pos_le_add fun r hr => ?_
                rw [zero_add]
                obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
                exact (Set.mem_iInter.mp hx m).2.trans hm.le
              exact (hKclosed.mem_iff_infDist_zero hKne).mpr hdist0
            · intro x hx
              refine Set.mem_iInter.mpr fun m => ⟨hx.1, ?_⟩
              show Metric.infDist x K ≤ 1 / ((m : ℝ) + 1)
              rw [Metric.infDist_zero_of_mem hx]; positivity
          have hE_anti : Antitone (fun m : ℕ => E (1 / ((m : ℝ) + 1))) := by
            intro m n hmn x hx
            refine ⟨hx.1, ?_⟩
            show Metric.infDist x K ≤ 1 / ((m : ℝ) + 1)
            exact le_trans hx.2 (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hmn 1))
          have ht := tendsto_measure_iInter_atTop
            (fun m : ℕ => (hE_closed (1 / ((m : ℝ) + 1))).measurableSet.nullMeasurableSet)
            hE_anti
            ⟨0, ne_top_of_le_ne_top (measure_Icc_lt_top (μ := volume) (a := a) (b := b)).ne
              (measure_mono Set.inter_subset_left)⟩
          rwa [hinter, hKvol] at ht
        have hδ : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, volume (E (1 / ((m : ℝ) + 1))) < ENNReal.ofReal ε := by
          intro ε hε
          have hpos : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
          obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
            (hvol_tend.eventually (gt_mem_nhds hpos))
          exact ⟨m, hm m le_rfl⟩
        let δ : ℝ → ℝ := fun ε =>
          if h : 0 < ε then 1 / ((Nat.find (hδ ε h) : ℝ) + 1) else 0
        have hδ_pos : ∀ ε, 0 < ε → 0 < δ ε := fun ε hε => by simp [δ, hε]; positivity
        have hδ_vol : ∀ ε, 0 < ε → volume (E (δ ε)) < ENNReal.ofReal ε := fun ε hε => by
          simp only [δ, dif_pos hε]
          exact Nat.find_spec (hδ ε hε)
        have hδ_mono : ∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → δ ε₁ ≤ δ ε₂ := by
          intro ε₁ ε₂ h₁ h₁₂
          simp only [δ, dif_pos h₁, dif_pos (h₁.trans_le h₁₂)]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hle : Nat.find (hδ ε₂ (h₁.trans_le h₁₂)) ≤ Nat.find (hδ ε₁ h₁) := by
            refine Nat.find_min' (hδ ε₂ (h₁.trans_le h₁₂)) ?_
            exact (Nat.find_spec (hδ ε₁ h₁)).trans_le (ENNReal.ofReal_le_ofReal h₁₂)
          exact_mod_cast Nat.add_le_add_right hle 1
        refine ⟨fun ε => E (δ ε), ?_, ?_⟩
        · intro ε hε
          refine ⟨Set.inter_subset_left, hE_closed (δ ε), hδ_vol ε hε, ?_⟩
          have hcmp : IsCompact (I ∩ {x : ℝ | δ ε ≤ Metric.infDist x K}) :=
            hIcompact.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt K))
          have hsub : I ∩ {x : ℝ | δ ε ≤ Metric.infDist x K} ⊆ I \ K := by
            intro x hx
            refine ⟨hx.1, fun hxK => ?_⟩
            have h0 : Metric.infDist x K = 0 := Metric.infDist_zero_of_mem hxK
            have hge : δ ε ≤ Metric.infDist x K := hx.2
            linarith [hδ_pos ε hε]
          have huc := uniformCauchySeqOn_of_compact_subset_diff hcmp hsub
          refine (tendsto_canonLim_of_uniformCauchySeqOn huc).mono ?_
          intro x hx
          refine ⟨hx.1, show δ ε ≤ Metric.infDist x K from le_of_lt (lt_of_not_ge fun hle => ?_)⟩
          exact hx.2 ⟨hx.1, hle⟩
        · intro ε₁ ε₂ h₁ h₁₂ x hx
          exact ⟨hx.1, hx.2.trans (hδ_mono ε₁ ε₂ h₁ h₁₂)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨fun _ => ∅, ?_, fun _ _ _ _ => Set.Subset.refl _⟩
        intro ε hε
        refine ⟨Set.empty_subset _, isClosed_empty, by simp [ENNReal.ofReal_pos.mpr hε], ?_⟩
        have huc := uniformCauchySeqOn_of_compact_subset_diff hIcompact
          (show I ⊆ I \ K by simp [hKne])
        exact (tendsto_canonLim_of_uniformCauchySeqOn huc).mono (fun _ hx => hx.1)
    · rintro ⟨g', hg', E, hE, _⟩
      have hle : ∀ ε : ℝ, 0 < ε → volume K ≤ ENNReal.ofReal ε := by
        intro ε hε
        obtain ⟨hsub, hcl, hvol, hunif⟩ := hE ε hε
        exact (measure_mono (h1 g' hg' (E ε) hsub hcl hunif)).trans hvol.le
      refine le_antisymm ?_ (bot_le : (0 : ENNReal) ≤ volume K)
      by_contra hpos
      push Not at hpos
      have hne_top : volume K ≠ ⊤ :=
        ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono fun _ hx => hx.1)
      have hrpos : 0 < (volume K).toReal := ENNReal.toReal_pos hpos.ne' hne_top
      have hbd := hle ((volume K).toReal / 2) (half_pos hrpos)
      have hbd' : ENNReal.ofReal (volume K).toReal ≤ ENNReal.ofReal ((volume K).toReal / 2) := by
        simpa [ENNReal.ofReal_toReal hne_top] using hbd
      have := (ENNReal.ofReal_le_ofReal_iff (half_pos hrpos).le).mp hbd'
      linarith
  -- Part 3
  · intro x₀ hx₀
    constructor
    · intro hKsub
      let δ : ℝ → ℝ := fun ε => ε / 3
      let a' : ℝ → ℝ := fun ε => max a (x₀ - δ ε)
      let b' : ℝ → ℝ := fun ε => min b (x₀ + δ ε)
      refine ⟨g, hg_ae, a', b', ?_, ?_, ?_⟩
      · intro ε hε
        have hδpos : 0 < δ ε := by positivity
        have ha'le : a' ε ≤ x₀ := max_le hx₀.1 (by linarith)
        have hx₀le : x₀ ≤ b' ε := le_min hx₀.2 (by linarith)
        refine ⟨le_max_left _ _, ha'le.trans hx₀le, min_le_left _ _, ?_, ?_⟩
        · rw [Real.volume_Icc]
          refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
          have h1 : b' ε ≤ x₀ + δ ε := min_le_right _ _
          have h2 : x₀ - δ ε ≤ a' ε := le_max_right _ _
          dsimp only [δ] at h1 h2
          linarith
        · let C := Set.Icc a (x₀ - δ ε) ∪ Set.Icc (x₀ + δ ε) b
          have hCcomp : IsCompact C := isCompact_Icc.union isCompact_Icc
          have hCsub : C ⊆ I \ K := by
            intro x hx
            rcases hx with ⟨hxa, hxx⟩ | ⟨hxx, hxb⟩
            · refine ⟨⟨hxa, hxx.trans (by linarith [hx₀.2])⟩, fun hxK => ?_⟩
              have := hKsub hxK
              rw [Set.mem_singleton_iff] at this
              linarith
            · refine ⟨⟨(by linarith [hx₀.1] : a ≤ x₀ + δ ε).trans hxx, hxb⟩, fun hxK => ?_⟩
              have := hKsub hxK
              rw [Set.mem_singleton_iff] at this
              linarith
          have huc := uniformCauchySeqOn_of_compact_subset_diff hCcomp hCsub
          refine (tendsto_canonLim_of_uniformCauchySeqOn huc).mono ?_
          intro x hx
          have hlt : x < a' ε ∨ b' ε < x := by
            by_contra h
            push Not at h
            exact hx.2 ⟨h.1, h.2⟩
          rcases hlt with hlt | hgt
          · left
            refine ⟨hx.1.1, ?_⟩
            have : x < x₀ - δ ε := by
              by_contra hge
              push Not at hge
              have : a' ε ≤ x := max_le hx.1.1 hge
              linarith
            exact this.le
          · right
            refine ⟨?_, hx.1.2⟩
            have : x₀ + δ ε < x := by
              by_contra hle
              push Not at hle
              have : x ≤ b' ε := le_min hx.1.2 hle
              linarith
            exact this.le
      · intro ε₁ ε₂ h₁ h₁₂ x hx
        have hδle : δ ε₁ ≤ δ ε₂ := by dsimp only [δ]; linarith
        refine ⟨(max_le_max_left a (by linarith)).trans hx.1,
          hx.2.trans (min_le_min_left b (by linarith))⟩
      · apply Set.Subset.antisymm
        · intro x hx
          rw [Set.mem_singleton_iff]
          by_contra hne
          have hdpos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
          have hmem := Set.mem_iInter₂.mp hx |x - x₀| hdpos
          have hlo : x₀ - δ |x - x₀| ≤ x := (le_max_right _ _).trans hmem.1
          have hhi : x ≤ x₀ + δ |x - x₀| := hmem.2.trans (min_le_right _ _)
          have : |x - x₀| ≤ |x - x₀| / 3 := by
            rw [abs_le]
            dsimp only [δ] at hlo hhi
            constructor <;> linarith
          linarith
        · intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          refine Set.mem_iInter₂.mpr fun ε hε => ?_
          have hδpos : 0 < δ ε := by positivity
          exact ⟨max_le hx₀.1 (by linarith), le_min hx₀.2 (by linarith)⟩
    · rintro ⟨g', hg', a', b', hE, _, hinter⟩
      rw [← hinter]
      intro x hx
      refine Set.mem_iInter₂.mpr fun ε hε => ?_
      obtain ⟨ha', _, hb', _, hunif⟩ := hE ε hε
      exact h1 g' hg' (Set.Icc (a' ε) (b' ε))
        (fun y hy => ⟨ha'.trans hy.1, hy.2.trans hb'⟩) isClosed_Icc hunif hx
  -- Part 4
  · constructor
    · intro hKfin
      let δ : ℝ → ℝ := fun ε => ε / (3 * ((hKfin.toFinset.card : ℝ) + 1))
      let E : ℝ → Set ℝ := fun ε =>
        I ∩ ⋃ y ∈ K, Set.Icc (y - δ ε) (y + δ ε)
      refine ⟨g, hg_ae, E, ?_, ?_⟩
      · intro ε hε
        have hδpos : 0 < δ ε := by positivity
        refine ⟨Set.inter_subset_left, ?_, ?_, ?_⟩
        · exact hIclosed.inter (hKfin.isClosed_biUnion fun _ _ => isClosed_Icc)
        · have hle : volume (E ε) ≤
              ∑ y ∈ hKfin.toFinset, volume (Set.Icc (y - δ ε) (y + δ ε)) := by
            calc volume (E ε)
                ≤ volume (⋃ y ∈ hKfin.toFinset, Set.Icc (y - δ ε) (y + δ ε)) :=
                  measure_mono fun x hx => by
                    obtain ⟨y, hyK, hyx⟩ := Set.mem_iUnion₂.mp hx.2
                    exact Set.mem_biUnion (hKfin.mem_toFinset.mpr hyK) hyx
              _ ≤ ∑ y ∈ hKfin.toFinset, volume (Set.Icc (y - δ ε) (y + δ ε)) :=
                  measure_biUnion_finset_le _ _
          have hsum : (∑ y ∈ hKfin.toFinset, volume (Set.Icc (y - δ ε) (y + δ ε))) =
              ENNReal.ofReal ((hKfin.toFinset.card : ℝ) * (2 * δ ε)) := by
            have hterm : ∀ y : ℝ, volume (Set.Icc (y - δ ε) (y + δ ε)) =
                ENNReal.ofReal (2 * δ ε) := fun y => by
              rw [Real.volume_Icc]; congr 1; ring
            simp_rw [hterm, Finset.sum_const, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          refine (hle.trans_eq hsum).trans_lt ?_
          refine (ENNReal.ofReal_lt_ofReal_iff hε).mpr ?_
          dsimp only [δ]
          have hcpos : (0 : ℝ) < (hKfin.toFinset.card : ℝ) + 1 := by positivity
          have : (hKfin.toFinset.card : ℝ) * (2 * (ε / (3 * ((hKfin.toFinset.card : ℝ) + 1)))) =
              ε * (2 * (hKfin.toFinset.card : ℝ) / (3 * ((hKfin.toFinset.card : ℝ) + 1))) := by
            ring
          rw [this]
          have hfrac : 2 * (hKfin.toFinset.card : ℝ) / (3 * ((hKfin.toFinset.card : ℝ) + 1)) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) hKfin.toFinset.card]
          nlinarith
        · let C := I \ ⋃ y ∈ K, Set.Ioo (y - δ ε) (y + δ ε)
          have hCcomp : IsCompact C :=
            hIcompact.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
          have hCsub : C ⊆ I \ K := by
            intro x hx
            refine ⟨hx.1, fun hxK => hx.2 ?_⟩
            exact Set.mem_biUnion hxK ⟨by linarith, by linarith⟩
          have huc := uniformCauchySeqOn_of_compact_subset_diff hCcomp hCsub
          refine (tendsto_canonLim_of_uniformCauchySeqOn huc).mono ?_
          intro x hx
          refine ⟨hx.1, fun hxU => hx.2 ⟨hx.1, ?_⟩⟩
          obtain ⟨y, hyK, hyx⟩ := Set.mem_iUnion₂.mp hxU
          exact Set.mem_biUnion hyK ⟨hyx.1.le, hyx.2.le⟩
      · have hinter_sub : (⋂ (ε : ℝ) (_ : 0 < ε), E ε) ⊆ K := by
          intro x hx
          by_contra hxK
          have hpos : ∀ y ∈ K, 0 < |x - y| :=
            fun y hy => abs_pos.mpr (sub_ne_zero.mpr (fun heq => hxK (heq ▸ hy)))
          by_cases hKne : K.Nonempty
          · let rmin := hKfin.toFinset.inf' (by
              obtain ⟨y, hy⟩ := hKne
              exact ⟨y, hKfin.mem_toFinset.mpr hy⟩) (fun y => |x - y|)
            have hrmin_pos : 0 < rmin := by
              rw [Finset.lt_inf'_iff]
              intro y hy
              exact hpos y (hKfin.mem_toFinset.mp hy)
            let ε := rmin
            have hmem := Set.mem_iInter₂.mp hx ε hrmin_pos
            obtain ⟨y, hyK, hyx⟩ := Set.mem_iUnion₂.mp hmem.2
            have hdist : |x - y| ≤ δ ε := abs_le.mpr ⟨by linarith [hyx.1], by linarith [hyx.2]⟩
            have hle : rmin ≤ |x - y| :=
              Finset.inf'_le (fun y => |x - y|) (hKfin.mem_toFinset.mpr hyK)
            have hδlt : δ ε < rmin := by
              dsimp only [δ, ε]
              have : 1 < 3 * ((hKfin.toFinset.card : ℝ) + 1) := by
                linarith [Nat.cast_nonneg (α := ℝ) hKfin.toFinset.card]
              exact div_lt_self hrmin_pos this
            linarith
          · rw [Set.not_nonempty_iff_eq_empty] at hKne
            have hmem := Set.mem_iInter₂.mp hx 1 one_pos
            simp [E, hKne] at hmem
        exact isUnionOfIsolatedPoints_of_finite (hKfin.subset hinter_sub)
    · rintro ⟨g', hg', E, hE, hiso⟩
      let S := ⋂ (ε : ℝ) (_ : 0 < ε), E ε
      have hSclosed : IsClosed S := isClosed_iInter fun ε =>
        isClosed_iInter fun hε => (hE ε hε).2.1
      have hSsub : S ⊆ I := fun x hx => (hE 1 one_pos).1 (Set.mem_iInter₂.mp hx 1 one_pos)
      have hSfin : S.Finite :=
        finite_of_isCompact_of_isUnionOfIsolatedPoints (hIcompact.of_isClosed_subset hSclosed hSsub)
          hiso
      exact hSfin.subset fun x hx =>
        Set.mem_iInter₂.mpr fun ε hε =>
          let ⟨hsub, hcl, _, hunif⟩ := hE ε hε
          h1 g' hg' (E ε) hsub hcl hunif hx
  -- Part 5
  · constructor
    · intro hKfin
      let δ : ℝ → ℝ := fun ε => ε / (4 * ((hKfin.toFinset.card : ℝ) + 1))
      let V : ℝ → Set ℝ := fun ε => ⋃ y ∈ K, Set.Ioo (y - δ ε) (y + δ ε)
      have hN : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ,
          tailSet I f g k N ⊆ V ε ∧
          volume (tailSet I f g k N) < ENNReal.ofReal (ε / 2 ^ (k + 1)) := by
        intro k ε hε
        have hδpos : 0 < δ ε := by positivity
        let C := I \ V ε
        have hCcomp : IsCompact C := hIcompact.diff (isOpen_biUnion fun _ _ => isOpen_Ioo)
        have hCsub : C ⊆ I \ K := fun x hx =>
          ⟨hx.1, fun hxK => hx.2 (Set.mem_biUnion hxK ⟨by linarith, by linarith⟩)⟩
        have hunif := tendsto_canonLim_of_uniformCauchySeqOn (f₀ := f₀)
          (uniformCauchySeqOn_of_compact_subset_diff hCcomp hCsub)
        have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
          ((Metric.tendstoUniformlyOn_iff.mp hunif) (1 / ((k : ℝ) + 1)) hkpos)
        have hpos_vol : (0 : ENNReal) < ENNReal.ofReal (ε / 2 ^ (k + 1)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp
          ((htail_zero k).eventually (gt_mem_nhds hpos_vol))
        refine ⟨max N1 N2, ?_, ?_⟩
        · intro x hx
          obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hx
          by_contra hxV
          have hlt := hN1 i ((le_max_left _ _).trans hi) x ⟨hix.1, hxV⟩
          rw [Real.dist_eq, abs_sub_comm] at hlt
          linarith [hix.2]
        · exact hN2 (max N1 N2) (le_max_right _ _)
      let n : ℕ → ℝ → ℕ := fun k ε =>
        if h : 0 < ε then (hN k ε h).choose else 0
      refine ⟨g, hg_ae, n, ?_, ?_⟩
      · intro ε hε k
        simp only [n, dif_pos hε]
        exact (hN k ε hε).choose_spec.2
      · have hinter_sub : (⋂ (ε : ℝ) (_ : 0 < ε), closure (egoroffSet I f g n ε)) ⊆ K := by
          intro x hx
          by_contra hxK
          by_cases hKne : K.Nonempty
          · let rmin := hKfin.toFinset.inf' (by
              obtain ⟨y, hy⟩ := hKne
              exact ⟨y, hKfin.mem_toFinset.mpr hy⟩) (fun y => |x - y|)
            have hrmin_pos : 0 < rmin := by
              rw [Finset.lt_inf'_iff]
              intro y hy
              exact abs_pos.mpr (sub_ne_zero.mpr fun heq =>
                hxK (heq ▸ hKfin.mem_toFinset.mp hy))
            have hmem := Set.mem_iInter₂.mp hx rmin hrmin_pos
            have hEsub : egoroffSet I f g n rmin ⊆
                ⋃ y ∈ K, Set.Icc (y - δ rmin) (y + δ rmin) := by
              intro z hz
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
              have hzk : z ∈ V rmin := by
                have := (hN k rmin hrmin_pos).choose_spec.1
                simp only [n, dif_pos hrmin_pos] at hk
                exact this hk
              obtain ⟨y, hyK, hyz⟩ := Set.mem_iUnion₂.mp hzk
              exact Set.mem_biUnion hyK ⟨hyz.1.le, hyz.2.le⟩
            have hcl_closed : IsClosed (⋃ y ∈ K, Set.Icc (y - δ rmin) (y + δ rmin)) :=
              hKfin.isClosed_biUnion fun _ _ => isClosed_Icc
            obtain ⟨y, hyK, hyx⟩ := Set.mem_iUnion₂.mp (closure_minimal hEsub hcl_closed hmem)
            have hdist : |x - y| ≤ δ rmin := abs_le.mpr ⟨by linarith [hyx.1], by linarith [hyx.2]⟩
            have hle : rmin ≤ |x - y| :=
              Finset.inf'_le (fun y => |x - y|) (hKfin.mem_toFinset.mpr hyK)
            have hδlt : δ rmin < rmin := by
              dsimp only [δ]
              have : 1 < 4 * ((hKfin.toFinset.card : ℝ) + 1) := by
                linarith [Nat.cast_nonneg (α := ℝ) hKfin.toFinset.card]
              exact div_lt_self hrmin_pos this
            linarith
          · rw [Set.not_nonempty_iff_eq_empty] at hKne
            have hmem := Set.mem_iInter₂.mp hx 1 one_pos
            have hEemp : egoroffSet I f g n 1 = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro z hz
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
              simp only [n, dif_pos one_pos] at hk
              have := (hN k 1 one_pos).choose_spec.1 hk
              simp [V, hKne] at this
            simp [hEemp] at hmem
        exact isUnionOfIsolatedPoints_of_finite (hKfin.subset hinter_sub)
    · rintro ⟨g', hg', n, _, hiso⟩
      let S := ⋂ (ε : ℝ) (_ : 0 < ε), closure (egoroffSet I f g' n ε)
      have hSclosed : IsClosed S := isClosed_iInter fun ε =>
        isClosed_iInter fun _ => isClosed_closure
      have hSsub : S ⊆ I := by
        intro x hx
        have h1mem := Set.mem_iInter₂.mp hx 1 one_pos
        have hEsub : egoroffSet I f g' n 1 ⊆ I := by
          intro z hz
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
          obtain ⟨_, _, hiz⟩ := Set.mem_iUnion₂.mp hk
          exact hiz.1
        exact closure_minimal hEsub hIclosed h1mem
      have hSfin : S.Finite :=
        finite_of_isCompact_of_isUnionOfIsolatedPoints (hIcompact.of_isClosed_subset hSclosed hSsub)
          hiso
      refine hSfin.subset fun x hx => Set.mem_iInter₂.mpr fun ε hε => ?_
      have hunif : TendstoUniformlyOn f g' atTop (I \ closure (egoroffSet I f g' n ε)) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro r hr
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
        refine Filter.eventually_atTop.mpr ⟨n k ε, fun i hi y hy => ?_⟩
        by_contra hge
        push Not at hge
        apply hy.2
        apply subset_closure
        refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨i, hi, hy.1, ?_⟩⟩
        rw [Real.dist_eq, abs_sub_comm] at hge
        linarith
      exact h1 g' hg' (I ∩ closure (egoroffSet I f g' n ε)) Set.inter_subset_left
        (hIclosed.inter isClosed_closure)
        (hunif.mono fun y hy => ⟨hy.1, fun hcl => hy.2 ⟨hy.1, hcl⟩⟩) hx |>.2
  -- Part 6
  · constructor
    · rintro ⟨hDiso, hnoP⟩
      obtain ⟨C, hC_uc, hC_sub⟩ := exists_countable_uniformCauchy_cover hIclosed hnoP
      let C' : ℕ → Set ℝ := fun j => C j ∩ (I \ divergenceSet I f)
      have hC'_unif : ∀ j, TendstoUniformlyOn f g atTop (C' j) := fun j =>
        tendsto_canonLim_of_uniformCauchySeqOn ((hC_uc j).mono Set.inter_subset_left)
      have hM : ∀ j k : ℕ, ∃ M : ℕ, ∀ i ≥ M, ∀ x ∈ C' j, |f i x - g x| < 1 / ((k : ℝ) + 1) := by
        intro j k
        obtain ⟨M, hMprop⟩ := Filter.eventually_atTop.mp
          ((Metric.tendstoUniformlyOn_iff.mp (hC'_unif j)) (1 / ((k : ℝ) + 1)) (by positivity))
        refine ⟨M, fun i hi x hx => ?_⟩
        have hlt := hMprop i hi x hx
        rwa [Real.dist_eq, abs_sub_comm] at hlt
      choose M hMprop using hM
      have hE : ∀ k m : ℕ, ∃ N : ℕ,
          volume (tailSet I f g k N) < ENNReal.ofReal (1 / (((m : ℝ) + 1) * 2 ^ (k + 1))) := by
        intro k m
        have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / (((m : ℝ) + 1) * 2 ^ (k + 1))) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((htail_zero k).eventually (gt_mem_nhds hpos))
        exact ⟨N, hN N le_rfl⟩
      choose E hEprop using hE
      let n0 : ℕ → ℕ → ℕ := fun k =>
        Nat.rec (max (E k 0) (M 0 k)) fun m prev => max prev (max (E k (m + 1)) (M (m + 1) k))
      have hn0_mono : ∀ k, Monotone (n0 k) := fun k =>
        monotone_nat_of_le_succ fun m => le_max_left _ _
      have hE_le_n0 : ∀ k m, E k m ≤ n0 k m := by
        intro k m
        cases m with
        | zero => exact le_max_left _ _
        | succ m => exact (le_max_left _ _).trans (le_max_right _ _)
      have hM_le_n0 : ∀ k j m, j ≤ m → M j k ≤ n0 k m := by
        intro k j m hjm
        refine (?_ : M j k ≤ n0 k j).trans (hn0_mono k hjm)
        cases j with
        | zero => exact le_max_right _ _
        | succ j => exact (le_max_right _ _).trans (le_max_right _ _)
      let n : ℕ → ℝ → ℕ := fun k ε => n0 k ⌈1 / ε⌉₊
      refine ⟨g, hg_ae, n, ?_, ?_, ?_⟩
      · intro ε hε k
        have hm_pos : (1 : ℝ) / ((⌈1 / ε⌉₊ : ℝ) + 1) < ε := by
          have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : 1 / ε < (⌈1 / ε⌉₊ : ℝ) + 1 := by linarith
          have h3 : (1 : ℝ) < ε * ((⌈1 / ε⌉₊ : ℝ) + 1) := by
            rwa [div_lt_iff₀ hε, mul_comm] at h2
          exact (div_lt_iff₀ (by positivity)).mpr h3
        calc volume (tailSet I f g k (n k ε))
            ≤ volume (tailSet I f g k (E k ⌈1 / ε⌉₊)) :=
              measure_mono (tailSet_antitone k (hE_le_n0 k _))
          _ < ENNReal.ofReal (1 / (((⌈1 / ε⌉₊ : ℝ) + 1) * 2 ^ (k + 1))) := hEprop k _
          _ ≤ ENNReal.ofReal (ε / 2 ^ (k + 1)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have heq : 1 / (((⌈1 / ε⌉₊ : ℝ) + 1) * 2 ^ (k + 1)) =
                  (1 / ((⌈1 / ε⌉₊ : ℝ) + 1)) / 2 ^ (k + 1) := by
                rw [div_div]
              rw [heq]
              exact div_le_div_of_nonneg_right hm_pos.le (by positivity)
      · refine egoroffSet_mono_of_antitone_n fun ε₁ ε₂ h₁ h₁₂ k => ?_
        refine hn0_mono k (Nat.ceil_mono ?_)
        exact one_div_le_one_div_of_le h₁ h₁₂
      · have hinter_eq : (⋂ (ε : ℝ) (_ : 0 < ε), egoroffSet I f g n ε) = divergenceSet I f := by
          apply Set.Subset.antisymm
          · intro x hx
            by_contra hxD
            have hxI : x ∈ I := by
              have h1mem := Set.mem_iInter₂.mp hx 1 one_pos
              obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h1mem
              obtain ⟨_, _, hix⟩ := Set.mem_iUnion₂.mp hk
              exact hix.1
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hC_sub ⟨hxI, hxD⟩)
            let ε : ℝ := 1 / ((j : ℝ) + 1)
            have hεpos : 0 < ε := by positivity
            have hmem := Set.mem_iInter₂.mp hx ε hεpos
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
            obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hk
            have hj_le : j ≤ ⌈1 / ε⌉₊ := by
              have : 1 / ε = (j : ℝ) + 1 := by dsimp only [ε]; field_simp
              rw [this, show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
              omega
            have hlt := hMprop j k i ((hM_le_n0 k j _ hj_le).trans hi) x ⟨hj, hxI, hxD⟩
            linarith [hix.2]
          · intro x hxD
            refine Set.mem_iInter₂.mpr fun ε _ => ?_
            have hnot : ¬ Tendsto (fun i => f i x) atTop (nhds (g x)) :=
              fun ht => hxD.2 ⟨g x, ht⟩
            rw [Metric.tendsto_atTop] at hnot
            push Not at hnot
            obtain ⟨r, hrpos, hfreq⟩ := hnot
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt hrpos
            obtain ⟨i, hi, hdist⟩ := hfreq (n k ε)
            rw [Real.dist_eq] at hdist
            refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨i, hi, hxD.1, ?_⟩⟩
            linarith
        rwa [hinter_eq]
    · rintro ⟨g', hg', n, _, hmono, hiso⟩
      let S := ⋂ (ε : ℝ) (_ : 0 < ε), egoroffSet I f g' n ε
      have hD_sub_S : divergenceSet I f ⊆ S := by
        intro x hxD
        refine Set.mem_iInter₂.mpr fun ε _ => ?_
        have hnot : ¬ Tendsto (fun i => f i x) atTop (nhds (g' x)) :=
          fun ht => hxD.2 ⟨g' x, ht⟩
        rw [Metric.tendsto_atTop] at hnot
        push Not at hnot
        obtain ⟨r, hrpos, hfreq⟩ := hnot
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hrpos
        obtain ⟨i, hi, hdist⟩ := hfreq (n k ε)
        rw [Real.dist_eq] at hdist
        refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨i, hi, hxD.1, ?_⟩⟩
        linarith
      refine ⟨isUnionOfIsolatedPoints_subset hiso hD_sub_S, ?_⟩
      rintro ⟨P, hPsub, hPclosed, hPne, hPnoiso, hPbad⟩
      let A : ℕ → Set ℝ := fun m =>
        ⋂ (k : ℕ) (i : ℕ) (_ : n k (1 / ((m : ℝ) + 1)) ≤ i)
          (j : ℕ) (_ : n k (1 / ((m : ℝ) + 1)) ≤ j),
          {x : ℝ | |f i x - f j x| ≤ 2 / ((k : ℝ) + 1)}
      have hA_closed : ∀ m, IsClosed (A m) := fun m =>
        isClosed_iInter fun k => isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le (((hcont i).sub (hcont j)).abs) continuous_const
      have hP_cov : P ⊆ (⋃ m : ℕ, A m) ∪ S := by
        intro x hxP
        by_cases hxS : x ∈ S
        · exact Or.inr hxS
        · left
          have hnot := hxS
          simp only [S, Set.mem_iInter, not_forall] at hnot
          obtain ⟨ε, hεpos, hxnot⟩ := hnot
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hεpos
          have hxnot_m : x ∉ egoroffSet I f g' n (1 / ((m : ℝ) + 1)) :=
            fun hmem => hxnot (hmono _ _ (by positivity) hm.le hmem)
          refine Set.mem_iUnion.mpr ⟨m, ?_⟩
          refine Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun i =>
            Set.mem_iInter.mpr fun hi => Set.mem_iInter.mpr fun j =>
              Set.mem_iInter.mpr fun hj => ?_
          have hi_lt : |f i x - g' x| < 1 / ((k : ℝ) + 1) := by
            by_contra hge; push Not at hge
            exact hxnot_m (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨i, hi, hPsub hxP, hge⟩⟩)
          have hj_lt : |f j x - g' x| < 1 / ((k : ℝ) + 1) := by
            by_contra hge; push Not at hge
            exact hxnot_m (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨j, hj, hPsub hxP, hge⟩⟩)
          have htri : |f i x - f j x| ≤ |f i x - g' x| + |f j x - g' x| := by
            have := abs_add_le (f i x - g' x) (g' x - f j x)
            simpa [abs_sub_comm] using this
          have h2eq : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
          show |f i x - f j x| ≤ 2 / ((k : ℝ) + 1)
          linarith
      have hS_count : S.Countable := countable_of_isUnionOfIsolatedPoints hiso
      have : CompleteSpace P := hPclosed.isComplete.completeSpace_coe
      have : Nonempty P := hPne.to_subtype
      let F : ℕ ⊕ S → Set P := fun t =>
        match t with
        | Sum.inl m => Subtype.val ⁻¹' A m
        | Sum.inr s => Subtype.val ⁻¹' {s.1}
      have hF_closed : ∀ t, IsClosed (F t) := by
        intro t
        cases t with
        | inl m => exact (hA_closed m).preimage continuous_subtype_val
        | inr s => exact isClosed_singleton.preimage continuous_subtype_val
      have hF_cov : (⋃ t : ℕ ⊕ S, F t) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases hP_cov x.2 with hm | hxS
        · obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hm
          exact ⟨Sum.inl m, hxm⟩
        · exact ⟨Sum.inr ⟨x.1, hxS⟩, rfl⟩
      have : Countable S := hS_count.to_subtype
      obtain ⟨t, ht⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cov
      obtain ⟨y, hy⟩ := ht
      obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F t))
      have hyV : y.1 ∈ V := by
        have : y ∈ Subtype.val ⁻¹' V := hVeq ▸ hy
        exact this
      cases t with
      | inl m =>
        refine hPbad V hVopen ⟨y.1, hyV, y.2⟩ ?_
        rw [Metric.uniformCauchySeqOn_iff]
        intro r hr
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
        refine ⟨n k (1 / ((m : ℝ) + 1)), fun i hi j hj z hz => ?_⟩
        have hzF : (⟨z, hz.2⟩ : P) ∈ F (Sum.inl m) :=
          interior_subset (hVeq ▸ hz.1)
        have hle : |f i z - f j z| ≤ 2 / ((k : ℝ) + 1) :=
          Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp
            (Set.mem_iInter.mp (Set.mem_iInter.mp hzF k) i) hi) j) hj
        rw [Real.dist_eq]
        have : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
        linarith
      | inr s =>
        refine hPnoiso y.1 y.2 ⟨V, hVopen, ?_⟩
        apply Set.Subset.antisymm
        · intro z hz
          have hzF : (⟨z, hz.2⟩ : P) ∈ F (Sum.inr s) :=
            interior_subset (hVeq ▸ hz.1)
          have hyF : y ∈ F (Sum.inr s) := interior_subset hy
          exact Set.mem_singleton_iff.mpr (hzF.trans hyF.symm)
        · intro z hz
          rw [Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨hyV, y.2⟩
