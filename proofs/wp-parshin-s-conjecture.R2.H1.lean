import OMAReductions.R_wp_parshin_s_conjecture_R2

-- Step wp-parshin-s-conjecture.R2.H1: hypothesis H1 of reduction wp-parshin-s-conjecture.R2
-- Credit: @megasnappyjay

namespace ParshinPart1

open scoped TensorProduct BigOperators
open LinearMap Module Submodule IsLocalRing

/-! ### Part 1: Pure Commutative Algebra Intersection Multiplicity Symmetry -/

lemma length_eq_ker_add_range {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    Module.length R M = Module.length R (LinearMap.ker f) + Module.length R (LinearMap.range f) := by
  refine Module.length_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (Submodule.subtype_injective _) f.surjective_rangeRestrict ?_
  rw [LinearMap.exact_iff]
  ext x
  simp [LinearMap.mem_ker]

lemma length_exact6 {R : Type*} [Ring R]
    {A₀ A₁ A₂ A₃ A₄ A₅ : Type*}
    [AddCommGroup A₀] [Module R A₀]
    [AddCommGroup A₁] [Module R A₁]
    [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup A₃] [Module R A₃]
    [AddCommGroup A₄] [Module R A₄]
    [AddCommGroup A₅] [Module R A₅]
    (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (d₂ : A₂ →ₗ[R] A₃)
    (d₃ : A₃ →ₗ[R] A₄) (d₄ : A₄ →ₗ[R] A₅)
    (h0 : Function.Injective d₀)
    (h01 : Function.Exact d₀ d₁)
    (h12 : Function.Exact d₁ d₂)
    (h23 : Function.Exact d₂ d₃)
    (h34 : Function.Exact d₃ d₄)
    (h4 : Function.Surjective d₄) :
    Module.length R A₁ + Module.length R A₃ + Module.length R A₅ =
      Module.length R A₀ + Module.length R A₂ + Module.length R A₄ := by
  have e0 : Module.length R (LinearMap.ker d₁) = Module.length R A₀ := by
    rw [LinearMap.exact_iff.mp h01]
    exact (LinearEquiv.ofInjective d₀ h0).symm.length_eq
  have e1 : Module.length R (LinearMap.ker d₂) = Module.length R (LinearMap.range d₁) := by
    rw [LinearMap.exact_iff.mp h12]
  have e2 : Module.length R (LinearMap.ker d₃) = Module.length R (LinearMap.range d₂) := by
    rw [LinearMap.exact_iff.mp h23]
  have e3 : Module.length R (LinearMap.ker d₄) = Module.length R (LinearMap.range d₃) := by
    rw [LinearMap.exact_iff.mp h34]
  have e4 : Module.length R (LinearMap.range d₄) = Module.length R A₅ := by
    rw [LinearMap.range_eq_top.mpr h4, Module.length_top]
  have hA1 := length_eq_ker_add_range d₁
  have hA2 := length_eq_ker_add_range d₂
  have hA3 := length_eq_ker_add_range d₃
  have hA4 := length_eq_ker_add_range d₄
  rw [e0] at hA1
  rw [e1] at hA2
  rw [e2] at hA3
  rw [e3, e4] at hA4
  rw [hA1, hA3, hA2, hA4]
  ac_rfl

lemma snake_length_add {B : Type*} [CommRing B] (x : B)
    {N₁ N₂ N₃ : Type*}
    [AddCommGroup N₁] [Module B N₁]
    [AddCommGroup N₂] [Module B N₂]
    [AddCommGroup N₃] [Module B N₃]
    (f : N₁ →ₗ[B] N₂) (g : N₂ →ₗ[B] N₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.length B (LinearMap.ker (LinearMap.lsmul B N₂ x)) +
        Module.length B (N₁ ⧸ LinearMap.range (LinearMap.lsmul B N₁ x)) +
        Module.length B (N₃ ⧸ LinearMap.range (LinearMap.lsmul B N₃ x)) =
      Module.length B (LinearMap.ker (LinearMap.lsmul B N₁ x)) +
        Module.length B (LinearMap.ker (LinearMap.lsmul B N₃ x)) +
        Module.length B (N₂ ⧸ LinearMap.range (LinearMap.lsmul B N₂ x)) := by
  classical
  let m₁ := LinearMap.lsmul B N₁ x
  let m₂ := LinearMap.lsmul B N₂ x
  let m₃ := LinearMap.lsmul B N₃ x
  let K₁ := LinearMap.ker m₁
  let K₂ := LinearMap.ker m₂
  let K₃ := LinearMap.ker m₃
  let R₁ := LinearMap.range m₁
  let R₂ := LinearMap.range m₂
  let R₃ := LinearMap.range m₃
  let fK : K₁ →ₗ[B] K₂ :=
    { toFun := fun a => ⟨f a.1, by
        have ha : x • a.1 = 0 := a.2
        change x • f a.1 = 0
        rw [← map_smul, ha, map_zero]⟩
      map_add' := fun a b => Subtype.ext (map_add f a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul f r a.1) }
  let gK : K₂ →ₗ[B] K₃ :=
    { toFun := fun a => ⟨g a.1, by
        have ha : x • a.1 = 0 := a.2
        change x • g a.1 = 0
        rw [← map_smul, ha, map_zero]⟩
      map_add' := fun a b => Subtype.ext (map_add g a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul g r a.1) }
  let fC : (N₁ ⧸ R₁) →ₗ[B] (N₂ ⧸ R₂) :=
    Submodule.mapQ R₁ R₂ f (by
      rintro _ ⟨a, rfl⟩
      exact ⟨f a, by simp [m₁, m₂]⟩)
  let gC : (N₂ ⧸ R₂) →ₗ[B] (N₃ ⧸ R₃) :=
    Submodule.mapQ R₂ R₃ g (by
      rintro _ ⟨a, rfl⟩
      exact ⟨g a, by simp [m₂, m₃]⟩)
  have hδ_exists : ∀ k : K₃, ∃ n₁ : N₁, ∃ n₂ : N₂, g n₂ = k.1 ∧ f n₁ = x • n₂ := by
    intro k
    obtain ⟨n₂, hn₂⟩ := hg k.1
    have hgn : g (x • n₂) = 0 := by rw [map_smul, hn₂]; exact k.2
    obtain ⟨n₁, hn₁⟩ := (hfg (x • n₂)).mp hgn
    exact ⟨n₁, n₂, hn₂, hn₁⟩
  have hδ_indep : ∀ {k : K₃} {n₁ n₁' : N₁} {n₂ n₂' : N₂},
      g n₂ = k.1 → f n₁ = x • n₂ → g n₂' = k.1 → f n₁' = x • n₂' →
      R₁.mkQ n₁ = R₁.mkQ n₁' := by
    intro k n₁ n₁' n₂ n₂' h2 h1 h2' h1'
    have hdiff : g (n₂ - n₂') = 0 := by rw [map_sub, h2, h2', sub_self]
    obtain ⟨a, ha⟩ := (hfg (n₂ - n₂')).mp hdiff
    have hfa : f (n₁ - n₁') = f (x • a) := by
      rw [map_sub, h1, h1', map_smul, ha, smul_sub]
    have heq : n₁ - n₁' = x • a := hf hfa
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change n₁ - n₁' ∈ R₁
    rw [heq]
    exact ⟨a, rfl⟩
  let δFun : K₃ → N₁ ⧸ R₁ := fun k => R₁.mkQ (Classical.choose (hδ_exists k))
  have hδ_spec : ∀ {k : K₃} {n₁ : N₁} {n₂ : N₂},
      g n₂ = k.1 → f n₁ = x • n₂ → δFun k = R₁.mkQ n₁ := by
    intro k n₁ n₂ h2 h1
    obtain ⟨n₂', h2', h1'⟩ := Classical.choose_spec (hδ_exists k)
    exact hδ_indep h2' h1' h2 h1
  let δ : K₃ →ₗ[B] (N₁ ⧸ R₁) :=
    { toFun := δFun
      map_add' := fun a b => by
        obtain ⟨n₁a, n₂a, h2a, h1a⟩ := hδ_exists a
        obtain ⟨n₁b, n₂b, h2b, h1b⟩ := hδ_exists b
        rw [hδ_spec h2a h1a, hδ_spec h2b h1b, ← map_add]
        exact hδ_spec (n₁ := n₁a + n₁b) (n₂ := n₂a + n₂b)
          (by rw [map_add, h2a, h2b]; rfl) (by rw [map_add, h1a, h1b, smul_add])
      map_smul' := fun r a => by
        obtain ⟨n₁a, n₂a, h2a, h1a⟩ := hδ_exists a
        rw [hδ_spec h2a h1a, RingHom.id_apply, ← map_smul]
        exact hδ_spec (n₁ := r • n₁a) (n₂ := r • n₂a)
          (by rw [map_smul, h2a]; rfl) (by rw [map_smul, h1a, smul_comm]) }
  have hfK_inj : Function.Injective fK := fun a b h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  have h_ex01 : Function.Exact fK gK := by
    intro k₂
    constructor
    · intro hk
      have h0 : g k₂.1 = 0 := congrArg Subtype.val hk
      obtain ⟨a, ha⟩ := (hfg k₂.1).mp h0
      refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
      change x • a = 0
      apply hf
      rw [map_smul, ha, map_zero]
      exact k₂.2
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      exact (hfg (f a.1)).mpr ⟨a.1, rfl⟩
  have h_ex12 : Function.Exact gK δ := by
    intro k₃
    constructor
    · intro hk
      obtain ⟨n₁, n₂, h2, h1⟩ := hδ_exists k₃
      have hmk : R₁.mkQ n₁ = 0 := by rw [← hδ_spec h2 h1]; exact hk
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
      obtain ⟨a, ha⟩ := hmk
      change x • a = n₁ at ha
      refine ⟨⟨n₂ - f a, ?_⟩, Subtype.ext ?_⟩
      · change x • (n₂ - f a) = 0
        rw [smul_sub, ← map_smul, ha, h1, sub_self]
      · change g (n₂ - f a) = k₃.1
        rw [map_sub, h2, (hfg (f a)).mpr ⟨a, rfl⟩, sub_zero]
    · rintro ⟨k₂, rfl⟩
      change δFun (gK k₂) = 0
      rw [hδ_spec (n₁ := 0) (n₂ := k₂.1) rfl (by rw [map_zero]; exact k₂.2.symm), map_zero]
  have h_ex23 : Function.Exact δ fC := by
    intro c₁
    obtain ⟨n₁, rfl⟩ := R₁.mkQ_surjective c₁
    constructor
    · intro hfc
      have hmem : f n₁ ∈ R₂ := by
        have h0 : R₂.mkQ (f n₁) = 0 := hfc
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨n₂, hn₂⟩ := hmem
      change x • n₂ = f n₁ at hn₂
      have hk₃ : g n₂ ∈ K₃ := by
        change x • g n₂ = 0
        rw [← map_smul, hn₂]
        exact (hfg (f n₁)).mpr ⟨n₁, rfl⟩
      refine ⟨⟨g n₂, hk₃⟩, ?_⟩
      exact hδ_spec rfl hn₂.symm
    · rintro ⟨k₃, hk₃⟩
      rw [← hk₃]
      obtain ⟨n₁', n₂', h2', h1'⟩ := hδ_exists k₃
      change fC (δFun k₃) = 0
      rw [hδ_spec h2' h1']
      change R₂.mkQ (f n₁') = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h1']
      exact ⟨n₂', rfl⟩
  have h_ex34 : Function.Exact fC gC := by
    intro c₂
    obtain ⟨n₂, rfl⟩ := R₂.mkQ_surjective c₂
    constructor
    · intro hgc
      have hmem : g n₂ ∈ R₃ := by
        have h0 : R₃.mkQ (g n₂) = 0 := hgc
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      obtain ⟨n₃, hn₃⟩ := hmem
      change x • n₃ = g n₂ at hn₃
      obtain ⟨b, hb⟩ := hg n₃
      have hsub : g (n₂ - x • b) = 0 := by
        rw [map_sub, map_smul, hb, hn₃, sub_self]
      obtain ⟨a, ha⟩ := (hfg (n₂ - x • b)).mp hsub
      refine ⟨R₁.mkQ a, ?_⟩
      change R₂.mkQ (f a) = R₂.mkQ n₂
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ha]
      refine ⟨-b, ?_⟩
      change x • (-b) = n₂ - x • b - n₂
      simp [smul_neg]
    · rintro ⟨c₁, hc₁⟩
      rw [← hc₁]
      obtain ⟨n₁, rfl⟩ := R₁.mkQ_surjective c₁
      change R₃.mkQ (g (f n₁)) = 0
      rw [(hfg (f n₁)).mpr ⟨n₁, rfl⟩, map_zero]
  have hgC_surj : Function.Surjective gC := by
    intro c₃
    obtain ⟨n₃, rfl⟩ := R₃.mkQ_surjective c₃
    obtain ⟨n₂, rfl⟩ := hg n₃
    exact ⟨R₂.mkQ n₂, rfl⟩
  exact length_exact6 fK gK δ fC gC hfK_inj h_ex01 h_ex12 h_ex23 h_ex34 hgC_surj

lemma isFiniteLength_of_annihilated_by_artinian_quot {B M : Type*}
    [CommRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    {I : Ideal B} [IsArtinianRing (B ⧸ I)] (hI : ∀ r ∈ I, ∀ m : M, r • m = 0) :
    IsFiniteLength B M := by
  let _ : Module (B ⧸ I) M :=
    { smul := fun q m => Quotient.liftOn' q (fun r => r • m) (fun r₁ r₂ h => by
        have hsub : r₁ - r₂ ∈ I := (Submodule.quotientRel_def I).mp h
        have := hI (r₁ - r₂) hsub m
        rw [sub_smul, sub_eq_zero] at this
        exact this)
      one_smul := fun m => one_smul B m
      mul_smul := fun q₁ q₂ m => Quotient.inductionOn₂' q₁ q₂ (fun r₁ r₂ => mul_smul r₁ r₂ m)
      smul_zero := fun q => Quotient.inductionOn' q (fun r => smul_zero r)
      smul_add := fun q m₁ m₂ => Quotient.inductionOn' q (fun r => smul_add r m₁ m₂)
      add_smul := fun q₁ q₂ m => Quotient.inductionOn₂' q₁ q₂ (fun r₁ r₂ => add_smul r₁ r₂ m)
      zero_smul := fun m => zero_smul B m }
  have : IsScalarTower B (B ⧸ I) M :=
    ⟨fun r q m => Quotient.inductionOn' q (fun s => mul_smul r s m)⟩
  have : Module.Finite (B ⧸ I) M := Module.Finite.of_restrictScalars_finite B (B ⧸ I) M
  have : IsArtinian (B ⧸ I) M := inferInstance
  have : IsNoetherian (B ⧸ I) M := inferInstance
  have hlen : Module.length (B ⧸ I) M ≠ ⊤ := Module.length_ne_top
  rw [← Module.length_ne_top_iff, Module.length_eq_of_surjective (R := B ⧸ I) (S := B)
    Ideal.Quotient.mk_surjective]
  exact hlen

lemma isFiniteLength_coker_lsmul {B M : Type*}
    [CommRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    {x : B} [IsArtinianRing (B ⧸ Ideal.span ({x} : Set B))] :
    IsFiniteLength B (M ⧸ LinearMap.range (LinearMap.lsmul B M x)) := by
  apply isFiniteLength_of_annihilated_by_artinian_quot (I := Ideal.span {x})
  intro r hr m
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
  rw [Ideal.mem_span_singleton] at hr
  obtain ⟨c, rfl⟩ := hr
  change Submodule.Quotient.mk ((x * c) • m) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨c • m, by change x • (c • m) = (x * c) • m; rw [mul_smul]⟩

lemma isFiniteLength_ker_lsmul {B M : Type*}
    [CommRing B] [IsNoetherianRing B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    {x : B} [IsArtinianRing (B ⧸ Ideal.span ({x} : Set B))] :
    IsFiniteLength B (LinearMap.ker (LinearMap.lsmul B M x)) := by
  have : IsNoetherian B M := isNoetherian_of_isNoetherianRing_of_finite B M
  have : Module.Finite B (LinearMap.ker (LinearMap.lsmul B M x)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  apply isFiniteLength_of_annihilated_by_artinian_quot (I := Ideal.span {x})
  intro r hr ⟨m, hm⟩
  rw [Ideal.mem_span_singleton] at hr
  obtain ⟨c, rfl⟩ := hr
  apply Subtype.ext
  change (x * c) • m = 0
  rw [mul_comm, mul_smul]
  have hx : x • m = 0 := hm
  rw [hx, smul_zero]

lemma isArtinianRing_localization_of_mem_minimalPrimes {B : Type*}
    [CommRing B] [IsNoetherianRing B] {p : Ideal B} [p.IsPrime] (hp : p ∈ minimalPrimes B) :
    IsArtinianRing (Localization.AtPrime p) := by
  have hht : p.height = 0 := Ideal.height_eq_zero_iff.mpr hp
  have hdim : ringKrullDim (Localization.AtPrime p) = 0 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hht]
    rfl
  exact isArtinianRing_iff_krullDimLE_zero.mpr (ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim)

lemma length_baseChange_add_of_exact {B : Type*} [CommRing B] (p : Ideal B) [p.IsPrime]
    {N₁ N₂ N₃ : Type*}
    [AddCommGroup N₁] [Module B N₁]
    [AddCommGroup N₂] [Module B N₂]
    [AddCommGroup N₃] [Module B N₃]
    (f : N₁ →ₗ[B] N₂) (g : N₂ →ₗ[B] N₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N₂) =
      Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N₁) +
      Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N₃) := by
  let Bp := Localization.AtPrime p
  let f' : (Bp ⊗[B] N₁) →ₗ[Bp] (Bp ⊗[B] N₂) := LinearMap.baseChange Bp f
  let g' : (Bp ⊗[B] N₂) →ₗ[Bp] (Bp ⊗[B] N₃) := LinearMap.baseChange Bp g
  have hf' : Function.Injective f' := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hg' : Function.Surjective g' := LinearMap.lTensor_surjective Bp hg
  have hfg' : Function.Exact f' g' := Module.Flat.lTensor_exact Bp hfg
  exact Module.length_eq_add_of_exact f' g' hf' hg' hfg'

open Classical in
lemma chi_eq_sum_minimalPrimes {B : Type*} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (x : B) (hx : x ∈ IsLocalRing.maximalIdeal B)
    [IsArtinianRing (B ⧸ Ideal.span ({x} : Set B))]
    (hmin_not_x : ∀ p ∈ minimalPrimes B, x ∉ p)
    (hdim1 : ∀ q : Ideal B, q.IsPrime → q ≠ IsLocalRing.maximalIdeal B → q ∈ minimalPrimes B)
    {M : Type*} [AddCommGroup M] [Module B M] [Module.Finite B M] :
    let S := (minimalPrimes.finite_of_isNoetherianRing (R := B)).toFinset
    ((Module.length B (M ⧸ LinearMap.range (LinearMap.lsmul B M x))).toNat : ℤ) -
      ((Module.length B (LinearMap.ker (LinearMap.lsmul B M x))).toNat : ℤ) =
    ∑ p ∈ S,
      if _hp : p.IsPrime then
        ((Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] M)).toNat : ℤ) *
        ((Module.length B (B ⧸ (p ⊔ Ideal.span ({x} : Set B)))).toNat : ℤ)
      else 0 := by
  let S := (minimalPrimes.finite_of_isNoetherianRing (R := B)).toFinset
  change ((Module.length B (M ⧸ LinearMap.range (LinearMap.lsmul B M x))).toNat : ℤ) -
      ((Module.length B (LinearMap.ker (LinearMap.lsmul B M x))).toNat : ℤ) =
    ∑ p ∈ S,
      if hp : p.IsPrime then
        ((Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] M)).toNat : ℤ) *
        ((Module.length B (B ⧸ (p ⊔ Ideal.span ({x} : Set B)))).toNat : ℤ)
      else 0
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (A := B) (inferInstance : Module.Finite B M)
    (motive := fun N _ _ _ =>
      ((Module.length B (N ⧸ LinearMap.range (LinearMap.lsmul B N x))).toNat : ℤ) -
        ((Module.length B (LinearMap.ker (LinearMap.lsmul B N x))).toNat : ℤ) =
      ∑ p ∈ S,
        if hp : p.IsPrime then
          ((Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N)).toNat : ℤ) *
          ((Module.length B (B ⧸ (p ⊔ Ideal.span ({x} : Set B)))).toNat : ℤ)
        else 0) ?_ ?_ ?_
  · -- Subsingleton case
    intro N _ _ _ _
    have : Subsingleton (N ⧸ LinearMap.range (LinearMap.lsmul B N x)) := inferInstance
    have : Subsingleton (LinearMap.ker (LinearMap.lsmul B N x)) := inferInstance
    rw [Module.length_eq_zero, Module.length_eq_zero]
    simp only [ENat.toNat_zero, Nat.cast_zero, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with _hp
    · have : Subsingleton (Localization.AtPrime p ⊗[B] N) := inferInstance
      simp [Module.length_eq_zero]
    · rfl
  · -- Prime quotient case N ≃ₗ[B] B ⧸ q
    intro N _ _ _ q e
    have hC_eq : Module.length B (N ⧸ LinearMap.range (LinearMap.lsmul B N x)) =
        Module.length B ((B ⧸ q.1) ⧸ LinearMap.range (LinearMap.lsmul B (B ⧸ q.1) x)) := by
      refine (Submodule.Quotient.equiv _ _ e ?_).length_eq
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.lsmul_apply]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨e a, (map_smul e x a).symm⟩
      · rintro ⟨b, rfl⟩
        refine ⟨x • e.symm b, ⟨e.symm b, rfl⟩, ?_⟩
        change e (x • e.symm b) = x • b
        rw [map_smul, e.apply_symm_apply]
    have hK_eq : Module.length B (LinearMap.ker (LinearMap.lsmul B N x)) =
        Module.length B (LinearMap.ker (LinearMap.lsmul B (B ⧸ q.1) x)) := by
      refine (LinearEquiv.ofLinearMap
        { toFun := fun a => ⟨e a.1, by
            have ha : x • a.1 = 0 := a.2
            change x • e a.1 = 0
            rw [← map_smul, ha, map_zero]⟩
          map_add' := fun a b => Subtype.ext (map_add e a.1 b.1)
          map_smul' := fun r a => Subtype.ext (map_smul e r a.1) }
        { toFun := fun a => ⟨e.symm a.1, by
            have ha : x • a.1 = 0 := a.2
            change x • e.symm a.1 = 0
            rw [← map_smul, ha, map_zero]⟩
          map_add' := fun a b => Subtype.ext (map_add e.symm a.1 b.1)
          map_smul' := fun r a => Subtype.ext (map_smul e.symm r a.1) }
        (by ext a; simp) (by ext a; simp)).length_eq
    have hT_eq : ∀ (p : Ideal B) [p.IsPrime],
        Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N) =
        Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] (B ⧸ q.1)) := by
      intro p _
      exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Localization.AtPrime p) (Localization.AtPrime p)) e).length_eq
    rw [hC_eq, hK_eq]
    have hsum_congr :
        (∑ p ∈ S, if hp : p.IsPrime then
          ((Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N)).toNat : ℤ) *
          ((Module.length B (B ⧸ (p ⊔ Ideal.span ({x} : Set B)))).toNat : ℤ) else 0) =
        (∑ p ∈ S, if hp : p.IsPrime then
          ((Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] (B ⧸ q.1))).toNat : ℤ) *
          ((Module.length B (B ⧸ (p ⊔ Ideal.span ({x} : Set B)))).toNat : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rw [hT_eq p]
      · rfl
    rw [hsum_congr]
    have hten_quot : ∀ (p : Ideal B) [p.IsPrime],
        Module.length (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] (B ⧸ q.1)) =
        Module.length (Localization.AtPrime p)
          (Localization.AtPrime p ⧸ q.1.map (algebraMap B (Localization.AtPrime p))) := by
      intro p _
      exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.AtPrime p) q.1).toLinearEquiv.symm.length_eq
    by_cases hqm : q.1 = IsLocalRing.maximalIdeal B
    · have hxq : x ∈ q.1 := hqm ▸ hx
      have hm0 : LinearMap.lsmul B (B ⧸ q.1) x = 0 := by
        apply LinearMap.ext
        intro a
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk q.1 (x * r) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact q.1.mul_mem_right r hxq
      have hC0 : Module.length B ((B ⧸ q.1) ⧸ LinearMap.range (LinearMap.lsmul B (B ⧸ q.1) x)) =
          Module.length B (B ⧸ q.1) := by
        rw [hm0, LinearMap.range_zero]
        exact (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq
      have hK0 : Module.length B (LinearMap.ker (LinearMap.lsmul B (B ⧸ q.1) x)) =
          Module.length B (B ⧸ q.1) := by
        rw [hm0, LinearMap.ker_zero, Module.length_top]
      rw [hC0, hK0, sub_self]
      symm
      apply Finset.sum_eq_zero
      intro p hpS
      split_ifs with hp
      · rw [hten_quot p]
        have hp_min : p ∈ minimalPrimes B := (Set.Finite.mem_toFinset _).mp hpS
        have hnotx : x ∉ p := hmin_not_x p hp_min
        have htop : q.1.map (algebraMap B (Localization.AtPrime p)) = ⊤ := by
          rw [Ideal.eq_top_iff_one]
          obtain ⟨u, hu⟩ := IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p) ⟨x, hnotx⟩
          have hxmem : algebraMap B (Localization.AtPrime p) x ∈
              q.1.map (algebraMap B (Localization.AtPrime p)) := Ideal.mem_map_of_mem _ hxq
          have h1 : (u⁻¹ : (Localization.AtPrime p)ˣ) * (u : Localization.AtPrime p) = 1 := u.inv_mul
          rw [← h1, hu]
          exact Ideal.mul_mem_left _ _ hxmem
        rw [htop]
        have : Subsingleton (Localization.AtPrime p ⧸ (⊤ : Ideal (Localization.AtPrime p))) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        simp [Module.length_eq_zero]
      · rfl
    · have hq_min : q.1 ∈ minimalPrimes B := hdim1 q.1 q.2 hqm
      have hqS : q.1 ∈ S := (Set.Finite.mem_toFinset _).mpr hq_min
      have hxq : x ∉ q.1 := hmin_not_x q.1 hq_min
      have hker : LinearMap.ker (LinearMap.lsmul B (B ⧸ q.1) x) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro a ha
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk q.1 (x * r) = 0 at ha
        rw [Ideal.Quotient.eq_zero_iff_mem] at ha ⊢
        rcases q.2.mem_or_mem ha with h | h
        · exact (hxq h).elim
        · exact h
      have hK0 : Module.length B (LinearMap.ker (LinearMap.lsmul B (B ⧸ q.1) x)) = 0 := by
        rw [hker, Module.length_bot]
      have hC_iso : ((B ⧸ q.1) ⧸ LinearMap.range (LinearMap.lsmul B (B ⧸ q.1) x)) ≃ₗ[B]
          (B ⧸ (q.1 ⊔ Ideal.span ({x} : Set B))) := by
        have hrg : LinearMap.range (LinearMap.lsmul B (B ⧸ q.1) x) =
            Submodule.map (Submodule.mkQ q.1) (q.1 ⊔ Ideal.span ({x} : Set B)) := by
          ext a
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          simp only [LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_map,
            Submodule.mkQ_apply]
          constructor
          · rintro ⟨b, hb⟩
            obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
            have hsub : x * s - r ∈ q.1 := by
              have : Ideal.Quotient.mk q.1 (x * s) = Ideal.Quotient.mk q.1 r := hb
              rwa [Ideal.Quotient.eq] at this
            refine ⟨r, ?_, rfl⟩
            have hr : r = -(x * s - r) + x * s := by ring
            rw [hr]
            exact Submodule.add_mem _ (Ideal.mem_sup_left (q.1.neg_mem hsub))
              (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨s, rfl⟩))
          · rintro ⟨y, hy, hyr⟩
            rw [Submodule.mem_sup] at hy
            obtain ⟨u, hu, v, hv, rfl⟩ := hy
            rw [Ideal.mem_span_singleton] at hv
            obtain ⟨s, rfl⟩ := hv
            refine ⟨Ideal.Quotient.mk q.1 s, ?_⟩
            change Ideal.Quotient.mk q.1 (x * s) = Ideal.Quotient.mk q.1 r
            rw [← hyr]
            change Ideal.Quotient.mk q.1 (x * s) = Ideal.Quotient.mk q.1 (u + x * s)
            rw [Ideal.Quotient.eq]
            have : x * s - (u + x * s) = -u := by ring
            rw [this]
            exact q.1.neg_mem hu
        rw [hrg]
        exact Submodule.quotientQuotientEquivQuotient q.1 (q.1 ⊔ Ideal.span {x}) le_sup_left
      rw [hK0, hC_iso.length_eq, ENat.toNat_zero, Nat.cast_zero, sub_zero]
      symm
      rw [Finset.sum_eq_single q.1]
      · rw [dif_pos q.2, hten_quot q.1, Localization.AtPrime.map_eq_maximalIdeal]
        have : IsSimpleModule (Localization.AtPrime q.1)
            (Localization.AtPrime q.1 ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime q.1)) :=
          isSimpleModule_iff_quot_maximal.mpr
            ⟨IsLocalRing.maximalIdeal _, IsLocalRing.maximalIdeal.isMaximal _, ⟨LinearEquiv.refl _ _⟩⟩
        rw [Module.length_eq_one]
        simp
      · intro p hpS hpne
        split_ifs with hp
        · rw [hten_quot p]
          have hp_min : p ∈ minimalPrimes B := (Set.Finite.mem_toFinset _).mp hpS
          have hnotle : ¬ q.1 ≤ p := fun hle =>
            hpne (le_antisymm (hp_min.2 ⟨q.2, bot_le⟩ hle) hle)
          obtain ⟨s, hsq, hsp⟩ := SetLike.not_le_iff_exists.mp hnotle
          have htop : q.1.map (algebraMap B (Localization.AtPrime p)) = ⊤ := by
            rw [Ideal.eq_top_iff_one]
            obtain ⟨u, hu⟩ := IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p) ⟨s, hsp⟩
            have hsmem : algebraMap B (Localization.AtPrime p) s ∈
                q.1.map (algebraMap B (Localization.AtPrime p)) := Ideal.mem_map_of_mem _ hsq
            have h1 : (u⁻¹ : (Localization.AtPrime p)ˣ) * (u : Localization.AtPrime p) = 1 := u.inv_mul
            rw [← h1, hu]
            exact Ideal.mul_mem_left _ _ hsmem
          rw [htop]
          have : Subsingleton (Localization.AtPrime p ⧸ (⊤ : Ideal (Localization.AtPrime p))) :=
            Submodule.Quotient.subsingleton_iff.mpr rfl
          simp [Module.length_eq_zero]
        · rfl
      · intro hnot
        exact (hnot hqS).elim
  · -- Short exact sequence case
    intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g hf hg hfg ih1 ih3
    have hsnake := snake_length_add x f g hf hg hfg
    have hC1_ne : Module.length B (N₁ ⧸ LinearMap.range (LinearMap.lsmul B N₁ x)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr isFiniteLength_coker_lsmul
    have hC2_ne : Module.length B (N₂ ⧸ LinearMap.range (LinearMap.lsmul B N₂ x)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr isFiniteLength_coker_lsmul
    have hC3_ne : Module.length B (N₃ ⧸ LinearMap.range (LinearMap.lsmul B N₃ x)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr isFiniteLength_coker_lsmul
    have hK1_ne : Module.length B (LinearMap.ker (LinearMap.lsmul B N₁ x)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr isFiniteLength_ker_lsmul
    have hK2_ne : Module.length B (LinearMap.ker (LinearMap.lsmul B N₂ x)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr isFiniteLength_ker_lsmul
    have hK3_ne : Module.length B (LinearMap.ker (LinearMap.lsmul B N₃ x)) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr isFiniteLength_ker_lsmul
    have hsnake_nat := congrArg ENat.toNat hsnake
    have hK2C1_ne : Module.length B (LinearMap.ker (LinearMap.lsmul B N₂ x)) +
        Module.length B (N₁ ⧸ LinearMap.range (LinearMap.lsmul B N₁ x)) ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨hK2_ne, hC1_ne⟩
    have hK1K3_ne : Module.length B (LinearMap.ker (LinearMap.lsmul B N₁ x)) +
        Module.length B (LinearMap.ker (LinearMap.lsmul B N₃ x)) ≠ ⊤ :=
      WithTop.add_ne_top.mpr ⟨hK1_ne, hK3_ne⟩
    rw [ENat.toNat_add hK2C1_ne hC3_ne,
        ENat.toNat_add hK2_ne hC1_ne,
        ENat.toNat_add hK1K3_ne hC2_ne,
        ENat.toNat_add hK1_ne hK3_ne] at hsnake_nat
    have hchi_add :
        ((Module.length B (N₂ ⧸ LinearMap.range (LinearMap.lsmul B N₂ x))).toNat : ℤ) -
          ((Module.length B (LinearMap.ker (LinearMap.lsmul B N₂ x))).toNat : ℤ) =
        (((Module.length B (N₁ ⧸ LinearMap.range (LinearMap.lsmul B N₁ x))).toNat : ℤ) -
          ((Module.length B (LinearMap.ker (LinearMap.lsmul B N₁ x))).toNat : ℤ)) +
        (((Module.length B (N₃ ⧸ LinearMap.range (LinearMap.lsmul B N₃ x))).toNat : ℤ) -
          ((Module.length B (LinearMap.ker (LinearMap.lsmul B N₃ x))).toNat : ℤ)) := by
      omega
    rw [hchi_add, ih1, ih3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hpS => ?_
    split_ifs with hp
    · have hp_min : p ∈ minimalPrimes B := (Set.Finite.mem_toFinset _).mp hpS
      have : IsArtinianRing (Localization.AtPrime p) :=
        isArtinianRing_localization_of_mem_minimalPrimes hp_min
      have : IsNoetherianRing (Localization.AtPrime p) := inferInstance
      have : IsArtinian (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N₁) := inferInstance
      have : IsNoetherian (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N₁) := inferInstance
      have : IsArtinian (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N₃) := inferInstance
      have : IsNoetherian (Localization.AtPrime p) (Localization.AtPrime p ⊗[B] N₃) := inferInstance
      have hT := length_baseChange_add_of_exact p f g hf hg hfg
      have hT_nat := congrArg ENat.toNat hT
      rw [ENat.toNat_add Module.length_ne_top Module.length_ne_top] at hT_nat
      rw [hT_nat]
      push_cast
      ring
    · ring

/-! ### Applying `chi_eq_sum_minimalPrimes` to `B = A ⧸ (y)` and symmetrizing -/

lemma length_tensor_self {B C : Type*} [CommRing B] [CommRing C] [Algebra B C] :
    Module.length C (C ⊗[B] B) = Module.length C C :=
  (TensorProduct.AlgebraTensorModule.rid B C C).length_eq

lemma ringEquiv_length_eq {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  let _ : Algebra R S := e.toRingHom.toAlgebra
  have h1 : Module.length R S = Module.length S S :=
    Module.length_eq_of_surjective (R := S) (S := R) e.surjective
  have h2 : Module.length R R = Module.length R S :=
    (LinearEquiv.ofBijective
      { toFun := e
        map_add' := e.map_add
        map_smul' := fun r x => by change e (r * x) = e r * e x; exact e.map_mul r x }
      e.bijective).length_eq
  exact h2.trans h1

lemma ker_lsmul_quot_equiv_inter_quot_mul {A : Type*} [CommRing A] [IsDomain A]
    {x y : A} (hx0 : x ≠ 0) :
    Nonempty (LinearMap.ker (LinearMap.lsmul (A ⧸ Ideal.span ({y} : Set A))
        (A ⧸ Ideal.span ({y} : Set A)) (Ideal.Quotient.mk (Ideal.span ({y} : Set A)) x)) ≃ₗ[A]
      (↥(Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A)) ⧸
        ((Ideal.span ({x * y} : Set A)).submoduleOf
          (Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A))))) := by
  classical
  let Iy := Ideal.span ({y} : Set A)
  let Ix := Ideal.span ({x} : Set A)
  let Ixy := Ideal.span ({x * y} : Set A)
  let B := A ⧸ Iy
  let π := Ideal.Quotient.mk Iy
  let K := LinearMap.ker (LinearMap.lsmul B B (π x))
  have ha_ex : ∀ z : ↥(Ix ⊓ Iy), ∃ a : A, x * a = z.1 := fun z =>
    let ⟨a, ha⟩ := Ideal.mem_span_singleton.mp z.2.1; ⟨a, ha.symm⟩
  let qFun : ↥(Ix ⊓ Iy) → A := fun z => Classical.choose (ha_ex z)
  have hqFun : ∀ z : ↥(Ix ⊓ Iy), x * qFun z = z.1 := fun z =>
    Classical.choose_spec (ha_ex z)
  have hqFun_eq : ∀ (z : ↥(Ix ⊓ Iy)) (a : A), x * a = z.1 → qFun z = a := fun z a ha =>
    mul_left_cancel₀ hx0 ((hqFun z).trans ha.symm)
  let ψ : ↥(Ix ⊓ Iy) →ₗ[A] K :=
    { toFun := fun z => ⟨π (qFun z), by
        change π (x * qFun z) = 0
        rw [hqFun z, Ideal.Quotient.eq_zero_iff_mem]
        exact z.2.2⟩
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext
        change π (qFun (z₁ + z₂)) = π (qFun z₁) + π (qFun z₂)
        rw [← map_add]
        congr 1
        exact hqFun_eq (z₁ + z₂) (qFun z₁ + qFun z₂)
          (by rw [mul_add, hqFun z₁, hqFun z₂]; rfl)
      map_smul' := fun r z => by
        apply Subtype.ext
        change π (qFun (r • z)) = r • π (qFun z)
        have hsm : r • π (qFun z) = π (r * qFun z) := by
          change π r * π (qFun z) = π (r * qFun z)
          rw [map_mul]
        rw [hsm]
        congr 1
        exact hqFun_eq (r • z) (r * qFun z)
          (by rw [mul_left_comm, hqFun z]; rfl) }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨q, hq⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hxa : x * a ∈ Ix ⊓ Iy :=
      ⟨Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, Ideal.Quotient.eq_zero_iff_mem.mp hq⟩
    refine ⟨⟨x * a, hxa⟩, Subtype.ext ?_⟩
    change π (qFun ⟨x * a, hxa⟩) = π a
    rw [hqFun_eq ⟨x * a, hxa⟩ a rfl]
  have hψ_ker : LinearMap.ker ψ = Ixy.submoduleOf (Ix ⊓ Iy) := by
    ext z
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change π (qFun z) = 0 ↔ z.1 ∈ Ixy
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [← hqFun z, hc]; ring⟩
    · rintro ⟨c, hc⟩
      refine ⟨c, mul_left_cancel₀ hx0 ?_⟩
      rw [hqFun z, hc]
      ring
  have e1 := LinearMap.quotKerEquivOfSurjective ψ hψ_surj
  have e2 := Submodule.quotEquivOfEq (LinearMap.ker ψ) (Ixy.submoduleOf (Ix ⊓ Iy)) hψ_ker
  exact ⟨e1.symm.trans e2⟩

open Classical in
lemma commalg_one_side
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    {x y : A} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x ∈ IsLocalRing.maximalIdeal A) (hy : y ∈ IsLocalRing.maximalIdeal A)
    (hmin : IsLocalRing.maximalIdeal A ∈ (Ideal.span ({x, y} : Set A)).minimalPrimes)
    (hht : (IsLocalRing.maximalIdeal A).height = 2) :
    (∑ᶠ p : Ideal A,
      if hp : p ∈ (Ideal.span ({y} : Set A)).minimalPrimes then
        have : p.IsPrime := hp.1.1
        have : (p.map (Ideal.Quotient.mk (Ideal.span ({y} : Set A)))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [(Ideal.span ({y} : Set A)).mk_ker]; exact hp.1.2)
        ((Module.length (Localization.AtPrime (p.map (Ideal.Quotient.mk (Ideal.span ({y} : Set A)))))
          (Localization.AtPrime (p.map (Ideal.Quotient.mk (Ideal.span ({y} : Set A)))))).toNat : ℚ) *
        ((Module.length (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))
          (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))).toNat : ℚ)
      else 0) =
    (((Module.length A (A ⧸ Ideal.span ({x, y} : Set A))).toNat : ℤ) -
     ((Module.length A (↥(Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A)) ⧸
       ((Ideal.span ({x * y} : Set A)).submoduleOf
         (Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A))))).toNat : ℤ) : ℚ) := by
  let Iy := Ideal.span ({y} : Set A)
  let B := A ⧸ Iy
  let π := Ideal.Quotient.mk Iy
  let xb := π x
  have hIy_le_m : Iy ≤ IsLocalRing.maximalIdeal A :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hy)
  have hIy_ne_top : Iy ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hIy_le_m))
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hIy_ne_top
  have : IsLocalRing B := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have hmB : IsLocalRing.maximalIdeal B = (IsLocalRing.maximalIdeal A).map π := by
    have : (IsLocalRing.maximalIdeal A).IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
    have hmax : ((IsLocalRing.maximalIdeal A).map π).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Iy.mk_ker]; exact hIy_le_m)
    exact (IsLocalRing.eq_maximalIdeal hmax).symm
  have hxb_mem : xb ∈ IsLocalRing.maximalIdeal B := by
    rw [hmB]; exact Ideal.mem_map_of_mem _ hx
  have hspan_sup : Iy ⊔ Ideal.span ({x} : Set A) = Ideal.span ({x, y} : Set A) := by
    rw [← Ideal.span_union, Set.singleton_union, Set.pair_comm]
  have hquot_equiv : (B ⧸ Ideal.span ({xb} : Set B)) ≃+* (A ⧸ Ideal.span ({x, y} : Set A)) := by
    have h1 : Ideal.span ({xb} : Set B) = (Ideal.span ({x} : Set A)).map π := by
      rw [Ideal.map_span, Set.image_singleton]
    have h2 : (Ideal.span ({x} : Set A)).map π = (Iy ⊔ Ideal.span ({x} : Set A)).map π := by
      have hIy0 : Iy.map π = ⊥ :=
        le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha => by
          change π a ∈ (⊥ : Ideal B)
          rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
          exact ha) bot_le
      rw [Ideal.map_sup, hIy0, bot_sup_eq]
    rw [h1, h2, hspan_sup]
    exact DoubleQuot.quotQuotEquivQuotOfLE (Ideal.span_mono (by simp))
  have : IsArtinianRing (A ⧸ Ideal.span ({x, y} : Set A)) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ hmin
  have : IsArtinianRing (B ⧸ Ideal.span ({xb} : Set B)) :=
    hquot_equiv.symm.isArtinianRing
  have hcomap_min : ∀ p ∈ minimalPrimes B, p.comap π ∈ Iy.minimalPrimes := by
    intro p hp
    have : p.IsPrime := hp.1.1
    refine ⟨⟨hp.1.1.comap π, fun a ha => by
      change π a ∈ p
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact p.zero_mem⟩, fun Q hQ hle => ?_⟩
    · have : Q.IsPrime := hQ.1
      have hQ_map : Q.map π ∈ {r : Ideal B | r.IsPrime ∧ ⊥ ≤ r} :=
        ⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Iy.mk_ker]; exact hQ.2), bot_le⟩
      have hmap_le : Q.map π ≤ p := Ideal.map_le_iff_le_comap.mpr hle
      have hple : p ≤ Q.map π := hp.2 hQ_map hmap_le
      have heq : Q.map π = p := le_antisymm hmap_le hple
      have hcm : (Q.map π).comap π = Q := by
        rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Iy.mk_ker, sup_eq_left.mpr hQ.2]
      rw [← hcm, heq]
  have hmin_not_x : ∀ p ∈ minimalPrimes B, xb ∉ p := by
    intro p hp hxp
    have hP_min : p.comap π ∈ Iy.minimalPrimes := hcomap_min p hp
    have : (p.comap π).IsPrime := hP_min.1.1
    have hP_le : p.comap π ≤ IsLocalRing.maximalIdeal A :=
      IsLocalRing.le_maximalIdeal hP_min.1.1.ne_top
    have hxy_le : Ideal.span ({x, y} : Set A) ≤ p.comap π := by
      rw [Ideal.span_le]
      rintro z (rfl | rfl)
      · exact hxp
      · exact hP_min.1.2 (Ideal.subset_span rfl)
    have hP_eq : p.comap π = IsLocalRing.maximalIdeal A :=
      le_antisymm hP_le (hmin.2 ⟨hP_min.1.1, hxy_le⟩ hP_le)
    have hle1 : (p.comap π).height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes Iy (p.comap π) hP_min
    rw [hP_eq, hht] at hle1
    exact absurd hle1 (by decide)
  have hdim1 : ∀ q : Ideal B, q.IsPrime → q ≠ IsLocalRing.maximalIdeal B → q ∈ minimalPrimes B := by
    intro q hq hqne
    have : q.IsPrime := hq
    refine ⟨⟨hq, bot_le⟩, fun r hr hrle => ?_⟩
    by_contra hne
    have hlt : r < q := lt_of_le_of_ne hrle fun h => hne (h ▸ le_rfl)
    have : r.IsPrime := hr.1
    let R := r.comap π
    let Q := q.comap π
    have : R.IsPrime := hr.1.comap π
    have hQprime : Q.IsPrime := hq.comap π
    have hR_pos : (⊥ : Ideal A) < R := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      have hyR : y ∈ R := by
        show π y ∈ r
        have hy0' : π y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [hy0']
        exact r.zero_mem
      rw [hbot, Ideal.mem_bot] at hyR
      exact hy0 hyR
    have hRQ : R < Q := by
      refine lt_of_le_of_ne (Ideal.comap_mono hrle) fun h => hlt.ne ?_
      have hr' : R.map π = r := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective r
      have hq' : Q.map π = q := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q
      rw [← hr', ← hq', h]
    have hQm : Q < IsLocalRing.maximalIdeal A := by
      refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQprime.ne_top) fun h => hqne ?_
      rw [hmB, ← h, Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q]
    have : (IsLocalRing.maximalIdeal A).FiniteHeight :=
      ⟨Or.inr (by rw [hht]; exact WithTop.coe_ne_top)⟩
    have h1 : (⊥ : Ideal A).height < R.height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hR_pos
    have h2 : R.height < Q.height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hRQ
    have h3 : Q.height < (IsLocalRing.maximalIdeal A).height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hQm
    rw [hht] at h3
    have h0 : (0 : ℕ∞) < R.height := lt_of_le_of_lt bot_le h1
    have h1' : (1 : ℕ∞) ≤ R.height := Order.succ_le_of_lt h0
    have h2' : (2 : ℕ∞) ≤ Q.height := Order.succ_le_of_lt (lt_of_le_of_lt h1' h2)
    exact not_lt_of_ge h2' h3
  have hchi := chi_eq_sum_minimalPrimes (B := B) xb hxb_mem hmin_not_x hdim1 (M := B)
  have hC_len : Module.length B (B ⧸ LinearMap.range (LinearMap.lsmul B B xb)) =
      Module.length A (A ⧸ Ideal.span ({x, y} : Set A)) := by
    have hrg : LinearMap.range (LinearMap.lsmul B B xb) = Ideal.span ({xb} : Set B) := by
      ext b
      rw [Ideal.mem_span_singleton]
      simp only [LinearMap.mem_range, LinearMap.lsmul_apply, smul_eq_mul]
      exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
    rw [hrg]
    have h1 : Module.length B (B ⧸ Ideal.span ({xb} : Set B)) =
        Module.length (B ⧸ Ideal.span ({xb} : Set B)) (B ⧸ Ideal.span ({xb} : Set B)) :=
      Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
    have h2 : Module.length (A ⧸ Ideal.span ({x, y} : Set A)) (A ⧸ Ideal.span ({x, y} : Set A)) =
        Module.length A (A ⧸ Ideal.span ({x, y} : Set A)) :=
      (Module.length_eq_of_surjective Ideal.Quotient.mk_surjective).symm
    exact h1.trans ((ringEquiv_length_eq hquot_equiv).trans h2)
  have hK_len : Module.length B (LinearMap.ker (LinearMap.lsmul B B xb)) =
      Module.length A (↥(Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A)) ⧸
        ((Ideal.span ({x * y} : Set A)).submoduleOf
          (Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A)))) := by
    have hsurj : Module.length A (LinearMap.ker (LinearMap.lsmul B B xb)) =
        Module.length B (LinearMap.ker (LinearMap.lsmul B B xb)) :=
      Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
    rw [← hsurj]
    exact (ker_lsmul_quot_equiv_inter_quot_mul hx0).some.length_eq
  rw [hC_len, hK_len] at hchi
  let S := (minimalPrimes.finite_of_isNoetherianRing (R := B)).toFinset
  let T := (Ideal.finite_minimalPrimes_of_isNoetherianRing A Iy).toFinset
  have hsupp : Function.support (fun p : Ideal A =>
      if hp : p ∈ Iy.minimalPrimes then
        have : p.IsPrime := hp.1.1
        have : (p.map π).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Iy.mk_ker]; exact hp.1.2)
        ((Module.length (Localization.AtPrime (p.map π))
          (Localization.AtPrime (p.map π))).toNat : ℚ) *
        ((Module.length (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))
          (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))).toNat : ℚ)
      else 0) ⊆ (T : Set (Ideal A)) := by
    intro p hp
    simp only [Function.mem_support, ne_eq] at hp
    by_contra hnot
    have hnot' : p ∉ Iy.minimalPrimes := by simpa [T] using hnot
    exact hp (dif_neg hnot')
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsum_int :
      (∑ p ∈ T,
        if hp : p ∈ Iy.minimalPrimes then
          have : p.IsPrime := hp.1.1
          have : (p.map π).IsPrime :=
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rw [Iy.mk_ker]; exact hp.1.2)
          ((Module.length (Localization.AtPrime (p.map π))
            (Localization.AtPrime (p.map π))).toNat : ℤ) *
          ((Module.length (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))
            (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))).toNat : ℤ)
        else 0) =
      (∑ q ∈ S,
        if hq : q.IsPrime then
          ((Module.length (Localization.AtPrime q) (Localization.AtPrime q ⊗[B] B)).toNat : ℤ) *
          ((Module.length B (B ⧸ (q ⊔ Ideal.span ({xb} : Set B)))).toNat : ℤ)
        else 0) := by
    refine Finset.sum_bij (fun p _ => p.map π) ?_ ?_ ?_ ?_
    · intro p hpT
      have hp : p ∈ Iy.minimalPrimes := (Set.Finite.mem_toFinset _).mp hpT
      have : p.IsPrime := hp.1.1
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Iy.mk_ker]; exact hp.1.2), bot_le⟩, fun r hr hle => ?_⟩
      have hrc : r.comap π ∈ {P : Ideal A | P.IsPrime ∧ Iy ≤ P} :=
        ⟨hr.1.comap π, fun a ha => by
          change π a ∈ r
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
          exact r.zero_mem⟩
      have hle' : r.comap π ≤ p := by
        have hcm : (p.map π).comap π = p := by
          rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Iy.mk_ker, sup_eq_left.mpr hp.1.2]
        rw [← hcm]
        exact Ideal.comap_mono hle
      have heq := hp.2 hrc hle'
      rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective r]
      exact Ideal.map_mono heq
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁ ∈ Iy.minimalPrimes := (Set.Finite.mem_toFinset _).mp hp₁
      have h2 : p₂ ∈ Iy.minimalPrimes := (Set.Finite.mem_toFinset _).mp hp₂
      have hc1 : (p₁.map π).comap π = p₁ := by
        rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Iy.mk_ker, sup_eq_left.mpr h1.1.2]
      have hc2 : (p₂.map π).comap π = p₂ := by
        rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Iy.mk_ker, sup_eq_left.mpr h2.1.2]
      rw [← hc1, ← hc2, heq]
    · intro q hqS
      have hq : q ∈ minimalPrimes B := (Set.Finite.mem_toFinset _).mp hqS
      refine ⟨q.comap π, (Set.Finite.mem_toFinset _).mpr (hcomap_min q hq), ?_⟩
      exact Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q
    · intro p hpT
      have hp : p ∈ Iy.minimalPrimes := (Set.Finite.mem_toFinset _).mp hpT
      have : p.IsPrime := hp.1.1
      have hpm : (p.map π).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Iy.mk_ker]; exact hp.1.2)
      rw [dif_pos hp, dif_pos hpm]
      refine congrArg₂ (· * ·) (congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) ?_)
        (congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) ?_)
      · exact (length_tensor_self (B := B) (C := Localization.AtPrime (p.map π))).symm
      · have hmap_sup : p.map π ⊔ Ideal.span ({xb} : Set B) = (p ⊔ Ideal.span ({x} : Set A)).map π := by
          rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
        have hpeq : (B ⧸ (p.map π ⊔ Ideal.span ({xb} : Set B))) ≃+*
            (A ⧸ (p ⊔ Ideal.span ({x} : Set A))) := by
          rw [hmap_sup]
          exact DoubleQuot.quotQuotEquivQuotOfLE (hp.1.2.trans le_sup_left)
        have h1 : Module.length B (B ⧸ (p.map π ⊔ Ideal.span ({xb} : Set B))) =
            Module.length (B ⧸ (p.map π ⊔ Ideal.span ({xb} : Set B)))
              (B ⧸ (p.map π ⊔ Ideal.span ({xb} : Set B))) :=
          Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
        rw [h1, ringEquiv_length_eq hpeq]
  have hrat :
      (∑ p ∈ T,
        if hp : p ∈ Iy.minimalPrimes then
          have : p.IsPrime := hp.1.1
          have : (p.map π).IsPrime :=
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rw [Iy.mk_ker]; exact hp.1.2)
          ((Module.length (Localization.AtPrime (p.map π))
            (Localization.AtPrime (p.map π))).toNat : ℚ) *
          ((Module.length (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))
            (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))).toNat : ℚ)
        else 0) =
      (((∑ p ∈ T,
        if hp : p ∈ Iy.minimalPrimes then
          have : p.IsPrime := hp.1.1
          have : (p.map π).IsPrime :=
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rw [Iy.mk_ker]; exact hp.1.2)
          ((Module.length (Localization.AtPrime (p.map π))
            (Localization.AtPrime (p.map π))).toNat : ℤ) *
          ((Module.length (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))
            (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))).toNat : ℤ)
        else 0) : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hrat, hsum_int, ← hchi]
  push_cast
  rfl

open Classical in
theorem commalg_intersection_symm
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    {x y : A} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x ∈ IsLocalRing.maximalIdeal A) (hy : y ∈ IsLocalRing.maximalIdeal A)
    (hmin : IsLocalRing.maximalIdeal A ∈ (Ideal.span ({x, y} : Set A)).minimalPrimes)
    (hht : (IsLocalRing.maximalIdeal A).height = 2) :
    (∑ᶠ p : Ideal A,
      if hp : p ∈ (Ideal.span ({y} : Set A)).minimalPrimes then
        have : p.IsPrime := hp.1.1
        have : (p.map (Ideal.Quotient.mk (Ideal.span ({y} : Set A)))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [(Ideal.span ({y} : Set A)).mk_ker]; exact hp.1.2)
        ((Module.length (Localization.AtPrime (p.map (Ideal.Quotient.mk (Ideal.span ({y} : Set A)))))
          (Localization.AtPrime (p.map (Ideal.Quotient.mk (Ideal.span ({y} : Set A)))))).toNat : ℚ) *
        ((Module.length (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))
          (A ⧸ (p ⊔ Ideal.span ({x} : Set A)))).toNat : ℚ)
      else 0) =
    (∑ᶠ q : Ideal A,
      if hq : q ∈ (Ideal.span ({x} : Set A)).minimalPrimes then
        have : q.IsPrime := hq.1.1
        have : (q.map (Ideal.Quotient.mk (Ideal.span ({x} : Set A)))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [(Ideal.span ({x} : Set A)).mk_ker]; exact hq.1.2)
        ((Module.length (Localization.AtPrime (q.map (Ideal.Quotient.mk (Ideal.span ({x} : Set A)))))
          (Localization.AtPrime (q.map (Ideal.Quotient.mk (Ideal.span ({x} : Set A)))))).toNat : ℚ) *
        ((Module.length (A ⧸ (q ⊔ Ideal.span ({y} : Set A)))
          (A ⧸ (q ⊔ Ideal.span ({y} : Set A)))).toNat : ℚ)
      else 0) := by
  have hmin' : IsLocalRing.maximalIdeal A ∈ (Ideal.span ({y, x} : Set A)).minimalPrimes := by
    rwa [Set.pair_comm]
  rw [commalg_one_side hx0 hy0 hx hy hmin hht,
      commalg_one_side hy0 hx0 hy hx hmin' hht]
  have hpair : ({x, y} : Set A) = {y, x} := Set.pair_comm x y
  have hinf : Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A) =
      Ideal.span ({y} : Set A) ⊓ Ideal.span ({x} : Set A) := inf_comm _ _
  have hmul : x * y = y * x := mul_comm x y
  congr 1
  congr 1
  · congr 1
    rw [hpair]
  · congr 1
    have e : (↥(Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A)) ⧸
        ((Ideal.span ({x * y} : Set A)).submoduleOf
          (Ideal.span ({x} : Set A) ⊓ Ideal.span ({y} : Set A)))) ≃ₗ[A]
      (↥(Ideal.span ({y} : Set A) ⊓ Ideal.span ({x} : Set A)) ⧸
        ((Ideal.span ({y * x} : Set A)).submoduleOf
          (Ideal.span ({y} : Set A) ⊓ Ideal.span ({x} : Set A)))) :=
      Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hinf) (by
        ext ⟨z, hz⟩
        simp only [Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨⟨w, hw⟩, hmem, heq⟩
          have hzw : w = z := congrArg Subtype.val heq
          subst hzw
          change w ∈ Ideal.span ({y * x} : Set A)
          rw [← hmul]; exact hmem
        · intro hmem
          refine ⟨⟨z, hinf.symm ▸ hz⟩, ?_, rfl⟩
          change z ∈ Ideal.span ({x * y} : Set A)
          rw [hmul]; exact hmem)
    exact congrArg (fun n : ℕ => (n : ℤ)) (congrArg ENat.toNat e.length_eq)

end ParshinPart1

namespace ParshinPart2A

open scoped BigOperators

/-! ### 2A.1: Simplicial Fin identity -/

lemma succAboveEmb_comm {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    i.succAboveEmb.trans j.succ.succAboveEmb =
      j.succAboveEmb.trans i.castSucc.succAboveEmb := by
  ext k
  change (j.succ.succAbove (i.succAbove k)).val = (i.castSucc.succAbove (j.succAbove k)).val
  simp only [Fin.succAbove, Fin.lt_def]
  have hle : i.val ≤ j.val := hij
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma succAbove_j_succ_apply_i {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    j.succ.succAbove i = i.castSucc := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def]
  have hle : i.val ≤ j.val := hij
  rw [if_pos (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)]

lemma succAbove_i_castSucc_apply_j {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j) :
    i.castSucc.succAbove j = j.succ := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def]
  have hle : i.val ≤ j.val := hij
  rw [if_neg (by simp only [Fin.val_castSucc]; omega)]

/-! ### 2A.2: Pure MvPolynomial face homomorphism surjectivity and kernel -/

noncomputable def baryPoly (R : Type*) [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    MvPolynomial (Fin m) R :=
  Fin.cases (1 - ∑ j : Fin m, MvPolynomial.X j) MvPolynomial.X i

lemma baryPoly_sum (R : Type*) [CommRing R] (m : ℕ) :
    ∑ i : Fin (m + 1), baryPoly R m i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [baryPoly]

noncomputable def facePolyHom (R : Type*) [CommRing R] {m : ℕ} (k : Fin (m + 2)) :
    MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin m) R := by
  classical
  exact MvPolynomial.eval₂Hom MvPolynomial.C fun j : Fin (m + 1) =>
    if h : ∃ i : Fin (m + 1), k.succAbove i = j.succ then
      baryPoly R m (Classical.choose h)
    else 0

lemma facePolyHom_X_eq (R : Type*) [CommRing R] {m : ℕ} (k : Fin (m + 2)) (j : Fin (m + 1)) :
    facePolyHom R k (MvPolynomial.X j) =
      ∑ i : Fin (m + 1), if k.succAbove i = j.succ then baryPoly R m i else 0 := by
  classical
  unfold facePolyHom
  rw [MvPolynomial.eval₂Hom_X']
  by_cases h : ∃ i : Fin (m + 1), k.succAbove i = j.succ
  · rw [dif_pos h, Finset.sum_eq_single (Classical.choose h)]
    · rw [if_pos (Classical.choose_spec h)]
    · intro i _ hi
      exact if_neg fun he => hi (k.succAbove_right_injective (he.trans (Classical.choose_spec h).symm))
    · simp
  · rw [dif_neg h]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun he => h ⟨i, he⟩).symm

lemma facePolyHom_baryPoly (R : Type*) [CommRing R] {m : ℕ} (k : Fin (m + 2)) (t : Fin (m + 2)) :
    facePolyHom R k (baryPoly R (m + 1) t) =
      ∑ i : Fin (m + 1), if k.succAbove i = t then baryPoly R m i else 0 := by
  refine Fin.cases ?_ (fun j => by simpa [baryPoly] using facePolyHom_X_eq R k j) t
  have h1 : ∑ s : Fin (m + 2), facePolyHom R k (baryPoly R (m + 1) s) = 1 := by
    rw [← map_sum, baryPoly_sum, map_one]
  have h2 : ∑ s : Fin (m + 2), ∑ i : Fin (m + 1),
      (if k.succAbove i = s then baryPoly R m i else 0) = 1 := by
    rw [Finset.sum_comm]
    simp [baryPoly_sum]
  rw [Fin.sum_univ_succ] at h1 h2
  have hrest : ∀ j : Fin (m + 1), facePolyHom R k (baryPoly R (m + 1) j.succ) =
      ∑ i : Fin (m + 1), if k.succAbove i = j.succ then baryPoly R m i else 0 :=
    fun j => by simpa [baryPoly] using facePolyHom_X_eq R k j
  simp_rw [hrest] at h1
  exact add_right_cancel (h1.trans h2.symm)

lemma facePolyHom_surj_and_ker (R : Type*) [CommRing R] {m : ℕ} (k : Fin (m + 2)) :
    Function.Surjective (facePolyHom R k) ∧
      RingHom.ker (facePolyHom R k) = Ideal.span ({baryPoly R (m + 1) k} : Set _) := by
  classical
  have hne0 : ∀ r : Fin m, k.succAbove r.succ ≠ 0 := by
    intro r h
    have hlt : k.succAbove 0 < k.succAbove r.succ := k.strictMono_succAbove (Fin.succ_pos r)
    rw [h] at hlt
    exact (Fin.not_lt_zero _ hlt).elim
  let σ : MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m + 1)) R :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun r : Fin m =>
      MvPolynomial.X ((k.succAbove r.succ).pred (hne0 r))
  have hcomp : (facePolyHom R k).comp σ = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [σ, facePolyHom]
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, σ, MvPolynomial.eval₂Hom_X']
      rw [facePolyHom_X_eq, Fin.succ_pred, Finset.sum_eq_single r.succ]
      · simp [baryPoly]
      · intro i _ hi
        exact if_neg fun h => hi (k.succAbove_right_injective h)
      · simp
  have hsurj : Function.Surjective (facePolyHom R k) := by
    intro g
    exact ⟨σ g, by simpa using RingHom.congr_fun hcomp g⟩
  refine ⟨hsurj, le_antisymm ?_ ?_⟩
  · -- ker ≤ span {baryPoly k}
    let I : Ideal (MvPolynomial (Fin (m + 1)) R) := Ideal.span ({baryPoly R (m + 1) k} : Set _)
    let π := Ideal.Quotient.mk I
    have hquot : (π.comp (σ.comp (facePolyHom R k))) = π := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [σ, facePolyHom, π]
      · intro j
        change π (σ (facePolyHom R k (MvPolynomial.X j))) = π (MvPolynomial.X j)
        rw [facePolyHom_X_eq]
        by_cases hjk : j.succ = k
        · have hsum0 : (∑ i : Fin (m + 1),
              if k.succAbove i = j.succ then baryPoly R m i else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => if_neg (fun h => k.succAbove_ne i (h.trans hjk))
          rw [hsum0, map_zero, map_zero]
          symm
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have hxj : MvPolynomial.X j = baryPoly R (m + 1) k := by
            rw [← hjk]; rfl
          rw [hxj]
          exact Ideal.subset_span rfl
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjk
          rw [Finset.sum_eq_single i]
          · rw [if_pos hi]
            refine Fin.cases ?_ ?_ i hi
            · intro hi0
              have hk0 : k = 0 := by
                have hval : (k.succAbove 0).val = j.val + 1 := congrArg Fin.val hi0
                simp only [Fin.succAbove, Fin.lt_def] at hval
                by_cases hk : 0 < k.val
                · rw [if_pos (by simp only [Fin.val_castSucc, Fin.val_zero]; exact hk)] at hval
                  simp only [Fin.val_castSucc, Fin.val_zero] at hval; omega
                · exact Fin.ext (by simp only [Fin.val_zero]; omega)
              have hj0 : j = 0 := by
                subst hk0
                have hval : ((0 : Fin (m + 2)).succAbove 0).val = j.val + 1 := congrArg Fin.val hi0
                simp only [Fin.succAbove, Fin.lt_def] at hval
                rw [if_neg (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)] at hval
                simp only [Fin.val_succ, Fin.val_zero] at hval
                exact Fin.ext (by simp only [Fin.val_zero]; omega)
              subst hk0; subst hj0
              change π (σ (1 - ∑ r : Fin m, MvPolynomial.X r)) = π (MvPolynomial.X 0)
              rw [map_sub, map_one, map_sum, Ideal.Quotient.eq]
              have hσX : ∀ r : Fin m, σ (MvPolynomial.X r) = MvPolynomial.X r.succ := by
                intro r
                simp only [σ, MvPolynomial.eval₂Hom_X']
                congr 1
              simp_rw [hσX]
              have hdiff : (1 - ∑ r : Fin m, MvPolynomial.X r.succ) - (MvPolynomial.X 0 : MvPolynomial (Fin (m + 1)) R) =
                  baryPoly R (m + 1) 0 := by
                change (1 - ∑ r : Fin m, MvPolynomial.X r.succ) - MvPolynomial.X 0 =
                  1 - ∑ s : Fin (m + 1), MvPolynomial.X s
                rw [Fin.sum_univ_succ]
                ring
              rw [hdiff]
              exact Ideal.subset_span rfl
            · intro r hir
              change π (σ (MvPolynomial.X r)) = π (MvPolynomial.X j)
              congr 1
              simp only [σ, MvPolynomial.eval₂Hom_X']
              congr 1
              exact Fin.ext (by
                have := congrArg Fin.val hir
                simp only [Fin.val_pred, Fin.val_succ] at this ⊢
                omega)
          · intro i' _ hi'
            exact if_neg fun h => hi' (k.succAbove_right_injective (h.trans hi.symm))
          · simp
    intro f hf
    have h0 : facePolyHom R k f = 0 := hf
    have hπ := RingHom.congr_fun hquot f
    simp only [RingHom.comp_apply, h0, map_zero] at hπ
    exact Ideal.Quotient.eq_zero_iff_mem.mp hπ.symm
  · -- span {baryPoly k} ≤ ker
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change facePolyHom R k (baryPoly R (m + 1) k) = 0
    rw [facePolyHom_baryPoly]
    exact Finset.sum_eq_zero fun i _ => if_neg (k.succAbove_ne i)

/-! ### 2A.3: Localization-Quotient Ring Equivalences (L1 and L2) -/

lemma ringEquiv_atPrime_of_isLocalization {R T : Type*} [CommRing R] [CommRing T]
    (P : Ideal R) [P.IsPrime] (f : R →+* T)
    (h1 : ∀ y : P.primeCompl, IsUnit (f y))
    (h2 : ∀ z : T, ∃ x : R × P.primeCompl, z * f x.2 = f x.1)
    (h3 : ∀ x y : R, f x = f y → ∃ c : P.primeCompl, c * x = c * y) :
    Nonempty (Localization.AtPrime P ≃+* T) := by
  let _ : Algebra R T := f.toAlgebra
  have : IsLocalization P.primeCompl T := ⟨h1, h2, fun {x y} h => h3 x y h⟩
  exact ⟨(IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) T).toRingEquiv⟩

/-- L1: Localizing `S ⧸ (p_v ⊔ (t_y))` at `p_w` agrees with localizing `A ⧸ (y)` at `P_w_A / (y)`,
where `A` is the localization of `S ⧸ p_v` at `p_z`. -/
lemma loc_quot_equiv_loc_atPrime_quot
    {S A : Type*} [CommRing S] [CommRing A]
    {p_v p_w p_z : Ideal S} [p_v.IsPrime] [p_w.IsPrime] [p_z.IsPrime]
    (hvw : p_v ≤ p_w) (hwz : p_w ≤ p_z) {t_y : S} (hty : t_y ∈ p_w)
    [Algebra (S ⧸ p_v) A]
    [(p_z.map (Ideal.Quotient.mk p_v)).IsPrime]
    [IsLocalization.AtPrime A (p_z.map (Ideal.Quotient.mk p_v))]
    [(p_w.map (Ideal.Quotient.mk (p_v ⊔ Ideal.span ({t_y} : Set S)))).IsPrime]
    [((p_w.map (Ideal.Quotient.mk p_v)).map (algebraMap (S ⧸ p_v) A)).IsPrime]
    [(((p_w.map (Ideal.Quotient.mk p_v)).map (algebraMap (S ⧸ p_v) A)).map
      (Ideal.Quotient.mk (Ideal.span ({algebraMap (S ⧸ p_v) A (Ideal.Quotient.mk p_v t_y)} : Set A)))).IsPrime] :
    Nonempty
      (Localization.AtPrime (p_w.map (Ideal.Quotient.mk (p_v ⊔ Ideal.span ({t_y} : Set S)))) ≃+*
       Localization.AtPrime (((p_w.map (Ideal.Quotient.mk p_v)).map (algebraMap (S ⧸ p_v) A)).map
         (Ideal.Quotient.mk (Ideal.span ({algebraMap (S ⧸ p_v) A (Ideal.Quotient.mk p_v t_y)} : Set A))))) := by
  let π_v := Ideal.Quotient.mk p_v
  let P_z := p_z.map π_v
  let P_w := p_w.map π_v
  let y : A := algebraMap (S ⧸ p_v) A (π_v t_y)
  let P_w_A := P_w.map (algebraMap (S ⧸ p_v) A)
  let π_yA := Ideal.Quotient.mk (Ideal.span ({y} : Set A))
  let I := p_v ⊔ Ideal.span ({t_y} : Set S)
  let π_I := Ideal.Quotient.mk I
  have : P_w.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [p_v.mk_ker]; exact hvw)
  let B := A ⧸ Ideal.span ({y} : Set A)
  let L := Localization.AtPrime (P_w_A.map π_yA)
  let f₀ : S →+* L :=
    (algebraMap B L).comp (π_yA.comp ((algebraMap (S ⧸ p_v) A).comp π_v))
  have hf₀_ker : I ≤ RingHom.ker f₀ := by
    refine sup_le ?_ ?_
    · intro a ha
      change algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v a))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero, map_zero]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change algebraMap B L (π_yA y) = 0
      have hy0 : π_yA y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      rw [hy0, map_zero]
  let f : (S ⧸ I) →+* L := Ideal.Quotient.lift I f₀ hf₀_ker
  have hPwA_comap : P_w_A.comap (algebraMap (S ⧸ p_v) A) = P_w := by
    refine IsLocalization.under_map_of_isPrime_disjoint P_z.primeCompl A inferInstance ?_
    rw [Set.disjoint_left]
    intro a ha ha'
    exact ha (Ideal.map_mono hwz ha')
  have hPw_comap : P_w.comap π_v = p_w := by
    rw [Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, p_v.mk_ker, sup_eq_left.mpr hvw]
  have hPwI_comap : (p_w.map π_I).comap π_I = p_w := by
    rw [Ideal.comap_map_of_surjective π_I Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, I.mk_ker,
      sup_eq_left.mpr (sup_le hvw (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hty)))]
  have hPwyA_comap : (P_w_A.map π_yA).comap π_yA = P_w_A := by
    rw [Ideal.comap_map_of_surjective π_yA Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, (Ideal.span ({y} : Set A)).mk_ker,
      sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hty))))]
  refine ringEquiv_atPrime_of_isLocalization (R := S ⧸ I) (T := L) (p_w.map π_I) f ?_ ?_ ?_
  · -- map_units
    rintro ⟨q, hq⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hs : s ∉ p_w := by
      intro hmem; exact hq (Ideal.mem_map_of_mem π_I hmem)
    have hnot : π_yA (algebraMap (S ⧸ p_v) A (π_v s)) ∉ P_w_A.map π_yA := by
      intro hmem
      have h1 : algebraMap (S ⧸ p_v) A (π_v s) ∈ P_w_A := by
        rw [← hPwyA_comap]; exact hmem
      have h2 : π_v s ∈ P_w := by rw [← hPwA_comap]; exact h1
      have h3 : s ∈ p_w := by rw [← hPw_comap]; exact h2
      exact hs h3
    exact IsLocalization.map_units (M := (P_w_A.map π_yA).primeCompl) L ⟨_, hnot⟩
  · -- surj
    intro z
    obtain ⟨⟨b, ⟨t, ht⟩⟩, hz⟩ := IsLocalization.surj (P_w_A.map π_yA).primeCompl z
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨r₁, ⟨s₁, hs₁⟩⟩, hr₁⟩ := IsLocalization.surj P_z.primeCompl a₁
    obtain ⟨⟨r₂, ⟨s₂, hs₂⟩⟩, hr₂⟩ := IsLocalization.surj P_z.primeCompl a₂
    obtain ⟨c₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
    obtain ⟨d₁, rfl⟩ := Ideal.Quotient.mk_surjective s₁
    obtain ⟨c₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
    obtain ⟨d₂, rfl⟩ := Ideal.Quotient.mk_surjective s₂
    have hd₁_not_z : d₁ ∉ p_z := fun h => hs₁ (Ideal.mem_map_of_mem _ h)
    have hd₁_not_w : d₁ ∉ p_w := fun h => hd₁_not_z (hwz h)
    have hc₂_not_w : c₂ ∉ p_w := by
      intro hc₂
      have ha₂d₂ : a₂ * algebraMap (S ⧸ p_v) A (π_v d₂) ∈ P_w_A := by
        rw [hr₂]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hc₂)
      have hd₂_not_z : d₂ ∉ p_z := fun h => hs₂ (Ideal.mem_map_of_mem _ h)
      have hd₂_not_w : algebraMap (S ⧸ p_v) A (π_v d₂) ∉ P_w_A := by
        intro h
        have h1 : π_v d₂ ∈ P_w := by rw [← hPwA_comap]; exact h
        have h2 : d₂ ∈ p_w := by rw [← hPw_comap]; exact h1
        exact hd₂_not_z (hwz h2)
      have ha₂_mem : a₂ ∈ P_w_A := by
        rcases (inferInstance : P_w_A.IsPrime).mem_or_mem ha₂d₂ with h | h
        · exact h
        · exact (hd₂_not_w h).elim
      exact ht (Ideal.mem_map_of_mem π_yA ha₂_mem)
    have hden_not : π_I (c₂ * d₁) ∉ p_w.map π_I := by
      intro hmem
      have h1 : c₂ * d₁ ∈ p_w := by rw [← hPwI_comap]; exact hmem
      rcases ‹p_w.IsPrime›.mem_or_mem h1 with h | h
      · exact hc₂_not_w h
      · exact hd₁_not_w h
    refine ⟨⟨π_I (c₁ * d₂), ⟨π_I (c₂ * d₁), hden_not⟩⟩, ?_⟩
    change z * f (π_I (c₂ * d₁)) = f (π_I (c₁ * d₂))
    have hfeq : ∀ s : S, f (π_I s) = algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v s))) :=
      fun _ => rfl
    rw [hfeq, hfeq, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        map_mul, map_mul]
    have hr₁' : algebraMap B L (π_yA (a₁ * algebraMap (S ⧸ p_v) A (π_v d₁))) =
        algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v c₁))) := by rw [hr₁]
    have hr₂' : algebraMap B L (π_yA (a₂ * algebraMap (S ⧸ p_v) A (π_v d₂))) =
        algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v c₂))) := by rw [hr₂]
    simp only [map_mul] at hr₁' hr₂'
    calc z * (algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v c₂))) *
              algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₁))))
        = z * (algebraMap B L (π_yA a₂) * algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₂))) *
              algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₁)))) := by rw [← hr₂']
      _ = (z * algebraMap B L (π_yA a₂)) *
            algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₁))) *
            algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₂))) := by ring
      _ = algebraMap B L (π_yA a₁) *
            algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₁))) *
            algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₂))) := by rw [hz]
      _ = algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v c₁))) *
            algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v d₂))) := by rw [hr₁']
  · -- exists_of_eq
    intro q₁ q₂ heq
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    have hzero : algebraMap B L (π_yA (algebraMap (S ⧸ p_v) A (π_v (a₁ - a₂)))) = 0 := by
      change f (π_I (a₁ - a₂)) = 0
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr heq
    obtain ⟨⟨t, ht⟩, hmul0⟩ :=
      (IsLocalization.map_eq_zero_iff (P_w_A.map π_yA).primeCompl L _).mp hzero
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨r, ⟨s, hs⟩⟩, hr⟩ := IsLocalization.surj P_z.primeCompl u
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hc_not_w : c ∉ p_w := by
      intro hc
      have hud : u * algebraMap (S ⧸ p_v) A (π_v d) ∈ P_w_A := by
        rw [hr]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hc)
      have hd_not_z : d ∉ p_z := fun h => hs (Ideal.mem_map_of_mem _ h)
      have hd_not_w : algebraMap (S ⧸ p_v) A (π_v d) ∉ P_w_A := by
        intro h
        have h1 : π_v d ∈ P_w := by rw [← hPwA_comap]; exact h
        have h2 : d ∈ p_w := by rw [← hPw_comap]; exact h1
        exact hd_not_z (hwz h2)
      rcases (inferInstance : P_w_A.IsPrime).mem_or_mem hud with h | h
      · exact ht (Ideal.mem_map_of_mem π_yA h)
      · exact hd_not_w h
    have hmem_y : u * algebraMap (S ⧸ p_v) A (π_v (a₁ - a₂)) ∈ Ideal.span ({y} : Set A) := by
      have : π_yA (u * algebraMap (S ⧸ p_v) A (π_v (a₁ - a₂))) = 0 := by
        rw [map_mul]; exact hmul0
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hc_mem_y : algebraMap (S ⧸ p_v) A (π_v (c * (a₁ - a₂))) ∈ Ideal.span ({y} : Set A) := by
      have h1 : algebraMap (S ⧸ p_v) A (π_v (c * (a₁ - a₂))) =
          algebraMap (S ⧸ p_v) A (π_v d) * (u * algebraMap (S ⧸ p_v) A (π_v (a₁ - a₂))) := by
        rw [map_mul, map_mul, ← hr]; ring
      rw [h1]
      exact Ideal.mul_mem_left _ _ hmem_y
    rw [Ideal.mem_span_singleton] at hc_mem_y
    obtain ⟨w, hw⟩ := hc_mem_y
    obtain ⟨⟨rw', ⟨sw, hsw⟩⟩, hrw⟩ := IsLocalization.surj P_z.primeCompl w
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective rw'
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective sw
    have hg_not_z : g ∉ p_z := fun h => hsw (Ideal.mem_map_of_mem _ h)
    have hA0 : algebraMap (S ⧸ p_v) A (π_v (g * c * (a₁ - a₂) - t_y * e)) = 0 := by
      rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      have : algebraMap (S ⧸ p_v) A (π_v c) * algebraMap (S ⧸ p_v) A (π_v (a₁ - a₂)) =
          y * w := by rw [← map_mul, ← map_mul]; exact hw
      rw [mul_assoc, this]
      have hgy : algebraMap (S ⧸ p_v) A (π_v g) * (y * w) =
          y * (w * algebraMap (S ⧸ p_v) A (π_v g)) := by ring
      rw [hgy, hrw, sub_self]
    obtain ⟨⟨s₃, hs₃⟩, hmulv⟩ :=
      (IsLocalization.map_eq_zero_iff P_z.primeCompl A _).mp hA0
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective s₃
    have hh_not_z : h ∉ p_z := fun hm => hs₃ (Ideal.mem_map_of_mem _ hm)
    have hmem_v : h * (g * c * (a₁ - a₂) - t_y * e) ∈ p_v := by
      have : π_v (h * (g * c * (a₁ - a₂) - t_y * e)) = 0 := by
        rw [map_mul]; exact hmulv
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hden_not_w : h * g * c ∉ p_w := by
      intro hm
      rcases ‹p_w.IsPrime›.mem_or_mem hm with h1 | h1
      · rcases ‹p_w.IsPrime›.mem_or_mem h1 with h2 | h2
        · exact hh_not_z (hwz h2)
        · exact hg_not_z (hwz h2)
      · exact hc_not_w h1
    have hden_not : π_I (h * g * c) ∉ p_w.map π_I := fun hm =>
      hden_not_w (by rw [← hPwI_comap]; exact hm)
    refine ⟨⟨π_I (h * g * c), hden_not⟩, ?_⟩
    change π_I (h * g * c) * π_I a₁ = π_I (h * g * c) * π_I a₂
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    have hsplit : h * g * c * a₁ - h * g * c * a₂ =
        h * (g * c * (a₁ - a₂) - t_y * e) + t_y * (h * e) := by ring
    rw [hsplit]
    exact Submodule.add_mem _ (Ideal.mem_sup_left hmem_v)
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨h * e, rfl⟩))

/-- L2: Localizing `S ⧸ (p_w ⊔ (t_x))` at `p_z` agrees with `A ⧸ (P_w_A ⊔ (x))`,
where `A` is the localization of `S ⧸ p_v` at `p_z`. -/
lemma loc_quot_equiv_atPrime_quot
    {S A : Type*} [CommRing S] [CommRing A]
    {p_v p_w p_z : Ideal S} [p_v.IsPrime] [p_w.IsPrime] [p_z.IsPrime]
    (hvw : p_v ≤ p_w) (hwz : p_w ≤ p_z) {t_x : S} (htx : t_x ∈ p_z)
    [Algebra (S ⧸ p_v) A]
    [(p_z.map (Ideal.Quotient.mk p_v)).IsPrime]
    [IsLocalization.AtPrime A (p_z.map (Ideal.Quotient.mk p_v))]
    [(p_z.map (Ideal.Quotient.mk (p_w ⊔ Ideal.span ({t_x} : Set S)))).IsPrime] :
    Nonempty
      (Localization.AtPrime (p_z.map (Ideal.Quotient.mk (p_w ⊔ Ideal.span ({t_x} : Set S)))) ≃+*
       (A ⧸ (((p_w.map (Ideal.Quotient.mk p_v)).map (algebraMap (S ⧸ p_v) A)) ⊔
         Ideal.span ({algebraMap (S ⧸ p_v) A (Ideal.Quotient.mk p_v t_x)} : Set A)))) := by
  let π_v := Ideal.Quotient.mk p_v
  let P_z := p_z.map π_v
  let P_w := p_w.map π_v
  let x : A := algebraMap (S ⧸ p_v) A (π_v t_x)
  let P_w_A := P_w.map (algebraMap (S ⧸ p_v) A)
  let J := p_w ⊔ Ideal.span ({t_x} : Set S)
  let π_J := Ideal.Quotient.mk J
  let K : Ideal A := P_w_A ⊔ Ideal.span ({x} : Set A)
  let Q := A ⧸ K
  let π_K := Ideal.Quotient.mk K
  let f₀ : S →+* Q := π_K.comp ((algebraMap (S ⧸ p_v) A).comp π_v)
  have hf₀_ker : J ≤ RingHom.ker f₀ := by
    refine sup_le ?_ ?_
    · intro a ha
      change π_K (algebraMap (S ⧸ p_v) A (π_v a)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change π_K x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.subset_span rfl)
  let f : (S ⧸ J) →+* Q := Ideal.Quotient.lift J f₀ hf₀_ker
  have hPzJ_comap : (p_z.map π_J).comap π_J = p_z := by
    rw [Ideal.comap_map_of_surjective π_J Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, J.mk_ker,
      sup_eq_left.mpr (sup_le hwz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htx)))]
  refine ringEquiv_atPrime_of_isLocalization (R := S ⧸ J) (T := Q) (p_z.map π_J) f ?_ ?_ ?_
  · -- map_units
    rintro ⟨q, hq⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hs : s ∉ p_z := fun h => hq (Ideal.mem_map_of_mem π_J h)
    have hspz : π_v s ∉ P_z := by
      intro hmem
      have h1 : s ∈ P_z.comap π_v := hmem
      rw [Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, p_v.mk_ker, sup_eq_left.mpr (hvw.trans hwz)] at h1
      exact hs h1
    exact (IsLocalization.map_units (M := P_z.primeCompl) A ⟨π_v s, hspz⟩).map π_K
  · -- surj
    intro q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨r, ⟨s, hs⟩⟩, hr⟩ := IsLocalization.surj P_z.primeCompl a
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hd_not_z : d ∉ p_z := fun h => hs (Ideal.mem_map_of_mem _ h)
    have hden_not : π_J d ∉ p_z.map π_J := fun h =>
      hd_not_z (by rw [← hPzJ_comap]; exact h)
    refine ⟨⟨π_J c, ⟨π_J d, hden_not⟩⟩, ?_⟩
    change π_K a * π_K (algebraMap (S ⧸ p_v) A (π_v d)) = π_K (algebraMap (S ⧸ p_v) A (π_v c))
    rw [← map_mul, hr]
  · -- exists_of_eq
    intro q₁ q₂ heq
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    have hmemK : algebraMap (S ⧸ p_v) A (π_v (a₁ - a₂)) ∈ K := by
      have : π_K (algebraMap (S ⧸ p_v) A (π_v (a₁ - a₂))) = 0 := by
        change f (π_J (a₁ - a₂)) = 0
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr heq
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    rw [Submodule.mem_sup] at hmemK
    obtain ⟨u, hu, v', hv', huv⟩ := hmemK
    rw [IsLocalization.mem_map_algebraMap_iff P_z.primeCompl A] at hu
    obtain ⟨⟨⟨r₁, hr₁⟩, ⟨s₁, hs₁⟩⟩, hu_eq⟩ := hu
    rw [Ideal.mem_map_iff_of_surjective π_v Ideal.Quotient.mk_surjective] at hr₁
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := hr₁
    obtain ⟨d₁, hd₁_eq⟩ := Ideal.Quotient.mk_surjective s₁
    rw [Ideal.mem_span_singleton] at hv'
    obtain ⟨cA, rfl⟩ := hv'
    obtain ⟨⟨r₂, ⟨s₂, hs₂⟩⟩, hcA⟩ := IsLocalization.surj P_z.primeCompl cA
    obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective r₂
    obtain ⟨d₂, rfl⟩ := Ideal.Quotient.mk_surjective s₂
    have hA0 : algebraMap (S ⧸ p_v) A
        (π_v (d₁ * d₂ * (a₁ - a₂) - d₂ * w₀ - d₁ * (t_x * c₀))) = 0 := by
      rw [map_sub, map_sub, map_sub, map_sub]
      simp only [map_mul]
      have h1 : algebraMap (S ⧸ p_v) A (π_v d₁) * u = algebraMap (S ⧸ p_v) A (π_v w₀) := by
        rw [mul_comm, hd₁_eq, hw₀_eq]; exact hu_eq
      have h2 : algebraMap (S ⧸ p_v) A (π_v d₂) * cA = algebraMap (S ⧸ p_v) A (π_v c₀) := by
        rw [mul_comm]; exact hcA
      rw [← huv]
      have : algebraMap (S ⧸ p_v) A (π_v d₁) * algebraMap (S ⧸ p_v) A (π_v d₂) * (u + x * cA) =
          algebraMap (S ⧸ p_v) A (π_v d₂) * (algebraMap (S ⧸ p_v) A (π_v d₁) * u) +
          algebraMap (S ⧸ p_v) A (π_v d₁) * (x * (algebraMap (S ⧸ p_v) A (π_v d₂) * cA)) := by ring
      rw [this, h1, h2]
      change algebraMap (S ⧸ p_v) A (π_v d₂) * algebraMap (S ⧸ p_v) A (π_v w₀) +
        algebraMap (S ⧸ p_v) A (π_v d₁) * (algebraMap (S ⧸ p_v) A (π_v t_x) * algebraMap (S ⧸ p_v) A (π_v c₀)) -
        algebraMap (S ⧸ p_v) A (π_v d₂) * algebraMap (S ⧸ p_v) A (π_v w₀) -
        algebraMap (S ⧸ p_v) A (π_v d₁) * (algebraMap (S ⧸ p_v) A (π_v t_x) * algebraMap (S ⧸ p_v) A (π_v c₀)) = 0
      ring
    obtain ⟨⟨s₃, hs₃⟩, hmulv⟩ :=
      (IsLocalization.map_eq_zero_iff P_z.primeCompl A _).mp hA0
    obtain ⟨d₃, rfl⟩ := Ideal.Quotient.mk_surjective s₃
    have hmem_v : d₃ * (d₁ * d₂ * (a₁ - a₂) - d₂ * w₀ - d₁ * (t_x * c₀)) ∈ p_v := by
      have : π_v (d₃ * (d₁ * d₂ * (a₁ - a₂) - d₂ * w₀ - d₁ * (t_x * c₀))) = 0 := by
        rw [map_mul]; exact hmulv
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hd₁_not_z : d₁ ∉ p_z := fun h => hs₁ (by rw [← hd₁_eq]; exact Ideal.mem_map_of_mem _ h)
    have hd₂_not_z : d₂ ∉ p_z := fun h => hs₂ (Ideal.mem_map_of_mem _ h)
    have hd₃_not_z : d₃ ∉ p_z := fun h => hs₃ (Ideal.mem_map_of_mem _ h)
    have hden_not_z : d₃ * d₁ * d₂ ∉ p_z := by
      intro h
      rcases ‹p_z.IsPrime›.mem_or_mem h with h1 | h1
      · rcases ‹p_z.IsPrime›.mem_or_mem h1 with h2 | h2
        · exact hd₃_not_z h2
        · exact hd₁_not_z h2
      · exact hd₂_not_z h1
    have hden_not : π_J (d₃ * d₁ * d₂) ∉ p_z.map π_J := fun h =>
      hden_not_z (by rw [← hPzJ_comap]; exact h)
    refine ⟨⟨π_J (d₃ * d₁ * d₂), hden_not⟩, ?_⟩
    change π_J (d₃ * d₁ * d₂) * π_J a₁ = π_J (d₃ * d₁ * d₂) * π_J a₂
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    have hsplit : d₃ * d₁ * d₂ * a₁ - d₃ * d₁ * d₂ * a₂ =
        (d₃ * (d₁ * d₂ * (a₁ - a₂) - d₂ * w₀ - d₁ * (t_x * c₀)) + (d₃ * d₂) * w₀) +
        t_x * (d₃ * d₁ * c₀) := by ring
    rw [hsplit]
    exact Submodule.add_mem _
      (Ideal.mem_sup_left (p_w.add_mem (hvw hmem_v) (p_w.mul_mem_left _ hw₀)))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨d₃ * d₁ * c₀, rfl⟩))

/-! ### 2A.4: Topological Krull dimension strict monotonicity for strict closure inclusion -/

lemma isIrreducible_univ_subtype {Y : Type*} [TopologicalSpace Y] {Z : Set Y}
    (hZ : IsIrreducible Z) : IsIrreducible (Set.univ : Set Z) := by
  refine ⟨⟨⟨hZ.nonempty.some, hZ.nonempty.some_mem⟩, trivial⟩, ?_⟩
  intro U V hU hV ⟨⟨x, hx⟩, _, hxU⟩ ⟨⟨y, hy⟩, _, hyV⟩
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨z, hzZ, hzU', hzV'⟩ := hZ.2 U' V' hU' hV' ⟨x, hx, hxU⟩ ⟨y, hy, hyV⟩
  exact ⟨⟨z, hzZ⟩, trivial, hzU', hzV'⟩

lemma topologicalKrullDim_succ_le_of_ssubset {Y : Type*} [TopologicalSpace Y]
    {Z₁ Z₂ : Set Y} (h1 : IsIrreducible Z₁) (h1c : IsClosed Z₁)
    (h2 : IsIrreducible Z₂) (_h2c : IsClosed Z₂)
    (hss : Z₁ ⊂ Z₂) {k : ℕ}
    (hdim : topologicalKrullDim Z₁ = (k : WithBot ℕ∞)) :
    ((k + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z₂ := by
  have hex : ∃ s : LTSeries (TopologicalSpace.IrreducibleCloseds Z₁), s.length = k := by
    by_contra hno
    push Not at hno
    cases k with
    | zero =>
      let t0 : LTSeries (TopologicalSpace.IrreducibleCloseds Z₁) :=
        RelSeries.singleton _ ⟨Set.univ, isIrreducible_univ_subtype h1, isClosed_univ⟩
      exact hno t0 rfl
    | succ m =>
      have hle_m : topologicalKrullDim Z₁ ≤ (m : WithBot ℕ∞) := by
        rw [topologicalKrullDim, Order.krullDim, iSup_le_iff]
        intro s
        have hsl : (s.length : WithBot ℕ∞) ≤ (m + 1 : ℕ) := by
          rw [← hdim]
          exact le_iSup (fun t : LTSeries (TopologicalSpace.IrreducibleCloseds Z₁) =>
            (t.length : WithBot ℕ∞)) s
        have hnat : s.length ≤ m + 1 := by exact_mod_cast hsl
        have hne_s : s.length ≠ m + 1 := hno s
        have hlem : s.length ≤ m := by omega
        exact_mod_cast hlem
      rw [hdim] at hle_m
      have hcontra : m + 1 ≤ m := by exact_mod_cast hle_m
      omega
  obtain ⟨s, hs⟩ := hex
  let incl : Z₁ → Z₂ := fun x => ⟨x.1, hss.subset x.2⟩
  have hincl_closed : Topology.IsClosedEmbedding incl := by
    refine ⟨⟨?_, fun a b h => Subtype.ext (congrArg (Subtype.val : Z₂ → Y) h)⟩, ?_⟩
    · rw [Topology.isInducing_iff]
      ext U
      simp only [isOpen_induced_iff]
      constructor
      · rintro ⟨V, hV, rfl⟩
        exact ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, rfl⟩
      · rintro ⟨W, hW, rfl⟩
        obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
        exact ⟨V, hV, rfl⟩
    · have hrg : Set.range incl = Subtype.val ⁻¹' Z₁ := by
        ext ⟨x, hx⟩
        simp only [Set.mem_range, Set.mem_preimage, incl]
        exact ⟨fun ⟨⟨y, hy⟩, h⟩ =>
            let hxy : y = x := congrArg (Subtype.val : Z₂ → Y) h
            hxy ▸ hy,
               fun hx1 => ⟨⟨x, hx1⟩, rfl⟩⟩
      rw [hrg]
      exact h1c.preimage continuous_subtype_val
  let mapIC : TopologicalSpace.IrreducibleCloseds Z₁ →o TopologicalSpace.IrreducibleCloseds Z₂ :=
    { toFun := fun C => ⟨incl '' C.carrier, C.isIrreducible.image incl hincl_closed.continuous.continuousOn,
        hincl_closed.isClosedMap _ C.isClosed⟩
      monotone' := fun A B h => Set.image_mono h }
  have hmap_strict : StrictMono mapIC := by
    intro A B hAB
    refine lt_of_le_of_ne (mapIC.monotone hAB.le) fun heq => hAB.ne ?_
    ext x
    have hcar : incl '' A.carrier = incl '' B.carrier := congrArg (·.carrier) heq
    constructor
    · intro hx; exact hAB.le hx
    · intro hx
      have : incl x ∈ incl '' A.carrier := hcar ▸ Set.mem_image_of_mem incl hx
      obtain ⟨y, hy, hyx⟩ := this
      exact (hincl_closed.injective hyx) ▸ hy
  let topZ₂ : TopologicalSpace.IrreducibleCloseds Z₂ :=
    ⟨Set.univ, isIrreducible_univ_subtype h2, isClosed_univ⟩
  let s' : LTSeries (TopologicalSpace.IrreducibleCloseds Z₂) :=
    (s.map mapIC hmap_strict).snoc topZ₂ (by
      refine lt_of_le_of_ne (Set.subset_univ _) fun heq => ?_
      obtain ⟨y, hy2, hy1⟩ := Set.exists_of_ssubset hss
      have hmem : (⟨y, hy2⟩ : Z₂) ∈ (↑(RelSeries.last (s.map mapIC hmap_strict)) : Set Z₂) := by
        rw [heq]
        trivial
      obtain ⟨⟨z, hz⟩, _, hzy⟩ := hmem
      have : z = y := congrArg (Subtype.val : Z₂ → Y) hzy
      exact hy1 (this ▸ hz))
  have hlen : s'.length = k + 1 := by
    change (s.map mapIC hmap_strict).length + 1 = k + 1
    exact congrArg (· + 1) hs
  rw [← hlen]
  exact le_iSup (fun t : LTSeries (TopologicalSpace.IrreducibleCloseds Z₂) =>
    (t.length : WithBot ℕ∞)) s'

end ParshinPart2A

namespace ParshinPart2B

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OMA.S_wp_parshin_s_conjecture OMA.R_wp_parshin_s_conjecture_R2 ParshinPart2A
open scoped AlgebraicGeometry BigOperators TensorProduct

noncomputable section

/-! ### 2B.1: Naturality of `barycentric` and `simplexFace` under `AffineSpace.map` -/

lemma map_appTop_barycentric {S T : Scheme} (g : S ⟶ T) (m : ℕ) (t : Fin (m + 1)) :
    (AffineSpace.map (Fin m) g).appTop (barycentric T m t) = barycentric S m t := by
  refine Fin.cases ?_ (fun j => ?_) t
  · simp [barycentric, map_sub, map_one, map_sum, AffineSpace.map_appTop_coord]
  · simp [barycentric, AffineSpace.map_appTop_coord]

lemma simplexFace_map {S T : Scheme} (g : S ⟶ T) {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1)) :
    simplexFace S e ≫ AffineSpace.map (Fin n) g = AffineSpace.map (Fin m) g ≫ simplexFace T e := by
  classical
  apply AffineSpace.hom_ext
  · simp [simplexFace, AffineSpace.map_over]
  · intro j
    have hc : AffineSpace.coord T j = barycentric T n j.succ := rfl
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply]
    rw [AffineSpace.map_appTop_coord, hc]
    have h1 : (simplexFace S e).appTop (barycentric S n j.succ) =
        ∑ i, if e i = j.succ then barycentric S m i else 0 := face_barycentric S e j.succ
    have h2 : (simplexFace T e).appTop (barycentric T n j.succ) =
        ∑ i, if e i = j.succ then barycentric T m i else 0 := face_barycentric T e j.succ
    change (simplexFace S e).appTop (barycentric S n j.succ) =
      (AffineSpace.map (Fin m) g).appTop ((simplexFace T e).appTop (barycentric T n j.succ))
    rw [h1, h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact (map_appTop_barycentric g m i).symm
    · exact (map_zero _).symm

/-! ### 2B.2: Affine open `U_m = (Simplex X m ↘ X) ⁻¹ᵁ U₀` and face ring hom surjectivity & kernel -/

def simplexOpen {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) : (Simplex X m).affineOpens :=
  ⟨(Simplex X m ↘ X) ⁻¹ᵁ U₀.1, U₀.2.preimage (Simplex X m ↘ X)⟩

lemma simplexFace_preimage_open {X : Scheme} (U₀ : X.affineOpens)
    {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1)) :
    (simplexOpen U₀ m).1 = (simplexFace X e) ⁻¹ᵁ (simplexOpen U₀ n).1 := by
  have h : simplexFace X e ≫ (Simplex X n ↘ X) = (Simplex X m ↘ X) :=
    AffineSpace.homOfVector_over _ _
  change (Simplex X m ↘ X) ⁻¹ᵁ U₀.1 = (simplexFace X e) ⁻¹ᵁ ((Simplex X n ↘ X) ⁻¹ᵁ U₀.1)
  rw [← Scheme.Hom.comp_preimage, h]

def baryU {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) (t : Fin (m + 1)) :
    Γ(Simplex X m, (simplexOpen U₀ m).1) :=
  (Simplex X m).presheaf.map (homOfLE le_top).op (barycentric X m t)

def faceApp {X : Scheme} (U₀ : X.affineOpens) {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1)) :
    Γ(Simplex X n, (simplexOpen U₀ n).1) ⟶ Γ(Simplex X m, (simplexOpen U₀ m).1) :=
  (simplexFace X e).appLE (simplexOpen U₀ n).1 (simplexOpen U₀ m).1
    (simplexFace_preimage_open U₀ e).le

lemma faceApp_baryU {X : Scheme} (U₀ : X.affineOpens) {m n : ℕ}
    (e : Fin (m + 1) ↪ Fin (n + 1)) (t : Fin (n + 1)) :
    faceApp U₀ e (baryU U₀ n t) =
      ∑ i : Fin (m + 1), if e i = t then baryU U₀ m i else 0 := by
  unfold faceApp baryU
  have hnat : ((Simplex X n).presheaf.map (homOfLE le_top).op ≫
      (simplexFace X e).appLE (simplexOpen U₀ n).1 (simplexOpen U₀ m).1
        (simplexFace_preimage_open U₀ e).le) =
      (simplexFace X e).appTop ≫ (Simplex X m).presheaf.map (homOfLE le_top).op := by
    rw [Scheme.Hom.appLE, (simplexFace X e).naturality_assoc (homOfLE le_top).op,
      ← Functor.map_comp]
    rfl
  have := ConcreteCategory.congr_hom hnat (barycentric X n t)
  simp only [CommRingCat.comp_apply] at this
  rw [this, face_barycentric, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · exact map_zero _


lemma isOpenImmersion_affineSpaceMap_ι {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) :
    IsOpenImmersion (AffineSpace.map (Fin m) U₀.1.ι) :=
  MorphismProperty.of_isPullback (@AffineSpace.isPullback_map (Fin m) _ _ U₀.1.ι).flip inferInstance

lemma opensRange_affineSpaceMap_ι {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) :
    have : IsOpenImmersion (AffineSpace.map (Fin m) U₀.1.ι) :=
      isOpenImmersion_affineSpaceMap_ι U₀ m
    (AffineSpace.map (Fin m) U₀.1.ι).opensRange = (simplexOpen U₀ m).1 := by
  have : IsOpenImmersion (AffineSpace.map (Fin m) U₀.1.ι) :=
    isOpenImmersion_affineSpaceMap_ι U₀ m
  ext x
  change x ∈ Set.range (AffineSpace.map (Fin m) U₀.1.ι) ↔ (Simplex X m ↘ X) x ∈ U₀.1
  have hpb := @AffineSpace.isPullback_map (Fin m) _ _ U₀.1.ι
  have hfac : hpb.isoPullback.hom ≫ pullback.fst (𝔸(Fin m; X) ↘ X) U₀.1.ι =
      AffineSpace.map (Fin m) U₀.1.ι := hpb.isoPullback_hom_fst
  have hsurj : Function.Surjective hpb.isoPullback.hom := fun y =>
    ⟨hpb.isoPullback.inv y, by
      change (hpb.isoPullback.inv ≫ hpb.isoPullback.hom) y = y
      rw [Iso.inv_hom_id]
      rfl⟩
  rw [← hfac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hsurj, Set.image_univ]
  have hr : Set.range (pullback.fst (𝔸(Fin m; X) ↘ X) U₀.1.ι) =
      (𝔸(Fin m; X) ↘ X) ⁻¹' Set.range U₀.1.ι := Scheme.Pullback.range_fst _ _
  rw [hr]
  simp [Scheme.Opens.range_ι]

def simplexOpenIso1 {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) :
    Γ(Simplex X m, (simplexOpen U₀ m).1) ≅ Γ(Simplex U₀.1 m, ⊤) := by
  have : IsOpenImmersion (AffineSpace.map (Fin m) U₀.1.ι) :=
    isOpenImmersion_affineSpaceMap_ι U₀ m
  have hrg := opensRange_affineSpaceMap_ι U₀ m
  have hpre : (AffineSpace.map (Fin m) U₀.1.ι) ⁻¹ᵁ (simplexOpen U₀ m).1 = ⊤ := by
    rw [← hrg, Scheme.Hom.preimage_opensRange]
  have : IsIso ((AffineSpace.map (Fin m) U₀.1.ι).app (simplexOpen U₀ m).1) :=
    Scheme.Hom.isIso_app _ _ hrg.ge
  exact asIso ((AffineSpace.map (Fin m) U₀.1.ι).app (simplexOpen U₀ m).1) ≪≫
    (Simplex U₀.1 m).presheaf.mapIso (eqToIso hpre.symm).op

def simplexOpenIso2 {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) :
    Γ(Simplex U₀.1 m, ⊤) ≅ .of (MvPolynomial (Fin m) Γ(U₀.1, ⊤)) := by
  have : IsAffine U₀.1.toScheme := U₀.2
  exact (Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine (Fin m) U₀.1.toScheme).op).symm ≪≫
    Scheme.ΓSpecIso (.of (MvPolynomial (Fin m) Γ(U₀.1, ⊤)))

def simplexOpenRingIso {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) :
    Γ(Simplex X m, (simplexOpen U₀ m).1) ≅
      .of (MvPolynomial (Fin m) Γ(U₀.1, ⊤)) :=
  simplexOpenIso1 U₀ m ≪≫ simplexOpenIso2 U₀ m

lemma simplexOpenIso1_faceApp {X : Scheme} (U₀ : X.affineOpens) {m n : ℕ}
    (e : Fin (m + 1) ↪ Fin (n + 1)) :
    (simplexOpenIso1 U₀ n).inv ≫ faceApp U₀ e ≫ (simplexOpenIso1 U₀ m).hom =
      (simplexFace U₀.1.toScheme e).appTop := by
  have : IsOpenImmersion (AffineSpace.map (Fin n) U₀.1.ι) :=
    isOpenImmersion_affineSpaceMap_ι U₀ n
  have : IsOpenImmersion (AffineSpace.map (Fin m) U₀.1.ι) :=
    isOpenImmersion_affineSpaceMap_ι U₀ m
  rw [Iso.inv_comp_eq]
  have hrg_n := opensRange_affineSpaceMap_ι U₀ n
  have hrg_m := opensRange_affineSpaceMap_ι U₀ m
  have hpre_n : (AffineSpace.map (Fin n) U₀.1.ι) ⁻¹ᵁ (simplexOpen U₀ n).1 = ⊤ := by
    rw [← hrg_n, Scheme.Hom.preimage_opensRange]
  have hpre_m : (AffineSpace.map (Fin m) U₀.1.ι) ⁻¹ᵁ (simplexOpen U₀ m).1 = ⊤ := by
    rw [← hrg_m, Scheme.Hom.preimage_opensRange]
  have h1 : faceApp U₀ e ≫ (simplexOpenIso1 U₀ m).hom =
      (AffineSpace.map (Fin m) U₀.1.ι ≫ simplexFace X e).appLE (simplexOpen U₀ n).1 ⊤ (by
        rw [Scheme.Hom.comp_preimage, ← simplexFace_preimage_open, hpre_m]) := by
    unfold faceApp simplexOpenIso1
    simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
  have h2 : (simplexOpenIso1 U₀ n).hom ≫ (simplexFace U₀.1.toScheme e).appTop =
      (simplexFace U₀.1.toScheme e ≫ AffineSpace.map (Fin n) U₀.1.ι).appLE (simplexOpen U₀ n).1 ⊤ (by
        rw [Scheme.Hom.comp_preimage, hpre_n]; simp) := by
    unfold simplexOpenIso1
    simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
    have hmap : (Simplex U₀.1 n).presheaf.map (eqToIso hpre_n.symm).op.hom ≫
        (simplexFace U₀.1.toScheme e).appTop =
        (simplexFace U₀.1.toScheme e).appLE ((AffineSpace.map (Fin n) U₀.1.ι) ⁻¹ᵁ (simplexOpen U₀ n).1)
          ⊤ (by rw [hpre_n]; simp) := by
      rw [Scheme.Hom.appLE]
      have hnat := (simplexFace U₀.1.toScheme e).naturality (eqToIso hpre_n.symm).op.hom
      change (Simplex U₀.1 n).presheaf.map (eqToIso hpre_n.symm).op.hom ≫
        (simplexFace U₀.1.toScheme e).app ⊤ = _
      rw [hnat]
      rfl
    rw [hmap, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  rw [h1, h2]
  congr 1
  exact (simplexFace_map U₀.1.ι e).symm

lemma simplexOpenRingIso_hom_baryU {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) (t : Fin (m + 1)) :
    (simplexOpenRingIso U₀ m).hom (baryU U₀ m t) = baryPoly Γ(U₀.1, ⊤) m t := by
  have : IsOpenImmersion (AffineSpace.map (Fin m) U₀.1.ι) :=
    isOpenImmersion_affineSpaceMap_ι U₀ m
  have : IsAffine U₀.1.toScheme := U₀.2
  have hrg := opensRange_affineSpaceMap_ι U₀ m
  have hpre : (AffineSpace.map (Fin m) U₀.1.ι) ⁻¹ᵁ (simplexOpen U₀ m).1 = ⊤ := by
    rw [← hrg, Scheme.Hom.preimage_opensRange]
  have hstep1 :
      ((Simplex X m).presheaf.map (homOfLE le_top).op ≫ (simplexOpenIso1 U₀ m).hom) =
      (AffineSpace.map (Fin m) U₀.1.ι).appTop := by
    unfold simplexOpenIso1
    simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
    rw [(AffineSpace.map (Fin m) U₀.1.ι).naturality_assoc (homOfLE le_top).op,
      ← Functor.map_comp]
    have hmap_id :
        (Simplex U₀.1 m).presheaf.map
          ((eqToIso hpre.symm).hom ≫ (Opens.map (AffineSpace.map (Fin m) U₀.1.ι).base).map
            (homOfLE (le_top : (simplexOpen U₀ m).1 ≤ ⊤))).op =
        𝟙 Γ(Simplex U₀.1 m, ⊤) := by
      have : ((eqToIso hpre.symm).hom ≫ (Opens.map (AffineSpace.map (Fin m) U₀.1.ι).base).map
          (homOfLE (le_top : (simplexOpen U₀ m).1 ≤ ⊤))).op = 𝟙 (Opposite.op ⊤) :=
        Subsingleton.elim _ _
      exact (congrArg (Simplex U₀.1 m).presheaf.map this).trans
        ((Simplex U₀.1 m).presheaf.map_id _)
    exact (congrArg _ hmap_id).trans (Category.comp_id _)
  have h1 : (simplexOpenIso1 U₀ m).hom (baryU U₀ m t) = barycentric U₀.1.toScheme m t := by
    have := ConcreteCategory.congr_hom hstep1 (barycentric X m t)
    simp only [CommRingCat.comp_apply] at this
    exact this.trans (map_appTop_barycentric U₀.1.ι m t)
  change (simplexOpenIso2 U₀ m).hom ((simplexOpenIso1 U₀ m).hom (baryU U₀ m t)) =
    baryPoly Γ(U₀.1, ⊤) m t
  rw [h1]
  let P := CommRingCat.of (MvPolynomial (Fin m) Γ(U₀.1, ⊤))
  change (Scheme.ΓSpecIso P).hom
    ((AffineSpace.isoOfIsAffine (Fin m) U₀.1.toScheme).inv.appTop (barycentric U₀.1.toScheme m t)) =
    baryPoly Γ(U₀.1, ⊤) m t
  refine Fin.cases ?_ (fun j => ?_) t
  · simp only [barycentric, baryPoly, Fin.cases_zero, map_sub, map_one, map_sum,
      AffineSpace.isoOfIsAffine_inv_appTop_coord]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((Scheme.ΓSpecIso P).inv ≫ (Scheme.ΓSpecIso P).hom) (MvPolynomial.X j) = MvPolynomial.X j
    rw [Iso.inv_hom_id]
    rfl
  · simp only [barycentric, baryPoly, Fin.cases_succ, AffineSpace.isoOfIsAffine_inv_appTop_coord]
    change ((Scheme.ΓSpecIso P).inv ≫ (Scheme.ΓSpecIso P).hom) (MvPolynomial.X j) = MvPolynomial.X j
    rw [Iso.inv_hom_id]
    rfl

lemma simplexOpenRingIso_faceApp {X : Scheme} (U₀ : X.affineOpens) {m : ℕ} (k : Fin (m + 2)) :
    (simplexOpenRingIso U₀ (m + 1)).inv ≫ faceApp U₀ k.succAboveEmb ≫
      (simplexOpenRingIso U₀ m).hom =
    CommRingCat.ofHom (facePolyHom Γ(U₀.1, ⊤) k) := by
  have : IsAffine U₀.1.toScheme := U₀.2
  have hred : (simplexOpenRingIso U₀ (m + 1)).inv ≫ faceApp U₀ k.succAboveEmb ≫
      (simplexOpenRingIso U₀ m).hom =
      (simplexOpenIso2 U₀ (m + 1)).inv ≫ (simplexFace U₀.1.toScheme k.succAboveEmb).appTop ≫
      (simplexOpenIso2 U₀ m).hom := by
    unfold simplexOpenRingIso
    simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
    congr 1
    simp only [← Category.assoc]
    rw [Category.assoc (simplexOpenIso1 U₀ (m + 1)).inv, simplexOpenIso1_faceApp]
  rw [hred]
  ext1
  apply MvPolynomial.ringHom_ext
  · intro c
    have hinv_C : ∀ r : ℕ, (simplexOpenIso2 U₀ r).inv (MvPolynomial.C c) =
        (Simplex U₀.1.toScheme r ↘ U₀.1.toScheme).appTop c := by
      intro r
      unfold simplexOpenIso2
      change ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin r) Γ(U₀.1, ⊤)))).inv ≫
        (AffineSpace.isoOfIsAffine (Fin r) U₀.1.toScheme).hom.appTop) (MvPolynomial.C c) = _
      rw [AffineSpace.isoOfIsAffine_hom_appTop, Iso.inv_hom_id_assoc]
      simp
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      facePolyHom, MvPolynomial.eval₂Hom_C]
    change (simplexOpenIso2 U₀ m).hom ((simplexFace U₀.1.toScheme k.succAboveEmb).appTop
      ((simplexOpenIso2 U₀ (m + 1)).inv (MvPolynomial.C c))) = MvPolynomial.C c
    rw [hinv_C (m + 1)]
    have hover : (Simplex U₀.1.toScheme (m + 1) ↘ U₀.1.toScheme).appTop ≫
        (simplexFace U₀.1.toScheme k.succAboveEmb).appTop =
        (Simplex U₀.1.toScheme m ↘ U₀.1.toScheme).appTop := by
      rw [← Scheme.Hom.comp_appTop]
      unfold simplexFace
      rw [AffineSpace.homOfVector_over]
    have hstep := ConcreteCategory.congr_hom hover c
    simp only [CommRingCat.comp_apply] at hstep
    rw [hstep, ← hinv_C m]
    change ((simplexOpenIso2 U₀ m).inv ≫ (simplexOpenIso2 U₀ m).hom) (MvPolynomial.C c) = _
    rw [Iso.inv_hom_id]
    rfl
  · intro j
    rw [← hred]
    have hX : (simplexOpenRingIso U₀ (m + 1)).inv (MvPolynomial.X j) =
        baryU U₀ (m + 1) j.succ := by
      apply ((ConcreteCategory.isIso_iff_bijective (simplexOpenRingIso U₀ (m + 1)).hom).mp inferInstance).1
      rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply,
        simplexOpenRingIso_hom_baryU]
      rfl
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply]
    change (simplexOpenRingIso U₀ m).hom (faceApp U₀ k.succAboveEmb
      ((simplexOpenRingIso U₀ (m + 1)).inv (MvPolynomial.X j))) = facePolyHom Γ(U₀.1, ⊤) k (MvPolynomial.X j)
    rw [hX, faceApp_baryU, map_sum]
    classical
    unfold facePolyHom
    rw [MvPolynomial.eval₂Hom_X']
    simp only [Fin.succAboveEmb_apply]
    by_cases h : ∃ i : Fin (m + 1), k.succAbove i = j.succ
    · rw [dif_pos h, Finset.sum_eq_single (Classical.choose h)]
      · rw [if_pos (Classical.choose_spec h), simplexOpenRingIso_hom_baryU]
      · intro i _ hi
        rw [if_neg (fun he => hi (k.succAbove_right_injective (he.trans (Classical.choose_spec h).symm))),
          map_zero]
      · simp
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (fun he => h ⟨i, he⟩), map_zero]

/-! ### 2B.3: Ideal of `closureIdeal v` on an affine open `U` containing `v` -/

lemma preimage_closure_singleton_fromSpec {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {v : Y} (p_v : Spec Γ(Y, U)) (hp_v : hU.fromSpec p_v = v) :
    hU.fromSpec ⁻¹' closure ({v} : Set Y) = closure ({p_v} : Set (Spec Γ(Y, U))) := by
  have hopen : Topology.IsOpenEmbedding hU.fromSpec := hU.fromSpec.isOpenEmbedding
  rw [hopen.isOpenMap.preimage_closure_eq_closure_preimage hopen.continuous]
  congr 1
  ext q
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h => hopen.injective (h.trans hp_v.symm), fun h => h ▸ hp_v⟩

lemma ideal_closureIdeal_of_mem {Y : Scheme} {U : Y.affineOpens} {v : Y} (hv : v ∈ U.1) :
    let hU : IsAffineOpen U.1 := U.2
    ∃ p_v : Spec Γ(Y, U.1),
      hU.fromSpec p_v = v ∧ (closureIdeal v).ideal U = p_v.asIdeal := by
  intro hU
  have hv_rg : v ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  obtain ⟨p_v, hp_v⟩ := hv_rg
  refine ⟨p_v, hp_v, ?_⟩
  have hpre := preimage_closure_singleton_fromSpec hU p_v hp_v
  exact (congrArg PrimeSpectrum.vanishingIdeal hpre).trans
    ((PrimeSpectrum.vanishingIdeal_closure _).trans (PrimeSpectrum.vanishingIdeal_singleton p_v))

/-! ### 2B.4: Stalk of `faceIntersection k.succAboveEmb v` at `y` over `w ∈ simplexOpen U₀ m` -/

lemma tensor_quot_equiv_quot_sup {S S' : Type*} [CommRing S] [CommRing S']
    (I_v : Ideal S) (φ : S →+* S') (hφ : Function.Surjective φ) :
    let _ : Algebra S S' := φ.toAlgebra
    ∃ e : ((S ⧸ I_v) ⊗[S] S') ≃+* (S ⧸ (I_v ⊔ RingHom.ker φ)),
      ∀ s : S, e (1 ⊗ₜ[S] φ s) = Ideal.Quotient.mk (I_v ⊔ RingHom.ker φ) s := by
  let _ : Algebra S S' := φ.toAlgebra
  let e1 : ((S ⧸ I_v) ⊗[S] S') ≃+* (S' ⧸ I_v.map φ) :=
    (Algebra.TensorProduct.comm S (S ⧸ I_v) S').toRingEquiv.trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S' I_v).symm.toRingEquiv
  let ψ : S →+* (S' ⧸ I_v.map φ) := (Ideal.Quotient.mk (I_v.map φ)).comp φ
  have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hφ
  have hψ_ker : RingHom.ker ψ = I_v ⊔ RingHom.ker φ := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot,
      (I_v.map φ).mk_ker, Ideal.comap_map_of_surjective φ hφ, ← RingHom.ker_eq_comap_bot]
  let e2 : (S' ⧸ I_v.map φ) ≃+* (S ⧸ (I_v ⊔ RingHom.ker φ)) :=
    (RingHom.quotientKerEquivOfSurjective hψ_surj).symm.trans
      (Ideal.quotEquivOfEq hψ_ker)
  refine ⟨e1.trans e2, fun s => ?_⟩
  have h1 : e1 (1 ⊗ₜ[S] φ s) = Ideal.Quotient.mk (I_v.map φ) (φ s) := by
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S' I_v).symm (φ s ⊗ₜ[S] 1) =
      Ideal.Quotient.mk (I_v.map φ) (φ s)
    apply (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S' I_v).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  change e2 (e1 (1 ⊗ₜ[S] φ s)) = Ideal.Quotient.mk (I_v ⊔ RingHom.ker φ) s
  rw [h1]
  have h2 : (RingHom.quotientKerEquivOfSurjective hψ_surj).symm (ψ s) =
      Ideal.Quotient.mk (RingHom.ker ψ) s := by
    apply (RingHom.quotientKerEquivOfSurjective hψ_surj).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  change (Ideal.quotEquivOfEq hψ_ker)
    ((RingHom.quotientKerEquivOfSurjective hψ_surj).symm (ψ s)) = _
  rw [h2]
  rfl

lemma faceIntersection_stalk_equiv
    {X : Scheme} (U₀ : X.affineOpens) {m : ℕ} (k : Fin (m + 2))
    {v : Simplex X (m + 1)} {w : Simplex X m}
    (hvU : v ∈ (simplexOpen U₀ (m + 1)).1)
    {y : faceIntersection k.succAboveEmb v}
    (hy : pullback.snd (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb) y = w)
    (hsurj : Function.Surjective (faceApp U₀ k.succAboveEmb).hom)
    (hker : RingHom.ker (faceApp U₀ k.succAboveEmb).hom =
      Ideal.span ({baryU U₀ (m + 1) k} : Set _))
    (p_v : Spec Γ(Simplex X (m + 1), (simplexOpen U₀ (m + 1)).1))
    (hp_v : (simplexOpen U₀ (m + 1)).2.fromSpec p_v = v)
    (q_w : Spec Γ(Simplex X m, (simplexOpen U₀ m).1))
    (hq_w : (simplexOpen U₀ m).2.fromSpec q_w = w) :
    let S := Γ(Simplex X (m + 1), (simplexOpen U₀ (m + 1)).1)
    let φ := (faceApp U₀ k.succAboveEmb).hom
    let p_w : Ideal S := q_w.asIdeal.comap φ
    let I : Ideal S := p_v.asIdeal ⊔ Ideal.span ({baryU U₀ (m + 1) k} : Set S)
    I ≤ p_w ∧
    (∀ [(p_w.map (Ideal.Quotient.mk I)).IsPrime],
      Nonempty (((faceIntersection k.succAboveEmb v).presheaf.stalk y) ≃+*
        Localization.AtPrime (p_w.map (Ideal.Quotient.mk I)))) := by
  intro S φ p_w I
  let S' := Γ(Simplex X m, (simplexOpen U₀ m).1)
  let Un := simplexOpen U₀ (m + 1)
  let Um := simplexOpen U₀ m
  let hUn : IsAffineOpen Un.1 := Un.2
  let hUm : IsAffineOpen Um.1 := Um.2
  have hIv : (closureIdeal v).ideal Un = p_v.asIdeal := by
    obtain ⟨p_v', hp_v', hid⟩ := ideal_closureIdeal_of_mem hvU
    have heq : p_v' = p_v := hUn.fromSpec.isOpenEmbedding.injective (hp_v'.trans hp_v.symm)
    rw [hid, heq]
  have hsq2 : Spec.map (faceApp U₀ k.succAboveEmb) ≫ hUn.fromSpec =
      hUm.fromSpec ≫ simplexFace X k.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec (simplexFace X k.succAboveEmb) hUn hUm
      (simplexFace_preimage_open U₀ k.succAboveEmb).le
  have hI_le : I ≤ p_w := by
    refine sup_le ?_ ?_
    · have hfw : simplexFace X k.succAboveEmb w =
          hUn.fromSpec (Spec.map (faceApp U₀ k.succAboveEmb) q_w) := by
        rw [← hq_w]
        have := congrArg (fun f : Spec S' ⟶ Simplex X (m + 1) => f q_w) hsq2.symm
        simpa [Scheme.Hom.comp_apply] using this
      have hcl : simplexFace X k.succAboveEmb w ∈ closure ({v} : Set (Simplex X (m + 1))) := by
        rw [← hy]
        have hcond := congrArg (fun f : faceIntersection k.succAboveEmb v ⟶ Simplex X (m + 1) => f y)
          (pullback.condition (f := (closureIdeal v).subschemeι) (g := simplexFace X k.succAboveEmb))
        have hpt : (simplexFace X k.succAboveEmb)
            ((pullback.snd (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb)) y) =
            (closureIdeal v).subschemeι
            ((pullback.fst (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb)) y) :=
          hcond.symm
        rw [hpt]
        have hmem : (closureIdeal v).subschemeι
            ((pullback.fst (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb)) y) ∈
            Set.range (closureIdeal v).subschemeι := ⟨_, rfl⟩
        rwa [Scheme.IdealSheafData.range_subschemeι] at hmem
      rw [hfw] at hcl
      have hpre := preimage_closure_singleton_fromSpec hUn p_v hp_v
      let p_v' : PrimeSpectrum S := p_v
      let q_w' : PrimeSpectrum S := Spec.map (faceApp U₀ k.succAboveEmb) q_w
      have hmem_pre : q_w' ∈ closure ({p_v'} : Set (PrimeSpectrum S)) := by
        change Spec.map (faceApp U₀ k.succAboveEmb) q_w ∈ closure ({p_v} : Set (Spec S))
        rw [← hpre]; exact hcl
      rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        PrimeSpectrum.vanishingIdeal_singleton] at hmem_pre
      exact hmem_pre
    · rw [← hker]
      intro a ha
      change φ a ∈ q_w.asIdeal
      rw [show φ a = 0 from ha]
      exact q_w.asIdeal.zero_mem
  refine ⟨hI_le, fun {hP} => ?_⟩
  let I_v := (closureIdeal v).ideal Un
  let _ : Algebra S S' := φ.toAlgebra
  have hsq1 : Spec.map (CommRingCat.ofHom (algebraMap S (S ⧸ I_v))) ≫ hUn.fromSpec =
      (closureIdeal v).subschemeCover.f Un ≫ (closureIdeal v).subschemeι := by
    rw [Scheme.IdealSheafData.subschemeCover_map_subschemeι, Scheme.IdealSheafData.glueDataObjι_ι]
  let ι_pb : pullback (Spec.map (CommRingCat.ofHom (algebraMap S (S ⧸ I_v))))
      (Spec.map (CommRingCat.ofHom (algebraMap S S'))) ⟶
      pullback (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb) :=
    pullback.map _ _ _ _
      ((closureIdeal v).subschemeCover.f Un) hUm.fromSpec hUn.fromSpec hsq1 hsq2
  have hι_open : IsOpenImmersion ι_pb :=
    @Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _ _ _ _ _ hsq1 hsq2
      ((closureIdeal v).subschemeCover.map_prop Un) inferInstance inferInstance
  obtain ⟨e0, he0⟩ := tensor_quot_equiv_quot_sup I_v φ hsurj
  have hI_eq : I_v ⊔ RingHom.ker φ = I := by
    change (closureIdeal v).ideal Un ⊔ RingHom.ker φ = I
    rw [hIv, hker]
  let e_ring : ((S ⧸ I_v) ⊗[S] S') ≃+* (S ⧸ I) := e0.trans (Ideal.quotEquivOfEq hI_eq)
  have he_ring : ∀ s : S, e_ring (1 ⊗ₜ[S] φ s) = Ideal.Quotient.mk I s := fun s => by
    change (Ideal.quotEquivOfEq hI_eq) (e0 (1 ⊗ₜ[S] φ s)) = Ideal.Quotient.mk I s
    rw [he0 s]
    rfl
  let e_iso : Spec (.of (S ⧸ I)) ≅ Spec (.of ((S ⧸ I_v) ⊗[S] S')) :=
    Scheme.Spec.mapIso (e_ring.toCommRingCatIso).op
  let β : Spec (.of (S ⧸ I)) ⟶
      pullback (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb) :=
    e_iso.hom ≫ (pullbackSpecIso S (S ⧸ I_v) S').inv ≫ ι_pb
  have hβ_open : IsOpenImmersion β := inferInstance
  let P_w : Spec (.of (S ⧸ I)) := ⟨p_w.map (Ideal.Quotient.mk I), hP⟩
  let inclR : S' →+* (S ⧸ I) :=
    e_ring.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ I_v) (B := S')).toRingHom
  have hβ_snd : β ≫ pullback.snd (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb) =
      Spec.map (CommRingCat.ofHom inclR) ≫ hUm.fromSpec := by
    unfold β
    simp only [Category.assoc]
    have hι_snd : ι_pb ≫ pullback.snd (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb) =
        pullback.snd _ _ ≫ hUm.fromSpec := pullback.lift_snd _ _ _
    rw [hι_snd, pullbackSpecIso_inv_snd_assoc]
    change Spec.map (CommRingCat.ofHom e_ring.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := S) (A := S ⧸ I_v) (B := S')).toRingHom) ≫
      hUm.fromSpec = _
    rw [← Spec.map_comp_assoc]
    rfl
  have hcomap_eq : Spec.map (CommRingCat.ofHom inclR) P_w = q_w := by
    apply PrimeSpectrum.ext
    ext b
    obtain ⟨s, rfl⟩ := hsurj b
    change e_ring (1 ⊗ₜ[S] φ s) ∈ p_w.map (Ideal.Quotient.mk I) ↔ φ s ∈ q_w.asIdeal
    rw [he_ring s]
    have hcm : (p_w.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p_w := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, I.mk_ker, sup_eq_left.mpr hI_le]
    exact ⟨fun h => by
      have : s ∈ p_w := by rw [← hcm]; exact h
      exact this,
      fun h => Ideal.mem_map_of_mem _ h⟩
  have hβ_Pw : β P_w = y := by
    have hsnd_closed : IsClosedImmersion
        (pullback.snd (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb)) := inferInstance
    apply hsnd_closed.isClosedEmbedding.injective
    rw [hy]
    have h1 := congrArg (fun f : Spec (.of (S ⧸ I)) ⟶ Simplex X m => f P_w) hβ_snd
    change (pullback.snd (closureIdeal v).subschemeι (simplexFace X k.succAboveEmb)) (β P_w) =
      hUm.fromSpec (Spec.map (CommRingCat.ofHom inclR) P_w) at h1
    rw [h1, hcomap_eq, hq_w]
  have hβ_iso : IsIso (β.stalkMap P_w) := (IsOpenImmersion.iff_isIso_stalkMap.mp hβ_open).2 P_w
  let e_stalk : (faceIntersection k.succAboveEmb v).presheaf.stalk (β P_w) ≅
      .of (Localization.AtPrime P_w.asIdeal) :=
    @asIso _ _ _ _ (β.stalkMap P_w) hβ_iso ≪≫ Spec.stalkIso (.of (S ⧸ I)) P_w
  have h_eq_stalk : Nonempty (((faceIntersection k.succAboveEmb v).presheaf.stalk (β P_w)) ≃+*
      Localization.AtPrime P_w.asIdeal) := ⟨e_stalk.commRingCatIsoToRingEquiv⟩
  rwa [hβ_Pw] at h_eq_stalk

end

end ParshinPart2B

/-! ### Part 3: Final assembly of `wp-parshin-s-conjecture.R2.H1` -/

namespace ParshinPart3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OMA.S_wp_parshin_s_conjecture OMA.R_wp_parshin_s_conjecture_R2
open ParshinPart1 ParshinPart2A ParshinPart2B
open scoped AlgebraicGeometry BigOperators TensorProduct

noncomputable section

lemma simplexIsAffineOpen {X : Scheme} (U₀ : X.affineOpens) (m : ℕ) :
    IsAffineOpen (simplexOpen U₀ m).1 :=
  (simplexOpen U₀ m).2

lemma faceMultiplicity_eq_of_cond {X : Scheme} {m n : ℕ} {r : ℤ}
    {e : Fin (m + 1) ↪ Fin (n + 1)} {v : Simplex X n} {w : Simplex X m}
    (h : DimensionIs (closureIdeal w).subscheme (r + m) ∧
      ∃ y : faceIntersection e v,
        pullback.snd (closureIdeal v).subschemeι (simplexFace X e) y = w) :
    faceMultiplicity r e v w =
      (Module.length ((faceIntersection e v).presheaf.stalk (Classical.choose h.2))
        ((faceIntersection e v).presheaf.stalk (Classical.choose h.2))).toNat := by
  unfold faceMultiplicity
  exact dif_pos h

lemma fromSpec_mem {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U) (p : Spec Γ(Y, U)) :
    hU.fromSpec p ∈ U :=
  (Set.ext_iff.mp hU.range_fromSpec (hU.fromSpec p)).mp ⟨p, rfl⟩

lemma length_loc_atPrime_congr {R : Type*} [CommRing R] {P Q : Ideal R}
    [P.IsPrime] [Q.IsPrime] (h : P = Q) :
    Module.length (Localization.AtPrime P) (Localization.AtPrime P) =
    Module.length (Localization.AtPrime Q) (Localization.AtPrime Q) := by
  subst h; rfl

lemma length_loc_atPrime_quot_congr {R : Type*} [CommRing R] {I J : Ideal R} (h : I = J)
    (p : Ideal R)
    [(p.map (Ideal.Quotient.mk I)).IsPrime] [(p.map (Ideal.Quotient.mk J)).IsPrime] :
    Module.length (Localization.AtPrime (p.map (Ideal.Quotient.mk I)))
      (Localization.AtPrime (p.map (Ideal.Quotient.mk I))) =
    Module.length (Localization.AtPrime (p.map (Ideal.Quotient.mk J)))
      (Localization.AtPrime (p.map (Ideal.Quotient.mk J))) := by
  subst h; rfl

lemma length_quot_congr {R : Type*} [CommRing R] {I J : Ideal R} (h : I = J) :
    Module.length (R ⧸ I) (R ⧸ I) = Module.length (R ⧸ J) (R ⧸ J) := by
  subst h; rfl

lemma faceApp_surj_and_ker {X : Scheme} (U₀ : X.affineOpens) {m : ℕ} (k : Fin (m + 2)) :
    Function.Surjective (faceApp U₀ k.succAboveEmb).hom ∧
      RingHom.ker (faceApp U₀ k.succAboveEmb).hom =
        Ideal.span ({baryU U₀ (m + 1) k} : Set _) := by
  have hcomm := simplexOpenRingIso_faceApp U₀ k
  let e1 := (simplexOpenRingIso U₀ (m + 1)).commRingCatIsoToRingEquiv
  let e2 := (simplexOpenRingIso U₀ m).commRingCatIsoToRingEquiv
  have hfac : ∀ s, e2 ((faceApp U₀ k.succAboveEmb).hom s) =
      facePolyHom Γ(U₀.1, ⊤) k (e1 s) := by
    intro s
    have h := ConcreteCategory.congr_hom hcomm (e1 s)
    change e2 ((faceApp U₀ k.succAboveEmb).hom ((simplexOpenRingIso U₀ (m + 1)).inv (e1 s))) =
      facePolyHom Γ(U₀.1, ⊤) k (e1 s) at h
    have he1 : (simplexOpenRingIso U₀ (m + 1)).inv (e1 s) = s := by
      change ((simplexOpenRingIso U₀ (m + 1)).hom ≫ (simplexOpenRingIso U₀ (m + 1)).inv) s = s
      rw [Iso.hom_inv_id]; rfl
    rw [he1] at h
    exact h
  obtain ⟨hsurj_p, hker_p⟩ := facePolyHom_surj_and_ker Γ(U₀.1, ⊤) k
  refine ⟨?_, ?_⟩
  · intro b
    obtain ⟨a, ha⟩ := hsurj_p (e2 b)
    refine ⟨e1.symm a, e2.injective ?_⟩
    rw [hfac, e1.apply_symm_apply, ha]
  · ext s
    rw [RingHom.mem_ker]
    have h1 : (faceApp U₀ k.succAboveEmb).hom s = 0 ↔
        facePolyHom Γ(U₀.1, ⊤) k (e1 s) = 0 := by
      rw [← hfac]
      exact ⟨fun h => by rw [h, map_zero], fun h => e2.injective (h.trans (map_zero e2).symm)⟩
    rw [h1, ← RingHom.mem_ker, hker_p, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    have hb : baryPoly Γ(U₀.1, ⊤) (m + 1) k = e1 (baryU U₀ (m + 1) k) :=
      (simplexOpenRingIso_hom_baryU U₀ (m + 1) k).symm
    rw [hb]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨e1.symm c, e1.injective ?_⟩
      rw [map_mul, e1.apply_symm_apply, hc]
    · rintro ⟨c, hc⟩
      exact ⟨e1 c, by rw [← map_mul, hc]⟩

lemma faceApp_comp {X : Scheme} (U₀ : X.affineOpens) {l m n : ℕ}
    (e₁ : Fin (l + 1) ↪ Fin (m + 1)) (e₂ : Fin (m + 1) ↪ Fin (n + 1)) :
    faceApp U₀ (e₁.trans e₂) = faceApp U₀ e₂ ≫ faceApp U₀ e₁ := by
  unfold faceApp
  rw [Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact (simplexFace_comp X e₁ e₂).symm

lemma faceApp_baryU_apply {X : Scheme} (U₀ : X.affineOpens) {m n : ℕ}
    (e : Fin (m + 1) ↪ Fin (n + 1)) (a : Fin (m + 1)) :
    faceApp U₀ e (baryU U₀ n (e a)) = baryU U₀ m a := by
  rw [faceApp_baryU, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    exact if_neg fun h => hb (e.injective h)
  · simp

lemma faceApp_baryU_zero {X : Scheme} (U₀ : X.affineOpens) {m : ℕ} (k : Fin (m + 2)) :
    faceApp U₀ k.succAboveEmb (baryU U₀ (m + 1) k) = 0 := by
  rw [faceApp_baryU]
  exact Finset.sum_eq_zero fun i _ => if_neg (k.succAbove_ne i)

lemma faceApp_comp_surj_and_ker {X : Scheme} (U₀ : X.affineOpens) {n : ℕ}
    (k₁ : Fin (n + 3)) (k₂ : Fin (n + 2))
    (t₂ : Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (ht₂ : (faceApp U₀ k₁.succAboveEmb).hom t₂ = baryU U₀ (n + 1) k₂) :
    Function.Surjective (faceApp U₀ (k₂.succAboveEmb.trans k₁.succAboveEmb)).hom ∧
      RingHom.ker (faceApp U₀ (k₂.succAboveEmb.trans k₁.succAboveEmb)).hom =
        Ideal.span ({t₂, baryU U₀ (n + 2) k₁} : Set _) := by
  obtain ⟨hsurj₁, hker₁⟩ := faceApp_surj_and_ker U₀ k₁
  obtain ⟨hsurj₂, hker₂⟩ := faceApp_surj_and_ker U₀ k₂
  have hcomp : (faceApp U₀ (k₂.succAboveEmb.trans k₁.succAboveEmb)).hom =
      (faceApp U₀ k₂.succAboveEmb).hom.comp (faceApp U₀ k₁.succAboveEmb).hom := by
    rw [faceApp_comp]; rfl
  rw [hcomp]
  refine ⟨hsurj₂.comp hsurj₁, ?_⟩
  ext s
  rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, hker₂, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨a', rfl⟩ := hsurj₁ a
    have hsub : s - t₂ * a' ∈ RingHom.ker (faceApp U₀ k₁.succAboveEmb).hom := by
      rw [RingHom.mem_ker, map_sub, map_mul, ht₂, ha, sub_self]
    rw [hker₁, Ideal.mem_span_singleton] at hsub
    obtain ⟨b', hb'⟩ := hsub
    have hs : s = t₂ * a' + baryU U₀ (n + 2) k₁ * b' := by
      linear_combination hb'
    rw [hs]
    exact Submodule.add_mem _
      (Ideal.mul_mem_right a' _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right b' _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro hs
    have hle : Ideal.span ({t₂, baryU U₀ (n + 2) k₁} : Set _) ≤
        Ideal.comap (faceApp U₀ k₁.succAboveEmb).hom
          (Ideal.span ({baryU U₀ (n + 1) k₂} : Set _)) := by
      rw [Ideal.span_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with hu1 | hu2
      · rw [hu1]
        exact Ideal.mem_comap.mpr (by rw [ht₂]; exact Ideal.subset_span rfl)
      · rw [Set.mem_singleton_iff.mp hu2]
        exact Ideal.mem_comap.mpr (by
          rw [show (faceApp U₀ k₁.succAboveEmb).hom (baryU U₀ (n + 2) k₁) = 0 from
            faceApp_baryU_zero U₀ k₁]
          exact Ideal.zero_mem _)
    exact Ideal.mem_span_singleton.mp (hle hs)

/-! ### Retraction and closedness of `simplexFace` -/

def simplexRetract (X : Scheme) {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1)) :
    Simplex X n ⟶ Simplex X m :=
  AffineSpace.homOfVector (Simplex X n ↘ X) fun j => barycentric X n (e j.succ)

lemma simplexFace_retract (X : Scheme) {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1)) :
    simplexFace X e ≫ simplexRetract X e = 𝟙 (Simplex X m) := by
  apply AffineSpace.hom_ext
  · simp [simplexFace, simplexRetract]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    unfold simplexRetract
    rw [AffineSpace.homOfVector_appTop_coord, face_barycentric, Finset.sum_eq_single j.succ]
    · simp [barycentric]
    · intro i _ hi
      exact if_neg fun h => hi (e.injective h)
    · simp

lemma range_simplexFace_eq_compl_basicOpen {X : Scheme} {m : ℕ} (k : Fin (m + 2)) :
    Set.range (simplexFace X k.succAboveEmb) =
      ((Simplex X (m + 1)).basicOpen (barycentric X (m + 1) k) : Set (Simplex X (m + 1)))ᶜ := by
  ext x
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((Simplex X (m + 1) ↘ X) x)) isOpen_univ
  let Ua : X.affineOpens := ⟨U₀, hU₀⟩
  let Un := simplexOpen Ua (m + 1)
  let Um := simplexOpen Ua m
  let hUn : IsAffineOpen Un.1 := Un.2
  let hUm : IsAffineOpen Um.1 := Um.2
  have hxUn : x ∈ Un.1 := hxU₀
  obtain ⟨p, hp⟩ : x ∈ Set.range hUn.fromSpec := by rwa [hUn.range_fromSpec]
  have : p.asIdeal.IsPrime := p.isPrime
  have hsq : Spec.map (faceApp Ua k.succAboveEmb) ≫ hUn.fromSpec =
      hUm.fromSpec ≫ simplexFace X k.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec (simplexFace X k.succAboveEmb) hUn hUm
      (simplexFace_preimage_open Ua k.succAboveEmb).le
  obtain ⟨hsurj, hker⟩ := faceApp_surj_and_ker Ua k
  have hbasic : x ∈ ((Simplex X (m + 1)).basicOpen (barycentric X (m + 1) k) : Set _) ↔
      baryU Ua (m + 1) k ∉ p.asIdeal := by
    have h1 : (Simplex X (m + 1)).basicOpen (baryU Ua (m + 1) k) =
        Un.1 ⊓ (Simplex X (m + 1)).basicOpen (barycentric X (m + 1) k) :=
      Scheme.basicOpen_res _ (barycentric X (m + 1) k) (homOfLE le_top).op
    have h2 : x ∈ (Simplex X (m + 1)).basicOpen (baryU Ua (m + 1) k) ↔
        x ∈ (Simplex X (m + 1)).basicOpen (barycentric X (m + 1) k) := by
      rw [h1]
      exact ⟨fun h => h.2, fun h => ⟨hxUn, h⟩⟩
    change x ∈ (Simplex X (m + 1)).basicOpen (barycentric X (m + 1) k) ↔ _
    rw [← h2, ← hp]
    have h3 : hUn.fromSpec ⁻¹ᵁ (Simplex X (m + 1)).basicOpen (baryU Ua (m + 1) k) =
        PrimeSpectrum.basicOpen (baryU Ua (m + 1) k) :=
      hUn.fromSpec_preimage_basicOpen (baryU Ua (m + 1) k)
    change p ∈ hUn.fromSpec ⁻¹ᵁ (Simplex X (m + 1)).basicOpen (baryU Ua (m + 1) k) ↔ _
    rw [h3]
    rfl
  rw [Set.mem_compl_iff, hbasic, not_not]
  constructor
  · rintro ⟨y, hy⟩
    have hyUm : y ∈ Um.1 := by
      rw [simplexFace_preimage_open Ua k.succAboveEmb]
      change simplexFace X k.succAboveEmb y ∈ Un.1
      rw [hy]; exact hxUn
    obtain ⟨q, hq⟩ : y ∈ Set.range hUm.fromSpec := by rwa [hUm.range_fromSpec]
    have hfq : hUn.fromSpec (Spec.map (faceApp Ua k.succAboveEmb) q) = hUn.fromSpec p := by
      have := congrArg (fun g : Spec _ ⟶ Simplex X (m + 1) => g q) hsq
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, hq, hy, hp]
    have hpeq : Spec.map (faceApp Ua k.succAboveEmb) q = p :=
      hUn.fromSpec.isOpenEmbedding.injective hfq
    rw [← hpeq]
    change (faceApp Ua k.succAboveEmb).hom (baryU Ua (m + 1) k) ∈ q.asIdeal
    rw [show (faceApp Ua k.succAboveEmb).hom (baryU Ua (m + 1) k) = 0 from
      faceApp_baryU_zero Ua k]
    exact q.asIdeal.zero_mem
  · intro hmem
    have hker_le : RingHom.ker (faceApp Ua k.succAboveEmb).hom ≤ p.asIdeal := by
      rw [hker, Ideal.span_le, Set.singleton_subset_iff]
      exact hmem
    have hq_prime : (p.asIdeal.map (faceApp Ua k.succAboveEmb).hom).IsPrime :=
      Ideal.map_isPrime_of_surjective hsurj hker_le
    let q : Spec Γ(Simplex X m, Um.1) := ⟨p.asIdeal.map (faceApp Ua k.succAboveEmb).hom, hq_prime⟩
    refine ⟨hUm.fromSpec q, ?_⟩
    have hspec : Spec.map (faceApp Ua k.succAboveEmb) q = p := by
      apply PrimeSpectrum.ext
      change (p.asIdeal.map (faceApp Ua k.succAboveEmb).hom).comap
        (faceApp Ua k.succAboveEmb).hom = p.asIdeal
      rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr hker_le]
    have := congrArg (fun g : Spec _ ⟶ Simplex X (m + 1) => g q) hsq.symm
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, hspec, hp]

lemma isClosed_range_simplexFace {X : Scheme} {m : ℕ} (k : Fin (m + 2)) :
    IsClosed (Set.range (simplexFace X k.succAboveEmb)) := by
  rw [range_simplexFace_eq_compl_basicOpen]
  exact ((Simplex X (m + 1)).basicOpen (barycentric X (m + 1) k)).isOpen.isClosed_compl

/-! ### Dimension helpers -/

lemma topologicalKrullDim_eq_of_homeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) : topologicalKrullDim Y = topologicalKrullDim Z :=
  le_antisymm e.isInducing.topologicalKrullDim_le e.symm.isInducing.topologicalKrullDim_le

lemma topologicalKrullDim_le_of_subset {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    (h : A ⊆ B) : topologicalKrullDim A ≤ topologicalKrullDim B := by
  let incl : A → B := fun x => ⟨x.1, h x.2⟩
  have hind : Topology.IsInducing incl := by
    rw [Topology.isInducing_iff]
    ext U
    simp only [isOpen_induced_iff]
    constructor
    · rintro ⟨V, hV, rfl⟩
      exact ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, rfl⟩
    · rintro ⟨W, hW, rfl⟩
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
      exact ⟨V, hV, rfl⟩
  exact hind.topologicalKrullDim_le

lemma dim_eq_of_closedImmersion {Y Z : Scheme} (f : Y ⟶ Z) [IsClosedImmersion f] :
    topologicalKrullDim Y = topologicalKrullDim (Set.range f) := by
  have hemb : Topology.IsEmbedding f := f.isClosedEmbedding.isEmbedding
  exact topologicalKrullDim_eq_of_homeomorph hemb.toHomeomorph

lemma dim_closure_eq_subscheme {Y : Scheme} (u : Y) :
    topologicalKrullDim (closure ({u} : Set Y)) =
      topologicalKrullDim (closureIdeal u).subscheme := by
  have h := dim_eq_of_closedImmersion (closureIdeal u).subschemeι
  rw [Scheme.IdealSheafData.range_subschemeι] at h
  exact h.symm

lemma dim_faceIntersection_eq_preimage {X : Scheme} {m n : ℕ}
    (e : Fin (m + 1) ↪ Fin (n + 1)) (v : Simplex X n) :
    topologicalKrullDim (faceIntersection e v) =
      topologicalKrullDim ((simplexFace X e) ⁻¹' closure ({v} : Set (Simplex X n))) := by
  have h := dim_eq_of_closedImmersion (pullback.snd (closureIdeal v).subschemeι (simplexFace X e))
  rw [range_face] at h
  exact h

lemma dim_closure_face_eq {X : Scheme} {m : ℕ} (k : Fin (m + 2)) (u : Simplex X m) :
    topologicalKrullDim (closure ({simplexFace X k.succAboveEmb u} : Set (Simplex X (m + 1)))) =
      topologicalKrullDim (closure ({u} : Set (Simplex X m))) := by
  let f := simplexFace X k.succAboveEmb
  let g := simplexRetract X k.succAboveEmb
  have hfg : ∀ a : Simplex X m, g (f a) = a := fun a => by
    have := congrArg (fun h : Simplex X m ⟶ Simplex X m => h a)
      (simplexFace_retract X k.succAboveEmb)
    simpa [Scheme.Hom.comp_apply] using this
  have hcl_sub : closure ({f u} : Set (Simplex X (m + 1))) ⊆ Set.range f :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨u, rfl⟩) (isClosed_range_simplexFace k)
  have hgf : ∀ b ∈ closure ({f u} : Set (Simplex X (m + 1))), f (g b) = b := fun b hb => by
    obtain ⟨a, rfl⟩ := hcl_sub hb
    rw [hfg a]
  have hmap_f : ∀ a ∈ closure ({u} : Set (Simplex X m)),
      f a ∈ closure ({f u} : Set (Simplex X (m + 1))) := fun a ha => by
    have hsub : f '' closure ({u} : Set (Simplex X m)) ⊆ closure ({f u} : Set (Simplex X (m + 1))) :=
      (image_closure_subset_closure_image f.continuous).trans (by simp)
    exact hsub ⟨a, ha, rfl⟩
  have hmap_g : ∀ b ∈ closure ({f u} : Set (Simplex X (m + 1))),
      g b ∈ closure ({u} : Set (Simplex X m)) := fun b hb => by
    have hsub : g '' closure ({f u} : Set (Simplex X (m + 1))) ⊆ closure ({u} : Set (Simplex X m)) :=
      (image_closure_subset_closure_image g.continuous).trans (by rw [Set.image_singleton, hfg u])
    exact hsub ⟨b, hb, rfl⟩
  let e : closure ({f u} : Set (Simplex X (m + 1))) ≃ₜ closure ({u} : Set (Simplex X m)) :=
    { toFun := fun b => ⟨g b.1, hmap_g b.1 b.2⟩
      invFun := fun a => ⟨f a.1, hmap_f a.1 a.2⟩
      left_inv := fun b => Subtype.ext (hgf b.1 b.2)
      right_inv := fun a => Subtype.ext (hfg a.1)
      continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (f.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact topologicalKrullDim_eq_of_homeomorph e

lemma baryU_notMem_of_admissible {X : Scheme} {r : ℤ} {n : ℕ}
    {v : Simplex X (n + 2)} (hv : IsAdmissible r v)
    (U₀ : X.affineOpens)
    (p_v : Spec Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (hp_v : (simplexIsAffineOpen U₀ (n + 2)).fromSpec p_v = v)
    (k : Fin (n + 3)) :
    baryU U₀ (n + 2) k ∉ p_v.asIdeal := by
  intro hmem
  have : p_v.asIdeal.IsPrime := p_v.isPrime
  let Un := simplexOpen U₀ (n + 2)
  let Um := simplexOpen U₀ (n + 1)
  let hUn : IsAffineOpen Un.1 := simplexIsAffineOpen U₀ (n + 2)
  let hUm : IsAffineOpen Um.1 := simplexIsAffineOpen U₀ (n + 1)
  obtain ⟨hsurj, hker⟩ := faceApp_surj_and_ker U₀ k
  have hker_le : RingHom.ker (faceApp U₀ k.succAboveEmb).hom ≤ p_v.asIdeal := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]
    exact hmem
  have hq_prime : (p_v.asIdeal.map (faceApp U₀ k.succAboveEmb).hom).IsPrime :=
    Ideal.map_isPrime_of_surjective hsurj hker_le
  let q : Spec Γ(Simplex X (n + 1), Um.1) := ⟨p_v.asIdeal.map (faceApp U₀ k.succAboveEmb).hom, hq_prime⟩
  let f := simplexFace X k.succAboveEmb
  let g := simplexRetract X k.succAboveEmb
  have hsq : Spec.map (faceApp U₀ k.succAboveEmb) ≫ hUn.fromSpec = hUm.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hUn hUm (simplexFace_preimage_open U₀ k.succAboveEmb).le
  have hfv : f (hUm.fromSpec q) = v := by
    have hspec : Spec.map (faceApp U₀ k.succAboveEmb) q = p_v := by
      apply PrimeSpectrum.ext
      change (p_v.asIdeal.map (faceApp U₀ k.succAboveEmb).hom).comap
        (faceApp U₀ k.succAboveEmb).hom = p_v.asIdeal
      rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot,
        sup_eq_left.mpr hker_le]
    have := congrArg (fun h : Spec _ ⟶ Simplex X (n + 2) => h q) hsq.symm
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, hspec, hp_v]
  have hfg : ∀ a : Simplex X (n + 1), g (f a) = a := fun a => by
    have := congrArg (fun h : Simplex X (n + 1) ⟶ Simplex X (n + 1) => h a)
      (simplexFace_retract X k.succAboveEmb)
    simpa [Scheme.Hom.comp_apply] using this
  have hcl_sub : closure ({v} : Set (Simplex X (n + 2))) ⊆ Set.range f :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨hUm.fromSpec q, hfv⟩) (isClosed_range_simplexFace k)
  have hgf : ∀ b ∈ closure ({v} : Set (Simplex X (n + 2))), f (g b) = b := fun b hb => by
    obtain ⟨a, rfl⟩ := hcl_sub hb
    rw [hfg a]
  let e : (f ⁻¹' closure ({v} : Set (Simplex X (n + 2)))) ≃ₜ
      closure ({v} : Set (Simplex X (n + 2))) :=
    { toFun := fun a => ⟨f a.1, a.2⟩
      invFun := fun b => ⟨g b.1, Set.mem_preimage.mpr (by rw [hgf b.1 b.2]; exact b.2)⟩
      left_inv := fun a => Subtype.ext (hfg a.1)
      right_inv := fun b => Subtype.ext (hgf b.1 b.2)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (g.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hdim_eq : topologicalKrullDim (faceIntersection k.succAboveEmb v) =
      topologicalKrullDim (closureIdeal v).subscheme := by
    rw [dim_faceIntersection_eq_preimage, topologicalKrullDim_eq_of_homeomorph e,
      dim_closure_eq_subscheme]
  obtain ⟨d, hd_eq, hd_dim⟩ := hv.1
  have hne : Nonempty (faceIntersection k.succAboveEmb v) := by
    have hmem_rg : hUm.fromSpec q ∈
        Set.range (pullback.snd (closureIdeal v).subschemeι f) := by
      rw [range_face]
      change f (hUm.fromSpec q) ∈ closure ({v} : Set _)
      rw [hfv]
      exact subset_closure rfl
    obtain ⟨y, _⟩ := hmem_rg
    exact ⟨y⟩
  rcases hv.2 (n + 1) k.succAboveEmb with hemp | ⟨d', hd'_le, hd'_dim⟩
  · exact (hemp.false (Classical.choice hne)).elim
  · rw [hdim_eq, hd_dim] at hd'_dim
    have hdeq : d = d' := by exact_mod_cast hd'_dim
    omega

/-! ### Localization ring equivalence bridge under a surjective ring hom -/

lemma loc_atPrime_quot_equiv_of_surj {S₂ S₁ : Type*} [CommRing S₂] [CommRing S₁]
    (φ : S₂ →+* S₁) (hφ : Function.Surjective φ)
    (I₂ : Ideal S₂) (hker : RingHom.ker φ ≤ I₂)
    (p_z : Ideal S₂) [p_z.IsPrime] (hI₂z : I₂ ≤ p_z)
    (q_z' : Ideal S₁) [q_z'.IsPrime] (hcomap : q_z'.comap φ = p_z)
    [(q_z'.map (Ideal.Quotient.mk (I₂.map φ))).IsPrime]
    [(p_z.map (Ideal.Quotient.mk I₂)).IsPrime] :
    Nonempty
      (Localization.AtPrime (q_z'.map (Ideal.Quotient.mk (I₂.map φ))) ≃+*
       Localization.AtPrime (p_z.map (Ideal.Quotient.mk I₂))) := by
  let I₁ := I₂.map φ
  let π₁ := Ideal.Quotient.mk I₁
  let π₂ := Ideal.Quotient.mk I₂
  let ψ : S₂ →+* (S₁ ⧸ I₁) := π₁.comp φ
  have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hφ
  have hψ_ker : RingHom.ker ψ = I₂ := by
    rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot,
      I₁.mk_ker, Ideal.comap_map_of_surjective φ hφ, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hker]
  let e : (S₂ ⧸ I₂) ≃+* (S₁ ⧸ I₁) :=
    (Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
  have he_mk : ∀ s : S₂, e (π₂ s) = π₁ (φ s) := fun _ => rfl
  let L₂ := Localization.AtPrime (p_z.map π₂)
  let f : (S₁ ⧸ I₁) →+* L₂ := (algebraMap (S₂ ⧸ I₂) L₂).comp e.symm.toRingHom
  have hPz₂_comap : (p_z.map π₂).comap π₂ = p_z := by
    rw [Ideal.comap_map_of_surjective π₂ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, I₂.mk_ker, sup_eq_left.mpr hI₂z]
  have hQz₁_comap : (q_z'.map π₁).comap π₁ = q_z' := by
    have hI₁q : I₁ ≤ q_z' := by
      rw [Ideal.map_le_iff_le_comap, hcomap]; exact hI₂z
    rw [Ideal.comap_map_of_surjective π₁ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, I₁.mk_ker, sup_eq_left.mpr hI₁q]
  have hmem_iff : ∀ a : S₁ ⧸ I₁, e.symm a ∈ p_z.map π₂ ↔ a ∈ q_z'.map π₁ := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := hφ b
    have hs : e.symm (π₁ (φ s)) = π₂ s := by rw [← he_mk s, e.symm_apply_apply]
    rw [hs]
    have h1 : π₂ s ∈ p_z.map π₂ ↔ s ∈ p_z := by
      constructor
      · intro h; rw [← hPz₂_comap]; exact h
      · intro h; exact Ideal.mem_map_of_mem π₂ h
    have h2 : π₁ (φ s) ∈ q_z'.map π₁ ↔ φ s ∈ q_z' := by
      constructor
      · intro h; rw [← hQz₁_comap]; exact h
      · intro h; exact Ideal.mem_map_of_mem π₁ h
    rw [h1, h2, ← hcomap]
    rfl
  refine ringEquiv_atPrime_of_isLocalization (R := S₁ ⧸ I₁) (T := L₂) (q_z'.map π₁) f ?_ ?_ ?_
  · rintro ⟨a, ha⟩
    have ha' : e.symm a ∉ p_z.map π₂ := fun h => ha ((hmem_iff a).mp h)
    exact IsLocalization.map_units (M := (p_z.map π₂).primeCompl) L₂ ⟨e.symm a, ha'⟩
  · intro l
    obtain ⟨⟨r, ⟨s, hs⟩⟩, hl⟩ := IsLocalization.surj (p_z.map π₂).primeCompl l
    have hes : e s ∉ q_z'.map π₁ := fun h => hs (by rw [← e.symm_apply_apply s]; exact (hmem_iff _).mpr h)
    refine ⟨⟨e r, ⟨e s, hes⟩⟩, ?_⟩
    change l * algebraMap (S₂ ⧸ I₂) L₂ (e.symm (e s)) = algebraMap (S₂ ⧸ I₂) L₂ (e.symm (e r))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hl
  · intro a₁ a₂ heq
    obtain ⟨⟨s, hs⟩, hmul⟩ :=
      (IsLocalization.eq_iff_exists (p_z.map π₂).primeCompl L₂).mp heq
    have hes : e s ∉ q_z'.map π₁ := fun h => hs (by rw [← e.symm_apply_apply s]; exact (hmem_iff _).mpr h)
    refine ⟨⟨e s, hes⟩, e.symm.injective ?_⟩
    rw [map_mul, map_mul, e.symm_apply_apply]
    exact hmul

/-! ### Prime specialization helper on `Spec` -/

lemma prime_le_of_mem_closure_fromSpec {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {u w : Y} (p_u p_w : Spec Γ(Y, U)) (hp_u : hU.fromSpec p_u = u)
    (hp_w : hU.fromSpec p_w = w) (hcl : w ∈ closure ({u} : Set Y)) :
    p_u.asIdeal ≤ p_w.asIdeal := by
  have hpre := preimage_closure_singleton_fromSpec hU p_u hp_u
  let pu' : PrimeSpectrum Γ(Y, U) := p_u
  let pw' : PrimeSpectrum Γ(Y, U) := p_w
  have hmem : pw' ∈ closure ({pu'} : Set (PrimeSpectrum Γ(Y, U))) := by
    change p_w ∈ closure ({p_u} : Set (Spec Γ(Y, U)))
    rw [← hpre]; change hU.fromSpec p_w ∈ closure ({u} : Set Y); rw [hp_w]; exact hcl
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    PrimeSpectrum.vanishingIdeal_singleton] at hmem
  exact hmem

lemma mem_closure_fromSpec_of_prime_le {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {u w : Y} (p_u p_w : Spec Γ(Y, U)) (hp_u : hU.fromSpec p_u = u)
    (hp_w : hU.fromSpec p_w = w) (hle : p_u.asIdeal ≤ p_w.asIdeal) :
    w ∈ closure ({u} : Set Y) := by
  have hpre := preimage_closure_singleton_fromSpec hU p_u hp_u
  let pu' : PrimeSpectrum Γ(Y, U) := p_u
  let pw' : PrimeSpectrum Γ(Y, U) := p_w
  have hmem : pw' ∈ closure ({pu'} : Set (PrimeSpectrum Γ(Y, U))) := by
    rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      PrimeSpectrum.vanishingIdeal_singleton]
    exact hle
  have hmem' : p_w ∈ hU.fromSpec ⁻¹' closure ({u} : Set Y) := by
    rw [hpre]; exact hmem
  simpa [hp_w] using hmem'

/-! ### Term-by-term multiplicity identification at a minimal prime `P` -/

open Classical in
lemma side_term_eq
    {X : Scheme} {r : ℤ} {n : ℕ}
    {v : Simplex X (n + 2)} (hv : IsAdmissible r v)
    {z : Simplex X n} {k_dim : ℕ} (hk_eq : (k_dim : ℤ) = r + n)
    (hk_dim : topologicalKrullDim (closureIdeal z).subscheme = (k_dim : WithBot ℕ∞))
    (U₀ : X.affineOpens)
    (e12 : Fin (n + 1) ↪ Fin (n + 3))
    (k₁ : Fin (n + 3)) (k₂ : Fin (n + 2))
    (he_comp : k₂.succAboveEmb.trans k₁.succAboveEmb = e12)
    (t₂ : Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (ht₂ : (faceApp U₀ k₁.succAboveEmb).hom t₂ = baryU U₀ (n + 1) k₂)
    (p_v : Spec Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (hp_v : (simplexIsAffineOpen U₀ (n + 2)).fromSpec p_v = v)
    (q_z : Spec Γ(Simplex X n, (simplexOpen U₀ n).1))
    (hq_z : (simplexIsAffineOpen U₀ n).fromSpec q_z = z)
    {A : Type} [CommRing A] [IsLocalRing A]
    [Algebra (Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1) ⧸ p_v.asIdeal) A]
    [((Spec.map (faceApp U₀ e12) q_z).asIdeal.map (Ideal.Quotient.mk p_v.asIdeal)).IsPrime]
    [IsLocalization.AtPrime A
      ((Spec.map (faceApp U₀ e12) q_z).asIdeal.map (Ideal.Quotient.mk p_v.asIdeal))]
    (P : Ideal A) [hP_prime : P.IsPrime]
    (hP_a₁ : algebraMap (Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1) ⧸ p_v.asIdeal) A
      (Ideal.Quotient.mk p_v.asIdeal (baryU U₀ (n + 2) k₁)) ∈ P)
    (hvw : p_v.asIdeal ≤ (P.comap (algebraMap _ A)).comap (Ideal.Quotient.mk p_v.asIdeal))
    (hwz_lt : (P.comap (algebraMap _ A)).comap (Ideal.Quotient.mk p_v.asIdeal) <
      (Spec.map (faceApp U₀ e12) q_z).asIdeal)
    (q_w : Spec Γ(Simplex X (n + 1), (simplexOpen U₀ (n + 1)).1))
    (hqw_eq : q_w.asIdeal = ((P.comap (algebraMap _ A)).comap (Ideal.Quotient.mk p_v.asIdeal)).map
      (faceApp U₀ k₁.succAboveEmb).hom) :
    let S₂ := Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1)
    let π_v := Ideal.Quotient.mk p_v.asIdeal
    let a₁ : A := algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v (baryU U₀ (n + 2) k₁))
    let a₂ : A := algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v t₂)
    have : (P.map (Ideal.Quotient.mk (Ideal.span ({a₁} : Set A)))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [(Ideal.span ({a₁} : Set A)).mk_ker, Ideal.span_le, Set.singleton_subset_iff]; exact hP_a₁)
    let w : Simplex X (n + 1) := (simplexIsAffineOpen U₀ (n + 1)).fromSpec q_w
    (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
      (faceMultiplicity r k₂.succAboveEmb w z : ℚ) =
    ((Module.length (Localization.AtPrime (P.map (Ideal.Quotient.mk (Ideal.span ({a₁} : Set A)))))
      (Localization.AtPrime (P.map (Ideal.Quotient.mk (Ideal.span ({a₁} : Set A)))))).toNat : ℚ) *
    ((Module.length (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))
      (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))).toNat : ℚ) := by
  intro S₂ π_v a₁ a₂ hPa₁_prime w
  let U2 := simplexOpen U₀ (n + 2)
  let U1 := simplexOpen U₀ (n + 1)
  let U0 := simplexOpen U₀ n
  let hU2 : IsAffineOpen U2.1 := simplexIsAffineOpen U₀ (n + 2)
  let hU1 : IsAffineOpen U1.1 := simplexIsAffineOpen U₀ (n + 1)
  let hU0 : IsAffineOpen U0.1 := simplexIsAffineOpen U₀ n
  let S₁ := Γ(Simplex X (n + 1), U1.1)
  let S₀ := Γ(Simplex X n, U0.1)
  let p_z : Spec S₂ := Spec.map (faceApp U₀ e12) q_z
  let P_z := p_z.asIdeal.map π_v
  let t₁ : S₂ := baryU U₀ (n + 2) k₁
  let Ia₁ : Ideal A := Ideal.span ({a₁} : Set A)
  let φ₁ : S₂ →+* S₁ := (faceApp U₀ k₁.succAboveEmb).hom
  let φ₂ : S₁ →+* S₀ := (faceApp U₀ k₂.succAboveEmb).hom
  have : p_v.asIdeal.IsPrime := p_v.isPrime
  have : p_z.asIdeal.IsPrime := p_z.isPrime
  have : q_w.asIdeal.IsPrime := q_w.isPrime
  obtain ⟨hsurj₁, hker₁⟩ := faceApp_surj_and_ker U₀ k₁
  obtain ⟨hsurj₂, hker₂⟩ := faceApp_surj_and_ker U₀ k₂
  have hφ_comp : (faceApp U₀ e12).hom = φ₂.comp φ₁ := by
    rw [← he_comp, faceApp_comp]; rfl
  have hpz_comap : p_z.asIdeal = (q_z.asIdeal.comap φ₂).comap φ₁ := by
    change q_z.asIdeal.comap (faceApp U₀ e12).hom = _
    rw [hφ_comp, Ideal.comap_comap]
  have ht₂_z : t₂ ∈ p_z.asIdeal := by
    rw [hpz_comap]
    change φ₂ (φ₁ t₂) ∈ q_z.asIdeal
    rw [ht₂, show φ₂ (baryU U₀ (n + 1) k₂) = 0 from faceApp_baryU_zero U₀ k₂]
    exact q_z.asIdeal.zero_mem
  have hvU : v ∈ U2.1 := by
    rw [← hp_v]; exact fromSpec_mem hU2 p_v
  have hwU : w ∈ U1.1 := fromSpec_mem hU1 q_w
  have hz_dim : DimensionIs (closureIdeal z).subscheme (r + n) := ⟨k_dim, hk_eq, hk_dim⟩
  have hsq1 : Spec.map (faceApp U₀ k₁.succAboveEmb) ≫ hU2.fromSpec =
      hU1.fromSpec ≫ simplexFace X k₁.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU2 hU1 (simplexFace_preimage_open U₀ k₁.succAboveEmb).le
  have hsq2 : Spec.map (faceApp U₀ k₂.succAboveEmb) ≫ hU1.fromSpec =
      hU0.fromSpec ≫ simplexFace X k₂.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU1 hU0 (simplexFace_preimage_open U₀ k₂.succAboveEmb).le
  let p_w : Ideal S₂ := (P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v
  have : p_w.IsPrime := (hP_prime.comap _).comap _
  have hwz : p_w ≤ p_z.asIdeal := hwz_lt.le
  have ht₁_pw : t₁ ∈ p_w := hP_a₁
  have hker_le : RingHom.ker φ₁ ≤ p_w := by
    rw [hker₁, Ideal.span_le, Set.singleton_subset_iff]; exact ht₁_pw
  have hqw_comap : q_w.asIdeal.comap φ₁ = p_w := by
    rw [hqw_eq, Ideal.comap_map_of_surjective φ₁ hsurj₁, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hker_le]
  have hP_eq : ((p_w.map π_v).map (algebraMap (S₂ ⧸ p_v.asIdeal) A)) = P := by
    have h1 : p_w.map π_v = P.under (S₂ ⧸ p_v.asIdeal) :=
      Ideal.map_comap_of_surjective π_v Ideal.Quotient.mk_surjective _
    rw [h1]
    exact IsLocalization.map_under P_z.primeCompl A P
  let p_w_spec : Spec S₂ := Spec.map (faceApp U₀ k₁.succAboveEmb) q_w
  have hp_w_spec_as : p_w_spec.asIdeal = p_w := hqw_comap
  have hp_w_img : hU2.fromSpec p_w_spec = simplexFace X k₁.succAboveEmb w := by
    have := congrArg (fun g : Spec S₁ ⟶ Simplex X (n + 2) => g q_w) hsq1
    simpa [Scheme.Hom.comp_apply] using this
  have hcl_vw : simplexFace X k₁.succAboveEmb w ∈ closure ({v} : Set (Simplex X (n + 2))) :=
    mem_closure_fromSpec_of_prime_le hU2 p_v p_w_spec hp_v hp_w_img
      (show p_v.asIdeal ≤ p_w_spec.asIdeal by rw [hp_w_spec_as]; exact hvw)
  have hex1 : ∃ y₁ : faceIntersection k₁.succAboveEmb v,
      pullback.snd (closureIdeal v).subschemeι (simplexFace X k₁.succAboveEmb) y₁ = w := by
    change w ∈ Set.range (pullback.snd (closureIdeal v).subschemeι (simplexFace X k₁.succAboveEmb))
    rw [range_face]; exact hcl_vw
  let q_z1 : Spec S₁ := Spec.map (faceApp U₀ k₂.succAboveEmb) q_z
  have : q_z1.asIdeal.IsPrime := q_z1.isPrime
  have hqz1_img : hU1.fromSpec q_z1 = simplexFace X k₂.succAboveEmb z := by
    have := congrArg (fun g : Spec S₀ ⟶ Simplex X (n + 1) => g q_z) hsq2
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, hq_z]
  have hqw_le_qz1 : q_w.asIdeal ≤ q_z1.asIdeal := by
    rw [hqw_eq]
    change p_w.map φ₁ ≤ q_z.asIdeal.comap φ₂
    rw [Ideal.map_le_iff_le_comap, ← hpz_comap]
    exact hwz
  have hqw_ne_qz1 : q_w.asIdeal ≠ q_z1.asIdeal := by
    intro heq
    have := congrArg (Ideal.comap φ₁) heq
    rw [hqw_comap] at this
    exact hwz_lt.ne (this.trans hpz_comap.symm)
  have hcl_wz : simplexFace X k₂.succAboveEmb z ∈ closure ({w} : Set (Simplex X (n + 1))) :=
    mem_closure_fromSpec_of_prime_le hU1 q_w q_z1 rfl hqz1_img hqw_le_qz1
  have hex2 : ∃ y₂ : faceIntersection k₂.succAboveEmb w,
      pullback.snd (closureIdeal w).subschemeι (simplexFace X k₂.succAboveEmb) y₂ = z := by
    change z ∈ Set.range (pullback.snd (closureIdeal w).subschemeι (simplexFace X k₂.succAboveEmb))
    rw [range_face]; exact hcl_wz
  have hcl_ssub : closure ({simplexFace X k₂.succAboveEmb z} : Set (Simplex X (n + 1))) ⊂
      closure ({w} : Set (Simplex X (n + 1))) := by
    refine ssubset_iff_subset_ne.mpr ⟨closure_minimal (Set.singleton_subset_iff.mpr hcl_wz) isClosed_closure,
      fun heq => hqw_ne_qz1 (le_antisymm hqw_le_qz1 ?_)⟩
    have hw_in : w ∈ closure ({simplexFace X k₂.succAboveEmb z} : Set (Simplex X (n + 1))) := by
      rw [heq]; exact subset_closure rfl
    exact prime_le_of_mem_closure_fromSpec hU1 q_z1 q_w hqz1_img rfl hw_in
  have hdim_lo : ((k_dim + 1 : ℕ) : WithBot ℕ∞) ≤
      topologicalKrullDim (closure ({w} : Set (Simplex X (n + 1)))) := by
    apply topologicalKrullDim_succ_le_of_ssubset
      isIrreducible_singleton.closure isClosed_closure
      isIrreducible_singleton.closure isClosed_closure hcl_ssub
    rw [dim_closure_face_eq, dim_closure_eq_subscheme, hk_dim]
  have hdim_hi : topologicalKrullDim (closure ({w} : Set (Simplex X (n + 1)))) ≤
      ((k_dim + 1 : ℕ) : WithBot ℕ∞) := by
    have hsub_pre : closure ({w} : Set (Simplex X (n + 1))) ⊆
        (simplexFace X k₁.succAboveEmb) ⁻¹' closure ({v} : Set (Simplex X (n + 2))) :=
      closure_minimal (Set.singleton_subset_iff.mpr hcl_vw)
        (isClosed_closure.preimage (simplexFace X k₁.succAboveEmb).continuous)
    have hle1 : topologicalKrullDim (closure ({w} : Set (Simplex X (n + 1)))) ≤
        topologicalKrullDim (faceIntersection k₁.succAboveEmb v) := by
      rw [dim_faceIntersection_eq_preimage]
      exact topologicalKrullDim_le_of_subset hsub_pre
    rcases hv.2 (n + 1) k₁.succAboveEmb with hemp | ⟨d', hd'_le, hd'_dim⟩
    · obtain ⟨y₁, _⟩ := hex1
      exact (hemp.false y₁).elim
    · rw [hd'_dim] at hle1
      have hd'_le_nat : d' ≤ k_dim + 1 := by omega
      exact hle1.trans (by exact_mod_cast hd'_le_nat)
  have hw_dim : DimensionIs (closureIdeal w).subscheme (r + ((n + 1 : ℕ) : ℤ)) :=
    ⟨k_dim + 1, by push_cast; omega, by rw [← dim_closure_eq_subscheme]; exact le_antisymm hdim_hi hdim_lo⟩
  -- Factor 1
  have hfac1 : faceMultiplicity r k₁.succAboveEmb v w =
      (Module.length (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))
        (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))).toNat := by
    have hcond : DimensionIs (closureIdeal w).subscheme (r + ((n + 1 : ℕ) : ℤ)) ∧
        ∃ y : faceIntersection k₁.succAboveEmb v,
          pullback.snd (closureIdeal v).subschemeι (simplexFace X k₁.succAboveEmb) y = w :=
      ⟨hw_dim, hex1⟩
    rw [faceMultiplicity_eq_of_cond hcond]
    let y₁ := Classical.choose hcond.2
    have hy₁ := Classical.choose_spec hcond.2
    let I_vk := p_v.asIdeal ⊔ Ideal.span ({t₁} : Set S₂)
    have : (q_w.asIdeal.comap φ₁).IsPrime := q_w.isPrime.comap φ₁
    have hI_vk_le : I_vk ≤ q_w.asIdeal.comap φ₁ := by
      rw [hqw_comap]; exact sup_le hvw (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht₁_pw))
    have : ((q_w.asIdeal.comap φ₁).map (Ideal.Quotient.mk I_vk)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [I_vk.mk_ker]; exact hI_vk_le)
    obtain ⟨e_s1⟩ := (faceIntersection_stalk_equiv U₀ k₁ hvU hy₁ hsurj₁ hker₁ p_v hp_v q_w rfl).2
    have : (p_w.map (Ideal.Quotient.mk I_vk)).IsPrime := by
      rwa [← hqw_comap]
    have : ((p_w.map π_v).map (algebraMap (S₂ ⧸ p_v.asIdeal) A)).IsPrime := by
      rw [hP_eq]; exact hP_prime
    have : (((p_w.map π_v).map (algebraMap (S₂ ⧸ p_v.asIdeal) A)).map
        (Ideal.Quotient.mk Ia₁)).IsPrime := by
      rw [hP_eq]
      exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ia₁.mk_ker, Ideal.span_le, Set.singleton_subset_iff]; exact hP_a₁)
    obtain ⟨e_l1⟩ := loc_quot_equiv_loc_atPrime_quot (S := S₂) (A := A) hvw hwz ht₁_pw
    have hlen1 := ringEquiv_length_eq e_s1
    have hlen2 := length_loc_atPrime_congr (congrArg (Ideal.map (Ideal.Quotient.mk I_vk)) hqw_comap)
    have hlen3 := ringEquiv_length_eq e_l1
    have hlen4 := length_loc_atPrime_congr (congrArg (Ideal.map (Ideal.Quotient.mk Ia₁)) hP_eq)
    exact congrArg ENat.toNat (hlen1.trans (hlen2.trans (hlen3.trans hlen4)))
  -- Factor 2
  have hfac2 : faceMultiplicity r k₂.succAboveEmb w z =
      (Module.length (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))
        (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))).toNat := by
    have hcond : DimensionIs (closureIdeal z).subscheme (r + n) ∧
        ∃ y : faceIntersection k₂.succAboveEmb w,
          pullback.snd (closureIdeal w).subschemeι (simplexFace X k₂.succAboveEmb) y = z :=
      ⟨hz_dim, hex2⟩
    rw [faceMultiplicity_eq_of_cond hcond]
    let y₂ := Classical.choose hcond.2
    have hy₂ := Classical.choose_spec hcond.2
    let J₂ : Ideal S₂ := p_w ⊔ Ideal.span ({t₂} : Set S₂)
    let J₁ : Ideal S₁ := q_w.asIdeal ⊔ Ideal.span ({baryU U₀ (n + 1) k₂} : Set S₁)
    have hJ₁_eq : J₂.map φ₁ = J₁ := by
      change (p_w ⊔ Ideal.span ({t₂} : Set S₂)).map φ₁ = _
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, ht₂, ← hqw_eq]
    have hJ₂_le_pz : J₂ ≤ p_z.asIdeal :=
      sup_le hwz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht₂_z))
    have : (q_z.asIdeal.comap φ₂).IsPrime := q_z.isPrime.comap φ₂
    have hJ₁_le_qz1 : J₁ ≤ q_z.asIdeal.comap φ₂ := by
      rw [← hJ₁_eq, Ideal.map_le_iff_le_comap, ← hpz_comap]
      exact hJ₂_le_pz
    have : ((q_z.asIdeal.comap φ₂).map (Ideal.Quotient.mk J₁)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [J₁.mk_ker]; exact hJ₁_le_qz1)
    have : (p_z.asIdeal.map (Ideal.Quotient.mk J₂)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [J₂.mk_ker]; exact hJ₂_le_pz)
    obtain ⟨e_s2⟩ := (faceIntersection_stalk_equiv U₀ k₂ hwU hy₂ hsurj₂ hker₂ q_w rfl q_z hq_z).2
    have : ((q_z.asIdeal.comap φ₂).map (Ideal.Quotient.mk (J₂.map φ₁))).IsPrime := by
      rwa [hJ₁_eq]
    obtain ⟨e_br⟩ := loc_atPrime_quot_equiv_of_surj φ₁ hsurj₁ J₂
      (hker_le.trans le_sup_left) p_z.asIdeal hJ₂_le_pz (q_z.asIdeal.comap φ₂) hpz_comap.symm
    obtain ⟨e_l2⟩ := loc_quot_equiv_atPrime_quot (S := S₂) (A := A) hvw hwz ht₂_z
    have hlen1 := ringEquiv_length_eq e_s2
    have hlen2 := length_loc_atPrime_quot_congr hJ₁_eq.symm (q_z.asIdeal.comap φ₂)
    have hlen3 := ringEquiv_length_eq e_br
    have hlen4 := ringEquiv_length_eq e_l2
    have hlen5 := length_quot_congr (congrArg (· ⊔ Ideal.span ({a₂} : Set A)) hP_eq)
    exact congrArg ENat.toNat (hlen1.trans (hlen2.trans (hlen3.trans (hlen4.trans hlen5))))
  rw [hfac1, hfac2]

/-! ### Symmetric evaluation of one side of `H1` -/

open Classical in
lemma side_eq_commalg
    {X : Scheme} [IsLocallyNoetherian X] {r : ℤ} {n : ℕ}
    {v : Simplex X (n + 2)} (hv : IsAdmissible r v)
    {z : Simplex X n} {k_dim : ℕ} (hk_eq : (k_dim : ℤ) = r + n)
    (hk_dim : topologicalKrullDim (closureIdeal z).subscheme = (k_dim : WithBot ℕ∞))
    (U₀ : X.affineOpens)
    (e12 : Fin (n + 1) ↪ Fin (n + 3))
    (k₁ : Fin (n + 3)) (k₂ : Fin (n + 2))
    (he_comp : k₂.succAboveEmb.trans k₁.succAboveEmb = e12)
    (t₂ : Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (ht₂ : (faceApp U₀ k₁.succAboveEmb).hom t₂ = baryU U₀ (n + 1) k₂)
    (p_v : Spec Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (hp_v : (simplexIsAffineOpen U₀ (n + 2)).fromSpec p_v = v)
    (q_z : Spec Γ(Simplex X n, (simplexOpen U₀ n).1))
    (hq_z : (simplexIsAffineOpen U₀ n).fromSpec q_z = z)
    (hvz : p_v.asIdeal ≤ (Spec.map (faceApp U₀ e12) q_z).asIdeal)
    {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra (Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1) ⧸ p_v.asIdeal) A]
    [((Spec.map (faceApp U₀ e12) q_z).asIdeal.map (Ideal.Quotient.mk p_v.asIdeal)).IsPrime]
    [IsLocalization.AtPrime A
      ((Spec.map (faceApp U₀ e12) q_z).asIdeal.map (Ideal.Quotient.mk p_v.asIdeal))]
    (hht : (IsLocalRing.maximalIdeal A).height = 2) :
    let S₂ := Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1)
    let π_v := Ideal.Quotient.mk p_v.asIdeal
    let a₁ : A := algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v (baryU U₀ (n + 2) k₁))
    let a₂ : A := algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v t₂)
    (∑ᶠ w : Simplex X (n + 1),
      (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
        (faceMultiplicity r k₂.succAboveEmb w z : ℚ)) =
    (∑ᶠ P : Ideal A,
      if hP : P ∈ (Ideal.span ({a₁} : Set A)).minimalPrimes then
        have : P.IsPrime := hP.1.1
        have : (P.map (Ideal.Quotient.mk (Ideal.span ({a₁} : Set A)))).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [(Ideal.span ({a₁} : Set A)).mk_ker]; exact hP.1.2)
        ((Module.length
          (Localization.AtPrime (P.map (Ideal.Quotient.mk (Ideal.span ({a₁} : Set A)))))
          (Localization.AtPrime (P.map (Ideal.Quotient.mk (Ideal.span ({a₁} : Set A)))))).toNat : ℚ) *
        ((Module.length (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))
          (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))).toNat : ℚ)
      else 0) := by
  intro S₂ π_v a₁ a₂
  let U2 := simplexOpen U₀ (n + 2)
  let U1 := simplexOpen U₀ (n + 1)
  let U0 := simplexOpen U₀ n
  let hU2 : IsAffineOpen U2.1 := simplexIsAffineOpen U₀ (n + 2)
  let hU1 : IsAffineOpen U1.1 := simplexIsAffineOpen U₀ (n + 1)
  let hU0 : IsAffineOpen U0.1 := simplexIsAffineOpen U₀ n
  let S₁ := Γ(Simplex X (n + 1), U1.1)
  let S₀ := Γ(Simplex X n, U0.1)
  let p_z : Spec S₂ := Spec.map (faceApp U₀ e12) q_z
  let P_z := p_z.asIdeal.map π_v
  have : p_v.asIdeal.IsPrime := p_v.isPrime
  have : p_z.asIdeal.IsPrime := p_z.isPrime
  have : IsDomain (S₂ ⧸ p_v.asIdeal) := Ideal.Quotient.isDomain p_v.asIdeal
  let t₁ : S₂ := baryU U₀ (n + 2) k₁
  let φ₁ : S₂ →+* S₁ := (faceApp U₀ k₁.succAboveEmb).hom
  let φ₂ : S₁ →+* S₀ := (faceApp U₀ k₂.succAboveEmb).hom
  obtain ⟨hsurj₁, hker₁⟩ := faceApp_surj_and_ker U₀ k₁
  have hφ_comp : (faceApp U₀ e12).hom = φ₂.comp φ₁ := by
    rw [← he_comp, faceApp_comp]; rfl
  have hpz_comap : p_z.asIdeal = (q_z.asIdeal.comap φ₂).comap φ₁ := by
    change q_z.asIdeal.comap (faceApp U₀ e12).hom = _
    rw [hφ_comp, Ideal.comap_comap]
  have hPz_comap_eq : P_z.comap π_v = p_z.asIdeal := by
    rw [Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, p_v.asIdeal.mk_ker, sup_eq_left.mpr hvz]
  have ha₁_ne : a₁ ≠ 0 := fun h0 =>
    baryU_notMem_of_admissible hv U₀ p_v hp_v k₁
      (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsLocalization.injective A P_z.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)))
  have hsq1 : Spec.map (faceApp U₀ k₁.succAboveEmb) ≫ hU2.fromSpec =
      hU1.fromSpec ≫ simplexFace X k₁.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU2 hU1 (simplexFace_preimage_open U₀ k₁.succAboveEmb).le
  have hsq2 : Spec.map (faceApp U₀ k₂.succAboveEmb) ≫ hU1.fromSpec =
      hU0.fromSpec ≫ simplexFace X k₂.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU1 hU0 (simplexFace_preimage_open U₀ k₂.succAboveEmb).le
  let Ia₁ : Ideal A := Ideal.span ({a₁} : Set A)
  have hM_fin : Ia₁.minimalPrimes.Finite := by
    let πa := Ideal.Quotient.mk Ia₁
    have : IsNoetherianRing (A ⧸ Ia₁) := inferInstance
    have hfinQ : (minimalPrimes (A ⧸ Ia₁)).Finite :=
      minimalPrimes.finite_of_isNoetherianRing (A ⧸ Ia₁)
    have himg : Ia₁.minimalPrimes ⊆ (fun q : Ideal (A ⧸ Ia₁) => q.comap πa) '' minimalPrimes (A ⧸ Ia₁) := by
      intro P hP
      have : P.IsPrime := hP.1.1
      have hcomap_P : (P.map πa).comap πa = P := by
        rw [Ideal.comap_map_of_surjective πa Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ia₁.mk_ker, sup_eq_left.mpr hP.1.2]
      refine ⟨P.map πa, ⟨⟨Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ia₁.mk_ker]; exact hP.1.2), bot_le⟩, fun Q hQ hle => ?_⟩, hcomap_P⟩
      have hQ_le : Ia₁ ≤ Q.comap πa := fun a ha => by
        change πa a ∈ Q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact Q.zero_mem
      have hP_le : P ≤ Q.comap πa := hP.2 ⟨hQ.1.comap πa, hQ_le⟩ (by
        rw [← hcomap_P]
        exact Ideal.comap_mono hle)
      calc P.map πa ≤ (Q.comap πa).map πa := Ideal.map_mono hP_le
        _ = Q := Ideal.map_comap_of_surjective πa Ideal.Quotient.mk_surjective Q
    exact (hfinQ.image _).subset himg
  let T_P : Finset (Ideal A) := hM_fin.toFinset
  have hP_props : ∀ P ∈ Ia₁.minimalPrimes,
      let p_w : Ideal S₂ := (P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v
      p_w.IsPrime ∧ p_v.asIdeal ≤ p_w ∧ p_w < p_z.asIdeal ∧ t₁ ∈ p_w := by
    intro P hP p_w
    have hP_prime : P.IsPrime := hP.1.1
    have hP_le_m : P ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hP_prime.ne_top
    have hP_ht : P.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes Ia₁ P hP
    have hP_ne_m : P ≠ IsLocalRing.maximalIdeal A := by
      intro heq
      rw [heq, hht] at hP_ht
      exact absurd hP_ht (by decide)
    have hpw_prime : p_w.IsPrime := (hP_prime.comap _).comap _
    have hvw : p_v.asIdeal ≤ p_w := fun s hs => by
      change algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v s) ∈ P
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
      exact P.zero_mem
    have hPA_le_Pz : P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A) ≤ P_z :=
      (Ideal.comap_mono hP_le_m).trans_eq (IsLocalization.AtPrime.under_maximalIdeal A P_z)
    have hwz_le : p_w ≤ p_z.asIdeal := by
      rw [← hPz_comap_eq]; exact Ideal.comap_mono hPA_le_Pz
    have hwz_ne : p_w ≠ p_z.asIdeal := by
      intro heq
      have hmap_eq : P.under (S₂ ⧸ p_v.asIdeal) = P_z := by
        calc P.under (S₂ ⧸ p_v.asIdeal)
            = p_w.map π_v := (Ideal.map_comap_of_surjective π_v Ideal.Quotient.mk_surjective _).symm
          _ = p_z.asIdeal.map π_v := by rw [heq]
          _ = P_z := rfl
      have hP_m : P = IsLocalRing.maximalIdeal A := by
        calc P = (P.under (S₂ ⧸ p_v.asIdeal)).map (algebraMap (S₂ ⧸ p_v.asIdeal) A) :=
              (IsLocalization.map_under P_z.primeCompl A P).symm
          _ = P_z.map (algebraMap (S₂ ⧸ p_v.asIdeal) A) := by rw [hmap_eq]
          _ = IsLocalRing.maximalIdeal A := IsLocalization.AtPrime.map_eq_maximalIdeal P_z A
      exact hP_ne_m hP_m
    have ht₁_pw : t₁ ∈ p_w := hP.1.2 (Ideal.subset_span rfl)
    exact ⟨hpw_prime, hvw, lt_of_le_of_ne hwz_le hwz_ne, ht₁_pw⟩
  let Φ : Ideal A → Simplex X (n + 1) := fun P =>
    if hP : P ∈ Ia₁.minimalPrimes then
      have hpr := hP_props P hP
      have hker_le : RingHom.ker φ₁ ≤ (P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v := by
        rw [hker₁, Ideal.span_le, Set.singleton_subset_iff]; exact hpr.2.2.2
      have : ((P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).IsPrime := hpr.1
      have hq_prime : (((P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).map φ₁).IsPrime :=
        Ideal.map_isPrime_of_surjective hsurj₁ hker_le
      hU1.fromSpec ⟨((P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).map φ₁, hq_prime⟩
    else simplexFace X k₂.succAboveEmb z
  have hΦ_inj : Set.InjOn Φ (T_P : Set (Ideal A)) := by
    intro P₁ hP₁ P₂ hP₂ hEq
    have h1 : P₁ ∈ Ia₁.minimalPrimes := hM_fin.mem_toFinset.mp hP₁
    have h2 : P₂ ∈ Ia₁.minimalPrimes := hM_fin.mem_toFinset.mp hP₂
    simp only [Φ, dif_pos h1, dif_pos h2] at hEq
    have hspec := hU1.fromSpec.isOpenEmbedding.injective hEq
    have hmap_eq : (((P₁.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).map φ₁) =
        (((P₂.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).map φ₁) :=
      congrArg PrimeSpectrum.asIdeal hspec
    have hker1 : RingHom.ker φ₁ ≤ (P₁.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v := by
      rw [hker₁, Ideal.span_le, Set.singleton_subset_iff]; exact (hP_props P₁ h1).2.2.2
    have hker2 : RingHom.ker φ₁ ≤ (P₂.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v := by
      rw [hker₁, Ideal.span_le, Set.singleton_subset_iff]; exact (hP_props P₂ h2).2.2.2
    have hpw_eq : (P₁.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v =
        (P₂.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v := by
      have hc := congrArg (Ideal.comap φ₁) hmap_eq
      rw [Ideal.comap_map_of_surjective φ₁ hsurj₁, Ideal.comap_map_of_surjective φ₁ hsurj₁,
        ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker1, sup_eq_left.mpr hker2] at hc
      exact hc
    have hD_eq : P₁.under (S₂ ⧸ p_v.asIdeal) = P₂.under (S₂ ⧸ p_v.asIdeal) := by
      have hm := congrArg (Ideal.map π_v) hpw_eq
      rw [Ideal.map_comap_of_surjective π_v Ideal.Quotient.mk_surjective,
        Ideal.map_comap_of_surjective π_v Ideal.Quotient.mk_surjective] at hm
      exact hm
    calc P₁ = (P₁.under (S₂ ⧸ p_v.asIdeal)).map (algebraMap (S₂ ⧸ p_v.asIdeal) A) :=
          (IsLocalization.map_under P_z.primeCompl A P₁).symm
      _ = (P₂.under (S₂ ⧸ p_v.asIdeal)).map (algebraMap (S₂ ⧸ p_v.asIdeal) A) := by rw [hD_eq]
      _ = P₂ := IsLocalization.map_under P_z.primeCompl A P₂
  have hsupp_sub : Function.support (fun w : Simplex X (n + 1) =>
      (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
        (faceMultiplicity r k₂.succAboveEmb w z : ℚ)) ⊆ (T_P.image Φ : Set (Simplex X (n + 1))) := by
    intro w hw
    have hne : (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
        (faceMultiplicity r k₂.succAboveEmb w z : ℚ) ≠ 0 := hw
    have hm1 : faceMultiplicity r k₁.succAboveEmb v w ≠ 0 := fun h => hne (by simp [h])
    have hm2 : faceMultiplicity r k₂.succAboveEmb w z ≠ 0 := fun h => hne (by simp [h])
    have hw_dim : DimensionIs (closureIdeal w).subscheme (r + (n + 1)) := face_dimension hm1
    have hcl_vw : simplexFace X k₁.succAboveEmb w ∈ closure ({v} : Set (Simplex X (n + 2))) := by
      unfold faceMultiplicity at hm1; dsimp only at hm1
      split_ifs at hm1 with h
      · have : w ∈ Set.range (pullback.snd (closureIdeal v).subschemeι (simplexFace X k₁.succAboveEmb)) := h.2
        rwa [range_face] at this
      · exact (hm1 rfl).elim
    have hcl_wz : simplexFace X k₂.succAboveEmb z ∈ closure ({w} : Set (Simplex X (n + 1))) := by
      unfold faceMultiplicity at hm2; dsimp only at hm2
      split_ifs at hm2 with h
      · have : z ∈ Set.range (pullback.snd (closureIdeal w).subschemeι (simplexFace X k₂.succAboveEmb)) := h.2
        rwa [range_face] at this
      · exact (hm2 rfl).elim
    have hz1U : simplexFace X k₂.succAboveEmb z ∈ U1.1 := by
      have hz0U : z ∈ U0.1 := by rw [← hq_z]; exact fromSpec_mem hU0 q_z
      rwa [simplexFace_preimage_open U₀ k₂.succAboveEmb] at hz0U
    have hwU : w ∈ U1.1 := by
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.mp hcl_wz U1.1 U1.1.isOpen hz1U
      rwa [Set.mem_singleton_iff.mp hu2] at hu1
    obtain ⟨q_w, hq_w⟩ : w ∈ Set.range hU1.fromSpec := by rwa [hU1.range_fromSpec]
    let p_w : Spec S₂ := Spec.map (faceApp U₀ k₁.succAboveEmb) q_w
    have : p_w.asIdeal.IsPrime := p_w.isPrime
    have hp_w_img : hU2.fromSpec p_w = simplexFace X k₁.succAboveEmb w := by
      have := congrArg (fun g : Spec S₁ ⟶ Simplex X (n + 2) => g q_w) hsq1
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, hq_w]
    have hvw : p_v.asIdeal ≤ p_w.asIdeal :=
      prime_le_of_mem_closure_fromSpec hU2 p_v p_w hp_v hp_w_img hcl_vw
    let q_z1 : Spec S₁ := Spec.map (faceApp U₀ k₂.succAboveEmb) q_z
    have hqz1_img : hU1.fromSpec q_z1 = simplexFace X k₂.succAboveEmb z := by
      have := congrArg (fun g : Spec S₀ ⟶ Simplex X (n + 1) => g q_z) hsq2
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, hq_z]
    have hqw_le_qz1 : q_w.asIdeal ≤ q_z1.asIdeal :=
      prime_le_of_mem_closure_fromSpec hU1 q_w q_z1 hq_w hqz1_img hcl_wz
    have hwz : p_w.asIdeal ≤ p_z.asIdeal := by
      rw [hpz_comap]; exact Ideal.comap_mono hqw_le_qz1
    have ht₁_pw : t₁ ∈ p_w.asIdeal := by
      change φ₁ t₁ ∈ q_w.asIdeal
      rw [show φ₁ t₁ = 0 from faceApp_baryU_zero U₀ k₁]
      exact q_w.asIdeal.zero_mem
    let P_w_D : Ideal (S₂ ⧸ p_v.asIdeal) := p_w.asIdeal.map π_v
    have hPwD_prime : P_w_D.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [p_v.asIdeal.mk_ker]; exact hvw)
    have hdisj : Disjoint (P_z.primeCompl : Set (S₂ ⧸ p_v.asIdeal)) (P_w_D : Set (S₂ ⧸ p_v.asIdeal)) :=
      Set.disjoint_left.mpr fun s hs hmem => hs (Ideal.map_mono hwz hmem)
    let P : Ideal A := P_w_D.map (algebraMap (S₂ ⧸ p_v.asIdeal) A)
    have hP_prime : P.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint P_z.primeCompl A P_w_D hPwD_prime hdisj
    have hP_under : P.under (S₂ ⧸ p_v.asIdeal) = P_w_D :=
      IsLocalization.under_map_of_isPrime_disjoint P_z.primeCompl A hPwD_prime hdisj
    have ha₁_P : a₁ ∈ P := Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht₁_pw)
    have hP_ne_m : P ≠ IsLocalRing.maximalIdeal A := by
      intro heq
      have hPwD_eq : P_w_D = P_z := by
        rw [← hP_under, heq]; exact IsLocalization.AtPrime.under_maximalIdeal A P_z
      have hpw_eq : p_w.asIdeal = p_z.asIdeal := by
        have hc := congrArg (Ideal.comap π_v) hPwD_eq
        rw [Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, p_v.asIdeal.mk_ker, sup_eq_left.mpr hvw, hPz_comap_eq] at hc
        exact hc
      have hqw_eq : q_w.asIdeal = q_z1.asIdeal := by
        have hm := congrArg (Ideal.map φ₁) hpw_eq
        have h1 : p_w.asIdeal.map φ₁ = q_w.asIdeal :=
          Ideal.map_comap_of_surjective φ₁ hsurj₁ q_w.asIdeal
        have h2 : p_z.asIdeal.map φ₁ = q_z1.asIdeal := by
          rw [hpz_comap]; exact Ideal.map_comap_of_surjective φ₁ hsurj₁ q_z1.asIdeal
        rw [h1, h2] at hm; exact hm
      have hw_eq : w = simplexFace X k₂.succAboveEmb z := by
        rw [← hq_w, ← hqz1_img]
        exact congrArg hU1.fromSpec (PrimeSpectrum.ext hqw_eq)
      obtain ⟨d, hd_eq, hd_dim⟩ := hw_dim
      have hdim_w : topologicalKrullDim (closureIdeal w).subscheme = (k_dim : WithBot ℕ∞) := by
        rw [← dim_closure_eq_subscheme, hw_eq, dim_closure_face_eq,
          dim_closure_eq_subscheme, hk_dim]
      rw [hdim_w] at hd_dim
      have hd_k : k_dim = d := by exact_mod_cast hd_dim
      omega
    have hP_min : P ∈ Ia₁.minimalPrimes := by
      refine ⟨⟨hP_prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha₁_P)⟩, fun Q hQ hQP => ?_⟩
      by_contra hnot
      have hlt1 : (⊥ : Ideal A) < Q := lt_of_le_of_ne bot_le fun heq =>
        ha₁_ne (Ideal.mem_bot.mp (heq ▸ hQ.2 (Ideal.subset_span rfl)))
      have hlt2 : Q < P := lt_of_le_of_ne hQP fun heq => hnot (heq ▸ le_rfl)
      have hlt3 : P < IsLocalRing.maximalIdeal A :=
        lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP_prime.ne_top) hP_ne_m
      have : Q.IsPrime := hQ.1
      have h1 : (⊥ : Ideal A).height + 1 ≤ Q.height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hlt1
      have h2 : Q.height + 1 ≤ P.height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hlt2
      have h3 : P.height + 1 ≤ (IsLocalRing.maximalIdeal A).height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hlt3
      have h3le : (3 : ℕ∞) ≤ (IsLocalRing.maximalIdeal A).height :=
        calc (3 : ℕ∞) = (0 + 1) + 1 + 1 := by norm_num
          _ ≤ ((⊥ : Ideal A).height + 1) + 1 + 1 := by gcongr; exact bot_le
          _ ≤ (Q.height + 1) + 1 := by gcongr
          _ ≤ P.height + 1 := by gcongr
          _ ≤ (IsLocalRing.maximalIdeal A).height := h3
      rw [hht] at h3le
      exact absurd h3le (by decide)
    rw [Finset.coe_image]
    refine ⟨P, hM_fin.mem_toFinset.mpr hP_min, ?_⟩
    simp only [Φ, dif_pos hP_min]
    rw [← hq_w]
    congr 1
    apply PrimeSpectrum.ext
    change ((P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).map φ₁ = q_w.asIdeal
    have hc1 : (P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v = p_w.asIdeal := by
      change (P.under (S₂ ⧸ p_v.asIdeal)).comap π_v = p_w.asIdeal
      rw [hP_under, Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, p_v.asIdeal.mk_ker, sup_eq_left.mpr hvw]
    rw [hc1]
    exact Ideal.map_comap_of_surjective φ₁ hsurj₁ q_w.asIdeal
  have hterm : ∀ P ∈ T_P,
      (faceMultiplicity r k₁.succAboveEmb v (Φ P) : ℚ) *
        (faceMultiplicity r k₂.succAboveEmb (Φ P) z : ℚ) =
      if hP : P ∈ Ia₁.minimalPrimes then
        have : P.IsPrime := hP.1.1
        have : (P.map (Ideal.Quotient.mk Ia₁)).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ia₁.mk_ker]; exact hP.1.2)
        ((Module.length (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))
          (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))).toNat : ℚ) *
        ((Module.length (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))
          (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))).toNat : ℚ)
      else 0 := by
    intro P hPT
    have hP : P ∈ Ia₁.minimalPrimes := hM_fin.mem_toFinset.mp hPT
    rw [dif_pos hP]
    have hpr := hP_props P hP
    have : P.IsPrime := hP.1.1
    have : ((P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).IsPrime := hpr.1
    have hker_le : RingHom.ker φ₁ ≤ (P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v := by
      rw [hker₁, Ideal.span_le, Set.singleton_subset_iff]; exact hpr.2.2.2
    have hq_prime : (((P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).map φ₁).IsPrime :=
      Ideal.map_isPrime_of_surjective hsurj₁ hker_le
    let q_w : Spec S₁ := ⟨((P.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v).map φ₁, hq_prime⟩
    have hΦP : Φ P = hU1.fromSpec q_w := dif_pos hP
    rw [hΦP]
    exact side_term_eq (A := A) hv hk_eq hk_dim U₀ e12 k₁ k₂ he_comp t₂ ht₂ p_v hp_v q_z hq_z
      P (hP.1.2 (Ideal.subset_span rfl)) hpr.2.1 hpr.2.2.1 q_w rfl
  have hlhs : (∑ᶠ w : Simplex X (n + 1),
      (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
        (faceMultiplicity r k₂.succAboveEmb w z : ℚ)) =
      ∑ w ∈ T_P.image Φ,
        (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
          (faceMultiplicity r k₂.succAboveEmb w z : ℚ) :=
    finsum_eq_sum_of_support_subset _ hsupp_sub
  have hrhs : (∑ᶠ P : Ideal A,
      if hP : P ∈ Ia₁.minimalPrimes then
        have : P.IsPrime := hP.1.1
        have : (P.map (Ideal.Quotient.mk Ia₁)).IsPrime :=
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ia₁.mk_ker]; exact hP.1.2)
        ((Module.length (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))
          (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))).toNat : ℚ) *
        ((Module.length (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))
          (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))).toNat : ℚ)
      else 0) =
      ∑ P ∈ T_P,
        if hP : P ∈ Ia₁.minimalPrimes then
          have : P.IsPrime := hP.1.1
          have : (P.map (Ideal.Quotient.mk Ia₁)).IsPrime :=
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rw [Ia₁.mk_ker]; exact hP.1.2)
          ((Module.length (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))
            (Localization.AtPrime (P.map (Ideal.Quotient.mk Ia₁)))).toNat : ℚ) *
          ((Module.length (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))
            (A ⧸ (P ⊔ Ideal.span ({a₂} : Set A)))).toNat : ℚ)
        else 0 := by
    apply finsum_eq_sum_of_support_subset
    intro P hP
    by_contra hnot
    apply hP
    dsimp only
    rw [dif_neg (fun h => hnot (hM_fin.mem_toFinset.mpr h))]
  rw [hlhs, Finset.sum_image hΦ_inj, hrhs]
  exact Finset.sum_congr rfl hterm

open Classical in
lemma side_eq_zero_of_height_ne_two
    {X : Scheme} {r : ℤ} {n : ℕ}
    {v : Simplex X (n + 2)} (hv : IsAdmissible r v)
    {z : Simplex X n} {k_dim : ℕ} (hk_eq : (k_dim : ℤ) = r + n)
    (hk_dim : topologicalKrullDim (closureIdeal z).subscheme = (k_dim : WithBot ℕ∞))
    (U₀ : X.affineOpens)
    (e12 : Fin (n + 1) ↪ Fin (n + 3))
    (k₁ : Fin (n + 3)) (k₂ : Fin (n + 2))
    (he_comp : k₂.succAboveEmb.trans k₁.succAboveEmb = e12)
    (p_v : Spec Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (hp_v : (simplexIsAffineOpen U₀ (n + 2)).fromSpec p_v = v)
    (q_z : Spec Γ(Simplex X n, (simplexOpen U₀ n).1))
    (hq_z : (simplexIsAffineOpen U₀ n).fromSpec q_z = z)
    (hvz : p_v.asIdeal ≤ (Spec.map (faceApp U₀ e12) q_z).asIdeal)
    {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra (Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1) ⧸ p_v.asIdeal) A]
    [((Spec.map (faceApp U₀ e12) q_z).asIdeal.map (Ideal.Quotient.mk p_v.asIdeal)).IsPrime]
    [IsLocalization.AtPrime A
      ((Spec.map (faceApp U₀ e12) q_z).asIdeal.map (Ideal.Quotient.mk p_v.asIdeal))]
    (hht_lt : (IsLocalRing.maximalIdeal A).height < 2) :
    (∑ᶠ w : Simplex X (n + 1),
      (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
        (faceMultiplicity r k₂.succAboveEmb w z : ℚ)) = 0 := by
  let S₂ := Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1)
  let π_v := Ideal.Quotient.mk p_v.asIdeal
  let p_z : Spec S₂ := Spec.map (faceApp U₀ e12) q_z
  let P_z := p_z.asIdeal.map π_v
  have : p_v.asIdeal.IsPrime := p_v.isPrime
  have : p_z.asIdeal.IsPrime := p_z.isPrime
  have : IsDomain (S₂ ⧸ p_v.asIdeal) := Ideal.Quotient.isDomain p_v.asIdeal
  let U2 := simplexOpen U₀ (n + 2)
  let U1 := simplexOpen U₀ (n + 1)
  let U0 := simplexOpen U₀ n
  let hU2 : IsAffineOpen U2.1 := simplexIsAffineOpen U₀ (n + 2)
  let hU1 : IsAffineOpen U1.1 := simplexIsAffineOpen U₀ (n + 1)
  let hU0 : IsAffineOpen U0.1 := simplexIsAffineOpen U₀ n
  let φ₁ := (faceApp U₀ k₁.succAboveEmb).hom
  let φ₂ := (faceApp U₀ k₂.succAboveEmb).hom
  obtain ⟨hsurj₁, _⟩ := faceApp_surj_and_ker U₀ k₁
  have hφ_comp : (faceApp U₀ e12).hom = φ₂.comp φ₁ := by
    rw [← he_comp, faceApp_comp]; rfl
  have hpz_comap : p_z.asIdeal = (q_z.asIdeal.comap φ₂).comap φ₁ := by
    change q_z.asIdeal.comap (faceApp U₀ e12).hom = _
    rw [hφ_comp, Ideal.comap_comap]
  have hPz_comap_eq : P_z.comap π_v = p_z.asIdeal := by
    rw [Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, p_v.asIdeal.mk_ker, sup_eq_left.mpr hvz]
  have hsq1 : Spec.map (faceApp U₀ k₁.succAboveEmb) ≫ hU2.fromSpec =
      hU1.fromSpec ≫ simplexFace X k₁.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU2 hU1 (simplexFace_preimage_open U₀ k₁.succAboveEmb).le
  have hsq2 : Spec.map (faceApp U₀ k₂.succAboveEmb) ≫ hU1.fromSpec =
      hU0.fromSpec ≫ simplexFace X k₂.succAboveEmb :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU1 hU0 (simplexFace_preimage_open U₀ k₂.succAboveEmb).le
  have hzero : ∀ w : Simplex X (n + 1),
      (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
        (faceMultiplicity r k₂.succAboveEmb w z : ℚ) = 0 := by
    intro w
    by_contra hne
    have hm1 : faceMultiplicity r k₁.succAboveEmb v w ≠ 0 := fun h => hne (by simp [h])
    have hm2 : faceMultiplicity r k₂.succAboveEmb w z ≠ 0 := fun h => hne (by simp [h])
    have hw_dim : DimensionIs (closureIdeal w).subscheme (r + (n + 1)) := face_dimension hm1
    have hcl_vw : simplexFace X k₁.succAboveEmb w ∈ closure ({v} : Set (Simplex X (n + 2))) := by
      unfold faceMultiplicity at hm1; dsimp only at hm1
      split_ifs at hm1 with h
      · have : w ∈ Set.range (pullback.snd (closureIdeal v).subschemeι (simplexFace X k₁.succAboveEmb)) := h.2
        rwa [range_face] at this
      · exact (hm1 rfl).elim
    have hcl_wz : simplexFace X k₂.succAboveEmb z ∈ closure ({w} : Set (Simplex X (n + 1))) := by
      unfold faceMultiplicity at hm2; dsimp only at hm2
      split_ifs at hm2 with h
      · have : z ∈ Set.range (pullback.snd (closureIdeal w).subschemeι (simplexFace X k₂.succAboveEmb)) := h.2
        rwa [range_face] at this
      · exact (hm2 rfl).elim
    have hz1U : simplexFace X k₂.succAboveEmb z ∈ U1.1 := by
      have hz0U : z ∈ U0.1 := by rw [← hq_z]; exact fromSpec_mem hU0 q_z
      rwa [simplexFace_preimage_open U₀ k₂.succAboveEmb] at hz0U
    have hwU : w ∈ U1.1 := by
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.mp hcl_wz U1.1 U1.1.isOpen hz1U
      rwa [Set.mem_singleton_iff.mp hu2] at hu1
    obtain ⟨q_w, hq_w⟩ : w ∈ Set.range hU1.fromSpec := by rwa [hU1.range_fromSpec]
    let p_w : Spec S₂ := Spec.map (faceApp U₀ k₁.succAboveEmb) q_w
    have : p_w.asIdeal.IsPrime := p_w.isPrime
    have hp_w_img : hU2.fromSpec p_w = simplexFace X k₁.succAboveEmb w := by
      have := congrArg (fun g : Spec _ ⟶ Simplex X (n + 2) => g q_w) hsq1
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, hq_w]
    have hvw : p_v.asIdeal ≤ p_w.asIdeal :=
      prime_le_of_mem_closure_fromSpec hU2 p_v p_w hp_v hp_w_img hcl_vw
    let q_z1 : Spec _ := Spec.map (faceApp U₀ k₂.succAboveEmb) q_z
    have hqz1_img : hU1.fromSpec q_z1 = simplexFace X k₂.succAboveEmb z := by
      have := congrArg (fun g : Spec _ ⟶ Simplex X (n + 1) => g q_z) hsq2
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, hq_z]
    have hqw_le_qz1 : q_w.asIdeal ≤ q_z1.asIdeal :=
      prime_le_of_mem_closure_fromSpec hU1 q_w q_z1 hq_w hqz1_img hcl_wz
    have hwz : p_w.asIdeal ≤ p_z.asIdeal := by
      rw [hpz_comap]; exact Ideal.comap_mono hqw_le_qz1
    have ht₁_pw : baryU U₀ (n + 2) k₁ ∈ p_w.asIdeal := by
      change φ₁ (baryU U₀ (n + 2) k₁) ∈ q_w.asIdeal
      rw [show φ₁ (baryU U₀ (n + 2) k₁) = 0 from faceApp_baryU_zero U₀ k₁]
      exact q_w.asIdeal.zero_mem
    let P_w_D := p_w.asIdeal.map π_v
    have hPwD_prime : P_w_D.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [p_v.asIdeal.mk_ker]; exact hvw)
    have hdisj : Disjoint (P_z.primeCompl : Set (S₂ ⧸ p_v.asIdeal)) (P_w_D : Set (S₂ ⧸ p_v.asIdeal)) :=
      Set.disjoint_left.mpr fun s hs hmem => hs (Ideal.map_mono hwz hmem)
    let P : Ideal A := P_w_D.map (algebraMap (S₂ ⧸ p_v.asIdeal) A)
    have hP_prime : P.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint P_z.primeCompl A P_w_D hPwD_prime hdisj
    have hP_under : P.under (S₂ ⧸ p_v.asIdeal) = P_w_D :=
      IsLocalization.under_map_of_isPrime_disjoint P_z.primeCompl A hPwD_prime hdisj
    have ha₁_ne : algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v (baryU U₀ (n + 2) k₁)) ≠ 0 := fun h0 =>
      baryU_notMem_of_admissible hv U₀ p_v hp_v k₁
        (Ideal.Quotient.eq_zero_iff_mem.mp
          (IsLocalization.injective A P_z.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)))
    have hlt1 : (⊥ : Ideal A) < P := lt_of_le_of_ne bot_le fun heq =>
      ha₁_ne (Ideal.mem_bot.mp (heq ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht₁_pw)))
    have hP_ne_m : P ≠ IsLocalRing.maximalIdeal A := by
      intro heq
      have hPwD_eq : P_w_D = P_z := by
        rw [← hP_under, heq]; exact IsLocalization.AtPrime.under_maximalIdeal A P_z
      have hpw_eq : p_w.asIdeal = p_z.asIdeal := by
        have hc := congrArg (Ideal.comap π_v) hPwD_eq
        rw [Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, p_v.asIdeal.mk_ker, sup_eq_left.mpr hvw, hPz_comap_eq] at hc
        exact hc
      have hqw_eq : q_w.asIdeal = q_z1.asIdeal := by
        have hm := congrArg (Ideal.map φ₁) hpw_eq
        have h1 : p_w.asIdeal.map φ₁ = q_w.asIdeal :=
          Ideal.map_comap_of_surjective φ₁ hsurj₁ q_w.asIdeal
        have h2 : p_z.asIdeal.map φ₁ = q_z1.asIdeal := by
          rw [hpz_comap]; exact Ideal.map_comap_of_surjective φ₁ hsurj₁ q_z1.asIdeal
        rw [h1, h2] at hm; exact hm
      have hw_eq : w = simplexFace X k₂.succAboveEmb z := by
        rw [← hq_w, ← hqz1_img]
        exact congrArg hU1.fromSpec (PrimeSpectrum.ext hqw_eq)
      obtain ⟨d, hd_eq, hd_dim⟩ := hw_dim
      have hdim_w : topologicalKrullDim (closureIdeal w).subscheme = (k_dim : WithBot ℕ∞) := by
        rw [← dim_closure_eq_subscheme, hw_eq, dim_closure_face_eq,
          dim_closure_eq_subscheme, hk_dim]
      rw [hdim_w] at hd_dim
      have hd_k : k_dim = d := by exact_mod_cast hd_dim
      omega
    have hlt2 : P < IsLocalRing.maximalIdeal A :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP_prime.ne_top) hP_ne_m
    have h2le : (2 : ℕ∞) ≤ (IsLocalRing.maximalIdeal A).height :=
      calc (2 : ℕ∞) = (0 + 1) + 1 := by norm_num
        _ ≤ ((⊥ : Ideal A).height + 1) + 1 := by gcongr; exact bot_le
        _ ≤ P.height + 1 := by gcongr; exact Ideal.height_add_one_le_of_lt_of_isPrime hlt1
        _ ≤ (IsLocalRing.maximalIdeal A).height := Ideal.height_add_one_le_of_lt_of_isPrime hlt2
    exact not_le.mpr hht_lt h2le
  simp [hzero]

open Classical in
lemma h1_of_atPrime
    {X : Scheme} [IsLocallyNoetherian X] {r : ℤ} {n : ℕ}
    {v : Simplex X (n + 2)} (hv : IsAdmissible r v)
    {z : Simplex X n} {k_dim : ℕ} (hk_eq : (k_dim : ℤ) = r + n)
    (hk_dim : topologicalKrullDim (closureIdeal z).subscheme = (k_dim : WithBot ℕ∞))
    {i j : Fin (n + 2)} (hij : i ≤ j)
    (U₀ : X.affineOpens)
    (p_v : Spec Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1))
    (hp_v : (simplexIsAffineOpen U₀ (n + 2)).fromSpec p_v = v)
    (q_z : Spec Γ(Simplex X n, (simplexOpen U₀ n).1))
    (hq_z : (simplexIsAffineOpen U₀ n).fromSpec q_z = z)
    (hvz : p_v.asIdeal ≤
      (Spec.map (faceApp U₀ (i.succAboveEmb.trans j.succ.succAboveEmb)) q_z).asIdeal)
    {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra (Γ(Simplex X (n + 2), (simplexOpen U₀ (n + 2)).1) ⧸ p_v.asIdeal) A]
    [((Spec.map (faceApp U₀ (i.succAboveEmb.trans j.succ.succAboveEmb)) q_z).asIdeal.map
      (Ideal.Quotient.mk p_v.asIdeal)).IsPrime]
    [IsLocalization.AtPrime A
      ((Spec.map (faceApp U₀ (i.succAboveEmb.trans j.succ.succAboveEmb)) q_z).asIdeal.map
        (Ideal.Quotient.mk p_v.asIdeal))] :
    (∑ᶠ w : Simplex X (n + 1),
      (faceMultiplicity r j.succ.succAboveEmb v w : ℚ) *
        (faceMultiplicity r i.succAboveEmb w z : ℚ)) =
    ∑ᶠ w : Simplex X (n + 1),
      (faceMultiplicity r i.castSucc.succAboveEmb v w : ℚ) *
        (faceMultiplicity r j.succAboveEmb w z : ℚ) := by
  let e12 : Fin (n + 1) ↪ Fin (n + 3) := i.succAboveEmb.trans j.succ.succAboveEmb
  have he_comm : j.succAboveEmb.trans i.castSucc.succAboveEmb = e12 :=
    (succAboveEmb_comm hij).symm
  let U2 := simplexOpen U₀ (n + 2)
  let U0 := simplexOpen U₀ n
  let hU2 : IsAffineOpen U2.1 := simplexIsAffineOpen U₀ (n + 2)
  let hU0 : IsAffineOpen U0.1 := simplexIsAffineOpen U₀ n
  let S₂ := Γ(Simplex X (n + 2), U2.1)
  have hsq12 : Spec.map (faceApp U₀ e12) ≫ hU2.fromSpec = hU0.fromSpec ≫ simplexFace X e12 :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU2 hU0 (simplexFace_preimage_open U₀ e12).le
  let p_z : Spec S₂ := Spec.map (faceApp U₀ e12) q_z
  have : p_v.asIdeal.IsPrime := p_v.isPrime
  have : p_z.asIdeal.IsPrime := p_z.isPrime
  let π_v := Ideal.Quotient.mk p_v.asIdeal
  let P_z := p_z.asIdeal.map π_v
  have : IsDomain (S₂ ⧸ p_v.asIdeal) := Ideal.Quotient.isDomain p_v.asIdeal
  let t_x : S₂ := baryU U₀ (n + 2) i.castSucc
  let t_y : S₂ := baryU U₀ (n + 2) j.succ
  let x : A := algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v t_x)
  let y : A := algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v t_y)
  have htx_face : (faceApp U₀ j.succ.succAboveEmb).hom t_x = baryU U₀ (n + 1) i := by
    change faceApp U₀ j.succ.succAboveEmb (baryU U₀ (n + 2) i.castSucc) = baryU U₀ (n + 1) i
    rw [← succAbove_j_succ_apply_i hij]
    exact faceApp_baryU_apply U₀ j.succ.succAboveEmb i
  have hty_face : (faceApp U₀ i.castSucc.succAboveEmb).hom t_y = baryU U₀ (n + 1) j := by
    change faceApp U₀ i.castSucc.succAboveEmb (baryU U₀ (n + 2) j.succ) = baryU U₀ (n + 1) j
    rw [← succAbove_i_castSucc_apply_j hij]
    exact faceApp_baryU_apply U₀ i.castSucc.succAboveEmb j
  obtain ⟨hsurj12, hker12⟩ := faceApp_comp_surj_and_ker U₀ j.succ i t_x htx_face
  have hx0 : x ≠ 0 := fun h0 =>
    baryU_notMem_of_admissible hv U₀ p_v hp_v i.castSucc
      (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsLocalization.injective A P_z.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)))
  have hy0 : y ≠ 0 := fun h0 =>
    baryU_notMem_of_admissible hv U₀ p_v hp_v j.succ
      (Ideal.Quotient.eq_zero_iff_mem.mp
        (IsLocalization.injective A P_z.primeCompl_le_nonZeroDivisors (h0.trans (map_zero _).symm)))
  have htx_z : t_x ∈ p_z.asIdeal := by
    have hmem : t_x ∈ RingHom.ker (faceApp U₀ e12).hom := by
      rw [hker12]; exact Ideal.subset_span (Set.mem_insert _ _)
    change (faceApp U₀ e12).hom t_x ∈ q_z.asIdeal
    rw [RingHom.mem_ker.mp hmem]; exact q_z.asIdeal.zero_mem
  have hty_z : t_y ∈ p_z.asIdeal := by
    have hmem : t_y ∈ RingHom.ker (faceApp U₀ e12).hom := by
      rw [hker12]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    change (faceApp U₀ e12).hom t_y ∈ q_z.asIdeal
    rw [RingHom.mem_ker.mp hmem]; exact q_z.asIdeal.zero_mem
  have hx_m : x ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P_z A]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ htx_z)
  have hy_m : y ∈ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P_z A]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hty_z)
  have hPz_comap_eq : P_z.comap π_v = p_z.asIdeal := by
    rw [Ideal.comap_map_of_surjective π_v Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, p_v.asIdeal.mk_ker, sup_eq_left.mpr hvz]
  have hmin : IsLocalRing.maximalIdeal A ∈ (Ideal.span ({x, y} : Set A)).minimalPrimes := by
    refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, Ideal.span_le.mpr ?_⟩, fun Q hQ hQm => ?_⟩
    · intro a ha; rcases ha with rfl | rfl <;> assumption
    · by_contra hnot
      have hQ_ne_m : Q ≠ IsLocalRing.maximalIdeal A := fun heq => hnot (heq ▸ le_rfl)
      have hQ_prime : Q.IsPrime := hQ.1
      let p_u : Ideal S₂ := (Q.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A)).comap π_v
      have hpu_prime : p_u.IsPrime := (hQ_prime.comap _).comap _
      have hvu : p_v.asIdeal ≤ p_u := fun s hs => by
        change algebraMap (S₂ ⧸ p_v.asIdeal) A (π_v s) ∈ Q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
        exact Q.zero_mem
      have hQA_le_Pz : Q.comap (algebraMap (S₂ ⧸ p_v.asIdeal) A) ≤ P_z :=
        (Ideal.comap_mono hQm).trans_eq (IsLocalization.AtPrime.under_maximalIdeal A P_z)
      have huz_le : p_u ≤ p_z.asIdeal := by
        rw [← hPz_comap_eq]; exact Ideal.comap_mono hQA_le_Pz
      have huz_ne : p_u ≠ p_z.asIdeal := by
        intro heq
        have hmap : Q.under (S₂ ⧸ p_v.asIdeal) = P_z := by
          calc Q.under (S₂ ⧸ p_v.asIdeal)
              = p_u.map π_v := (Ideal.map_comap_of_surjective π_v Ideal.Quotient.mk_surjective _).symm
            _ = p_z.asIdeal.map π_v := by rw [heq]
            _ = P_z := rfl
        have hQ_m : Q = IsLocalRing.maximalIdeal A := by
          calc Q = (Q.under (S₂ ⧸ p_v.asIdeal)).map (algebraMap (S₂ ⧸ p_v.asIdeal) A) :=
                (IsLocalization.map_under P_z.primeCompl A Q).symm
            _ = P_z.map (algebraMap (S₂ ⧸ p_v.asIdeal) A) := by rw [hmap]
            _ = IsLocalRing.maximalIdeal A := IsLocalization.AtPrime.map_eq_maximalIdeal P_z A
        exact hQ_ne_m hQ_m
      have hker12_le : RingHom.ker (faceApp U₀ e12).hom ≤ p_u := by
        rw [hker12, Ideal.span_le]
        intro a ha
        rcases ha with rfl | rfl
        · exact hQ.2 (Ideal.subset_span (Set.mem_insert _ _))
        · exact hQ.2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
      have hqu_prime : (p_u.map (faceApp U₀ e12).hom).IsPrime :=
        Ideal.map_isPrime_of_surjective hsurj12 hker12_le
      let q_u : Spec Γ(Simplex X n, U0.1) := ⟨p_u.map (faceApp U₀ e12).hom, hqu_prime⟩
      have hqu_comap : q_u.asIdeal.comap (faceApp U₀ e12).hom = p_u := by
        change (p_u.map (faceApp U₀ e12).hom).comap (faceApp U₀ e12).hom = p_u
        rw [Ideal.comap_map_of_surjective _ hsurj12, ← RingHom.ker_eq_comap_bot,
          sup_eq_left.mpr hker12_le]
      have hqu_le_qz : q_u.asIdeal ≤ q_z.asIdeal := by
        change p_u.map (faceApp U₀ e12).hom ≤ q_z.asIdeal
        rw [Ideal.map_le_iff_le_comap]; exact huz_le
      have hqu_ne_qz : q_u.asIdeal ≠ q_z.asIdeal := fun heq => huz_ne (by
        have := congrArg (Ideal.comap (faceApp U₀ e12).hom) heq
        rwa [hqu_comap] at this)
      let u : Simplex X n := hU0.fromSpec q_u
      have hz_in_u : z ∈ closure ({u} : Set (Simplex X n)) :=
        mem_closure_fromSpec_of_prime_le hU0 q_u q_z rfl hq_z hqu_le_qz
      have hcl_ssub : closure ({z} : Set (Simplex X n)) ⊂ closure ({u} : Set (Simplex X n)) := by
        refine ssubset_iff_subset_ne.mpr ⟨closure_minimal (Set.singleton_subset_iff.mpr hz_in_u) isClosed_closure,
          fun heq => hqu_ne_qz (le_antisymm hqu_le_qz ?_)⟩
        have hu_in : u ∈ closure ({z} : Set (Simplex X n)) := by rw [heq]; exact subset_closure rfl
        exact prime_le_of_mem_closure_fromSpec hU0 q_z q_u hq_z rfl hu_in
      let p_u_spec : Spec S₂ := Spec.map (faceApp U₀ e12) q_u
      have hpu_img : hU2.fromSpec p_u_spec = simplexFace X e12 u := by
        have := congrArg (fun g : Spec _ ⟶ Simplex X (n + 2) => g q_u) hsq12
        simpa [Scheme.Hom.comp_apply] using this
      have hfu_v : simplexFace X e12 u ∈ closure ({v} : Set (Simplex X (n + 2))) :=
        mem_closure_fromSpec_of_prime_le hU2 p_v p_u_spec hp_v hpu_img
          (show p_v.asIdeal ≤ p_u_spec.asIdeal by
            change p_v.asIdeal ≤ q_u.asIdeal.comap (faceApp U₀ e12).hom
            rw [hqu_comap]; exact hvu)
      have hdim_lo : ((k_dim + 1 : ℕ) : WithBot ℕ∞) ≤
          topologicalKrullDim (closure ({u} : Set (Simplex X n))) := by
        apply topologicalKrullDim_succ_le_of_ssubset
          isIrreducible_singleton.closure isClosed_closure
          isIrreducible_singleton.closure isClosed_closure hcl_ssub
        rw [dim_closure_eq_subscheme, hk_dim]
      have hsub_pre : closure ({u} : Set (Simplex X n)) ⊆
          (simplexFace X e12) ⁻¹' closure ({v} : Set (Simplex X (n + 2))) :=
        closure_minimal (Set.singleton_subset_iff.mpr hfu_v)
          (isClosed_closure.preimage (simplexFace X e12).continuous)
      have hle_face : ((k_dim + 1 : ℕ) : WithBot ℕ∞) ≤
          topologicalKrullDim (faceIntersection e12 v) := by
        rw [dim_faceIntersection_eq_preimage]
        exact hdim_lo.trans (topologicalKrullDim_le_of_subset hsub_pre)
      rcases hv.2 n e12 with hemp | ⟨d', hd'_le, hd'_dim⟩
      · have : u ∈ Set.range (pullback.snd (closureIdeal v).subschemeι (simplexFace X e12)) := by
          rw [range_face]; exact hfu_v
        obtain ⟨y0, _⟩ := this
        exact (hemp.false y0).elim
      · rw [hd'_dim] at hle_face
        have hbad : k_dim + 1 ≤ d' := by exact_mod_cast hle_face
        omega
  have hht_le : (IsLocalRing.maximalIdeal A).height ≤ 2 := by
    have hfin : ({x, y} : Finset A).card ≤ 2 := Finset.card_le_two
    have hspan : (Ideal.span (({x, y} : Finset A) : Set A)) = Ideal.span ({x, y} : Set A) := by
      simp
    have hkrull := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := ({x, y} : Finset A))
      (by rwa [hspan])
    exact hkrull.trans (by exact_mod_cast hfin)
  by_cases hht : (IsLocalRing.maximalIdeal A).height = 2
  · have h1 := side_eq_commalg (A := A) hv hk_eq hk_dim U₀ e12 j.succ i rfl t_x htx_face p_v hp_v q_z hq_z hvz hht
    have h2 := side_eq_commalg (A := A) hv hk_eq hk_dim U₀ e12 i.castSucc j he_comm t_y hty_face p_v hp_v q_z hq_z hvz hht
    have h3 := commalg_intersection_symm hx0 hy0 hx_m hy_m hmin hht
    exact h1.trans (h3.trans h2.symm)
  · have hht_lt : (IsLocalRing.maximalIdeal A).height < 2 := lt_of_le_of_ne hht_le hht
    have h1 := side_eq_zero_of_height_ne_two (A := A) hv hk_eq hk_dim U₀ e12 j.succ i rfl p_v hp_v q_z hq_z hvz hht_lt
    have h2 := side_eq_zero_of_height_ne_two (A := A) hv hk_eq hk_dim U₀ e12 i.castSucc j he_comm p_v hp_v q_z hq_z hvz hht_lt
    exact h1.trans h2.symm

end

end ParshinPart3

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OMA.S_wp_parshin_s_conjecture OMA.R_wp_parshin_s_conjecture_R2
open ParshinPart1 ParshinPart2A ParshinPart2B ParshinPart3
open scoped AlgebraicGeometry BigOperators

theorem OMA.solution : OMA.R_wp_parshin_s_conjecture_R2.H1 := by
  classical
  intro K _ _ X f hsm hp r n v hv z i j hij
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian (Simplex X (n + 2)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Simplex X (n + 2) ↘ X)
  -- Case 1: z does not have dimension r + n
  by_cases hz_dim : DimensionIs (closureIdeal z).subscheme (r + n)
  swap
  · have hzero : ∀ (e : Fin (n + 1) ↪ Fin (n + 2)) (w : Simplex X (n + 1)),
        faceMultiplicity r e w z = 0 := fun e w =>
      Classical.byContradiction fun hne => hz_dim (face_dimension hne)
    simp [hzero]
  obtain ⟨k_dim, hk_eq, hk_dim⟩ := hz_dim
  let e12 : Fin (n + 1) ↪ Fin (n + 3) := i.succAboveEmb.trans j.succ.succAboveEmb
  have he_comm : j.succAboveEmb.trans i.castSucc.succAboveEmb = e12 :=
    (succAboveEmb_comm hij).symm
  let z' : Simplex X (n + 2) := simplexFace X e12 z
  -- Case 2: z' ∉ closure {v}
  by_cases hz'v : z' ∈ closure ({v} : Set (Simplex X (n + 2)))
  swap
  · have hzero_side : ∀ (k₁ : Fin (n + 3)) (k₂ : Fin (n + 2)),
        k₂.succAboveEmb.trans k₁.succAboveEmb = e12 →
        ∀ w : Simplex X (n + 1),
          (faceMultiplicity r k₁.succAboveEmb v w : ℚ) *
            (faceMultiplicity r k₂.succAboveEmb w z : ℚ) = 0 := by
      intro k₁ k₂ hec w
      by_contra hne
      have hm1 : faceMultiplicity r k₁.succAboveEmb v w ≠ 0 := fun h => hne (by simp [h])
      have hm2 : faceMultiplicity r k₂.succAboveEmb w z ≠ 0 := fun h => hne (by simp [h])
      have h1 : simplexFace X k₁.succAboveEmb w ∈ closure ({v} : Set (Simplex X (n + 2))) := by
        unfold faceMultiplicity at hm1; dsimp only at hm1
        split_ifs at hm1 with h
        · have : w ∈ Set.range (pullback.snd (closureIdeal v).subschemeι (simplexFace X k₁.succAboveEmb)) := h.2
          rwa [range_face] at this
        · exact (hm1 rfl).elim
      have h2 : simplexFace X k₂.succAboveEmb z ∈ closure ({w} : Set (Simplex X (n + 1))) := by
        unfold faceMultiplicity at hm2; dsimp only at hm2
        split_ifs at hm2 with h
        · have : z ∈ Set.range (pullback.snd (closureIdeal w).subschemeι (simplexFace X k₂.succAboveEmb)) := h.2
          rwa [range_face] at this
        · exact (hm2 rfl).elim
      have h3 : simplexFace X k₁.succAboveEmb (simplexFace X k₂.succAboveEmb z) ∈
          closure ({v} : Set (Simplex X (n + 2))) := by
        have hsub : simplexFace X k₁.succAboveEmb '' closure ({w} : Set _) ⊆ closure ({v} : Set _) :=
          (image_closure_subset_closure_image (simplexFace X k₁.succAboveEmb).continuous).trans
            (closure_minimal (by rw [Set.image_singleton]; exact Set.singleton_subset_iff.mpr h1)
              isClosed_closure)
        exact hsub ⟨_, h2, rfl⟩
      have hcomp_pt : simplexFace X k₁.succAboveEmb (simplexFace X k₂.succAboveEmb z) = z' := by
        have := congrArg (fun g : Simplex X n ⟶ Simplex X (n + 2) => g z)
          ((simplexFace_comp X k₂.succAboveEmb k₁.succAboveEmb).trans (by rw [hec]))
        simpa [Scheme.Hom.comp_apply] using this
      exact hz'v (hcomp_pt ▸ h3)
    simp [hzero_side j.succ i rfl, hzero_side i.castSucc j he_comm]
  -- Pick affine open U₀ of X containing (Simplex X n ↘ X) z
  obtain ⟨_, ⟨U₀_open, hU₀, rfl⟩, hzU₀, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((Simplex X n ↘ X) z)) isOpen_univ
  let U₀ : X.affineOpens := ⟨U₀_open, hU₀⟩
  let U2 := simplexOpen U₀ (n + 2)
  let U0 := simplexOpen U₀ n
  let hU2 : IsAffineOpen U2.1 := simplexIsAffineOpen U₀ (n + 2)
  let hU0 : IsAffineOpen U0.1 := simplexIsAffineOpen U₀ n
  have hzU : z ∈ U0.1 := hzU₀
  have hz'U : z' ∈ U2.1 := by
    have : z ∈ (simplexFace X e12) ⁻¹ᵁ U2.1 := by
      rwa [← simplexFace_preimage_open U₀ e12]
    exact this
  have hvU : v ∈ U2.1 := by
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.mp hz'v U2.1 U2.1.isOpen hz'U
    rwa [Set.mem_singleton_iff.mp hu2] at hu1
  obtain ⟨p_v, hp_v⟩ : v ∈ Set.range hU2.fromSpec := by rwa [hU2.range_fromSpec]
  obtain ⟨q_z, hq_z⟩ : z ∈ Set.range hU0.fromSpec := by rwa [hU0.range_fromSpec]
  let S₂ := Γ(Simplex X (n + 2), U2.1)
  have : IsNoetherianRing S₂ := IsLocallyNoetherian.component_noetherian U2
  have hsq12 : Spec.map (faceApp U₀ e12) ≫ hU2.fromSpec = hU0.fromSpec ≫ simplexFace X e12 :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hU2 hU0 (simplexFace_preimage_open U₀ e12).le
  let p_z : Spec S₂ := Spec.map (faceApp U₀ e12) q_z
  have : p_v.asIdeal.IsPrime := p_v.isPrime
  have : p_z.asIdeal.IsPrime := p_z.isPrime
  have hp_z_img : hU2.fromSpec p_z = z' := by
    have := congrArg (fun g : Spec _ ⟶ Simplex X (n + 2) => g q_z) hsq12
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, hq_z]
  have hvz : p_v.asIdeal ≤ p_z.asIdeal :=
    prime_le_of_mem_closure_fromSpec hU2 p_v p_z hp_v hp_z_img hz'v
  let π_v := Ideal.Quotient.mk p_v.asIdeal
  let P_z := p_z.asIdeal.map π_v
  have hPz_prime : P_z.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [p_v.asIdeal.mk_ker]; exact hvz)
  let A := Localization.AtPrime P_z
  have : IsDomain (S₂ ⧸ p_v.asIdeal) := Ideal.Quotient.isDomain p_v.asIdeal
  have : IsNoetherianRing (S₂ ⧸ p_v.asIdeal) := inferInstance
  have : IsDomain A := IsLocalization.isDomain_localization P_z.primeCompl_le_nonZeroDivisors
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing P_z.primeCompl A inferInstance
  exact h1_of_atPrime (A := A) hv hk_eq hk_dim hij U₀ p_v hp_v q_z hq_z hvz

