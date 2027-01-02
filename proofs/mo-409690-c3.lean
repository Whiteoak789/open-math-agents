import OMAStatements.S_mo_409690_c3
import Mathlib

open scoped RestrictedProduct
open OMA.S_mo_409690_c3

private lemma baer_QZ : Module.Baer ℤ QZ := by
  intro J φ
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal J
  by_cases hd0 : d = 0
  · refine ⟨0, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (hd ▸ hx)
    have hx0 : x = 0 := by
      rw [hd0, smul_zero] at hz
      exact hz.symm
    have hsub0 : (⟨x, hx⟩ : J) = 0 := Subtype.ext hx0
    rw [hsub0, map_zero]
    rfl
  · have hdJ : d ∈ J := by
      rw [hd]
      exact Submodule.subset_span (Set.mem_singleton d)
    let q : QZ := DivisibleBy.div (φ ⟨d, hdJ⟩) d
    have hq : d • q = φ ⟨d, hdJ⟩ := DivisibleBy.div_cancel _ hd0
    refine ⟨LinearMap.toSpanSingleton ℤ QZ q, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (hd ▸ hx)
    have hsub : (⟨x, hx⟩ : J) = z • (⟨d, hdJ⟩ : J) :=
      Subtype.ext (by simpa using hz.symm)
    rw [hsub, map_zsmul, ← hq]
    change x • q = z • d • q
    rw [← mul_smul, ← smul_eq_mul, hz]

private lemma finite_nsmul_eq_zero_QZ (n : ℕ) (hn : 0 < n) :
    {q : QZ | n • q = 0}.Finite := by
  refine (Set.finite_range (fun m : Fin n => (((m : ℕ) : ℚ) / (n : ℚ) : QZ))).subset ?_
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H r =>
    have hzero : (((n : ℚ) * r : ℚ) : QZ) = 0 := by
      have : n • (r : QZ) = ((n • r : ℚ) : QZ) := rfl
      rw [← nsmul_eq_mul, ← this]
      exact hq
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hzero
    obtain ⟨k, hk⟩ := hzero
    have hk' : (k : ℚ) = (n : ℚ) * r := by
      have : k • (1 : ℚ) = (k : ℚ) := by simp
      linarith
    have hn_ne : (n : ℤ) ≠ 0 := by omega
    have hmod_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn_ne
    have hmod_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
    let m : Fin n := ⟨(k % (n : ℤ)).toNat, by omega⟩
    refine ⟨m, ?_⟩
    have hm_val : ((m : ℕ) : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hdiv : r - ((m : ℕ) : ℚ) / (n : ℚ) = ((k / (n : ℤ) : ℤ) : ℚ) := by
      have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdm : (k : ℚ) = (n : ℚ) * ((k / (n : ℤ) : ℤ) : ℚ) + ((m : ℕ) : ℚ) := by
        have := Int.mul_ediv_add_emod k (n : ℤ)
        rw [← hm_val] at this
        exact_mod_cast this.symm
      field_simp [hnQ]
      linarith
    apply eq_of_sub_eq_zero
    have hsub : ((((m : ℕ) : ℚ) / (n : ℚ) : ℚ) : QZ) - (r : QZ) =
        (((((m : ℕ) : ℚ) / (n : ℚ) - r : ℚ)) : QZ) := rfl
    rw [hsub, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-(k / (n : ℤ)), ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith

private lemma continuous_sub_const_localProduct {I : Type}
    (L : I → Type) [∀ i, AddCommGroup (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, DiscreteTopology (L i)]
    (U : ∀ i, AddSubgroup (L i)) (p : LocalProduct L U) :
    Continuous (fun x : LocalProduct L U => x - p) := by
  rw [RestrictedProduct.continuous_dom]
  intro S hS
  have hpS : Filter.cofinite ≤ Filter.principal {i | p i ∈ U i} :=
    Filter.le_principal_iff.mpr p.2
  have hT : Filter.cofinite ≤ Filter.principal (S ∩ {i | p i ∈ U i}) := by
    rw [← Filter.inf_principal]
    exact le_inf hS hpS
  let g : (Πʳ i, [L i, U i]_[Filter.principal S]) →
      (Πʳ i, [L i, U i]_[Filter.principal (S ∩ {i | p i ∈ U i})]) :=
    fun x => ⟨fun i => x i - p i, by
      rw [Filter.eventually_principal]
      rintro i ⟨hiS, hip⟩
      exact (U i).sub_mem (Filter.eventually_principal.mp x.2 i hiS) hip⟩
  have hg : Continuous g := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    exact continuous_pi fun i =>
      (continuous_id.sub continuous_const).comp (RestrictedProduct.continuous_eval i)
  exact (RestrictedProduct.continuous_inclusion hT).comp hg

private lemma disc_of_isOpen_subgroup_le_ker {P Q : Type}
    [AddCommGroup P] [TopologicalSpace P] [AddCommGroup Q]
    (hsub : ∀ p : P, Continuous (fun x : P => x - p))
    (ψ : P →ₗ[ℤ] Q) (W : Set P) (hWopen : IsOpen W)
    (hWle : ∀ p ∈ W, ψ p = 0) (h0 : (0 : P) ∈ W) :
    @Continuous _ _ inferInstance ⊥ ψ := by
  let : TopologicalSpace Q := ⊥
  rw [continuous_def]
  intro S _
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  refine ⟨(fun x => x - p) ⁻¹' W, ?_, hWopen.preimage (hsub p), ?_⟩
  · intro x hx
    have hsub0 : ψ (x - p) = 0 := hWle (x - p) hx
    have heq : ψ x = ψ p := sub_eq_zero.mp (by simpa [map_sub] using hsub0)
    simpa [heq] using hp
  · simpa using h0

theorem OMA.solution : type_of% @OMA.S_mo_409690_c3.main := by
  intro I H _ L _ _ _ _ U f hf n hn hL
  dsimp only
  have hP_tors : ∀ p : LocalProduct L U, n • p = 0 := by
    intro p
    ext i
    exact hL i (p i)
  have hpart1 : ∀ ψ : LocalProduct L U →ₗ[ℤ] QZ,
      @Continuous _ _ inferInstance ⊥ ψ ↔ Continuous ψ := by
    intro ψ
    constructor
    · intro hdisc
      rw [continuous_def] at hdisc ⊢
      intro s _
      exact hdisc s trivial
    · intro hcont
      have hfin : ({q : QZ | n • q = 0} \ {0}).Finite :=
        (finite_nsmul_eq_zero_QZ n hn).sdiff
      have hVopen : IsOpen ({q : QZ | n • q = 0} \ {0})ᶜ := hfin.isClosed.isOpen_compl
      have hkeropen : IsOpen (ψ ⁻¹' ({q : QZ | n • q = 0} \ {0})ᶜ) := hVopen.preimage hcont
      refine disc_of_isOpen_subgroup_le_ker (continuous_sub_const_localProduct L U) ψ _ hkeropen ?_ ?_
      · intro p hp
        have htors : n • ψ p = 0 := by rw [← map_nsmul, hP_tors p, map_zero]
        by_contra hne
        exact hp ⟨htors, by simpa using hne⟩
      · simp
  have hpart2 : ∀ χ : H →ₗ[ℤ] QZ,
      LinearMap.lcomp ℤ QZ (LinearMap.ker f).subtype χ = 0 ↔
      ∃ ψ : LocalProduct L U →ₗ[ℤ] QZ, @Continuous _ _ inferInstance ⊥ ψ ∧ ψ.comp f = χ := by
    intro χ
    constructor
    · intro hker_chi
      let S : Set (LocalProduct L U) := f '' {x : H | ∀ i, f x i ∈ U i}
      have hSfin : S.Finite := hf.image f
      let S0 : Set (LocalProduct L U) := S \ {0}
      have hS0fin : S0.Finite := hSfin.sdiff
      classical
      have hsep : ∀ s : S0, ∃ i : I, (s : LocalProduct L U) i ≠ 0 := by
        intro s
        by_contra h
        push Not at h
        have hs0 : (s : LocalProduct L U) = 0 := by
          ext i
          exact h i
        exact s.2.2 hs0
      choose idx hidx using hsep
      have : Fintype S0 := hS0fin.fintype
      let F : Finset I := Finset.univ.image idx
      let W : Submodule ℤ (LocalProduct L U) :=
        { carrier := {p | (∀ i, p i ∈ U i) ∧ (∀ i ∈ F, p i = 0)}
          zero_mem' := ⟨fun i => (U i).zero_mem, fun _ _ => rfl⟩
          add_mem' := fun {a b} ha hb =>
            ⟨fun i => (U i).add_mem (ha.1 i) (hb.1 i), fun i hi => by
              change a i + b i = 0
              rw [ha.2 i hi, hb.2 i hi, add_zero]⟩
          smul_mem' := fun c a ha =>
            ⟨fun i => (U i).zsmul_mem (ha.1 i) c, fun i hi => by
              change c • a i = 0
              rw [ha.2 i hi, smul_zero]⟩ }
      have hWopen : IsOpen (W : Set (LocalProduct L U)) := by
        have hK0 : IsOpen {p : LocalProduct L U | ∀ i, p i ∈ U i} :=
          RestrictedProduct.isOpen_forall_mem (fun i => isOpen_discrete (U i : Set (L i)))
        have hF : IsOpen {p : LocalProduct L U | ∀ i ∈ F, p i = 0} := by
          have heq : {p : LocalProduct L U | ∀ i ∈ F, p i = 0} =
              ⋂ i ∈ F, (fun p : LocalProduct L U => p i) ⁻¹' {0} := by
            ext p
            simp
          rw [heq]
          exact isOpen_biInter_finset fun i _ =>
            (isOpen_discrete ({0} : Set (L i))).preimage (RestrictedProduct.continuous_eval i)
        exact hK0.inter hF
      let q : LocalProduct L U →ₗ[ℤ] LocalProduct L U ⧸ W := W.mkQ
      let qf : H →ₗ[ℤ] LocalProduct L U ⧸ W := q.comp f
      have hker_le : LinearMap.ker qf ≤ LinearMap.ker χ := by
        intro x hx
        have hfxW : f x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hx
        have hfxS : f x ∈ S := ⟨x, hfxW.1, rfl⟩
        have hfx0 : f x = 0 := by
          by_contra hne
          let s : S0 := ⟨f x, hfxS, by simpa using hne⟩
          have hiF : idx s ∈ F := Finset.mem_image_of_mem idx (Finset.mem_univ s)
          exact hidx s (hfxW.2 (idx s) hiF)
        have hxk : x ∈ LinearMap.ker f := hfx0
        have := LinearMap.congr_fun hker_chi ⟨x, hxk⟩
        simpa using this
      let χ0 : (H ⧸ LinearMap.ker qf) →ₗ[ℤ] QZ := (LinearMap.ker qf).liftQ χ hker_le
      let e : (H ⧸ LinearMap.ker qf) ≃ₗ[ℤ] LinearMap.range qf := qf.quotKerEquivRange
      let φ : LinearMap.range qf →ₗ[ℤ] QZ := χ0.comp e.symm.toLinearMap
      obtain ⟨ψ0, hψ0⟩ :=
        baer_QZ.extension_property (LinearMap.range qf).subtype (Submodule.subtype_injective _) φ
      let ψ : LocalProduct L U →ₗ[ℤ] QZ := ψ0.comp q
      refine ⟨ψ, ?_, ?_⟩
      · refine disc_of_isOpen_subgroup_le_ker (continuous_sub_const_localProduct L U)
          ψ (W : Set (LocalProduct L U)) hWopen ?_ W.zero_mem
        intro p hp
        have hqp : q p = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hp
        change ψ0 (q p) = 0
        rw [hqp, map_zero]
      · ext x
        have h1 : ψ0 (qf x) = φ ⟨qf x, ⟨x, rfl⟩⟩ :=
          LinearMap.congr_fun hψ0 ⟨qf x, ⟨x, rfl⟩⟩
        have he : e (Submodule.Quotient.mk x) = ⟨qf x, ⟨x, rfl⟩⟩ := rfl
        have hsymm : e.symm ⟨qf x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x := by
          rw [← he, e.symm_apply_apply]
        change ψ0 (qf x) = χ x
        rw [h1]
        change χ0 (e.symm ⟨qf x, ⟨x, rfl⟩⟩) = χ x
        rw [hsymm]
        rfl
    · rintro ⟨ψ, _, rfl⟩
      ext ⟨x, hx⟩
      change ψ (f x) = 0
      have hfx : f x = 0 := hx
      rw [hfx, map_zero]
  have hpart3 : Function.Surjective (LinearMap.lcomp ℤ QZ (LinearMap.ker f).subtype) := by
    intro α
    obtain ⟨χ, hχ⟩ :=
      baer_QZ.extension_property (LinearMap.ker f).subtype (Submodule.subtype_injective _) α
    exact ⟨χ, hχ⟩
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro D _ g hg hkg
  let r := LinearMap.lcomp ℤ QZ (LinearMap.ker f).subtype
  have hker_eq : LinearMap.ker g = LinearMap.ker r := by
    ext χ
    exact (hkg χ).trans (hpart2 χ).symm
  let eg : ((H →ₗ[ℤ] QZ) ⧸ LinearMap.ker g) ≃ₗ[ℤ] D := g.quotKerEquivOfSurjective hg
  let er : ((H →ₗ[ℤ] QZ) ⧸ LinearMap.ker r) ≃ₗ[ℤ] ((LinearMap.ker f) →ₗ[ℤ] QZ) :=
    r.quotKerEquivOfSurjective hpart3
  let e : D ≃ₗ[ℤ] ((LinearMap.ker f) →ₗ[ℤ] QZ) :=
    eg.symm.trans ((Submodule.quotEquivOfEq _ _ hker_eq).trans er)
  refine ⟨e, fun χ => ?_⟩
  have h1 : eg (Submodule.Quotient.mk χ) = g χ := rfl
  have h2 : eg.symm (g χ) = Submodule.Quotient.mk χ := by
    rw [← h1, eg.symm_apply_apply]
  change er (Submodule.quotEquivOfEq _ _ hker_eq (eg.symm (g χ))) = r χ
  rw [h2]
  rfl
