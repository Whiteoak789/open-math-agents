import OMAStatements.S_mo_409690_c3

namespace OMA.P_mo_409690_c3

open OMA.S_mo_409690_c3

lemma ext_char {M N : Type} [AddCommGroup M] [AddCommGroup N] (i : M →ₗ[ℤ] N)
    (hi : Function.Injective i) (g : M →ₗ[ℤ] QZ) : ∃ h : N →ₗ[ℤ] QZ, h ∘ₗ i = g :=
  (Module.Baer.of_divisible QZ).extension_property i hi g

end OMA.P_mo_409690_c3

open OMA.S_mo_409690_c3 OMA.P_mo_409690_c3 in
/-- Characters of a group of exponent n land in the finite n-torsion of ℚ/ℤ, so continuity
for the two topologies agrees; a character vanishing on ker f factors through f(H), which meets
a small open subgroup trivially by the finiteness hypothesis, and extends by divisibility. -/
theorem OMA.solution : type_of% @OMA.S_mo_409690_c3.main := by
  intro I H _ L _ _ _ _ U f hf n hn hL r Disc
  have : Fact (∀ i, IsOpen ((U i : Set (L i)))) := ⟨fun i => isOpen_discrete _⟩
  -- Part 2 key
  have key : ∀ χ : H →ₗ[ℤ] QZ, r χ = 0 ↔
      ∃ ψ : LocalProduct L U →ₗ[ℤ] QZ, Disc ψ ∧ ψ.comp f = χ := by
    intro χ
    constructor
    · intro hχ
      have hχ' : ∀ x, f x = 0 → χ x = 0 := by
        intro x hx
        have := LinearMap.congr_fun hχ ⟨x, hx⟩
        simpa [r] using this
      have hw : ∀ x : H, f x ≠ 0 → ∃ i, f x i ≠ 0 := by
        intro x hx
        by_contra hc
        push Not at hc
        exact hx (by ext i; exact hc i)
      classical
      let S' : Set H := {x | ∀ i, f x i ∈ U i} ∩ {x | f x ≠ 0}
      have hS' : S'.Finite := hf.subset Set.inter_subset_left
      let F : Set I := {y | ∃ x hx, (hw x (show x ∈ S' from hx).2).choose = y}
      have hF : F.Finite := hS'.dependent_image _
      let V0 : AddSubgroup (LocalProduct L U) :=
        { carrier := {y | ∀ i, y i ∈ U i ∧ (i ∈ F → y i = 0)}
          add_mem' := by
            intro a b ha hb i
            refine ⟨?_, fun hi => ?_⟩
            · simpa using add_mem (ha i).1 (hb i).1
            · simp [(ha i).2 hi, (hb i).2 hi]
          zero_mem' := by
            intro i
            simp
          neg_mem' := by
            intro a ha i
            refine ⟨?_, fun hi => ?_⟩
            · simpa using neg_mem (ha i).1
            · simp [(ha i).2 hi] }
      let V := V0.toIntSubmodule
      have hVopen : IsOpen (V : Set (LocalProduct L U)) := by
        have : (V : Set (LocalProduct L U)) =
            {y : LocalProduct L U | ∀ i, y.1 i ∈ (U i : Set (L i))} ∩
              ⋂ i ∈ F, (fun y : LocalProduct L U => y i) ⁻¹' {0} := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
            Set.mem_singleton_iff]
          constructor
          · intro h
            exact ⟨fun i => (h i).1, fun i hi => (h i).2 hi⟩
          · rintro ⟨h1, h2⟩ i
            exact ⟨h1 i, fun hi => h2 i hi⟩
        rw [this]
        refine (RestrictedProduct.isOpen_forall_mem (fun i => isOpen_discrete _)).inter ?_
        exact hF.isOpen_biInter fun i _ =>
          (isOpen_discrete _).preimage (RestrictedProduct.continuous_eval i)
      let π := V.mkQ
      let g0 := π ∘ₗ f
      have hle : LinearMap.ker g0 ≤ LinearMap.ker χ := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        have hxV : f x ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hx
        apply hχ'
        by_contra hne
        have hxS : x ∈ S' := ⟨fun i => (hxV i).1, hne⟩
        have hmem : (hw x hne).choose ∈ F := ⟨x, hxS, rfl⟩
        exact (hw x hne).choose_spec ((hxV _).2 hmem)
      let ι := (LinearMap.ker g0).liftQ g0 le_rfl
      have hι : Function.Injective ι :=
        LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
      obtain ⟨e, he⟩ := ext_char ι hι ((LinearMap.ker g0).liftQ χ hle)
      refine ⟨e ∘ₗ π, ?_, ?_⟩
      · refine @Continuous.mk _ _ _ ⊥ _ ?_
        intro s _
        rw [isOpen_iff_forall_mem_open]
        intro x hx
        refine ⟨(fun y => y - x) ⁻¹' (V : Set (LocalProduct L U)), ?_,
          hVopen.preimage (continuous_id.sub continuous_const), ?_⟩
        · intro y hy
          have h0 : π (y - x) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
          have : (e ∘ₗ π) y = (e ∘ₗ π) x := by
            have : y = (y - x) + x := by abel
            rw [this, map_add]
            simp [h0]
          show (e ∘ₗ π) y ∈ s
          rw [this]
          exact hx
        · show x - x ∈ V
          simp
      · ext x
        have := LinearMap.congr_fun he (Submodule.Quotient.mk x)
        simpa [ι, g0] using this
    · rintro ⟨ψ, -, rfl⟩
      ext ⟨x, hx⟩
      simp [r, LinearMap.mem_ker.mp hx]
  have hr : Function.Surjective r := by
    intro φ
    obtain ⟨h, hh⟩ := ext_char (LinearMap.ker f).subtype Subtype.val_injective φ
    exact ⟨h, hh⟩
  refine ⟨?_, key, hr, ?_⟩
  · intro ψ
    constructor
    · intro hd
      refine ⟨fun s hs => ?_⟩
      exact @Continuous.isOpen_preimage _ _ _ ⊥ ψ hd s trivial
    · intro hc
      refine @Continuous.mk _ _ _ ⊥ _ ?_
      intro s _
      let T : Set QZ := {u | n • u = 0}
      have hT : T.Finite := AddCircle.finite_torsion 1 hn
      have hmem : ∀ x, ψ x ∈ T := by
        intro x
        show n • ψ x = 0
        rw [← map_nsmul]
        have : n • x = 0 := by
          ext i
          exact hL i (x i)
        rw [this, map_zero]
      have : ψ ⁻¹' s = ψ ⁻¹' (T \ s)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_diff, not_and, not_not]
        exact ⟨fun h _ => h, fun h => h (hmem x)⟩
      rw [this]
      exact ((hT.subset Set.diff_subset).isClosed.isOpen_compl).preimage hc
  · intro D _ g hg hgk
    have hker : LinearMap.ker g = LinearMap.ker r := by
      ext χ
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hgk, key]
    refine ⟨(g.quotKerEquivOfSurjective hg).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (r.quotKerEquivOfSurjective hr)), ?_⟩
    intro χ
    have h1 : (g.quotKerEquivOfSurjective hg).symm (g χ) = Submodule.Quotient.mk χ := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [LinearEquiv.trans_apply, h1, Submodule.quotEquivOfEq_mk]
    rfl
