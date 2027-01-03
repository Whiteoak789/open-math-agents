import OMAStatements.S_mo_436673
open OMA.S_mo_436673

theorem OMA.solution : type_of% @OMA.S_mo_436673.main := by
  intro K _ _ Kbar _ _ _ _ E _ m hm b ρ hρ ζ hζ hw hsurj
  have : NeZero m := ⟨hm.ne'⟩
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hζ.pow_eq_one⟩
  have hC : Subgroup.comap ρ (SL2inGL m) = (IntermediateField.adjoin K {ζ}).fixingSubgroup := by
    ext σ; rw [Subgroup.mem_comap, SL2inGL, MonoidHom.mem_range, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun ⟨s, hs⟩ x hx => ?_, fun h => ?_⟩
    · have h1 : σ ζ = ζ := by
        have e : ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod m)).det : ZMod m) = 1 := by rw [← hs]; exact s.prop
        rw [hw σ]; have := (hfin.pow_eq_pow_iff_modEq (n := ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod m)).det).val) (m := 1)).2
          (by rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one]; exact e)
        simpa using this
      have h2 := IntermediateField.adjoin_algHom_ext K (s := {ζ})
        (φ₁ := (σ : Kbar →ₐ[K] Kbar).comp (IntermediateField.adjoin K {ζ}).val)
        (φ₂ := (IntermediateField.adjoin K {ζ}).val) (fun y hy => by simpa [Set.mem_singleton_iff.1 hy] using h1)
      simpa using congrArg (fun φ => φ ⟨x, hx⟩) h2
    · have e := (hfin.pow_eq_pow_iff_modEq (n := ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod m)).det).val) (m := 1)).1
        (by rw [pow_one, ← hw σ]; exact h ζ (IntermediateField.mem_adjoin_simple_self K ζ))
      rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_one] at e
      exact ⟨⟨(ρ σ : Matrix (Fin 2) (Fin 2) (ZMod m)), e⟩, Units.ext rfl⟩
  rw [hC]; exact InfiniteGalois.fixedField_fixingSubgroup _
