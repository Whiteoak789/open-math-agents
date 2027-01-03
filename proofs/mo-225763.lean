import OMAStatements.S_mo_225763

theorem OMA.solution : type_of% @OMA.S_mo_225763.main := by
  refine ⟨fun _ => ⟨by ring, by ring⟩, ?_, ?_⟩
  · intro L₁ L₂ V₁ V₂ _ _ _ _ _ _ ι₁ ι₂ Φ h₁ h₂
    refine ⟨fun ⟨ψ, hψ⟩ => ⟨fun x => ⟨ψ x, hψ x⟩, fun y => ⟨ψ.symm y, Φ.injective (by rw [← hψ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])⟩⟩,
      fun ⟨hf, hg⟩ => by
        choose f hf using hf; choose g hg using hg
        let e : L₁ ≃+ L₂ := ⟨⟨f, g, fun x => h₁ (by rw [hg, hf, LinearEquiv.symm_apply_apply]),
          fun y => h₂ (by rw [hf, hg, LinearEquiv.apply_symm_apply])⟩,
          fun x y => h₂ (by rw [hf, map_add, map_add, map_add, hf, hf])⟩
        exact ⟨e.toIntLinearEquiv, hf⟩⟩
  · let Φ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v => ![v 0 + v 1, v 0 - v 1], invFun := fun v => ![(v 0 + v 1) / 2, (v 0 - v 1) / 2],
        left_inv := fun v => by ext i; fin_cases i <;> simp <;> ring,
        right_inv := fun v => by ext i; fin_cases i <;> simp <;> ring,
        map_add' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring,
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp <;> ring }
    refine ⟨Φ, fun v => by change (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = _; ring,
      fun x => ⟨![x 0 + x 1, x 0 - x 1], funext fun i => by fin_cases i <;> simp [Φ]⟩, fun ⟨ψ, hψ⟩ => ?_⟩
    have h := hψ (ψ.symm ![1, 0]); rw [LinearEquiv.apply_symm_apply] at h
    have a : ((ψ.symm ![1, 0] 0 + ψ.symm ![1, 0] 1 : ℤ) : ℚ) = 1 := by simpa [Φ] using congrFun h.symm 0
    have b : ((ψ.symm ![1, 0] 0 - ψ.symm ![1, 0] 1 : ℤ) : ℚ) = 0 := by simpa [Φ] using congrFun h.symm 1
    norm_cast at a b; omega
