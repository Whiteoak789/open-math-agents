import OMAStatements.S_mo_413454

theorem OMA.solution : type_of% @OMA.S_mo_413454.main := fun K _ V _ _ φ hφ => by
  let L := Submodule.span K ({φ} : Set (Module.Dual K V))
  have hm : φ ∈ L := Submodule.subset_span (Set.mem_singleton φ)
  let e : V →ₗ[K] Module.Dual K L :=
    { toFun := fun v => { toFun := fun ψ => ψ.1 v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_add' := fun _ _ => LinearMap.ext fun ψ => map_add ψ.1 ..
      map_smul' := fun _ _ => LinearMap.ext fun ψ => map_smul ψ.1 .. }
  have hk : LinearMap.ker e = LinearMap.ker φ := by
    ext v; simp only [LinearMap.mem_ker]
    refine ⟨fun hv => congrArg (· ⟨φ, hm⟩) hv, fun hv => LinearMap.ext fun ⟨ψ, hψ⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hψ
    show (c • φ) v = 0; simp [hv]
  refine ⟨(Submodule.quotEquivOfEq _ _ hk.symm).trans (LinearMap.quotKerEquivOfSurjective e fun α => ?_)⟩
  obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  refine ⟨(α ⟨φ, hm⟩ * (φ v)⁻¹) • v, LinearMap.ext fun ⟨ψ, hψ⟩ => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hψ
  rw [show (⟨c • φ, hψ⟩ : L) = c • ⟨φ, hm⟩ from rfl]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change c * (α ⟨φ, hm⟩ * (φ v)⁻¹ * φ v) = c * α ⟨φ, hm⟩; field_simp [hv]
