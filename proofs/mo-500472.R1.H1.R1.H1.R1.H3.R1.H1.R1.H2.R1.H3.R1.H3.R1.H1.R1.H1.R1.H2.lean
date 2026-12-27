import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

-- Step mo-500472.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction mo-500472.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1
-- Credit: @Whiteoak789

open Polynomial

theorem OMA.solution :
    OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro F _ r hr hsolv
  have : IsGalois F r.SplittingField := IsGalois.of_separable_splitting_field hr
  let φ : r.SplittingField →ₐ[F] AlgebraicClosure F :=
    Polynomial.SplittingField.lift r (IsAlgClosed.splits _)
  let E : IntermediateField F (AlgebraicClosure F) := φ.fieldRange
  let e : r.SplittingField ≃ₐ[F] E := AlgEquiv.ofInjectiveField φ
  have hfin : FiniteDimensional F E := Module.Finite.equiv e.toLinearEquiv
  have hgal : IsGalois F E := by
    have : Algebra.IsSeparable F E :=
      Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl F) e.toRingEquiv (by
        ext x; simp [Algebra.algebraMap_eq_smul_one])
    have : Normal F E := Normal.of_algEquiv e
    exact ⟨⟩
  have hsolvE : Group.IsSolvable (E ≃ₐ[F] E) := by
    let ψ : r.Gal →* (E ≃ₐ[F] E) :=
      { toFun := fun σ => (e.symm.trans σ).trans e
        map_one' := AlgEquiv.ext fun x => by
          change e (e.symm x) = x
          exact e.apply_symm_apply x
        map_mul' := fun σ τ => AlgEquiv.ext fun x => by
          change e (σ (τ (e.symm x))) = e (σ (e.symm (e (τ (e.symm x)))))
          rw [e.symm_apply_apply] }
    have hsurj : Function.Surjective ψ := by
      intro τ
      refine ⟨(e.trans τ).trans e.symm, ?_⟩
      ext x
      simp [ψ, AlgEquiv.trans_apply]
    exact Group.isSolvable_of_surjective hsurj
  let H : IntermediateField F (AlgebraicClosure F) :=
    ⨆ s : {K : IntermediateField F (AlgebraicClosure F) //
      FiniteDimensional F K ∧ IsGalois F K ∧ Group.IsSolvable (K ≃ₐ[F] K)}, s.val
  change (r.map (algebraMap F H)).Splits
  have hle : E ≤ H :=
    le_iSup (fun s : {K : IntermediateField F (AlgebraicClosure F) //
      FiniteDimensional F K ∧ IsGalois F K ∧ Group.IsSolvable (K ≃ₐ[F] K)} => s.val)
      ⟨E, hfin, hgal, hsolvE⟩
  let inc : E →ₐ[F] H := IntermediateField.inclusion hle
  have hspl_sf : (r.map (algebraMap F r.SplittingField)).Splits :=
    Polynomial.SplittingField.splits r
  have hspl_H := hspl_sf.map (inc.comp e.toAlgHom).toRingHom
  rw [Polynomial.map_map] at hspl_H
  have hring : (inc.comp e.toAlgHom).toRingHom.comp (algebraMap F r.SplittingField) =
      algebraMap F H := by
    ext x
    simp
  rwa [hring] at hspl_H
