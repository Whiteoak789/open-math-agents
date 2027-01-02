import OMAStatements.S_mo_281435_c2

open OMA.S_mo_281435_c2
open scoped TensorProduct

namespace OMA.P_mo_281435_c2

open Algebra.TensorProduct

lemma reducedTensorRight (k C D : Type) [Field k] [CommRing C] [CommRing D]
    [Algebra k C] [Algebra k D] [FiniteDimensional k D] [IsReduced D]
    (h : ∀ m : MaximalSpectrum D, IsReduced (C ⊗[k] (D ⧸ m.asIdeal))) :
    IsReduced (C ⊗[k] D) := by
  classical
  letI : IsArtinianRing D := isArtinian_of_tower k inferInstance
  letI := Fintype.ofFinite (MaximalSpectrum D)
  let e := (congr (AlgEquiv.refl : C ≃ₐ[k] C)
      ((IsArtinianRing.equivPi D).restrictScalars k)).trans
    (piRight k k C (fun m : MaximalSpectrum D ↦ D ⧸ m.asIdeal))
  letI : ∀ m : MaximalSpectrum D, IsReduced (C ⊗[k] (D ⧸ m.asIdeal)) := h
  exact isReduced_of_injective e e.injective

lemma reducedTensor (k C D : Type) [Field k] [PerfectField k] [CommRing C] [CommRing D]
    [Algebra k C] [Algebra k D] [FiniteDimensional k C] [FiniteDimensional k D]
    [IsReduced C] [IsReduced D] : IsReduced (C ⊗[k] D) := by
  apply reducedTensorRight k C D
  intro m
  have h : IsReduced ((D ⧸ m.asIdeal) ⊗[k] C) := by
    apply reducedTensorRight k (D ⧸ m.asIdeal) C
    intro n
    letI : Field (D ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
    letI : Field (C ⧸ n.asIdeal) := Ideal.Quotient.field n.asIdeal
    letI : Algebra.FormallyUnramified k (C ⧸ n.asIdeal) :=
      Algebra.FormallyUnramified.of_isSeparable k (C ⧸ n.asIdeal)
    exact Algebra.FormallyUnramified.isReduced_of_field (D ⧸ m.asIdeal) _
  exact isReduced_of_injective (Algebra.TensorProduct.comm k C (D ⧸ m.asIdeal))
    (Algebra.TensorProduct.comm k C (D ⧸ m.asIdeal)).injective

lemma quotientSupReduced (k A B : Type) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (I : Ideal A) (J : Ideal B)
    [IsReduced ((A ⧸ I) ⊗[k] (B ⧸ J))] :
    (I.map (includeLeft (R := k) (S := k) (B := B)).toRingHom ⊔
      J.map (includeRight (R := k) (A := A)).toRingHom).IsRadical := by
  let L := I.map (includeLeft (R := k) (S := k) (B := B)).toRingHom
  let M := J.map (includeRight (R := k) (A := A)).toRingHom
  change (L ⊔ M).IsRadical
  let e : (A ⧸ I) ⊗[k] B ≃ₐ[k] (A ⊗[k] B) ⧸ L :=
    quotientTensorEquiv k B A I
  let N := J.map (includeRight (R := k) (A := A ⧸ I)).toRingHom
  have h : M.map (Ideal.Quotient.mk L) = N.map e.toRingEquiv.toRingHom := by
    dsimp only [M, N]
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
  let f := (tensorQuotientEquiv (R := k) k B (A ⧸ I) J).toRingEquiv.trans
    ((Ideal.quotientEquiv N (M.map (Ideal.Quotient.mk L)) e.toRingEquiv h).trans
      (DoubleQuot.quotQuotEquivQuotSup L M))
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr
    (isReduced_of_injective f.symm f.symm.injective)

end OMA.P_mo_281435_c2

open OMA.P_mo_281435_c2

theorem OMA.solution : type_of% @OMA.S_mo_281435_c2.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _
  letI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  letI : IsArtinianRing B := isArtinian_of_tower k inferInstance
  letI : IsArtinianRing (A ⊗[k] B) := isArtinian_of_tower k inferInstance
  simp only [IsArtinianRing.jacobson_eq_radical]
  have hA : IsReduced (A ⧸ (⊥ : Ideal A).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have hB : IsReduced (B ⧸ (⊥ : Ideal B).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have hT : IsReduced ((A ⧸ (⊥ : Ideal A).radical) ⊗[k] (B ⧸ (⊥ : Ideal B).radical)) :=
    reducedTensor k _ _
  apply le_antisymm
  · exact (quotientSupReduced k A B _ _).radical_le_iff.mpr bot_le
  · apply sup_le
    · simpa only [Ideal.map_bot] using
        (Ideal.map_radical_le (I := (⊥ : Ideal A))
          (f := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom))
    · simpa only [Ideal.map_bot] using
        (Ideal.map_radical_le (I := (⊥ : Ideal B))
          (f := (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom))
