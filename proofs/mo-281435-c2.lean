import OMAStatements.S_mo_281435_c2
import Mathlib

open scoped TensorProduct
open OMA.S_mo_281435_c2

private lemma isReduced_quotient_jacobson (R : Type) [CommRing R] [IsArtinianRing R] :
    IsReduced (R ⧸ (⊥ : Ideal R).jacobson) := by
  have hjac : Ring.jacobson (R ⧸ (⊥ : Ideal R).jacobson) = ⊥ := by
    rw [Ideal.jacobson_bot (R := R)]
    exact Ring.jacobson_quotient_jacobson R
  have hnil : nilradical (R ⧸ (⊥ : Ideal R).jacobson) = ⊥ := by
    rw [← Ring.jacobson_eq_nilradical_of_krullDimLE_zero]
    exact hjac
  refine ⟨fun x hx => ?_⟩
  have hmem : x ∈ nilradical (R ⧸ (⊥ : Ideal R).jacobson) := hx
  rw [hnil] at hmem
  exact hmem

private lemma formallyEtale_quotient_jacobson (k R : Type) [Field k] [PerfectField k]
    [CommRing R] [Algebra k R] [FiniteDimensional k R] :
    letI : IsArtinianRing R := isArtinian_of_tower k inferInstance
    Algebra.FormallyEtale k (R ⧸ (⊥ : Ideal R).jacobson) := by
  let : IsArtinianRing R := isArtinian_of_tower k inferInstance
  set R' := R ⧸ (⊥ : Ideal R).jacobson
  have : IsReduced R' := isReduced_quotient_jacobson R
  have : IsArtinianRing R' := isArtinian_of_tower k inferInstance
  have e : R' ≃ₐ[k] ∀ i : MaximalSpectrum R', R' ⧸ i.asIdeal :=
    (IsArtinianRing.equivPi R').restrictScalars k
  rw [Algebra.FormallyEtale.iff_of_equiv e, Algebra.FormallyEtale.pi_iff]
  intro i
  have : i.asIdeal.IsMaximal := i.isMaximal
  let : Field (R' ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
  have : FiniteDimensional k (R' ⧸ i.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k i.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  have : Algebra.IsAlgebraic k (R' ⧸ i.asIdeal) := inferInstance
  have : Algebra.IsSeparable k (R' ⧸ i.asIdeal) := inferInstance
  exact Algebra.FormallyEtale.of_isSeparable k (R' ⧸ i.asIdeal)

theorem OMA.solution : type_of% @OMA.S_mo_281435_c2.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have : IsArtinianRing B := isArtinian_of_tower k inferInstance
  have : IsArtinianRing (A ⊗[k] B) := isArtinian_of_tower k inferInstance
  set JA : Ideal A := (⊥ : Ideal A).jacobson
  set JB : Ideal B := (⊥ : Ideal B).jacobson
  set iL : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  set iR : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  set I : Ideal (A ⊗[k] B) := JA.map iL.toRingHom ⊔ JB.map iR.toRingHom
  refine le_antisymm ?_ ?_
  · -- jacobson ⊥ ≤ JA.map iL ⊔ JB.map iR
    set A' := A ⧸ JA
    set B' := B ⧸ JB
    have : Algebra.FormallyEtale k A' := formallyEtale_quotient_jacobson k A
    have : Algebra.FormallyEtale k B' := formallyEtale_quotient_jacobson k B
    have : Algebra.FormallyEtale A' (A' ⊗[k] B') := inferInstance
    have : Algebra.FormallyEtale k (A' ⊗[k] B') :=
      Algebra.FormallyEtale.comp k A' (A' ⊗[k] B')
    have : IsReduced (A' ⊗[k] B') :=
      Algebra.FormallyUnramified.isReduced_of_field k (A' ⊗[k] B')
    let mkI : A ⊗[k] B →ₐ[k] (A ⊗[k] B) ⧸ I := Ideal.Quotient.mkₐ k I
    let gA : A' →ₐ[k] (A ⊗[k] B) ⧸ I :=
      Ideal.Quotient.liftₐ JA (mkI.comp iL) fun a ha => by
        change Ideal.Quotient.mk I (iL a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_sup_left (Ideal.mem_map_of_mem iL.toRingHom ha))
    let gB : B' →ₐ[k] (A ⊗[k] B) ⧸ I :=
      Ideal.Quotient.liftₐ JB (mkI.comp iR) fun b hb => by
        change Ideal.Quotient.mk I (iR b) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_sup_right (Ideal.mem_map_of_mem iR.toRingHom hb))
    let g : A' ⊗[k] B' →ₐ[k] (A ⊗[k] B) ⧸ I :=
      Algebra.TensorProduct.lift gA gB fun _ _ => Commute.all _ _
    let pi : A ⊗[k] B →ₐ[k] A' ⊗[k] B' :=
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k JA) (Ideal.Quotient.mkₐ k JB)
    have hcomp : g.comp pi = mkI := by
      apply Algebra.TensorProduct.ext <;> ext x <;> (simp [g, pi, gA, gB, mkI, iL, iR]; rfl)
    intro x hx
    have hnil : IsNilpotent x := by
      rw [IsArtinianRing.jacobson_eq_radical] at hx
      exact hx
    have hpi0 : pi x = 0 := (hnil.map pi.toRingHom).eq_zero
    have hmk0 : Ideal.Quotient.mk I x = 0 := by
      have := AlgHom.congr_fun hcomp x
      simpa [AlgHom.comp_apply, hpi0, mkI] using this.symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
  · -- JA.map iL ⊔ JB.map iR ≤ jacobson ⊥
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have hnil : IsNilpotent a := by
        change a ∈ (⊥ : Ideal A).jacobson at ha
        rw [IsArtinianRing.jacobson_eq_radical] at ha
        exact ha
      rw [Ideal.mem_comap, Ideal.jacobson_bot]
      exact nilradical_le_jacobson (A ⊗[k] B) (hnil.map iL.toRingHom)
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      have hnil : IsNilpotent b := by
        change b ∈ (⊥ : Ideal B).jacobson at hb
        rw [IsArtinianRing.jacobson_eq_radical] at hb
        exact hb
      rw [Ideal.mem_comap, Ideal.jacobson_bot]
      exact nilradical_le_jacobson (A ⊗[k] B) (hnil.map iR.toRingHom)
