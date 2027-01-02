import OMAStatements.S_mo_281435_c2
import Mathlib
-- Upstream: lefttosolve statements/mo-281435-c2.lean (declaration OMA.S_mo_281435_c2.main)
-- Credit: @TataSatyaPratheek
-- Idea: finite-dim algebras are Artinian, so Jacobson radical = nilradical; A/rad A is reduced,
-- hence étale over the perfect field k, so (A/rad A) ⊗ (B/rad B) is étale, hence reduced; its kernel
-- is rad A ⊗ B + A ⊗ rad B (right exactness of ⊗, Mathlib `Algebra.TensorProduct.map_ker`).

open scoped TensorProduct

namespace OMA.MO281435C2

lemma etale_of_reduced (k R : Type) [Field k] [PerfectField k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] [IsReduced R] : Algebra.FormallyEtale k R := by
  have : IsArtinianRing R := .of_finite k R
  letI _ (I : MaximalSpectrum R) : Field (R ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  have hI : ∀ I : MaximalSpectrum R, Algebra.FormallyEtale k (R ⧸ I.asIdeal) := by
    intro I
    have : Algebra.IsSeparable k (R ⧸ I.asIdeal) := inferInstance
    exact Algebra.FormallyEtale.of_isSeparable k _
  exact .of_equiv ((IsArtinianRing.equivPi R).restrictScalars k).symm

lemma reduced_tensor (k A B : Type) [Field k] [PerfectField k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [FiniteDimensional k A] [FiniteDimensional k B]
    [IsReduced A] [IsReduced B] : IsReduced (A ⊗[k] B) := by
  have := etale_of_reduced k A
  have := etale_of_reduced k B
  have : Algebra.FormallyEtale A (A ⊗[k] B) := inferInstance
  have : Algebra.FormallyEtale k (A ⊗[k] B) := Algebra.FormallyEtale.comp k A (A ⊗[k] B)
  exact Algebra.FormallyUnramified.isReduced_of_field k (A ⊗[k] B)

end OMA.MO281435C2

open OMA.S_mo_281435_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_281435_c2.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _
  haveI : IsArtinianRing A := .of_finite k A
  haveI : IsArtinianRing B := .of_finite k B
  haveI : IsArtinianRing (A ⊗[k] B) := .of_finite k _
  simp only [IsArtinianRing.jacobson_eq_radical]
  haveI rA : IsReduced (A ⧸ (⊥ : Ideal A).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  haveI rB : IsReduced (B ⧸ (⊥ : Ideal B).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  haveI := OMA.MO281435C2.reduced_tensor k (A ⧸ (⊥ : Ideal A).radical) (B ⧸ (⊥ : Ideal B).radical)
  have hker := Algebra.TensorProduct.map_ker (Ideal.Quotient.mkₐ k (⊥ : Ideal A).radical)
    (Ideal.Quotient.mkₐ k (⊥ : Ideal B).radical)
    (Ideal.Quotient.mkₐ_surjective _ _) (Ideal.Quotient.mkₐ_surjective _ _)
  have e1 : RingHom.ker (Ideal.Quotient.mkₐ k (⊥ : Ideal A).radical) = (⊥ : Ideal A).radical := by
    ext x
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have e2 : RingHom.ker (Ideal.Quotient.mkₐ k (⊥ : Ideal B).radical) = (⊥ : Ideal B).radical := by
    ext x
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  rw [e1, e2] at hker
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ RingHom.ker (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (⊥ : Ideal A).radical)
        (Ideal.Quotient.mkₐ k (⊥ : Ideal B).radical)) := by
      obtain ⟨n, hn⟩ := hx
      rw [RingHom.mem_ker]
      refine IsReduced.eq_zero _ ⟨n, ?_⟩
      rw [← map_pow, Ideal.mem_bot.mp hn, map_zero]
    rw [hker] at hx'
    exact hx'
  · apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨n, hn⟩ := hx
      refine ⟨n, ?_⟩
      rw [Ideal.mem_bot] at hn ⊢
      rw [← map_pow, hn, map_zero]
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨n, hn⟩ := hx
      refine ⟨n, ?_⟩
      rw [Ideal.mem_bot] at hn ⊢
      rw [← map_pow, hn, map_zero]
