import OMAStatements.S_mo_290630_c2
import Mathlib

namespace W4g290630
open OMA.S_mo_290630_c2

inductive Rel {P : Type} [Semigroup P] (S : PartialRing P) :
    FreeAlgebra ℤ P → FreeAlgebra ℤ P → Prop
  | mul (x y : P) : Rel S (FreeAlgebra.ι ℤ (x * y)) (FreeAlgebra.ι ℤ x * FreeAlgebra.ι ℤ y)
  | add (x y z : P) (h : S.Add x y z) :
      Rel S (FreeAlgebra.ι ℤ x + FreeAlgebra.ι ℤ y) (FreeAlgebra.ι ℤ z)

theorem universal (P : Type) [Semigroup P] (S : PartialRing P) :
    ∃ (R : Type) (_ : Ring R) (i : P → R), IsHom S i ∧
      (∀ (T : Type) [Ring T] (f : P → T), IsHom S f → ∃! F : R →+* T, ∀ x, F (i x) = f x) := by
  let π := RingQuot.mkAlgHom ℤ (Rel S)
  refine ⟨RingQuot (Rel S), inferInstance, fun x => π (FreeAlgebra.ι ℤ x), ⟨?_, ?_⟩, ?_⟩
  · intro x y
    rw [← map_mul]
    exact RingQuot.mkAlgHom_rel ℤ (Rel.mul x y)
  · intro x y z h
    rw [← map_add]
    exact RingQuot.mkAlgHom_rel ℤ (Rel.add x y z h)
  · intro T _ f hf
    have hr : ∀ ⦃a b⦄, Rel S a b → FreeAlgebra.lift ℤ f a = FreeAlgebra.lift ℤ f b := by
      intro a b h
      cases h with
      | mul x y => simp [hf.map_mul]
      | add x y z h => simp [hf.map_add x y z h]
    refine ⟨(RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ f, hr⟩ : RingQuot (Rel S) →ₐ[ℤ] T).toRingHom,
      fun x => ?_, fun F hF => ?_⟩
    · change RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ f, hr⟩ (RingQuot.mkAlgHom ℤ (Rel S) _) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    · have h : F.toIntAlgHom = RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ f, hr⟩ := by
        apply RingQuot.ringQuot_ext'
        apply FreeAlgebra.hom_ext
        funext x
        change F (RingQuot.mkAlgHom ℤ (Rel S) _) =
          RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ f, hr⟩ (RingQuot.mkAlgHom ℤ (Rel S) _)
        rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
        exact hF x
      exact RingHom.ext fun x => DFunLike.congr_fun h x

theorem nonembeddable : ∃ (P : Type) (_ : Semigroup P) (S : PartialRing P), Nat.card P = 2 ∧
      ∀ (T : Type) [Ring T] (f : P → T), IsHom S f → ∀ x, f x = 0 := by
  refine ⟨Bool, { mul := and, mul_assoc := Bool.and_assoc }, ?_⟩
  let _ : Semigroup Bool := { mul := and, mul_assoc := Bool.and_assoc }
  refine ⟨{ Add := fun x y z => (x || y) = z
            unique := fun _ _ _ _ h h' => h.symm.trans h'
            comm := by decide
            assoc := by decide
            mul_add := by decide
            add_mul := by decide }, by simp, ?_⟩
  intro T _ f hf x
  have := hf.map_add x x x (by cases x <;> rfl)
  simpa using this

theorem glue (R T ι : Type) [Ring R] [Ring T] (P : ι → Set R) (φ : ∀ i, P i → T)
    (hm : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, x * y ∈ P i)
    (hd : ∀ x y, ∃ i, x ∈ P i ∧ y ∈ P i ∧ x + y ∈ P i)
    (h1 : ∀ i (x y z : P i), (x : R) * y = z → φ i x * φ i y = φ i z)
    (h2 : ∀ i (x y z : P i), (x : R) + y = z → φ i x + φ i y = φ i z)
    (h3 : ∀ i j (x : P i) (y : P j), (x : R) = y → φ i x = φ j y) :
    ∃! F : R →ₙ+* T, (∀ i (x : P i), F x = φ i x) ∧
        (Function.Injective F ↔ ∀ i, Function.Injective (φ i)) := by
  have hex : ∀ x, ∃ i, x ∈ P i := fun x => (hd x x).imp fun _ h => h.1
  choose c hc using hex
  let f : R → T := fun x => φ (c x) ⟨x, hc x⟩
  have hf : ∀ i (x : P i), f x = φ i x := fun i x => h3 _ _ _ _ rfl
  have hf' : ∀ i x (h : x ∈ P i), f x = φ i ⟨x, h⟩ := fun i x h => hf i ⟨x, h⟩
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨i, hx, hy, hxy⟩ := hd x y
    rw [hf' i x hx, hf' i y hy, hf' i _ hxy]
    exact (h2 i _ _ _ rfl).symm
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    obtain ⟨i, hx, hy, -⟩ := hd x y
    rw [hf' i x hx, hf' i y hy, hf' i _ (hm i x hx y hy)]
    exact (h1 i _ _ _ rfl).symm
  have h0 : f 0 = 0 := by simpa using hadd 0 0
  let F : R →ₙ+* T := { toFun := f, map_mul' := hmul, map_zero' := h0, map_add' := hadd }
  refine ⟨F, ⟨hf, ?_, ?_⟩, ?_⟩
  · intro hi i x y hxy
    apply Subtype.ext
    apply hi
    change f x = f y
    rw [hf, hf, hxy]
  · intro hi x y hxy
    obtain ⟨i, hx, hy, -⟩ := hd x y
    change f x = f y at hxy
    rw [hf' i x hx, hf' i y hy] at hxy
    exact congrArg Subtype.val (hi i hxy)
  · rintro G ⟨hG, -⟩
    ext x
    exact hG (c x) ⟨x, hc x⟩

end W4g290630

open W4g290630 in
theorem OMA.solution : type_of% @OMA.S_mo_290630_c2.main := by
  refine ⟨?_, nonembeddable, ?_⟩
  · intro P _ S
    obtain ⟨R, hR, i, hi, hu⟩ := universal P S
    refine ⟨R, hR, i, hi, hu, fun h => ⟨R, hR, i, hi, h⟩, ?_⟩
    rintro ⟨T, hT, f, hf, hinj⟩
    obtain ⟨F, hF, -⟩ := hu T f hf
    intro x y hxy
    apply hinj
    rw [← hF, ← hF, hxy]
  · intro R T ι _ _ P φ hm hd h1 h2 h3
    exact glue R T ι P φ hm hd h1 h2 h3
