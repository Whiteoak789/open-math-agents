import OMAStatements.S_mo_313441_c2
import Mathlib

open CategoryTheory OMA.S_mo_313441_c2

namespace KBTetr

lemma unique_of_adj (A : Type) (R : Type ⥤ Type) (adj : expFunctor A ⊣ R) :
    Nonempty (Unique A) := by
  let f : (expFunctor A).obj A ⟶ Prop := TypeCat.ofHom fun φ : A → A => ∃ a : A, ∀ x, φ x = a
  let g : (expFunctor A).obj A ⟶ Prop := TypeCat.ofHom fun _ : A → A => True
  have hfg : f = g := by
    apply (adj.homEquiv A Prop).injective
    ext a
    let p : PUnit ⟶ A := TypeCat.ofHom fun _ => a
    have hp : (expFunctor A).map p ≫ f = (expFunctor A).map p ≫ g := by
      ext φ
      exact ⟨fun _ => trivial, fun _ => ⟨a, fun _ => rfl⟩⟩
    have h := congrArg (adj.homEquiv PUnit Prop) hp
    rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at h
    exact congrArg (fun q : PUnit ⟶ R.obj Prop => q PUnit.unit) h
  have h1 : f (fun x : A => x) := by rw [hfg]; trivial
  obtain ⟨a, ha⟩ := h1
  exact ⟨⟨⟨a⟩, fun x => ha x⟩⟩

/-- For a one-element set the exponential functor is the identity functor. -/
def isoId (A : Type) [Unique A] : expFunctor A ≅ 𝟭 Type :=
  NatIso.ofComponents (fun X => (Equiv.funUnique A X).toIso) (by intro X Y f; ext φ; rfl)

/-- Maps out of a one-element set are elements. -/
def pt (X : Type) : (PUnit ⟶ X) ≃ X where
  toFun f := f PUnit.unit
  invFun x := TypeCat.ofHom fun _ => x
  left_inv f := by ext ⟨⟩; rfl
  right_inv _ := rfl

end KBTetr
open KBTetr

theorem OMA.solution : type_of% @OMA.S_mo_313441_c2.main := by
  intro A
  refine ⟨⟨fun h => unique_of_adj A _ (Adjunction.ofIsLeftAdjoint _), ?_⟩, ?_⟩
  · rintro ⟨u⟩
    exact (Adjunction.ofNatIsoLeft Adjunction.id (isoId A).symm).isLeftAdjoint
  · rintro R ⟨adj⟩ X
    obtain ⟨u⟩ := unique_of_adj A R adj
    have e1 : (PUnit ⟶ R.obj X) ≃ ((expFunctor A).obj PUnit ⟶ X) := (adj.homEquiv _ _).symm
    have e2 : ((expFunctor A).obj PUnit ⟶ X) ≃ (PUnit ⟶ X) :=
      (((isoId A).app PUnit).homCongr (Iso.refl X))
    exact ⟨(pt _).symm.trans (e1.trans (e2.trans (pt X)))⟩
