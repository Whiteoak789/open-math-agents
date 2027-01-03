import OMAStatements.S_mo_413724
import Mathlib

namespace OMA.P_mo_413724

open CategoryTheory Bicategory OMA.S_mo_413724
open scoped Lax.LaxTrans

private theorem unit_mul (M : Monads) (x : M.obj point) :
    (M.mapId point).toNatTrans.app ((M.map (𝟙 point)).toFunctor.obj x) ≫
      (M.mapComp (𝟙 point) (𝟙 point)).toNatTrans.app x = 𝟙 _ := by
  simpa [show M.map₂ (ρ_ (𝟙 point)).hom = 𝟙 _ from M.map₂_id _] using
    (M.map₂_rightUnitor_hom_app (𝟙 point) x).symm

private def lift {M : Monads} {X : Cat} (f : M.obj point ⟶ X) : M ⟶ trivial X where
  app _ := f
  naturality _ := M.mapId point ▷ f
  naturality_id _ := (Category.id_comp _).trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm
  naturality_naturality {a b _ _} α := by
    obtain rfl : a = point := rfl
    obtain rfl : b = point := rfl
    obtain rfl := LocallyDiscrete.eq_of_hom α
    simp [Subsingleton.elim α (𝟙 _)]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_comp {a b c} g h := by
    obtain rfl : a = point := rfl
    obtain rfl : b = point := rfl
    obtain rfl : c = point := rfl
    obtain rfl : g = 𝟙 _ := rfl
    obtain rfl : h = 𝟙 _ := rfl
    ext x
    simp [OMA.S_mo_413724.trivial, asLax, Monad.id, ← Functor.map_comp, unit_mul]

private theorem naturality_to_trivial {M : Monads} {X : Cat}
    (f : M ⟶ trivial X) {a b} (g : a ⟶ b) :
    f.naturality g = M.mapId point ▷ f.app point :=
  (Category.id_comp _).symm.trans ((f.naturality_id point).trans
    ((Category.id_comp _).trans (Category.id_comp _)))

private theorem lift_unique {M : Monads} {X : Cat} (f : M ⟶ trivial X) :
    lift (f.app point) = f := by
  have h := @naturality_to_trivial _ _ f
  obtain ⟨app, nat, _, _, _⟩ := f
  unfold lift
  congr
  funext _ _ g
  exact (h g).symm

private theorem rightUniversal (M : Monads) (X : Cat) :
    HomIso (forgetHom M (trivial X)) := by
  refine ⟨⟨⟨fun h => Lax.LaxTrans.homCategory.ext fun _ => h⟩,
    ⟨fun {f g} (α : f.app point ⟶ g.app point) => ⟨⟨⟨fun _ => α, fun _ => ?_⟩⟩, rfl⟩⟩,
    ⟨fun f => ⟨lift f, ⟨Iso.refl _⟩⟩⟩⟩,
    Function.bijective_iff_has_inverse.2 ⟨lift, lift_unique, fun _ => rfl⟩⟩
  simp only [naturality_to_trivial]
  exact whisker_exchange (M.mapId point) α

private theorem noLeft :
    ¬ (∀ X : Cat, ∃ (M : Monads) (i : X ⟶ M.obj point),
      ∀ N : Monads, HomIso (forgetHom M N ⋙ Bicategory.precomp (N.obj point) i)) := by
  intro h
  let Y := Cat.of (ULift Prop)
  obtain ⟨M, i, hi⟩ := h Y
  let k : M.obj point ⟶ Y := ((Functor.const _).obj ⟨False⟩).toCatHom
  obtain ⟨f, hf⟩ := (hi (asLax Y
    ({ toFunctor := (Functor.const _).obj ⟨True⟩, η := { app _ := homOfLE fun _ => ⟨⟩ }, μ := 𝟙 _ } :
      Monad (ULift Prop)))).2.2 (i ≫ k)
  have hk : f.app point = k := congrArg (fun g : M ⟶ trivial Y => g.app point)
    ((hi (trivial Y)).2.1 hf : lift (f.app point) = lift k)
  have hh := (f.naturality (𝟙 point)).toNatTrans.app (i.toFunctor.obj ⟨True⟩)
  rw [hk] at hh
  exact hh.down.down ⟨⟩

end OMA.P_mo_413724

theorem OMA.solution : type_of% @OMA.S_mo_413724.main :=
  ⟨OMA.P_mo_413724.rightUniversal, OMA.P_mo_413724.noLeft⟩
