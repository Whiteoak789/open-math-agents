import OMAStatements.S_mo_347312
import Mathlib

-- Credit: @yhay81
open CategoryTheory OMA.S_mo_347312

theorem OMA.solution : type_of% @OMA.S_mo_347312.main := by
  intro k _ A _ _
  have ep {X Y : PAObj k A} {f g : PAHom X Y} (h : f.hom = g.hom) : f = g := by cases f; cases g; congr
  have ec {X Y : CUObj k A} {f g : CUHom X Y} (h : f.toPA = g.toPA) : f = g := by cases f; cases g; congr
  letI : SmallCategory (PAObj k A) :=
    { Hom := PAHom, id := fun _ => ⟨AlgHom.id k _, by ext; rfl⟩,
      comp := fun f g => ⟨g.hom.comp f.hom, by rw [← AlgHom.comp_assoc, g.comm, f.comm]⟩,
      id_comp := fun _ => ep (by ext; rfl), comp_id := fun _ => ep (by ext; rfl), assoc := fun _ _ _ => ep (by ext; rfl) }
  letI : SmallCategory (CUObj k A) :=
    { Hom := CUHom, id := fun _ => ⟨⟨AlgHom.id k _, by ext; rfl⟩, rfl⟩,
      comp := fun f g => ⟨⟨g.toPA.hom.comp f.toPA.hom, by rw [← AlgHom.comp_assoc, g.toPA.comm, f.toPA.comm]⟩, by simp [f.map_elem, g.map_elem]⟩,
      id_comp := fun _ => ec (ep (by ext; rfl)), comp_id := fun _ => ec (ep (by ext; rfl)), assoc := fun _ _ _ => ec (ep (by ext; rfl)) }
  exact ⟨⟨inferInstance, inferInstance, ⟨fun X => X.base, fun f => f.toPA, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ _ _ _ h => ec h⟩,
    fun _ _ f => by rw [← f.map_elem]; exact AlgHom.congr_fun f.toPA.comm _⟩
