import OMAStatements.S_mo_366376_c2
import Mathlib

namespace MO366376C2

open OMA.S_mo_366376_c2

theorem mem_row {α : Type} [PartialOrder α] (h : ∀ x y : α, x ≤ y → x = y)
    (I : LowerSet α) (x : α) : x ∈ row I ↔ x ∉ I := by
  unfold row
  rw [mem_lowerClosure]
  constructor
  · rintro ⟨a, ha, hxa⟩
    have := h _ _ hxa
    subst this
    exact ha.1
  · intro hx
    refine ⟨x, ⟨hx, fun y _ hyx => ?_⟩, le_rfl⟩
    rw [h _ _ hyx]

theorem mem_star {α : Type} [PartialOrder α] (h : ∀ x y : α, x ≤ y → x = y)
    (a b : LowerSet α) (x : α) :
    x ∈ star a b ↔ (x ∈ a ∨ x ∈ b) ∧ ¬ (x ∈ a ∧ x ∈ b) := by
  unfold OMA.S_mo_366376_c2.star
  rw [LowerSet.mem_inf_iff, LowerSet.mem_sup_iff, mem_row h, LowerSet.mem_inf_iff]

end MO366376C2

open OMA.S_mo_366376_c2 MO366376C2 in
theorem OMA.solution : type_of% @OMA.S_mo_366376_c2.main := by
  intro α _ h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I
    ext x
    simp only [SetLike.mem_coe, Set.mem_compl_iff]
    exact mem_row h I x
  · intro a b
    ext x
    simp only [SetLike.mem_coe, mem_star h]
    tauto
  · intro a b c
    ext x
    simp only [SetLike.mem_coe, mem_star h]
    tauto
  · intro a
    ext x
    simp only [SetLike.mem_coe, mem_star h]
    simp
  · intro a
    ext x
    simp only [SetLike.mem_coe, mem_star h]
    simp
