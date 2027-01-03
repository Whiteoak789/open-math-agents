import OMAStatements.S_arxiv_1801_09117_c2
import Mathlib

open OMA.S_arxiv_1801_09117_c2

-- A group that embeds into a soluble centralizer is soluble.
theorem soluble_of_commuting_embedding {A B} [Group A] [Group B] {z : B}
    (h : Group.IsSolvable (Subgroup.centralizer {z})) (f : A →* B) (hf : Function.Injective f)
    (c : ∀ a, z * f a = f a * z) : Group.IsSolvable A :=
  Group.isSolvable_of_isSolvable_injective
    (f := f.codRestrict (Subgroup.centralizer {z}) fun a _ h => h ▸ c a) fun _ _ h => hf congr($h.1)

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_09117_c2.main := by
  refine ⟨fun G _ H hG y hy => soluble_of_commuting_embedding (hG y (by simpa))
      (H.subtype.comp (Subgroup.subtype _)) (H.subtype_injective.comp Subtype.val_injective)
      fun a => congr($(a.2 y rfl).1),
    fun G H _ _ _ _ hG hH => ⟨fun hs => ?_, fun ⟨_, _⟩ _ _ => inferInstance⟩⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 2 hG.two_dvd
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' 2 hH.two_dvd
  exact ⟨soluble_of_commuting_embedding (hs (1, b) (by simpa [Prod.orderOf])) (.inl G H)
      (Prod.mk_left_injective 1) (by simp),
    soluble_of_commuting_embedding (hs (a, 1) (by simpa [Prod.orderOf])) (.inr G H)
      (Prod.mk_right_injective 1) (by simp)⟩
