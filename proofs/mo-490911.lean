import OMAStatements.S_mo_490911
open Set

theorem OMA.solution : type_of% @OMA.S_mo_490911.main := by
  letI : TopologicalSpace (Option Bool) :=
    { IsOpen := fun U => none ∈ U → U = univ, isOpen_univ := fun _ => rfl,
      isOpen_inter := fun _ _ hs ht h => by rw [hs h.1, ht h.2, inter_univ],
      isOpen_sUnion := fun _ h hz => let ⟨U, hU, hu⟩ := mem_sUnion.1 hz; eq_univ_of_subset (subset_sUnion_of_mem hU) (h U hU hu) }
  have tip (S : Set (Option Bool)) : none ∈ closure S ↔ S.Nonempty :=
    ⟨fun h => let ⟨y, _, hs⟩ := mem_closure_iff.1 h univ isOpen_univ trivial; ⟨y, hs⟩,
     fun h => mem_closure_iff.2 fun U hU hz => by simpa [hU hz] using h⟩
  have pt (b : Bool) (S : Set (Option Bool)) : some b ∈ closure S ↔ some b ∈ S :=
    ⟨fun h => let ⟨_, e, hy⟩ := mem_closure_iff.1 h {some b} (fun h => by cases h) rfl; e ▸ hy, fun h => subset_closure h⟩
  refine ⟨Option Bool, inferInstance, ?_, fun ed => ?_⟩
  · rintro A B C ha hb hc (x | x) ⟨⟨bc, ac⟩, ab⟩
    · rw [tip] at bc ac ab ⊢
      by_cases a : none ∈ A
      · simpa [ha a] using bc
      by_cases b : none ∈ B
      · simpa [hb b] using ac
      by_cases c : none ∈ C
      · simpa [hc c] using ab
      obtain ⟨x, hx, hx'⟩ := ab; obtain ⟨y, hy, hy'⟩ := ac; obtain ⟨z, hz, hz'⟩ := bc
      rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;>
        first | contradiction | exact ⟨some false, ⟨by assumption, by assumption⟩, by assumption⟩ | exact ⟨some true, ⟨by assumption, by assumption⟩, by assumption⟩
    · rw [pt] at bc ac ab ⊢; exact ⟨ab, bc.2⟩
  · have un : closure ({some true} : Set (Option Bool)) = univ := ed.open_closure _ (fun h => by cases h) ((tip _).2 (singleton_nonempty _))
    exact (by decide : some false ∉ ({some true} : Set (Option Bool))) ((pt _ _).1 (by simp [un]))
