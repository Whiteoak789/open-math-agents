import OMAStatements.S_mo_348574

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := fun h => by
  obtain ⟨⟨_, hT2⟩, _, _⟩ := h (OnePoint ℕ) ⊥ ⟨inferInstance, ⟨inferInstance, inferInstance⟩, bot_le,
    fun x U _ hx => ⟨{x}, @isOpen_discrete _ ⊥ (discreteTopology_bot _) _, rfl, by rwa [closure_singleton, Set.singleton_subset_iff]⟩⟩
  have key : ∀ U : Set (OnePoint ℕ), TopologicalSpace.GenerateOpen {U | @IsCompact _ ⊥ Uᶜ} U → U.Nonempty → Uᶜ.Finite := fun U hU => by
    induction hU with
    | basic _ hs => exact fun _ => @IsCompact.finite_of_discrete _ ⊥ _ (discreteTopology_bot _) hs
    | univ => exact fun _ => by simp
    | inter _ _ _ _ i1 i2 => exact fun hn => by rw [Set.compl_inter]; exact (i1 (hn.mono Set.inter_subset_left)).union (i2 (hn.mono Set.inter_subset_right))
    | sUnion _ _ ih => exact fun ⟨x, s, hs, hx⟩ => (ih s hs ⟨x, hx⟩).subset (Set.compl_subset_compl.2 (Set.subset_sUnion_of_mem hs))
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := @t2_separation (OnePoint ℕ) (TopologicalSpace.generateFrom {U | @IsCompact _ ⊥ Uᶜ}) hT2
    (OnePoint.infty : OnePoint ℕ) ((0 : ℕ) : OnePoint ℕ) (by simp)
  exact Set.infinite_univ <| ((key u hu ⟨_, hxu⟩).union (key v hv ⟨_, hyv⟩)).subset fun z _ => by
    by_contra hz; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz; exact Set.disjoint_left.1 huv hz.1 hz.2
