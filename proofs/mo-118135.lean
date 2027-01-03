import OMAStatements.S_mo_118135
open Finset OMA.S_mo_118135

theorem OMA.solution : type_of% @OMA.S_mo_118135.main := fun n d k m _ _ => by
  classical
  let om (H : Finset (Finset (V n))) := univ \ H.biUnion id
  have fm (B : Finset (V n)) : exactCount n d m B = ((((flats n d).powersetCard m).filter fun H => om H = B).card : ℤ) := by
    have ca (D : Finset (V n)) : ((avoid n d D).card.choose m : ℤ) = ∑ H ∈ (flats n d).powersetCard m, if D ⊆ om H then 1 else 0 := by
      rw [← card_powersetCard, sum_boole]; congr 2; ext H
      simp only [mem_filter, mem_powersetCard, avoid, om, subset_iff, mem_sdiff, mem_univ, true_and, mem_biUnion, id_eq, disjoint_left]; grind
    have ks (U : Finset (V n)) : (∑ C ∈ (univ \ B).powerset, if B ∪ C ⊆ U then (-1 : ℤ) ^ C.card else 0) = if U = B then 1 else 0 := by
      by_cases hb : B ⊆ U
      · simp only [union_subset_iff, hb, true_and]; rw [← sum_filter]
        rw [show ((univ \ B).powerset.filter fun C => C ⊆ U) = (U \ B).powerset by
          ext C; simp only [mem_filter, mem_powerset, subset_iff, mem_sdiff, mem_univ, true_and]; grind, sum_powerset_neg_one_pow_card]
        simp only [sdiff_eq_empty_iff_subset.trans ⟨fun h => Subset.antisymm h hb, fun h => h ▸ Subset.rfl⟩]
      · simp [union_subset_iff, hb, (show U ≠ B from fun h => hb (h ▸ Subset.rfl))]
    unfold exactCount; simp_rw [ca, mul_sum, mul_ite, mul_one, mul_zero]; rw [sum_comm]; simp_rw [ks]; rw [sum_boole]
  simp_rw [fm, Int.natCast_pos, card_pos, Finset.Nonempty, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨H, hf, hm, hk⟩ => ⟨om H, hk, H, ⟨hf, hm⟩, rfl⟩, fun ⟨B, hk, H, ⟨hf, hm⟩, he⟩ => ⟨H, hf, hm, (congrArg card he).trans hk⟩⟩
