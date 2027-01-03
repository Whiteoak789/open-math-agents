import OMAStatements.S_mo_364121

open OMA.S_mo_364121 Finset

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_364121.main := by
  intro n ω p G hn hω hp hE hbound
  let U : Finset (Finset (Fin n)) := univ.powersetCard ω
  have hU : (0 : ℝ) < U.card := by simpa [U] using (Nat.cast_pos.2 (Nat.choose_pos hω) : (0 : ℝ) < n.choose ω)
  let bad := U.filter fun W => ¬ IsEdgeResolving G W
  have hsub : bad ⊆ G.edgeFinset.offDiag.biUnion fun e => U.filter fun W => ¬ distinguishes G W e.1 e.2 := by
    intro W hW
    simp only [bad, mem_filter, IsEdgeResolving, not_forall] at hW
    rcases hW with ⟨hWU, e₁, he₁, e₂, he₂, hne, hnd⟩
    exact mem_biUnion.2 ⟨(e₁, e₂), mem_offDiag.2 ⟨he₁, he₂, hne⟩, mem_filter.2 ⟨hWU, hnd⟩⟩
  have hden : (0 : ℝ) < (n : ℝ) ^ 4 * p ^ 2 := by have : (0 : ℝ) < n := mod_cast hn; positivity
  have hsum : (bad.card : ℝ) ≤ G.edgeFinset.offDiag.card * (U.card / ((n : ℝ) ^ 4 * p ^ 2)) := calc
    (bad.card : ℝ) ≤ ∑ e ∈ G.edgeFinset.offDiag, ((U.filter fun W => ¬ distinguishes G W e.1 e.2).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _e ∈ G.edgeFinset.offDiag, (U.card / ((n : ℝ) ^ 4 * p ^ 2)) := sum_le_sum fun e he => by
      rcases mem_offDiag.1 he with ⟨h1, h2, hne⟩
      have h := (div_le_iff₀ hU).1 (hbound e.1 h1 e.2 h2 hne); linarith [show 1 / ((n : ℝ) ^ 4 * p ^ 2) * U.card = U.card / ((n : ℝ) ^ 4 * p ^ 2) by ring]
    _ = _ := by simp
  have hoff : (G.edgeFinset.offDiag.card : ℝ) < (n : ℝ) ^ 4 * p ^ 2 := by
    rw [offDiag_card]
    rcases Nat.eq_zero_or_pos G.edgeFinset.card with h0 | hpos
    · simpa [h0] using hden
    · have h1 : ((G.edgeFinset.card * G.edgeFinset.card - G.edgeFinset.card : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) ^ 2 := by
        have : G.edgeFinset.card * G.edgeFinset.card - G.edgeFinset.card < G.edgeFinset.card * G.edgeFinset.card :=
          Nat.sub_lt (Nat.mul_pos hpos hpos) hpos
        simpa [sq, Nat.cast_mul] using (Nat.cast_lt (α := ℝ).2 this)
      have h2 : (G.edgeFinset.card : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 * p) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2
      linarith [show ((n : ℝ) ^ 2 * p) ^ 2 = (n : ℝ) ^ 4 * p ^ 2 by ring]
  have hlt : bad.card < U.card := Nat.cast_lt.1 <|
    hsum.trans_lt (by simpa [mul_div_cancel₀ _ hden.ne'] using mul_lt_mul_of_pos_right hoff (div_pos hU hden))
  obtain ⟨W, hW⟩ : (U \ bad).Nonempty := nonempty_iff_ne_empty.2 fun he =>
    hlt.not_ge (card_le_card (sdiff_eq_empty_iff_subset.1 he))
  rw [mem_sdiff] at hW
  exact ⟨W, (mem_powersetCard.1 hW.1).2, by_contra fun hn => hW.2 (mem_filter.2 ⟨hW.1, hn⟩)⟩
