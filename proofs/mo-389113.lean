import OMAStatements.S_mo_389113
open List Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389113.main) := by
  classical
  rintro ⟨γ, hγ, h⟩
  obtain ⟨a, ha⟩ := exists_nat_gt (2 / (1 - 2 * γ))
  have ha' := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 - 2 * γ)).1 ha
  obtain ⟨U, W, F, _, -, -, hc, hF, hno, l, -, hm, hch⟩ := h (Fin a × Bool) ⟨fun x y => x.2 = false ∧ y.2 = true⟩
  have hl : l.length ≤ 2 := by
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> try simp
    simp only [isChain_cons_cons] at hch
    exact Bool.noConfusion (hch.1.2.symm.trans hch.2.1.1)
  have h1 := card_le_card (show (univ : Finset (Fin a × Bool)) ⊆ ((U ∪ W) ∪ F) ∪ l.toFinset from fun v _ => by
    simp only [mem_union, mem_toFinset]; have := hm v; tauto)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  have := card_union_le ((U ∪ W) ∪ F) l.toFinset
  have := card_union_le (U ∪ W) F
  have := toFinset_card_le l
  have hss u (hu : u ∈ U) w (hw : w ∈ W) : u.2 = w.2 := by
    have hn : ¬ (u.2 = false ∧ w.2 = true) ∧ ¬ (w.2 = false ∧ u.2 = true) := hno u hu w hw
    revert hn; cases u.2 <;> cases w.2 <;> decide
  have hUW : (U ∪ W).card ≤ a := by
    rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp only [empty_union, card_empty] at *; omega
    obtain ⟨w, hw⟩ := card_pos.1 (hc ▸ card_pos.2 ⟨u, hu⟩)
    have sd x (hx : x ∈ U ∪ W) : x.2 = u.2 := (mem_union.1 hx).elim
      (fun hx => (hss x hx w hw).trans (hss u hu w hw).symm) (fun hx => (hss u hu x hx).symm)
    simpa using card_le_card_of_injOn (t := univ) Prod.fst (fun _ _ => mem_univ _)
      (fun x hx y hy e => Prod.ext e ((sd x hx).trans (sd y hy).symm))
  have hFr : (a : ℝ) ≤ (F.card : ℝ) + 2 := by exact_mod_cast (show a ≤ F.card + 2 by omega)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hF
  nlinarith
