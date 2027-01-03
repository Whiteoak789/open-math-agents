import OMAReductions.R_oeis_a257339_R1

-- Step oeis-a257339.R1.H2: hypothesis H2 of reduction oeis-a257339.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) → ∀ q e : ℕ, q.Prime → 0 < e → ∃ n : ℕ, a n = q ^ e

theorem OMA.solution : OMA.R_oeis_a257339_R1.H2 := by
  open OMA.S_oeis_a257339 in
  have pinj : position.Injective := fun m => by
    induction m <;> rintro (_ | n) h <;> grind [position, nextPosition]
  intro a _ hg q e hq _
  by_contra! hnone
  have hinj : a.Injective := .of_lt_imp_ne fun i j h => (hg j (by omega)).1.2.1 i h
  obtain ⟨B, hB⟩ := ((Set.finite_Iio (q ^ e)).preimage hinj.injOn).bddAbove
  have H : ∀ n, (∀ i < n, Adjacent (position i) (position n) → q.Coprime (a i)) → n ≤ B := by
    intro n h
    by_contra hc
    exact hc (hB (((hg n (by omega)).2 ⟨pow_pos hq.pos e, fun i _ => hnone i,
      fun i h1 h2 => (h i h1 h2).pow_left e⟩).lt_of_ne (hnone n)))
  have hfin : ∀ p, {n | Adjacent p (position n)}.Finite := fun p =>
    ((Set.finite_Icc (p - 1) (p + 1)).preimage pinj.injOn).subset fun n h => by
      simp [Adjacent, Prod.le_def] at *
      omega
  obtain ⟨n, hn, hB'⟩ :=
    ((Set.finite_Iic B).biUnion fun j _ => hfin (position j)).infinite_compl.exists_gt B
  simp at hn
  exact hB'.not_ge (H n fun j _ h => hq.coprime_iff_not_dvd.2 fun d =>
    hn j (H j fun i hi h' => ((hg j (by omega)).1.2.2 i hi h').coprime_dvd_left d) h)
