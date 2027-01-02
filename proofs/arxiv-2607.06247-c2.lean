import OMAStatements.S_arxiv_2607_06247_c2
-- ID: arxiv-2607.06247-c2
-- UTC: 2027-01-02T17:12:34Z
-- SHA: 7c30d77b36fc9f074df9eaad46203f1bbc57fe9d
-- Model: GPT-6

open OMA.S_arxiv_2607_06247_c2
open OMA.S_arxiv_2607_06247_c2.Cat

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247_c2.main := by
  have ma (u v w : Cat) : minus (minus u v) w = minus u (minus v w) := by
    induction u with
    | e => rfl
    | node a b ia ib =>
      cases b with
      | e => simp [minus, ia]
      | node c d => cases d <;> simp only [minus] at ib ⊢ <;> rw [ib]
  have me (u : Cat) : minus u e = u := by
    induction u with
    | e => rfl
    | node a b ia ib => cases b <;> simp [minus, ia, ib]
  have ms (u v : Cat) : size (minus u v) = size u + size v := by
    induction u with
    | e => simp [minus, size]
    | node a b ia ib => cases b <;> simp only [minus, size] at * <;> omega
  have ps (u v : Cat) : size (plus u v) = size u + size v := by
    induction u with
    | e => simp [plus, size]
    | node a b ia ib => simp only [plus, size, ib]; omega
  have hs (u : Cat) : size (h u) = size u := by
    induction u with
    | e => rfl
    | node a b ia ib => simp only [h, ms, gamma, ps, lam, size, ia, ib]; omega
  have hp (u v : Cat) : h (plus u v) = minus (h v) (h u) := by
    induction u with
    | e => simp [plus, h, me]
    | node a b ia ib => rw [plus, h, ib, ma, h]
  have mg (u v : Cat) : minus (gamma u) v = plus u (lam v) := by
    induction u with
    | e => rfl
    | node a b ia ib =>
      unfold gamma lam at *
      rw [plus, plus]
      cases b <;> simp only [plus, minus] at * <;> rw [ib]
  have last (u v : Cat) : h (plus u (lam v)) = plus (h v) (lam (h u)) := by
    rw [hp, ← mg]; rfl
  have rl (u v : Cat) : rev (plus u (lam v)) = node (rev v) (rev u) := by
    induction u with
    | e => rfl
    | node a b ia ib => rw [plus, rev, ib, plus, rev]
  have rr (u : Cat) : rev (rev u) = u := by
    induction u with
    | e => rfl
    | node a b ia ib => rw [rev, rl, ia, ib]
  have cc (u : Cat) : corev (corev u) = u := by
    induction u with
    | e => rfl
    | node a b ia ib => rw [corev, corev, ia, ib]
  have hr (u : Cat) : h (rev u) = rev (corev u) := by
    induction u with
    | e => rfl
    | node a b ia ib => rw [rev, last, ia, ib, corev, rev]
  have fac (u : Cat) : h u = rev (corev (rev u)) := by
    simpa only [rr] using hr (rev u)
  have hh (u : Cat) : h (h u) = u := by rw [fac u, hr, cc, rr]
  have hm (u v : Cat) : h (minus u v) = plus (h v) (h u) := by
    simpa only [hh] using (congrArg h (hp (h v) (h u))).symm
  have inj (u v a b : Cat) (q : plus u (lam v) = plus a (lam b)) : u = a ∧ v = b := by
    have d := congrArg rev q
    rw [rl, rl, Cat.node.injEq] at d
    exact ⟨by simpa only [rr] using congrArg rev d.2, by simpa only [rr] using congrArg rev d.1⟩
  have fx (t : Cat) : h t = t ↔ t = e ∨ ∃ u, t = plus u (lam (h u)) := by
    constructor
    · intro q
      have d := rr t
      cases ht : rev t with
      | e => rw [ht] at d; exact Or.inl d.symm
      | node a b =>
        rw [ht, rev] at d
        rw [← d, last] at q
        exact Or.inr ⟨rev b, by rw [← d, (inj _ _ _ _ q).2]⟩
    · rintro (rfl | ⟨u, rfl⟩)
      · rfl
      · rw [last, hh]
  have stats (u v : Cat) :
      rpath (minus u v) = rpath u + rpath v ∧
      leaves (minus u v) + 1 = leaves u + leaves v := by
    induction u with
    | e => simp [minus, leaves, rpath, Nat.add_comm]
    | node a b ia ib =>
      cases b with
      | e => simp only [minus, leaves, rpath]; constructor <;> omega
      | node c d => cases d <;> simp only [minus, leaves, rpath] at ib ⊢ <;> constructor <;> omega
  have rg (u : Cat) : rpath (gamma u) = 1 := by
    induction u with
    | e => rfl
    | node a b ia ib =>
      cases b <;> simp only [gamma, lam, plus, rpath] at ib ⊢ <;> exact ib
  have rp (t : Cat) : rpath (h t) = subtrees t := by
    induction t with
    | e => rfl
    | node a b ia ib => rw [h, (stats _ _).1, rg, ib, subtrees, Nat.add_comm]
  have lg (a b : Cat) : leaves (gamma (node a b)) = leaves (node a b) + 1 := by
    induction b generalizing a with
    | e => simp [gamma, lam, plus, leaves]
    | node c d ic id =>
      have q := id c
      simp only [gamma, lam, plus, leaves] at q ⊢
      omega
  have ne (u : Cat) (q : u ≠ e) : h u ≠ e := by
    intro d
    exact q (by rw [← hh u, d]; rfl)
  have li (u : Cat) : u ≠ e → leaves (h u) = internal u := by
    induction u with
    | e => simp
    | node a b ia ib =>
      intro _
      have g : leaves (gamma (h a)) = internal a + 1 := by
        by_cases qa : a = e
        · subst a; rfl
        rw [← ia qa]
        cases d : h a with
        | e => exact (ne a qa d).elim
        | node c f => exact lg c f
      rw [h]
      have s := (stats (h b) (gamma (h a))).2
      cases b with
      | e => simp only [h, leaves, internal] at s ⊢; omega
      | node c d =>
        have z := ib (by intro j; cases j)
        simp only [internal]
        omega
  refine ⟨⟨ma, fun u => ⟨me u, rfl⟩, ms⟩, ⟨hs, hh, fun u v => ⟨hp u v, hm u v⟩, last⟩,
    ⟨fx, fun _ _ q => (inj _ _ _ _ q).1, ?_⟩,
    ⟨fun t => ⟨rp t, by simpa only [hh] using (rp (h t)).symm⟩,
      fun t ht => ⟨li t ht, by simpa only [hh] using (li (h t) (ne t ht)).symm⟩⟩,
    fun t => ⟨rr t, cc t⟩, fac, fun t => by unfold donagheyM; rw [rr, rr, hh]⟩
  intro t ht hn
  obtain ⟨u, rfl⟩ := ((fx t).mp ht).resolve_left hn
  exact ⟨size u, by rw [ps, lam, size, hs, size]; omega⟩
