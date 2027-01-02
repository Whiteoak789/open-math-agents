import OMAStatements.S_oeis_a262599

open OMA.S_oeis_a262599

private lemma a_def {n : ℕ} (hn : 0 < n) : a n = chooseTerm n (fun i => a i) := by
  rw [a.eq_def, if_neg hn.ne']

private lemma elig_of_pos {n : ℕ} (hn : 0 < n) (ha : 0 < a n) : Eligible n (fun i => a i) (a n) := by
  classical
  rw [a_def hn] at ha ⊢; unfold chooseTerm at ha ⊢
  split_ifs at ha ⊢ with h h'
  · exact (Nat.find_spec h).2
  · exact Nat.find_spec h'
  · omega

private lemma a_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  classical
  let s := (Finset.range (n + 1)).filter fun m => 0 < m ∧ m.totient = n.totient
  have hex : ∃ m, Eligible n (fun i => a i) m := by
    by_contra h
    have hsurj : Set.SurjOn a (↑(s.erase n)) (↑s) := fun m hm => by
      have hmf := (Finset.mem_filter.1 hm).2
      have : ∃ i : Fin n, 0 < (i : ℕ) ∧ a i = m := by by_contra! u; exact h ⟨m, hmf.1, hmf.2, u⟩
      obtain ⟨i, hi, him⟩ := this
      have ht := (elig_of_pos hi (him ▸ hmf.1)).2.1
      exact ⟨i, Finset.mem_erase.2 ⟨i.isLt.ne, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by omega), hi, (him ▸ ht).symm.trans hmf.2⟩⟩, him⟩
    exact (Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hn, rfl⟩)).not_ge
      (Finset.card_le_card_of_surjOn a hsurj)
  rw [a_def hn]; unfold chooseTerm
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact (Nat.find_spec hex).1

private lemma choose_above {n m : ℕ} (hn : 0 < n) (hnm : n < m) (hm : Eligible n (fun i => a i) m) :
    n < a n ∧ a n ≤ m := by
  classical
  have hex : ∃ k, n < k ∧ Eligible n (fun i => a i) k := ⟨m, hnm, hm⟩
  rw [a_def hn]; unfold chooseTerm; rw [dif_pos hex]
  exact ⟨(Nat.find_spec hex).1, Nat.find_min' hex ⟨hnm, hm⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a262599.main := by
  classical
  intro carmichael n hn fixed
  obtain ⟨m, hm, hmn, hmt⟩ := carmichael n hn
  have hnu : ∀ i : Fin n, 0 < (i : ℕ) → a i ≠ n := by simpa [fixed] using (elig_of_pos hn (a_pos hn)).2.2
  have hne {i : ℕ} (hin : i < n) (ht : i.totient = n.totient) : Eligible i (fun j => a j) n :=
    ⟨hn, ht.symm, fun j hj => hnu ⟨j, j.isLt.trans hin⟩ hj⟩
  rcases lt_or_gt_of_ne hmn with hmn | hnm
  · let P (k : ℕ) := 0 < k ∧ k.totient = n.totient
    set p := Nat.findGreatest P (n - 1)
    have hp : P p := Nat.findGreatest_spec (by omega : m ≤ n - 1) ⟨hm, hmt⟩
    have hpn : p < n := by have := Nat.findGreatest_le (P := P) (n - 1); omega
    obtain ⟨hpa, han⟩ := choose_above hp.1 hpn (hne hpn hp.2)
    have heq : a p = n := le_antisymm han (by
      by_contra! hlt
      have := Nat.le_findGreatest (P := P) (by omega : a p ≤ n - 1)
        ⟨a_pos hp.1, (elig_of_pos hp.1 (a_pos hp.1)).2.1.trans hp.2⟩
      omega)
    exact hnu ⟨p, hpn⟩ hp.1 heq
  · have hme : Eligible n (fun i => a i) m := ⟨hm, hmt, fun i hi him => by
      change a i = m at him
      have ht := (elig_of_pos hi (him ▸ hm)).2.1; rw [him] at ht
      have hb := (choose_above hi i.isLt (hne i.isLt (ht.symm.trans hmt))).2; omega⟩
    have := (choose_above hn hnm hme).1; omega
