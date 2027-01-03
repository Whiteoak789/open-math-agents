import OMAReductions.R_oeis_a370500_R1_H1_R1

-- Credit: @vavo

open OMA.S_oeis_a370500

private theorem freshTerm (l : List ℕ) (hh : 1 < l.headD 0) :
    0 < OMA.S_oeis_a370500.next l ∧ OMA.S_oeis_a370500.next l ∉ l := by
  let x := l.headD 0
  have hx : 1 < x := hh
  have hs : 1 < sopfr x := by
    unfold sopfr
    cases he : x.primeFactorsList with
    | nil => have := (Nat.primeFactorsList_eq_nil x).mp he; omega
    | cons q qs =>
      have hq : q ∈ x.primeFactorsList := by simp [he]
      have := (Nat.prime_of_mem_primeFactorsList hq).two_le
      rw [List.sum_cons]
      omega
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (l.sum + x + 1)
  have cop : Nat.Coprime p x := prime.coprime_iff_not_dvd.mpr fun h =>
    (show x < p by omega).not_ge (Nat.le_of_dvd (by omega) h)
  have bound : ∀ l : List ℕ, ∀ y ∈ l, y ≤ l.sum := by
    intro l y hy
    induction l with
    | nil => simp at hy
    | cons z zs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hy with rfl | h
      · omega
      · have := ih h; omega
  let S := {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m x ∧ ¬ Nat.Coprime (sopfr m) (sopfr x)}
  have hS : S.Nonempty := by
    have hpow := Nat.le_self_pow (show sopfr x ≠ 0 by omega) p
    refine ⟨p ^ sopfr x, by omega, fun h => ?_, cop.pow_left _, fun h => ?_⟩
    · have := bound l _ h
      omega
    · have hd : sopfr x ∣ sopfr (p ^ sopfr x) := by
        unfold sopfr
        rw [prime.primeFactorsList_pow, List.sum_replicate, nsmul_eq_mul]
        exact dvd_mul_right _ _
      exact hs.ne' (h.symm.eq_one_of_dvd hd)
  exact ⟨(Nat.sInf_mem hS).1, (Nat.sInf_mem hS).2.1⟩

private theorem history (k : ℕ) :
    1 < (terms k).headD 0 ∧ 1 ∈ terms k ∧ (terms k).Nodup ∧
    (∀ y ∈ terms k, 0 < y) ∧ (terms k).length = k + 2 := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨hh, h1, nd, pos, len⟩ := ih
    obtain ⟨hp, hn⟩ := freshTerm _ hh
    have ne : OMA.S_oeis_a370500.next (terms k) ≠ 1 := fun h => hn (h.symm ▸ h1)
    rw [terms]
    refine ⟨?_, List.mem_cons_of_mem _ h1, List.nodup_cons.mpr ⟨hn, nd⟩, ?_, ?_⟩
    · simp only [List.headD_cons]; omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact hp
      · exact pos y h
    · simp [len, Nat.add_assoc]

private theorem atIndex {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : n ≤ k) :
    a n = (terms k).reverse[n-1]'(by
      rw [List.length_reverse, (history k).2.2.2.2]; omega) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [a, if_neg (show n ≠ 0 by omega)]
    apply List.getD_eq_getElem
  | succ k hk ih =>
    have lt : n - 1 < (terms k).reverse.length := by
      rw [List.length_reverse, (history k).2.2.2.2]; omega
    simpa only [terms, List.reverse_cons, List.getElem_append_left lt] using ih

theorem OMA.solution : OMA.R_oeis_a370500_R1_H1_R1.H1 := by
  constructor
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    rw [atIndex hn n le_rfl]
    exact (history n).2.2.2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    rw [atIndex hi (i+j) (by omega), atIndex hj (i+j) (by omega)] at he
    have nd : (terms (i+j)).reverse.Nodup := List.nodup_reverse.mpr (history (i+j)).2.2.1
    have := nd.getElem_inj_iff.mp he
    omega
