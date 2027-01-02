import OMAStatements.S_mo_31767_c2

namespace OMA.P_mo_31767_c2

open OMA.S_mo_31767_c2

lemma suf (n : ℕ) (x : Fin n → Fin 2) (i : Fin n) :
    ∑ j ∈ Finset.Ici i, (x j : ℕ) = ∑ j, if i ≤ j then (x j : ℕ) else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext j; simp

lemma wt_cons (n : ℕ) (a : Fin 2) (y : Fin n → Fin 2) :
    ∑ i, ((Fin.cons a y : Fin (n+1) → Fin 2) i : ℕ) = (a : ℕ) + ∑ i, (y i : ℕ) := by
  rw [Fin.sum_univ_succ]; simp

lemma rec (n : ℕ) (a : Fin 2) (y : Fin n → Fin 2) :
    lexIdx (n+1) (Fin.cons a y) = (a : ℕ) * Nat.choose n ((a : ℕ) + ∑ i, (y i : ℕ)) + lexIdx n y := by
  unfold lexIdx
  simp only [suf]
  rw [Fin.sum_univ_succ]
  congr 1
  · simp [Fin.sum_univ_succ]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.sum_univ_succ, Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.succ_le_succ_iff]
    have h1 : ¬ (j.succ ≤ (0 : Fin (n+1))) := by simp [Fin.le_def]
    simp only [h1, if_false, zero_add]
    congr 2
    omega

lemma bound : ∀ (n : ℕ) (x : Fin n → Fin 2), lexIdx n x < Nat.choose n (∑ i, (x i : ℕ)) := by
  intro n
  induction n with
  | zero => intro x; simp [lexIdx]
  | succ n ih =>
    intro x
    rw [← Fin.cons_self_tail x, rec, wt_cons]
    have h := ih (Fin.tail x)
    generalize x 0 = a
    generalize lexIdx n (Fin.tail x) = L at h
    generalize ∑ i, (Fin.tail x i : ℕ) = w at h
    fin_cases a
    · have : n.choose w ≤ (n + 1).choose w := Nat.choose_le_succ n w
      simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, zero_mul, zero_add]
      omega
    · have : (n + 1).choose (w + 1) = n.choose w + n.choose (w + 1) := Nat.choose_succ_succ n w
      simp only [Fin.mk_one, Fin.isValue, Fin.val_one]
      rw [add_comm 1 w]
      omega

lemma inj : ∀ (n : ℕ) (x y : Fin n → Fin 2), ∑ i, (x i : ℕ) = ∑ i, (y i : ℕ) →
    lexIdx n x = lexIdx n y → x = y := by
  intro n
  induction n with
  | zero => intro x y _ _; funext i; exact i.elim0
  | succ n ih =>
    intro x y hw hl
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y] at hw hl ⊢
    rw [rec, rec] at hl
    rw [wt_cons, wt_cons] at hw
    have bx := bound n (Fin.tail x)
    have by' := bound n (Fin.tail y)
    have key : x 0 = y 0 := by
      generalize x 0 = a at hw hl
      generalize y 0 = b at hw hl
      fin_cases a <;> fin_cases b <;> simp_all <;> omega
    rw [key] at hw hl ⊢
    have hw' : ∑ i, (Fin.tail x i : ℕ) = ∑ i, (Fin.tail y i : ℕ) := by omega
    rw [hw'] at hl
    have hl' : lexIdx n (Fin.tail x) = lexIdx n (Fin.tail y) := by omega
    rw [ih _ _ hw' hl']

lemma surj : ∀ (n k m : ℕ), m < Nat.choose n k →
    ∃ x : Fin n → Fin 2, ∑ i, (x i : ℕ) = k ∧ lexIdx n x = m := by
  intro n
  induction n with
  | zero =>
    intro k m hm
    have hk : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · rw [Nat.choose_eq_zero_of_lt h] at hm; omega
    subst hk
    refine ⟨fun i => i.elim0, by simp, ?_⟩
    simp at hm; simp [lexIdx]; omega
  | succ n ih =>
    intro k m hm
    by_cases h : m < Nat.choose n k
    · obtain ⟨y, hy, hl⟩ := ih k m h
      refine ⟨Fin.cons 0 y, ?_, ?_⟩
      · rw [wt_cons]; simp [hy]
      · rw [rec]; simp [hl]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        rcases k with _ | k'
        · simp at hm h; omega
        · exact ⟨k', rfl⟩
      have hc : (n + 1).choose (k' + 1) = n.choose k' + n.choose (k' + 1) :=
        Nat.choose_succ_succ n k'
      have hm' : m < n.choose k' + n.choose (k' + 1) := hc ▸ hm
      have h' : n.choose (k' + 1) ≤ m := Nat.le_of_not_lt h
      clear hm hc
      obtain ⟨y, hy, hl⟩ := ih k' (m - Nat.choose n (k' + 1)) (by omega)
      refine ⟨Fin.cons 1 y, ?_, ?_⟩
      · rw [wt_cons]; simp [hy]; omega
      · rw [rec]; simp [hy, hl]; rw [add_comm 1 k']; omega

end OMA.P_mo_31767_c2

/-- Recursion on the first bit: index(a,y) = a*C(n, wt) + index(y); induct on n. -/
theorem OMA.solution : type_of% @OMA.S_mo_31767_c2.main := by
  intro n k _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_setOf_eq] at hx
    have := OMA.P_mo_31767_c2.bound n x
    rw [hx] at this
    simp only [Set.mem_Icc]
    omega
  · intro x hx y hy h
    simp only [Set.mem_setOf_eq] at hx hy
    simp only at h
    exact OMA.P_mo_31767_c2.inj n x y (hx.trans hy.symm) (by omega)
  · intro m hm
    simp only [Set.mem_Icc] at hm
    obtain ⟨x, hx, hl⟩ := OMA.P_mo_31767_c2.surj n k (m - 1) (by omega)
    exact ⟨x, hx, by simp only; omega⟩
