import OMAStatements.S_mo_31767_c2

open OMA.S_mo_31767_c2

namespace OMA.P_mo_31767_c2

def weight {n : ℕ} (x : Fin n → Fin 2) : ℕ := ∑ i, (x i : ℕ)

theorem weight_cons {n : ℕ} (a : Fin 2) (x : Fin n → Fin 2) :
    weight (Fin.cons a x) = (a : ℕ) + weight x := by
  simp only [weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem rank_cons {n : ℕ} (a : Fin 2) (x : Fin n → Fin 2) :
    lexIdx (n + 1) (Fin.cons a x) =
      (a : ℕ) * Nat.choose n (weight (Fin.cons a x)) + lexIdx n x := by
  unfold lexIdx
  rw [Fin.sum_univ_succ]
  have hi : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by
    ext j
    simp
  simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.cons_zero,
    hi, Fin.sum_Ici_succ, Fin.cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.val_succ]
  have h : n - ((i : ℕ) + 1) = n - 1 - (i : ℕ) := by omega
  rw [h]

theorem rank_zero {n : ℕ} (x : Fin n → Fin 2) :
    lexIdx (n + 1) (Fin.cons 0 x) = lexIdx n x := by
  rw [rank_cons]
  simp

theorem rank_one {n k : ℕ} (x : Fin n → Fin 2) (hx : weight (Fin.cons 1 x) = k) :
    lexIdx (n + 1) (Fin.cons 1 x) = Nat.choose n k + lexIdx n x := by
  rw [rank_cons, hx]
  simp

theorem binary_cons {n : ℕ} (x : Fin (n + 1) → Fin 2) :
    (∃ y : Fin n → Fin 2, x = Fin.cons 0 y) ∨
    (∃ y : Fin n → Fin 2, x = Fin.cons 1 y) := by
  have h : x 0 = 0 ∨ x 0 = 1 := by
    have hb := (x 0).isLt
    have hv : (x 0 : ℕ) = 0 ∨ (x 0 : ℕ) = 1 := by omega
    exact hv.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases h with h | h
  · exact Or.inl ⟨Fin.tail x, by rw [← h, Fin.cons_self_tail]⟩
  · exact Or.inr ⟨Fin.tail x, by rw [← h, Fin.cons_self_tail]⟩

theorem rank_bij (n k : ℕ) :
    Set.BijOn (lexIdx n) {x | weight x = k} (Set.Iio (Nat.choose n k)) := by
  induction n generalizing k with
  | zero =>
    have hw (x : Fin 0 → Fin 2) : weight x = 0 := by simp [weight]
    have hr (x : Fin 0 → Fin 2) : lexIdx 0 x = 0 := by simp [lexIdx]
    refine ⟨?_, fun _ _ _ _ _ => Subsingleton.elim _ _, ?_⟩
    · intro x hx
      change weight x = k at hx
      subst k
      simp [hw, hr]
    · intro r hrange
      change r < Nat.choose 0 k at hrange
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right] at hrange
        let z : Fin 0 → Fin 2 := fun _ => 0
        exact ⟨z, hw z, (hr z).trans (by omega)⟩
      | succ k => simp at hrange
  | succ n ih =>
    cases k with
    | zero =>
      have hw (x : Fin (n + 1) → Fin 2) (hx : weight x = 0) : x = fun _ => 0 := by
        funext i
        apply Fin.ext
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hx i (Finset.mem_univ i)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [hw x hx]
        simp [lexIdx]
      · intro x hx y hy _
        exact (hw x hx).trans (hw y hy).symm
      · intro r hr
        change r < Nat.choose (n + 1) 0 at hr
        simp only [Nat.choose_zero_right] at hr
        exact ⟨fun _ => 0, by simp [weight], by simpa [lexIdx] using (show 0 = r by omega)⟩
    | succ k =>
      have h0 (x : Fin n → Fin 2) (hx : weight (Fin.cons 0 x) = k + 1) :
          weight x = k + 1 := by simpa [weight_cons] using hx
      have h1 (x : Fin n → Fin 2) (hx : weight (Fin.cons 1 x) = k + 1) :
          weight x = k := by
        simp only [weight_cons, Fin.val_one] at hx
        omega
      have upper0 (x : Fin n → Fin 2) (hx : weight (Fin.cons 0 x) = k + 1) :
          lexIdx n x < Nat.choose n (k + 1) := (ih (k + 1)).1 (h0 x hx)
      have upper1 (x : Fin n → Fin 2) (hx : weight (Fin.cons 1 x) = k + 1) :
          lexIdx n x < Nat.choose n k := (ih k).1 (h1 x hx)
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        change lexIdx (n + 1) x < Nat.choose (n + 1) (k + 1)
        rw [Nat.choose_succ_succ']
        rcases binary_cons x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · rw [rank_zero]
          have := upper0 y hx
          omega
        · rw [rank_one y hx]
          have := upper1 y hx
          omega
      · intro x hx y hy eq
        rcases binary_cons x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
          rcases binary_cons y with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · rw [rank_zero, rank_zero] at eq
          rw [(ih (k + 1)).2.1 (h0 x hx) (h0 y hy) eq]
        · rw [rank_zero, rank_one y hy] at eq
          have := upper0 x hx
          omega
        · rw [rank_one x hx, rank_zero] at eq
          have := upper0 y hy
          omega
        · rw [rank_one x hx, rank_one y hy] at eq
          rw [(ih k).2.1 (h1 x hx) (h1 y hy) (by omega)]
      · intro r hr
        change r < Nat.choose (n + 1) (k + 1) at hr
        rw [Nat.choose_succ_succ'] at hr
        by_cases h : r < Nat.choose n (k + 1)
        · obtain ⟨x, hx, he⟩ := (ih (k + 1)).2.2 h
          exact ⟨Fin.cons 0 x, by simpa [weight_cons] using hx, (rank_zero x).trans he⟩
        · obtain ⟨x, hx, he⟩ := (ih k).2.2
            (show r - Nat.choose n (k + 1) < Nat.choose n k by omega)
          have hw : weight (Fin.cons 1 x) = k + 1 := by
            change weight x = k at hx
            simp [weight_cons, hx, Nat.add_comm]
          exact ⟨Fin.cons 1 x, hw, (rank_one x hw).trans (by omega)⟩

end OMA.P_mo_31767_c2

open OMA.P_mo_31767_c2

theorem OMA.solution : type_of% @OMA.S_mo_31767_c2.main := by
  intro n k _
  have h := rank_bij n k
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hb : lexIdx n x < Nat.choose n k := h.1 hx
    change 1 ≤ lexIdx n x + 1 ∧ lexIdx n x + 1 ≤ Nat.choose n k
    omega
  · intro x hx y hy he
    change lexIdx n x + 1 = lexIdx n y + 1 at he
    exact h.2.1 hx hy (by omega)
  · intro r hr
    obtain ⟨hl, hu⟩ := hr
    obtain ⟨x, hx, he⟩ := h.2.2 (show r - 1 < Nat.choose n k by omega)
    exact ⟨x, hx, show lexIdx n x + 1 = r by omega⟩
