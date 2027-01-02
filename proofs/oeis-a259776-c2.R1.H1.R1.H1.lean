import OMAReductions.R_oeis_a259776_c2_R1_H1_R1

-- Credit: @JJYYY-JJY
-- OEIS A259776, width two: https://oeis.org/A259776

/-!
The two exceptional columns left after expanding the first row have labels in {-2,-1,0,1}.
All the other columns still have their ordinary labels. This gives six counts, of which the
ordinary count satisfies a recurrence of order five. Its constant coefficient is nonzero, so
an eventual relation pulls back to index zero. A short integer linear combination of five
rows of the shifted Hankel matrix then rules out all orders below five simultaneously.
-/

namespace OMA.WidthTwo

open OMA.S_oeis_a259776_c2

/-- Count assignments of the given column labels to consecutive rows starting at zero. -/
private def count {n : ℕ} (l : Fin n → ℤ) : ℚ :=
  ∑ p : Equiv.Perm (Fin n), if ∀ i : Fin n,
    1 ≤ (l (p i) - i.val).natAbs ∧ (l (p i) - i.val).natAbs ≤ 2 then 1 else 0

private def label (x y : ℤ) (i : ℕ) : ℤ := if i = 0 then x else if i = 1 then y else i

private def F (n : ℕ) (x y : ℤ) : ℚ := count fun i : Fin n ↦ label x y i.val

private lemma ordinary (n : ℕ) : F n 0 1 = (A n 2 : ℚ) := by
  have h (i : ℕ) : label 0 1 i = i := by unfold label; split_ifs <;> omega
  simp only [F, count, h, Finset.sum_boole, A]

/-- Delete column j by swapping it with column zero and shift all labels by one. -/
private def cut {n : ℕ} (l : Fin (n + 1) → ℤ) (j : Fin (n + 1)) (i : Fin n) : ℤ :=
  l (Equiv.swap 0 j i.succ) - 1

private lemma expand {n : ℕ} (l : Fin (n + 1) → ℤ) :
    count l = ∑ j : Fin (n + 1),
      if 1 ≤ (l j).natAbs ∧ (l j).natAbs ≤ 2 then count (cut l j) else 0 := by
  unfold count
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.toEmbedding_apply, Fin.forall_fin_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Fin.val_zero, Nat.cast_zero, sub_zero,
    Fin.val_succ, Nat.cast_add, Nat.cast_one, add_comm (↑_ : ℤ) 1, ← sub_sub, cut]
  by_cases h : 1 ≤ (l j).natAbs ∧ (l j).natAbs ≤ 2 <;>
    simp only [h, true_and, false_and, if_true, if_false, Finset.sum_const_zero]
  apply Finset.sum_congr rfl
  intro p _
  split
  · symm; apply if_pos; assumption
  · symm; apply if_neg; assumption

private lemma swap_labels {n : ℕ} (l : Fin n → ℤ) (e : Equiv.Perm (Fin n)) :
    count (l ∘ e) = count l := by
  unfold count
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun p : Equiv.Perm (Fin n) ↦ if ∀ i : Fin n,
    1 ≤ (l (p i) - i.val).natAbs ∧ (l (p i) - i.val).natAbs ≤ 2 then (1 : ℚ) else 0)

/-- A label of -3 has passed its last possible row. -/
private lemma expired (n : ℕ) (y : ℤ) : F (n + 1) (-3) y = 0 := by
  unfold F count
  apply Finset.sum_eq_zero
  intro p _
  apply if_neg
  intro h
  have bad := (h (p.symm 0)).2
  simp only [Equiv.apply_symm_apply, Fin.val_zero, label, if_true] at bad
  omega

private lemma step (n : ℕ) (x y : ℤ) :
    F (n + 3) x y =
      (if 1 ≤ x.natAbs ∧ x.natAbs ≤ 2 then F (n + 2) (y - 1) 1 else 0) +
      (if 1 ≤ y.natAbs ∧ y.natAbs ≤ 2 then F (n + 2) (x - 1) 1 else 0) +
      F (n + 2) (x - 1) (y - 1) := by
  let l := fun i : Fin (n + 3) ↦ label x y i.val
  have first : cut l 0 = fun i ↦ label (y - 1) 1 i.val := by
    funext i
    change label x y i.succ.val - 1 = label (y - 1) 1 i.val
    simp only [Fin.val_succ, label]
    split_ifs <;> first | contradiction | omega
  have second : cut l (Fin.succ 0) = fun i ↦ label (x - 1) 1 i.val := by
    funext i
    simp only [cut, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
    split_ifs <;> simp only [l, Fin.val_succ, Fin.val_zero, label] <;>
      split_ifs <;> first | contradiction | omega
  have third : cut l (Fin.succ (Fin.succ 0)) =
      (fun i : Fin (n + 2) ↦ label (x - 1) (y - 1) i.val) ∘ Equiv.swap 0 (Fin.succ 0) := by
    funext i
    simp only [cut, Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_zero]
    split_ifs <;> simp only [l, Fin.val_succ, Fin.val_zero, label] <;>
      split_ifs <;> first | contradiction | omega
  have tail (i : Fin n) : ¬ (l i.succ.succ.succ).natAbs ≤ 2 := by
    change ¬(label x y (i.val + 3)).natAbs ≤ 2
    unfold label
    split_ifs <;> first | contradiction | omega
  change count l = _
  rw [expand, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, first, second, third,
    swap_labels]
  have h0 : l 0 = x := rfl
  have h1 : l (Fin.succ 0) = y := rfl
  have h2 : l (Fin.succ (Fin.succ 0)) = 2 := rfl
  rw [h0, h1, h2]
  simp [tail, F, add_assoc]

private lemma empty (l : Fin 0 → ℤ) : count l = 1 := by simp [count]

private lemma initial :
    F 0 0 1 = 1 ∧ F 1 0 1 = 0 ∧ F 2 0 1 = 1 ∧ F 2 (-1) 1 = 1 ∧
      F 2 (-1) 0 = 1 ∧ F 2 (-2) 1 = 0 ∧ F 2 (-2) 0 = 1 ∧ F 2 (-2) (-1) = 1 := by
  simp only [F, expand, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, empty]
  norm_num [cut, label, Equiv.swap_apply_def]

private lemma advance (n : ℕ) :
    F (n + 3) 0 1 = F (n + 2) (-1) 1 + F (n + 2) (-1) 0 ∧
    F (n + 3) (-1) 1 = F (n + 2) 0 1 + F (n + 2) (-2) 1 + F (n + 2) (-2) 0 ∧
    F (n + 3) (-1) 0 = F (n + 2) (-1) 1 + F (n + 2) (-2) (-1) ∧
    F (n + 3) (-2) 1 = F (n + 2) 0 1 ∧
    F (n + 3) (-2) 0 = F (n + 2) (-1) 1 ∧
    F (n + 3) (-2) (-1) = F (n + 2) (-2) 1 := by
  norm_num [step, expired]

/-- Eliminate the other five states. The backward form exhibits reversibility. -/
private lemma backward (n : ℕ) : F n 0 1 =
    F (n + 1) 0 1 + F (n + 2) 0 1 + F (n + 3) 0 1 + F (n + 4) 0 1 - F (n + 5) 0 1 := by
  match n with
  | 0 => linarith only [initial, advance 0, advance 1, advance 2]
  | 1 => linarith only [initial, advance 0, advance 1, advance 2, advance 3]
  | n + 2 =>
    linarith only [advance n, advance (n + 1), advance (n + 2), advance (n + 3), advance (n + 4)]

private lemma upper : HasRecurrence 2 5 0 := by
  refine ⟨![-1, 1, 1, 1, 1], ?_⟩
  intro n _
  simp only [← ordinary]
  norm_num [Fin.sum_univ_succ]
  linarith only [backward n]

/-- The residual of any proposed relation also satisfies the backward recurrence. -/
private lemma pull {r N : ℕ} (c : Fin r → ℚ)
    (h : ∀ n, N ≤ n → F (n + r) 0 1 = ∑ j : Fin r, c j * F (n + j.val) 0 1) :
    ∀ n, F (n + r) 0 1 = ∑ j : Fin r, c j * F (n + j.val) 0 1 := by
  induction N with
  | zero => exact fun n ↦ h n (Nat.zero_le n)
  | succ N ih =>
    apply ih
    intro n hn
    rcases hn.eq_or_lt with e | lt
    · subst n
      have aux (j : ℕ) : F (N + j) 0 1 =
          F (N + 1 + j) 0 1 + F (N + 2 + j) 0 1 + F (N + 3 + j) 0 1 +
          F (N + 4 + j) 0 1 - F (N + 5 + j) 0 1 := by
        simpa only [Nat.add_right_comm N j 1, Nat.add_right_comm N j 2, Nat.add_right_comm N j 3,
          Nat.add_right_comm N j 4, Nat.add_right_comm N j 5] using backward (N + j)
      rw [aux r, h (N + 1) (by omega), h (N + 2) (by omega), h (N + 3) (by omega),
        h (N + 4) (by omega), h (N + 5) (by omega), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [aux j.val]
      ring
    · exact h n lt

/-- The integer row (-33,-28,-21,-8,17) times the shifted Hankel block is (0,0,0,0,2). -/
private def W (n : ℕ) : ℚ :=
  ∑ i : Fin 5, (![-33, -28, -21, -8, 17] : Fin 5 → ℚ) i * F (n + 1 + i.val) 0 1

private lemma witness (n : ℕ) (hn : n ≤ 4) : W n = if n = 4 then 2 else 0 := by
  interval_cases n <;> norm_num [W, Fin.sum_univ_succ] <;>
    linarith only [initial, advance 0, advance 1, advance 2, advance 3, advance 4, advance 5,
      advance 6]

private lemma lower (r N : ℕ) (hr : HasRecurrence 2 r N) : 5 ≤ r := by
  obtain ⟨c, hc⟩ := hr
  simp only [← ordinary] at hc
  have all := pull c hc
  have rel (n : ℕ) : W (n + r) = ∑ j : Fin r, c j * W (n + j.val) := by
    unfold W
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [show n + r + 1 + i.val = n + 1 + i.val + r by omega, all, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show n + 1 + i.val + j.val = n + j.val + 1 + i.val by omega, mul_left_comm]
  by_contra! lt
  have bad := rel (4 - r)
  rw [Nat.sub_add_cancel (by omega : r ≤ 4), witness 4 le_rfl, if_pos rfl] at bad
  have zero (j : Fin r) : W (4 - r + j.val) = 0 := by
    rw [witness _ (by omega), if_neg (by omega)]
  simp [zero] at bad

end OMA.WidthTwo

theorem OMA.solution : OMA.R_oeis_a259776_c2_R1_H1_R1.H1 := by
  change OMA.S_oeis_a259776_c2.HasRecurrence 2 5 0 ∧
    ∀ r N : ℕ, OMA.S_oeis_a259776_c2.HasRecurrence 2 r N → 5 ≤ r
  exact ⟨OMA.WidthTwo.upper, OMA.WidthTwo.lower⟩
