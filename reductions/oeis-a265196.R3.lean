import OMAStatements.S_oeis_a265196
import Mathlib

-- Credit: @TheBeems
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/994ed1a6b1931c4c0e9fab7153eed39a6586ebb8/reductions/oeis-a265196.R1.lean
-- Adapted from @stjordanis's R1 (Apache-2.0). Recovers the early strip from the retained hypotheses.
-- Published theorem: Chen Wang, https://arxiv.org/abs/1901.10886

namespace OMA.R_oeis_a265196_R3

open Finset Polynomial OMA.S_oeis_a265196

private lemma P_zero :
    P 0 = 1 - X - X ^ 2 + X ^ 3 := by
  unfold P
  simp only [Finset.range_one, Finset.prod_singleton, mul_zero, zero_add]
  ring

private lemma P_succ (n : ℕ) :
    P (n + 1) = P n * (1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (6 * n + 9)) := by
  unfold P
  rw [Finset.prod_range_succ]
  congr 1
  have h1 : 3 * (n + 1) + 1 = 3 * n + 4 := by omega
  have h2 : 3 * (n + 1) + 2 = 3 * n + 5 := by omega
  have h3 : (3 * n + 4) + (3 * n + 5) = 6 * n + 9 := by omega
  rw [h1, h2]
  have hpow : (X : Polynomial ℤ) ^ (3 * n + 4) * X ^ (3 * n + 5) = X ^ (6 * n + 9) := by
    rw [← pow_add, h3]
  calc
    (1 - (X : Polynomial ℤ) ^ (3 * n + 4)) * (1 - X ^ (3 * n + 5))
      = 1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (3 * n + 4) * X ^ (3 * n + 5) := by ring
    _ = 1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (6 * n + 9) := by rw [hpow]

private lemma T_zero (k : ℕ) :
    T 0 k = (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0) -
      (if k = 2 then 1 else 0) + (if k = 3 then 1 else 0) := by
  unfold T
  rw [P_zero]
  simp only [coeff_add, coeff_sub, coeff_one, coeff_X, coeff_X_pow]
  have h1 : (1 = k) ↔ (k = 1) := eq_comm
  simp [h1]

private lemma T_succ (n k : ℕ) :
    T (n + 1) k = T n k
      - (if 3 * n + 4 ≤ k then T n (k - (3 * n + 4)) else 0)
      - (if 3 * n + 5 ≤ k then T n (k - (3 * n + 5)) else 0)
      + (if 6 * n + 9 ≤ k then T n (k - (6 * n + 9)) else 0) := by
  unfold T
  rw [P_succ]
  have hsplit : P n * (1 - X ^ (3 * n + 4) - X ^ (3 * n + 5) + X ^ (6 * n + 9)) =
      P n - P n * X ^ (3 * n + 4) - P n * X ^ (3 * n + 5) + P n * X ^ (6 * n + 9) := by ring
  rw [hsplit]
  simp only [coeff_add, coeff_sub, coeff_mul_X_pow']

/-! ### Part 2: Exact Support, Degree, Boundary Values, and Palindromic Reciprocity -/

private lemma deg_step (n : ℕ) :
    3 * (n + 1) ^ 2 + (6 * n + 9) = 3 * (n + 2) ^ 2 := by
  ring

private lemma T_eq_zero_of_gt :
    ∀ n k : ℕ, 3 * (n + 1) ^ 2 < k → T n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [T_zero]
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    have h2 : k ≠ 2 := by omega
    have h3 : k ≠ 3 := by omega
    simp [h0, h1, h2, h3]
  | succ n ih =>
    intro k hk
    rw [T_succ]
    have h11 : n + 1 + 1 = n + 2 := by omega
    rw [h11] at hk
    have hd : 3 * (n + 1) ^ 2 + (6 * n + 9) = 3 * (n + 2) ^ 2 := deg_step n
    have h1 : T n k = 0 := ih k (by omega)
    have h2 : (if 3 * n + 4 ≤ k then T n (k - (3 * n + 4)) else 0) = 0 := by
      split_ifs with hle
      · exact ih _ (by omega)
      · rfl
    have h3 : (if 3 * n + 5 ≤ k then T n (k - (3 * n + 5)) else 0) = 0 := by
      split_ifs with hle
      · exact ih _ (by omega)
      · rfl
    have h4 : (if 6 * n + 9 ≤ k then T n (k - (6 * n + 9)) else 0) = 0 := by
      split_ifs with hle
      · exact ih _ (by omega)
      · rfl
    rw [h1, h2, h3, h4]
    norm_num

private lemma T_coeff_zero (n : ℕ) : T n 0 = 1 := by
  induction n with
  | zero =>
    rw [T_zero]
    norm_num
  | succ n ih =>
    rw [T_succ, ih]
    have h1 : ¬ (3 * n + 4 ≤ 0) := by omega
    have h2 : ¬ (3 * n + 5 ≤ 0) := by omega
    have h3 : ¬ (6 * n + 9 ≤ 0) := by omega
    simp [h1, h2, h3]

private lemma T_palindromic :
    ∀ n k : ℕ, k ≤ 3 * (n + 1) ^ 2 → T n (3 * (n + 1) ^ 2 - k) = T n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl | rfl <;> (rw [T_zero, T_zero]; norm_num)
  | succ n ih =>
    intro k hk
    have hd : 3 * (n + 1) ^ 2 + (6 * n + 9) = 3 * (n + 2) ^ 2 := deg_step n
    set D := 3 * (n + 1) ^ 2 with hD
    set D' := 3 * (n + 2) ^ 2 with hD'
    set k' := D' - k with hk'
    rw [T_succ, T_succ]
    have h14 : T n k' = (if 6 * n + 9 ≤ k then T n (k - (6 * n + 9)) else 0) := by
      by_cases hle : 6 * n + 9 ≤ k
      · rw [if_pos hle]
        have heq : k' = D - (k - (6 * n + 9)) := by omega
        rw [heq]
        exact ih (k - (6 * n + 9)) (by omega)
      · rw [if_neg hle]
        exact T_eq_zero_of_gt n k' (by omega)
    have h41 : (if 6 * n + 9 ≤ k' then T n (k' - (6 * n + 9)) else 0) = T n k := by
      by_cases hle : 6 * n + 9 ≤ k'
      · rw [if_pos hle]
        have heq : k' - (6 * n + 9) = D - k := by omega
        rw [heq]
        exact ih k (by omega)
      · rw [if_neg hle]
        exact (T_eq_zero_of_gt n k (by omega)).symm
    have h23 : (if 3 * n + 4 ≤ k' then T n (k' - (3 * n + 4)) else 0) =
        (if 3 * n + 5 ≤ k then T n (k - (3 * n + 5)) else 0) := by
      by_cases hle : 3 * n + 5 ≤ k
      · rw [if_pos hle]
        by_cases hle' : 3 * n + 4 ≤ k'
        · rw [if_pos hle']
          have heq : k' - (3 * n + 4) = D - (k - (3 * n + 5)) := by omega
          rw [heq]
          exact ih (k - (3 * n + 5)) (by omega)
        · rw [if_neg hle']
          exact (T_eq_zero_of_gt n (k - (3 * n + 5)) (by omega)).symm
      · rw [if_neg hle]
        by_cases hle' : 3 * n + 4 ≤ k'
        · rw [if_pos hle']
          exact T_eq_zero_of_gt n (k' - (3 * n + 4)) (by omega)
        · rw [if_neg hle']
    have h32 : (if 3 * n + 5 ≤ k' then T n (k' - (3 * n + 5)) else 0) =
        (if 3 * n + 4 ≤ k then T n (k - (3 * n + 4)) else 0) := by
      by_cases hle : 3 * n + 4 ≤ k
      · rw [if_pos hle]
        by_cases hle' : 3 * n + 5 ≤ k'
        · rw [if_pos hle']
          have heq : k' - (3 * n + 5) = D - (k - (3 * n + 4)) := by omega
          rw [heq]
          exact ih (k - (3 * n + 4)) (by omega)
        · rw [if_neg hle']
          exact (T_eq_zero_of_gt n (k - (3 * n + 4)) (by omega)).symm
      · rw [if_neg hle]
        by_cases hle' : 3 * n + 5 ≤ k'
        · rw [if_pos hle']
          exact T_eq_zero_of_gt n (k' - (3 * n + 5)) (by omega)
        · rw [if_neg hle']
    linarith

private lemma T_mod1_mod2_duality (n k : ℕ) (hk : k ≤ (n + 1) ^ 2 - 1) :
    T n (3 * ((n + 1) ^ 2 - 1 - k) + 2) = T n (3 * k + 1) := by
  have hpos : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have hle : 3 * k + 1 ≤ 3 * (n + 1) ^ 2 := by omega
  have heq : 3 * ((n + 1) ^ 2 - 1 - k) + 2 = 3 * (n + 1) ^ 2 - (3 * k + 1) := by omega
  rw [heq]
  exact T_palindromic n (3 * k + 1) hle

private lemma T_mod2_mod1_duality (n k : ℕ) (hk : k ≤ (n + 1) ^ 2 - 1) :
    T n (3 * ((n + 1) ^ 2 - 1 - k) + 1) = T n (3 * k + 2) := by
  have hpos : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have hle : 3 * k + 2 ≤ 3 * (n + 1) ^ 2 := by omega
  have heq : 3 * ((n + 1) ^ 2 - 1 - k) + 1 = 3 * (n + 1) ^ 2 - (3 * k + 2) := by omega
  rw [heq]
  exact T_palindromic n (3 * k + 2) hle

/-! ### Part 3: Andrews-Borwein 3-Component Recurrences and Row Sums -/

private lemma T_succ_mod0 (n k : ℕ) :
    T (n + 1) (3 * k) = T n (3 * k)
      + (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3))) else 0)
      - (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0)
      - (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 1) else 0) := by
  rw [T_succ]
  have h1 : (3 * n + 4 ≤ 3 * k) ↔ (n + 2 ≤ k) := by omega
  have h2 : (3 * n + 5 ≤ 3 * k) ↔ (n + 2 ≤ k) := by omega
  have h3 : (6 * n + 9 ≤ 3 * k) ↔ (2 * n + 3 ≤ k) := by omega
  have he1 : (if 3 * n + 4 ≤ 3 * k then T n (3 * k - (3 * n + 4)) else 0) =
      (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0) := by
    by_cases h : n + 2 ≤ k
    · rw [if_pos (h1.mpr h), if_pos h]
      congr 1; omega
    · rw [if_neg (mt h1.mp h), if_neg h]
  have he2 : (if 3 * n + 5 ≤ 3 * k then T n (3 * k - (3 * n + 5)) else 0) =
      (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 1) else 0) := by
    by_cases h : n + 2 ≤ k
    · rw [if_pos (h2.mpr h), if_pos h]
      congr 1; omega
    · rw [if_neg (mt h2.mp h), if_neg h]
  have he3 : (if 6 * n + 9 ≤ 3 * k then T n (3 * k - (6 * n + 9)) else 0) =
      (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3))) else 0) := by
    by_cases h : 2 * n + 3 ≤ k
    · rw [if_pos (h3.mpr h), if_pos h]
      congr 1; omega
    · rw [if_neg (mt h3.mp h), if_neg h]
  rw [he1, he2, he3]
  ring

private lemma small_rows_certified {n : ℕ} (hn : n ≤ 4) (k : ℕ) :
    (3 ∣ k → 0 ≤ T n k) ∧ (¬ 3 ∣ k → T n k ≤ 0) := by
  let step (m : ℕ) (prev : List ℤ) : List ℤ :=
    List.ofFn fun j : Fin (3 * (m + 2)^2 + 1) =>
      prev.getD j.val 0
        - (if 3*m+4 ≤ j.val then prev.getD (j.val-(3*m+4)) 0 else 0)
        - (if 3*m+5 ≤ j.val then prev.getD (j.val-(3*m+5)) 0 else 0)
        + (if 6*m+9 ≤ j.val then prev.getD (j.val-(6*m+9)) 0 else 0)
  let row : ℕ → List ℤ := Nat.rec [1, -1, -1, 1] step
  have row_zero : row 0 = [1, -1, -1, 1] := rfl
  have row_succ (m : ℕ) : row (m+1) = step m (row m) := rfl
  have hrow : ∀ m j : ℕ, (row m).getD j 0 = T m j := by
    intro m
    induction m with
    | zero =>
      intro k
      rw [row_zero, T_zero]
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | 3 => rfl
      | k + 4 =>
        have h1 : k + 4 ≠ 1 := by omega
        have h2 : k + 4 ≠ 2 := by omega
        have h3 : k + 4 ≠ 3 := by omega
        simp [h1, h2, h3]
    | succ m ih =>
      intro k
      by_cases hk : k < 3 * (m + 2) ^ 2 + 1
      · rw [row_succ]
        dsimp only [step]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        rw [dif_pos hk, Option.getD_some, T_succ]
        simp only [ih]
      · have hgt : 3 * (m + 2) ^ 2 < k := by omega
        rw [T_eq_zero_of_gt (m + 1) k hgt]
        rw [row_succ]
        dsimp only [step]
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hk, Option.getD_none]
  have hok : (List.range (3 * (n + 1)^2 + 1)).all
      (fun j => if j % 3 == 0 then decide (0 ≤ (row n).getD j 0)
        else decide ((row n).getD j 0 ≤ 0)) = true := by
    have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> (dsimp only [row, step] <;> decide)
  by_cases hk : k < 3 * (n + 1) ^ 2 + 1
  · rw [List.all_eq_true] at hok
    have hmem := hok k (List.mem_range.mpr hk)
    rw [← hrow n k]
    constructor
    · intro hdvd
      have hm : (k % 3 == 0) = true := by
        simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
      rw [if_pos hm] at hmem
      exact of_decide_eq_true hmem
    · intro hndvd
      have hm : (k % 3 == 0) = false := by
        simp [Nat.dvd_iff_mod_eq_zero.not.mp hndvd]
      rw [hm] at hmem
      exact of_decide_eq_true (by simpa using hmem)
  · have hz : T n k = 0 := T_eq_zero_of_gt n k (by omega)
    rw [hz]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

private lemma nonneg_mod0_of_nonpos_not_mod0
    (hneg : ∀ n j : ℕ, ¬ 3 ∣ j → T n j ≤ 0) :
    ∀ n k : ℕ, 0 ≤ T n (3 * k) := by
  intro n
  induction n with
  | zero =>
    intro k
    exact (small_rows_certified (by omega : 0 ≤ 4) (3 * k)).1 ⟨k, rfl⟩
  | succ n ih =>
    intro k
    rw [T_succ_mod0]
    have h1 : 0 ≤ T n (3 * k) := ih k
    have h2 : 0 ≤ (if 2 * n + 3 ≤ k then T n (3 * (k - (2 * n + 3))) else 0) := by
      split_ifs
      · exact ih _
      · exact le_rfl
    have h3 : (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 2) else 0) ≤ 0 := by
      split_ifs
      · exact hneg n _ (by omega)
      · exact le_rfl
    have h4 : (if n + 2 ≤ k then T n (3 * (k - (n + 2)) + 1) else 0) ≤ 0 := by
      split_ifs
      · exact hneg n _ (by omega)
      · exact le_rfl
    linarith

private lemma nonpos_not_mod0_of_hyps
    (h1 : ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, 2*k ≤ (n+1)^2-1 → T n (3*k+1) ≤ 0)
    (h2 : ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, 2*k ≤ (n+1)^2-2 → T n (3*k+2) ≤ 0) :
    ∀ n j : ℕ, ¬ 3 ∣ j → T n j ≤ 0 := by
  intro n j hndvd
  by_cases hn : n ≤ 4
  · exact (small_rows_certified hn j).2 hndvd
  · have hn5 : 5 ≤ n := by omega
    have hMpos : 1 ≤ (n + 1) ^ 2 := by nlinarith
    set M := (n + 1) ^ 2 - 1 with hM
    have hmod : j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hmod with hm1 | hm2
    · set q := j / 3
      have hj : j = 3 * q + 1 := by omega
      rw [hj]
      by_cases hq : q ≤ M
      · by_cases hhalf : 2 * q ≤ M
        · exact h1 n hn5 q hhalf
        · rw [← T_mod1_mod2_duality n q hq]
          exact h2 n hn5 (M - q) (by omega)
      · rw [T_eq_zero_of_gt n (3 * q + 1) (by omega)]
    · set q := j / 3
      have hj : j = 3 * q + 2 := by omega
      rw [hj]
      by_cases hq : q ≤ M
      · by_cases hhalf : 2 * q ≤ M - 1
        · exact h2 n hn5 q (by omega)
        · rw [← T_mod2_mod1_duality n q hq]
          exact h1 n hn5 (M - q) (by omega)
      · rw [T_eq_zero_of_gt n (3 * q + 2) (by omega)]

private lemma T_succ_low (n j : ℕ) (hj : j < 3*n+4) : T (n+1) j = T n j := by
  have ha : ¬ 3*n+4 ≤ j := by omega
  have hb : ¬ 3*n+5 ≤ j := by omega
  have hc : ¬ 6*n+9 ≤ j := by omega
  simp only [T_succ, if_neg ha, if_neg hb, if_neg hc, sub_zero, add_zero]

private lemma T_coeff_one (n : ℕ) : T n 1 = -1 := by
  induction n with
  | zero => norm_num [T_zero]
  | succ n ih => rw [T_succ_low n 1 (by omega), ih]

private lemma T_early_step (n k r : ℕ) (hr : r = 1 ∨ r = 2) (hk : k ≤ n+1) :
    T (n+1) (3*k+r) ≤ T n (3*k+r) := by
  rcases lt_or_eq_of_le hk with hs | he
  · exact le_of_eq (T_succ_low n _ (by omega))
  · subst k
    rcases hr with rfl | rfl
    · have ha : 3*n+4 ≤ 3*(n+1)+1 := by omega
      have hb : ¬ 3*n+5 ≤ 3*(n+1)+1 := by omega
      have hc : ¬ 6*n+9 ≤ 3*(n+1)+1 := by omega
      have h0 : 3*(n+1)+1-(3*n+4) = 0 := by omega
      rw [T_succ, if_pos ha, if_neg hb, if_neg hc, h0, T_coeff_zero] <;> omega
    · have ha : 3*n+4 ≤ 3*(n+1)+2 := by omega
      have hb : 3*n+5 ≤ 3*(n+1)+2 := by omega
      have hc : ¬ 6*n+9 ≤ 3*(n+1)+2 := by omega
      have h1 : 3*(n+1)+2-(3*n+4) = 1 := by omega
      have h0 : 3*(n+1)+2-(3*n+5) = 0 := by omega
      rw [T_succ, if_pos ha, if_pos hb, if_neg hc, h1, h0, T_coeff_one, T_coeff_zero] <;> omega

private lemma fill_residual (r : ℕ) (hr : r=1 ∨ r=2)
    (h : ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, n < k → 2*k ≤ (n+1)^2-r → T n (3*k+r) ≤ 0) :
    ∀ n k : ℕ, 2*k ≤ (n+1)^2-r → T n (3*k+r) ≤ 0 := by
  intro n
  induction n with
  | zero =>
    intro k _
    exact (small_rows_certified (by omega : 0 ≤ 4) _).2 (by omega)
  | succ n ih =>
    intro k hk
    by_cases hn : n+1 ≤ 4
    · exact (small_rows_certified hn _).2 (by omega)
    by_cases hkn : n+1 < k
    · exact h (n+1) (by omega) k hkn hk
    have hs : 3*(n+1) ≤ (n+1)^2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right (n+1) (show 3 ≤ n+1 by omega)
    have hkOld : 2*k ≤ (n+1)^2-r := by omega
    exact (T_early_step n k r hr (by omega)).trans (ih k hkOld)

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, n < k → 2 * k ≤ (n + 1) ^ 2 - 1 → T n (3 * k + 1) ≤ 0

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ k : ℕ, n < k → 2 * k ≤ (n + 1) ^ 2 - 2 → T n (3 * k + 2) ≤ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265196.main := by
  intro h1 h2 n k
  have hneg : ∀ m j : ℕ, ¬ 3 ∣ j → T m j ≤ 0 :=
    nonpos_not_mod0_of_hyps
      (fun m _ j hj => fill_residual 1 (Or.inl rfl) h1 m j hj)
      (fun m _ j hj => fill_residual 2 (Or.inr rfl) h2 m j hj)
  constructor
  · rintro ⟨q, rfl⟩
    exact nonneg_mod0_of_nonpos_not_mod0 hneg n q
  · exact hneg n k

end OMA.R_oeis_a265196_R3
