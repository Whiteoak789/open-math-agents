import OMAStatements.S_oeis_a055356

open Finset OMA.S_oeis_a055356 Polynomial

private noncomputable def Q : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | n + 1, k => (1 + C (n + k + 1) * X) * Q n k + X * derivative (Q n k)

theorem OMA.solution : type_of% @OMA.S_oeis_a055356.main := by
  have Tgt {n k : ℕ} (hk : n < k) : T n k = 0 := by rcases n with _ | _ | _ <;> simp [T] <;> omega
  have Trec (n m : ℕ) (hn : 1 ≤ n) : T (n + 1) (m + 1) = (n - 1) * T n m + (m + 1) * T n (m + 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    by_cases hle : m + 1 ≤ r + 2; · simp [T, hle]
    rw [Tgt (by omega), Tgt (by omega), Tgt (by omega)]; simp
  have crp (n m : ℕ) : (rowPoly n).coeff m = T n (m + 1) := by
    unfold rowPoly; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    by_cases hle : m + 1 ≤ n
    · rw [sum_eq_single (m + 1)]
      · simp
      · intro k hk hne; have := mem_Icc.1 hk; simp [show ¬(m = k - 1) by omega]
      · exact fun h => (h (mem_Icc.2 ⟨by omega, hle⟩)).elim
    · rw [Tgt (by omega)]; exact sum_eq_zero fun k hk => by have := mem_Icc.1 hk; simp [show ¬(m = k - 1) by omega]
  have rp_Q (t : ℕ) : rowPoly (t + 2) = Q t 0 := by
    induction t with
    | zero =>
      simp only [Q]; ext m; rw [crp, coeff_one]
      rcases m with _ | _ | k
      · decide
      · simp [T]
      · simp [Tgt (show 2 < k + 2 + 1 by omega)]
    | succ t ih =>
      rw [show t + 1 + 2 = (t + 2) + 1 by omega]; simp only [Q, add_zero, ← ih]
      ext m; rw [crp, add_mul, one_mul, coeff_add, coeff_add, mul_assoc, coeff_C_mul]
      cases m with
      | zero =>
        rw [coeff_X_mul_zero, coeff_X_mul_zero, crp, Trec (t + 2) 0 (by omega), show T (t + 2) 0 = 0 by simp [T]]
        simp
      | succ m =>
        rw [coeff_X_mul, coeff_X_mul, coeff_derivative, crp, crp, Trec (t + 2) (m + 1) (by omega),
          show t + 2 - 1 = t + 1 by omega]
        simp only [Nat.cast_id]; ring
  have Qrec : ∀ n k : ℕ, Q (n + 1) k = Q n (k + 1) +
      X * ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1), C (n.choose i) * Q (n - i) j * Q i (k - j) := fun n => by
    induction n with
    | zero =>
      intro k; simp only [Q, zero_add, derivative_one, mul_zero, add_zero, mul_one, range_one, sum_singleton,
        Nat.sub_zero, Nat.choose_zero_right, map_one, sum_const, card_range, nsmul_eq_mul]
      rw [← map_natCast C (k + 1), Nat.cast_id]; ring
    | succ n ih =>
      intro k
      have hQ : Q (n + 2) k = (1 + C (n + k + 2) * X) * Q (n + 1) k + X * derivative (Q (n + 1) k) := by
        simp only [Q, show n + 1 + k + 1 = n + k + 2 by omega]
      rw [hQ, ih k, mul_add, derivative_add, mul_add, add_add_add_comm,
        show (1 + C (n + k + 2) * X) * Q n (k + 1) + X * derivative (Q n (k + 1)) = Q (n + 1) (k + 1) by
          simp only [Q, show n + (k + 1) + 1 = n + k + 2 by omega]]
      congr 1
      have hS : (1 + C (n + k + 2) * X) * (X * ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1), C (n.choose i) * Q (n - i) j * Q i (k - j)) +
          X * derivative (X * ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1), C (n.choose i) * Q (n - i) j * Q i (k - j)) =
          X * ∑ i ∈ range (n + 1), ∑ j ∈ range (k + 1), C (n.choose i) * (Q (n - i + 1) j * Q i (k - j) + Q (n - i) j * Q (i + 1) (k - j)) := by
        rw [mul_sum, mul_sum, map_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rw [mul_sum, mul_sum, map_sum, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have hsum : C (n + k + 2) = C ((n - i) + j + 1) + C (i + (k - j) + 1) := by rw [← map_add]; congr 1; omega
        have hQ1 : Q (n - i + 1) j = (1 + C ((n - i) + j + 1) * X) * Q (n - i) j + X * derivative (Q (n - i) j) := rfl
        have hQ2 : Q (i + 1) (k - j) = (1 + C (i + (k - j) + 1) * X) * Q i (k - j) + X * derivative (Q i (k - j)) := rfl
        rw [show X * (C (n.choose i) * Q (n - i) j * Q i (k - j)) = C (n.choose i) * (X * (Q (n - i) j * Q i (k - j))) by ring,
          derivative_C_mul, derivative_mul, derivative_X, one_mul, derivative_mul, hQ1, hQ2, hsum]; ring
      rw [hS]; congr 1; rw [sum_comm]; symm; rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp_rw [mul_add, ← mul_assoc]; rw [sum_add_distrib, sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero]
      have hsplit : ∑ i ∈ range (n + 1), C ((n + 1).choose (i + 1)) * Q (n + 1 - (i + 1)) j * Q (i + 1) (k - j) =
          (∑ i ∈ range (n + 1), C (n.choose i) * Q (n - i) j * Q (i + 1) (k - j)) +
          (∑ i ∈ range (n + 1), C (n.choose (i + 1)) * Q (n - i) j * Q (i + 1) (k - j)) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => by rw [Nat.choose_succ_succ, map_add, Nat.succ_sub_succ_eq_sub]; ring
      have hshift : ∑ i ∈ range (n + 1), C (n.choose i) * Q (n - i + 1) j * Q i (k - j) =
          C 1 * Q (n + 1) j * Q 0 (k - j) + ∑ i ∈ range (n + 1), C (n.choose (i + 1)) * Q (n - i) j * Q (i + 1) (k - j) := by
        rw [sum_range_succ']; simp only [Nat.choose_zero_right, Nat.sub_zero]; rw [add_comm]; congr 1
        rw [sum_range_succ]; simp only [Nat.choose_succ_self, map_zero, zero_mul, add_zero]
        exact sum_congr rfl fun i hi => by rw [show n - (i + 1) + 1 = n - i by have := mem_range.1 hi; omega]
      rw [hsplit, hshift]; ring
  have RQ : ∀ n k : ℕ, R n k = Q n k := fun n => by
    induction n using Nat.strong_induction_on with | _ n ih =>
    intro k; cases n with
    | zero => simp [R, Q]
    | succ m =>
      rw [R, Qrec m k, Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (k + 1), C (m.choose i) * R (m - i) j * R i (k - j))]
      congr 1; · exact ih m (by omega) (k + 1)
      congr 1; refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
      have := mem_range.1 hi; rw [ih (m - i) (by omega) j, ih i (by omega) (k - j)]
  intro n hn; obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, rp_Q, RQ]
