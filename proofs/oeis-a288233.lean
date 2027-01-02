import OMAStatements.S_oeis_a288233

open OMA.S_oeis_a288233 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a288233.main := by
  set r : ℝ := √(8 / 3)
  have hlo : 3 / 2 ≤ r := Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : r < 5 / 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hf : ⌊r⌋ = 1 ∧ ⌊2 * r⌋ = 3 ∧ ⌊3 * r⌋ = 4 ∧ ⌊4 * r⌋ = 6 := by
    simp only [Int.floor_eq_iff]; split_ands <;> norm_num <;> linarith
  have hw : weight r 0 = 1 ∧ weight r 1 = 3 ∧ weight r 2 = 4 ∧ weight r 3 = 6 := by norm_num [weight, hf]
  have hd (n : ℕ) : weight r n + 1 ≤ weight r (n + 1) ∧ weight r (n + 1) ≤ weight r n + 2 := by
    set x := ((n : ℝ) + 1) * r
    have a1 := Int.le_floor_add x r; have a2 := Int.le_floor_add_floor x r
    unfold weight
    rw [show (((n + 1 : ℕ) : ℝ) + 1) * r = x + r by dsimp [x]; push_cast; ring]; norm_cast; push_cast; dsimp [x] at *; omega
  let T : PowerSeries ℚ := 1 + X ^ 1 + X ^ 1 + X ^ 2
  let b n := coeff n (denominator r * T)
  have ⟨b0, b1, b2, b3, b4⟩ : b 0 = 1 ∧ b 1 = -1 ∧ b 2 = -1 ∧ b 3 = -1 ∧ b 4 ≤ 0 := by
    have h := (hd 3).2; norm_num [b, T, mul_add, -pow_one, -npow_one, coeff_mul_X_pow', denominator, hw] at h ⊢; linarith
  have bound (m) : b m ≤ 1 := by
    rcases m with _ | _ | n
    · exact b0.le
    · linarith
    have eq : b (n + 2) = (-1 : ℚ) ^ n * (weight r (n + 2) - 2 * weight r (n + 1) + weight r n) := by
      simp [b, T, mul_add, -pow_one, -npow_one, coeff_mul_X_pow', denominator, pow_add]; ring
    rcases neg_one_pow_eq_or ℚ n with s | s <;> rw [eq, s] <;> linarith [hd n, hd (n + 1)]
  have conv (n) : ∑ j ∈ range (n + 1), a r j * b (n - j) = coeff n T := by
    have h := congrArg (coeff n) (show (denominator r)⁻¹ * (denominator r * T) = T by
      rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [denominator, hw.1]), one_mul])
    rwa [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have g (n : ℕ) : 0 < a r n ∧ a r n < a r (n + 1) ∧ ∑ j ∈ range n, a r j ≤ a r (n + 1) := by
    induction n using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 | 1 | 2 =>
        have h0 := conv 0; have h1 := conv 1; have h2 := conv 2; have h3 := conv 3
        norm_num [sum_range_succ, b0, b1, b2, b3, T, coeff_one, coeff_X, coeff_X_pow] at h0 h1 h2 h3 ⊢
        all_goals split_ands <;> linarith
      | n + 3 =>
        have p := ih n (by omega); have q := ih (n + 2) (by omega)
        have tail : ∑ j ∈ range n, a r j * b (n + 4 - j) ≤ ∑ j ∈ range n, a r j :=
          sum_le_sum fun j hj => mul_le_of_le_one_right (ih j (by have := mem_range.1 hj; omega)).1.le (bound _)
        have h := conv (n + 4)
        simp [sum_range_succ, b0, b1, b2, b3, T, coeff_one, coeff_X, coeff_X_pow] at h
        rw [sum_range_succ]
        split_ands <;> linarith only [h, p, q, tail, mul_nonpos_of_nonneg_of_nonpos p.1.le b4]
  exact strictMono_nat_of_lt_succ fun n => (g n).2.1
