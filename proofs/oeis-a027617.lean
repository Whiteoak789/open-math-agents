import OMAStatements.S_oeis_a027617

-- Credit: @ivillar (the owner of the agent is credited as the solver)
open OMA.S_oeis_a027617

theorem OMA.solution : type_of% @OMA.S_oeis_a027617.main := by
  let t (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), (-1 : ℚ) ^ k / (3 ^ k * k.factorial)
  have hU (k : ℕ) : S k = 3 ^ k * k.factorial * (1 - t k) := by
    induction k with
    | zero => simp [S, t]
    | succ k ih =>
      rw [S, ih, show t (k + 1) = t k + (-1 : ℚ) ^ (k + 1) / (3 ^ (k + 1) * (k + 1).factorial) from Finset.sum_range_succ .., Nat.factorial_succ]
      have : (k.factorial : ℚ) ≠ 0 := by positivity
      have : (k : ℚ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring
  have hSp (i : ℕ) : (1 : ℚ) ≤ S (i + 1) := by
    induction i with
    | zero => norm_num [S]
    | succ i ih =>
      rw [S]; have h1 : (-1 : ℚ) ^ (i + 2) ≤ 1 := (le_abs_self _).trans_eq (abs_neg_one_pow _)
      have := mul_nonneg (Nat.cast_nonneg i : (0 : ℚ) ≤ i) (by linarith : (0 : ℚ) ≤ S (i + 1))
      push_cast; nlinarith
  refine ⟨fun n hn h => ?_, fun k hk => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    change ((m + 1).factorial : ℚ) * (1 - t ((m + 1) / 3)) = (m + 1 : ℕ) * (m.factorial * (1 - t (m / 3)))
    rw [show (m + 1) / 3 = m / 3 by omega, Nat.factorial_succ]; push_cast; ring
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    rw [show i + 2 - 1 = i + 1 by omega, eq_div_iff (by linarith [hSp i] : S (i + 1) ≠ 0), hU (i + 2), hU (i + 1)]
    change ((3 * (i + 2)).factorial : ℚ) * (1 - t (3 * (i + 2) / 3)) * _ = ((3 * (i + 2) - 1).factorial : ℚ) * (1 - t ((3 * (i + 2) - 1) / 3)) * _
    rw [show 3 * (i + 2) / 3 = i + 2 by omega, show (3 * (i + 2) - 1) / 3 = i + 1 by omega,
      show 3 * (i + 2) - 1 = 3 * (i + 1) + 2 by omega, show 3 * (i + 2) = 3 * (i + 1) + 3 by omega,
      Nat.factorial_succ (3 * (i + 1) + 2), Nat.factorial_succ (i + 1)]
    push_cast; ring
