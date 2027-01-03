import OMAStatements.S_mo_181449
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := fun d f hf => by
  have hid : f.eval (-1) = ∑ k ∈ range (d + 1), ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) := by
    have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := f) (n := d + 1) (Nat.lt_succ_of_le hf)) (-1)
    rw [fwdDiff_iter_eq_sum_shift, sum_range_succ'] at h
    have ht j (hj : j ∈ range (d + 1)) : (((-1 : ℤ) ^ (d + 1 - (j + 1)) * ((d + 1).choose (j + 1) : ℤ)) • f.eval (-1 + (j + 1) • (1 : ℂ))) =
        (-1 : ℂ) ^ d * (((d + 1).choose (j + 1) : ℂ) * (-1) ^ j * f.eval (j : ℂ)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
      rw [show j + m + 1 - (j + 1) = m by omega, show (-1 : ℂ) + ((j + 1 : ℕ) • (1 : ℂ)) = j by simp [nsmul_eq_mul], zsmul_eq_mul]
      push_cast; rw [pow_add]
      have h2 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      linear_combination (-(((j + m + 1).choose (j + 1) : ℂ)) * (-1) ^ m * f.eval j) * h2
    rw [sum_congr rfl ht, ← mul_sum] at h
    simp only [Nat.sub_zero, Nat.choose_zero_right, zero_smul, add_zero, Nat.cast_one, mul_one, zsmul_eq_mul, Pi.zero_apply] at h
    push_cast at h; rw [pow_succ] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 (show (-1 : ℂ) ^ d * (∑ k ∈ range (d + 1), ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) - f.eval (-1)) = 0 by linear_combination h)).resolve_left (pow_ne_zero _ (by norm_num)))).symm
  refine ⟨hid, fun M hM => ?_⟩
  have hs : (∑ k ∈ range (d + 1), ((d + 1).choose (k + 1) : ℝ)) = 2 ^ (d + 1) - 1 := by
    have t := Nat.sum_range_choose (d + 1); rw [sum_range_succ'] at t
    have h2 : (∑ k ∈ range (d + 1), ((d + 1).choose (k + 1) : ℝ)) + 1 = 2 ^ (d + 1) := by exact_mod_cast t
    linarith
  rw [hid, ← hs, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun k hk => by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hM k (Nat.lt_succ_iff.1 (mem_range.1 hk))) (Nat.cast_nonneg _))
