import OMAReductions.R_Hall_hall_conjecture_R3_H1_R2

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R3_H1_R2.H2 := by
  refine ⟨?_, ?_⟩
  · intro M x y hM2 hx hne
    have hMsq : (4 : ℤ) ≤ (M : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM2
      nlinarith
    rcases eq_or_lt_of_le hx with rfl | hxneg
    · simp only [abs_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero] at hne ⊢
      have hy1 : (1 : ℤ) ≤ y ^ 2 := by
        have h0 : (0 : ℤ) ≤ y ^ 2 := sq_nonneg y
        omega
      have hy2 : (1 : ℤ) ≤ (y ^ 2) ^ 2 := by nlinarith
      nlinarith
    · have hm : 1 ≤ -x := by omega
      have hsqx : -x ≤ (-x) ^ 2 := by nlinarith
      have hcube : -x ≤ (-x) ^ 3 := by
        have : (-x) ^ 3 = (-x) * (-x) ^ 2 := by ring
        nlinarith
      have hy2 : (0 : ℤ) ≤ y ^ 2 := sq_nonneg y
      have hdiff : -x ≤ y ^ 2 - x ^ 3 := by
        have : -x ^ 3 = (-x) ^ 3 := by ring
        linarith
      rw [abs_of_neg hxneg]
      have hsq : (-x) ^ 2 ≤ (y ^ 2 - x ^ 3) ^ 2 := by nlinarith
      nlinarith
  · intro x y hx
    refine ⟨x.toNat, y.natAbs, by omega, Int.toNat_of_nonneg (by omega), ?_⟩
    rw [Int.natAbs_sq]
