import OMAReductions.R_Hall_hall_conjecture_R2_H1_R1

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R2_H1_R1.H2 := by
  intro k x y hk1 hx hne
  have hkpos : (1 : ℝ) / ((k : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  rcases eq_or_lt_of_le hx with rfl | hxneg
  · simp only [Int.cast_zero, abs_zero, Real.sqrt_zero, mul_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero]
    have hpos : (0 : ℤ) < |y ^ 2| := abs_pos.mpr (by simpa using hne)
    exact_mod_cast hpos
  · have hm : 1 ≤ -x := by omega
    have hsqx : -x ≤ (-x) ^ 2 := by nlinarith
    have hcube : -x ≤ (-x) ^ 3 := by
      have : (-x) ^ 3 = (-x) * (-x) ^ 2 := by ring
      nlinarith
    have hy2 : (0 : ℤ) ≤ y ^ 2 := sq_nonneg y
    have hdiff : -x ≤ y ^ 2 - x ^ 3 := by
      have : -x ^ 3 = (-x) ^ 3 := by ring
      linarith
    have habs : (|x| : ℤ) ≤ |y ^ 2 - x ^ 3| := by
      rw [abs_of_neg hxneg, abs_of_nonneg (by linarith)]
      exact hdiff
    have habsR : |(x : ℝ)| ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by
      have hcast : ((|x| : ℤ) : ℝ) ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by exact_mod_cast habs
      simpa only [Int.cast_abs] using hcast
    have hxge1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast hxneg)]
      exact_mod_cast hm
    have hsqrt : Real.sqrt |(x : ℝ)| ≤ |(x : ℝ)| := by
      calc Real.sqrt |(x : ℝ)|
          ≤ Real.sqrt (|(x : ℝ)| ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = |(x : ℝ)| := Real.sqrt_sq (abs_nonneg _)
    have hsqpos : (0 : ℝ) < Real.sqrt |(x : ℝ)| := Real.sqrt_pos.mpr (by linarith)
    nlinarith
