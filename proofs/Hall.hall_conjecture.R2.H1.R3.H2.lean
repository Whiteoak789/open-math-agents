import OMAReductions.R_Hall_hall_conjecture_R2_H1_R3

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R2_H1_R3.H2 := by
  intro k x y hlt
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hR : |(x : ℝ)| < ((k : ℝ) + 1) ^ 2 * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) ^ 2 := by
    have hcast : ((|x| : ℤ) : ℝ) < (((k : ℤ) + 1) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 : ℤ) := by
      exact_mod_cast hlt
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast,
      Int.cast_one, sq_abs] using hcast
  have hsqrt := Real.sqrt_lt_sqrt (abs_nonneg (x : ℝ)) hR
  have hrhs : Real.sqrt (((k : ℝ) + 1) ^ 2 * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) ^ 2) =
      ((k : ℝ) + 1) * ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg (le_of_lt hkpos) (by exact_mod_cast abs_nonneg _))]
  rw [hrhs] at hsqrt
  rw [gt_iff_lt, one_div_mul_eq_div, div_lt_iff₀ hkpos]
  linarith
