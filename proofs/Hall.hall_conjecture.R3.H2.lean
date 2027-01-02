import OMAReductions.R_Hall_hall_conjecture_R3
import Mathlib

-- Step Hall.hall_conjecture.R3.H2
-- Credit: @Zauberio

/-! Squaring equivalence between `M^2 * (y^2 - x^3)^2 > |x|` over `ℤ` and `HallConjectureExp 2⁻¹`. -/

open Hall Real

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R3.H2 := by
  intro M hM hIneq
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  refine ⟨1 / (M : ℝ), by positivity, fun x y hne => ?_⟩
  have hz : (|x| : ℤ) < (M : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 := hIneq x y hne
  have hr : ((|x| : ℤ) : ℝ) < ((M : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 : ℤ) := by exact_mod_cast hz
  have hr' : (|(x : ℝ)|) < ((M : ℝ) * |(y : ℝ) ^ 2 - (x : ℝ) ^ 3|) ^ 2 := by
    rw [mul_pow, sq_abs]
    simpa only [Int.cast_abs, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] using hr
  have hneR : (y : ℝ) ^ 2 - (x : ℝ) ^ 3 ≠ 0 := by
    intro h0
    have hZ : y ^ 2 - x ^ 3 = 0 := by exact_mod_cast h0
    exact hne (sub_eq_zero.mp hZ)
  have hpos : 0 < (M : ℝ) * |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := mul_pos hMp (abs_pos.mpr hneR)
  have hsqrt : Real.sqrt (|(x : ℝ)|) < (M : ℝ) * |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| :=
    (Real.sqrt_lt' hpos).mpr hr'
  rw [Real.sqrt_eq_rpow, one_div] at hsqrt
  have hdiv : (|(x : ℝ)|) ^ (2 : ℝ)⁻¹ / (M : ℝ) < |(y : ℝ) ^ 2 - (x : ℝ) ^ 3| := by
    rw [div_lt_iff₀ hMp]
    linarith
  rw [gt_iff_lt, one_div_mul_eq_div]
  simpa only [Int.cast_abs, Int.cast_sub, Int.cast_pow] using hdiv
