import OMAReductions.R_Hall_hall_conjecture_R2
import Mathlib

-- Step Hall.hall_conjecture.R2.H2
-- Credit: @Zauberio

/-! Bridge from `1 / (k + 1) * √|x|` to `HallConjectureExp 2⁻¹`. -/

open Hall Real

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R2.H2 := by
  intro k hk
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun x y hne => ?_⟩
  have h := hk x y hne
  rw [Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num] at h
  simpa only [Int.cast_abs, Int.cast_sub, Int.cast_pow] using h
