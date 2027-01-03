import OMAReductions.R_Green32_green_32_R3
import Mathlib

-- Step Green32.green_32.R3.H2
-- Credit: @Zauberio

/-! Elementary bounds `100 < √p < p` for `p ≥ 10001`. -/

theorem OMA.solution : OMA.R_Green32_green_32_R3.H2 := by
  intro p hp
  have hpR : (10001 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  constructor
  · rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · rw [Real.sqrt_lt' (by linarith)]
    nlinarith
