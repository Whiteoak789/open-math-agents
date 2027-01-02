import OMAReductions.R_Green87_green_87_decreasing_R2
import Mathlib

-- Step Green87.green_87.decreasing.R2.H2
-- Credit: @Zauberio

/-! Adjacent strict decrease implies `StrictAnti` on `ℕ → ℝ`. -/

theorem OMA.solution : OMA.R_Green87_green_87_decreasing_R2.H2 := fun _ h => strictAnti_nat_of_succ_lt h
