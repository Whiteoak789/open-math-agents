import OMAReductions.R_Green87_green_87_decreasing_R3
import Mathlib

-- Step Green87.green_87.decreasing.R3.H2
-- Credit: @Zauberio

/-! Strictly positive adjacent differences imply `StrictAnti` on `ℕ → ℝ`. -/

theorem OMA.solution : OMA.R_Green87_green_87_decreasing_R3.H2 :=
  fun _ h => strictAnti_nat_of_succ_lt fun k => sub_pos.mp (h k)
