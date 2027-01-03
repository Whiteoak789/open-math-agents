import OMAReductions.R_Green32_green_32_R2
import Mathlib

-- Step Green32.green_32.R2.H2
-- Credit: @Zauberio

/-! Equivalence of threshold quantification with `Filter.Eventually` at `atTop`. -/

open Filter

theorem OMA.solution : OMA.R_Green32_green_32_R2.H2 := fun _ h => eventually_atTop.mpr h
