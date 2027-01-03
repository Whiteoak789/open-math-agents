import OMAReductions.R_Green9_green_9_iii_R3
import Mathlib

-- Step Green9.green_9_iii.R3.H2
-- Credit: @Zauberio

/-! Explicit `(C, N₀)` bound for nonnegative sequences yields `f ≪ g`. -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Green9_green_9_iii_R3.H2 := by
  rintro f g hf hg ⟨C, N₀, hbd⟩
  refine IsBigO.of_bound C ?_
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf n), abs_of_nonneg (hg n)]
  exact hbd n hn
