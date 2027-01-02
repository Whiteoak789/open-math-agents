import OMAReductions.R_Lemoine_lemoine_conjecture_R3
import Mathlib

-- Step Lemoine.lemoine_conjecture.R3.H2
-- Credit: @Zauberio

/-! Explicit witness `7 = 3 + 2 * 2` and parity split for odd `n > 6`. -/

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R3.H2 := by
  refine ⟨⟨3, 2, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro n hn ⟨k, rfl⟩
  omega
