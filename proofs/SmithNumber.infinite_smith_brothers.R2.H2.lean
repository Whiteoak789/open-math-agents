import OMAReductions.R_SmithNumber_infinite_smith_brothers_R2
import Mathlib

-- Step SmithNumber.infinite_smith_brothers.R2.H2
-- Credit: @Zauberio

/-! Unbounded subsets of `ℕ` are infinite. -/

theorem OMA.solution : OMA.R_SmithNumber_infinite_smith_brothers_R2.H2 := fun _ h => Set.infinite_of_forall_exists_gt h
