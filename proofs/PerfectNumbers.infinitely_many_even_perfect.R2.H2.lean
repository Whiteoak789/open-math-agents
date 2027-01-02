import OMAReductions.R_PerfectNumbers_infinitely_many_even_perfect_R2
import Mathlib

-- Step PerfectNumbers.infinitely_many_even_perfect.R2.H2
-- Credit: @Zauberio

/-! Unbounded subsets of `ℕ` are infinite. -/

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_even_perfect_R2.H2 := fun _ h => Set.infinite_of_forall_exists_gt h
