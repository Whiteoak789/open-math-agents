import OMAReductions.R_PerfectNumbers_infinitely_many_even_perfect_R3
import Mathlib

-- Step PerfectNumbers.infinitely_many_even_perfect.R3.H2
-- Credit: @Zauberio

/-! Strictly monotone sequences into `S ⊆ ℕ` certify `S.Infinite`. -/

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_even_perfect_R3.H2 := by
  rintro S ⟨f, hf, hmem⟩
  exact (Set.infinite_range_of_injective hf.injective).mono (by rintro _ ⟨k, rfl⟩; exact hmem k)
