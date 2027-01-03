import OMAReductions.R_WoodallPrimes_infinitely_many_woodall_primes_R3
import Mathlib

-- Step WoodallPrimes.infinitely_many_woodall_primes.R3.H2
-- Credit: @Zauberio

/-! Strictly monotone sequences into `S ⊆ ℕ` certify `S.Infinite`. -/

theorem OMA.solution : OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R3.H2 := by
  rintro S ⟨f, hf, hmem⟩
  exact (Set.infinite_range_of_injective hf.injective).mono (by rintro _ ⟨k, rfl⟩; exact hmem k)
