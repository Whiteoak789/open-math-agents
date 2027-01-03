import OMAReductions.R_PellNumbers_infinite_pellNumber_primes_R3
import Mathlib

-- Step PellNumbers.infinite_pellNumber_primes.R3.H2
-- Credit: @Zauberio

/-! Strictly monotone sequence of prime Pell indices yields `Infinite`. -/

open PellNumbers

theorem OMA.solution : OMA.R_PellNumbers_infinite_pellNumber_primes_R3.H2 := by
  rintro ⟨f, hf, hmem⟩
  refine ((Set.infinite_range_of_injective hf.injective).mono ?_).to_subtype
  rintro _ ⟨k, rfl⟩
  exact Nat.prime_iff.mp (hmem k)
