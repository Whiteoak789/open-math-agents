import OMAReductions.R_PellNumbers_infinite_pellNumber_primes_R2
import Mathlib

-- Step PellNumbers.infinite_pellNumber_primes.R2.H2
-- Credit: @Zauberio

/-! Unbounded `Nat.Prime` Pell indices yield `Infinite`. -/

open PellNumbers

theorem OMA.solution : OMA.R_PellNumbers_infinite_pellNumber_primes_R2.H2 := by
  intro h
  refine (Set.infinite_of_forall_exists_gt fun N => ?_).to_subtype
  obtain ⟨n, hgt, hp⟩ := h N
  exact ⟨n, Nat.prime_iff.mp hp, hgt⟩
