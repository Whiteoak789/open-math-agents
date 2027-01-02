import OMAReductions.R_Dickson_infinite_cousin_primes_R2
import Mathlib

-- Step Dickson.infinite_cousin_primes.R2.H2
-- Credit: @Zauberio

/-! Unbounded `Nat.Prime` cousin pairs give `Set.Infinite` in `_root_.Prime` form. -/

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R2.H2 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hgt, hp, hp4⟩ := h N
  exact ⟨p, ⟨Nat.prime_iff.mp hp, Nat.prime_iff.mp hp4⟩, hgt⟩
