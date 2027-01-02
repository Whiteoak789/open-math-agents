import OMAReductions.R_Dickson_infinite_safe_primes_R3
import Mathlib

-- Step Dickson.infinite_safe_primes.R3.H2
-- Credit: @Zauberio

/-! Unbounded `Nat.Prime` safe-prime pairs give `Set.Infinite` in `_root_.Prime` form. -/

theorem OMA.solution : OMA.R_Dickson_infinite_safe_primes_R3.H2 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨p, hgt, hp, h2p⟩ := h N
  exact ⟨p, ⟨Nat.prime_iff.mp hp, Nat.prime_iff.mp h2p⟩, hgt⟩
