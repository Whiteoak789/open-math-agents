import OMAReductions.R_Dickson_infinite_sexy_primes_R3
import Mathlib

-- Step Dickson.infinite_sexy_primes.R3.H2
-- Credit: @Zauberio

/-! `(0, 2, 6)` prime triplets embed directly into sexy prime pairs. -/

theorem OMA.solution : OMA.R_Dickson_infinite_sexy_primes_R3.H2 := by
  intro hInf
  refine (hInf.mono ?_).to_subtype
  rintro p ⟨hp, _, hp6⟩
  exact ⟨Nat.prime_iff.mp hp, Nat.prime_iff.mp hp6⟩
