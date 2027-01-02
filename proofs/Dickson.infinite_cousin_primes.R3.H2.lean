import OMAReductions.R_Dickson_infinite_cousin_primes_R3
import Mathlib

-- Step Dickson.infinite_cousin_primes.R3.H2
-- Credit: @Zauberio

/-! Shift `p ↦ p + 2` embeds `(0, 2, 6)` prime triplets into cousin primes. -/

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R3.H2 := by
  intro hInf
  have hImg : ((fun p => p + 2) '' {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime}).Infinite :=
    hInf.image (fun a _ b _ h => by omega)
  refine hImg.mono ?_
  rintro _ ⟨p, ⟨_, hp2, hp6⟩, rfl⟩
  refine ⟨Nat.prime_iff.mp hp2, ?_⟩
  rw [show p + 2 + 4 = p + 6 by omega]
  exact Nat.prime_iff.mp hp6
