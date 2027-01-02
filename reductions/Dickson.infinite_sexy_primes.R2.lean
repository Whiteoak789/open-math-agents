import FormalConjectures.Wikipedia.Dickson
import Mathlib

-- Reduction Dickson.infinite_sexy_primes.R2 of Dickson.infinite_sexy_primes
-- Credit: @Zauberio

/-!
# Admissible Prime Triplets `(p, p + 4, p + 6)` Imply Infinitely Many Sexy Primes
-/

namespace OMA.R_Dickson_infinite_sexy_primes_R2

/-- Unbounded admissible prime triplets `(p, p + 4, p + 6)`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime

/-- Bridge from unbounded `Nat.Prime` sexy pairs to `Infinite {p | Prime p ∧ Prime (p + 6)}`. -/
def H2 : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 6).Prime) →
    Infinite {p : ℕ | Prime p ∧ Prime (p + 6)}

theorem main : H1 → H2 → type_of% @Dickson.infinite_sexy_primes := by
  intro hTrip hBridge
  refine hBridge fun N => ?_
  obtain ⟨p, hgt, hp, _, hp6⟩ := hTrip N
  exact ⟨p, hgt, hp, hp6⟩

end OMA.R_Dickson_infinite_sexy_primes_R2
