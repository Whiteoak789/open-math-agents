import FormalConjectures.Wikipedia.Dickson
import Mathlib

-- Reduction Dickson.infinite_sexy_primes.R3 of Dickson.infinite_sexy_primes
-- Credit: @Zauberio

/-!
# Admissible Prime Triplets `(p, p + 2, p + 6)` Imply Infinitely Many Sexy Primes
-/

namespace OMA.R_Dickson_infinite_sexy_primes_R3

/-- Infinitely many admissible prime triplets `(p, p + 2, p + 6)`. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime}

/-- Monotonicity from `(0, 2, 6)` prime triplets to `Infinite {p | Prime p ∧ Prime (p + 6)}`. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime} →
    Infinite {p : ℕ | Prime p ∧ Prime (p + 6)}

theorem main : H1 → H2 → type_of% @Dickson.infinite_sexy_primes :=
  fun h1 h2 => h2 h1

end OMA.R_Dickson_infinite_sexy_primes_R3
