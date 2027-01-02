import FormalConjectures.Wikipedia.Mersenne
import Mathlib

-- Reduction Mersenne.infinitely_many_mersenne_primes.R3 of Mersenne.infinitely_many_mersenne_primes
-- Credit: @Zauberio

/-!
# Strictly-Increasing Prime-Exponent Sequence Form for Infinitely Many Mersenne Primes
-/

namespace OMA.R_Mersenne_infinitely_many_mersenne_primes_R3

/-- There exists a strictly increasing sequence of primes `f k` such that `2 ^ (f k) - 1` is prime. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (f k).Prime ∧ (2 ^ (f k) - 1).Prime

/-- Bridge from strictly increasing exponents with `(2 ^ p - 1).Prime` to `Set.Infinite {p | (mersenne p).Prime}`. -/
def H2 : Prop :=
  (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (2 ^ (f k) - 1).Prime) →
    Set.Infinite {p : ℕ | (mersenne p).Prime}

theorem main : H1 → H2 → type_of% @Mersenne.infinitely_many_mersenne_primes := by
  rintro ⟨f, hf, hmem⟩ h2
  exact h2 ⟨f, hf, fun k => (hmem k).2⟩

end OMA.R_Mersenne_infinitely_many_mersenne_primes_R3
