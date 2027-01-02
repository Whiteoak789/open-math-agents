import FormalConjectures.Wikipedia.Pell
import Mathlib

-- Reduction PellNumbers.infinite_pellNumber_primes.R3 of PellNumbers.infinite_pellNumber_primes
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Form of Infinitely Many Prime Pell Numbers
-/

namespace OMA.R_PellNumbers_infinite_pellNumber_primes_R3

open PellNumbers

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of indices with `(pellNumber (f k)).Prime`. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (pellNumber (f k)).Prime

/-- Bridge from a strictly increasing sequence of `Nat.Prime` Pell indices to `Infinite`. -/
def H2 : Prop :=
  (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (pellNumber (f k)).Prime) →
    Infinite {n : ℕ | Prime (pellNumber n)}

theorem main : H1 → H2 → type_of% @PellNumbers.infinite_pellNumber_primes :=
  fun h1 h2 => h2 h1

end OMA.R_PellNumbers_infinite_pellNumber_primes_R3
