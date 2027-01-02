import FormalConjectures.Wikipedia.FactorialPrime
import Mathlib

-- Reduction FactorialPrime.infinitely_many_factorial_primes.R3 of FactorialPrime.infinitely_many_factorial_primes
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Factorial Primes
-/

namespace OMA.R_FactorialPrime_infinitely_many_factorial_primes_R3

open FactorialPrime

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of factorial primes. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, IsFactorialPrime (f k)

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @FactorialPrime.infinitely_many_factorial_primes :=
  fun h1 h2 => h2 _ h1

end OMA.R_FactorialPrime_infinitely_many_factorial_primes_R3
