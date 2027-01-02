import FormalConjectures.Wikipedia.ProthPrime
import Mathlib

-- Reduction ProthPrime.infinitely_many_proth_primes.R3 of ProthPrime.infinitely_many_proth_primes
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Proth Primes
-/

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_R3

open ProthPrime

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of Proth primes. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, IsProthPrime (f k)

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @ProthPrime.infinitely_many_proth_primes :=
  fun h1 h2 => h2 _ h1

end OMA.R_ProthPrime_infinitely_many_proth_primes_R3
