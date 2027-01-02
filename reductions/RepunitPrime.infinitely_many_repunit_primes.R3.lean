import FormalConjectures.Wikipedia.RepunitPrime
import Mathlib

-- Reduction RepunitPrime.infinitely_many_repunit_primes.R3 of RepunitPrime.infinitely_many_repunit_primes
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Repunit Primes
-/

namespace OMA.R_RepunitPrime_infinitely_many_repunit_primes_R3

open RepunitPrime

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of base-10 repunit prime lengths. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (repunit10 (f k)).Prime

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @RepunitPrime.infinitely_many_repunit_primes :=
  fun h1 h2 => h2 _ h1

end OMA.R_RepunitPrime_infinitely_many_repunit_primes_R3
