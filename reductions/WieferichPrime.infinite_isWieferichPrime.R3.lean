import FormalConjectures.Wikipedia.WieferichPrime
import Mathlib

-- Reduction WieferichPrime.infinite_isWieferichPrime.R3 of WieferichPrime.infinite_isWieferichPrime
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Wieferich Primes
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrime_R3

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of Wieferich primes. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, IsWieferichPrime (f k)

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @WieferichPrime.infinite_isWieferichPrime :=
  fun h1 h2 => h2 _ h1

end OMA.R_WieferichPrime_infinite_isWieferichPrime_R3
