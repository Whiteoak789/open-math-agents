import FormalConjectures.Wikipedia.WoodalPrimes
import Mathlib

-- Reduction WoodallPrimes.infinitely_many_woodall_primes.R3 of WoodallPrimes.infinitely_many_woodall_primes
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Woodall Primes
-/

namespace OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R3

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` with `1 < f k` and `(f k * 2 ^ f k - 1).Prime`. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, 1 < f k ∧ (f k * 2 ^ f k - 1).Prime

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @WoodallPrimes.infinitely_many_woodall_primes :=
  fun h1 h2 => h2 _ h1

end OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R3
