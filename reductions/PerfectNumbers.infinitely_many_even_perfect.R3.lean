import FormalConjectures.Wikipedia.PerfectNumbers
import Mathlib

-- Reduction PerfectNumbers.infinitely_many_even_perfect.R3 of PerfectNumbers.infinitely_many_even_perfect
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Even Perfect Numbers
-/

namespace OMA.R_PerfectNumbers_infinitely_many_even_perfect_R3

open Nat

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of even perfect numbers. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, Nat.Perfect (f k) ∧ Even (f k)

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @PerfectNumbers.infinitely_many_even_perfect :=
  fun h1 h2 => h2 _ h1

end OMA.R_PerfectNumbers_infinitely_many_even_perfect_R3
