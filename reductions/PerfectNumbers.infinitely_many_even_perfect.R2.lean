import FormalConjectures.Wikipedia.PerfectNumbers
import Mathlib

-- Reduction PerfectNumbers.infinitely_many_even_perfect.R2 of PerfectNumbers.infinitely_many_even_perfect
-- Credit: @Zauberio

/-!
# Unbounded-Witness Formulation of Infinitely Many Even Perfect Numbers
-/

namespace OMA.R_PerfectNumbers_infinitely_many_even_perfect_R2

open Nat

/-- Above every threshold `N`, there exists an even perfect number `n > N`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Nat.Perfect n ∧ Even n

/-- Every unbounded subset of `ℕ` is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∀ N : ℕ, ∃ n ∈ S, N < n) → S.Infinite

theorem main : H1 → H2 → type_of% @PerfectNumbers.infinitely_many_even_perfect := by
  intro h1 h2
  refine h2 _ fun N => ?_
  obtain ⟨n, hgt, hp, hev⟩ := h1 N
  exact ⟨n, ⟨hp, hev⟩, hgt⟩

end OMA.R_PerfectNumbers_infinitely_many_even_perfect_R2
