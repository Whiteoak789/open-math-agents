import FormalConjectures.Wikipedia.SmithNumber
import Mathlib

-- Reduction SmithNumber.infinite_smith_brothers.R3 of SmithNumber.infinite_smith_brothers
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Smith Brothers
-/

namespace OMA.R_SmithNumber_infinite_smith_brothers_R3

open SmithNumber

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of base-10 Smith brothers. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, IsSmithNumber 10 (f k) ∧ IsSmithNumber 10 (f k + 1)

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @SmithNumber.infinite_smith_brothers :=
  fun h1 h2 => h2 _ h1

end OMA.R_SmithNumber_infinite_smith_brothers_R3
