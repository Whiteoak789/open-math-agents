import FormalConjectures.Wikipedia.SmithNumber
import Mathlib

-- Reduction SmithNumber.infinite_smith_brothers.R2 of SmithNumber.infinite_smith_brothers
-- Credit: @Zauberio

/-!
# Unbounded-Witness Formulation of Infinitely Many Smith Brothers
-/

namespace OMA.R_SmithNumber_infinite_smith_brothers_R2

open SmithNumber

/-- Above every threshold `N`, there exists a pair of consecutive base-10 Smith numbers `(n, n + 1)`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1)

/-- Every unbounded subset of `ℕ` is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∀ N : ℕ, ∃ n ∈ S, N < n) → S.Infinite

theorem main : H1 → H2 → type_of% @SmithNumber.infinite_smith_brothers := by
  intro h1 h2
  refine h2 _ fun N => ?_
  obtain ⟨n, hgt, h1n, h2n⟩ := h1 N
  exact ⟨n, ⟨h1n, h2n⟩, hgt⟩

end OMA.R_SmithNumber_infinite_smith_brothers_R2
