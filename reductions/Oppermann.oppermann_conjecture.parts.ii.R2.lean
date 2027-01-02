import FormalConjectures.Wikipedia.Oppermann
import Mathlib

-- Reduction Oppermann.oppermann_conjecture.parts.ii.R2 of Oppermann.oppermann_conjecture.parts.ii
-- Credit: @Zauberio

/-!
# Closed-Interval Compositeness-Elimination Reduction for Oppermann Part II
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2

open Oppermann Finset

/-- Closed-interval Oppermann Part II: for `2 ≤ x`, some prime `p` satisfies `x^2 ≤ p ≤ x * (x + 1)`. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x ^ 2 ≤ p ∧ p ≤ x * (x + 1)

/-- For `2 ≤ x`, both endpoints `x ^ 2` and `x * (x + 1)` are composite, so closed membership implies open `Ioo`. -/
def H2 : Prop :=
  ∀ x p : ℕ, 2 ≤ x → p.Prime → x ^ 2 ≤ p → p ≤ x * (x + 1) → p ∈ Ioo (x ^ 2) (x * (x + 1))

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture.parts.ii := by
  intro h1 h2 x hx
  obtain ⟨p, hp, hlo, hhi⟩ := h1 x hx
  exact ⟨p, h2 x p hx hp hlo hhi, hp⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2
