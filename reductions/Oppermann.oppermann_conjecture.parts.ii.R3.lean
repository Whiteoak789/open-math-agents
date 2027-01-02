import FormalConjectures.Wikipedia.Oppermann
import Mathlib

-- Reduction Oppermann.oppermann_conjecture.parts.ii.R3 of Oppermann.oppermann_conjecture.parts.ii
-- Credit: @Zauberio

/-!
# Shifted-Offset Formulation (`(x^2 + k).Prime`, `1 ≤ k < x`) of Oppermann Part II
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R3

open Oppermann Finset

/-- For every `x ≥ 2`, there is an offset `1 ≤ k < x` such that `x ^ 2 + k` is prime. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ k : ℕ, 1 ≤ k ∧ k < x ∧ (x ^ 2 + k).Prime

/-- Any offset `1 ≤ k < x` places `x ^ 2 + k` strictly inside `Ioo (x ^ 2) (x * (x + 1))`. -/
def H2 : Prop :=
  ∀ x k : ℕ, 1 ≤ k → k < x → x ^ 2 + k ∈ Ioo (x ^ 2) (x * (x + 1))

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture.parts.ii := by
  intro h1 h2 x hx
  obtain ⟨k, hk1, hkx, hp⟩ := h1 x hx
  exact ⟨x ^ 2 + k, h2 x k hk1 hkx, hp⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R3
