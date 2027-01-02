import FormalConjectures.Wikipedia.Oppermann
import Mathlib

-- Reduction Oppermann.oppermann_conjecture.parts.i.R3 of Oppermann.oppermann_conjecture.parts.i
-- Credit: @Zauberio

/-!
# Shifted-Offset Formulation (`(x*(x-1) + k).Prime`, `1 ≤ k < x`) of Oppermann Part I
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R3

open Oppermann Finset

/-- For every `x ≥ 2`, there is an offset `1 ≤ k < x` such that `x * (x - 1) + k` is prime. -/
def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ k : ℕ, 1 ≤ k ∧ k < x ∧ (x * (x - 1) + k).Prime

/-- Any offset `1 ≤ k < x` places `x * (x - 1) + k` strictly inside `Ioo (x * (x - 1)) (x ^ 2)`. -/
def H2 : Prop :=
  ∀ x k : ℕ, 2 ≤ x → 1 ≤ k → k < x → x * (x - 1) + k ∈ Ioo (x * (x - 1)) (x ^ 2)

theorem main : H1 → H2 → type_of% @Oppermann.oppermann_conjecture.parts.i := by
  intro h1 h2 x hx
  obtain ⟨k, hk1, hkx, hp⟩ := h1 x hx
  exact ⟨x * (x - 1) + k, h2 x k hx hk1 hkx, hp⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R3
