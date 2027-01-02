import FormalConjectures.GreensOpenProblems.«43»
import Mathlib

-- Reduction Green43.green_43.R3 of Green43.green_43
-- Credit: @Zauberio

/-!
# Countable Unit-Fraction Exponent Reduction (`1 - 1 / (k + 1)`) for Green Problem #43
-/

namespace OMA.R_Green43_green_43_R3

open Green43 Filter

/-- Sieved lower bound along the countable unit-fraction sequence `ε_k = 1 / (k + 1)`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    (N : ℝ) ^ (1 - 1 / ((k : ℝ) + 1)) ≤ sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) (2 * (N : ℝ) ^ (0.51 : ℝ))

/-- Archimedean choice `1 / (k + 1) ≤ ε` and `rpow` monotonicity for `1 ≤ N`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ N : ℕ, 1 ≤ N →
    (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → type_of% @Green43.green_43 := by
  intro h1 h2 ε hε
  obtain ⟨k, hk⟩ := h2 ε hε
  filter_upwards [h1 k, eventually_ge_atTop 1] with N hN hN1 a
  exact (hk N hN1).trans (hN a)

end OMA.R_Green43_green_43_R3
