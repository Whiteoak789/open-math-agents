import FormalConjectures.GreensOpenProblems.«32»
import Mathlib

-- Reduction Green32.green_32.R2 of Green32.green_32
-- Credit: @Zauberio

/-!
# Explicit Prime-Threshold Form (`∃ P₀, ∀ p ≥ P₀`) of Green Problem #32
-/

namespace OMA.R_Green32_green_32_R2

open Green32 Filter
open scoped Pointwise

/-- Explicit threshold `P₀` formulation of `HasLargeGapDilate (fun p => √p)`. -/
def H1 : Prop :=
  ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
    100 < Real.sqrt p ∧ Real.sqrt p < p ∧
    ∀ A : Finset (ZMod p), A.card = ⌊Real.sqrt p⌋₊ →
      ∃ c : (ZMod p)ˣ, HasGap (c • A) ⌊100 * (p : ℝ) / Real.sqrt p⌋₊

/-- Equivalence between `∃ P₀, ∀ p ≥ P₀, Q p` and `∀ᶠ p in atTop, Q p`. -/
def H2 : Prop :=
  ∀ Q : ℕ → Prop, (∃ P₀ : ℕ, ∀ p ≥ P₀, Q p) → ∀ᶠ p : ℕ in atTop, Q p

theorem main : H1 → H2 → type_of% @Green32.green_32 :=
  fun h1 h2 => h2 _ h1

end OMA.R_Green32_green_32_R2
