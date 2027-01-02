import FormalConjectures.Wikipedia.Fuglede
import Mathlib

-- Reduction Fuglede.FugledeConjecture.variants.dim_1.R2 of Fuglede.FugledeConjecture.variants.dim_1
-- Credit: @Zauberio

/-!
# Finite-Positive-Measure (`0 < volume Ω < ⊤`) Formulation of 1D Fuglede's Conjecture
-/

namespace OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R2

open Fuglede MeasureTheory

/-- 1D Fuglede conjecture explicitly assuming finite positive Lebesgue measure `0 < volume Ω < ⊤`. -/
def H1 : Prop :=
  ∀ Ω : Set (Fin 1 → ℝ),
    Bornology.IsBounded Ω → MeasurableSet Ω → 0 < volume Ω → volume Ω < ⊤ →
      (isSpectral Ω ↔ tilesByTranslation Ω)

/-- Every bounded subset of `Fin 1 → ℝ` has finite Lebesgue measure. -/
def H2 : Prop :=
  ∀ Ω : Set (Fin 1 → ℝ), Bornology.IsBounded Ω → volume Ω < ⊤

theorem main : H1 → H2 → type_of% @Fuglede.FugledeConjecture.variants.dim_1 := by
  intro h1 h2 Ω hbdd hmeas hpos
  exact h1 Ω hbdd hmeas hpos (h2 Ω hbdd)

end OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R2
