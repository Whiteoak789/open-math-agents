import FormalConjectures.Wikipedia.Fuglede
import Mathlib

-- Reduction Fuglede.FugledeConjecture.variants.dim_1.R3 of Fuglede.FugledeConjecture.variants.dim_1
-- Credit: @Zauberio

/-!
# Nonempty Two-Direction Split Formulation of 1D Fuglede's Conjecture
-/

namespace OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R3

open Fuglede MeasureTheory

/-- 1D Fuglede conjecture on nonempty bounded positive-measure sets, stated as separate implications. -/
def H1 : Prop :=
  ∀ Ω : Set (Fin 1 → ℝ),
    Ω.Nonempty → Bornology.IsBounded Ω → MeasurableSet Ω → 0 < volume Ω →
      (isSpectral Ω → tilesByTranslation Ω) ∧ (tilesByTranslation Ω → isSpectral Ω)

/-- Every subset of `Fin 1 → ℝ` with positive Lebesgue measure is nonempty. -/
def H2 : Prop :=
  ∀ Ω : Set (Fin 1 → ℝ), 0 < volume Ω → Ω.Nonempty

theorem main : H1 → H2 → type_of% @Fuglede.FugledeConjecture.variants.dim_1 := by
  intro h1 h2 Ω hbdd hmeas hpos
  obtain ⟨hfwd, hbwd⟩ := h1 Ω (h2 Ω hpos) hbdd hmeas hpos
  exact ⟨hfwd, hbwd⟩

end OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R3
