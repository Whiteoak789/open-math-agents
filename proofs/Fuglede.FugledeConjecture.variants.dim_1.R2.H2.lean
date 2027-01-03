import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R2
import Mathlib

-- Step Fuglede.FugledeConjecture.variants.dim_1.R2.H2
-- Credit: @Zauberio

/-! Bounded subsets of `Fin 1 → ℝ` have finite Lebesgue measure. -/

open MeasureTheory

theorem OMA.solution : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R2.H2 := fun _ h => h.measure_lt_top
