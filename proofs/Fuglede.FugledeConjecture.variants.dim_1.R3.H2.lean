import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R3
import Mathlib

-- Step Fuglede.FugledeConjecture.variants.dim_1.R3.H2
-- Credit: @Zauberio

/-! Positive Lebesgue measure implies nonemptiness. -/

open MeasureTheory

theorem OMA.solution : OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R3.H2 := by
  intro Ω hpos
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hpos
  exact lt_irrefl 0 hpos
