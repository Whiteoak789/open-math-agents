import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_granville_R2
import Mathlib

-- Step CramerConjecture.cramer_conjecture.variants.granville.R2.H2
-- Credit: @Zauberio

/-! Equivalence between `∀ N, ∃ n ≥ N, P n` and `Filter.Frequently P atTop`. -/

open Filter

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R2.H2 := by
  intro P h
  rw [Filter.frequently_atTop]
  exact h
