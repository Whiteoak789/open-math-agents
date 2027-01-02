import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib

-- Reduction CramerConjecture.cramer_conjecture.variants.granville.R2 of CramerConjecture.cramer_conjecture.variants.granville
-- Credit: @Zauberio

/-!
# Unbounded-Witness Form (`∀ N, ∃ n ≥ N, c ≤ cramerRatio n`) of the Cramér–Granville Conjecture
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R2

open CramerConjecture Filter

/-- Unbounded-witness formulation of the Cramér–Granville prime-gap lower bound. -/
def H1 : Prop :=
  ∀ c : ℝ, c < 2 * Real.exp (-Real.eulerMascheroniConstant) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c ≤ cramerRatio n

/-- Equivalence between unbounded witnesses `∀ N, ∃ n ≥ N, P n` and `∃ᶠ n in atTop, P n`. -/
def H2 : Prop :=
  ∀ P : ℕ → Prop, (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P n) → ∃ᶠ n : ℕ in atTop, P n

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture.variants.granville :=
  fun h1 h2 c hc => h2 _ (h1 c hc)

end OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R2
