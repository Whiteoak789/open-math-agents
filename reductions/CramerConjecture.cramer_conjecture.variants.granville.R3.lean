import FormalConjectures.Wikipedia.CramerConjecture
import Mathlib

-- Reduction CramerConjecture.cramer_conjecture.variants.granville.R3 of CramerConjecture.cramer_conjecture.variants.granville
-- Credit: @Zauberio

/-!
# Cleared-Denominator Prime-Gap Form (`c * (log p_n)^2 ≤ primeGap n`) of Cramér–Granville
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R3

open CramerConjecture Filter

/-- Cleared-denominator prime-gap formulation of Cramér–Granville (`c * (log p_n)^2 ≤ g_n`). -/
def H1 : Prop :=
  ∀ c : ℝ, c < 2 * Real.exp (-Real.eulerMascheroniConstant) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * (Real.log (Nat.nth Nat.Prime n)) ^ 2 ≤ (primeGap n : ℝ)

/-- Positivity of `(log p_n)^2` bridges `c * (log p_n)^2 ≤ g_n` to `∃ᶠ n in atTop, c ≤ cramerRatio n`. -/
def H2 : Prop :=
  ∀ c : ℝ,
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ c * (Real.log (Nat.nth Nat.Prime n)) ^ 2 ≤ (primeGap n : ℝ)) →
    ∃ᶠ n : ℕ in atTop, c ≤ cramerRatio n

theorem main : H1 → H2 → type_of% @CramerConjecture.cramer_conjecture.variants.granville :=
  fun h1 h2 c hc => h2 c (h1 c hc)

end OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R3
