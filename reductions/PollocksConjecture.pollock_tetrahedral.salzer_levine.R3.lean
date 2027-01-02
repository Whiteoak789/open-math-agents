import FormalConjectures.Wikipedia.PollocksConjecture
import Mathlib

-- Reduction PollocksConjecture.pollock_tetrahedral.salzer_levine.R3 of PollocksConjecture.pollock_tetrahedral.salzer_levine
-- Credit: @Zauberio

/-!
# Strict Post-Threshold Representability Form (`∀ n > 343867, n ∉ NotSumOfFourTetrahedral`)
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R3

open PollocksConjecture

/-- `343867` is not a sum of 4 tetrahedral numbers, and every `n > 343867` is a sum of 4 tetrahedral numbers. -/
def H1 : Prop :=
  343867 ∈ NotSumOfFourTetrahedral ∧
    ∀ n : ℕ, 343867 < n → n ∉ NotSumOfFourTetrahedral

/-- Contrapositive bridge from strict post-threshold exclusion to `IsGreatest S 343867`. -/
def H2 : Prop :=
  ∀ S : Set ℕ, 343867 ∈ S → (∀ n : ℕ, 343867 < n → n ∉ S) → IsGreatest S 343867

theorem main : H1 → H2 → type_of% @PollocksConjecture.pollock_tetrahedral.salzer_levine :=
  fun h1 h2 => h2 _ h1.1 h1.2

end OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R3
