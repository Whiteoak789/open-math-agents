import FormalConjectures.Wikipedia.Firoozbakht
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture.R3 of Firoozbakht.firoozbakht_conjecture
-- Credit: @Zauberio

/-!
# Logarithmic Inequality Form `(n + 1) * log p_{n+1} < (n + 2) * log p_n` of Firoozbakht's Conjecture
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R3

open Firoozbakht Real

/-- Logarithmic formulation of Firoozbakht's conjecture: `(n + 1) * log p_{n+1} < (n + 2) * log p_n`. -/
def H1 : Prop :=
  ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1).nth Prime : ℕ) : ℝ) <
    ((n + 2 : ℕ) : ℝ) * Real.log ((n.nth Prime : ℕ) : ℝ)

/-- Equivalence between the logarithmic inequality and `firoozbakhtSeq (n + 1) < firoozbakhtSeq n`. -/
def H2 : Prop :=
  ∀ n : ℕ,
    ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1).nth Prime : ℕ) : ℝ) <
      ((n + 2 : ℕ) : ℝ) * Real.log ((n.nth Prime : ℕ) : ℝ) →
    firoozbakhtSeq (n + 1) < firoozbakhtSeq n

theorem main : H1 → H2 → type_of% @Firoozbakht.firoozbakht_conjecture :=
  fun h1 h2 n => h2 n (h1 n)

end OMA.R_Firoozbakht_firoozbakht_conjecture_R3
