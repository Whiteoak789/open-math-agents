import FormalConjectures.Wikipedia.SierpinskiNumber
import Mathlib

-- Reduction SierpinskiNumber.selfridge_conjecture.R3 of SierpinskiNumber.selfridge_conjecture
-- Credit: @Zauberio

/-!
# Strict Sub-Threshold Non-Sierpiński Formulation (`∀ k < 78557, ¬ k.IsSierpinskiNumber`)
-/

namespace OMA.R_SierpinskiNumber_selfridge_conjecture_R3

open SierpinskiNumber

/-- No natural number strictly less than `78557` is a Sierpiński number. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 78557 → ¬ k.IsSierpinskiNumber

/-- Selfridge's theorem `78557.IsSierpinskiNumber` bridges sub-threshold elimination to `IsLeast`. -/
def H2 : Prop :=
  (∀ k : ℕ, k < 78557 → ¬ k.IsSierpinskiNumber) →
    IsLeast {k : ℕ | k.IsSierpinskiNumber} 78557

theorem main : H1 → H2 → type_of% @SierpinskiNumber.selfridge_conjecture :=
  fun h1 h2 => h2 h1

end OMA.R_SierpinskiNumber_selfridge_conjecture_R3
