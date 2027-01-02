import FormalConjectures.Wikipedia.Transcendental
import Mathlib

-- Reduction Transcendental.sin_exp_transcendental.R2 of Transcendental.sin_exp_transcendental
-- Credit: @Zauberio

/-!
# Integer-Polynomial Non-Vanishing Form (`∀ P : Polynomial ℤ, P ≠ 0 → aeval x P ≠ 0`) for sin(e)
-/

namespace OMA.R_Transcendental_sin_exp_transcendental_R2

open Real Polynomial

/-- No nonzero integer polynomial vanishes at `sin(e)`. -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval (Real.sin (Real.exp 1)) P ≠ 0

/-- Clearing denominators: non-vanishing of all nonzero `P : Polynomial ℤ` at `x : ℝ` implies `Transcendental ℚ x`. -/
def H2 : Prop :=
  ∀ x : ℝ, (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval x P ≠ 0) → Transcendental ℚ x

theorem main : H1 → H2 → type_of% @Transcendental.sin_exp_transcendental :=
  fun h1 h2 => h2 _ h1

end OMA.R_Transcendental_sin_exp_transcendental_R2
