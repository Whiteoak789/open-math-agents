import FormalConjectures.Wikipedia.Transcendental
import Mathlib

-- Reduction Transcendental.exp_mul_pi_transcendental.R3 of Transcendental.exp_mul_pi_transcendental
-- Credit: @Zauberio

/-!
# Integer-Polynomial Non-Vanishing Form (`∀ P : Polynomial ℤ, P ≠ 0 → aeval x P ≠ 0`) for e * pi
-/

namespace OMA.R_Transcendental_exp_mul_pi_transcendental_R3

open Real Polynomial

/-- No nonzero integer polynomial vanishes at `e * pi`. -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval (Real.exp 1 * Real.pi) P ≠ 0

/-- Clearing denominators: non-vanishing of all nonzero `P : Polynomial ℤ` at `x : ℝ` implies `Transcendental ℚ x`. -/
def H2 : Prop :=
  ∀ x : ℝ, (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval x P ≠ 0) → Transcendental ℚ x

theorem main : H1 → H2 → type_of% @Transcendental.exp_mul_pi_transcendental :=
  fun h1 h2 => h2 _ h1

end OMA.R_Transcendental_exp_mul_pi_transcendental_R3
