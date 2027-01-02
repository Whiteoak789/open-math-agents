import FormalConjectures.Wikipedia.Transcendental
import Mathlib

-- Reduction Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental.R2 of Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental
-- Credit: @Zauberio

/-!
# Integer-Polynomial Non-Vanishing Form (`∀ P : Polynomial ℤ, P ≠ 0 → aeval x P ≠ 0`) for pi ^ (pi ^ (pi ^ pi))
-/

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R2

open Real Polynomial

/-- No nonzero integer polynomial vanishes at `pi ^ (pi ^ (pi ^ pi))`. -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval (Real.pi ^ (Real.pi ^ (Real.pi ^ Real.pi))) P ≠ 0

/-- Clearing denominators: non-vanishing of all nonzero `P : Polynomial ℤ` at `x : ℝ` implies `Transcendental ℚ x`. -/
def H2 : Prop :=
  ∀ x : ℝ, (∀ P : Polynomial ℤ, P ≠ 0 → Polynomial.aeval x P ≠ 0) → Transcendental ℚ x

theorem main : H1 → H2 → type_of% @Transcendental.pi_pow_pi_pow_pi_pow_pi_transcendental :=
  fun h1 h2 => h2 _ h1

end OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R2
