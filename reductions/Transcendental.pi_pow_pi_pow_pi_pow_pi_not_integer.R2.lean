import FormalConjectures.Wikipedia.Transcendental
import Mathlib

-- Reduction Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer.R2 of Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer
-- Credit: @Zauberio

/-!
# Transcendence Strengthening for Non-Integrality of `π ^ π ^ π ^ π`
-/

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R2

open Real

/-- `π ^ π ^ π ^ π` is transcendental over `ℚ`. -/
def H1 : Prop :=
  Transcendental ℚ (π ^ π ^ π ^ π)

/-- Every real number transcendental over `ℚ` is not an integer. -/
def H2 : Prop :=
  ∀ x : ℝ, Transcendental ℚ x → ¬ ∃ n : ℤ, x = n

theorem main : H1 → H2 → type_of% @Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer :=
  fun h1 h2 => h2 _ h1

end OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R2
