import FormalConjectures.Wikipedia.Transcendental
import Mathlib

-- Reduction Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer.R3 of Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer
-- Credit: @Zauberio

/-!
# Irrationality Strengthening for Non-Integrality of `π ^ π ^ π ^ π`
-/

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R3

open Real

/-- `π ^ π ^ π ^ π` is irrational. -/
def H1 : Prop :=
  Irrational (π ^ π ^ π ^ π)

/-- Every irrational real number is not an integer. -/
def H2 : Prop :=
  ∀ x : ℝ, Irrational x → ¬ ∃ n : ℤ, x = n

theorem main : H1 → H2 → type_of% @Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer :=
  fun h1 h2 => h2 _ h1

end OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R3
