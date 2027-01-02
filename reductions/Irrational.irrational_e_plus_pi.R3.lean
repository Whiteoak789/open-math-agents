import FormalConjectures.Wikipedia.Irrational
import Mathlib

-- Reduction Irrational.irrational_e_plus_pi.R3 of Irrational.irrational_e_plus_pi
-- Credit: @Zauberio

/-!
# Transcendence Strengthening for Irrationality of `e + π`
-/

namespace OMA.R_Irrational_irrational_e_plus_pi_R3

open Real

/-- `e + π` is transcendental over `ℚ`. -/
def H1 : Prop :=
  Transcendental ℚ (Real.exp 1 + Real.pi)

/-- Every real number transcendental over `ℚ` is irrational. -/
def H2 : Prop :=
  ∀ x : ℝ, Transcendental ℚ x → Irrational x

theorem main : H1 → H2 → type_of% @Irrational.irrational_e_plus_pi :=
  fun h1 h2 => h2 _ h1

end OMA.R_Irrational_irrational_e_plus_pi_R3
