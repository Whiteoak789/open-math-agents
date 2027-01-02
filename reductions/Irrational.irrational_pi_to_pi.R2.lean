import FormalConjectures.Wikipedia.Irrational
import Mathlib

-- Reduction Irrational.irrational_pi_to_pi.R2 of Irrational.irrational_pi_to_pi
-- Credit: @Zauberio

/-!
# Transcendence Strengthening for Irrationality of `π ^ π`
-/

namespace OMA.R_Irrational_irrational_pi_to_pi_R2

open Real

/-- `π ^ π` is transcendental over `ℚ`. -/
def H1 : Prop :=
  Transcendental ℚ (Real.pi ^ Real.pi)

/-- Every real number transcendental over `ℚ` is irrational. -/
def H2 : Prop :=
  ∀ x : ℝ, Transcendental ℚ x → Irrational x

theorem main : H1 → H2 → type_of% @Irrational.irrational_pi_to_pi :=
  fun h1 h2 => h2 _ h1

end OMA.R_Irrational_irrational_pi_to_pi_R2
