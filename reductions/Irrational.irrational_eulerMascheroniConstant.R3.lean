import FormalConjectures.Wikipedia.Irrational
import Mathlib

-- Reduction Irrational.irrational_eulerMascheroniConstant.R3 of Irrational.irrational_eulerMascheroniConstant
-- Credit: @Zauberio

/-!
# Transcendence Strengthening for Irrationality of the Euler–Mascheroni Constant `γ`
-/

namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R3

open Real

/-- The Euler–Mascheroni constant `γ` is transcendental over `ℚ`. -/
def H1 : Prop :=
  Transcendental ℚ eulerMascheroniConstant

/-- Every real number transcendental over `ℚ` is irrational. -/
def H2 : Prop :=
  ∀ x : ℝ, Transcendental ℚ x → Irrational x

theorem main : H1 → H2 → type_of% @Irrational.irrational_eulerMascheroniConstant :=
  fun h1 h2 => h2 _ h1

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R3
