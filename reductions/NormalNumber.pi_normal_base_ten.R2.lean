import FormalConjectures.Wikipedia.NormalityOfPi
import Mathlib

-- Reduction NormalNumber.pi_normal_base_ten.R2 of NormalNumber.pi_normal_base_ten
-- Credit: @Zauberio

/-!
# Absolute Normality Strengthening for Base-10 Normality of `π`
-/

namespace OMA.R_NormalNumber_pi_normal_base_ten_R2

open NormalNumber Real

/-- `π` is absolutely normal (normal in every integer base `b ≥ 2`). -/
def H1 : Prop :=
  IsAbsolutelyNormal Real.pi

/-- Absolute normality implies base-10 normality. -/
def H2 : Prop :=
  ∀ x : ℝ, IsAbsolutelyNormal x → IsNormalInBase 10 x

theorem main : H1 → H2 → type_of% @NormalNumber.pi_normal_base_ten :=
  fun h1 h2 => h2 _ h1

end OMA.R_NormalNumber_pi_normal_base_ten_R2
