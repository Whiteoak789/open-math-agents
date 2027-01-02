import OMAReductions.R_NormalNumber_pi_normal_base_ten_R2
import Mathlib

-- Step NormalNumber.pi_normal_base_ten.R2.H2
-- Credit: @Zauberio

/-! Base `10 ≥ 2` specializes `IsAbsolutelyNormal` to `IsNormalInBase 10`. -/

theorem OMA.solution : OMA.R_NormalNumber_pi_normal_base_ten_R2.H2 := fun _ hx => hx 10 (by omega)
