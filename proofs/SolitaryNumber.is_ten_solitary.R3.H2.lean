import OMAReductions.R_SolitaryNumber_is_ten_solitary_R3
import Mathlib

-- Step SolitaryNumber.is_ten_solitary.R3.H2
-- Credit: @Zauberio

/-! Evaluation `σ 1 10 = 18` and factor-2 cancellation in `Friendly m 10`. -/

open SolitaryNumber ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_SolitaryNumber_is_ten_solitary_R3.H2 := by
  have h10 : σ 1 10 = 18 := by
    rw [ArithmeticFunction.sigma_apply]
    decide
  refine ⟨h10, fun m ⟨hpos, _, heq⟩ => ⟨hpos, ?_⟩⟩
  rw [h10] at heq
  omega
