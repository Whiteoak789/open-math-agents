import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R3
import Mathlib

-- Step Oppermann.oppermann_conjecture.parts.i.R3.H2
-- Credit: @Zauberio

/-! Arithmetic interval inclusion `x*(x-1) < x*(x-1) + k < x^2` for `2 ≤ x`, `1 ≤ k < x`. -/

open Finset

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_i_R3.H2 := by
  intro x k hx hk1 hkx
  rw [mem_Ioo]
  cases x with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    constructor <;> nlinarith
