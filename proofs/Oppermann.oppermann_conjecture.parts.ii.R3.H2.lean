import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R3
import Mathlib

-- Step Oppermann.oppermann_conjecture.parts.ii.R3.H2
-- Credit: @Zauberio

/-! Arithmetic interval inclusion `x^2 < x^2 + k < x * (x + 1)` for `1 ≤ k < x`. -/

open Finset

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R3.H2 := by
  intro x k hk1 hkx
  rw [mem_Ioo]
  constructor <;> nlinarith
