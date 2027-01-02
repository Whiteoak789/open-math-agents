import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R2
import Mathlib

-- Step Oppermann.oppermann_conjecture.parts.ii.R2.H2
-- Credit: @Zauberio

/-! Neither `x ^ 2` nor `x * (x + 1)` is prime for `x ≥ 2`. -/

open Finset

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2.H2 := by
  intro x p hx hp hlo hhi
  rw [mem_Ioo]
  have hne1 : p ≠ x ^ 2 := by
    rintro rfl
    rcases Nat.Prime.eq_one_or_self_of_dvd hp x ⟨x, by ring⟩ with h | h <;> nlinarith
  have hne2 : p ≠ x * (x + 1) := by
    rintro rfl
    rcases Nat.Prime.eq_one_or_self_of_dvd hp x ⟨x + 1, rfl⟩ with h | h <;> nlinarith
  omega
