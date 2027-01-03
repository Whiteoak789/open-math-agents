import OMAReductions.R_Oppermann_oppermann_conjecture_R3
import Mathlib

-- Step Oppermann.oppermann_conjecture.R3.H2
-- Credit: @Zauberio

/-! Exact parity bridge from `m^2 - 1 < 4p < (m+1)^2` to both Oppermann intervals. -/

open Finset

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R3.H2 := by
  intro x hx
  constructor
  · intro p _ hlo hhi
    rw [mem_Ioo]
    have h1 : (2 * x - 1) ^ 2 - 1 = 4 * (x * (x - 1)) := by
      cases x with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have ha : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [ha]
        have hb : (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 := by ring
        omega
    have h2 : (2 * x - 1 + 1) ^ 2 = 4 * x ^ 2 := by
      have : 2 * x - 1 + 1 = 2 * x := by omega
      rw [this]; ring
    rw [h1] at hlo
    rw [h2] at hhi
    omega
  · intro p hp hlo hhi
    rw [mem_Ioo]
    have hlo' : x ^ 2 ≤ p := by
      have : (2 * x) ^ 2 = 4 * x ^ 2 := by ring
      omega
    have hhi' : p ≤ x * (x + 1) := by
      have : (2 * x + 1) ^ 2 = 4 * (x * (x + 1)) + 1 := by ring
      omega
    have hne1 : p ≠ x ^ 2 := by
      rintro rfl
      rcases Nat.Prime.eq_one_or_self_of_dvd hp x ⟨x, by ring⟩ with h | h <;> nlinarith
    have hne2 : p ≠ x * (x + 1) := by
      rintro rfl
      rcases Nat.Prime.eq_one_or_self_of_dvd hp x ⟨x + 1, rfl⟩ with h | h
      · omega
      · nlinarith
    omega
