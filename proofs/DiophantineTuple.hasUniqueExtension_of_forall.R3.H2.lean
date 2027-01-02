import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R3
import Mathlib

-- Step DiophantineTuple.hasUniqueExtension_of_forall.R3.H2
-- Credit: @Zauberio

/-! Unpacking `Finset.card = 3` and `IsIntegralDiophantineTuple` into explicit pairwise conditions. -/

open DiophantineTuple

theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R3.H2 := by
  intro a b c hcard hdt
  have ha0 : 0 < a := Nat.pos_of_ne_zero (hdt.1 a (by simp))
  have hb0 : 0 < b := Nat.pos_of_ne_zero (hdt.1 b (by simp))
  have hc0 : 0 < c := Nat.pos_of_ne_zero (hdt.1 c (by simp))
  have hab : a ≠ b := by
    rintro rfl
    have : ({a, a, c} : Finset ℕ) = {a, c} := by ext x; simp
    rw [this] at hcard; have := Finset.card_le_two (a := a) (b := c); omega
  have hbc : b ≠ c := by
    rintro rfl
    have : ({a, b, b} : Finset ℕ) = {a, b} := by ext x; simp
    rw [this] at hcard; have := Finset.card_le_two (a := a) (b := b); omega
  have hac : a ≠ c := by
    rintro rfl
    have : ({a, b, a} : Finset ℕ) = {a, b} := by ext x; simp; tauto
    rw [this] at hcard; have := Finset.card_le_two (a := a) (b := b); omega
  exact ⟨ha0, hb0, hc0, hab, hbc, hac,
    hdt.2 a (by simp) b (by simp) hab,
    hdt.2 a (by simp) c (by simp) hac,
    hdt.2 b (by simp) c (by simp) hbc⟩
