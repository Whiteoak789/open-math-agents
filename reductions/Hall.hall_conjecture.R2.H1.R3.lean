import OMAReductions.R_Hall_hall_conjecture_R2

namespace OMA.R_Hall_hall_conjecture_R2_H1_R3

open Hall Real

def H1 : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
    ((k : ℤ) + 1) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x|

def H2 : Prop :=
  ∀ (k : ℕ) (x y : ℤ),
    ((k : ℤ) + 1) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x| →
    ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) > (1 / ((k : ℝ) + 1)) * Real.sqrt (|(x : ℝ)|)

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R2.H1 := by
  rintro ⟨k, hk⟩ h2
  exact ⟨k, fun x y hne => h2 k x y (hk x y hne)⟩

end OMA.R_Hall_hall_conjecture_R2_H1_R3
