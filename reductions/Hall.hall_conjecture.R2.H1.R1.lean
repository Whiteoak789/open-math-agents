import OMAReductions.R_Hall_hall_conjecture_R2

namespace OMA.R_Hall_hall_conjecture_R2_H1_R1

open Hall Real

def H1 : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ x y : ℤ, 1 ≤ x → y ^ 2 ≠ x ^ 3 →
    ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) > (1 / ((k : ℝ) + 1)) * Real.sqrt (|(x : ℝ)|)

def H2 : Prop :=
  ∀ (k : ℕ) (x y : ℤ), 1 ≤ k → x ≤ 0 → y ^ 2 ≠ x ^ 3 →
    ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) > (1 / ((k : ℝ) + 1)) * Real.sqrt (|(x : ℝ)|)

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R2.H1 := by
  rintro ⟨k, hk1, hpos⟩ h2
  refine ⟨k, fun x y hne => ?_⟩
  by_cases hx : 1 ≤ x
  · exact hpos x y hx hne
  · exact h2 k x y hk1 (by omega) hne

end OMA.R_Hall_hall_conjecture_R2_H1_R1
