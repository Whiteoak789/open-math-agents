import OMAReductions.R_Hall_hall_conjecture_R2

namespace OMA.R_Hall_hall_conjecture_R2_H1_R2

open Hall Real

def H1 : Prop :=
  ∃ k : ℕ, ∀ (x : ℤ) (y : ℕ), (y : ℤ) ^ 2 ≠ x ^ 3 →
    ((|(y : ℤ) ^ 2 - x ^ 3| : ℤ) : ℝ) > (1 / ((k : ℝ) + 1)) * Real.sqrt (|(x : ℝ)|)

def H2 : Prop :=
  ∀ y : ℤ, ∃ n : ℕ, (n : ℤ) ^ 2 = y ^ 2

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R2.H1 := by
  rintro ⟨k, hk⟩ h2
  refine ⟨k, fun x y hne => ?_⟩
  obtain ⟨n, hn⟩ := h2 y
  rw [← hn] at hne ⊢
  exact hk x n hne

end OMA.R_Hall_hall_conjecture_R2_H1_R2
