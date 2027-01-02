import OMAReductions.R_Hall_hall_conjecture_R3

namespace OMA.R_Hall_hall_conjecture_R3_H1_R3

def H1 : Prop :=
  ∃ k : ℕ, ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
    ((2 ^ k : ℕ) : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x|

def H2 : Prop :=
  ∀ k : ℕ, 0 < 2 ^ k

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R3.H1 := by
  rintro ⟨k, hk⟩ h2
  exact ⟨2 ^ k, h2 k, hk⟩

end OMA.R_Hall_hall_conjecture_R3_H1_R3
