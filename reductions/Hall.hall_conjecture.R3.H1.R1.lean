import OMAReductions.R_Hall_hall_conjecture_R3

namespace OMA.R_Hall_hall_conjecture_R3_H1_R1

def H1 : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧ ∀ x y : ℤ, 1 ≤ x → y ^ 2 ≠ x ^ 3 →
    (M : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x|

def H2 : Prop :=
  ∀ (M : ℕ) (x y : ℤ), 2 ≤ M → x ≤ 0 → y ^ 2 ≠ x ^ 3 →
    (M : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x|

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R3.H1 := by
  rintro ⟨M, hM2, hpos⟩ h2
  refine ⟨M, by omega, fun x y hne => ?_⟩
  by_cases hx : 1 ≤ x
  · exact hpos x y hx hne
  · exact h2 M x y hM2 (by omega) hne

end OMA.R_Hall_hall_conjecture_R3_H1_R1
