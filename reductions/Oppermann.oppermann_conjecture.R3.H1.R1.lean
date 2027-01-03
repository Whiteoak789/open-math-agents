import OMAReductions.R_Oppermann_oppermann_conjecture_R3

namespace OMA.R_Oppermann_oppermann_conjecture_R3_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ p : ℕ, p.Prime ∧ m ^ 2 - 1 < 4 * p ∧ 4 * p < (m + 1) ^ 2

def H2 : Prop :=
  (∃ p : ℕ, p.Prime ∧ 3 ^ 2 - 1 < 4 * p ∧ 4 * p < (3 + 1) ^ 2) ∧
  (∀ m : ℕ, 3 ≤ m → m = 3 ∨ 4 ≤ m)

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_R3.H1 := by
  rintro h1 ⟨h3, hsplit⟩ m hm
  rcases hsplit m hm with rfl | h4
  · exact h3
  · exact h1 m h4

end OMA.R_Oppermann_oppermann_conjecture_R3_H1_R1
