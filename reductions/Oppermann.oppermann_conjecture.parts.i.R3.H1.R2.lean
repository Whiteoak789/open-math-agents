import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R3

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R3_H1_R2

def H1 : Prop :=
  ∀ y : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k < y + 2 ∧ ((y + 2) * (y + 1) + k).Prime

def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ y : ℕ, x = y + 2 ∧ x - 1 = y + 1

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R3.H1 := by
  intro h1 h2 x hx
  obtain ⟨y, hxEq, hx1Eq⟩ := h2 x hx
  rw [hx1Eq, hxEq]
  exact h1 y

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R3_H1_R2
