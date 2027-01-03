import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R2

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2_H1_R2

def H1 : Prop :=
  ∀ y : ℕ, ∃ p : ℕ, p.Prime ∧ (y + 2) ^ 2 ≤ p ∧ p ≤ (y + 2) * (y + 3)

def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ y : ℕ, x = y + 2 ∧ x + 1 = y + 3

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2.H1 := by
  intro h1 h2 x hx
  obtain ⟨y, hxEq, hx1Eq⟩ := h2 x hx
  rw [hx1Eq, hxEq]
  exact h1 y

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2_H1_R2
