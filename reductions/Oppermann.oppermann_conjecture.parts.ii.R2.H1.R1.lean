import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R2

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2_H1_R1

def H1 : Prop :=
  ∀ x : ℕ, 3 ≤ x → ∃ p : ℕ, p.Prime ∧ x ^ 2 ≤ p ∧ p ≤ x * (x + 1)

def H2 : Prop :=
  (∃ p : ℕ, p.Prime ∧ 2 ^ 2 ≤ p ∧ p ≤ 2 * (2 + 1)) ∧
  (∀ x : ℕ, 2 ≤ x → x = 2 ∨ 3 ≤ x)

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2.H1 := by
  rintro h1 ⟨h2case, hsplit⟩ x hx
  rcases hsplit x hx with rfl | h3
  · exact h2case
  · exact h1 x h3

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2_H1_R1
