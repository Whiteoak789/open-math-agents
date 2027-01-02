import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R3

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R3_H1_R1

def H1 : Prop :=
  ∀ x : ℕ, 3 ≤ x → ∃ k : ℕ, 1 ≤ k ∧ k < x ∧ (x * (x - 1) + k).Prime

def H2 : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ k < 2 ∧ (2 * (2 - 1) + k).Prime) ∧
  (∀ x : ℕ, 2 ≤ x → x = 2 ∨ 3 ≤ x)

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R3.H1 := by
  rintro h1 ⟨h2case, hsplit⟩ x hx
  rcases hsplit x hx with rfl | h3
  · exact h2case
  · exact h1 x h3

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R3_H1_R1
