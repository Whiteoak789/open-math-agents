import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R2

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2_H1_R3

def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1)

def H2 : Prop :=
  ∀ a b c : ℕ, a < b → b < c → a ≤ b ∧ b ≤ c

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2.H1 := by
  intro h1 h2 x hx
  obtain ⟨p, hp, hlo, hhi⟩ := h1 x hx
  obtain ⟨hl, hr⟩ := h2 _ _ _ hlo hhi
  exact ⟨p, hp, hl, hr⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R2_H1_R3
