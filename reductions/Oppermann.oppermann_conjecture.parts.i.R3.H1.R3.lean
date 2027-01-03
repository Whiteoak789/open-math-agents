import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R3

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R3_H1_R3

def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x * (x - 1) < p ∧ p < x ^ 2

def H2 : Prop :=
  ∀ x p : ℕ, 2 ≤ x → x * (x - 1) < p → p < x ^ 2 →
    ∃ k : ℕ, 1 ≤ k ∧ k < x ∧ x * (x - 1) + k = p

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R3.H1 := by
  intro h1 h2 x hx
  obtain ⟨p, hp, hlo, hhi⟩ := h1 x hx
  obtain ⟨k, hk1, hkx, heq⟩ := h2 x p hx hlo hhi
  exact ⟨k, hk1, hkx, by rwa [heq]⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R3_H1_R3
