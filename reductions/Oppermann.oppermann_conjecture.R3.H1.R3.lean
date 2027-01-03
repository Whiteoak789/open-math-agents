import OMAReductions.R_Oppermann_oppermann_conjecture_R3

namespace OMA.R_Oppermann_oppermann_conjecture_R3_H1_R3

def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ p : ℕ, p.Prime ∧ m ^ 2 ≤ 4 * p ∧ 4 * p < (m + 1) ^ 2

def H2 : Prop :=
  ∀ m q : ℕ, 3 ≤ m → m ^ 2 ≤ q → m ^ 2 - 1 < q

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_R3.H1 := by
  intro h1 h2 m hm
  obtain ⟨p, hp, hlo, hhi⟩ := h1 m hm
  exact ⟨p, hp, h2 m (4 * p) hm hlo, hhi⟩

end OMA.R_Oppermann_oppermann_conjecture_R3_H1_R3
