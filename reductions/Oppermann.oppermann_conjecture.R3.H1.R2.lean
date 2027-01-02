import OMAReductions.R_Oppermann_oppermann_conjecture_R3

namespace OMA.R_Oppermann_oppermann_conjecture_R3_H1_R2

def H1 : Prop :=
  ∀ k : ℕ, ∃ p : ℕ, p.Prime ∧ (k + 3) ^ 2 - 1 < 4 * p ∧ 4 * p < (k + 4) ^ 2

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ k : ℕ, m = k + 3 ∧ m + 1 = k + 4

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_R3.H1 := by
  intro h1 h2 m hm
  obtain ⟨k, hmEq, hm1Eq⟩ := h2 m hm
  rw [hm1Eq, hmEq]
  exact h1 k

end OMA.R_Oppermann_oppermann_conjecture_R3_H1_R2
