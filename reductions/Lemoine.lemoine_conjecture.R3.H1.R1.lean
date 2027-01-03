import OMAReductions.R_Lemoine_lemoine_conjecture_R3

namespace OMA.R_Lemoine_lemoine_conjecture_R3_H1_R1

open Lemoine

def H1 : Prop :=
  ∀ k : ℕ, ∃ p q : ℕ, OddPrime p ∧ OddPrime q ∧ p + 2 * q = 2 * k + 9

def H2 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → ∃ k : ℕ, n = 2 * k + 9

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R3.H1 := by
  intro h1 h2 n hn hodd
  obtain ⟨k, rfl⟩ := h2 n hn hodd
  exact h1 k

end OMA.R_Lemoine_lemoine_conjecture_R3_H1_R1
