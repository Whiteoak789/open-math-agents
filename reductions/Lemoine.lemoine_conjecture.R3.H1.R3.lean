import OMAReductions.R_Lemoine_lemoine_conjecture_R3

namespace OMA.R_Lemoine_lemoine_conjecture_R3_H1_R3

open Lemoine

def H1 : Prop :=
  ∀ n : ℕ, 10 < n → Odd n → ∃ p q : ℕ, OddPrime p ∧ OddPrime q ∧ p + 2 * q = n

def H2 : Prop :=
  (∃ p q : ℕ, OddPrime p ∧ OddPrime q ∧ p + 2 * q = 9) ∧
  (∀ n : ℕ, 8 < n → Odd n → n = 9 ∨ 10 < n)

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R3.H1 := by
  rintro h1 ⟨h9, hsplit⟩ n hn hodd
  rcases hsplit n hn hodd with rfl | h10
  · exact h9
  · exact h1 n h10 hodd

end OMA.R_Lemoine_lemoine_conjecture_R3_H1_R3
