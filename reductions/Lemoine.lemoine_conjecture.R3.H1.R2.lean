import OMAReductions.R_Lemoine_lemoine_conjecture_R3

namespace OMA.R_Lemoine_lemoine_conjecture_R3_H1_R2

open Lemoine

def H1 : Prop :=
  ∀ n : ℕ, 8 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ 3 ≤ q ∧ p + 2 * q = n

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → OddPrime p

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R3.H1 := by
  intro h1 h2 n hn hodd
  obtain ⟨p, q, hp, hq, hp3, hq3, heq⟩ := h1 n hn hodd
  exact ⟨p, q, h2 p hp hp3, h2 q hq hq3, heq⟩

end OMA.R_Lemoine_lemoine_conjecture_R3_H1_R2
