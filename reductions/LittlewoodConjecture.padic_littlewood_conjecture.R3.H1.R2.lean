import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R3

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3_H1_R2

open LittlewoodConjecture

def H1 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime → ∀ k N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ (n : ℝ) * padicNorm p n * distToNearestInt (n * α) ≤ 1 / (2 : ℝ) ^ k

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ k < ε

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3.H1 := by
  intro h1 h2 α p hp ε hε N
  obtain ⟨k, hk⟩ := h2 ε hε
  obtain ⟨n, hnN, hbound⟩ := h1 α p hp k N
  exact ⟨n, hnN, lt_of_le_of_lt hbound hk⟩

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3_H1_R2
