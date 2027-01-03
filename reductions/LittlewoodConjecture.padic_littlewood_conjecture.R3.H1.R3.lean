import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R3

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3_H1_R3

open LittlewoodConjecture

def H1 : Prop :=
  ∀ (α : ℝ) (p : ℕ), p.Prime → ∀ ε > (0 : ℝ), ∀ N : ℕ,
    ∃ n : ℕ, N < n ∧ (n : ℝ) * padicNorm p n * distToNearestInt (n * α) < ε

def H2 : Prop :=
  ∀ N n : ℕ, N < n → N ≤ n

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3.H1 := by
  intro h1 h2 α p hp ε hε N
  obtain ⟨n, hgt, hbound⟩ := h1 α p hp ε hε N
  exact ⟨n, h2 N n hgt, hbound⟩

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3_H1_R3
