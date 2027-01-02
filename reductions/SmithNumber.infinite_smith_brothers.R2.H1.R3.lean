import OMAReductions.R_SmithNumber_infinite_smith_brothers_R2

namespace OMA.R_SmithNumber_infinite_smith_brothers_R2_H1_R3

open SmithNumber

def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, 2 ^ k < n ∧ IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1)

def H2 : Prop :=
  ∀ N : ℕ, N ≤ 2 ^ N

theorem main : H1 → H2 → OMA.R_SmithNumber_infinite_smith_brothers_R2.H1 := by
  intro h1 h2 N
  obtain ⟨n, hgt, hn1, hn2⟩ := h1 N
  exact ⟨n, lt_of_le_of_lt (h2 N) hgt, hn1, hn2⟩

end OMA.R_SmithNumber_infinite_smith_brothers_R2_H1_R3
