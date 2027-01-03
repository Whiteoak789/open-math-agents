import OMAReductions.R_SmithNumber_infinite_smith_brothers_R2

namespace OMA.R_SmithNumber_infinite_smith_brothers_R2_H1_R2

open SmithNumber

def H1 : Prop :=
  Set.Infinite {n : ℕ | IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1)}

def H2 : Prop :=
  ∀ S : Set ℕ, S.Infinite → ∀ N : ℕ, ∃ n ∈ S, N < n

theorem main : H1 → H2 → OMA.R_SmithNumber_infinite_smith_brothers_R2.H1 := by
  intro h1 h2 N
  obtain ⟨n, ⟨hn1, hn2⟩, hgt⟩ := h2 _ h1 N
  exact ⟨n, hgt, hn1, hn2⟩

end OMA.R_SmithNumber_infinite_smith_brothers_R2_H1_R2
