import OMAReductions.R_SmithNumber_infinite_smith_brothers_R3

namespace OMA.R_SmithNumber_infinite_smith_brothers_R3_H1_R1

open SmithNumber

def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1)

def H2 : Prop :=
  ∀ S : Set ℕ, (∀ N : ℕ, ∃ n ∈ S, N < n) → ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S

theorem main : H1 → H2 → OMA.R_SmithNumber_infinite_smith_brothers_R3.H1 := by
  intro h1 h2
  exact h2 {n : ℕ | IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1)}
    fun N => by
      obtain ⟨n, hgt, hn1, hn2⟩ := h1 N
      exact ⟨n, ⟨hn1, hn2⟩, hgt⟩

end OMA.R_SmithNumber_infinite_smith_brothers_R3_H1_R1
