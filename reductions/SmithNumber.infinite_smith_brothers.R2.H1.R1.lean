import OMAReductions.R_SmithNumber_infinite_smith_brothers_R2

namespace OMA.R_SmithNumber_infinite_smith_brothers_R2_H1_R1

open SmithNumber

def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, IsSmithNumber 10 (f k) ∧ IsSmithNumber 10 (f k + 1)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, StrictMono f → ∀ N : ℕ, N < f (N + 1)

theorem main : H1 → H2 → OMA.R_SmithNumber_infinite_smith_brothers_R2.H1 := by
  rintro ⟨f, hf, hprop⟩ h2 N
  obtain ⟨h1, h2'⟩ := hprop (N + 1)
  exact ⟨f (N + 1), h2 f hf N, h1, h2'⟩

end OMA.R_SmithNumber_infinite_smith_brothers_R2_H1_R1
