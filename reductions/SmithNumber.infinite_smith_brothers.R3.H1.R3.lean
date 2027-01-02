import OMAReductions.R_SmithNumber_infinite_smith_brothers_R3

namespace OMA.R_SmithNumber_infinite_smith_brothers_R3_H1_R3

open SmithNumber

def H1 : Prop :=
  ∃ f : ℕ → ℕ, (∀ k : ℕ, f k < f (k + 1)) ∧
    ∀ k : ℕ, IsSmithNumber 10 (f k) ∧ IsSmithNumber 10 (f k + 1)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, (∀ k : ℕ, f k < f (k + 1)) → StrictMono f

theorem main : H1 → H2 → OMA.R_SmithNumber_infinite_smith_brothers_R3.H1 := by
  rintro ⟨f, hstep, hprop⟩ h2
  exact ⟨f, h2 f hstep, hprop⟩

end OMA.R_SmithNumber_infinite_smith_brothers_R3_H1_R3
