import OMAReductions.R_WieferichPrime_infinite_isWieferichPrime_R3

namespace OMA.R_WieferichPrime_infinite_isWieferichPrime_R3_H1_R3

def H1 : Prop :=
  ∃ f : ℕ → ℕ, (∀ k : ℕ, 2 * f k < f (k + 1)) ∧ ∀ k : ℕ, IsWieferichPrime (f k)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, (∀ k : ℕ, 2 * f k < f (k + 1)) → StrictMono f

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrime_R3.H1 := by
  rintro ⟨f, hf, hp⟩ h2
  exact ⟨f, h2 f hf, hp⟩

end OMA.R_WieferichPrime_infinite_isWieferichPrime_R3_H1_R3
