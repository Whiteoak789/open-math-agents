import OMAReductions.R_Dickson_infinite_cousin_primes_R2_H1_R3

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3_H1_R2

def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (f k).Prime ∧ (f k + 4).Prime ∧ (f k + 6).Prime

def H2 : Prop :=
  ∀ f : ℕ → ℕ, StrictMono f → (Set.range f).Infinite

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3.H1 := by
  rintro ⟨f, hf, hprop⟩ h2
  apply (h2 f hf).mono
  rintro _ ⟨k, rfl⟩
  exact hprop k

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3_H1_R2
