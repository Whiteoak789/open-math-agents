import OMAReductions.R_Dickson_infinite_cousin_primes_R2_H1_R1

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R1_H1_R2

def H1 : Prop :=
  ∃ f : ℕ → ℕ, (∀ k : ℕ, f k + 2 ≤ f (k + 1)) ∧ ∀ k : ℕ, (f k).Prime ∧ (f k + 4).Prime ∧ (f k + 6).Prime

def H2 : Prop :=
  ∀ f : ℕ → ℕ, (∀ k : ℕ, f k + 2 ≤ f (k + 1)) → StrictMono f

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2_H1_R1.H1 := by
  rintro ⟨f, hf, hprop⟩ h2
  exact ⟨f, h2 f hf, hprop⟩

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R1_H1_R2
