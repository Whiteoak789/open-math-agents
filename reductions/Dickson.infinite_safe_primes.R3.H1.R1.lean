import OMAReductions.R_Dickson_infinite_safe_primes_R3

namespace OMA.R_Dickson_infinite_safe_primes_R3_H1_R1

def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ,
    (f k).Prime ∧ (2 * f k + 1).Prime ∧ (4 * f k + 3).Prime ∧ (8 * f k + 7).Prime

def H2 : Prop :=
  ∀ f : ℕ → ℕ, StrictMono f → ∀ N : ℕ, N < f (N + 1)

theorem main : H1 → H2 → OMA.R_Dickson_infinite_safe_primes_R3.H1 := by
  rintro ⟨f, hf, hprop⟩ h2 N
  obtain ⟨h1, h2', h3, h4⟩ := hprop (N + 1)
  exact ⟨f (N + 1), h2 f hf N, h1, h2', h3, h4⟩

end OMA.R_Dickson_infinite_safe_primes_R3_H1_R1
