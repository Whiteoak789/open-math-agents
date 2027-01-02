import OMAReductions.R_Dickson_infinite_cousin_primes_R2

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R1

def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, (f k).Prime ∧ (f k + 4).Prime ∧ (f k + 6).Prime

def H2 : Prop :=
  ∀ f : ℕ → ℕ, StrictMono f → ∀ N : ℕ, N < f (N + 1)

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2.H1 := by
  rintro ⟨f, hf, hprop⟩ h2 N
  obtain ⟨hp, hp4, hp6⟩ := hprop (N + 1)
  exact ⟨f (N + 1), h2 f hf N, hp, hp4, hp6⟩

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R1
