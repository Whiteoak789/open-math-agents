import OMAReductions.R_Dickson_infinite_safe_primes_R3

namespace OMA.R_Dickson_infinite_safe_primes_R3_H1_R2

def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (2 * p + 1).Prime ∧ (4 * p + 3).Prime ∧ (8 * p + 7).Prime}

def H2 : Prop :=
  ∀ S : Set ℕ, S.Infinite → ∀ N : ℕ, ∃ p ∈ S, N < p

theorem main : H1 → H2 → OMA.R_Dickson_infinite_safe_primes_R3.H1 := by
  intro h1 h2 N
  obtain ⟨p, ⟨hp1, hp2, hp3, hp4⟩, hgt⟩ := h2 _ h1 N
  exact ⟨p, hgt, hp1, hp2, hp3, hp4⟩

end OMA.R_Dickson_infinite_safe_primes_R3_H1_R2
