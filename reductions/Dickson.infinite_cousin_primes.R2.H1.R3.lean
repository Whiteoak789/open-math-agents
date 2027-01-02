import OMAReductions.R_Dickson_infinite_cousin_primes_R2

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3

def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime}

def H2 : Prop :=
  ∀ S : Set ℕ, S.Infinite → ∀ N : ℕ, ∃ p ∈ S, N < p

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2.H1 := by
  intro h1 h2 N
  obtain ⟨p, ⟨hp, hp4, hp6⟩, hgt⟩ := h2 _ h1 N
  exact ⟨p, hgt, hp, hp4, hp6⟩

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3
