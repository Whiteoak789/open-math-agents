import OMAReductions.R_Dickson_infinite_cousin_primes_R2_H1_R3

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 4).Prime ∧ (p + 6).Prime

def H2 : Prop :=
  ∀ S : Set ℕ, (∀ N : ℕ, ∃ p ∈ S, N < p) → S.Infinite

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3.H1 := by
  intro h1 h2
  refine h2 _ fun N => ?_
  obtain ⟨p, hgt, hp, hp4, hp6⟩ := h1 N
  exact ⟨p, ⟨hp, hp4, hp6⟩, hgt⟩

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3_H1_R1
