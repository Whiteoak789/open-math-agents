import OMAReductions.R_Dickson_infinite_cousin_primes_R3_H1_R1

namespace OMA.R_Dickson_infinite_cousin_primes_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, 2 * N < p ∧ p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime

def H2 : Prop :=
  ∀ N p : ℕ, 2 * N < p → N < p

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R3_H1_R1.H1 := by
  intro h1 h2 N
  obtain ⟨p, hgt, hp, hp2, hp6⟩ := h1 N
  exact ⟨p, h2 N p hgt, hp, hp2, hp6⟩

end OMA.R_Dickson_infinite_cousin_primes_R3_H1_R1_H1_R1
