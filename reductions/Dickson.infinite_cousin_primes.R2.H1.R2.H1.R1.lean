import OMAReductions.R_Dickson_infinite_cousin_primes_R2_H1_R2

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R2_H1_R1

def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, 2 * N < k ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime ∧ (6 * k + 7).Prime

def H2 : Prop :=
  ∀ N k : ℕ, 2 * N < k → N < k

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2_H1_R2.H1 := by
  intro h1 h2 N
  obtain ⟨k, hk, hp1, hp5, hp7⟩ := h1 N
  exact ⟨k, h2 N k hk, hp1, hp5, hp7⟩

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R2_H1_R1
