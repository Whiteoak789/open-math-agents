import OMAReductions.R_Dickson_infinite_cousin_primes_R2

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R2

def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N < k ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime ∧ (6 * k + 7).Prime

def H2 : Prop :=
  ∀ N k : ℕ, N < k → N < 6 * k + 1 ∧ 6 * k + 1 + 4 = 6 * k + 5 ∧ 6 * k + 1 + 6 = 6 * k + 7

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2.H1 := by
  intro h1 h2 N
  obtain ⟨k, hk, hp1, hp5, hp7⟩ := h1 N
  obtain ⟨hgt, heq4, heq6⟩ := h2 N k hk
  exact ⟨6 * k + 1, hgt, hp1, by rwa [heq4], by rwa [heq6]⟩

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R2
