import OMAReductions.R_Dickson_infinite_safe_primes_R3

namespace OMA.R_Dickson_infinite_safe_primes_R3_H1_R3

def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N < k ∧
    (6 * k + 5).Prime ∧ (12 * k + 11).Prime ∧ (24 * k + 23).Prime ∧ (48 * k + 47).Prime

def H2 : Prop :=
  ∀ N k : ℕ, N < k →
    N < 6 * k + 5 ∧ 2 * (6 * k + 5) + 1 = 12 * k + 11 ∧
    4 * (6 * k + 5) + 3 = 24 * k + 23 ∧ 8 * (6 * k + 5) + 7 = 48 * k + 47

theorem main : H1 → H2 → OMA.R_Dickson_infinite_safe_primes_R3.H1 := by
  intro h1 h2 N
  obtain ⟨k, hk, hp1, hp2, hp3, hp4⟩ := h1 N
  obtain ⟨hgt, e2, e3, e4⟩ := h2 N k hk
  exact ⟨6 * k + 5, hgt, hp1, by rwa [e2], by rwa [e3], by rwa [e4]⟩

end OMA.R_Dickson_infinite_safe_primes_R3_H1_R3
