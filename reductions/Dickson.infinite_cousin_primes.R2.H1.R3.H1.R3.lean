import OMAReductions.R_Dickson_infinite_cousin_primes_R2_H1_R3

namespace OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3_H1_R3

def H1 : Prop :=
  Set.Infinite {k : ℕ | (6 * k + 1).Prime ∧ (6 * k + 5).Prime ∧ (6 * k + 7).Prime}

def H2 : Prop :=
  ∀ S : Set ℕ, S.Infinite → ((fun k : ℕ => 6 * k + 1) '' S).Infinite

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3.H1 := by
  intro h1 h2
  apply (h2 _ h1).mono
  rintro _ ⟨k, ⟨hp1, hp5, hp7⟩, rfl⟩
  exact ⟨hp1, by simpa only [show 6 * k + 1 + 4 = 6 * k + 5 by omega] using hp5,
    by simpa only [show 6 * k + 1 + 6 = 6 * k + 7 by omega] using hp7⟩

end OMA.R_Dickson_infinite_cousin_primes_R2_H1_R3_H1_R3
