import OMAReductions.R_Dickson_infinite_cousin_primes_R3

namespace OMA.R_Dickson_infinite_cousin_primes_R3_H1_R3

def H1 : Prop :=
  Set.Infinite {k : ℕ | (6 * k + 5).Prime ∧ (6 * k + 7).Prime ∧ (6 * k + 11).Prime}

def H2 : Prop :=
  ∀ S : Set ℕ, S.Infinite → ((fun k : ℕ => 6 * k + 5) '' S).Infinite

theorem main : H1 → H2 → OMA.R_Dickson_infinite_cousin_primes_R3.H1 := by
  intro h1 h2
  apply (h2 _ h1).mono
  rintro _ ⟨k, ⟨hp5, hp7, hp11⟩, rfl⟩
  exact ⟨hp5, by simpa only [show 6 * k + 5 + 2 = 6 * k + 7 by omega] using hp7,
    by simpa only [show 6 * k + 5 + 6 = 6 * k + 11 by omega] using hp11⟩

end OMA.R_Dickson_infinite_cousin_primes_R3_H1_R3
