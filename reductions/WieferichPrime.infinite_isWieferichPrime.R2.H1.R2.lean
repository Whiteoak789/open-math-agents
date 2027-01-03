import OMAReductions.R_WieferichPrime_infinite_isWieferichPrime_R2

namespace OMA.R_WieferichPrime_infinite_isWieferichPrime_R2_H1_R2

def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, 2 ^ N < p ∧ IsWieferichPrime p

def H2 : Prop :=
  ∀ N p : ℕ, 2 ^ N < p → N < p

theorem main : H1 → H2 → OMA.R_WieferichPrime_infinite_isWieferichPrime_R2.H1 := by
  intro h1 h2 N
  obtain ⟨p, hgt, hp⟩ := h1 N
  exact ⟨p, h2 N p hgt, hp⟩

end OMA.R_WieferichPrime_infinite_isWieferichPrime_R2_H1_R2
