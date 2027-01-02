import FormalConjectures.Wikipedia.WieferichPrime
import Mathlib

-- Reduction WieferichPrime.infinite_isWieferichPrime.R2 of WieferichPrime.infinite_isWieferichPrime
-- Credit: @Zauberio

/-!
# Unbounded-Witness Formulation of Infinitely Many Wieferich Primes
-/

namespace OMA.R_WieferichPrime_infinite_isWieferichPrime_R2

/-- Above every threshold `N`, there exists a Wieferich prime `p > N`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ IsWieferichPrime p

/-- Every unbounded subset of `ℕ` is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∀ N : ℕ, ∃ p ∈ S, N < p) → S.Infinite

theorem main : H1 → H2 → type_of% @WieferichPrime.infinite_isWieferichPrime := by
  intro h1 h2
  refine h2 _ fun N => ?_
  obtain ⟨p, hgt, hp⟩ := h1 N
  exact ⟨p, hp, hgt⟩

end OMA.R_WieferichPrime_infinite_isWieferichPrime_R2
