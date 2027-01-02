import FormalConjectures.Wikipedia.EllipticDivisibilitySequence
import Mathlib

-- Reduction EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes.R3 of EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes
-- Credit: @Zauberio

/-!
# Effective Index-Threshold Formulation (`∃ N, ∀ n > N, ¬ |W n|.Prime`) of Einsiedler–Everest–Ward
-/

namespace OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R3

open EllipticDivisibilitySequence

/-- Every non-periodic nonsingular EDS has an index threshold `N` beyond which `|W n|` is never prime. -/
def H1 : Prop :=
  ∀ W : ℤ → ℤ, IsNonsingularEDS W → (∀ n : ℤ, n ≠ 0 → W n ≠ 0) →
    ∃ N : ℕ, ∀ n : ℕ, N < n → ¬ (W n).natAbs.Prime

/-- Any subset of `ℕ` excluded beyond a threshold `N` is finite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ N : ℕ, ∀ n : ℕ, N < n → n ∉ S) → S.Finite

theorem main : H1 → H2 → type_of% @EllipticDivisibilitySequence.einsiedler_everest_ward_finite_primes := by
  intro h1 h2 W hEDS hnz
  refine h2 _ ?_
  obtain ⟨N, hN⟩ := h1 W hEDS hnz
  exact ⟨N, fun n hn hmem => hN n hn hmem.2⟩

end OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R3
