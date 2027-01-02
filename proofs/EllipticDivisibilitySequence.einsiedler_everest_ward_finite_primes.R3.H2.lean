import OMAReductions.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R3
import Mathlib

/-
Credit: @Zauberio
A subset of the naturals that misses every integer past a fixed threshold is contained in a finite initial segment.
-/

theorem OMA.solution :
    OMA.R_EllipticDivisibilitySequence_einsiedler_everest_ward_finite_primes_R3.H2 := by
  intro S ⟨N, hN⟩
  refine (Set.finite_Iic N).subset ?_
  intro n hn
  by_contra hgt
  exact hN n (lt_of_not_ge hgt) hn
