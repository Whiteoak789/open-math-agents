import OMAReductions.R_FactorialPrime_infinitely_many_factorial_primes_R3
import Mathlib

-- Credit: @Zauberio

/- A set that contains a strictly increasing sequence of natural numbers is infinite. -/

theorem OMA.solution :
    OMA.R_FactorialPrime_infinitely_many_factorial_primes_R3.H2 := by
  intro S hS
  rcases hS with ⟨f, hf, hmem⟩
  refine Set.infinite_of_forall_exists_gt ?_
  intro n
  refine ⟨f (n + 1), hmem (n + 1), ?_⟩
  have hle : n ≤ f n := hf.id_le n
  have hlt : f n < f (n + 1) := hf (Nat.lt_succ_self n)
  omega
