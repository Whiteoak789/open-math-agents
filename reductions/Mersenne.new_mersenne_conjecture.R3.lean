import FormalConjectures.Wikipedia.Mersenne
import Mathlib

-- Reduction Mersenne.new_mersenne_conjecture.R3 of Mersenne.new_mersenne_conjecture
-- Credit: @Zauberio

/-!
# Prime-Exponent `p ≥ 5` Reduction Plus Verified Base Case `p = 3` for the New Mersenne Conjecture
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_R3

open Mersenne

/-- New Mersenne conjecture restricted to primes `p ≥ 5`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → NewMersenneConjectureStatement p

/-- Explicit verification of `NewMersenneConjectureStatement 3` and odd-prime case split `p = 3 ∨ 5 ≤ p`. -/
def H2 : Prop :=
  NewMersenneConjectureStatement 3 ∧
    ∀ p : ℕ, p.Prime → Odd p → p = 3 ∨ 5 ≤ p

theorem main : H1 → H2 → type_of% @Mersenne.new_mersenne_conjecture := by
  rintro h1 ⟨h3, hsplit⟩
  refine new_mersenne_conjecture_of_prime fun p hp hodd => ?_
  rcases hsplit p hp hodd with rfl | h5
  · exact h3
  · exact h1 p hp h5

end OMA.R_Mersenne_new_mersenne_conjecture_R3
