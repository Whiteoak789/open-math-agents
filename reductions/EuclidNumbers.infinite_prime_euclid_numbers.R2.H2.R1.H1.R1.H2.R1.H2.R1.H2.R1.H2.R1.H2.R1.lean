import OMAReductions.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step EuclidNumbers.infinite_prime_euclid_numbers.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset EuclidNumbers
open OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (t : ℕ), t % 2 = 0 → t % 2 ≠ 0 → t % 2 ≠ 0 → 8 < t → ∃ N : ℕ, t ≤
    ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (t : ℕ), t % 2 ≠ 0 → t % 2 ≠ 0 → t % 2 ≠ 0 → 8 < t → ∃ N : ℕ, t ≤
    ((range N).filter fun n => Euclid n < (Euclid n).minFac ^ 3).card

theorem main : H1 → H2 →
    OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t
  by_cases hc : t % 2 = 0
  · exact @h1 t hc
  · exact @h2 t hc

end OMA.R_EuclidNumbers_infinite_prime_euclid_numbers_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
