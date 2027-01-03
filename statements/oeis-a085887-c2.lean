-- corrects: oeis-a085887
import Mathlib

/-!
# A085887 — A divisor-count bound at even arguments

Source: https://oeis.org/A085887

The minimum is taken over positive summands. A prime pair supplies an
upper bound of four. Equality fails when n−1 is prime, since 1+(n−1)
then costs three. This is the upper-bound reading of the Goldbach comment.
Direct minimization agrees with all 105 listed terms from n = 2,
starting 2, 3, 3, 4, 3, 4, 3, 4, 4, 5.
-/

namespace OMA.S_oeis_a085887_c2

def cost (r s : ℕ) : ℕ := r.divisors.card + s.divisors.card

/-- A minimum at most four, expressed by a witnessing decomposition. -/
theorem main :
    ∀ n : ℕ, 4 < n → Even n →
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r + s = n ∧ cost r s ≤ 4 := by sorry

end OMA.S_oeis_a085887_c2
