-- corrects: mse-3563821
import Mathlib

/-!
# Divisors of odd perfect numbers and cyclotomic coefficients

Source: https://math.stackexchange.com/questions/3563821

The post asks about 165 and the general obstruction from a non-flat
cyclotomic polynomial. The known exclusion of 105 is only background.
The two formulations agree at 165 because Φ₁₆₅ has a coefficient 2.
Here a divisor is positive, and coefficients are taken over the integers.
-/

namespace OMA.S_mse_3563821_c2

def oddPerfect (n : ℕ) : Prop :=
  Odd n ∧ (∑ d ∈ n.divisors, d) = 2 * n

def nonflat (m : ℕ) : Prop :=
  ∃ j : ℕ, 1 < |(Polynomial.cyclotomic m ℤ).coeff j|

theorem main :
    ∀ n : ℕ, oddPerfect n →
      (¬ 165 ∣ n) ∧ ∀ m : ℕ, Odd m → nonflat m → ¬ m ∣ n := by sorry

end OMA.S_mse_3563821_c2
