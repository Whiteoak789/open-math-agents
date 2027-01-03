-- corrects: mse-123994
import Mathlib

/-!
# Primitive signed solutions of xᵖ + 2yᵖ = z²

Source: https://math.stackexchange.com/questions/123994

The source asks for the complete list for every prime p ≥ 7. The family
in the posted answer has a common factor of seven. The previous edition
checked that family and one example. Here the proposed complete list is
(−1,1,1) and (−1,1,−1). This is a proposed answer to the classification
question, not a list claimed by the author. All three variables are signed.

A search with |x|, |y| ≤ 400 for each prime from 7 to 31 returned just
these two primitive solutions. There is no search bound in the statement.
See also Ivorra's problem 16 in https://pub.math.leidenuniv.nl/~evertsejh/07-workshop-problems.pdf
-/

namespace OMA.S_mse_123994_c2

def solution (p : ℕ) (x y z : ℤ) : Prop :=
  x * y * z ≠ 0 ∧ Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 ∧
    x ^ p + 2 * y ^ p = z ^ 2

theorem main :
    ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ x y z : ℤ,
      solution p x y z ↔ x = -1 ∧ y = 1 ∧ (z = 1 ∨ z = -1) := by sorry

end OMA.S_mse_123994_c2
