-- corrects: oeis-a080693
import Mathlib

/-!
# A080693 — Coverage by a product of three primes plus a semiprime

Source: https://oeis.org/A080693

The printed threshold 26 fails even in the listed data, which omit 68.
Enumerating both summand sets independently and adding them reproduces
all 69 entries through 86, beginning 12, 14, 16, 17, 18, 21, 22, 23.
The only gaps in [26,200000] are 68 and 116. The correction uses 117
as the proposed start of the unbroken tail, as suggested in the review.
The four primes may coincide.
-/

namespace OMA.S_oeis_a080693_c2

def represented (n : ℕ) : Prop :=
  ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ n = p ^ 2 * q + r * s

theorem main : ∀ n : ℕ, 117 ≤ n → represented n := by sorry

end OMA.S_oeis_a080693_c2
