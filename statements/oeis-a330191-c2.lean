-- corrects: oeis-a330191
import Mathlib

/-!
# A330191 — Largest exceptional discriminant

Source: https://oeis.org/A330191

The source proposes 5868 as the last d with class-group exponent above
two and least split prime greater than √(d/4). Use primitive positive
definite reduced forms of discriminant −d, including nonfundamental
discriminants. In Gauss reduction the inverse has middle coefficient −b.
An ambiguous class has b = 0, |b| = a or a = c. Thus an element of order
greater than two is witnessed, up to inversion, by 0 < b < a < c.

For odd primes the Kronecker symbol is +1 exactly for a nonzero square.
At 2 use −d ≡ 1 mod 8. Testing all primes with 4p² ≤ d avoids taking the
minimum of an empty finite search. Enumerating reduced forms through d = 10000
recovers all 24 terms, starting 76, 108, 172, 252, 268 and ending 4075, 5868.
-/

namespace OMA.S_oeis_a330191_c2

def exponentAboveTwo (d : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < b ∧ b < a ∧ a < c ∧
    Nat.Coprime (Nat.gcd a b) c ∧ 4 * a * c = d + b ^ 2

def splits (d p : ℕ) : Prop :=
  if p = 2 then d % 8 = 7
  else ¬ p ∣ d ∧ IsSquare (-(d : ZMod p))

def exceptional (d : ℕ) : Prop :=
  0 < d ∧ (d % 4 = 0 ∨ d % 4 = 3) ∧ exponentAboveTwo d ∧
    ∀ p : ℕ, p.Prime → splits d p → d < 4 * p ^ 2

theorem main : IsGreatest {d : ℕ | exceptional d} 5868 := by sorry

end OMA.S_oeis_a330191_c2
