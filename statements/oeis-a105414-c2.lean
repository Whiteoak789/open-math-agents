-- corrects: oeis-a105414
import Mathlib

/-!
# A105414: infinitely many primes p(k) with p(k) - 2 and p(k+m) - 2 both prime, for every m > 1

Source: https://oeis.org/A105414 (Cino Hilliard, 2005), comment: "Conjecture: There are infinitely many
primes p(k) such that p(k)-2 and p(k+m)-2 are both primes for all m > 1."

**What was wrong.** The first edition replaced p(k) - 2 by p(k) + 2. The source means the minus sign: its
example has p(8) - 2 = 17 and p(8+6) - 2 = 41. With the plus sign the claim is false for m = 2.

**What changed.** The minus sign is back.

Notes.
* p(k) is the k-th prime, with p(1) = 2. Here `Nat.nth Nat.Prime i` counts from 0, so it is p(i + 1).
  The shift by m is the same in both countings.
* "for all m > 1" is read as: for each m > 1 there are infinitely many such primes. The sequence lists the
  numbers p(k) - 2 for m = 6: 17, 71, 149, 191, 431, ...
* Subtraction is in ℕ. For the prime 2 it gives 0, which is not prime.
-/

namespace OMA.S_oeis_a105414_c2

/-- For each `m > 1`, infinitely many `k` have `p(k) - 2` and `p(k + m) - 2` both prime. -/
theorem main :
    ∀ m : ℕ, 1 < m →
      {i : ℕ | (Nat.nth Nat.Prime i - 2).Prime ∧
        (Nat.nth Nat.Prime (i + m) - 2).Prime}.Infinite := by sorry

end OMA.S_oeis_a105414_c2
