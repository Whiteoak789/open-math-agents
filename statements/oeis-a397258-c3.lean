-- corrects: oeis-a397258-c2
import Mathlib

/-!
# Buss's conjecture: the sequence A067836 lists all primes and only primes

Source: https://oeis.org/A397258 (comments: "Buss's conjecture (cf. A067836)", "if B lists all and
only primes") and https://oeis.org/A067836 ("It is conjectured that every element is prime. Do all
primes occur in the sequence?").

**What was wrong.** The earlier editions assumed that Buss's sequence lists all the primes and only
primes, and asked for an easy consequence of it on the late birds. That assumption is the conjecture.

**What changed.** The conjecture itself is stated: a number is prime if and only if it occurs in
Buss's sequence.

Notes.
* B(1) = 2, and for n ≥ 2, B(n) = nextprime(f(n) + 1) - f(n), where f(n) = B(1) ⋯ B(n - 1) and
  nextprime(x) is the smallest prime greater than x. The first terms are 2, 3, 5, 7, 13, 11, 17, 19.
* `history j` is the list of the first j + 1 terms, the newest first. `B 0 = 0` is outside the
  sequence, which has offset 1.
* The terms are known to be distinct, so nothing is said about it.
-/

namespace OMA.S_oeis_a397258_c3

/-- The next term, from the product `r` of the terms before it: nextprime(r + 1) - r. -/
noncomputable def next (r : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ r + 1 < p} - r

/-- The first `j + 1` terms of Buss's sequence, the newest first. -/
noncomputable def history : ℕ → List ℕ
  | 0 => [2]
  | j + 1 => next (history j).prod :: history j

/-- Buss's sequence, A067836, with offset 1. -/
noncomputable def B : ℕ → ℕ
  | 0 => 0
  | j + 1 => (history j).headD 0

/-- Buss's conjecture: the sequence lists all primes and only primes. -/
theorem main : ∀ p : ℕ, p.Prime ↔ ∃ k : ℕ, 0 < k ∧ B k = p := by sorry

end OMA.S_oeis_a397258_c3
