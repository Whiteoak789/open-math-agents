-- corrects: oeis-a401236-c2
import Mathlib

/-!
# The terms of A401235 belong to A373846 (a form of Fortune's conjecture)

Source: https://oeis.org/A401236 ("These terms are by definition all in A373846, while those of
A401235 are there just by conjecture"), with https://oeis.org/A401235 ("Fortune's conjecture is
equal to the claim that all terms are in A373846").

**What was wrong.** The first edition stated the membership for A401236, which holds by definition.
The second one stated that a number is the weighted sum of its mixed-radix digits, an elementary
fact. Neither A401235 nor A373846 was in it.

**What changed.** The conjecture of the source is stated: every term of A401235 is in A373846.

Notes.
* The fortunate number A005235(n), n ≥ 1, is the least m > 1 such that P(n) + m is prime, where P(n)
  is the product of the first n primes.
* A276086 is the primorial base exp-function: if m = ∑ d_i P(i) with 0 ≤ d_i < p_(i+1), then its
  value at m is ∏ p_(i+1)^(d_i). The digits at the positions i ≥ m are 0.
* A276085, its inverse, is the additive function with value P(i) at the prime p_(i+1), and A373846
  is the set of the k ≥ 1 for which A276085(k) is prime.
* `primeAt i` is the prime p_(i+1), so that `primeAt 0 = 2`.
-/

namespace OMA.S_oeis_a401236_c3

/-- The primes, from `primeAt 0 = 2`. -/
noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- The product of the first `i` primes. -/
noncomputable def primorial (i : ℕ) : ℕ := ∏ j ∈ Finset.range i, primeAt j

/-- The fortunate numbers, A005235. -/
noncomputable def fortunate (n : ℕ) : ℕ := sInf {m : ℕ | 1 < m ∧ (primorial n + m).Prime}

/-- The digit of `m` at the position `i` in the primorial base. -/
noncomputable def digit (m i : ℕ) : ℕ := m / primorial i % primeAt i

/-- The primorial base exp-function, A276086. -/
noncomputable def primorialExp (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, primeAt i ^ digit m i

/-- The primorial base log-function, A276085. -/
noncomputable def primorialLog (k : ℕ) : ℕ :=
  (k.primeFactorsList.map fun p => primorial (Nat.count Nat.Prime p)).sum

/-- The set of the terms of A373846. -/
def A373846 : Set ℕ := {k : ℕ | 0 < k ∧ (primorialLog k).Prime}

/-- A401235, with offset 1. -/
noncomputable def A401235 (n : ℕ) : ℕ := primorialExp (fortunate n)

/-- Every term of A401235 is in A373846. -/
theorem main : ∀ n : ℕ, 1 ≤ n → A401235 n ∈ A373846 := by sorry

end OMA.S_oeis_a401236_c3
