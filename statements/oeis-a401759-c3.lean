-- corrects: oeis-a401759-c2
import Mathlib

/-!
# The mean number of trials before a Goldbach partition is c log x + O(1)

Source: https://oeis.org/A401759, comment: "Conjectural and empirical: the mean of a(n) over n <= x
appears to be c*log(x) + O(1) with c = A/C_2 = 0.56646..., where A is Artin's constant (A005596) and
C_2 is the twin prime constant (A005597). [...] Not proved."

**What was wrong.** The earlier editions stated that a(n) is defined for every n ≥ 2 if and only if
the Goldbach conjecture holds. The source calls this equivalence immediate, and it is not open.

**What changed.** The conjecture of the source on the mean of a(n) is stated.

Notes.
* a(n) is the number of primes p ≤ n, taken in decreasing order from the largest, that are tried up to
  and including the first one for which 2n - p is also prime. So it is the number of the primes p with
  P ≤ p ≤ n, where P is the largest prime ≤ n such that 2n - P is prime. For example a(8) = 2 and
  a(49) = 4. The offset is 2.
* If no such P exists, 2n would be a counterexample to the Goldbach conjecture and a(n) is not defined.
  The value 0 is used for such an n, if there is any.
* A = ∏_p (1 - 1/(p(p - 1))) over all primes, and C_2 = ∏_(p > 2) (1 - 1/(p - 1)²).
-/

namespace OMA.S_oeis_a401759_c3

/-- The primes `p ≤ n` for which `2n - p` is also prime. -/
def good (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => p.Prime ∧ (2 * n - p).Prime

/-- A401759: the number of the primes from the largest element of `good n` up to `n`. -/
def a (n : ℕ) : ℕ :=
  if h : (good n).Nonempty then ((Finset.Icc ((good n).max' h) n).filter Nat.Prime).card else 0

/-- Artin's constant, 0.37395... -/
noncomputable def artin : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))

/-- The twin prime constant, 0.66016... -/
noncomputable def twin : ℝ :=
  ∏' p : Nat.Primes, if (p : ℕ) = 2 then (1 : ℝ) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2

/-- The mean of `a n` over `2 ≤ n ≤ x`. -/
noncomputable def mean (x : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 x, (a n : ℝ)) / ((Finset.Icc 2 x).card : ℝ)

/-- The mean of a(n) over n ≤ x is c log x + O(1), with c = A / C_2. -/
theorem main : ∃ K : ℝ, ∀ x : ℕ, 2 ≤ x → |mean x - artin / twin * Real.log x| ≤ K := by sorry

end OMA.S_oeis_a401759_c3
