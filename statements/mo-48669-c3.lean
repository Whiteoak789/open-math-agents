-- corrects: mo-48669-c2
import Mathlib

/-!
# A polynomial of degree at least 2 that takes infinitely many prime values at primes

Source: https://mathoverflow.net/questions/48669

For f ∈ ℤ[x] let A_f be the set of the primes of the form f(p) with p prime, and let P be the set of the
nonconstant f such that A_f is infinite. The question is whether any nontrivial polynomial is known to
lie in P.

**What was wrong.** The second edition asked only for some polynomial other than x. The theorems of
Zhang and Maynard on bounded gaps between primes give this for x + h with some h, without naming it.

**What changed.** The polynomial must have degree at least 2. No such polynomial is known to lie in P,
and the results on gaps between primes say nothing about this case.

Notes.
* The values are positive primes. The statement gives the answer yes. It asks for the existence of one
  polynomial, which a proof does not have to name.
-/

namespace OMA.S_mo_48669_c3

open Polynomial

/-- The prime values of `f` at the primes. -/
def A (f : ℤ[X]) : Set ℕ :=
  {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ f.eval (p : ℤ) = (q : ℤ)}

/-- Some polynomial of degree at least 2 takes infinitely many prime values at primes. -/
theorem main : ∃ f : ℤ[X], 2 ≤ f.natDegree ∧ (A f).Infinite := by sorry

end OMA.S_mo_48669_c3
