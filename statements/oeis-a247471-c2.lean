-- corrects: oeis-a247471
import Mathlib

/-!
# A247471: paths in B(n) that start with a u step and end with a d step, Mathar's recurrence

Source: https://oeis.org/A247471
Entry (offset 0): Number of paths in B(n) that start with a u step and end with a d step.
Comment in the entry: B(n) is the set of lattice paths of weight n that start in (0,0), end on the
horizontal axis and never go below this axis, whose steps are of the following four kinds:
h = (1,0) of weight 1, H = (1,0) of weight 2, u = (1,1) of weight 2, and d = (1,-1) of weight 1.
The weight of a path is the sum of the weights of its steps.
Data: 0, 0, 0, 1, 1, 2, 5, 11, 26, 62, 148, 356, 860, 2085, 5073, ...
Conjecture (R. J. Mathar, Jul 22 2022): D-finite with recurrence (n+3)*a(n) + 3*(-n-1)*a(n-1)
+ (n-9)*a(n-3) + 2*(2*n-9)*a(n-4) + (n-9)*a(n-5) + (-n+9)*a(n-6) = 0.

Correction. The earlier edition `oeis-a247471` takes a generating function of the entry as the
definition of a(n), so it says nothing about paths. Here a(n) is the number of paths that the entry
counts, and the recurrence is stated for the count itself. As in the earlier edition it is stated
for n ≥ 8, because on the data it fails at n = 7 (the left side is -2).

Encoding. A step is a pair (rise, weight): h = (0, 1), H = (0, 2), u = (1, 2), d = (-1, 1). A path is
the list of its steps. Its height after k steps is the sum of the first k rises.
Checked by a separate enumeration of these lists for n ≤ 14.
-/

namespace OMA.S_oeis_a247471_c2

/-- The four kinds of steps h, H, u, d, each given as (rise, weight). -/
def steps : Set (ℤ × ℕ) := {(0, 1), (0, 2), (1, 2), (-1, 1)}

/-- A247471(n): the number of paths of weight n with these steps that never go below the axis, end
on the axis, start with a u step and end with a d step. -/
noncomputable def a (n : ℕ) : ℕ :=
  {l : List (ℤ × ℕ) | (∀ s ∈ l, s ∈ steps) ∧ (l.map Prod.snd).sum = n ∧
    (∀ k : ℕ, 0 ≤ ((l.take k).map Prod.fst).sum) ∧ (l.map Prod.fst).sum = 0 ∧
    l.head? = some (1, 2) ∧ l.getLast? = some (-1, 1)}.ncard

/-- Mathar's conjectured recurrence for A247471, for n ≥ 8. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    ((n : ℤ) + 3) * a n + 3 * (-(n : ℤ) - 1) * a (n - 1) + ((n : ℤ) - 9) * a (n - 3) +
      2 * (2 * (n : ℤ) - 9) * a (n - 4) + ((n : ℤ) - 9) * a (n - 5) +
      (-(n : ℤ) + 9) * a (n - 6) = 0 := by
  sorry

end OMA.S_oeis_a247471_c2
