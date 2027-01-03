import Mathlib

/-!
# The value a(7) of the three-dimensional no-three-in-line problem (OEIS A399138)

Source: https://oeis.org/A399138
Credit: @marcellantal

For a positive integer `n`, let `a(n)` be the largest size of a subset of
`{0, ..., n-1}³` with no three distinct points on a common straight line.
Determine `a(7)` by exhibiting an optimal set and ruling out every larger size.

Conventions.
- A grid point is a triple of indices in `Fin n`. We take their natural
  values and cast each coordinate to ℝ before testing collinearity.
- `Collinear ℝ` includes all directions in real affine space. The three
  points must be pairwise distinct.
- The possible cardinalities form a nonempty finite set (the empty
  configuration is allowed), so its supremum in ℕ is an attained maximum.

Which part is stated. The source gives no conjectured optimum. Following
the nine-symbol superpermutation statement, `main` states the recorded
interval. OEIS credits Zihan Zhuang with the 74-point construction and
links Aleksei Kudriashov's computer-assisted upper bound of 90.
-/

namespace OMA.S_no_three_in_line_in_three_dimensional_grid

/-- The real coordinates of a grid point. -/
def toRealPoint {n : ℕ} (p : Fin 3 → Fin n) : Fin 3 → ℝ :=
  fun i => ((p i).val : ℝ)

/-- No three pairwise distinct members of the configuration lie on one line. -/
def NoThreeInLine {n : ℕ} (S : Finset (Fin 3 → Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear ℝ {toRealPoint p, toRealPoint q, toRealPoint r}

/-- The maximum size of a configuration in the cube of side length `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin 3 → Fin n), NoThreeInLine S ∧ S.card = k}

/-- The bounds recorded for the seventh term of A399138. -/
theorem main : 74 ≤ a 7 ∧ a 7 ≤ 90 := by
  sorry

end OMA.S_no_three_in_line_in_three_dimensional_grid
