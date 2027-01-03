import Mathlib

/-!
# Kräuter's minimum positive permanent conjecture for sign matrices

Source: https://yair-lavi.com/mincs-list/conjecture-36/
Credit: @marcellantal

For every integer `n ≥ 1`, the least strictly positive permanent of an
`n × n` matrix with entries in `{1, -1}` is `2^(n - ⌊log₂(n + 1)⌋)`.

Conventions.
- Rows and columns are indexed by `Fin n`. Entries and permanents are integers.
  `Matrix.permanent` sums the products of entries over all permutations.
- `IsLeast` asserts both attainment and a lower bound on all positive
  permanents. The all-ones matrix has permanent `n!`, so the set is nonempty.
- `Nat.log 2 (n + 1)` is the floor of the base-two logarithm. Since
  `n + 1 ≤ 2^n`, the subtraction in `ℕ` agrees with ordinary subtraction.
-/

namespace OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent

/-- Every entry of the matrix is either `1` or `-1`. -/
def IsSignMatrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, A i j = 1 ∨ A i j = -1

/-- The strictly positive permanents attained by sign matrices of order `n`. -/
def positivePermanents (n : ℕ) : Set ℤ :=
  {p | 0 < p ∧ ∃ A : Matrix (Fin n) (Fin n) ℤ, IsSignMatrix n A ∧ Matrix.permanent A = p}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      IsLeast (positivePermanents n) ((2 : ℤ) ^ (n - Nat.log 2 (n + 1))) := by
  sorry

end OMA.S_minc_krauter_minimum_positive_sign_matrix_permanent
