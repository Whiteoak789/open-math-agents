-- corrects: arxiv-2503.19696-c2
import Mathlib

/-!
Fibonacci-like partitions and their associated piecewise-defined permutations (Jon Asier Bárcena-Petisco, Luis Martínez,
María Merino, Juan Manuel Montoya, Antonio Vera-López), https://arxiv.org/abs/2503.19696

Source, Conjecture 6.3: "If we consider the non-negative integers q_{i,j} obtained in Algorithm 1 (note that they are
independent of m and n), then for any i ≥ 1 the sequence {q_{i,j}}_{j ∈ Z≥0} is a permutation of the set Z≥0 and, for
every natural numbers i1, i2 with i1 < i2 every integer number appears exactly once in the sequence
{q_{i1,j} - q_{i2,j}}_{j ∈ Z≥0}." Algorithm 1 sets q_{i,j} = mex of the set of the nonnegative numbers
q_{i,k} + q_{l,j} - q_{l,k}, 0 ≤ l < i, 0 ≤ k < j.

What was wrong: the earlier edition only states facts around the conjecture (symmetry of q, the injectivity of rows and
of row differences, row 1, and the existence of some other matrix with both properties). The conjecture itself, that
every number does occur, was not stated.

What changed: `main` is Conjecture 6.3 for the matrix q of Algorithm 1 (the same definition as before).

Conventions: rows and columns are numbered from 0, as in the source. The natural numbers i1 < i2 of the source start
at 1: row 0 is zero, so its differences with another row are never positive, and the source notes that the rows from
the second one onwards are meant. A sequence indexed by ℕ is a permutation of ℕ (or of ℤ) when it is a bijection.
-/

namespace OMA.S_arxiv_2503_19696_c3

/-- The matrix of Algorithm 1 of the paper. -/
noncomputable def q (i j : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ (l : Fin i) (k : Fin j), (n : ℤ) ≠ (q i k : ℤ) + q l j - q l k}
termination_by (i, j)

theorem main :
    (∀ i, 1 ≤ i → Function.Bijective (q i)) ∧
    ∀ i₁ i₂, 1 ≤ i₁ → i₁ < i₂ → Function.Bijective fun j => (q i₁ j : ℤ) - q i₂ j := by sorry

end OMA.S_arxiv_2503_19696_c3
