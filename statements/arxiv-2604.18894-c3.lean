-- corrects: arxiv-2604.18894-c2
import Mathlib

/-!
# Global trace maximization for the reflection representations of symmetric groups

Source: https://arxiv.org/abs/2604.18894, Problem 5.3.
The unique maximum for shape `(3,1)` extends to the entire family `(n,1)` of
partitions of `n+1` with `n ≥ 1), including arbitrarily large ranks beyond the
computations through seven letters. The global maximum and its uniqueness
strengthen the critical point result of Theorem 5.12 for this family.

The tabloid basis is indexed by the entry in the second row, in increasing order.
In these orthonormal coordinates the Specht module is the sum-zero subspace.
The polytabloids in last letter order are `t_(j+1) - t_0` in zero-based indices.
A sum-zero vector's coordinate at `i+1` is its coefficient on polytabloid `i`.
Thus the coordinate conditions in `Feasible` express exactly upper
unitriangularity in this basis. The simple roots in `kl` are the
Kazhdan–Lusztig basis with this normalization (Example 2.11 and Theorem 5.1).
-/

namespace OMA.S_arxiv_2604_18894_c3

/-- A family of columns in tabloid coordinates, indexed in last letter order. -/
abbrev Columns (n : ℕ) := Fin n → Fin (n + 1) → ℝ

/-- The simple reflection exchanges adjacent tabloids. -/
def reflection {n : ℕ} (s : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap s.castSucc s.succ

/-- Upper unitriangular bases on which every operator `1 + s` acts nonnegatively. -/
def Feasible {n : ℕ} (b : Columns n) : Prop :=
  (∀ j, ∑ t, b j t = 0) ∧
  (∀ j, b j j.succ = 1) ∧
  (∀ i j : Fin n, j < i → b j i.succ = 0) ∧
  ∀ s j : Fin n, ∃ p : Fin n → ℝ, (∀ k, 0 ≤ p k) ∧
    ∀ t, b j t + b j (reflection s t) = ∑ k, p k * b k t

/-- The Kazhdan–Lusztig basis of the reflection representation. -/
def kl (n : ℕ) : Columns n :=
  fun j t => (if t = j.succ then 1 else 0) - (if t = j.castSucc then 1 else 0)

/-- The trace of the Gram matrix in the invariant tabloid inner product. -/
noncomputable def traceGram {n : ℕ} (b : Columns n) : ℝ :=
  ∑ j, ∑ t, (b j t) ^ 2

theorem main : ∀ n : ℕ, 0 < n →
    Feasible (kl n) ∧ traceGram (kl n) = 2 * (n : ℝ) ∧
      ∀ b, Feasible b → traceGram b ≤ traceGram (kl n) ∧
        (traceGram b = traceGram (kl n) → b = kl n) := by
  sorry

end OMA.S_arxiv_2604_18894_c3
