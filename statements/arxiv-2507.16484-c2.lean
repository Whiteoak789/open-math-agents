-- corrects: arxiv-2507.16484
import Mathlib

/-!
# Ritz values of the block Lanczos algorithm in the intervals of an earlier iteration

Source: https://arxiv.org/abs/2507.16484 (v1), D. Šimonová and P. Tichý, On finite precision block
Lanczos computations, the Conjecture of Section 2.1:
"Let A ∈ ℝ^{n×n} be a symmetric matrix, v ∈ ℝ^{n×p} be a block vector. Let s be the largest index
such that K_s(A, v) has full dimension. Let T_k, with spectral decomposition (2), be the symmetric
block tridiagonal matrix generated in the kth iteration of the block Lanczos algorithm applied to A
and v, where 0 < k < s. Then each open interval (θ_i^{(k)}, θ_{i+p}^{(k)}), i = 1, …, (k - 1)p,
contains at least one Ritz value of T_j for k < j ≤ s."

**What was wrong.** The first statement was not in the paper. It was a test of one special matrix
with one rounding rule and the tolerance 1/10000, made from a remark after (36) that is not a
precise question. The conjecture that the paper states was missing.

**What changed.** The conjecture of Section 2.1 is stated.

Notes.
* K_k(A, v) is the span of the columns of v, A v, …, A^{k-1} v. T_k is the matrix Vᵀ A V of A on
  K_k(A, v), where the columns of V are an orthonormal basis of K_k(A, v). Another orthonormal basis
  gives the same eigenvalues, so the basis of the algorithm is not fixed.
* The Ritz values are listed in increasing order with multiplicity. The Lean index i is the paper's
  i - 1, so `i + p < k * p` is the paper's range.
* If K_j(A, v) has full dimension j p, so has K_k(A, v) for every k < j. So "j ≤ s" is the same as
  "K_j(A, v) has full dimension".
* Known: the case j = k + 1, and the case p = 1 (Section 2.1 of the paper).
-/

namespace OMA.S_arxiv_2507_16484_c2

/-- The block Krylov subspace `K_k(A, v)`. -/
def krylov {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {w | ∃ i < k, ∃ c : Fin p, w = fun r => (A ^ i * v) r c}

/-- `θ` lists the Ritz values of the iteration `k` in increasing order, with multiplicity. -/
def IsRitzList {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Matrix (Fin n) (Fin p) ℝ) (k : ℕ)
    (θ : Fin (k * p) → ℝ) : Prop :=
  Monotone θ ∧ ∃ V : Matrix (Fin n) (Fin (k * p)) ℝ,
    V.transpose * V = 1 ∧
    Submodule.span ℝ (Set.range fun c : Fin (k * p) => fun r => V r c) = krylov A v k ∧
    (V.transpose * A * V).charpoly = ∏ i, (Polynomial.X - Polynomial.C (θ i))

theorem main : ∀ (n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Matrix (Fin n) (Fin p) ℝ),
    A.IsSymm → ∀ k j : ℕ, 0 < k → k < j → Module.finrank ℝ (krylov A v j) = j * p →
      ∀ (θ : Fin (k * p) → ℝ) (η : Fin (j * p) → ℝ), IsRitzList A v k θ → IsRitzList A v j η →
        ∀ (i : ℕ) (h : i + p < k * p),
          ∃ l : Fin (j * p), θ ⟨i, by omega⟩ < η l ∧ η l < θ ⟨i + p, h⟩ := by sorry

end OMA.S_arxiv_2507_16484_c2
