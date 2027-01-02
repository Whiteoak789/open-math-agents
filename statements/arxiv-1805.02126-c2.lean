-- corrects: arxiv-1805.02126
import Mathlib

/-!
# The matrix of sum odd motivic multiple zeta values in higher depth is invertible

Source: https://arxiv.org/abs/1805.02126 (v4), Section 5, Conjecture 5.3: "For any r ≥ 3, N ≥ r + 2,
N - r ≡ 0 mod 2, the order |T_{N,r}| matrix E = (e(k_1, ..., k_r; n_1, ..., n_r)) as in Proposition
5.1 is invertible." The source proves the case r = 3 (Theorem 5.2); the journal version (Algebra &
Number Theory 14, 2020) states the conjecture for r ≥ 4.

**What was wrong.** The statement was a step in the proof of Theorem 4.6 of the source (the matrix
of depth 2), which is proved there.

**What changed.** Conjecture 5.3 is stated, for all depths r ≥ 4.

Notes.
* T_{N,r} is the set of the r-tuples of odd positive integers with sum N.
* The entry of Proposition 5.1 is, for n_1 ≥ 3,
  (2^(n_1 - 1) - 1/2) δ(k; n) + 1/2 ∑_{i=1}^{r-1} (binom(n_1 - 1, k_{i+1} - 1) - binom(n_1 - 1,
  k_i - 1)) δ(k_1, ..., k_{i-1}, k_{i+2}, ..., k_r; n_2, ..., n_i, n_{i+2}, ..., n_r),
  and for n_1 = 1 it is -δ(k; n) + 1/2 δ(k_1, ..., k_r; n_2, ..., n_r, 1).
* Here r = s + 1 and the indices start at 0. All entries of the tuples are at least 1, so the
  natural number subtractions are the usual ones.
* A program found the matrix invertible for r = 4 and N ≤ 20, r = 5 and N ≤ 19, r = 6 and N ≤ 16,
  r = 7 and N ≤ 15, r = 8 and N ≤ 16.
-/

namespace OMA.S_arxiv_1805_02126_c2

/-- The set T_{N,r} for r = s + 1: tuples of odd positive integers with sum N. -/
def T (N s : ℕ) : Finset (Fin (s + 1) → ℕ) :=
  (Finset.piAntidiag Finset.univ N).filter (fun n => ∀ i, n i % 2 = 1)

open Classical in
/-- The entry e(k; n) of Proposition 5.1, with r = s + 1. -/
noncomputable def e {s : ℕ} (k n : Fin (s + 1) → ℕ) : ℚ :=
  if n 0 = 1 then
    -(if k = n then 1 else 0) +
      (1 / 2) * (if (∀ a : Fin s, k a.castSucc = n a.succ) ∧ k (Fin.last s) = 1 then 1 else 0)
  else
    (2 ^ (n 0 - 1) - 1 / 2) * (if k = n then 1 else 0) +
      (1 / 2) * ∑ i : Fin s,
        if (∀ a : Fin s, a < i → k a.castSucc = n a.succ) ∧
            (∀ a : Fin (s + 1), i.succ < a → k a = n a) then
          ((n 0 - 1).choose (k i.succ - 1) : ℚ) - ((n 0 - 1).choose (k i.castSucc - 1) : ℚ)
        else 0

/-- The matrix E of the depth r = s + 1 and the weight N is invertible. -/
theorem main : ∀ s N : ℕ, 3 ≤ s → s + 3 ≤ N → N % 2 = (s + 1) % 2 →
    (Matrix.of fun k n : T N s => e k.1 n.1).det ≠ 0 := by
  sorry

end OMA.S_arxiv_1805_02126_c2
