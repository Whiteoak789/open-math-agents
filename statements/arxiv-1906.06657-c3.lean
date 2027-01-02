-- corrects: arxiv-1906.06657-c2
import Mathlib

/-!
# A 3-uniform and a 4-uniform hypergraph without exponent

Source: https://arxiv.org/abs/1906.06657 (Zoltán Füredi and Dániel Gerbner, *Hypergraphs without exponents*), abstract:
"There exists a k-uniform hypergraph H (for k ≥ 5) without exponent, i.e., when the Turán function is not polynomial in
n. More precisely, we have ex(n,H) = o(n^{k-1}) but it exceeds n^{k-1-c} for any positive c for n > n_0(k,c). ... We
conjecture that it is true for k ∈ {3, 4} as well."
Credit: `ContainsCopy` and `ex` are taken from the previous edition.

**What was wrong.** The previous edition stated the theorem of the source for k ≥ 5, which is proved there. It says
itself that the conjecture for k = 3 and k = 4 is not covered.

**What changed.** The conjecture is stated, for k = 3 and for k = 4.

Notes.
* A hypergraph is a finite set of finite sets of vertices. It is k-uniform if each of its edges has k elements. The
  vertices of H are 0, ..., m - 1 for some m.
* A copy of H is a subhypergraph, not necessarily induced. ex_k(n, H) is the largest number of edges of a k-uniform
  hypergraph on n vertices that contains no copy of H.
* H is a single hypergraph. For a family of two 3-uniform hypergraphs the result is known (Ruzsa and Szemerédi, the
  (6,3)-theorem).
* H has an edge: if H has no edge, then every hypergraph on n ≥ m vertices contains a copy, ex_k(n, H) is 0, and the
  lower bound is false.
* The two bounds imply that ex_k(n, H) is not of the order n^α for any real α.
-/

namespace OMA.S_arxiv_1906_06657_c3

/-- `H` contains a copy of `F`: an injection of the vertices of `F` into those of `H` takes edges to edges. -/
def ContainsCopy {W V : Type} (F : Finset (Finset W)) (H : Finset (Finset V)) : Prop :=
  ∃ f : W ↪ V, ∀ e ∈ F, e.map f ∈ H

open Classical in
/-- The Turán number `ex_k(n, F)`: the largest number of edges of a `k`-uniform hypergraph on `n` vertices
that contains no copy of `F`. -/
noncomputable def ex (k n : ℕ) {W : Type} (F : Finset (Finset W)) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter fun H => ¬ ContainsCopy F H).sup Finset.card

/-- For `k = 3` and for `k = 4` there is a `k`-uniform hypergraph `H` with `ex_k(n, H) = o(n ^ (k - 1))` and, for every
`c > 0`, `ex_k(n, H) > n ^ (k - 1 - c)` once `n > n₀(k, c)`. -/
theorem main : ∀ k : ℕ, k = 3 ∨ k = 4 →
    ∃ (m : ℕ) (H : Finset (Finset (Fin m))), (∀ e ∈ H, e.card = k) ∧
      (fun n : ℕ => (ex k n H : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (k - 1)) ∧
      ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
        (n : ℝ) ^ ((k : ℝ) - 1 - c) < (ex k n H : ℝ) := by
  sorry

end OMA.S_arxiv_1906_06657_c3
