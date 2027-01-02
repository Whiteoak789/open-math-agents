-- corrects: arxiv-2209.12103
import Mathlib

/-!
# The densest optimally pseudorandom graphs without a Petersen graph

Source: https://arxiv.org/abs/2209.12103 (Combin. Probab. Comput. 33 (2024), 583-596,
https://doi.org/10.1017/S0963548324000142 ), X. Liu, D. Mubayi, D. Munhá Correia, Turán problems
in pseudorandom graphs, after Theorem 1.4: "We conjecture that exp(P) = 2/3", where P is the
Petersen graph.

**What was wrong.** The first statement contained only the elementary part of Theorem 3.2 (a
Cayley graph on (ℤ/p)² has no triangle and no K_{2,3}), which the source proves, and not the
conjecture.

**What changed.** The conjecture is stated, with the definitions of Section 1 of the source.

Notes.
* A graph is (p, α)-jumbled, with 0 ≤ p ≤ 1 and α ≥ 0, if |e(X, Y) - p|X||Y|| ≤ α √(|X||Y|) for
  all sets X, Y of vertices. Here e(X, Y) counts twice the edges inside X ∩ Y, as in the source,
  so it is the number of pairs (x, y) in X × Y with x adjacent to y.
* ex_rand(n, C, P) is the largest number of edges of a graph with n vertices that has no copy of P
  and is (p, α)-jumbled for some p and α with α ≤ C √(np). The empty graph is allowed (p = 0), so
  the supremum is over a nonempty finite set.
* exp(P) is the limit for C → ∞ of the upper limit for n → ∞ of log(ex_rand(n, C, P)/n) / log n.
  For n ≥ 2 this quotient is in [-1, 1] (it is 0 if ex_rand = 0, as log 0 = 0), so that the upper
  limit is the usual one.
* The Petersen graph has the 2-element subsets of a set with 5 elements as vertices, and disjoint
  subsets are adjacent. Copies are not necessarily induced.
* Theorem 1.4 of the source is the bound exp(P) ≤ 2/3. The bound exp(P) ≥ 2/3 is open; the source
  has only exp(P) ≥ 2/5, from graphs without a cycle of length 5.
-/

open Filter Topology

namespace OMA.S_arxiv_2209_12103_c2

/-- The Petersen graph: 2-element subsets of a 5-element set, adjacent if disjoint. -/
def petersen : SimpleGraph {A : Finset (Fin 5) // A.card = 2} :=
  SimpleGraph.fromRel fun A B => Disjoint A.1 B.1

/-- `e(X, Y)`: the number of pairs `(x, y)` in `X × Y` with `x` adjacent to `y`. -/
noncomputable def edgesBetween {n : ℕ} (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) : ℕ :=
  {v : Fin n × Fin n | v.1 ∈ X ∧ v.2 ∈ Y ∧ G.Adj v.1 v.2}.ncard

/-- `G` is `(p, α)`-jumbled. -/
def IsJumbled {n : ℕ} (G : SimpleGraph (Fin n)) (p α : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ α ∧ ∀ X Y : Finset (Fin n),
    |(edgesBetween G X Y : ℝ) - p * (X.card : ℝ) * (Y.card : ℝ)| ≤
      α * Real.sqrt ((X.card : ℝ) * (Y.card : ℝ))

/-- `ex_rand(n, C, P)` for the Petersen graph `P`. -/
noncomputable def exRand (n : ℕ) (C : ℝ) : ℕ :=
  sSup {e : ℕ | ∃ G : SimpleGraph (Fin n), petersen.Free G ∧
    (∃ p α : ℝ, IsJumbled G p α ∧ α ≤ C * Real.sqrt ((n : ℝ) * p)) ∧ G.edgeSet.ncard = e}

/-- The upper limit in `n` of `log (ex_rand(n, C, P) / n) / log n`. -/
noncomputable def upperExponent (C : ℝ) : ℝ :=
  limsup (fun n : ℕ => Real.log ((exRand n C : ℝ) / (n : ℝ)) / Real.log (n : ℝ)) atTop

theorem main : Tendsto upperExponent atTop (𝓝 (2 / 3)) := by
  sorry

end OMA.S_arxiv_2209_12103_c2
