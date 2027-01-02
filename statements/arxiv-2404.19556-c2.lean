-- corrects: arxiv-2404.19556
import Mathlib

/-!
# Linearly ordered colourings of 3-uniform hypergraphs with a constant number of colours

Source: https://arxiv.org/abs/2404.19556 (abstract and Introduction): it is a conjecture of Barto,
Battistelli and Berg that it is NP-hard to find an LO k-colouring of an LO 2-colourable 3-uniform
hypergraph for any constant k ≥ 2. An LO (linearly ordered) colouring is a colouring by numbers in
which every edge has a unique vertex of maximal colour.

**What was wrong.** The statement was Lemma 6 of the source, a step of its approximation algorithm.
NP-hardness did not appear.

**What changed.** The conjecture is stated.

Notes.
* As usual for promise problems, the hardness is stated for the decision version: to separate the
  hypergraphs with an LO 2-colouring from those without an LO k-colouring. An algorithm that finds
  LO k-colourings of LO 2-colourable hypergraphs in polynomial time solves the decision version.
* An LO 2-colouring of a 3-uniform hypergraph is a solution of a monotone 1-in-3-SAT instance. So
  the question whether a 3-uniform hypergraph has an LO 2-colouring is NP-complete (Schaefer), and
  the promise problem is NP-hard if and only if this question has a polynomial time many-one
  reduction to it. This is the form used here. The reduction f may depend on k, which is constant.
* Polynomial time is that of Mathlib: a Turing machine with finitely many stacks, and a polynomial
  in the length of the input word as a time bound.
* A hypergraph is the list of its edges, and an edge is a triple of distinct natural numbers.
  Vertices in no edge do not matter. In the input word the vertices are written in binary, and each
  of them is followed by a separator.
* For k = 2 the identity is a reduction. The case k = 3 was proved after the source, by Krokhin and
  Vagnozzi (Approximating 1-in-3 SAT by linearly ordered hypergraph 3-colouring is NP-hard, ICALP
  2026, Theorem 1). The cases k ≥ 4 are open as far as we know.
-/

namespace OMA.S_arxiv_2404_19556_c2

/-- A finite 3-uniform hypergraph on natural numbers, given by the list of its edges. -/
def Hypergraph3 : Type :=
  {E : List (ℕ × ℕ × ℕ) // ∀ e ∈ E, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2}

/-- A natural number in binary, followed by the separator `none`. -/
def encodeVertex (v : ℕ) : List (Option Bool) :=
  (Computability.encodeNat v).map some ++ [none]

/-- The input word of a hypergraph. -/
def encodeHypergraph (H : Hypergraph3) : List (Option Bool) :=
  H.1.flatMap fun e => encodeVertex e.1 ++ encodeVertex e.2.1 ++ encodeVertex e.2.2

/-- There is a colouring with k colours such that each edge has a unique vertex of maximal
colour. -/
def LOColourable (k : ℕ) (H : Hypergraph3) : Prop :=
  ∃ c : ℕ → Fin k, ∀ e ∈ H.1,
    (c e.2.1 < c e.1 ∧ c e.2.2 < c e.1) ∨
    (c e.1 < c e.2.1 ∧ c e.2.2 < c e.2.1) ∨
    (c e.1 < c e.2.2 ∧ c e.2.1 < c e.2.2)

/-- For every constant k ≥ 2 it is NP-hard to separate the LO 2-colourable 3-uniform hypergraphs
from those that are not LO k-colourable. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∃ f : Hypergraph3 → Hypergraph3,
    Nonempty (Turing.TM2ComputableInPolyTime encodeHypergraph encodeHypergraph f) ∧
    ∀ H : Hypergraph3, (LOColourable 2 H → LOColourable 2 (f H)) ∧
      (¬ LOColourable 2 H → ¬ LOColourable k (f H)) := by
  sorry

end OMA.S_arxiv_2404_19556_c2
