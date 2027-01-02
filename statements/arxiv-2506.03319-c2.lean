-- corrects: arxiv-2506.03319
import Mathlib

/-!
# Kernels for independent set reconfiguration on graphs of bounded treewidth

Source: https://arxiv.org/abs/2506.03319 (Nicolas Bousquet and Daniel W. Cranston, *A Linear Kernel
for Independent Set Reconfiguration in Planar Graphs*), Introduction, Question 3: "Does ISR-TJ admit
a kernel of size f(r) · Poly(k) on graphs of treewidth at most r? On K_r-minor-free graphs? On
K_{r,r}-free graphs?" The source says that only a kernel of size k^{f(r)} is known.

**What was wrong.** The statement was a lemma of the paper: a graph with many vertices that have at
most one neighbour among the key vertices is a yes-instance. Nothing on kernels was stated.

**What changed.** The first part of Question 3 is stated, with the answer yes. The two other parts
ask the same for larger classes of graphs.

Notes.
* ISR-TJ: given a graph G and two independent sets of the same size k, decide whether one can be
  transformed into the other by token jumps. In one step a token is moved to any other vertex, and
  the set stays independent.
* A kernel is an algorithm that gives in polynomial time an equivalent instance of bounded size. The
  new instance is an instance of the same problem, so its graph has treewidth at most r too. The
  size is the number of vertices.
* The polynomial in k does not depend on r, only the factor f(r) does. This is the point of the
  question. There is one algorithm for each r.
* Algorithms are the Turing machines with several stacks of Mathlib, with finite alphabets, and their
  input and output are words of bits. A graph with n vertices is written as n in unary, followed by the
  adjacency matrix and the two sets.
* Treewidth is defined with tree decompositions: the bags that contain a given vertex are connected in
  the tree, each edge lies in a bag, and the bags have at most r + 1 elements.
-/

namespace OMA.S_arxiv_2506_03319_c2

/-- An instance of ISR-TJ: a graph with n vertices and two independent sets with k elements. -/
structure Instance (k : ℕ) where
  n : ℕ
  graph : SimpleGraph (Fin n)
  source : Finset (Fin n)
  target : Finset (Fin n)
  source_indep : ∀ u ∈ source, ∀ v ∈ source, ¬ graph.Adj u v
  target_indep : ∀ u ∈ target, ∀ v ∈ target, ¬ graph.Adj u v
  source_card : source.card = k
  target_card : target.card = k

/-- One token jump between independent sets. -/
def Jump {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : Prop :=
  (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧ (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) ∧
    ∃ v ∈ A, ∃ w ∉ A, B = insert w (A.erase v)

/-- The answer to the instance is yes. -/
def IsYes {k : ℕ} (I : Instance k) : Prop :=
  Relation.ReflTransGen (Jump I.graph) I.source I.target

/-- The graph has a tree decomposition with bags of at most r + 1 vertices. -/
def TreewidthLE {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)), T.IsTree ∧
    (∀ v, (T.induce {i | v ∈ bag i}).Connected) ∧
    (∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
    ∀ i, (bag i).card ≤ r + 1

open Classical in
/-- The word of bits of an instance. -/
noncomputable def encode {k : ℕ} (I : Instance k) : List Bool :=
  List.replicate I.n true ++ [false] ++
    ((List.finRange I.n).flatMap fun u => (List.finRange I.n).map fun v => decide (I.graph.Adj u v)) ++
    ((List.finRange I.n).map fun v => decide (v ∈ I.source)) ++
    ((List.finRange I.n).map fun v => decide (v ∈ I.target))

/-- On input `x` the machine halts within `t` steps with output `y`. -/
def Runs (M : Turing.TM2ComputableAux Bool Bool) (x y : List Bool) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) t)

/-- ISR-TJ has a kernel of size f(r) times a polynomial in k on graphs of treewidth at most r. -/
theorem main : ∃ (f : ℕ → ℕ) (P : Polynomial ℕ), ∀ r : ℕ,
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (T : Polynomial ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ (k : ℕ) (I : Instance k), TreewidthLE I.graph r →
        ∃ (l : ℕ) (J : Instance l), Runs M (encode I) (encode J) (T.eval (encode I).length) ∧
          TreewidthLE J.graph r ∧ (IsYes J ↔ IsYes I) ∧ J.n ≤ f r * P.eval k := by sorry

end OMA.S_arxiv_2506_03319_c2
