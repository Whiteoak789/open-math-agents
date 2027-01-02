-- corrects: arxiv-2402.17255
import Mathlib

/-!
# A linear bound on treewidth for excluded planar graphs with few disjoint cycles

Source: https://arxiv.org/abs/2402.17255, J. P. Gollin, K. Hendrey, S. Oum and B. Reed, Linear
bounds on treewidth in terms of excluded planar minors, Question 7.1: "Is it true that for every
constant d, f(H) = O(|V(H)|) for the family of graphs H containing at most d|V(H)| / log|V(H)|
vertex-disjoint cycles?" For a planar graph H, f(H) is the least integer such that the graphs with
no minor isomorphic to H have treewidth at most f(H).

**What was wrong.** The first statement was the bound 3n/2 + O(r² log r) for a disjoint union of r
cycles, which is proved in the paper. The question was not stated.

**What changed.** Question 7.1 is stated, with the answer yes.

Notes.
* f(H) exists only for planar H, so H is planar. Planar is written with Wagner's theorem: no minor
  isomorphic to K₅ or to K₃,₃.
* H contains r vertex-disjoint cycles if there are r disjoint sets of vertices such that none of
  them induces a forest.
* H has n ≥ 2 vertices, so that log n > 0. The base of the logarithm does not matter, as d is
  arbitrary.
* All graphs are finite and simple.
* Known: the condition on the number of cycles is necessary for a linear bound (Proposition 1.1 of
  the paper); the answer is yes for planar graphs with components of bounded size (Theorem 1.2).
-/

namespace OMA.S_arxiv_2402_17255_c2

/-- `H` is a minor of `G`: there are disjoint connected branch sets, and adjacent vertices of `H`
have adjacent branch sets. -/
def IsMinor {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ B : V → Set W,
    (∀ v, (G.induce (B v)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
    ∀ u v, H.Adj u v → ∃ a ∈ B u, ∃ b ∈ B v, G.Adj a b

/-- `G` is planar. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- `G` has a tree decomposition of width at most `k`. -/
def HasTreewidthLE {W : Type} (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Finset W),
    T.IsTree ∧
    (∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
    (∀ v, (T.induce {t | v ∈ bag t}).Connected) ∧
    ∀ t, (bag t).card ≤ k + 1

/-- `G` contains `r` vertex-disjoint cycles. -/
def HasDisjointCycles {V : Type} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ S : Fin r → Set V, (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ ∀ i, ¬ (G.induce (S i)).IsAcyclic

/-- Question 7.1, with the answer yes. -/
theorem main :
    ∀ d : ℝ, 0 < d → ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ H : SimpleGraph (Fin n), IsPlanar H →
      (∀ r : ℕ, HasDisjointCycles H r → (r : ℝ) ≤ d * n / Real.log n) →
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)), ¬ IsMinor H G → HasTreewidthLE G (C * n) := by sorry

end OMA.S_arxiv_2402_17255_c2
