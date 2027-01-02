-- corrects: arxiv-2208.07335
import Mathlib

/-!
# Every graph with no K_7 minor is 7-colorable

Source: https://arxiv.org/abs/2208.07335 , M. Rolek, Z.-X. Song and R. Thomas, Properties of
8-contraction-critical graphs with no K_7 minor. Abstract: "This is one step in our effort to prove
that every graph with no K_7 minor is 7-colorable, which remains open." Introduction: "It is not even
known yet whether every graph with no K_7 minor is 7-colorable."

**What was wrong.** The first statement was the main theorem of the source, which the source proves:
an 8-contraction-critical graph with no K_7 minor has at most one vertex of degree 8.

**What changed.** The question that the source leaves open is stated. Hadwiger's conjecture would
give 6 colors.

Notes.
* Graphs are finite and simple.
* A graph H is a minor of G when there are branch sets in G: nonempty connected sets of vertices, one
  for each vertex of H, pairwise disjoint, with an edge of G between the sets of adjacent vertices.
-/

namespace OMA.S_arxiv_2208_07335_c2

/-- `H` is a minor of `G`, given by branch sets. -/
def IsMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → Set V,
    (∀ w, (f w).Nonempty) ∧
    (∀ w, (G.induce (f w)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (f u) (f v)) ∧
    (∀ u v, H.Adj u v → ∃ a ∈ f u, ∃ b ∈ f v, G.Adj a b)

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G → G.Colorable 7 := by sorry

end OMA.S_arxiv_2208_07335_c2
