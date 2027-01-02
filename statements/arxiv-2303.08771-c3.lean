-- corrects: arxiv-2303.08771-c2
import Mathlib

/-!
# Every planar graph has strong arboricity at most 4

Source: https://arxiv.org/abs/2303.08771 (Tomasz Bartnicki, Sebastian Czerwiński, Jarosław Grytczuk and Zofia
Miechowicz, *Strong arboricity of graphs*), final section, Conjecture 1: "Every planar graph G satisfies ζ(G) ≤ 4."
Credit: `StronglyWoody` is taken from the previous edition.

**What was wrong.** The previous edition stated cases of another conjecture of the paper, ζ(G) ≤ col(G), for complete
graphs and complete bipartite graphs. Planar graphs did not appear. It says itself that the bound 4 for planar graphs
is not covered.

**What changed.** Conjecture 1 is stated, for all finite planar graphs.

Notes.
* A broken cycle is a path obtained from a cycle by deleting one edge: a path with at least two edges whose ends are
  adjacent. A colouring of the edges is strongly woody if no broken cycle is monochromatic. ζ(G) is the least number of
  colours in such a colouring, so ζ(G) ≤ 4 means that there is one with colours in `Fin 4`.
* The colouring is a function on all unordered pairs; only its values on the edges matter.
* Planar is stated through Wagner's theorem: a finite graph is planar if and only if neither K₅ nor K₃,₃ is a minor of
  it. H is a minor of G if there are disjoint connected nonempty sets of vertices of G, one for each vertex of H, with an
  edge of G between the two sets whenever the two vertices of H are adjacent.
* Known from the source: ζ(G) ≤ 5 for planar graphs, and ζ(G) ≤ 4 for planar graphs without triangles.
-/

namespace OMA.S_arxiv_2303_08771_c3

/-- No broken cycle of `G` is monochromatic under `c`. -/
def StronglyWoody {V : Type} (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.IsPath → 2 ≤ p.length → G.Adj u v → ¬ ∃ i, ∀ e ∈ p.edges, c e = i

/-- `H` is a minor of `G`: disjoint connected sets of vertices of `G` with the adjacencies of `H`. -/
def HasMinor {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Set V, (∀ w, (G.induce (B w)).Connected) ∧
    (∀ w w', w ≠ w' → Disjoint (B w) (B w')) ∧
    ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y

/-- Planar graphs, by Wagner's theorem: neither `K₅` nor `K₃,₃` is a minor. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) ∧
    ¬ HasMinor G (completeBipartiteGraph (Fin 3) (Fin 3))

/-- **Conjecture 1.** The edges of every finite planar graph have a strongly woody colouring with 4 colours. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
    ∃ c : Sym2 V → Fin 4, StronglyWoody G c := by
  sorry

end OMA.S_arxiv_2303_08771_c3
