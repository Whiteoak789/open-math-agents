-- corrects: opg-edge-colouring-geometric-complete-graphs
import Mathlib

/-!
# Edge-colouring geometric complete graphs: Variant C, plane matchings

Source: https://www.openproblemgarden.org/op/edge_colouring_geometric_complete_graphs , Variant C
("non-disjoint edges get distinct colours"): "Here each colour class is a plane matching. [...]
Thus C(n) ≥ n-1. Araujo [ADHNU] proved an upper bound of C(n) ∈ O(n^{3/2}). Conjecture.
C(n) ∈ O(n log n)." Original: G. Araujo, A. Dumitrescu, F. Hurtado, M. Noy, J. Urrutia, On the
chromatic number of some geometric type Kneser graphs, Comput. Geom. 32 (2005), 59-69,
https://doi.org/10.1016/j.comgeo.2004.10.003 .

**What was wrong.** The source has four variants A, B, C, D, each with its own conjecture. The
first statement was the conjunction of the four, so that the failure of one of them refuted the
whole. The conjecture of Variant B is false, by the known values for points in convex position
(R. Fabila-Monroy and D. R. Wood, arXiv:1105.4931), and the other three were not examined.

**What changed.** Only the conjecture of Variant C is stated, in the form C(n) ∈ O(n log n) of the
source. The other variants are left out for these reasons:
* Variant A, at most (1 - ε) n plane subgraphs, follows from the crossing families of linear size
  announced in arXiv:2610.38658 and from a lemma of Bose, Hurtado, Rivera-Campo and Wood: a set of n
  points with p pairwise crossing edges gives a partition into n - p plane trees.
* Variant B is false, as said above.
* Variant D, for the maximum D(n) over all point sets, is answered on the page itself: points in
  convex position already need a constant times n log n colours (A. Kostochka and J. Kratochvil,
  Discrete Math. 163 (1997), 299-305). Whether every point set needs more than linearly many
  colours is another question, which is not treated here.

Notes.
* P is a set of n points of the plane, no three on a line. The edges are the segments between two
  distinct points of P, written as unordered pairs.
* Two edges are disjoint if the closed segments have no common point. Edges with a common end are
  therefore not disjoint, and they get distinct colours.
* O(n log n) is read for all large n, with one constant K for all point sets.
* The best known bound for all point sets is of order n^{3/2}. A. Dumitrescu, J. Pach, M. Saghafian
  and A. Scott, arXiv:2507.10840, still give the problem as open.
-/

namespace OMA.S_opg_edge_colouring_geometric_complete_graphs_c2

open Filter

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- No three points of P are on a line. -/
def GeneralPosition (P : Finset Plane) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear ℝ {p, q, r}

/-- e is an edge of the complete geometric graph on P. -/
def IsEdge (P : Finset Plane) (e : Sym2 Plane) : Prop :=
  ¬ e.IsDiag ∧ ∀ p ∈ e, p ∈ P

/-- The closed segment of an edge. -/
def seg (e : Sym2 Plane) : Set Plane :=
  Sym2.lift ⟨fun p q => segment ℝ p q, fun p q => segment_symm ℝ p q⟩ e

/-- The edges of the complete geometric graph on P can be coloured with c colours such that two
distinct edges with a common point get distinct colours: each colour class is a plane matching. -/
def HasPlaneMatchingColouring (P : Finset Plane) (c : ℕ) : Prop :=
  ∃ col : Sym2 Plane → Fin c, ∀ e f : Sym2 Plane, IsEdge P e → IsEdge P f → e ≠ f →
    (seg e ∩ seg f).Nonempty → col e ≠ col f

/-- Variant C: O(n log n) colours are enough for every set of n points in general position. -/
theorem main :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset Plane, P.card = n → GeneralPosition P →
      ∃ c : ℕ, (c : ℝ) ≤ K * n * Real.log n ∧ HasPlaneMatchingColouring P c := by sorry

end OMA.S_opg_edge_colouring_geometric_complete_graphs_c2
