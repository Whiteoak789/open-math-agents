-- corrects: wp-albertson-conjecture
import Mathlib

/-!
# Albertson conjecture

Source: https://en.wikipedia.org/wiki/Albertson_conjecture , first section: "if a graph can be drawn
with fewer crossings than K_n, then, according to the conjecture, it may be colored with fewer than
n colors." So among all graphs with chromatic number n the complete graph on n vertices has the
smallest crossing number.

**What was wrong.** The old statement counted the points of the plane where edges cross, not the
crossings. All edges can be led through one common point. So every graph had crossing number 0 or 1,
and the claim was only the four colour theorem.

**What changed.** A crossing is now a pair of distinct edges together with a common point. If k
edges pass through one point, this point gives k (k - 1) / 2 crossings.

Notes.
* A drawing places the vertices at distinct points and draws each edge as a continuous curve between
  its ends. The curve meets no vertex except at its two ends.
* This count gives the usual crossing number. In a small disc around a point that k edges share, the
  edges can be redrawn so that each pair crosses at most once there and no three meet. A point where
  two edges only touch can be removed in the same way, and a loop of a curve with itself can be cut.
* The crossing number is taken in the extended natural numbers. Every finite graph has a drawing
  with finitely many crossings, for example with straight edges.
* The vertex type is finite, as in the source. For n ≤ 4 the claim is trivial, for n = 5 it is the
  four colour theorem, and by the source it is known for n ≤ 18.
* Status: the source calls the conjecture unproven. Newer preprints treat n ≤ 29
  (https://arxiv.org/abs/2609.04771), and https://arxiv.org/abs/2609.01682 (v3, October 2026) claims
  a computer-assisted proof for all n. That claim has not been checked here.
-/

namespace OMA.S_wp_albertson_conjecture_c2

/-- A drawing of a simple graph in the plane. -/
structure Drawing {V : Type} (G : SimpleGraph V) where
  /-- The points of the vertices. -/
  pos : V → ℝ × ℝ
  /-- The curves of the edges. -/
  curve : G.edgeSet → C(unitInterval, ℝ × ℝ)
  /-- Distinct vertices have distinct points. -/
  pos_injective : Function.Injective pos
  /-- The curve of an edge joins the points of its two ends. -/
  ends : ∀ e : G.edgeSet, Sym2.map pos e.1 = s(curve e 0, curve e 1)
  /-- Between its ends a curve meets no vertex. -/
  avoids : ∀ (e : G.edgeSet) (t : unitInterval), t ≠ 0 → t ≠ 1 → ∀ v : V, curve e t ≠ pos v

/-- The crossings of a drawing: an unordered pair of distinct edges, and a point of both curves
which is not the point of a vertex. -/
def Drawing.crossings {V : Type} {G : SimpleGraph V} (d : Drawing G) :
    Set (Sym2 G.edgeSet × (ℝ × ℝ)) :=
  {c | ∃ e f : G.edgeSet, e ≠ f ∧ c.1 = s(e, f) ∧ c.2 ∈ Set.range (d.curve e) ∧
    c.2 ∈ Set.range (d.curve f) ∧ c.2 ∉ Set.range d.pos}

/-- The crossing number: the least number of crossings of a drawing. -/
noncomputable def crossingNumber {V : Type} (G : SimpleGraph V) : ℕ∞ :=
  ⨅ d : Drawing G, d.crossings.encard

/-- **Albertson's conjecture.** A finite graph with chromatic number n has at least the crossing
number of the complete graph on n vertices. -/
theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (n : ℕ),
    G.chromaticNumber = (n : ℕ∞) →
    crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G := by
  sorry

end OMA.S_wp_albertson_conjecture_c2
