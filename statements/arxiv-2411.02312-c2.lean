-- corrects: arxiv-2411.02312
import Mathlib

/-!
# The Abramovich-Bertram formula for combinatorial Göttsche-Schroeter invariants

Source: https://arxiv.org/abs/2411.02312 (version 1), Section 4.2.2, Conjecture 4.16
(Abramovich-Bertram formula): "Let a, b ∈ ℕ and g ⩾ 0. For any s ⩾ 0 one has
G_g(Δ⁰_{a,a+b}, s) = ∑_{j=0}^{a} binom(b+2j, j) G_g(Δ²_{a-j,b+2j}, s)."

**What was wrong.** The statement was Lemma 3.2 of the source, a proved identity of quantum
integers. The invariants did not appear.

**What changed.** Conjecture 4.16 is stated with the definitions of the source: floor diagrams
(Definition 2.3), markings (Definition 2.5), the refined multiplicity (Definition 2.7) and the
invariant (Definition 3.4).

Notes.
* Δⁿ_{a,b} is the trapezoid with vertices (0, 0), (0, a), (b, a), (an + b, 0) (Figure 18). A floor
  diagram with this Newton polygon has a vertices, all of divergence n + 0 = n, and has an + b
  sources and b sinks. Since all values of L and R are equal, L and R carry no information.
* A marking numbers the vertices and the edges increasingly. So a marked floor diagram up to
  isomorphism is the list of its elements in this order. An element is a vertex, or an edge with
  its weight and its two ends, where a missing end stands for infinity. The graph is acyclic since
  the edges go from smaller to larger numbers.
* The number of elements is y - 1 + g, with y = a(n + 2) + 2b the number of boundary points. For a
  connected graph with a vertices, an + b sources and b sinks this says that the genus is g.
* The invariant does not depend on the pairing of order s (Theorem 3.3 of the source). We take the
  pairing {1, 2}, ..., {2s - 1, 2s}, as the source does in Section 4.1. The positions start at 0
  here, so the pairs are {2i, 2i + 1} with i < s. A pairing of order s exists if and only if
  2s ≤ y - 1 + g. This number is 4a + 2b - 1 + g for all polygons in the formula.
* The invariants are Laurent polynomials in q. We write y for the square root of q and ask for
  equality at all real y > 0, which is the same as equality of Laurent polynomials.
* There are finitely many marked floor diagrams of each kind, since no weight is larger than the
  number of sources. So the finsum is the sum of the source.
* Without vertices (j = a) there is no diagram if a > 0, and the term is 0, as in the examples of
  the source. For a = 0 both sides are the same.
* The source recalls that the formula is known for s = 0 and for g = 0. A program with the same
  definitions gives the values of Examples 4.2, 4.3, 4.5, 4.6 and 4.8 and confirms the formula in
  small cases.
-/

namespace OMA.S_arxiv_2411_02312_c2

/-- An element of a marked floor diagram with N elements: a vertex, or an edge with a weight, the
vertex that it leaves and the vertex that it enters (none for infinity). -/
inductive Element (N : ℕ) : Type
  | vertex : Element N
  | edge (w : ℕ) (source target : Option (Fin N)) : Element N

variable {N : ℕ}

/-- The element is an edge that leaves the vertex v. -/
def Element.Leaves (x : Element N) (v : Fin N) : Prop :=
  ∃ w t, x = Element.edge w (some v) t

/-- The element is an edge that enters the vertex v. -/
def Element.Enters (x : Element N) (v : Fin N) : Prop :=
  ∃ w s, x = Element.edge w s (some v)

/-- The weight of an edge, and 0 for a vertex. -/
def Element.weight : Element N → ℕ
  | Element.vertex => 0
  | Element.edge w _ _ => w

/-- The condition on one element at the position p: the weight of an edge is positive, it has at
least one end at a vertex, its ends are vertices, the edge comes after the vertex that it leaves and
before the vertex that it enters, and an infinite edge has weight 1. -/
def IsValidAt (D : Fin N → Element N) (p : Fin N) : Prop :=
  ∀ w s t, D p = Element.edge w s t →
    0 < w ∧ (s ≠ none ∨ t ≠ none) ∧ ((s = none ∨ t = none) → w = 1) ∧
      (∀ v, s = some v → D v = Element.vertex ∧ v < p) ∧
      (∀ v, t = some v → D v = Element.vertex ∧ p < v)

open Classical in
/-- The weight entering v minus the weight leaving v. -/
noncomputable def divergence (D : Fin N → Element N) (v : Fin N) : ℤ :=
  (∑ p, if (D p).Enters v then ((D p).weight : ℤ) else 0) -
    ∑ p, if (D p).Leaves v then ((D p).weight : ℤ) else 0

/-- D is a marked floor diagram with Newton polygon the trapezoid with parameters n, a, b. -/
def IsMarkedFloorDiagram (n a b : ℕ) (D : Fin N → Element N) : Prop :=
  (∀ p, IsValidAt D p) ∧
  Nat.card {p // D p = Element.vertex} = a ∧
  Nat.card {p // ∃ w t, D p = Element.edge w none t} = a * n + b ∧
  Nat.card {p // ∃ w s, D p = Element.edge w s none} = b ∧
  (∀ v, D v = Element.vertex → divergence D v = n) ∧
  (SimpleGraph.fromRel fun p v => (D p).Leaves v ∨ (D p).Enters v).Connected

/-- The quantum integer [k] at the square root y of q. -/
noncomputable def qint (k : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, y ^ ((k : ℤ) - 1 - 2 * i)

open Classical in
/-- The factor of a pair of elements x and z at the positions p and r: [w](q²) for an edge and an
adjacent vertex, [w][w'][w + w']/[2] for two edges that leave or enter the same vertex, and 0 if the
marking is not compatible with the pair. -/
noncomputable def pairFactor (y : ℝ) (p r : Fin N) (x z : Element N) : ℝ :=
  if z = Element.vertex ∧ (x.Leaves r ∨ x.Enters r) then qint x.weight (y ^ 2)
  else if x = Element.vertex ∧ (z.Leaves p ∨ z.Enters p) then qint z.weight (y ^ 2)
  else if ∃ v, (x.Leaves v ∧ z.Leaves v) ∨ (x.Enters v ∧ z.Enters v) then
    qint x.weight y * qint z.weight y * qint (x.weight + z.weight) y / qint 2 y
  else 0

open Classical in
/-- The factor of an element that is in no pair: [w]² for an edge, and 1 for a vertex. -/
noncomputable def singleFactor (y : ℝ) (x : Element N) : ℝ :=
  if x = Element.vertex then 1 else qint x.weight y ^ 2

/-- The refined multiplicity for the pairs {2i, 2i + 1} with i < s. -/
noncomputable def multiplicity (s : ℕ) (hs : 2 * s ≤ N) (y : ℝ) (D : Fin N → Element N) : ℝ :=
  (∏ i : Fin s,
      let p : Fin N := ⟨2 * i.1, by have := i.2; omega⟩
      let r : Fin N := ⟨2 * i.1 + 1, by have := i.2; omega⟩
      pairFactor y p r (D p) (D r)) *
    ∏ p : Fin N, if 2 * s ≤ p.1 then singleFactor y (D p) else 1

/-- The sum of the multiplicities of the marked floor diagrams with N elements. For N = y - 1 + g
this is the invariant of genus g of the trapezoid with parameters n, a, b. -/
noncomputable def invariant (N n a b s : ℕ) (hs : 2 * s ≤ N) (y : ℝ) : ℝ :=
  ∑ᶠ D ∈ {D : Fin N → Element N | IsMarkedFloorDiagram n a b D}, multiplicity s hs y D

/-- The Abramovich-Bertram formula in any genus. -/
theorem main : ∀ (a b g s : ℕ) (hs : 2 * s ≤ 4 * a + 2 * b - 1 + g) (y : ℝ), 0 < y →
    invariant (4 * a + 2 * b - 1 + g) 0 a (a + b) s hs y =
      ∑ j ∈ Finset.range (a + 1), ((b + 2 * j).choose j : ℝ) *
        invariant (4 * a + 2 * b - 1 + g) 2 (a - j) (b + 2 * j) s hs y := by
  sorry

end OMA.S_arxiv_2411_02312_c2
