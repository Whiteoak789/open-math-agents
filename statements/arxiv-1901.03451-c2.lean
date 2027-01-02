-- corrects: arxiv-1901.03451
import Mathlib

/-!
# The consistency gap of tournaments is non-decreasing

Source: https://arxiv.org/abs/1901.03451 (Intrinsic linking and knotting in tournaments),
abstract and Section 10: "We define the consistency gap, denoted cg(n), as m' - m where K_m is the
smallest intrinsically n-linked complete graph, and m' is the number of vertices in the smallest
tournament that is intrinsically n-linked as a directed graph. [...] We conjecture the consistency
gap to be non-decreasing in n."

**What was wrong.** The statement was a count of edges between the two neighbourhoods of a vertex
in a regular tournament on 7 vertices, a step of the proof of Theorem 2.2.

**What changed.** The conjecture on the consistency gap is stated, for all n ≥ 2.

Notes.
* A directed graph is intrinsically n-linked as a directed graph when every embedding in the
  3-sphere contains n disjoint cycles, each with a consistent orientation, that form a non-split
  link. For the complete graph the orientation condition is dropped: the relation D below is then
  the inequality of vertices.
* Embeddings are polygonal, as usual for spatial graphs (tame embeddings), and lie in R^3, which is
  the 3-sphere without a point. Each edge is a simple polygonal arc, and two edges meet at their
  common end points only. An embedding of a tournament on m vertices is an embedding of K_m.
* A link is split when a topological 2-sphere in its complement separates two of its components.
* cg(2) = 2 and cg(3) ≤ 13 by the source (Corollaries 10.1 and 10.2). The two sets of numbers of
  vertices below are nonempty for each n ≥ 2 by Proposition 7.3 and the smaller cases of the source.
  The difference is taken in the integers.
-/

namespace OMA.S_arxiv_1901_03451_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A is a simple polygonal arc from x to y. -/
def IsArc (A : Set Space) (x y : Space) : Prop :=
  ∃ (k : ℕ) (p : ℕ → Space), 1 ≤ k ∧ p 0 = x ∧ p k = y ∧
    A = {q | ∃ i < k, q ∈ segment ℝ (p i) (p (i + 1))} ∧
    (∀ i < k, p i ≠ p (i + 1)) ∧
    ∀ i j, i < j → j < k → ∀ q ∈ segment ℝ (p i) (p (i + 1)),
      q ∈ segment ℝ (p j) (p (j + 1)) → j = i + 1 ∧ q = p j

/-- A polygonal embedding of the complete graph on m vertices: the places of the vertices and
the arcs of the edges. -/
def IsEmbedding {m : ℕ} (pos : Fin m → Space) (arc : Fin m → Fin m → Set Space) : Prop :=
  Function.Injective pos ∧
  (∀ a b, a ≠ b → arc a b = arc b a ∧ IsArc (arc a b) (pos a) (pos b)) ∧
  ∀ a b c d, a ≠ b → c ≠ d → s(a, b) ≠ s(c, d) → ∀ q ∈ arc a b, q ∈ arc c d →
    ∃ e, (e = a ∨ e = b) ∧ (e = c ∨ e = d) ∧ q = pos e

/-- A topological 2-sphere in the complement of the sets K_i separates two of them. -/
def IsSplit {n : ℕ} (K : Fin n → Set Space) : Prop :=
  ∃ f : Metric.sphere (0 : Space) 1 → Space, Continuous f ∧ Function.Injective f ∧
    (∀ i, Disjoint (Set.range f) (K i)) ∧
    ∃ i j, ∀ x ∈ K i, ∀ y ∈ K j, ¬ JoinedIn (Set.range f)ᶜ x y

/-- Every embedding contains n disjoint cycles, each along the relation D, that form a
non-split link. A cycle has the length l + 3 and is indexed cyclically by Fin (l + 3). -/
def IntrinsicallyLinked (n m : ℕ) (D : Fin m → Fin m → Prop) : Prop :=
  ∀ (pos : Fin m → Space) (arc : Fin m → Fin m → Set Space), IsEmbedding pos arc →
    ∃ (l : Fin n → ℕ) (c : (i : Fin n) → Fin (l i + 3) → Fin m),
      (∀ i, Function.Injective (c i)) ∧
      (∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))) ∧
      (∀ i t, D (c i t) (c i (t + 1))) ∧
      ¬ IsSplit (fun i => ⋃ t, arc (c i t) (c i (t + 1)))

/-- D is a tournament: exactly one of D a b and D b a for a ≠ b, and no loop. -/
def IsTournament {m : ℕ} (D : Fin m → Fin m → Prop) : Prop :=
  (∀ a, ¬ D a a) ∧ ∀ a b, a ≠ b → (D a b ↔ ¬ D b a)

/-- The number of vertices of the smallest intrinsically n-linked complete graph. -/
noncomputable def completeOrder (n : ℕ) : ℕ :=
  sInf {m | IntrinsicallyLinked n m (fun a b => a ≠ b)}

/-- The number of vertices of the smallest tournament that is intrinsically n-linked. -/
noncomputable def tournamentOrder (n : ℕ) : ℕ :=
  sInf {m | ∃ D : Fin m → Fin m → Prop, IsTournament D ∧ IntrinsicallyLinked n m D}

/-- The consistency gap. -/
noncomputable def cg (n : ℕ) : ℤ := (tournamentOrder n : ℤ) - completeOrder n

/-- The consistency gap is non-decreasing. -/
theorem main : ∀ n : ℕ, 2 ≤ n → cg n ≤ cg (n + 1) := by
  sorry

end OMA.S_arxiv_1901_03451_c2
