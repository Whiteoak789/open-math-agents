-- corrects: arxiv-2008.05389-c2
import Mathlib

/-!
# Generic ergodicity of physical billiards in polygons

Source: https://arxiv.org/abs/2008.05389 (Hassan Attarchi and Leonid A. Bunimovich, *Bridge to
Hyperbolic Polygonal Billiards*), the conjecture after Theorem 3.4: "We conjecture that in fact
generically a physical billiard in polygon is ergodic for any radius of a moving particle (which is
of course not that large that the particle cannot move within a polygon)."

**What was wrong.** The statement was the remark that the centre of a disc in a convex polygon moves
in a smaller convex polygon. No billiard dynamics and no ergodicity were stated.

**What changed.** The conjecture itself is stated.

Notes.
* A physical billiard is the motion of a disc of radius r > 0 with unit speed and elastic
  reflections at the boundary, and it is followed by the centre of the disc, as in Section 3 of the
  source. The centre moves in the set of points of the polygon at distance at least r from the
  boundary. At a collision the disc touches the boundary at one point y, and the velocity is
  reflected in the line orthogonal to the vector from y to the centre. This covers both the flat
  parts and the arcs of circles of radius r that come from the reflex angles.
* Generic is meant in the topological sense, as in the source. The source shows that the polygons
  with a reflex angle are an open dense set of polygons. So the statement is about a residual set in
  the space of simple polygons with n vertices that are not convex, for each n, with the
  topology given by the vertices.
* The radius is such that the set of positions of the centre is connected and not empty. If the disc
  is too large to pass from one part of the polygon to another, then the billiard is clearly not
  ergodic.
* Motions that meet a corner or touch an arc tangentially are not continued. They have measure zero.
* Ergodic: a measurable set of positions and velocities that is invariant along all motions has
  measure zero or has a complement of measure zero, for area times the length on the unit circle.
-/

open MeasureTheory

namespace OMA.S_arxiv_2008_05389_c3

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed polygonal line with the given vertices. -/
def boundary {n : ℕ} (p : Fin (n + 3) → Plane) : Set Plane :=
  ⋃ i, segment ℝ (p i) (p (i + 1))

/-- The polygonal line is simple: the vertices are distinct, two consecutive sides meet only in
their common vertex, and two other sides do not meet. -/
def IsSimple {n : ℕ} (p : Fin (n + 3) → Plane) : Prop :=
  Function.Injective p ∧
  (∀ i, segment ℝ (p i) (p (i + 1)) ∩ segment ℝ (p (i + 1)) (p (i + 1 + 1)) = {p (i + 1)}) ∧
  (∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
    Disjoint (segment ℝ (p i) (p (i + 1))) (segment ℝ (p j) (p (j + 1))))

/-- The open region inside the polygonal line. -/
def inside {n : ℕ} (p : Fin (n + 3) → Plane) : Set Plane :=
  {x | x ∉ boundary p ∧ Bornology.IsBounded (connectedComponentIn (boundary p)ᶜ x)}

/-- The positions of the centre of a disc of radius r that does not touch the boundary. -/
def table {n : ℕ} (p : Fin (n + 3) → Plane) (r : ℝ) : Set Plane :=
  {x | x ∈ inside p ∧ r < Metric.infDist x (boundary p)}

/-- A motion of the centre of the disc for all times, with position x t and velocity v t. Near every
time t the motion is free before t, with velocity w, and free after t. Either the disc does
not touch the boundary at time t and the velocity does not change, or the disc touches the boundary
in exactly one point y and the velocity is reflected. At a collision v t is the velocity after it. -/
def IsMotion {n : ℕ} (p : Fin (n + 3) → Plane) (r : ℝ) (x v : ℝ → Plane) : Prop :=
  ∀ t : ℝ, x t ∈ inside p ∧ ‖v t‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ w : Plane,
    (∀ s ∈ Set.Ico (t - ε) t, x s = x t + (s - t) • w ∧ v s = w) ∧
    (∀ s ∈ Set.Ico t (t + ε), x s = x t + (s - t) • v t ∧ v s = v t) ∧
    ((r < Metric.infDist (x t) (boundary p) ∧ v t = w) ∨
      (Metric.infDist (x t) (boundary p) = r ∧ ∃ y ∈ boundary p, dist (x t) y = r ∧
        (∀ z ∈ boundary p, dist (x t) z = r → z = y) ∧
        inner ℝ (x t - y) w < 0 ∧
        v t = w - (2 * inner ℝ (x t - y) w / r ^ 2) • (x t - y)))

/-- The unit vector with angle θ. -/
noncomputable def direction (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

/-- The measure of a set of positions and velocities: area times length on the unit circle. -/
noncomputable def phaseMeasure {n : ℕ} (p : Fin (n + 3) → Plane) (r : ℝ)
    (A : Set (Plane × Plane)) : ENNReal :=
  ((volume : Measure Plane).prod (volume : Measure ℝ))
    {q | q.1 ∈ table p r ∧ q.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ (q.1, direction q.2) ∈ A}

/-- The billiard of a disc of radius r in the polygon is ergodic. -/
def IsErgodicBilliard {n : ℕ} (p : Fin (n + 3) → Plane) (r : ℝ) : Prop :=
  ∀ A : Set (Plane × Plane), MeasurableSet A →
    (∀ x v : ℝ → Plane, IsMotion p r x v → ∀ t : ℝ, ((x 0, v 0) ∈ A ↔ (x t, v t) ∈ A)) →
    phaseMeasure p r A = 0 ∨ phaseMeasure p r Aᶜ = 0

/-- For generic simple polygons with a reflex angle, the billiard of a disc is ergodic for every
radius for which the set of positions of the centre is connected and not empty. -/
theorem main : ∀ n : ℕ,
    ∀ᶠ p in residual {p : Fin (n + 3) → Plane // IsSimple p ∧ ¬ Convex ℝ (inside p)},
      ∀ r : ℝ, 0 < r → IsConnected (table p.1 r) → IsErgodicBilliard p.1 r := by sorry

end OMA.S_arxiv_2008_05389_c3
