-- corrects: oeis-a081314
import Mathlib

/-!
# A081314 — Symmetries of volume-maximizing inscribed polyhedra

Source: https://oeis.org/A081314

The points lie on the unit sphere in Euclidean three-space. Compare all
n-point configurations by volume of their convex hull and break ties by
maximal symmetry order. A permutation preserving the full distance matrix
counts reflections as well as rotations. For a full-dimensional configuration
it extends uniquely to an ambient isometry, which fixes the circumcenter.

The target includes the conjectural terms from n = 9 and the continuation
through n = 50 in the comments. For n = 4 through 27 I counted permutations
of the published candidate coordinates preserving all distances to 0.0001.
All 24 orders matched, beginning 24, 12, 48, 20, 8, 12, 16, 4, 120.
This numerical check does not establish maximality.
Coordinates: https://www.randomwalk.de/sphere/volmax/volmax.zip
-/

namespace OMA.S_oeis_a081314_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)

def admissible {n : ℕ} (p : Fin n → Space) : Prop :=
  Function.Injective p ∧ ∀ i, ‖p i‖ = 1

noncomputable def vol {n : ℕ} (p : Fin n → Space) :=
  MeasureTheory.volume (convexHull ℝ (Set.range p))

noncomputable def symOrder {n : ℕ} (p : Fin n → Space) : ℕ :=
  {σ : Equiv.Perm (Fin n) | ∀ i j, dist (p (σ i)) (p (σ j)) = dist (p i) (p j)}.ncard

def best (n k : ℕ) : Prop :=
  ∃ p : Fin n → Space, admissible p ∧ symOrder p = k ∧
    ∀ q : Fin n → Space, admissible q →
      vol q ≤ vol p ∧ (vol q = vol p → symOrder q ≤ k)

def proposed : List ℕ :=
  [12, 16, 4, 120, 4, 24, 12, 24, 4, 6, 2, 8, 2, 4, 6, 4, 2, 2, 20,
   12, 6, 2, 6, 120, 2, 4, 4, 2, 20, 4, 12, 24, 12, 20, 4, 8, 2, 2, 2, 4, 1, 24]

theorem main :
    ∀ i : Fin proposed.length, best (i.val + 9) (proposed.get i) := by sorry

end OMA.S_oeis_a081314_c2
