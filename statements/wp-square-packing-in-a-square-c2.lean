-- corrects: wp-square-packing-in-a-square
import Mathlib

/-!
# Twelve unit squares do not fit in a square of side less than 4

Source: https://en.wikipedia.org/wiki/Square_packing: "The smallest unresolved case is n = 12. It is
known that 12 unit squares cannot be packed in a square of side length less than 3.9715. By contrast,
the tightest known packing of 12 squares is inside a square of side length 4, in three rows of four."

**What was wrong.** The statement allowed only the squares with sides parallel to the sides of the
container. That case is easy. In the problem the squares may be turned by any angle.

**What changed.** Each unit square has its own angle. The smallest unresolved case, n = 12, is stated,
with the answer that the known packing in a square of side 4 is optimal.

Notes.
* A unit square is given by a corner (x, y) and an angle θ: it is the set of the points
  (x, y) + s (cos θ, sin θ) + t (-sin θ, cos θ) with 0 ≤ s, t ≤ 1. Its interior is given by 0 < s, t < 1.
* The squares lie in [0, a] × [0, a] and have pairwise disjoint interiors. Contact is allowed.
* Side 4 is enough (three rows of four), so the statement says that 4 is the smallest side.
-/

namespace OMA.S_wp_square_packing_in_a_square_c2

/-- The point with coordinates `s`, `t` in the unit square with corner `(x, y)` and angle `θ`. -/
noncomputable def point (x y θ s t : ℝ) : ℝ × ℝ :=
  (x + s * Real.cos θ - t * Real.sin θ, y + s * Real.sin θ + t * Real.cos θ)

/-- The closed unit square with corner `(x, y)` and angle `θ`. -/
def square (x y θ : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, z = point x y θ s t}

/-- The interior of the unit square with corner `(x, y)` and angle `θ`. -/
def openSquare (x y θ : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1, z = point x y θ s t}

/-- `n` unit squares can be packed in a square of side `a`. -/
def Packs (n : ℕ) (a : ℝ) : Prop :=
  ∃ x y θ : Fin n → ℝ,
    (∀ i, square (x i) (y i) (θ i) ⊆ Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) a) ∧
    ∀ i j, i ≠ j → Disjoint (openSquare (x i) (y i) (θ i)) (openSquare (x j) (y j) (θ j))

/-- Twelve unit squares cannot be packed in a square of side less than 4. -/
theorem main : ∀ a : ℝ, Packs 12 a → 4 ≤ a := by sorry

end OMA.S_wp_square_packing_in_a_square_c2
