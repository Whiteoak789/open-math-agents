-- corrects: arxiv-2111.08218
import Mathlib

/-!
# The tightest form of the knot 8_19 is not the smallest

Source: https://arxiv.org/abs/2111.08218 (v1; J. Knot Theory Ramifications 31, 2022), A. R. Klotz,
*The tightest knot is not necessarily the smallest*. Abstract: the note looks for counterexamples "to
the conjecture that the ideal form of a knot, that which minimizes its contour length while respecting
a no-overlap constraint, also minimizes the volume of the knot, as determined by its convex hull", and
finds by computation "that 8_19 has a non-ideal global minimum in its convex hull volume even when the
thickness of its tube is taken into account".

**What was wrong.** The statement gave an example with knots on the cubic lattice, where the length is
a number of lattice steps. The source is about smooth ropes in space.

**What changed.** The claim of the source for 8_19 is stated for closed curves in space with a tube of
radius 1 around them. The source supports it with numerical annealing and says that it depends on how
close these curves are to the true ideal form, so a proof is open.

Notes.
* The no-overlap constraint for a tube of radius 1 is that the circle through any three points of the
  curve has radius at least 1 (Gonzalez and Maddocks). By Heron's formula this is the polynomial
  inequality in `IsThick`, where a, b, c are the three distances.
* 8_19 is the torus knot T(3, 4). `torusCurve` is its usual curve on a torus.
* Two curves have the same type when a homeomorphism of space takes one to the other. This also joins
  mirror images, which have the same lengths and volumes.
* The volume is that of the convex hull of the closed tube, the "tube hull volume" of the source.
-/

namespace OMA.S_arxiv_2111_08218_c2

open MeasureTheory

/-- Euclidean space of dimension three. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A closed curve without self-intersections, with period 1. -/
def IsClosedCurve (γ : ℝ → Space) : Prop :=
  Continuous γ ∧ (∀ s, γ (s + 1) = γ s) ∧ Set.InjOn γ (Set.Ico 0 1)

/-- The circle through any three points of the curve has radius at least 1. -/
def IsThick (γ : ℝ → Space) : Prop :=
  ∀ x ∈ Set.range γ, ∀ y ∈ Set.range γ, ∀ z ∈ Set.range γ, x ≠ y → y ≠ z → x ≠ z →
    2 * (dist x y ^ 2 * dist y z ^ 2 + dist y z ^ 2 * dist x z ^ 2 + dist x z ^ 2 * dist x y ^ 2) -
        (dist x y ^ 4 + dist y z ^ 4 + dist x z ^ 4) ≤
      dist x y ^ 2 * dist y z ^ 2 * dist x z ^ 2

/-- The two curves have the same knot type, up to mirror image. -/
def SameType (γ δ : ℝ → Space) : Prop :=
  ∃ h : Space ≃ₜ Space, h '' Set.range γ = Set.range δ

/-- The length of one period. -/
noncomputable def length (γ : ℝ → Space) : ENNReal := eVariationOn γ (Set.Icc 0 1)

/-- A shortest curve of its knot type with a tube of radius 1. -/
def IsIdeal (γ : ℝ → Space) : Prop :=
  IsClosedCurve γ ∧ IsThick γ ∧
    ∀ δ : ℝ → Space, IsClosedCurve δ → IsThick δ → SameType γ δ → length γ ≤ length δ

/-- The volume of the convex hull of the tube of radius 1. -/
noncomputable def tubeHullVolume (γ : ℝ → Space) : ENNReal :=
  volume (convexHull ℝ (Metric.cthickening 1 (Set.range γ)))

/-- The torus knot T(3, 4), which is the knot 8_19. -/
noncomputable def torusCurve (s : ℝ) : Space :=
  !₂[(2 + Real.cos (8 * Real.pi * s)) * Real.cos (6 * Real.pi * s),
     (2 + Real.cos (8 * Real.pi * s)) * Real.sin (6 * Real.pi * s),
     Real.sin (8 * Real.pi * s)]

/-- No ideal form of 8_19 has the least tube hull volume of its knot type. -/
theorem main : ∀ γ : ℝ → Space, IsIdeal γ → SameType torusCurve γ →
    ∃ δ : ℝ → Space, IsClosedCurve δ ∧ IsThick δ ∧ SameType torusCurve δ ∧
      tubeHullVolume δ < tubeHullVolume γ := by sorry

end OMA.S_arxiv_2111_08218_c2
