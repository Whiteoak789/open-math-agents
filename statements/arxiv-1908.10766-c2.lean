-- corrects: arxiv-1908.10766
import Mathlib

/-!
# The optimal double bubble for density r^p

Source: https://arxiv.org/abs/1908.10766 , J. Hirsch, K. Li, J. Petty and C. Xue, The Optimal Double
Bubble for Density r^p, Conjecture 3.2: "Consider ℝⁿ with density r^p for positive p. The
isoperimetric solution for two regions in space is the standard double bubble with singular sphere
passing through the origin, unique up to rotation."

**What was wrong.** The first statement was only Lemma 6.3: a radial map of the plane preserves area.

**What changed.** Conjecture 3.2 is stated, for every n ≥ 2, every p > 0 and all pairs of volumes.

Notes.
* As in Definition 2.3, a cluster is a pair of disjoint open sets with given weighted volumes, and
  its cost is the weighted area of the union of the boundaries. The area is the Hausdorff measure of
  dimension n - 1; the normalization of this measure plays no role for minimizers.
* The singular sphere S has the center c and the radius ‖c‖, and lies in the hyperplane through c
  orthogonal to the unit vector u, where c is orthogonal to u. So S passes through the origin.
* For a point x let s be its coordinate along u from c, and h its distance to the axis. The argument
  of (i‖c‖ - ζ) / (i‖c‖ + ζ), ζ = s + i h, is constant exactly on the spherical caps with boundary S
  (0 on the flat disc), and the difference of two values is the angle at which the two caps meet
  along S. So the standard double bubble, three caps that meet at 120 degrees, is given by the values
  α - 2π/3, α, α + 2π/3, where |α| < π/3 makes both regions bounded.
* By Proposition 3.1 there is, for two given volumes, exactly one such bubble up to rotation. The
  statement says that these bubbles are minimizers, and that each minimizer is one of them. The
  second part is up to sets of measure 0, since one can take a point away from an open region.
* Known: the single bubble (W. Boyer et al.), and that the bubble of the conjecture is in
  equilibrium. Numerical support: https://arxiv.org/abs/2309.17159 , https://arxiv.org/abs/2407.07122 .
-/

namespace OMA.S_arxiv_1908_10766_c2

open MeasureTheory

/-- The space `ℝⁿ`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The volume of `E` for the density `r ^ p`. -/
noncomputable def weightedVolume {n : ℕ} (p : ℝ) (E : Set (Space n)) : ENNReal :=
  ∫⁻ x in E, ENNReal.ofReal (‖x‖ ^ p)

/-- The perimeter of the cluster `(E₁, E₂)` for the density `r ^ p`. -/
noncomputable def clusterPerimeter {n : ℕ} (p : ℝ) (E₁ E₂ : Set (Space n)) : ENNReal :=
  ∫⁻ x in frontier E₁ ∪ frontier E₂, ENNReal.ofReal (‖x‖ ^ p) ∂(Measure.hausdorffMeasure ((n : ℝ) - 1))

/-- `(E₁, E₂)` is a cluster with the weighted volumes `V₁` and `V₂`. -/
def IsCluster {n : ℕ} (p V₁ V₂ : ℝ) (E₁ E₂ : Set (Space n)) : Prop :=
  IsOpen E₁ ∧ IsOpen E₂ ∧ Disjoint E₁ E₂ ∧
    weightedVolume p E₁ = ENNReal.ofReal V₁ ∧ weightedVolume p E₂ = ENNReal.ofReal V₂

/-- `(E₁, E₂)` is an isoperimetric cluster for the weighted volumes `V₁` and `V₂`. -/
def IsIsoperimetric {n : ℕ} (p V₁ V₂ : ℝ) (E₁ E₂ : Set (Space n)) : Prop :=
  IsCluster p V₁ V₂ E₁ E₂ ∧
    ∀ G₁ G₂ : Set (Space n), IsCluster p V₁ V₂ G₁ G₂ →
      clusterPerimeter p E₁ E₂ ≤ clusterPerimeter p G₁ G₂

/-- The complex number `s + i h` of a point `x`, where `s` is the coordinate along the axis
`c + ℝ u` and `h` is the distance to the axis. -/
noncomputable def profile {n : ℕ} (c u x : Space n) : ℂ :=
  ⟨inner ℝ u (x - c), ‖x - c - (inner ℝ u (x - c) : ℝ) • u‖⟩

/-- The angle that is constant on each spherical cap with boundary the singular sphere. -/
noncomputable def capAngle {n : ℕ} (c u x : Space n) : ℝ :=
  Complex.arg ((Complex.I * (‖c‖ : ℂ) - profile c u x) / (Complex.I * (‖c‖ : ℂ) + profile c u x))

/-- The points that are not on the singular sphere and whose angle is between `a` and `b`. -/
def capRegion {n : ℕ} (c u : Space n) (a b : ℝ) : Set (Space n) :=
  {x | profile c u x ≠ Complex.I * (‖c‖ : ℂ) ∧ a < capAngle c u x ∧ capAngle c u x < b}

/-- `(B₁, B₂)` is a standard double bubble whose singular sphere passes through the origin. -/
def IsStandardBubbleThroughOrigin {n : ℕ} (B₁ B₂ : Set (Space n)) : Prop :=
  ∃ (c u : Space n) (α : ℝ), c ≠ 0 ∧ ‖u‖ = 1 ∧ inner ℝ u c = 0 ∧ |α| < Real.pi / 3 ∧
    B₁ = capRegion c u (α - 2 * Real.pi / 3) α ∧ B₂ = capRegion c u α (α + 2 * Real.pi / 3)

theorem main : ∀ (n : ℕ) (p V₁ V₂ : ℝ), 2 ≤ n → 0 < p → 0 < V₁ → 0 < V₂ →
    (∀ B₁ B₂ : Set (Space n), IsStandardBubbleThroughOrigin B₁ B₂ → IsCluster p V₁ V₂ B₁ B₂ →
      IsIsoperimetric p V₁ V₂ B₁ B₂) ∧
    (∀ E₁ E₂ : Set (Space n), IsIsoperimetric p V₁ V₂ E₁ E₂ →
      ∃ B₁ B₂ : Set (Space n), IsStandardBubbleThroughOrigin B₁ B₂ ∧
        E₁ =ᵐ[volume] B₁ ∧ E₂ =ᵐ[volume] B₂) := by sorry

end OMA.S_arxiv_1908_10766_c2
