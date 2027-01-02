-- corrects: arxiv-2302.13040
import Mathlib

/-!
# The isosceles right triangle minimises the lowest Dirac eigenvalue among right triangles

Source: T. Vu, Spectral inequality for Dirac right triangles, https://arxiv.org/abs/2302.13040
(version 1, 25 February 2023), Conjecture 2. Let λ_1(a,b) be the lowest positive eigenvalue of the
Dirac operator of mass m with infinite-mass boundary conditions on the triangle with vertices
(0,0), (a,0), (0,b). `Given any m >= 0`, (i) λ_1(a,b) >= λ_1(k,k) if ab = k^2, and
(ii) λ_1(a,b) >= λ_1(k,k) if a + b + sqrt(a^2 + b^2) = (2 + sqrt 2) k.

**What was wrong.** The test spinors were asked to satisfy `ContDiff ℝ ⊤` and to have compact
support. In the present Mathlib `⊤` means analytic there, and an analytic function with compact
support on the plane is zero. No test spinor was left, every eigenvalue was the infimum of the
empty set, that is 0, and the statement read 0 ≤ 0.

**What changed.** The test spinors are now smooth (C^∞), as in the source. Nothing else is
changed in the meaning: the square of λ_1 is the infimum of ‖Tψ‖² / ‖ψ‖² (equation 4), and by
Lemma 1 of the source the infimum may be taken over the smooth spinors with compact support
in the plane without the three vertices which satisfy the boundary conditions.

Notes. The boundary condition is ψ_2 = i (n_1 + i n_2) ψ_1 with the outward normal n (equation 3):
n = (0,-1), (-1,0) and (b,a)/sqrt(a^2+b^2) give the factors 1, -i and (-a + i b)/sqrt(a^2+b^2).
Since λ_1 is positive, comparing the squares is the same as comparing the eigenvalues. The like
question for rectangles is settled (the square is optimal, https://arxiv.org/abs/2612.22194); no
proof for right triangles was found.
-/

namespace OMA.S_arxiv_2302_13040_c2

open MeasureTheory

noncomputable section

/-- The plane. -/
abbrev Plane : Type := ℝ × ℝ

/-- The open right triangle with vertices (0,0), (a,0), (0,b). -/
def triangle (a b : ℝ) : Set Plane :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 / a + x.2 / b < 1}

/-- A function of class C^∞ on the plane. -/
def Smooth (u : Plane → ℂ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u

/-- The test spinors (u, v): smooth, with compact support away from the three vertices, and with
the infinite-mass boundary condition on the three open sides. -/
def Core (a b : ℝ) (u v : Plane → ℂ) : Prop :=
  Smooth u ∧ Smooth v ∧ HasCompactSupport u ∧ HasCompactSupport v ∧
    Disjoint (tsupport u ∪ tsupport v) ({(0, 0), (a, 0), (0, b)} : Set Plane) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) a, v (x, 0) = u (x, 0)) ∧
    (∀ y ∈ Set.Ioo (0 : ℝ) b, v (0, y) = -Complex.I * u (0, y)) ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      v (a * (1 - s), b * s) =
        (-(a : ℂ) + (b : ℂ) * Complex.I) / ((Real.sqrt (a ^ 2 + b ^ 2) : ℝ) : ℂ) *
          u (a * (1 - s), b * s)

/-- The square of the norm of the spinor (u, v) on the triangle. -/
def normSq (a b : ℝ) (u v : Plane → ℂ) : ℝ :=
  ∫ x in triangle a b, (‖u x‖ ^ 2 + ‖v x‖ ^ 2)

/-- The square of the norm of T(u, v), T being the Dirac operator (2) of mass m. -/
def diracNormSq (m a b : ℝ) (u v : Plane → ℂ) : ℝ :=
  ∫ x in triangle a b,
    (‖(m : ℂ) * u x - Complex.I *
        (fderiv ℝ v x (1, 0) - Complex.I * fderiv ℝ v x (0, 1))‖ ^ 2 +
      ‖-(m : ℂ) * v x - Complex.I *
        (fderiv ℝ u x (1, 0) + Complex.I * fderiv ℝ u x (0, 1))‖ ^ 2)

/-- The square of the lowest positive eigenvalue λ_1(a,b), by the variational formula (4). -/
def eigenvalueSq (m a b : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u v : Plane → ℂ, Core a b u v ∧ 0 < normSq a b u v ∧
    r = diracNormSq m a b u v / normSq a b u v}

/-- Conjecture 2: among the right triangles of given area, and among those of given perimeter,
the isosceles one has the smallest λ_1. -/
theorem main :
    ∀ (m a b k : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k),
    (a * b = k ^ 2 → eigenvalueSq m k k ≤ eigenvalueSq m a b) ∧
    (a + b + Real.sqrt (a ^ 2 + b ^ 2) = (2 + Real.sqrt 2) * k →
      eigenvalueSq m k k ≤ eigenvalueSq m a b) := by sorry

end

end OMA.S_arxiv_2302_13040_c2
