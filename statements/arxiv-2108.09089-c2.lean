-- corrects: arxiv-2108.09089
import Mathlib

/-!
# Is the Dini condition necessary for the uniqueness of large solutions?

Source: https://arxiv.org/abs/2108.09089 (version 2), Andrey E. Shishkov, "Large and very singular
solutions to semilinear elliptic equations", after Theorem 1.1: "We conjecture that the Dini
condition (1.8) is also a necessary condition for the uniqueness of the large solution."

**What was wrong.** The old statement took one equation at a time: if it has only one large solution,
then its potential H has a lower bound exp(-ω(d)/d) with a Dini function ω. This fails on a ball B
with centre 0, for the Laplace operator, with H = exp(-1/d) near the boundary and H increasing in
the distance d to the boundary. If u is a large solution and 0 < r < 1, then
r^(2/(p-1)) u(r x) is a subsolution which is bounded on B, so it is below each large solution. With
r → 1 all large solutions are equal. But no lower bound of this H has a Dini function ω.
The old statement also asked for solutions of class C², which need not exist if H is only
continuous.

**What changed.** The conjecture is read as the converse of Theorem 1.1. That theorem says: if ω has
the technical condition (1.7) and the Dini condition (1.8), then each equation (1.4) with
H ≥ exp(-ω(d)/d) near the boundary has only one large solution. The statement here: if ω has
condition (1.7) and each equation (1.4) with this lower bound has only one large solution, then ω
has the Dini condition (1.8).

Notes.
* The equation (1.4) is -∑ (a_ij u_{x_i})_{x_j} + H u^p = 0 in a bounded domain Ω of ℝᴺ with C²
  boundary, N ≥ 2, p > 1, with the ellipticity condition (1.5) and coefficients of class C^{1,λ}.
  The dimension N, the exponent p and the function ω are fixed, and Ω, a and H vary.
* The potential H is continuous, positive in Ω and zero on the boundary, as in (1.2).
* A large solution is a positive function of class C¹ in Ω that satisfies the equation in the weak
  sense and tends to infinity at the boundary.
* The source proves that (1.8) is necessary for the existence of very singular solutions
  (Theorem 1.2), as an "indirect confirmation". No proof or refutation of the conjecture was found.
-/

namespace OMA.S_arxiv_2108_09089_c2

open MeasureTheory Set
open scoped NNReal

/-- The space ℝᴺ. -/
abbrev Space (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- The partial derivative of u in the direction of the coordinate i. -/
noncomputable def partialDeriv {N : ℕ} (i : Fin N) (u : Space N → ℝ) (x : Space N) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- The distance to the boundary of Ω. -/
noncomputable def bdist {N : ℕ} (Ω : Set (Space N)) (x : Space N) : ℝ :=
  Metric.infDist x (frontier Ω)

/-- A bounded domain with boundary of class C². -/
def IsSmoothDomain {N : ℕ} (Ω : Set (Space N)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ ∃ g : Space N → ℝ,
      ContDiff ℝ 2 g ∧ fderiv ℝ g x ≠ 0 ∧ ∀ y ∈ Metric.ball x r, y ∈ Ω ↔ g y < 0

/-- Coefficients of class C^{1,λ} with the ellipticity condition (1.5). -/
def IsElliptic {N : ℕ} (Ω : Set (Space N)) (a : Fin N → Fin N → Space N → ℝ) : Prop :=
  (∃ l C : ℝ≥0, 0 < l ∧ l < 1 ∧
    ∀ i j, ContDiff ℝ 1 (a i j) ∧ HolderWith C l (fderiv ℝ (a i j))) ∧
  ∃ d₀ d₁ : ℝ, 0 < d₀ ∧ ∀ x ∈ closure Ω, ∀ ξ : Space N,
    d₀ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j ∧
      ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ d₁ * ‖ξ‖ ^ 2

/-- The potential H degenerates on the boundary, with the lower bound (1.6) near the boundary. -/
def IsPotential {N : ℕ} (Ω : Set (Space N)) (ρ : ℝ) (ω : ℝ → ℝ) (H : Space N → ℝ) : Prop :=
  ContinuousOn H (closure Ω) ∧ (∀ x ∈ Ω, 0 < H x) ∧ (∀ x ∈ frontier Ω, H x = 0) ∧
    ∀ x ∈ Ω, bdist Ω x < ρ → Real.exp (-(ω (bdist Ω x) / bdist Ω x)) ≤ H x

/-- A large solution of the equation (1.4). -/
def IsLargeSolution {N : ℕ} (Ω : Set (Space N)) (a : Fin N → Fin N → Space N → ℝ)
    (H : Space N → ℝ) (p : ℝ) (u : Space N → ℝ) : Prop :=
  ContDiffOn ℝ 1 u Ω ∧ (∀ x ∈ Ω, 0 < u x) ∧
    (∀ φ : Space N → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ((∑ i, ∑ j, a i j x * partialDeriv i u x * partialDeriv j φ x) +
        H x * u x ^ p * φ x) = 0) ∧
    ∀ M : ℝ, ∃ ε > 0, ∀ x ∈ Ω, bdist Ω x < ε → M ≤ u x

/-- The technical condition (1.7) on ω. -/
def IsTechnical (ρ : ℝ) (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ioo 0 ρ) ∧ MonotoneOn ω (Ioo 0 ρ) ∧
    ∃ γ K : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ s ∈ Ioo 0 ρ, s ^ γ ≤ ω s ∧ ω s < K

/-- The Dini condition (1.8). -/
def IsDini (ρ : ℝ) (ω : ℝ → ℝ) : Prop :=
  ∃ c ∈ Ioo 0 ρ, IntegrableOn (fun s => ω s / s) (Ioo 0 c)

/-- If the lower bound (1.6) with the function ω gives uniqueness of the large solution, then ω
satisfies the Dini condition. -/
theorem main :
    ∀ (N : ℕ) (p ρ : ℝ) (ω : ℝ → ℝ), 2 ≤ N → 1 < p → 0 < ρ → IsTechnical ρ ω →
      (∀ (Ω : Set (Space N)) (a : Fin N → Fin N → Space N → ℝ) (H : Space N → ℝ),
        IsSmoothDomain Ω → IsElliptic Ω a → IsPotential Ω ρ ω H →
          ∀ u v : Space N → ℝ, IsLargeSolution Ω a H p u → IsLargeSolution Ω a H p v →
            EqOn u v Ω) →
      IsDini ρ ω := by sorry

end OMA.S_arxiv_2108_09089_c2
