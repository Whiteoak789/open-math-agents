-- corrects: arxiv-2510.02761
import Mathlib

/-!
# Global well-posedness of the two-dimensional Kuramoto-Sivashinsky equation

Source: https://arxiv.org/abs/2510.02761 (A. Larios), Section 1: proving global well-posedness of the
2D KSE (without smallness restrictions on the initial data or domain size) is a long-standing open
problem. The equation is (7.2), in its scalar form
∂φ/∂t + |∇φ|² / 2 + λ Δφ + Δ²φ = 0, with λ ≥ 0.

**What was wrong.** The statement was the conjunction of two separate problems, the 3D
Navier-Stokes equations and the 2D Kuramoto-Sivashinsky equation. An answer to the first one alone
would have refuted it, and would have said nothing on the second one.

**What changed.** Only the Kuramoto-Sivashinsky equation is kept: the source asks it on its own. It
is stated in the scalar form. The vector form (7.1) is the equation for u = ∇φ.

Notes.
* The domain is the torus with the periods 2π, as in the source. The size of the domain is absorbed
  in λ, so every λ ≥ 0 is taken.
* Well-posedness is read in the classical sense: for each smooth periodic initial function there is
  a solution that is smooth on ℝ² × [0, ∞) and periodic in space, and it is unique. Values at
  negative times are not constrained.
* For a constant initial function the constant solution is the only one, so the statement is not
  empty. In one dimension the same question is settled.
-/

namespace OMA.S_arxiv_2510_02761_c2

open ContDiff Set InnerProductSpace
open scoped Laplacian

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Functions with the period 2π in each coordinate. -/
def IsPeriodic (f : Plane → ℝ) : Prop :=
  ∀ x i, f (x + EuclideanSpace.single i (2 * Real.pi)) = f x

/-- φ is a global smooth periodic solution with the initial value φ₀. -/
structure IsSolution (lam : ℝ) (φ₀ : Plane → ℝ) (φ : Plane → ℝ → ℝ) : Prop where
  pde : ∀ x, ∀ t ≥ 0,
    derivWithin (fun s => φ x s) (Ici 0) t + ‖gradient (fun y => φ y t) x‖ ^ 2 / 2 +
      lam * Δ (fun y => φ y t) x + Δ (Δ (fun y => φ y t)) x = 0
  initial : ∀ x, φ x 0 = φ₀ x
  smooth : ContDiffOn ℝ ∞ (Function.uncurry φ) (univ ×ˢ Ici 0)
  periodic : ∀ t ≥ 0, IsPeriodic (fun y => φ y t)

/-- For every λ ≥ 0 and every smooth periodic initial function there is one and only one global
smooth solution. -/
theorem main : ∀ lam : ℝ, 0 ≤ lam → ∀ φ₀ : Plane → ℝ, ContDiff ℝ ∞ φ₀ → IsPeriodic φ₀ →
    (∃ φ, IsSolution lam φ₀ φ) ∧
      ∀ φ₁ φ₂, IsSolution lam φ₀ φ₁ → IsSolution lam φ₀ φ₂ → ∀ x, ∀ t ≥ 0, φ₁ x t = φ₂ x t := by
  sorry

end OMA.S_arxiv_2510_02761_c2
