-- corrects: arxiv-2405.00996
import Mathlib

/-!
# Orthogonal Hecke-Maass cusp forms are statistically independent

Source: https://arxiv.org/abs/2405.00996 (version 1), Conjecture 1.3: "Then f_j^(a_j) are
statistically independent; that is, for any ψ in C_c^∞(Γ\ℍ), we have ∫ ψ ∏ f_j^(a_j) dμ =
∏ c_(a_j) ∫ ψ dμ + o(1) as min(t_(f_1), ..., t_(f_J)) goes to infinity." Here Γ = SL₂(ℤ), J ≥ 2, the
a_j are positive integers, and the f_j are pairwise orthogonal real-valued Hecke-Maass cusp forms
with mean square 1.

**What was wrong.** The statement was a sum of binomial type from the proof of Lemma 4.4, which is
proved there. Maass forms did not appear.

**What changed.** Conjecture 1.3 is stated.

Notes.
* A function on ℍ is given by a function on ℂ, of which only the values at points with positive
  imaginary part are used.
* Invariance under Γ is invariance under z ↦ z + 1 and z ↦ -1/z, which generate Γ. The integral over
  Γ\ℍ is the integral over the usual fundamental domain with the measure dx dy / y² (this is the
  measure on ℍ in Mathlib). The area is π/3.
* t is the spectral parameter: the eigenvalue of -y² (∂²/∂x² + ∂²/∂y²) is 1/4 + t².
* The Hecke operator T_n sends f to n^(-1/2) times the sum of f((a z + b) / d) over a d = n and
  0 ≤ b < d. A Hecke-Maass form is an eigenfunction of all of them.
* A function on Γ\ℍ has compact support if and only if it vanishes high in the cusp.
* c_n is the n-th moment of the standard normal distribution (Remark 1.2 of the source): 0 for odd n
  and (n - 1)‼ for even n. Formula (1.2) of the source has a misprint here, (2n - 1)‼.
* The error term may depend on ψ, J and the a_j, and on nothing else.
-/

namespace OMA.S_arxiv_2405_00996_c2

open MeasureTheory
open scoped ContDiff Nat

/-- A smooth function on the modular surface. -/
structure IsSmoothAutomorphic (f : ℂ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}
  translation : ∀ z : ℂ, 0 < z.im → f (z + 1) = f z
  inversion : ∀ z : ℂ, 0 < z.im → f (-1 / z) = f z

/-- A real-valued Hecke-Maass cusp form for the full modular group, with spectral parameter t. -/
structure IsHeckeMaassCuspForm (f : ℂ → ℝ) (t : ℝ) : Prop where
  automorphic : IsSmoothAutomorphic f
  laplace : ∀ z : ℂ, 0 < z.im →
    -(z.im ^ 2 * (iteratedDeriv 2 (fun s : ℝ => f (z + (s : ℂ))) 0 +
      iteratedDeriv 2 (fun s : ℝ => f (z + (s : ℂ) * Complex.I)) 0)) = (1 / 4 + t ^ 2) * f z
  cuspidal : ∀ y : ℝ, 0 < y → (∫ x in (0 : ℝ)..1, f ((x : ℂ) + (y : ℂ) * Complex.I)) = 0
  hecke : ∀ n : ℕ, 0 < n → ∃ c : ℝ, ∀ z : ℂ, 0 < z.im →
    (∑ d ∈ n.divisors, ∑ b ∈ Finset.range d, f ((((n / d : ℕ) : ℂ) * z + (b : ℂ)) / (d : ℂ))) =
      c * f z

/-- The integral over the modular surface. -/
noncomputable def surfaceIntegral (f : ℂ → ℝ) : ℝ :=
  ∫ z in ModularGroup.fd, f (UpperHalfPlane.coe z)

/-- The moments of the standard normal distribution. -/
def gaussMoment (n : ℕ) : ℕ := if Even n then (n - 1)‼ else 0

/-- Joint moments of orthogonal Hecke-Maass cusp forms against a fixed test function are those of
independent normal random variables, in the limit of large spectral parameters. -/
theorem main : ∀ (J : ℕ) (a : Fin J → ℕ) (ψ : ℂ → ℝ), 2 ≤ J → (∀ j, 1 ≤ a j) →
    IsSmoothAutomorphic ψ → (∃ Y : ℝ, ∀ z : ℂ, Y < z.im → 0 < z.im → ψ z = 0) →
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ (f : Fin J → ℂ → ℝ) (t : Fin J → ℝ),
      (∀ j, IsHeckeMaassCuspForm (f j) (t j) ∧ T ≤ t j ∧
        surfaceIntegral (fun z => f j z ^ 2) = Real.pi / 3) →
      (∀ i j, i ≠ j → surfaceIntegral (fun z => f i z * f j z) = 0) →
      |surfaceIntegral (fun z => ψ z * ∏ j, f j z ^ a j) -
        (∏ j, (gaussMoment (a j) : ℝ)) * surfaceIntegral ψ| ≤ ε := by
  sorry

end OMA.S_arxiv_2405_00996_c2
