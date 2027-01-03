-- corrects: arxiv-2009.05372
import Mathlib

/-!
# Critical exponent of the semilinear damped wave equation in Einstein-de Sitter spacetime

Source: Alessandro Palmieri, "Blow-up results for semilinear damped wave equations in
Einstein-de Sitter spacetime", https://arxiv.org/abs/2009.05372 (version 1), Section 5 (Final
remarks): "it is quite natural to conjecture that max{p_0(k, n + μ/(1-k)), p_1(k, n)} is the
critical exponent for the semilinear Cauchy problem (4), although the global existence of small
data solutions is completely open in the supercritical case."

**What was wrong.** The old statement was a lower bound for a sequence of constants in the proof
of Theorem 1.1, a small step that the source proves. The conjecture was not there.

**What changed.** This is the open half of the conjecture: above the exponent, solutions with
small data exist for all times. The other half, blow-up up to and at the exponent, is what the
source proves (Theorems 1.2, 1.3 and 1.4), so it is not repeated.

Notes.
* The problem (4) is u_tt - t^(-2k) Δu + μ t^(-1) u_t = |u|^p for t > 1, with u = ε u₀ and
  u_t = ε u₁ at t = 1, where 0 ≤ k < 1, μ ≥ 0 and p > 1.
* p_0(k, n + μ/(1-k)) is the positive root of the quadratic equation (5), and is infinite when
  the coefficient of p² is not positive. For p > 0, `0 < strauss n k μ p` says exactly that p is
  above this root and that the root is finite. Also p_1(k, n) = 1 + 2/((1-k) n), formula (3).
* `IsGlobalEnergySolution` is Definition 1.1 with T = ∞: u is continuous in time with values in
  H¹, continuously differentiable in time with values in L², locally in L^p, and satisfies the
  integral relation (7). Here `v` is the time derivative and `G` the weak space gradient.
* Small data: the profiles u₀ and u₁ are any smooth functions with compact support, and ε is
  small, with a bound that may depend on u₀ and u₁.
-/

namespace OMA.S_arxiv_2009_05372_c2

open MeasureTheory Filter Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The left side of the quadratic equation (5). -/
noncomputable def strauss (n : ℕ) (k μ p : ℝ) : ℝ :=
  (((n : ℝ) - 1) / 2 + (μ - k) / (2 * (1 - k))) * p ^ 2 -
    (((n : ℝ) + 1) / 2 + (μ + 3 * k) / (2 * (1 - k))) * p - 1

/-- `G` is the weak gradient of `f`. -/
def IsWeakGradient {n : ℕ} (f : Space n → ℝ) (G : Space n → Space n) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ i : Fin n,
    ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, G x i * φ x

/-- Definition 1.1 of the source on the whole time interval from 1 to infinity. -/
structure IsGlobalEnergySolution (n : ℕ) (k μ p ε : ℝ) (u₀ u₁ : Space n → ℝ)
    (u v : ℝ → Space n → ℝ) (G : ℝ → Space n → Space n) : Prop where
  measurable : Measurable (fun z : ℝ × Space n => u z.1 z.2)
  memU : ∀ t, 1 ≤ t → MemLp (u t) 2 volume
  memV : ∀ t, 1 ≤ t → MemLp (v t) 2 volume
  memG : ∀ t, 1 ≤ t → MemLp (G t) 2 volume
  gradient : ∀ t, 1 ≤ t → IsWeakGradient (u t) (G t)
  contU : ∀ t, 1 ≤ t →
    Tendsto (fun s => eLpNorm (fun x => u s x - u t x) 2 volume) (𝓝[Set.Ici 1] t) (𝓝 0)
  contV : ∀ t, 1 ≤ t →
    Tendsto (fun s => eLpNorm (fun x => v s x - v t x) 2 volume) (𝓝[Set.Ici 1] t) (𝓝 0)
  contG : ∀ t, 1 ≤ t →
    Tendsto (fun s => eLpNorm (fun x => G s x - G t x) 2 volume) (𝓝[Set.Ici 1] t) (𝓝 0)
  deriv : ∀ t, 1 ≤ t →
    Tendsto (fun s => eLpNorm (fun x => (s - t)⁻¹ * (u s x - u t x) - v t x) 2 volume)
      (𝓝[Set.Ici 1 \ {t}] t) (𝓝 0)
  locallyLp : ∀ T R : ℝ, IntegrableOn (fun z : ℝ × Space n => |u z.1 z.2| ^ p)
    (Set.Icc 1 T ×ˢ Metric.closedBall 0 R) volume
  initial : ∀ᵐ x ∂(volume : Measure (Space n)), u 1 x = ε * u₀ x
  equation : ∀ ψ : ℝ × Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∀ t : ℝ, 1 < t →
      (∫ x, v t x * ψ (t, x)) - ε * (∫ x, u₁ x * ψ (1, x)) -
          (∫ s in (1 : ℝ)..t, ∫ x, v s x * fderiv ℝ ψ (s, x) (1, 0)) +
          (∫ s in (1 : ℝ)..t, ∫ x, s ^ (-(2 * k)) *
            ∑ i : Fin n, G s x i * fderiv ℝ ψ (s, x) (0, EuclideanSpace.single i 1)) +
          (∫ s in (1 : ℝ)..t, ∫ x, μ * s⁻¹ * v s x * ψ (s, x)) =
        ∫ s in (1 : ℝ)..t, ∫ x, |u s x| ^ p * ψ (s, x)

/-- Above the conjectured critical exponent, small data give a solution for all times. -/
theorem main : ∀ (n : ℕ) (k μ p : ℝ), 1 ≤ n → 0 ≤ k → k < 1 → 0 ≤ μ →
    1 + 2 / ((1 - k) * (n : ℝ)) < p → 0 < strauss n k μ p →
    ∀ u₀ u₁ : Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) u₀ → HasCompactSupport u₀ →
      ContDiff ℝ (⊤ : ℕ∞) u₁ → HasCompactSupport u₁ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ (u v : ℝ → Space n → ℝ) (G : ℝ → Space n → Space n),
          IsGlobalEnergySolution n k μ p ε u₀ u₁ u v G := by sorry

end OMA.S_arxiv_2009_05372_c2
