-- corrects: arxiv-2306.14547
import Mathlib

/-!
# Strichartz estimates for the wave equation with orthonormal initial data

Source: https://arxiv.org/abs/2306.14547 (version 1), Section 1.1, Conjecture 1.2: "Let d ≥ 2,
q ∈ (2, ∞), r ∈ [2, ∞), and" 1/q ≤ (d-1)/2 · (1/2 - 1/r). "Then the estimate (1.1) holds in each of
the following cases. (i)" β ≤ β_{d/2}(q, r) when d/r > (d-1)/q. "(ii)" β < q/2 when
d/r ≤ (d-1)/q.

**What was wrong.** The Fourier transforms of the data had to satisfy `ContDiff ℝ ⊤`. In Mathlib
this means analytic. An analytic function with compact support is zero, so only the empty family of
data was possible, and the statement was true for a trivial reason.

**What changed.** The data are infinitely differentiable (the order is the top element of ℕ∞, and
not the one of WithTop ℕ∞). The rest of the statement is the same.

Notes.
* (1.1) says: the norm in L^{q/2} in t and L^{r/2} in x of Σ λ_j |U f_j|² is at most C times the ℓ^β
  norm of λ. Here U f(t, x) = (2π)^{-d} ∫ exp(i (x·ξ + t |ξ|)) f^(ξ) dξ, and the f_j are
  orthonormal in the homogeneous Sobolev space of order s = d/2 - d/r - 1/q.
* The functions f j below are the Fourier transforms of the data. The norm of order s is given by
  (2π)^{-d} ∫ |ξ|^{2s} |f^(ξ)|² dξ.
* β_σ(q, r) is defined in the source by σ / β_σ(q, r) = 1/q + 2σ/r. So
  β_{d/2}(q, r) = (d/2) / (1/q + d/r).
* The constant C can depend on d, q, r, β, but not on the family and not on its length N.
* Only finite families are used, with Fourier transforms that are smooth with compact support and
  that vanish near 0. This is the same estimate: these functions are dense, one can orthonormalize
  the approximations, and the passage to infinite families is a limit.
* The source assumes r < ∞ and q > 2. For r = 2 no q is possible. The condition β ≥ 1 is added, as
  the ℓ^β norm is a norm only then; for β < 1 the estimate follows from the one for β = 1.
* By Theorem 1.1 of the source the claim is known with d - 1 in the place of d in the conditions on
  β. The cases between the two are open.
-/

namespace OMA.S_arxiv_2306_14547_c2

open MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The wave propagator at time t applied to the function with Fourier transform f. -/
noncomputable def wave {d : ℕ} (f : Space d → ℂ) (t : ℝ) (x : Space d) : ℂ :=
  (∫ ξ, Complex.exp (((⟪x, ξ⟫ + t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * f ξ) /
    ((2 * (Real.pi : ℂ)) ^ d)

/-- The functions f j are smooth with compact support, they vanish near 0, and they are the Fourier
transforms of an orthonormal family in the homogeneous Sobolev space of order s. -/
def IsOrthonormalData {d N : ℕ} (s : ℝ) (f : Fin N → Space d → ℂ) : Prop :=
  (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f j) ∧ HasCompactSupport (f j) ∧
      0 ∉ tsupport (f j)) ∧
    ∀ i j, (∫ ξ, ((‖ξ‖ ^ (2 * s) : ℝ) : ℂ) * (starRingEnd ℂ) (f i ξ) * f j ξ) =
      if i = j then (2 * (Real.pi : ℂ)) ^ d else 0

/-- The norm in L^{q/2} in t and L^{r/2} in x of the sum of c j |U f j|². -/
noncomputable def mixedNorm {d N : ℕ} (q r : ℝ)
    (f : Fin N → Space d → ℂ) (c : Fin N → ℂ) : ℝ≥0∞ :=
  (∫⁻ t : ℝ, (∫⁻ x : Space d,
    ENNReal.ofReal (‖∑ j, c j * ((‖wave (f j) t x‖ ^ 2 : ℝ) : ℂ)‖ ^ (r / 2))) ^
      (q / r)) ^ (2 / q)

/-- Conjecture 1.2 of the source. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∀ q r β : ℝ, 2 < q → 2 ≤ r → 1 ≤ β →
      1 / q ≤ ((d : ℝ) - 1) / 2 * (1 / 2 - 1 / r) →
      (((d : ℝ) / r > ((d : ℝ) - 1) / q ∧
          β ≤ ((d : ℝ) / 2) / (1 / q + (d : ℝ) / r)) ∨
        ((d : ℝ) / r ≤ ((d : ℝ) - 1) / q ∧ β < q / 2)) →
      ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : Fin N → Space d → ℂ),
        IsOrthonormalData ((d : ℝ) / 2 - (d : ℝ) / r - 1 / q) f →
        ∀ c : Fin N → ℂ, mixedNorm q r f c ≤
          ENNReal.ofReal (C * (∑ j, ‖c j‖ ^ β) ^ (1 / β)) := by
  sorry

end OMA.S_arxiv_2306_14547_c2
