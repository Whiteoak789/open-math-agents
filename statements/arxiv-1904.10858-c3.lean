-- corrects: arxiv-1904.10858-c2
import Mathlib

/-!
# Maximal restriction inequalities for the circle and the maximal functions M_s, 2 < s ≤ 4

Source: João P. G. Ramos, *Low-dimensional maximal restriction principles for the Fourier
transform*, https://arxiv.org/abs/1904.10858, Section 1.1, Question 1: "Can the two-dimensional full
range of maximal restriction inequalities hold for M_s, 2 < s ≤ 4?"

**What was wrong.** The earlier edition is a background result: the inequality can only hold in the
full range if `s ≤ 4`. It does not answer the question for any `s` with `2 < s ≤ 4`.

**What changed.** `main` is Question 1, in the positive form. The definitions are those of the
earlier edition.

Notes.
* `M_s h = (M(|h|^s))^(1/s)`, where `M` is the Hardy-Littlewood maximal function over centred balls.
* The full range is the one of Theorem 2 of the source, which proves the inequality for
  `1 ≤ s ≤ 2`: `‖M_s(𝓕 f)‖_{L^q(S¹)} ≤ C ‖f‖_{L^p(ℝ²)}` for `1 ≤ p < 4/3` and `p' ≥ 3q`. The last
  condition is written `3q(p - 1) ≤ p`, which includes `p = 1`. The constant may depend on `p`, `q`
  and `s`.
* The inequality is asked for Schwartz functions `f`, with one constant. It extends to all `f` in
  `L^p` by density.
* The source does not say which answer it expects. A disproof answers the question too: then the full
  range fails for some `s` with `2 < s ≤ 4`.
* Later work on the moment curve in dimension `d ≥ 3` (arXiv:2102.09025) says that the case `d = 2`
  is the theorem of the source, with `s ≤ 2`.
-/

namespace OMA.S_arxiv_1904_10858_c3

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

/-- The maximal function `M_s h (x) = (sup_{r > 0} average over B(x, r) of |h|^s)^(1/s)`. -/
noncomputable def maximalFn {d : ℕ} (s : ℝ) (h : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  (⨆ r : Set.Ioi (0 : ℝ), ⨍⁻ y in Metric.ball x r, ‖h y‖ₑ ^ s ∂volume) ^ (1 / s)

/-- The inequality `‖M_s (𝓕 f)‖_{L^q(σ)} ≤ C ‖f‖_{L^p}` for all Schwartz functions `f`, with a
constant `C` that does not depend on `f`. -/
def MaximalRestriction {d : ℕ} (σ : Measure (EuclideanSpace ℝ (Fin d))) (s p q : ℝ) : Prop :=
  ∃ C : NNReal, ∀ f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
    eLpNorm (maximalFn s (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ))) (ENNReal.ofReal q) σ ≤
      C * eLpNorm f (ENNReal.ofReal p) volume

/-- The arc length measure on the unit circle of the plane. -/
noncomputable def arcLength : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Ioc 0 (2 * Real.pi))).map fun θ : ℝ => !₂[Real.cos θ, Real.sin θ]

/-- **Question 1, positive form.** For `2 < s ≤ 4`, the maximal restriction inequality for `M_s` and
the unit circle holds in the full range `1 ≤ p < 4/3`, `p' ≥ 3q`. -/
theorem main : ∀ s p q : ℝ, 2 < s → s ≤ 4 → 1 ≤ p → p < 4 / 3 → 1 ≤ q → 3 * q * (p - 1) ≤ p →
    MaximalRestriction arcLength s p q := by sorry

end OMA.S_arxiv_1904_10858_c3
