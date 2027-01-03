-- corrects: arxiv-2402.06771
import Mathlib

/-!
# Where do the roots of Alexander polynomials of random positive 3-braids go?

Source: Nathan M. Dunfield and Giulio Tiozzo, "Roots of Alexander polynomials of random positive
3-braids", https://arxiv.org/abs/2402.06771 (version 2), Conjecture 1.6 with its parts (C1), (C2)
and (C3).

**What was wrong.** The old statement had only the first sentence of Conjecture 1.6, that the
roots have a limiting measure, together with its expected potential. That part has been proved.
The sentence goes on with "Moreover": (C1) where the measure lives, (C2) its exact masses on the
unit circle, (C3) its regularity. None of this was there.

**What changed.** The limiting measure is now asked for with (C1), (C2) and (C3).

Notes.
* The random word is a sequence of independent fair choices between the two standard generators of
  the 3-strand braid group. The Alexander polynomial of the closure of the first n letters is
  computed from the reduced Burau matrix B as det(B - 1) / (X² + X + 1). `rootAverage` is the mean
  of a function over its roots, counted with multiplicity. The root zero is left out, as the
  polynomial is defined up to a power of the variable.
* ζ₃ is the cube root of unity exp(2πi/3). `arcRight` and `arcLeft` are the two open arcs A_R and
  A_L of the unit circle cut at ζ₃ and its conjugate, as in (1.7).
* (C1): the support lies in the union of the unit circle, a simple curve in the closed unit disc
  from ζ₃ to its conjugate, and the image of this curve under z ↦ 1/z. The source adds that the
  curve crosses the real axis at about -0.78. As "about" has no exact meaning, we ask for a single
  crossing point between -1 and -1/2, which is how the source puts it in (P1).
* (C2): on A_R the measure is a multiple of arc length, of total mass 2/3. On A_L it is absolutely
  continuous with respect to arc length, of total mass (7 - 3√5)/12.
* (C3): on the curve and on its image the measure is absolutely continuous with respect to length.
* Length is the one-dimensional Hausdorff measure. The curve has finite length, as (C3) speaks of
  the length measure on it.
-/

namespace OMA.S_arxiv_2402_06771_c2

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

/-- Independent fair choices of letters. -/
noncomputable def fairWord : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- The two reduced Burau generators from Section 2, with polynomial entries. -/
noncomputable def burauGenerator (letter : Bool) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  if letter then !![-Polynomial.X, 1; 0, 1] else !![1, 0; Polynomial.X, -Polynomial.X]

noncomputable def burau (word : ℕ → Bool) (n : ℕ) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  (List.ofFn fun i : Fin n => burauGenerator (word i)).prod

noncomputable def alexander (word : ℕ → Bool) (n : ℕ) : Polynomial ℂ :=
  ((burau word n - 1).det).divByMonic (Polynomial.X ^ 2 + Polynomial.X + 1)

/-- Roots are counted with multiplicity and the normalization omits zero,
as required for a polynomial defined up to multiplication by a Laurent monomial. -/
noncomputable def rootAverage (word : ℕ → Bool) (n : ℕ) (f : ℂ → ℝ) : ℝ := by
  classical
  let roots := (alexander word n).roots.filter (fun z => z ≠ 0)
  exact (roots.map f).sum / (roots.card : ℝ)

/-- The primitive cube root of unity exp(2πi/3). -/
noncomputable def zeta3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- The open arc A_R of the unit circle, where the argument is less than 2π/3 in absolute value. -/
def arcRight : Set ℂ := {z | ‖z‖ = 1 ∧ -(1 / 2) < z.re}

/-- The open arc A_L of the unit circle, around -1. -/
def arcLeft : Set ℂ := {z | ‖z‖ = 1 ∧ z.re < -(1 / 2)}

/-- A simple curve of finite length in the closed unit disc from ζ₃ to its conjugate, which meets
the real axis in a single point, between -1 and -1/2. -/
def IsRootCurve (γ : unitInterval → ℂ) : Prop :=
  Continuous γ ∧ Function.Injective γ ∧ γ 0 = zeta3 ∧ γ 1 = starRingEnd ℂ zeta3 ∧
    (∀ t, ‖γ t‖ ≤ 1) ∧
    (Measure.hausdorffMeasure 1 : Measure ℂ) (Set.range γ) < ⊤ ∧
    (∃! t, (γ t).im = 0) ∧ ∀ t, (γ t).im = 0 → -1 < (γ t).re ∧ (γ t).re < -(1 / 2)

/-- Conjecture 1.6 of the source with (C1), (C2) and (C3). -/
theorem main : ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧
    (∃ K : Set ℂ, IsCompact K ∧ ν Kᶜ = 0) ∧
    (∀ᵐ word ∂fairWord, ∀ f : ℂ →ᵇ ℝ,
      Tendsto (fun n => rootAverage word n f) atTop (𝓝 (∫ z, f z ∂ν))) ∧
    (∃ γ : unitInterval → ℂ, IsRootCurve γ ∧
      ν (Metric.sphere 0 1 ∪ Set.range γ ∪ Set.range (fun t => (γ t)⁻¹))ᶜ = 0 ∧
      (ν.restrict (Set.range γ ∪ Set.range (fun t => (γ t)⁻¹))).AbsolutelyContinuous
        (Measure.hausdorffMeasure 1)) ∧
    ν arcRight = ENNReal.ofReal (2 / 3) ∧
    (∃ c : ENNReal, ν.restrict arcRight =
      c • (Measure.hausdorffMeasure 1 : Measure ℂ).restrict arcRight) ∧
    (ν.restrict arcLeft).AbsolutelyContinuous (Measure.hausdorffMeasure 1) ∧
    ν arcLeft = ENNReal.ofReal ((7 - 3 * Real.sqrt 5) / 12) := by sorry

end OMA.S_arxiv_2402_06771_c2
