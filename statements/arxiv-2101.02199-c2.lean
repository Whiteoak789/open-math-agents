-- corrects: arxiv-2101.02199
import Mathlib

/-!
# Heights of the integer-valued random-field Gaussian free field in dimensions 3 and d ≥ 5

Source: https://arxiv.org/abs/2101.02199 (version 5), Section 7.1: "we conjecture that such a
transition indeed takes place for the three-dimensional integer-valued random-field Gaussian free
field, with delocalization occurring at least in the low-temperature and strong disorder regime. We
further conjecture that no such transition occurs in dimensions d ≥ 5, where we expect the surface
to remain localized at all temperatures and disorder strengths".

**What was wrong.** The statement was the Efron-Stein inequality (Proposition 3.1), a known tool
that the source quotes. The surfaces did not occur.

**What changed.** The two conjectures of Section 7.1 are stated.

Notes, from Section 1 of the source.
* The box Λ_L is {-L, ..., L}^d. A surface is φ : Λ_L → ℤ, extended by 0 outside the box. Its energy
  is half the sum of (φ(x) - φ(y))² over the edges that meet the box, minus λ times the sum of
  η(x) φ(x), see (1.18). The probability of φ is proportional to exp(-β H(φ)), see (1.19).
* The disorder η consists of independent standard Gaussian variables, as in Theorem 5.
* Localized, as in (1.27): the expectation over η of the thermal mean of φ(v)² is bounded by a
  constant that depends neither on L nor on v. Delocalized: the mean of this expectation over all
  sites v of the box tends to infinity with L. This is the quantity of Theorem 4.
* Low temperature and strong disorder: β and λ are larger than some thresholds.
* Known: delocalization for d = 1, 2, and localization for d ≥ 3 if β is large and λ is small
  (Theorems 4 and 5). Dimension 4 is not part of the statement, because the source only tends to
  think that there is a transition.
* All series converge, since the energy is a positive definite quadratic form plus a linear form.
-/

namespace OMA.S_arxiv_2101_02199_c2

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The sites of the box {-L, ..., L}^d. -/
abbrev Site (d L : ℕ) : Type := Fin d → Finset.Icc (-(L : ℤ)) (L : ℤ)

/-- The extension of a surface on the box by 0. -/
noncomputable def extend {d L : ℕ} (φ : Site d L → ℤ) (x : Fin d → ℤ) : ℤ :=
  if h : ∀ i, x i ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) then φ fun i => ⟨x i, h i⟩ else 0

/-- The energy of a surface. The edges that meet the box are among the edges from x to x + e_i with
x in the box of size L + 1, and the other edges of this kind contribute 0. -/
noncomputable def energy {d L : ℕ} (lam : ℝ) (η : Site d L → ℝ) (φ : Site d L → ℤ) : ℝ :=
  (1 / 2) * ∑ x : Site d (L + 1), ∑ i : Fin d,
      ((extend φ ((fun j => (x j : ℤ)) + Pi.single i 1) : ℝ)
        - (extend φ (fun j => (x j : ℤ)) : ℝ)) ^ 2
    - lam * ∑ x : Site d L, η x * (φ x : ℝ)

/-- The thermal mean of φ(v)² for a given disorder η. -/
noncomputable def thermalSquare {d L : ℕ} (β lam : ℝ) (η : Site d L → ℝ) (v : Site d L) : ℝ :=
  (∑' φ : Site d L → ℤ, (φ v : ℝ) ^ 2 * Real.exp (-β * energy lam η φ)) /
    ∑' φ : Site d L → ℤ, Real.exp (-β * energy lam η φ)

/-- The expectation over independent standard Gaussian disorder of the thermal mean of φ(v)². -/
noncomputable def meanSquareHeight {d L : ℕ} (β lam : ℝ) (v : Site d L) : ℝ≥0∞ :=
  ∫⁻ η, ENNReal.ofReal (thermalSquare β lam η v)
    ∂(Measure.pi fun _ : Site d L => gaussianReal 0 1)

/-- The heights are bounded in mean square, uniformly in the box and in the site. -/
def Localized (d : ℕ) (β lam : ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (L : ℕ) (v : Site d L), meanSquareHeight β lam v ≤ C

/-- The mean square height, averaged over the box, tends to infinity with the size of the box. -/
def Delocalized (d : ℕ) (β lam : ℝ) : Prop :=
  Tendsto (fun L : ℕ => (∑ v : Site d L, meanSquareHeight β lam v) /
    (Fintype.card (Site d L) : ℝ≥0∞)) atTop (𝓝 ⊤)

/-- In dimension 3 the surface is delocalized at low temperature and strong disorder. In dimensions
d ≥ 5 it is localized at all temperatures and all disorder strengths. -/
theorem main :
    (∃ β₀ lam₀ : ℝ, 0 < β₀ ∧ 0 < lam₀ ∧
      ∀ β lam : ℝ, β₀ < β → lam₀ < lam → Delocalized 3 β lam) ∧
    (∀ d : ℕ, 5 ≤ d → ∀ β lam : ℝ, 0 < β → 0 < lam → Localized d β lam) := by
  sorry

end OMA.S_arxiv_2101_02199_c2
