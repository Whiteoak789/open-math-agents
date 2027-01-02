-- corrects: mo-449468-c2
import Mathlib

/-!
Mathematical justification for the energy-shell formula in the microcanonical ensemble.
Source: https://mathoverflow.net/questions/449468

What was missing in `mo-449468-c2`:
`mo-449468-c2` established the energy-shell limit only for the free ideal gas Hamiltonian
`H (q, p) = ‖p‖^2 / 2` with constant gradient norm `√(2 E)`, without treating general
Hamiltonians, general regularity and compactness hypotheses, or a rigorous definition of the
microcanonical measure `μ_E` with surface density `dσ_E / ‖∇H‖`.

Correction in `mo-449468-c3`:
Work in general Euclidean phase space `Phase n = EuclideanSpace ℝ (Fin n)` for any `n ≥ 1`
(the physical phase space `(Λ × ℝ^d)^N ⊆ ℝ^(2 d N)` is the case `n = 2 * d * N`) and any
measurable region `Γ ⊆ Phase n` (covering both `Λ = ℝ^d`, i.e. `Γ = Set.univ`, and compact
containers `Λ ⊆ ℝ^d` whose boundary meets the energy surface in a surface-null set).
Given a `C^1` Hamiltonian `H : Phase n → ℝ` and a regular energy value `E : ℝ` such that
`interior Γ ∩ H ⁻¹' {E}` is nonempty, `∇H ≠ 0` on `closure Γ ∩ H ⁻¹' {E}`, some neighborhood
shell `closure Γ ∩ H ⁻¹' Icc E (E + a)` (`a > 0`) is compact, and
`μHE[n - 1] (frontier Γ ∩ H ⁻¹' {E}) = 0`:
1. Define the unnormalized Gelfand-Leray / Liouville measure `liouvilleMeasure Γ H E` (the
   rigorous meaning of `δ(H(x) - E) dx`) as the `(n - 1)`-dimensional Euclidean Hausdorff
   surface measure `μHE[n - 1]` restricted to `Σ_E = Γ ∩ H ⁻¹' {E}` with density `1 / ‖∇H‖`,
   and define the microcanonical probability measure `microcanonicalMeasure Γ H E` by
   normalizing by `C = (liouvilleMeasure Γ H E Set.univ)⁻¹`.
2. Prove that `liouvilleMeasure Γ H E Set.univ ∈ (0, ∞)`, that `microcanonicalMeasure Γ H E`
   is a probability measure supported on `Σ_E`, and that for every continuous `f : Phase n → ℝ`:
   - `∫ f ∂(liouvilleMeasure Γ H E) = ∫_{Σ_E} (f / ‖∇H‖) ∂μHE[n - 1]`,
   - `(1 / δ) * ∫_{Σ_{[E, E+δ]}} f dx → ∫ f ∂(liouvilleMeasure Γ H E)` as `δ → 0+`,
   - `C * (1 / δ) * ∫_{Σ_{[E, E+δ]}} f dx → ∫ f ∂(microcanonicalMeasure Γ H E)` as `δ → 0+`,
   - `(∫_{Σ_{[E, E+δ]}} f dx) / vol(Σ_{[E, E+δ]}) → ∫ f ∂(microcanonicalMeasure Γ H E)` as `δ → 0+`.
-/

namespace OMA.S_mo_449468_c3

open MeasureTheory Filter Set Topology

/-- Ambient Euclidean phase space `ℝ^n` (for `(Λ × ℝ^d)^N`, take `n = 2 * d * N`). -/
abbrev Phase (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The energy surface `Σ_E = {x ∈ Γ : H(x) = E}`. -/
def energySurface {n : ℕ} (Γ : Set (Phase n)) (H : Phase n → ℝ) (E : ℝ) : Set (Phase n) :=
  Γ ∩ H ⁻¹' {E}

/-- The energy shell `Σ_{[E, E+δ]} = {x ∈ Γ : E ≤ H(x) ≤ E + δ}`. -/
def energyShell {n : ℕ} (Γ : Set (Phase n)) (H : Phase n → ℝ) (E δ : ℝ) : Set (Phase n) :=
  Γ ∩ H ⁻¹' Icc E (E + δ)

/-- The unnormalized Liouville / Gelfand-Leray surface measure on `Σ_E`, giving rigorous meaning
to `δ(H(x) - E) dx` as `dσ_E / ‖∇H‖`, where `dσ_E` is the `(n - 1)`-dimensional Euclidean
Hausdorff measure `μHE[n - 1]`. -/
noncomputable def liouvilleMeasure {n : ℕ} (Γ : Set (Phase n)) (H : Phase n → ℝ) (E : ℝ) :
    Measure (Phase n) :=
  ((μHE[n - 1] : Measure (Phase n)).restrict (energySurface Γ H E)).withDensity
    (fun x => ENNReal.ofReal ‖gradient H x‖⁻¹)

/-- The normalized microcanonical probability measure `dμ_E = C δ(H(x) - E) dx` on `Σ_E`. -/
noncomputable def microcanonicalMeasure {n : ℕ} (Γ : Set (Phase n)) (H : Phase n → ℝ) (E : ℝ) :
    Measure (Phase n) :=
  (liouvilleMeasure Γ H E Set.univ)⁻¹ • liouvilleMeasure Γ H E

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (Γ : Set (Phase n)), MeasurableSet Γ →
    ∀ (H : Phase n → ℝ), ContDiff ℝ 1 H →
    ∀ (E : ℝ),
      (interior Γ ∩ H ⁻¹' {E}).Nonempty →
      (∀ x ∈ closure Γ ∩ H ⁻¹' {E}, gradient H x ≠ 0) →
      (∃ a : ℝ, 0 < a ∧ IsCompact (closure Γ ∩ H ⁻¹' Icc E (E + a))) →
      (μHE[n - 1] : Measure (Phase n)) (frontier Γ ∩ H ⁻¹' {E}) = 0 →
      0 < liouvilleMeasure Γ H E Set.univ ∧
      liouvilleMeasure Γ H E Set.univ < ⊤ ∧
      IsProbabilityMeasure (microcanonicalMeasure Γ H E) ∧
      microcanonicalMeasure Γ H E (energySurface Γ H E)ᶜ = 0 ∧
      ∀ f : Phase n → ℝ, Continuous f →
        (∫ x, f x ∂(liouvilleMeasure Γ H E) =
          ∫ x in energySurface Γ H E, f x / ‖gradient H x‖ ∂(μHE[n - 1] : Measure (Phase n))) ∧
        Tendsto (fun δ : ℝ => (1 / δ) * ∫ x in energyShell Γ H E δ, f x ∂volume)
          (𝓝[>] 0) (𝓝 (∫ x, f x ∂(liouvilleMeasure Γ H E))) ∧
        Tendsto (fun δ : ℝ => (liouvilleMeasure Γ H E Set.univ).toReal⁻¹ *
            ((1 / δ) * ∫ x in energyShell Γ H E δ, f x ∂volume))
          (𝓝[>] 0) (𝓝 (∫ x, f x ∂(microcanonicalMeasure Γ H E))) ∧
        Tendsto (fun δ : ℝ => (∫ x in energyShell Γ H E δ, f x ∂volume) /
            (volume (energyShell Γ H E δ)).toReal)
          (𝓝[>] 0) (𝓝 (∫ x, f x ∂(microcanonicalMeasure Γ H E))) := by
  sorry

end OMA.S_mo_449468_c3
