-- corrects: arxiv-1905.13114
import Mathlib

/-!
# The Chern-Ricci flow on primary Hopf surfaces collapses to a circle

Source: https://arxiv.org/abs/1905.13114 (v1), G. Edwards, The Chern-Ricci flow on primary Hopf
surfaces. Abstract: "These solutions reach a volume collapsing singularity in finite time, and we
show that the metric tensor satisfies a uniform upper bound, supporting the conjecture that the
Gromov-Hausdorff limit is isometric to a round S¹." The solutions are those of Theorem 1.1. The
conjecture is discussed again by V. Tosatti and B. Weinkove, https://arxiv.org/abs/2107.12928 ,
Section 4.4, where it is open.

**What was wrong.** The first statement was only the existence and uniqueness of the function Φ of
equation (1.2).

**What changed.** The conjecture is stated for the solutions of Theorem 1.1.

Notes.
* The surface is the quotient of ℂ² without the origin by (z₁, z₂) ↦ (α z₁, β z₂), where
  1 < |α| ≤ |β|. Functions and metrics on the surface are invariant objects on ℂ² without the
  origin.
* A Hermitian metric is given by its matrix g_ij. The flow (1.1) is ∂g/∂t = -Ric(g), with
  Ric(g)_ij = -∂_i ∂_j-bar log det g, so ∂g/∂t = ∂_i ∂_j-bar log det g.
* The initial metric is that of Theorem 1.1: ω̂ + i∂∂̄ψ, where ω̂ = i∂∂̄Φ / Φ is (1.3) and Φ is the
  positive function with (1.2). As usual, what is asked of ψ is that this form is positive. (On a
  compact surface a plurisubharmonic function in the strict sense would be constant.)
* By Theorem 1.1 the maximal solution lives on [0, 1/2), so the limit is taken for t → 1/2.
* Convergence in the sense of Gromov and Hausdorff to the circle of length L is stated with
  approximations: for t near 1/2 there is a map to the circle that changes distances by less than
  ε and whose image meets every ball of radius ε. L is not prescribed.
* Known: the case |α| = |β| and ψ = 0, by an explicit solution (Tosatti and Weinkove).
-/

namespace OMA.S_arxiv_1905_13114_c2

open scoped ComplexConjugate ComplexOrder

/-- The coordinates (z₁, z₂). -/
abbrev Plane := Fin 2 → ℂ

/-- The derivative `∂f/∂z_i`. -/
noncomputable def dz (i : Fin 2) (f : Plane → ℂ) (z : Plane) : ℂ :=
  (fderiv ℝ f z (Pi.single i (1 : ℂ) : Plane) -
    Complex.I * fderiv ℝ f z (Pi.single i Complex.I : Plane)) / 2

/-- The derivative of `f` with respect to the conjugate of `z_i`. -/
noncomputable def dzbar (i : Fin 2) (f : Plane → ℂ) (z : Plane) : ℂ :=
  (fderiv ℝ f z (Pi.single i (1 : ℂ) : Plane) +
    Complex.I * fderiv ℝ f z (Pi.single i Complex.I : Plane)) / 2

/-- The matrix entry `(i, j)` of `∂∂̄f` for a real function `f`. -/
noncomputable def ddbar (f : Plane → ℝ) (i j : Fin 2) (z : Plane) : ℂ :=
  dz i (dzbar j (fun w => (f w : ℂ))) z

/-- The power `m` of the map (z₁, z₂) ↦ (α z₁, β z₂), with `a = (α, β)`. -/
noncomputable def act (a : Fin 2 → ℂ) (m : ℤ) (z : Plane) : Plane := fun i => a i ^ m * z i

/-- `g` is a Hermitian metric on the quotient by the action of `a`. -/
def IsMetric (a : Fin 2 → ℂ) (g : Plane → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ z, z ≠ 0 → (g z).PosDef ∧ ∀ i j, g z i j = a i * conj (a j) * g (act a 1 z) i j

/-- `Φ` is the function of (1.2). -/
def IsPotential (a : Fin 2 → ℂ) (Φ : Plane → ℝ) : Prop :=
  ∀ z, z ≠ 0 → 0 < Φ z ∧
    ∑ i, ‖z i‖ ^ 2 * Φ z ^ (-2 * (Real.log ‖a i‖ / (Real.log ‖a 0‖ + Real.log ‖a 1‖))) = 1

/-- `g` solves the Chern-Ricci flow on `[0, 1/2)`, and is smooth. -/
def IsChernRicciFlow (a : Fin 2 → ℂ) (g : ℝ → Plane → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × Plane => g q.1 q.2 i j)
    (Set.Ico (0 : ℝ) (1 / 2) ×ˢ ({0}ᶜ : Set Plane))) ∧
  ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), IsMetric a (g t) ∧
    ∀ z, z ≠ 0 → ∀ i j, HasDerivWithinAt (fun s => g s z i j)
      (ddbar (fun w => Real.log (g t w).det.re) i j z) (Set.Ico 0 (1 / 2)) t

/-- The length of the path `γ : [0, 1] → ℂ²` for the metric `g`. -/
noncomputable def pathLength (g : Plane → Matrix (Fin 2) (Fin 2) ℂ) (γ : ℝ → Plane) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.sqrt (2 * (∑ i, ∑ j, g (γ s) i j *
    derivWithin γ (Set.Icc 0 1) s i * conj (derivWithin γ (Set.Icc 0 1) s j)).re)

/-- The distance, in the quotient with the metric `g`, of the classes of `p` and `q`. -/
noncomputable def quotientDist (a : Fin 2 → ℂ) (g : Plane → Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Plane) : ℝ :=
  sInf {l | ∃ (γ : ℝ → Plane) (m : ℤ), ContDiffOn ℝ 1 γ (Set.Icc 0 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ≠ 0) ∧ γ 0 = p ∧ γ 1 = act a m q ∧ l = pathLength g γ}

/-- For `t → 1/2` the quotients with the metrics `g t` converge to the circle of length `L`. -/
def CollapsesToCircle (a : Fin 2 → ℂ) (g : ℝ → Plane → Matrix (Fin 2) (Fin 2) ℂ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), 1 / 2 - δ < t →
    ∃ f : Plane → AddCircle L,
      (∀ p q, p ≠ 0 → q ≠ 0 → |dist (f p) (f q) - quotientDist a (g t) p q| < ε) ∧
      ∀ c : AddCircle L, ∃ p, p ≠ 0 ∧ dist c (f p) < ε

theorem main : ∀ (a : Fin 2 → ℂ) (Φ ψ : Plane → ℝ) (g : ℝ → Plane → Matrix (Fin 2) (Fin 2) ℂ),
    1 < ‖a 0‖ → ‖a 0‖ ≤ ‖a 1‖ → IsPotential a Φ →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ({0}ᶜ : Set Plane) → (∀ z, ψ (act a 1 z) = ψ z) →
    (∀ z, z ≠ 0 → ∀ i j, g 0 z i j = ddbar Φ i j z / (Φ z : ℂ) + ddbar ψ i j z) →
    IsChernRicciFlow a g →
      ∃ L : ℝ, 0 < L ∧ CollapsesToCircle a g L := by
  sorry

end OMA.S_arxiv_1905_13114_c2
