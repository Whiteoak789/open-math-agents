-- corrects: arxiv-2406.00762
import Mathlib

/-!
# Blowup of real data for a quadratic Schrödinger equation and the heat equation

Source: https://arxiv.org/abs/2406.00762 (version 2), Conjecture 1.4: "Let W^s(0) ⊆ C(𝕋¹, ℝ) denote
the strong stable manifold of the zero equilibrium for the nonlinear heat equation (2). Initial data
u₀ ∈ C(𝕋¹, ℝ) with summable Fourier coefficients is globally well-posed under (1) if and only if
u₀ ∉ W^s(0)." Equation (1) is i u_t = u_xx + u², equation (2) is u_t = u_xx + u².

**What was wrong.** The initial data u₀ = 0 was allowed. The equilibrium itself lies in its strong
stable manifold, and the zero solution of (1) is global, so the equivalence fails there for a
trivial reason. The source means initial data that are not the equilibrium.

**What changed.** The hypothesis u₀ ≠ 0 is added. Nothing else of the content changed.

Notes.
* A function on the circle of length 1 is given by its Fourier coefficients û(k), for the functions
  exp(2πikx). It is real-valued if and only if û(-k) is the conjugate of û(k).
* A global solution is a continuous curve of summable sequences, for all t ≥ 0, which satisfies the
  integral equation (Duhamel formula) for each coefficient. Here (1) is written u_t = b (u_xx + u²)
  with b = -i, and (2) has b = 1. For real data, u(t) is a solution of (1) if and only if the
  complex conjugate of u(-t) is one, so global for t ≥ 0 and for all real t are the same.
* The equilibrium 0 of (2) has a center direction (the constants), along which solutions tend to 0
  like -1/t. The strong stable manifold has codimension 1 and consists of the data for which the
  solution tends to 0 exponentially, in the supremum norm.
* If the mean value of u₀ is positive, then the solution of (2) blows up, and the conjecture says
  that the solution of (1) is global.
-/

namespace OMA.S_arxiv_2406_00762_c2

open Filter
open scoped Topology

/-- The Fourier coefficients of a function on the circle of length 1. -/
abbrev Data := ℤ → ℂ

/-- The coefficients belong to a real-valued function. -/
def RealData (u : Data) : Prop := ∀ k, u (-k) = star (u k)

/-- The Fourier coefficients of the square of a function. -/
noncomputable def square (u : Data) (k : ℤ) : ℂ := ∑' j : ℤ, u j * u (k - j)

/-- The multiplier of the linear equation u_t = b u_xx at time t, for the coefficient k. -/
noncomputable def linear (b : ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-b * (2 * (Real.pi : ℂ) * (k : ℂ)) ^ 2 * (t : ℂ))

/-- The function with the given Fourier coefficients. -/
noncomputable def toFunction (u : Data) (x : ℝ) : ℂ :=
  ∑' k : ℤ, u k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))

/-- The curve u solves u_t = b (u_xx + u²) for all t ≥ 0, with the initial value u₀. -/
def IsGlobalSolution (b : ℂ) (u₀ : Data) (u : ℝ → Data) : Prop :=
  (∀ t : ℝ, 0 ≤ t → Summable fun k => ‖u t k‖) ∧
  (∀ t : ℝ, 0 ≤ t → Tendsto (fun s => ∑' k : ℤ, ‖u s k - u t k‖) (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0)) ∧
  ∀ t : ℝ, 0 ≤ t → ∀ k : ℤ,
    u t k = linear b t k * u₀ k +
      ∫ s in (0 : ℝ)..t, linear b (t - s) k * (b * square (u s) k)

/-- The initial value u₀ has a global solution of the Schrödinger equation i u_t = u_xx + u². -/
def IsGlobalSchrodinger (u₀ : Data) : Prop :=
  ∃ u : ℝ → Data, IsGlobalSolution (-Complex.I) u₀ u

/-- The solution of the heat equation u_t = u_xx + u² tends to 0 exponentially. -/
def InStrongStableManifold (u₀ : Data) : Prop :=
  ∃ u : ℝ → Data, IsGlobalSolution 1 u₀ u ∧
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, ‖toFunction (u t) x‖ ≤ C * Real.exp (-c * t)

/-- Real initial data other than 0 with summable Fourier coefficients are global for the quadratic
Schrödinger equation if and only if they are not in the strong stable manifold of 0 for the heat
equation. -/
theorem main : ∀ u₀ : Data, RealData u₀ → (Summable fun k => ‖u₀ k‖) → u₀ ≠ 0 →
    (IsGlobalSchrodinger u₀ ↔ ¬ InStrongStableManifold u₀) := by
  sorry

end OMA.S_arxiv_2406_00762_c2
