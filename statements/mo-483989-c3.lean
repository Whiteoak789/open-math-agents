-- corrects: mo-483989-c2
import Mathlib

/-!
Convergence and divergence of finite-difference methods for the Cauchy-Riemann equations,
from https://mathoverflow.net/questions/483989 .

The previous edition `mo-483989-c2` established sup-norm instability and affine exactness for one
specific explicit marching scheme (`centeredStep` / `march`), without incorporating real-analytic
initial data, holomorphic extensions to `I × (-ε, ε)`, general finite-difference schemes, or
actual pointwise convergence and divergence for fixed analytic functions.

This corrected statement gives a complete answer to the source question in three parts:
1. Universal Lax instability: every explicit constant-coefficient finite-difference marching
   scheme of arbitrary stencil radius `p` that is first-order consistent with `∂ᵧ F = i ∂ₓ F`
   at a nonzero step ratio `Δy / Δx` is unstable in the sup norm (so the Lax equivalence theorem
   cannot be applied to any such scheme).
2. Positive convergence on the full convergence cone (despite Lax instability): for the canonical
   forward-Euler-in-`y`, centered-difference-in-`x` scheme (`centeredStep` / `march`, reusing the
   discretization from `mo-483989-c2`), for every open interval `I`, every `ε > 0`, every
   real-analytic `f : I → ℂ` extending holomorphically to `F` on `I × (-ε, ε)`, every
   `(x, y) ∈ I × (-ε, ε)` with `[x - |y|/2, x + |y|/2] ⊆ I`, and every mesh ratio `r > 0` whose
   sampling window `[x - r|y|, x + r|y|]` lies in `I`, the march converges pointwise to
   `F (x + y * I)`. In particular, when `I = ℝ`, it converges at every point of `ℝ × (-ε, ε)` for
   every `r > 0`.
3. Universal divergence on tall strips: for every stencil radius `p`, there is a threshold `H > 0`
   such that on any bounded open interval `I = (x₀ - a, x₀ + a)` and any target height `y` with
   `H * a < |y| < ε`, every sequence of consistent explicit schemes of stencil radius `p` whose
   sampling windows stay inside `I` and whose step counts tend to infinity fails to converge for
   some real-analytic `f : I → ℂ` extending holomorphically to `I × (-ε, ε)`.
-/

namespace OMA.S_mo_483989_c3

/-- One explicit constant-coefficient finite-difference step with stencil `[-p, p]`. -/
noncomputable def fdmStep (p : ℕ) (c : ℤ → ℂ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), c k * u (j + k)

/-- First-order consistency of `(p, c)` with `∂ᵧ F = i ∂ₓ F` at step ratio `lam = Δy / Δx`:
the single-step update is exact on affine holomorphic data `z ↦ α z + β`. -/
def IsConsistent (p : ℕ) (c : ℤ → ℂ) (lam : ℝ) : Prop :=
  (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), c k = 1) ∧
  (∑ k ∈ Finset.Icc (-(p : ℤ)) (p : ℤ), (k : ℂ) * c k = Complex.I * (lam : ℂ))

/-- Iterated explicit march at `x + i y` using `m` vertical steps of `fdmStep p c` with
horizontal grid spacing `dx`. -/
noncomputable def fdmMarch (p : ℕ) (c : ℤ → ℂ) (f : ℝ → ℂ) (x dx : ℝ) (m : ℕ) : ℂ :=
  ((fdmStep p c)^[m]) (fun j : ℤ => f (x + (j : ℝ) * dx)) 0

/-- One vertical step of the forward-Euler-in-`y`, centered-difference-in-`x` discretization
of `∂ᵧ F = i ∂ₓ F` with mesh ratio `ratio = Δx / Δy` (from `mo-483989-c2`). -/
noncomputable def centeredStep (ratio : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  u j + (Complex.I / (2 * (ratio : ℂ))) * (u (j + 1) - u (j - 1))

/-- The centered-difference march at `x + i y` with `n + 1` vertical steps and mesh ratio
`ratio` (from `mo-483989-c2`). -/
noncomputable def march (f : ℝ → ℂ) (x y ratio : ℝ) (n : ℕ) : ℂ :=
  ((centeredStep ratio)^[n + 1])
    (fun j : ℤ => f (x + (j : ℝ) * (ratio * (y / (n + 1 : ℕ))))) 0

theorem main :
    (∀ (p : ℕ) (c : ℤ → ℂ) (lam : ℝ), lam ≠ 0 → IsConsistent p c lam →
      ¬ ∃ C : ℝ, ∀ (n : ℕ) (u : ℤ → ℂ), (∀ j, ‖u j‖ ≤ 1) →
        ‖((fdmStep p c)^[n] u) 0‖ ≤ C) ∧
    (∀ (I : Set ℝ), IsOpen I → I.OrdConnected →
      ∀ (ε : ℝ), 0 < ε →
      ∀ (f : ℝ → ℂ), AnalyticOnNhd ℝ f I →
      ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F {z : ℂ | z.re ∈ I ∧ |z.im| < ε} →
      (∀ t ∈ I, F (t : ℂ) = f t) →
      ∀ (x y : ℝ), x ∈ I → |y| < ε →
      Set.Icc (x - |y| / 2) (x + |y| / 2) ⊆ I →
      ∀ (ratio : ℝ), 0 < ratio → Set.Icc (x - ratio * |y|) (x + ratio * |y|) ⊆ I →
      Filter.Tendsto (march f x y ratio) Filter.atTop
        (nhds (F ((x : ℂ) + (y : ℂ) * Complex.I)))) ∧
    (∀ p : ℕ, ∃ H : ℝ, 0 < H ∧
      ∀ (x₀ a y ε : ℝ), 0 < a → H * a < |y| → |y| < ε →
      ∀ (m : ℕ → ℕ) (dx : ℕ → ℝ) (c : ℕ → ℤ → ℂ),
        Filter.Tendsto m Filter.atTop Filter.atTop →
        (∀ n, 0 < m n) →
        (∀ n, 0 < dx n) →
        (∀ n, (p : ℝ) * (m n : ℝ) * dx n < a) →
        (∀ n, IsConsistent p (c n) (y / ((m n : ℝ) * dx n))) →
        ∃ (f : ℝ → ℂ) (F : ℂ → ℂ),
          AnalyticOnNhd ℝ f (Set.Ioo (x₀ - a) (x₀ + a)) ∧
          DifferentiableOn ℂ F {z : ℂ | z.re ∈ Set.Ioo (x₀ - a) (x₀ + a) ∧ |z.im| < ε} ∧
          (∀ t ∈ Set.Ioo (x₀ - a) (x₀ + a), F (t : ℂ) = f t) ∧
          ¬ ∃ L : ℂ, Filter.Tendsto (fun n => fdmMarch p (c n) f x₀ (dx n) (m n))
            Filter.atTop (nhds L)) := by
  sorry

end OMA.S_mo_483989_c3
