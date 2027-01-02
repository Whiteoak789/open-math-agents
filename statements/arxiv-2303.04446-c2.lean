-- corrects: arxiv-2303.04446
import Mathlib

/-!
# The direct Lyapunov condition of instability is necessary

Source: Mathieu Bajodek, Hugo Lhachemi and Giorgio Valmorbida, *Instability conditions for
reaction-diffusion-ODE systems*, https://arxiv.org/abs/2303.04446. The abstract says that the numerical
results "allow us to conjecture that these conditions seem to be necessary and sufficient". Theorem 3
proves that the direct condition is sufficient.

**What was wrong.** The statement was restricted to one scalar equation x' = a x + b ∂z in the place of
the system of n_x equations, and to unstable systems with a real growth rate σ > 0. The source has any
number n_x of equations, and the unstable characteristic roots may be complex.

**What changed.** The number of equations is arbitrary, A, B and C are matrices, and every system with a
characteristic root σ ∈ ℂ with Re σ > 0 is considered.

Notes.
* System (1): x' = A x + B ∂z(t, θ_o), ∂_t z = (ν ∂² + λ) z on (0, θ_i), z(t, 0) = C x(t),
  z(t, θ_i) = 0, with ν > 0, θ_i > 0 and θ_o ∈ [0, θ_i].
* By Theorem 1 the system is globally asymptotically stable if and only if all characteristic roots have
  a negative real part. `Unstable` asks for an eigenvalue σ of the operator (2) with Re σ > 0. The
  systems on the border (the largest real part is 0) are left out, because the strict inequalities of a
  finite order cannot be expected to decide them.
* Theorem 3 uses the order n and a basis of the polynomials of degree less than n (the Legendre
  polynomials). A triplet (P, Q_n, T_n) is the same as a symmetric bilinear form on ℝ^(n_x) × ℝ[θ]_(<n).
  Its two matrix inequalities say that the form is positive, and that its derivative along the system is
  negative on the nonzero states with the boundary conditions z(0) = C x and z(θ_i) = 0.
* The other condition of the source (Corollary 2) starts from a solution of the equations (37), which
  exists only for some systems. It is not stated here.
-/

namespace OMA.S_arxiv_2303_04446_c2

open Polynomial

/-- The parameters of system (1) with `m` ordinary differential equations. -/
structure System (m : ℕ) where
  A : Matrix (Fin m) (Fin m) ℝ
  B : Fin m → ℝ
  C : Fin m → ℝ
  ν : ℝ
  lam : ℝ
  θi : ℝ
  θo : ℝ
  ν_pos : 0 < ν
  θi_pos : 0 < θi
  θo_mem : θo ∈ Set.Icc 0 θi

/-- The system has a characteristic root with a positive real part. -/
def Unstable {m : ℕ} (S : System m) : Prop :=
  ∃ (σ : ℂ) (x : Fin m → ℂ) (z : ℝ → ℂ), 0 < σ.re ∧ ContDiff ℝ 2 z ∧
    (x ≠ 0 ∨ ∃ t ∈ Set.Ioo 0 S.θi, z t ≠ 0) ∧
    z 0 = ∑ j, (S.C j : ℂ) * x j ∧ z S.θi = 0 ∧
    (∀ i, ∑ j, (S.A i j : ℂ) * x j + (S.B i : ℂ) * deriv z S.θo = σ * x i) ∧
    ∀ t ∈ Set.Ioo 0 S.θi, (S.ν : ℂ) * deriv (deriv z) t + (S.lam : ℂ) * z t = σ * z t

/-- The states (x, z) with `z` a polynomial of degree less than `n`. -/
abbrev States (m n : ℕ) := (Fin m → ℝ) × degreeLT ℝ n

/-- The derivative of a polynomial of degree less than `n`. -/
noncomputable def diff (n : ℕ) (p : degreeLT ℝ n) : degreeLT ℝ n :=
  ⟨derivative (p : ℝ[X]),
    mem_degreeLT.2 (degree_derivative_le.trans_lt (mem_degreeLT.1 p.property))⟩

/-- The operator (2) of the system on these states. -/
noncomputable def generator {m : ℕ} (S : System m) (n : ℕ) (v : States m n) : States m n :=
  (fun i => ∑ j, S.A i j * v.1 j + S.B i * ((diff n v.2 : degreeLT ℝ n) : ℝ[X]).eval S.θo,
    S.ν • diff n (diff n v.2) + S.lam • v.2)

/-- The boundary conditions. -/
def Boundary {m : ℕ} (S : System m) {n : ℕ} (v : States m n) : Prop :=
  (v.2 : ℝ[X]).eval 0 = ∑ j, S.C j * v.1 j ∧ (v.2 : ℝ[X]).eval S.θi = 0

/-- The two matrix inequalities of Theorem 3 have a solution at the order `n`. -/
def Feasible {m : ℕ} (S : System m) (n : ℕ) : Prop :=
  ∃ V : LinearMap.BilinForm ℝ (States m n),
    (∀ u v, V u v = V v u) ∧ (∀ v, v ≠ 0 → 0 < V v v) ∧
    ∀ v, v ≠ 0 → Boundary S v → V (generator S n v) v < 0

/-- If the system has an exponentially growing mode, the condition of Theorem 3 detects it at some order. -/
theorem main : ∀ m : ℕ, 0 < m → ∀ S : System m, Unstable S → ∃ n : ℕ, ¬ Feasible S n := by sorry

end OMA.S_arxiv_2303_04446_c2
