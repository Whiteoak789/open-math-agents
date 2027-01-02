-- corrects: arxiv-2208.09404
import Mathlib

/-!
# Non-squeezing for locally conformally symplectic maps

Source: https://arxiv.org/abs/2208.09404 (version 2), Yasha Savelyev, "Locally conformally
symplectic deformation of Gromov non-squeezing", Section 1.1.1, Conjecture 1 (also Conjecture 1.4 of
Oh and Savelyev, arXiv:2107.03551): "If R ≥ 1 there is no compactly supported, Hamiltonian lcs map
φ : R^{2n} × S¹ × S¹ → R^{2n} × S¹ × S¹, so that φ(closure of U) ⊂ U, for U := B_R × S¹ × S¹".

**What was wrong.** The old statement was about linear and affine maps M with Mᵀ J M = c J and the
volume of balls. This is linear algebra, and it is not in the source. The conjecture of the source
about Hamiltonian maps was not there.

**What changed.** This is Conjecture 1 itself, for all n ≥ 1 and all real R ≥ 1.

Notes.
* As in the source, S¹ = ℝ/ℤ, the contact form on R^{2n} × S¹ is λ = dθ - (1/2)(y dx - x dy), the Lee
  form α = dτ is the one of the second circle, and the lcs form is ω = dλ - α ∧ λ.
* A point is written (x, y, θ, τ) with θ and τ real. The Hamiltonian has period 1 in θ and in τ, so
  its flow is the lift of the flow on R^{2n} × S¹ × S¹. The set U depends on x and y only, so the
  condition on the closure of U is the same for the lift.
* A Hamiltonian lcs map is the time 1 map of the vector fields X_t with
  ω(X_t, ·) = dH_t - H_t α. The Hamiltonian has compact support, which is a bound on (x, y).
* Status: Bertelson, Chakravarthy and Sandon (arXiv:2511.16329, Theorem 1.4) prove that there is no
  such map from the closed set of radius R₁ into the open set of radius R₂ if an integer k satisfies
  π R₂² ≤ k ≤ π R₁². This gives the conjecture if π R² is an integer. They expect the other values
  and leave them to a later work.
-/

namespace OMA.S_arxiv_2208_09404_c2

/-- Points (x, y, θ, τ) of the universal cover of R^{2n} × S¹ × S¹, and its tangent vectors. -/
abbrev Pt (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ × ℝ

/-- The contact form λ = dθ - (1/2)(y dx - x dy) at p. -/
noncomputable def lam {n : ℕ} (p v : Pt n) : ℝ :=
  v.2.2.1 + (1 / 2) * (inner ℝ p.1 v.2.1 - inner ℝ p.2.1 v.1)

/-- The form dλ = dx ∧ dy. -/
noncomputable def dlam {n : ℕ} (v w : Pt n) : ℝ :=
  inner ℝ v.1 w.2.1 - inner ℝ v.2.1 w.1

/-- The lcs form ω = dλ - α ∧ λ at p, with the Lee form α = dτ. -/
noncomputable def omega {n : ℕ} (p v w : Pt n) : ℝ :=
  dlam v w - (v.2.2.2 * lam p w - w.2.2.2 * lam p v)

/-- A smooth time dependent Hamiltonian on R^{2n} × S¹ × S¹ with compact support. -/
def IsHamiltonian {n : ℕ} (H : ℝ → Pt n → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × Pt n => H q.1 q.2) ∧
    (∀ t x y θ τ, H t (x, y, θ + 1, τ) = H t (x, y, θ, τ)) ∧
    (∀ t x y θ τ, H t (x, y, θ, τ + 1) = H t (x, y, θ, τ)) ∧
    ∃ C : ℝ, ∀ t x y θ τ, C < ‖x‖ ^ 2 + ‖y‖ ^ 2 → H t (x, y, θ, τ) = 0

/-- A trajectory of the vector fields X_t given by ω(X_t, ·) = dH_t - H_t α. -/
def IsTrajectory {n : ℕ} (H : ℝ → Pt n → ℝ) (γ : ℝ → Pt n) : Prop :=
  ∀ t, ∃ X : Pt n, HasDerivAt γ X t ∧
    ∀ w : Pt n, omega (γ t) X w = fderiv ℝ (H t) (γ t) w - H t (γ t) * w.2.2.2

/-- No compactly supported Hamiltonian lcs map sends the closure of B_R × S¹ × S¹ into
B_R × S¹ × S¹ if R ≥ 1. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 1 ≤ R →
      ¬ ∃ H : ℝ → Pt n → ℝ, IsHamiltonian H ∧
        ∀ γ : ℝ → Pt n, IsTrajectory H γ →
          ‖(γ 0).1‖ ^ 2 + ‖(γ 0).2.1‖ ^ 2 ≤ R ^ 2 →
            ‖(γ 1).1‖ ^ 2 + ‖(γ 1).2.1‖ ^ 2 < R ^ 2 := by sorry

end OMA.S_arxiv_2208_09404_c2
