import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R11

open Arxiv.«2607.27197»

/-- Scaling all point-charge strengths by a nonzero real constant `c` preserves both the set
of electrostatic equilibria and the non-degeneracy of the Hessian of the Coulomb potential
at every point of `ℝ³`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (c : ℝ), c ≠ 0 →
    ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
      equilibria (fun j => c * q j) a = equilibria q a ∧
      (∀ x, HasNondegenerateHessianAt (potential (fun j => c * q j) a) x ↔
        HasNondegenerateHessianAt (potential q a) x)

/-- Polynomial bound for normalized charge configurations where the first charge has strength `1`. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → q ⟨0, hn⟩ = 1 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    (equilibria q a).encard ≤ (C * n ^ d : ℕ)

theorem main : H1 → H2 → type_of% @Arxiv.«2607.27197».maxwell_conjecture.variants.polynomial_bound := by
  intro h1 h2
  obtain ⟨C, d, hC⟩ := h2
  refine ⟨C, d, fun n hn q a ha hq hnd => ?_⟩
  set c : ℝ := (q ⟨0, hn⟩)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (hq ⟨0, hn⟩)
  obtain ⟨heq, hhess⟩ := h1 n c hc q a
  have hq' : ∀ j, c * q j ≠ 0 := fun j => mul_ne_zero hc (hq j)
  have hq0 : c * q ⟨0, hn⟩ = 1 := inv_mul_cancel₀ (hq ⟨0, hn⟩)
  have hnd' : ∀ x ∈ equilibria (fun j => c * q j) a,
      HasNondegenerateHessianAt (potential (fun j => c * q j) a) x := by
    intro x hx
    rw [heq] at hx
    exact (hhess x).mpr (hnd x hx)
  rw [← heq]
  exact hC n hn (fun j => c * q j) a ha hq' hq0 hnd'

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R11
