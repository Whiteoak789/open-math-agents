-- corrects: arxiv-2303.14266
import Mathlib

/-!
# The equivariant Segre symmetry for Quot schemes of points of the plane

Source: https://arxiv.org/abs/2303.14266 (v2; Moduli 2 (2025), e14, where it is Conjecture 1.15),
A. Bojko, J. Huang, Equivariant Segre and Verlinde invariants for Quot schemes, Conjecture 1.14:
"Let r, N > 0, S = ℂ². For E = ⊕_{i=1}^N O_S⟨y_i⟩, V = ⊕_{i=1}^r O_S⟨v_i⟩, we have the following
symmetry S_S(E, V; (-1)^N q) = S_S(V, E; (-1)^r q)."

**What was wrong.** The first statement was an identity between falling factorials and binomial
coefficients from a computation in Section 4. It has no Segre series.

**What changed.** Conjecture 1.14 is stated, with the Segre series given by torus localization,
as in Section 3.1 of the source.

Notes.
* The fixed points of the Quot scheme of length n quotients of E are the N-tuples μ of partitions
  with n boxes in all. A box is a pair (c, s) of natural numbers, and Q_j is the sum over the boxes
  of μ_j of t₁^(-c) t₂^(-s).
* By (3.3), the virtual tangent space at μ is the sum over i, j of
  (Q_j - (1 - t₁)(1 - t₂) Q̄_i Q_j) y_j / y_i. `mult A B a b` is the coefficient of t₁^a t₂^b in the
  first factor, for A = μ_i and B = μ_j. The Euler class is the product of the weights
  a λ₁ + b λ₂ + m_j - m_i, with these coefficients as exponents (they can be negative).
  The product is over a box which contains all a, b with a coefficient that is not 0.
* The Segre class is the inverse of the Chern class, so that its value at μ is the inverse of the
  product of 1 + w_i + m_j - c λ₁ - s λ₂ over i, j and the boxes of μ_j, see (3.5).
* m_j, w_i, λ₁, λ₂ are the weights of y_j, v_i, t₁, t₂. The conjecture is an identity of rational
  functions in them. It is stated for algebraically independent complex numbers, which is the same.
  Both sides are compared for each power q^n.
* The formula was run on a computer with exact rational weights. The symmetry holds for the 14 cases
  tried, with n ≤ 4, among them n = 3, N = r = 2.
-/

namespace OMA.S_arxiv_2303_14266_c2

/-- The coefficient of `t₁ ^ a * t₂ ^ b` in `Q_B - (1 - t₁) (1 - t₂) Q̄_A Q_B`. -/
def mult (A B : YoungDiagram) (a b : ℤ) : ℤ :=
  (∑ x ∈ B.cells, if (-(x.1 : ℤ) = a ∧ -(x.2 : ℤ) = b) then 1 else 0)
    - ∑ x ∈ A.cells, ∑ y ∈ B.cells,
      ((if (x.1 : ℤ) - y.1 = a ∧ (x.2 : ℤ) - y.2 = b then 1 else 0)
        - (if (x.1 : ℤ) - y.1 + 1 = a ∧ (x.2 : ℤ) - y.2 = b then 1 else 0)
        - (if (x.1 : ℤ) - y.1 = a ∧ (x.2 : ℤ) - y.2 + 1 = b then 1 else 0)
        + (if (x.1 : ℤ) - y.1 + 1 = a ∧ (x.2 : ℤ) - y.2 + 1 = b then 1 else 0))

/-- The Euler class of the virtual tangent space at the fixed point `μ`, with `n` boxes. -/
noncomputable def euler {N : ℕ} (n : ℕ) (t₁ t₂ : ℂ) (m : Fin N → ℂ) (μ : Fin N → YoungDiagram) :
    ℂ :=
  ∏ i, ∏ j, ∏ a ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), ∏ b ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
    ((a : ℂ) * t₁ + (b : ℂ) * t₂ + m j - m i) ^ mult (μ i) (μ j) a b

/-- The Chern class of the tautological bundle of `V` at the fixed point `μ`. -/
noncomputable def chern {N r : ℕ} (t₁ t₂ : ℂ) (m : Fin N → ℂ) (w : Fin r → ℂ)
    (μ : Fin N → YoungDiagram) : ℂ :=
  ∏ j, ∏ x ∈ (μ j).cells, ∏ i, (1 + w i + m j - (x.1 : ℂ) * t₁ - (x.2 : ℂ) * t₂)

/-- The coefficient of `q ^ n` in the Segre series of `E` and `V`, where `E` has the weights `m`
and `V` has the weights `w`. -/
noncomputable def segre {N r : ℕ} (n : ℕ) (t₁ t₂ : ℂ) (m : Fin N → ℂ) (w : Fin r → ℂ) : ℂ :=
  ∑ᶠ (μ : Fin N → YoungDiagram) (_ : ∑ j, (μ j).card = n),
    (chern t₁ t₂ m w μ)⁻¹ * (euler n t₁ t₂ m μ)⁻¹

theorem main : ∀ (N r : ℕ), 0 < N → 0 < r →
    ∀ (t₁ t₂ : ℂ) (m : Fin N → ℂ) (w : Fin r → ℂ),
      AlgebraicIndependent ℚ (Sum.elim ![t₁, t₂] (Sum.elim m w)) →
      ∀ n : ℕ, (-1) ^ (N * n) * segre n t₁ t₂ m w = (-1) ^ (r * n) * segre n t₁ t₂ w m := by
  sorry

end OMA.S_arxiv_2303_14266_c2
