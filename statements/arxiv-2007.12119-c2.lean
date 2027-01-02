-- corrects: arxiv-2007.12119
import Mathlib

/-!
# The dimension of the family of determinantal schemes of a matrix of forms of one degree

Source: https://arxiv.org/abs/2007.12119 (v2; Memoirs AMS 286, 2023), J. O. Kleppe and R. M.
Miró-Roig, *Deformation and unobstructedness of determinantal schemes*, Section 10, Conjecture 10.3.
For t × (t + c - 1) matrices of forms of degree e in n + 1 variables, the family W of the schemes
defined by the minors of size t - r + 1 has the dimension
t (t + c - 1) binom(e + n, n) - t² - (t + c - 1)² + 1, if c > 2 - r and the coordinate ring A of the
scheme has dim A ≥ 2, and dim A ≥ 3 when c = 1.

**What was wrong.** The statement was an identity between two sums of binomial coefficients (the
number λ of the source does not change when the matrix is transposed).

**What changed.** Conjecture 10.3 is stated over ℂ.

Notes.
* Here m = t + c - 1 is the number of columns and s = t - r + 1 the size of the minors. So c > 2 - r
  is s < m, and dim A = n + 1 - (t - s + 1)(m - s + 1) for the schemes of the family.
* The family is the image of the space of matrices under 𝒜 ↦ I_s(𝒜). In characteristic 0 its
  dimension is the rank of the derivative at a general matrix. The kernel of the derivative at 𝒜 is
  the set of the ℬ for which the derivative of each s × s minor in the direction ℬ lies in I_s(𝒜).
  It always contains the matrices P𝒜 + 𝒜Q with constant P and Q, which have dimension
  t² + m² - 1 for general 𝒜. So the conjecture says that the kernel has no other element.
* "General" means: outside the zero set of some nonzero polynomial in the coefficients of 𝒜.
* A computation with random matrices over a prime field found the predicted kernel in eight cases
  with (t, m, s) up to (3, 4, 2), and a larger one for dim A = 2 and m = t, which is excluded.
* The source proves the case of maximal minors (s = t) and other cases. No later proof was found.
-/

namespace OMA.S_arxiv_2007_12119_c2

open MvPolynomial

/-- The exponents of the monomials of degree `e` in `n + 1` variables. -/
abbrev Exponent (n e : ℕ) := {a : Fin (n + 1) →₀ ℕ // ∑ i, a i = e}

/-- All entries are forms of degree `e`. -/
def IsFormMatrix {n t m : ℕ} (e : ℕ)
    (A : Matrix (Fin t) (Fin m) (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  ∀ i j, (A i j).IsHomogeneous e

/-- The ideal of the minors of size `s`. -/
noncomputable def minorIdeal {n t m : ℕ} (s : ℕ)
    (A : Matrix (Fin t) (Fin m) (MvPolynomial (Fin (n + 1)) ℂ)) :
    Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  Ideal.span {d | ∃ (f : Fin s → Fin t) (g : Fin s → Fin m), d = (A.submatrix f g).det}

/-- The derivative at `A`, in the direction `B`, of the minor with the rows `f` and columns `g`. -/
noncomputable def minorDeriv {n t m s : ℕ} (A B : Matrix (Fin t) (Fin m) (MvPolynomial (Fin (n + 1)) ℂ))
    (f : Fin s → Fin t) (g : Fin s → Fin m) : MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ k : Fin s, ((A.submatrix f g).updateRow k ((B.submatrix f g) k)).det

/-- For a general matrix, only the directions `P A + A Q` keep the ideal of minors to first order. -/
theorem main : ∀ n t m s e : ℕ, 2 ≤ s → s ≤ t → s < m → 1 ≤ e →
    (if m = t then 3 else 2) + (t - s + 1) * (m - s + 1) ≤ n + 1 →
    ∃ Φ : MvPolynomial (Fin t × Fin m × Exponent n e) ℂ, Φ ≠ 0 ∧
      ∀ A : Matrix (Fin t) (Fin m) (MvPolynomial (Fin (n + 1)) ℂ), IsFormMatrix e A →
        eval (fun x : Fin t × Fin m × Exponent n e => coeff x.2.2.1 (A x.1 x.2.1)) Φ ≠ 0 →
        ∀ B : Matrix (Fin t) (Fin m) (MvPolynomial (Fin (n + 1)) ℂ), IsFormMatrix e B →
          (∀ (f : Fin s → Fin t) (g : Fin s → Fin m), minorDeriv A B f g ∈ minorIdeal s A) →
          ∃ (P : Matrix (Fin t) (Fin t) ℂ) (Q : Matrix (Fin m) (Fin m) ℂ),
            B = P.map (fun z => (C z : MvPolynomial (Fin (n + 1)) ℂ)) * A +
              A * Q.map (fun z => (C z : MvPolynomial (Fin (n + 1)) ℂ)) := by sorry

end OMA.S_arxiv_2007_12119_c2
