-- corrects: arxiv-2407.16000
import Mathlib

/-!
# Hilbert functions of rings in which general linear forms are exact zero divisors

Source: https://arxiv.org/abs/2407.16000, Section 2, Conjecture 2.2: "Assume that R is a standard
graded algebra, and d > 0 is such that for general linear forms ℓ, there exists Q of degree d - 1
such that (ℓ, Q) is a pair of exact zero divisors. Then dim(R_d) = dim(R_{d-1}) - 1."

**What was wrong.** The statement was Example 3.3 of the source, one explicit pair of exact zero
divisors. The Hilbert function did not appear.

**What changed.** Conjecture 2.2 is stated.

Notes.
* As in the source, k is an algebraically closed field of characteristic 0. A standard graded
  k-algebra is the quotient R of k[x_1, ..., x_n] by a homogeneous ideal I. R_e is the image of the
  forms of degree e. We ask that R is not the zero ring.
* Here e = d - 1, so there is no subtraction: the claim is dim(R_{e+1}) + 1 = dim(R_e).
* (ℓ, Q) is a pair of exact zero divisors if the annihilator of ℓ is the ideal (Q) and the
  annihilator of Q is the ideal (ℓ).
* "General linear forms" are those with coefficients in a nonempty Zariski open subset of k^n. Such
  a subset contains the set of points where some nonzero polynomial p does not vanish. This set is
  again open and nonempty, since k is infinite.
* The source proves the claim for monomial ideals, and for ideals generated in degree 2 in which all
  but one of the generators are monomials.
-/

namespace OMA.S_arxiv_2407_16000_c2

open MvPolynomial

/-- The grading of the polynomial ring by the degree. Mathlib does not make it a global instance. -/
noncomputable local instance (k : Type) [Field k] (n : ℕ) :
    GradedAlgebra (homogeneousSubmodule (Fin n) k) :=
  MvPolynomial.gradedAlgebra

/-- The linear form with coefficients a. -/
noncomputable def linForm {k : Type} [Field k] {n : ℕ} (a : Fin n → k) :
    MvPolynomial (Fin n) k :=
  ∑ i, C (a i) * X i

/-- The elements r and s form a pair of exact zero divisors: each generates the annihilator of the
other. -/
def IsExactPair {R : Type} [CommRing R] (r s : R) : Prop :=
  (∀ u : R, r * u = 0 ↔ s ∣ u) ∧ (∀ u : R, s * u = 0 ↔ r ∣ u)

/-- The dimension over k of the degree e part of the quotient by I. -/
noncomputable def hilbertFn {k : Type} [Field k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (e : ℕ) : ℕ :=
  Module.finrank k ((homogeneousSubmodule (Fin n) k e).map (Ideal.Quotient.mkₐ k I).toLinearMap)

/-- If a general linear form and a form of degree e are a pair of exact zero divisors, then the
Hilbert function drops by one from degree e to degree e + 1. -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)),
    I.IsHomogeneous (homogeneousSubmodule (Fin n) k) → I ≠ ⊤ → ∀ e : ℕ,
    (∃ p : MvPolynomial (Fin n) k, p ≠ 0 ∧ ∀ a : Fin n → k, eval a p ≠ 0 →
      ∃ Q : MvPolynomial (Fin n) k, Q.IsHomogeneous e ∧
        IsExactPair (Ideal.Quotient.mk I (linForm a)) (Ideal.Quotient.mk I Q)) →
    hilbertFn I (e + 1) + 1 = hilbertFn I e := by
  sorry

end OMA.S_arxiv_2407_16000_c2
