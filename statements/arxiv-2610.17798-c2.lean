-- corrects: arxiv-2610.17798
import Mathlib

/-!
# Kazhdan-Lusztig polynomials of lattice Bruhat intervals have M-sequences as coefficients

Source: https://arxiv.org/abs/2610.17798 (version 1), Conjecture 1.3: "If [x,y] is a lattice Bruhat
interval in any Coxeter group, then the coefficients of P_{x,y}(q) form an M-sequence."

**What was wrong.** The statement was Theorem 1.1 of the source (such an interval is the face
lattice of a convex polytope), which is proved there. Kazhdan-Lusztig polynomials did not appear.

**What changed.** Conjecture 1.3 is stated, for all Coxeter systems.

Notes.
* The Bruhat order is given by subwords: x ≤ y if a reduced word of x is a subword of a reduced word
  of y.
* The R-polynomials and the Kazhdan-Lusztig polynomials are given by the properties that determine
  them (Kazhdan and Lusztig; Björner and Brenti, Combinatorics of Coxeter Groups, Theorems 5.1.1 and
  5.1.4). Both families exist and are unique, so the statement is about the usual polynomials.
* The sum in `IsKL` has finitely many nonzero terms, because the interval [x, y] is finite.
  `reflect n p` is q^n p(1/q) for a polynomial p of degree at most n.
* The source defines an M-sequence as the sequence of the dimensions of the graded parts of a
  standard graded Artinian algebra over a field. By Macaulay's theorem this is the same as: there
  is a finite set of monomials, closed under division, with c_i monomials of degree i for all i.
  This form is used here.
* For x = y the polynomial is 1 and the set {1} works. In the symmetric group of degree 4 two
  intervals that are lattices have the polynomial 1 + q, all the others have 1.
-/

namespace OMA.S_arxiv_2610_17798_c2

open Polynomial

/-- The Bruhat order, by subwords of reduced words. -/
def BruhatLE {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W) (x y : W) :
    Prop :=
  ∃ u v : List I, cs.IsReduced u ∧ cs.IsReduced v ∧ cs.wordProd u = x ∧ cs.wordProd v = y ∧
    u.Sublist v

/-- The Bruhat interval [x, y] is a lattice: two elements have a meet and a join in it. -/
def IsLatticeInterval {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (x y : W) : Prop :=
  let J : Set W := {z | BruhatLE cs x z ∧ BruhatLE cs z y}
  ∀ a ∈ J, ∀ b ∈ J,
    (∃ l ∈ J, BruhatLE cs l a ∧ BruhatLE cs l b ∧
      ∀ z ∈ J, BruhatLE cs z a → BruhatLE cs z b → BruhatLE cs z l) ∧
    (∃ u ∈ J, BruhatLE cs a u ∧ BruhatLE cs b u ∧
      ∀ z ∈ J, BruhatLE cs a z → BruhatLE cs b z → BruhatLE cs u z)

/-- The family of the R-polynomials of the Coxeter system. -/
def IsR {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (R : W → W → ℤ[X]) : Prop :=
  (∀ x y, ¬ BruhatLE cs x y → R x y = 0) ∧ (∀ x, R x x = 1) ∧
  (∀ (x y : W) (i : I), cs.IsRightDescent y i → cs.IsRightDescent x i →
    R x y = R (x * cs.simple i) (y * cs.simple i)) ∧
  (∀ (x y : W) (i : I), cs.IsRightDescent y i → ¬ cs.IsRightDescent x i →
    R x y = X * R (x * cs.simple i) (y * cs.simple i) + (X - 1) * R x (y * cs.simple i))

/-- The family of the Kazhdan-Lusztig polynomials, for the family R of the R-polynomials. -/
def IsKL {I W : Type} [Group W] {M : CoxeterMatrix I} (cs : CoxeterSystem M W)
    (R P : W → W → ℤ[X]) : Prop :=
  (∀ x y, ¬ BruhatLE cs x y → P x y = 0) ∧ (∀ x, P x x = 1) ∧
  (∀ x y, BruhatLE cs x y → x ≠ y →
    2 * (P x y).natDegree + 1 ≤ cs.length y - cs.length x) ∧
  (∀ x y, BruhatLE cs x y →
    (P x y).reflect (cs.length y - cs.length x) = ∑ᶠ z : W, R x z * P z y)

/-- The sequence c is an M-sequence: it counts by degree the monomials in a finite set of monomials
that is nonempty and closed under division. -/
def IsMSequence (c : ℕ → ℤ) : Prop :=
  ∃ (n : ℕ) (S : Finset (Fin n →₀ ℕ)), S.Nonempty ∧ IsLowerSet (S : Set (Fin n →₀ ℕ)) ∧
    ∀ i : ℕ, c i = (Set.ncard {m : Fin n →₀ ℕ | m ∈ S ∧ m.degree = i} : ℤ)

/-- The coefficients of the Kazhdan-Lusztig polynomial of a lattice Bruhat interval form an
M-sequence. -/
theorem main : ∀ (I W : Type) [Group W] (M : CoxeterMatrix I) (cs : CoxeterSystem M W)
    (R P : W → W → ℤ[X]), IsR cs R → IsKL cs R P →
    ∀ x y : W, BruhatLE cs x y → IsLatticeInterval cs x y →
      IsMSequence (fun i => (P x y).coeff i) := by
  sorry

end OMA.S_arxiv_2610_17798_c2
