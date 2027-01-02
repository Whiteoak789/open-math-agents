-- corrects: arxiv-2107.08947-c2
import Mathlib

/-!
# A quantitative basic lemma for closed semi-algebraic sets

Source: https://arxiv.org/abs/2107.08947 (Saugata Basu and Sarah Percival, *Efficient computation of
a semi-algebraic basis of the first homology group of a semi-algebraic set*), Section 2.2,
Conjecture 1: "Let X ⊂ R^k be a semi-algebraic set defined by a closed formula of complexity bounded
by C, and let dim X = n. Then there exists closed semi-algebraic subsets of X,
Z^(n-1) ⊃ ... ⊃ Z^(1) ⊃ Z^(0), with dim Z^(i) ≤ i, and H_q(X, Z^(i)) = 0 for 0 ≤ q ≤ i, such that for
each i, 0 ≤ i ≤ n - 1, the complexity of Z^(i) is bounded by C^{O(k^{i+1})}."

**What was wrong.** Only subsets of the real line were treated, where the chain is Z^(0) alone.

**What changed.** The conjecture on the existence of the sets is stated in every dimension. The
source proves the existence of Z^(0) and Z^(1) (Theorem 3).

Notes.
* The source adds that there should also be an algorithm that computes formulas for the sets, in
  the model where arithmetic operations on real numbers are counted. That sentence is not part of the
  statement below.
* A closed formula is built with "and" and "or" from conditions p = 0, p ≥ 0, p ≤ 0 with p in a
  finite set P of polynomials. Its complexity is the number of elements of P times the largest
  degree (Definition 2 of the source). C is at least 2: for C = 1 no power of C bounds anything.
* The dimension of a semi-algebraic set is equal to its Hausdorff dimension.
* Homology is singular homology with coefficients in a field F, and the homology of a pair is the
  homology of the quotient of the two singular chain complexes. Over the real numbers this is
  the homology used in the source.
* The constant in the exponent may depend on i and on F, and on nothing else.
-/

namespace OMA.S_arxiv_2107_08947_c3

open CategoryTheory CategoryTheory.Limits

/-- The space of dimension k. -/
abbrev Space (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- Sets defined by a closed formula with polynomials in P. -/
inductive IsClosedFormulaSet {k : ℕ} (P : Finset (MvPolynomial (Fin k) ℝ)) : Set (Space k) → Prop
  | zero (p : MvPolynomial (Fin k) ℝ) (h : p ∈ P) :
      IsClosedFormulaSet P {x | MvPolynomial.eval (fun i => x i) p = 0}
  | nonneg (p : MvPolynomial (Fin k) ℝ) (h : p ∈ P) :
      IsClosedFormulaSet P {x | 0 ≤ MvPolynomial.eval (fun i => x i) p}
  | nonpos (p : MvPolynomial (Fin k) ℝ) (h : p ∈ P) :
      IsClosedFormulaSet P {x | MvPolynomial.eval (fun i => x i) p ≤ 0}
  | inter (A B : Set (Space k)) (hA : IsClosedFormulaSet P A) (hB : IsClosedFormulaSet P B) :
      IsClosedFormulaSet P (A ∩ B)
  | union (A B : Set (Space k)) (hA : IsClosedFormulaSet P A) (hB : IsClosedFormulaSet P B) :
      IsClosedFormulaSet P (A ∪ B)

/-- The set is defined by a closed formula of complexity at most C. -/
def HasComplexityLE {k : ℕ} (A : Set (Space k)) (C : ℕ) : Prop :=
  ∃ P : Finset (MvPolynomial (Fin k) ℝ), IsClosedFormulaSet P A ∧
    P.card * P.sup MvPolynomial.totalDegree ≤ C

/-- The chain map of singular chains with coefficients in F given by the inclusion of Z in X. -/
noncomputable def chainInclusion (F : Type) [Field F] {k : ℕ} {Z X : Set (Space k)} (h : Z ⊆ X) :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} F)).obj (ModuleCat.of F F)).map
    (TopCat.ofHom (⟨Set.inclusion h, continuous_inclusion h⟩ : C(Z, X)))

/-- The homology of the pair (X, Z) in degree q is zero. -/
def RelativeHomologyIsZero (F : Type) [Field F] {k : ℕ} {Z X : Set (Space k)} (h : Z ⊆ X)
    (q : ℕ) : Prop :=
  IsZero ((cokernel (chainInclusion F h)).homology q)

/-- A closed semi-algebraic set X of dimension n has a chain of closed semi-algebraic subsets Z i of
dimension at most i, for i < n, with zero homology of the pair (X, Z i) up to degree i and with
complexity at most C to a power that is at most a constant times k ^ (i + 1). -/
theorem main : ∀ (F : Type) [Field F], ∃ a : ℕ → ℕ,
    ∀ (k C n : ℕ) (X : Set (Space k)), 1 ≤ k → 2 ≤ C → HasComplexityLE X C → dimH X = n →
      ∃ Z : ℕ → Set (Space k), (∀ i, i + 1 < n → Z i ⊆ Z (i + 1)) ∧
        ∀ i, i < n → HasComplexityLE (Z i) (C ^ (a i * k ^ (i + 1))) ∧ dimH (Z i) ≤ i ∧
          ∃ h : Z i ⊆ X, ∀ q, q ≤ i → RelativeHomologyIsZero F h q := by sorry

end OMA.S_arxiv_2107_08947_c3
