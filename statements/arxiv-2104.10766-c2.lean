-- corrects: arxiv-2104.10766
import Mathlib

/-!
# Real rank zero and finite nuclear dimension imply finite complexity

Source: https://arxiv.org/abs/2104.10766 (version 4), Section 1.3, Conjecture 1.8: "Any separable
unital C*-algebra with real rank zero and finite nuclear dimension has finite complexity."

**What was wrong.** The statement was Lemma 2.3 of the source, a standard perturbation bound for the
spectrum. Finite complexity did not occur.

**What changed.** The conjecture itself is stated.

Notes.
* Definition 1.1: A decomposes over a class if for every finite subset X of the unit ball and every
  ε > 0 there are C*-subalgebras C, D, E of A in the class that contain the unit of A, and a
  positive contraction h in E, with (i) ‖[h, x]‖ < ε, (ii) h x, (1 - h) x and h (1 - h) x within ε
  of C, D and E, for x in X, and (iii) the unit ball of E within ε of C and of D.
* Definition 1.3: the class of rank 0 consists of the algebras that are locally finite-dimensional,
  the class of rank α of those that decompose over the classes of smaller rank, and an algebra has
  finite complexity if it has some ordinal rank. So finite complexity is the smallest class that
  contains the locally finite-dimensional algebras and every algebra that decomposes over the class.
  This is the form used here. All algebras that occur are subalgebras of A with the unit of A.
* Nuclear dimension at most n is the definition of Winter and Zacharias: approximate factorisations
  of the identity through a sum of n + 1 finite-dimensional algebras, with a completely positive
  contraction ψ into the sum and a map φ back that is a completely positive contraction of order
  zero on each summand.
* φ is completely positive iff all sums of b_i* φ(a_i* a_j) b_j are positive. A positive element is
  one of the form c* c.
* Real rank zero, for a unital algebra: the invertible self-adjoint elements are dense in the
  self-adjoint ones.
* The conjecture would imply the universal coefficient theorem for all separable nuclear
  C*-algebras, as the source explains. Conjecture 1.9 (subhomogeneous algebras) is not part of the
  statement.
-/

namespace OMA.S_arxiv_2104_10766_c2

/-- The element x is within ε of the subalgebra C. -/
def Near {A : Type} [CStarAlgebra A] (ε : ℝ) (x : A) (C : StarSubalgebra ℂ A) : Prop :=
  ∃ c ∈ C, ‖x - c‖ < ε

/-- B is locally finite-dimensional: finite subsets are approximately contained in
finite-dimensional subalgebras. -/
def LocallyFiniteDimensional {A : Type} [CStarAlgebra A] (B : StarSubalgebra ℂ A) : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε → (∀ x ∈ X, x ∈ B) →
    ∃ C : StarSubalgebra ℂ A, C ≤ B ∧ FiniteDimensional ℂ C ∧ ∀ x ∈ X, Near ε x C

/-- B decomposes over the class P (Definition 1.1 of the source). -/
def DecomposesOver {A : Type} [CStarAlgebra A] (P : StarSubalgebra ℂ A → Prop)
    (B : StarSubalgebra ℂ A) : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε → (∀ x ∈ X, x ∈ B ∧ ‖x‖ ≤ 1) →
    ∃ (C D E : StarSubalgebra ℂ A) (h : A),
      (C ≤ B ∧ D ≤ B ∧ E ≤ B) ∧
      (IsClosed (C : Set A) ∧ IsClosed (D : Set A) ∧ IsClosed (E : Set A)) ∧
      (P C ∧ P D ∧ P E) ∧
      (∃ y ∈ E, h = star y * y) ∧ ‖h‖ ≤ 1 ∧
      (∀ x ∈ X, ‖h * x - x * h‖ < ε) ∧
      (∀ x ∈ X, Near ε (h * x) C ∧ Near ε ((1 - h) * x) D ∧ Near ε (h * (1 - h) * x) E) ∧
      ∀ e ∈ E, ‖e‖ ≤ 1 → Near ε e C ∧ Near ε e D

/-- B has finite complexity: it lies in every class that contains the locally finite-dimensional
algebras and all closed subalgebras that decompose over the class. -/
def HasFiniteComplexity {A : Type} [CStarAlgebra A] (B : StarSubalgebra ℂ A) : Prop :=
  ∀ P : StarSubalgebra ℂ A → Prop,
    (∀ C : StarSubalgebra ℂ A, IsClosed (C : Set A) → LocallyFiniteDimensional C → P C) →
    (∀ C : StarSubalgebra ℂ A, IsClosed (C : Set A) → DecomposesOver P C → P C) →
    P B

/-- Completely positive linear maps between C*-algebras. -/
def IsCompletelyPositive {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (φ : A →ₗ[ℂ] B) : Prop :=
  ∀ (m : ℕ) (a : Fin m → A) (b : Fin m → B), ∃ c : B,
    ∑ i, ∑ j, star (b i) * φ (star (a i) * a j) * b j = star c * c

/-- Maps of order zero: they send orthogonal positive elements to orthogonal elements. -/
def IsOrderZero {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (φ : A →ₗ[ℂ] B) : Prop :=
  ∀ x y : A, (star x * x) * (star y * y) = 0 → φ (star x * x) * φ (star y * y) = 0

/-- The nuclear dimension of A is at most n. -/
def NuclearDimensionLE (A : Type) [CStarAlgebra A] (n : ℕ) : Prop :=
  ∀ (X : Finset A) (ε : ℝ), 0 < ε →
    ∃ (F : Fin (n + 1) → Type) (_ : ∀ i, CStarAlgebra (F i))
      (ψ : ∀ i, A →ₗ[ℂ] F i) (φ : ∀ i, F i →ₗ[ℂ] A),
      (∀ i, FiniteDimensional ℂ (F i)) ∧
      (∀ i, IsCompletelyPositive (ψ i) ∧ ∀ a, ‖ψ i a‖ ≤ ‖a‖) ∧
      (∀ i, IsCompletelyPositive (φ i) ∧ (∀ a, ‖φ i a‖ ≤ ‖a‖) ∧ IsOrderZero (φ i)) ∧
      ∀ x ∈ X, ‖(∑ i, φ i (ψ i x)) - x‖ < ε

/-- Real rank zero for a unital C*-algebra. -/
def RealRankZero (A : Type) [CStarAlgebra A] : Prop :=
  ∀ a : A, IsSelfAdjoint a → ∀ ε : ℝ, 0 < ε → ∃ b : A, IsSelfAdjoint b ∧ IsUnit b ∧ ‖a - b‖ < ε

/-- Separable unital C*-algebras with real rank zero and finite nuclear dimension have finite
complexity. -/
theorem main : ∀ (A : Type) [CStarAlgebra A] [TopologicalSpace.SeparableSpace A],
    RealRankZero A → (∃ n : ℕ, NuclearDimensionLE A n) →
      HasFiniteComplexity (⊤ : StarSubalgebra ℂ A) := by
  sorry

end OMA.S_arxiv_2104_10766_c2
