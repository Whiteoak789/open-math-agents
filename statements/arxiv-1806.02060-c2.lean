-- corrects: arxiv-1806.02060
import Mathlib

/-!
# Is irreducibility of differential varieties definable in families?

Source: https://arxiv.org/abs/1806.02060 (version 1), abstract: "The question of full
irreducibility remains open, it is known to be equivalent to the generalized Ritt problem." And
Section 4, after Corollary 4.1: "In fact the question of definability of irreducibility for
differential varieties is remarkably difficult (and remains open)".

**What was wrong.** The old statement was a bound for the coefficients of (t + 1) ⋯ (t + m), a
small step in the proof of Proposition 2.5 of the source. The question itself was not there.

**What changed.** This is the question itself: for a family V_a of differential varieties in a
differentially closed field of characteristic zero with m commuting derivations, the set of all a
such that V_a is irreducible is definable.

Notes.
* As in the source (Section 1), there are m commuting derivations, for any m. A family is given by
  a system F(x, y) = 0 of differential polynomials, and V_a is the set of solutions of F(x, a) = 0.
  Finite systems are enough, by the basis theorem of Ritt and Raudenbush.
* The variable with index (v, w), for a word w in the derivations, is for the derivative of the
  coordinate v along w. As the derivations commute, words that differ only by the order of the
  letters give the same derivative. So the solution sets are the same as with multi-indices.
* The theory of these fields has quantifier elimination. So the definable sets (with parameters in
  K) are the finite unions of sets given by finitely many equations and one inequation between
  differential polynomials. This is the definition used here.
* The field K is differentially closed: a finite system of equations and one inequation with a
  solution in an extension of K has a solution in K.
* Irreducible means irreducible over K, for the Kolchin topology: V is not empty, and if a product
  g h of two differential polynomials over K vanishes on V, then g or h vanishes on V.
* The source takes a saturated K. The statement for all K contains this case, and it follows from
  this case, because irreducibility over a differentially closed field is kept in larger ones.
* The source asks a question. The positive answer is stated. The case m = 0 is classical (algebraic
  varieties), and for m = 1 see arXiv:2611.27008 on the ordinary Ritt problem. For m ≥ 2 no answer
  was found.
-/

namespace OMA.S_arxiv_1806_02060_c2

/-- Differential polynomials over K in variables with index in ι, for m derivations. -/
abbrev DPoly (ι : Type) (m : ℕ) (K : Type) [CommRing K] : Type :=
  MvPolynomial (ι × List (Fin m)) K

/-- The derivative of b along the word w. -/
def derivWord {m : ℕ} {L : Type} [CommRing L] (D : Fin m → Derivation ℤ L L)
    (w : List (Fin m)) (b : L) : L :=
  w.foldr (fun i c => D i c) b

/-- The value of the differential polynomial f at the point x with coordinates in L. -/
noncomputable def dEval {ι : Type} {m : ℕ} {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
    (D : Fin m → Derivation ℤ L L) (x : ι → L) (f : DPoly ι m K) : L :=
  MvPolynomial.aeval (fun v : ι × List (Fin m) => derivWord D v.2 (x v.1)) f

/-- The derivations commute. -/
def Commuting {m : ℕ} {L : Type} [CommRing L] (D : Fin m → Derivation ℤ L L) : Prop :=
  ∀ (i j : Fin m) (b : L), D i (D j b) = D j (D i b)

/-- K is differentially closed: each finite system of equations and one inequation that has a
solution in an extension L with m commuting derivations has a solution in K. -/
def IsDifferentiallyClosed {m : ℕ} {K : Type} [Field K] (D : Fin m → Derivation ℤ K K) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] (E : Fin m → Derivation ℤ L L), Commuting E →
    (∀ (i : Fin m) (b : K), E i (algebraMap K L b) = algebraMap K L (D i b)) →
    ∀ (n : ℕ) (F : Finset (DPoly (Fin n) m K)) (g : DPoly (Fin n) m K),
      (∃ x : Fin n → L, (∀ f ∈ F, dEval E x f = 0) ∧ dEval E x g ≠ 0) →
      ∃ x : Fin n → K, (∀ f ∈ F, dEval D x f = 0) ∧ dEval D x g ≠ 0

/-- A definable subset of K^k (see the notes). -/
def IsDefinable {m k : ℕ} {K : Type} [Field K] (D : Fin m → Derivation ℤ K K)
    (S : Set (Fin k → K)) : Prop :=
  ∃ (N : ℕ) (P : Fin N → Finset (DPoly (Fin k) m K)) (q : Fin N → DPoly (Fin k) m K),
    S = {a | ∃ j, (∀ f ∈ P j, dEval D a f = 0) ∧ dEval D a (q j) ≠ 0}

/-- The variety V_a of the family given by F. The first n variables are the coordinates of the
point x, the last k variables are the parameters a. -/
def fiber {m n k : ℕ} {K : Type} [Field K] (D : Fin m → Derivation ℤ K K)
    (F : Finset (DPoly (Fin n ⊕ Fin k) m K)) (a : Fin k → K) : Set (Fin n → K) :=
  {x | ∀ f ∈ F, dEval D (Sum.elim x a) f = 0}

/-- V is irreducible over K. -/
def IsIrreducibleVariety {m n : ℕ} {K : Type} [Field K] (D : Fin m → Derivation ℤ K K)
    (V : Set (Fin n → K)) : Prop :=
  V.Nonempty ∧ ∀ g h : DPoly (Fin n) m K, (∀ x ∈ V, dEval D x (g * h) = 0) →
    (∀ x ∈ V, dEval D x g = 0) ∨ (∀ x ∈ V, dEval D x h = 0)

/-- For each family of differential varieties, irreducibility of V_a is a definable condition
on the parameter a. -/
theorem main :
    ∀ (m : ℕ) (K : Type) [Field K] [CharZero K] (D : Fin m → Derivation ℤ K K),
      Commuting D → IsDifferentiallyClosed D →
      ∀ (n k : ℕ) (F : Finset (DPoly (Fin n ⊕ Fin k) m K)),
        IsDefinable D {a : Fin k → K | IsIrreducibleVariety D (fiber D F a)} := by
  sorry

end OMA.S_arxiv_1806_02060_c2
