-- corrects: arxiv-2505.21477
import Mathlib

/-!
# Connected real varieties that are not stably rational, over the real numbers

Source: https://arxiv.org/abs/2505.21477 (version 2, *Variétés réelles semi-algébriquement connexes
non stablement rationnelles*, Journal de l'École polytechnique 13 (2026)), abstract: the source
constructs "the first examples of smooth intersections of two quadrics in P^5 and smooth cubic
hypersurfaces in P^4 which are not stably rational but for which the space X(R) of R-points is
semi-algebraically connected", where R is the field of real Puiseux series. "The question of
constructing such examples over the field of real numbers remains open."

**What was wrong.** The statement was a remark on intersections of two quadrics that contain a line:
they are rational. No example over the real numbers was asked for.

**What changed.** The existence of the examples over the real numbers is stated, for both classes of
varieties named in the source.

Notes.
* A variety is given by its homogeneous equations with real coefficients. It is smooth of the
  expected dimension when the gradients of the equations are linearly independent at every complex
  point. Both classes have dimension 3.
* The real points form a subspace of the real projective space. The space is embedded in the space of
  matrices by sending the line of a unit vector v to the matrix with entries v i * v j. Connected
  spaces are not empty.
* X of dimension 3 is stably rational when X times some projective space is birational to a
  projective space. The affine cone over X is birational to X times a line, so this is the same as:
  the field of fractions of the coordinate ring of the cone, with m more variables, is a field of
  rational functions in m + 4 variables over the real numbers, for some m.
-/

namespace OMA.S_arxiv_2505_21477_c2

open MvPolynomial

/-- The equations define a smooth projective variety of codimension c. -/
def IsSmooth {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, z ≠ 0 → (∀ j, aeval z (f j) = 0) →
    LinearIndependent ℂ (fun j : Fin c => fun i : Fin n => aeval z (pderiv i (f j)))

/-- The space of real points, as a subspace of the space of matrices. -/
def realPoints {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  (fun v : Fin n → ℝ => Matrix.vecMulVec v v) '' {v | ∑ i, v i ^ 2 = 1 ∧ ∀ j, eval v (f j) = 0}

/-- The coordinate ring of the affine cone. -/
abbrev ConeRing {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) ℝ) : Type :=
  MvPolynomial (Fin n) ℝ ⧸ Ideal.span (Set.range f)

/-- A variety of dimension 3 is stably rational over the real numbers. -/
def IsStablyRational {n c : ℕ} (f : Fin c → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ m : ℕ, Nonempty (FractionRing (MvPolynomial (Fin m) (ConeRing f)) ≃ₐ[ℝ]
    FractionRing (MvPolynomial (Fin (m + 4)) ℝ))

/-- There are a smooth intersection of two quadrics in P^5 and a smooth cubic hypersurface in P^4
over the real numbers whose real points are connected and which are not stably rational. -/
theorem main :
    (∃ q : Fin 2 → MvPolynomial (Fin 6) ℝ, (∀ j, (q j).IsHomogeneous 2) ∧ IsSmooth q ∧
      IsConnected (realPoints q) ∧ ¬ IsStablyRational q) ∧
    (∃ f : Fin 1 → MvPolynomial (Fin 5) ℝ, (∀ j, (f j).IsHomogeneous 3) ∧ IsSmooth f ∧
      IsConnected (realPoints f) ∧ ¬ IsStablyRational f) := by sorry

end OMA.S_arxiv_2505_21477_c2
