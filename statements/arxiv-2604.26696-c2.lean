-- corrects: arxiv-2604.26696
import Mathlib

/-!
# Scalar-flat Kähler surfaces whose Weyl tensor annihilates the Ricci form

Source: https://arxiv.org/abs/2604.26696 (Derdzinski, Kim and Park, Scalar-flat Kähler surfaces
whose Weyl tensor annihilates the Ricci form), version 3, Conjecture (1.1): "any scalar-flat
Kähler surface in which the Weyl tensor acting on 2-forms annihilates the Ricci form must have
parallel Ricci tensor".

**What was wrong.** The statement was Lemma 3.3 of the source, that a rotation of the frame
preserves the metric, the complex structure and the curvature. It is an identity for constant
tensors, and the source proves it.

**What changed.** The conjecture is stated in the form of the exterior system (1.7).

Notes.
* The source says: "Conjecture (1.1) is equivalent to the following statement: the system (1.7)
  implies that one of the functions λ, σ vanishes identically." The system has two functions λ, σ
  and eight 1-forms A, B, C, D, F, G, L, S on a connected manifold of dimension four. A, B, C, D
  form the dual of an orthonormal frame, the other four give the connection, λ gives the Ricci form
  and σ the Weyl tensor.
* The conjecture is local, so the manifold is a connected open set U of ℝ^4.
* A 1-form is a map from ℝ^4 to the dual space of ℝ^4. The exterior derivative and the wedge
  product are written by their values on two vectors.
* The source proves the conjecture on compact surfaces and in two more special cases.
-/

namespace OMA.S_arxiv_2604_26696_c2

open scoped ContDiff

/-- The space of dimension four. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 4)

/-- A 1-form on the space of dimension four. -/
abbrev OneForm : Type := V → V →L[ℝ] ℝ

/-- The exterior derivative of a 1-form at x, on the vectors v and w. -/
noncomputable def d (α : OneForm) (x v w : V) : ℝ := fderiv ℝ α x v w - fderiv ℝ α x w v

/-- The wedge product of two 1-forms at x, on the vectors v and w. -/
def wedge (α β : OneForm) (x v w : V) : ℝ := α x v * β x w - α x w * β x v

/-- The system (1.7) of the source on the set U, with E = (S + L) / 2 and H = (S - L) / 2. -/
def System (U : Set V) (lam sig : V → ℝ) (A B C D F G L S : OneForm) : Prop :=
  let E : OneForm := fun x => (1 / 2 : ℝ) • (S x + L x)
  let H : OneForm := fun x => (1 / 2 : ℝ) • (S x - L x)
  ∀ x ∈ U, LinearIndependent ℝ ![A x, B x, C x, D x] ∧ ∀ v w : V,
    d A x v w = wedge B E x v w + wedge C F x v w + wedge D G x v w ∧
    d B x v w = -wedge A E x v w + wedge D F x v w - wedge C G x v w ∧
    d C x v w = -wedge A F x v w + wedge B G x v w + wedge D H x v w ∧
    d D x v w = -wedge B F x v w - wedge A G x v w - wedge C H x v w ∧
    d F x v w = wedge L G x v w + sig x * (wedge A C x v w - wedge D B x v w) ∧
    d G x v w = -wedge L F x v w - sig x * (wedge A D x v w - wedge B C x v w) ∧
    d L x v w = -4 * wedge F G x v w - lam x * (wedge A B x v w + wedge C D x v w) ∧
    d S x v w = -lam x * (wedge A B x v w - wedge C D x v w)

/-- For every smooth solution of the system (1.7) on a connected open set, λ or σ vanishes. -/
theorem main : ∀ (U : Set V) (lam sig : V → ℝ) (A B C D F G L S : OneForm),
    IsOpen U → IsConnected U → ContDiffOn ℝ ∞ lam U → ContDiffOn ℝ ∞ sig U →
    (∀ α ∈ [A, B, C, D, F, G, L, S], ContDiffOn ℝ ∞ α U) →
    System U lam sig A B C D F G L S → (∀ x ∈ U, lam x = 0) ∨ (∀ x ∈ U, sig x = 0) := by sorry

end OMA.S_arxiv_2604_26696_c2
