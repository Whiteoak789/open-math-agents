-- corrects: arxiv-2011.11206
import Mathlib

/-!
# Every fibered link in the 3-sphere is a real algebraic link

Source: https://arxiv.org/abs/2011.11206 (v4), R. N. Araújo dos Santos, E. L. Sanchez Quiceno, On
real algebraic links in the 3-sphere associated with mixed polynomials, Conjecture 1.1, which is
there taken from Benedetti and Shiota: "Every fibered link in S^3 is the link type of a polynomial
map f with isolated singularity at 0, briefly every fibered link is real algebraic."

**What was wrong.** The first statement was the first assertion of Proposition 3.3, on the weight
vectors of a radial mixed polynomial. It has no links.

**What changed.** The conjecture is stated, with the definitions of the introduction of the source.

Notes.
* A link L is fibered if the complement is a bundle over the circle with fibre the interior of a
  compact oriented surface whose boundary is L. `IsFibered` says this in the usual form of an open
  book: L has a neighbourhood which is a union of n copies of (circle) × (plane), with L as the
  zero section, and there the projection of the bundle is w / |w|, for w in the plane.
  The fibre can be any space. By the other conditions it is a surface of the right kind.
* f is given by two real polynomials in four variables, with f(0) = 0. The singularity at 0 is
  isolated: the derivative of f is surjective at all points near 0, other than 0.
* As in the source, the zero set of f in the sphere of radius ρ is ambient isotopic to L for all
  small ρ. The spheres are identified with the unit sphere by scaling.
* Links have no orientation here, as in the source.
* The converse, that real algebraic links are fibered, is a theorem of Milnor.
* The conjecture is known for several families, for example for closures of homogeneous braids
  (Bode, arXiv:2211.15394). It is called a conjecture in arXiv:2612.41601, of December 2026.
-/

open Topology

namespace OMA.S_arxiv_2011_11206_c2

/-- The space `ℝ⁴`. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := Metric.sphere (0 : R4) 1

/-- `L` is a fibered link: it is the binding of an open book decomposition of the sphere. -/
def IsFibered (L : Set S3) : Prop :=
  ∃ (n : ℕ) (g : Fin n × Circle × ℂ → S3) (φ : {x : S3 // x ∉ L} → Circle),
    IsOpenEmbedding g ∧
    (∀ p, g p ∈ L ↔ p.2.2 = 0) ∧
    (∀ x ∈ L, x ∈ Set.range g) ∧
    (∃ (F : Type) (_ : TopologicalSpace F),
      ∀ b : Circle, ∃ e : Bundle.Trivialization F φ, b ∈ e.baseSet) ∧
    ∀ (p : Fin n × Circle × ℂ) (h : g p ∉ L), ((φ ⟨g p, h⟩ : Circle) : ℂ) = p.2.2 / ‖p.2.2‖

/-- The map from `ℝ⁴` to `ℝ²` given by two polynomials. -/
noncomputable def polyMap (P : Fin 2 → MvPolynomial (Fin 4) ℝ) (x : R4) : Fin 2 → ℝ :=
  fun i => MvPolynomial.eval (fun j => x j) (P i)

/-- The map given by `P` sends `0` to `0`, and has no other singular point near `0`. -/
def HasIsolatedSingularity (P : Fin 2 → MvPolynomial (Fin 4) ℝ) : Prop :=
  polyMap P 0 = 0 ∧
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : R4, x ≠ 0 → ‖x‖ < ρ → Function.Surjective (fderiv ℝ (polyMap P) x)

/-- Two subsets of the sphere are ambient isotopic. -/
def AmbientIsotopic (K L : Set S3) : Prop :=
  ∃ H : unitInterval → (S3 ≃ₜ S3),
    Continuous (fun p : unitInterval × S3 => H p.1 p.2) ∧
    (∀ x, H 0 x = x) ∧ H 1 '' K = L

/-- `L` is the link of an isolated singularity of a polynomial map. -/
def IsRealAlgebraic (L : Set S3) : Prop :=
  ∃ P : Fin 2 → MvPolynomial (Fin 4) ℝ, HasIsolatedSingularity P ∧
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      AmbientIsotopic {x : S3 | polyMap P (ρ • (x : R4)) = 0} L

theorem main : ∀ L : Set S3, IsFibered L → IsRealAlgebraic L := by
  sorry

end OMA.S_arxiv_2011_11206_c2
