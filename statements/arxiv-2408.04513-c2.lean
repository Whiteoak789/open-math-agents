-- corrects: arxiv-2408.04513
import Mathlib

/-!
# Extension of L¹ fields under a differential constraint of constant complex rank

Source: https://arxiv.org/abs/2408.04513 (v1), F. Gmeineder and S. Schiffer, Extensions of
divergence-free fields in L¹-based function spaces, Section 9.1. For a homogeneous operator
A v = ∑_{|β| = l} A_β ∂^β v with constant coefficients, from W-valued to Z-valued fields, and
L¹_A(Ω) = {u ∈ L¹(Ω; W) : A u = 0 in D'(Ω; Z)}, the paper asks "whether for Lipschitz bounded Ω
there is a bounded linear extension operator for L¹, i.e. E_A : L¹_A(Ω) → L¹_A(Ω')", leaves the
general case open, and says: "we conjecture that such an extension is possible for any A that
satisfies the (complex) constant rank property. That is, the Fourier symbol of A acting on the
complexification of W [...] has constant rank, i.e. the dimension of the kernel does not depend
on ξ", for ξ ∈ ℂⁿ \ {0}.

**What was wrong.** The first statement was Theorem 5.1 of the paper, which the paper proves: the
divergence on convex domains. The conjecture on general operators was not stated.

**What changed.** The conjecture of Section 9.1 is stated.

Notes.
* W = ℝᵃ and Z = ℝᵇ. The operator is written with one matrix `A k` for each l-tuple k of
  coordinates, A v = ∑_k A_k ∂_{k₁} ⋯ ∂_{k_l} v. Each homogeneous operator of order l has this
  form, and its symbol is ∑_k ξ_{k₁} ⋯ ξ_{k_l} A_k, up to a non-zero factor.
* A u = 0 is tested with scalar smooth functions with compact support in the open set, one
  component of Z at a time. The sign (-1)^l does not matter.
* Ω' is an open set that contains the closure of Ω, as in Theorem 2.1 of the paper (Ω ⋐ Ω').
* The operator is a linear map on all of L¹(Ω; W) for which the bound and the other properties are
  asked on L¹_A(Ω) only. A linear map on the subspace L¹_A(Ω) always has a linear extension to the
  whole space, so this is the same as a bounded linear operator on L¹_A(Ω).
* Lipschitz boundary: near each boundary point Ω is the set above the graph of a Lipschitz function
  g over the hyperplane orthogonal to a unit vector ν. The function is written on the whole space
  and is constant in the direction ν.
* Known: the exterior derivative (Proposition 9.1 of the paper), and so the divergence.
-/

namespace OMA.S_arxiv_2408_04513_c2

open MeasureTheory
open scoped ContDiff

/-- The space `ℝⁿ`. -/
abbrev Space (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A bounded open set with Lipschitz boundary. -/
def IsBoundedLipschitz {n : ℕ} (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω, ∃ U : Set (Space n), IsOpen U ∧ x ∈ U ∧
      ∃ (ν : Space n) (g : Space n → ℝ) (K : NNReal), ‖ν‖ = 1 ∧ LipschitzWith K g ∧
        (∀ (y : Space n) (t : ℝ), g (y + t • ν) = g y) ∧
        ∀ y ∈ U, y ∈ Ω ↔ g y < inner ℝ ν y

/-- The coefficients of a homogeneous operator of order `l` from `ℝᵃ` to `ℝᵇ`. -/
abbrev Coefficients (n l a b : ℕ) : Type := (Fin l → Fin n) → Matrix (Fin b) (Fin a) ℝ

/-- The symbol of the operator at a complex vector. -/
noncomputable def symbol {n l a b : ℕ} (A : Coefficients n l a b) (ξ : Fin n → ℂ) :
    Matrix (Fin b) (Fin a) ℂ :=
  Matrix.of fun i j => ∑ k : Fin l → Fin n, (∏ s, ξ (k s)) * ((A k i j : ℝ) : ℂ)

/-- The rank of the symbol is the same at all non-zero complex vectors. -/
def HasConstantComplexRank {n l a b : ℕ} (A : Coefficients n l a b) : Prop :=
  ∃ r : ℕ, ∀ ξ : Fin n → ℂ, ξ ≠ 0 → (symbol A ξ).rank = r

/-- `A u = 0` in the sense of distributions on the open set `Ω`. -/
def IsFree {n l a b : ℕ} (A : Coefficients n l a b) (Ω : Set (Space n))
    (u : Space n → Space a) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin b,
      ∫ x in Ω, ∑ k : Fin l → Fin n, ∑ j : Fin a,
        A k i j * u x j *
          iteratedFDeriv ℝ l φ x (fun s => EuclideanSpace.single (k s) (1 : ℝ)) = 0

/-- The conjecture of Section 9.1: a local `L¹` extension for all operators of constant complex
rank. -/
theorem main :
    ∀ (n l a b : ℕ), 1 ≤ n → 1 ≤ l →
      ∀ A : Coefficients n l a b, HasConstantComplexRank A →
        ∀ Ω : Set (Space n), IsBoundedLipschitz Ω →
          ∃ Ω' : Set (Space n), IsOpen Ω' ∧ closure Ω ⊆ Ω' ∧
            ∃ (E : Lp (Space a) 1 (volume.restrict Ω) →ₗ[ℝ] Lp (Space a) 1 (volume.restrict Ω'))
              (C : ℝ),
              ∀ u : Lp (Space a) 1 (volume.restrict Ω), IsFree A Ω (fun x => u x) →
                IsFree A Ω' (fun x => E u x) ∧ ‖E u‖ ≤ C * ‖u‖ ∧
                  (fun x => E u x) =ᵐ[volume.restrict Ω] (fun x => u x) := by sorry

end OMA.S_arxiv_2408_04513_c2
