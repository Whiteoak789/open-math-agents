-- corrects: arxiv-2204.10924
import Mathlib

/-!
# A reflection theorem for pairs of n-ary quadratic forms, n odd

Source: https://arxiv.org/abs/2204.10924 (version 3), Section 1.3, Conjecture 1.10 (O-N for
2 × n × n boxes): "Let K be a number field, n ≥ 1 an odd integer, and let τ be a divisor of 2 in
O_K." Then h_τ(τ^{n-1} f) = |N(τ)|^{n-1} / 2^{r_∞} · h^{ntc}_{2/τ}((2/τ)^{n-1} f).

**What was wrong.** The statement was Lemma 3.2 of the source (invertible fractional ideals over a
semilocal ring are principal), a known fact of commutative algebra.

**What changed.** Conjecture 1.10 is stated, for all number fields, all odd n, all divisors τ of 2
and all nondegenerate forms f.

Notes.
* h_τ(F) is the number of SL_n(O_K)-orbits of pairs (A, B) of symmetric matrices with invariant F,
  with diagonal entries in O_K and the other entries in 2⁻¹ τ O_K. Each orbit has the weight
  1 / |stabilizer|. There are finitely many orbits, and the stabilizers are finite.
* The invariant of (A, B) is 2^{n-1} det(A x - B y) (Section 4 of the source). The sign convention
  has no influence on the conjecture, because (A, B) ↦ (-A, -B) changes the sign of the invariant.
* f is a binary form of degree n over O_K with nonzero discriminant (it is the invariant of
  nonsingular orbits in Remark 1.12). Here this is the condition that the two partial derivatives
  have no common zero except (0, 0) over an algebraic closure.
* h^{ntc} counts only the orbits whose self-balanced ideal (R_f, I, δ) has δ > 0 at every real
  place. For n = 3 the source says (Theorem 1.3) that A and B have a common zero in the real
  projective plane. For odd n, δ is a square at a real place if and only if A and B vanish on a
  common subspace of dimension (n - 1) / 2 over ℝ. This form of the condition is used here. It is
  known for pencils of quadrics, but it is not written in the source for n > 3.
* r_∞ is n - 1 for each complex place, plus, for each real place, the number of pairs of complex
  conjugate roots of f. These pairs are counted by the roots z of f(z, 1) with positive imaginary
  part. The real places are the ring homomorphisms from K to ℝ.
* For n = 1 both sides are 1. By hand, for K = ℚ, n = 3 and f = x y (x - y), the diagonal pairs
  give 1/4 = 1/4 for τ = 1 and 1 = 1 for τ = 2.
* The case n = 3 over ℚ is a theorem of the source. So are the cases in which K is unramified at 2
  and the discriminant of f is cubefree and coprime to 2 (Theorem 1.11).
-/

namespace OMA.S_arxiv_2204_10924_c2

open Matrix
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- Pairs of n × n matrices over K. -/
abbrev Pair (K : Type) (n : ℕ) : Type := Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K

/-- The value at (x, y) of the binary form of degree n with the coefficients f. -/
def formEval {L : Type} [CommRing L] (f : Fin (n + 1) → L) (x y : L) : L :=
  ∑ i : Fin (n + 1), f i * x ^ (i : ℕ) * y ^ (n - (i : ℕ))

/-- The binary form f has nonzero discriminant. -/
def HasNonzeroDiscriminant (f : Fin (n + 1) → 𝓞 K) : Prop :=
  ∀ x y : AlgebraicClosure K,
    (∑ i : Fin (n + 1), ((i : ℕ) : AlgebraicClosure K) *
      algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K (f i)) *
        x ^ ((i : ℕ) - 1) * y ^ (n - (i : ℕ)) = 0) →
    (∑ i : Fin (n + 1), ((n - (i : ℕ) : ℕ) : AlgebraicClosure K) *
      algebraMap K (AlgebraicClosure K) (algebraMap (𝓞 K) K (f i)) *
        x ^ (i : ℕ) * y ^ (n - (i : ℕ) - 1) = 0) →
    x = 0 ∧ y = 0

/-- A is symmetric, with diagonal entries in O_K and the other entries in 2⁻¹ τ O_K. -/
def IsTauIntegral (τ : 𝓞 K) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  A.IsSymm ∧ (∀ i, ∃ r : 𝓞 K, A i i = algebraMap (𝓞 K) K r) ∧
    ∀ i j, i ≠ j → ∃ r : 𝓞 K, 2 * A i j = algebraMap (𝓞 K) K (τ * r)

/-- The pairs that are integral with respect to τ and have the invariant F. -/
def boxes (τ : 𝓞 K) (F : Fin (n + 1) → 𝓞 K) : Set (Pair K n) :=
  {P | IsTauIntegral τ P.1 ∧ IsTauIntegral τ P.2 ∧ ∀ x y : K,
    2 ^ (n - 1) * (x • P.1 - y • P.2).det = formEval (fun i => algebraMap (𝓞 K) K (F i)) x y}

/-- The action of SL_n(O_K) on pairs of matrices. -/
def act (g : SpecialLinearGroup (Fin n) (𝓞 K)) (P : Pair K n) : Pair K n :=
  (g.1.map (algebraMap (𝓞 K) K) * P.1 * (g.1.map (algebraMap (𝓞 K) K))ᵀ,
    g.1.map (algebraMap (𝓞 K) K) * P.2 * (g.1.map (algebraMap (𝓞 K) K))ᵀ)

/-- The orbit of a pair. -/
def orbit (P : Pair K n) : Set (Pair K n) := {Q | ∃ g, act g P = Q}

open Classical in
/-- The weight of an orbit: the reciprocal of the order of the stabilizer of one of its points. -/
noncomputable def weight (O : Set (Pair K n)) : ℚ :=
  if h : O.Nonempty then 1 / (Nat.card {g // act g h.some = h.some} : ℚ) else 0

/-- The weighted number of the orbits that meet S. -/
noncomputable def orbitCount (S : Set (Pair K n)) : ℚ := ∑ᶠ O ∈ orbit '' S, weight O

/-- At every real place, A and B vanish on a common subspace of dimension (n - 1) / 2. -/
def IsNtc (P : Pair K n) : Prop :=
  ∀ σ : K →+* ℝ, ∃ W : Submodule ℝ (Fin n → ℝ), 2 * Module.finrank ℝ W + 1 = n ∧
    ∀ v ∈ W, v ⬝ᵥ (P.1.map σ *ᵥ v) = 0 ∧ v ⬝ᵥ (P.2.map σ *ᵥ v) = 0

/-- The exponent r_∞ of the source. -/
noncomputable def rInfinity (f : Fin (n + 1) → 𝓞 K) : ℕ :=
  (n - 1) * NumberField.InfinitePlace.nrComplexPlaces K +
    ∑ᶠ σ : K →+* ℝ, Set.ncard {z : ℂ | 0 < z.im ∧
      formEval (fun i => ((σ (algebraMap (𝓞 K) K (f i)) : ℝ) : ℂ)) z 1 = 0}

/-- Conjecture 1.10 of the source. Here τ' = 2 / τ. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Odd n → ∀ τ τ' : 𝓞 K, τ * τ' = 2 →
      ∀ f : Fin (n + 1) → 𝓞 K, HasNonzeroDiscriminant f →
        orbitCount (boxes τ fun i => τ ^ (n - 1) * f i) =
          |Algebra.norm ℚ (algebraMap (𝓞 K) K τ)| ^ (n - 1) / 2 ^ rInfinity f *
            orbitCount (boxes τ' (fun i => τ' ^ (n - 1) * f i) ∩ {P | IsNtc P}) := by
  sorry

end OMA.S_arxiv_2204_10924_c2
