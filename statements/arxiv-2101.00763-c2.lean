-- corrects: arxiv-2101.00763
import Mathlib

/-!
# The dyadic bi-parameter repeated commutator and dyadic product BMO

Source: https://arxiv.org/abs/2101.00763, Sections 1 and 2: "The ultimate goal is to prove that its
boundedness is equivalent to b ∈ BMO^d, where BMO is understood in Chang–Fefferman definition."
Here T_1 is the dyadic shift of order 1 in the variable x, T_1 h_I = h_{I+} - h_{I-} if I is even
and 0 otherwise, T_2 is its copy in the variable y, and the repeated commutator is
[T_2, [T_1, b]]. Theorem 9.2 of the source proves the lower bound of the commutator under the extra
assumption that b has nonzero Haar coefficients only on even by even rectangles; the source says
that the difficulties of the general case are still to be surmounted.

**What was wrong.** The statement was the conjunction of this equivalence with Nehari's theorem in
the bidisc, which is not the question of the source and which is now known to fail
(https://arxiv.org/abs/2612.24626). The conjunction was refuted by its first half alone.

**What changed.** Only the dyadic equivalence is stated, for a general symbol b, with constants
that do not depend on b.

Notes.
* A dyadic interval is given by its scale k and its place j: [j 2^(-k), (j + 1) 2^(-k)). It is even
  if k is even. Its Haar function has L^2 norm 1.
* The symbol b is locally integrable on the plane. The commutator is given by its matrix in the
  Haar basis of L^2 of the plane: the pairing of [T_2, [T_1, b]] h_R with h_S is the integral of b
  times a product of two kernels, one for each variable, in which the shift on the output is
  replaced by its adjoint. The bound of the operator by M is tested on the finite combinations of
  Haar functions.
* The bound of the product BMO norm by B says that the sum of the squares of the Haar coefficients
  over the rectangles in a finite union U of dyadic rectangles is at most B^2 times the area of U.
* The upper bound of the commutator by the product BMO norm (the second half) is known.
-/

namespace OMA.S_arxiv_2101_00763_c2

open MeasureTheory Set

/-- The pair (k, j) stands for the dyadic interval [j 2^(-k), (j + 1) 2^(-k)). -/
abbrev DyadicInterval := ℤ × ℤ

/-- A dyadic rectangle is a product of two dyadic intervals. -/
abbrev DyadicRectangle := DyadicInterval × DyadicInterval

/-- The length of a dyadic interval. -/
noncomputable def len (I : DyadicInterval) : ℝ := (2 : ℝ) ^ (-I.1)

/-- The set of points of a dyadic interval. -/
def interval (I : DyadicInterval) : Set ℝ := Ico ((I.2 : ℝ) * len I) (((I.2 : ℝ) + 1) * len I)

/-- The left half. -/
def leftChild (I : DyadicInterval) : DyadicInterval := (I.1 + 1, 2 * I.2)

/-- The right half. -/
def rightChild (I : DyadicInterval) : DyadicInterval := (I.1 + 1, 2 * I.2 + 1)

/-- The dyadic interval of twice the length that contains `I`. -/
def parent (I : DyadicInterval) : DyadicInterval := (I.1 - 1, I.2 / 2)

/-- The normalized Haar function of `I`. -/
noncomputable def haar (I : DyadicInterval) (x : ℝ) : ℝ :=
  ((interval (rightChild I)).indicator (fun _ => (1 : ℝ)) x -
    (interval (leftChild I)).indicator (fun _ => (1 : ℝ)) x) / Real.sqrt (len I)

/-- The dyadic shift of order 1 applied to the Haar function of `I`. -/
noncomputable def shiftHaar (I : DyadicInterval) (x : ℝ) : ℝ :=
  if Even I.1 then haar (rightChild I) x - haar (leftChild I) x else 0

/-- The adjoint of the dyadic shift applied to the Haar function of `I`. -/
noncomputable def adjointShiftHaar (I : DyadicInterval) (x : ℝ) : ℝ :=
  if Even I.1 then 0 else if Odd I.2 then haar (parent I) x else -haar (parent I) x

/-- The set of points of a dyadic rectangle. -/
def rectangle (R : DyadicRectangle) : Set (ℝ × ℝ) := interval R.1 ×ˢ interval R.2

/-- The Haar coefficient of `b` on `R`. -/
noncomputable def haarCoeff (b : ℝ × ℝ → ℂ) (R : DyadicRectangle) : ℂ :=
  ∫ x, b x * ((haar R.1 x.1 * haar R.2 x.2 : ℝ) : ℂ)

/-- The pairing of [T, b] h_I with h_J in one variable is the integral of `b` times this kernel. -/
noncomputable def kernel (I J : DyadicInterval) (x : ℝ) : ℝ :=
  haar I x * adjointShiftHaar J x - shiftHaar I x * haar J x

/-- The matrix entry of the repeated commutator [T_2, [T_1, b]] on the Haar functions of `R` and
`S`. -/
noncomputable def commutatorMatrix (b : ℝ × ℝ → ℂ) (R S : DyadicRectangle) : ℂ :=
  ∫ x, b x * ((kernel R.1 S.1 x.1 * kernel R.2 S.2 x.2 : ℝ) : ℂ)

/-- The matrix `K` is bounded by `M` as an operator, tested on finite combinations. -/
def HasOperatorBound (K : DyadicRectangle → DyadicRectangle → ℂ) (M : ℝ) : Prop :=
  ∀ (F : Finset DyadicRectangle) (u v : DyadicRectangle → ℂ),
    ‖∑ R ∈ F, ∑ S ∈ F, u R * v S * K R S‖ ≤
      M * Real.sqrt (∑ R ∈ F, ‖u R‖ ^ 2) * Real.sqrt (∑ S ∈ F, ‖v S‖ ^ 2)

/-- The dyadic Chang–Fefferman product BMO norm of `b` is at most `B`. -/
def HasProductBMOBound (b : ℝ × ℝ → ℂ) (B : ℝ) : Prop :=
  ∀ U F : Finset DyadicRectangle, (∀ R ∈ F, rectangle R ⊆ ⋃ S ∈ U, rectangle S) →
    ∑ R ∈ F, ‖haarCoeff b R‖ ^ 2 ≤ B ^ 2 * (volume (⋃ S ∈ U, rectangle S)).toReal

/-- The repeated commutator is bounded if and only if the symbol is in dyadic product BMO, with
comparable norms. -/
theorem main : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ b : ℝ × ℝ → ℂ, LocallyIntegrable b volume →
    (∀ M : ℝ, 0 ≤ M → HasOperatorBound (commutatorMatrix b) M → HasProductBMOBound b (C₁ * M)) ∧
    (∀ B : ℝ, 0 ≤ B → HasProductBMOBound b B →
      HasOperatorBound (commutatorMatrix b) (C₂ * B)) := by sorry

end OMA.S_arxiv_2101_00763_c2
