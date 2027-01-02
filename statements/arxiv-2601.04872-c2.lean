-- corrects: arxiv-2601.04872
import Mathlib

/-!
# Algebraically maximal fields of rank 1 with separable defect extensions

Source: https://arxiv.org/abs/2601.04872 (version 2), Introduction: "Open Problem: Are there
algebraically maximal fields of rank 1 which admit separable defect extensions?" The abstract says
that the examples of the source "are of rank 2 and it is an open question whether such examples
having rank 1 exist".

**What was wrong.** The statement was Lemma 4.2 of the source, an identity for indices of subgroups,
which is proved there. No valued field appeared.

**What changed.** The open problem itself is stated.

Notes.
* The source asks a question and does not say which answer it expects. The statement is that such a
  field exists. A proof that there is none also answers the question.
* A valued field of rank 1 is a field with a nontrivial valuation with values in the nonnegative
  real numbers. An extension of it to an algebraic extension field also has such values.
* e is the index of the value groups: the quotient of the unit group of L by the elements that are
  an element of K times a unit of the valuation ring. f is the degree of the residue field extension.
* Algebraically maximal: no nontrivial algebraic extension is immediate (e = f = 1).
* An algebraically maximal field is henselian, so a finite extension L has only one extension of the
  valuation, and it is a defect extension if and only if e f is smaller than the degree.
-/

namespace OMA.S_arxiv_2601_04872_c2

open scoped NNReal

/-- The index of the value group of K in the value group of L. -/
noncomputable def e (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
    (w : Valuation L ℝ≥0) : ℕ :=
  ((Units.map (algebraMap K L : K →* L)).range ⊔ w.valuationSubring.unitGroup).index

/-- The degree of the extension of the residue fields. -/
noncomputable def f {K L : Type} [Field K] [Field L] [Algebra K L]
    (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0) [v.HasExtension w] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField v.valuationSubring)
    (IsLocalRing.ResidueField w.valuationSubring)

/-- (K, v) has no nontrivial immediate algebraic extension. -/
def IsAlgebraicallyMaximal {K : Type} [Field K] (v : Valuation K ℝ≥0) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (w : Valuation L ℝ≥0)
    [v.HasExtension w], e K w = 1 → f v w = 1 → Function.Surjective (algebraMap K L)

/-- There is an algebraically maximal field of rank 1 with a separable defect extension. -/
theorem main : ∃ (K : Type) (_ : Field K) (v : Valuation K ℝ≥0),
    (∃ x : K, x ≠ 0 ∧ v x ≠ 1) ∧ IsAlgebraicallyMaximal v ∧
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (w : Valuation L ℝ≥0) (_ : v.HasExtension w),
      FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
      e K w * f v w < Module.finrank K L := by
  sorry

end OMA.S_arxiv_2601_04872_c2
