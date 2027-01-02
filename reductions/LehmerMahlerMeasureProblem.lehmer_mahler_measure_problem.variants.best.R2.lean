import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best.R2 of LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best
-- Credit: @Zauberio

/-!
# Universal Polynomial Lower-Bound Formulation (`M(lehmerPolynomial) ≤ M(f)`) of Lehmer's Best Bound
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R2

open LehmerMahlerMeasureProblem Polynomial

/-- Every integer polynomial `f` with `1 < mahlerMeasureZ f` satisfies `M(lehmerPolynomial) ≤ M(f)`. -/
def H1 : Prop :=
  ∀ f : ℤ[X], 1 < mahlerMeasureZ f → mahlerMeasureZ lehmerPolynomial ≤ mahlerMeasureZ f

/-- Nonemptiness (`M(C 2) = 2 > 1`) and `le_csInf` bridge to `mahlerMeasureZ lehmerPolynomial ≤ lehmerConstant`. -/
def H2 : Prop :=
  (∃ f : ℤ[X], 1 < mahlerMeasureZ f) ∧
  (∀ (S : Set ℝ) (c : ℝ), S.Nonempty → (∀ m ∈ S, c ≤ m) → c ≤ sInf S)

theorem main : H1 → H2 → type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best := by
  rintro h1 ⟨⟨f0, hf0⟩, hinf⟩
  refine hinf _ _ ⟨mahlerMeasureZ f0, f0, hf0, rfl⟩ ?_
  rintro m ⟨f, hf, rfl⟩
  exact h1 f hf

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R2
