import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best.R3 of LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best
-- Credit: @Zauberio

/-!
# Quantitative `ε`-Approximation Lower-Bound Form of Lehmer's Best Bound
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R3

open LehmerMahlerMeasureProblem Polynomial

/-- For every `ε > 0` and every `f : ℤ[X]` with `1 < M(f)`, `M(lehmerPolynomial) - ε ≤ M(f)`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ f : ℤ[X], 1 < mahlerMeasureZ f →
    mahlerMeasureZ lehmerPolynomial - ε ≤ mahlerMeasureZ f

/-- Passing `ε → 0⁺` with nonemptiness (`M(C 2) = 2 > 1`) yields `M(lehmerPolynomial) ≤ lehmerConstant`. -/
def H2 : Prop :=
  (∃ f : ℤ[X], 1 < mahlerMeasureZ f) ∧
  (∀ (S : Set ℝ) (c : ℝ), S.Nonempty → (∀ ε > (0 : ℝ), ∀ m ∈ S, c - ε ≤ m) → c ≤ sInf S)

theorem main : H1 → H2 → type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.variants.best := by
  rintro h1 ⟨⟨f0, hf0⟩, hinf⟩
  refine hinf _ _ ⟨mahlerMeasureZ f0, f0, hf0, rfl⟩ ?_
  rintro ε hε m ⟨f, hf, rfl⟩
  exact h1 ε hε f hf

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R3
