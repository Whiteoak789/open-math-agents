import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem
import Mathlib

-- Reduction LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R3 of LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem
-- Credit: @Zauberio

/-!
# Explicit Positive Gap Formulation (`∃ δ > 0, ∀ f, 1 < M(f) → 1 + δ ≤ M(f)`) of Lehmer's Problem
-/

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3

open LehmerMahlerMeasureProblem Polynomial

/-- There exists a uniform positive gap `δ > 0` below all integer Mahler measures strictly exceeding `1`. -/
def H1 : Prop :=
  ∃ δ > (0 : ℝ), ∀ f : ℤ[X], 1 < mahlerMeasureZ f → 1 + δ ≤ mahlerMeasureZ f

/-- Nonemptiness of `{m | ∃ f, 1 < M(f) ∧ M(f) = m}` (via `f = C 2`) and `sInf` gap lower bound. -/
def H2 : Prop :=
  (∃ f : ℤ[X], 1 < mahlerMeasureZ f) ∧
  (∀ (S : Set ℝ) (δ : ℝ), S.Nonempty → 0 < δ → (∀ m ∈ S, 1 + δ ≤ m) → 1 < sInf S)

theorem main : H1 → H2 → type_of% @LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem := by
  rintro ⟨δ, hδ, hgap⟩ ⟨⟨f0, hf0⟩, hinf⟩
  refine hinf _ δ ⟨mahlerMeasureZ f0, f0, hf0, rfl⟩ hδ ?_
  rintro m ⟨f, hf, rfl⟩
  exact hgap f hf

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3
