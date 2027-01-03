import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3_H1_R1

open LehmerMahlerMeasureProblem Polynomial

def H1 : Prop :=
  ∃ k : ℕ, ∀ f : ℤ[X], 1 < mahlerMeasureZ f → 1 + 1 / ((k : ℝ) + 1) ≤ mahlerMeasureZ f

def H2 : Prop :=
  ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3.H1 := by
  rintro ⟨k, hk⟩ h2
  exact ⟨1 / ((k : ℝ) + 1), h2 k, hk⟩

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3_H1_R1
