import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3_H1_R3

open LehmerMahlerMeasureProblem Polynomial

def H1 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], 1 < mahlerMeasureZ f → c ≤ mahlerMeasureZ f

def H2 : Prop :=
  ∀ c : ℝ, 1 < c → 0 < c - 1 ∧ 1 + (c - 1) = c

theorem main : H1 → H2 → OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3.H1 := by
  rintro ⟨c, hc, hbound⟩ h2
  obtain ⟨hpos, heq⟩ := h2 c hc
  exact ⟨c - 1, hpos, fun f hf => by rw [heq]; exact hbound f hf⟩

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3_H1_R3
