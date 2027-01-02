import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R2
import Mathlib

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R2.H2 := by
  unfold OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_variants_best_R2.H2
  constructor
  · use Polynomial.C 2
    unfold LehmerMahlerMeasureProblem.mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
    rw [Polynomial.map_C, Polynomial.leadingCoeff_C, Polynomial.roots_C]
    norm_num
  · intro S c hS hm
    exact le_csInf hS hm
