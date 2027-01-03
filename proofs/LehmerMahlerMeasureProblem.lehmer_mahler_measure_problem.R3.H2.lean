import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3
import Mathlib

-- Step LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem.R3.H2
-- Credit: @Zauberio

/-! Witness `mahlerMeasureZ (C 2) = 2 > 1` and `le_csInf` gap bound `1 < sInf S`. -/

open LehmerMahlerMeasureProblem Polynomial

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R3.H2 := by
  refine ⟨⟨Polynomial.C 2, ?_⟩, ?_⟩
  · unfold mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
    have hm : (Polynomial.C (2 : ℤ)).map (algebraMap ℤ ℂ) = Polynomial.C (2 : ℂ) := by
      rw [Polynomial.map_C, map_ofNat]
    rw [hm, Polynomial.leadingCoeff_C, Polynomial.roots_C]
    simp only [Complex.norm_ofNat, Multiset.map_zero, Multiset.prod_zero, mul_one]
    norm_num
  · intro S δ hne hδ hlb
    have hle : 1 + δ ≤ sInf S := le_csInf hne hlb
    linarith
