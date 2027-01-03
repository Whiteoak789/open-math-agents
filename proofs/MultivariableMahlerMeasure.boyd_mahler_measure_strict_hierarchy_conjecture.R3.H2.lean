import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R3
import Mathlib

/-
Credit: @Zauberio
A nonzero polynomial in n + 1 variables has log-Mahler measure in L(n+1). If that value lies outside L(n) and L(n) is already contained in L(n+1), the inclusion is strict.
-/

theorem OMA.solution :
    OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R3.H2 := by
  intro n hsub ⟨P, hP, hout⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨hsub, ?_⟩
  intro heq
  apply hout
  rw [heq]
  exact ⟨P, hP, rfl⟩
