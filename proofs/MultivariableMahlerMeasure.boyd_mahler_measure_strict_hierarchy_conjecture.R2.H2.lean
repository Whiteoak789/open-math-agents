import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R2
import Mathlib

theorem OMA.solution : OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R2.H2 := by
  unfold OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_strict_hierarchy_conjecture_R2.H2
  intro A B hsub ⟨m, hmB, hmA⟩
  exact ⟨hsub, fun hBA => hmA (hBA hmB)⟩
