import OMAReductions.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R3
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R3.H2 := by
  unfold OMA.R_MultivariableMahlerMeasure_boyd_mahler_measure_set_closed_conjecture_R3.H2
  intro S hS
  apply IsSeqClosed.isClosed
  intro u L hu hL
  simp only [Set.mem_iUnion] at hu ⊢
  exact hS u L hu hL
