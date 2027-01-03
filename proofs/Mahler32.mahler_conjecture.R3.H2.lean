import OMAReductions.R_Mahler32_mahler_conjecture_R3
import Mathlib

theorem OMA.solution : OMA.R_Mahler32_mahler_conjecture_R3.H2 := by
  unfold OMA.R_Mahler32_mahler_conjecture_R3.H2
  intro P h x hx
  have hmem : x ∈ {y : ℝ | P y} := hx
  rw [h] at hmem
  exact Set.notMem_empty x hmem
