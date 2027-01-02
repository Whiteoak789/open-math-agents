import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R3
import Mathlib

-- Credit: @Zauberio

/- Nothing strictly above a member is a greatest element. -/

theorem OMA.solution :
    OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R3.H2 := by
  intro S hmem hout
  refine ⟨hmem, ?_⟩
  intro n hn
  by_contra hle
  have hlt : 343867 < n := by omega
  exact hout n hlt hn
