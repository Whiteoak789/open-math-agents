import OMAReductions.R_arxiv_2401_14927_c2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_arxiv_2401_14927_c2_R1_H2_R1.H1 := by
  intro n A hn _ asymm
  subst n
  obtain ⟨i, j, h⟩ := asymm
  have e : i = j := by omega
  subst j
  exact (h rfl).elim
