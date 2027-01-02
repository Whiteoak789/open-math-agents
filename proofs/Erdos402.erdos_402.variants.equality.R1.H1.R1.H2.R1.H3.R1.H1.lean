import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro y nonpos lower
  have impossible : (468991632 : ℝ) ≤ 0 := lower.trans nonpos
  norm_num at impossible
