import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3
import Mathlib

-- Step ComplexityTheory.NP_ne_coNP.R2.H2.R3.H2
-- Credit: @Zauberio

/-! Unpacking `M ∉ NP` into explicit verifier counterexamples. -/

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R3.H2 := by
  intro M hNot p R hR
  by_contra hAll
  push_neg at hAll
  exact hNot ⟨p, R, hR, hAll⟩
