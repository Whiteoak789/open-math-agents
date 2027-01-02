import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R2
import Mathlib

-- Step ComplexityTheory.NP_ne_coNP.R3.H2.R2.H2
-- Credit: @Zauberio

/-! Explicit verifier failure on `Lᶜ` implies `L ∉ coNP`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R2.H2 := by
  intro L hFail ⟨p, V, hV, hSpec⟩
  obtain ⟨x, hx⟩ := hFail p V hV
  exact hx (hSpec x)
