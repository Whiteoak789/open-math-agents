import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2_H1_R3
import Mathlib

-- Step ComplexityTheory.P_eq_BPP.R2.H1.R3.H2
-- Credit: @Zauberio

/-! Threshold relaxation `5/8 ≤ 2/3` for `BPP`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R3.H2 := by
  intro L ⟨p, R, hR, hacc⟩
  exact ⟨p, R, hR, fun x => le_trans (by norm_num) (hacc x)⟩
