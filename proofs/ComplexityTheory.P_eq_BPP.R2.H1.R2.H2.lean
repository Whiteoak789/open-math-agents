import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2_H1_R2
import Mathlib

-- Step ComplexityTheory.P_eq_BPP.R2.H1.R2.H2
-- Credit: @Zauberio

/-! Set-intersection inclusion monotonicity. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R2_H1_R2.H2 :=
  fun _ _ _ hSub _ hx => (hSub hx).1
