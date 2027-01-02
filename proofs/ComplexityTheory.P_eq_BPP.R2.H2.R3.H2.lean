import OMAReductions.R_ComplexityTheory_P_eq_BPP_R2_H2_R3
import Mathlib

-- Step ComplexityTheory.P_eq_BPP.R2.H2.R3.H2
-- Credit: @Zauberio

/-! Pointwise agreement on `A ∪ B` transfers separation properties. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R2_H2_R3.H2 := by
  intro A B S D hEq hSA hSB
  exact ⟨fun x hx => (hEq x (Or.inl hx)).trans (hSA x hx),
         fun x hx => (hEq x (Or.inr hx)).trans (hSB x hx)⟩
