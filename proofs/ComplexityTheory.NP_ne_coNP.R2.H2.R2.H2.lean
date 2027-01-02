import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2
import Mathlib

-- Step ComplexityTheory.NP_ne_coNP.R2.H2.R2.H2
-- Credit: @Zauberio

/-! Complement-duality between `coNP` and `NP`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2.H2 := by
  intro M hM
  refine ⟨?_, fun x => Bool.not_not (M x)⟩
  have heq : (fun x => !M x) = Mᶜ := by
    funext x; rfl
  rw [heq]
  exact hM
