import OMAReductions.R_Irrational_irrational_e_times_pi_R3
import Mathlib

-- Step Irrational.irrational_e_times_pi.R3.H2
-- Credit: @Zauberio

/-! Integer-denominator separation `∀ p q > 0, q * x ≠ p` implies `Irrational x`. -/

theorem OMA.solution : OMA.R_Irrational_irrational_e_times_pi_R3.H2 := by
  intro x h
  rintro ⟨r, rfl⟩
  refine h r.num r.den r.pos ?_
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [Rat.cast_def]
  field_simp
