import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R2
import Mathlib

-- Step Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer.R2.H2
-- Credit: @Zauberio

/-! Transcendental real numbers are never integers. -/

theorem OMA.solution : OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R2.H2 := by
  rintro x ht ⟨n, hn⟩
  exact ht.irrational.ne_int n hn
