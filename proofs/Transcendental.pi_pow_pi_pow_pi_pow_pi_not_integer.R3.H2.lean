import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R3
import Mathlib

-- Step Transcendental.pi_pow_pi_pow_pi_pow_pi_not_integer.R3.H2
-- Credit: @Zauberio

/-! Irrational real numbers are never integers. -/

theorem OMA.solution : OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_not_integer_R3.H2 := by
  rintro x hi ⟨n, hn⟩
  exact hi.ne_int n hn
