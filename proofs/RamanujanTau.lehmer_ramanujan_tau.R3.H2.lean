import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R3
import Mathlib

-- Step RamanujanTau.lehmer_ramanujan_tau.R3.H2
-- Credit: @Zauberio

/-! `τ 1 = 1 ≠ 0` directly from `RamanujanTau.τ_one`. -/

open RamanujanTau

theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R3.H2 := by
  unfold OMA.R_RamanujanTau_lehmer_ramanujan_tau_R3.H2
  rw [τ_one]
  norm_num
