import OMAReductions.R_NormalNumber_pi_normal_base_ten_R3
import Mathlib

-- Step NormalNumber.pi_normal_base_ten.R3.H2
-- Credit: @Zauberio

/-! Metric `ε-N₀` convergence implies `Filter.Tendsto`. -/

theorem OMA.solution : OMA.R_NormalNumber_pi_normal_base_ten_R3.H2 := by
  intro f L h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := h ε hε
  exact ⟨N₀, fun n hn => by simpa only [Real.dist_eq] using hN₀ n hn⟩
