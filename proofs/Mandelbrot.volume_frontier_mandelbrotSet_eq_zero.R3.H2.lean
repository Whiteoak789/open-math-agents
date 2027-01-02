import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3
import Mathlib

-- Step Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R3.H2
-- Credit: @Zauberio

/-! If `μ ≤ 1 / (k + 1)` in `ENNReal` for all `k : ℕ`, then `μ = 0`. -/

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R3.H2 := by
  intro μ h
  have hlt : μ < ⊤ := lt_of_le_of_lt (h 0) (by simp)
  have hreal : μ.toReal ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hk_le := h k
    have hfin : (1 / ((k : ENNReal) + 1)) ≠ ⊤ := by
      rw [one_div]
      exact ENNReal.inv_ne_top.mpr (by positivity)
    have hto : μ.toReal ≤ (1 / ((k : ENNReal) + 1)).toReal :=
      ENNReal.toReal_mono hfin hk_le
    have hcast : (1 / ((k : ENNReal) + 1)).toReal = 1 / ((k : ℝ) + 1) := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    linarith
  have h0 : μ.toReal = 0 := le_antisymm hreal ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff μ).mp h0 |>.resolve_right hlt.ne
