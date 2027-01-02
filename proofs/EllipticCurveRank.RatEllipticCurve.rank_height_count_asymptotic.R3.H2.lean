import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R3
import Mathlib

-- Step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R3.H2
-- Credit: @Zauberio

/-! Bridge from `log(c H) / log H → α` to `c H = H ^ (α + o(1))`. -/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R3.H2 := by
  intro c α hpos htend
  refine ⟨fun H => Real.log (c H) / Real.log (H : ℝ) - α, ?_, ?_⟩
  · simpa using htend.sub (tendsto_const_nhds (x := α))
  · filter_upwards [hpos, eventually_ge_atTop 2] with H hHc hH2
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH1 : (1 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 1 < H)
    have hlogne : Real.log (H : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hH1)
    rw [add_sub_cancel, Real.rpow_def_of_pos hHpos, mul_div_cancel₀ _ hlogne, Real.exp_log hHc]
