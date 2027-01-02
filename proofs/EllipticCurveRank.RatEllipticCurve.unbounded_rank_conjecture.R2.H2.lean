import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2
import Mathlib

-- Step EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture.R2.H2
-- Credit: @Zauberio

/-! Elementary exponential domination `n ≤ 2 ^ n`. -/

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2.H2 := fun n => Nat.le_of_lt Nat.lt_two_pow_self
