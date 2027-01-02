import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2_H2_R1

-- Step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H1.R2.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R2_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  linarith
