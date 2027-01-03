import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R2.H2 := by
  intro k
  exact Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
