import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R2_H1_R1.H2 := by
  intro f hf k
  exact hf.id_le (2 ^ k)
