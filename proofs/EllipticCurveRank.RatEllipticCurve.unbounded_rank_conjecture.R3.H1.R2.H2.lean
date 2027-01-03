import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R2.H2 := by
  intro f hinj
  exact Set.infinite_range_of_injective hinj
