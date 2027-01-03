import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R3.H2 := by
  intro ε hε
  exact exists_nat_one_div_lt hε
