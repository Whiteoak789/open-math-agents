import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R1.H2 := by
  intro S hH hfin
  have himg : (EllipticCurveRank.RatEllipticCurve.naiveHeight '' S).Finite := hfin.image _
  obtain ⟨M, hM⟩ := himg.bddAbove
  obtain ⟨E, hES, hgt⟩ := hH M
  have hle : E.naiveHeight ≤ M := hM ⟨E, hES, rfl⟩
  omega
