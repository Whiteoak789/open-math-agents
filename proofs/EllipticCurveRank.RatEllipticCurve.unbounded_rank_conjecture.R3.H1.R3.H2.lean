import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R3

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R3_H1_R3.H2 := by
  intro f hf n
  refine ⟨Set.infinite_range_of_injective fun a b hab => ?_, fun i => ?_⟩
  · have hrank : (f (n + a)).rank = (f (n + b)).rank := congrArg (fun E => E.rank) hab
    have hna : n + a = n + b := hf.injective hrank
    omega
  · exact le_trans (Nat.le_add_right n i) (hf.id_le (n + i))
