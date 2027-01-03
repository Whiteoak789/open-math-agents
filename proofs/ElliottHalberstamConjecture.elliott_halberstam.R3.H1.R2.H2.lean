import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R2

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R2.H2 := by
  refine ⟨?_, ?_⟩
  · intro C hC
    exact_mod_cast (by omega : 0 < C)
  · intro x k
    exact Real.rpow_natCast (Real.log (x : ℝ)) k
