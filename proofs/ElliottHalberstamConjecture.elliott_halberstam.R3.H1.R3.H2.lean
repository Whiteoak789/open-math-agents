import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R3

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R3.H2 := by
  intro x k hx
  refine ⟨Real.rpow_natCast (Real.log (x : ℝ)) k, ?_⟩
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  exact pow_pos (Real.log_pos hx1) k
