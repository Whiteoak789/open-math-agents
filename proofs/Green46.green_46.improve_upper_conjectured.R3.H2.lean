import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R3

theorem OMA.solution : OMA.R_Green46_green_46_improve_upper_conjectured_R3.H2 := by
  intro x y hx
  refine ⟨Real.norm_of_nonneg ?_, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) y)⟩
  unfold Green46.maxY
  exact Nat.cast_nonneg _
