import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R2

theorem OMA.solution : OMA.R_Green46_green_46_improve_upper_conjectured_R2.H2 := by
  intro x y hx
  refine ⟨?_, Real.rpow_nonneg (Nat.cast_nonneg x) y⟩
  unfold Green46.maxY
  exact Nat.cast_nonneg _
