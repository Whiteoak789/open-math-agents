import OMAReductions.R_Green52_green_52_R3

theorem OMA.solution : OMA.R_Green52_green_52_R3.H2 := by
  open scoped Pointwise in
  intro n W v
  refine ⟨AffineSubspace.mk' v W, ?_, AffineSubspace.direction_mk' v W⟩
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', Set.mem_vadd_set, vadd_eq_add, vsub_eq_sub]
  constructor
  · intro hx
    refine ⟨x - v, hx, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    simpa only [add_sub_cancel_left] using hw
