import OMAReductions.R_Green52_green_52_R3

open AffineSubspace

theorem OMA.solution : OMA.R_Green52_green_52_R3.H2 := by
  intro n W v
  refine ⟨mk' v W, ?_, direction_mk' v W⟩
  ext q
  constructor
  · intro hq
    have hq' : q -ᵥ v ∈ W := by
      simpa [SetLike.mem_coe, mem_mk'] using hq
    refine ⟨q -ᵥ v, hq', ?_⟩
    simp [vadd_eq_add, vsub_eq_sub, add_comm, sub_add_cancel]
  · rintro ⟨w, hw, rfl⟩
    simp [SetLike.mem_coe, mem_mk', vadd_eq_add, vsub_eq_sub, add_sub_cancel_left]
    exact hw
