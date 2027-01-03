import OMAReductions.R_Green52_green_52_R2

theorem OMA.solution : OMA.R_Green52_green_52_R2.H2 := by
  open scoped Pointwise in
  intro n A S hcov
  have hmem : (0 : 𝔽₂ n) ∈ A + (S : Set (𝔽₂ n)) := by
    rw [hcov]
    trivial
  obtain ⟨_, _, s, hs, _⟩ := Set.mem_add.mp hmem
  exact Finset.one_le_card.mpr ⟨s, hs⟩
