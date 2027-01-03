import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R3
import Mathlib

theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_perfect_R3.H2 := by
  unfold OMA.R_PerfectNumbers_infinitely_many_perfect_R3.H2
  intro S ⟨f, hf, hmem⟩
  exact (Set.infinite_range_of_injective hf.injective).mono (Set.range_subset_iff.mpr hmem)
