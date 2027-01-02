import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R3
import Mathlib

-- Step ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one.R3.H2
-- Credit: @Zauberio

/-! Odd integers `m > 1` are of the form `2 * k + 3`. -/

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R3.H2 := by
  rintro m hm1 ⟨r, rfl⟩
  exact ⟨r - 1, by omega⟩
