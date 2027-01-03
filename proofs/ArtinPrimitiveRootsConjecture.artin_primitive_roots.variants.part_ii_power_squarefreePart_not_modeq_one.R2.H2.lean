import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R2
import Mathlib

-- Step ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one.R2.H2
-- Credit: @Zauberio

/-! Lower bounds `3 ≤ m` (odd `m > 1`) and `2 ≤ b` (non-perfect-power `b`). -/

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R2.H2 := by
  refine ⟨?_, ?_⟩
  · rintro m hm1 ⟨k, rfl⟩; omega
  · intro b hb
    have h0 : b ≠ 0 := by simpa using hb 2 0 (by omega)
    have h1 : b ≠ 1 := by simpa using hb 2 1 (by omega)
    omega
