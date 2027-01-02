import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture
import Mathlib

-- Reduction ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one.R3 of ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
-- Credit: @Zauberio

/-!
# Parameterized Odd-Exponent (`m = 2k + 3`) Form of Artin's Power Conjecture (1 mod 4)
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R3

open ArtinPrimitiveRootsConjecture

/-- Artin power density (1 mod 4) parameterized over `m = 2 * k + 3`. -/
def H1 : Prop :=
  ∀ k b : ℕ, (∀ u v, 1 < u → b ≠ v ^ u) → b.squarefreePart ≡ 1 [MOD 4] →
    (S ((b ^ (2 * k + 3) : ℕ) : ℤ)).HasDensity
      (ArtinConstant * powCorrectionFactor (2 * k + 3) * entanglementFactor b (2 * k + 3)) {p | p.Prime}

/-- Every odd natural number `m > 1` has the form `2 * k + 3`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ∃ k : ℕ, m = 2 * k + 3

theorem main : H1 → H2 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one := by
  intro h1 h2 a m b rfl hb hm1 hm2 hmod
  obtain ⟨k, rfl⟩ := h2 m hm1 hm2
  exact h1 k b hb hmod

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_modeq_one_R3
