import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture
import Mathlib

-- Reduction ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one.R2 of ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
-- Credit: @Zauberio

/-!
# Reduced-Base (`2 ≤ b`) and Odd-Exponent (`3 ≤ m`) Formulation of Artin's Power Conjecture (not 1 mod 4)
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R2

open ArtinPrimitiveRootsConjecture

/-- Artin power density (not 1 mod 4) with `a = b ^ m` eliminated and explicit `3 ≤ m`, `2 ≤ b`. -/
def H1 : Prop :=
  ∀ m b : ℕ, 3 ≤ m → Odd m → 2 ≤ b → (∀ u v, 1 < u → b ≠ v ^ u) →
    ¬ b.squarefreePart ≡ 1 [MOD 4] →
    (S ((b ^ m : ℕ) : ℤ)).HasDensity
      (ArtinConstant * powCorrectionFactor m) {p | p.Prime}

/-- Odd integers `> 1` satisfy `3 ≤ m`, and non-perfect-power naturals satisfy `2 ≤ b`. -/
def H2 : Prop :=
  (∀ m : ℕ, 1 < m → Odd m → 3 ≤ m) ∧
  (∀ b : ℕ, (∀ u v : ℕ, 1 < u → b ≠ v ^ u) → 2 ≤ b)

theorem main : H1 → H2 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one := by
  rintro h1 ⟨hm3, hb2⟩ a m b rfl hb hm1 hm2 hmod
  exact h1 m b (hm3 m hm1 hm2) hm2 (hb2 b hb) hb hmod

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R2
