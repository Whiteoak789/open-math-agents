import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture
import Mathlib

-- Reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R3 of SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture
-- Credit: @Zauberio

/-!
# Cleared-Denominator Natural Diophantine Form (`5xyz = n(yz + xz + xy)`, `n ≥ 6`)
-/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R3

open SierpinskiEgyptianFractionConjecture

/-- Pure `ℕ` Diophantine Sierpiński equation for all `n ≥ 6`. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 5 * x * y * z = n * (y * z + x * z + x * y)

/-- Small cases `2 ≤ n ≤ 5` and cleared-denominator equivalence to `HasSierpinskiDecomposition`. -/
def H2 : Prop :=
  (∀ n : ℕ, 2 ≤ n → n ≤ 5 → HasSierpinskiDecomposition n) ∧
  (∀ n x y z : ℕ, 1 ≤ n → 1 ≤ x → 1 ≤ y → 1 ≤ z →
    5 * x * y * z = n * (y * z + x * z + x * y) → HasSierpinskiDecomposition n)

theorem main : H1 → H2 → type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture := by
  rintro h1 ⟨hSmall, hClear⟩ n hn
  rcases le_or_gt n 5 with hle | hgt
  · exact hSmall n hn hle
  · obtain ⟨x, y, z, hx, hy, hz, heq⟩ := h1 n hgt
    exact hClear n x y z (by omega) hx hy hz heq

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R3
