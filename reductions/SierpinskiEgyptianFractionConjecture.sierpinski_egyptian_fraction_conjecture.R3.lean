import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture

/-!
# Divisibility by `2`, `3`, `5` Discharges and Mod-4 Split for Sierpiński's `5 / n` Conjecture (`R3`)

Unconditionally proves `HasSierpinskiDecomposition n` for all `n ≥ 2` divisible by `2`, `3`, or `5`
using the explicit unit-fraction identities:
- `5 / (2k) = 1 / k + 1 / k + 1 / (2k)`,
- `5 / (3k) = 1 / k + 1 / (2k) + 1 / (6k)`,
- `5 / (5k) = 1 / (2k) + 1 / (3k) + 1 / (6k)`,
and splits remaining denominators (`¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ 5 ∣ n`) into `n % 4 = 1` (`H1`) and
`n % 4 = 3` (`H2`).
-/

open SierpinskiEgyptianFractionConjecture

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R3

private lemma decomp_of_two_dvd {n : ℕ} (hn : 2 ≤ n) (h2 : 2 ∣ n) :
    HasSierpinskiDecomposition n := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 1 ≤ k := by omega
  have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine ⟨k, k, 2 * k, hk, hk, by omega, ?_⟩
  push_cast
  field_simp [hkne]
  ring

private lemma decomp_of_three_dvd {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ∣ n) :
    HasSierpinskiDecomposition n := by
  obtain ⟨k, rfl⟩ := h3
  have hk : 1 ≤ k := by omega
  have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine ⟨k, 2 * k, 6 * k, hk, by omega, by omega, ?_⟩
  push_cast
  field_simp [hkne]
  ring

private lemma decomp_of_five_dvd {n : ℕ} (hn : 2 ≤ n) (h5 : 5 ∣ n) :
    HasSierpinskiDecomposition n := by
  obtain ⟨k, rfl⟩ := h5
  have hk : 1 ≤ k := by omega
  have hkne : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  refine ⟨2 * k, 3 * k, 6 * k, by omega, by omega, by omega, ?_⟩
  push_cast
  field_simp [hkne]
  ring

/-- Sierpiński's `5 / n` conjecture for denominators coprime to `30` with `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ 2 ∣ n → ¬ 3 ∣ n → ¬ 5 ∣ n → n % 4 = 1 →
    HasSierpinskiDecomposition n

/-- Sierpiński's `5 / n` conjecture for denominators coprime to `30` with `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ 2 ∣ n → ¬ 3 ∣ n → ¬ 5 ∣ n → n % 4 = 3 →
    HasSierpinskiDecomposition n

theorem main : H1 → H2 →
    type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture := by
  intro h1 h2 n hn
  by_cases h2d : 2 ∣ n
  · exact decomp_of_two_dvd hn h2d
  · by_cases h3d : 3 ∣ n
    · exact decomp_of_three_dvd hn h3d
    · by_cases h5d : 5 ∣ n
      · exact decomp_of_five_dvd hn h5d
      · have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases hmod with hm1 | hm3
        · exact h1 n hn h2d h3d h5d hm1
        · exact h2 n hn h2d h3d h5d hm3

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R3
