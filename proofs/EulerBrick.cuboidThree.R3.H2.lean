import OMAReductions.R_EulerBrick_cuboidThree_R3
import Mathlib

-- Step EulerBrick.cuboidThree.R3.H2
-- Credit: @Zauberio

/-! Casting positive integer triples `(a, b, c : ℤ)` to `ℕ` while preserving `gcd = 1`. -/

theorem OMA.solution : OMA.R_EulerBrick_cuboidThree_R3.H2 := by
  intro a b c hgcd ha hb hc hab hbc hca h1s h2s
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt ha)
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hb)
  obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hc)
  have hng : Nat.gcd a' (Nat.gcd b' c') = 1 := by
    have hbc_gcd : gcd (b' : ℤ) (c' : ℤ) = (Nat.gcd b' c' : ℤ) := by
      rw [← Int.coe_gcd, Int.gcd_natCast_natCast]
    have habc_gcd : gcd (a' : ℤ) (gcd (b' : ℤ) (c' : ℤ)) = (Nat.gcd a' (Nat.gcd b' c') : ℤ) := by
      rw [hbc_gcd, ← Int.coe_gcd, Int.gcd_natCast_natCast]
    rw [habc_gcd] at hgcd
    exact_mod_cast hgcd
  refine ⟨a', b', c', rfl, rfl, rfl, hng, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast hc
  · exact_mod_cast hab
  · exact_mod_cast hbc
  · exact_mod_cast hca
  · exact_mod_cast h1s
  · exact_mod_cast h2s
