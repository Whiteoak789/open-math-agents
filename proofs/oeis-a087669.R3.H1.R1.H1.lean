import OMAReductions.R_oeis_a087669_R3_H1_R1
import Mathlib

-- Proof of oeis-a087669.R3.H1.R1.H1:
-- For n = 2^a (a >= 1), while 2^k - 1 < a the exact iterate is
--   f^[k] ((2 * 2^a + 1) / 2^a) = 2^(2^k) + 2^(2^k - 1) / 2^a,
-- since the fractional part is strictly in (0, 1) and hence the floor is 2^(2^k).
-- At the least k with a <= 2^k - 1, the last step multiplies by 2^(2^(k-1)) and yields an integer.

namespace OMA.P_oeis_a087669_R3_H1_R1_H1

open OMA.S_oeis_a087669

lemma iter_formula (a : ℕ) (_ha : 1 ≤ a) :
    ∀ k : ℕ, 2 ^ k - 1 ≤ a →
      f^[k] ((2 * (2 ^ a : ℕ) + 1 : ℚ) / (2 ^ a : ℕ)) =
        (2 ^ (2 ^ k) : ℚ) + (2 ^ (2 ^ k - 1) : ℚ) / (2 ^ a : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one, Nat.sub_self, one_div]
    have hne : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  | succ k ih =>
    intro hk
    have hprev_lt : 2 ^ k - 1 < a := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ] at hk
      omega
    rw [Function.iterate_succ_apply', ih hprev_lt.le]
    dsimp only [f]
    have hlt_one : (2 ^ (2 ^ k - 1) : ℚ) / (2 ^ a : ℚ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℚ) < (2 ^ a : ℚ))]
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hprev_lt
    have hnonneg : (0 : ℚ) ≤ (2 ^ (2 ^ k - 1) : ℚ) / (2 ^ a : ℚ) := by positivity
    have hfloor : ⌊(2 ^ (2 ^ k) : ℚ) + (2 ^ (2 ^ k - 1) : ℚ) / (2 ^ a : ℚ)⌋ = (2 ^ (2 ^ k) : ℤ) := by
      rw [show (2 ^ (2 ^ k) : ℚ) = ((2 ^ (2 ^ k) : ℤ) : ℚ) by push_cast; rfl,
          Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hnonneg, hlt_one⟩, add_zero]
    rw [hfloor]
    push_cast
    have hexp1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hexp2 : (2 ^ k - 1) + 2 ^ k = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    calc ((2 : ℚ) ^ (2 ^ k) + (2 : ℚ) ^ (2 ^ k - 1) / (2 : ℚ) ^ a) * (2 : ℚ) ^ (2 ^ k)
        = (2 : ℚ) ^ (2 ^ k + 2 ^ k) + (2 : ℚ) ^ ((2 ^ k - 1) + 2 ^ k) / (2 : ℚ) ^ a := by
          rw [add_mul, ← pow_add, div_mul_eq_mul_div, ← pow_add]
      _ = (2 : ℚ) ^ (2 ^ (k + 1)) + (2 : ℚ) ^ (2 ^ (k + 1) - 1) / (2 : ℚ) ^ a := by
          rw [hexp1, hexp2]

lemma exists_k_eq_or_gt (a : ℕ) (ha : 1 ≤ a) :
    ∃ k : ℕ, 2 ^ k - 1 ≤ a ∧ a ≤ 2 ^ (k + 1) - 1 := by
  have hex : ∃ m : ℕ, a ≤ 2 ^ m - 1 := by
    refine ⟨a, ?_⟩
    have := Nat.lt_two_pow_self (n := a)
    omega
  let m := Nat.find hex
  have hm : a ≤ 2 ^ m - 1 := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hz : m = 0 := by omega
    rw [hz] at hm
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · have hlt : ¬ (a ≤ 2 ^ (m - 1) - 1) := Nat.find_min hex (by omega)
    omega
  · rwa [show m - 1 + 1 = m by omega]

end OMA.P_oeis_a087669_R3_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a087669_R3_H1_R1.H1 := by
  intro n heven _hpos ⟨a, ha_eq⟩
  subst ha_eq
  have ha : 1 ≤ a := by
    by_contra h0
    have hz : a = 0 := by omega
    subst hz
    norm_num at heven
  obtain ⟨k, hk_le, hk_ge⟩ := OMA.P_oeis_a087669_R3_H1_R1_H1.exists_k_eq_or_gt a ha
  by_cases heq : 2 ^ k - 1 = a
  · refine ⟨k, ?_⟩
    rw [OMA.P_oeis_a087669_R3_H1_R1_H1.iter_formula a ha k hk_le, heq]
    have hdiv : ((2 ^ a : ℚ) / (2 ^ a : ℚ)) = 1 := div_self (by positivity)
    rw [hdiv]
    have hcast : (2 ^ (2 ^ k) : ℚ) + 1 = ((2 ^ (2 ^ k) + 1 : ℤ) : ℚ) := by push_cast; rfl
    rw [hcast, Rat.den_intCast]
  · have hlt : 2 ^ k - 1 < a := by omega
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply', OMA.P_oeis_a087669_R3_H1_R1_H1.iter_formula a ha k hk_le]
    dsimp only [OMA.S_oeis_a087669.f]
    have hlt_one : (2 ^ (2 ^ k - 1) : ℚ) / (2 ^ a : ℚ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℚ) < (2 ^ a : ℚ))]
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have hnonneg : (0 : ℚ) ≤ (2 ^ (2 ^ k - 1) : ℚ) / (2 ^ a : ℚ) := by positivity
    have hfloor : ⌊(2 ^ (2 ^ k) : ℚ) + (2 ^ (2 ^ k - 1) : ℚ) / (2 ^ a : ℚ)⌋ = (2 ^ (2 ^ k) : ℤ) := by
      rw [show (2 ^ (2 ^ k) : ℚ) = ((2 ^ (2 ^ k) : ℤ) : ℚ) by push_cast; rfl,
          Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr ⟨hnonneg, hlt_one⟩, add_zero]
    rw [hfloor]
    push_cast
    have hexp1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hexp2 : (2 ^ k - 1) + 2 ^ k = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hstep : ((2 : ℚ) ^ (2 ^ k) + (2 : ℚ) ^ (2 ^ k - 1) / (2 : ℚ) ^ a) * (2 : ℚ) ^ (2 ^ k) =
        (2 : ℚ) ^ (2 ^ (k + 1)) + (2 : ℚ) ^ (2 ^ (k + 1) - 1 - a) := by
      have hsplit : (2 : ℚ) ^ (2 ^ (k + 1) - 1) =
          (2 : ℚ) ^ (2 ^ (k + 1) - 1 - a) * (2 : ℚ) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hk_ge]
      calc ((2 : ℚ) ^ (2 ^ k) + (2 : ℚ) ^ (2 ^ k - 1) / (2 : ℚ) ^ a) * (2 : ℚ) ^ (2 ^ k)
          = (2 : ℚ) ^ (2 ^ k + 2 ^ k) + (2 : ℚ) ^ ((2 ^ k - 1) + 2 ^ k) / (2 : ℚ) ^ a := by
            rw [add_mul, ← pow_add, div_mul_eq_mul_div, ← pow_add]
        _ = (2 : ℚ) ^ (2 ^ (k + 1)) + (2 : ℚ) ^ (2 ^ (k + 1) - 1) / (2 : ℚ) ^ a := by
            rw [hexp1, hexp2]
        _ = (2 : ℚ) ^ (2 ^ (k + 1)) + (2 : ℚ) ^ (2 ^ (k + 1) - 1 - a) := by
            rw [hsplit, mul_div_cancel_right₀ _ (by positivity)]
    rw [hstep]
    have hcast : (2 : ℚ) ^ (2 ^ (k + 1)) + (2 : ℚ) ^ (2 ^ (k + 1) - 1 - a) =
        ((2 ^ (2 ^ (k + 1)) + 2 ^ (2 ^ (k + 1) - 1 - a) : ℤ) : ℚ) := by push_cast; rfl
    rw [hcast, Rat.den_intCast]
