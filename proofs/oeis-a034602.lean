import OMAStatements.S_oeis_a034602

/-!
Credit: @barislabs
-/

open Finset OMA.S_oeis_a034602

private lemma choose_pred (p : ℕ) [hp : Fact p.Prime] :
    ∀ j, j < p → ((p - 1).choose j : ZMod p) = (-1) ^ j
  | 0, _ => by simp
  | j + 1, hj => by
    have h := Nat.choose_succ_succ' (p - 1) j
    rw [Nat.sub_add_cancel hp.out.one_le] at h
    have hz : (p.choose (j + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.out.dvd_choose_self (by omega) hj)
    rw [h, Nat.cast_add, choose_pred p j (by omega)] at hz
    linear_combination hz - (-1 : ZMod p) ^ j * (by ring : (1 : ZMod p) + (-1) = 0)

theorem OMA.solution : type_of% @OMA.S_oeis_a034602.main := by
  intro n hn
  simp only [a, general, one_mul, mul_one, Nat.choose_one_right]
  set p := prime n
  have hp : p.Prime := Nat.prime_nth_prime _
  have h5 : 5 ≤ p := Nat.nth_prime_two_eq_five ▸
    (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (by omega : 2 ≤ n - 1)
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 * p).choose p = 2 * (2 * p - 1).choose p := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Nat.choose_succ_succ', ← Nat.choose_symm_half]; ring
  have hw : p ^ 3 ∣ (2 * p).choose p - 2 := by
    have hsplit : (2 * p).choose p = ∑ i ∈ Ico 1 p, p ^ 2 * (p.choose i / p) ^ 2 + 2 := by
      rw [← Nat.sum_range_choose_sq, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos,
        sum_congr rfl fun i hi => (show p.choose i ^ 2 = p ^ 2 * (p.choose i / p) ^ 2 by
          rw [← mul_pow, Nat.mul_div_cancel' (hp.dvd_choose_self (by have := (mem_Ico.1 hi).1; omega) (mem_Ico.1 hi).2)])]
      simp; ring
    rw [hsplit, Nat.add_sub_cancel, ← mul_sum, pow_succ]
    refine mul_dvd_mul_left _ ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    push_cast
    rw [sum_congr rfl fun i hi => (show ((p.choose i / p : ℕ) : ZMod p) ^ 2 = (i : ZMod p) ^ (p - 3) by
      obtain ⟨hi1, hip⟩ := mem_Ico.1 hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hmul := Nat.add_one_mul_choose_eq (p - 1) j
      rw [Nat.sub_add_cancel hp.one_le, ← Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hip), mul_assoc] at hmul
      have hc' : ((p.choose (j + 1) / p : ℕ) : ZMod p) * ((j + 1 : ℕ) : ZMod p) = (-1) ^ j := by
        rw [← Nat.cast_mul, ← Nat.eq_of_mul_eq_mul_left hp.pos hmul, choose_pred p j (by omega)]
      have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 :=
        (ZMod.natCast_eq_zero_iff _ _).not.2 (Nat.not_dvd_of_pos_of_lt (by omega) hip)
      have hf := ZMod.pow_card_sub_one_eq_one hne
      rw [show p - 1 = 2 + (p - 3) by omega, pow_add] at hf
      have hsq : ((-1 : ZMod p) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      set c := ((p.choose (j + 1) / p : ℕ) : ZMod p); set x := ((j + 1 : ℕ) : ZMod p)
      linear_combination (-c ^ 2) * hf + x ^ (p - 3) * (c * x + (-1) ^ j) * hc' + x ^ (p - 3) * hsq)]
    have e : ∑ x : ZMod p, x ^ (p - 3) = ∑ i ∈ Ico 1 p, (i : ZMod p) ^ (p - 3) := by
      rw [sum_nbij' (g := fun m : ℕ => (m : ZMod p) ^ (p - 3)) ZMod.val Nat.cast
        (fun x _ => mem_range.2 x.val_lt) (fun _ _ => mem_univ _)
        (fun x _ => ZMod.natCast_zmod_val x) (fun m hm => ZMod.val_cast_of_lt (mem_range.1 hm))
        (fun x _ => by simp), range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.pos]
      simp [zero_pow (by omega : p - 3 ≠ 0)]
    rw [← e]; exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) (p - 3) (by rw [ZMod.card]; omega)
  have h2' : (2 * p).choose p - 2 = 2 * ((2 * p - 1).choose p - 1) := by rw [h2, Nat.mul_sub_left_distrib, mul_one]
  rw [h2'] at hw ⊢
  have hd := (Nat.Coprime.pow_left 3 (Nat.coprime_two_right.2 (hp.odd_of_ne_two (by omega)))).dvd_of_dvd_mul_left hw
  exact ⟨hd, mul_dvd_mul_left 2 hd, (Nat.mul_div_mul_left _ _ two_pos).symm⟩
