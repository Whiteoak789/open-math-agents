import OMAStatements.S_oeis_a028884

-- Credit: @rohsiwon1-cloud
-- Shorter proof of the result first proved here by @caa1982 (PR #25834).
open OMA.S_oeis_a028884 Finset

private instance : DecidablePred IsDisc := fun _ => by unfold IsDisc; infer_instance

set_option maxHeartbeats 2000000 in
private lemma lit (t : ℕ) (i : ℤ) : state t i = true ↔
    -(t : ℤ) ≤ i ∧ i ≤ t ∧ (i ≤ 1 - t ∨ (t : ℤ) - 1 ≤ i ∨ i % 2 = 1) := by
  induction t generalizing i with
  | zero => simp [state]; omega
  | succ t ih =>
    have rule (l c r) : rule94 l c r = true ↔ (l = true ∨ c = true ∨ r = true) ∧ ¬(l = true ∧ r = true) := by
      cases l <;> cases c <;> cases r <;> decide
    simp only [state, rule, ih, Nat.cast_succ]
    rcases Int.emod_two_eq_zero_or_one i with h | h <;> omega

private lemma row (t : ℕ) : onCells (t + 2) = t + 4 + t % 2 := by
  let r := range (2 * (t + 2) + 1)
  let P (j : ℕ) := state (t + 2) ((j : ℤ) - (t + 2 : ℕ)) = true
  have off : r.filter (fun j => ¬ P j) = (range (2 * (t / 2) + 1)).image (fun k => 2 * k + 2 + t % 2) := by
    ext j; simp only [r, P, mem_filter, mem_range, mem_image, lit, Nat.cast_add, Nat.cast_ofNat]
    exact ⟨fun h => ⟨(j - 2) / 2, by omega, by omega⟩, fun ⟨_, _, h⟩ => by omega⟩
  have e := card_filter_add_card_filter_not (s := r) P
  rw [off, card_image_of_injective _ fun _ _ h => by omega, card_range, card_range] at e
  change (r.filter P).card = _; omega

private lemma total (t : ℕ) : 2 * A265284 (t + 1) + 8 + 2 * (t + 5) = (t + 5) ^ 2 + (t + 5) % 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    unfold A265284 at *
    rw [show t + 1 + 1 = t + 2 by rfl] at ih
    rw [sum_range_succ, row]
    have : (t + 1 + 5) ^ 2 = (t + 5) ^ 2 + 2 * t + 11 := by ring
    omega

private lemma count_both (m : ℕ) : Nat.count IsDisc m + Nat.count IsSquare m = (m + 3) / 4 + (m + 2) / 4 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.count_succ, Nat.count_succ IsSquare]
    by_cases s : IsSquare m
    · obtain ⟨k, rfl⟩ := s
      have h4 : (k * k) % 4 ≤ 1 := by rw [Nat.mul_mod]; have := Nat.mod_lt k (by decide : 0 < 4); interval_cases k % 4 <;> decide
      rw [if_neg fun d => d.2 ⟨k, rfl⟩, if_pos ⟨k, rfl⟩]; omega
    · rw [if_neg s]; split <;> rename_i d <;> simp only [IsDisc, s, not_false_eq_true, and_true] at d <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a028884.main := by
  intro n hn
  suffices IsDisc (a n) ∧ Nat.count IsDisc (a n) = A265284 (n - 1) by
    rw [← this.2, A079896, Nat.nth_count this.1]
  match n with
  | 0 => omega
  | 1 => decide +kernel
  | t + 2 =>
    set m := a (t + 2)
    have hm : m + 8 = (t + 5) ^ 2 := Nat.sub_add_cancel (by nlinarith)
    have hns : ¬ IsSquare m := fun ⟨k, hk⟩ => by rcases le_or_gt k (t + 4) with h | h <;> nlinarith
    have hcs : Nat.count IsSquare m = t + 5 := by
      rw [Nat.count_eq_card_filter_range, show (range m).filter IsSquare = (range (t + 5)).image (fun k => k * k) by
        ext j; simp only [mem_filter, mem_range, mem_image]
        exact ⟨fun ⟨hj, k, hk⟩ => ⟨k, by nlinarith, hk.symm⟩, fun ⟨k, hk, hjk⟩ => ⟨by nlinarith, k, hjk.symm⟩⟩,
        card_image_of_injective _ fun _ _ h => Nat.mul_self_inj.1 h, card_range]
    have h4 : (t + 5) ^ 2 % 4 = (t + 5) % 2 := by
      rw [sq, Nat.mul_mod]; have := Nat.mod_lt (t + 5) (by decide : 0 < 4); interval_cases h : (t + 5) % 4 <;> norm_num <;> omega
    have := total t; have := count_both m
    rw [show t + 2 - 1 = t + 1 by rfl]
    exact ⟨⟨by omega, hns⟩, by omega⟩
