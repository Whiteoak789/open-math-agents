import OMAStatements.S_oeis_a270006

open OMA.S_oeis_a270006 PowerSeries

private lemma step5 (t : ℕ) (i j : ℤ)
    (h0 : cell 5 t i j = decide (t % 2 = 1)) (h1 : cell 5 t (i + 1) j = decide (t % 2 = 1))
    (h2 : cell 5 t (i - 1) j = decide (t % 2 = 1)) (h3 : cell 5 t i (j + 1) = decide (t % 2 = 1))
    (h4 : cell 5 t i (j - 1) = decide (t % 2 = 1)) :
    cell 5 (t + 1) i j = decide ((t + 1) % 2 = 1) := by
  show Nat.testBit 5 ((cell 5 t i j).toNat + 2 * ((cell 5 t (i + 1) j).toNat +
    (cell 5 t (i - 1) j).toNat + (cell 5 t i (j + 1)).toNat + (cell 5 t i (j - 1)).toNat)) = _
  rw [h0, h1, h2, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, Nat.add_mod] <;> decide

private lemma bg5 : ∀ t : ℕ, ∀ i j : ℤ,
    ((t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j) →
    cell 5 t i j = decide (t % 2 = 1)
  | 0, i, j, h => by show decide (i = 0 ∧ j = 0) = false; rw [decide_eq_false (by omega)]
  | t + 1, i, j, h => by
    push_cast at h
    exact step5 t i j (bg5 t i j (by omega)) (bg5 t (i + 1) j (by omega)) (bg5 t (i - 1) j (by omega))
      (bg5 t i (j + 1) (by omega)) (bg5 t i (j - 1) (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private lemma unif5 : ∀ t : ℕ, 2 ≤ t → ∀ i j : ℤ, cell 5 t i j = decide (t % 2 = 1) := fun t ht => by
  induction t, ht using Nat.le_induction with
  | base =>
    intro i j
    by_cases h : (2 : ℤ) < i + j ∨ (2 : ℤ) < i - j ∨ (2 : ℤ) < -i + j ∨ (2 : ℤ) < -i - j
    · exact bg5 2 i j (by simpa using h)
    · have hi1 : -2 ≤ i := by omega
      have hi2 : i ≤ 2 := by omega
      have hj1 : -2 ≤ j := by omega
      have hj2 : j ≤ 2 := by omega
      interval_cases i <;> interval_cases j <;> decide
  | succ t _ ih => intro i j; exact step5 t i j (ih i j) (ih (i + 1) j) (ih (i - 1) j) (ih i (j + 1)) (ih i (j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270006.main := by
  have hcf (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) =
      (2 * (n : ℚ) ^ 2 + 2 * n + 1 / 2) + (-1 : ℚ) ^ n * (-2 * (n : ℚ) ^ 2 - 2 * n - 1 / 2) := by
    have hcnt : onCount 5 n = if n % 2 = 1 then (2 * n + 1) ^ 2 else 0 := by
      unfold onCount; simp only [unif5 n hn]; by_cases h : n % 2 = 1 <;> simp [h, pow_two]
    unfold a; rw [hcnt]
    rcases Nat.even_or_odd n with he | ho
    · rw [if_neg (by have := Nat.even_iff.1 he; omega), Even.neg_one_pow he]; push_cast; ring
    · rw [if_pos (Nat.odd_iff.1 ho), Odd.neg_one_pow ho]; push_cast; ring
  have hrec (m : ℕ) : (a (m + 8) : ℚ) = 3 * a (m + 6) - 3 * a (m + 4) + a (m + 2) := by
    rw [hcf (m + 8) (by omega), hcf (m + 6) (by omega), hcf (m + 4) (by omega), hcf (m + 2) (by omega)]
    push_cast; ring
  refine ⟨fun n hn => by rw [hcf n hn]; rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow] <;> ring,
    fun n hn h => by rw [hcf n hn, h.neg_one_pow]; ring,
    fun n hn h => by rw [hcf n hn, h.neg_one_pow]; ring,
    fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩; simpa [show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 4 = m + 4 by omega, show m + 8 - 6 = m + 2 by omega] using hrec m, ?_⟩
  have v0 : a 0 = 1 := by unfold a; decide
  have v1 : a 1 = 8 := by unfold a; decide
  have hC (c : ℕ) [c.AtLeastTwo] (k : ℕ) (p : ℚ⟦X⟧) : coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p := by
    rw [← map_ofNat C, coeff_C_mul]
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 3 : ℚ⟦X⟧) = 1 - 3 * X ^ 2 + 3 * X ^ 4 - X ^ 6 by ring,
    show PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 3 * X ^ 2 + 3 * X ^ 4 - X ^ 6) =
      PowerSeries.mk (fun n => (a n : ℚ)) - 3 * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2) +
      3 * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) - PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 6 by ring]
  ext n
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [hC, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, v0, v1,
      hcf 2 (by omega), hcf 3 (by omega), hcf 4 (by omega), hcf 5 (by omega),
      hcf 6 (by omega), hcf 7 (by omega), -coeff_zero_eq_constantCoeff] <;> norm_num
  | m + 8 =>
    simp [hC, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one, -coeff_zero_eq_constantCoeff]
    linarith [hrec m]
