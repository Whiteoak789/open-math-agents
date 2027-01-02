import OMAReductions.R_Erdos686_erdos_686_variants_four_R2

/-!
Proof of H1 for Erdos686.erdos_686.variants.four.R2.
With c = n + (k+1)/2, the square of each rising product is a product of
c ^ 2 - (i - (k-1)/2) ^ 2, which is compared factorwise for c and c + d.
-/

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R2.H1 := by
  intro k d hk hd
  have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd : (k : ℝ) ≤ d := by exact_mod_cast hd
  have hk0 : (0 : ℝ) < k := by linarith
  have hb (a : ℝ) (ha : a ≤ 1) : 1 - a ≤ (1 - a / k) ^ k := by
    have : a / k ≤ 1 := (div_le_one hk0).2 (by linarith)
    have h := one_add_mul_sub_le_pow (a := 1 - a / k) (by linarith) k
    rwa [sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ hk0.ne', ← sub_eq_add_neg] at h
  set r := (4 : ℝ) ^ (1 / (k : ℝ)) with hr
  have h4 : r ^ k = 4 := by
    rw [hr, one_div]
    exact Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr2 : r ≤ 1 + 2 / k := by
    rw [hr, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le, mul_one_div]
    simpa [one_add_one_eq_two] using rpow_one_add_le_one_add_mul_self (s := 1) (p := 2 / k)
      (by norm_num) (by positivity) ((div_le_one hk0).2 (by linarith))
  have ht : (r - 1) * k ≤ 2 := (le_div_iff₀ hk0).1 (by linarith)
  have ht0 : 0 < r - 1 := by linarith
  have ht2 : (r - 1) ^ 2 ≤ 4 / 25 := by
    have : r - 1 ≤ 2 / 5 := by nlinarith
    nlinarith
  intro n
  set c : ℝ := n + (k + 1) / 2 with hc
  have hx : (k : ℝ) ^ 2 / 2 ≤ d / (r - 1) := by
    rw [le_div_iff₀ ht0]
    nlinarith [mul_le_mul_of_nonneg_right ht hk0.le]
  have h1 : d / (r - 1) ≤ c := sub_le_iff_le_add.1 (Nat.le_ceil _)
  have h2 : c < d / (r - 1) + 1 := by
    have : (n : ℝ) < d / (r - 1) - (k + 1) / 2 + 1 := Nat.ceil_lt_add_one (by nlinarith)
    linarith
  have hc2 := hx.trans h1
  rw [div_le_iff₀ ht0] at h1
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ ht0] at h2
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc2
  set q := (c + d) / c with hq
  have hqc : q * c = c + d := div_mul_cancel₀ _ hc0.ne'
  have hq1 : 1 ≤ q := (one_le_div hc0).2 (by simp)
  have h5 : r * (1 - (r - 1) ^ 2 / k) ≤ q := by
    rw [hq, le_div_iff₀ hc0]
    have : r - 1 ≤ c * r * ((r - 1) ^ 2 / k) := by
      rw [← mul_div_assoc, le_div_iff₀ hk0]
      have e : (k : ℝ) ≤ c * (r - 1) * r :=
        (hkd.trans h1).trans (le_mul_of_one_le_right (by nlinarith) hr1.le)
      nlinarith [mul_le_mul_of_nonneg_left e ht0.le]
    linarith
  have h6 : q ≤ r := by
    rw [hq, div_le_iff₀ hc0]
    linarith
  have h7 : 3 < q ^ k := by
    have : (r - 1) ^ 2 / k ≤ 1 := (div_le_one hk0).2 (by linarith)
    have := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h5 k
    rw [mul_pow, h4] at this
    linarith [hb ((r - 1) ^ 2) (by linarith)]
  have h8 : q ^ k ≤ 4 := h4 ▸ pow_le_pow_left₀ (by linarith) h6 k
  have h9 := hb (1 / 5) (by norm_num)
  set w := 1 - 1 / 5 / (k : ℝ) with hw
  have hw0 : 0 < w := by
    have : 1 / 5 / (k : ℝ) < 1 := (div_lt_one hk0).2 (by linarith)
    linarith
  have hc3 : 5 * (k : ℝ) ^ 3 / 4 ≤ c ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hc2 2,
      mul_le_mul_of_nonneg_right hk5 (pow_nonneg hk0.le 3)]
  have hF : ∀ i ∈ Finset.range k, c ^ 2 * w ≤ c ^ 2 - ((i : ℝ) - (k - 1) / 2) ^ 2 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hi
    have : ((i : ℝ) - (k - 1) / 2) ^ 2 ≤ (k / 2) ^ 2 :=
      sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)
    have : ((k : ℝ) / 2) ^ 2 ≤ c ^ 2 * (1 / 5 / k) := by
      rw [← mul_div_assoc, le_div_iff₀ hk0]
      nlinarith
    rw [hw]
    linarith
  have hS (m : ℕ) (x : ℝ) (hx : x = m + (k + 1) / 2) : (((m + 1).ascFactorial k : ℕ) : ℝ) ^ 2 =
      ∏ i ∈ Finset.range k, (x ^ 2 - ((i : ℝ) - (k - 1) / 2) ^ 2) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod, sq]
    nth_rw 2 [← Finset.prod_range_reflect]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Nat.sub_sub, hx]
    push_cast [Nat.cast_sub (show 1 + i ≤ k by omega)]
    ring
  have hlo : (q ^ 2) ^ k * (((n + 1).ascFactorial k : ℕ) : ℝ) ^ 2 ≤
      (((n + d + 1).ascFactorial k : ℕ) : ℝ) ^ 2 := by
    rw [hS n c rfl, hS (n + d) (c + d) (by push_cast; ring)]
    refine Eq.trans_le ?_ (Finset.prod_le_prod
      (f := fun i : ℕ => q ^ 2 * (c ^ 2 - ((i : ℝ) - (k - 1) / 2) ^ 2))
      (fun i hi => mul_nonneg (sq_nonneg q) ((mul_nonneg (sq_nonneg c) hw0.le).trans (hF i hi)))
      (fun i _ => by
        rw [mul_sub, ← mul_pow, hqc]
        exact sub_le_sub_left (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hq1)) _))
    simp [Finset.prod_mul_distrib]
  have hhi : (((n + d + 1).ascFactorial k : ℕ) : ℝ) ^ 2 ≤
      (q ^ 2 / w) ^ k * (((n + 1).ascFactorial k : ℕ) : ℝ) ^ 2 := by
    rw [hS n c rfl, hS (n + d) (c + d) (by push_cast; ring)]
    have e : (c + d) ^ 2 = q ^ 2 / w * (c ^ 2 * w) := by
      rw [← hqc]
      field_simp
    have h10 : c ^ 2 ≤ (c + d) ^ 2 := pow_le_pow_left₀ hc0.le (by simp) 2
    refine (Finset.prod_le_prod
      (g := fun i : ℕ => q ^ 2 / w * (c ^ 2 - ((i : ℝ) - (k - 1) / 2) ^ 2))
      (fun i hi => by linarith [hF i hi, mul_nonneg (sq_nonneg c) hw0.le])
      (fun i hi => (sub_le_self _ (sq_nonneg _)).trans
        (e.trans_le (mul_le_mul_of_nonneg_left (hF i hi) (div_nonneg (sq_nonneg q) hw0.le))))).trans_eq ?_
    simp [Finset.prod_mul_distrib, div_pow]
  have hA : 0 < (((n + 1).ascFactorial k : ℕ) : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.2 (Nat.ascFactorial_pos n k)) 2
  suffices h : 3 * (((n + 1).ascFactorial k : ℕ) : ℝ) < ((n + d + 1).ascFactorial k : ℕ) ∧
      (((n + d + 1).ascFactorial k : ℕ) : ℝ) < 5 * ((n + 1).ascFactorial k : ℕ) by
    norm_cast at h
    simp only [Nat.ascFactorial_eq_factorial_mul_choose, Nat.mul_left_comm _ k.factorial] at h
    exact h.imp Nat.lt_of_mul_lt_mul_left Nat.lt_of_mul_lt_mul_left
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_lt_of_le ?_ hlo),
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (hhi.trans_lt ?_)⟩
  · rw [mul_pow, pow_right_comm q]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h7 (by norm_num) two_ne_zero) hA
  · rw [mul_pow, div_pow, pow_right_comm q]
    refine mul_lt_mul_of_pos_right ((div_lt_iff₀ (pow_pos hw0 k)).2 ?_) hA
    exact (pow_le_pow_left₀ (pow_nonneg (by linarith) k) h8 2).trans_lt (by linarith)
