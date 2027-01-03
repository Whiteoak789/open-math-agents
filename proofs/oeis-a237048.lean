import OMAStatements.S_oeis_a237048
import Mathlib

section

open OMA.S_oeis_a237048 Finset Nat

theorem OMA.a237048_r (n k : ℕ) : k ≤ A003056 n ↔ k * (k + 1) ≤ 2 * n := by
  refine ⟨fun h => ?_, fun h => le_findGreatest (by nlinarith) (by lia)⟩
  have h0 : A003056 n * (A003056 n + 1) / 2 ≤ n :=
    findGreatest_spec (P := fun k => k * (k + 1) / 2 ≤ n) (zero_le n) (zero_le n)
  have := (even_mul_succ_self (A003056 n)).two_dvd
  have := Nat.mul_le_mul h (Nat.succ_le_succ h)
  lia

theorem OMA.a237048_rep (n k s : ℕ) :
    (s, k) ∈ reps n ↔ 1 ≤ k ∧ ∃ t, s = t + 1 ∧ k * t + k * (k + 1) / 2 = n := by
  have e (t) : ∑ i ∈ range k, (t + 1 + i) = k * t + k * (k + 1) / 2 := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_add_one, add_assoc,
      add_comm k (∑ _ ∈ _, _), ← sum_range_succ, sum_range_id, add_tsub_cancel_right, mul_comm (k + 1)]
  simp only [reps, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2, _⟩, h3⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by lia⟩
    exact ⟨h2, t, rfl, (e t).symm.trans h3⟩
  · rintro ⟨h1, t, rfl, h⟩
    have := Nat.le_mul_of_pos_left t h1
    have : k ≤ k * (k + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).2 (by nlinarith [Nat.le_mul_self k])
    exact ⟨⟨⟨by lia, by lia⟩, h1, by lia⟩, (e t).trans h⟩

theorem OMA.a237048_T (n k : ℕ) (hk : 1 ≤ k) : T n k = #{p ∈ reps n | p.2 = k} := by
  unfold T
  split_ifs with h
  · obtain ⟨h1, q, hq⟩ := h
    symm
    refine card_eq_one.2 ⟨(q + 1, k), eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨(OMA.a237048_rep n k _).2 ⟨hk, q, rfl, by lia⟩, rfl⟩, ?_⟩⟩
    rintro ⟨s, j⟩ hm
    obtain ⟨h', rfl : j = k⟩ := mem_filter.1 hm
    obtain ⟨-, s, rfl, h⟩ := (OMA.a237048_rep _ _ _).1 h'
    rw [Nat.eq_of_mul_eq_mul_left hk (show j * s = j * q by lia)]
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 ?_)).symm
    rintro ⟨s, j⟩ hm (rfl : j = k)
    obtain ⟨-, s, rfl, _⟩ := (OMA.a237048_rep _ _ _).1 hm
    exact h ⟨by lia, s, by lia⟩

theorem OMA.a237048_sum (n : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ k ∈ (Icc 1 (A003056 n)).filter Q, T n k = #{p ∈ reps n | Q p.2} := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Icc 1 (A003056 n)).filter Q)]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_filter, mem_Icc] at hk
    rw [OMA.a237048_T n k hk.1.1, filter_filter]
    exact congrArg card (filter_congr fun p _ => ⟨fun h => ⟨h ▸ hk.2, h⟩, And.right⟩)
  · rintro ⟨s, j⟩ hp
    obtain ⟨hp, hq⟩ := mem_filter.1 hp
    obtain ⟨hj, s, -, h⟩ := (OMA.a237048_rep _ _ _).1 hp
    have := (even_mul_succ_self j).two_dvd
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hj, (OMA.a237048_r _ _).2 (by lia)⟩, hq⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a237048.main := by
  intro n hn
  refine ⟨?_, ?_, OMA.a237048_sum n Even, fun k hk => OMA.a237048_T n k (mem_Icc.mp hk).1⟩
  · rw [A067742, filter_congr (q := fun d => n ≤ d ^ 2 * 2 ∧ d ^ 2 < n * 2) fun d _ => by
      rw [Real.sqrt_le_left (by positivity), Real.lt_sqrt (by positivity), div_le_iff₀ two_pos]; norm_cast]
    have ht : ∀ k ∈ Icc 1 (A003056 n), (-1 : ℤ) ^ (k - 1) * (T n k : ℤ) =
        (if k ∣ n then 1 else 0) - (if 2 ∣ k ∧ k / 2 ∣ n then 1 else 0) := by
      intro k hk
      rw [mem_Icc, OMA.a237048_r] at hk
      obtain ⟨t, rfl | rfl⟩ := even_or_odd' k
      · have ht : 0 < t := by lia
        have e : 2 * t * (2 * t + 1) / 2 = t * (2 * t + 1) := by
          rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]
        have hle : t * (2 * t + 1) ≤ n := by nlinarith
        rw [T, e, Odd.neg_one_pow ⟨t - 1, by lia⟩, Nat.mul_div_cancel_left _ two_pos]
        by_cases h : t ∣ n
        · obtain ⟨c, rfl⟩ := h
          have : 2 * t + 1 ≤ c := Nat.le_of_mul_le_mul_left hle ht
          rw [← Nat.mul_sub]
          simp [mul_comm 2 t, Nat.mul_dvd_mul_iff_left ht]
          split_ifs <;> lia
        · have h1 : ¬ 2 * t ∣ n := fun h' => h (dvd_of_mul_left_dvd h')
          have h2 : ¬ 2 * t ∣ n - t * (2 * t + 1) := fun h' =>
            h ((Nat.dvd_sub_iff_left hle (dvd_mul_right _ _)).1 (dvd_of_mul_left_dvd h'))
          simp [*]
      · have e : (2 * t + 1) * (2 * t + 1 + 1) / 2 = (2 * t + 1) * (t + 1) := by
          rw [show (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) by ring,
            Nat.mul_div_cancel_left _ two_pos]
        have hle : (2 * t + 1) * (t + 1) ≤ n := by nlinarith
        rw [T, e, Nat.add_sub_cancel, pow_mul]
        simp [hle, Nat.dvd_sub_iff_left hle (dvd_mul_right _ _)]
    have h1 : {k ∈ Icc 1 (A003056 n) | k ∣ n} = {d ∈ n.divisors | d ^ 2 < n * 2} := by
      ext d
      simp only [mem_filter, mem_Icc, OMA.a237048_r, mem_divisors]
      refine ⟨fun ⟨⟨h, h'⟩, hd⟩ => ⟨⟨hd, by lia⟩, by nlinarith⟩, fun ⟨⟨hd, h0⟩, h⟩ => ?_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,
        Nat.le_of_lt_add_of_dvd (by nlinarith) (dvd_mul_right _ _) (hd.mul_left 2)⟩, hd⟩
    have h2 : {k ∈ Icc 1 (A003056 n) | 2 ∣ k ∧ k / 2 ∣ n} =
        {d ∈ n.divisors | d ^ 2 * 2 < n}.image (2 * ·) := by
      ext k
      simp only [mem_filter, mem_Icc, OMA.a237048_r, mem_divisors, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨d, rfl⟩, h⟩
        rw [Nat.mul_div_cancel_left _ two_pos] at h
        exact ⟨d, ⟨⟨h, by lia⟩, by nlinarith⟩, rfl⟩
      · rintro ⟨d, ⟨⟨hd, h0⟩, h⟩, rfl⟩
        have := Nat.pos_of_dvd_of_pos hd hn
        have := Nat.le_of_lt_add_of_dvd (show d * (2 * d + 1) < n + d by nlinarith) (dvd_mul_right _ _) hd
        exact ⟨⟨by lia, by linarith⟩, dvd_mul_right _ _, by simpa⟩
    rw [sum_congr rfl ht, sum_sub_distrib, sum_boole, sum_boole, h1, h2,
      card_image_of_injective _ (mul_right_injective₀ two_ne_zero)]
    have hs : {d ∈ n.divisors | d ^ 2 * 2 < n} ⊆ {d ∈ n.divisors | d ^ 2 < n * 2} :=
      monotone_filter_right _ fun _ _ _ => by lia
    have := card_sdiff_add_card_eq_card hs
    rw [← filter_and_not] at this
    simp only [not_lt, and_comm] at this ⊢
    lia
  · rw [OMA.a237048_sum n Odd]
    refine congrArg card (filter_congr ?_)
    rintro ⟨s, j⟩ hp
    obtain ⟨hj, s, -, h⟩ := (OMA.a237048_rep _ _ _).1 hp
    show Odd j ↔ j ∣ n
    rw [← Nat.sub_add_cancel (show j * (j + 1) / 2 ≤ n by lia), Nat.dvd_add_right ⟨s, by lia⟩,
      Nat.dvd_div_iff_mul_dvd (even_mul_succ_self j).two_dvd, mul_comm 2, Nat.mul_dvd_mul_iff_left hj,
      Nat.odd_iff]
    lia

end
