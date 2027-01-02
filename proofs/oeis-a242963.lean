import OMAStatements.S_oeis_a242963
import Mathlib

open OMA.S_oeis_a242963 Finset Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a242963.main := by
  ext n
  have key : 0 < n ∧ b n = sigma n ↔ n = 5 ∨ 7 ≤ n := by
    rcases Nat.lt_or_ge n 9 with h | h
    · interval_cases n <;> decide
    refine iff_of_true ⟨by omega, ?_⟩ (by omega)
    have h1 : ∑ d ∈ n.properDivisors, d + antisigma n = ∑ k ∈ range n, k := by
      rw [← Nat.filter_dvd_eq_properDivisors (by omega)]
      exact sum_filter_add_sum_filter_not _ _ _
    have h2 : ∑ d ∈ n.properDivisors, d ≤ ∑ d ∈ range (n / 2 + 1), d := sum_le_sum_of_subset fun d hd => by
      have := Nat.mul_le_mul_left d (Nat.one_lt_div_of_mem_properDivisors hd)
      rw [Nat.mul_div_cancel' (Nat.mem_properDivisors.1 hd).1] at this
      rw [mem_range]; omega
    have h3 := sum_range_id_mul_two (n / 2 + 1)
    have h4 : tri n * 2 = n * (n + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
    have ht : tri n = ∑ k ∈ range n, k + n := by rw [← sum_range_succ, sum_range_id, mul_comm]; rfl
    have hs : sigma n = ∑ d ∈ n.properDivisors, d + n := Nat.sum_divisors_eq_sum_properDivisors_add_self
    rw [Nat.add_sub_cancel] at h3
    have hm : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have : 2 * sigma n < tri n := by
      nlinarith [Nat.mul_le_mul hm (Nat.add_le_add_right hm 2), Nat.mul_le_mul_right n h]
    rw [b, if_neg (by omega), show tri n = antisigma n + sigma n by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine key.trans ⟨fun hn => ⟨by omega, 1, fun ⟨q, hq⟩ => ?_⟩, fun ⟨h0, k, hk⟩ => by_contra fun hn => hk ?_⟩
  · have h : n ∣ 2 * ((2 : ℚ) / n).den := by
      have := ((2 : ℚ) / n).mul_den_eq_num
      rw [div_mul_eq_mul_div, div_eq_iff (by norm_cast; omega)] at this
      exact Int.natCast_dvd_natCast.1 (Dvd.intro_left ((2 : ℚ) / n).num (by exact_mod_cast this.symm))
    have hd : 3 < ((2 : ℚ) / n).den := by
      by_contra
      have := Nat.le_of_dvd (by positivity) h
      rcases hn with rfl | hn <;> omega
    refine irrational_cos_rat_mul_pi hd ⟨1 - 2 * q, ?_⟩
    rw [sin_sq_eq_half_sub] at hq
    push_cast at hq ⊢
    ring_nf at hq ⊢
    linarith
  · obtain ⟨c, hc⟩ : ∃ c : ℚ, cos (π / n) ^ 2 = c := by
      have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩, ⟨1 / 4, by norm_num⟩, ⟨1 / 2, by norm_num [div_pow]⟩,
        ⟨3 / 4, by norm_num [div_pow]⟩]
    have e := Polynomial.Chebyshev.algebraMap_eval_T (R' := ℝ) (2 * c - 1) k
    norm_num at e
    rw [← hc, ← cos_two_mul, Polynomial.Chebyshev.T_real_cos] at e
    refine ⟨(1 - (Polynomial.Chebyshev.T ℚ k).eval (2 * c - 1)) / 2, ?_⟩
    rw [sin_sq_eq_half_sub, show 2 * (k * π / n) = k * (2 * (π / n)) by ring, ← e]
    push_cast
    ring
