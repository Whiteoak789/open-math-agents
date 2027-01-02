import OMAReductions.R_OeisA238902_conjecture_1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A238902
/-!
We prove a stronger bound, π(π(n²)) ≥ 138n, by using the sum of a row of
Pascal's triangle twice. The row estimate is adapted from my earlier proof
https://github.com/lefttosolve2/open-math-agents/pull/441922
A different argument for the requested inequality appears in
https://github.com/lefttosolve2/open-math-agents/blob/edc7f7bcd87cc7adabb3a91ab2aab9adc690bbee/proofs/OeisA238902.conjecture_1.R2.H2.lean
-/

namespace DoubleCounting138

open Finset

/-- Each prime power in a binomial coefficient is at most the row number.
Summing that estimate across the row bounds the total by a power of N. -/
private theorem row_bound {N : ℕ} (pos : 0 < N) :
    2 ^ N ≤ (N + 1) * N ^ Nat.count Nat.Prime (N + 1) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _j ∈ range (N + 1), N ^ Nat.count Nat.Prime (N + 1) := by
      refine sum_le_sum fun j hj => ?_
      have nonzero := (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))).ne'
      let S := (N.choose j).factorization.support
      have sub : S ⊆ (range (N + 1)).filter Nat.Prime := by
        intro p hp
        have nz := Finsupp.mem_support_iff.mp hp
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
        · exact le_of_not_gt fun gt => nz (Nat.factorization_choose_eq_zero_of_lt gt)
        · exact of_not_not fun np => nz (Nat.factorization_eq_zero_of_not_prime _ np)
      calc
        _ = ∏ p ∈ S, p ^ (N.choose j).factorization p :=
          (Nat.prod_factorization_pow_eq_self nonzero).symm
        _ ≤ N ^ S.card :=
          prod_le_pow_card _ _ _ fun _ _ => Nat.pow_factorization_choose_le pos
        _ ≤ _ := Nat.pow_le_pow_right pos (by
          rw [Nat.count_eq_card_filter_range]
          exact card_le_card sub)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- At least m primes occur by m*e whenever the product plus one is below 2^e. -/
private theorem count_lower {m e : ℕ} (pos : 0 < m*e) (small : m*e + 1 < 2^e) :
    m ≤ Nat.count Nat.Prime (m*e + 1) := by
  by_contra! few
  let r := Nat.count Nat.Prime (m*e + 1)
  apply (row_bound pos).not_gt
  calc
    (m*e+1)*(m*e)^r < 2^e * (2^e)^r :=
      Nat.mul_lt_mul_of_lt_of_le small (Nat.pow_le_pow_left (by omega) _) (by positivity)
    _ = 2 ^ (e * (r+1)) := by rw [pow_mul, pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ (m*e) := by
      rw [Nat.mul_comm m e]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e few)

private theorem count_double {u e N : ℕ} (hu : 0 < u) (he : 0 < e)
    (room : u * e * e ≤ N) (lim : N + 1 < 2 ^ e) :
    u ≤ Nat.primeCounting (Nat.primeCounting N) := by
  have h : u * e ≤ u * e * e := Nat.le_mul_of_pos_right _ he
  have first : u * e ≤ Nat.primeCounting N := by
    have low := count_lower (m := u * e) (e := e) (by positivity) (by omega)
    exact low.trans (Nat.count_monotone Nat.Prime (Nat.succ_le_succ room))
  have low := count_lower (m := u) (e := e) (by positivity) (by omega)
  exact low.trans (Nat.count_monotone Nat.Prime (Nat.succ_le_succ first))

private theorem scales (k : ℕ) :
    138 * (38 + 2*k)^2 ≤ 200000 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ (2 : ℕ) k]
    nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]

/-- Twice counting primes up to n² gives at least 138n from n = 200000 on. -/
theorem double_count_lower (n : ℕ) (hn : 200000 ≤ n) :
    138 * n ≤ Nat.primeCounting (Nat.primeCounting (n*n)) := by
  let k := Nat.log 2 (n / 200000)
  have lo : 200000 * 2^k ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 200000)).mp
      (Nat.pow_log_le_self 2 (by omega))
  have hi : n < 400000 * 2^k := by
    have bound : n / 200000 < 2^(k+1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at bound
    omega
  have ep : 0 < 2^k := by positivity
  have hs : 138 * (38+2*k)^2 ≤ n := (scales k).trans lo
  apply count_double (e := 38+2*k) (by omega) (by omega)
  · calc
      _ = n * (138 * (38+2*k)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n hs
  · have prod := Nat.mul_le_mul (show n+1 ≤ 400000*2^k by omega)
        (show n+1 ≤ 400000*2^k by omega)
    have expansion : 2^(38+2*k) = 274877906944*(2^k * 2^k) := by
      rw [pow_add, two_mul, pow_add]
      rfl
    rw [expansion]
    have pos := Nat.mul_pos ep ep
    nlinarith only [prod, pos, Nat.zero_le n]

end DoubleCounting138

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  refine lt_of_lt_of_le ?_ (DoubleCounting138.double_count_lower n hn.le)
  have hs := Nat.sqrt_le n
  have hl := Nat.sqrt_le_self n
  nlinarith
