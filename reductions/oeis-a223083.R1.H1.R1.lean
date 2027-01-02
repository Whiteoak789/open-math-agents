import OMAReductions.R_oeis_a223083_R1
import Mathlib

/-!
For the even-index branch of #427678 by @adavidzh, count just the
contracting steps. Above 9 each other step multiplies by at least
13/10. Five expansions more than pay for three contractions.
This criterion only asks for good prefixes at arbitrarily large scales.

Source: https://oeis.org/A223083 (N. J. A. Sloane).
Statement by Sudharsan Rajendiran. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a223083_R1_H1_R1

open OMA.S_oeis_a223083 Finset

private lemma one_step (x : ℕ) (hx : 10 ≤ x) :
    (x : ℚ) * (13/10) * (20/39) ^ (if x % 3 = 0 then 1 else 0 : ℕ) ≤ (f x : ℚ) := by
  by_cases h : x % 3 = 0
  · have eq : 2 * x = 3 * f x := by unfold f; rw [if_pos h]; omega
    have e : 2 * (x : ℚ) = 3 * (f x : ℚ) := by exact_mod_cast eq
    rw [if_pos h, pow_one]
    linarith
  · have le : 13 * x ≤ 10 * f x := by unfold f; split_ifs <;> omega
    have e : 13 * (x : ℚ) ≤ 10 * (f x : ℚ) := by exact_mod_cast le
    rw [if_neg h, pow_zero]
    linarith

private lemma growth (lo : ∀ i : ℕ, 10 ≤ f^[i] 64) (n : ℕ) :
    (13/10 : ℚ)^n * (20/39 : ℚ)^(∑ i ∈ range n, if f^[i] 64 % 3 = 0 then 1 else 0 : ℕ)
      ≤ (f^[n] 64 : ℚ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, pow_add, pow_succ, Function.iterate_succ_apply']
    refine le_trans ?_ (one_step _ (lo n))
    calc
      _ = ((13/10 : ℚ)^n *
          (20/39 : ℚ)^(∑ i ∈ range n, if f^[i] 64 % 3 = 0 then 1 else 0 : ℕ)) *
          (13/10) * (20/39)^(if f^[n] 64 % 3 = 0 then 1 else 0 : ℕ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ih (by norm_num)) (by positivity)

private lemma bounded {i j : ℕ} (lt : i < j) (eq : f^[i] 64 = f^[j] 64) :
    ∃ B : ℕ, ∀ n : ℕ, f^[n] 64 ≤ B := by
  refine ⟨∑ k ∈ range j, f^[k] 64, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < j
    · exact single_le_sum (f := fun k => f^[k] 64) (fun _ _ => Nat.zero_le _) (mem_range.mpr small)
    have back : f^[n] 64 = f^[n-j+i] 64 := by
      calc
        _ = f^[n-j+j] 64 := by rw [Nat.sub_add_cancel (by omega : j ≤ n)]
        _ = _ := by rw [Function.iterate_add_apply, ← eq, Function.iterate_add_apply]
    exact back.trans_le (ih _ (by omega))

/-- The orbit avoids the small values where the uniform estimate can fail. -/
def H1 : Prop := ∀ n : ℕ, 10 ≤ f^[n] 64

/-- At arbitrarily large multiples of eight, at most three eighths of
the steps taken so far had input divisible by three. -/
def H2 : Prop := ∀ B : ℕ, ∃ k : ℕ, B ≤ k ∧
    (∑ i ∈ range (8*k), if f^[i] 64 % 3 = 0 then 1 else 0 : ℕ) ≤ 3*k

theorem main : H1 → H2 → OMA.R_oeis_a223083_R1.H1 := by
  intro lo freq i j _ lt eq
  obtain ⟨M, hM⟩ := bounded lt eq
  let r : ℚ := (13/10 : ℚ)^8 * (20/39 : ℚ)^3
  have hr : 1 < r := by norm_num [r]
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt (M : ℚ) hr
  obtain ⟨k, hk, rare⟩ := freq B
  have h : (M : ℚ) < (f^[8*k] 64 : ℚ) := by
    calc
      _ < r^B := hB
      _ ≤ r^k := pow_le_pow_right₀ hr.le hk
      _ = (13/10 : ℚ)^(8*k) * (20/39 : ℚ)^(3*k) := by
        unfold r
        rw [mul_pow, pow_mul, pow_mul]
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 20/39) (by norm_num) rare)
        (by positivity)) (growth lo (8*k))
  exact h.not_ge (by exact_mod_cast hM (8*k))

end OMA.R_oeis_a223083_R1_H1_R1
