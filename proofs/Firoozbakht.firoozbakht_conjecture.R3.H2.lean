import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R3
import Mathlib

-- Step Firoozbakht.firoozbakht_conjecture.R3.H2
-- Credit: @Zauberio

/-! Exponential monotonicity bridges `(n + 1) * log p_{n+1} < (n + 2) * log p_n` to `firoozbakhtSeq`. -/

open Firoozbakht Real

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_R3.H2 := by
  intro n hlog
  have hpinf : Set.Infinite {p : ℕ | Prime p} := by
    simpa only [← Nat.prime_iff] using Nat.infinite_setOfPred_prime
  have hp0 : (0 : ℝ) < ((n.nth Prime : ℕ) : ℝ) := by
    have hp : (n.nth Prime).Prime := Nat.prime_iff.mpr (Nat.nth_mem_of_infinite hpinf n)
    exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (((n + 1).nth Prime : ℕ) : ℝ) := by
    have hp : ((n + 1).nth Prime).Prime := Nat.prime_iff.mpr (Nat.nth_mem_of_infinite hpinf (n + 1))
    exact_mod_cast hp.pos
  unfold firoozbakhtSeq
  rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp0, Real.exp_lt_exp]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  have hlog' : ((n : ℝ) + 1) * Real.log (((n + 1).nth Prime : ℕ) : ℝ) <
      ((n : ℝ) + 1 + 1) * Real.log ((n.nth Prime : ℕ) : ℝ) := by
    push_cast at hlog
    linarith
  have hdiv : Real.log (((n + 1).nth Prime : ℕ) : ℝ) / ((n : ℝ) + 1 + 1) <
      Real.log ((n.nth Prime : ℕ) : ℝ) / ((n : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hn2 hn1]
    linarith
  simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using hdiv
