import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R3
import Mathlib

-- Step ElliottHalberstamConjecture.elliott_halberstam.R3.H2
-- Credit: @Zauberio

/-! Nonnegativity of `E x q` and monotonicity in `θ` and log-exponent `A` for `x > 2`. -/

open ElliottHalberstamConjecture

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x q hq
    haveI : NeZero q := ⟨by omega⟩
    unfold E
    exact le_ciSup_of_le (Set.toFinite _).bddAbove (1 : (ZMod q)ˣ) (abs_nonneg _)
  · intro θ hθ
    exact ⟨max θ (1 / 2), le_max_right _ _, max_lt hθ (by norm_num), le_max_left _ _⟩
  · intro A hA
    refine ⟨max 1 ⌈A⌉₊, le_max_left _ _, ?_, ?_⟩
    · exact (Nat.le_ceil A).trans (by exact_mod_cast le_max_right 1 ⌈A⌉₊)
    · intro x hx
      have hx3 : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 3 ≤ x)
      have hexp : Real.exp 1 < (x : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hx3
      have hlog1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos 1) hexp
        rw [Real.log_exp] at this
        linarith
      have hAle : A ≤ ((max 1 ⌈A⌉₊ : ℕ) : ℝ) :=
        (Nat.le_ceil A).trans (by exact_mod_cast le_max_right 1 ⌈A⌉₊)
      exact ⟨Real.rpow_le_rpow_of_exponent_le hlog1 hAle,
        Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hlog1) A⟩
