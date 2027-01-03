import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_granville_R3
import Mathlib

-- Step CramerConjecture.cramer_conjecture.variants.granville.R3.H2
-- Credit: @Zauberio

/-! Dividing by `(log p_n)^2 > 0` bridges `c * (log p_n)^2 ≤ primeGap n` to `cramerRatio n`. -/

open CramerConjecture Filter

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R3.H2 := by
  intro c h
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hle⟩ := h N
  refine ⟨n, hn, ?_⟩
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  have hp1 : (1 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast hp.one_lt
  have hlog : 0 < (Real.log (Nat.nth Nat.Prime n)) ^ 2 := sq_pos_of_pos (Real.log_pos hp1)
  unfold cramerRatio
  exact (le_div_iff₀ hlog).mpr hle
