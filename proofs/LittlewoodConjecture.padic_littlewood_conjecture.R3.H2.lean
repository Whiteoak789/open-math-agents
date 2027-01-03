import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R3
import Mathlib

-- Step LittlewoodConjecture.padic_littlewood_conjecture.R3.H2
-- Credit: @Zauberio

/-! Nonnegativity of `n * |n|_p * distToNearestInt (n * α)` and `liminf = 0` bridge. -/

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R3.H2 := by
  refine ⟨?_, ?_⟩
  · intro α p n
    have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : (0 : ℝ) ≤ (padicNorm p n : ℝ) := by exact_mod_cast padicNorm.nonneg (p := p) (q := n)
    have h3 : (0 : ℝ) ≤ distToNearestInt (n * α) := distToNearestInt_nonneg _
    positivity
  · intro f hnn hsub
    have hcob : atTop.IsCoboundedUnder (· ≥ ·) f := by
      refine ⟨1, fun c hc => ?_⟩
      rw [Filter.eventually_map, Filter.eventually_atTop] at hc
      obtain ⟨N, hN⟩ := hc
      obtain ⟨n, hn, hlt⟩ := hsub 1 zero_lt_one N
      exact le_trans (hN n hn) hlt.le
    have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
      ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hnn)⟩
    have hge : 0 ≤ atTop.liminf f := le_liminf_of_le hcob (Eventually.of_forall hnn)
    have hle : atTop.liminf f ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      refine liminf_le_of_frequently_le ?_ hbdd
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hlt⟩ := hsub ε hε N
      exact ⟨n, hn, hlt.le⟩
    exact le_antisymm hle hge
