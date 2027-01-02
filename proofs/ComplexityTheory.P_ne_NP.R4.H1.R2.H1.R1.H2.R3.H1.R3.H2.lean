import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R3.H1.R3.H2
-- Credit: @Zauberio

/-! Lower-bound subset-filter probability monotonicity for finite uniform distributions. -/

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R3_H1_R3.H2 := by
  intro α _ P Q _ _ D B hD hPQ hle
  have hcard : (@Finset.filter α P _ Finset.univ).card ≤ (@Finset.filter α Q _ Finset.univ).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hPQ x hx
  have hdiv : ((@Finset.filter α P _ Finset.univ).card : ℚ) / D ≤
      ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hD)
  exact le_trans hle hdiv
