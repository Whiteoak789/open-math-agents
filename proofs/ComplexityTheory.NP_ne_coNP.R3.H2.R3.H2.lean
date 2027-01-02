import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3
import Mathlib

-- Step ComplexityTheory.NP_ne_coNP.R3.H2.R3.H2
-- Credit: @Zauberio

/-! Quantifier duality between `!decide (∃ w, ...)` and universal refutation. -/

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R3_H2_R3.H2 := by
  intro R0 hNo ⟨p, V, hV, hSpec⟩
  apply hNo
  refine ⟨p, V, hV, fun x => ?_⟩
  have hx := hSpec x
  have hiff : (∀ w : List Bool, w.length = x.length + 1 → R0 (x, w) = false) ↔
      ((!@decide (∃ w : List Bool, w.length = x.length + 1 ∧ R0 (x, w) = true) (Classical.propDecidable _)) = true) := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
  exact hiff.trans hx
