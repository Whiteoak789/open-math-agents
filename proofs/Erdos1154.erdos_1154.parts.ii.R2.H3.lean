import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R2

-- Step Erdos1154.erdos_1154.parts.ii.R2.H3: hypothesis H3 of reduction Erdos1154.erdos_1154.parts.ii.R2
-- Credit: @Whiteoak789
-- H3 := ∀ R : Subring ℝ, ∀ F : Subfield ℝ,     (R : Set ℝ) ⊆ (F : Set ℝ) → dimH (R : Set ℝ) ≤ dimH (F : Set ℝ)

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_ii_R2.H3 :=
  fun _ _ h => dimH_mono h

