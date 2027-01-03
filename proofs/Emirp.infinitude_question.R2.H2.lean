import OMAReductions.R_Emirp_infinitude_question_R2
import Mathlib

/-
Credit: @Zauberio
An unbounded subset of the naturals meets every tail, so it cannot be finite.
-/

theorem OMA.solution : OMA.R_Emirp_infinitude_question_R2.H2 := by
  intro S hS
  exact Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨p, hp, hgt⟩ := hS N
    exact ⟨p, hp, hgt⟩
