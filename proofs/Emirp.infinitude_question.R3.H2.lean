import OMAReductions.R_Emirp_infinitude_question_R3
import Mathlib

/-
Credit: @Zauberio
The range of a strictly monotone sequence of naturals is infinite, so any set containing that range is infinite.
-/

theorem OMA.solution : OMA.R_Emirp_infinitude_question_R3.H2 := by
  intro S ⟨f, hmono, hmem⟩
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨k, rfl⟩
    exact hmem k
  exact (Set.infinite_range_of_injective hmono.injective).mono hsub
