import FormalConjectures.Wikipedia.Emirp
import Mathlib

-- Reduction Emirp.infinitude_question.R2 of Emirp.infinitude_question
-- Credit: @Zauberio

/-!
# Unbounded-Witness Formulation of Infinitely Many Emirps
-/

namespace OMA.R_Emirp_infinitude_question_R2

open Emirp

/-- Above every threshold `N`, there exists an emirp `p > N`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ IsEmirp p

/-- Every unbounded subset of `ℕ` is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∀ N : ℕ, ∃ p ∈ S, N < p) → S.Infinite

theorem main : H1 → H2 → type_of% @Emirp.infinitude_question := by
  intro h1 h2
  refine h2 _ fun N => ?_
  obtain ⟨p, hgt, hp⟩ := h1 N
  exact ⟨p, hp, hgt⟩

end OMA.R_Emirp_infinitude_question_R2
