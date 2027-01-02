import FormalConjectures.Wikipedia.Emirp
import Mathlib

-- Reduction Emirp.infinitude_question.R3 of Emirp.infinitude_question
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Emirps
-/

namespace OMA.R_Emirp_infinitude_question_R3

open Emirp

/-- There exists a strictly increasing sequence `f : ℕ → ℕ` of emirps. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, IsEmirp (f k)

/-- Any subset of `ℕ` containing the range of a strictly monotone sequence is infinite. -/
def H2 : Prop :=
  ∀ S : Set ℕ, (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S) → S.Infinite

theorem main : H1 → H2 → type_of% @Emirp.infinitude_question :=
  fun h1 h2 => h2 _ h1

end OMA.R_Emirp_infinitude_question_R3
