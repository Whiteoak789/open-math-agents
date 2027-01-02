import FormalConjectures.Wikipedia.Mahler32
import Mathlib

-- Reduction Mahler32.mahler_conjecture.R3 of Mahler32.mahler_conjecture
-- Credit: @Zauberio

/-!
# Empty-Set Formulation (`{x : ℝ | IsZNumber x} = ∅`) of Mahler's 3/2 Problem
-/

namespace OMA.R_Mahler32_mahler_conjecture_R3

open Mahler32

/-- The set of real `Z`-numbers is empty. -/
def H1 : Prop :=
  {x : ℝ | IsZNumber x} = ∅

/-- Empty-set membership elimination. -/
def H2 : Prop :=
  ∀ P : ℝ → Prop, {x : ℝ | P x} = ∅ → ∀ x : ℝ, P x → False

theorem main : H1 → H2 → type_of% @Mahler32.mahler_conjecture :=
  fun h1 h2 => h2 IsZNumber h1

end OMA.R_Mahler32_mahler_conjecture_R3
