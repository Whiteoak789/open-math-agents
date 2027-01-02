import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

-- Reduction DiophantineTuple.hasUniqueExtension_of_forall.R3 of DiophantineTuple.hasUniqueExtension_of_forall
-- Credit: @Zauberio

/-!
# Explicit Pairwise-Square Formulation Eliminating `Finset.card = 3`
-/

namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R3

open DiophantineTuple

/-- Unique extension conjecture stated directly on three distinct positive integers with pairwise squares `xy + 1`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ≠ b → b ≠ c → a ≠ c →
    IsSquare (a * b + 1) → IsSquare (a * c + 1) → IsSquare (b * c + 1) →
    HasUniqueExtension a b c

/-- Unpacking `({a, b, c} : Finset ℕ).card = 3` and `IsIntegralDiophantineTuple` into explicit positive distinctness and squares. -/
def H2 : Prop :=
  ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 → IsIntegralDiophantineTuple {a, b, c} →
    0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      IsSquare (a * b + 1) ∧ IsSquare (a * c + 1) ∧ IsSquare (b * c + 1)

theorem main : H1 → H2 → type_of% @DiophantineTuple.hasUniqueExtension_of_forall := by
  intro h1 h2 a b c hcard hdt
  obtain ⟨ha, hb, hc, hab, hbc, hac, hs1, hs2, hs3⟩ := h2 a b c hcard hdt
  exact h1 a b c ha hb hc hab hbc hac hs1 hs2 hs3

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R3
