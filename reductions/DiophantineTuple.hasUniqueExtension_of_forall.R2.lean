import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib

-- Reduction DiophantineTuple.hasUniqueExtension_of_forall.R2 of DiophantineTuple.hasUniqueExtension_of_forall
-- Credit: @Zauberio

/-!
# Ordered-Triple `S₃`-Symmetry Reduction (`0 < a < b < c`) for Unique Diophantine Extension
-/

namespace OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R2

open DiophantineTuple

/-- Unique extension conjecture restricted to strictly ordered positive triples `0 < a < b < c`. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c →
    IsIntegralDiophantineTuple {a, b, c} → HasUniqueExtension a b c

/-- `S₃`-symmetry reduction: any 3-element Diophantine triple sorts to `0 < a' < b' < c'` preserving `HasUniqueExtension`. -/
def H2 : Prop :=
  ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 → IsIntegralDiophantineTuple {a, b, c} →
    ∃ a' b' c' : ℕ, 0 < a' ∧ a' < b' ∧ b' < c' ∧
      IsIntegralDiophantineTuple {a', b', c'} ∧
      (HasUniqueExtension a' b' c' → HasUniqueExtension a b c)

theorem main : H1 → H2 → type_of% @DiophantineTuple.hasUniqueExtension_of_forall := by
  intro h1 h2 a b c hcard hdt
  obtain ⟨a', b', c', h0, hab, hbc, hdt', hback⟩ := h2 a b c hcard hdt
  exact hback (h1 a' b' c' h0 hab hbc hdt')

end OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R2
