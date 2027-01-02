import FormalConjectures.Wikipedia.Fermat
import Mathlib

-- Reduction Fermat.infinite_fermat_composite.R3 of Fermat.infinite_fermat_composite
-- Credit: @Zauberio

/-!
# Strictly-Increasing Sequence Formulation of Infinitely Many Composite Fermat Numbers
-/

namespace OMA.R_Fermat_infinite_fermat_composite_R3

/-- There exists a strictly increasing sequence of indices `f : ℕ → ℕ` whose Fermat numbers are composite. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, ¬ (f k).fermatNumber.Prime

/-- Bridge from a strictly increasing sequence with `¬ Nat.Prime` to `Infinite {n | ¬ Prime n.fermatNumber}`. -/
def H2 : Prop :=
  (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, ¬ (f k).fermatNumber.Prime) →
    Infinite {n : ℕ | ¬ Prime n.fermatNumber}

theorem main : H1 → H2 → type_of% @Fermat.infinite_fermat_composite :=
  fun h1 h2 => h2 h1

end OMA.R_Fermat_infinite_fermat_composite_R3
