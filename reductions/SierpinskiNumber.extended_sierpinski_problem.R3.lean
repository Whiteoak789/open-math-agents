import FormalConjectures.Wikipedia.SierpinskiNumber
import Mathlib

-- Reduction SierpinskiNumber.extended_sierpinski_problem.R3 of SierpinskiNumber.extended_sierpinski_problem
-- Credit: @Zauberio

/-!
# Gap Characterization (`k = 78557 ∨ 271129 ≤ k`) for the Extended Sierpiński Problem
-/

namespace OMA.R_SierpinskiNumber_extended_sierpinski_problem_R3

open SierpinskiNumber

/-- `271129` is Sierpiński and no Sierpiński number other than `78557` is smaller than `271129`. -/
def H1 : Prop :=
  Nat.IsSierpinskiNumber 271129 ∧
    ∀ k : ℕ, k.IsSierpinskiNumber → k = 78557 ∨ 271129 ≤ k

/-- Selfridge's theorem `Nat.IsSierpinskiNumber 78557` and `78557 < 271129`. -/
def H2 : Prop :=
  Nat.IsSierpinskiNumber 78557 ∧ 78557 < 271129

theorem main : H1 → H2 → type_of% @SierpinskiNumber.extended_sierpinski_problem := by
  rintro ⟨h271, hgap⟩ ⟨h78, hlt⟩
  refine ⟨⟨h271, ⟨78557, h78, hlt⟩⟩, ?_⟩
  rintro k ⟨hk, k', hk', hkk'⟩
  rcases hgap k hk with rfl | hge
  · rcases hgap k' hk' with h1 | h2 <;> omega
  · exact hge

end OMA.R_SierpinskiNumber_extended_sierpinski_problem_R3
