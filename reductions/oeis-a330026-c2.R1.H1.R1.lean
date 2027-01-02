import OMAReductions.R_oeis_a330026_c2_R1

-- Reduction oeis-a330026-c2.R1.H1.R1 of step oeis-a330026-c2.R1.H1
-- Splits even n >= 2 into the base case n = 2 and even n >= 4.

namespace OMA.R_oeis_a330026_c2_R1_H1_R1

open OMA.S_oeis_a330026_c2

/-- Base case n = 2 (pr 2 = 3, pr 3 = 5, a 2 = 1). -/
def H1 : Prop :=
  pr 2 + 2 ≤ pr 3 ∧ pr 3 ≤ pr 2 + 2 * a 2

/-- Even n >= 4. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 4 ≤ n → pr n + 2 ≤ pr (n + 1) ∧ pr (n + 1) ≤ pr n + 2 * a n

theorem main : H1 → H2 → OMA.R_oeis_a330026_c2_R1.H1 := by
  intro h1 h2 n heven h2le
  by_cases hn : n = 2
  · subst hn; exact h1
  · exact h2 n heven (by omega)

end OMA.R_oeis_a330026_c2_R1_H1_R1
