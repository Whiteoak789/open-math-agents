import OMAReductions.R_oeis_a330026_c2_R1

-- Reduction oeis-a330026-c2.R1.H2.R1 of step oeis-a330026-c2.R1.H2
-- Splits odd n >= 2 into the base case n = 3 (pr 3 = 5, pr 4 = 7, a 3 = 1) and odd n >= 5.

namespace OMA.R_oeis_a330026_c2_R1_H2_R1

open OMA.S_oeis_a330026_c2

/-- Base case n = 3. -/
def H1 : Prop :=
  pr 3 + 2 ≤ pr 4 ∧ pr 4 ≤ pr 3 + 2 * a 3

/-- Odd n >= 5. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 ≠ 0 → 5 ≤ n → pr n + 2 ≤ pr (n + 1) ∧ pr (n + 1) ≤ pr n + 2 * a n

theorem main : H1 → H2 → OMA.R_oeis_a330026_c2_R1.H2 := by
  intro h1 h2 n hodd h2le
  by_cases hn : n = 3
  · subst hn; exact h1
  · exact h2 n hodd (by omega)

end OMA.R_oeis_a330026_c2_R1_H2_R1
