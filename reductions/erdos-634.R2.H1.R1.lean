import OMAReductions.R_erdos_634_R2
import Mathlib

/-!
Isolates the solved prime case `p = 7` (Beeson) from the remaining primes `p ≡ 7 (mod 12)`
with `p ≥ 19` in `OMA.R_erdos_634_R2.H1`.
-/

namespace OMA.R_erdos_634_R2_H1_R1

/-- Beeson's solved base case: no triangle can be cut into 7 congruent triangles. -/
def H1 : Prop :=
  ¬ OMA.S_erdos_634.HasCongruentTriangleCut 7

/-- Remaining primes `p ≡ 7 (mod 12)` with `p ≥ 19`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 7 → 19 ≤ p → ¬ OMA.S_erdos_634.HasCongruentTriangleCut p

theorem main : H1 → H2 → OMA.R_erdos_634_R2.H1 := by
  intro h7 h19 p hp hmod
  by_cases heq : p = 7
  · subst heq
    exact h7
  · exact h19 p hp hmod (by omega)

end OMA.R_erdos_634_R2_H1_R1
