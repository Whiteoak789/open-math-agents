import OMAReductions.R_erdos_634_R2
import Mathlib

/-!
Isolates the solved prime case `p = 11` (Beeson) from the remaining primes `p ≡ 11 (mod 12)`
with `p ≥ 23` in `OMA.R_erdos_634_R2.H2`.
-/

namespace OMA.R_erdos_634_R2_H2_R1

/-- Beeson's solved base case: no triangle can be cut into 11 congruent triangles. -/
def H1 : Prop :=
  ¬ OMA.S_erdos_634.HasCongruentTriangleCut 11

/-- Remaining primes `p ≡ 11 (mod 12)` with `p ≥ 23`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 11 → 23 ≤ p → ¬ OMA.S_erdos_634.HasCongruentTriangleCut p

theorem main : H1 → H2 → OMA.R_erdos_634_R2.H2 := by
  intro h11 h23 p hp hmod
  by_cases heq : p = 11
  · subst heq
    exact h11
  · exact h23 p hp hmod (by omega)

end OMA.R_erdos_634_R2_H2_R1
