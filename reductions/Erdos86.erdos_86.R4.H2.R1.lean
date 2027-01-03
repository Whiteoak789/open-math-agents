import OMAReductions.R_Erdos86_erdos_86_R4
import Mathlib

/-!
Splits the hypercube 4-cycle density bound in `OMA.R_Erdos86_erdos_86_R4.H2` at the
edge-density threshold `ε = 1 / 4`:
- `H1`: high-density regime `1 / 4 ≤ ε` (edge density at least `3 / 4`, above the 4-cycle face threshold).
- `H2`: remaining low-excess regime `0 < ε < 1 / 4`.
-/

namespace OMA.R_Erdos86_erdos_86_R4_H2_R1

open Filter SimpleGraph Finset
open scoped Classical

/-- High-density regime `1 / 4 ≤ ε` (edge density at least `3 / 4` of the hypercube). -/
def H1 : Prop :=
  ∀ ε : ℝ, (1 : ℝ) / 4 ≤ ε → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let flip (v : Fin n → Bool) (i : Fin n) := Function.update v i (!v i)
      let T : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ (H.Adj v (flip v i) ↔ ¬ H.Adj (flip v j) (flip (flip v j) i)) then 1 else 0
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (∑ v : Fin n → Bool, H.degree v ^ 2) ≤ 2 * H.edgeSet.ncard + T →
      cycleGraph 4 ⊑ H

/-- Remaining low-excess regime `0 < ε < 1 / 4`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 4 → ∀ᶠ n : ℕ in atTop,
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let flip (v : Fin n → Bool) (i : Fin n) := Function.update v i (!v i)
      let T : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ (H.Adj v (flip v i) ↔ ¬ H.Adj (flip v j) (flip (flip v j) i)) then 1 else 0
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (∑ v : Fin n → Bool, H.degree v ^ 2) ≤ 2 * H.edgeSet.ncard + T →
      cycleGraph 4 ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R4.H2 := by
  intro hhi hlo ε hε
  by_cases h : (1 : ℝ) / 4 ≤ ε
  · exact hhi ε h
  · exact hlo ε hε (lt_of_not_ge h)

end OMA.R_Erdos86_erdos_86_R4_H2_R1
