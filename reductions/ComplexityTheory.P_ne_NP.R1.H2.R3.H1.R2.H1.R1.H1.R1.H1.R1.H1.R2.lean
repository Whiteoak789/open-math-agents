import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Extended-Advice (`r.length ≤ 4 * m + 4`) Tightened Quadratic Plain OWP
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2

open ComplexityTheory Finset

/-- Plain OWP secure against advice of length `≤ 4 * m + 4` with bound `< 1 / (8 * (2*m+1)^2)`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    IsPolyTime g ∧ Function.Injective g ∧ (∀ x, (g x).length = x.length) ∧
    ∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
      ∃ m : ℕ, 0 < m ∧ ∀ r v : List Bool,
        r.length ≤ 4 * m + 4 →
        v.length = (Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1) * m →
        ((univ.filter fun x : Fin m → Bool =>
          Inv ((g (List.ofFn x), r), v) = List.ofFn x).card : ℚ) / 2 ^ m <
            1 / (8 * (2 * (m : ℚ) + 1) ^ 2)

/-- Inverse-denominator monotonicity `1 / (8 * (2*m+1)^2) ≤ 1 / (4 * (2*m+1)^2)`. -/
def H2 : Prop :=
  ∀ m : ℕ, (1 : ℚ) / (8 * (2 * (m : ℚ) + 1) ^ 2) ≤ 1 / (4 * (2 * (m : ℚ) + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨g, hg, hinj, hlen, hsec⟩ hMono
  refine ⟨g, hg, hinj, hlen, fun Inv hInv => ?_⟩
  obtain ⟨m, hm, hb⟩ := hsec Inv hInv
  exact ⟨m, hm, fun r v hr hv => lt_of_lt_of_le (hb r v (by omega) hv) (hMono m)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2
