import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# Super-Polynomial Plain OWP (`∀ k, < 1 / (2 * m + 1)^k`)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R3

open ComplexityTheory Finset

/-- Super-polynomial plain OWP: inversion probability `< 1 / (2 * m + 1)^k` for every `k : ℕ`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    IsPolyTime g ∧ Function.Injective g ∧ (∀ x, (g x).length = x.length) ∧
    ∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
      ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ r v : List Bool,
        r.length ≤ 2 * m + 2 →
        v.length = (Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1) * m →
        ((univ.filter fun x : Fin m → Bool =>
          Inv ((g (List.ofFn x), r), v) = List.ofFn x).card : ℚ) / 2 ^ m <
            1 / (2 * (m : ℚ) + 1) ^ k

/-- Polynomial degree dominance: `∃ k, ∀ m > 0, 1 / (2*m+1)^k ≤ 1 / (4 * (2*m+1)^2)`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ m : ℕ, 0 < m → (1 : ℚ) / (2 * (m : ℚ) + 1) ^ k ≤ 1 / (4 * (2 * (m : ℚ) + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨g, hg, hinj, hlen, hsec⟩ ⟨k, hk⟩
  refine ⟨g, hg, hinj, hlen, fun Inv hInv => ?_⟩
  obtain ⟨m, hm, hb⟩ := hsec Inv hInv k
  exact ⟨m, hm, fun r v hr hv => lt_of_lt_of_le (hb r v hr hv) (hk m hm)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R3
