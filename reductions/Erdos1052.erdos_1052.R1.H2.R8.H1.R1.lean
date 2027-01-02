import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R8
import Mathlib

/-!
Splits the sole-nonsimple-odd-prime 2-adic valuation bound in
`OMA.R_Erdos1052_erdos_1052_R1_H2_R8.H1` by whether the sole nonsimple odd prime is small
(`3` or `5`) or at least `7`:
- `H1`: `3 ^ 2 ∣ n ∨ 5 ^ 2 ∣ n` (covers all known unitary perfect numbers `90` and Wall's example).
- `H2`: `¬ (3 ^ 2 ∣ n ∨ 5 ^ 2 ∣ n)` (sole nonsimple odd prime `p ≥ 7`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R8_H1_R1

/-- Sole nonsimple odd prime is `3` or `5`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).card = 1 →
    (3 ^ 2 ∣ n ∨ 5 ^ 2 ∣ n) →
    padicValNat 2 n ≤ A

/-- Sole nonsimple odd prime is at least `7`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ n)).card = 1 →
    ¬ (3 ^ 2 ∣ n ∨ 5 ^ 2 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R8.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn hc => ?_⟩
  by_cases h35 : 3 ^ 2 ∣ n ∨ 5 ^ 2 ∣ n
  · exact le_max_of_le_left (h1 n hn hc h35)
  · exact le_max_of_le_right (h2 n hn hc h35)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R8_H1_R1
