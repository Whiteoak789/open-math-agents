import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1.R3.H1
-- Credit: @Zauberio

/-!
# Sub-Exponential `2^(-d/2)` Bit-Complemented High-Weight Dense-Matrix SIS
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2

open Turing Finset
open scoped BigOperators

/-- Sub-exponential bit-complemented high-weight dense-matrix SIS collision resistance. -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fp : ℕ × List Bool × List Bool → List Bool) (advice : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (advice.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun A : Fin (2*d*d) → Bool => (fp (n, List.ofFn A, List.ofFn r)).map (!·)
      ((@Finset.filter (Fin (2*d*d) → Bool) (fun A =>
        let u := (out A).take (2*d)
        let v := ((out A).drop (2*d)).take (2*d)
        (out A).length = 4*d ∧ u ≠ v ∧ score d (List.ofFn A) u % 2^d = score d (List.ofFn A) v % 2^d ∧
        d < 6 * (univ.filter fun i : Fin (2*d) => u[i.val]?.getD false ≠ v[i.val]?.getD false).card)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^(2*d*d) < 1 / (2 : ℚ)^(d / 2)

/-- Asymptotic dominance `(n + 1)^k ≤ 2^((n.sqrt / 2) / 2)` for every polynomial degree `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((n : ℚ) + 1) ^ k ≤ (2 : ℚ) ^ ((n.sqrt / 2) / 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3.H1 := by
  intro hSub hDom fp advice hfp k
  obtain ⟨N₁, hN₁⟩ := hSub fp advice hfp
  obtain ⟨N₂, hN₂⟩ := hDom k
  refine ⟨max N₁ N₂, fun n hn r => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hmono : 1 / (2 : ℚ) ^ ((n.sqrt / 2) / 2) ≤ 1 / ((n : ℚ) + 1) ^ k :=
    one_div_le_one_div_of_le (by positivity) (hN₂ n hn2)
  exact lt_of_lt_of_le (hN₁ n hn1 r) hmono

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2
