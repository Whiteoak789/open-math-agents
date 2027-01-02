import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R2.H1.R3.H1.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R2.H1.R3.H1
-- Credit: @Zauberio

/-!
# Sub-Exponential `2^(-d/2)` Bit-Complemented Disjoint Subset-Sum SIS
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R3_H1_R2

open Turing Finset
open scoped BigOperators

/-- Sub-exponential bit-complemented disjoint modular subset-sum SIS collision resistance. -/
def H1 : Prop :=
  let score := fun (d : ℕ) (a mask : List Bool) =>
    ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fp : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun x : Fin n → Bool => (fp (n, List.ofFn x, List.ofFn r)).map (!·)
      ((@Finset.filter (Fin n → Bool) (fun x =>
        let a := (List.ofFn x).drop (2*d)
        let u := (out x).take (2*d)
        let v := ((out x).drop n).take (2*d)
        (out x).length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d ∧
        (∀ i : Fin (2*d), !(u[i.val]?.getD false && v[i.val]?.getD false)))
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / (2 : ℚ)^(d / 2)

/-- Asymptotic dominance `(n + 1)^k ≤ 2^((n.sqrt / 2) / 2)` for every polynomial degree `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((n : ℚ) + 1) ^ k ≤ (2 : ℚ) ^ ((n.sqrt / 2) / 2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R3.H1 := by
  intro hSub hDom fp coins hfp k
  obtain ⟨N₁, hN₁⟩ := hSub fp coins hfp
  obtain ⟨N₂, hN₂⟩ := hDom k
  refine ⟨max N₁ N₂, fun n hn r => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hmono : 1 / (2 : ℚ) ^ ((n.sqrt / 2) / 2) ≤ 1 / ((n : ℚ) + 1) ^ k :=
    one_div_le_one_div_of_le (by positivity) (hN₂ n hn2)
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    (lt_of_lt_of_le (hN₁ n hn1 r) hmono)
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R3_H1_R2
