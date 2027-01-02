import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R1.H1
-- Credit: @Zauberio

/-!
# Bit-Complemented Plain Ternary SIS Kernel (`< 1 / (n + 1)^k`)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1_H1_R3

open Turing Finset
open scoped BigOperators

/-- Bit-complemented plain ternary SIS kernel hardness (`< 1 / (n + 1)^k`). -/
def H1 : Prop :=
  let colVal := fun (d : ℕ) (a : List Bool) (i : ℕ) =>
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (fv : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc id fv) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r : Fin (coins.eval n) → Bool,
      let d := n.sqrt / 2
      let out := fun x : Fin n → Bool => (fv (n, List.ofFn x, List.ofFn r)).map (!·)
      ((@Finset.filter (Fin n → Bool) (fun x =>
        let a := (List.ofFn x).drop (2*d)
        let m := (out x).take (2*d)
        let p := ((out x).drop n).take (2*d)
        (out x).length = 2*n ∧
        (∀ i : Fin (2*d), p[i.val]?.getD false = true → m[i.val]?.getD false = true) ∧
        (∃ i : Fin (2*d), m[i.val]?.getD false = true) ∧
        (∑ i ∈ range (2*d),
          (if m[i]?.getD false then
            if p[i]?.getD false then (colVal d a i : ZMod (2^d)) else -(colVal d a i : ZMod (2^d))
           else 0)) = 0)
        (fun _ => Classical.propDecidable _) univ).card : ℚ) / (2 : ℚ)^n < 1 / ((n : ℚ) + 1)^k

/-- Bitwise-complement output closure for `TM2ComputableInPolyTime` bitstring functions. -/
def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ fp : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime enc id fp) →
    Nonempty (TM2ComputableInPolyTime enc id (fun p => (fp p).map (!·)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1.H1 := by
  intro hComp hNeg fv coins hfv k
  obtain ⟨N, hN⟩ := hComp (fun p => (fv p).map (!·)) coins (hNeg fv hfv) k
  refine ⟨max N 1, fun n hn r => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hinv : ∀ l : List Bool, (l.map (!·)).map (!·) = l := by
    intro l; induction l with | nil => rfl | cons b t ih => cases b <;> simp [ih]
  have hmono : 1 / ((n : ℚ) + 1) ^ k ≤ 1 / (n : ℚ) ^ k := by
    have hq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
    exact one_div_le_one_div_of_le (pow_pos hq k) (pow_le_pow_left₀ (le_of_lt hq) (by linarith) k)
  refine lt_of_lt_of_le ?_ hmono
  simpa only [hinv] using hN n (le_trans (le_max_left _ _) hn) r

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1_H1_R3
