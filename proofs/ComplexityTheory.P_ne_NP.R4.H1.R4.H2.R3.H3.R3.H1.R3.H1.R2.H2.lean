import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R3.H1.R3.H1.R2.H2
-- Credit: @Zauberio

/-! Asymptotic dominance of `2^((n.sqrt / 2) / 2)` over polynomial bounds. -/

namespace Proof_R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2

private lemma sq_le_two_pow (q : ℕ) (hq : 4 ≤ q) : q ^ 2 ≤ 2 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h4 : q < 4
    · interval_cases q <;> omega
    · have hq4 : 4 ≤ q := by omega
      have hih := ih hq4
      have hsq : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      have hlin : 2 * q + 1 ≤ q ^ 2 := by nlinarith
      rw [hsq, pow_succ 2 q]
      linarith

private lemma two_mul_pow_le_two_pow_sqrt_div4 (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, 2 * n ^ k ≤ 2 ^ ((n.sqrt / 2) / 2) := by
  let s := 2 * k + 2
  let Q := max (16 * s) 4
  let M := s * Q
  refine ⟨(4 * M + 4) ^ 2, fun n hn => ?_⟩
  have hsqrt_ge : 4 * M + 4 ≤ n.sqrt := Nat.le_sqrt.mpr (by rwa [← pow_two])
  have hdiv : (n.sqrt / 2) / 2 = n.sqrt / 4 := Nat.div_div_eq_div_mul n.sqrt 2 2
  rw [hdiv]
  set m := n.sqrt / 4
  have hm_ge : M ≤ m := by omega
  set q := m / s
  have hq_ge : Q ≤ q := by
    have h1 : Q * s ≤ m := by dsimp only [M] at hm_ge; linarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hq4 : 4 ≤ q := le_trans (le_max_right _ _) hq_ge
  have hq16 : 16 * s ≤ q := le_trans (le_max_left _ _) hq_ge
  have hm_lt : m < s * (q + 1) := by
    have hmod : s * q + m % s = m := Nat.div_add_mod m s
    have hlt := Nat.mod_lt m (by omega : 0 < s)
    nlinarith
  have hnsqrt_lt : n.sqrt + 1 ≤ 4 * m + 4 := by omega
  have hn_lt : n ≤ (4 * m + 4) ^ 2 := by
    have hlt : n < (n.sqrt + 1) ^ 2 := by rw [pow_two]; exact Nat.lt_succ_sqrt n
    have h1 : (n.sqrt + 1) ^ 2 ≤ (4 * m + 4) ^ 2 := Nat.pow_le_pow_left hnsqrt_lt 2
    omega
  have hlin : 4 * m + 4 ≤ q ^ 2 := by
    have hm1 : m + 1 ≤ s * (q + 1) := hm_lt
    have h1 : 4 * m + 4 ≤ 4 * (s * (q + 1)) := by omega
    have h2 : 4 * (s * (q + 1)) ≤ 8 * (s * q) := by nlinarith
    have h3 : 8 * (s * q) ≤ q ^ 2 := by nlinarith
    omega
  have hqsq : q ^ 2 ≤ 2 ^ q := sq_le_two_pow q hq4
  have hn_le : n ≤ 2 ^ (2 * q) := by
    calc n ≤ (4 * m + 4) ^ 2 := hn_lt
      _ ≤ (q ^ 2) ^ 2 := Nat.pow_le_pow_left hlin 2
      _ ≤ (2 ^ q) ^ 2 := Nat.pow_le_pow_left hqsq 2
      _ = 2 ^ (2 * q) := by rw [← pow_mul, mul_comm]
  have hnk : n ^ k ≤ 2 ^ (2 * k * q) := by
    calc n ^ k ≤ (2 ^ (2 * q)) ^ k := Nat.pow_le_pow_left hn_le k
      _ = 2 ^ (2 * k * q) := by rw [← pow_mul]; congr 1; ring
  have hexp : 2 * k * q + 1 ≤ m := by
    have hsq_le : s * q ≤ m := Nat.mul_div_le m s
    have h1 : 2 * k * q + 1 ≤ s * q := by dsimp only [s]; nlinarith
    omega
  calc 2 * n ^ k ≤ 2 * 2 ^ (2 * k * q) := Nat.mul_le_mul_left 2 hnk
    _ = 2 ^ (2 * k * q + 1) := by rw [pow_succ, mul_comm]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hexp

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2.H2 := by
  intro k
  obtain ⟨N, hN⟩ := two_mul_pow_le_two_pow_sqrt_div4 (k + 1)
  refine ⟨max N (max (2 ^ k) 1), fun n hn => ?_⟩
  have hn1 : N ≤ n := le_trans (le_max_left _ _) hn
  have hn_rhs : max (2 ^ k) 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pow : 2 ^ k ≤ n := le_trans (le_max_left _ _) hn_rhs
  have hn_pos : 1 ≤ n := le_trans (le_max_right _ _) hn_rhs
  have h1 : (n + 1) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
  have h2 : (2 * n) ^ k = 2 ^ k * n ^ k := Nat.mul_pow 2 n k
  have h3 : 2 ^ k * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ hn_pow
  have h4 : n * n ^ k = n ^ (k + 1) := by rw [pow_succ, mul_comm]
  have hnat : (n + 1) ^ k ≤ 2 ^ ((n.sqrt / 2) / 2) :=
    calc (n + 1) ^ k ≤ (2 * n) ^ k := h1
      _ = 2 ^ k * n ^ k := h2
      _ ≤ n * n ^ k := h3
      _ = n ^ (k + 1) := h4
      _ ≤ 2 * n ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 2 ^ ((n.sqrt / 2) / 2) := hN n hn1
  exact_mod_cast hnat

end Proof_R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2.H2 :=
  Proof_R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R3_H1_R3_H1_R2.h2_main
