import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2
import Mathlib

-- Step ComplexityTheory.NP_ne_coNP.R1.H2.R2.H2
-- Credit: @Zauberio

/-! Explicit polynomial upper bound `s.eval n ≤ c * n^k + c` over `ℕ`. -/

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2.H2 := by
  intro s
  refine ⟨∑ i ∈ s.support, s.coeff i, s.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  cases n with
  | zero =>
    have h0 : ∑ i ∈ s.support, s.coeff i * 0 ^ i ≤ ∑ i ∈ s.support, s.coeff i := by
      refine Finset.sum_le_sum fun i _ => ?_
      cases i <;> simp
    omega
  | succ m =>
    calc ∑ i ∈ s.support, s.coeff i * (m + 1) ^ i
        ≤ ∑ i ∈ s.support, s.coeff i * (m + 1) ^ s.natDegree := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          exact Nat.pow_le_pow_right (Nat.succ_pos m) (Polynomial.le_natDegree_of_mem_supp i hi)
      _ = (∑ i ∈ s.support, s.coeff i) * (m + 1) ^ s.natDegree := by rw [Finset.sum_mul]
      _ ≤ _ := Nat.le_add_right _ _
