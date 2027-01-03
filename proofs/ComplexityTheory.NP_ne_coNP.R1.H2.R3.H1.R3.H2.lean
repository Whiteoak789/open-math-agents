import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R3.H2 := by
  intro s
  refine ⟨∑ i ∈ s.support, s.coeff i, s.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc ∑ i ∈ s.support, s.coeff i * (n + 1) ^ i
      ≤ ∑ i ∈ s.support, s.coeff i * (n + 1) ^ s.natDegree := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
    _ = (∑ i ∈ s.support, s.coeff i) * (n + 1) ^ s.natDegree := (Finset.sum_mul _ _ _).symm
