import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R3_H1_R2.H2 := by
  intro s
  let C := ∑ i ∈ s.support, s.coeff i
  refine ⟨C + s.natDegree + 1, fun n => ?_⟩
  have h1 : s.eval (n + 1) ≤ C * (n + 1) ^ s.natDegree := by
    rw [Polynomial.eval_eq_sum]
    calc ∑ i ∈ s.support, s.coeff i * (n + 1) ^ i
        ≤ ∑ i ∈ s.support, s.coeff i * (n + 1) ^ s.natDegree := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
      _ = C * (n + 1) ^ s.natDegree := (Finset.sum_mul _ _ _).symm
  have hC : C ≤ (n + 2) ^ (C + 1) := by
    have hlt : C < 2 ^ C := Nat.lt_two_pow_self
    exact le_trans (le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) _)
  have hdeg : (n + 1) ^ s.natDegree ≤ (n + 2) ^ s.natDegree :=
    Nat.pow_le_pow_left (by omega) _
  calc s.eval (n + 1)
      ≤ C * (n + 1) ^ s.natDegree := h1
    _ ≤ (n + 2) ^ (C + 1) * (n + 2) ^ s.natDegree := Nat.mul_le_mul hC hdeg
    _ = (n + 2) ^ (C + s.natDegree + 1) := by rw [← pow_add]; congr 1; omega
