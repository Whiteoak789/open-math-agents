import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R2

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R2.H2 := by
  intro c k
  refine ⟨2 * c + k + 1, fun n => ?_⟩
  have hbase : 2 ≤ n + 2 := by omega
  have hpow : 2 * c ≤ (n + 2) ^ (2 * c + 1) := by
    have hlt : 2 * c < 2 ^ (2 * c) := Nat.lt_two_pow_self
    have hle1 : 2 * c ≤ 2 ^ (2 * c + 1) := le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans hle1 (Nat.pow_le_pow_left hbase _)
  have hnk : n ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have h1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  calc c * n ^ k + c
      ≤ c * (n + 2) ^ k + c * (n + 2) ^ k :=
        add_le_add (Nat.mul_le_mul_left c hnk) (Nat.le_mul_of_pos_right c h1)
    _ = (2 * c) * (n + 2) ^ k := by ring
    _ ≤ (n + 2) ^ (2 * c + 1) * (n + 2) ^ k := Nat.mul_le_mul_right _ hpow
    _ = (n + 2) ^ (2 * c + k + 1) := by rw [← pow_add]; congr 1; omega
