import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R3.H2 := by
  intro c k n
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h2 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
  calc c * n ^ k + c
      ≤ c * (n + 1) ^ k + c * (n + 1) ^ k :=
        add_le_add (Nat.mul_le_mul_left c h2) (Nat.le_mul_of_pos_right c h1)
    _ = (2 * c) * (n + 1) ^ k := by ring
