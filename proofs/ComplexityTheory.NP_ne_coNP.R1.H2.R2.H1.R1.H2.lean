import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1_H2_R2_H1_R1.H2 := by
  intro c k
  refine ⟨2 * c + k + 1, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ (2 * c + k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have h2 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
  have h3 : (n + 1) ^ k ≤ (n + 1) ^ (2 * c + k + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have h4 : n ^ k ≤ (n + 1) ^ (2 * c + k + 1) := le_trans h2 h3
  calc c * n ^ k + c
      ≤ c * (n + 1) ^ (2 * c + k + 1) + c * (n + 1) ^ (2 * c + k + 1) :=
        add_le_add (Nat.mul_le_mul_left c h4) (Nat.le_mul_of_pos_right c h1)
    _ = (2 * c) * (n + 1) ^ (2 * c + k + 1) := by ring
    _ ≤ (2 * c + k + 1) * (n + 1) ^ (2 * c + k + 1) := Nat.mul_le_mul_right _ (by omega)
