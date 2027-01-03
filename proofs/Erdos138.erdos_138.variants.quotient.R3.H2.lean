import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R3

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_quotient_R3.H2 := by
  intro q
  refine ⟨Nat.ceil q, ?_⟩
  have h1 : q ≤ (Nat.ceil q : ℚ) := Nat.le_ceil q
  have h2 : (Nat.ceil q : ℕ) ≤ 2 ^ (Nat.ceil q) := Nat.le_of_lt Nat.lt_two_pow_self
  have h3 : (Nat.ceil q : ℚ) ≤ (2 ^ (Nat.ceil q) : ℚ) := by exact_mod_cast h2
  exact le_trans h1 h3
