import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H1.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @kkvirani
-- H2 := ∀ d k : ℕ, 300 < d → d ≤ 300 → Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →     d.primeFactors.card = 1 →     (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧       2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →     ∃ M : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,       (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →       (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →       ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k →       (T.filter (fun p => ∃ j : ℕ, p + 1 = 2 ^ j)).card ≤ M

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1_H1_R1_H2_R1.H2
  intros
  first | omega | (exfalso; linarith) | (simp_all; done)
