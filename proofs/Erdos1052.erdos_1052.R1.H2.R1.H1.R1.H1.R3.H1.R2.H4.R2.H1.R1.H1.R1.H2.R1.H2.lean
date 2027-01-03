import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H4.R2.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H4.R2.H1.R1.H1.R1.H2.R1
-- Credit: @kkvirani
-- H2 := ∀ e : ℕ, 300 < e → e ≤ 300 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = e →     Odd e → (e = 5 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 19 ∨ 41 ≤ e) →     (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),       e % (2*d) ≠ d) → 4 ≤ padicValNat 2 n →     (n.primeFactors.filter (fun q => 3^e+1 < q ∧ ¬ q ∣ 2^(padicValNat 2 n)+1 ∧ ¬ 3 ∣ q+1)).card ≤ K

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2_H1_R1_H1_R1_H2_R1.H2
  intros
  first | omega | (exfalso; linarith) | (simp_all; done)
