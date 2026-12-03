import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.H2.R2
-- Credit: @Whiteoak789
-- H1 := let modulus (N p : ℕ) := p^(Nat.log p (2*N))   let forbidden (N p n : ℕ) : Prop := n%p<18 ∧     ∀ a∈Icc 2 (Nat.log p (2*N)), 2*(n%p^a)<p^a   let bases (N h : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ 34<p ∧ N<p^h   let residues (N p : ℕ) := @Finset.filter ℕ (forbidden N p) (fun _ => Classical.propDecidable _) (range (modulus N p))   ∀ h C : ℕ, ∃ B : ℕ, ∀ N ≥ B,       C*(∑ p∈bases N h,(residues N p).card)≤N

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2.H1  :=
  OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R2.endpoint_errors

