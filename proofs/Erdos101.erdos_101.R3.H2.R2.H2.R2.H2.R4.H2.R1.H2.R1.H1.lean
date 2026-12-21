import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R4.H2.R1.H2.R1
-- Credit: @Whiteoak789
-- H1 := ∀ (B : Finset ℝ²) (R : Finset (AffineSubspace ℝ ℝ²))     (ok : AffineSubspace ℝ ℝ² → Finset ℝ² → Prop),     (∀ L ∈ R, ∃ P Q : Finset ℝ², P ⊆ B ∧ Q ⊆ B ∧ Disjoint P Q ∧       (P ∪ Q).card ≤ 16 ∧ ∀ A ⊆ B, P ⊆ A → Q ⊆ B \ A → ok L A) →     ∃ A ⊆ B, ∃ F ⊆ R, R.card ≤ 2^16 * F.card ∧ ∀ L ∈ F, ok L A

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R1_H2_R1.cut_verified
