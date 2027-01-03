import OMAReductions.R_Erdos400_erdos_400_parts_ii_R2

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_ii_R2.H2 := by
  intro k c ε x hx
  have hle : ((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε * Real.log x)).card ≤ (Finset.Icc 1 x).card :=
    Finset.card_filter_le _ _
  rw [Nat.card_Icc] at hle
  have hle' : ((Finset.Icc 1 x).filter (fun n ↦
      |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε * Real.log x)).card ≤ x := by omega
  rw [div_le_one (by exact_mod_cast (by omega : 0 < x))]
  exact_mod_cast hle'
