import OMAReductions.R_Erdos400_erdos_400_parts_ii_R3

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_ii_R3.H2 := by
  intro k c ε₁ ε₂ x hx hε
  have hpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  constructor
  · apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
    have hsub : ((Finset.Icc 1 x).filter (fun n ↦
          |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε₁ * Real.log x)) ⊆
        ((Finset.Icc 1 x).filter (fun n ↦
          |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε₂ * Real.log x)) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, le_trans hn.2 (mul_le_mul_of_nonneg_right hε hlog)⟩
    exact_mod_cast Finset.card_le_card hsub
  · have hle : ((Finset.Icc 1 x).filter (fun n ↦
        |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε₂ * Real.log x)).card ≤ (Finset.Icc 1 x).card :=
      Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle
    have hle' : ((Finset.Icc 1 x).filter (fun n ↦
        |(Erdos400.g k n : ℝ) - c * Real.log x| ≤ ε₂ * Real.log x)).card ≤ x := by omega
    rw [div_le_one hpos]
    exact_mod_cast hle'
