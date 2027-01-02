import OMAReductions.R_oeis_a141781_R1_H2_R1_H1_R1

-- Step oeis-a141781.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a141781.R1.H2.R1.H1.R1
-- Credit: @PythonProgrammer77
-- H3 := ∀ a q : ℕ, 0 < q →     ((Icc 1 (a/(2*q))).filter fun t => (2*q*t-1).Prime).card ≤     ((range a).filter fun i => q ∣ 1 + Nat.nth Nat.Prime i).card

theorem OMA.solution : OMA.R_oeis_a141781_R1_H2_R1_H1_R1.H3 := by
  intro a q hq
  have pos : 0 < 2*q := by omega
  have restore (t : ℕ) (ht : 1 ≤ t) : 1 + (2*q*t - 1) = 2*q*t := by
    have : 0 < 2*q*t := Nat.mul_pos pos ht
    omega
  apply Finset.card_le_card_of_injOn (fun t => Nat.count Nat.Prime (2*q*t-1))
  · intro t ht
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp ht
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp ht
    have bound := (Nat.le_div_iff_mul_le pos).mp hi
    rw [Nat.mul_comm t] at bound
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have := restore t lo
      exact lt_of_le_of_lt (Nat.count_le Nat.Prime) (by omega)
    · rw [Nat.nth_count hp, restore t lo]
      exact dvd_mul_of_dvd_left (dvd_mul_left q 2) t
  · intro t ht u hu e
    obtain ⟨ht, pt⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, pu⟩ := Finset.mem_filter.mp hu
    have same := congrArg (Nat.nth Nat.Prime) e
    dsimp only at same
    rw [Nat.nth_count pt, Nat.nth_count pu] at same
    apply Nat.eq_of_mul_eq_mul_left pos
    exact (restore t (Finset.mem_Icc.mp ht).1).symm.trans
      ((congrArg (1 + ·) same).trans (restore u (Finset.mem_Icc.mp hu).1))
