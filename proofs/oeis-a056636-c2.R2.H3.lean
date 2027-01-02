import OMAReductions.R_oeis_a056636_c2_R2

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a056636_c2_R2.H3 := by
  intro m hm s f hinj hf
  let g (n : ℕ) := if n.Prime then (0 : ℝ) else ArithmeticFunction.vonMangoldt n
  have hsub : s.image f ⊆ Finset.Ioc 0 m := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Ioc.mpr (hf p hp)
  have hpos : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  refine le_trans ?_ (Chebyshev.psi_sub_theta_le hpos)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  calc
    _ = ∑ n ∈ s.image f, g n := (Finset.sum_image hinj).symm
    _ ≤ ∑ n ∈ Finset.Ioc 0 m, g n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n _ _
      unfold g
      split
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : n.Prime <;> simp [g, h]
