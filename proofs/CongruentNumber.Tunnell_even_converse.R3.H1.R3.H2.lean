import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R3_H1_R3

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R3_H1_R3.H2 := by
  intro n hsqf ⟨m, hm⟩
  have h2m : n = 2 * m := by omega
  refine ⟨m, h2m, ?_, ?_⟩
  · exact hsqf.squarefree_of_dvd ⟨2, by omega⟩
  · by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    obtain ⟨k, hk⟩ := hnot
    have h4 : 2 * 2 ∣ n := ⟨k, by omega⟩
    have hu : IsUnit (2 : ℕ) := hsqf 2 h4
    simp at hu
