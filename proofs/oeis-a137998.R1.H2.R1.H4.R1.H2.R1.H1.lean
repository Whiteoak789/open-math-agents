import OMAReductions.R_oeis_a137998_R1_H2_R1_H4_R1_H2_R1

-- Credit: @vavo

private theorem digitCheck : ∀ i : Fin 302, ∃ j : Fin 13,
    let d := (16 ^ (303 + i.val) / 10 ^ j.val) % 10
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a137998_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  let i : Fin 302 := ⟨n - 303, by omega⟩
  obtain ⟨j, hj⟩ := digitCheck i
  have hn : 303 + i.val = n := by dsimp [i]; omega
  rw [hn] at hj
  exact ⟨j.val, hj⟩
