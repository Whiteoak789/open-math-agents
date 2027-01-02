import OMAReductions.R_oeis_a281659_R1_H2_R1_H1_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_oeis_a281659_R1_H2_R1_H1_R1.H1 := by
  intro n _ _ _ _ hn
  subst n
  unfold OMA.S_oeis_a281659.a
  refine (Set.ncard_pos ?_).2 ⟨(1, 1, 1, 0), ⟨7, by decide⟩, by decide⟩
  apply (Set.finite_Iic ((3, 3, 3, 3) : ℕ × ℕ × ℕ × ℕ)).subset
  rintro ⟨x, y, z, w⟩ ⟨_, h⟩
  change x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 3 at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> nlinarith
