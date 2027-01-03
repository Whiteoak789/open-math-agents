import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R1

theorem OMA.solution : OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R3_H1_R1.H2 := by
  refine ⟨?_, ?_⟩
  · intro x q hq
    haveI : NeZero q := ⟨by omega⟩
    unfold ElliottHalberstamConjecture.E
    exact le_ciSup_of_le (Set.toFinite _).bddAbove (1 : (ZMod q)ˣ) (abs_nonneg _)
  · intro θ hθ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ)
    refine ⟨m, ?_⟩
    have hle : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
