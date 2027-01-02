import OMAStatements.S_mo_247441_c2

open OMA.S_mo_247441_c2

theorem OMA.solution : type_of% @OMA.S_mo_247441_c2.main := by
  classical
  intro K _ r s m
  have proportional (hm : m ≠ 0) :
      s ∈ K ∙ m ↔ ∀ i j, s i * m j = s j * m i := by
    constructor
    · intro hs i j
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs
      rw [← ha]
      change (a * m i) * m j = (a * m j) * m i
      ring
    · intro h
      have hex : ∃ j, m j ≠ 0 := by
        by_contra hn
        push_neg at hn
        exact hm (funext hn)
      obtain ⟨j, hj⟩ := hex
      apply Submodule.mem_span_singleton.mpr
      refine ⟨s j / m j, ?_⟩
      ext i
      change (s j / m j) * m i = s i
      rw [div_mul_eq_mul_div, div_eq_iff hj, mul_comm (s j)]
      exact (mul_comm _ _).trans (h i j).symm
  refine ⟨?_, proportional⟩
  by_cases hm : m = 0
  · subst m
    have he : Submodule.span K ({s, (0 : Fin r → K)} : Set (Fin r → K)) =
        K ∙ s := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact Submodule.subset_span (by simp)
        · exact Submodule.zero_mem _
      · exact Submodule.span_mono (by simp)
    rw [he]
    constructor
    · intro _
      simp
    · intro _
      by_cases hs : s = 0
      · rw [hs, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le _
      · rw [finrank_span_singleton hs]
  · let P := Submodule.span K ({s, m} : Set (Fin r → K))
    have hmP : m ∈ P := Submodule.subset_span (by simp)
    have hle : K ∙ m ≤ P := Submodule.span_le.mpr (by simpa)
    have hf : Module.finrank K (K ∙ m) = 1 := finrank_span_singleton hm
    constructor
    · intro h
      have he : K ∙ m = P := by
        apply Submodule.eq_of_le_of_finrank_le hle
        simpa only [hf] using h
      exact (proportional hm).mp (he ▸ Submodule.subset_span (by
        show s ∈ ({s, m} : Set (Fin r → K))
        simp))
    · intro h
      have hs := (proportional hm).mpr h
      have he : P = K ∙ m := by
        apply le_antisymm _ hle
        apply Submodule.span_le.mpr
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hs
        · exact Submodule.subset_span (by simp)
      change Module.finrank K P ≤ 1
      rw [he, hf]
