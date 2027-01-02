import OMAReductions.R_Singmaster_singmaster_R3

/-! Reflection of the upper half of Pascal's triangle into the lower half. -/

-- Target: Singmaster.singmaster.R3.H2
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/441705
-- Credit: @Zauberio, Formal Conjectures Authors, Gemini Neon (student proof).

theorem OMA.solution : OMA.R_Singmaster_singmaster_R3.H2 := by
  intro M t _ht hH_fin hH_card
  set H : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = t}
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 - p.2)
  have hsub : Singmaster.solutions t ⊆ H ∪ f '' H := by
    rintro ⟨n, k⟩ ⟨hk1, hkn, hchoose⟩
    by_cases h2k : 2 * k ≤ n
    · exact Or.inl ⟨hk1, h2k, hchoose⟩
    · refine Or.inr ⟨(n, n - k), ?_, ?_⟩
      · refine ⟨by omega, by omega, ?_⟩
        rw [Nat.choose_symm (le_of_lt hkn)]
        exact hchoose
      · exact Prod.ext rfl (by dsimp [f]; omega)
  have hU_fin : (H ∪ f '' H).Finite := hH_fin.union (hH_fin.image f)
  refine ⟨hU_fin.subset hsub, ?_⟩
  have h1 : (Singmaster.solutions t).ncard ≤ (H ∪ f '' H).ncard :=
    Set.ncard_le_ncard hsub hU_fin
  have h2 : (H ∪ f '' H).ncard ≤ H.ncard + (f '' H).ncard :=
    Set.ncard_union_le H (f '' H)
  have h3 : (f '' H).ncard ≤ H.ncard :=
    Set.ncard_image_le hH_fin
  omega
