import OMAStatements.S_mo_94599
open Set Bornology
open scoped ContDiff Laplacian

theorem OMA.solution : type_of% @OMA.S_mo_94599.main := by
  refine ⟨fun E _ _ _ Ω F G ⟨ho, _, hb⟩ u v ⟨_, _, hu, hv, hf, hp⟩ C hC => ?_, fun h => ?_⟩
  · have : ProperSpace E := FiniteDimensional.proper_real E
    let K := closure Ω ∩ v ⁻¹' Ici C
    have hK : IsCompact K := hb.isCompact_closure.of_isClosed_subset (hv.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
    have hsub : K ⊆ Ω := fun x ⟨h1, h2⟩ => by
      by_contra hx
      have := (hf x (by rw [frontier, ho.interior_eq]; exact ⟨h1, hx⟩)).2
      have : C ≤ v x := h2; linarith
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by by_contra hc; have hmem : x ∈ K := ⟨subset_closure hx, (not_le.1 hc).le⟩; rw [he] at hmem; exact hmem⟩
    · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne (hu.mono inter_subset_left)
      exact ⟨u x0, (hp x0 (hsub hx0)).1, fun x hx hlt => by
        by_contra hc; have : u x0 ≤ u x := hmin ⟨subset_closure hx, (not_le.1 hc).le⟩; linarith⟩
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun _ _ => by ext i; exact i.elim0⟩
    obtain ⟨C, ε, hC, hε, hb⟩ := h (EuclideanSpace ℝ (Fin 0)) univ (fun _ _ => 0) (fun _ _ => 0) ⟨isOpen_univ, isConnected_univ, (toFinite _).isBounded⟩
    have := hb (fun _ => ε / 2) (fun _ => C + 1) ⟨contDiffOn_const, contDiffOn_const, continuousOn_const, continuousOn_const, fun _ hx => by simp at hx,
      fun _ _ => ⟨by positivity, by positivity, by simp, by simp⟩⟩ 0 (mem_univ _) (by linarith)
    linarith
