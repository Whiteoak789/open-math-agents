import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R2

/-
Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge.R2.H2` (Tait 1880):
every finite Hamiltonian cubic graph of even order `6 ≤ n` decomposes into three pairwise
edge-disjoint perfect matchings — alternating edges of the even Hamiltonian cycle form two
perfect matchings `P_0, P_1`, and the remaining chords form the third perfect matching `P_2` —
yielding a Berge-Fulkerson 6-perfect-matching double cover.
-/

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R2.H2 := by
  classical
  intro n h6 heven G _ hcub _ _ ⟨e, he⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hpar : ∀ i : Fin (m+3), (i+1).val % 2 ≠ i.val % 2 ∧ (i-1).val % 2 ≠ i.val % 2 := by
    intro i
    have := heven.two_dvd
    rw [Fin.val_add, Fin.val_sub, Nat.mod_mod_of_dvd _ this, Nat.mod_mod_of_dvd _ this, Fin.val_one]
    omega
  -- alternating involutions along the Hamiltonian cycle, in vertex space
  let σ : Fin 2 → Fin (m+3) → Fin (m+3) := fun b v =>
    e (if (e.symm v).val % 2 = b.val then e.symm v + 1 else e.symm v - 1)
  have hσ_invol : ∀ b v, σ b (σ b v) = v := by
    intro b v
    have := hpar (e.symm v)
    have := b.isLt
    by_cases h : (e.symm v).val % 2 = b.val
    · have h' : (e.symm v + 1).val % 2 ≠ b.val := by omega
      simp [σ, h, h']
    · have h' : (e.symm v - 1).val % 2 = b.val := by omega
      simp [σ, h, h']
  have hσ_adj : ∀ b v, G.Adj v (σ b v) := by
    intro b v
    obtain ⟨i, rfl⟩ := e.surjective v
    simp only [σ, e.symm_apply_apply]
    split_ifs
    · exact he i
    · simpa using (show G.Adj (e (i-1)) (e (i-1+1)) from he _).symm
  have hσ_disj : ∀ v, σ 0 v ≠ σ 1 v := by
    intro v h
    have h2 : e.symm v + 1 ≠ e.symm v - 1 := fun h => by
      have := congrArg Fin.val (add_left_cancel (h.trans (sub_eq_add_neg _ _)))
      simp at this
    rcases Nat.mod_two_eq_zero_or_one (e.symm v).val with hp | hp <;> simp [σ, hp, h2, h2.symm] at h
  let Q : Fin 2 → G.Subgraph := fun b =>
    { verts := Set.univ
      Adj := fun u v => v = σ b u
      adj_sub := fun h => h ▸ hσ_adj b _
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v h => by rw [h, hσ_invol]⟩ }
  let R : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v => G.Adj u v ∧ ∀ b, v ≠ σ b u
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v h => ⟨h.1.symm, fun b hu => h.2 b (by rw [hu, hσ_invol])⟩⟩ }
  refine OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R2.cover_of_three_matchings
    G hcub ![Q 0, Q 1, R] ?_ ?_
  · intro k
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    fin_cases k
    · exact ⟨σ 0 u, rfl, fun w hw => hw⟩
    · exact ⟨σ 1 u, rfl, fun w hw => hw⟩
    · have : (G.neighborFinset u \ {σ 0 u, σ 1 u}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hσ_adj]),
          Finset.card_pair (hσ_disj u)]
        exact congrArg (· - 2) (hcub u)
      simpa [R, Fin.forall_fin_two] using Finset.card_eq_one_iff_existsUnique.mp this
  · intro j k hjk u v ⟨hj, hk⟩
    fin_cases j <;> fin_cases k <;> simp_all [Q, R, Fin.forall_fin_two, (hσ_disj _).symm]
