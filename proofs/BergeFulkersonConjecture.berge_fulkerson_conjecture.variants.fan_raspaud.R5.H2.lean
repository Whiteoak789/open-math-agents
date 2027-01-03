import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5

/-
Proof of `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R5.H2` (Tait 1880):
every finite Hamiltonian cubic graph of even order `6 ≤ n` decomposes into three pairwise
edge-disjoint perfect matchings — alternating edges of the even Hamiltonian cycle form two
perfect matchings `P_0, P_1`, and the remaining chords form the third perfect matching `P_2` —
yielding a Berge-Fulkerson 6-perfect-matching double cover.
-/

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5.H2 := by
  intro n h6 heven G _ hcub _ _ ⟨e, he⟩
  have : NeZero n := ⟨by omega⟩
  have hs : ∀ i, G.Adj (e i) (e (i + 1)) := fun i => by
    convert he i
    simp [Fin.val_add]
  have hpar : ∀ i : Fin n, (i + 1).val % 2 = (i.val + 1) % 2 := fun i => by
    simp [Fin.val_add, Nat.mod_mod_of_dvd _ heven.two_dvd, Nat.add_mod]
  have h2 : ∀ i : Fin n, i + 1 ≠ i - 1 := fun i h => by
    rw [sub_eq_add_neg, add_right_inj, eq_neg_iff_add_eq_zero, Fin.ext_iff, Fin.val_add,
      Fin.val_one'] at h
    simp [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 2 < n by omega)] at h
  let f : ℕ → Fin n → Fin n := fun p v =>
    e (if (e.symm v).val % 2 = p then e.symm v + 1 else e.symm v - 1)
  have hf : ∀ p < 2, ∀ v, f p (f p v) = v := fun p hp v => by
    have a := hpar (e.symm v)
    have b := hpar (e.symm v - 1)
    rw [sub_add_cancel] at b
    simp only [f, Equiv.symm_apply_apply, ← e.eq_symm_apply]
    split_ifs <;> first | omega | simp
  have hA : ∀ p v, G.Adj v (f p v) := fun p v => by
    obtain ⟨i, rfl⟩ := e.surjective v
    simp only [f, Equiv.symm_apply_apply]
    split_ifs
    · exact hs i
    · simpa using (hs (i - 1)).symm
  have hd : ∀ v, f 0 v ≠ f 1 v := fun v h => by
    have := e.injective h
    split_ifs at this <;> first | omega | exact h2 _ this | exact h2 _ this.symm
  have h3 : ∀ v, ∃ w, G.neighborFinset v \ {f 0 v, f 1 v} = {w} := fun v => by
    rw [← Finset.card_eq_one, Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, hA]),
      Finset.card_pair (hd v), G.card_neighborFinset_eq_degree, hcub v]
  choose t ht using h3
  have ht' : ∀ v w, w = t v ↔ G.Adj v w ∧ w ≠ f 0 v ∧ w ≠ f 1 v := fun v w => by
    rw [← Finset.mem_singleton, ← ht]
    simp
  let g : Fin 3 → Fin n → Fin n := ![f 0, f 1, t]
  have hg : ∀ k v, g k (g k v) = v ∧ G.Adj v (g k v) := fun k v => by
    obtain ⟨a, b, c⟩ := (ht' v _).1 rfl
    fin_cases k
    · exact ⟨hf 0 two_pos v, hA 0 v⟩
    · exact ⟨hf 1 one_lt_two v, hA 1 v⟩
    · exact ⟨((ht' _ _).2 ⟨a.symm, fun h => b ((congrArg (f 0) h).trans (hf 0 two_pos _)).symm,
        fun h => c ((congrArg (f 1) h).trans (hf 1 one_lt_two _)).symm⟩).symm, a⟩
  have hg' : ∀ j k, j ≠ k → ∀ v, g j v ≠ g k v := fun j k hjk v => by
    obtain ⟨-, b, c⟩ := (ht' v _).1 rfl
    fin_cases j <;> fin_cases k <;> simp [g, hd, (hd v).symm, b, c, b.symm, c.symm] at hjk ⊢
  refine OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R5.cover_of_three_matchings
    G hcub (fun k =>
      { verts := Set.univ
        Adj := fun u v => v = g k u
        adj_sub := fun h => h ▸ (hg k _).2
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨fun u v h => by rw [h, (hg k u).1]⟩ })
    (fun k => SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun u => ⟨g k u, rfl, fun _ h => h⟩)
    fun j k h u v ⟨a, b⟩ => hg' j k h u (Eq.trans (Eq.symm a) b)
