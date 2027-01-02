import OMAStatements.S_mo_40874
open OMA.S_mo_40874

private lemma lcons {n : ℕ} (a s : Finset (Fin n)) (cs : List (Finset (Fin n))) :
    legal a (s :: cs) ↔ s ⊆ a ∧ legal (a \ s) cs := by
  simp only [legal, List.forall_mem_cons, List.pairwise_cons]
  exact ⟨fun ⟨⟨hs, ha⟩, hd, hp⟩ => ⟨hs, fun t ht x hx => Finset.mem_sdiff.2 ⟨ha t ht hx, fun h => Finset.disjoint_left.1 (hd t ht) h hx⟩, hp⟩,
    fun ⟨hs, ha, hp⟩ => ⟨⟨hs, fun t ht x hx => (Finset.mem_sdiff.1 (ha t ht hx)).1⟩,
      fun t ht => Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 (ha t ht h2)).2 h1, hp⟩⟩

private lemma opt {n : ℕ} (pool : List (Finset (Fin n))) (a : Finset (Fin n)) :
    (∃ cs, cs.Sublist pool ∧ legal a cs ∧ cs.length = pack pool a) ∧
    ∀ cs, cs.Sublist pool → legal a cs → cs.length ≤ pack pool a := by
  induction pool generalizing a with
  | nil => exact ⟨⟨[], .slnil, by simp [legal], rfl⟩, fun cs h _ => by cases h; rfl⟩
  | cons s rest ih =>
    obtain ⟨⟨sk, hsk, lsk, nsk⟩, bsk⟩ := ih a
    obtain ⟨⟨tk, htk, ltk, ntk⟩, btk⟩ := ih (a \ s)
    refine ⟨?_, fun cs h hl => ?_⟩
    · by_cases hs : s ⊆ a
      · by_cases hk : pack rest a ≤ pack rest (a \ s) + 1
        · exact ⟨s :: tk, htk.cons_cons s, (lcons ..).2 ⟨hs, ltk⟩, by simp [pack, hs, max_eq_right hk, ntk]⟩
        · exact ⟨sk, hsk.cons s, lsk, by simp [pack, hs, max_eq_left (le_of_not_ge hk), nsk]⟩
      · exact ⟨sk, hsk.cons s, lsk, by simp [pack, hs, nsk]⟩
    · cases h with
      | cons _ ht => have := bsk _ ht hl; by_cases hs : s ⊆ a <;> simp [pack, hs] <;> omega
      | cons_cons _ ht => obtain ⟨hs, hl'⟩ := (lcons ..).1 hl; have := btk _ ht hl'; simp [pack, hs]; omega

theorem OMA.solution : type_of% @OMA.S_mo_40874.main := by
  intro _ _ _ _ _ _; exact opt _ _
