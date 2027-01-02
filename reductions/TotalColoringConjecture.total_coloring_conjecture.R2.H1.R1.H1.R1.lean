import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R2.H1.R1.H1.R1 of step TotalColoringConjecture.total_coloring_conjecture.R2.H1.R1.H1
-- Credit: @MonMothma1ABY

/-!
Even regular degree. The degrees 0 and 2 are proved here; degree 4 and the even degrees
from 6 on remain. A graph with all degrees at most 2 is totally 4-colourable: insert the
vertices one at a time. A vertex with two earlier neighbours u and w can be coloured together
with its two edges unless the colour of u equals the colour of the other edge at w and the
colour of w equals the colour of the other edge at u. In that one configuration u is recoloured
first, with a colour different from its old colour, its other edge and its other neighbour.
-/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1_H1_R1

/-- Degree 4. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Nonempty V → G.IsRegularOfDegree 4 → G.TotalColorable 6

/-- Even degree at least 6. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    Nonempty V → Even d → 6 ≤ d → G.IsRegularOfDegree d → G.TotalColorable (d + 2)

/-- Adding a vertex `v` to a partial total colouring proper on `S`. -/
lemma good_extend {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {v : V}
    (hv : v ∉ S) {cv : V → Fin 4} {ce : V → V → Fin 4}
    (hs : ∀ u w, ce u w = ce w u)
    (hvv : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → cv u ≠ cv w)
    (hve : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → cv u ≠ ce u w)
    (hee : ∀ u ∈ S, ∀ w ∈ S, ∀ x ∈ S, G.Adj u w → G.Adj u x → w ≠ x → ce u w ≠ ce u x)
    (z : Fin 4) (f : V → Fin 4)
    (h1 : ∀ t ∈ S, G.Adj v t → z ≠ cv t)
    (h2 : ∀ t ∈ S, G.Adj v t → z ≠ f t)
    (h3 : ∀ t ∈ S, G.Adj v t → cv t ≠ f t)
    (h4 : ∀ t ∈ S, ∀ s ∈ S, G.Adj v t → G.Adj v s → t ≠ s → f t ≠ f s)
    (h5 : ∀ t ∈ S, ∀ s ∈ S, G.Adj v t → G.Adj t s → f t ≠ ce t s) :
    ∃ cv' : V → Fin 4, ∃ ce' : V → V → Fin 4, (∀ u w, ce' u w = ce' w u) ∧
      (∀ u ∈ insert v S, ∀ w ∈ insert v S, G.Adj u w → cv' u ≠ cv' w) ∧
      (∀ u ∈ insert v S, ∀ w ∈ insert v S, G.Adj u w → cv' u ≠ ce' u w) ∧
      (∀ u ∈ insert v S, ∀ w ∈ insert v S, ∀ x ∈ insert v S,
        G.Adj u w → G.Adj u x → w ≠ x → ce' u w ≠ ce' u x) := by
  have hne : ∀ t ∈ S, t ≠ v := fun t ht h => hv (h ▸ ht)
  refine ⟨fun t => if t = v then z else cv t,
    fun t s => if t = v then f s else if s = v then f t else ce t s, ?_, ?_, ?_, ?_⟩
  · intro t s
    by_cases ht : t = v <;> by_cases hs' : s = v
    · subst ht; subst hs'; rfl
    · simp [ht, hs']
    · simp [ht, hs']
    · simp [ht, hs', hs t s]
  · intro t ht s hs2 hadj
    rw [Finset.mem_insert] at ht hs2
    rcases ht with rfl | ht
    · rcases hs2 with rfl | hs2
      · exact absurd rfl (G.ne_of_adj hadj)
      · have hsv := hne s hs2
        simp only [if_neg hsv]
        exact h1 s hs2 hadj
    · have htv := hne t ht
      rcases hs2 with rfl | hs2
      · simp only [if_neg htv]
        exact (h1 t ht hadj.symm).symm
      · simp only [if_neg htv, if_neg (hne s hs2)]
        exact hvv t ht s hs2 hadj
  · intro t ht s hs2 hadj
    rw [Finset.mem_insert] at ht hs2
    rcases ht with rfl | ht
    · rcases hs2 with rfl | hs2
      · exact absurd rfl (G.ne_of_adj hadj)
      · simp only
        exact h2 s hs2 hadj
    · have htv := hne t ht
      rcases hs2 with rfl | hs2
      · simp only [if_neg htv]
        exact h3 t ht hadj.symm
      · simp only [if_neg htv, if_neg (hne s hs2)]
        exact hve t ht s hs2 hadj
  · intro t ht s hs2 x hx hts htx hsx
    rw [Finset.mem_insert] at ht hs2 hx
    rcases ht with rfl | ht
    · have hs3 : s ∈ S := hs2.resolve_left (fun h => G.ne_of_adj hts h.symm)
      have hx3 : x ∈ S := hx.resolve_left (fun h => G.ne_of_adj htx h.symm)
      simp only
      exact h4 s hs3 x hx3 hts htx hsx
    · have htv := hne t ht
      rcases hs2 with rfl | hs2
      · rcases hx with rfl | hx
        · exact absurd rfl hsx
        · simp only [if_neg htv, if_neg (hne x hx)]
          exact h5 t ht x hx hts.symm htx
      · rcases hx with rfl | hx
        · simp only [if_neg htv, if_neg (hne s hs2)]
          exact (h5 t ht s hs2 htx.symm hts).symm
        · simp only [if_neg htv, if_neg (hne s hs2), if_neg (hne x hx)]
          exact hee t ht s hs2 x hx hts htx hsx

/-- Recolouring one vertex `u` keeps a partial total colouring proper. -/
lemma good_recolor {V : Type} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {cv : V → Fin 4} {ce : V → V → Fin 4}
    (hvv : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → cv u ≠ cv w)
    (hve : ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → cv u ≠ ce u w)
    (u : V) (a : Fin 4)
    (h1 : ∀ s ∈ S, G.Adj u s → a ≠ cv s)
    (h2 : ∀ s ∈ S, G.Adj u s → a ≠ ce u s) :
    (∀ t ∈ S, ∀ s ∈ S, G.Adj t s →
      (if t = u then a else cv t) ≠ (if s = u then a else cv s)) ∧
    (∀ t ∈ S, ∀ s ∈ S, G.Adj t s → (if t = u then a else cv t) ≠ ce t s) := by
  refine ⟨?_, ?_⟩
  · intro t ht s hs2 hadj
    by_cases htu : t = u
    · subst htu
      have hst : s ≠ t := (G.ne_of_adj hadj).symm
      simp only [if_neg hst]
      exact h1 s hs2 hadj
    · by_cases hsu : s = u
      · subst hsu
        simp only [if_neg htu]
        exact (h1 t ht hadj.symm).symm
      · simp only [if_neg htu, if_neg hsu]
        exact hvv t ht s hs2 hadj
  · intro t ht s hs2 hadj
    by_cases htu : t = u
    · subst htu
      simp only
      exact h2 s hs2 hadj
    · simp only [if_neg htu]
      exact hve t ht s hs2 hadj

lemma pick1 (a b c : Fin 4) : ∃ x : Fin 4, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  revert a b c; decide

lemma pick2 (a a' : Fin 4) : ∃ x z : Fin 4, x ≠ a ∧ x ≠ a' ∧ z ≠ a ∧ z ≠ x := by
  revert a a'; decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- Colours for the two new edges and the new vertex, outside the one blocking configuration. -/
lemma pick3 (a a' b b' : Fin 4) (h : ¬ (a' = b ∧ b' = a ∧ a ≠ b)) :
    ∃ x y z : Fin 4, x ≠ a ∧ x ≠ a' ∧ y ≠ b ∧ y ≠ b' ∧ z ≠ a ∧ z ≠ b ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  revert a a' b b'; decide

lemma card_filter_adj_le {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 2) (S : Finset V) (v : V) :
    (S.filter (G.Adj v)).card ≤ 2 := by
  calc (S.filter (G.Adj v)).card ≤ (G.neighborFinset v).card := by
        apply Finset.card_le_card
        intro t ht
        rw [Finset.mem_filter] at ht
        exact (G.mem_neighborFinset v t).mpr ht.2
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ 2 := hdeg v

lemma card_filter_adj_le_one {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2) {S : Finset V} {v u : V}
    (hv : v ∉ S) (hvu : G.Adj v u) : (S.filter (G.Adj u)).card ≤ 1 := by
  have hsub : insert v (S.filter (G.Adj u)) ⊆ G.neighborFinset u := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_filter] at ht
    rw [G.mem_neighborFinset]
    rcases ht with rfl | ht
    · exact hvu.symm
    · exact ht.2
  have hnot : v ∉ S.filter (G.Adj u) := fun h => hv (Finset.mem_filter.mp h).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, G.card_neighborFinset_eq_degree] at hle
  have := hdeg u
  omega

lemma exists_const {V : Type} {S : Finset V} (h : S.card ≤ 1) (g : V → Fin 4) :
    ∃ c, ∀ s ∈ S, g s = c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · exact ⟨0, by simp⟩
  · exact ⟨g s0, fun s hs => by rw [Finset.card_le_one.mp h s hs s0 hs0]⟩

/-- With all degrees at most 2, every finite vertex set carries a proper partial total
colouring with four colours. -/
theorem exists_good {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2) (S : Finset V) :
    ∃ cv : V → Fin 4, ∃ ce : V → V → Fin 4, (∀ u w, ce u w = ce w u) ∧
      (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → cv u ≠ cv w) ∧
      (∀ u ∈ S, ∀ w ∈ S, G.Adj u w → cv u ≠ ce u w) ∧
      (∀ u ∈ S, ∀ w ∈ S, ∀ x ∈ S, G.Adj u w → G.Adj u x → w ≠ x → ce u w ≠ ce u x) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩ <;> simp
  | @insert v S hv ih =>
    obtain ⟨cv, ce, hs, hvv, hve, hee⟩ := ih
    have hN := card_filter_adj_le hdeg S v
    have hconst : ∀ u, G.Adj v u → ∀ g : V → Fin 4, ∃ c, ∀ s ∈ S, G.Adj u s → g s = c := by
      intro u hvu g
      obtain ⟨c, hc⟩ := exists_const (card_filter_adj_le_one hdeg hv hvu) g
      exact ⟨c, fun s hs hus => hc s (Finset.mem_filter.mpr ⟨hs, hus⟩)⟩
    have hcases : (S.filter (G.Adj v)).card = 0 ∨ (S.filter (G.Adj v)).card = 1 ∨
        (S.filter (G.Adj v)).card = 2 := by omega
    rcases hcases with hc | hc | hc
    · -- no earlier neighbour
      have hnone : ∀ t ∈ S, ¬ G.Adj v t := by
        intro t ht hvt
        have hmem : t ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨ht, hvt⟩
        rw [Finset.card_eq_zero] at hc
        rw [hc] at hmem
        simp at hmem
      exact good_extend hv hs hvv hve hee 0 (fun _ => 0)
        (fun t ht hvt => absurd hvt (hnone t ht))
        (fun t ht hvt => absurd hvt (hnone t ht))
        (fun t ht hvt => absurd hvt (hnone t ht))
        (fun t ht _ _ hvt => absurd hvt (hnone t ht))
        (fun t ht _ _ hvt => absurd hvt (hnone t ht))
    · -- one earlier neighbour
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
      have huS : u ∈ S ∧ G.Adj v u := by
        have hmem : u ∈ S.filter (G.Adj v) := by rw [hu]; exact Finset.mem_singleton_self u
        exact Finset.mem_filter.mp hmem
      have honly : ∀ t ∈ S, G.Adj v t → t = u := by
        intro t ht hvt
        have hmem : t ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨ht, hvt⟩
        rw [hu] at hmem
        exact Finset.mem_singleton.mp hmem
      obtain ⟨a', ha'⟩ := hconst u huS.2 (ce u)
      obtain ⟨x, z, hx1, hx2, hz1, hz2⟩ := pick2 (cv u) a'
      refine good_extend hv hs hvv hve hee z (fun _ => x) ?_ ?_ ?_ ?_ ?_
      · intro t ht hvt
        rw [honly t ht hvt]
        exact hz1
      · intro t _ _
        exact hz2
      · intro t ht hvt
        rw [honly t ht hvt]
        exact hx1.symm
      · intro t ht s hs hvt hvs hts
        exact absurd ((honly t ht hvt).trans (honly s hs hvs).symm) hts
      · intro t ht s hs hvt hts
        obtain rfl := honly t ht hvt
        show x ≠ ce t s
        rw [ha' s hs hts]
        exact hx2
    · -- two earlier neighbours
      obtain ⟨u, w, huw, hN2⟩ := Finset.card_eq_two.mp hc
      have hmemN : ∀ t, t ∈ S ∧ G.Adj v t ↔ t = u ∨ t = w := by
        intro t
        rw [← Finset.mem_filter, hN2, Finset.mem_insert, Finset.mem_singleton]
      have huS := (hmemN u).mpr (Or.inl rfl)
      have hwS := (hmemN w).mpr (Or.inr rfl)
      have honly : ∀ t ∈ S, G.Adj v t → t = u ∨ t = w :=
        fun t ht hvt => (hmemN t).mp ⟨ht, hvt⟩
      obtain ⟨a', ha'⟩ := hconst u huS.2 (ce u)
      obtain ⟨b', hb'⟩ := hconst w hwS.2 (ce w)
      obtain ⟨cv1, hvv1, hve1, hfix⟩ : ∃ cv1 : V → Fin 4,
          (∀ t ∈ S, ∀ s ∈ S, G.Adj t s → cv1 t ≠ cv1 s) ∧
          (∀ t ∈ S, ∀ s ∈ S, G.Adj t s → cv1 t ≠ ce t s) ∧
          ¬ (a' = cv1 w ∧ b' = cv1 u ∧ cv1 u ≠ cv1 w) := by
        by_cases hbad : a' = cv w ∧ b' = cv u ∧ cv u ≠ cv w
        · obtain ⟨c, hcst⟩ := hconst u huS.2 cv
          obtain ⟨a2, h21, h22, h23⟩ := pick1 (cv u) a' c
          obtain ⟨hr1, hr2⟩ := good_recolor hvv hve u a2
            (fun s hs hus => by rw [hcst s hs hus]; exact h23)
            (fun s hs hus => by rw [ha' s hs hus]; exact h22)
          refine ⟨fun t => if t = u then a2 else cv t, hr1, hr2, ?_⟩
          dsimp only
          rw [if_neg huw.symm, if_pos rfl]
          rintro ⟨_, hb2, _⟩
          exact h21 (hb2.symm.trans hbad.2.1)
        · exact ⟨cv, hvv, hve, hbad⟩
      obtain ⟨x, y, z, hx1, hx2, hy1, hy2, hz1, hz2, hxy, hxz, hyz⟩ :=
        pick3 (cv1 u) a' (cv1 w) b' hfix
      refine good_extend hv hs hvv1 hve1 hee z (fun t => if t = u then x else y) ?_ ?_ ?_ ?_ ?_
      · intro t ht hvt
        rcases honly t ht hvt with rfl | rfl
        · exact hz1
        · exact hz2
      · intro t ht hvt
        rcases honly t ht hvt with rfl | rfl
        · simp only
          exact hxz.symm
        · simp only [if_neg huw.symm]
          exact hyz.symm
      · intro t ht hvt
        rcases honly t ht hvt with rfl | rfl
        · simp only
          exact hx1.symm
        · simp only [if_neg huw.symm]
          exact hy1.symm
      · intro t ht s hs hvt hvs hts
        rcases honly t ht hvt with rfl | rfl <;> rcases honly s hs hvs with rfl | rfl
        · exact absurd rfl hts
        · simp only [if_neg huw.symm]
          exact hxy
        · simp only [if_neg huw.symm]
          exact hxy.symm
        · exact absurd rfl hts
      · intro t ht s hs hvt hts
        rcases honly t ht hvt with rfl | rfl
        · simp only
          rw [ha' s hs hts]
          exact hx2
        · simp only [if_neg huw.symm]
          rw [hb' s hs hts]
          exact hy2

theorem totalColorable_of_good {V : Type} {G : SimpleGraph V} {cv : V → Fin 4}
    {ce : V → V → Fin 4} (hs : ∀ u w, ce u w = ce w u)
    (hvv : ∀ u w, G.Adj u w → cv u ≠ cv w)
    (hve : ∀ u w, G.Adj u w → cv u ≠ ce u w)
    (hee : ∀ u w x, G.Adj u w → G.Adj u x → w ≠ x → ce u w ≠ ce u x) :
    G.TotalColorable 4 := by
  refine ⟨Sum.elim cv (fun e => Sym2.lift ⟨ce, hs⟩ e.1), ?_, ?_, ?_⟩
  · intro u w huw
    exact hvv u w huw
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hne ⟨v, hve', hvf⟩
    have hve2 : v ∈ e := hve'
    have hvf2 : v ∈ f := hvf
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve2
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hvf2
    have hw : G.Adj v w := he
    have hx : G.Adj v x := hf
    have hwx : w ≠ x := by
      rintro rfl
      exact hne rfl
    simp only [Sum.elim_inr, Sym2.lift_mk]
    exact hee v w x hw hx hwx
  · rintro v ⟨e, he⟩ hv
    have hv2 : v ∈ e := hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv2
    have hw : G.Adj v w := he
    simp only [Sum.elim_inl, Sum.elim_inr, Sym2.lift_mk]
    exact hve v w hw

/-- Every finite graph with all degrees at most 2 is totally 4-colourable. -/
theorem totalColorable_four {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 2) : G.TotalColorable 4 := by
  obtain ⟨cv, ce, hs, hvv, hve, hee⟩ := exists_good G hdeg Finset.univ
  exact totalColorable_of_good hs
    (fun u w h => hvv u (Finset.mem_univ _) w (Finset.mem_univ _) h)
    (fun u w h => hve u (Finset.mem_univ _) w (Finset.mem_univ _) h)
    (fun u w x h h' hwx => hee u (Finset.mem_univ _) w (Finset.mem_univ _) x
      (Finset.mem_univ _) h h' hwx)

/-- A finite graph without edges is totally 2-colourable. -/
theorem totalColorable_two {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ v, G.degree v = 0) : G.TotalColorable 2 := by
  have hadj : ∀ u w, ¬ G.Adj u w := by
    intro u w huw
    have hpos := Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr huw⟩
    rw [G.card_neighborFinset_eq_degree, h0] at hpos
    exact Nat.lt_irrefl _ hpos
  have hE : ∀ e : G.edgeSet, False := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h p q => exact hadj p q he
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro u w huw
    exact absurd huw (hadj u w)
  · intro e _ _ _
    exact (hE e).elim
  · intro _ e _
    exact (hE e).elim

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G _inst4 d hne hev hreg
  obtain ⟨k, rfl⟩ := hev
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hk with rfl | rfl | rfl | hk
  · exact totalColorable_two G (fun v => hreg v)
  · exact totalColorable_four G (fun v => (hreg v).le)
  · exact h1 G hne hreg
  · exact h2 G (k + k) hne ⟨k, rfl⟩ (by omega) hreg

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1_H1_R1
