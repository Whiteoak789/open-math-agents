import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-
Symmetry-quotiented three-block classification for hypothesis H1 (c2 0) of
Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
(word 0x1da9807, pinned (0, 1) rep1 and (4, 5) (c2 0)).
Adapted from Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.
Classifies the (2, 7) block into 10 compatible completions, collapses the
moveA-mirror pair (#0 ↔ #4) into 9 orbits (p3 0..8), and groups them into 4
MRV-balanced hypotheses H1..H4 (~788k–884k MRV nodes each):
  H1: p3 1, p3 6 (sorted #1, #7; mrv 637,370 + 190,432 = 827,802)
  H2: p3 0, p3 2 (sorted #0/#4, #2; mrv 551,933 + 316,862 = 868,795)
  H3: p3 5, p3 7 (sorted #6, #8; mrv 432,906 + 355,471 = 788,377)
  H4: p3 3, p3 8, p3 4 (sorted #3, #9, #5; mrv 422,838 + 243,018 + 217,833 = 883,689)
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators
open scoped Classical

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x1da9807 : ℕ).testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) = false)).image
    (fun e : Q => (Sum.inl (Sum.inl e) : P))
private def A : Fin 8 → P → Bool := fun a => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false)
private def star (a : Fin 8) : Finset P := S.filter (fun p => A a p = true)
private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star (fun b => b.1)

private def Cover (F : Finset Block) : Prop :=
  F.card = 95 ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 51

private def Chords (t : Block) : Finset (Finset P) := (t.filter (fun r => r.isRight)).image row

private def At (F : Finset Block) (a d : Fin 8) (cs : Finset (Finset P)) : Prop :=
  ∃ t ∈ F, Sum.inl a ∈ t ∧ Sum.inl d ∈ t ∧ Chords t = cs

private def moveA : Equiv.Perm (Fin 8) :=
  ((((Equiv.swap 0 1)).trans (Equiv.swap 2 7)).trans (Equiv.swap 3 6)).trans (Equiv.swap 4 5)

private def moveP : Equiv.Perm P :=
  ((((((((Equiv.swap (pt 0 4) (pt 1 5))).trans (Equiv.swap (pt 0 5) (pt 1 4))).trans (Equiv.swap (pt 0 6) (pt 1 3))).trans (Equiv.swap (pt 0 7) (pt 1 2))).trans (Equiv.swap (pt 2 3) (pt 6 7))).trans (Equiv.swap (pt 2 4) (pt 5 7))).trans (Equiv.swap (pt 2 6) (pt 3 7))).trans (Equiv.swap (pt 3 4) (pt 5 6))

private def moveChords (cs : Finset (Finset P)) : Finset (Finset P) :=
  cs.image (fun c => c.map moveP.toEmbedding)

private def rep1 : Finset (Finset P) :=
  {{pt 2 3, pt 5 6}, {pt 2 4, pt 3 7}, {pt 2 6, pt 5 7}, {pt 3 4, pt 6 7}}

private def c2 (k : Fin 9) : Finset (Finset P) :=
  if k = 0 then
    {{pt 0 6, pt 1 2}, {pt 0 7, pt 1 3}, {pt 2 3, pt 6 7}, {pt 2 6, pt 3 7}}
  else if k = 1 then
    {{pt 0 6, pt 1 2}, {pt 0 7, pt 2 3}, {pt 1 3, pt 6 7}, {pt 2 6, pt 3 7}}
  else if k = 2 then
    {{pt 0 6, pt 1 3}, {pt 0 7, pt 1 2}, {pt 2 3, pt 6 7}, {pt 2 6, pt 3 7}}
  else if k = 3 then
    {{pt 0 6, pt 1 3}, {pt 0 7, pt 2 3}, {pt 1 2, pt 6 7}, {pt 2 6, pt 3 7}}
  else if k = 4 then
    {{pt 0 6, pt 1 3}, {pt 0 7, pt 2 6}, {pt 1 2, pt 3 7}, {pt 2 3, pt 6 7}}
  else if k = 5 then
    {{pt 0 6, pt 2 3}, {pt 0 7, pt 1 2}, {pt 1 3, pt 6 7}, {pt 2 6, pt 3 7}}
  else if k = 6 then
    {{pt 0 6, pt 2 3}, {pt 0 7, pt 2 6}, {pt 1 2, pt 3 7}, {pt 1 3, pt 6 7}}
  else if k = 7 then
    {{pt 0 6, pt 3 7}, {pt 0 7, pt 1 2}, {pt 1 3, pt 2 6}, {pt 2 3, pt 6 7}}
  else
    {{pt 0 6, pt 3 7}, {pt 0 7, pt 2 3}, {pt 1 2, pt 6 7}, {pt 1 3, pt 2 6}}

private lemma row_subset (r : Row) : row r ⊆ S := by
  cases r with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private lemma row_card (r : Row) : (row r).card = 2 + if r.isLeft then 2 else 0 := by
  cases r with
  | inl a =>
    change (star a).card = 4
    revert a
    decide +kernel
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).2

private lemma unique_row_disjoint {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    (t : Set Row).PairwiseDisjoint row := by
  intro l hl m hm hne
  refine disjoint_left.mpr fun s hs hms => hne ?_
  obtain ⟨r, _, hu⟩ := h.2.1 t ht s (row_subset l hs)
  exact (hu l ⟨hl, hs⟩).trans (hu m ⟨hm, hms⟩).symm

private lemma row_union {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.biUnion row = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hs
    exact row_subset l hl
  · intro hs
    obtain ⟨l, hl, _⟩ := h.2.1 t ht s hs
    exact mem_biUnion.mpr ⟨l, hl.1, hl.2⟩

private lemma block_weight {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card + (t.filter (fun r => r.isLeft)).card = 8 := by
  have size := card_biUnion (unique_row_disjoint h ht)
  rw [row_union h ht, show S.card = 16 by decide +kernel] at size
  simp only [row_card, sum_add_distrib, sum_const, smul_eq_mul] at size
  rw [← sum_filter, sum_const, smul_eq_mul] at size
  omega

private lemma all_sizes {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card = 6 ∨ t.card = 7 ∨ t.card = 8 := by
  let g := F.filter fun t => t.card = 6 ∨ t.card = 7 ∨ t.card = 8
  have hg : g = ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7))) ∪
      (F.filter (fun t => t.card = 8)) := by ext; simp [g]; tauto
  have d1 : Disjoint (F.filter (fun t => t.card = 6)) (F.filter (fun t => t.card = 7)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    simp only [mem_filter] at hu hv
    omega
  have d2 : Disjoint ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7)))
      (F.filter (fun t => t.card = 8)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    rw [mem_union] at hu
    simp only [mem_filter] at hu hv
    rcases hu with hu | hu <;> omega
  have hcard : g.card = F.card := by
    rw [hg, card_union_of_disjoint d2, card_union_of_disjoint d1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2, h.1]
  have heq := eq_of_subset_of_card_le (filter_subset _ F) (le_of_eq hcard.symm)
  have htg : t ∈ F.filter (fun t => t.card = 6 ∨ t.card = 7 ∨ t.card = 8) := by
    rwa [heq]
  exact (mem_filter.mp htg).2

private lemma forced_six {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F)
    {a d : Fin 8} (hne : a ≠ d) (ha : Sum.inl a ∈ t) (hd : Sum.inl d ∈ t) :
    t.card = 6 := by
  have hs : ({Sum.inl a, Sum.inl d} : Block) ⊆ t.filter (fun r => r.isLeft) := by
    intro r hr
    rw [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [ha, hd]
  have hle : 2 ≤ (t.filter (fun r => r.isLeft)).card := by
    calc 2 = ({Sum.inl a, Sum.inl d} : Block).card := (card_pair (by intro e; cases e; exact hne rfl)).symm
      _ ≤ _ := card_le_card hs
  have hw := block_weight h ht
  have hz := all_sizes h ht
  omega

private lemma chord_mem {t : Block} {c : Finset P} :
    c ∈ Chords t ↔ ∃ r : ↥C, Sum.inr r ∈ t ∧ r.val = c := by
  unfold Chords
  rw [mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrt := (mem_filter.mp hr).1
    cases r with
    | inl i => simp at hr
    | inr r => exact ⟨r, hrt, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Sum.inr r, mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

private lemma moveP_involutive : Function.Involutive moveP := by
  change ∀ p : P, moveP (moveP p) = p
  decide +kernel

private lemma moveP_emb_involutive (s : Finset P) :
    (s.map moveP.toEmbedding).map moveP.toEmbedding = s := by
  ext p
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    rwa [moveP_involutive]
  · intro hp
    exact ⟨moveP p, ⟨p, hp, rfl⟩, moveP_involutive p⟩

private lemma move_S : S.map moveP.toEmbedding = S := by decide +kernel
private lemma move_star : ∀ a, (star a).map moveP.toEmbedding = star (moveA a) := by
  decide +kernel

private lemma mem_C (s : Finset P) : s ∈ C ↔
    s ⊆ S ∧ s.card = 2 ∧ ∀ a, ¬s ⊆ star a := by
  constructor
  · intro hs
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hp
    exact ⟨hsub, hcard, fun a ha => hn (mem_biUnion.mpr ⟨a, mem_univ _, mem_powersetCard.mpr ⟨ha, hcard⟩⟩)⟩
  · rintro ⟨hsub, hcard, hn⟩
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    intro hs
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hs
    exact hn a (mem_powersetCard.mp ha).1

private def movedChord (c : ↥C) : ↥C := ⟨c.val.map moveP.toEmbedding, by
  obtain ⟨hc, h2, hn⟩ := (mem_C _).mp c.property
  apply (mem_C _).mpr
  refine ⟨?_, by simpa using h2, ?_⟩
  · rw [← move_S]
    exact map_subset_map.mpr hc
  · intro a ha
    obtain ⟨i, rfl⟩ := moveA.surjective a
    rw [← move_star i] at ha
    exact hn i (map_subset_map.mp ha)⟩

private def moveChord : Equiv.Perm ↥C where
  toFun := movedChord
  invFun := movedChord
  left_inv c := Subtype.ext (moveP_emb_involutive c.val)
  right_inv c := Subtype.ext (moveP_emb_involutive c.val)

private def moveRow : Equiv.Perm Row := Equiv.sumCongr moveA moveChord
private def moveBlock : Block ↪ Block := (Finset.mapEmbedding moveRow.toEmbedding).toEmbedding
private def moveFamily (F : Finset Block) : Finset Block := F.map moveBlock

private lemma move_row (r : Row) : row (moveRow r) = (row r).map moveP.toEmbedding := by
  cases r with
  | inl a => exact (move_star a).symm
  | inr c => rfl

private lemma p_move_mem (p : P) (s : Finset P) :
    moveP p ∈ s.map moveP.toEmbedding ↔ p ∈ s := mem_map' moveP.toEmbedding

private lemma r_move_mem (r : Row) (t : Block) : moveRow r ∈ moveBlock t ↔ r ∈ t :=
  mem_map' moveRow.toEmbedding

private lemma t_move_mem (t : Block) (F : Finset Block) : moveBlock t ∈ moveFamily F ↔ t ∈ F :=
  mem_map' moveBlock

private lemma moveBlock_surj : Function.Surjective moveBlock := by
  intro t
  refine ⟨t.map moveRow.symm.toEmbedding, ?_⟩
  change (t.map moveRow.symm.toEmbedding).map moveRow.toEmbedding = t
  rw [map_map]
  have : moveRow.symm.toEmbedding.trans moveRow.toEmbedding = Function.Embedding.refl Row := by
    ext r
    exact moveRow.apply_symm_apply r
  rw [this, map_refl]

private lemma move_size (t : Block) : (moveBlock t).card = t.card := card_map _

private lemma move_cover {F : Finset Block} (h : Cover F) : Cover (moveFamily F) := by
  obtain ⟨h95, hu, hi, he, h6, h7, h8⟩ := h
  have count (k : ℕ) : ((moveFamily F).filter (fun t => t.card = k)).card =
      (F.filter (fun t => t.card = k)).card := by
    rw [moveFamily, filter_map]
    simp only [card_map, Function.comp_apply, move_size]
  refine ⟨(card_map _).trans h95, ?_, ?_, ?_, (count 6).trans h6, (count 7).trans h7, (count 8).trans h8⟩
  · intro t htf p hp
    obtain ⟨u, huf, rfl⟩ := mem_map.mp htf
    obtain ⟨q, rfl⟩ := moveP.surjective p
    rw [← move_S, p_move_mem] at hp
    obtain ⟨r, ⟨hrt, hrq⟩, huniq⟩ := hu u huf q hp
    refine ⟨moveRow r, ⟨(r_move_mem _ _).mpr hrt, ?_⟩, ?_⟩
    · rwa [move_row, p_move_mem]
    · intro l hl
      obtain ⟨m, rfl⟩ := moveRow.surjective l
      rw [r_move_mem] at hl
      rw [move_row, p_move_mem] at hl
      exact congrArg moveRow (huniq m hl)
  · intro t htf u huf hne
    obtain ⟨t', ht', rfl⟩ := mem_map.mp htf
    obtain ⟨u', hu', rfl⟩ := mem_map.mp huf
    change ((t'.map moveRow.toEmbedding) ∩ (u'.map moveRow.toEmbedding)).card ≤ 1
    rw [← map_inter, card_map]
    exact hi t' ht' u' hu' (fun eq => hne (congrArg moveBlock eq))
  · intro l m hne hd
    obtain ⟨l', rfl⟩ := moveRow.surjective l
    obtain ⟨m', rfl⟩ := moveRow.surjective m
    rw [move_row, move_row, disjoint_map] at hd
    obtain ⟨t, ⟨htf, htl, htm⟩, huniq⟩ := he l' m' (fun eq => hne (congrArg moveRow eq)) hd
    refine ⟨moveBlock t, ⟨(t_move_mem _ _).mpr htf, (r_move_mem _ _).mpr htl,
      (r_move_mem _ _).mpr htm⟩, ?_⟩
    intro u hu
    obtain ⟨v, rfl⟩ := moveBlock_surj u
    rw [t_move_mem] at hu
    rw [r_move_mem, r_move_mem] at hu
    exact congrArg moveBlock (huniq v hu)

private lemma move_chords (t : Block) : Chords (moveBlock t) = moveChords (Chords t) := by
  ext c
  rw [chord_mem, moveChords, mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', rfl⟩ := moveChord.surjective r
    exact ⟨r'.val, chord_mem.mpr ⟨r', (r_move_mem (Sum.inr r') t).mp hr, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hd
    exact ⟨moveChord r, (r_move_mem (Sum.inr r) t).mpr hr, rfl⟩

private lemma moveChords_involutive (cs : Finset (Finset P)) : moveChords (moveChords cs) = cs := by
  simp [moveChords, image_image, Function.comp_def, moveP_emb_involutive]

private lemma moveChords_rep1 : moveChords rep1 = rep1 := by decide +kernel

private lemma move_at {F : Finset Block} {a d : Fin 8} {cs : Finset (Finset P)}
    (h : At F a d cs) : At (moveFamily F) (moveA a) (moveA d) (moveChords cs) := by
  obtain ⟨t, ht, ha, hd, heq⟩ := h
  exact ⟨moveBlock t, (t_move_mem _ _).mpr ht, (r_move_mem (Sum.inl a) _).mpr ha,
    (r_move_mem (Sum.inl d) _).mpr hd, (move_chords t).trans (congrArg moveChords heq)⟩

private lemma at_comm {F : Finset Block} {a d : Fin 8} {cs : Finset (Finset P)}
    (h : At F a d cs) : At F d a cs := by
  obtain ⟨t, ht, ha, hd, heq⟩ := h
  exact ⟨t, ht, hd, ha, heq⟩


private lemma moveChords_c2_0 : moveChords (c2 0) = c2 0 := by decide +kernel

private def p3 (k : Fin 9) : Finset (Finset P) :=
  if k = 0 then
    {{pt 0 4, pt 1 5}, {pt 0 5, pt 3 4}, {pt 0 6, pt 1 4}, {pt 1 3, pt 5 6}}
  else if k = 1 then
    {{pt 0 4, pt 1 5}, {pt 0 5, pt 1 4}, {pt 0 6, pt 3 4}, {pt 1 3, pt 5 6}}
  else if k = 2 then
    {{pt 0 4, pt 1 5}, {pt 0 5, pt 3 4}, {pt 0 6, pt 1 3}, {pt 1 4, pt 5 6}}
  else if k = 3 then
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 3 4}, {pt 0 6, pt 1 5}, {pt 1 4, pt 5 6}}
  else if k = 4 then
    {{pt 0 4, pt 5 6}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 3}, {pt 1 5, pt 3 4}}
  else if k = 5 then
    {{pt 0 4, pt 5 6}, {pt 0 5, pt 1 3}, {pt 0 6, pt 1 4}, {pt 1 5, pt 3 4}}
  else if k = 6 then
    {{pt 0 4, pt 1 5}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 3}, {pt 3 4, pt 5 6}}
  else if k = 7 then
    {{pt 0 4, pt 1 5}, {pt 0 5, pt 1 3}, {pt 0 6, pt 1 4}, {pt 3 4, pt 5 6}}
  else
    {{pt 0 4, pt 1 3}, {pt 0 5, pt 1 4}, {pt 0 6, pt 1 5}, {pt 3 4, pt 5 6}}

private def candidates3 : Finset (Finset (Finset P)) :=
  let used := star 2 ∪ star 7
  ((C.filter fun c => Disjoint c used).powersetCard 4).filter
    (fun cs => cs.biUnion id = S \ used ∧ (cs ∩ rep1).card ≤ 1 ∧ (cs ∩ c2 0).card ≤ 1)

private lemma table_pair3 :
    candidates3 = {p3 0, p3 1, p3 2, p3 3, moveChords (p3 0), p3 4, p3 5, p3 6, p3 7, p3 8} := by
  decide +kernel

private lemma classify_pair3 {F : Finset Block} (h : Cover F)
    (h1 : At F 0 1 rep1) (h2 : At F 4 5 (c2 0)) :
    ∃ cs ∈ candidates3, At F 2 7 cs := by
  obtain ⟨t1, ht1, ht1_a, ht1_d, hc1⟩ := h1
  obtain ⟨t2, ht2, ht2_a, ht2_d, hc2⟩ := h2
  obtain ⟨u, ⟨hu, hu_a, hu_d⟩, _⟩ := h.2.2.2.1 (Sum.inl (2 : Fin 8)) (Sum.inl (7 : Fin 8))
    (by decide) (by decide +kernel)
  have hu6 := forced_six h hu (by decide : (2 : Fin 8) ≠ 7) hu_a hu_d
  have hleft : u.filter (fun r => r.isLeft) = {Sum.inl 2, Sum.inl 7} := by
    apply (eq_of_subset_of_card_le (s := ({Sum.inl 2, Sum.inl 7} : Block)) ?_ ?_).symm
    · simp [insert_subset_iff, hu_a, hu_d]
    · rw [card_pair (by decide : (Sum.inl (2 : Fin 8) : Row) ≠ Sum.inl 7)]
      have hw := block_weight h hu
      omega
  have hright : (u.filter (fun r => r.isRight)).card = 4 := by
    have hsplit := card_filter_add_card_filter_not (s := u) (fun r : Row => r.isLeft = true)
    have heq : u.filter (fun r => ¬r.isLeft = true) = u.filter (fun r => r.isRight) := by
      ext r; cases r <;> simp
    rw [hleft, heq, card_pair (by decide : (Sum.inl (2 : Fin 8) : Row) ≠ Sum.inl 7), hu6] at hsplit
    omega
  have hcc : (Chords u).card = 4 := by
    rw [Chords, card_image_of_injOn, hright]
    intro r hr s hs heq
    cases r with
    | inl i => simp at hr
    | inr r =>
      cases s with
      | inl i => simp at hs
      | inr s => exact congrArg Sum.inr (Subtype.ext heq)
  have hsep {c : Finset P} (hc : c ∈ Chords u) : Disjoint c (star 2 ∪ star 7) := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc
    apply disjoint_left.mpr
    intro x hxr hx
    rcases mem_union.mp hx with hx | hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu_a (by simp)) hxr hx
    · exact disjoint_left.mp (unique_row_disjoint h hu hr hu_d (by simp)) hxr hx
  have hne1 : u ≠ t1 := by
    intro eq
    subst eq
    have hmem : (Sum.inl 2 : Row) ∈ u.filter (fun r => r.isLeft) := mem_filter.mpr ⟨hu_a, rfl⟩
    have ht1_6 := forced_six h ht1 (by decide : (0 : Fin 8) ≠ 1) ht1_a ht1_d
    have hleft1 : u.filter (fun r => r.isLeft) = {Sum.inl 0, Sum.inl 1} := by
      apply (eq_of_subset_of_card_le (s := ({Sum.inl 0, Sum.inl 1} : Block)) ?_ ?_).symm
      · simp [insert_subset_iff, ht1_a, ht1_d]
      · rw [card_pair (by decide : (Sum.inl (0 : Fin 8) : Row) ≠ Sum.inl 1)]
        have hw := block_weight h ht1
        omega
    rw [hleft1] at hmem
    exact (by decide : (Sum.inl 2 : Row) ∉ ({Sum.inl 0, Sum.inl 1} : Block)) hmem
  have hne2 : u ≠ t2 := by
    intro eq
    subst eq
    have hmem : (Sum.inl 2 : Row) ∈ u.filter (fun r => r.isLeft) := mem_filter.mpr ⟨hu_a, rfl⟩
    have ht2_6 := forced_six h ht2 (by decide : (4 : Fin 8) ≠ 5) ht2_a ht2_d
    have hleft2 : u.filter (fun r => r.isLeft) = {Sum.inl 4, Sum.inl 5} := by
      apply (eq_of_subset_of_card_le (s := ({Sum.inl 4, Sum.inl 5} : Block)) ?_ ?_).symm
      · simp [insert_subset_iff, ht2_a, ht2_d]
      · rw [card_pair (by decide : (Sum.inl (4 : Fin 8) : Row) ≠ Sum.inl 5)]
        have hw := block_weight h ht2
        omega
    rw [hleft2] at hmem
    exact (by decide : (Sum.inl 2 : Row) ∉ ({Sum.inl 4, Sum.inl 5} : Block)) hmem
  have hov1 : (Chords u ∩ rep1).card ≤ 1 := by
    rw [← hc1]
    have hsub : Chords u ∩ Chords t1 ⊆ (u ∩ t1).image row := by
      intro c hc
      rw [mem_inter] at hc
      obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc.1
      obtain ⟨s, hs, hse⟩ := chord_mem.mp hc.2
      have hrs : r = s := Subtype.ext hse.symm
      subst hrs
      exact mem_image.mpr ⟨Sum.inr r, mem_inter.mpr ⟨hr, hs⟩, rfl⟩
    exact (card_le_card hsub).trans ((card_image_le).trans (h.2.2.1 u hu t1 ht1 hne1))
  have hov2 : (Chords u ∩ c2 0).card ≤ 1 := by
    rw [← hc2]
    have hsub : Chords u ∩ Chords t2 ⊆ (u ∩ t2).image row := by
      intro c hc
      rw [mem_inter] at hc
      obtain ⟨r, hr, rfl⟩ := chord_mem.mp hc.1
      obtain ⟨s, hs, hse⟩ := chord_mem.mp hc.2
      have hrs : r = s := Subtype.ext hse.symm
      subst hrs
      exact mem_image.mpr ⟨Sum.inr r, mem_inter.mpr ⟨hr, hs⟩, rfl⟩
    exact (card_le_card hsub).trans ((card_image_le).trans (h.2.2.1 u hu t2 ht2 hne2))
  refine ⟨Chords u, ?_, u, hu, hu_a, hu_d, rfl⟩
  apply mem_filter.mpr
  constructor
  · apply mem_powersetCard.mpr
    refine ⟨?_, hcc⟩
    intro c hc
    obtain ⟨r, _, rfl⟩ := chord_mem.mp hc
    exact mem_filter.mpr ⟨r.property, hsep hc⟩
  · refine ⟨?_, hov1, hov2⟩
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      obtain ⟨r, _, rfl⟩ := chord_mem.mp hc
      exact mem_sdiff.mpr ⟨row_subset (Sum.inr r) hxc, disjoint_left.mp (hsep hc) hxc⟩
    · intro hx
      obtain ⟨hs, hnot⟩ := mem_sdiff.mp hx
      obtain ⟨r, ⟨hr, hxr⟩, _⟩ := h.2.1 u hu x hs
      cases r with
      | inl i =>
        have hl : (Sum.inl i : Row) ∈ u.filter (fun r => r.isLeft) := mem_filter.mpr ⟨hr, rfl⟩
        rw [hleft, mem_insert, mem_singleton] at hl
        rcases hl with heq | heq
        · cases heq; exact (hnot (mem_union_left _ hxr)).elim
        · cases heq; exact (hnot (mem_union_right _ hxr)).elim
      | inr c =>
        exact mem_biUnion.mpr ⟨c.val, chord_mem.mpr ⟨c, hr, rfl⟩, hxr⟩

private def ExcludePair3Pair (k1 k2 : Fin 9) : Prop :=
  ¬ ∃ F : Finset Block, Cover F ∧ At F 0 1 rep1 ∧ At F 4 5 (c2 0) ∧
    (At F 2 7 (p3 k1) ∨ At F 2 7 (p3 k2))

private def ExcludePair3Triple (k1 k2 k3 : Fin 9) : Prop :=
  ¬ ∃ F : Finset Block, Cover F ∧ At F 0 1 rep1 ∧ At F 4 5 (c2 0) ∧
    (At F 2 7 (p3 k1) ∨ At F 2 7 (p3 k2) ∨ At F 2 7 (p3 k3))

/-- Symmetry-reduced (2, 7) orbits 1 and 6 (sorted #1, #7). -/
def H1 : Prop := ExcludePair3Pair 1 6

/-- Symmetry-reduced (2, 7) orbits 0 (covering #4 via moveA) and 2 (sorted #0/#4, #2). -/
def H2 : Prop := ExcludePair3Pair 0 2

/-- Symmetry-reduced (2, 7) orbits 5 and 7 (sorted #6, #8). -/
def H3 : Prop := ExcludePair3Pair 5 7

/-- Symmetry-reduced (2, 7) orbits 3, 8, and 4 (sorted #3, #9, #5). -/
def H4 : Prop := ExcludePair3Triple 3 8 4

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  change ¬ ∃ F : Finset Block, Cover F ∧ At F 0 1 rep1 ∧ At F 4 5 (c2 0)
  rintro ⟨F, hcov, hat1, hat2⟩
  have reflect1 (hm : At F 0 1 rep1) : At (moveFamily F) 0 1 rep1 := by
    have h' := at_comm (move_at hm)
    rw [show moveA 1 = 0 by decide, show moveA 0 = 1 by decide] at h'
    rwa [moveChords_rep1] at h'
  have reflect2 (hm : At F 4 5 (c2 0)) : At (moveFamily F) 4 5 (c2 0) := by
    have h' := at_comm (move_at hm)
    rw [show moveA 5 = 4 by decide, show moveA 4 = 5 by decide] at h'
    rwa [moveChords_c2_0] at h'
  have reflect3 (hm : At F 2 7 (moveChords (p3 0))) : At (moveFamily F) 2 7 (p3 0) := by
    have h' := at_comm (move_at hm)
    rw [show moveA 7 = 2 by decide, show moveA 2 = 7 by decide] at h'
    rwa [moveChords_involutive] at h'
  obtain ⟨cs, hcs, hat3⟩ := classify_pair3 hcov hat1 hat2
  rw [table_pair3] at hcs
  simp only [mem_insert, mem_singleton] at hcs
  rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2 ⟨F, hcov, hat1, hat2, Or.inl hat3⟩
  · exact h1 ⟨F, hcov, hat1, hat2, Or.inl hat3⟩
  · exact h2 ⟨F, hcov, hat1, hat2, Or.inr hat3⟩
  · exact h4 ⟨F, hcov, hat1, hat2, Or.inl hat3⟩
  · exact h2 ⟨moveFamily F, move_cover hcov, reflect1 hat1, reflect2 hat2, Or.inl (reflect3 hat3)⟩
  · exact h4 ⟨F, hcov, hat1, hat2, Or.inr (Or.inr hat3)⟩
  · exact h3 ⟨F, hcov, hat1, hat2, Or.inl hat3⟩
  · exact h1 ⟨F, hcov, hat1, hat2, Or.inr hat3⟩
  · exact h3 ⟨F, hcov, hat1, hat2, Or.inr hat3⟩
  · exact h4 ⟨F, hcov, hat1, hat2, Or.inr (Or.inl hat3)⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
