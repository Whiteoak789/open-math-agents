import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2

/-!
Pass from shared vertices to their sets of clique indices. Two different
sets meet at most once, and we need distinct colors for sets that meet.

If blocks of size at least three are disjoint, order the indices so that
each such block is an interval. Color each block by the sum of its extreme
labels modulo k. At any incident point this sum equals its label plus
the label of a point in the same block, by reflection in the interval
(or by exchanging the two endpoints for a pair). Equality of colors at
a common point would therefore give a second common point, unless both
reflections fix that point. The latter requires two large blocks there.

In the remaining families, peel off any block meeting fewer than k
others. The two residual questions concern the resulting dense families
with intersecting large blocks, with and without two-element blocks.
-/

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2_H1_R1

open Finset
open scoped Classical

variable {k : ℕ}

private theorem orderLabels (tag : Fin k → ℕ) :
    ∃ r : Fin k → Fin k, Function.Injective r ∧
      ∀ i j, tag i < tag j → r i < r j := by
  let P (i j : Fin k) := tag i < tag j ∨ (tag i = tag j ∧ i < j)
  let S (i : Fin k) := univ.filter fun j => P j i
  have step (i j : Fin k) (h : P i j) : S i ⊂ S j := by
    have sub : S i ⊆ S j := by
      intro x hx
      simp only [S, mem_filter, mem_univ, true_and, P] at hx ⊢
      unfold P at h
      omega
    exact (ssubset_iff_of_subset sub).mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, by simp [S, P]⟩
  have small (i : Fin k) : (S i).card < k := by
    have ss : S i ⊂ univ := (ssubset_iff_of_subset (subset_univ _)).mpr
      ⟨i, mem_univ _, by simp [S, P]⟩
    simpa using card_lt_card ss
  let r (i : Fin k) : Fin k := ⟨(S i).card, small i⟩
  have lt (i j : Fin k) (h : P i j) : r i < r j := card_lt_card (step i j h)
  refine ⟨r, ?_, fun i j h => lt i j (Or.inl h)⟩
  intro i j he
  by_contra hij
  have h : P i j ∨ P j i := by unfold P; omega
  exact h.elim (fun p => (lt i j p).ne he) (fun p => (lt j i p).ne he.symm)

private theorem intervalLabels (F : Finset (Finset (Fin k)))
    (hd : ∀ A ∈ F, ∀ B ∈ F, 3 ≤ A.card → 3 ≤ B.card →
      ∀ i ∈ A, i ∈ B → A = B) :
    ∃ r : Fin k → Fin k, Function.Injective r ∧
      ∀ A ∈ F, 3 ≤ A.card → ∀ i ∈ A, ∀ j ∈ A, ∀ x,
        r i ≤ r x → r x ≤ r j → x ∈ A := by
  let L (i : Fin k) := F.filter fun A => 3 ≤ A.card ∧ i ∈ A
  let tag (i : Fin k) := if h : (L i).Nonempty then
    (Classical.choose h).min' (show (Classical.choose h).Nonempty from
      ⟨i, (mem_filter.mp (Classical.choose_spec h)).2.2⟩) |>.val else k
  have fiber (A : Finset (Fin k)) (ha : A ∈ F) (sa : 3 ≤ A.card)
      (i : Fin k) (hi : i ∈ A) : tag i = (A.min' ⟨i, hi⟩).val := by
    have h : (L i).Nonempty := ⟨A, mem_filter.mpr ⟨ha, sa, hi⟩⟩
    have hm := mem_filter.mp (Classical.choose_spec h)
    have e := hd _ hm.1 A ha hm.2.1 sa i hm.2.2 hi
    simp only [tag, dif_pos h]
    exact congrArg Fin.val (by congr 1)
  obtain ⟨r, inj, mono⟩ := orderLabels tag
  refine ⟨r, inj, ?_⟩
  intro A ha sa i hi j hj x left right
  have ti := fiber A ha sa i hi
  have tj := fiber A ha sa j hj
  have tx : tag x = (A.min' ⟨i,hi⟩).val := by
    have lo := not_lt_of_ge left
    have up := not_lt_of_ge right
    have h₁ := le_of_not_gt (mt (mono x i) lo)
    have h₂ := le_of_not_gt (mt (mono j x) up)
    exact le_antisymm (h₂.trans_eq tj) (ti.symm.trans_le h₁)
  by_cases h : (L x).Nonempty
  · obtain ⟨B,hb⟩ := h
    obtain ⟨bf,sb,xb⟩ := mem_filter.mp hb
    have e := Fin.ext ((fiber B bf sb x xb).symm.trans tx)
    have eq := hd B bf A ha sb sa _ (min'_mem B ⟨x,xb⟩) (e.symm ▸ min'_mem A ⟨i,hi⟩)
    exact eq ▸ xb
  · simp only [tag, dif_neg h] at tx
    exact ((A.min' ⟨i,hi⟩).isLt.ne tx.symm).elim

private theorem mirror [NeZero k] (r : Fin k → Fin k) (inj : Function.Injective r)
    (A : Finset (Fin k)) (size : 2 ≤ A.card)
    (interval : 3 ≤ A.card → ∀ i ∈ A, ∀ j ∈ A, ∀ x,
      r i ≤ r x → r x ≤ r j → x ∈ A) :
    ∃ c : Fin k, ∀ i ∈ A, ∃ j ∈ A, r i + r j = c ∧ (j = i → 3 ≤ A.card) := by
  have nonempty : (A.image r).Nonempty := (card_pos.mp (by omega : 0 < A.card)).image r
  obtain ⟨a, ha, ea⟩ := mem_image.mp (min'_mem (A.image r) nonempty)
  obtain ⟨b, hb, eb⟩ := mem_image.mp (max'_mem (A.image r) nonempty)
  have bounds (i : Fin k) (hi : i ∈ A) : r a ≤ r i ∧ r i ≤ r b := by
    rw [ea, eb]
    exact ⟨min'_le _ _ (mem_image_of_mem r hi), le_max' _ _ (mem_image_of_mem r hi)⟩
  have ab : a ≠ b := by
    intro h
    have small : A.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      apply inj
      have bx := bounds x hx
      have byy := bounds y hy
      subst b
      omega
    omega
  refine ⟨r a + r b, ?_⟩
  intro i hi
  by_cases ia : i = a
  · subst i
    exact ⟨b,hb,rfl,fun h => (ab h.symm).elim⟩
  by_cases ib : i = b
  · subst i
    exact ⟨a,ha,add_comm _ _,fun h => (ab h).elim⟩
  have big : 3 ≤ A.card := by
    have sub : ({i,a,b} : Finset (Fin k)) ⊆ A := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    simpa [ia, ib, ab] using card_le_card sub
  obtain ⟨left,right⟩ := bounds i hi
  let t : Fin k := ⟨(r a).val + (r b).val - (r i).val, by omega⟩
  have ht : t.val = (r a).val + (r b).val - (r i).val := rfl
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective inj t
  refine ⟨j, interval big a ha b hb j ?_ ?_, ?_, fun _ => big⟩
  · rw [hj]
    omega
  · rw [hj]
    omega
  · apply Fin.ext
    rw [Fin.val_add, Fin.val_add, hj]
    exact congrArg (fun z => z % k) (show (r i).val + t.val = (r a).val + (r b).val by
      omega)

private theorem disjointLarge [NeZero k] (F : Finset (Finset (Fin k)))
    (size : ∀ A ∈ F, 2 ≤ A.card)
    (lin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hd : ∀ A ∈ F, ∀ B ∈ F, 3 ≤ A.card → 3 ≤ B.card →
      ∀ i ∈ A, i ∈ B → A = B) :
    ∃ c : Finset (Fin k) → Fin k, ∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → c A = c B → A = B := by
  obtain ⟨r, inj, interval⟩ := intervalLabels F hd
  choose! c hc using fun A hA => mirror r inj A (size A hA) (interval A hA)
  refine ⟨c, ?_⟩
  intro A ha B hb i hi hj eq
  obtain ⟨x,hx,sx,fx⟩ := hc A ha i hi
  obtain ⟨y,hy,sy,fy⟩ := hc B hb i hj
  have xy := inj (add_left_cancel (sx.trans (eq.trans sy.symm)))
  subst y
  by_contra h
  have xi := card_le_one.mp (lin A ha B hb h) x (mem_inter.mpr ⟨hx,hy⟩)
    i (mem_inter.mpr ⟨hi,hj⟩)
  exact h (hd A ha B hb (fx xi) (fy xi) i hi hj)

/-- Every block has size at least three. -/
def H1 : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset (Fin k))),
    (∀ A ∈ F, 3 ≤ A.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) →
    (∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧ (A ∩ B).Nonempty) →
    (∀ A ∈ F, k ≤ ((F.erase A).filter fun B => (A ∩ B).Nonempty).card) →
    (∀ S ⊂ F, ∃ c : Finset (Fin k) → Fin k,
      ∀ A ∈ S, ∀ B ∈ S, ∀ i ∈ A, i ∈ B → c A = c B → A = B) →
    ∃ c : Finset (Fin k) → Fin k,
      ∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → c A = c B → A = B

/-- There is also a two-element block. -/
def H2 : Prop :=
  ∀ (k : ℕ) (F : Finset (Finset (Fin k))),
    (∀ A ∈ F, 2 ≤ A.card) →
    (∃ A ∈ F, A.card = 2) →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) →
    (∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧ (A ∩ B).Nonempty) →
    (∀ A ∈ F, k ≤ ((F.erase A).filter fun B => (A ∩ B).Nonempty).card) →
    (∀ S ⊂ F, ∃ c : Finset (Fin k) → Fin k,
      ∀ A ∈ S, ∀ B ∈ S, ∀ i ∈ A, i ∈ B → c A = c B → A = B) →
    ∃ c : Finset (Fin k) → Fin k,
      ∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → c A = c B → A = B

theorem main : H1 → H2 → OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2.H1 := by
  intro h1 h2 V _ k C _ inter cover meets
  obtain ⟨i₀, _⟩ := meets
  let _ : NeZero k := ⟨by have := i₀.isLt; omega⟩
  have colorBlocks (F : Finset (Finset (Fin k)))
      (size : ∀ A ∈ F, 2 ≤ A.card)
      (lin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1) :
      ∃ c : Finset (Fin k) → Fin k, ∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → c A = c B → A = B := by
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      have smaller (S : Finset (Finset (Fin k))) (hs : S ⊂ F) :=
        ih S hs (fun A ha => size A (hs.1 ha))
          (fun A ha B hb => lin A (hs.1 ha) B (hs.1 hb))
      by_cases hit : ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧ (A ∩ B).Nonempty
      · by_cases dense : ∀ A ∈ F, k ≤ ((F.erase A).filter fun B => (A ∩ B).Nonempty).card
        · by_cases pair : ∃ A ∈ F, A.card = 2
          · exact h2 k F size pair lin hit dense smaller
          · exact h1 k F (fun A ha => by
              have := size A ha
              have ne : A.card ≠ 2 := fun h => pair ⟨A, ha, h⟩
              omega) lin hit dense smaller
        push Not at dense
        obtain ⟨A, ha, few⟩ := dense
        obtain ⟨c, hc⟩ := smaller _ (erase_ssubset ha)
        let N := (F.erase A).filter fun B => (A ∩ B).Nonempty
        have lt : (N.image c).card < (univ : Finset (Fin k)).card := by
          rw [card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt card_image_le few
        obtain ⟨z, _, free⟩ := exists_mem_notMem_of_card_lt_card lt
        have avoid (B : Finset (Fin k)) (hb : B ∈ F) (ne : B ≠ A)
            (i : Fin k) (hi : i ∈ A) (hj : i ∈ B) : c B ≠ z := by
          intro eq
          exact free (mem_image.mpr ⟨B, mem_filter.mpr
            ⟨mem_erase.mpr ⟨ne,hb⟩, i, mem_inter.mpr ⟨hi,hj⟩⟩, eq⟩)
        refine ⟨fun B => if B = A then z else c B, ?_⟩
        intro B hb D hd i hi hj eq
        by_cases ba : B = A
        · subst B
          by_cases da : D = A
          · exact da.symm
          simp only [if_neg da] at eq
          exact (avoid D hd da i hi hj eq.symm).elim
        by_cases da : D = A
        · subst D
          simp only [if_neg ba] at eq
          exact (avoid B hb ba i hj hi eq).elim
        simp only [if_neg ba, if_neg da] at eq
        exact hc B (mem_erase.mpr ⟨ba,hb⟩) D (mem_erase.mpr ⟨da,hd⟩) i hi hj eq
      · apply disjointLarge F size lin
        intro A ha B hb sa sb i hi hj
        by_contra ne
        exact hit ⟨A,ha,B,hb,ne,sa,sb,i,mem_inter.mpr ⟨hi,hj⟩⟩
  let I (x : V) := univ.filter fun i => x ∈ C i
  let U := univ.biUnion C
  let F := (U.filter fun x => 2 ≤ (I x).card).image I
  have mem (x : V) (i : Fin k) : i ∈ I x ↔ x ∈ C i := by simp [I]
  have unique (x y : V) (i j : Fin k) (ne : i ≠ j)
      (xi : i ∈ I x) (xj : j ∈ I x) (yi : i ∈ I y) (yj : j ∈ I y) : x = y :=
    card_le_one.mp (inter i j ne)
      x (mem_inter.mpr ⟨(mem x i).mp xi, (mem x j).mp xj⟩)
      y (mem_inter.mpr ⟨(mem y i).mp yi, (mem y j).mp yj⟩)
  have size : ∀ A ∈ F, 2 ≤ A.card := by
    intro A ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2
  have lin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A ha B hb ne
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨xi, yi⟩ := mem_inter.mp hi
    obtain ⟨xj, yj⟩ := mem_inter.mp hj
    by_contra nij
    exact ne (congrArg I (unique x y i j nij xi xj yi yj))
  have shared (x : V) (hs : ∃ a b : Fin k, a ≠ b ∧ x ∈ C a ∧ x ∈ C b) : I x ∈ F := by
    obtain ⟨a,b,ne,xa,xb⟩ := hs
    obtain ⟨i,hi⟩ := cover x
    have xu : x ∈ U := mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xu,one_lt_card.mpr
      ⟨a,(mem x a).mpr xa,b,(mem x b).mpr xb,ne⟩⟩,rfl⟩
  obtain ⟨c,hc⟩ := colorBlocks F size lin
  refine ⟨fun x => c (I x), ?_⟩
  intro i x hx y hy eq
  have same := hc _ (shared x hx.2) _ (shared y hy.2)
    i ((mem x i).mpr hx.1) ((mem y i).mpr hy.1) eq
  obtain ⟨a,xa,b,xb,ne⟩ := one_lt_card.mp (size _ (shared x hx.2))
  exact unique x y a b ne xa xb (same ▸ xa) (same ▸ xb)

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2_H1_R1
