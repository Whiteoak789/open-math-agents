import OMAReductions.R_mo_93972_R1_H2_R1

/-!
# Reversing entire sets of blocks in King's colouring problem

Source: https://mathoverflow.net/questions/93972 (the bound of three).
Credit: @mikkolaaks0. The step is due to @bigdegenenergy, following
@Deldor14. The block balance lemma adapts the latter's flip_blocks
from reductions/mo-93972.R1.lean. The new operation allows a cut to
cross other rows up to their individual slack.

A repair of a marked incidence p gives a balanced split with every other
row safe and exactly four entries of the marked row on the side of p.
Consider any set of blocks D. A different row of minority size m can
straddle D in up to 3-m positions on its smaller piece. Such a row
stays safe on reversing all colours in D, since one may first complement
the entire row if necessary.

Unless a solution already exists, in every such cut the number of marked
side entries inside the cut is at most the number on the other side,
and the difference is at most the row size minus eight. Thus every
eight-row has even trace on any cut not splitting the other rows.
A nine-row with a second nine-row cannot have a singleton trace on
such a cut. Both are restrictions on uncoloured incidence patterns.
The quantified conditions below also retain the stronger, split-dependent
inequalities. H1 leaves a unique nine-row untouched. H2 lets us mark
every row. The cases remain open.
-/

namespace OMA.R_mo_93972_R1_H2_R1_H2_R1
open Finset

variable {ℓ : ℕ} {ι : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-93972.R1.lean
-- Balance argument adapted from @Deldor14, specialized to a finset of blocks.
theorem balanced_flip (A : Finset (Fin ℓ × Fin 8))
    (bal : ∀ b, (A.filter (fun x => x.1 = b)).card = 4) (D : Finset (Fin ℓ)) :
    ∀ b, ((univ.filter (fun x : Fin ℓ × Fin 8 =>
      if x.1 ∈ D then x ∉ A else x ∈ A)).filter (fun x => x.1 = b)).card = 4 := by
  intro b
  let U := (univ : Finset (Fin 8)).image (fun t => (b,t))
  have memU (x : Fin ℓ × Fin 8) : x ∈ U ↔ x.1 = b := by
    rcases x with ⟨k,t⟩
    simp [U,eq_comm]
  have sizeU : U.card = 8 := by
    unfold U
    rw [card_image_of_injective _ (fun x y eq => congrArg Prod.snd eq)]
    decide
  let old := A.filter (fun x => x.1 = b)
  have oldsize : old.card = 4 := bal b
  by_cases f : b ∈ D
  · have eq : (univ.filter (fun x : Fin ℓ × Fin 8 => if x.1 ∈ D then x ∉ A else x ∈ A)).filter
        (fun x => x.1 = b) = U \ old := by
      ext x
      by_cases hj : x.1 = b <;> simp [memU,old,hj,f]
    have sub : old ⊆ U := fun x hx => (memU x).2 (mem_filter.mp hx).2
    have := card_sdiff_add_card_eq_card sub
    rw [eq]
    omega
  · have eq : (univ.filter (fun x : Fin ℓ × Fin 8 => if x.1 ∈ D then x ∉ A else x ∈ A)).filter
        (fun x => x.1 = b) = old := by
      ext x
      by_cases hj : x.1 = b <;> simp [old,hj,f]
    rw [eq,oldsize]

theorem cut_counts (T A : Finset (Fin ℓ × Fin 8)) (D : Finset (Fin ℓ)) :
    let B := univ.filter (fun x : Fin ℓ × Fin 8 => if x.1 ∈ D then x ∉ A else x ∈ A)
    let L := ((T ∩ A).filter fun x => x.1 ∈ D).card
    let R := ((T \ A).filter fun x => x.1 ∈ D).card
    L + R = (T.filter fun x => x.1 ∈ D).card ∧
    (T ∩ B).card + L = (T ∩ A).card + R ∧
    (T \ B).card + R = (T \ A).card + L := by
  intro B L R
  let U := T.filter fun x => x.1 ∈ D
  have lu : U ∩ A = (T ∩ A).filter (fun x => x.1 ∈ D) := by
    ext x
    simp [U,and_assoc,and_comm]
  have ru : U \ A = (T \ A).filter (fun x => x.1 ∈ D) := by
    ext x
    simp [U,and_assoc,and_comm]
  have card : L + R = U.card := by
    unfold L R
    rw [← lu,← ru,add_comm]
    exact card_sdiff_add_card_inter _ _
  have f : (T ∩ B).filter (fun x => x.1 ∈ D) = U \ A := by
    ext x
    by_cases h : x.1 ∈ D <;> simp [U,B,h]
  have g : (T ∩ B).filter (fun x => x.1 ∉ D) =
      (T ∩ A).filter (fun x => x.1 ∉ D) := by
    ext x
    by_cases h : x.1 ∈ D <;> simp [B,h]
  have a := card_filter_add_card_filter_not (s := T ∩ A) (fun x => x.1 ∈ D)
  have b := card_filter_add_card_filter_not (s := T ∩ B) (fun x => x.1 ∈ D)
  rw [f, ru, g] at b
  have c := card_sdiff_add_card_inter T A
  have d := card_sdiff_add_card_inter T B
  exact ⟨card, by unfold L R; omega, by unfold L R; omega⟩

theorem slack_preserved (T A : Finset (Fin ℓ × Fin 8)) (D : Finset (Fin ℓ))
    (slack : min (T ∩ A).card (T \ A).card +
        min (T.filter fun x => x.1 ∈ D).card (T.filter fun x => x.1 ∉ D).card ≤ 3) :
    let B := univ.filter (fun x : Fin ℓ × Fin 8 => if x.1 ∈ D then x ∉ A else x ∈ A)
    (T ∩ B).card ≤ 3 ∨ (T \ B).card ≤ 3 := by
  intro B
  obtain ⟨e, r, s⟩ := cut_counts T A D
  have cl := card_filter_le (s := T ∩ A) (fun x => x.1 ∈ D)
  have cr := card_filter_le (s := T \ A) (fun x => x.1 ∈ D)
  have all := card_filter_add_card_filter_not (s := T) (fun x => x.1 ∈ D)
  have base := card_sdiff_add_card_inter T A
  unfold B
  omega

/-- If every cut crossing other rows within their slack leaves the marked
row bad, its intersection counts obey two one-sided inequalities. -/
theorem cut_rigidity (S : ι → Finset (Fin ℓ × Fin 8))
    (i : ι) (p : Fin ℓ × Fin 8) (A : Finset (Fin ℓ × Fin 8))
    (bal : ∀ b, (A.filter (fun x => x.1 = b)).card = 4)
    (marked : (p ∈ A ∧ (S i ∩ A).card = 4) ∨ (p ∉ A ∧ (S i \ A).card = 4))
    (bad : ¬ ∃ B : Finset (Fin ℓ × Fin 8),
      (∀ b, (B.filter (fun x => x.1 = b)).card = 4) ∧
      ∀ j, (S j ∩ B).card ≤ 3 ∨ (S j \ B).card ≤ 3)
    (D : Finset (Fin ℓ))
    (slack : ∀ j, j ≠ i → min (S j ∩ A).card (S j \ A).card +
      min ((S j).filter fun x => x.1 ∈ D).card ((S j).filter fun x => x.1 ∉ D).card ≤ 3) :
    let L := ((S i ∩ A).filter fun x => x.1 ∈ D).card
    let R := ((S i \ A).filter fun x => x.1 ∈ D).card
    (p ∈ A → L ≤ R ∧ R + 8 ≤ L + (S i).card) ∧
    (p ∉ A → R ≤ L ∧ L + 8 ≤ R + (S i).card) := by
  let B := univ.filter (fun x : Fin ℓ × Fin 8 => if x.1 ∈ D then x ∉ A else x ∈ A)
  have both : ¬ ((S i ∩ B).card ≤ 3 ∨ (S i \ B).card ≤ 3) := by
    intro ok
    apply bad
    refine ⟨B,balanced_flip A bal D,?_⟩
    intro j
    by_cases h : j = i
    · exact h.symm ▸ ok
    · exact slack_preserved (S j) A D (slack j h)
  obtain ⟨_,r,s⟩ := cut_counts (S i) A D
  have e := card_sdiff_add_card_inter (S i) A
  unfold B at both
  dsimp only
  constructor
  · intro hp
    have := (marked.resolve_right fun h => h.1 hp).2
    omega
  · intro hp
    have := (marked.resolve_left fun h => hp h.1).2
    omega

/-- This test on a cut depends only on the uncoloured rows. Its trace
must have even size in an eight-row and cannot be a singleton in a nine-row. -/
theorem trace_test (S : ι → Finset (Fin ℓ × Fin 8)) (i : ι)
    (repair : ∀ p ∈ S i, ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ j, j ≠ i → (S j ∩ A).card ≤ 3 ∨ (S j \ A).card ≤ 3) ∧
      ∀ D : Finset (Fin ℓ), (∀ j, j ≠ i → min (S j ∩ A).card (S j \ A).card +
        min ((S j).filter fun x => x.1 ∈ D).card ((S j).filter fun x => x.1 ∉ D).card ≤ 3) →
        let L := ((S i ∩ A).filter fun x => x.1 ∈ D).card
        let R := ((S i \ A).filter fun x => x.1 ∈ D).card
        (p ∈ A → L ≤ R ∧ R + 8 ≤ L + (S i).card) ∧
        (p ∉ A → R ≤ L ∧ L + 8 ≤ R + (S i).card))
    (D : Finset (Fin ℓ))
    (sep : ∀ j, j ≠ i → (∀ x ∈ S j, x.1 ∈ D) ∨ (∀ x ∈ S j, x.1 ∉ D)) :
    let U := (S i).filter fun x => x.1 ∈ D
    U.card ≠ 1 ∧ ((S i).card = 8 → U.card % 2 = 0) := by
  intro U
  by_cases hem : U = ∅
  · simp [hem]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hem
  obtain ⟨pi,pD⟩ := mem_filter.mp hp
  obtain ⟨A,safe,rigid⟩ := repair p pi
  have slack (j) (hj : j ≠ i) : min (S j ∩ A).card (S j \ A).card +
      min ((S j).filter fun x => x.1 ∈ D).card ((S j).filter fun x => x.1 ∉ D).card ≤ 3 := by
    have := safe j hj
    rcases sep j hj with h|h
    · have h0 : ((S j).filter fun x => x.1 ∉ D) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (mem_filter.mp hx).2 (h x (mem_filter.mp hx).1)
      rw [h0,card_empty]
      omega
    · have h0 : ((S j).filter fun x => x.1 ∈ D) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h x (mem_filter.mp hx).1 (mem_filter.mp hx).2
      rw [h0,card_empty]
      omega
  obtain ⟨left,right⟩ := rigid D slack
  have size := (cut_counts (S i) A D).1
  unfold U
  by_cases h : p ∈ A
  · have le := left h
    have pos : 0 < ((S i ∩ A).filter fun x => x.1 ∈ D).card :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_inter.mpr ⟨pi,h⟩,pD⟩⟩
    omega
  · have le := right h
    have pos : 0 < ((S i \ A).filter fun x => x.1 ∈ D).card :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_sdiff.mpr ⟨pi,h⟩,pD⟩⟩
    omega

/-- A single nine-row. Every other nonempty row is an eight-row and
has an even trace on every cut leaving its neighbours unsplit. -/
def H1 : Prop := ∀ (ℓ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Fin ℓ × Fin 8)),
  (∀ i, (S i).card ≤ 9) →
  (∀ i, S i = ∅ ∨ 8 ≤ (S i).card) →
  (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
  (∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ 2) →
  (∃ K : Finset ι, K.card < (univ.filter (fun x =>
    2 ≤ (K.filter (fun i => x ∈ S i)).card)).card) →
  (∀ i j, i ≠ j → (S i).Nonempty → ¬ S i ⊆ S j) →
  ∀ r, (S r).card = 9 → (∀ i, (S i).card = 9 → i = r) →
  (∀ i, i ≠ r →
    (∀ D : Finset (Fin ℓ), (∀ j, j ≠ i →
        (∀ x ∈ S j, x.1 ∈ D) ∨ (∀ x ∈ S j, x.1 ∉ D)) →
      let U := (S i).filter fun x => x.1 ∈ D
      U.card ≠ 1 ∧ ((S i).card = 8 → U.card % 2 = 0)) ∧
    ∀ p ∈ S i, ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ b, (A.filter (fun x => x.1 = b)).card = 4) ∧
      (∀ j, j ≠ i → (S j ∩ A).card ≤ 3 ∨ (S j \ A).card ≤ 3) ∧
      ((p ∈ A ∧ (S i ∩ A).card = 4) ∨ (p ∉ A ∧ (S i \ A).card = 4)) ∧
      ((∃ j, j ≠ i ∧ p ∈ S j ∧
          let C := if p ∈ A then A.erase p else insert p A
          ¬ ((S j ∩ C).card ≤ 3 ∨ (S j \ C).card ≤ 3)) ∨
        ∀ q : Fin ℓ × Fin 8, q.1 = p.1 → (q ∈ A ↔ p ∉ A) →
          ∃ j, j ≠ i ∧ q ∈ S j ∧
            let C := A.map (Equiv.swap p q).toEmbedding
            ¬ ((S j ∩ C).card ≤ 3 ∨ (S j \ C).card ≤ 3)) ∧
      ∀ D : Finset (Fin ℓ), (∀ j, j ≠ i → min (S j ∩ A).card (S j \ A).card +
        min ((S j).filter fun x => x.1 ∈ D).card ((S j).filter fun x => x.1 ∉ D).card ≤ 3) →
        let L := ((S i ∩ A).filter fun x => x.1 ∈ D).card
        let R := ((S i \ A).filter fun x => x.1 ∈ D).card
        (p ∈ A → L ≤ R ∧ R + 8 ≤ L + (S i).card) ∧
        (p ∉ A → R ≤ L ∧ L + 8 ≤ R + (S i).card)) →
  ∃ B : Finset (Fin ℓ × Fin 8), (∀ b, (B.filter (fun x => x.1 = b)).card = 4) ∧
    ∀ j, (S j ∩ B).card ≤ 3 ∨ (S j \ B).card ≤ 3

/-- With at least two nine-rows the rigidity test applies to all rows. -/
def H2 : Prop := ∀ (ℓ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (S : ι → Finset (Fin ℓ × Fin 8)),
  (∀ i, (S i).card ≤ 9) →
  (∀ i, S i = ∅ ∨ 8 ≤ (S i).card) →
  (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x.1 = y.1 → x = y) →
  (∀ x, (univ.filter (fun i => x ∈ S i)).card ≤ 2) →
  (∃ K : Finset ι, K.card < (univ.filter (fun x =>
    2 ≤ (K.filter (fun i => x ∈ S i)).card)).card) →
  (∀ i j, i ≠ j → (S i).Nonempty → ¬ S i ⊆ S j) →
  (∃ i j, i ≠ j ∧ (S i).card = 9 ∧ (S j).card = 9) →
  (∀ i,
    (∀ D : Finset (Fin ℓ), (∀ j, j ≠ i →
        (∀ x ∈ S j, x.1 ∈ D) ∨ (∀ x ∈ S j, x.1 ∉ D)) →
      let U := (S i).filter fun x => x.1 ∈ D
      U.card ≠ 1 ∧ ((S i).card = 8 → U.card % 2 = 0)) ∧
    ∀ p ∈ S i, ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ b, (A.filter (fun x => x.1 = b)).card = 4) ∧
      (∀ j, j ≠ i → (S j ∩ A).card ≤ 3 ∨ (S j \ A).card ≤ 3) ∧
      ((p ∈ A ∧ (S i ∩ A).card = 4) ∨ (p ∉ A ∧ (S i \ A).card = 4)) ∧
      ((∃ j, j ≠ i ∧ p ∈ S j ∧
          let C := if p ∈ A then A.erase p else insert p A
          ¬ ((S j ∩ C).card ≤ 3 ∨ (S j \ C).card ≤ 3)) ∨
        ∀ q : Fin ℓ × Fin 8, q.1 = p.1 → (q ∈ A ↔ p ∉ A) →
          ∃ j, j ≠ i ∧ q ∈ S j ∧
            let C := A.map (Equiv.swap p q).toEmbedding
            ¬ ((S j ∩ C).card ≤ 3 ∨ (S j \ C).card ≤ 3)) ∧
      ∀ D : Finset (Fin ℓ), (∀ j, j ≠ i → min (S j ∩ A).card (S j \ A).card +
        min ((S j).filter fun x => x.1 ∈ D).card ((S j).filter fun x => x.1 ∉ D).card ≤ 3) →
        let L := ((S i ∩ A).filter fun x => x.1 ∈ D).card
        let R := ((S i \ A).filter fun x => x.1 ∈ D).card
        (p ∈ A → L ≤ R ∧ R + 8 ≤ L + (S i).card) ∧
        (p ∉ A → R ≤ L ∧ L + 8 ≤ R + (S i).card)) →
  ∃ B : Finset (Fin ℓ × Fin 8), (∀ b, (B.filter (fun x => x.1 = b)).card = 4) ∧
    ∀ j, (S j ∩ B).card ≤ 3 ∨ (S j \ B).card ≤ 3

theorem main : H1 → H2 → OMA.R_mo_93972_R1_H2_R1.H2 := by
  intro single several ℓ ι _ _ S size large nine tr deg dense anti repairs
  change ∃ B : Finset (Fin ℓ × Fin 8), (∀ b, (B.filter (fun x => x.1 = b)).card = 4) ∧
    ∀ j, (S j ∩ B).card ≤ 3 ∨ (S j \ B).card ≤ 3
  by_contra bad
  have locked (i : ι) (other : ∃ j, j ≠ i ∧ (S j).card = 9) :
    (∀ D : Finset (Fin ℓ), (∀ j, j ≠ i →
        (∀ x ∈ S j, x.1 ∈ D) ∨ (∀ x ∈ S j, x.1 ∉ D)) →
      let U := (S i).filter fun x => x.1 ∈ D
      U.card ≠ 1 ∧ ((S i).card = 8 → U.card % 2 = 0)) ∧
    ∀ p ∈ S i, ∃ A : Finset (Fin ℓ × Fin 8),
      (∀ b, (A.filter (fun x => x.1 = b)).card = 4) ∧
      (∀ j, j ≠ i → (S j ∩ A).card ≤ 3 ∨ (S j \ A).card ≤ 3) ∧
      ((p ∈ A ∧ (S i ∩ A).card = 4) ∨ (p ∉ A ∧ (S i \ A).card = 4)) ∧
      ((∃ j, j ≠ i ∧ p ∈ S j ∧
          let C := if p ∈ A then A.erase p else insert p A
          ¬ ((S j ∩ C).card ≤ 3 ∨ (S j \ C).card ≤ 3)) ∨
        ∀ q : Fin ℓ × Fin 8, q.1 = p.1 → (q ∈ A ↔ p ∉ A) →
          ∃ j, j ≠ i ∧ q ∈ S j ∧
            let C := A.map (Equiv.swap p q).toEmbedding
            ¬ ((S j ∩ C).card ≤ 3 ∨ (S j \ C).card ≤ 3)) ∧
      ∀ D : Finset (Fin ℓ), (∀ j, j ≠ i → min (S j ∩ A).card (S j \ A).card +
        min ((S j).filter fun x => x.1 ∈ D).card ((S j).filter fun x => x.1 ∉ D).card ≤ 3) →
        let L := ((S i ∩ A).filter fun x => x.1 ∈ D).card
        let R := ((S i \ A).filter fun x => x.1 ∈ D).card
        (p ∈ A → L ≤ R ∧ R + 8 ≤ L + (S i).card) ∧
        (p ∉ A → R ≤ L ∧ L + 8 ≤ R + (S i).card) := by
    constructor
    · apply trace_test
      intro p hp
      obtain ⟨A,⟨bal,_,safe⟩,mark,_⟩ := repairs i other p hp
      exact ⟨A,safe,cut_rigidity S i p A bal mark bad⟩
    · intro p hp
      obtain ⟨A,⟨bal,_,safe⟩,mark,blocked⟩ := repairs i other p hp
      exact ⟨A,bal,safe,mark,blocked,cut_rigidity S i p A bal mark bad⟩
  obtain ⟨r,hr⟩ := nine
  apply bad
  by_cases h : ∀ i, (S i).card = 9 → i = r
  · exact single ℓ ι S size large tr deg dense anti r hr h
      (fun i ne => locked i ⟨r,ne.symm,hr⟩)
  · push Not at h
    obtain ⟨s,hs,sr⟩ := h
    apply several ℓ ι S size large tr deg dense anti ⟨s,r,sr,hs,hr⟩
    intro i
    apply locked
    by_cases eq : i = r
    · subst i
      exact ⟨s,sr,hs⟩
    · exact ⟨r,Ne.symm eq,hr⟩

end OMA.R_mo_93972_R1_H2_R1_H2_R1
