import OMAReductions.R_arxiv_2306_10387_c2_R1_H1_R1

-- Credit: @mikkolaaks0
-- Source: D. Pálvölgyi and B. Patkós, arXiv:2306.10387, Definition 1.8,
-- Conjecture 1.9 and Appendix A. See also @hjamet on the corrected problem.
-- Two base coordinates with the same incidence column give a finite witness.
-- Duplicating one of them preserves all three possible patterns on the block:
-- empty, full, and mixed. A mixed test is represented by taking just one twin.

namespace OMA.R_arxiv_2306_10387_c2_R1_H1_R1_H2_R1
open OMA.S_arxiv_2306_10387_c2 Finset

/-- A single finite test. There is no bound to supply and no quantification
over all dimensions. The two distinguished coordinates lie in the base. -/
def H1 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] [Nonempty P], ¬ Subsingleton P →
  ∃ n N : ℕ, n ≤ N ∧ ∃ F : Finset (Finset (Fin N)),
    IsExternalSaturated P n F ∧ ∃ i j : Fin N, i ≠ j ∧ i.val < n ∧ j.val < n ∧
      ∀ X ∈ F, (i ∈ X ↔ j ∈ X)

/-- The small dimensions need only ordinary maximal families in a finite cube. -/
def H2 : Prop :=
  ∀ (P : Type) [PartialOrder P] [Finite P] [Nonempty P] (n : ℕ),
    ∃ F : Finset (Finset (Fin n)), ¬ ContainsCopy P F ∧
      ∀ X : Finset (Fin n), X ∉ F → ContainsCopy P (insert X F)

theorem transport_copy {P : Type} [PartialOrder P] {N M : ℕ}
    {F : Finset (Finset (Fin N))} {G : Finset (Finset (Fin M))}
    (f : Finset (Fin N) → Finset (Fin M))
    (hf : ∀ X ∈ F, f X ∈ G)
    (hs : ∀ X ∈ F, ∀ Y ∈ F, (f X ⊆ f Y ↔ X ⊆ Y))
    (h : ContainsCopy P F) : ContainsCopy P G := by
  obtain ⟨e, he⟩ := h
  let g : P ↪o Finset (Fin M) := OrderEmbedding.ofMapLEIff (fun p => f (e p))
    (fun p q => (hs _ (he p) _ (he q)).trans e.le_iff_le)
  exact ⟨g, fun p => hf _ (he p)⟩

private theorem addPoint {P : Type} [PartialOrder P] {N M : ℕ}
    {F : Finset (Finset (Fin N))} (E : Finset (Fin N) → Finset (Fin M))
    (hE : ∀ X Y, E X ⊆ E Y ↔ X ⊆ Y)
    {C : Finset (Fin N)} {Z : Finset (Fin M)}
    (hl : ∀ X ∈ F, E X ⊆ Z ↔ X ⊆ C)
    (hr : ∀ X ∈ F, Z ⊆ E X ↔ C ⊆ X)
    (hz : Z ∉ F.image E) (h : C ∉ F → ContainsCopy P (insert C F)) :
    ContainsCopy P (insert Z (F.image E)) := by
  have hc : C ∉ F := by
    intro ht
    have he := Finset.Subset.antisymm ((hl C ht).mpr (Subset.rfl)) ((hr C ht).mpr (Subset.rfl))
    exact hz (mem_image.mpr ⟨C, ht, he⟩)
  let f := fun X => if X = C then Z else E X
  have fc : f C = Z := if_pos rfl
  have fo : ∀ X ∈ F, f X = E X := by
    intro X hx
    exact if_neg (by rintro rfl; exact hc hx)
  refine transport_copy f ?_ ?_ (h hc)
  · intro X hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [fc]; exact mem_insert_self _ _
    · rw [fo X hx]; exact mem_insert_of_mem (mem_image_of_mem E hx)
  · intro X hx Y hy
    rcases mem_insert.mp hx with he | hx <;> rcases mem_insert.mp hy with hf | hy
    · rw [he, hf]; simp
    · rw [he, fc, fo Y hy]; exact hr Y hy
    · rw [hf, fc, fo X hx]; exact hl X hx
    · rw [fo X hx, fo Y hy]; exact hE X Y

private theorem smallCube : H2 := by
  intro P _ _ _ n
  classical
  let all : Finset (Finset (Finset (Fin n))) := univ.filter (fun F => ¬ ContainsCopy P F)
  have he : (∅ : Finset (Finset (Fin n))) ∈ all := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨e, h⟩
    exact notMem_empty _ (h (Classical.arbitrary P))
  obtain ⟨F, hF, hm⟩ := exists_max_image all card ⟨_, he⟩
  refine ⟨F, (mem_filter.mp hF).2, ?_⟩
  intro X hx
  by_contra hc
  have := hm (insert X F) (mem_filter.mpr ⟨mem_univ _, hc⟩)
  rw [card_insert_of_notMem hx] at this
  omega

/-- Replace a block of three bits with its maximum and minimum. Only
comparisons against old members, which are constant on the block, matter. -/
private theorem compress {N : ℕ} (i j : Fin N) (hne : i ≠ j)
    (Z : Finset (Fin (N+1))) :
    ∃ C : Finset (Fin N),
      (∀ k, k ≠ i → k ≠ j → (k ∈ C ↔ k.succ ∈ Z)) ∧
      ∀ X : Finset (Fin N), (i ∈ X ↔ j ∈ X) →
        let Q := fun k : Fin (N+1) => Fin.cases (motive := fun _ => Fin N) i id k ∈ X
        ((∀ k, Q k → k ∈ Z) ↔ X ⊆ C) ∧ ((∀ k ∈ Z, Q k) ↔ C ⊆ X) := by
  let top := (0 : Fin (N+1)) ∈ Z ∨ i.succ ∈ Z ∨ j.succ ∈ Z
  let bot := (0 : Fin (N+1)) ∈ Z ∧ i.succ ∈ Z ∧ j.succ ∈ Z
  classical
  let C := univ.filter (fun k : Fin N => if k = i then top else if k = j then bot else k.succ ∈ Z)
  have hi : i ∈ C ↔ top := by simp [C]
  have hj : j ∈ C ↔ bot := by simp [C, Ne.symm hne]
  have ho : ∀ k, k ≠ i → k ≠ j → (k ∈ C ↔ k.succ ∈ Z) := by
    intro k h k'
    simp [C, h, k']
  refine ⟨C, ho, ?_⟩
  intro X hx
  dsimp only
  constructor
  · constructor
    · intro h k hk
      have one : i ∈ X → bot := fun hm =>
        ⟨h 0 (by simpa using hm), h i.succ (by simpa using hm),
          h j.succ (by simpa using hx.mp hm)⟩
      by_cases a : k = i
      · subst k; exact hi.mpr (Or.inl (one hk).1)
      by_cases b : k = j
      · subst k; exact hj.mpr (one (hx.mpr hk))
      exact (ho _ a b).mpr (h k.succ (by simpa using hk))
    · intro h k
      have one : i ∈ X → bot := fun hm => hj.mp (h (hx.mp hm))
      refine Fin.cases ?_ (fun u => ?_) k
      · simpa only [Fin.cases_zero] using fun hm : i ∈ X => (one hm).1
      · simp only [Fin.cases_succ, id_eq]
        intro hu
        by_cases a : u = i
        · subst u; exact (one hu).2.1
        by_cases b : u = j
        · subst u; exact (one (hx.mpr hu)).2.2
        exact (ho _ a b).mp (h hu)
  · constructor
    · intro h k hk
      have one : top → i ∈ X := by
        rintro (ha | ha | ha)
        · simpa using h 0 ha
        · simpa using h i.succ ha
        · exact hx.mpr (by simpa using h j.succ ha)
      by_cases a : k = i
      · subst k; exact one (hi.mp hk)
      by_cases b : k = j
      · subst k; exact hx.mp (one (Or.inl (hj.mp hk).1))
      simpa using h k.succ ((ho _ a b).mp hk)
    · intro h k
      have one : top → i ∈ X := fun hz => h (hi.mpr hz)
      refine Fin.cases ?_ (fun u => ?_) k
      · simp only [Fin.cases_zero]
        exact fun hz => one (Or.inl hz)
      · simp only [Fin.cases_succ, id_eq]
        intro hu
        by_cases a : u = i
        · subst u; exact one (Or.inr (Or.inl hu))
        by_cases b : u = j
        · subst u; exact hx.mp (one (Or.inr (Or.inr hu)))
        exact h ((ho _ a b).mpr hu)

/-- Duplicate a base column by inserting a coordinate at zero. -/
private theorem grow {P : Type} [PartialOrder P] {n N : ℕ}
    (F : Finset (Finset (Fin N))) (hsat : IsExternalSaturated P n F)
    (i j : Fin N) (hne : i ≠ j) (hi : i.val < n) (hj : j.val < n)
    (ht : ∀ X ∈ F, i ∈ X ↔ j ∈ X) :
    ∃ G : Finset (Finset (Fin (N+1))), IsExternalSaturated P (n+1) G ∧
      G.card ≤ F.card ∧ ∀ X ∈ G, i.succ ∈ X ↔ j.succ ∈ X := by
  classical
  obtain ⟨A, hd, hn, ha, hu⟩ := hsat
  let π := fun k : Fin (N+1) => Fin.cases (motive := fun _ => Fin N) i id k
  let E := fun X : Finset (Fin N) => univ.filter (fun k => π k ∈ X)
  let D := fun Y : Finset (Fin (N+1)) => univ.filter (fun k : Fin N => k.succ ∈ Y)
  have he (k : Fin (N+1)) (X) : k ∈ E X ↔ π k ∈ X := by simp [E]
  have se (k : Fin N) (X) : k.succ ∈ E X ↔ k ∈ X := by simp [E, π]
  have hD (X) : D (E X) = X := by ext k; simp [D, se]
  have ho : ∀ X Y, E X ⊆ E Y ↔ X ⊆ Y := by
    intro X Y
    constructor
    · exact fun h k hk => (se _ _).mp (h ((se _ _).mpr hk))
    · exact fun h k hk => (he _ _).mpr (h ((he _ _).mp hk))
  have baseOld {r s : ℕ} (u : Fin s) : u ∈ base r s ↔ u.val < r := by simp [base]
  refine ⟨F.image E, ⟨E A, ?_, ?_, ?_, ?_⟩, card_image_le, ?_⟩
  · apply disjoint_left.mpr
    intro k hk hb
    refine disjoint_left.mp hd ((he _ _).mp hk) ?_
    have hb' := (baseOld k).mp hb
    rw [baseOld]
    revert hb'
    refine Fin.cases ?_ (fun u => ?_) k
    · simpa [π] using hi
    · simp [π]
  · intro hc
    refine hn (transport_copy D ?_ ?_ hc)
    · intro X hX
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
      rwa [hD]
    · intro X hX Y hY
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
      rw [hD, hD, ho]
  · intro B hb hz
    obtain ⟨C, hC, hc⟩ := compress i j hne (E A ∪ B)
    have hout : ∀ k : Fin N, n ≤ k.val → (k ∈ C ↔ k ∈ A) := by
      intro k hk
      have nb : k.succ ∉ B := fun h =>
        (by have := (baseOld _).mp (hb h); simp at this; omega)
      rw [hC k (by rintro rfl; omega) (by rintro rfl; omega), mem_union, se, or_iff_left nb]
    have ce : A ∪ (C ∩ base n N) = C := by
      ext k
      simp only [mem_union, mem_inter, baseOld]
      by_cases h : k.val < n
      · have na : k ∉ A := fun hk => disjoint_left.mp hd hk ((baseOld _).mpr h)
        simp [h, na]
      · simp [h, hout k (by omega)]
    refine addPoint E ho (C := C) ?_ ?_ hz ?_
    · intro X hX
      simp only [Finset.subset_iff, he]
      exact (hc X (ht X hX)).1
    · intro X hX
      simp only [Finset.subset_iff, he]
      exact (hc X (ht X hX)).2
    · have h := ha (C ∩ base n N) (inter_subset_right)
      rwa [ce] at h
  · intro X hX Y hY heq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    apply congrArg E
    apply hu _ hx _ hy
    ext k
    have eq := Finset.ext_iff.mp heq k.succ
    simpa only [mem_inter, se, baseOld, Fin.val_succ, Nat.succ_lt_succ_iff] using eq
  · intro X hX
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    rw [se, se]
    exact ht x hx

theorem main : H1 → H2 → OMA.R_arxiv_2306_10387_c2_R1_H1_R1.H2 := by
  intro hbig hsmall P _ _ _ hp
  obtain ⟨m, M, hm, F, hF, i, j, hne, hi, hj, ht⟩ := hbig P hp
  have large (n : ℕ) (hn : m ≤ n) :
      ∃ N : ℕ, n ≤ N ∧ ∃ G : Finset (Finset (Fin N)),
        IsExternalSaturated P n G ∧ G.card ≤ F.card ∧
        ∃ a b : Fin N, a ≠ b ∧ a.val < n ∧ b.val < n ∧ ∀ X ∈ G, a ∈ X ↔ b ∈ X := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨M, hm, F, hF, le_rfl, i, j, hne, hi, hj, ht⟩
    | succ k _ ih =>
      obtain ⟨N, hN, G, hG, hcard, a, b, hab, ha, hb, htw⟩ := ih
      obtain ⟨U, hU, hle, hu⟩ := grow G hG a b hab ha hb htw
      exact ⟨N + 1, Nat.succ_le_succ hN, U, hU, hle.trans hcard,
        a.succ, b.succ, fun h => hab (Fin.succ_injective N h),
        Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, hu⟩
  refine ⟨max F.card (2^m), ?_⟩
  intro n
  by_cases hn : m ≤ n
  · obtain ⟨N, hN, G, hG, hle, _⟩ := large n hn
    exact ⟨N, hN, G, hG, le_max_of_le_left hle⟩
  · obtain ⟨G, hG, hmax⟩ := hsmall P n
    have hu : base n n = univ := by ext i; simp [base]
    refine ⟨n, le_rfl, G, ⟨∅, disjoint_empty_left _, hG, ?_, ?_⟩, ?_⟩
    · intro B _
      simpa using hmax B
    · intro X _ Y _ he
      simpa [hu] using he
    · apply le_max_of_le_right
      have h := card_le_univ G
      rw [Fintype.card_finset, Fintype.card_fin] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem ordinary_maximal_families : H2 := smallCube

/-- The finite criterion is also necessary: a bounded family gives
only finitely many distinct incidence columns. -/
theorem finite_witness_iff :
    H1 ↔ OMA.R_arxiv_2306_10387_c2_R1_H1_R1.H2 := by
  refine ⟨fun h => main h smallCube, ?_⟩
  intro h P _ _ _ hp
  obtain ⟨C, hC⟩ := h P hp
  let n := 2^C + 1
  obtain ⟨N, hn, F, hF, hcard⟩ := hC n
  let e : Fin n → Fin N := fun k => ⟨k.val, k.isLt.trans_le hn⟩
  let col : Fin n → (↥F → Bool) := fun k X => decide (e k ∈ X.val)
  have hc : Fintype.card (↥F → Bool) < Fintype.card (Fin n) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) hcard)
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt col hc
  refine ⟨n, N, hn, F, hF, e i, e j, ?_, i.isLt, j.isLt, ?_⟩
  · intro h'
    have he := congrArg (fun z : Fin N => z.val) h'
    exact hne (Fin.ext he)
  · intro X hX
    have hh := congrFun heq ⟨X, hX⟩
    simpa [col] using hh

end OMA.R_arxiv_2306_10387_c2_R1_H1_R1_H2_R1
