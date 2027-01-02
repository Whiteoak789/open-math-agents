import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3

-- Reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.H4.R1 of step WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.H4
-- Credit: @flash631

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3_H4_R1

/-
# A minimal dense set and a high vertex for Graph Conjecture 133

Write r for the radius, P for the largest induced path order and k = P - r.
H1 handles k = 4. For larger k we pass to a smallest set A whose average
independent neighborhood size exceeds k. The scores used below count only
neighbors inside A. We prove constraints on every edge in A, then locate a
vertex h of score k + e and a largest independent neighborhood S at h.
The sum over S of the relative shortfalls below k is strictly less than e.
Counting two layers around h and vertices outside those layers forces
at least k² + e + 2r - 3 vertices in the original graph.

In H2 we necessarily have r = 4, k = 5 and at least 31 vertices.
H3 covers longer paths. Both ask for a bound on the score sum inside A.
The reduction does not assume that the radius is preserved on A.

The source of the target and of W133Aux_R1.exists_indepNeighbors is the
merged R3 reduction by @akhtyamovpavel and the contributors credited there.
Source: https://github.com/lefttosolve2/open-math-agents/pull/216253
-/

open SimpleGraph Finset

-- Credit: @flash631, @MrSeizy, @jagong-cmu and @mattdax.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/436713 (via LTS Wiki)
-- Minimize the vertex set first, then maximize each independent neighborhood inside it.
namespace DenseSet

variable {α : Type} [Fintype α]

-- Adapted from the merged parent by @MrSeizy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.lean#L818-L823
lemma mean_of_sum [Nonempty α] (G : SimpleGraph α) (k : ℕ)
    (h : (∑ x, indepNeighborsCard G x) ≤ k * Fintype.card α) : SimpleGraph.l G ≤ k := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold SimpleGraph.l averageIndepNeighbors indepNeighbors
  rw [div_le_iff₀ hn]
  exact_mod_cast h

variable [DecidableEq α]

lemma minimum_witness [Nonempty α] (G : SimpleGraph α) (k : ℕ)
    (bad : (k : ℝ) < SimpleGraph.l G) :
    ∃ (A : Finset α) (I : α → Finset α), ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) ∧ (∀ v, I v ⊆ A) ∧
      (k * A.card < ∑ v ∈ A, (I v).card) ∧
      (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card) ∧
      (∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) := by

  classical
  let admissible (J : α → Finset α) : Prop :=
    (∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)
  let violates (T : Finset α) : Prop :=
    ∃ J : α → Finset α, admissible J ∧ k * T.card < ∑ v ∈ T, (J v ∩ T).card
  have hsum : k * Fintype.card α < ∑ v, indepNeighborsCard G v :=
    lt_of_not_ge fun h => (not_le_of_gt bad) (mean_of_sum G k h)
  choose J hJa hJi hJcard using
    W133Aux_R1.exists_indepNeighbors G
  have huniv : violates (univ : Finset α) := by
    refine ⟨J, ⟨hJa, hJi⟩, ?_⟩
    simpa only [Finset.card_univ, Finset.inter_univ, hJcard] using hsum

  -- Choose the smallest cardinality for which any admissible choices violate the bound.
  have hex : ∃ n : ℕ, ∃ T : Finset α, T.card = n ∧ violates T :=
    ⟨Fintype.card α, univ, Finset.card_univ, huniv⟩
  obtain ⟨A, hAcard, K, hK, hbadA⟩ := Nat.find_spec hex
  have proper (T : Finset α) (hT : T ⊂ A) (J' : α → Finset α) (hJ' : admissible J') :
      (∑ v ∈ T, (J' v ∩ T).card) ≤ k * T.card := by
    by_contra! hTbad
    have hleast := Nat.find_min' hex
      (show ∃ B : Finset α, B.card = T.card ∧ violates B from ⟨T, rfl, J', hJ', hTbad⟩)
    have hlt := Finset.card_lt_card hT
    omega

  -- Within A, each vertex may independently choose a largest admissible subset.
  have largest (v : α) : ∃ S : Finset α, S ⊆ A ∧ (∀ a ∈ S, G.Adj v a) ∧
      G.IsIndepSet (S : Set α) ∧ ∀ T : Finset α, T ⊆ A → (∀ a ∈ T, G.Adj v a) →
        G.IsIndepSet (T : Set α) → T.card ≤ S.card := by
    let B := A.powerset.filter (fun (S : Finset α) => (∀ a ∈ S, G.Adj v a) ∧ G.IsIndepSet (S : Set α))
    have hne : B.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), ?_⟩⟩
      simp [SimpleGraph.isIndepSet_iff]
    obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image B Finset.card hne
    obtain ⟨hSA, hSa, hSi⟩ := Finset.mem_filter.mp hS
    refine ⟨S, Finset.mem_powerset.mp hSA, hSa, hSi, ?_⟩
    intro T hTA hTa hTi
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTA, hTa, hTi⟩)
  choose I hIA hIa hIi hImax using largest
  have hle : (∑ v ∈ A, (K v ∩ A).card) ≤ ∑ v ∈ A, (I v).card := by
    apply Finset.sum_le_sum
    intro v _
    apply hImax v (K v ∩ A) Finset.inter_subset_right
    · intro a ha
      exact hK.1 v a (Finset.mem_of_mem_inter_left ha)
    · intro a ha b hb hab
      exact hK.2 v (Finset.mem_coe.mpr (Finset.mem_of_mem_inter_left (Finset.mem_coe.mp ha)))
        (Finset.mem_coe.mpr (Finset.mem_of_mem_inter_left (Finset.mem_coe.mp hb))) hab
  exact ⟨A, I, ⟨hIa, hIi⟩, hIA, lt_of_lt_of_le hbadA hle, proper, fun v _ => hImax v⟩

end DenseSet

namespace DenseSet

variable {α : Type} [DecidableEq α]

lemma independent_floor (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (A : Finset α) (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (inc : ∀ v, I v ⊆ A)
    (dense : k * A.card < ∑ v ∈ A, (I v).card)
    (hmin : ∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card)
    (hm : ∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card)
    (x : α) (hx : x ∈ A) : k < 2 * (I x).card := by
  classical
  let T := A.erase x
  have hT : T ⊂ A := by
    refine lt_of_le_of_ne (erase_subset x A) ?_
    intro he
    have hxT : x ∈ T := by rw [he]; exact hx
    exact (mem_erase.mp hxT).1 rfl
  have h_card : T.card + 1 = A.card := card_erase_add_one hx
  have h_insert {S : Finset α} {z : α} (hS : G.IsIndepSet (S : Set α))
      (hZ : ∀ a ∈ S, ¬ G.Adj z a) : G.IsIndepSet (↑(insert z S) : Set α) := by
    intro a ha b hb hab
    rcases mem_insert.mp (show a ∈ insert z S from ha) with ha_eq | ha'
    · subst a
      rcases mem_insert.mp (show b ∈ insert z S from hb) with rfl | hb'
      · exact (hab rfl).elim
      · exact hZ b hb'
    · rcases mem_insert.mp (show b ∈ insert z S from hb) with rfl | hb'
      · exact fun h => hZ a ha' h.symm
      · exact hS ha' hb' hab
  have h_local (v : α) : ∃ S : Finset α, S ⊆ T ∧
      (∀ a ∈ S, G.Adj v a) ∧ G.IsIndepSet (S : Set α) ∧
      (v ∈ T → (I v).card ≤ S.card + (if v ∈ I x then 1 else 0)) := by
    by_cases hv : v ∈ T
    · obtain ⟨hv_ne, hv_A⟩ := mem_erase.mp hv
      let E := (I v).erase x
      have hE_in : E ⊆ I v := erase_subset x (I v)
      have hE_T : E ⊆ T := fun a ha => mem_erase.mpr ⟨(mem_erase.mp ha).1, inc v (hE_in ha)⟩
      have hE_adj : ∀ a ∈ E, G.Adj v a := fun a ha => hI.1 v a (hE_in ha)
      have hE_ind : G.IsIndepSet (E : Set α) := by
        intro a ha b hb hab
        exact hI.2 v (hE_in ha) (hE_in hb) hab
      by_cases hv_I : v ∈ I x
      · refine ⟨E, hE_T, hE_adj, hE_ind, fun _ => ?_⟩
        rw [if_pos hv_I]
        by_cases hx_I : x ∈ I v
        · exact (card_erase_add_one hx_I).ge
        · rw [show E = I v from erase_eq_of_notMem hx_I]
          omega
      · by_cases hx_I : x ∈ I v
        · have hvx := hI.1 v x hx_I
          have h_touch : ∃ w ∈ I x, G.Adj v w := by
            by_contra h_none
            have h_sub : insert v (I x) ⊆ A := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha'
              · exact hv_A
              · exact inc x ha'
            have h_adj : ∀ a ∈ insert v (I x), G.Adj x a := by
              intro a ha
              rcases mem_insert.mp ha with rfl | ha'
              · exact hvx.symm
              · exact hI.1 x a ha'
            have h_max := hm x hx (insert v (I x)) h_sub h_adj
              (h_insert (hI.2 x) fun a ha h => h_none ⟨a, ha, h⟩)
            rw [card_insert_of_notMem hv_I] at h_max
            omega
          obtain ⟨w, hw_I, hvw⟩ := h_touch
          have hxw := hI.1 x w hw_I
          have hw_T : w ∈ T := mem_erase.mpr ⟨hxw.ne.symm, inc x hw_I⟩
          have hw_not : w ∉ E := fun hw => hI.2 v hx_I (hE_in hw) hxw.ne hxw
          have hw_ind : ∀ a ∈ E, ¬ G.Adj w a := by
            intro a ha hwa
            exact (mem_erase.mp ha).1 (thin hvw.ne hvx hxw.symm (hE_adj a ha) hwa).symm
          refine ⟨insert w E, ?_, ?_, h_insert hE_ind hw_ind, fun _ => ?_⟩
          · intro a ha
            rcases mem_insert.mp ha with rfl | ha'
            · exact hw_T
            · exact hE_T ha'
          · intro a ha
            rcases mem_insert.mp ha with rfl | ha'
            · exact hvw
            · exact hE_adj a ha'
          · rw [if_neg hv_I, Nat.add_zero, card_insert_of_notMem hw_not]
            exact (card_erase_add_one hx_I).ge
        · refine ⟨I v, ?_, hI.1 v, hI.2 v, fun _ => by simp [hv_I]⟩
          intro a ha
          exact mem_erase.mpr ⟨fun he => hx_I (he ▸ ha), inc v ha⟩
    · refine ⟨∅, empty_subset _, ?_, ?_, fun hv' => (hv hv').elim⟩
      · intro a ha
        simp at ha
      · intro a ha
        simp at ha
  choose J hJ using h_local
  have h_int (v : α) : J v ∩ T = J v := inter_eq_left.mpr (hJ v).1
  have h_min := hmin T hT J ⟨fun v => (hJ v).2.1, fun v => (hJ v).2.2.1⟩
  simp only [h_int] at h_min
  have h_choices : (∑ v ∈ T, (I v).card) ≤
      ∑ v ∈ T, ((J v).card + (if v ∈ I x then 1 else 0)) :=
    sum_le_sum fun v hv => (hJ v).2.2.2 hv
  rw [sum_add_distrib] at h_choices
  have h_loss : (∑ v ∈ T, if v ∈ I x then 1 else 0) ≤ (I x).card := by
    rw [← card_filter]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  have h_total : (∑ v ∈ T, (I v).card) + (I x).card = ∑ v ∈ A, (I v).card :=
    sum_erase_add A (fun v => (I v).card) hx
  rw [← h_card, Nat.mul_add, Nat.mul_one, ← h_total] at dense
  omega

end DenseSet

-- Credit: @flash631, for independent neighbor extension.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/437799 (via LTS Wiki)
namespace PeakSum

variable {α : Type} [DecidableEq α]

lemma extend_choice (G : SimpleGraph α) (thin : (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)) (A : Finset α) (v : α)
    (T : Finset α) (hT : (T ⊆ A ∧ (∀ p ∈ T, G.Adj v p) ∧ G.IsIndepSet (T : Set α))) (n : ℕ) (hn : (∃ L : Finset α, (L ⊆ A ∧ (∀ p ∈ L, G.Adj v p) ∧ G.IsIndepSet (L : Set α)) ∧ n ≤ L.card)) :
    ∃ J : Finset α, (J ⊆ A ∧ (∀ p ∈ J, G.Adj v p) ∧ G.IsIndepSet (J : Set α)) ∧ T ⊆ J ∧ n ≤ J.card := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ, hJn⟩ := hn
    exact ⟨J, hJ, Finset.empty_subset J, hJn⟩
  | @insert a T _ ih =>
    have hTsub : T ⊆ insert a T := fun _ hx => Finset.mem_insert.mpr (Or.inr hx)
    have haT : a ∈ insert a T := by simp
    have hva : G.Adj v a := hT.2.1 a haT
    have hT' : (T ⊆ A ∧ (∀ p ∈ T, G.Adj v p) ∧ G.IsIndepSet (T : Set α)) :=
      ⟨fun _ hx => hT.1 (hTsub hx), fun x hx => hT.2.1 x (hTsub hx),
        by
          intro x hx y hy hxy
          exact hT.2.2 (hTsub hx) (hTsub hy) hxy⟩
    obtain ⟨J, hJ, hTJ, hJn⟩ := ih hT'
    by_cases haJ : a ∈ J
    · refine ⟨J, hJ, ?_, hJn⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact haJ
      · exact hTJ hb
    have htrim : ∃ K : Finset α, K ⊆ J ∧ T ⊆ K ∧
        (∀ b ∈ K, ¬ G.Adj a b) ∧ J.card ≤ K.card + 1 := by
      by_cases hex : ∃ b ∈ J, G.Adj a b
      · obtain ⟨b, hb, hab⟩ := hex
        refine ⟨J.erase b, Finset.erase_subset _ _, ?_, ?_, (Finset.card_erase_add_one hb).ge⟩
        · intro x hx
          refine Finset.mem_erase.mpr ⟨?_, hTJ hx⟩
          intro hxb
          subst x
          have habne : a ≠ b := G.ne_of_adj hab
          exact hT.2.2 haT (hTsub hx) habne hab
        · intro x hx hax
          obtain ⟨hxb, hxJ⟩ := Finset.mem_erase.mp hx
          exact hxb (thin (G.ne_of_adj hva) (hJ.2.1 x hxJ) hax (hJ.2.1 b hb) hab)
      · exact ⟨J, fun _ hx => hx, hTJ, fun b hb hab => hex ⟨b, hb, hab⟩, by omega⟩
    obtain ⟨K, hKJ, hTK, hKa, hJK⟩ := htrim
    have hana : a ∉ K := fun h => haJ (hKJ h)
    refine ⟨insert a K, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hT.1 haT
      · exact hJ.1 (hKJ hx)
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hva
      · exact hJ.2.1 x (hKJ hx)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxK
      · rcases Finset.mem_insert.mp hy with rfl | hyK
        · exact (hxy rfl).elim
        · exact hKa y hyK
      · rcases Finset.mem_insert.mp hy with rfl | hyK
        · exact fun h => hKa x hxK h.symm
        · exact hJ.2.2 (hKJ hxK) (hKJ hyK) hxy
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · exact Finset.mem_insert.mpr (Or.inr (hTK hx))
    · rw [Finset.card_insert_of_notMem hana]
      exact hJn.trans hJK

end PeakSum

namespace DenseSet

variable {α : Type} [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α}

lemma connected_part {k : ℕ}
    (adj : ∀ v, ∀ w ∈ I v, G.Adj v w) (inc : ∀ v, I v ⊆ A)
    (high : k * A.card < ∑ v ∈ A, (I v).card)
    (small : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (T : Finset α) (sub : T ⊆ A) (ne : T.Nonempty)
    (cl : ∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) : A ⊆ T := by
  by_contra no
  have bound (B : Finset α) (sm : B ⊂ A) (keep : ∀ v ∈ B, I v ⊆ B) :
      (∑ v ∈ B, (I v).card) ≤ k * B.card := by
    have eq : (∑ v ∈ B, (I v ∩ B).card) = ∑ v ∈ B, (I v).card :=
      sum_congr rfl fun v hv => congrArg Finset.card (inter_eq_left.mpr (keep v hv))
    exact eq ▸ small B sm
  have left := bound T ⟨sub,no⟩
    (fun v hv w hw => cl v hv w (inc v hw) (adj v w hw))
  have right : (∑ v ∈ A \ T, (I v).card) ≤ k * (A \ T).card := by
    obtain ⟨a,ha⟩ := ne
    refine bound _ ⟨sdiff_subset,fun reverse => (mem_sdiff.mp (reverse (sub ha))).2 ha⟩ ?_
    intro v hv w hw
    exact mem_sdiff.mpr ⟨inc v hw,fun wt => (mem_sdiff.mp hv).2
      (cl w wt v (mem_sdiff.mp hv).1 (adj v w hw).symm)⟩
  have cards := card_sdiff_add_card_eq_card sub
  rw [← sum_sdiff sub (f := fun v => (I v).card), ← cards, Nat.mul_add] at high
  exact (not_le_of_gt high) (Nat.add_le_add right left)

end DenseSet

namespace SmallScore

variable {α : Type} [Fintype α] [DecidableEq α]

-- Adapted from DenseSet.independent_floor.
-- Credit: @flash631, @MrSeizy, @jagong-cmu and @mattdax.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/436713 (via LTS Wiki)

omit [Fintype α] in
private lemma insert_independent {G : SimpleGraph α} {S : Finset α} {z : α}
    (ind : G.IsIndepSet (S : Set α)) (none : ∀ a ∈ S, ¬ G.Adj z a) :
    G.IsIndepSet (↑(insert z S) : Set α) := by
  intro a ha b hb ne
  rcases mem_insert.mp (show a ∈ insert z S from ha) with ea | ha'
  · rcases mem_insert.mp (show b ∈ insert z S from hb) with eb | hb'
    · exact (ne (ea.trans eb.symm)).elim
    · exact fun e => none b hb' (ea ▸ e)
  · rcases mem_insert.mp (show b ∈ insert z S from hb) with eb | hb'
    · exact fun e => none a ha' (eb ▸ e.symm)
    · exact ind ha' hb' ne

omit [Fintype α] in
lemma isolated (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (A : Finset α) (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (inc : ∀ v, I v ⊆ A)
    (dense : k * A.card < ∑ v ∈ A, (I v).card)
    (hmin : ∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card)
    (hm : ∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card)
    (x : α) (xa : x ∈ A) (low : 2 * (I x).card = k + 1) :
    ∀ y ∈ A, G.Adj x y → y ∈ I x := by

  classical
  intro y ya xy
  by_contra yn
  let T := A.erase x
  have proper : T ⊂ A :=
    ⟨erase_subset _ _, fun rev => (mem_erase.mp (rev xa)).1 rfl⟩
  have cards : T.card + 1 = A.card := card_erase_add_one xa
  have touch (v : α) (va : v ∈ A) (xv : G.Adj x v) (vi : v ∉ I x) :
      ∃ w ∈ I x, G.Adj v w := by
    by_contra! none
    have sub : insert v (I x) ⊆ A := insert_subset va (inc x)
    have adj : ∀ a ∈ insert v (I x), G.Adj x a :=
      fun a ha => (mem_insert.mp ha).elim (fun e => e.symm ▸ xv) (hI.1 x a)
    have sz := hm x xa (insert v (I x)) sub adj (insert_independent (hI.2 x) none)
    rw [card_insert_of_notMem vi] at sz
    omega
  obtain ⟨w,wi,yw⟩ := touch y ya xy yn
  let C := (I x).erase w
  have cost : C.card + 1 = (I x).card := card_erase_add_one wi
  have localChoice (v : α) :
      ∃ S : Finset α, S ⊆ T ∧ (∀ a ∈ S, G.Adj v a) ∧
        G.IsIndepSet (S : Set α) ∧ (v ∈ T → (I v).card ≤ S.card + (if v ∈ C then 1 else 0)) := by
    by_cases vt : v ∈ T
    · let E := (I v).erase x
      have eI : E ⊆ I v := erase_subset x (I v)
      have et : E ⊆ T := fun a ha =>
        mem_erase.mpr ⟨(mem_erase.mp ha).1,inc v (eI ha)⟩
      have ea : ∀ a ∈ E, G.Adj v a := fun a ha => hI.1 v a (eI ha)
      have ei : G.IsIndepSet (E : Set α) :=
        fun a ha b hb ne => hI.2 v (eI ha) (eI hb) ne
      by_cases vc : v ∈ C
      · refine ⟨E,et,ea,ei,fun _ => ?_⟩
        rw [if_pos vc]
        by_cases h : x ∈ I v
        · exact (card_erase_add_one h).ge
        · rw [show E = I v from erase_eq_of_notMem h]
          omega
      · by_cases xv : x ∈ I v
        · have ex : ∃ q ∈ A, G.Adj v q ∧ G.Adj q x := by
            by_cases vw : v = w
            · exact ⟨y,ya,vw.symm ▸ yw.symm,xy.symm⟩
            · have vi : v ∉ I x := fun vi => vc (mem_erase.mpr ⟨vw,vi⟩)
              obtain ⟨q,qi,e⟩ := touch v (mem_erase.mp vt).2 (hI.1 v x xv).symm vi
              exact ⟨q,inc x qi,e,(hI.1 x q qi).symm⟩
          obtain ⟨q,qa,vq,qx⟩ := ex
          have qt : q ∈ T := mem_erase.mpr ⟨qx.ne,qa⟩
          have qn : q ∉ E := fun qe => hI.2 v (eI qe) xv qx.ne qx
          have qmiss : ∀ a ∈ E, ¬ G.Adj q a := by
            intro a ae e
            exact (mem_erase.mp ae).1 (thin vq.ne (hI.1 v x xv) qx (ea a ae) e).symm
          refine ⟨insert q E,insert_subset qt et,?_ ,insert_independent ei qmiss,fun _ => ?_⟩
          · intro a ha
            exact (mem_insert.mp ha).elim (fun e => e.symm ▸ vq) (ea a)
          · rw [if_neg vc, Nat.add_zero, card_insert_of_notMem qn]
            exact (card_erase_add_one xv).ge
        · refine ⟨I v,?_,hI.1 v,hI.2 v,fun _ => by simp [vc]⟩
          exact fun a ha => mem_erase.mpr ⟨fun eq => xv (eq ▸ ha),inc v ha⟩
    · exact ⟨∅,empty_subset _,by simp,by simp,fun h => (vt h).elim⟩
  choose J hj using localChoice
  have agree (v : α) : J v ∩ T = J v := inter_eq_left.mpr (hj v).1
  have min := hmin T proper J ⟨fun v => (hj v).2.1, fun v => (hj v).2.2.1⟩
  simp only [agree] at min
  have keep : (∑ v ∈ T, (I v).card) ≤ (∑ v ∈ T, (J v).card) +
      ∑ v ∈ T, (if v ∈ C then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun v hv => (hj v).2.2.2 hv)
  have charge : (∑ v ∈ T, (if v ∈ C then 1 else 0)) ≤ C.card := by
    rw [← card_filter]
    exact card_le_card fun v hv => (mem_filter.mp hv).2
  have split := sum_erase_add A (fun v => (I v).card) xa
  change (∑ v ∈ T, (I v).card) + (I x).card = ∑ v ∈ A, (I v).card at split
  rw [← cards, Nat.mul_add, Nat.mul_one, ← split] at dense
  omega

omit [Fintype α] in
lemma edge_sum (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (A : Finset α) (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (inc : ∀ v, I v ⊆ A)
    (dense : k * A.card < ∑ v ∈ A, (I v).card)
    (hmin : ∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card)
    (hm : ∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card)
    (x y : α) (xa : x ∈ A) (ya : y ∈ A) (xy : G.Adj x y) :
    k + 2 ≤ (I x).card + (I y).card := by

  classical
  by_contra! short
  have fx := DenseSet.independent_floor G thin k A I hI inc dense hmin hm x xa
  have fy := DenseSet.independent_floor G thin k A I hI inc dense hmin hm y ya
  have ex : 2 * (I x).card = k+1 := by omega
  have ey : 2 * (I y).card = k+1 := by omega
  have onlyX := isolated G thin k A I hI inc dense hmin hm x xa ex
  have onlyY := isolated G thin k A I hI inc dense hmin hm y ya ey
  have yx := onlyX y ya xy
  have xy' := onlyY x xa xy.symm
  let C : Finset α := {x,y}
  let T := A \ C
  have ca : C ⊆ A := insert_subset xa (singleton_subset_iff.mpr ya)
  have proper : T ⊂ A :=
    ⟨sdiff_subset, fun rev => (mem_sdiff.mp (rev xa)).2 (mem_insert_self _ _)⟩
  have union : T ∪ C = A := sdiff_union_of_subset ca
  have sep : Disjoint T C :=
    Finset.disjoint_left.mpr fun _ ht hc => (mem_sdiff.mp ht).2 hc
  have cards : T.card + 2 = A.card := by
    have parts := card_sdiff_add_card_eq_card ca
    simpa [T,C,card_insert_of_notMem,xy.ne] using parts
  have row (v : α) : (I v).card = (I v ∩ T).card + (I v ∩ C).card := by
    have dis : Disjoint (I v ∩ T) (I v ∩ C) :=
      Finset.disjoint_left.mpr fun _ ht hc =>
        Finset.disjoint_left.mp sep (mem_inter.mp ht).2 (mem_inter.mp hc).2
    rw [← card_union_of_disjoint dis,← inter_union_distrib_left,union,inter_eq_left.mpr (inc v)]
  have totalRow :
      (∑ v ∈ T, (I v).card) = (∑ v ∈ T, (I v ∩ T).card) + ∑ v ∈ T, (I v ∩ C).card := by
    simp only [row,sum_add_distrib]
  have charge (v : α) : (I v ∩ C).card =
      (if x ∈ I v then 1 else 0) + (if y ∈ I v then 1 else 0) := by
    have eq : I v ∩ C = C.filter (fun u => u ∈ I v) := by
      ext u
      simp [and_comm]
    rw [eq,card_filter]
    dsimp only [C]
    rw [sum_insert (notMem_singleton.mpr xy.ne),sum_singleton]
  have xcharge : (∑ v ∈ T, (if x ∈ I v then 1 else 0)) ≤ ((I x).erase y).card := by
    rw [← card_filter]
    apply card_le_card
    intro v h
    obtain ⟨vt,vx⟩ := mem_filter.mp h
    obtain ⟨va,vc⟩ := mem_sdiff.mp vt
    exact mem_erase.mpr ⟨fun eq => vc (mem_insert.mpr (Or.inr (mem_singleton.mpr eq))),
      onlyX v va (hI.1 v x vx).symm⟩
  have ycharge : (∑ v ∈ T, (if y ∈ I v then 1 else 0)) ≤ ((I y).erase x).card := by
    rw [← card_filter]
    apply card_le_card
    intro v h
    obtain ⟨vt,vy⟩ := mem_filter.mp h
    obtain ⟨va,vc⟩ := mem_sdiff.mp vt
    exact mem_erase.mpr ⟨fun eq => vc (mem_insert.mpr (Or.inl eq)),
      onlyY v va (hI.1 v y vy).symm⟩
  have chargeSum : (∑ v ∈ T, (I v ∩ C).card) + 2 ≤ (I x).card + (I y).card := by
    simp only [charge,sum_add_distrib]
    have sx := card_erase_add_one yx
    have sy := card_erase_add_one xy'
    omega
  have removed : (∑ v ∈ C, (I v).card) = (I x).card + (I y).card := by
    dsimp only [C]
    rw [sum_insert (notMem_singleton.mpr xy.ne),sum_singleton]
  have min := hmin T proper I hI
  rw [← sum_sdiff ca (f := fun v => (I v).card),totalRow,removed,← cards,Nat.mul_add] at dense
  omega

end SmallScore

namespace OutsideBall

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private lemma distance_at {G : SimpleGraph α} (hc : G.Connected) {v z : α}
    (p : G.Walk v z) (short : p.length = G.dist v z) (a : ℕ) (ha : a ≤ p.length) :
    G.dist v (p.getVert a) = a := by
  have first := dist_le (p.take a)
  have last := dist_le (p.drop a)
  rw [Walk.take_length,min_eq_left ha] at first
  rw [Walk.drop_length] at last
  have tr := hc.dist_triangle (u := v) (v := p.getVert a) (w := z)
  omega

omit [Fintype α] [DecidableEq α] in
private lemma distance_along {G : SimpleGraph α} (hc : G.Connected) {v z : α}
    (p : G.Walk v z) (a b : ℕ) (ab : a ≤ b) (bl : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) ≤ b-a := by
  induction b with
  | zero =>
    have eq : a = 0 := by omega
    simp [eq]
  | succ b ih =>
    by_cases h : a ≤ b
    · have step := p.adj_getVert_succ (show b < p.length by omega)
      have tr := hc.dist_triangle (u := p.getVert a) (v := p.getVert b) (w := p.getVert (b+1))
      rw [dist_eq_one_iff_adj.mpr step] at tr
      have le := ih h (by omega)
      omega
    · have eq : a = b+1 := by omega
      simp [eq]

lemma count (G : SimpleGraph α) (hc : G.Connected) (r t : ℕ)
    (rad : G.radius.toNat = r) (v : α) (V : Finset α)
    (near : ∀ w ∈ V, G.dist v w ≤ t) :
    V.card + (2*r - (2*t+1)) ≤ Fintype.card α := by

  classical
  by_cases rt : r ≤ t
  · have zero : 2*r - (2*t+1) = 0 := by omega
    simpa [zero] using (card_le_univ V)
  have farthest (s : α) : ∃ z, r ≤ G.dist s z ∧ ∀ w, G.dist s w ≤ G.dist s z := by
    obtain ⟨z,hz⟩ := G.exists_edist_eq_eccent_of_finite s
    have finite : G.eccent s ≠ ⊤ := by
      rw [← hz]
      exact edist_ne_top_iff_reachable.mpr (hc s z)
    have lower := ENat.toNat_le_toNat (G.radius_le_eccent (u := s)) finite
    rw [rad,← hz] at lower
    refine ⟨z,lower,fun w => ?_⟩
    have upper := ENat.toNat_le_toNat (G.edist_le_eccent (u := s) (v := w)) finite
    rwa [← hz] at upper
  obtain ⟨z,lower,upper⟩ := farthest v
  let d := G.dist v z
  obtain ⟨p,pl⟩ := hc.exists_walk_length_eq_dist v z
  have pDist (a : ℕ) (ha : a ≤ d) : G.dist v (p.getVert a) = a :=
    distance_at hc p pl a (by omega)
  let f : Fin (d-t) ↪ α := ⟨fun a => p.getVert (t+(a : ℕ)+1), by
    intro a b eq
    have al := a.isLt
    have bl := b.isLt
    have same := congrArg (G.dist v) eq
    change G.dist v (p.getVert (t+(a : ℕ)+1)) =
      G.dist v (p.getVert (t+(b : ℕ)+1)) at same
    rw [pDist _ (by omega),pDist _ (by omega)] at same
    exact Fin.ext (by omega)⟩
  let F := (univ : Finset (Fin (d-t))).map f
  have fcard : F.card = d-t := by simp [F]
  have outsideF (w : α) (hw : w ∈ F) : t < G.dist v w := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hw
    have al := a.isLt
    change t < G.dist v (p.getVert (t+(a : ℕ)+1))
    rw [pDist _ (by omega)]
    omega
  have sepVF : Disjoint V F := Finset.disjoint_left.mpr fun w vw fw =>
    (not_lt_of_ge (near w vw)) (outsideF w fw)
  by_cases enough : 2*r ≤ d+t+1
  · have total := card_le_univ (V ∪ F)
    rw [card_union_of_disjoint sepVF,fcard] at total
    omega
  let i := d-r+1
  let ell := r-i
  have il : i ≤ d := by omega
  have ltEll : t < ell := by omega
  let x := p.getVert i
  have xv : G.dist x v = i := by
    rw [G.dist_comm]
    exact pDist i il
  obtain ⟨y,xy,_⟩ := farthest x
  let e := G.dist v y
  have ed : e ≤ d := upper y
  have ellE : ell ≤ e := by
    have tr := hc.dist_triangle (u := x) (v := v) (w := y)
    rw [xv] at tr
    omega
  obtain ⟨q,ql⟩ := hc.exists_walk_length_eq_dist v y
  have qDist (j : ℕ) (hj : j ≤ e) : G.dist v (q.getVert j) = j :=
    distance_at hc q ql j (by omega)
  let g : Fin (ell-t) ↪ α := ⟨fun j => q.getVert (e-(j : ℕ)), by
    intro a b eq
    have al := a.isLt
    have bl := b.isLt
    have same := congrArg (G.dist v) eq
    change G.dist v (q.getVert (e-(a : ℕ))) =
      G.dist v (q.getVert (e-(b : ℕ))) at same
    rw [qDist _ (by omega),qDist _ (by omega)] at same
    exact Fin.ext (by omega)⟩
  let H := (univ : Finset (Fin (ell-t))).map g
  have hcard : H.card = ell-t := by simp [H]
  have outsideH (w : α) (hw : w ∈ H) : t < G.dist v w := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hw
    have jl := j.isLt
    change t < G.dist v (q.getVert (e-(j : ℕ)))
    rw [qDist _ (by omega)]
    omega
  have sepFH : Disjoint F H := by
    apply Finset.disjoint_left.mpr
    intro w fw hw
    obtain ⟨a,_,rfl⟩ := mem_map.mp fw
    obtain ⟨j,_,same⟩ := mem_map.mp hw
    have al := a.isLt
    have jl := j.isLt
    let b := t+(a : ℕ)+1
    change q.getVert (e-(j : ℕ)) = p.getVert b at same
    have bl : b ≤ d := by omega
    have idx := congrArg (G.dist v) same
    rw [qDist _ (by omega),pDist b bl] at idx
    have tail := dist_le (q.drop (e-(j : ℕ)))
    rw [Walk.drop_length,ql,same] at tail
    have tailBound : G.dist (p.getVert b) y ≤ (j : ℕ) := by omega
    have tr := hc.dist_triangle (u := x) (v := p.getVert b) (w := y)
    by_cases bi : b ≤ i
    · have first := distance_along hc p b i bi (by omega)
      rw [G.dist_comm] at first
      change G.dist x (p.getVert b) ≤ i-b at first
      omega
    · have first := distance_along hc p i b (by omega) (by omega)
      change G.dist x (p.getVert b) ≤ b-i at first
      omega
  have sep : Disjoint (V ∪ F) H := by
    apply Finset.disjoint_left.mpr
    intro w vw hw
    rcases mem_union.mp vw with vw | fw
    · exact (not_lt_of_ge (near w vw)) (outsideH w hw)
    · exact Finset.disjoint_left.mp sepFH fw hw
  have total := card_le_univ ((V ∪ F) ∪ H)
  rw [card_union_of_disjoint sep,card_union_of_disjoint sepVF,fcard,hcard] at total
  omega

end OutsideBall

namespace PeakSum

variable {α : Type} [DecidableEq α] {G : SimpleGraph α}
    {A : Finset α} {I : α → Finset α}

/-- Give preference to high neighbors. If a selected low neighbor v
were adjacent to an unselected high neighbor b, b could replace v. -/
lemma prefer (thin : (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)) (k : ℕ) (h : α)
    (good : ((I h) ⊆ A ∧ (∀ p ∈ (I h), G.Adj h p) ∧ G.IsIndepSet ((I h) : Set α)))
    (best : ∀ S : Finset α, (S ⊆ A ∧ (∀ p ∈ S, G.Adj h p) ∧ G.IsIndepSet (S : Set α)) → S.card ≤ (I h).card) :
    ∃ S : Finset α, (S ⊆ A ∧ (∀ p ∈ S, G.Adj h p) ∧ G.IsIndepSet (S : Set α)) ∧ S.card = (I h).card ∧
      ∀ v ∈ S, (I v).card < k → ∀ b ∈ A, k < (I b).card → G.Adj h b → ¬ G.Adj v b := by
  classical
  let H := A.filter fun b => k < (I b).card
  let F := H.powerset.filter fun J => (J ⊆ A ∧ (∀ p ∈ J, G.Adj h p) ∧ G.IsIndepSet (J : Set α))
  have ne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    empty_subset _,by simp,by simp⟩⟩
  obtain ⟨J,jf,maxi⟩ := F.exists_max_image card ne
  obtain ⟨js,jc⟩ := mem_filter.mp jf
  have high (u : α) (uj : u ∈ J) := (mem_filter.mp (mem_powerset.mp js uj)).2
  obtain ⟨S,sc,sub,sz⟩ := extend_choice G thin A h J jc (I h).card ⟨I h,good,le_rfl⟩
  refine ⟨S,sc,le_antisymm (best S sc) sz,?_⟩
  intro v vs low b ba large hb vb
  have bj : b ∉ J := fun bj => sc.2.2 vs (sub bj) vb.ne vb
  have misses (u : α) (uj : u ∈ J) : ¬ G.Adj b u := by
    intro bu
    have same := thin hb.ne (sc.2.1 v vs) vb.symm (jc.2.1 u uj) bu
    rw [← same] at uj
    exact (high v uj).not_ge low.le
  have larger : insert b J ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨ba,large⟩)
      (mem_powerset.mp js)), insert_subset ba jc.1,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hb
      exact jc.2.1 a ha
    intro x hx y hy n
    rcases mem_insert.mp (show x ∈ insert b J from hx) with eq | xj <;>
      rcases mem_insert.mp (show y ∈ insert b J from hy) with eq' | yj
    · exact (n (eq.trans eq'.symm)).elim
    · rw [eq]
      exact misses _ yj
    · rw [eq']
      exact fun e => misses x xj e.symm
    exact jc.2.2 xj yj n
  have bad := maxi _ larger
  rw [card_insert_of_notMem bj] at bad
  omega

end PeakSum

namespace PeakSum

variable {α : Type} [DecidableEq α] {G : SimpleGraph α}
    {A : Finset α} {I : α → Finset α}

/-- Give each vertex with score below k a budget proportional to its
shortfall. Allocate it among high neighbors that selected this vertex.
The preference rule makes those high neighbors independent. -/
lemma select_tax (thin : (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)) (k : ℕ)
    (good : ∀ v ∈ A, ((I v) ⊆ A ∧ (∀ p ∈ (I v), G.Adj v p) ∧ G.IsIndepSet ((I v) : Set α)))
    (best : ∀ v ∈ A, ∀ S : Finset α, (S ⊆ A ∧ (∀ p ∈ S, G.Adj v p) ∧ G.IsIndepSet (S : Set α)) → S.card ≤ (I v).card)
    (dense : k * A.card < ∑ v ∈ A, (I v).card)
    (w : α → ℝ) (positive : ∀ v, 0 ≤ w v)
    (zero : ∀ v ∈ A, k ≤ (I v).card → w v = 0)
    (budget : ∀ v ∈ A, w v * (I v).card ≤ ((k - (I v).card : ℕ) : ℝ)) :
    ∃ h ∈ A, k < (I h).card ∧ ∃ S : Finset α, (S ⊆ A ∧ (∀ p ∈ S, G.Adj h p) ∧ G.IsIndepSet (S : Set α)) ∧ S.card = (I h).card ∧
      (∑ v ∈ S, w v) < (((I h).card - k : ℕ) : ℝ) := by
  classical
  let H := A.filter fun h => k < (I h).card
  have pick (h : α) (ha : h ∈ A) :
      ∃ S : Finset α, (S ⊆ A ∧ (∀ p ∈ S, G.Adj h p) ∧ G.IsIndepSet (S : Set α)) ∧ S.card = (I h).card ∧
        ∀ v ∈ S, (I v).card < k → ∀ b ∈ A, k < (I b).card → G.Adj h b → ¬ G.Adj v b := by
    exact prefer thin k h (good h ha) (best h ha)
  choose! S chosen using pick
  let T (v : α) := H.filter fun h => v ∈ S h
  have row (v : α) (va : v ∈ A) :
      w v * (T v).card ≤ ((k - (I v).card : ℕ) : ℝ) := by
    by_cases above : k ≤ (I v).card
    · rw [zero v va above,zero_mul]
      exact Nat.cast_nonneg _
    have sel (x : α) (xt : x ∈ T v) :
        x ∈ A ∧ k < (I x).card ∧ v ∈ S x ∧ G.Adj v x := by
      obtain ⟨xh,vx⟩ := mem_filter.mp xt
      obtain ⟨xa,hi⟩ := mem_filter.mp xh
      exact ⟨xa,hi,vx,((chosen x xa).1.2.1 v vx).symm⟩
    have tv : ((T v) ⊆ A ∧ (∀ p ∈ (T v), G.Adj v p) ∧ G.IsIndepSet ((T v) : Set α)) := by
      refine ⟨fun x hx => (sel x hx).1,fun x hx => (sel x hx).2.2.2,?_⟩
      intro x hx y hy _ e
      obtain ⟨xa,_,vx,_⟩ := sel x hx
      obtain ⟨ya,yi,_,vy⟩ := sel y hy
      exact (chosen x xa).2.2 v vx (by omega) y ya yi e vy
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best v va _ tv)) (positive v)).trans (budget v va)
  have total : (∑ h ∈ H, ∑ v ∈ S h, w v) = ∑ v ∈ A, w v * (T v).card := by
    have count (v : α) : w v * (T v).card = ∑ h ∈ H, if v ∈ S h then w v else 0 := by
      simp only [T,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    simp_rw [count]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro h hh
    rw [← sum_filter]
    have inc := (chosen h (mem_filter.mp hh).1).1.1
    have eq : A.filter (fun v => v ∈ S h) = S h := by
      ext v
      exact mem_filter.trans ⟨And.right,fun e => ⟨inc e,e⟩⟩
    rw [eq]
  have strict : (∑ v ∈ A, (k - (I v).card)) < ∑ h ∈ H, ((I h).card - k) := by
    have same : (∑ v ∈ A, ((I v).card + (k - (I v).card))) =
        ∑ v ∈ A, (k + (if k < (I v).card then (I v).card - k else 0)) := by
      apply sum_congr rfl
      intro v _
      split <;> omega
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm A.card,← sum_filter] at same
    unfold H
    omega
  by_contra no
  have rev (h : α) (hh : h ∈ H) : (((I h).card - k : ℕ) : ℝ) ≤ ∑ v ∈ S h, w v := by
    obtain ⟨ha,hi⟩ := mem_filter.mp hh
    obtain ⟨r,sz,_⟩ := chosen h ha
    exact le_of_not_gt fun gt => no ⟨h,ha,hi,S h,r,sz,gt⟩
  have contradiction := sum_le_sum rev
  rw [total] at contradiction
  have bound := contradiction.trans (sum_le_sum row)
  have backwards : (∑ h ∈ H, ((I h).card - k)) ≤ ∑ v ∈ A, (k - (I v).card) := by
    exact_mod_cast bound
  exact strict.not_ge backwards

end PeakSum

namespace PeakSum

variable {α : Type} [DecidableEq α] {G : SimpleGraph α}
    {A : Finset α} {I : α → Finset α}

/-- At a carefully selected high vertex, the sum of neighbor scores
capped at k exceeds k² by more than the vertex's own excess. -/
lemma strong_peak (thin : (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)) (k : ℕ) (hk : 2 ≤ k)
    (good : ∀ v ∈ A, ((I v) ⊆ A ∧ (∀ p ∈ (I v), G.Adj v p) ∧ G.IsIndepSet ((I v) : Set α)))
    (best : ∀ v ∈ A, ∀ S : Finset α, (S ⊆ A ∧ (∀ p ∈ S, G.Adj v p) ∧ G.IsIndepSet (S : Set α)) → S.card ≤ (I v).card)
    (nonzero : ∀ v ∈ A, 0 < (I v).card)
    (dense : k * A.card < ∑ v ∈ A, (I v).card) :
    ∃ h ∈ A, k < (I h).card ∧ ∃ S : Finset α, (S ⊆ A ∧ (∀ p ∈ S, G.Adj h p) ∧ G.IsIndepSet (S : Set α)) ∧ S.card = (I h).card ∧
      (∑ v ∈ S, ((k - (I v).card : ℕ) : ℝ) / (I v).card) < (((I h).card - k : ℕ) : ℝ) ∧
      k^2 + ((I h).card - k) < ∑ v ∈ S, min (I v).card k := by
  let w (v : α) := k - (I v).card
  let f (v : α) := (w v : ℝ) / (I v).card
  have pos (v : α) : 0 ≤ f v := by unfold f; positivity
  have balance (v : α) (va : v ∈ A) : f v * (I v).card = (w v : ℝ) :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (nonzero v va).ne')
  have zero (v : α) (_ : v ∈ A) (h : k ≤ (I v).card) : f v = 0 := by
    simp [f,w,Nat.sub_eq_zero_of_le h]
  obtain ⟨h,ha,high,S,sc,sz,small⟩ := select_tax thin k good best dense f pos zero
    (fun v va => (balance v va).le)
  refine ⟨h,ha,high,S,sc,sz,small,?_⟩
  have strict : (∑ v ∈ S, w v) < (k-1)*((I h).card-k) := by
    have each (v : α) (vs : v ∈ S) :
        (w v : ℝ) ≤ ((k-1 : ℕ) : ℝ) * f v := by
      by_cases ge : k ≤ (I v).card
      · simp [zero v (sc.1 vs) ge,w,Nat.sub_eq_zero_of_le ge]
      rw [← balance v (sc.1 vs),mul_comm (f v)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (pos v)
    have le := sum_le_sum each
    rw [← mul_sum] at le
    have strictR := le.trans_lt (mul_lt_mul_of_pos_left small
      (Nat.cast_pos.mpr (show 0 < k-1 by omega)))
    exact_mod_cast strictR
  have eq : (∑ v ∈ S, (w v + min (I v).card k)) = ∑ _v ∈ S, k := by
    apply sum_congr rfl
    intro v _
    unfold w
    omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,sz] at eq
  have decomp : (I h).card * k =
      (k-1) * ((I h).card - k) + (k^2 + ((I h).card - k)) := by
    have : (I h).card = k + ((I h).card - k) := by omega
    calc
      _ = (k + ((I h).card - k)) * k := congrArg (fun n => n*k) this
      _ = _ := by
        rw [Nat.sub_mul, one_mul, Nat.add_mul, pow_two]
        have le := Nat.mul_le_mul_right ((I h).card - k) (show 1 ≤ k by omega)
        rw [one_mul] at le
        rw [Nat.mul_comm ((I h).card - k) k]
        omega
  omega

end PeakSum

namespace PeakSum

variable {α : Type}

/-- A high vertex of score k+e can be chosen with e+2 neighbors
that each give a score sum greater than 2k with that vertex. -/
lemma large_rows (S : Finset α) (s : α → ℕ) (k e : ℕ) (sz : S.card = k + e)
    (rich : k^2 + e < ∑ v ∈ S, min (s v) k) :
    e+2 ≤ (S.filter fun v => k < e + s v).card := by
  let T := S.filter fun v => k < e + s v
  have row (v : α) (_ : v ∈ S) :
      e + min (s v) k ≤ k + if k < e+s v then e else 0 := by
    split <;> omega
  have bound := sum_le_sum row
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at bound
  change S.card * e + _ ≤ S.card * k + T.card * e at bound
  rw [sz] at bound
  by_contra! no
  have few : T.card ≤ e+1 := by exact Nat.le_of_lt_succ no
  have lim := Nat.mul_le_mul_right e few
  have eq : (k+e)*k+(e+1)*e = (k+e)*e+(k^2+e) := by ring
  omega

end PeakSum

namespace PeakSum

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {A N : Finset α} {I : α → Finset α}

/-- Each neighbor can count itself in place of the root. Its remaining
choices have distance two and cannot occur at another neighbor. -/
lemma two_layers (hc : G.Connected) (thin : (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b))
    (good : ∀ a, ((I a) ⊆ A ∧ (∀ p ∈ (I a), G.Adj a p) ∧ G.IsIndepSet ((I a) : Set α)))
    (v : α) (va : v ∈ A) (sub : N ⊆ A) (rowAdj : ∀ a ∈ N, G.Adj v a) :
    ((∑ a ∈ N, (I a).card) + 1 ≤ A.card) ∧
    ((∑ a ∈ N, (I a).card) + 1 + (2*G.radius.toNat - 5) ≤ Fintype.card α) := by
  classical
  have pick (a : α) : ∃ J : Finset α, J ⊆ A ∧ (∀ w ∈ J, G.Adj a w) ∧
      G.IsIndepSet (J : Set α) ∧ (I a).card ≤ J.card ∧ (G.Adj v a → v ∈ J) := by
    by_cases e : G.Adj v a
    · have sing : (({v} : Finset α) ⊆ A ∧ (∀ p ∈ ({v} : Finset α), G.Adj a p) ∧ G.IsIndepSet (({v} : Finset α) : Set α)) :=
        ⟨singleton_subset_iff.mpr va,fun w hw => (mem_singleton.mp hw).symm ▸ e.symm,by simp⟩
      obtain ⟨J,r,contains,score⟩ := extend_choice G thin A a {v} sing (I a).card
        ⟨I a,good a,le_rfl⟩
      exact ⟨J,r.1,r.2.1,r.2.2,score,fun _ => contains (mem_singleton_self _)⟩
    exact ⟨I a,(good a).1,(good a).2.1,(good a).2.2,le_rfl,fun h => (e h).elim⟩
  choose J inc adj ind score root using pick
  let B (a : α) := insert a ((J a).erase v)
  have branchSize (a : α) (ha : a ∈ N) : (I a).card ≤ (B a).card := by
    have av : a ∉ (J a).erase v := fun h => G.irrefl (adj a a (mem_erase.mp h).2)
    change (I a).card ≤ (insert a ((J a).erase v)).card
    rw [card_insert_of_notMem av, card_erase_add_one (root a (rowAdj a ha))]
    exact score a
  have secondMiss {a w : α} (ha : a ∈ N) (hw : w ∈ (J a).erase v) : ¬ G.Adj v w := by
    exact ind a (root a (rowAdj a ha)) (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm
  have dis : (N : Set α).PairwiseDisjoint B := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro w wa wb
    rcases mem_insert.mp wa with e | wa <;> rcases mem_insert.mp wb with g | wb
    · exact ne (e.symm.trans g)
    · exact secondMiss hb wb (e.symm ▸ rowAdj a ha)
    · exact secondMiss ha wa (g.symm ▸ rowAdj b hb)
    · exact ne (thin (mem_erase.mp wa).1.symm (rowAdj a ha) (adj a w (mem_erase.mp wa).2).symm
        (rowAdj b hb) (adj b w (mem_erase.mp wb).2).symm)
  let V := N.biUnion B
  have vn : v ∉ V := by
    intro h
    obtain ⟨a,ha,hv⟩ := mem_biUnion.mp h
    exact (mem_insert.mp hv).elim (rowAdj a ha).ne (fun hv => (mem_erase.mp hv).1 rfl)
  have close (w : α) (hw : w ∈ V) : G.dist v w ≤ 2 := by
    obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hw
    rcases mem_insert.mp hb with eq | ve
    · rw [eq, dist_eq_one_iff_adj.mpr (rowAdj a ha)]
      decide
    · have tr := hc.dist_triangle (u := v) (v := a) (w := w)
      rw [dist_eq_one_iff_adj.mpr (rowAdj a ha),
        dist_eq_one_iff_adj.mpr (adj a w (mem_erase.mp ve).2)] at tr
      exact tr
  have small : V ⊆ A := by
    intro w hw
    obtain ⟨a,ha,hb⟩ := mem_biUnion.mp hw
    exact insert_subset (sub ha) ((erase_subset _ _).trans (inc a)) hb
  have bound : (∑ a ∈ N, (I a).card) + 1 ≤ (insert v V).card := by
    rw [card_insert_of_notMem vn]
    unfold V
    rw [card_biUnion dis]
    exact Nat.add_le_add_right (sum_le_sum branchSize) _
  refine ⟨bound.trans (card_le_card (insert_subset va small)),?_⟩
  refine (Nat.add_le_add_right bound _).trans
    (OutsideBall.count G hc G.radius.toNat 2 rfl v (insert v V) ?_)
  intro w hw
  rcases mem_insert.mp hw with rfl | sub
  · simp
  exact close w sub

end PeakSum

def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    G.Connected → (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    2*G.radius.toNat - 1 ≤ G.path → 4 ≤ G.radius.toNat →
    G.path = G.radius.toNat + 4 →
    (G.radius.toNat : ℝ) + G.l ≤ (G.path : ℝ)

def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    G.Connected → (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    G.path = 9 → ∀ (k : ℕ) (A : Finset α) (I : α → Finset α) (h : α) (S : Finset α),
    4 ≤ G.radius.toNat → 5 ≤ k → G.path = G.radius.toNat + k →
    2*G.radius.toNat - 1 ≤ G.path →
    k * Fintype.card α < ∑ v, indepNeighborsCard G v →
    ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) →
    (∀ v, I v ⊆ A) →
    (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
      ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ T, (J v ∩ T).card) ≤ k*T.card) →
    (∀ v ∈ A, ∀ U : Finset α, U ⊆ A → (∀ a ∈ U, G.Adj v a) →
      G.IsIndepSet (U : Set α) → U.card ≤ (I v).card) →
    (∀ T : Finset α, T ⊆ A → T.Nonempty →
      (∀ x ∈ T, ∀ y ∈ A, G.Adj x y → y ∈ T) → A ⊆ T) →
    (∀ x, ∃ v ∈ A, G.dist x v ≤ 2 ∨
      G.dist x v + (if 2 ≤ G.indepNeighborsCard x then 1 else 0) < G.radius.toNat) →
    (∀ x ∈ A, k < 2*(I x).card) →
    (∀ x ∈ A, 2*(I x).card = k+1 → ∀ y ∈ A, G.Adj x y → y ∈ I x) →
    (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → k+2 ≤ (I x).card + (I y).card) →
    (∀ x ∈ A, ∀ U : Finset α, U ⊆ A → (∀ v ∈ U, G.Adj x v) →
      (∑ v ∈ U, (I v).card)+1 ≤ A.card ∧
      (∑ v ∈ U, (I v).card)+1+(2*G.radius.toNat-5) ≤ Fintype.card α) →
    h ∈ A → k < (I h).card → S ⊆ A → (∀ a ∈ S, G.Adj h a) →
    G.IsIndepSet (S : Set α) → S.card = (I h).card →
    (∑ a ∈ S, ((k-(I a).card : ℕ) : ℝ)/(I a).card) < (((I h).card-k : ℕ) : ℝ) →
    k^2 + ((I h).card-k) < ∑ a ∈ S, min (I a).card k →
    (I h).card-k+2 ≤ (S.filter fun a => 2*k < (I h).card + (I a).card).card →
    k^2+((I h).card-k)+2 ≤ A.card →
    k^2+((I h).card-k)+2*G.radius.toNat ≤ Fintype.card α + 3 →
    (∑ v ∈ A, (I v).card) ≤ k * A.card

def H3 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    G.Connected → (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    10 ≤ G.path → ∀ (k : ℕ) (A : Finset α) (I : α → Finset α) (h : α) (S : Finset α),
    4 ≤ G.radius.toNat → 5 ≤ k → G.path = G.radius.toNat + k →
    2*G.radius.toNat - 1 ≤ G.path →
    k * Fintype.card α < ∑ v, indepNeighborsCard G v →
    ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) →
    (∀ v, I v ⊆ A) →
    (∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
      ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ T, (J v ∩ T).card) ≤ k*T.card) →
    (∀ v ∈ A, ∀ U : Finset α, U ⊆ A → (∀ a ∈ U, G.Adj v a) →
      G.IsIndepSet (U : Set α) → U.card ≤ (I v).card) →
    (∀ T : Finset α, T ⊆ A → T.Nonempty →
      (∀ x ∈ T, ∀ y ∈ A, G.Adj x y → y ∈ T) → A ⊆ T) →
    (∀ x, ∃ v ∈ A, G.dist x v ≤ 2 ∨
      G.dist x v + (if 2 ≤ G.indepNeighborsCard x then 1 else 0) < G.radius.toNat) →
    (∀ x ∈ A, k < 2*(I x).card) →
    (∀ x ∈ A, 2*(I x).card = k+1 → ∀ y ∈ A, G.Adj x y → y ∈ I x) →
    (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → k+2 ≤ (I x).card + (I y).card) →
    (∀ x ∈ A, ∀ U : Finset α, U ⊆ A → (∀ v ∈ U, G.Adj x v) →
      (∑ v ∈ U, (I v).card)+1 ≤ A.card ∧
      (∑ v ∈ U, (I v).card)+1+(2*G.radius.toNat-5) ≤ Fintype.card α) →
    h ∈ A → k < (I h).card → S ⊆ A → (∀ a ∈ S, G.Adj h a) →
    G.IsIndepSet (S : Set α) → S.card = (I h).card →
    (∑ a ∈ S, ((k-(I a).card : ℕ) : ℝ)/(I a).card) < (((I h).card-k : ℕ) : ℝ) →
    k^2 + ((I h).card-k) < ∑ a ∈ S, min (I a).card k →
    (I h).card-k+2 ≤ (S.filter fun a => 2*k < (I h).card + (I a).card).card →
    k^2+((I h).card-k)+2 ≤ A.card →
    k^2+((I h).card-k)+2*G.radius.toNat ≤ Fintype.card α + 3 →
    (∑ v ∈ A, (I v).card) ≤ k * A.card

theorem main : H1 → H2 → H3 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3.H4 := by
  intro short atNine longer α _ _ _ G _ hc free hr hp bal _ _ _ _ cover _ _
  classical
  have thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b := by
    intro x y a b xy xa ya xb yb
    by_contra ab
    exact free ⟨x,a,y,b,xa.ne,xy,xb.ne,ya.ne.symm,ab,yb.ne,xa,ya.symm,yb,xb.symm⟩
  by_cases gap : G.path = G.radius.toNat + 4
  · exact short G hc thin bal hr gap
  let k := G.path - G.radius.toNat
  have hk : 5 ≤ k := by omega
  have len : G.path = G.radius.toNat + k := by omega
  by_contra! bad
  have hMean : (k : ℝ) < G.l := by
    rw [len,Nat.cast_add] at bad
    exact lt_of_add_lt_add_left bad
  have total : k * Fintype.card α < ∑ v, indepNeighborsCard G v :=
    lt_of_not_ge fun le => hMean.not_ge (DenseSet.mean_of_sum G k le)
  obtain ⟨A,I,hi,inc,dense,small,mx⟩ := DenseSet.minimum_witness G k hMean
  have deg := DenseSet.independent_floor G thin k A I hi inc dense small mx
  have iso := SmallScore.isolated G thin k A I hi inc dense small mx
  have edge := SmallScore.edge_sum G thin k A I hi inc dense small mx
  have conn := DenseSet.connected_part hi.1 inc dense (fun T sub => small T sub I hi)
  have projected : k * A.card < ∑ v ∈ A, (I v ∩ A).card := by
    have eq (v : α) : I v ∩ A = I v := inter_eq_left.mpr (inc v)
    simpa only [eq] using dense
  have reach := cover I hi.1 hi.2 A projected
  have layers (x : α) (xa : x ∈ A) (U : Finset α) (u : U ⊆ A)
      (adj : ∀ v ∈ U, G.Adj x v) :=
    PeakSum.two_layers hc thin (I := I) (fun a => ⟨inc a,hi.1 a,hi.2 a⟩) x xa u adj
  obtain ⟨h,ha,large,S,sc,sz,budget,rich⟩ :=
    PeakSum.strong_peak thin k (by omega) (A := A) (I := I)
      (fun v _ => ⟨inc v,hi.1 v,hi.2 v⟩)
      (fun v va J r => mx v va J r.1 r.2.1 r.2.2)
      (fun v va => by have := deg v va; omega) dense
  let e := (I h).card - k
  have rows := PeakSum.large_rows S (fun v => (I v).card) k e (by omega) rich
  have feq : S.filter (fun a => k < e + (I a).card) =
      S.filter (fun a => 2*k < (I h).card + (I a).card) := by
    apply Finset.filter_congr
    intro a _
    omega
  rw [feq] at rows
  obtain ⟨ac,ng⟩ := layers h ha S sc.1 sc.2.1
  have cmp : (∑ a ∈ S, min (I a).card k) ≤ ∑ a ∈ S, (I a).card :=
    sum_le_sum fun a _ => min_le_left _ _
  apply dense.not_ge
  by_cases p9 : G.path = 9
  · exact atNine G hc thin p9 k A I h S hr hk len bal total hi inc small mx conn reach
      deg iso (fun x xa y ya => edge x y xa ya) layers ha large sc.1 sc.2.1 sc.2.2
      sz budget rich rows (by omega) (by omega)
  exact longer G hc thin (by omega) k A I h S hr hk len bal total hi inc small mx conn reach
    deg iso (fun x xa y ya => edge x y xa ya) layers ha large sc.1 sc.2.1 sc.2.2
    sz budget rich rows (by omega) (by omega)

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3_H4_R1
