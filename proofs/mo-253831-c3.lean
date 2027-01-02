import OMAStatements.S_mo_253831_c3

/-!
Linear-time algorithm and correctness proof for finding a sparse basis of the null space of the
adjacency matrix of any finite tree `T : SimpleGraph (Fin n)`.

Overview of the proof:
1. Root `T` at vertex `0` via unique paths in a tree (`upPath`), defining `depth`, `parent`,
   `children`, and `sub`.
2. Define a single-pass bottom-up dynamic program classifying each vertex as `isFree` (no `isFree`
   child) or forced (at least one `isFree` child), assigning each vertex a positive `weight` and
   selecting a minimum-weight `isFree` child `chosen v` for every forced vertex `v`.
3. Construct sparse `{-1, 0, 1}` kernel vectors `dVec v` (supported on `dSupp v` of size `weight v`)
   and the pivot basis `{dVec 0}` (if `0` is free) together with `{dVec u - dVec (chosen (parent u))}`
   for every non-chosen free child `u`. Prove that these vectors lie in `ker (T.adjMatrix ℚ)`, are
   linearly independent, span the full null space, and have total support size at most `2 * n`
   via the structural invariant `emitWeightSub v + 2 * weight v ≤ 2 * (sub v).card`.
4. Implement the three-phase RAM program (`stmtBFS`, `stmtDP`, `stmtEmit` with `stmtDrainStack`)
   in `OMA.S_mo_253831_c3.Stmt`, and verify termination, exact output decoding, and a linear step
   bound `steps ≤ 2000 * n`.
-/

namespace OMA.P_mo_253831_c3

open OMA.S_mo_253831_c3
open scoped Matrix

/-! Section 1: Rooted tree structure -/

section TreeMath

variable {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree)

lemma pos_n {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) : 0 < n := by
  have hne : Nonempty (Fin n) := hT.1.nonempty
  exact Fin.pos (Classical.arbitrary (Fin n))

def r0 {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) : Fin n := ⟨0, pos_n T hT⟩

noncomputable def upPath (v : Fin n) : T.Walk v (r0 T hT) :=
  Classical.choose (hT.existsUnique_path v (r0 T hT))

lemma upPath_isPath (v : Fin n) : (upPath T hT v).IsPath :=
  (Classical.choose_spec (hT.existsUnique_path v (r0 T hT))).1

lemma upPath_unique {v : Fin n} (p : T.Walk v (r0 T hT)) (hp : p.IsPath) :
    p = upPath T hT v :=
  (Classical.choose_spec (hT.existsUnique_path v (r0 T hT))).2 p hp

noncomputable def depth (v : Fin n) : ℕ :=
  (upPath T hT v).length

noncomputable def parent (v : Fin n) : Fin n :=
  match upPath T hT v with
  | .nil => r0 T hT
  | .cons (v := w) _ _ => w

lemma upPath_r0 : upPath T hT (r0 T hT) = SimpleGraph.Walk.nil :=
  (upPath_unique T hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

lemma depth_r0 : depth T hT (r0 T hT) = 0 := by
  simp [depth, upPath_r0]

lemma parent_r0 : parent T hT (r0 T hT) = r0 T hT := by
  simp [parent, upPath_r0]

lemma depth_lt_n (v : Fin n) : depth T hT v < n := by
  have hp := upPath_isPath T hT v
  have hlen : (upPath T hT v).support.length = depth T hT v + 1 :=
    SimpleGraph.Walk.length_support _
  have hcard : (upPath T hT v).support.length ≤ Fintype.card (Fin n) :=
    hp.support_nodup.length_le_card
  simp only [Fintype.card_fin] at hcard
  omega

lemma upPath_eq_cons_of_ne {v : Fin n} (hv : v ≠ r0 T hT) :
    ∃ (h : T.Adj v (parent T hT v)),
      upPath T hT v = SimpleGraph.Walk.cons h (upPath T hT (parent T hT v)) := by
  unfold parent
  generalize heq : upPath T hT v = p
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ w _ h q =>
    have hp : (SimpleGraph.Walk.cons h q).IsPath := heq ▸ upPath_isPath T hT v
    have hq : q.IsPath := hp.of_cons
    have hqu : q = upPath T hT w := upPath_unique T hT q hq
    refine ⟨h, ?_⟩
    rw [hqu]

lemma adj_parent {v : Fin n} (hv : v ≠ r0 T hT) : T.Adj v (parent T hT v) :=
  (upPath_eq_cons_of_ne T hT hv).1

lemma depth_eq_succ_parent {v : Fin n} (hv : v ≠ r0 T hT) :
    depth T hT v = depth T hT (parent T hT v) + 1 := by
  obtain ⟨_, heq⟩ := upPath_eq_cons_of_ne T hT hv
  simp [depth, heq]

lemma depth_lt_of_mem_support {u v : Fin n} (hne : u ≠ v) (hu : u ∈ (upPath T hT v).support) :
    depth T hT u < depth T hT v := by
  have hp := upPath_isPath T hT v
  have hdrop : ((upPath T hT v).dropUntil u hu).IsPath := hp.dropUntil hu
  have huniq : (upPath T hT v).dropUntil u hu = upPath T hT u :=
    upPath_unique T hT _ hdrop
  have hspec := SimpleGraph.Walk.take_spec (upPath T hT v) hu
  have hlen : ((upPath T hT v).takeUntil u hu).length + ((upPath T hT v).dropUntil u hu).length =
      (upPath T hT v).length := by
    rw [← SimpleGraph.Walk.length_append, hspec]
  have hpos : 0 < ((upPath T hT v).takeUntil u hu).length := by
    cases htk : (upPath T hT v).takeUntil u hu with
    | nil => exact absurd rfl hne.symm
    | cons _ _ => simp
  rw [huniq] at hlen
  unfold depth
  omega

lemma parent_eq_of_adj_not_mem {u v : Fin n} (huv : T.Adj u v)
    (hu : u ∉ (upPath T hT v).support) : parent T hT u = v := by
  have hp : (SimpleGraph.Walk.cons huv (upPath T hT v)).IsPath :=
    SimpleGraph.Walk.IsPath.cons (upPath_isPath T hT v) hu
  have huniq : SimpleGraph.Walk.cons huv (upPath T hT v) = upPath T hT u :=
    upPath_unique T hT _ hp
  unfold parent
  rw [← huniq]

lemma adj_eq_parent_or {u v : Fin n} (huv : T.Adj u v) :
    parent T hT u = v ∨ parent T hT v = u := by
  by_cases hu : u ∈ (upPath T hT v).support
  · right
    have hlt : depth T hT u < depth T hT v := depth_lt_of_mem_support T hT huv.ne hu
    have hv : v ∉ (upPath T hT u).support := by
      intro hv
      have hlt2 : depth T hT v < depth T hT u := depth_lt_of_mem_support T hT huv.ne.symm hv
      omega
    exact parent_eq_of_adj_not_mem T hT huv.symm hv
  · left
    exact parent_eq_of_adj_not_mem T hT huv hu

lemma adj_parent_iff_children {v u : Fin n} :
    (T.Adj v u ∧ u ≠ parent T hT v) ↔ (u ≠ r0 T hT ∧ parent T hT u = v) := by
  constructor
  · rintro ⟨hvu, hne⟩
    rcases adj_eq_parent_or T hT hvu with hp | hp
    · exact absurd hp.symm hne
    · refine ⟨?_, hp⟩
      rintro rfl
      rw [parent_r0] at hp
      exact hvu.ne hp.symm
  · rintro ⟨hu, rfl⟩
    refine ⟨(adj_parent T hT hu).symm, ?_⟩
    intro heq
    have h1 := depth_eq_succ_parent T hT hu
    by_cases hp0 : parent T hT u = r0 T hT
    · rw [hp0, parent_r0] at heq
      exact hu heq
    · have h2 := depth_eq_succ_parent T hT hp0
      rw [← heq] at h2
      omega

noncomputable def children (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => u ≠ r0 T hT ∧ parent T hT u = v)

lemma mem_children_iff {v u : Fin n} :
    u ∈ children T hT v ↔ u ≠ r0 T hT ∧ parent T hT u = v := by
  simp [children]

lemma mem_children_iff_adj {v u : Fin n} :
    u ∈ children T hT v ↔ T.Adj v u ∧ u ≠ parent T hT v := by
  rw [mem_children_iff, adj_parent_iff_children]

lemma depth_child {v c : Fin n} (hc : c ∈ children T hT v) :
    depth T hT c = depth T hT v + 1 := by
  rw [mem_children_iff] at hc
  rw [depth_eq_succ_parent T hT hc.1, hc.2]

lemma children_disjoint {v w : Fin n} (h : v ≠ w) :
    Disjoint (children T hT v) (children T hT w) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rw [mem_children_iff] at hu1 hu2
  exact h (hu1.2.symm.trans hu2.2)

lemma neighborFinset_eq_children_or_insert [DecidableRel T.Adj] (v : Fin n) :
    T.neighborFinset v =
      if v = r0 T hT then children T hT v else insert (parent T hT v) (children T hT v) := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset]
  split_ifs with hv
  · subst hv
    rw [mem_children_iff_adj, parent_r0]
    exact ⟨fun h => ⟨h, h.ne.symm⟩, fun h => h.1⟩
  · rw [Finset.mem_insert, mem_children_iff_adj]
    constructor
    · intro h
      by_cases hup : u = parent T hT v
      · exact Or.inl hup
      · exact Or.inr ⟨h, hup⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact adj_parent T hT hv
      · exact h

lemma parent_not_mem_children (v : Fin n) : parent T hT v ∉ children T hT v := by
  rw [mem_children_iff_adj]
  intro h; exact h.2 rfl

lemma card_neighborFinset_eq [DecidableRel T.Adj] (v : Fin n) :
    (T.neighborFinset v).card =
      (children T hT v).card + if v = r0 T hT then 0 else 1 := by
  rw [neighborFinset_eq_children_or_insert T hT v]
  split_ifs with hv
  · simp
  · rw [Finset.card_insert_of_notMem (parent_not_mem_children T hT v)]

lemma sum_card_children :
    ∑ v : Fin n, (children T hT v).card = n - 1 := by
  have hpart : Finset.univ.biUnion (children T hT) = Finset.univ.erase (r0 T hT) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, and_true, mem_children_iff,
      Finset.mem_erase]
    exact ⟨fun ⟨_, hu, _⟩ => hu, fun hu => ⟨parent T hT u, hu, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (children T hT) := by
    intro v _ w _ hvw
    exact children_disjoint T hT hvw
  rw [← Finset.card_biUnion hdisj, hpart, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]

lemma sum_card_neighborFinset [DecidableRel T.Adj] (hT : T.IsTree) :
    ∑ v : Fin n, (T.neighborFinset v).card = 2 * (n - 1) := by
  have h1 : ∀ v : Fin n, (T.neighborFinset v).card =
      (children T hT v).card + if v = r0 T hT then 0 else 1 := card_neighborFinset_eq T hT
  simp_rw [h1, Finset.sum_add_distrib, sum_card_children]
  have h2 : ∑ v : Fin n, (if v = r0 T hT then (0 : ℕ) else 1) = n - 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter (fun v : Fin n => ¬ v = r0 T hT)) =
        Finset.univ.erase (r0 T hT) := by
      ext v; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

noncomputable def sub (v : Fin n) : Finset (Fin n) :=
  insert v ((children T hT v).biUnion (fun c =>
    if h : depth T hT v < depth T hT c then sub c else ∅))
termination_by n - depth T hT v
decreasing_by
  all_goals
    have := depth_lt_n T hT c
    omega

lemma sub_eq (v : Fin n) :
    sub T hT v = insert v ((children T hT v).biUnion (sub T hT)) := by
  rw [sub]
  congr 1
  apply Finset.biUnion_congr rfl
  intro c hc
  rw [dif_pos (by rw [depth_child T hT hc]; omega)]

lemma self_mem_sub (v : Fin n) : v ∈ sub T hT v := by
  rw [sub_eq]; exact Finset.mem_insert_self _ _

lemma depth_le_of_mem_sub {v x : Fin n} (hx : x ∈ sub T hT v) :
    depth T hT v ≤ depth T hT x := by
  revert hx
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hx
    rw [sub_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact le_rfl
    · have hdc := depth_child T hT hc
      have hlt := depth_lt_n T hT c
      have hle := ih (n - depth T hT c) (by omega) rfl hxc
      omega

lemma eq_of_mem_sub_depth_eq {v x : Fin n} (hx : x ∈ sub T hT v)
    (hdep : depth T hT x = depth T hT v) : x = v := by
  rw [sub_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
  rcases hx with rfl | ⟨c, hc, hxc⟩
  · rfl
  · have hdc := depth_child T hT hc
    have hle := depth_le_of_mem_sub T hT hxc
    omega

lemma mem_sub_of_child {v c x : Fin n} (hc : c ∈ children T hT v) (hx : x ∈ sub T hT c) :
    x ∈ sub T hT v := by
  rw [sub_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩)

lemma sub_subset_of_mem {v u : Fin n} (hu : u ∈ sub T hT v) : sub T hT u ⊆ sub T hT v := by
  revert hu
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hu
    rw [sub_eq, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, huc⟩
    · exact Finset.Subset.rfl
    · have hdc := depth_child T hT hc
      have hlt := depth_lt_n T hT c
      have hsub := ih (n - depth T hT c) (by omega) rfl huc
      intro x hx
      exact mem_sub_of_child T hT hc (hsub hx)

lemma sub_r0_eq_univ : sub T hT (r0 T hT) = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  induction hd : depth T hT x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hx : x = r0 T hT
    · subst hx; exact self_mem_sub T hT _
    · have hp : depth T hT (parent T hT x) < k := by
        have := depth_eq_succ_parent T hT hx; omega
      have hpar : parent T hT x ∈ sub T hT (r0 T hT) := ih _ hp (parent T hT x) rfl
      have hch : x ∈ children T hT (parent T hT x) := (mem_children_iff T hT).mpr ⟨hx, rfl⟩
      exact sub_subset_of_mem T hT hpar (mem_sub_of_child T hT hch (self_mem_sub T hT x))

lemma parent_mem_sub_of_mem_ne {v x : Fin n} (hx : x ∈ sub T hT v) (hne : x ≠ v) :
    parent T hT x ∈ sub T hT v := by
  revert hx hne
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hx hne
    rw [sub_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact absurd rfl hne
    · by_cases hxc_eq : x = c
      · subst hxc_eq
        rw [mem_children_iff] at hc
        rw [hc.2]
        exact self_mem_sub T hT v
      · have hdc := depth_child T hT hc
        have hlt := depth_lt_n T hT c
        exact mem_sub_of_child T hT hc (ih (n - depth T hT c) (by omega) rfl hxc hxc_eq)

lemma sub_disjoint_of_children {v c1 c2 : Fin n}
    (hc1 : c1 ∈ children T hT v) (hc2 : c2 ∈ children T hT v) (hne : c1 ≠ c2) :
    Disjoint (sub T hT c1) (sub T hT c2) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  revert hx1 hx2
  induction hd : depth T hT x using Nat.strong_induction_on generalizing x with
  | h k ih =>
    intro hx1 hx2
    have h1 := depth_le_of_mem_sub T hT hx1
    have h2 := depth_le_of_mem_sub T hT hx2
    have hdc1 := depth_child T hT hc1
    have hdc2 := depth_child T hT hc2
    by_cases heq1 : x = c1
    · subst heq1
      exact hne (eq_of_mem_sub_depth_eq T hT hx2 (by omega))
    · by_cases heq2 : x = c2
      · subst heq2
        exact hne.symm (eq_of_mem_sub_depth_eq T hT hx1 (by omega))
      · have hne0 : x ≠ r0 T hT := by
          intro h0; subst h0; rw [depth_r0] at h1; omega
        have hp_lt : depth T hT (parent T hT x) < k := by
          have := depth_eq_succ_parent T hT hne0; omega
        exact ih _ hp_lt rfl
          (parent_mem_sub_of_mem_ne T hT hx1 heq1)
          (parent_mem_sub_of_mem_ne T hT hx2 heq2)

lemma self_not_mem_sub_child {v c : Fin n} (hc : c ∈ children T hT v) :
    v ∉ sub T hT c := by
  intro hv
  have h1 := depth_le_of_mem_sub T hT hv
  have h2 := depth_child T hT hc
  omega

lemma card_sub_eq (v : Fin n) :
    (sub T hT v).card = 1 + ∑ c ∈ children T hT v, (sub T hT c).card := by
  rw [sub_eq]
  have hnot : v ∉ (children T hT v).biUnion (sub T hT) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hv⟩
    exact self_not_mem_sub_child T hT hc hv
  rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion]
  · omega
  · intro c1 hc1 c2 hc2 hne
    exact sub_disjoint_of_children T hT hc1 hc2 hne

lemma adj_sub_boundary {v x y : Fin n} (hx : x ∈ sub T hT v) (hy : y ∉ sub T hT v)
    (hadj : T.Adj x y) : x = v ∧ y = parent T hT v ∧ v ≠ r0 T hT := by
  rcases adj_eq_parent_or T hT hadj with hp | hp
  · by_cases hxv : x = v
    · subst hxv
      refine ⟨rfl, hp.symm, ?_⟩
      rintro rfl
      rw [sub_r0_eq_univ] at hy
      exact hy (Finset.mem_univ y)
    · exfalso
      apply hy
      rw [← hp]
      exact parent_mem_sub_of_mem_ne T hT hx hxv
  · exfalso
    apply hy
    have hy_ne : y ≠ r0 T hT := by
      rintro rfl
      rw [parent_r0] at hp
      exact hadj.ne hp.symm
    have hych : y ∈ children T hT x := (mem_children_iff T hT).mpr ⟨hy_ne, hp⟩
    exact sub_subset_of_mem T hT hx (mem_sub_of_child T hT hych (self_mem_sub T hT y))

/-! Section 2: Mathematical DP, basis correctness, and linear support bound -/

noncomputable def isFree (v : Fin n) : Bool :=
  decide ((∑ c ∈ children T hT v,
    if h : depth T hT v < depth T hT c then (if isFree c = true then (1 : ℕ) else 0) else 0) = 0)
termination_by n - depth T hT v
decreasing_by
  all_goals
    have := depth_lt_n T hT c
    omega

lemma isFree_eq (v : Fin n) :
    isFree T hT v = decide (∀ c ∈ children T hT v, isFree T hT c = false) := by
  rw [isFree]
  congr 1
  rw [Finset.sum_eq_zero_iff]
  apply propext
  constructor
  · intro h c hc
    have h1 := h c hc
    rw [dif_pos (by rw [depth_child T hT hc]; omega)] at h1
    by_cases hcf : isFree T hT c = true
    · simp [hcf] at h1
    · exact Bool.eq_false_iff.mpr hcf
  · intro h c hc
    rw [dif_pos (by rw [depth_child T hT hc]; omega)]
    simp [h c hc]

lemma isFree_true_iff (v : Fin n) :
    isFree T hT v = true ↔ ∀ c ∈ children T hT v, isFree T hT c = false := by
  rw [isFree_eq, decide_eq_true_iff]

lemma isFree_false_iff (v : Fin n) :
    isFree T hT v = false ↔ ∃ c ∈ children T hT v, isFree T hT c = true := by
  rw [isFree_eq, decide_eq_false_iff_not]
  push Not
  constructor
  · rintro ⟨c, hc, hne⟩; exact ⟨c, hc, Bool.eq_true_of_not_eq_false hne⟩
  · rintro ⟨c, hc, ht⟩; exact ⟨c, hc, by simp [ht]⟩

noncomputable def weight (v : Fin n) : ℕ :=
  if isFree T hT v = true then
    1 + ∑ c ∈ children T hT v, if h : depth T hT v < depth T hT c then weight c else 0
  else
    ((children T hT v).filter (fun c => isFree T hT c = true)).fold min n
      (fun c => if h : depth T hT v < depth T hT c then weight c else n)
termination_by n - depth T hT v
decreasing_by
  all_goals
    have := depth_lt_n T hT c
    omega

lemma weight_free_eq {v : Fin n} (hv : isFree T hT v = true) :
    weight T hT v = 1 + ∑ c ∈ children T hT v, weight T hT c := by
  rw [weight, if_pos hv]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  rw [dif_pos (by rw [depth_child T hT hc]; omega)]

lemma weight_forced_eq {v : Fin n} (hv : isFree T hT v = false) :
    weight T hT v = ((children T hT v).filter (fun c => isFree T hT c = true)).fold min n
      (weight T hT) := by
  rw [weight, if_neg (by simp [hv])]
  apply Finset.fold_congr
  intro c hc
  rw [Finset.mem_filter] at hc
  rw [dif_pos (by rw [depth_child T hT hc.1]; omega)]

lemma fold_min_le_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {b : ℕ} {f : α → ℕ}
    {a : α} (ha : a ∈ s) : s.fold min b f ≤ f a := by
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert x t hx ih =>
    rw [Finset.fold_insert hx]
    rcases Finset.mem_insert.mp ha with rfl | ht
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih ht)

lemma le_fold_min_iff {α : Type*} [DecidableEq α] {s : Finset α} {b : ℕ} {f : α → ℕ} {m : ℕ} :
    m ≤ s.fold min b f ↔ m ≤ b ∧ ∀ a ∈ s, m ≤ f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.fold_insert hx, le_min_iff, ih]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ht
      · exact h1
      · exact h3 a ht
    · rintro ⟨h1, h2⟩
      exact ⟨h2 x (Finset.mem_insert_self _ _), h1,
        fun a ha => h2 a (Finset.mem_insert_of_mem ha)⟩

lemma weight_pos_and_le_sub (v : Fin n) :
    1 ≤ weight T hT v ∧ weight T hT v ≤ (sub T hT v).card := by
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    by_cases hv : isFree T hT v = true
    · rw [weight_free_eq T hT hv, card_sub_eq T hT v]
      refine ⟨by omega, ?_⟩
      have hle : ∑ c ∈ children T hT v, weight T hT c ≤
          ∑ c ∈ children T hT v, (sub T hT c).card := by
        apply Finset.sum_le_sum
        intro c hc
        have hdc := depth_child T hT hc
        have hlt := depth_lt_n T hT c
        exact (ih (n - depth T hT c) (by omega) c rfl).2
      omega
    · have hvf : isFree T hT v = false := Bool.eq_false_iff.mpr hv
      rw [weight_forced_eq T hT hvf]
      obtain ⟨c0, hc0, hc0f⟩ := (isFree_false_iff T hT v).mp hvf
      set S := (children T hT v).filter (fun c => isFree T hT c = true)
      have hc0S : c0 ∈ S := Finset.mem_filter.mpr ⟨hc0, hc0f⟩
      have hpos : 1 ≤ S.fold min n (weight T hT) := by
        rw [le_fold_min_iff]
        refine ⟨pos_n T hT, fun c hc => ?_⟩
        have hcm := (Finset.mem_filter.mp hc).1
        have hdc := depth_child T hT hcm
        have hlt := depth_lt_n T hT c
        exact (ih (n - depth T hT c) (by omega) c rfl).1
      have hle_c0 : S.fold min n (weight T hT) ≤ weight T hT c0 := fold_min_le_of_mem hc0S
      have hdc0 := depth_child T hT hc0
      have hlt0 := depth_lt_n T hT c0
      have hle_sub0 := (ih (n - depth T hT c0) (by omega) c0 rfl).2
      have hsub_le : (sub T hT c0).card ≤ (sub T hT v).card := by
        rw [card_sub_eq T hT v]
        have := Finset.single_le_sum (f := fun c => (sub T hT c).card) (fun _ _ => Nat.zero_le _) hc0
        omega
      exact ⟨hpos, le_trans hle_c0 (le_trans hle_sub0 hsub_le)⟩

lemma weight_le_n (v : Fin n) : weight T hT v ≤ n := by
  have h1 := (weight_pos_and_le_sub T hT v).2
  have h2 : (sub T hT v).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  simp only [Fintype.card_fin] at h2
  omega

lemma weight_forced_le {v c : Fin n} (hv : isFree T hT v = false)
    (hc : c ∈ children T hT v) (hcf : isFree T hT c = true) :
    weight T hT v ≤ weight T hT c := by
  rw [weight_forced_eq T hT hv]
  exact fold_min_le_of_mem (Finset.mem_filter.mpr ⟨hc, hcf⟩)

lemma weight_forced_eq_of_min {v c0 : Fin n} (hv : isFree T hT v = false)
    (hc0 : c0 ∈ children T hT v) (hc0f : isFree T hT c0 = true)
    (hmin : ∀ c ∈ children T hT v, isFree T hT c = true → weight T hT c0 ≤ weight T hT c) :
    weight T hT v = weight T hT c0 := by
  apply le_antisymm
  · exact weight_forced_le T hT hv hc0 hc0f
  · rw [weight_forced_eq T hT hv, le_fold_min_iff]
    refine ⟨weight_le_n T hT c0, fun c hc => ?_⟩
    rw [Finset.mem_filter] at hc
    exact hmin c hc.1 hc.2

structure ValidChosen (chosen : Fin n → Fin n) : Prop where
  mem_children : ∀ v, isFree T hT v = false → chosen v ∈ children T hT v
  is_free : ∀ v, isFree T hT v = false → isFree T hT (chosen v) = true
  is_min : ∀ v, isFree T hT v = false →
    ∀ c ∈ children T hT v, isFree T hT c = true → weight T hT (chosen v) ≤ weight T hT c

lemma ValidChosen.weight_eq {chosen : Fin n → Fin n} (hch : ValidChosen T hT chosen)
    {v : Fin n} (hv : isFree T hT v = false) :
    weight T hT (chosen v) = weight T hT v :=
  (weight_forced_eq_of_min T hT hv (hch.mem_children v hv) (hch.is_free v hv)
    (hch.is_min v hv)).symm

section WithChosen

variable (chosen : Fin n → Fin n)

noncomputable def dSupp (v : Fin n) : Finset (Fin n) :=
  if isFree T hT v = true then
    insert v ((children T hT v).biUnion (fun c =>
      if h : depth T hT v < depth T hT (chosen c) then dSupp (chosen c) else ∅))
  else ∅
termination_by n - depth T hT v
decreasing_by
  have := depth_lt_n T hT (chosen c)
  omega

lemma dSupp_eq (hch : ValidChosen T hT chosen) {v : Fin n} (hv : isFree T hT v = true) :
    dSupp T hT chosen v = insert v ((children T hT v).biUnion (fun c => dSupp T hT chosen (chosen c))) := by
  rw [dSupp, if_pos hv]
  congr 1
  apply Finset.biUnion_congr rfl
  intro c hc
  have hcf : isFree T hT c = false := (isFree_true_iff T hT v).mp hv c hc
  have hcc : chosen c ∈ children T hT c := hch.mem_children c hcf
  have h1 := depth_child T hT hc
  have h2 := depth_child T hT hcc
  rw [dif_pos (by omega)]

lemma dSupp_subset_sub (hch : ValidChosen T hT chosen) {v : Fin n} (hv : isFree T hT v = true) :
    dSupp T hT chosen v ⊆ sub T hT v := by
  revert hv
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hv
    rw [dSupp_eq T hT chosen hch hv]
    intro x hx
    rw [Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact self_mem_sub T hT x
    · have hcf : isFree T hT c = false := (isFree_true_iff T hT v).mp hv c hc
      have hcc : chosen c ∈ children T hT c := hch.mem_children c hcf
      have hccf : isFree T hT (chosen c) = true := hch.is_free c hcf
      have h1 := depth_child T hT hc
      have h2 := depth_child T hT hcc
      have hlt := depth_lt_n T hT (chosen c)
      have hsub := ih (n - depth T hT (chosen c)) (by omega) rfl hccf hxc
      exact mem_sub_of_child T hT hc (mem_sub_of_child T hT hcc hsub)

lemma card_dSupp (hch : ValidChosen T hT chosen) {v : Fin n} (hv : isFree T hT v = true) :
    (dSupp T hT chosen v).card = weight T hT v := by
  revert hv
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hv
    rw [dSupp_eq T hT chosen hch hv, weight_free_eq T hT hv]
    have hnot : v ∉ (children T hT v).biUnion (fun c => dSupp T hT chosen (chosen c)) := by
      rw [Finset.mem_biUnion]
      rintro ⟨c, hc, hvc⟩
      have hcf := (isFree_true_iff T hT v).mp hv c hc
      have hcc := hch.mem_children c hcf
      have hsub := dSupp_subset_sub T hT chosen hch (hch.is_free c hcf) hvc
      exact self_not_mem_sub_child T hT hc (mem_sub_of_child T hT hcc hsub)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_biUnion]
    · have hsum : ∑ c ∈ children T hT v, (dSupp T hT chosen (chosen c)).card =
          ∑ c ∈ children T hT v, weight T hT c := by
        apply Finset.sum_congr rfl
        intro c hc
        have hcf := (isFree_true_iff T hT v).mp hv c hc
        have hcc := hch.mem_children c hcf
        have hccf := hch.is_free c hcf
        have h1 := depth_child T hT hc
        have h2 := depth_child T hT hcc
        have hlt := depth_lt_n T hT (chosen c)
        rw [ih (n - depth T hT (chosen c)) (by omega) rfl hccf]
        exact ValidChosen.weight_eq T hT hch hcf
      omega
    · intro c1 hc1 c2 hc2 hne
      have hf1 := (isFree_true_iff T hT v).mp hv c1 hc1
      have hf2 := (isFree_true_iff T hT v).mp hv c2 hc2
      have hsub1 : dSupp T hT chosen (chosen c1) ⊆ sub T hT c1 :=
        fun x hx => mem_sub_of_child T hT (hch.mem_children c1 hf1)
          (dSupp_subset_sub T hT chosen hch (hch.is_free c1 hf1) hx)
      have hsub2 : dSupp T hT chosen (chosen c2) ⊆ sub T hT c2 :=
        fun x hx => mem_sub_of_child T hT (hch.mem_children c2 hf2)
          (dSupp_subset_sub T hT chosen hch (hch.is_free c2 hf2) hx)
      exact Disjoint.mono hsub1 hsub2 (sub_disjoint_of_children T hT hc1 hc2 hne)

lemma mem_dSupp_props (hch : ValidChosen T hT chosen) {v x : Fin n} (hv : isFree T hT v = true)
    (hx : x ∈ dSupp T hT chosen v) :
    isFree T hT x = true ∧ Even (depth T hT x - depth T hT v) ∧
    (x = v ∨ (x ≠ r0 T hT ∧ x = chosen (parent T hT x))) := by
  revert hv hx
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hv hx
    rw [dSupp_eq T hT chosen hch hv, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨c, hc, hxc⟩
    · exact ⟨hv, by simp, Or.inl rfl⟩
    · have hcf := (isFree_true_iff T hT v).mp hv c hc
      have hcc := hch.mem_children c hcf
      have hccf := hch.is_free c hcf
      have h1 := depth_child T hT hc
      have h2 := depth_child T hT hcc
      have hlt := depth_lt_n T hT (chosen c)
      obtain ⟨hxf, hev, hor⟩ := ih (n - depth T hT (chosen c)) (by omega) rfl hccf hxc
      have hle := depth_le_of_mem_sub T hT (dSupp_subset_sub T hT chosen hch hccf hxc)
      refine ⟨hxf, ?_, ?_⟩
      · have hdiff : depth T hT x - depth T hT v = (depth T hT x - depth T hT (chosen c)) + 2 := by
          omega
        rw [hdiff]
        exact hev.add (even_two)
      · rcases hor with rfl | hrest
        · right
          rw [mem_children_iff] at hcc
          exact ⟨hcc.1, by rw [hcc.2]⟩
        · exact Or.inr hrest

noncomputable def dVec (v : Fin n) (x : Fin n) : ℚ :=
  if x ∈ dSupp T hT chosen v then (-1 : ℚ) ^ ((depth T hT x - depth T hT v) / 2) else 0

lemma dVec_self (hch : ValidChosen T hT chosen) {v : Fin n} (hv : isFree T hT v = true) :
    dVec T hT chosen v v = 1 := by
  have hmem : v ∈ dSupp T hT chosen v := by
    rw [dSupp_eq T hT chosen hch hv]; exact Finset.mem_insert_self _ _
  simp [dVec, hmem]

lemma dVec_eq_zero_of_not_mem_sub (hch : ValidChosen T hT chosen) {v x : Fin n}
    (hv : isFree T hT v = true) (hx : x ∉ sub T hT v) : dVec T hT chosen v x = 0 := by
  have hnot : x ∉ dSupp T hT chosen v := fun h => hx (dSupp_subset_sub T hT chosen hch hv h)
  simp [dVec, hnot]

lemma dVec_recurrence (hch : ValidChosen T hT chosen) {v : Fin n} (hv : isFree T hT v = true)
    (x : Fin n) :
    dVec T hT chosen v x =
      (if x = v then (1 : ℚ) else 0) -
        ∑ c ∈ children T hT v, dVec T hT chosen (chosen c) x := by
  by_cases hxv : x = v
  · subst x
    rw [dVec_self T hT chosen hch hv, if_pos rfl]
    have hzero : ∑ c ∈ children T hT v, dVec T hT chosen (chosen c) v = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hcf := (isFree_true_iff T hT v).mp hv c hc
      have hcc := hch.mem_children c hcf
      apply dVec_eq_zero_of_not_mem_sub T hT chosen hch (hch.is_free c hcf)
      intro hmem
      exact self_not_mem_sub_child T hT hc (mem_sub_of_child T hT hcc hmem)
    rw [hzero, sub_zero]
  · rw [if_neg hxv, zero_sub]
    by_cases hmem : ∃ c ∈ children T hT v, x ∈ dSupp T hT chosen (chosen c)
    · obtain ⟨c0, hc0, hxc0⟩ := hmem
      have hcf0 := (isFree_true_iff T hT v).mp hv c0 hc0
      have hcc0 := hch.mem_children c0 hcf0
      have hccf0 := hch.is_free c0 hcf0
      have hsum : ∑ c ∈ children T hT v, dVec T hT chosen (chosen c) x =
          dVec T hT chosen (chosen c0) x := by
        rw [Finset.sum_eq_single c0]
        · intro c hc hne
          have hcf := (isFree_true_iff T hT v).mp hv c hc
          have hcc := hch.mem_children c hcf
          apply dVec_eq_zero_of_not_mem_sub T hT chosen hch (hch.is_free c hcf)
          intro hsubc
          have hx1 : x ∈ sub T hT c0 :=
            mem_sub_of_child T hT hcc0 (dSupp_subset_sub T hT chosen hch hccf0 hxc0)
          have hx2 : x ∈ sub T hT c := mem_sub_of_child T hT hcc hsubc
          exact Finset.disjoint_left.mp (sub_disjoint_of_children T hT hc0 hc hne.symm) hx1 hx2
        · intro h; exact absurd hc0 h
      rw [hsum]
      have hmemv : x ∈ dSupp T hT chosen v := by
        rw [dSupp_eq T hT chosen hch hv]
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c0, hc0, hxc0⟩)
      simp only [dVec, if_pos hmemv, if_pos hxc0]
      have h1 := depth_child T hT hc0
      have h2 := depth_child T hT hcc0
      have hle := depth_le_of_mem_sub T hT (dSupp_subset_sub T hT chosen hch hccf0 hxc0)
      have hdiv : (depth T hT x - depth T hT v) / 2 =
          (depth T hT x - depth T hT (chosen c0)) / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      ring
    · push Not at hmem
      have hnotv : x ∉ dSupp T hT chosen v := by
        rw [dSupp_eq T hT chosen hch hv, Finset.mem_insert, Finset.mem_biUnion]
        rintro (rfl | ⟨c, hc, hxc⟩)
        · exact hxv rfl
        · exact hmem c hc hxc
      have hsum : ∑ c ∈ children T hT v, dVec T hT chosen (chosen c) x = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        simp [dVec, hmem c hc]
      rw [hsum, neg_zero]
      simp [dVec, hnotv]

lemma adjMatrix_mulVec_dVec [DecidableRel T.Adj] (hch : ValidChosen T hT chosen) {v : Fin n}
    (hv : isFree T hT v = true) (w : Fin n) :
    (T.adjMatrix ℚ *ᵥ dVec T hT chosen v) w =
      if v ≠ r0 T hT ∧ w = parent T hT v then 1 else 0 := by
  revert hv w
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hv w
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    by_cases hw : w ∈ sub T hT v
    · have hif : ¬ (v ≠ r0 T hT ∧ w = parent T hT v) := by
        rintro ⟨hne, rfl⟩
        have h1 := depth_le_of_mem_sub T hT hw
        have h2 := depth_eq_succ_parent T hT hne
        omega
      rw [if_neg hif]
      rw [sub_eq, Finset.mem_insert, Finset.mem_biUnion] at hw
      rcases hw with hwv | ⟨c0, hc0, hwc0⟩
      · subst w
        apply Finset.sum_eq_zero
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        by_cases hmem : u ∈ dSupp T hT chosen v
        · exfalso
          have huf := (mem_dSupp_props T hT chosen hch hv hmem).1
          rcases adj_eq_parent_or T hT hu with hp | hp
          · have hle := depth_le_of_mem_sub T hT (dSupp_subset_sub T hT chosen hch hv hmem)
            by_cases hv0 : v = r0 T hT
            · subst hv0; rw [parent_r0] at hp; exact hu.ne hp
            · have := depth_eq_succ_parent T hT hv0; rw [hp] at this; omega
          · have hu0 : u ≠ r0 T hT := by rintro rfl; rw [parent_r0] at hp; exact hu.ne hp.symm
            have huch : u ∈ children T hT v := (mem_children_iff T hT).mpr ⟨hu0, hp⟩
            have huf2 := (isFree_true_iff T hT v).mp hv u huch
            simp [huf] at huf2
        · simp [dVec, hmem]
      · have hrec : ∀ u, dVec T hT chosen v u =
            (if u = v then (1 : ℚ) else 0) -
              ∑ c ∈ children T hT v, dVec T hT chosen (chosen c) u :=
          dVec_recurrence T hT chosen hch hv
        simp_rw [hrec, Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        have hsum_c : ∑ c ∈ children T hT v, ∑ u ∈ T.neighborFinset w, dVec T hT chosen (chosen c) u =
            ∑ c ∈ children T hT v, if chosen c ≠ r0 T hT ∧ w = parent T hT (chosen c) then (1 : ℚ) else 0 := by
          apply Finset.sum_congr rfl
          intro c hc
          have hcf := (isFree_true_iff T hT v).mp hv c hc
          have hcc := hch.mem_children c hcf
          have hccf := hch.is_free c hcf
          have h1 := depth_child T hT hc
          have h2 := depth_child T hT hcc
          have hlt := depth_lt_n T hT (chosen c)
          rw [← SimpleGraph.adjMatrix_mulVec_apply]
          exact ih (n - depth T hT (chosen c)) (by omega) rfl hccf w
        rw [hsum_c]
        have hsum_c2 : ∑ c ∈ children T hT v,
            (if chosen c ≠ r0 T hT ∧ w = parent T hT (chosen c) then (1 : ℚ) else 0) =
            if w = c0 then 1 else 0 := by
          have hpar : ∀ c ∈ children T hT v,
              (chosen c ≠ r0 T hT ∧ w = parent T hT (chosen c)) ↔ w = c := by
            intro c hc
            have hcf := (isFree_true_iff T hT v).mp hv c hc
            have hcc := (mem_children_iff T hT).mp (hch.mem_children c hcf)
            simp [hcc.1, hcc.2]
          trans (∑ c ∈ children T hT v, if w = c then (1 : ℚ) else 0)
          · apply Finset.sum_congr rfl
            intro c hc
            rw [if_congr (hpar c hc) rfl rfl]
          · by_cases hwc0_eq : w = c0
            · subst w
              rw [if_pos rfl, Finset.sum_eq_single c0]
              · simp
              · intro c _ hne; simp [hne.symm]
              · intro h; exact absurd hc0 h
            · rw [if_neg hwc0_eq]
              apply Finset.sum_eq_zero
              intro c hc
              rw [if_neg]
              rintro rfl
              have hdisj := sub_disjoint_of_children T hT hc0 hc (fun h => hwc0_eq h.symm)
              exact Finset.disjoint_left.mp hdisj hwc0 (self_mem_sub T hT w)
        rw [hsum_c2]
        have hv_in : (v ∈ T.neighborFinset w) ↔ w = c0 := by
          rw [SimpleGraph.mem_neighborFinset]
          constructor
          · intro hadj
            have hnot : v ∉ sub T hT c0 := self_not_mem_sub_child T hT hc0
            exact (adj_sub_boundary T hT hwc0 hnot hadj).1
          · rintro rfl
            exact ((mem_children_iff_adj T hT).mp hc0).1.symm
        have hfirst : ∑ u ∈ T.neighborFinset w, (if u = v then (1 : ℚ) else 0) =
            if w = c0 then 1 else 0 := by
          rw [Finset.sum_ite_eq']
          simp [hv_in]
        rw [hfirst, sub_self]
    · by_cases hpar : v ≠ r0 T hT ∧ w = parent T hT v
      · rw [if_pos hpar]
        obtain ⟨hv0, rfl⟩ := hpar
        have hmem_v : v ∈ T.neighborFinset (parent T hT v) := by
          rw [SimpleGraph.mem_neighborFinset]
          exact (adj_parent T hT hv0).symm
        rw [Finset.sum_eq_single v]
        · exact dVec_self T hT chosen hch hv
        · intro u hu hne
          rw [SimpleGraph.mem_neighborFinset] at hu
          apply dVec_eq_zero_of_not_mem_sub T hT chosen hch hv
          intro husub
          exact hne (adj_sub_boundary T hT husub hw hu.symm).1
        · intro h; exact absurd hmem_v h
      · rw [if_neg hpar]
        apply Finset.sum_eq_zero
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        apply dVec_eq_zero_of_not_mem_sub T hT chosen hch hv
        intro husub
        obtain ⟨rfl, rfl, hv0⟩ := adj_sub_boundary T hT husub hw hu.symm
        exact hpar ⟨hv0, rfl⟩

noncomputable def pivotSet : Finset (Fin n) :=
  (if isFree T hT (r0 T hT) = true then {r0 T hT} else ∅) ∪
    Finset.univ.filter (fun u => u ≠ r0 T hT ∧ isFree T hT u = true ∧ u ≠ chosen (parent T hT u))

noncomputable def basisVec (u : Fin n) : Fin n → ℚ :=
  if u = r0 T hT then dVec T hT chosen (r0 T hT)
  else dVec T hT chosen u - dVec T hT chosen (chosen (parent T hT u))

lemma mem_pivotSet_iff (u : Fin n) :
    u ∈ pivotSet T hT chosen ↔
      (u = r0 T hT ∧ isFree T hT (r0 T hT) = true) ∨
      (u ≠ r0 T hT ∧ isFree T hT u = true ∧ u ≠ chosen (parent T hT u)) := by
  simp only [pivotSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma basisVec_in_ker [DecidableRel T.Adj] (hch : ValidChosen T hT chosen) {u : Fin n}
    (hu : u ∈ pivotSet T hT chosen) :
    T.adjMatrix ℚ *ᵥ basisVec T hT chosen u = 0 := by
  rw [mem_pivotSet_iff] at hu
  rcases hu with ⟨rfl, hr0⟩ | ⟨hu0, huf, _⟩
  · unfold basisVec
    rw [if_pos rfl]
    funext w
    rw [adjMatrix_mulVec_dVec T hT chosen hch hr0]
    simp
  · unfold basisVec
    rw [if_neg hu0, Matrix.mulVec_sub]
    have hp_false : isFree T hT (parent T hT u) = false := by
      rw [isFree_false_iff]
      exact ⟨u, (mem_children_iff T hT).mpr ⟨hu0, rfl⟩, huf⟩
    have hch_mem := (mem_children_iff T hT).mp (hch.mem_children (parent T hT u) hp_false)
    have hch_free := hch.is_free (parent T hT u) hp_false
    funext w
    simp only [Pi.sub_apply, Pi.zero_apply]
    rw [adjMatrix_mulVec_dVec T hT chosen hch huf,
        adjMatrix_mulVec_dVec T hT chosen hch hch_free,
        hch_mem.2]
    simp [hu0, hch_mem.1]

lemma dVec_pivot_eq (hch : ValidChosen T hT chosen) {v u : Fin n} (hv : isFree T hT v = true)
    (hu : u ∈ pivotSet T hT chosen) :
    dVec T hT chosen v u = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv; rw [if_pos rfl]; exact dVec_self T hT chosen hch hv
  · rw [if_neg huv]
    by_cases hmem : u ∈ dSupp T hT chosen v
    · exfalso
      obtain ⟨_, _, hor⟩ := mem_dSupp_props T hT chosen hch hv hmem
      rcases hor with rfl | ⟨hu0, hch_eq⟩
      · exact huv rfl
      · rw [mem_pivotSet_iff] at hu
        rcases hu with ⟨rfl, _⟩ | ⟨_, _, hne⟩
        · exact hu0 rfl
        · exact hne hch_eq
    · simp [dVec, hmem]

lemma basisVec_pivot_eq (hch : ValidChosen T hT chosen) {u u' : Fin n}
    (hu : u ∈ pivotSet T hT chosen) (hu' : u' ∈ pivotSet T hT chosen) :
    basisVec T hT chosen u u' = if u' = u then 1 else 0 := by
  rw [mem_pivotSet_iff] at hu
  rcases hu with ⟨rfl, hr0⟩ | ⟨hu0, huf, _⟩
  · unfold basisVec
    rw [if_pos rfl]
    exact dVec_pivot_eq T hT chosen hch hr0 hu'
  · unfold basisVec
    rw [if_neg hu0, Pi.sub_apply]
    have hp_false : isFree T hT (parent T hT u) = false := by
      rw [isFree_false_iff]
      exact ⟨u, (mem_children_iff T hT).mpr ⟨hu0, rfl⟩, huf⟩
    have hch_free := hch.is_free (parent T hT u) hp_false
    have hch_not_piv : chosen (parent T hT u) ∉ pivotSet T hT chosen := by
      rw [mem_pivotSet_iff]
      have hch_mem := (mem_children_iff T hT).mp (hch.mem_children (parent T hT u) hp_false)
      rintro (⟨heq, _⟩ | ⟨_, _, hne2⟩)
      · exact hch_mem.1 heq
      · rw [hch_mem.2] at hne2; exact hne2 rfl
    rw [dVec_pivot_eq T hT chosen hch huf hu',
        dVec_pivot_eq T hT chosen hch hch_free hu']
    have hne2 : u' ≠ chosen (parent T hT u) := fun h => hch_not_piv (h ▸ hu')
    simp [hne2]

lemma basisVec_linearIndependent (hch : ValidChosen T hT chosen) :
    LinearIndependent ℚ (fun i : pivotSet T hT chosen => basisVec T hT chosen i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hval := congr_fun hg i.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hsum : ∑ j : pivotSet T hT chosen, g j * basisVec T hT chosen j.1 i.1 = g i := by
    rw [Finset.sum_eq_single i]
    · rw [basisVec_pivot_eq T hT chosen hch i.2 i.2, if_pos rfl, mul_one]
    · intro j _ hne
      have hne' : i.1 ≠ j.1 := fun h => hne (Subtype.ext h.symm)
      rw [basisVec_pivot_eq T hT chosen hch j.2 i.2, if_neg hne', mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum] at hval
  exact hval

lemma ker_eq_zero_of_forced [DecidableRel T.Adj] (hch : ValidChosen T hT chosen) {y : Fin n → ℚ}
    (hy : T.adjMatrix ℚ *ᵥ y = 0) {v : Fin n} (hv : isFree T hT v = false) : y v = 0 := by
  have hch_mem := (mem_children_iff T hT).mp (hch.mem_children v hv)
  have hch_free := hch.is_free v hv
  have hsingle : T.adjMatrix ℚ *ᵥ dVec T hT chosen (chosen v) = Pi.single v 1 := by
    funext w
    rw [adjMatrix_mulVec_dVec T hT chosen hch hch_free, hch_mem.2]
    simp [hch_mem.1, Pi.single_apply, eq_comm]
  have hsymm : (T.adjMatrix ℚ).transpose = T.adjMatrix ℚ := T.isSymm_adjMatrix
  have hdot : y ⬝ᵥ (T.adjMatrix ℚ *ᵥ dVec T hT chosen (chosen v)) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have hvm : Matrix.vecMul y (T.adjMatrix ℚ) = T.adjMatrix ℚ *ᵥ y := by
      conv_lhs => rw [← hsymm]
      exact Matrix.vecMul_transpose (T.adjMatrix ℚ) y
    rw [hvm, hy, zero_dotProduct]
  rw [hsingle] at hdot
  simpa [dotProduct, Pi.single_apply] using hdot

lemma basisVec_span [DecidableRel T.Adj] (hch : ValidChosen T hT chosen) {z : Fin n → ℚ}
    (hz : T.adjMatrix ℚ *ᵥ z = 0) :
    z = ∑ u ∈ pivotSet T hT chosen, z u • basisVec T hT chosen u := by
  set y : Fin n → ℚ := z - ∑ u ∈ pivotSet T hT chosen, z u • basisVec T hT chosen u
  have hy_ker : T.adjMatrix ℚ *ᵥ y = 0 := by
    simp only [y, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hz, zero_sub]
    have h0 : ∑ u ∈ pivotSet T hT chosen, z u • (T.adjMatrix ℚ *ᵥ basisVec T hT chosen u) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [basisVec_in_ker T hT chosen hch hu, smul_zero]
    rw [h0, neg_zero]
  have hy_piv : ∀ u ∈ pivotSet T hT chosen, y u = 0 := by
    intro u hu
    simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single u]
    · rw [basisVec_pivot_eq T hT chosen hch hu hu, if_pos rfl, mul_one, sub_self]
    · intro u' hu' hne
      rw [basisVec_pivot_eq T hT chosen hch hu' hu, if_neg hne.symm, mul_zero]
    · intro h; exact absurd hu h
  have hy_zero : ∀ v : Fin n, y v = 0 := by
    intro v
    induction hd : depth T hT v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hvf : isFree T hT v = false
      · exact ker_eq_zero_of_forced T hT chosen hch hy_ker hvf
      · have hvt : isFree T hT v = true := Bool.eq_true_of_not_eq_false hvf
        by_cases hpiv : v ∈ pivotSet T hT chosen
        · exact hy_piv v hpiv
        · have hv0 : v ≠ r0 T hT := by
            rintro rfl
            exact hpiv ((mem_pivotSet_iff T hT chosen _).mpr (Or.inl ⟨rfl, hvt⟩))
          have hv_ch : v = chosen (parent T hT v) := by
            by_contra hne
            exact hpiv ((mem_pivotSet_iff T hT chosen _).mpr (Or.inr ⟨hv0, hvt, hne⟩))
          set p := parent T hT v
          have heq := congr_fun hy_ker p
          rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.zero_apply,
              neighborFinset_eq_children_or_insert T hT p] at heq
          have hv_in_ch : v ∈ children T hT p := (mem_children_iff T hT).mpr ⟨hv0, rfl⟩
          have hsum_ch : ∑ u ∈ children T hT p, y u = y v := by
            rw [Finset.sum_eq_single v]
            · intro c hc hne
              by_cases hcf : isFree T hT c = false
              · exact ker_eq_zero_of_forced T hT chosen hch hy_ker hcf
              · have hct : isFree T hT c = true := Bool.eq_true_of_not_eq_false hcf
                have hc_mem := (mem_children_iff T hT).mp hc
                apply hy_piv c
                rw [mem_pivotSet_iff]
                right
                refine ⟨hc_mem.1, hct, ?_⟩
                rw [hc_mem.2, ← hv_ch]
                exact hne
            · intro h; exact absurd hv_in_ch h
          split_ifs at heq with hp0
          · rw [hsum_ch] at heq; exact heq
          · rw [Finset.sum_insert (parent_not_mem_children T hT p), hsum_ch] at heq
            have hdep_pp : depth T hT (parent T hT p) < k := by
              have h1 : depth T hT v = depth T hT p + 1 := depth_eq_succ_parent T hT hv0
              have h2 := depth_eq_succ_parent T hT hp0
              omega
            have hy_pp : y (parent T hT p) = 0 := ih _ hdep_pp (parent T hT p) rfl
            rw [hy_pp, zero_add] at heq
            exact heq
  funext v
  have hv0 := hy_zero v
  simp only [y, Pi.sub_apply] at hv0
  linarith

noncomputable def emitWeightAt (v : Fin n) : ℕ :=
  if isFree T hT v = false then
    ∑ c ∈ (children T hT v).filter (fun c => isFree T hT c = true ∧ c ≠ chosen v),
      (weight T hT c + weight T hT (chosen v))
  else 0

noncomputable def emitWeightSub (v : Fin n) : ℕ :=
  ∑ x ∈ sub T hT v, emitWeightAt T hT chosen x

lemma emitWeightSub_eq (v : Fin n) :
    emitWeightSub T hT chosen v =
      emitWeightAt T hT chosen v + ∑ c ∈ children T hT v, emitWeightSub T hT chosen c := by
  unfold emitWeightSub
  rw [sub_eq]
  have hnot : v ∉ (children T hT v).biUnion (sub T hT) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hv⟩
    exact self_not_mem_sub_child T hT hc hv
  rw [Finset.sum_insert hnot, Finset.sum_biUnion]
  intro c1 hc1 c2 hc2 hne
  exact sub_disjoint_of_children T hT hc1 hc2 hne

lemma emitWeightSub_bound (hch : ValidChosen T hT chosen) (v : Fin n) :
    emitWeightSub T hT chosen v + 2 * weight T hT v ≤ 2 * (sub T hT v).card := by
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    rw [emitWeightSub_eq T hT chosen v, card_sub_eq T hT v]
    have hih : ∀ c ∈ children T hT v,
        emitWeightSub T hT chosen c + 2 * weight T hT c ≤ 2 * (sub T hT c).card := by
      intro c hc
      have hdc := depth_child T hT hc
      have hlt := depth_lt_n T hT c
      exact ih (n - depth T hT c) (by omega) c rfl
    by_cases hv : isFree T hT v = true
    · have hem : emitWeightAt T hT chosen v = 0 := by simp [emitWeightAt, hv]
      rw [hem, zero_add, weight_free_eq T hT hv]
      have hsum : ∑ c ∈ children T hT v, (emitWeightSub T hT chosen c + 2 * weight T hT c) ≤
          ∑ c ∈ children T hT v, 2 * (sub T hT c).card := Finset.sum_le_sum hih
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      omega
    · have hvf : isFree T hT v = false := Bool.eq_false_iff.mpr hv
      have hem : emitWeightAt T hT chosen v =
          ∑ c ∈ (children T hT v).filter (fun c => isFree T hT c = true ∧ c ≠ chosen v),
            (weight T hT c + weight T hT (chosen v)) := by simp [emitWeightAt, hvf]
      rw [hem, ← ValidChosen.weight_eq T hT hch hvf]
      set cs := chosen v
      have hcs_mem : cs ∈ children T hT v := hch.mem_children v hvf
      have hbound_each : ∀ c ∈ children T hT v,
          emitWeightSub T hT chosen c +
            (if c = cs then 2 * weight T hT cs
             else if isFree T hT c = true then weight T hT c + weight T hT cs else 0) ≤
            2 * (sub T hT c).card := by
        intro c hc
        have h := hih c hc
        split_ifs with h1 h2
        · subst h1; exact h
        · have hmin : weight T hT cs ≤ weight T hT c := hch.is_min v hvf c hc h2
          omega
        · omega
      have hsum_all := Finset.sum_le_sum hbound_each
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
      have hsplit : ∑ c ∈ children T hT v,
          (if c = cs then 2 * weight T hT cs
           else if isFree T hT c = true then weight T hT c + weight T hT cs else 0) =
          2 * weight T hT cs +
            ∑ c ∈ (children T hT v).filter (fun c => isFree T hT c = true ∧ c ≠ cs),
              (weight T hT c + weight T hT cs) := by
        rw [← Finset.add_sum_erase _ _ hcs_mem, if_pos rfl]
        congr 1
        rw [Finset.sum_filter]
        rw [← Finset.sum_erase_add _ _ hcs_mem]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl
        intro c hc
        have hne : c ≠ cs := (Finset.mem_erase.mp hc).1
        simp [hne]
      rw [hsplit] at hsum_all
      omega

lemma total_basis_weight_le (hch : ValidChosen T hT chosen) :
    (if isFree T hT (r0 T hT) = true then weight T hT (r0 T hT) else 0) +
      ∑ v : Fin n, emitWeightAt T hT chosen v ≤ 2 * n := by
  have h := emitWeightSub_bound T hT chosen hch (r0 T hT)
  unfold emitWeightSub at h
  rw [sub_r0_eq_univ, Finset.card_univ, Fintype.card_fin] at h
  split_ifs <;> omega

noncomputable def degCost [DecidableRel T.Adj] (v : Fin n) : ℕ :=
  ∑ x ∈ dSupp T hT chosen v, (1 + (T.neighborFinset x).card)

lemma degCost_eq [DecidableRel T.Adj] (hch : ValidChosen T hT chosen) {v : Fin n}
    (hv : isFree T hT v = true) :
    degCost T hT chosen v =
      (1 + (T.neighborFinset v).card) + ∑ c ∈ children T hT v, degCost T hT chosen (chosen c) := by
  unfold degCost
  rw [dSupp_eq T hT chosen hch hv]
  have hnot : v ∉ (children T hT v).biUnion (fun c => dSupp T hT chosen (chosen c)) := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    have hcf := (isFree_true_iff T hT v).mp hv c hc
    have hcc := hch.mem_children c hcf
    have hsub := dSupp_subset_sub T hT chosen hch (hch.is_free c hcf) hvc
    exact self_not_mem_sub_child T hT hc (mem_sub_of_child T hT hcc hsub)
  rw [Finset.sum_insert hnot, Finset.sum_biUnion]
  intro c1 hc1 c2 hc2 hne
  have hf1 := (isFree_true_iff T hT v).mp hv c1 hc1
  have hf2 := (isFree_true_iff T hT v).mp hv c2 hc2
  have hsub1 : dSupp T hT chosen (chosen c1) ⊆ sub T hT c1 :=
    fun x hx => mem_sub_of_child T hT (hch.mem_children c1 hf1)
      (dSupp_subset_sub T hT chosen hch (hch.is_free c1 hf1) hx)
  have hsub2 : dSupp T hT chosen (chosen c2) ⊆ sub T hT c2 :=
    fun x hx => mem_sub_of_child T hT (hch.mem_children c2 hf2)
      (dSupp_subset_sub T hT chosen hch (hch.is_free c2 hf2) hx)
  exact Disjoint.mono hsub1 hsub2 (sub_disjoint_of_children T hT hc1 hc2 hne)

lemma sum_deg_dSupp_le [DecidableRel T.Adj] (hch : ValidChosen T hT chosen) {v : Fin n}
    (hv : isFree T hT v = true) :
    degCost T hT chosen v + 1 ≤ 3 * weight T hT v := by
  revert hv
  induction hd : n - depth T hT v using Nat.strong_induction_on generalizing v with
  | h k ih =>
    intro hv
    rw [degCost_eq T hT chosen hch hv, weight_free_eq T hT hv]
    have hih : ∀ c ∈ children T hT v, degCost T hT chosen (chosen c) + 1 ≤ 3 * weight T hT c := by
      intro c hc
      have hcf := (isFree_true_iff T hT v).mp hv c hc
      have hcc := hch.mem_children c hcf
      have hccf := hch.is_free c hcf
      have h1 := depth_child T hT hc
      have h2 := depth_child T hT hcc
      have hlt := depth_lt_n T hT (chosen c)
      rw [← ValidChosen.weight_eq T hT hch hcf]
      exact ih (n - depth T hT (chosen c)) (by omega) rfl hccf
    have hsum := Finset.sum_le_sum hih
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    have hdeg := card_neighborFinset_eq T hT v
    have hdeg_le : (T.neighborFinset v).card ≤ (children T hT v).card + 1 := by
      rw [hdeg]; split_ifs <;> omega
    omega

end WithChosen

end TreeMath

/-! Section 3: RAM program definition, operational helpers, and CSR input lemmas -/

section RamProgram

abbrev aOff : ℕ := 0
abbrev aNbr : ℕ := 1
abbrev aOutOff : ℕ := 2
abbrev aOutVert : ℕ := 3
abbrev aOutVal : ℕ := 4
abbrev aVisited : ℕ := 5
abbrev aParent : ℕ := 6
abbrev aOrder : ℕ := 7
abbrev aIsFree : ℕ := 8
abbrev aWeight : ℕ := 9
abbrev aChosen : ℕ := 10
abbrev aStkV : ℕ := 11
abbrev aStkS : ℕ := 12

abbrev rN : ℕ := 0
abbrev rK : ℕ := 1
abbrev rOutPtr : ℕ := 2
abbrev rHead : ℕ := 3
abbrev rTail : ℕ := 4
abbrev rV : ℕ := 5
abbrev rP : ℕ := 6
abbrev rEnd : ℕ := 7
abbrev rU : ℕ := 8
abbrev rI : ℕ := 9
abbrev rHasFree : ℕ := 10
abbrev rSumW : ℕ := 11
abbrev rBestW : ℕ := 12
abbrev rBestC : ℕ := 13
abbrev rSp : ℕ := 14
abbrev rX : ℕ := 15
abbrev rSgn : ℕ := 16
abbrev rQ : ℕ := 17
abbrev rQEnd : ℕ := 18
abbrev rY : ℕ := 19

def seqList : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqList ss)

def bfsInnerBody : Stmt :=
  seqList [
    .assign rU (.read aNbr (.var rP)),
    .ite (.eq (.read aVisited (.var rU)) (.const 0)) (seqList [
      .write aVisited (.var rU) (.const 1),
      .write aParent (.var rU) (.var rV),
      .write aOrder (.var rTail) (.var rU),
      .assign rTail (.add (.var rTail) (.const 1))
    ]) .skip,
    .assign rP (.add (.var rP) (.const 1))
  ]

def stmtBFSInner : Stmt :=
  .while (.lt (.var rP) (.var rEnd)) bfsInnerBody

def bfsOuterBody : Stmt :=
  seqList [
    .assign rV (.read aOrder (.var rHead)),
    .assign rHead (.add (.var rHead) (.const 1)),
    .assign rP (.read aOff (.var rV)),
    .assign rEnd (.read aOff (.add (.var rV) (.const 1))),
    stmtBFSInner
  ]

def stmtBFS : Stmt :=
  seqList [
    .write aVisited (.const 0) (.const 1),
    .write aParent (.const 0) (.const 0),
    .write aOrder (.const 0) (.const 0),
    .assign rHead (.const 0),
    .assign rTail (.const 1),
    .while (.lt (.var rHead) (.var rTail)) bfsOuterBody
  ]

def dpInnerBody : Stmt :=
  seqList [
    .assign rU (.read aNbr (.var rP)),
    .ite (.not (.eq (.var rU) (.read aParent (.var rV))))
      (.ite (.eq (.read aIsFree (.var rU)) (.const 1))
        (.ite (.eq (.var rHasFree) (.const 0))
          (seqList [
            .assign rHasFree (.const 1),
            .assign rBestW (.read aWeight (.var rU)),
            .assign rBestC (.var rU)
          ])
          (.ite (.lt (.read aWeight (.var rU)) (.var rBestW))
            (seqList [
              .assign rBestW (.read aWeight (.var rU)),
              .assign rBestC (.var rU)
            ])
            .skip))
        (.assign rSumW (.add (.var rSumW) (.read aWeight (.var rU)))))
      .skip,
    .assign rP (.add (.var rP) (.const 1))
  ]

def stmtDPInner : Stmt :=
  .while (.lt (.var rP) (.var rEnd)) dpInnerBody

def dpOuterBody : Stmt :=
  seqList [
    .assign rI (.sub (.var rI) (.const 1)),
    .assign rV (.read aOrder (.var rI)),
    .assign rHasFree (.const 0),
    .assign rSumW (.const 1),
    .assign rBestW (.const 0),
    .assign rBestC (.const 0),
    .assign rP (.read aOff (.var rV)),
    .assign rEnd (.read aOff (.add (.var rV) (.const 1))),
    stmtDPInner,
    .ite (.eq (.var rHasFree) (.const 0))
      (seqList [
        .write aIsFree (.var rV) (.const 1),
        .write aWeight (.var rV) (.var rSumW)
      ])
      (seqList [
        .write aIsFree (.var rV) (.const 0),
        .write aWeight (.var rV) (.var rBestW),
        .write aChosen (.var rV) (.var rBestC)
      ])
  ]

def stmtDP : Stmt :=
  seqList [
    .assign rI (.var rN),
    .while (.lt (.const 0) (.var rI)) dpOuterBody
  ]

def drainInnerBody : Stmt :=
  seqList [
    .assign rY (.read aNbr (.var rQ)),
    .ite (.not (.eq (.var rY) (.read aParent (.var rX)))) (seqList [
      .write aStkV (.var rSp) (.read aChosen (.var rY)),
      .write aStkS (.var rSp) (.sub (.const 0) (.var rSgn)),
      .assign rSp (.add (.var rSp) (.const 1))
    ]) .skip,
    .assign rQ (.add (.var rQ) (.const 1))
  ]

def stmtDrainInner : Stmt :=
  .while (.lt (.var rQ) (.var rQEnd)) drainInnerBody

def drainOuterBody : Stmt :=
  seqList [
    .assign rSp (.sub (.var rSp) (.const 1)),
    .assign rX (.read aStkV (.var rSp)),
    .assign rSgn (.read aStkS (.var rSp)),
    .write aOutVert (.var rOutPtr) (.var rX),
    .write aOutVal (.var rOutPtr) (.var rSgn),
    .assign rOutPtr (.add (.var rOutPtr) (.const 1)),
    .assign rQ (.read aOff (.var rX)),
    .assign rQEnd (.read aOff (.add (.var rX) (.const 1))),
    stmtDrainInner
  ]

def stmtDrainStack : Stmt :=
  .while (.lt (.const 0) (.var rSp)) drainOuterBody

def emitInnerBody : Stmt :=
  seqList [
    .assign rU (.read aNbr (.var rP)),
    .ite (.and (.not (.eq (.var rU) (.read aParent (.var rV))))
               (.and (.eq (.read aIsFree (.var rU)) (.const 1))
                     (.not (.eq (.var rU) (.read aChosen (.var rV))))))
      (seqList [
        .write aStkV (.const 0) (.read aChosen (.var rV)),
        .write aStkS (.const 0) (.const (-1)),
        .write aStkV (.const 1) (.var rU),
        .write aStkS (.const 1) (.const 1),
        .assign rSp (.const 2),
        stmtDrainStack,
        .assign rK (.add (.var rK) (.const 1)),
        .write aOutOff (.var rK) (.var rOutPtr)
      ])
      .skip,
    .assign rP (.add (.var rP) (.const 1))
  ]

def stmtEmitInner : Stmt :=
  .while (.lt (.var rP) (.var rEnd)) emitInnerBody

def emitOuterBody : Stmt :=
  seqList [
    .assign rV (.var rI),
    .ite (.eq (.read aIsFree (.var rV)) (.const 0)) (seqList [
      .assign rP (.read aOff (.var rV)),
      .assign rEnd (.read aOff (.add (.var rV) (.const 1))),
      stmtEmitInner
    ]) .skip,
    .assign rI (.add (.var rI) (.const 1))
  ]

def stmtEmit : Stmt :=
  seqList [
    .assign rK (.const 0),
    .assign rOutPtr (.const 0),
    .write aOutOff (.const 0) (.const 0),
    .ite (.eq (.read aIsFree (.const 0)) (.const 1)) (seqList [
      .write aStkV (.const 0) (.const 0),
      .write aStkS (.const 0) (.const 1),
      .assign rSp (.const 1),
      stmtDrainStack,
      .assign rK (.add (.var rK) (.const 1)),
      .write aOutOff (.var rK) (.var rOutPtr)
    ]) .skip,
    .assign rI (.const 0),
    .while (.lt (.var rI) (.var rN)) emitOuterBody
  ]

def prog : Stmt :=
  seqList [stmtBFS, stmtDP, stmtEmit]

lemma setVar_var (s : State) (r r' : ℕ) (v : ℤ) :
    (s.setVar r v).var r' = if r' = r then v else s.var r' := by
  simp [State.setVar, Function.update_apply]

lemma setVar_arr (s : State) (r a i : ℕ) (v : ℤ) :
    (s.setVar r v).arr a i = s.arr a i := rfl

lemma setArr_var (s : State) (a i r : ℕ) (v : ℤ) :
    (s.setArr a i v).var r = s.var r := rfl

lemma setArr_arr (s : State) (a i a' j : ℕ) (v : ℤ) :
    (s.setArr a i v).arr a' j = if a' = a ∧ j = i then v else s.arr a' j := by
  by_cases ha : a' = a
  · subst ha; simp [State.setArr, Function.update_apply]
  · simp [State.setArr, Function.update_apply, ha]

lemma evalCond_lt_true {s : State} {e1 e2 : Expr} :
    evalCond s (.lt e1 e2) = true ↔ evalExpr s e1 < evalExpr s e2 := by
  simp only [evalCond]; split_ifs with h <;> simp [h]

lemma evalCond_lt_false {s : State} {e1 e2 : Expr} :
    evalCond s (.lt e1 e2) = false ↔ ¬ evalExpr s e1 < evalExpr s e2 := by
  simp only [evalCond]; split_ifs with h <;> simp [h]

lemma exec_while_potential (c : Cond) (body : Stmt)
    (P : State → Prop) (Φ : State → ℕ) (budget : State → ℕ)
    (hstop : ∀ s, P s → evalCond s c = false → condCost c ≤ budget s)
    (hstep : ∀ s, P s → evalCond s c = true →
      ∃ s' t, Exec body s s' t ∧ P s' ∧ Φ s' < Φ s ∧ condCost c + t + budget s' ≤ budget s) :
    ∀ s, P s → ∃ s1 steps, Exec (.while c body) s s1 steps ∧
      P s1 ∧ evalCond s1 c = false ∧ steps ≤ budget s := by
  intro s hs
  induction hm : Φ s using Nat.strong_induction_on generalizing s with
  | h m ih =>
    by_cases hc : evalCond s c = false
    · exact ⟨s, condCost c, .whileFalse hc, hs, hc, hstop s hs hc⟩
    · have hct : evalCond s c = true := Bool.eq_true_of_not_eq_false hc
      obtain ⟨s', t1, hb, hs', hlt, hbud⟩ := hstep s hs hct
      obtain ⟨s1, t2, hw, hs1, hcf, ht2⟩ := ih (Φ s') (hm ▸ hlt) s' hs' rfl
      exact ⟨s1, condCost c + t1 + t2, .whileTrue hct hb hw, hs1, hcf, by omega⟩

def PreservesInput (s0 s : State) : Prop :=
  s.var 0 = s0.var 0 ∧ s.arr 0 = s0.arr 0 ∧ s.arr 1 = s0.arr 1

lemma preservesInput_refl (s0 : State) : PreservesInput s0 s0 := ⟨rfl, rfl, rfl⟩

lemma preservesInput_trans {s0 s1 s2 : State}
    (h1 : PreservesInput s0 s1) (h2 : PreservesInput s1 s2) : PreservesInput s0 s2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

lemma preservesInput_setVar {s0 s : State} (h : PreservesInput s0 s) {r : ℕ} (hr : r ≠ 0) (v : ℤ) :
    PreservesInput s0 (s.setVar r v) :=
  ⟨by rw [setVar_var, if_neg hr.symm]; exact h.1, h.2.1, h.2.2⟩

lemma preservesInput_setArr {s0 s : State} (h : PreservesInput s0 s) {a : ℕ}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (i : ℕ) (v : ℤ) :
    PreservesInput s0 (s.setArr a i v) := by
  refine ⟨h.1, ?_, ?_⟩
  · funext j; rw [setArr_arr, if_neg (by intro h'; exact ha0 h'.1.symm)]; exact congr_fun h.2.1 j
  · funext j; rw [setArr_arr, if_neg (by intro h'; exact ha1 h'.1.symm)]; exact congr_fun h.2.2 j

end RamProgram

section CSRHelpers

variable {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
variable (s0 : State)

def offLo (v : Fin n) : ℕ := (s0.arr aOff v.1).toNat
def offHi (v : Fin n) : ℕ := (s0.arr aOff (v.1 + 1)).toNat

lemma offLo_nonneg (hIn : IsTreeInput T s0) (v : Fin n) : 0 ≤ s0.arr aOff v.1 :=
  hIn.2.2.2.2.1 v.1 (Nat.le_of_lt v.2)

lemma offHi_nonneg (hIn : IsTreeInput T s0) (v : Fin n) : 0 ≤ s0.arr aOff (v.1 + 1) :=
  hIn.2.2.2.2.1 (v.1 + 1) (Nat.succ_le_of_lt v.2)

lemma offLo_le_offHi (hIn : IsTreeInput T s0) (v : Fin n) : offLo s0 v ≤ offHi s0 v :=
  Int.toNat_le_toNat (hIn.2.2.2.2.2.1 v)

lemma offLo_cast (hIn : IsTreeInput T s0) (v : Fin n) : (offLo s0 v : ℤ) = s0.arr aOff v.1 :=
  Int.toNat_of_nonneg (offLo_nonneg T s0 hIn v)

lemma offHi_cast (hIn : IsTreeInput T s0) (v : Fin n) : (offHi s0 v : ℤ) = s0.arr aOff (v.1 + 1) :=
  Int.toNat_of_nonneg (offHi_nonneg T s0 hIn v)

def nbrAt (p : ℕ) : Fin n :=
  if h : 0 ≤ s0.arr 1 p ∧ (s0.arr 1 p).toNat < n then ⟨(s0.arr 1 p).toNat, h.2⟩ else r0 T hT

lemma nbrAt_val (hIn : IsTreeInput T s0) {v : Fin n} {p : ℕ} (hp1 : offLo s0 v ≤ p) (hp2 : p < offHi s0 v) :
    ((nbrAt T hT s0 p).1 : ℤ) = s0.arr 1 p := by
  have hb := (hIn.2.2.2.2.2.2 v).1 p hp1 hp2
  simp only [nbrAt, dif_pos hb]
  exact Int.toNat_of_nonneg hb.1

lemma nbrAt_adj (hIn : IsTreeInput T s0) {v : Fin n} {p : ℕ} (hp1 : offLo s0 v ≤ p) (hp2 : p < offHi s0 v) :
    T.Adj v (nbrAt T hT s0 p) := by
  rw [(hIn.2.2.2.2.2.2 v).2.2]
  exact ⟨p, hp1, hp2, (nbrAt_val T hT s0 hIn hp1 hp2).symm⟩

lemma nbrAt_mem_neighborFinset (hIn : IsTreeInput T s0) {v : Fin n} {p : ℕ} (hp1 : offLo s0 v ≤ p) (hp2 : p < offHi s0 v) :
    nbrAt T hT s0 p ∈ T.neighborFinset v :=
  (SimpleGraph.mem_neighborFinset T v _).mpr (nbrAt_adj T hT s0 hIn hp1 hp2)

lemma nbrAt_injOn (hIn : IsTreeInput T s0) (v : Fin n) :
    Set.InjOn (nbrAt T hT s0) (Finset.Ico (offLo s0 v) (offHi s0 v) : Set ℕ) := by
  intro p hp q hq heq
  simp only [Finset.mem_coe, Finset.mem_Ico] at hp hq
  have h1 := nbrAt_val T hT s0 hIn hp.1 hp.2
  have h2 := nbrAt_val T hT s0 hIn hq.1 hq.2
  have hval : s0.arr 1 p = s0.arr 1 q := by rw [← h1, ← h2, heq]
  exact (hIn.2.2.2.2.2.2 v).2.1 p q hp.1 hp.2 hq.1 hq.2 hval

def seenNbrs (v : Fin n) (p : ℕ) : Finset (Fin n) :=
  (Finset.Ico (offLo s0 v) p).image (nbrAt T hT s0)

lemma seenNbrs_lo (v : Fin n) : seenNbrs T hT s0 v (offLo s0 v) = ∅ := by
  simp [seenNbrs]

lemma seenNbrs_succ {v : Fin n} {p : ℕ} (hp1 : offLo s0 v ≤ p) :
    seenNbrs T hT s0 v (p + 1) = insert (nbrAt T hT s0 p) (seenNbrs T hT s0 v p) := by
  unfold seenNbrs
  rw [Nat.Ico_succ_right_eq_insert_Ico hp1, Finset.image_insert]

lemma nbrAt_not_mem_seenNbrs (hIn : IsTreeInput T s0) {v : Fin n} {p : ℕ} (hp1 : offLo s0 v ≤ p) (hp2 : p < offHi s0 v) :
    nbrAt T hT s0 p ∉ seenNbrs T hT s0 v p := by
  simp only [seenNbrs, Finset.mem_image, Finset.mem_Ico]
  rintro ⟨q, ⟨hq1, hq2⟩, heq⟩
  have hqe : q = p := nbrAt_injOn T hT s0 hIn v
    (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hq1, lt_trans hq2 hp2⟩))
    (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hp1, hp2⟩)) heq
  omega

lemma seenNbrs_hi (hIn : IsTreeInput T s0) (v : Fin n) :
    seenNbrs T hT s0 v (offHi s0 v) = T.neighborFinset v := by
  ext u
  simp only [seenNbrs, Finset.mem_image, Finset.mem_Ico, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact nbrAt_adj T hT s0 hIn hp1 hp2
  · intro hadj
    obtain ⟨p, hp1, hp2, hval⟩ := ((hIn.2.2.2.2.2.2 v).2.2 u).mp hadj
    refine ⟨p, ⟨hp1, hp2⟩, ?_⟩
    apply Fin.ext
    have hv := nbrAt_val T hT s0 hIn hp1 hp2
    omega

include hT in
lemma offHi_sub_offLo_eq_deg (hIn : IsTreeInput T s0) (v : Fin n) :
    offHi s0 v - offLo s0 v = (T.neighborFinset v).card := by
  rw [← seenNbrs_hi T hT s0 hIn v, seenNbrs,
      Finset.card_image_of_injOn (nbrAt_injOn T hT s0 hIn v), Nat.card_Ico]

end CSRHelpers

/-! Section 4A: Verification of Phase 1 (BFS) -/

section VerifyBFS

variable {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
variable (s0 : State)

def ordAt (s : State) (i : ℕ) : Fin n :=
  if h : 0 ≤ s.arr aOrder i ∧ (s.arr aOrder i).toNat < n then ⟨(s.arr aOrder i).toNat, h.2⟩
  else r0 T hT

structure BFSInv (s : State) : Prop where
  pres : PreservesInput s0 s
  head_nonneg : 0 ≤ s.var rHead
  head_le_tail : s.var rHead ≤ s.var rTail
  tail_pos : 0 < s.var rTail
  tail_le_n : s.var rTail ≤ (n : ℤ)
  ord_bounds : ∀ i, i < (s.var rTail).toNat → 0 ≤ s.arr aOrder i ∧ (s.arr aOrder i).toNat < n
  ord_inj : ∀ i j, i < (s.var rTail).toNat → j < (s.var rTail).toNat →
    s.arr aOrder i = s.arr aOrder j → i = j
  ord_zero : s.arr aOrder 0 = 0
  par_zero : s.arr aParent 0 = 0
  vis_bool : ∀ v : Fin n, s.arr aVisited v.1 = 0 ∨ s.arr aVisited v.1 = 1
  vis_iff : ∀ v : Fin n, s.arr aVisited v.1 = 1 ↔ ∃ i < (s.var rTail).toNat, s.arr aOrder i = (v.1 : ℤ)
  par_ok : ∀ i, 0 < i → i < (s.var rTail).toNat →
    let v := ordAt T hT s i
    v ≠ r0 T hT ∧ s.arr aParent v.1 = ((parent T hT v).1 : ℤ) ∧
    ∃ j < i, s.arr aOrder j = ((parent T hT v).1 : ℤ)
  popped_closed : ∀ i, i < (s.var rHead).toNat →
    ∀ u ∈ T.neighborFinset (ordAt T hT s i), s.arr aVisited u.1 = 1

lemma ordAt_val {s : State} (h : BFSInv T hT s0 s) {i : ℕ} (hi : i < (s.var rTail).toNat) :
    ((ordAt T hT s i).1 : ℤ) = s.arr aOrder i := by
  have hb := h.ord_bounds i hi
  simp only [ordAt, dif_pos hb]
  exact Int.toNat_of_nonneg hb.1

lemma ordAt_injOn {s : State} (h : BFSInv T hT s0 s) :
    Set.InjOn (ordAt T hT s) (Finset.range (s.var rTail).toNat : Set ℕ) := by
  intro i hi j hj heq
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  have h1 := ordAt_val T hT s0 h hi
  have h2 := ordAt_val T hT s0 h hj
  exact h.ord_inj i j hi hj (by rw [← h1, ← h2, heq])

def unpopped (s : State) : Finset (Fin n) :=
  Finset.univ \ (Finset.range (s.var rHead).toNat).image (ordAt T hT s)

def remDegBFS (s : State) : ℕ :=
  ∑ v ∈ unpopped T hT s, (T.neighborFinset v).card

-- Inner loop invariant for BFS on vertex v = ordAt s hd (after rHead was incremented to hd+1)
structure BFSInnerInv (v : Fin n) (hd : ℕ) (s : State) : Prop where
  pres : PreservesInput s0 s
  head_eq : s.var rHead = ((hd + 1 : ℕ) : ℤ)
  head_le_tail : s.var rHead ≤ s.var rTail
  tail_le_n : s.var rTail ≤ (n : ℤ)
  v_eq : s.var rV = (v.1 : ℤ)
  p_lo : s0.arr aOff v.1 ≤ s.var rP
  p_hi : s.var rP ≤ s0.arr aOff (v.1 + 1)
  end_eq : s.var rEnd = s0.arr aOff (v.1 + 1)
  ord_bounds : ∀ i, i < (s.var rTail).toNat → 0 ≤ s.arr aOrder i ∧ (s.arr aOrder i).toNat < n
  ord_inj : ∀ i j, i < (s.var rTail).toNat → j < (s.var rTail).toNat →
    s.arr aOrder i = s.arr aOrder j → i = j
  ord_zero : s.arr aOrder 0 = 0
  ord_hd : s.arr aOrder hd = (v.1 : ℤ)
  par_zero : s.arr aParent 0 = 0
  vis_bool : ∀ w : Fin n, s.arr aVisited w.1 = 0 ∨ s.arr aVisited w.1 = 1
  vis_iff : ∀ w : Fin n, s.arr aVisited w.1 = 1 ↔ ∃ i < (s.var rTail).toNat, s.arr aOrder i = (w.1 : ℤ)
  par_ok : ∀ i, 0 < i → i < (s.var rTail).toNat →
    let w := ordAt T hT s i
    w ≠ r0 T hT ∧ s.arr aParent w.1 = ((parent T hT w).1 : ℤ) ∧
    ∃ j < i, s.arr aOrder j = ((parent T hT w).1 : ℤ)
  prev_closed : ∀ i, i < hd → ∀ u ∈ T.neighborFinset (ordAt T hT s i), s.arr aVisited u.1 = 1
  cur_seen : ∀ u ∈ seenNbrs T hT s0 v (s.var rP).toNat, s.arr aVisited u.1 = 1

lemma bfs_inner_run (hIn : IsTreeInput T s0) (v : Fin n) (hd : ℕ) (s : State) (hinv : BFSInnerInv T hT s0 v hd s) :
    ∃ s1 steps, Exec stmtBFSInner s s1 steps ∧
      BFSInnerInv T hT s0 v hd s1 ∧
      s1.var rP = s0.arr aOff (v.1 + 1) ∧
      (∀ i < hd + 1, s1.arr aOrder i = s.arr aOrder i) ∧
      steps ≤ 40 * (offHi s0 v - (s.var rP).toNat) + 10 := by
  let P : State → Prop := fun st =>
    BFSInnerInv T hT s0 v hd st ∧ ∀ i < hd + 1, st.arr aOrder i = s.arr aOrder i
  let Φ : State → ℕ := fun st => offHi s0 v - (st.var rP).toNat
  let bud : State → ℕ := fun st => 40 * (offHi s0 v - (st.var rP).toNat) + 10
  have hrun := exec_while_potential (.lt (.var rP) (.var rEnd)) bfsInnerBody P Φ bud
    (by
      intro st _ _
      simp only [bud, condCost, exprCost]
      omega)
    (by
      intro st ⟨hst, hord_eq⟩ hcond
      have hplt : st.var rP < st.var rEnd := by
        simpa [evalExpr] using evalCond_lt_true.mp hcond
      rw [hst.end_eq] at hplt
      have hp_nonneg : 0 ≤ st.var rP := le_trans (offLo_nonneg T s0 hIn v) hst.p_lo
      set p := (st.var rP).toNat
      have hp_cast : (p : ℤ) = st.var rP := Int.toNat_of_nonneg hp_nonneg
      have hp_lo : offLo s0 v ≤ p := Int.toNat_le_toNat hst.p_lo
      have hp_hi : p < offHi s0 v := by
        have h1 := offHi_cast T s0 hIn v
        omega
      set u := nbrAt T hT s0 p
      have hu_val : (u.1 : ℤ) = s0.arr aNbr p := nbrAt_val T hT s0 hIn hp_lo hp_hi
      have hu_adj : T.Adj v u := nbrAt_adj T hT s0 hIn hp_lo hp_hi
      -- Step 1: rU := aNbr[rP]
      let st1 := st.setVar rU (st.arr aNbr p)
      have he1 : Exec (.assign rU (.read aNbr (.var rP))) st st1 3 := by
        simpa [st1, evalExpr, exprCost, p] using
          Exec.assign rU (.read aNbr (.var rP)) st
      have hst1_u : st1.var rU = (u.1 : ℤ) := by
        rw [setVar_var, if_pos rfl, hst.pres.2.2, ← hu_val]
      -- Branch on aVisited[rU] == 0
      rcases hst.vis_bool u with hvis0 | hvis1
      · -- u is unvisited!
        have htl_nonneg : 0 ≤ st.var rTail := by have := hst.head_eq; have := hst.head_le_tail; omega
        set tl := (st.var rTail).toNat
        have htl_cast : (tl : ℤ) = st.var rTail := Int.toNat_of_nonneg htl_nonneg
        have htl_lt_n : tl < n := by
          -- since u is not visited, u is not in ordAt[0..tl-1], so tl < n
          have hcard : ((Finset.range tl).image (ordAt T hT st)).card = tl := by
            rw [Finset.card_image_of_injOn]
            · simp
            · intro i hi j hj heq
              simp only [Finset.mem_coe, Finset.mem_range] at hi hj
              have hb1 := hst.ord_bounds i hi
              have hb2 := hst.ord_bounds j hj
              have h1 : ((ordAt T hT st i).1 : ℤ) = st.arr aOrder i := by
                simp only [ordAt, dif_pos hb1]; exact Int.toNat_of_nonneg hb1.1
              have h2 : ((ordAt T hT st j).1 : ℤ) = st.arr aOrder j := by
                simp only [ordAt, dif_pos hb2]; exact Int.toNat_of_nonneg hb2.1
              exact hst.ord_inj i j hi hj (by rw [← h1, ← h2, heq])
          have hu_not : u ∉ (Finset.range tl).image (ordAt T hT st) := by
            simp only [Finset.mem_image, Finset.mem_range]
            rintro ⟨i, hi, heq⟩
            have h1 : st.arr aOrder i = ((ordAt T hT st i).1 : ℤ) := by
              have hb := hst.ord_bounds i hi
              simp only [ordAt, dif_pos hb]
              exact (Int.toNat_of_nonneg hb.1).symm
            rw [heq] at h1
            have hv1 := (hst.vis_iff u).mpr ⟨i, hi, h1⟩
            omega
          have hsub : (Finset.range tl).image (ordAt T hT st) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
            exact ⟨u, Finset.mem_univ _, hu_not⟩
          have hlt := Finset.card_lt_card hsub
          rw [hcard, Finset.card_univ, Fintype.card_fin] at hlt
          exact hlt
        have hu_ne_r0 : u ≠ r0 T hT := by
          intro hu0
          have hv1 : st.arr aVisited (r0 T hT).1 = 1 :=
            (hst.vis_iff (r0 T hT)).mpr ⟨0, by have := hst.head_eq; have := hst.head_le_tail; omega, hst.ord_zero⟩
          rw [← hu0] at hv1
          omega
        have hpar_u : parent T hT u = v := by
          rcases adj_eq_parent_or T hT hu_adj with hp | hp
          · -- parent v = u impossible since u is unvisited!
            exfalso
            by_cases hv0 : v = r0 T hT
            · subst hv0; rw [parent_r0] at hp; exact hu_adj.ne hp
            · have hhd_pos : 0 < hd := by
                by_contra h0
                have hhd0 : hd = 0 := by omega
                subst hhd0
                have h1 := hst.ord_hd; rw [hst.ord_zero] at h1
                exact hv0 (Fin.ext (by simp [r0]; omega))
              have hhd_lt : hd < tl := by have := hst.head_eq; have := hst.head_le_tail; omega
              have hord_hd_eq : ordAt T hT st hd = v := by
                apply Fin.ext
                have hb := hst.ord_bounds hd hhd_lt
                simp only [ordAt, dif_pos hb]
                have := hst.ord_hd; omega
              obtain ⟨_, _, j, hj, hj_eq⟩ := hst.par_ok hd hhd_pos hhd_lt
              rw [hord_hd_eq, hp] at hj_eq
              have hv1 := (hst.vis_iff u).mpr ⟨j, lt_trans hj hhd_lt, hj_eq⟩
              omega
          · exact hp
        -- Execute true branch + rP := rP + 1
        let st2 := st1.setArr aVisited u.1 1
        let st3 := st2.setArr aParent u.1 (v.1 : ℤ)
        let st4 := st3.setArr aOrder tl (u.1 : ℤ)
        let st5 := st4.setVar rTail ((tl + 1 : ℕ) : ℤ)
        let st6 := st5.setVar rP ((p + 1 : ℕ) : ℤ)
        have hct : evalCond st1 (.eq (.read aVisited (.var rU)) (.const 0)) = true := by
          simp [evalCond, evalExpr, st1, setVar_arr, hst1_u, hvis0]
        have he_w1 : Exec (.write aVisited (.var rU) (.const 1)) st1 st2 3 := by
          simpa [st2, evalExpr, exprCost, hst1_u] using
            Exec.write aVisited (.var rU) (.const 1) st1
        have he_w2 : Exec (.write aParent (.var rU) (.var rV)) st2 st3 3 := by
          have hrv : st2.var rV = (v.1 : ℤ) := by simp [st2, st1, setArr_var, setVar_var, hst.v_eq]
          have hru : st2.var rU = (u.1 : ℤ) := by simp [st2, setArr_var, hst1_u]
          simpa [st3, evalExpr, exprCost, hru, hrv] using
            Exec.write aParent (.var rU) (.var rV) st2
        have he_w3 : Exec (.write aOrder (.var rTail) (.var rU)) st3 st4 3 := by
          have hrt : st3.var rTail = (tl : ℤ) := by
            simp [st3, st2, st1, setArr_var, setVar_var, htl_cast]
          have hru : st3.var rU = (u.1 : ℤ) := by simp [st3, st2, setArr_var, hst1_u]
          simpa [st4, evalExpr, exprCost, hrt, hru] using
            Exec.write aOrder (.var rTail) (.var rU) st3
        have he_a1 : Exec (.assign rTail (.add (.var rTail) (.const 1))) st4 st5 4 := by
          have hrt : st4.var rTail = (tl : ℤ) := by
            simp [st4, st3, st2, st1, setArr_var, setVar_var, htl_cast]
          have hsum : (tl : ℤ) + 1 = ((tl + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rTail (.add (.var rTail) (.const 1)) st4
          simp only [evalExpr, exprCost, hrt, hsum] at he
          exact he
        have he_ite : Exec (.ite (.eq (.read aVisited (.var rU)) (.const 0)) (seqList [
            .write aVisited (.var rU) (.const 1),
            .write aParent (.var rU) (.var rV),
            .write aOrder (.var rTail) (.var rU),
            .assign rTail (.add (.var rTail) (.const 1))
          ]) .skip) st1 st5 17 := by
          have hbody := Exec.seq he_w1 (Exec.seq he_w2 (Exec.seq he_w3 he_a1))
          have hcc : condCost (.eq (.read aVisited (.var rU)) (.const 0)) = 4 := rfl
          simpa [seqList, hcc] using Exec.iteTrue hct hbody
        have he_p : Exec (.assign rP (.add (.var rP) (.const 1))) st5 st6 4 := by
          have hrp : st5.var rP = (p : ℤ) := by
            simp [st5, st4, st3, st2, st1, setVar_var, setArr_var, hp_cast]
          have hsum : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rP (.add (.var rP) (.const 1)) st5
          simp only [evalExpr, exprCost, hrp, hsum] at he
          exact he
        have he_all : Exec (seqList [
            .assign rU (.read aNbr (.var rP)),
            .ite (.eq (.read aVisited (.var rU)) (.const 0)) (seqList [
              .write aVisited (.var rU) (.const 1),
              .write aParent (.var rU) (.var rV),
              .write aOrder (.var rTail) (.var rU),
              .assign rTail (.add (.var rTail) (.const 1))
            ]) .skip,
            .assign rP (.add (.var rP) (.const 1))
          ]) st st6 24 := by
          simpa [seqList] using Exec.seq he1 (Exec.seq he_ite he_p)
        have hst6_pres : PreservesInput s0 st6 := by
          apply preservesInput_setVar _ (by decide)
          apply preservesInput_setVar _ (by decide)
          apply preservesInput_setArr _ (by decide) (by decide)
          apply preservesInput_setArr _ (by decide) (by decide)
          apply preservesInput_setArr _ (by decide) (by decide)
          exact preservesInput_setVar hst.pres (by decide) _
        have hst6_tl : (st6.var rTail).toNat = tl + 1 := by
          simp [st6, st5, setVar_var]
        have hst6_ord_lt : ∀ i < tl, st6.arr aOrder i = st.arr aOrder i := by
          intro i hi
          simp [st6, st5, st4, st3, st2, st1, setVar_arr, setArr_arr, Nat.ne_of_lt hi]
        have hst6_ord_tl : st6.arr aOrder tl = (u.1 : ℤ) := by
          simp [st6, st5, st4, setVar_arr, setArr_arr]
        have hst6_vis : ∀ w : Fin n, st6.arr aVisited w.1 = if w = u then 1 else st.arr aVisited w.1 := by
          intro w
          simp only [st6, st5, st4, st3, st2, st1, setVar_arr, setArr_arr]
          by_cases hw : w = u
          · subst hw; simp
          · have hne : w.1 ≠ u.1 := fun h => hw (Fin.ext h)
            simp [hw, hne]
        have hst6_par : ∀ w : Fin n, st6.arr aParent w.1 = if w = u then (v.1 : ℤ) else st.arr aParent w.1 := by
          intro w
          simp only [st6, st5, st4, st3, st2, st1, setVar_arr, setArr_arr]
          by_cases hw : w = u
          · subst hw; simp
          · have hne : w.1 ≠ u.1 := fun h => hw (Fin.ext h)
            simp [hw, hne]
        have hhd_lt_tl : hd < tl := by have := hst.head_eq; have := hst.head_le_tail; omega
        have hinv6 : BFSInnerInv T hT s0 v hd st6 := {
          pres := hst6_pres
          head_eq := by simp [st6, st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.head_eq]
          head_le_tail := by
            simp [st6, st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.head_eq]
            omega
          tail_le_n := by simp [st6, st5, setVar_var]; omega
          v_eq := by simp [st6, st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.v_eq]
          p_lo := by simp [st6, setVar_var]; have := offLo_cast T s0 hIn v; omega
          p_hi := by simp [st6, setVar_var]; have := offHi_cast T s0 hIn v; omega
          end_eq := by simp [st6, st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.end_eq]
          ord_bounds := by
            intro i hi
            rw [hst6_tl] at hi
            by_cases hit : i < tl
            · rw [hst6_ord_lt i hit]; exact hst.ord_bounds i hit
            · have hie : i = tl := by omega
              subst hie; rw [hst6_ord_tl]; exact ⟨by omega, by simpa using u.2⟩
          ord_inj := by
            intro i j hi hj heq
            rw [hst6_tl] at hi hj
            by_cases hit : i < tl <;> by_cases hjt : j < tl
            · rw [hst6_ord_lt i hit, hst6_ord_lt j hjt] at heq; exact hst.ord_inj i j hit hjt heq
            · have hje : j = tl := by omega
              subst hje; rw [hst6_ord_lt i hit, hst6_ord_tl] at heq
              have hv1 := (hst.vis_iff u).mpr ⟨i, hit, heq⟩; omega
            · have hie : i = tl := by omega
              subst hie; rw [hst6_ord_tl, hst6_ord_lt j hjt] at heq
              have hv1 := (hst.vis_iff u).mpr ⟨j, hjt, heq.symm⟩; omega
            · omega
          ord_zero := by rw [hst6_ord_lt 0 (by omega), hst.ord_zero]
          ord_hd := by rw [hst6_ord_lt hd hhd_lt_tl, hst.ord_hd]
          par_zero := by
            have h := hst6_par (r0 T hT)
            have hne : r0 T hT ≠ u := hu_ne_r0.symm
            rw [if_neg hne] at h
            simpa [r0, hst.par_zero] using h
          vis_bool := by
            intro w; rw [hst6_vis w]; split_ifs
            · exact Or.inr rfl
            · exact hst.vis_bool w
          vis_iff := by
            intro w
            rw [hst6_vis w, hst6_tl]
            by_cases hwu : w = u
            · subst hwu; rw [if_pos rfl]; simp only [true_iff]
              exact ⟨tl, Nat.lt_succ_self tl, hst6_ord_tl⟩
            · rw [if_neg hwu, hst.vis_iff w]
              constructor
              · rintro ⟨i, hi, heq⟩
                exact ⟨i, Nat.lt_succ_of_lt hi, by rw [hst6_ord_lt i hi, heq]⟩
              · rintro ⟨i, hi, heq⟩
                by_cases hit : i < tl
                · exact ⟨i, hit, by rw [← hst6_ord_lt i hit]; exact heq⟩
                · have hie : i = tl := by omega
                  subst hie; rw [hst6_ord_tl] at heq
                  exact False.elim (hwu (Fin.ext (by omega)))
          par_ok := by
            intro i hi0 hi
            rw [hst6_tl] at hi
            by_cases hit : i < tl
            · have hord_eq' : ordAt T hT st6 i = ordAt T hT st i := by
                simp only [ordAt, hst6_ord_lt i hit]
              rw [hord_eq']
              obtain ⟨hne0, hpeq, j, hj, hjeq⟩ := hst.par_ok i hi0 hit
              have hne_u : ordAt T hT st i ≠ u := by
                intro heq
                have hb := hst.ord_bounds i hit
                have hv1 : st.arr aVisited u.1 = 1 :=
                  (hst.vis_iff u).mpr ⟨i, hit, by
                    have : ((ordAt T hT st i).1 : ℤ) = st.arr aOrder i := by
                      simp only [ordAt, dif_pos hb]; exact Int.toNat_of_nonneg hb.1
                    rw [← this, heq]⟩
                omega
              refine ⟨hne0, ?_, j, hj, by rw [hst6_ord_lt j (lt_trans hj hit), hjeq]⟩
              rw [hst6_par, if_neg hne_u, hpeq]
            · have hie : i = tl := by omega
              subst hie
              have hord_tl_eq : ordAt T hT st6 tl = u := by
                apply Fin.ext
                have hb : 0 ≤ st6.arr aOrder tl ∧ (st6.arr aOrder tl).toNat < n := by
                  rw [hst6_ord_tl]; exact ⟨by omega, by simpa using u.2⟩
                rw [ordAt, dif_pos hb]; simp [hst6_ord_tl]
              dsimp only
              rw [hord_tl_eq, hpar_u]
              refine ⟨hu_ne_r0, ?_, hd, hhd_lt_tl, ?_⟩
              · rw [hst6_par u, if_pos rfl]
              · rw [hst6_ord_lt hd hhd_lt_tl, hst.ord_hd]
          prev_closed := by
            intro i hi w hw
            have hi_lt : i < tl := lt_trans hi hhd_lt_tl
            have hord_eq' : ordAt T hT st6 i = ordAt T hT st i := by
              simp only [ordAt, hst6_ord_lt i hi_lt]
            rw [hord_eq'] at hw
            rw [hst6_vis w]
            split_ifs
            · rfl
            · exact hst.prev_closed i hi w hw
          cur_seen := by
            intro w hw
            have hp6 : (st6.var rP).toNat = p + 1 := by simp [st6, setVar_var]
            rw [hp6, seenNbrs_succ T hT s0 hp_lo, Finset.mem_insert] at hw
            rw [hst6_vis w]
            rcases hw with rfl | hw'
            · simp [u]
            · split_ifs
              · rfl
              · exact hst.cur_seen w hw'
        }
        have hp6_nat : (st6.var rP).toNat = p + 1 := by simp [st6, setVar_var]
        refine ⟨st6, 24, he_all, ⟨hinv6, fun i hi => ?_⟩, ?_, ?_⟩
        · have hi_lt : i < tl := by have := hst.head_eq; have := hst.head_le_tail; omega
          rw [hst6_ord_lt i hi_lt, hord_eq i hi]
        · simp only [Φ, hp6_nat]; omega
        · simp only [bud, hp6_nat, condCost, exprCost]; omega
      · -- u is already visited!
        let st2 := st1.setVar rP ((p + 1 : ℕ) : ℤ)
        have hcf : evalCond st1 (.eq (.read aVisited (.var rU)) (.const 0)) = false := by
          simp [evalCond, evalExpr, st1, setVar_arr, hst1_u, hvis1]
        have he_ite : Exec (.ite (.eq (.read aVisited (.var rU)) (.const 0)) (seqList [
            .write aVisited (.var rU) (.const 1),
            .write aParent (.var rU) (.var rV),
            .write aOrder (.var rTail) (.var rU),
            .assign rTail (.add (.var rTail) (.const 1))
          ]) .skip) st1 st1 5 := by
          have hcc : condCost (.eq (.read aVisited (.var rU)) (.const 0)) = 4 := rfl
          simpa [hcc] using Exec.iteFalse hcf (Exec.skip st1)
        have he_p : Exec (.assign rP (.add (.var rP) (.const 1))) st1 st2 4 := by
          have hrp : st1.var rP = (p : ℤ) := by simp [st1, setVar_var, hp_cast]
          have hsum : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rP (.add (.var rP) (.const 1)) st1
          simp only [evalExpr, exprCost, hrp, hsum] at he
          exact he
        have he_all : Exec (seqList [
            .assign rU (.read aNbr (.var rP)),
            .ite (.eq (.read aVisited (.var rU)) (.const 0)) (seqList [
              .write aVisited (.var rU) (.const 1),
              .write aParent (.var rU) (.var rV),
              .write aOrder (.var rTail) (.var rU),
              .assign rTail (.add (.var rTail) (.const 1))
            ]) .skip,
            .assign rP (.add (.var rP) (.const 1))
          ]) st st2 12 := by
          simpa [seqList] using Exec.seq he1 (Exec.seq he_ite he_p)
        have hst2_pres : PreservesInput s0 st2 :=
          preservesInput_setVar (preservesInput_setVar hst.pres (by decide) _) (by decide) _
        have hinv2 : BFSInnerInv T hT s0 v hd st2 := {
          pres := hst2_pres
          head_eq := by simp [st2, st1, setVar_var, hst.head_eq]
          head_le_tail := by simp [st2, st1, setVar_var, hst.head_le_tail]
          tail_le_n := by simp [st2, st1, setVar_var, hst.tail_le_n]
          v_eq := by simp [st2, st1, setVar_var, hst.v_eq]
          p_lo := by simp [st2, setVar_var]; have := offLo_cast T s0 hIn v; omega
          p_hi := by simp [st2, setVar_var]; have := offHi_cast T s0 hIn v; omega
          end_eq := by simp [st2, st1, setVar_var, hst.end_eq]
          ord_bounds := by simpa [st2, st1, setVar_var, setVar_arr] using hst.ord_bounds
          ord_inj := by simpa [st2, st1, setVar_var, setVar_arr] using hst.ord_inj
          ord_zero := hst.ord_zero
          ord_hd := hst.ord_hd
          par_zero := hst.par_zero
          vis_bool := hst.vis_bool
          vis_iff := by simpa [st2, st1, setVar_var, setVar_arr] using hst.vis_iff
          par_ok := by
            have htl : st2.var rTail = st.var rTail := by simp [st2, st1, setVar_var]
            intro i hi0 hi
            rw [htl] at hi
            exact hst.par_ok i hi0 hi
          prev_closed := hst.prev_closed
          cur_seen := by
            intro w hw
            have hp2 : (st2.var rP).toNat = p + 1 := by simp [st2, setVar_var]
            rw [hp2, seenNbrs_succ T hT s0 hp_lo, Finset.mem_insert] at hw
            rcases hw with rfl | hw'
            · exact hvis1
            · exact hst.cur_seen w hw'
        }
        have hp2_nat : (st2.var rP).toNat = p + 1 := by simp [st2, setVar_var]
        refine ⟨st2, 12, he_all, ⟨hinv2, fun i hi => hord_eq i hi⟩, ?_, ?_⟩
        · simp only [Φ, hp2_nat]; omega
        · simp only [bud, hp2_nat, condCost, exprCost]; omega)
    s ⟨hinv, fun _ _ => rfl⟩
  obtain ⟨s1, steps, hexec, ⟨hinv1, hord_eq1⟩, hfalse, hsteps⟩ := hrun
  have hp_eq : s1.var rP = s0.arr aOff (v.1 + 1) := by
    have hnot : ¬ s1.var rP < s1.var rEnd := by simpa [evalExpr] using evalCond_lt_false.mp hfalse
    rw [hinv1.end_eq] at hnot
    have := hinv1.p_hi
    omega
  exact ⟨s1, steps, hexec, hinv1, hp_eq, hord_eq1, hsteps⟩

structure BFSResult (s1 : State) (ord : Fin n → Fin n) : Prop where
  pres : PreservesInput s0 s1
  par_eq : ∀ v : Fin n, s1.arr aParent v.1 = ((parent T hT v).1 : ℤ)
  ord_bij : Function.Bijective ord
  ord_arr : ∀ i : Fin n, s1.arr aOrder i.1 = ((ord i).1 : ℤ)
  ord_topo : ∀ i j : Fin n, ord j ≠ r0 T hT → parent T hT (ord j) = ord i → i.1 < j.1

lemma verify_bfs (hIn : IsTreeInput T s0) :
    ∃ s1 ord steps, Exec stmtBFS s0 s1 steps ∧ BFSResult T hT s0 s1 ord ∧ steps ≤ 200 * n := by
  -- Setup 5 statements
  let st1 := s0.setArr aVisited 0 1
  let st2 := st1.setArr aParent 0 0
  let st3 := st2.setArr aOrder 0 0
  let st4 := st3.setVar rHead 0
  let st5 := st4.setVar rTail 1
  have he_setup : Exec (seqList [
      .write aVisited (.const 0) (.const 1),
      .write aParent (.const 0) (.const 0),
      .write aOrder (.const 0) (.const 0),
      .assign rHead (.const 0),
      .assign rTail (.const 1)
    ]) s0 st5 13 := by
    have h1 := Exec.write aVisited (.const 0) (.const 1) s0
    have h2 := Exec.write aParent (.const 0) (.const 0) st1
    have h3 := Exec.write aOrder (.const 0) (.const 0) st2
    have h4 := Exec.assign rHead (.const 0) st3
    have h5 := Exec.assign rTail (.const 1) st4
    simpa [seqList, st1, st2, st3, st4, st5, evalExpr, exprCost] using
      Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq h4 h5)))
  have hst5_pres : PreservesInput s0 st5 :=
    preservesInput_setVar (preservesInput_setVar
      (preservesInput_setArr (preservesInput_setArr (preservesInput_setArr
        (preservesInput_refl s0) (by decide) (by decide) _ _)
        (by decide) (by decide) _ _) (by decide) (by decide) _ _)
      (by decide) _) (by decide) _
  have hst5_inv : BFSInv T hT s0 st5 := {
    pres := hst5_pres
    head_nonneg := by simp [st5, st4, setVar_var]
    head_le_tail := by simp [st5, st4, setVar_var]
    tail_pos := by simp [st5, setVar_var]
    tail_le_n := by simp [st5, setVar_var]; have := pos_n T hT; omega
    ord_bounds := by
      intro i hi
      have hi0 : i = 0 := by simp [st5, setVar_var] at hi; omega
      subst hi0
      simp [st5, st4, st3, setVar_arr, setArr_arr, pos_n T hT]
    ord_inj := by
      intro i j hi hj _
      simp [st5, setVar_var] at hi hj; omega
    ord_zero := by simp [st5, st4, st3, setVar_arr, setArr_arr]
    par_zero := by simp [st5, st4, st3, st2, setVar_arr, setArr_arr]
    vis_bool := by
      intro v
      by_cases hv : v.1 = 0
      · right; simp [st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hv]
      · left; simp [st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hv,
          hIn.2.2.1 aVisited (by decide) (by decide) v.1]
    vis_iff := by
      intro v
      by_cases hv : v.1 = 0
      · have h1 : st5.arr aVisited v.1 = 1 := by
          simp [st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hv]
        have htl1 : (st5.var rTail).toNat = 1 := by simp [st5, setVar_var]
        have hord0 : st5.arr aOrder 0 = (v.1 : ℤ) := by
          simp [st5, st4, st3, setVar_arr, setArr_arr, hv]
        rw [h1, htl1]
        exact ⟨fun _ => ⟨0, by omega, hord0⟩, fun _ => rfl⟩
      · have h0 : st5.arr aVisited v.1 = 0 := by
          simp [st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hv,
            hIn.2.2.1 aVisited (by decide) (by decide) v.1]
        have htl1 : (st5.var rTail).toNat = 1 := by simp [st5, setVar_var]
        rw [h0, htl1]
        constructor
        · intro h; omega
        · rintro ⟨i, hi, heq⟩
          have hi0 : i = 0 := by omega
          subst hi0
          have hord0 : st5.arr aOrder 0 = 0 := by simp [st5, st4, st3, setVar_arr, setArr_arr]
          rw [hord0] at heq; omega
    par_ok := by intro i hi0 hi; simp [st5, setVar_var] at hi; omega
    popped_closed := by intro i hi; simp [st5, st4, setVar_var] at hi
  }
  -- Outer loop
  let Φ : State → ℕ := fun st => n - (st.var rHead).toNat
  let bud : State → ℕ := fun st => 50 * (n - (st.var rHead).toNat) + 40 * remDegBFS T hT st + 10
  have houter := exec_while_potential (.lt (.var rHead) (.var rTail)) bfsOuterBody (BFSInv T hT s0) Φ bud
    (by intro st _ _; simp only [bud, condCost, exprCost]; omega)
    (by
      intro st hst hcond
      have hlt : st.var rHead < st.var rTail := by simpa [evalExpr] using evalCond_lt_true.mp hcond
      set hd := (st.var rHead).toNat
      set tl := (st.var rTail).toNat
      have hhd_cast : (hd : ℤ) = st.var rHead := Int.toNat_of_nonneg hst.head_nonneg
      have htl_cast : (tl : ℤ) = st.var rTail := Int.toNat_of_nonneg (le_trans hst.head_nonneg hst.head_le_tail)
      have hhd_lt_tl : hd < tl := by omega
      have hhd_lt_n : hd < n := by have := hst.tail_le_n; omega
      set v := ordAt T hT st hd
      have hv_val : (v.1 : ℤ) = st.arr aOrder hd := ordAt_val T hT s0 hst hhd_lt_tl
      -- 4 assignments before inner loop
      let st1 := st.setVar rV (st.arr aOrder hd)
      let st2 := st1.setVar rHead ((hd + 1 : ℕ) : ℤ)
      let st3 := st2.setVar rP (s0.arr aOff v.1)
      let st4 := st3.setVar rEnd (s0.arr aOff (v.1 + 1))
      have ha1 : Exec (.assign rV (.read aOrder (.var rHead))) st st1 3 := by
        simpa [st1, evalExpr, exprCost, hd] using Exec.assign rV (.read aOrder (.var rHead)) st
      have ha2 : Exec (.assign rHead (.add (.var rHead) (.const 1))) st1 st2 4 := by
        have h1 : st1.var rHead = (hd : ℤ) := by simp [st1, setVar_var, hhd_cast]
        have h2 : (hd : ℤ) + 1 = ((hd + 1 : ℕ) : ℤ) := by omega
        have he := Exec.assign rHead (.add (.var rHead) (.const 1)) st1
        simp only [evalExpr, exprCost, h1, h2] at he
        exact he
      have ha3 : Exec (.assign rP (.read aOff (.var rV))) st2 st3 3 := by
        have h1 : st2.var rV = (v.1 : ℤ) := by simp [st2, st1, setVar_var, hv_val]
        have h2 : st2.arr aOff v.1 = s0.arr aOff v.1 := by
          simp [st2, st1, setVar_arr, hst.pres.2.1]
        simpa [st3, evalExpr, exprCost, h1, h2] using
          Exec.assign rP (.read aOff (.var rV)) st2
      have ha4 : Exec (.assign rEnd (.read aOff (.add (.var rV) (.const 1)))) st3 st4 5 := by
        have h1 : st3.var rV = (v.1 : ℤ) := by simp [st3, st2, st1, setVar_var, hv_val]
        have h2 : ((v.1 : ℤ) + 1).toNat = v.1 + 1 := by omega
        have h3 : st3.arr aOff (v.1 + 1) = s0.arr aOff (v.1 + 1) := by
          simp [st3, st2, st1, setVar_arr, hst.pres.2.1]
        simpa [st4, evalExpr, exprCost, h1, h2, h3] using
          Exec.assign rEnd (.read aOff (.add (.var rV) (.const 1))) st3
      have hst4_pres : PreservesInput s0 st4 :=
        preservesInput_setVar (preservesInput_setVar (preservesInput_setVar
          (preservesInput_setVar hst.pres (by decide) _) (by decide) _) (by decide) _) (by decide) _
      have hinv4 : BFSInnerInv T hT s0 v hd st4 := {
        pres := hst4_pres
        head_eq := by simp [st4, st3, st2, setVar_var]
        head_le_tail := by simp [st4, st3, st2, st1, setVar_var]; omega
        tail_le_n := by simp [st4, st3, st2, st1, setVar_var, hst.tail_le_n]
        v_eq := by simp [st4, st3, st2, st1, setVar_var, hv_val]
        p_lo := by simp [st4, st3, setVar_var]
        p_hi := by simp [st4, st3, setVar_var, hIn.2.2.2.2.2.1 v]
        end_eq := by simp [st4, setVar_var]
        ord_bounds := by simpa [st4, st3, st2, st1, setVar_var, setVar_arr] using hst.ord_bounds
        ord_inj := by simpa [st4, st3, st2, st1, setVar_var, setVar_arr] using hst.ord_inj
        ord_zero := hst.ord_zero
        ord_hd := hv_val.symm
        par_zero := hst.par_zero
        vis_bool := hst.vis_bool
        vis_iff := by simpa [st4, st3, st2, st1, setVar_var, setVar_arr] using hst.vis_iff
        par_ok := by simpa [st4, st3, st2, st1, setVar_var, setVar_arr, ordAt] using hst.par_ok
        prev_closed := by
          intro i hi u hu
          exact hst.popped_closed i hi u hu
        cur_seen := by
          have hp4 : (st4.var rP).toNat = offLo s0 v := by simp [st4, st3, setVar_var, offLo]
          rw [hp4, seenNbrs_lo]
          intro u hu; simp at hu
      }
      obtain ⟨st5', t_in, he_in, hinv5, hp_end, hord_eq5, ht_in⟩ :=
        bfs_inner_run T hT s0 hIn v hd st4 hinv4
      have hbody : Exec (seqList [
          .assign rV (.read aOrder (.var rHead)),
          .assign rHead (.add (.var rHead) (.const 1)),
          .assign rP (.read aOff (.var rV)),
          .assign rEnd (.read aOff (.add (.var rV) (.const 1))),
          stmtBFSInner
        ]) st st5' (3 + (4 + (3 + (5 + t_in)))) := by
        simpa [seqList] using Exec.seq ha1 (Exec.seq ha2 (Exec.seq ha3 (Exec.seq ha4 he_in)))
      have hst5'_inv : BFSInv T hT s0 st5' := {
        pres := hinv5.pres
        head_nonneg := by rw [hinv5.head_eq]; omega
        head_le_tail := hinv5.head_le_tail
        tail_pos := by have := hinv5.head_eq; have := hinv5.head_le_tail; omega
        tail_le_n := hinv5.tail_le_n
        ord_bounds := hinv5.ord_bounds
        ord_inj := hinv5.ord_inj
        ord_zero := hinv5.ord_zero
        par_zero := hinv5.par_zero
        vis_bool := hinv5.vis_bool
        vis_iff := hinv5.vis_iff
        par_ok := hinv5.par_ok
        popped_closed := by
          intro i hi u hu
          have hhd5 : (st5'.var rHead).toNat = hd + 1 := by rw [hinv5.head_eq]; simp
          rw [hhd5] at hi
          by_cases hilt : i < hd
          · exact hinv5.prev_closed i hilt u hu
          · have hie : i = hd := by omega
            subst hie
            have hord_hd5 : ordAt T hT st5' hd = v := by
              apply Fin.ext
              have hb := hinv5.ord_bounds hd (by have := hinv5.head_eq; have := hinv5.head_le_tail; omega)
              rw [ordAt, dif_pos hb]; simp [hinv5.ord_hd]
            rw [hord_hd5] at hu
            have hp5 : (st5'.var rP).toNat = offHi s0 v := by rw [hp_end]; rfl
            rw [← seenNbrs_hi T hT s0 hIn v, ← hp5] at hu
            exact hinv5.cur_seen u hu
      }
      -- Potential drop: unpopped st5' = (unpopped st).erase v, with v ∈ unpopped st
      have hunpop_eq : unpopped T hT st5' = (unpopped T hT st).erase v := by
        ext w
        simp only [unpopped, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range, Finset.mem_erase]
        have hhd5 : (st5'.var rHead).toNat = hd + 1 := by rw [hinv5.head_eq]; simp
        rw [hhd5]
        have hord_same : ∀ i < hd + 1, ordAt T hT st5' i = ordAt T hT st i := by
          intro i hi
          have heq : st5'.arr aOrder i = st.arr aOrder i := hord_eq5 i hi
          simp only [ordAt, heq]
        constructor
        · intro hnot
          refine ⟨?_, ?_⟩
          · rintro rfl
            exact hnot ⟨hd, Nat.lt_succ_self hd, hord_same hd (Nat.lt_succ_self hd)⟩
          · rintro ⟨i, hi, rfl⟩
            exact hnot ⟨i, Nat.lt_succ_of_lt hi, hord_same i (Nat.lt_succ_of_lt hi)⟩
        · rintro ⟨hne, hnot⟩ ⟨i, hi, heq⟩
          by_cases hilt : i < hd
          · rw [hord_same i hi] at heq
            exact hnot ⟨i, hilt, heq⟩
          · have hie : i = hd := by omega
            subst hie
            rw [hord_same hd hi] at heq
            exact hne heq.symm
      have hv_in_unpop : v ∈ unpopped T hT st := by
        simp only [unpopped, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_range]
        rintro ⟨i, hi, heq⟩
        have hie : i = hd := ordAt_injOn T hT s0 hst
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_trans hi hhd_lt_tl)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hhd_lt_tl)) heq
        omega
      have hrem_drop : remDegBFS T hT st = (T.neighborFinset v).card + remDegBFS T hT st5' := by
        unfold remDegBFS
        rw [hunpop_eq]
        exact (Finset.add_sum_erase _ _ hv_in_unpop).symm
      have ht_in_deg : t_in ≤ 40 * (T.neighborFinset v).card + 10 := by
        have hp4 : (st4.var rP).toNat = offLo s0 v := by simp [st4, st3, setVar_var, offLo]
        rw [hp4, offHi_sub_offLo_eq_deg T hT s0 hIn v] at ht_in
        exact ht_in
      have hhd5_nat : (st5'.var rHead).toNat = hd + 1 := by rw [hinv5.head_eq]; simp
      refine ⟨st5', _, hbody, hst5'_inv, ?_, ?_⟩
      · simp only [Φ, hhd5_nat]; omega
      · simp only [bud, hhd5_nat, condCost, exprCost]; omega)
    st5 hst5_inv
  obtain ⟨s1, t_out, he_out, hinv1, hfalse, ht_out⟩ := houter
  have he_full : Exec stmtBFS s0 s1 (13 + t_out) := by
    -- stmtBFS is seqList [w1, w2, w3, a1, a2, while]
    unfold stmtBFS
    -- regroup seqList
    have h1 := Exec.write aVisited (.const 0) (.const 1) s0
    have h2 := Exec.write aParent (.const 0) (.const 0) st1
    have h3 := Exec.write aOrder (.const 0) (.const 0) st2
    have h4 := Exec.assign rHead (.const 0) st3
    have h5 := Exec.assign rTail (.const 1) st4
    have he := Exec.seq h1 (Exec.seq h2 (Exec.seq h3 (Exec.seq h4 (Exec.seq h5 he_out))))
    have hcost : (3 + (3 + (3 + (2 + (2 + t_out))))) = 13 + t_out := by omega
    rw [← hcost]
    simpa [seqList, st1, st2, st3, st4, st5, evalExpr, exprCost] using he
  -- Deduce tail = n by connectivity of T!
  have hhd_eq_tl : s1.var rHead = s1.var rTail := by
    have hnot : ¬ s1.var rHead < s1.var rTail := by simpa [evalExpr] using evalCond_lt_false.mp hfalse
    have := hinv1.head_le_tail
    omega
  have hall_vis : ∀ v : Fin n, s1.arr aVisited v.1 = 1 := by
    intro v
    obtain ⟨w⟩ := hT.1 (r0 T hT) v
    have hwalk : ∀ {a b : Fin n} (p : T.Walk a b),
        s1.arr aVisited a.1 = 1 → s1.arr aVisited b.1 = 1 := by
      intro a b p
      induction p with
      | nil => intro h; exact h
      | @cons x y z hxy _ ih =>
        intro hx
        apply ih
        obtain ⟨i, hi, heq⟩ := (hinv1.vis_iff x).mp hx
        have hi_hd : i < (s1.var rHead).toNat := by rw [hhd_eq_tl]; exact hi
        have hord_x : ordAt T hT s1 i = x := by
          apply Fin.ext
          have hb := hinv1.ord_bounds i hi
          rw [ordAt, dif_pos hb]; simp [heq]
        exact hinv1.popped_closed i hi_hd y (by rw [hord_x, SimpleGraph.mem_neighborFinset]; exact hxy)
    have hr0_vis : s1.arr aVisited (r0 T hT).1 = 1 :=
      (hinv1.vis_iff (r0 T hT)).mpr ⟨0, by have := hinv1.tail_pos; omega, hinv1.ord_zero⟩
    exact hwalk w hr0_vis
  have htl_eq_n : (s1.var rTail).toNat = n := by
    have himg : (Finset.range (s1.var rTail).toNat).image (ordAt T hT s1) = Finset.univ := by
      ext v
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
      obtain ⟨i, hi, heq⟩ := (hinv1.vis_iff v).mp (hall_vis v)
      refine ⟨i, hi, ?_⟩
      apply Fin.ext
      have hb := hinv1.ord_bounds i hi
      rw [ordAt, dif_pos hb]; simp [heq]
    have hcard := congr_arg Finset.card himg
    rw [Finset.card_image_of_injOn (ordAt_injOn T hT s0 hinv1), Finset.card_range,
        Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  let ord : Fin n → Fin n := fun i => ordAt T hT s1 i.1
  have hord_arr : ∀ i : Fin n, s1.arr aOrder i.1 = ((ord i).1 : ℤ) := fun i =>
    (ordAt_val T hT s0 hinv1 (by rw [htl_eq_n]; exact i.2)).symm
  have hord_inj : Function.Injective ord := by
    intro i j heq
    apply Fin.ext
    exact ordAt_injOn T hT s0 hinv1
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by rw [htl_eq_n]; exact i.2)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by rw [htl_eq_n]; exact j.2))) heq
  have hord_bij : Function.Bijective ord := Finite.injective_iff_bijective.mp hord_inj
  have hres : BFSResult T hT s0 s1 ord := {
    pres := hinv1.pres
    par_eq := by
      intro v
      by_cases hv : v = r0 T hT
      · subst hv; rw [parent_r0]; exact hinv1.par_zero
      · obtain ⟨i, rfl⟩ := hord_bij.2 v
        have hi0 : 0 < i.1 := by
          by_contra h0
          have hi_eq : i.1 = 0 := by omega
          have h1 := hord_arr i; rw [hi_eq, hinv1.ord_zero] at h1
          exact hv (Fin.ext (by simp [r0]; omega))
        exact (hinv1.par_ok i.1 hi0 (by rw [htl_eq_n]; exact i.2)).2.1
    ord_bij := hord_bij
    ord_arr := hord_arr
    ord_topo := by
      intro i j hj0 hpar
      have hj_pos : 0 < j.1 := by
        by_contra h0
        have hj_eq : j.1 = 0 := by omega
        have h1 := hord_arr j; rw [hj_eq, hinv1.ord_zero] at h1
        exact hj0 (Fin.ext (by simp [r0]; omega))
      obtain ⟨_, _, k, hkj, hkeq⟩ := hinv1.par_ok j.1 hj_pos (by rw [htl_eq_n]; exact j.2)
      change s1.arr aOrder k = ((parent T hT (ord j)).1 : ℤ) at hkeq
      rw [hpar, ← hord_arr i] at hkeq
      have hki : k = i.1 := hinv1.ord_inj k i.1 (by rw [htl_eq_n]; omega) (by rw [htl_eq_n]; exact i.2) hkeq
      omega
  }
  have hsteps_le : 13 + t_out ≤ 200 * n := by
    have hrem5 : remDegBFS T hT st5 = 2 * (n - 1) := by
      have hunp : unpopped T hT st5 = Finset.univ := by
        simp [unpopped, st5, st4, setVar_var]
      unfold remDegBFS
      rw [hunp, sum_card_neighborFinset T hT]
    have hhd5 : (st5.var rHead).toNat = 0 := by simp [st5, st4, setVar_var]
    simp only [bud, hhd5, hrem5] at ht_out
    have := pos_n T hT
    omega
  exact ⟨s1, ord, 13 + t_out, he_full, hres, hsteps_le⟩

end VerifyBFS

/-! Section 4B: Verification of Phase 2 (Bottom-Up DP) -/

section VerifyDP

variable {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
variable (s0 s1 : State) (ord : Fin n → Fin n)

def validChosenAt (s : State) (v : Fin n) : Prop :=
  ∃ c : Fin n, s.arr aChosen v.1 = (c.1 : ℤ) ∧
    c ∈ children T hT v ∧ isFree T hT c = true ∧
    ∀ c' ∈ children T hT v, isFree T hT c' = true → weight T hT c ≤ weight T hT c'

structure DPOuterInv (s : State) : Prop where
  pres : PreservesInput s0 s
  par_eq : s.arr aParent = s1.arr aParent
  ord_eq : s.arr aOrder = s1.arr aOrder
  i_nonneg : 0 ≤ s.var rI
  i_le_n : s.var rI ≤ (n : ℤ)
  done : ∀ j : Fin n, (s.var rI).toNat ≤ j.1 →
    let v := ord j
    s.arr aIsFree v.1 = (if isFree T hT v = true then 1 else 0) ∧
    s.arr aWeight v.1 = (weight T hT v : ℤ) ∧
    (isFree T hT v = false → validChosenAt T hT s v)

structure DPInnerInv (i_idx : Fin n) (s : State) : Prop where
  pres : PreservesInput s0 s
  par_eq : s.arr aParent = s1.arr aParent
  ord_eq : s.arr aOrder = s1.arr aOrder
  i_eq : s.var rI = (i_idx.1 : ℤ)
  v_eq : s.var rV = ((ord i_idx).1 : ℤ)
  p_lo : s0.arr aOff (ord i_idx).1 ≤ s.var rP
  p_hi : s.var rP ≤ s0.arr aOff ((ord i_idx).1 + 1)
  end_eq : s.var rEnd = s0.arr aOff ((ord i_idx).1 + 1)
  done_after : ∀ j : Fin n, i_idx.1 + 1 ≤ j.1 →
    let w := ord j
    s.arr aIsFree w.1 = (if isFree T hT w = true then 1 else 0) ∧
    s.arr aWeight w.1 = (weight T hT w : ℤ) ∧
    (isFree T hT w = false → validChosenAt T hT s w)
  hasFree_bool : s.var rHasFree = 0 ∨ s.var rHasFree = 1
  hasFree_zero_iff : s.var rHasFree = 0 ↔
    ∀ u ∈ (seenNbrs T hT s0 (ord i_idx) (s.var rP).toNat).filter (· ≠ parent T hT (ord i_idx)),
      isFree T hT u = false
  sumW_eq : s.var rSumW =
    (1 + ∑ u ∈ (seenNbrs T hT s0 (ord i_idx) (s.var rP).toNat).filter
      (fun u => u ≠ parent T hT (ord i_idx) ∧ isFree T hT u = false),
      weight T hT u : ℕ)
  best_ok : s.var rHasFree = 1 →
    ∃ c : Fin n, s.var rBestC = (c.1 : ℤ) ∧ s.var rBestW = (weight T hT c : ℤ) ∧
      c ∈ (seenNbrs T hT s0 (ord i_idx) (s.var rP).toNat).filter (· ≠ parent T hT (ord i_idx)) ∧
      isFree T hT c = true ∧
      ∀ u ∈ (seenNbrs T hT s0 (ord i_idx) (s.var rP).toNat).filter (· ≠ parent T hT (ord i_idx)),
        isFree T hT u = true → weight T hT c ≤ weight T hT u

lemma dp_inner_run (hIn : IsTreeInput T s0) (hBFS : BFSResult T hT s0 s1 ord) (i_idx : Fin n) (s : State) (hinv : DPInnerInv T hT s0 s1 ord i_idx s) :
    ∃ s' steps, Exec stmtDPInner s s' steps ∧
      DPInnerInv T hT s0 s1 ord i_idx s' ∧
      s'.var rP = s0.arr aOff ((ord i_idx).1 + 1) ∧
      s'.arr aIsFree = s.arr aIsFree ∧
      s'.arr aWeight = s.arr aWeight ∧
      s'.arr aChosen = s.arr aChosen ∧
      steps ≤ 45 * (offHi s0 (ord i_idx) - (s.var rP).toNat) + 10 := by
  let v := ord i_idx
  let P : State → Prop := fun st =>
    DPInnerInv T hT s0 s1 ord i_idx st ∧
    st.arr aIsFree = s.arr aIsFree ∧ st.arr aWeight = s.arr aWeight ∧ st.arr aChosen = s.arr aChosen
  let Φ : State → ℕ := fun st => offHi s0 v - (st.var rP).toNat
  let bud : State → ℕ := fun st => 45 * (offHi s0 v - (st.var rP).toNat) + 10
  have hrun := exec_while_potential (.lt (.var rP) (.var rEnd)) dpInnerBody P Φ bud
    (by intro st _ _; simp only [bud, condCost, exprCost]; omega)
    (by
      intro st ⟨hst, hfree_eq, hwt_eq, hch_eq⟩ hcond
      have hplt : st.var rP < st.var rEnd := by simpa [evalExpr] using evalCond_lt_true.mp hcond
      rw [hst.end_eq] at hplt
      have hp_nonneg : 0 ≤ st.var rP := le_trans (offLo_nonneg T s0 hIn v) hst.p_lo
      set p := (st.var rP).toNat
      have hp_cast : (p : ℤ) = st.var rP := Int.toNat_of_nonneg hp_nonneg
      have hp_lo : offLo s0 v ≤ p := Int.toNat_le_toNat hst.p_lo
      have hp_hi : p < offHi s0 v := by
        have h1 : (offHi s0 v : ℤ) = s0.arr aOff (v.1 + 1) := offHi_cast T s0 hIn v
        dsimp only [v] at h1 ⊢
        omega
      let u := nbrAt T hT s0 p
      have hu_val : (u.1 : ℤ) = s0.arr aNbr p := nbrAt_val T hT s0 hIn hp_lo hp_hi
      have hu_adj : T.Adj v u := nbrAt_adj T hT s0 hIn hp_lo hp_hi
      have hu_not_seen : u ∉ seenNbrs T hT s0 v p := nbrAt_not_mem_seenNbrs T hT s0 hIn hp_lo hp_hi
      let st1 := st.setVar rU (st.arr aNbr p)
      have he1 : Exec (.assign rU (.read aNbr (.var rP))) st st1 3 := by
        simpa [st1, evalExpr, exprCost, p] using Exec.assign rU (.read aNbr (.var rP)) st
      have hst1_u : st1.var rU = (u.1 : ℤ) := by
        rw [setVar_var, if_pos rfl, hst.pres.2.2, ← hu_val]
      have hst1_par : st1.arr aParent v.1 = ((parent T hT v).1 : ℤ) := by
        rw [setVar_arr, hst.par_eq, hBFS.par_eq v]
      have hst1_v : st1.var rV = (v.1 : ℤ) := by simp [st1, setVar_var, hst.v_eq, v]
      -- Check if u == parent v
      by_cases hup : u = parent T hT v
      · -- u = parent v: outer ite takes false branch (.skip)
        have hcf : evalCond st1 (.not (.eq (.var rU) (.read aParent (.var rV)))) = false := by
          simp [evalCond, evalExpr, hst1_u, hst1_v, hst1_par, hup]
        let st2 := st1.setVar rP ((p + 1 : ℕ) : ℤ)
        have he_p : Exec (.assign rP (.add (.var rP) (.const 1))) st1 st2 4 := by
          have hrp : st1.var rP = (p : ℤ) := by simp [st1, setVar_var, hp_cast]
          have hsum : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rP (.add (.var rP) (.const 1)) st1
          simp only [evalExpr, exprCost, hrp, hsum] at he
          exact he
        have he_body : Exec dpInnerBody st st2 _ := Exec.seq he1 (Exec.seq (Exec.iteFalse hcf (Exec.skip st1)) he_p)
        have hfilt_eq :
            (seenNbrs T hT s0 v (p + 1)).filter (· ≠ parent T hT v) =
            (seenNbrs T hT s0 v p).filter (· ≠ parent T hT v) := by
          rw [seenNbrs_succ T hT s0 hp_lo, Finset.filter_insert, if_neg (not_not.mpr hup)]
        have hfilt_eq2 :
            (seenNbrs T hT s0 v (p + 1)).filter (fun w => w ≠ parent T hT v ∧ isFree T hT w = false) =
            (seenNbrs T hT s0 v p).filter (fun w => w ≠ parent T hT v ∧ isFree T hT w = false) := by
          rw [seenNbrs_succ T hT s0 hp_lo, Finset.filter_insert, if_neg (fun h => h.1 hup)]
        have hp2 : (st2.var rP).toNat = p + 1 := by simp [st2, setVar_var]
        have hinv2 : DPInnerInv T hT s0 s1 ord i_idx st2 := {
          pres := preservesInput_setVar (preservesInput_setVar hst.pres (by decide) _) (by decide) _
          par_eq := hst.par_eq
          ord_eq := hst.ord_eq
          i_eq := by simp [st2, st1, setVar_var, hst.i_eq]
          v_eq := by simp [st2, st1, setVar_var, hst.v_eq]
          p_lo := by simp [st2, setVar_var]; have := offLo_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_lo; omega
          p_hi := by simp [st2, setVar_var]; have := offHi_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_hi; omega
          end_eq := by simp [st2, st1, setVar_var, hst.end_eq]
          done_after := hst.done_after
          hasFree_bool := by simpa [st2, st1, setVar_var] using hst.hasFree_bool
          hasFree_zero_iff := by
            rw [hp2, hfilt_eq]; simpa [st2, st1, setVar_var] using hst.hasFree_zero_iff
          sumW_eq := by
            rw [hp2, hfilt_eq2]; simpa [st2, st1, setVar_var] using hst.sumW_eq
          best_ok := by
            rw [hp2, hfilt_eq]; simpa [st2, st1, setVar_var] using hst.best_ok
        }
        refine ⟨st2, _, he_body, ⟨hinv2, hfree_eq, hwt_eq, hch_eq⟩, ?_, ?_⟩
        · simp only [Φ, hp2]; omega
        · simp only [bud, hp2, condCost, exprCost]; omega
      · -- u ≠ parent v: so u ∈ children v, hence u = ord j with j > i_idx!
        have hu_ch : u ∈ children T hT v := (mem_children_iff_adj T hT).mpr ⟨hu_adj, hup⟩
        have hu_mem := (mem_children_iff T hT).mp hu_ch
        obtain ⟨j_u, hj_u⟩ := hBFS.ord_bij.2 u
        have hlt_j : i_idx.1 < j_u.1 := hBFS.ord_topo i_idx j_u (hj_u.symm ▸ hu_mem.1) (hj_u.symm ▸ hu_mem.2)
        have hdone_u := hst.done_after j_u (Nat.succ_le_of_lt hlt_j)
        rw [hj_u] at hdone_u
        have hct1 : evalCond st1 (.not (.eq (.var rU) (.read aParent (.var rV)))) = true := by
          have hne : (u.1 : ℤ) ≠ ((parent T hT v).1 : ℤ) := fun h => hup (Fin.ext (by omega))
          simp [evalCond, evalExpr, hst1_u, hst1_v, hst1_par, hne]
        have hfilt_ins :
            (seenNbrs T hT s0 v (p + 1)).filter (· ≠ parent T hT v) =
            insert u ((seenNbrs T hT s0 v p).filter (· ≠ parent T hT v)) := by
          rw [seenNbrs_succ T hT s0 hp_lo, Finset.filter_insert, if_pos hup]
        have hu_not_filt : u ∉ (seenNbrs T hT s0 v p).filter (· ≠ parent T hT v) := by
          intro h; exact hu_not_seen (Finset.mem_filter.mp h).1
        -- Branch on isFree u
        by_cases huf : isFree T hT u = true
        · -- u is Free!
          have hct2 : evalCond st1 (.eq (.read aIsFree (.var rU)) (.const 1)) = true := by
            simp [evalCond, evalExpr, st1, setVar_arr, hst1_u, hdone_u.1, huf]
          have hfilt_eq2 :
              (seenNbrs T hT s0 v (p + 1)).filter (fun w => w ≠ parent T hT v ∧ isFree T hT w = false) =
              (seenNbrs T hT s0 v p).filter (fun w => w ≠ parent T hT v ∧ isFree T hT w = false) := by
            rw [seenNbrs_succ T hT s0 hp_lo, Finset.filter_insert, if_neg (by dsimp only [u] at huf; simp [huf])]
          rcases hst.hasFree_bool with hhf0 | hhf1
          · -- First free child!
            have hct3 : evalCond st1 (.eq (.var rHasFree) (.const 0)) = true := by
              simp [evalCond, evalExpr, st1, setVar_var, hhf0]
            let st2 := st1.setVar rHasFree 1
            let st3 := st2.setVar rBestW (weight T hT u : ℤ)
            let st4 := st3.setVar rBestC (u.1 : ℤ)
            let st5 := st4.setVar rP ((p + 1 : ℕ) : ℤ)
            have ha1 : Exec (.assign rHasFree (.const 1)) st1 st2 2 := by
              simpa [st2, evalExpr, exprCost] using Exec.assign rHasFree (.const 1) st1
            have ha2 : Exec (.assign rBestW (.read aWeight (.var rU))) st2 st3 3 := by
              have h1 : st2.var rU = (u.1 : ℤ) := by simp [st2, setVar_var, hst1_u]
              have h2 : st2.arr aWeight u.1 = (weight T hT u : ℤ) := by
                simp [st2, st1, setVar_arr, hdone_u.2.1]
              simpa [st3, evalExpr, exprCost, h1, h2] using
                Exec.assign rBestW (.read aWeight (.var rU)) st2
            have ha3 : Exec (.assign rBestC (.var rU)) st3 st4 2 := by
              have h1 : st3.var rU = (u.1 : ℤ) := by simp [st3, st2, setVar_var, hst1_u]
              simpa [st4, evalExpr, exprCost, h1] using Exec.assign rBestC (.var rU) st3
            have ha4 : Exec (.assign rP (.add (.var rP) (.const 1))) st4 st5 4 := by
              have h1 : st4.var rP = (p : ℤ) := by simp [st4, st3, st2, st1, setVar_var, hp_cast]
              have h2 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
              have he := Exec.assign rP (.add (.var rP) (.const 1)) st4
              simp only [evalExpr, exprCost, h1, h2] at he
              exact he
            have he_body : Exec dpInnerBody st st5 _ := Exec.seq he1 (Exec.seq
              (Exec.iteTrue hct1 (Exec.iteTrue hct2 (Exec.iteTrue hct3
                (Exec.seq ha1 (Exec.seq ha2 ha3))))) ha4)
            have hp5 : (st5.var rP).toNat = p + 1 := by simp [st5, setVar_var]
            have hall_prev_false := hst.hasFree_zero_iff.mp hhf0
            have hinv5 : DPInnerInv T hT s0 s1 ord i_idx st5 := {
              pres := preservesInput_setVar (preservesInput_setVar (preservesInput_setVar
                (preservesInput_setVar (preservesInput_setVar hst.pres (by decide) _)
                  (by decide) _) (by decide) _) (by decide) _) (by decide) _
              par_eq := hst.par_eq
              ord_eq := hst.ord_eq
              i_eq := by simp [st5, st4, st3, st2, st1, setVar_var, hst.i_eq]
              v_eq := by simp [st5, st4, st3, st2, st1, setVar_var, hst.v_eq]
              p_lo := by simp [st5, setVar_var]; have := offLo_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_lo; omega
              p_hi := by simp [st5, setVar_var]; have := offHi_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_hi; omega
              end_eq := by simp [st5, st4, st3, st2, st1, setVar_var, hst.end_eq]
              done_after := hst.done_after
              hasFree_bool := by right; simp [st5, st4, st3, st2, setVar_var]
              hasFree_zero_iff := by
                rw [hp5, hfilt_ins]
                have h1 : st5.var rHasFree = 1 := by simp [st5, st4, st3, st2, setVar_var]
                rw [h1]
                constructor
                · intro h; omega
                · intro hall
                  have := hall u (Finset.mem_insert_self _ _)
                  simp [huf] at this
              sumW_eq := by
                rw [hp5, hfilt_eq2]
                simpa [st5, st4, st3, st2, st1, setVar_var] using hst.sumW_eq
              best_ok := by
                intro _
                rw [hp5, hfilt_ins]
                refine ⟨u, by simp [st5, st4, setVar_var], by simp [st5, st4, st3, setVar_var],
                  Finset.mem_insert_self _ _, huf, fun w hw hwf => ?_⟩
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · exact le_rfl
                · have := hall_prev_false w hw'; simp [hwf] at this
            }
            refine ⟨st5, _, he_body, ⟨hinv5, hfree_eq, hwt_eq, hch_eq⟩, ?_, ?_⟩
            · simp only [Φ, hp5]; omega
            · simp only [bud, hp5, condCost, exprCost]; omega
          · -- Already had a free child: compare weight u < rBestW
            obtain ⟨c0, hc0_c, hc0_w, hc0_mem, hc0_free, hc0_min⟩ := hst.best_ok hhf1
            have hcf3 : evalCond st1 (.eq (.var rHasFree) (.const 0)) = false := by
              simp [evalCond, evalExpr, st1, setVar_var, hhf1]
            by_cases hlt_w : weight T hT u < weight T hT c0
            · have hct4 : evalCond st1 (.lt (.read aWeight (.var rU)) (.var rBestW)) = true := by
                have h1 : st1.var rBestW = (weight T hT c0 : ℤ) := by simp [st1, setVar_var, hc0_w]
                simp [evalCond, evalExpr, st1, setVar_arr, hst1_u, hdone_u.2.1, h1, hlt_w]
              let st2 := st1.setVar rBestW (weight T hT u : ℤ)
              let st3 := st2.setVar rBestC (u.1 : ℤ)
              let st4 := st3.setVar rP ((p + 1 : ℕ) : ℤ)
              have ha1 : Exec (.assign rBestW (.read aWeight (.var rU))) st1 st2 3 := by
                have h1 : st1.arr aWeight u.1 = (weight T hT u : ℤ) := by
                  simp [st1, setVar_arr, hdone_u.2.1]
                simpa [st2, evalExpr, exprCost, hst1_u, h1] using
                  Exec.assign rBestW (.read aWeight (.var rU)) st1
              have ha2 : Exec (.assign rBestC (.var rU)) st2 st3 2 := by
                have h1 : st2.var rU = (u.1 : ℤ) := by simp [st2, setVar_var, hst1_u]
                simpa [st3, evalExpr, exprCost, h1] using Exec.assign rBestC (.var rU) st2
              have ha3 : Exec (.assign rP (.add (.var rP) (.const 1))) st3 st4 4 := by
                have h1 : st3.var rP = (p : ℤ) := by simp [st3, st2, st1, setVar_var, hp_cast]
                have h2 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
                have he := Exec.assign rP (.add (.var rP) (.const 1)) st3
                simp only [evalExpr, exprCost, h1, h2] at he
                exact he
              have he_body : Exec dpInnerBody st st4 _ := Exec.seq he1 (Exec.seq
                (Exec.iteTrue hct1 (Exec.iteTrue hct2 (Exec.iteFalse hcf3
                  (Exec.iteTrue hct4 (Exec.seq ha1 ha2))))) ha3)
              have hp4 : (st4.var rP).toNat = p + 1 := by simp [st4, setVar_var]
              have hinv4 : DPInnerInv T hT s0 s1 ord i_idx st4 := {
                pres := preservesInput_setVar (preservesInput_setVar (preservesInput_setVar
                  (preservesInput_setVar hst.pres (by decide) _) (by decide) _) (by decide) _) (by decide) _
                par_eq := hst.par_eq
                ord_eq := hst.ord_eq
                i_eq := by simp [st4, st3, st2, st1, setVar_var, hst.i_eq]
                v_eq := by simp [st4, st3, st2, st1, setVar_var, hst.v_eq]
                p_lo := by simp [st4, setVar_var]; have := offLo_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_lo; omega
                p_hi := by simp [st4, setVar_var]; have := offHi_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_hi; omega
                end_eq := by simp [st4, st3, st2, st1, setVar_var, hst.end_eq]
                done_after := hst.done_after
                hasFree_bool := by right; simp [st4, st3, st2, st1, setVar_var, hhf1]
                hasFree_zero_iff := by
                  rw [hp4, hfilt_ins]
                  have h1 : st4.var rHasFree = 1 := by simp [st4, st3, st2, st1, setVar_var, hhf1]
                  rw [h1]
                  constructor
                  · intro h; omega
                  · intro hall; have := hall u (Finset.mem_insert_self _ _); simp [huf] at this
                sumW_eq := by
                  rw [hp4, hfilt_eq2]; simpa [st4, st3, st2, st1, setVar_var] using hst.sumW_eq
                best_ok := by
                  intro _
                  rw [hp4, hfilt_ins]
                  refine ⟨u, by simp [st4, st3, setVar_var], by simp [st4, st3, st2, setVar_var],
                    Finset.mem_insert_self _ _, huf, fun w hw hwf => ?_⟩
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · exact le_rfl
                  · exact le_trans (Nat.le_of_lt hlt_w) (hc0_min w hw' hwf)
              }
              refine ⟨st4, _, he_body, ⟨hinv4, hfree_eq, hwt_eq, hch_eq⟩, ?_, ?_⟩
              · simp only [Φ, hp4]; omega
              · simp only [bud, hp4, condCost, exprCost]; omega
            · have hcf4 : evalCond st1 (.lt (.read aWeight (.var rU)) (.var rBestW)) = false := by
                have h1 : st1.var rBestW = (weight T hT c0 : ℤ) := by simp [st1, setVar_var, hc0_w]
                simp [evalCond, evalExpr, st1, setVar_arr, hst1_u, hdone_u.2.1, h1, hlt_w]
              let st2 := st1.setVar rP ((p + 1 : ℕ) : ℤ)
              have ha1 : Exec (.assign rP (.add (.var rP) (.const 1))) st1 st2 4 := by
                have h1 : st1.var rP = (p : ℤ) := by simp [st1, setVar_var, hp_cast]
                have h2 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
                have he := Exec.assign rP (.add (.var rP) (.const 1)) st1
                simp only [evalExpr, exprCost, h1, h2] at he
                exact he
              have he_body : Exec dpInnerBody st st2 _ := Exec.seq he1 (Exec.seq
                (Exec.iteTrue hct1 (Exec.iteTrue hct2 (Exec.iteFalse hcf3
                  (Exec.iteFalse hcf4 (Exec.skip st1))))) ha1)
              have hp2 : (st2.var rP).toNat = p + 1 := by simp [st2, setVar_var]
              have hinv2 : DPInnerInv T hT s0 s1 ord i_idx st2 := {
                pres := preservesInput_setVar (preservesInput_setVar hst.pres (by decide) _) (by decide) _
                par_eq := hst.par_eq
                ord_eq := hst.ord_eq
                i_eq := by simp [st2, st1, setVar_var, hst.i_eq]
                v_eq := by simp [st2, st1, setVar_var, hst.v_eq]
                p_lo := by simp [st2, setVar_var]; have := offLo_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_lo; omega
                p_hi := by simp [st2, setVar_var]; have := offHi_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_hi; omega
                end_eq := by simp [st2, st1, setVar_var, hst.end_eq]
                done_after := hst.done_after
                hasFree_bool := by right; simp [st2, st1, setVar_var, hhf1]
                hasFree_zero_iff := by
                  rw [hp2, hfilt_ins]
                  have h1 : st2.var rHasFree = 1 := by simp [st2, st1, setVar_var, hhf1]
                  rw [h1]
                  constructor
                  · intro h; omega
                  · intro hall; have := hall u (Finset.mem_insert_self _ _); simp [huf] at this
                sumW_eq := by
                  rw [hp2, hfilt_eq2]; simpa [st2, st1, setVar_var] using hst.sumW_eq
                best_ok := by
                  intro _
                  rw [hp2, hfilt_ins]
                  refine ⟨c0, by simp [st2, st1, setVar_var, hc0_c], by simp [st2, st1, setVar_var, hc0_w],
                    Finset.mem_insert_of_mem hc0_mem, hc0_free, fun w hw hwf => ?_⟩
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · omega
                  · exact hc0_min w hw' hwf
              }
              refine ⟨st2, _, he_body, ⟨hinv2, hfree_eq, hwt_eq, hch_eq⟩, ?_, ?_⟩
              · simp only [Φ, hp2]; omega
              · simp only [bud, hp2, condCost, exprCost]; omega
        · -- u is Forced!
          have huf_f : isFree T hT u = false := Bool.eq_false_iff.mpr huf
          have hcf2 : evalCond st1 (.eq (.read aIsFree (.var rU)) (.const 1)) = false := by
            simp [evalCond, evalExpr, st1, setVar_arr, hst1_u, hdone_u.1, huf_f]
          let st2 := st1.setVar rSumW (st1.var rSumW + (weight T hT u : ℤ))
          let st3 := st2.setVar rP ((p + 1 : ℕ) : ℤ)
          have ha1 : Exec (.assign rSumW (.add (.var rSumW) (.read aWeight (.var rU)))) st1 st2 5 := by
            have h1 : st1.arr aWeight u.1 = (weight T hT u : ℤ) := by
              simp [st1, setVar_arr, hdone_u.2.1]
            simpa [st2, evalExpr, exprCost, hst1_u, h1] using
              Exec.assign rSumW (.add (.var rSumW) (.read aWeight (.var rU))) st1
          have ha2 : Exec (.assign rP (.add (.var rP) (.const 1))) st2 st3 4 := by
            have h1 : st2.var rP = (p : ℤ) := by simp [st2, st1, setVar_var, hp_cast]
            have h2 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
            have he := Exec.assign rP (.add (.var rP) (.const 1)) st2
            simp only [evalExpr, exprCost, h1, h2] at he
            exact he
          have he_body : Exec dpInnerBody st st3 _ := Exec.seq he1 (Exec.seq
            (Exec.iteTrue hct1 (Exec.iteFalse hcf2 ha1)) ha2)
          have hp3 : (st3.var rP).toNat = p + 1 := by simp [st3, setVar_var]
          have hfilt_ins2 :
              (seenNbrs T hT s0 v (p + 1)).filter (fun w => w ≠ parent T hT v ∧ isFree T hT w = false) =
              insert u ((seenNbrs T hT s0 v p).filter (fun w => w ≠ parent T hT v ∧ isFree T hT w = false)) := by
            rw [seenNbrs_succ T hT s0 hp_lo, Finset.filter_insert, if_pos ⟨hup, huf_f⟩]
          have hu_not_filt2 : u ∉ (seenNbrs T hT s0 v p).filter
              (fun w => w ≠ parent T hT v ∧ isFree T hT w = false) := by
            intro h; exact hu_not_seen (Finset.mem_filter.mp h).1
          have hinv3 : DPInnerInv T hT s0 s1 ord i_idx st3 := {
            pres := preservesInput_setVar (preservesInput_setVar
              (preservesInput_setVar hst.pres (by decide) _) (by decide) _) (by decide) _
            par_eq := hst.par_eq
            ord_eq := hst.ord_eq
            i_eq := by simp [st3, st2, st1, setVar_var, hst.i_eq]
            v_eq := by simp [st3, st2, st1, setVar_var, hst.v_eq]
            p_lo := by simp [st3, setVar_var]; have := offLo_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_lo; omega
            p_hi := by simp [st3, setVar_var]; have := offHi_cast T s0 hIn (ord i_idx); dsimp only [v] at hp_hi; omega
            end_eq := by simp [st3, st2, st1, setVar_var, hst.end_eq]
            done_after := hst.done_after
            hasFree_bool := by simpa [st3, st2, st1, setVar_var] using hst.hasFree_bool
            hasFree_zero_iff := by
              rw [hp3, hfilt_ins]
              have h1 : st3.var rHasFree = st.var rHasFree := by simp [st3, st2, st1, setVar_var]
              rw [h1, hst.hasFree_zero_iff]
              simp [huf_f, v, p]
            sumW_eq := by
              rw [hp3, hfilt_ins2, Finset.sum_insert hu_not_filt2]
              have h1 : st3.var rSumW = st.var rSumW + (weight T hT u : ℤ) := by
                simp [st3, st2, st1, setVar_var]
              rw [h1, hst.sumW_eq]
              push_cast
              ring
            best_ok := by
              intro h1
              have h1' : st.var rHasFree = 1 := by simpa [st3, st2, st1, setVar_var] using h1
              obtain ⟨c0, hc0_c, hc0_w, hc0_mem, hc0_free, hc0_min⟩ := hst.best_ok h1'
              rw [hp3, hfilt_ins]
              refine ⟨c0, by simp [st3, st2, st1, setVar_var, hc0_c],
                by simp [st3, st2, st1, setVar_var, hc0_w],
                Finset.mem_insert_of_mem hc0_mem, hc0_free, fun w hw hwf => ?_⟩
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · simp [huf_f] at hwf
              · exact hc0_min w hw' hwf
          }
          refine ⟨st3, _, he_body, ⟨hinv3, hfree_eq, hwt_eq, hch_eq⟩, ?_, ?_⟩
          · simp only [Φ, hp3]; omega
          · simp only [bud, hp3, condCost, exprCost]; omega)
    s ⟨hinv, rfl, rfl, rfl⟩
  obtain ⟨s', steps, hexec, ⟨hinv', hfree', hwt', hch'⟩, hfalse, hsteps⟩ := hrun
  have hp_eq : s'.var rP = s0.arr aOff (v.1 + 1) := by
    have hnot : ¬ s'.var rP < s'.var rEnd := by simpa [evalExpr] using evalCond_lt_false.mp hfalse
    rw [hinv'.end_eq] at hnot
    have := hinv'.p_hi
    dsimp only [v] at *
    omega
  exact ⟨s', steps, hexec, hinv', hp_eq, hfree', hwt', hch', hsteps⟩

structure DPResult (s2 : State) (chosen : Fin n → Fin n) : Prop where
  pres : PreservesInput s0 s2
  par_eq : ∀ v : Fin n, s2.arr aParent v.1 = ((parent T hT v).1 : ℤ)
  free_eq : ∀ v : Fin n, s2.arr aIsFree v.1 = (if isFree T hT v = true then 1 else 0)
  weight_eq : ∀ v : Fin n, s2.arr aWeight v.1 = (weight T hT v : ℤ)
  valid_chosen : ValidChosen T hT chosen
  chosen_arr : ∀ v : Fin n, isFree T hT v = false → s2.arr aChosen v.1 = ((chosen v).1 : ℤ)

def remDegDP (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k), (T.neighborFinset (ord j)).card

lemma verify_dp (hIn : IsTreeInput T s0) (hBFS : BFSResult T hT s0 s1 ord) :
    ∃ s2 chosen steps, Exec stmtDP s1 s2 steps ∧ DPResult T hT s0 s2 chosen ∧ steps ≤ 200 * n := by
  let st0 := s1.setVar rI (n : ℤ)
  have he_init : Exec (.assign rI (.var rN)) s1 st0 2 := by
    have hn : s1.var rN = (n : ℤ) := by rw [hBFS.pres.1, hIn.1]
    simpa [st0, evalExpr, exprCost, hn] using Exec.assign rI (.var rN) s1
  have hinit_inv : DPOuterInv T hT s0 s1 ord st0 := {
    pres := preservesInput_setVar hBFS.pres (by decide) _
    par_eq := rfl
    ord_eq := rfl
    i_nonneg := by simp [st0, setVar_var]
    i_le_n := by simp [st0, setVar_var]
    done := by
      intro j hj
      simp [st0, setVar_var] at hj
      exact absurd hj (not_le_of_gt j.2)
  }
  let Φ : State → ℕ := fun st => (st.var rI).toNat
  let bud : State → ℕ := fun st => 60 * (st.var rI).toNat + 45 * remDegDP T ord (st.var rI).toNat + 10
  have houter := exec_while_potential (.lt (.const 0) (.var rI)) dpOuterBody (DPOuterInv T hT s0 s1 ord) Φ bud
    (by intro st _ _; simp only [bud, condCost, exprCost]; omega)
    (by
      intro st hst hcond
      have hpos : 0 < st.var rI := by simpa [evalExpr] using evalCond_lt_true.mp hcond
      set k := (st.var rI).toNat
      have hk_cast : (k : ℤ) = st.var rI := Int.toNat_of_nonneg hst.i_nonneg
      have hk_pos : 0 < k := by omega
      have hk_le : k ≤ n := by have := hst.i_le_n; omega
      let i_idx : Fin n := ⟨k - 1, by omega⟩
      let v := ord i_idx
      have hv_ord : st.arr aOrder i_idx.1 = (v.1 : ℤ) := by
        rw [hst.ord_eq, hBFS.ord_arr i_idx]
      -- 8 setup assignments before inner loop
      let s_a1 := st.setVar rI (i_idx.1 : ℤ)
      let s_a2 := s_a1.setVar rV (v.1 : ℤ)
      let s_a3 := s_a2.setVar rHasFree 0
      let s_a4 := s_a3.setVar rSumW 1
      let s_a5 := s_a4.setVar rBestW 0
      let s_a6 := s_a5.setVar rBestC 0
      let s_a7 := s_a6.setVar rP (s0.arr aOff v.1)
      let s_a8 := s_a7.setVar rEnd (s0.arr aOff (v.1 + 1))
      have he_a1 : Exec (.assign rI (.sub (.var rI) (.const 1))) st s_a1 4 := by
        have hsub : st.var rI - 1 = (i_idx.1 : ℤ) := by simp [i_idx]; omega
        simpa [s_a1, evalExpr, exprCost, hsub] using Exec.assign rI (.sub (.var rI) (.const 1)) st
      have he_a2 : Exec (.assign rV (.read aOrder (.var rI))) s_a1 s_a2 3 := by
        have h1 : s_a1.var rI = (i_idx.1 : ℤ) := by simp [s_a1, setVar_var]
        have h2 : s_a1.arr aOrder i_idx.1 = (v.1 : ℤ) := by simp [s_a1, setVar_arr, hv_ord]
        simpa [s_a2, evalExpr, exprCost, h1, h2] using Exec.assign rV (.read aOrder (.var rI)) s_a1
      have he_a3 : Exec (.assign rHasFree (.const 0)) s_a2 s_a3 2 := by
        simpa [s_a3, evalExpr, exprCost] using Exec.assign rHasFree (.const 0) s_a2
      have he_a4 : Exec (.assign rSumW (.const 1)) s_a3 s_a4 2 := by
        simpa [s_a4, evalExpr, exprCost] using Exec.assign rSumW (.const 1) s_a3
      have he_a5 : Exec (.assign rBestW (.const 0)) s_a4 s_a5 2 := by
        simpa [s_a5, evalExpr, exprCost] using Exec.assign rBestW (.const 0) s_a4
      have he_a6 : Exec (.assign rBestC (.const 0)) s_a5 s_a6 2 := by
        simpa [s_a6, evalExpr, exprCost] using Exec.assign rBestC (.const 0) s_a5
      have he_a7 : Exec (.assign rP (.read aOff (.var rV))) s_a6 s_a7 3 := by
        have h1 : s_a6.var rV = (v.1 : ℤ) := by simp [s_a6, s_a5, s_a4, s_a3, s_a2, setVar_var]
        have h2 : s_a6.arr aOff v.1 = s0.arr aOff v.1 := by
          simp [s_a6, s_a5, s_a4, s_a3, s_a2, s_a1, setVar_arr, hst.pres.2.1]
        simpa [s_a7, evalExpr, exprCost, h1, h2] using Exec.assign rP (.read aOff (.var rV)) s_a6
      have he_a8 : Exec (.assign rEnd (.read aOff (.add (.var rV) (.const 1)))) s_a7 s_a8 5 := by
        have h1 : s_a7.var rV = (v.1 : ℤ) := by simp [s_a7, s_a6, s_a5, s_a4, s_a3, s_a2, setVar_var]
        have h2 : ((v.1 : ℤ) + 1).toNat = v.1 + 1 := by omega
        have h3 : s_a7.arr aOff (v.1 + 1) = s0.arr aOff (v.1 + 1) := by
          simp [s_a7, s_a6, s_a5, s_a4, s_a3, s_a2, s_a1, setVar_arr, hst.pres.2.1]
        simpa [s_a8, evalExpr, exprCost, h1, h2, h3] using
          Exec.assign rEnd (.read aOff (.add (.var rV) (.const 1))) s_a7
      have hpres8 : PreservesInput s0 s_a8 :=
        preservesInput_setVar (preservesInput_setVar (preservesInput_setVar (preservesInput_setVar
          (preservesInput_setVar (preservesInput_setVar (preservesInput_setVar
            (preservesInput_setVar hst.pres (by decide) _) (by decide) _) (by decide) _)
            (by decide) _) (by decide) _) (by decide) _) (by decide) _) (by decide) _
      have hp8 : (s_a8.var rP).toNat = offLo s0 v := by simp [s_a8, s_a7, setVar_var, offLo]
      have hinv8 : DPInnerInv T hT s0 s1 ord i_idx s_a8 := {
        pres := hpres8
        par_eq := hst.par_eq
        ord_eq := hst.ord_eq
        i_eq := by simp [s_a8, s_a7, s_a6, s_a5, s_a4, s_a3, s_a2, s_a1, setVar_var]
        v_eq := by simp [s_a8, s_a7, s_a6, s_a5, s_a4, s_a3, s_a2, setVar_var, v]
        p_lo := by simp [s_a8, s_a7, setVar_var, v]
        p_hi := by simp [s_a8, s_a7, setVar_var, v, hIn.2.2.2.2.2.1 (ord i_idx)]
        end_eq := by simp [s_a8, setVar_var, v]
        done_after := by
          intro j hj
          have hjk : k ≤ j.1 := by simp [i_idx] at hj; omega
          exact hst.done j hjk
        hasFree_bool := by left; simp [s_a8, s_a7, s_a6, s_a5, s_a4, s_a3, setVar_var]
        hasFree_zero_iff := by rw [hp8, seenNbrs_lo]; simp [s_a8, s_a7, s_a6, s_a5, s_a4, s_a3, setVar_var]
        sumW_eq := by rw [hp8, seenNbrs_lo]; simp [s_a8, s_a7, s_a6, s_a5, s_a4, setVar_var]
        best_ok := by intro h; simp [s_a8, s_a7, s_a6, s_a5, s_a4, s_a3, setVar_var] at h
      }
      obtain ⟨s_mid, t_in, he_in, hinv_mid, hp_mid, hfree_mid, hwt_mid, hch_mid, ht_in⟩ :=
        dp_inner_run T hT s0 s1 ord hIn hBFS i_idx s_a8 hinv8
      have hfilt_hi :
          (seenNbrs T hT s0 v (s_mid.var rP).toNat).filter (· ≠ parent T hT v) = children T hT v := by
        have hp_nat : (s_mid.var rP).toNat = offHi s0 v := by rw [hp_mid]; rfl
        rw [hp_nat, seenNbrs_hi T hT s0 hIn v]
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, mem_children_iff_adj]
      have ht_in_deg : t_in ≤ 45 * (T.neighborFinset v).card + 10 := by
        rw [hp8, offHi_sub_offLo_eq_deg T hT s0 hIn v] at ht_in
        exact ht_in
      -- RemDegDP drop
      have hrem_drop : remDegDP T ord k = (T.neighborFinset v).card + remDegDP T ord (k - 1) := by
        unfold remDegDP
        have hfilt : (Finset.univ.filter (fun j : Fin n => j.1 < k)) =
            insert i_idx (Finset.univ.filter (fun j : Fin n => j.1 < k - 1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i_idx]
          omega
        have hnot : i_idx ∉ Finset.univ.filter (fun j : Fin n => j.1 < k - 1) := by
          simp [i_idx]
        rw [hfilt, Finset.sum_insert hnot]
      -- Post-inner branch on rHasFree == 0
      rcases hinv_mid.hasFree_bool with hhf0 | hhf1
      · -- v is Free!
        have hv_free : isFree T hT v = true := by
          rw [isFree_true_iff, ← hfilt_hi]
          exact hinv_mid.hasFree_zero_iff.mp hhf0
        have hsum_eq : s_mid.var rSumW = (weight T hT v : ℤ) := by
          rw [hinv_mid.sumW_eq, weight_free_eq T hT hv_free]
          congr 1
          have hfilt2 :
              (seenNbrs T hT s0 v (s_mid.var rP).toNat).filter
                (fun u => u ≠ parent T hT v ∧ isFree T hT u = false) = children T hT v := by
            ext u
            have hp_nat : (s_mid.var rP).toNat = offHi s0 v := by rw [hp_mid]; rfl
            rw [hp_nat, seenNbrs_hi T hT s0 hIn v]
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, mem_children_iff_adj]
            exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (isFree_true_iff T hT v).mp hv_free u ((mem_children_iff_adj T hT).mpr h)⟩⟩
          rw [hfilt2]
        have hct : evalCond s_mid (.eq (.var rHasFree) (.const 0)) = true := by
          simp [evalCond, evalExpr, hhf0]
        let s_f1 := s_mid.setArr aIsFree v.1 1
        let s_f2 := s_f1.setArr aWeight v.1 (weight T hT v : ℤ)
        have hw1 : Exec (.write aIsFree (.var rV) (.const 1)) s_mid s_f1 3 := by
          simpa [s_f1, evalExpr, exprCost, hinv_mid.v_eq] using
            Exec.write aIsFree (.var rV) (.const 1) s_mid
        have hw2 : Exec (.write aWeight (.var rV) (.var rSumW)) s_f1 s_f2 3 := by
          have h1 : s_f1.var rV = (v.1 : ℤ) := by simp [s_f1, setArr_var, hinv_mid.v_eq, v]
          have h2 : s_f1.var rSumW = (weight T hT v : ℤ) := by simp [s_f1, setArr_var, hsum_eq]
          simpa [s_f2, evalExpr, exprCost, h1, h2] using
            Exec.write aWeight (.var rV) (.var rSumW) s_f1
        have he_body : Exec dpOuterBody st s_f2 _ := Exec.seq he_a1 (Exec.seq he_a2 (Exec.seq he_a3 (Exec.seq he_a4
          (Exec.seq he_a5 (Exec.seq he_a6 (Exec.seq he_a7 (Exec.seq he_a8
            (Exec.seq he_in (Exec.iteTrue hct (Exec.seq hw1 hw2))))))))))
        have hinv_out : DPOuterInv T hT s0 s1 ord s_f2 := {
          pres := preservesInput_setArr (preservesInput_setArr hinv_mid.pres (by decide) (by decide) _ _)
            (by decide) (by decide) _ _
          par_eq := by
            funext x; simp [s_f2, s_f1, setArr_arr, hinv_mid.par_eq]
          ord_eq := by
            funext x; simp [s_f2, s_f1, setArr_arr, hinv_mid.ord_eq]
          i_nonneg := by simp [s_f2, s_f1, setArr_var, hinv_mid.i_eq]
          i_le_n := by simp [s_f2, s_f1, setArr_var, hinv_mid.i_eq, i_idx]; omega
          done := by
            intro j hj
            have hi_eq : (s_f2.var rI).toNat = i_idx.1 := by
              simp [s_f2, s_f1, setArr_var, hinv_mid.i_eq]
            rw [hi_eq] at hj
            by_cases hji : j = i_idx
            · subst hji
              change (s_f2.arr aIsFree v.1 = if isFree T hT v = true then 1 else 0) ∧
                s_f2.arr aWeight v.1 = (weight T hT v : ℤ) ∧
                (isFree T hT v = false → validChosenAt T hT s_f2 v)
              refine ⟨?_, ?_, fun hf => by simp [hv_free] at hf⟩
              · simp [s_f2, s_f1, setArr_arr, hv_free]
              · simp [s_f2, setArr_arr]
            · have hne_v : (ord j).1 ≠ v.1 := fun h => hji (hBFS.ord_bij.1 (Fin.ext h))
              have hgt : i_idx.1 + 1 ≤ j.1 := by
                have hne_val : j.1 ≠ i_idx.1 := fun h => hji (Fin.ext h)
                omega
              obtain ⟨h1, h2, h3⟩ := hinv_mid.done_after j hgt
              refine ⟨?_, ?_, fun hf => ?_⟩
              · simp [s_f2, s_f1, setArr_arr, hne_v, h1]
              · simp [s_f2, s_f1, setArr_arr, hne_v, h2]
              · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := h3 hf
                exact ⟨c, by simp [s_f2, s_f1, setArr_arr, hc1], hc2, hc3, hc4⟩
        }
        have hi_nat : (s_f2.var rI).toNat = k - 1 := by
          simp [s_f2, s_f1, setArr_var, hinv_mid.i_eq, i_idx]
        refine ⟨s_f2, _, he_body, hinv_out, ?_, ?_⟩
        · simp only [Φ, hi_nat]; omega
        · have hbst : bud st = 60 * k + 45 * remDegDP T ord k + 10 := rfl
          rw [hbst]; simp only [bud, hi_nat, condCost, exprCost]; omega
      · -- v is Forced!
        obtain ⟨c0, hc0_c, hc0_w, hc0_mem, hc0_free, hc0_min⟩ := hinv_mid.best_ok hhf1
        rw [hfilt_hi] at hc0_mem hc0_min
        have hv_forced : isFree T hT v = false :=
          (isFree_false_iff T hT v).mpr ⟨c0, hc0_mem, hc0_free⟩
        have hwt_v : weight T hT v = weight T hT c0 :=
          weight_forced_eq_of_min T hT hv_forced hc0_mem hc0_free hc0_min
        have hcf : evalCond s_mid (.eq (.var rHasFree) (.const 0)) = false := by
          simp [evalCond, evalExpr, hhf1]
        let s_f1 := s_mid.setArr aIsFree v.1 0
        let s_f2 := s_f1.setArr aWeight v.1 (weight T hT v : ℤ)
        let s_f3 := s_f2.setArr aChosen v.1 (c0.1 : ℤ)
        have hw1 : Exec (.write aIsFree (.var rV) (.const 0)) s_mid s_f1 3 := by
          simpa [s_f1, evalExpr, exprCost, hinv_mid.v_eq] using
            Exec.write aIsFree (.var rV) (.const 0) s_mid
        have hw2 : Exec (.write aWeight (.var rV) (.var rBestW)) s_f1 s_f2 3 := by
          have h1 : s_f1.var rV = (v.1 : ℤ) := by simp [s_f1, setArr_var, hinv_mid.v_eq, v]
          have h2 : s_f1.var rBestW = (weight T hT v : ℤ) := by
            simp [s_f1, setArr_var, hc0_w, hwt_v]
          simpa [s_f2, evalExpr, exprCost, h1, h2] using
            Exec.write aWeight (.var rV) (.var rBestW) s_f1
        have hw3 : Exec (.write aChosen (.var rV) (.var rBestC)) s_f2 s_f3 3 := by
          have h1 : s_f2.var rV = (v.1 : ℤ) := by simp [s_f2, s_f1, setArr_var, hinv_mid.v_eq, v]
          have h2 : s_f2.var rBestC = (c0.1 : ℤ) := by simp [s_f2, s_f1, setArr_var, hc0_c]
          simpa [s_f3, evalExpr, exprCost, h1, h2] using
            Exec.write aChosen (.var rV) (.var rBestC) s_f2
        have he_body : Exec dpOuterBody st s_f3 _ := Exec.seq he_a1 (Exec.seq he_a2 (Exec.seq he_a3 (Exec.seq he_a4
          (Exec.seq he_a5 (Exec.seq he_a6 (Exec.seq he_a7 (Exec.seq he_a8
            (Exec.seq he_in (Exec.iteFalse hcf (Exec.seq hw1 (Exec.seq hw2 hw3)))))))))))
        have hinv_out : DPOuterInv T hT s0 s1 ord s_f3 := {
          pres := preservesInput_setArr (preservesInput_setArr (preservesInput_setArr hinv_mid.pres
            (by decide) (by decide) _ _) (by decide) (by decide) _ _) (by decide) (by decide) _ _
          par_eq := by funext x; simp [s_f3, s_f2, s_f1, setArr_arr, hinv_mid.par_eq]
          ord_eq := by funext x; simp [s_f3, s_f2, s_f1, setArr_arr, hinv_mid.ord_eq]
          i_nonneg := by simp [s_f3, s_f2, s_f1, setArr_var, hinv_mid.i_eq]
          i_le_n := by simp [s_f3, s_f2, s_f1, setArr_var, hinv_mid.i_eq, i_idx]; omega
          done := by
            intro j hj
            have hi_eq : (s_f3.var rI).toNat = i_idx.1 := by
              simp [s_f3, s_f2, s_f1, setArr_var, hinv_mid.i_eq]
            rw [hi_eq] at hj
            by_cases hji : j = i_idx
            · subst hji
              change (s_f3.arr aIsFree v.1 = if isFree T hT v = true then 1 else 0) ∧
                s_f3.arr aWeight v.1 = (weight T hT v : ℤ) ∧
                (isFree T hT v = false → validChosenAt T hT s_f3 v)
              refine ⟨?_, ?_, fun _ => ?_⟩
              · simp [s_f3, s_f2, s_f1, setArr_arr, hv_forced]
              · simp [s_f3, s_f2, setArr_arr]
              · exact ⟨c0, by simp [s_f3, setArr_arr], hc0_mem, hc0_free, hc0_min⟩
            · have hne_v : (ord j).1 ≠ v.1 := fun h => hji (hBFS.ord_bij.1 (Fin.ext h))
              have hgt : i_idx.1 + 1 ≤ j.1 := by
                have hne_val : j.1 ≠ i_idx.1 := fun h => hji (Fin.ext h)
                omega
              obtain ⟨h1, h2, h3⟩ := hinv_mid.done_after j hgt
              refine ⟨?_, ?_, fun hf => ?_⟩
              · simp [s_f3, s_f2, s_f1, setArr_arr, hne_v, h1]
              · simp [s_f3, s_f2, s_f1, setArr_arr, hne_v, h2]
              · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := h3 hf
                exact ⟨c, by simp [s_f3, s_f2, s_f1, setArr_arr, hne_v, hc1], hc2, hc3, hc4⟩
        }
        have hi_nat : (s_f3.var rI).toNat = k - 1 := by
          simp [s_f3, s_f2, s_f1, setArr_var, hinv_mid.i_eq, i_idx]
        refine ⟨s_f3, _, he_body, hinv_out, ?_, ?_⟩
        · simp only [Φ, hi_nat]; omega
        · have hbst : bud st = 60 * k + 45 * remDegDP T ord k + 10 := rfl
          rw [hbst]; simp only [bud, hi_nat, condCost, exprCost]; omega)
    st0 hinit_inv
  obtain ⟨s2, t_out, he_out, hinv2, hfalse, ht_out⟩ := houter
  have hi0 : (s2.var rI).toNat = 0 := by
    have hnot : ¬ 0 < s2.var rI := by simpa [evalExpr] using evalCond_lt_false.mp hfalse
    have := hinv2.i_nonneg
    omega
  have hall_done : ∀ v : Fin n,
      s2.arr aIsFree v.1 = (if isFree T hT v = true then 1 else 0) ∧
      s2.arr aWeight v.1 = (weight T hT v : ℤ) ∧
      (isFree T hT v = false → validChosenAt T hT s2 v) := by
    intro v
    obtain ⟨j, rfl⟩ := hBFS.ord_bij.2 v
    exact hinv2.done j (by omega)
  let chosen : Fin n → Fin n := fun v =>
    if h : isFree T hT v = false then Classical.choose ((hall_done v).2.2 h) else r0 T hT
  have hvalid : ValidChosen T hT chosen := {
    mem_children := fun v hv => by
      simp only [chosen, dif_pos hv]
      exact (Classical.choose_spec ((hall_done v).2.2 hv)).2.1
    is_free := fun v hv => by
      simp only [chosen, dif_pos hv]
      exact (Classical.choose_spec ((hall_done v).2.2 hv)).2.2.1
    is_min := fun v hv => by
      simp only [chosen, dif_pos hv]
      exact (Classical.choose_spec ((hall_done v).2.2 hv)).2.2.2
  }
  have hchosen_arr : ∀ v : Fin n, isFree T hT v = false → s2.arr aChosen v.1 = ((chosen v).1 : ℤ) := by
    intro v hv
    simp only [chosen, dif_pos hv]
    exact (Classical.choose_spec ((hall_done v).2.2 hv)).1
  have hres : DPResult T hT s0 s2 chosen := {
    pres := hinv2.pres
    par_eq := fun v => by rw [hinv2.par_eq, hBFS.par_eq v]
    free_eq := fun v => (hall_done v).1
    weight_eq := fun v => (hall_done v).2.1
    valid_chosen := hvalid
    chosen_arr := hchosen_arr
  }
  have hsteps : 2 + t_out ≤ 200 * n := by
    have hrem : remDegDP T ord n = 2 * (n - 1) := by
      unfold remDegDP
      have hfilt : (Finset.univ.filter (fun j : Fin n => j.1 < n)) = Finset.univ := by
        ext j; simp [j.2]
      rw [hfilt]
      have hsum : ∑ j : Fin n, (T.neighborFinset (ord j)).card =
          ∑ v : Fin n, (T.neighborFinset v).card :=
        Fintype.sum_bijective ord hBFS.ord_bij _ _ (fun _ => rfl)
      rw [hsum, sum_card_neighborFinset T hT]
    have hi_st0 : (st0.var rI).toNat = n := by simp [st0, setVar_var]
    simp only [bud, hi_st0, hrem] at ht_out
    have := pos_n T hT
    omega
  exact ⟨s2, chosen, 2 + t_out, Exec.seq he_init he_out, hres, hsteps⟩

end VerifyDP

/-! Section 4C: Verification of Phase 3 (Stack Drain and Sparse Basis Emission) -/

section VerifyDrain

variable {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
variable (s0 s2 : State) (chosen : Fin n → Fin n)

def stkVAt (s : State) (t : ℕ) : Fin n :=
  if h : 0 ≤ s.arr aStkV t ∧ (s.arr aStkV t).toNat < n then ⟨(s.arr aStkV t).toNat, h.2⟩
  else r0 T hT

def DrainFrame (s_ref s : State) : Prop :=
  PreservesInput s0 s ∧
  s.arr aParent = s2.arr aParent ∧
  s.arr aIsFree = s2.arr aIsFree ∧
  s.arr aWeight = s2.arr aWeight ∧
  s.arr aChosen = s2.arr aChosen ∧
  s.arr aOutOff = s_ref.arr aOutOff ∧
  (∀ r, r < 14 → r ≠ rOutPtr → s.var r = s_ref.var r)

lemma drainFrame_refl (s : State)
    (hp : PreservesInput s0 s) (hpar : s.arr aParent = s2.arr aParent)
    (hf : s.arr aIsFree = s2.arr aIsFree) (hw : s.arr aWeight = s2.arr aWeight)
    (hc : s.arr aChosen = s2.arr aChosen) :
    DrainFrame s0 s2 s s :=
  ⟨hp, hpar, hf, hw, hc, rfl, fun _ _ _ => rfl⟩

lemma drainFrame_setVar {s_ref s : State} (h : DrainFrame s0 s2 s_ref s) {r : ℕ}
    (hr : r = rOutPtr ∨ 14 ≤ r) (v : ℤ) :
    DrainFrame s0 s2 s_ref (s.setVar r v) := by
  have hr0 : r ≠ 0 := by rcases hr with rfl | h1 <;> [decide; omega]
  refine ⟨preservesInput_setVar h.1 hr0 v, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, fun r' hr1 hr2 => ?_⟩
  have hne : r' ≠ r := by rcases hr with rfl | h1 <;> [exact hr2; omega]
  rw [setVar_var, if_neg hne]
  exact h.2.2.2.2.2.2 r' hr1 hr2

lemma drainFrame_setArr {s_ref s : State} (h : DrainFrame s0 s2 s_ref s) {a : ℕ}
    (ha : a = aOutVert ∨ a = aOutVal ∨ a = aStkV ∨ a = aStkS) (i : ℕ) (v : ℤ) :
    DrainFrame s0 s2 s_ref (s.setArr a i v) := by
  have h0 : a ≠ 0 := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  have h1 : a ≠ 1 := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  have h6 : aParent ≠ a := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  have h8 : aIsFree ≠ a := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  have h9 : aWeight ≠ a := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  have h10 : aChosen ≠ a := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  have h2 : aOutOff ≠ a := by rcases ha with rfl | rfl | rfl | rfl <;> decide
  refine ⟨preservesInput_setArr h.1 h0 h1 i v, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2⟩
  · funext j; rw [setArr_arr, if_neg (fun h' => h6 h'.1)]; exact congr_fun h.2.1 j
  · funext j; rw [setArr_arr, if_neg (fun h' => h8 h'.1)]; exact congr_fun h.2.2.1 j
  · funext j; rw [setArr_arr, if_neg (fun h' => h9 h'.1)]; exact congr_fun h.2.2.2.1 j
  · funext j; rw [setArr_arr, if_neg (fun h' => h10 h'.1)]; exact congr_fun h.2.2.2.2.1 j
  · funext j; rw [setArr_arr, if_neg (fun h' => h2 h'.1)]; exact congr_fun h.2.2.2.2.2.1 j

lemma chosen_injOn_children (hDP : DPResult T hT s0 s2 chosen) {x : Fin n} (hx : isFree T hT x = true) :
    Set.InjOn chosen (children T hT x : Set (Fin n)) := by
  intro c1 hc1 c2 hc2 heq
  have hf1 := (isFree_true_iff T hT x).mp hx c1 hc1
  have hf2 := (isFree_true_iff T hT x).mp hx c2 hc2
  have hm1 := (mem_children_iff T hT).mp (hDP.valid_chosen.mem_children c1 hf1)
  have hm2 := (mem_children_iff T hT).mp (hDP.valid_chosen.mem_children c2 hf2)
  rw [← hm1.2, ← hm2.2, heq]

def sliceVec (s : State) (lo hi : ℕ) (z : Fin n) : ℚ :=
  ∑ p ∈ Finset.Ico lo hi, if s.arr aOutVert p = (z.1 : ℤ) then (s.arr aOutVal p : ℚ) else 0

structure DrainInv (s_ref : State) (outLo : ℕ) (target : Fin n → ℚ) (s : State) : Prop where
  frame : DrainFrame s0 s2 s_ref s
  sp_nonneg : 0 ≤ s.var rSp
  ptr_nonneg : 0 ≤ s.var rOutPtr
  lo_le_ptr : outLo ≤ (s.var rOutPtr).toNat
  prev_out : ∀ p, p < outLo → s.arr aOutVert p = s_ref.arr aOutVert p ∧ s.arr aOutVal p = s_ref.arr aOutVal p
  out_valid : ∀ p, outLo ≤ p → p < (s.var rOutPtr).toNat →
    0 ≤ s.arr aOutVert p ∧ (s.arr aOutVert p).toNat < n ∧ s.arr aOutVal p ≠ 0
  out_inj : ∀ p q, outLo ≤ p → p < (s.var rOutPtr).toNat →
    outLo ≤ q → q < (s.var rOutPtr).toNat → s.arr aOutVert p = s.arr aOutVert q → p = q
  stk_valid : ∀ t, t < (s.var rSp).toNat →
    0 ≤ s.arr aStkV t ∧ (s.arr aStkV t).toNat < n ∧
    isFree T hT (stkVAt T hT s t) = true ∧ (s.arr aStkS t = 1 ∨ s.arr aStkS t = -1)
  stk_disj : ∀ t1 t2, t1 < (s.var rSp).toNat → t2 < (s.var rSp).toNat → t1 ≠ t2 →
    Disjoint (dSupp T hT chosen (stkVAt T hT s t1)) (dSupp T hT chosen (stkVAt T hT s t2))
  out_stk_disj : ∀ t, t < (s.var rSp).toNat → ∀ p, outLo ≤ p → p < (s.var rOutPtr).toNat →
    ∀ z ∈ dSupp T hT chosen (stkVAt T hT s t), s.arr aOutVert p ≠ (z.1 : ℤ)
  conserve : ∀ z : Fin n,
    sliceVec s outLo (s.var rOutPtr).toNat z +
      ∑ t ∈ Finset.range (s.var rSp).toNat, (s.arr aStkS t : ℚ) * dVec T hT chosen (stkVAt T hT s t) z =
    target z

lemma stkVAt_val {s : State} {t : ℕ} (hb : 0 ≤ s.arr aStkV t ∧ (s.arr aStkV t).toNat < n) :
    ((stkVAt T hT s t).1 : ℤ) = s.arr aStkV t := by
  simp only [stkVAt, dif_pos hb]
  exact Int.toNat_of_nonneg hb.1

structure DrainInnerInv (s_ref : State) (x : Fin n) (sgn : ℤ) (sp0 : ℕ) (s_base : State) (s : State) : Prop where
  frame : DrainFrame s0 s2 s_ref s
  x_eq : s.var rX = (x.1 : ℤ)
  sgn_eq : s.var rSgn = sgn
  q_lo : s0.arr aOff x.1 ≤ s.var rQ
  q_hi : s.var rQ ≤ s0.arr aOff (x.1 + 1)
  qend_eq : s.var rQEnd = s0.arr aOff (x.1 + 1)
  ptr_eq : s.var rOutPtr = s_base.var rOutPtr
  outVert_eq : s.arr aOutVert = s_base.arr aOutVert
  outVal_eq : s.arr aOutVal = s_base.arr aOutVal
  sp_nonneg : 0 ≤ s.var rSp
  sp0_le_sp : sp0 ≤ (s.var rSp).toNat
  stk_below : ∀ t, t < sp0 → s.arr aStkV t = s_base.arr aStkV t ∧ s.arr aStkS t = s_base.arr aStkS t
  stk_above_bounds : ∀ t, sp0 ≤ t → t < (s.var rSp).toNat →
    0 ≤ s.arr aStkV t ∧ (s.arr aStkV t).toNat < n ∧ s.arr aStkS t = -sgn
  stk_above_inj : Set.InjOn (stkVAt T hT s) (Finset.Ico sp0 (s.var rSp).toNat : Set ℕ)
  stk_above_img :
    (Finset.Ico sp0 (s.var rSp).toNat).image (stkVAt T hT s) =
      ((seenNbrs T hT s0 x (s.var rQ).toNat).filter (· ≠ parent T hT x)).image chosen

lemma drain_inner_run (hIn : IsTreeInput T s0) (hDP : DPResult T hT s0 s2 chosen) (s_ref : State) (x : Fin n) (hx : isFree T hT x = true) (sgn : ℤ)
    (sp0 : ℕ) (s_base s : State) (hinv : DrainInnerInv T hT s0 s2 chosen s_ref x sgn sp0 s_base s) :
    ∃ s' steps, Exec stmtDrainInner s s' steps ∧
      DrainInnerInv T hT s0 s2 chosen s_ref x sgn sp0 s_base s' ∧
      s'.var rQ = s0.arr aOff (x.1 + 1) ∧
      steps ≤ 40 * (offHi s0 x - (s.var rQ).toNat) + 10 := by
  let Φ : State → ℕ := fun st => offHi s0 x - (st.var rQ).toNat
  let bud : State → ℕ := fun st => 40 * (offHi s0 x - (st.var rQ).toNat) + 10
  have hrun := exec_while_potential (.lt (.var rQ) (.var rQEnd)) drainInnerBody (DrainInnerInv T hT s0 s2 chosen s_ref x sgn sp0 s_base) Φ bud
    (by intro st _ _; simp only [bud, condCost, exprCost]; omega)
    (by
      intro st hst hcond
      have hqlt : st.var rQ < st.var rQEnd := by simpa [evalExpr] using evalCond_lt_true.mp hcond
      rw [hst.qend_eq] at hqlt
      have hq_nonneg : 0 ≤ st.var rQ := le_trans (offLo_nonneg T s0 hIn x) hst.q_lo
      set q := (st.var rQ).toNat
      have hq_cast : (q : ℤ) = st.var rQ := Int.toNat_of_nonneg hq_nonneg
      have hq_lo : offLo s0 x ≤ q := Int.toNat_le_toNat hst.q_lo
      have hq_hi : q < offHi s0 x := by have := offHi_cast T s0 hIn x; omega
      let y := nbrAt T hT s0 q
      have hy_val : (y.1 : ℤ) = s0.arr aNbr q := nbrAt_val T hT s0 hIn hq_lo hq_hi
      have hy_adj : T.Adj x y := nbrAt_adj T hT s0 hIn hq_lo hq_hi
      have hy_not_seen : y ∉ seenNbrs T hT s0 x q := nbrAt_not_mem_seenNbrs T hT s0 hIn hq_lo hq_hi
      let st1 := st.setVar rY (st.arr aNbr q)
      have he1 : Exec (.assign rY (.read aNbr (.var rQ))) st st1 3 := by
        simpa [st1, evalExpr, exprCost, q] using Exec.assign rY (.read aNbr (.var rQ)) st
      have hst1_y : st1.var rY = (y.1 : ℤ) := by
        rw [setVar_var, if_pos rfl, hst.frame.1.2.2, ← hy_val]
      have hst1_x : st1.var rX = (x.1 : ℤ) := by simp [st1, setVar_var, hst.x_eq]
      have hst1_par : st1.arr aParent x.1 = ((parent T hT x).1 : ℤ) := by
        rw [setVar_arr, hst.frame.2.1, hDP.par_eq x]
      by_cases hyp : y = parent T hT x
      · have hcf : evalCond st1 (.not (.eq (.var rY) (.read aParent (.var rX)))) = false := by
          simp [evalCond, evalExpr, hst1_y, hst1_x, hst1_par, hyp]
        let st2 := st1.setVar rQ ((q + 1 : ℕ) : ℤ)
        have he_q : Exec (.assign rQ (.add (.var rQ) (.const 1))) st1 st2 4 := by
          have h1 : st1.var rQ = (q : ℤ) := by simp [st1, setVar_var, hq_cast]
          have h2 : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rQ (.add (.var rQ) (.const 1)) st1
          simp only [evalExpr, exprCost, h1, h2] at he
          exact he
        have he_body : Exec drainInnerBody st st2 _ := Exec.seq he1 (Exec.seq (Exec.iteFalse hcf (Exec.skip st1)) he_q)
        have hq2 : (st2.var rQ).toNat = q + 1 := by simp [st2, setVar_var]
        have hfilt_eq :
            (seenNbrs T hT s0 x (q + 1)).filter (· ≠ parent T hT x) =
            (seenNbrs T hT s0 x q).filter (· ≠ parent T hT x) := by
          rw [seenNbrs_succ T hT s0 hq_lo, Finset.filter_insert, if_neg (not_not.mpr hyp)]
        have hstk_eq : stkVAt T hT st2 = stkVAt T hT st := by funext t; rfl
        have hsp2 : (st2.var rSp).toNat = (st.var rSp).toNat := by simp [st2, st1, setVar_var]
        have hinv2 : DrainInnerInv T hT s0 s2 chosen s_ref x sgn sp0 s_base st2 := {
          frame := drainFrame_setVar s0 s2 (drainFrame_setVar s0 s2 hst.frame (Or.inr (by decide)) _)
            (Or.inr (by decide)) _
          x_eq := by simp [st2, st1, setVar_var, hst.x_eq]
          sgn_eq := by simp [st2, st1, setVar_var, hst.sgn_eq]
          q_lo := by simp [st2, setVar_var]; have := offLo_cast T s0 hIn x; omega
          q_hi := by simp [st2, setVar_var]; have := offHi_cast T s0 hIn x; omega
          qend_eq := by simp [st2, st1, setVar_var, hst.qend_eq]
          ptr_eq := by simp [st2, st1, setVar_var, hst.ptr_eq]
          outVert_eq := hst.outVert_eq
          outVal_eq := hst.outVal_eq
          sp_nonneg := by simp [st2, st1, setVar_var, hst.sp_nonneg]
          sp0_le_sp := by rw [hsp2]; exact hst.sp0_le_sp
          stk_below := hst.stk_below
          stk_above_bounds := by simpa [st2, st1, setVar_var, setVar_arr] using hst.stk_above_bounds
          stk_above_inj := by rw [hstk_eq, hsp2]; exact hst.stk_above_inj
          stk_above_img := by rw [hstk_eq, hsp2, hq2, hfilt_eq]; exact hst.stk_above_img
        }
        refine ⟨st2, _, he_body, hinv2, ?_, ?_⟩
        · simp only [Φ, hq2]; omega
        · simp only [bud, hq2, condCost, exprCost]; omega
      · -- y ∈ children x, so isFree y = false!
        have hy_ch : y ∈ children T hT x := (mem_children_iff_adj T hT).mpr ⟨hy_adj, hyp⟩
        have hy_forced : isFree T hT y = false := (isFree_true_iff T hT x).mp hx y hy_ch
        set cy := chosen y
        have hcy_arr : st1.arr aChosen y.1 = (cy.1 : ℤ) := by
          rw [setVar_arr, hst.frame.2.2.2.2.1, hDP.chosen_arr y hy_forced]
        have hct : evalCond st1 (.not (.eq (.var rY) (.read aParent (.var rX)))) = true := by
          have hne : (y.1 : ℤ) ≠ ((parent T hT x).1 : ℤ) := fun h => hyp (Fin.ext (by omega))
          simp [evalCond, evalExpr, hst1_y, hst1_x, hst1_par, hne]
        set sp := (st.var rSp).toNat
        have hsp_cast : (sp : ℤ) = st.var rSp := Int.toNat_of_nonneg hst.sp_nonneg
        let st2 := st1.setArr aStkV sp (cy.1 : ℤ)
        let st3 := st2.setArr aStkS sp (-sgn)
        let st4 := st3.setVar rSp ((sp + 1 : ℕ) : ℤ)
        let st5 := st4.setVar rQ ((q + 1 : ℕ) : ℤ)
        have hw1 : Exec (.write aStkV (.var rSp) (.read aChosen (.var rY))) st1 st2 4 := by
          have h1 : st1.var rSp = (sp : ℤ) := by simp [st1, setVar_var, hsp_cast]
          simpa [st2, evalExpr, exprCost, h1, hst1_y, hcy_arr] using
            Exec.write aStkV (.var rSp) (.read aChosen (.var rY)) st1
        have hw2 : Exec (.write aStkS (.var rSp) (.sub (.const 0) (.var rSgn))) st2 st3 5 := by
          have h1 : st2.var rSp = (sp : ℤ) := by simp [st2, st1, setArr_var, setVar_var, hsp_cast]
          have h2 : st2.var rSgn = sgn := by simp [st2, st1, setArr_var, setVar_var, hst.sgn_eq]
          have h3 : (0 : ℤ) - sgn = -sgn := zero_sub sgn
          simpa [st3, evalExpr, exprCost, h1, h2, h3] using
            Exec.write aStkS (.var rSp) (.sub (.const 0) (.var rSgn)) st2
        have ha1 : Exec (.assign rSp (.add (.var rSp) (.const 1))) st3 st4 4 := by
          have h1 : st3.var rSp = (sp : ℤ) := by simp [st3, st2, st1, setArr_var, setVar_var, hsp_cast]
          have h2 : (sp : ℤ) + 1 = ((sp + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rSp (.add (.var rSp) (.const 1)) st3
          simp only [evalExpr, exprCost, h1, h2] at he
          exact he
        have ha2 : Exec (.assign rQ (.add (.var rQ) (.const 1))) st4 st5 4 := by
          have h1 : st4.var rQ = (q : ℤ) := by simp [st4, st3, st2, st1, setVar_var, setArr_var, hq_cast]
          have h2 : (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rQ (.add (.var rQ) (.const 1)) st4
          simp only [evalExpr, exprCost, h1, h2] at he
          exact he
        have he_body : Exec drainInnerBody st st5 _ := Exec.seq he1 (Exec.seq (Exec.iteTrue hct (Exec.seq hw1 (Exec.seq hw2 ha1))) ha2)
        have hsp5 : (st5.var rSp).toNat = sp + 1 := by simp [st5, st4, setVar_var]
        have hq5 : (st5.var rQ).toNat = q + 1 := by simp [st5, setVar_var]
        have hstk_lt : ∀ t < sp, st5.arr aStkV t = st.arr aStkV t ∧ st5.arr aStkS t = st.arr aStkS t := by
          intro t ht
          simp [st5, st4, st3, st2, st1, setVar_arr, setArr_arr, Nat.ne_of_lt ht]
        have hstk_sp_v : st5.arr aStkV sp = (cy.1 : ℤ) := by
          simp [st5, st4, st3, st2, setVar_arr, setArr_arr]
        have hstk_sp_s : st5.arr aStkS sp = -sgn := by
          simp [st5, st4, st3, setVar_arr, setArr_arr]
        have hstkV_lt : ∀ t < sp, stkVAt T hT st5 t = stkVAt T hT st t := by
          intro t ht; simp only [stkVAt, (hstk_lt t ht).1]
        have hstkV_sp : stkVAt T hT st5 sp = cy := by
          apply Fin.ext
          have hb : 0 ≤ st5.arr aStkV sp ∧ (st5.arr aStkV sp).toNat < n := by
            rw [hstk_sp_v]; exact ⟨by omega, by simpa using cy.2⟩
          rw [stkVAt, dif_pos hb]; simp [hstk_sp_v]
        have hcy_not_img : cy ∉ ((seenNbrs T hT s0 x q).filter (· ≠ parent T hT x)).image chosen := by
          simp only [Finset.mem_image, Finset.mem_filter]
          rintro ⟨c', ⟨hc'_seen, hc'_ne⟩, hceq⟩
          have hc'_adj : T.Adj x c' := by
            have hsub : seenNbrs T hT s0 x q ⊆ T.neighborFinset x := by
              rw [← seenNbrs_hi T hT s0 hIn x]
              exact Finset.image_subset_image (Finset.Ico_subset_Ico_right (Nat.le_of_lt hq_hi))
            exact (SimpleGraph.mem_neighborFinset T x c').mp (hsub hc'_seen)
          have hc'_ch : c' ∈ children T hT x := (mem_children_iff_adj T hT).mpr ⟨hc'_adj, hc'_ne⟩
          have heqc : c' = y := chosen_injOn_children T hT s0 s2 chosen hDP hx hc'_ch hy_ch hceq
          subst heqc
          exact hy_not_seen hc'_seen
        have hinv5 : DrainInnerInv T hT s0 s2 chosen s_ref x sgn sp0 s_base st5 := {
          frame := drainFrame_setVar s0 s2 (drainFrame_setVar s0 s2
            (drainFrame_setArr s0 s2 (drainFrame_setArr s0 s2
              (drainFrame_setVar s0 s2 hst.frame (Or.inr (by decide)) _)
              (Or.inr (Or.inr (Or.inl rfl))) _ _)
              (Or.inr (Or.inr (Or.inr rfl))) _ _)
            (Or.inr (by decide)) _) (Or.inr (by decide)) _
          x_eq := by simp [st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.x_eq]
          sgn_eq := by simp [st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.sgn_eq]
          q_lo := by simp [st5, setVar_var]; have := offLo_cast T s0 hIn x; omega
          q_hi := by simp [st5, setVar_var]; have := offHi_cast T s0 hIn x; omega
          qend_eq := by simp [st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.qend_eq]
          ptr_eq := by simp [st5, st4, st3, st2, st1, setVar_var, setArr_var, hst.ptr_eq]
          outVert_eq := by funext j; simp [st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hst.outVert_eq]
          outVal_eq := by funext j; simp [st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hst.outVal_eq]
          sp_nonneg := by simp [st5, st4, setVar_var]; omega
          sp0_le_sp := by rw [hsp5]; have := hst.sp0_le_sp; omega
          stk_below := by
            intro t ht
            have ht_sp : t < sp := lt_of_lt_of_le ht hst.sp0_le_sp
            rw [(hstk_lt t ht_sp).1, (hstk_lt t ht_sp).2]
            exact hst.stk_below t ht
          stk_above_bounds := by
            intro t ht1 ht2
            rw [hsp5] at ht2
            by_cases ht_sp : t < sp
            · rw [(hstk_lt t ht_sp).1, (hstk_lt t ht_sp).2]
              exact hst.stk_above_bounds t ht1 ht_sp
            · have hte : t = sp := by omega
              subst hte; rw [hstk_sp_v, hstk_sp_s]
              exact ⟨by omega, by simpa using cy.2, rfl⟩
          stk_above_inj := by
            rw [hsp5]
            intro t1 ht1 t2 ht2 heq
            simp only [Finset.mem_coe, Finset.mem_Ico] at ht1 ht2
            by_cases h1 : t1 < sp <;> by_cases h2 : t2 < sp
            · rw [hstkV_lt t1 h1, hstkV_lt t2 h2] at heq
              exact hst.stk_above_inj (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨ht1.1, h1⟩))
                (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨ht2.1, h2⟩)) heq
            · have h2e : t2 = sp := by omega
              subst h2e
              rw [hstkV_lt t1 h1, hstkV_sp] at heq
              have hmem : cy ∈ (Finset.Ico sp0 sp).image (stkVAt T hT st) :=
                Finset.mem_image.mpr ⟨t1, Finset.mem_Ico.mpr ⟨ht1.1, h1⟩, heq⟩
              rw [hst.stk_above_img] at hmem
              exact absurd hmem hcy_not_img
            · have h1e : t1 = sp := by omega
              subst h1e
              rw [hstkV_sp, hstkV_lt t2 h2] at heq
              have hmem : cy ∈ (Finset.Ico sp0 sp).image (stkVAt T hT st) :=
                Finset.mem_image.mpr ⟨t2, Finset.mem_Ico.mpr ⟨ht2.1, h2⟩, heq.symm⟩
              rw [hst.stk_above_img] at hmem
              exact absurd hmem hcy_not_img
            · omega
          stk_above_img := by
            rw [hsp5, hq5, Nat.Ico_succ_right_eq_insert_Ico hst.sp0_le_sp, Finset.image_insert,
                hstkV_sp, seenNbrs_succ T hT s0 hq_lo, Finset.filter_insert, if_pos hyp,
                Finset.image_insert]
            congr 1
            rw [← hst.stk_above_img]
            apply Finset.image_congr
            intro t ht
            exact hstkV_lt t (Finset.mem_Ico.mp ht).2
        }
        refine ⟨st5, _, he_body, hinv5, ?_, ?_⟩
        · simp only [Φ, hq5]; omega
        · simp only [bud, hq5, condCost, exprCost]; omega)
    s hinv
  obtain ⟨s', steps, hexec, hinv', hfalse, hsteps⟩ := hrun
  have hq_eq : s'.var rQ = s0.arr aOff (x.1 + 1) := by
    have hnot : ¬ s'.var rQ < s'.var rQEnd := by simpa [evalExpr] using evalCond_lt_false.mp hfalse
    rw [hinv'.qend_eq] at hnot
    have := hinv'.q_hi
    omega
  exact ⟨s', steps, hexec, hinv', hq_eq, hsteps⟩

lemma drain_stack_run (hIn : IsTreeInput T s0) (hDP : DPResult T hT s0 s2 chosen) (s_ref : State) (outLo : ℕ) (target : Fin n → ℚ) (s : State)
    (hinv : DrainInv T hT s0 s2 chosen s_ref outLo target s) :
    ∃ s1 steps, Exec stmtDrainStack s s1 steps ∧
      DrainInv T hT s0 s2 chosen s_ref outLo target s1 ∧
      s1.var rSp = 0 ∧
      steps ≤ 60 * (∑ t ∈ Finset.range (s.var rSp).toNat, degCost T hT chosen (stkVAt T hT s t)) + 10 := by
  let Φ : State → ℕ := fun st =>
    ∑ t ∈ Finset.range (st.var rSp).toNat, weight T hT (stkVAt T hT st t)
  let bud : State → ℕ := fun st =>
    60 * (∑ t ∈ Finset.range (st.var rSp).toNat, degCost T hT chosen (stkVAt T hT st t)) + 10
  have hrun := exec_while_potential (.lt (.const 0) (.var rSp)) drainOuterBody (DrainInv T hT s0 s2 chosen s_ref outLo target) Φ bud
    (by intro st _ _; simp only [bud, condCost, exprCost]; omega)
    (by
      intro st hst hcond
      have hsp_pos : 0 < st.var rSp := by simpa [evalExpr] using evalCond_lt_true.mp hcond
      set sp := (st.var rSp).toNat
      have hsp_cast : (sp : ℤ) = st.var rSp := Int.toNat_of_nonneg hst.sp_nonneg
      have hsp_gt : 0 < sp := by omega
      set sp0 := sp - 1
      have hsp_eq : sp = sp0 + 1 := by omega
      have htop_valid := hst.stk_valid sp0 (by omega)
      set x := stkVAt T hT st sp0
      have hx_free : isFree T hT x = true := htop_valid.2.2.1
      have hx_val : (x.1 : ℤ) = st.arr aStkV sp0 := stkVAt_val T hT ⟨htop_valid.1, htop_valid.2.1⟩
      set sgn := st.arr aStkS sp0
      have hsgn_pm : sgn = 1 ∨ sgn = -1 := htop_valid.2.2.2
      have hsgn_ne0 : sgn ≠ 0 := by rcases hsgn_pm with h | h <;> omega
      set ptr := (st.var rOutPtr).toNat
      have hptr_cast : (ptr : ℤ) = st.var rOutPtr := Int.toNat_of_nonneg hst.ptr_nonneg
      -- 8 setup statements before stmtDrainInner
      let st1 := st.setVar rSp (sp0 : ℤ)
      let st2 := st1.setVar rX (x.1 : ℤ)
      let st3 := st2.setVar rSgn sgn
      let st4 := st3.setArr aOutVert ptr (x.1 : ℤ)
      let st5 := st4.setArr aOutVal ptr sgn
      let st6 := st5.setVar rOutPtr ((ptr + 1 : ℕ) : ℤ)
      let st7 := st6.setVar rQ (s0.arr aOff x.1)
      let st8 := st7.setVar rQEnd (s0.arr aOff (x.1 + 1))
      have he1 : Exec (.assign rSp (.sub (.var rSp) (.const 1))) st st1 4 := by
        have h1 : st.var rSp - 1 = (sp0 : ℤ) := by omega
        simpa [st1, evalExpr, exprCost, h1] using Exec.assign rSp (.sub (.var rSp) (.const 1)) st
      have he2 : Exec (.assign rX (.read aStkV (.var rSp))) st1 st2 3 := by
        have h1 : st1.var rSp = (sp0 : ℤ) := by simp [st1, setVar_var]
        have h2 : st1.arr aStkV sp0 = (x.1 : ℤ) := by simp [st1, setVar_arr, hx_val]
        simpa [st2, evalExpr, exprCost, h1, h2] using Exec.assign rX (.read aStkV (.var rSp)) st1
      have he3 : Exec (.assign rSgn (.read aStkS (.var rSp))) st2 st3 3 := by
        have h1 : st2.var rSp = (sp0 : ℤ) := by simp [st2, st1, setVar_var]
        have h2 : st2.arr aStkS sp0 = sgn := rfl
        simpa [st3, evalExpr, exprCost, h1, h2] using Exec.assign rSgn (.read aStkS (.var rSp)) st2
      have he4 : Exec (.write aOutVert (.var rOutPtr) (.var rX)) st3 st4 3 := by
        have h1 : st3.var rOutPtr = (ptr : ℤ) := by simp [st3, st2, st1, setVar_var, hptr_cast]
        have h2 : st3.var rX = (x.1 : ℤ) := by simp [st3, st2, setVar_var]
        simpa [st4, evalExpr, exprCost, h1, h2] using Exec.write aOutVert (.var rOutPtr) (.var rX) st3
      have he5 : Exec (.write aOutVal (.var rOutPtr) (.var rSgn)) st4 st5 3 := by
        have h1 : st4.var rOutPtr = (ptr : ℤ) := by simp [st4, st3, st2, st1, setArr_var, setVar_var, hptr_cast]
        have h2 : st4.var rSgn = sgn := by simp [st4, st3, setArr_var, setVar_var]
        simpa [st5, evalExpr, exprCost, h1, h2] using Exec.write aOutVal (.var rOutPtr) (.var rSgn) st4
      have he6 : Exec (.assign rOutPtr (.add (.var rOutPtr) (.const 1))) st5 st6 4 := by
        have h1 : st5.var rOutPtr = (ptr : ℤ) := by
          simp [st5, st4, st3, st2, st1, setArr_var, setVar_var, hptr_cast]
        have h2 : (ptr : ℤ) + 1 = ((ptr + 1 : ℕ) : ℤ) := by omega
        have he := Exec.assign rOutPtr (.add (.var rOutPtr) (.const 1)) st5
        simp only [evalExpr, exprCost, h1, h2] at he
        exact he
      have he7 : Exec (.assign rQ (.read aOff (.var rX))) st6 st7 3 := by
        have h1 : st6.var rX = (x.1 : ℤ) := by simp [st6, st5, st4, st3, st2, setVar_var, setArr_var]
        have h2 : st6.arr aOff x.1 = s0.arr aOff x.1 := by
          simp [st6, st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hst.frame.1.2.1]
        simpa [st7, evalExpr, exprCost, h1, h2] using Exec.assign rQ (.read aOff (.var rX)) st6
      have he8 : Exec (.assign rQEnd (.read aOff (.add (.var rX) (.const 1)))) st7 st8 5 := by
        have h1 : st7.var rX = (x.1 : ℤ) := by simp [st7, st6, st5, st4, st3, st2, setVar_var, setArr_var]
        have h2 : ((x.1 : ℤ) + 1).toNat = x.1 + 1 := by omega
        have h3 : st7.arr aOff (x.1 + 1) = s0.arr aOff (x.1 + 1) := by
          simp [st7, st6, st5, st4, st3, st2, st1, setVar_arr, setArr_arr, hst.frame.1.2.1]
        simpa [st8, evalExpr, exprCost, h1, h2, h3] using
          Exec.assign rQEnd (.read aOff (.add (.var rX) (.const 1))) st7
      have hframe8 : DrainFrame s0 s2 s_ref st8 :=
        drainFrame_setVar s0 s2 (drainFrame_setVar s0 s2 (drainFrame_setVar s0 s2
          (drainFrame_setArr s0 s2 (drainFrame_setArr s0 s2
            (drainFrame_setVar s0 s2 (drainFrame_setVar s0 s2
              (drainFrame_setVar s0 s2 hst.frame (Or.inr (by decide)) _)
              (Or.inr (by decide)) _) (Or.inr (by decide)) _)
            (Or.inl rfl) _ _) (Or.inr (Or.inl rfl)) _ _)
          (Or.inl rfl) _) (Or.inr (by decide)) _) (Or.inr (by decide)) _
      have hq8 : (st8.var rQ).toNat = offLo s0 x := by simp [st8, st7, setVar_var, offLo]
      have hsp8 : (st8.var rSp).toNat = sp0 := by
        simp [st8, st7, st6, st5, st4, st3, st2, st1, setVar_var, setArr_var]
      have hinv8 : DrainInnerInv T hT s0 s2 chosen s_ref x sgn sp0 st8 st8 := {
        frame := hframe8
        x_eq := by simp [st8, st7, st6, st5, st4, st3, st2, setVar_var, setArr_var]
        sgn_eq := by simp [st8, st7, st6, st5, st4, st3, setVar_var, setArr_var]
        q_lo := by simp [st8, st7, setVar_var]
        q_hi := by simp [st8, st7, setVar_var, hIn.2.2.2.2.2.1 x]
        qend_eq := by simp [st8, setVar_var]
        ptr_eq := rfl
        outVert_eq := rfl
        outVal_eq := rfl
        sp_nonneg := by simp [st8, st7, st6, st5, st4, st3, st2, st1, setVar_var, setArr_var]
        sp0_le_sp := by rw [hsp8]
        stk_below := fun _ _ => ⟨rfl, rfl⟩
        stk_above_bounds := by intro t ht1 ht2; rw [hsp8] at ht2; omega
        stk_above_inj := by rw [hsp8]; simp
        stk_above_img := by rw [hsp8, hq8, seenNbrs_lo]; simp
      }
      obtain ⟨st9, t_in, he_in, hinv9, hq9, ht_in⟩ :=
        drain_inner_run T hT s0 s2 chosen hIn hDP s_ref x hx_free sgn sp0 st8 st8 hinv8
      have he_body := Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he4
        (Exec.seq he5 (Exec.seq he6 (Exec.seq he7 (Exec.seq he8 he_in)))))))
      have hq9_nat : (st9.var rQ).toNat = offHi s0 x := by rw [hq9]; rfl
      have hfilt_x : (seenNbrs T hT s0 x (st9.var rQ).toNat).filter (· ≠ parent T hT x) = children T hT x := by
        rw [hq9_nat, seenNbrs_hi T hT s0 hIn x]
        ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, mem_children_iff_adj]
      have himg9 : (Finset.Ico sp0 (st9.var rSp).toNat).image (stkVAt T hT st9) =
          (children T hT x).image chosen := by
        rw [hinv9.stk_above_img, hfilt_x]
      have hptr9 : (st9.var rOutPtr).toNat = ptr + 1 := by
        rw [hinv9.ptr_eq]; simp [st8, st7, st6, setVar_var]
      have hst8_stk_eq : ∀ t, st8.arr aStkV t = st.arr aStkV t ∧ st8.arr aStkS t = st.arr aStkS t := by
        intro t; simp [st8, st7, st6, st5, st4, st3, st2, st1, setVar_arr, setArr_arr]
      have hst9_stk_below : ∀ t < sp0, st9.arr aStkV t = st.arr aStkV t ∧ st9.arr aStkS t = st.arr aStkS t := by
        intro t ht
        rw [(hinv9.stk_below t ht).1, (hinv9.stk_below t ht).2]
        exact hst8_stk_eq t
      have hst9_stkV_below : ∀ t < sp0, stkVAt T hT st9 t = stkVAt T hT st t := by
        intro t ht; simp only [stkVAt, (hst9_stk_below t ht).1]
      have hst9_out_lt : ∀ p < ptr, st9.arr aOutVert p = st.arr aOutVert p ∧ st9.arr aOutVal p = st.arr aOutVal p := by
        intro p hp
        rw [hinv9.outVert_eq, hinv9.outVal_eq]
        simp [st8, st7, st6, st5, st4, st3, st2, st1, setVar_arr, setArr_arr, Nat.ne_of_lt hp]
      have hst9_out_ptr : st9.arr aOutVert ptr = (x.1 : ℤ) ∧ st9.arr aOutVal ptr = sgn := by
        rw [hinv9.outVert_eq, hinv9.outVal_eq]
        simp [st8, st7, st6, st5, st4, setVar_arr, setArr_arr]
      have habove_mem : ∀ t, sp0 ≤ t → t < (st9.var rSp).toNat →
          ∃ c ∈ children T hT x, stkVAt T hT st9 t = chosen c := by
        intro t ht1 ht2
        have hm : stkVAt T hT st9 t ∈ (Finset.Ico sp0 (st9.var rSp).toNat).image (stkVAt T hT st9) :=
          Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨ht1, ht2⟩)
        rw [himg9, Finset.mem_image] at hm
        obtain ⟨c, hc, hceq⟩ := hm
        exact ⟨c, hc, hceq.symm⟩
      have habove_sub_x : ∀ t, sp0 ≤ t → t < (st9.var rSp).toNat →
          dSupp T hT chosen (stkVAt T hT st9 t) ⊆ dSupp T hT chosen x ∧
          x ∉ dSupp T hT chosen (stkVAt T hT st9 t) := by
        intro t ht1 ht2
        obtain ⟨c, hc, hceq⟩ := habove_mem t ht1 ht2
        rw [hceq]
        have hcf := (isFree_true_iff T hT x).mp hx_free c hc
        have hcc := hDP.valid_chosen.mem_children c hcf
        constructor
        · intro z hz
          rw [dSupp_eq T hT chosen hDP.valid_chosen hx_free]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, hz⟩)
        · intro hx_in
          have hsub := dSupp_subset_sub T hT chosen hDP.valid_chosen (hDP.valid_chosen.is_free c hcf) hx_in
          exact self_not_mem_sub_child T hT hc (mem_sub_of_child T hT hcc hsub)
      have hrange_split : ∀ (f : ℕ → ℚ),
          ∑ t ∈ Finset.range (st9.var rSp).toNat, f t =
            (∑ t ∈ Finset.range sp0, f t) + ∑ t ∈ Finset.Ico sp0 (st9.var rSp).toNat, f t := by
        intro f
        rw [← Finset.sum_union (Finset.disjoint_left.mpr (by intro t h1 h2; simp at h1 h2; omega))]
        congr 1
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have := hinv9.sp0_le_sp; omega
      have hrange_split_nat : ∀ (f : ℕ → ℕ),
          ∑ t ∈ Finset.range (st9.var rSp).toNat, f t =
            (∑ t ∈ Finset.range sp0, f t) + ∑ t ∈ Finset.Ico sp0 (st9.var rSp).toNat, f t := by
        intro f
        rw [← Finset.sum_union (Finset.disjoint_left.mpr (by intro t h1 h2; simp at h1 h2; omega))]
        congr 1
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have := hinv9.sp0_le_sp; omega
      have hsum_above_f : ∀ (g : Fin n → ℕ),
          ∑ t ∈ Finset.Ico sp0 (st9.var rSp).toNat, g (stkVAt T hT st9 t) =
            ∑ c ∈ children T hT x, g (chosen c) := by
        intro g
        rw [← Finset.sum_image hinv9.stk_above_inj, himg9,
            Finset.sum_image (chosen_injOn_children T hT s0 s2 chosen hDP hx_free)]
      have hinv9_drain : DrainInv T hT s0 s2 chosen s_ref outLo target st9 := {
        frame := hinv9.frame
        sp_nonneg := hinv9.sp_nonneg
        ptr_nonneg := by rw [hinv9.ptr_eq]; simp [st8, st7, st6, setVar_var]; omega
        lo_le_ptr := by rw [hptr9]; have := hst.lo_le_ptr; omega
        prev_out := by
          intro p hp
          have hplt : p < ptr := lt_of_lt_of_le hp hst.lo_le_ptr
          rw [(hst9_out_lt p hplt).1, (hst9_out_lt p hplt).2]
          exact hst.prev_out p hp
        out_valid := by
          intro p hp1 hp2
          rw [hptr9] at hp2
          by_cases hplt : p < ptr
          · rw [(hst9_out_lt p hplt).1, (hst9_out_lt p hplt).2]
            exact hst.out_valid p hp1 hplt
          · have hpe : p = ptr := by omega
            subst hpe
            rw [hst9_out_ptr.1, hst9_out_ptr.2]
            exact ⟨by omega, by simpa using x.2, hsgn_ne0⟩
        out_inj := by
          intro p q hp1 hp2 hq1 hq2 heq
          rw [hptr9] at hp2 hq2
          by_cases hp : p < ptr <;> by_cases hq : q < ptr
          · rw [(hst9_out_lt p hp).1, (hst9_out_lt q hq).1] at heq
            exact hst.out_inj p q hp1 hp hq1 hq heq
          · have hqe : q = ptr := by omega
            subst hqe
            rw [(hst9_out_lt p hp).1, hst9_out_ptr.1] at heq
            have hx_mem : x ∈ dSupp T hT chosen x := by
              rw [dSupp_eq T hT chosen hDP.valid_chosen hx_free]; exact Finset.mem_insert_self _ _
            exact absurd heq (hst.out_stk_disj sp0 (by omega) p hp1 hp x hx_mem)
          · have hpe : p = ptr := by omega
            subst hpe
            rw [hst9_out_ptr.1, (hst9_out_lt q hq).1] at heq
            have hx_mem : x ∈ dSupp T hT chosen x := by
              rw [dSupp_eq T hT chosen hDP.valid_chosen hx_free]; exact Finset.mem_insert_self _ _
            exact absurd heq.symm (hst.out_stk_disj sp0 (by omega) q hq1 hq x hx_mem)
          · omega
        stk_valid := by
          intro t ht
          by_cases hlt : t < sp0
          · rw [(hst9_stk_below t hlt).1, (hst9_stk_below t hlt).2, hst9_stkV_below t hlt]
            exact hst.stk_valid t (by omega)
          · have hge : sp0 ≤ t := by omega
            obtain ⟨hb1, hb2, hs⟩ := hinv9.stk_above_bounds t hge ht
            obtain ⟨c, hc, hceq⟩ := habove_mem t hge ht
            have hcf := (isFree_true_iff T hT x).mp hx_free c hc
            refine ⟨hb1, hb2, by rw [hceq]; exact hDP.valid_chosen.is_free c hcf, ?_⟩
            rw [hs]; rcases hsgn_pm with h | h <;> simp [h]
        stk_disj := by
          intro t1 t2 ht1 ht2 hne
          by_cases h1 : t1 < sp0 <;> by_cases h2 : t2 < sp0
          · rw [hst9_stkV_below t1 h1, hst9_stkV_below t2 h2]
            exact hst.stk_disj t1 t2 (by omega) (by omega) hne
          · rw [hst9_stkV_below t1 h1]
            have hsub := (habove_sub_x t2 (by omega) ht2).1
            exact Disjoint.mono_right hsub (hst.stk_disj t1 sp0 (by omega) (by omega) (by omega))
          · rw [hst9_stkV_below t2 h2]
            have hsub := (habove_sub_x t1 (by omega) ht1).1
            exact Disjoint.mono_left hsub (hst.stk_disj sp0 t2 (by omega) (by omega) (by omega))
          · obtain ⟨c1, hc1, heq1⟩ := habove_mem t1 (by omega) ht1
            obtain ⟨c2, hc2, heq2⟩ := habove_mem t2 (by omega) ht2
            have hne_v : chosen c1 ≠ chosen c2 := by
              rw [← heq1, ← heq2]
              intro heqv
              exact hne (hinv9.stk_above_inj
                (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, ht1⟩))
                (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, ht2⟩)) heqv)
            have hne_c : c1 ≠ c2 := fun h => hne_v (congr_arg chosen h)
            rw [heq1, heq2]
            have hf1 := (isFree_true_iff T hT x).mp hx_free c1 hc1
            have hf2 := (isFree_true_iff T hT x).mp hx_free c2 hc2
            have hs1 : dSupp T hT chosen (chosen c1) ⊆ sub T hT c1 :=
              fun z hz => mem_sub_of_child T hT (hDP.valid_chosen.mem_children c1 hf1)
                (dSupp_subset_sub T hT chosen hDP.valid_chosen (hDP.valid_chosen.is_free c1 hf1) hz)
            have hs2 : dSupp T hT chosen (chosen c2) ⊆ sub T hT c2 :=
              fun z hz => mem_sub_of_child T hT (hDP.valid_chosen.mem_children c2 hf2)
                (dSupp_subset_sub T hT chosen hDP.valid_chosen (hDP.valid_chosen.is_free c2 hf2) hz)
            exact Disjoint.mono hs1 hs2 (sub_disjoint_of_children T hT hc1 hc2 hne_c)
        out_stk_disj := by
          intro t ht p hp1 hp2 z hz
          rw [hptr9] at hp2
          by_cases hlt : t < sp0
          · rw [hst9_stkV_below t hlt] at hz
            by_cases hp : p < ptr
            · rw [(hst9_out_lt p hp).1]
              exact hst.out_stk_disj t (by omega) p hp1 hp z hz
            · have hpe : p = ptr := by omega
              subst hpe; rw [hst9_out_ptr.1]
              intro heq
              have hzx : z = x := Fin.ext (by omega)
              subst hzx
              have hx_mem : x ∈ dSupp T hT chosen x := by
                rw [dSupp_eq T hT chosen hDP.valid_chosen hx_free]; exact Finset.mem_insert_self _ _
              exact Finset.disjoint_left.mp (hst.stk_disj t sp0 (by omega) (by omega) (by omega)) hz hx_mem
          · obtain ⟨hsub, hx_not⟩ := habove_sub_x t (by omega) ht
            by_cases hp : p < ptr
            · rw [(hst9_out_lt p hp).1]
              exact hst.out_stk_disj sp0 (by omega) p hp1 hp z (hsub hz)
            · have hpe : p = ptr := by omega
              subst hpe; rw [hst9_out_ptr.1]
              intro heq
              have hzx : z = x := Fin.ext (by omega)
              subst hzx; exact hx_not hz
        conserve := by
          intro z
          rw [hptr9]
          have hslice : sliceVec st9 outLo (ptr + 1) z =
              sliceVec st outLo ptr z + if z = x then (sgn : ℚ) else 0 := by
            unfold sliceVec
            rw [Nat.Ico_succ_right_eq_insert_Ico hst.lo_le_ptr, Finset.sum_insert (by simp)]
            rw [hst9_out_ptr.1, hst9_out_ptr.2]
            have hsum_prev : ∑ p ∈ Finset.Ico outLo ptr,
                (if st9.arr aOutVert p = (z.1 : ℤ) then (st9.arr aOutVal p : ℚ) else 0) =
                ∑ p ∈ Finset.Ico outLo ptr,
                  (if st.arr aOutVert p = (z.1 : ℤ) then (st.arr aOutVal p : ℚ) else 0) := by
              apply Finset.sum_congr rfl
              intro p hp
              have hplt := (Finset.mem_Ico.mp hp).2
              rw [(hst9_out_lt p hplt).1, (hst9_out_lt p hplt).2]
            rw [hsum_prev, add_comm]
            congr 1
            have hiff : ((x.1 : ℤ) = (z.1 : ℤ)) ↔ z = x := by
              constructor
              · intro h; exact Fin.ext (by omega)
              · rintro rfl; rfl
            rw [if_congr hiff rfl rfl]
          rw [hslice, hrange_split]
          have hsum_bel : ∑ t ∈ Finset.range sp0,
              (st9.arr aStkS t : ℚ) * dVec T hT chosen (stkVAt T hT st9 t) z =
              ∑ t ∈ Finset.range sp0,
                (st.arr aStkS t : ℚ) * dVec T hT chosen (stkVAt T hT st t) z := by
            apply Finset.sum_congr rfl
            intro t ht
            have hlt := Finset.mem_range.mp ht
            rw [(hst9_stk_below t hlt).2, hst9_stkV_below t hlt]
          have hsum_abv : ∑ t ∈ Finset.Ico sp0 (st9.var rSp).toNat,
              (st9.arr aStkS t : ℚ) * dVec T hT chosen (stkVAt T hT st9 t) z =
              (-sgn : ℚ) * ∑ c ∈ children T hT x, dVec T hT chosen (chosen c) z := by
            have h1 : ∑ t ∈ Finset.Ico sp0 (st9.var rSp).toNat,
                (st9.arr aStkS t : ℚ) * dVec T hT chosen (stkVAt T hT st9 t) z =
                ∑ t ∈ Finset.Ico sp0 (st9.var rSp).toNat,
                  (-sgn : ℚ) * dVec T hT chosen (stkVAt T hT st9 t) z := by
              apply Finset.sum_congr rfl
              intro t ht
              have hmem := Finset.mem_Ico.mp ht
              rw [(hinv9.stk_above_bounds t hmem.1 hmem.2).2.2]
              push_cast; rfl
            rw [h1, ← Finset.mul_sum,
                ← Finset.sum_image (f := fun w => dVec T hT chosen w z) hinv9.stk_above_inj, himg9,
                Finset.sum_image (f := fun w => dVec T hT chosen w z) (chosen_injOn_children T hT s0 s2 chosen hDP hx_free)]
          rw [hsum_bel, hsum_abv]
          have hprev := hst.conserve z
          have hsp_nat : (st.var rSp).toNat = sp0 + 1 := hsp_eq
          rw [hsp_nat, Finset.sum_range_succ] at hprev
          have hrec := dVec_recurrence T hT chosen hDP.valid_chosen hx_free z
          have hident : (if z = x then (sgn : ℚ) else 0) +
              (-sgn : ℚ) * ∑ c ∈ children T hT x, dVec T hT chosen (chosen c) z =
              (sgn : ℚ) * dVec T hT chosen x z := by
            rw [hrec]
            split_ifs <;> ring
          linarith
      }
      -- Measure Φ drops by 1 and budget covers the step!
      have hphi_old : Φ st = (∑ t ∈ Finset.range sp0, weight T hT (stkVAt T hT st t)) + weight T hT x := by
        have hsp_nat : (st.var rSp).toNat = sp0 + 1 := hsp_eq
        simp only [Φ, hsp_nat, Finset.sum_range_succ]
        rfl
      have hphi_new : Φ st9 = (∑ t ∈ Finset.range sp0, weight T hT (stkVAt T hT st t)) +
          ∑ c ∈ children T hT x, weight T hT (chosen c) := by
        simp only [Φ]
        rw [hrange_split_nat]
        congr 1
        · apply Finset.sum_congr rfl
          intro t ht; rw [hst9_stkV_below t (Finset.mem_range.mp ht)]
        · exact hsum_above_f (weight T hT)
      have hwt_x : weight T hT x = 1 + ∑ c ∈ children T hT x, weight T hT (chosen c) := by
        rw [weight_free_eq T hT hx_free]
        congr 1
        apply Finset.sum_congr rfl
        intro c hc
        exact (ValidChosen.weight_eq T hT hDP.valid_chosen ((isFree_true_iff T hT x).mp hx_free c hc)).symm
      have hdeg_old : (∑ t ∈ Finset.range sp, degCost T hT chosen (stkVAt T hT st t)) =
          (∑ t ∈ Finset.range sp0, degCost T hT chosen (stkVAt T hT st t)) +
            degCost T hT chosen x := by
        rw [hsp_eq, Finset.sum_range_succ]
      have hdeg_new : (∑ t ∈ Finset.range (st9.var rSp).toNat, degCost T hT chosen (stkVAt T hT st9 t)) =
          (∑ t ∈ Finset.range sp0, degCost T hT chosen (stkVAt T hT st t)) +
            ∑ c ∈ children T hT x, degCost T hT chosen (chosen c) := by
        rw [hrange_split_nat]
        congr 1
        · apply Finset.sum_congr rfl
          intro t ht; rw [hst9_stkV_below t (Finset.mem_range.mp ht)]
        · exact hsum_above_f (degCost T hT chosen)
      have hdeg_x := degCost_eq T hT chosen hDP.valid_chosen hx_free
      have ht_in_deg : t_in ≤ 40 * (T.neighborFinset x).card + 10 := by
        rw [hq8, offHi_sub_offLo_eq_deg T hT s0 hIn x] at ht_in
        exact ht_in
      refine ⟨st9, _, he_body, hinv9_drain, ?_, ?_⟩
      · omega
      · have hbst : bud st = 60 * (∑ t ∈ Finset.range sp, degCost T hT chosen (stkVAt T hT st t)) + 10 := rfl
        rw [hbst]; simp only [bud, condCost, exprCost]; omega)
    s hinv
  obtain ⟨s1, steps, hexec, hinv1, hfalse, hsteps⟩ := hrun
  have hsp0 : s1.var rSp = 0 := by
    have hnot : ¬ 0 < s1.var rSp := by simpa [evalExpr] using evalCond_lt_false.mp hfalse
    have := hinv1.sp_nonneg
    omega
  exact ⟨s1, steps, hexec, hinv1, hsp0, hsteps⟩

end VerifyDrain

section VerifyEmit

variable {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
variable (s0 s2 : State) (chosen : Fin n → Fin n)

structure EmitStateInv (pivs : List (Fin n)) (s : State) : Prop where
  pres : PreservesInput s0 s
  par_eq : s.arr aParent = s2.arr aParent
  free_eq : s.arr aIsFree = s2.arr aIsFree
  wt_eq : s.arr aWeight = s2.arr aWeight
  ch_eq : s.arr aChosen = s2.arr aChosen
  k_eq : s.var rK = (pivs.length : ℤ)
  ptr_nonneg : 0 ≤ s.var rOutPtr
  off_zero : s.arr aOutOff 0 = 0
  off_nonneg : ∀ i, i ≤ pivs.length → 0 ≤ s.arr aOutOff i
  off_mono : ∀ i, i < pivs.length → s.arr aOutOff i ≤ s.arr aOutOff (i + 1)
  off_last : s.arr aOutOff pivs.length = s.var rOutPtr
  entries_ok : ∀ i, i < pivs.length →
    let lo := (s.arr aOutOff i).toNat
    let hi := (s.arr aOutOff (i + 1)).toNat
    (∀ p, lo ≤ p → p < hi → 0 ≤ s.arr aOutVert p ∧ (s.arr aOutVert p).toNat < n ∧ s.arr aOutVal p ≠ 0) ∧
    (∀ p q, lo ≤ p → p < hi → lo ≤ q → q < hi → s.arr aOutVert p = s.arr aOutVert q → p = q)
  decode_eq : ∀ (i : ℕ) (hi : i < pivs.length),
    decodeVec n s i = basisVec T hT chosen pivs[i]

lemma emit_push_root (hIn : IsTreeInput T s0) (hDP : DPResult T hT s0 s2 chosen) (s : State) (hr0 : isFree T hT (r0 T hT) = true)
    (hinv : EmitStateInv T hT s0 s2 chosen [] s) :
    ∃ s' steps, Exec (seqList [
        .write aStkV (.const 0) (.const 0),
        .write aStkS (.const 0) (.const 1),
        .assign rSp (.const 1),
        stmtDrainStack,
        .assign rK (.add (.var rK) (.const 1)),
        .write aOutOff (.var rK) (.var rOutPtr)
      ]) s s' steps ∧
      EmitStateInv T hT s0 s2 chosen [r0 T hT] s' ∧
      steps ≤ 180 * weight T hT (r0 T hT) + 40 := by
  let s_a := s.setArr aStkV 0 0
  let s_b := s_a.setArr aStkS 0 1
  let s_c := s_b.setVar rSp 1
  have he1 : Exec (.write aStkV (.const 0) (.const 0)) s s_a 3 := by
    simpa [s_a, evalExpr, exprCost] using Exec.write aStkV (.const 0) (.const 0) s
  have he2 : Exec (.write aStkS (.const 0) (.const 1)) s_a s_b 3 := by
    simpa [s_b, evalExpr, exprCost] using Exec.write aStkS (.const 0) (.const 1) s_a
  have he3 : Exec (.assign rSp (.const 1)) s_b s_c 2 := by
    simpa [s_c, evalExpr, exprCost] using Exec.assign rSp (.const 1) s_b
  set outLo := (s.var rOutPtr).toNat
  have hlo_cast : (outLo : ℤ) = s.var rOutPtr := Int.toNat_of_nonneg hinv.ptr_nonneg
  have hsc_frame : DrainFrame s0 s2 s s_c :=
    drainFrame_setVar s0 s2 (drainFrame_setArr s0 s2 (drainFrame_setArr s0 s2
      (drainFrame_refl s0 s2 s hinv.pres hinv.par_eq hinv.free_eq hinv.wt_eq hinv.ch_eq)
      (Or.inr (Or.inr (Or.inl rfl))) 0 0) (Or.inr (Or.inr (Or.inr rfl))) 0 1) (Or.inr (by decide)) 1
  have hstk0 : stkVAt T hT s_c 0 = r0 T hT := by
    apply Fin.ext
    have hb : 0 ≤ s_c.arr aStkV 0 ∧ (s_c.arr aStkV 0).toNat < n := by
      simp [s_c, s_b, s_a, setVar_arr, setArr_arr, pos_n T hT]
    rw [stkVAt, dif_pos hb]; simp [s_c, s_b, s_a, setVar_arr, setArr_arr, r0]
  have hdrain_inv : DrainInv T hT s0 s2 chosen s outLo (basisVec T hT chosen (r0 T hT)) s_c := {
    frame := hsc_frame
    sp_nonneg := by simp [s_c, setVar_var]
    ptr_nonneg := by simp [s_c, s_b, s_a, setVar_var, setArr_var, hinv.ptr_nonneg]
    lo_le_ptr := by simp [s_c, s_b, s_a, setVar_var, setArr_var, outLo]
    prev_out := by intro p _; simp [s_c, s_b, s_a, setVar_arr, setArr_arr]
    out_valid := by intro p h1 h2; simp [s_c, s_b, s_a, setVar_var, setArr_var, outLo] at h2; omega
    out_inj := by intro p _ h1 h2; simp [s_c, s_b, s_a, setVar_var, setArr_var, outLo] at h2; omega
    stk_valid := by
      intro t ht
      have ht0 : t = 0 := by simp [s_c, setVar_var] at ht; omega
      subst ht0; rw [hstk0]
      refine ⟨by simp [s_c, s_b, s_a, setVar_arr, setArr_arr],
        by simp [s_c, s_b, s_a, setVar_arr, setArr_arr, pos_n T hT], hr0,
        Or.inl (by simp [s_c, s_b, setVar_arr, setArr_arr])⟩
    stk_disj := by intro t1 t2 h1 h2 hne; simp [s_c, setVar_var] at h1 h2; omega
    out_stk_disj := by intro _ _ p h1 h2; simp [s_c, s_b, s_a, setVar_var, setArr_var, outLo] at h2; omega
    conserve := by
      intro z
      have hptr_eq : (s_c.var rOutPtr).toNat = outLo := by simp [s_c, s_b, s_a, setVar_var, setArr_var, outLo]
      have hsp_eq : (s_c.var rSp).toNat = 1 := by simp [s_c, setVar_var]
      rw [hptr_eq, hsp_eq]
      simp only [sliceVec, Finset.Ico_self, Finset.sum_empty, zero_add, Finset.sum_range_one, hstk0]
      have hs0 : s_c.arr aStkS 0 = 1 := by simp [s_c, s_b, setVar_arr, setArr_arr]
      rw [hs0]; simp [basisVec]
  }
  obtain ⟨s_d, t_dr, he_dr, hinv_d, hsp_d, ht_dr⟩ :=
    drain_stack_run T hT s0 s2 chosen hIn hDP s outLo (basisVec T hT chosen (r0 T hT)) s_c hdrain_inv
  let s_e := s_d.setVar rK 1
  let s_f := s_e.setArr aOutOff 1 (s_d.var rOutPtr)
  have hk_d : s_d.var rK = 0 := by
    rw [hinv_d.frame.2.2.2.2.2.2 rK (by decide) (by decide), hinv.k_eq]; rfl
  have he4 : Exec (.assign rK (.add (.var rK) (.const 1))) s_d s_e 4 := by
    simpa [s_e, evalExpr, exprCost, hk_d] using Exec.assign rK (.add (.var rK) (.const 1)) s_d
  have he5 : Exec (.write aOutOff (.var rK) (.var rOutPtr)) s_e s_f 3 := by
    have h1 : s_e.var rK = 1 := by simp [s_e, setVar_var]
    have h2 : s_e.var rOutPtr = s_d.var rOutPtr := by simp [s_e, setVar_var]
    simpa [s_f, evalExpr, exprCost, h1, h2] using Exec.write aOutOff (.var rK) (.var rOutPtr) s_e
  have he_all := Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he_dr (Exec.seq he4 he5))))
  have hsf_off0 : s_f.arr aOutOff 0 = 0 := by
    simp [s_f, s_e, setArr_arr, setVar_arr, hinv_d.frame.2.2.2.2.2.1, hinv.off_zero]
  have hsf_off1 : s_f.arr aOutOff 1 = s_d.var rOutPtr := by
    simp [s_f, setArr_arr]
  have hlo0 : outLo = 0 := by
    have h0 := hinv.off_last
    simp only [List.length_nil, hinv.off_zero] at h0
    simp [outLo, ← h0]
  have hinv_f : EmitStateInv T hT s0 s2 chosen [r0 T hT] s_f := {
    pres := preservesInput_setArr (preservesInput_setVar hinv_d.frame.1 (by decide) _)
      (by decide) (by decide) _ _
    par_eq := by funext j; simp [s_f, s_e, setArr_arr, setVar_arr, hinv_d.frame.2.1]
    free_eq := by funext j; simp [s_f, s_e, setArr_arr, setVar_arr, hinv_d.frame.2.2.1]
    wt_eq := by funext j; simp [s_f, s_e, setArr_arr, setVar_arr, hinv_d.frame.2.2.2.1]
    ch_eq := by funext j; simp [s_f, s_e, setArr_arr, setVar_arr, hinv_d.frame.2.2.2.2.1]
    k_eq := by simp [s_f, s_e, setArr_var, setVar_var]
    ptr_nonneg := by simp [s_f, s_e, setArr_var, setVar_var, hinv_d.ptr_nonneg]
    off_zero := hsf_off0
    off_nonneg := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [hsf_off0]
      · have hi1 : i = 1 := by simp at hi; omega
        subst hi1; rw [hsf_off1]; exact hinv_d.ptr_nonneg
    off_mono := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rw [hsf_off0, hsf_off1]; exact hinv_d.ptr_nonneg
    off_last := by simp [hsf_off1, s_f, s_e, setArr_var, setVar_var]
    entries_ok := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [hsf_off0, hsf_off1, Int.toNat_zero]
      have hsame : ∀ p, s_f.arr aOutVert p = s_d.arr aOutVert p ∧ s_f.arr aOutVal p = s_d.arr aOutVal p := by
        intro p; simp [s_f, s_e, setArr_arr, setVar_arr]
      refine ⟨fun p hp1 hp2 => ?_, fun p q hp1 hp2 hq1 hq2 heq => ?_⟩
      · rw [(hsame p).1, (hsame p).2]; exact hinv_d.out_valid p (by omega) hp2
      · rw [(hsame p).1, (hsame q).1] at heq; exact hinv_d.out_inj p q (by omega) hp2 (by omega) hq2 heq
    decode_eq := by
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      funext z
      have hcons := hinv_d.conserve z
      have hsp0 : (s_d.var rSp).toNat = 0 := by rw [hsp_d]; rfl
      rw [hsp0, Finset.range_zero, Finset.sum_empty, add_zero, hlo0] at hcons
      unfold decodeVec
      simp only [hsf_off0, hsf_off1, Int.toNat_zero, List.getElem_cons_zero]
      rw [← hcons]
      unfold sliceVec
      apply Finset.sum_congr rfl
      intro p _
      simp [s_f, s_e, setArr_arr, setVar_arr]
  }
  have hsteps_le : 3 + (3 + (2 + (t_dr + (4 + 3)))) ≤ 180 * weight T hT (r0 T hT) + 40 := by
    have hsp_c : (s_c.var rSp).toNat = 1 := by simp [s_c, setVar_var]
    rw [hsp_c, Finset.sum_range_one, hstk0] at ht_dr
    have hdeg := sum_deg_dSupp_le T hT chosen hDP.valid_chosen hr0
    omega
  exact ⟨s_f, _, he_all, hinv_f, hsteps_le⟩

lemma emit_push_pair (hIn : IsTreeInput T s0) (hDP : DPResult T hT s0 s2 chosen) (v u : Fin n) (hvf : isFree T hT v = false) (huch : u ∈ children T hT v)
    (huf : isFree T hT u = true) (hne : u ≠ chosen v)
    (pivs : List (Fin n)) (s : State)
    (hinv : EmitStateInv T hT s0 s2 chosen pivs s)
    (hv_eq : s.var rV = (v.1 : ℤ)) (hu_eq : s.var rU = (u.1 : ℤ)) :
    ∃ s' steps, Exec (seqList [
        .write aStkV (.const 0) (.read aChosen (.var rV)),
        .write aStkS (.const 0) (.const (-1)),
        .write aStkV (.const 1) (.var rU),
        .write aStkS (.const 1) (.const 1),
        .assign rSp (.const 2),
        stmtDrainStack,
        .assign rK (.add (.var rK) (.const 1)),
        .write aOutOff (.var rK) (.var rOutPtr)
      ]) s s' steps ∧
      EmitStateInv T hT s0 s2 chosen (pivs ++ [u]) s' ∧
      (∀ r, r < 14 → r ≠ rOutPtr → r ≠ rK → s'.var r = s.var r) ∧
      steps ≤ 180 * (weight T hT u + weight T hT (chosen v)) + 50 := by
  set cv := chosen v
  have hcv_ch : cv ∈ children T hT v := hDP.valid_chosen.mem_children v hvf
  have hcv_free : isFree T hT cv = true := hDP.valid_chosen.is_free v hvf
  have hcv_arr : s.arr aChosen v.1 = (cv.1 : ℤ) := by rw [hinv.ch_eq, hDP.chosen_arr v hvf]
  let s1 := s.setArr aStkV 0 (cv.1 : ℤ)
  let s2' := s1.setArr aStkS 0 (-1)
  let s3 := s2'.setArr aStkV 1 (u.1 : ℤ)
  let s4 := s3.setArr aStkS 1 1
  let s5 := s4.setVar rSp 2
  have he1 : Exec (.write aStkV (.const 0) (.read aChosen (.var rV))) s s1 4 := by
    simpa [s1, evalExpr, exprCost, hv_eq, hcv_arr] using
      Exec.write aStkV (.const 0) (.read aChosen (.var rV)) s
  have he2 : Exec (.write aStkS (.const 0) (.const (-1))) s1 s2' 3 := by
    simpa [s2', evalExpr, exprCost] using Exec.write aStkS (.const 0) (.const (-1)) s1
  have he3 : Exec (.write aStkV (.const 1) (.var rU)) s2' s3 3 := by
    have h1 : s2'.var rU = (u.1 : ℤ) := by simp [s2', s1, setArr_var, hu_eq]
    simpa [s3, evalExpr, exprCost, h1] using Exec.write aStkV (.const 1) (.var rU) s2'
  have he4 : Exec (.write aStkS (.const 1) (.const 1)) s3 s4 3 := by
    simpa [s4, evalExpr, exprCost] using Exec.write aStkS (.const 1) (.const 1) s3
  have he5 : Exec (.assign rSp (.const 2)) s4 s5 2 := by
    simpa [s5, evalExpr, exprCost] using Exec.assign rSp (.const 2) s4
  set outLo := (s.var rOutPtr).toNat
  have hlo_cast : (outLo : ℤ) = s.var rOutPtr := Int.toNat_of_nonneg hinv.ptr_nonneg
  have hs5_frame : DrainFrame s0 s2 s s5 :=
    drainFrame_setVar s0 s2 (drainFrame_setArr s0 s2 (drainFrame_setArr s0 s2
      (drainFrame_setArr s0 s2 (drainFrame_setArr s0 s2
        (drainFrame_refl s0 s2 s hinv.pres hinv.par_eq hinv.free_eq hinv.wt_eq hinv.ch_eq)
        (Or.inr (Or.inr (Or.inl rfl))) 0 _) (Or.inr (Or.inr (Or.inr rfl))) 0 _)
      (Or.inr (Or.inr (Or.inl rfl))) 1 _) (Or.inr (Or.inr (Or.inr rfl))) 1 _) (Or.inr (by decide)) 2
  have hstk0 : stkVAt T hT s5 0 = cv := by
    apply Fin.ext
    have hb : 0 ≤ s5.arr aStkV 0 ∧ (s5.arr aStkV 0).toNat < n := by
      simp [s5, s4, s3, s2', s1, setVar_arr, setArr_arr, cv.2]
    rw [stkVAt, dif_pos hb]; simp [s5, s4, s3, s2', s1, setVar_arr, setArr_arr]
  have hstk1 : stkVAt T hT s5 1 = u := by
    apply Fin.ext
    have hb : 0 ≤ s5.arr aStkV 1 ∧ (s5.arr aStkV 1).toNat < n := by
      simp [s5, s4, s3, setVar_arr, setArr_arr, u.2]
    rw [stkVAt, dif_pos hb]; simp [s5, s4, s3, setVar_arr, setArr_arr]
  have hu_mem := (mem_children_iff T hT).mp huch
  have hdisj_cu : Disjoint (dSupp T hT chosen cv) (dSupp T hT chosen u) :=
    Disjoint.mono (dSupp_subset_sub T hT chosen hDP.valid_chosen hcv_free)
      (dSupp_subset_sub T hT chosen hDP.valid_chosen huf)
      (sub_disjoint_of_children T hT hcv_ch huch hne.symm)
  have hdrain_inv : DrainInv T hT s0 s2 chosen s outLo (basisVec T hT chosen u) s5 := {
    frame := hs5_frame
    sp_nonneg := by simp [s5, setVar_var]
    ptr_nonneg := by simp [s5, s4, s3, s2', s1, setVar_var, setArr_var, hinv.ptr_nonneg]
    lo_le_ptr := by simp [s5, s4, s3, s2', s1, setVar_var, setArr_var, outLo]
    prev_out := by intro p _; simp [s5, s4, s3, s2', s1, setVar_arr, setArr_arr]
    out_valid := by intro p h1 h2; simp [s5, s4, s3, s2', s1, setVar_var, setArr_var, outLo] at h2; omega
    out_inj := by intro p _ h1 h2; simp [s5, s4, s3, s2', s1, setVar_var, setArr_var, outLo] at h2; omega
    stk_valid := by
      intro t ht
      have ht2 : t < 2 := by simp [s5, setVar_var] at ht; omega
      by_cases ht0 : t = 0
      · subst ht0; rw [hstk0]
        exact ⟨by simp [s5, s4, s3, s2', s1, setVar_arr, setArr_arr],
          by simp [s5, s4, s3, s2', s1, setVar_arr, setArr_arr, cv.2], hcv_free,
          Or.inr (by simp [s5, s4, s3, s2', setVar_arr, setArr_arr])⟩
      · have ht1 : t = 1 := by omega
        subst ht1; rw [hstk1]
        exact ⟨by simp [s5, s4, s3, setVar_arr, setArr_arr],
          by simp [s5, s4, s3, setVar_arr, setArr_arr, u.2], huf,
          Or.inl (by simp [s5, s4, setVar_arr, setArr_arr])⟩
    stk_disj := by
      intro t1 t2 h1 h2 hne12
      have h1' : t1 < 2 := by simp [s5, setVar_var] at h1; omega
      have h2' : t2 < 2 := by simp [s5, setVar_var] at h2; omega
      rcases (show (t1 = 0 ∧ t2 = 1) ∨ (t1 = 1 ∧ t2 = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hstk0, hstk1]; exact hdisj_cu
      · rw [hstk1, hstk0]; exact hdisj_cu.symm
    out_stk_disj := by
      intro _ _ p h1 h2; simp [s5, s4, s3, s2', s1, setVar_var, setArr_var, outLo] at h2; omega
    conserve := by
      intro z
      have hptr_eq : (s5.var rOutPtr).toNat = outLo := by
        simp [s5, s4, s3, s2', s1, setVar_var, setArr_var, outLo]
      have hsp_eq : (s5.var rSp).toNat = 2 := by simp [s5, setVar_var]
      rw [hptr_eq, hsp_eq]
      simp only [sliceVec, Finset.Ico_self, Finset.sum_empty, zero_add,
        Finset.sum_range_succ, Finset.sum_range_zero, hstk0, hstk1]
      have hs0 : s5.arr aStkS 0 = -1 := by simp [s5, s4, s3, s2', setVar_arr, setArr_arr]
      have hs1 : s5.arr aStkS 1 = 1 := by simp [s5, s4, setVar_arr, setArr_arr]
      rw [hs0, hs1]
      unfold basisVec
      rw [if_neg hu_mem.1, hu_mem.2]
      simp only [Pi.sub_apply]
      push_cast
      ring
  }
  obtain ⟨s6, t_dr, he_dr, hinv_6, hsp_6, ht_dr⟩ :=
    drain_stack_run T hT s0 s2 chosen hIn hDP s outLo (basisVec T hT chosen u) s5 hdrain_inv
  have hk_6 : s6.var rK = (pivs.length : ℤ) := by
    rw [hinv_6.frame.2.2.2.2.2.2 rK (by decide) (by decide), hinv.k_eq]
  let s7 := s6.setVar rK ((pivs.length + 1 : ℕ) : ℤ)
  let s8 := s7.setArr aOutOff (pivs.length + 1) (s6.var rOutPtr)
  have he6 : Exec (.assign rK (.add (.var rK) (.const 1))) s6 s7 4 := by
    have hsum : (pivs.length : ℤ) + 1 = ((pivs.length + 1 : ℕ) : ℤ) := by omega
    have he := Exec.assign rK (.add (.var rK) (.const 1)) s6
    simp only [evalExpr, exprCost, hk_6, hsum] at he
    exact he
  have he7 : Exec (.write aOutOff (.var rK) (.var rOutPtr)) s7 s8 3 := by
    have h1 : s7.var rK = ((pivs.length + 1 : ℕ) : ℤ) := by simp [s7, setVar_var]
    have h2 : s7.var rOutPtr = s6.var rOutPtr := by simp [s7, setVar_var]
    simpa [s8, evalExpr, exprCost, h1, h2] using Exec.write aOutOff (.var rK) (.var rOutPtr) s7
  have he_all := Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he4
    (Exec.seq he5 (Exec.seq he_dr (Exec.seq he6 he7))))))
  have hlen_app : (pivs ++ [u]).length = pivs.length + 1 := by simp
  have hs8_off_le : ∀ i ≤ pivs.length, s8.arr aOutOff i = s.arr aOutOff i := by
    intro i hi
    simp only [s8, s7, setArr_arr, setVar_arr, hinv_6.frame.2.2.2.2.2.1]
    rw [if_neg (by intro h'; omega)]
  have hs8_off_last : s8.arr aOutOff (pivs.length + 1) = s6.var rOutPtr := by
    simp [s8, setArr_arr]
  have hs8_out_eq : ∀ p, s8.arr aOutVert p = s6.arr aOutVert p ∧ s8.arr aOutVal p = s6.arr aOutVal p := by
    intro p; simp [s8, s7, setArr_arr, setVar_arr]
  have hhi_le_lo : ∀ i < pivs.length, (s.arr aOutOff (i + 1)).toNat ≤ outLo := by
    intro i hi
    have hmono : ∀ j ≤ pivs.length, s.arr aOutOff j ≤ s.arr aOutOff pivs.length := by
      intro j hj
      induction d : pivs.length - j generalizing j with
      | zero =>
        have hje : j = pivs.length := by omega
        rw [hje]
      | succ k ihk =>
        have h1 := hinv.off_mono j (by omega)
        have h2 := ihk (j + 1) (by omega) (by omega)
        omega
    have hle := hmono (i + 1) (by omega)
    rw [hinv.off_last] at hle
    exact Int.toNat_le_toNat hle
  have hinv_8 : EmitStateInv T hT s0 s2 chosen (pivs ++ [u]) s8 := {
    pres := preservesInput_setArr (preservesInput_setVar hinv_6.frame.1 (by decide) _)
      (by decide) (by decide) _ _
    par_eq := by funext j; simp [s8, s7, setArr_arr, setVar_arr, hinv_6.frame.2.1]
    free_eq := by funext j; simp [s8, s7, setArr_arr, setVar_arr, hinv_6.frame.2.2.1]
    wt_eq := by funext j; simp [s8, s7, setArr_arr, setVar_arr, hinv_6.frame.2.2.2.1]
    ch_eq := by funext j; simp [s8, s7, setArr_arr, setVar_arr, hinv_6.frame.2.2.2.2.1]
    k_eq := by simp [s8, s7, setArr_var, setVar_var, hlen_app]
    ptr_nonneg := by simp [s8, s7, setArr_var, setVar_var, hinv_6.ptr_nonneg]
    off_zero := by rw [hs8_off_le 0 (Nat.zero_le _), hinv.off_zero]
    off_nonneg := by
      intro i hi; rw [hlen_app] at hi
      by_cases hle : i ≤ pivs.length
      · rw [hs8_off_le i hle]; exact hinv.off_nonneg i hle
      · have hie : i = pivs.length + 1 := by omega
        subst hie; rw [hs8_off_last]; exact hinv_6.ptr_nonneg
    off_mono := by
      intro i hi; rw [hlen_app] at hi
      by_cases hlt : i < pivs.length
      · rw [hs8_off_le i (Nat.le_of_lt hlt), hs8_off_le (i + 1) (Nat.succ_le_of_lt hlt)]
        exact hinv.off_mono i hlt
      · have hie : i = pivs.length := by omega
        subst hie
        rw [hs8_off_le pivs.length le_rfl, hs8_off_last, hinv.off_last]
        have h1 := hinv_6.lo_le_ptr
        have h2 := Int.toNat_of_nonneg hinv_6.ptr_nonneg
        omega
    off_last := by rw [hlen_app, hs8_off_last]; simp [s8, s7, setArr_var, setVar_var]
    entries_ok := by
      intro i hi; rw [hlen_app] at hi
      by_cases hlt : i < pivs.length
      · rw [hs8_off_le i (Nat.le_of_lt hlt), hs8_off_le (i + 1) (Nat.succ_le_of_lt hlt)]
        have hprev_eq : ∀ p < (s.arr aOutOff (i + 1)).toNat,
            s8.arr aOutVert p = s.arr aOutVert p ∧ s8.arr aOutVal p = s.arr aOutVal p := by
          intro p hp
          have hplt : p < outLo := lt_of_lt_of_le hp (hhi_le_lo i hlt)
          rw [(hs8_out_eq p).1, (hs8_out_eq p).2]
          exact hinv_6.prev_out p hplt
        obtain ⟨hv_ok, hi_ok⟩ := hinv.entries_ok i hlt
        refine ⟨fun p hp1 hp2 => ?_, fun p q hp1 hp2 hq1 hq2 heq => ?_⟩
        · rw [(hprev_eq p hp2).1, (hprev_eq p hp2).2]; exact hv_ok p hp1 hp2
        · rw [(hprev_eq p hp2).1, (hprev_eq q hq2).1] at heq; exact hi_ok p q hp1 hp2 hq1 hq2 heq
      · have hie : i = pivs.length := by omega
        subst hie
        rw [hs8_off_le pivs.length le_rfl, hs8_off_last, hinv.off_last]
        refine ⟨fun p hp1 hp2 => ?_, fun p q hp1 hp2 hq1 hq2 heq => ?_⟩
        · rw [(hs8_out_eq p).1, (hs8_out_eq p).2]; exact hinv_6.out_valid p hp1 hp2
        · rw [(hs8_out_eq p).1, (hs8_out_eq q).1] at heq; exact hinv_6.out_inj p q hp1 hp2 hq1 hq2 heq
    decode_eq := by
      intro i hi
      by_cases hlt : i < pivs.length
      · have hget : (pivs ++ [u])[i] = pivs[i] := List.getElem_append_left hlt
        rw [hget, ← hinv.decode_eq i hlt]
        funext z
        unfold decodeVec
        rw [hs8_off_le i (Nat.le_of_lt hlt), hs8_off_le (i + 1) (Nat.succ_le_of_lt hlt)]
        apply Finset.sum_congr rfl
        intro p hp
        have hplt : p < outLo := lt_of_lt_of_le (Finset.mem_Ico.mp hp).2 (hhi_le_lo i hlt)
        rw [(hs8_out_eq p).1, (hs8_out_eq p).2, (hinv_6.prev_out p hplt).1, (hinv_6.prev_out p hplt).2]
      · have hie : i = pivs.length := by rw [hlen_app] at hi; omega
        subst hie
        have hget : (pivs ++ [u])[pivs.length] = u := by simp
        rw [hget]
        funext z
        have hcons := hinv_6.conserve z
        have hsp0 : (s6.var rSp).toNat = 0 := by rw [hsp_6]; rfl
        rw [hsp0, Finset.range_zero, Finset.sum_empty, add_zero] at hcons
        unfold decodeVec
        rw [hs8_off_le pivs.length le_rfl, hs8_off_last, hinv.off_last, ← hcons]
        unfold sliceVec
        apply Finset.sum_congr rfl
        intro p _
        rw [(hs8_out_eq p).1, (hs8_out_eq p).2]
  }
  have hvars_pres : ∀ r, r < 14 → r ≠ rOutPtr → r ≠ rK → s8.var r = s.var r := by
    intro r hr1 hr2 hr3
    simp only [s8, s7, setArr_var, setVar_var, if_neg hr3]
    exact hinv_6.frame.2.2.2.2.2.2 r hr1 hr2
  have hsteps_le : 4 + (3 + (3 + (3 + (2 + (t_dr + (4 + 3)))))) ≤
      180 * (weight T hT u + weight T hT cv) + 50 := by
    have hsp5 : (s5.var rSp).toNat = 2 := by simp [s5, setVar_var]
    rw [hsp5, Finset.sum_range_succ, Finset.sum_range_one, hstk0, hstk1] at ht_dr
    have hd1 := sum_deg_dSupp_le T hT chosen hDP.valid_chosen hcv_free
    have hd2 := sum_deg_dSupp_le T hT chosen hDP.valid_chosen huf
    omega
  exact ⟨s8, _, he_all, hinv_8, hvars_pres, hsteps_le⟩

lemma emit_inner_run (hIn : IsTreeInput T s0) (hDP : DPResult T hT s0 s2 chosen) (v : Fin n) (hvf : isFree T hT v = false)
    (pivs0 : List (Fin n)) (s : State)
    (hinv : EmitStateInv T hT s0 s2 chosen pivs0 s)
    (hv_eq : s.var rV = (v.1 : ℤ)) (hi_eq : s.var rI = (v.1 : ℤ))
    (hp_eq : s.var rP = s0.arr aOff v.1) (hend_eq : s.var rEnd = s0.arr aOff (v.1 + 1)) :
    ∃ pivs1 s1 steps, Exec stmtEmitInner s s1 steps ∧
      EmitStateInv T hT s0 s2 chosen (pivs0 ++ pivs1) s1 ∧
      pivs1.Nodup ∧
      (∀ u : Fin n, u ∈ pivs1 ↔ u ∈ children T hT v ∧ isFree T hT u = true ∧ u ≠ chosen v) ∧
      s1.var rI = (v.1 : ℤ) ∧
      steps ≤ 60 * (T.neighborFinset v).card + 240 * emitWeightAt T hT chosen v + 10 := by
  let P : State → Prop := fun st =>
    ∃ pivs1 : List (Fin n),
      EmitStateInv T hT s0 s2 chosen (pivs0 ++ pivs1) st ∧
      pivs1.Nodup ∧
      st.var rV = (v.1 : ℤ) ∧ st.var rI = (v.1 : ℤ) ∧
      s0.arr aOff v.1 ≤ st.var rP ∧ st.var rP ≤ s0.arr aOff (v.1 + 1) ∧
      st.var rEnd = s0.arr aOff (v.1 + 1) ∧
      (∀ u : Fin n, u ∈ pivs1 ↔
        u ∈ seenNbrs T hT s0 v (st.var rP).toNat ∧ u ≠ parent T hT v ∧
        isFree T hT u = true ∧ u ≠ chosen v)
  let remEmitIn : ℕ → ℕ := fun p =>
    ∑ u ∈ (T.neighborFinset v \ seenNbrs T hT s0 v p).filter
      (fun u => u ≠ parent T hT v ∧ isFree T hT u = true ∧ u ≠ chosen v),
      (weight T hT u + weight T hT (chosen v))
  let Φ : State → ℕ := fun st => offHi s0 v - (st.var rP).toNat
  let bud : State → ℕ := fun st =>
    60 * (offHi s0 v - (st.var rP).toNat) + 240 * remEmitIn (st.var rP).toNat + 10
  have hp0_nat : (s.var rP).toNat = offLo s0 v := by rw [hp_eq]; rfl
  have hP0 : P s := ⟨[], by simpa using hinv, List.nodup_nil, hv_eq, hi_eq,
    by rw [hp_eq], by rw [hp_eq]; exact hIn.2.2.2.2.2.1 v, hend_eq,
    by rw [hp0_nat, seenNbrs_lo]; simp⟩
  have hrun := exec_while_potential (.lt (.var rP) (.var rEnd)) emitInnerBody P Φ bud
    (by intro st _ _; simp only [bud, condCost, exprCost]; omega)
    (by
      intro st ⟨pivs1, hst_inv, hnodup, hst_v, hst_i, hplo, hphi, hst_end, hpiv_iff⟩ hcond
      have hplt : st.var rP < st.var rEnd := by simpa [evalExpr] using evalCond_lt_true.mp hcond
      rw [hst_end] at hplt
      have hp_nonneg : 0 ≤ st.var rP := le_trans (offLo_nonneg T s0 hIn v) hplo
      set p := (st.var rP).toNat
      have hp_cast : (p : ℤ) = st.var rP := Int.toNat_of_nonneg hp_nonneg
      have hp_lo : offLo s0 v ≤ p := Int.toNat_le_toNat hplo
      have hp_hi : p < offHi s0 v := by
        have h1 : (offHi s0 v : ℤ) = s0.arr aOff (v.1 + 1) := offHi_cast T s0 hIn v
        omega
      set u := nbrAt T hT s0 p
      have hu_val : (u.1 : ℤ) = s0.arr aNbr p := nbrAt_val T hT s0 hIn hp_lo hp_hi
      have hu_adj : T.Adj v u := nbrAt_adj T hT s0 hIn hp_lo hp_hi
      have hu_not_seen : u ∉ seenNbrs T hT s0 v p := nbrAt_not_mem_seenNbrs T hT s0 hIn hp_lo hp_hi
      have hu_in_nbr : u ∈ T.neighborFinset v := nbrAt_mem_neighborFinset T hT s0 hIn hp_lo hp_hi
      let st1 := st.setVar rU (st.arr aNbr p)
      have he1 : Exec (.assign rU (.read aNbr (.var rP))) st st1 3 := by
        simpa [st1, evalExpr, exprCost, p] using Exec.assign rU (.read aNbr (.var rP)) st
      have hst1_u : st1.var rU = (u.1 : ℤ) := by
        rw [setVar_var, if_pos rfl, hst_inv.pres.2.2, ← hu_val]
      have hst1_v : st1.var rV = (v.1 : ℤ) := by simp [st1, setVar_var, hst_v]
      have hst1_par : st1.arr aParent v.1 = ((parent T hT v).1 : ℤ) := by
        rw [setVar_arr, hst_inv.par_eq, hDP.par_eq v]
      have hst1_free : st1.arr aIsFree u.1 = (if isFree T hT u = true then 1 else 0) := by
        rw [setVar_arr, hst_inv.free_eq, hDP.free_eq u]
      have hst1_ch : st1.arr aChosen v.1 = ((chosen v).1 : ℤ) := by
        rw [setVar_arr, hst_inv.ch_eq, hDP.chosen_arr v hvf]
      have hinv1 : EmitStateInv T hT s0 s2 chosen (pivs0 ++ pivs1) st1 := {
        pres := preservesInput_setVar hst_inv.pres (by decide) _
        par_eq := hst_inv.par_eq
        free_eq := hst_inv.free_eq
        wt_eq := hst_inv.wt_eq
        ch_eq := hst_inv.ch_eq
        k_eq := by simp [st1, setVar_var, hst_inv.k_eq]
        ptr_nonneg := by simp [st1, setVar_var, hst_inv.ptr_nonneg]
        off_zero := hst_inv.off_zero
        off_nonneg := hst_inv.off_nonneg
        off_mono := hst_inv.off_mono
        off_last := by rw [setVar_arr, setVar_var, if_neg (by decide)]; exact hst_inv.off_last
        entries_ok := hst_inv.entries_ok
        decode_eq := hst_inv.decode_eq
      }
      have hsdiff_eq : T.neighborFinset v \ seenNbrs T hT s0 v (p + 1) =
          (T.neighborFinset v \ seenNbrs T hT s0 v p).erase u := by
        rw [seenNbrs_succ T hT s0 hp_lo]
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      by_cases hcond_u : u ≠ parent T hT v ∧ isFree T hT u = true ∧ u ≠ chosen v
      · obtain ⟨hup, huf, hne_ch⟩ := hcond_u
        have huch : u ∈ children T hT v := (mem_children_iff_adj T hT).mpr ⟨hu_adj, hup⟩
        have hct : evalCond st1 (.and (.not (.eq (.var rU) (.read aParent (.var rV))))
            (.and (.eq (.read aIsFree (.var rU)) (.const 1))
                  (.not (.eq (.var rU) (.read aChosen (.var rV)))))) = true := by
          have h1 : (u.1 : ℤ) ≠ ((parent T hT v).1 : ℤ) := fun h => hup (Fin.ext (by omega))
          have h2 : (u.1 : ℤ) ≠ ((chosen v).1 : ℤ) := fun h => hne_ch (Fin.ext (by omega))
          simp [evalCond, evalExpr, hst1_u, hst1_v, hst1_par, hst1_free, hst1_ch, h1, h2, huf]
        obtain ⟨st2, t_pair, he_pair, hinv2, hvars2, ht_pair⟩ :=
          emit_push_pair T hT s0 s2 chosen hIn hDP v u hvf huch huf hne_ch (pivs0 ++ pivs1) st1 hinv1 hst1_v hst1_u
        let st3 := st2.setVar rP ((p + 1 : ℕ) : ℤ)
        have he_p : Exec (.assign rP (.add (.var rP) (.const 1))) st2 st3 4 := by
          have h1 : st2.var rP = (p : ℤ) := by
            rw [hvars2 rP (by decide) (by decide) (by decide)]; simp [st1, setVar_var, hp_cast]
          have h2 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rP (.add (.var rP) (.const 1)) st2
          simp only [evalExpr, exprCost, h1, h2] at he
          exact he
        have he_body : Exec emitInnerBody st st3 _ := Exec.seq he1 (Exec.seq (Exec.iteTrue hct he_pair) he_p)
        have hp3 : (st3.var rP).toNat = p + 1 := by simp [st3, setVar_var]
        have hrem_drop : remEmitIn p = (weight T hT u + weight T hT (chosen v)) + remEmitIn (p + 1) := by
          unfold remEmitIn
          have hu_in_f : u ∈ (T.neighborFinset v \ seenNbrs T hT s0 v p).filter
              (fun w => w ≠ parent T hT v ∧ isFree T hT w = true ∧ w ≠ chosen v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_in_nbr, hu_not_seen⟩, hup, huf, hne_ch⟩
          rw [hsdiff_eq, Finset.filter_erase]
          exact (Finset.add_sum_erase _ _ hu_in_f).symm
        have hinv3 : EmitStateInv T hT s0 s2 chosen (pivs0 ++ (pivs1 ++ [u])) st3 := by
          rw [← List.append_assoc]
          exact {
            pres := preservesInput_setVar hinv2.pres (by decide) _
            par_eq := hinv2.par_eq
            free_eq := hinv2.free_eq
            wt_eq := hinv2.wt_eq
            ch_eq := hinv2.ch_eq
            k_eq := by simp [st3, setVar_var, hinv2.k_eq]
            ptr_nonneg := by simp [st3, setVar_var, hinv2.ptr_nonneg]
            off_zero := hinv2.off_zero
            off_nonneg := hinv2.off_nonneg
            off_mono := hinv2.off_mono
            off_last := by rw [setVar_arr, setVar_var, if_neg (by decide)]; exact hinv2.off_last
            entries_ok := hinv2.entries_ok
            decode_eq := hinv2.decode_eq
          }
        have hnodup3 : (pivs1 ++ [u]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton u, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          intro hab; subst hab
          exact hu_not_seen ((hpiv_iff u).mp ha).1
        have hP3 : P st3 := ⟨pivs1 ++ [u], hinv3, hnodup3,
          by simp [st3, setVar_var, hvars2 rV (by decide) (by decide) (by decide), hst1_v],
          by simp [st3, setVar_var, hvars2 rI (by decide) (by decide) (by decide), st1, hst_i],
          by simp [st3, setVar_var]; have := offLo_cast T s0 hIn v; omega,
          by simp [st3, setVar_var]; have := offHi_cast T s0 hIn v; omega,
          by simp [st3, setVar_var, hvars2 rEnd (by decide) (by decide) (by decide), st1, hst_end],
          by
            intro w
            rw [hp3, seenNbrs_succ T hT s0 hp_lo, List.mem_append, List.mem_singleton,
                hpiv_iff w, Finset.mem_insert]
            constructor
            · rintro (h | rfl)
              · exact ⟨Or.inr h.1, h.2⟩
              · exact ⟨Or.inl rfl, hup, huf, hne_ch⟩
            · rintro ⟨rfl | hs, hrest⟩
              · exact Or.inr rfl
              · exact Or.inl ⟨hs, hrest⟩⟩
        have hw_pos : 1 ≤ weight T hT u + weight T hT (chosen v) := by
          have := (weight_pos_and_le_sub T hT u).1; omega
        refine ⟨st3, _, he_body, hP3, ?_, ?_⟩
        · simp only [Φ, hp3]; omega
        · have hbst : bud st = 60 * (offHi s0 v - p) + 240 * remEmitIn p + 10 := rfl
          rw [hbst]; simp only [bud, hp3, condCost, exprCost]; omega
      · -- Skip u!
        have hcf : evalCond st1 (.and (.not (.eq (.var rU) (.read aParent (.var rV))))
            (.and (.eq (.read aIsFree (.var rU)) (.const 1))
                  (.not (.eq (.var rU) (.read aChosen (.var rV)))))) = false := by
          simp only [evalCond, evalExpr, hst1_u, hst1_v, Int.toNat_natCast, hst1_par, hst1_free, hst1_ch]
          by_cases h1 : u = parent T hT v
          · simp [h1]
          · by_cases h2 : isFree T hT u = true
            · have h3 : u = chosen v := by
                by_contra hne; exact hcond_u ⟨h1, h2, hne⟩
              simp [h2, h3]
            · simp [h2]
        let st2 := st1.setVar rP ((p + 1 : ℕ) : ℤ)
        have he_p : Exec (.assign rP (.add (.var rP) (.const 1))) st1 st2 4 := by
          have h1 : st1.var rP = (p : ℤ) := by simp [st1, setVar_var, hp_cast]
          have h2 : (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rP (.add (.var rP) (.const 1)) st1
          simp only [evalExpr, exprCost, h1, h2] at he
          exact he
        have he_body : Exec emitInnerBody st st2 _ := Exec.seq he1 (Exec.seq (Exec.iteFalse hcf (Exec.skip st1)) he_p)
        have hp2 : (st2.var rP).toNat = p + 1 := by simp [st2, setVar_var]
        have hrem_eq : remEmitIn (p + 1) = remEmitIn p := by
          unfold remEmitIn
          rw [hsdiff_eq, Finset.filter_erase, Finset.erase_eq_of_notMem]
          intro hm
          exact hcond_u (Finset.mem_filter.mp hm).2
        have hinv2 : EmitStateInv T hT s0 s2 chosen (pivs0 ++ pivs1) st2 := {
          pres := preservesInput_setVar hinv1.pres (by decide) _
          par_eq := hinv1.par_eq
          free_eq := hinv1.free_eq
          wt_eq := hinv1.wt_eq
          ch_eq := hinv1.ch_eq
          k_eq := by simp [st2, setVar_var, hinv1.k_eq]
          ptr_nonneg := by simp [st2, setVar_var, hinv1.ptr_nonneg]
          off_zero := hinv1.off_zero
          off_nonneg := hinv1.off_nonneg
          off_mono := hinv1.off_mono
          off_last := by rw [setVar_arr, setVar_var, if_neg (by decide)]; exact hinv1.off_last
          entries_ok := hinv1.entries_ok
          decode_eq := hinv1.decode_eq
        }
        have hP2 : P st2 := ⟨pivs1, hinv2, hnodup,
          by simp [st2, setVar_var, hst1_v],
          by simp [st2, st1, setVar_var, hst_i],
          by simp [st2, setVar_var]; have := offLo_cast T s0 hIn v; omega,
          by simp [st2, setVar_var]; have := offHi_cast T s0 hIn v; omega,
          by simp [st2, st1, setVar_var, hst_end],
          by
            intro w
            rw [hp2, seenNbrs_succ T hT s0 hp_lo, hpiv_iff w, Finset.mem_insert]
            constructor
            · intro h; exact ⟨Or.inr h.1, h.2⟩
            · rintro ⟨rfl | hs, hrest⟩
              · exact absurd hrest hcond_u
              · exact ⟨hs, hrest⟩⟩
        refine ⟨st2, _, he_body, hP2, ?_, ?_⟩
        · simp only [Φ, hp2]; omega
        · have hbst : bud st = 60 * (offHi s0 v - p) + 240 * remEmitIn p + 10 := rfl
          rw [hbst]; simp only [bud, hp2, hrem_eq, condCost, exprCost]; omega)
    s hP0
  obtain ⟨s1, steps, hexec, ⟨pivs1, hinv1, hnodup1, _, hs1_i, _, hphi1, hs1_end, hpiv1⟩, hfalse, hsteps⟩ := hrun
  have hp1_eq : (s1.var rP).toNat = offHi s0 v := by
    have hnot : ¬ s1.var rP < s1.var rEnd := by simpa [evalExpr] using evalCond_lt_false.mp hfalse
    rw [hs1_end] at hnot
    have heq : s1.var rP = s0.arr aOff (v.1 + 1) := by omega
    rw [heq]; rfl
  have hpiv_final : ∀ u : Fin n, u ∈ pivs1 ↔ u ∈ children T hT v ∧ isFree T hT u = true ∧ u ≠ chosen v := by
    intro u
    rw [hpiv1 u, hp1_eq, seenNbrs_hi T hT s0 hIn v, SimpleGraph.mem_neighborFinset, mem_children_iff_adj]
    tauto
  have hbud0 : bud s = 60 * (T.neighborFinset v).card + 240 * emitWeightAt T hT chosen v + 10 := by
    simp only [bud, hp0_nat, offHi_sub_offLo_eq_deg T hT s0 hIn v]
    congr 2
    unfold remEmitIn emitWeightAt
    rw [seenNbrs_lo, Finset.sdiff_empty, if_pos hvf]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, mem_children_iff_adj]
    tauto
  rw [hbud0] at hsteps
  exact ⟨pivs1, s1, steps, hexec, hinv1, hnodup1, hpiv_final, hs1_i, hsteps⟩

lemma verify_emit (hIn : IsTreeInput T s0) (hDP : DPResult T hT s0 s2 chosen) :
    ∃ s3 steps, Exec stmtEmit s2 s3 steps ∧ IsNullSpaceBasis T s3 ∧ steps ≤ 1500 * n := by
  -- Initial 3 statements
  let st1 := s2.setVar rK 0
  let st2 := st1.setVar rOutPtr 0
  let st3 := st2.setArr aOutOff 0 0
  have he1 : Exec (.assign rK (.const 0)) s2 st1 2 := by
    simpa [st1, evalExpr, exprCost] using Exec.assign rK (.const 0) s2
  have he2 : Exec (.assign rOutPtr (.const 0)) st1 st2 2 := by
    simpa [st2, evalExpr, exprCost] using Exec.assign rOutPtr (.const 0) st1
  have he3 : Exec (.write aOutOff (.const 0) (.const 0)) st2 st3 3 := by
    simpa [st3, evalExpr, exprCost] using Exec.write aOutOff (.const 0) (.const 0) st2
  have hinv3 : EmitStateInv T hT s0 s2 chosen [] st3 := {
    pres := preservesInput_setArr (preservesInput_setVar (preservesInput_setVar hDP.pres (by decide) _)
      (by decide) _) (by decide) (by decide) _ _
    par_eq := by funext j; simp [st3, st2, st1, setArr_arr, setVar_arr]
    free_eq := by funext j; simp [st3, st2, st1, setArr_arr, setVar_arr]
    wt_eq := by funext j; simp [st3, st2, st1, setArr_arr, setVar_arr]
    ch_eq := by funext j; simp [st3, st2, st1, setArr_arr, setVar_arr]
    k_eq := by simp [st3, st2, st1, setArr_var, setVar_var]
    ptr_nonneg := by simp [st3, st2, setArr_var, setVar_var]
    off_zero := by simp [st3, setArr_arr]
    off_nonneg := by
      intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simp [st3, setArr_arr]
    off_mono := by intro i hi; simp at hi
    off_last := by simp [st3, st2, setArr_arr, setArr_var, setVar_var]
    entries_ok := by intro i hi; simp at hi
    decode_eq := by intro i hi; simp at hi
  }
  -- Root if-branch
  have hroot_step : ∃ pivs_r st4 t_r,
      Exec (.ite (.eq (.read aIsFree (.const 0)) (.const 1)) (seqList [
        .write aStkV (.const 0) (.const 0),
        .write aStkS (.const 0) (.const 1),
        .assign rSp (.const 1),
        stmtDrainStack,
        .assign rK (.add (.var rK) (.const 1)),
        .write aOutOff (.var rK) (.var rOutPtr)
      ]) .skip) st3 st4 t_r ∧
      EmitStateInv T hT s0 s2 chosen pivs_r st4 ∧
      pivs_r.Nodup ∧
      (∀ u : Fin n, u ∈ pivs_r ↔ u = r0 T hT ∧ isFree T hT (r0 T hT) = true) ∧
      t_r ≤ 180 * (if isFree T hT (r0 T hT) = true then weight T hT (r0 T hT) else 0) + 50 := by
    by_cases hr0 : isFree T hT (r0 T hT) = true
    · have hct : evalCond st3 (.eq (.read aIsFree (.const 0)) (.const 1)) = true := by
        have h1 : st3.arr aIsFree 0 = 1 := by
          rw [hinv3.free_eq]
          have h0 := hDP.free_eq (r0 T hT)
          rw [hr0, if_pos rfl] at h0
          exact h0
        simp [evalCond, evalExpr, h1]
      obtain ⟨st4, t_b, he_b, hinv4, ht_b⟩ := emit_push_root T hT s0 s2 chosen hIn hDP st3 hr0 hinv3
      refine ⟨[r0 T hT], st4, _, Exec.iteTrue hct he_b, hinv4, List.nodup_singleton _, ?_, ?_⟩
      · intro u; simp [hr0]
      · simp only [if_pos hr0, condCost, exprCost]; omega
    · have hrf : isFree T hT (r0 T hT) = false := Bool.eq_false_iff.mpr hr0
      have hcf : evalCond st3 (.eq (.read aIsFree (.const 0)) (.const 1)) = false := by
        have h1 : st3.arr aIsFree 0 = 0 := by
          rw [hinv3.free_eq]
          have h0 := hDP.free_eq (r0 T hT)
          rw [hrf] at h0
          simpa [r0] using h0
        simp [evalCond, evalExpr, h1]
      refine ⟨[], st3, _, Exec.iteFalse hcf (Exec.skip st3), hinv3, List.nodup_nil, ?_, ?_⟩
      · intro u; simp [hr0]
      · simp only [if_neg hr0, condCost, exprCost]; omega
  obtain ⟨pivs_r, st4, t_r, he_r, hinv4, hnodup_r, hpiv_r, ht_r⟩ := hroot_step
  let st5 := st4.setVar rI 0
  have he5 : Exec (.assign rI (.const 0)) st4 st5 2 := by
    simpa [st5, evalExpr, exprCost] using Exec.assign rI (.const 0) st4
  -- Outer loop i = 0 .. n-1
  let P_out : State → Prop := fun st =>
    ∃ pivs : List (Fin n),
      EmitStateInv T hT s0 s2 chosen pivs st ∧
      pivs.Nodup ∧
      0 ≤ st.var rI ∧ st.var rI ≤ (n : ℤ) ∧
      (∀ u : Fin n, u ∈ pivs ↔
        (u = r0 T hT ∧ isFree T hT (r0 T hT) = true) ∨
        (u ≠ r0 T hT ∧ (parent T hT u).1 < (st.var rI).toNat ∧
         isFree T hT u = true ∧ u ≠ chosen (parent T hT u)))
  let remOut : ℕ → ℕ := fun k =>
    ∑ v ∈ Finset.univ.filter (fun v : Fin n => k ≤ v.1),
      (80 + 60 * (T.neighborFinset v).card + 240 * emitWeightAt T hT chosen v)
  let Φ_out : State → ℕ := fun st => n - (st.var rI).toNat
  let bud_out : State → ℕ := fun st => remOut (st.var rI).toNat + 10
  have hP5 : P_out st5 := ⟨pivs_r,
    { pres := preservesInput_setVar hinv4.pres (by decide) _
      par_eq := hinv4.par_eq
      free_eq := hinv4.free_eq
      wt_eq := hinv4.wt_eq
      ch_eq := hinv4.ch_eq
      k_eq := by simp [st5, setVar_var, hinv4.k_eq]
      ptr_nonneg := by simp [st5, setVar_var, hinv4.ptr_nonneg]
      off_zero := hinv4.off_zero
      off_nonneg := hinv4.off_nonneg
      off_mono := hinv4.off_mono
      off_last := by simp [st5, setVar_var, setVar_arr, hinv4.off_last]
      entries_ok := hinv4.entries_ok
      decode_eq := hinv4.decode_eq },
    hnodup_r, by simp [st5, setVar_var], by simp [st5, setVar_var],
    by intro u; simp [st5, setVar_var, hpiv_r u]⟩
  have houter := exec_while_potential (.lt (.var rI) (.var rN)) emitOuterBody P_out Φ_out bud_out
    (by intro st _ _; simp only [bud_out, condCost, exprCost]; omega)
    (by
      intro st ⟨pivs, hst_inv, hnodup, hi_nn, hi_le, hpiv_iff⟩ hcond
      have hilt : st.var rI < st.var rN := by simpa [evalExpr] using evalCond_lt_true.mp hcond
      rw [hst_inv.pres.1, hIn.1] at hilt
      set i := (st.var rI).toNat
      have hi_cast : (i : ℤ) = st.var rI := Int.toNat_of_nonneg hi_nn
      have hi_lt : i < n := by omega
      let v : Fin n := ⟨i, hi_lt⟩
      let s_v := st.setVar rV (v.1 : ℤ)
      have he_v : Exec (.assign rV (.var rI)) st s_v 2 := by
        simpa [s_v, evalExpr, exprCost, v, hi_cast] using Exec.assign rV (.var rI) st
      have hrem_drop : remOut i =
          (80 + 60 * (T.neighborFinset v).card + 240 * emitWeightAt T hT chosen v) + remOut (i + 1) := by
        unfold remOut
        have hf : (Finset.univ.filter (fun w : Fin n => i ≤ w.1)) =
            insert v (Finset.univ.filter (fun w : Fin n => i + 1 ≤ w.1)) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, v]
          omega
        have hnot : v ∉ Finset.univ.filter (fun w : Fin n => i + 1 ≤ w.1) := by simp [v]
        rw [hf, Finset.sum_insert hnot]
      by_cases hvf : isFree T hT v = false
      · have hct : evalCond s_v (.eq (.read aIsFree (.var rV)) (.const 0)) = true := by
          have h1 : s_v.var rV = (v.1 : ℤ) := by simp [s_v, setVar_var]
          have h2 : s_v.arr aIsFree v.1 = 0 := by
            rw [setVar_arr, hst_inv.free_eq, hDP.free_eq v]; simp [hvf]
          simp [evalCond, evalExpr, h1, h2]
        let s_p := s_v.setVar rP (s0.arr aOff v.1)
        let s_e := s_p.setVar rEnd (s0.arr aOff (v.1 + 1))
        have he_p : Exec (.assign rP (.read aOff (.var rV))) s_v s_p 3 := by
          have h1 : s_v.var rV = (v.1 : ℤ) := by simp [s_v, setVar_var]
          have h2 : s_v.arr aOff v.1 = s0.arr aOff v.1 := by simp [s_v, setVar_arr, hst_inv.pres.2.1]
          simpa [s_p, evalExpr, exprCost, h1, h2] using Exec.assign rP (.read aOff (.var rV)) s_v
        have he_e : Exec (.assign rEnd (.read aOff (.add (.var rV) (.const 1)))) s_p s_e 5 := by
          have h1 : s_p.var rV = (v.1 : ℤ) := by simp [s_p, s_v, setVar_var]
          have h2 : ((v.1 : ℤ) + 1).toNat = v.1 + 1 := by omega
          have h3 : s_p.arr aOff (v.1 + 1) = s0.arr aOff (v.1 + 1) := by
            simp [s_p, s_v, setVar_arr, hst_inv.pres.2.1]
          simpa [s_e, evalExpr, exprCost, h1, h2, h3] using
            Exec.assign rEnd (.read aOff (.add (.var rV) (.const 1))) s_p
        have hinv_e : EmitStateInv T hT s0 s2 chosen pivs s_e := {
          pres := preservesInput_setVar (preservesInput_setVar (preservesInput_setVar hst_inv.pres
            (by decide) _) (by decide) _) (by decide) _
          par_eq := hst_inv.par_eq
          free_eq := hst_inv.free_eq
          wt_eq := hst_inv.wt_eq
          ch_eq := hst_inv.ch_eq
          k_eq := by simp [s_e, s_p, s_v, setVar_var, hst_inv.k_eq]
          ptr_nonneg := by simp [s_e, s_p, s_v, setVar_var, hst_inv.ptr_nonneg]
          off_zero := hst_inv.off_zero
          off_nonneg := hst_inv.off_nonneg
          off_mono := hst_inv.off_mono
          off_last := by simp [s_e, s_p, s_v, setVar_var, setVar_arr, hst_inv.off_last]
          entries_ok := hst_inv.entries_ok
          decode_eq := hst_inv.decode_eq
        }
        obtain ⟨pivs1, s_in, t_in, he_in, hinv_in, hnodup1, hpiv1, hsi_in, ht_in⟩ :=
          emit_inner_run T hT s0 s2 chosen hIn hDP v hvf pivs s_e hinv_e
            (by simp [s_e, s_p, s_v, setVar_var])
            (by simp [s_e, s_p, s_v, setVar_var, v, hi_cast])
            (by simp [s_e, s_p, setVar_var])
            (by simp [s_e, setVar_var])
        let s_next := s_in.setVar rI ((i + 1 : ℕ) : ℤ)
        have he_inc : Exec (.assign rI (.add (.var rI) (.const 1))) s_in s_next 4 := by
          have h1 : (v.1 : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by simp [v]
          have he := Exec.assign rI (.add (.var rI) (.const 1)) s_in
          simp only [evalExpr, exprCost, hsi_in, h1] at he
          exact he
        have he_body : Exec emitOuterBody st s_next _ := Exec.seq he_v (Exec.seq (Exec.iteTrue hct (Exec.seq he_p (Exec.seq he_e he_in))) he_inc)
        have hnodup_all : (pivs ++ pivs1).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnodup, hnodup1, fun a ha b hb => ?_⟩
          intro hab; subst hab
          have h1 := (hpiv1 a).mp hb
          have ha_mem := (mem_children_iff T hT).mp h1.1
          have h2 := (hpiv_iff a).mp ha
          rcases h2 with ⟨ha0, _⟩ | ⟨_, hpar_lt, _, _⟩
          · exact ha_mem.1 ha0
          · rw [ha_mem.2] at hpar_lt; simp [v] at hpar_lt
        have hinv_next : EmitStateInv T hT s0 s2 chosen (pivs ++ pivs1) s_next := {
          pres := preservesInput_setVar hinv_in.pres (by decide) _
          par_eq := hinv_in.par_eq
          free_eq := hinv_in.free_eq
          wt_eq := hinv_in.wt_eq
          ch_eq := hinv_in.ch_eq
          k_eq := by simp [s_next, setVar_var, hinv_in.k_eq]
          ptr_nonneg := by simp [s_next, setVar_var, hinv_in.ptr_nonneg]
          off_zero := hinv_in.off_zero
          off_nonneg := hinv_in.off_nonneg
          off_mono := hinv_in.off_mono
          off_last := by rw [setVar_arr, setVar_var, if_neg (by decide)]; exact hinv_in.off_last
          entries_ok := hinv_in.entries_ok
          decode_eq := hinv_in.decode_eq
        }
        have hi_next : (s_next.var rI).toNat = i + 1 := by simp [s_next, setVar_var]
        have hP_next : P_out s_next := ⟨pivs ++ pivs1, hinv_next, hnodup_all,
          by simp [s_next, setVar_var]; omega, by simp [s_next, setVar_var]; omega,
          by
            intro u
            rw [hi_next, List.mem_append, hpiv_iff u, hpiv1 u, mem_children_iff]
            constructor
            · rintro (h | ⟨⟨hu0, hpu⟩, huf, hne⟩)
              · rcases h with h0 | ⟨hu0, hlt, hrest⟩
                · exact Or.inl h0
                · exact Or.inr ⟨hu0, by omega, hrest⟩
              · right; rw [hpu]; exact ⟨hu0, by simp [v], huf, hne⟩
            · rintro (h0 | ⟨hu0, hlt, huf, hne⟩)
              · exact Or.inl (Or.inl h0)
              · by_cases hlt' : (parent T hT u).1 < i
                · exact Or.inl (Or.inr ⟨hu0, hlt', huf, hne⟩)
                · have hpeq : parent T hT u = v := Fin.ext (by simp [v]; omega)
                  rw [hpeq] at hne
                  exact Or.inr ⟨⟨hu0, hpeq⟩, huf, hne⟩⟩
        refine ⟨s_next, _, he_body, hP_next, ?_, ?_⟩
        · simp only [Φ_out, hi_next]; omega
        · have hbst : bud_out st = remOut i + 10 := rfl
          rw [hbst]; simp only [bud_out, hi_next, condCost, exprCost]; omega
      · have hvt : isFree T hT v = true := Bool.eq_true_of_not_eq_false hvf
        have hcf : evalCond s_v (.eq (.read aIsFree (.var rV)) (.const 0)) = false := by
          have h1 : s_v.var rV = (v.1 : ℤ) := by simp [s_v, setVar_var]
          have h2 : s_v.arr aIsFree v.1 = 1 := by
            rw [setVar_arr, hst_inv.free_eq, hDP.free_eq v]; simp [hvt]
          simp [evalCond, evalExpr, h1, h2]
        let s_next := s_v.setVar rI ((i + 1 : ℕ) : ℤ)
        have he_inc : Exec (.assign rI (.add (.var rI) (.const 1))) s_v s_next 4 := by
          have h1 : s_v.var rI = (i : ℤ) := by simp [s_v, setVar_var, hi_cast]
          have h2 : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by omega
          have he := Exec.assign rI (.add (.var rI) (.const 1)) s_v
          simp only [evalExpr, exprCost, h1, h2] at he
          exact he
        have he_body : Exec emitOuterBody st s_next _ := Exec.seq he_v (Exec.seq (Exec.iteFalse hcf (Exec.skip s_v)) he_inc)
        have hi_next : (s_next.var rI).toNat = i + 1 := by simp [s_next, setVar_var]
        have hinv_next : EmitStateInv T hT s0 s2 chosen pivs s_next := {
          pres := preservesInput_setVar (preservesInput_setVar hst_inv.pres (by decide) _) (by decide) _
          par_eq := hst_inv.par_eq
          free_eq := hst_inv.free_eq
          wt_eq := hst_inv.wt_eq
          ch_eq := hst_inv.ch_eq
          k_eq := by simp [s_next, s_v, setVar_var, hst_inv.k_eq]
          ptr_nonneg := by simp [s_next, s_v, setVar_var, hst_inv.ptr_nonneg]
          off_zero := hst_inv.off_zero
          off_nonneg := hst_inv.off_nonneg
          off_mono := hst_inv.off_mono
          off_last := by simp [s_next, s_v, setVar_var, setVar_arr, hst_inv.off_last]
          entries_ok := hst_inv.entries_ok
          decode_eq := hst_inv.decode_eq
        }
        have hP_next : P_out s_next := ⟨pivs, hinv_next, hnodup,
          by simp [s_next, setVar_var]; omega, by simp [s_next, setVar_var]; omega,
          by
            intro u
            rw [hi_next, hpiv_iff u]
            constructor
            · rintro (h0 | ⟨hu0, hlt, hrest⟩)
              · exact Or.inl h0
              · exact Or.inr ⟨hu0, by omega, hrest⟩
            · rintro (h0 | ⟨hu0, hlt, huf, hne⟩)
              · exact Or.inl h0
              · by_cases hlt' : (parent T hT u).1 < i
                · exact Or.inr ⟨hu0, hlt', huf, hne⟩
                · exfalso
                  have hpeq : parent T hT u = v := Fin.ext (by simp [v]; omega)
                  have huch : u ∈ children T hT v := (mem_children_iff T hT).mpr ⟨hu0, hpeq⟩
                  have huf2 := (isFree_true_iff T hT v).mp hvt u huch
                  simp [huf] at huf2⟩
        refine ⟨s_next, _, he_body, hP_next, ?_, ?_⟩
        · simp only [Φ_out, hi_next]; omega
        · have hbst : bud_out st = remOut i + 10 := rfl
          rw [hbst]; simp only [bud_out, hi_next, condCost, exprCost]; omega)
    st5 hP5
  obtain ⟨s3, t_out, he_out, ⟨pivs, hinv3', hnodup3, hi_nn3, hi_le3, hpiv3⟩, hfalse3, ht_out⟩ := houter
  have he_full := Exec.seq he1 (Exec.seq he2 (Exec.seq he3 (Exec.seq he_r (Exec.seq he5 he_out))))
  have hi_eq_n : (s3.var rI).toNat = n := by
    have hnot : ¬ s3.var rI < s3.var rN := by simpa [evalExpr] using evalCond_lt_false.mp hfalse3
    rw [hinv3'.pres.1, hIn.1] at hnot
    omega
  have hpiv_set_iff : ∀ u : Fin n, u ∈ pivs ↔ u ∈ pivotSet T hT chosen := by
    intro u
    rw [hpiv3 u, hi_eq_n, mem_pivotSet_iff]
    simp [(parent T hT u).2]
  -- Build IsNullSpaceBasis T s3!
  have hk_nn : 0 ≤ s3.var rK := by rw [hinv3'.k_eq]; omega
  have hk_nat : (s3.var rK).toNat = pivs.length := by rw [hinv3'.k_eq]; simp
  have hbasis : IsNullSpaceBasis T s3 := by
    refine ⟨hk_nn, ?_⟩
    dsimp only
    rw [hk_nat]
    refine ⟨hinv3'.off_zero, hinv3'.off_nonneg, hinv3'.off_mono, hinv3'.entries_ok, ?_, ?_, ?_⟩
    · intro i
      rw [hinv3'.decode_eq i.1 i.2]
      exact basisVec_in_ker T hT chosen hDP.valid_chosen ((hpiv_set_iff _).mp (List.getElem_mem i.2))
    · -- LinearIndependent from equivalence with pivotSet
      let e : Fin pivs.length → pivotSet T hT chosen :=
        fun i => ⟨pivs[i.1], (hpiv_set_iff _).mp (List.getElem_mem i.2)⟩
      have he_inj : Function.Injective e := by
        intro i j hij
        have hval : pivs[i.1] = pivs[j.1] := congr_arg Subtype.val hij
        exact (List.nodup_iff_injective_getElem.mp hnodup3) (by simpa using hval)
      have hli := (basisVec_linearIndependent T hT chosen hDP.valid_chosen).comp e he_inj
      have hfun : (fun i : Fin pivs.length => decodeVec n s3 i.1) =
          (fun j : pivotSet T hT chosen => basisVec T hT chosen j.1) ∘ e := by
        funext i
        exact hinv3'.decode_eq i.1 i.2
      rw [hfun]
      exact hli
    · intro x hx
      rw [basisVec_span T hT chosen hDP.valid_chosen hx]
      apply Submodule.sum_mem
      intro u hu
      apply Submodule.smul_mem
      apply Submodule.subset_span
      have hu_in : u ∈ pivs := (hpiv_set_iff u).mpr hu
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu_in
      refine ⟨⟨idx, hidx⟩, ?_⟩
      dsimp only
      rw [hinv3'.decode_eq idx hidx, hget]
  -- Step bound!
  have hsteps_le : 2 + (2 + (3 + (t_r + (2 + t_out)))) ≤ 1500 * n := by
    have hi5 : (st5.var rI).toNat = 0 := by simp [st5, setVar_var]
    simp only [bud_out, hi5] at ht_out
    have hrem0 : remOut 0 =
        80 * n + 60 * (2 * (n - 1)) + 240 * ∑ v : Fin n, emitWeightAt T hT chosen v := by
      unfold remOut
      have hf : (Finset.univ.filter (fun v : Fin n => 0 ≤ v.1)) = Finset.univ := by ext v; simp
      rw [hf, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n 80,
          ← Finset.mul_sum, ← Finset.mul_sum, sum_card_neighborFinset T hT]
    rw [hrem0] at ht_out
    have htot := total_basis_weight_le T hT chosen hDP.valid_chosen
    have := pos_n T hT
    omega
  exact ⟨s3, _, he_full, hbasis, hsteps_le⟩

end VerifyEmit

/-! Section 5: Main theorem assembly -/

lemma main_proof :
    ∃ (prog_out : Stmt) (C : ℕ),
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree →
        ∀ (s0 : State),
          IsTreeInput T s0 →
          ∃ (s1 : State) (steps : ℕ),
            Exec prog_out s0 s1 steps ∧
            steps ≤ C * n ∧
            IsNullSpaceBasis T s1 := by
  refine ⟨prog, 2000, ?_⟩
  intro n T _ hT s0 hIn
  obtain ⟨s1, ord, t1, he1, hBFS, ht1⟩ := verify_bfs T hT s0 hIn
  obtain ⟨s2, chosen, t2, he2, hDP, ht2⟩ := verify_dp T hT s0 s1 ord hIn hBFS
  obtain ⟨s3, t3, he3, hBasis, ht3⟩ := verify_emit T hT s0 s2 chosen hIn hDP
  refine ⟨s3, t1 + (t2 + t3), Exec.seq he1 (Exec.seq he2 he3), by omega, hBasis⟩

end OMA.P_mo_253831_c3

theorem OMA.solution : type_of% @OMA.S_mo_253831_c3.main :=
  OMA.P_mo_253831_c3.main_proof
