import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3

-- Step WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.H3: hypothesis H3 of reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R3
-- Credit: @flash631
-- For k ≥ 4 and a connected graph with no four-cycle, a bound of k+3 on
-- the number of vertices of an induced path implies that the average size
-- of a largest independent neighborhood is at most k. Use k = P−3 in H3.
--
-- Credit: @akhtyamovpavel for R3 and its parent lemmas, @MrSeizy and @jagong-cmu
-- for path and neighborhood arguments, @mattdax for the minimal core and
-- @xor2k for the rooted argument. The two cases reuse my proofs cited below.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/216253

-- Radius-three proof begins here.
open SimpleGraph Finset

-- Terminal counts and the minimal violating set.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/436713 (via LTS Wiki)
-- Credit: @flash631
-- Credit: @MrSeizy and @jagong-cmu for the parent lemmas and definitions,
-- @mattdax for the minimal subgraph approach (desk note 3329244),
-- @xor2k and @akhtyamovpavel for the rooted counting argument cited below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.H2.lean

namespace WowCore.Weight

variable {α : Type} [DecidableEq α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19704db3c684f02a173e68f084babf65e07a0ec8/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R3.lean#L2805-L3485
-- Credit: @akhtyamovpavel, adapting @xor2k's rooted counting lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e31c6084e758b4f4fdf83b1fe7d9f4d49bcd7a3d/proofs/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H1.lean
-- Apache-2.0. The branch estimates and path concatenation below supply a terminal-dependent inequality.
variable (G : SimpleGraph α) (I : α → Finset α)

lemma splitWt (U S : Finset α) (v : α) :
    (I v ∩ (U ∪ S)).card ≤ (I v ∩ U).card + (I v ∩ S).card := by
  rw [inter_union_distrib_left]
  exact card_union_le _ _

lemma incoming [DecidableRel G.Adj] (h : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    {x : α} {S U : Finset α}
    (hs : ∀ y ∈ S, G.Adj x y) (hu : x ∉ U) :
    (∑ y ∈ S, (I y ∩ U).card) ≤ U.card := by
  calc
    _ ≤ ∑ y ∈ S, (U.filter (G.Adj y)).card := by
      apply sum_le_sum
      intro y _
      apply card_le_card
      intro v hv
      obtain ⟨m, u⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨u, hi.1 y v m⟩
    _ = ∑ v ∈ U, (S.filter (fun y => G.Adj y v)).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _v ∈ U, 1 := by
      apply sum_le_sum
      intro v mv
      apply card_le_one.mpr
      intro a ma b mb
      obtain ⟨aS,av⟩ := mem_filter.mp ma
      obtain ⟨bS,bv⟩ := mem_filter.mp mb
      exact h (show x ≠ v from fun e => hu (e.symm ▸ mv)) (hs a aS) av.symm (hs b bS) bv.symm
    _ = _ := by simp

lemma localOne (h : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) {y v : α} (hy : G.Adj y v)
    {T : Finset α} (ht : ∀ a ∈ T, G.Adj v a → a = y ∨ G.Adj y a) : (I v ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ma b mb
  obtain ⟨ai,at'⟩ := mem_inter.mp ma
  obtain ⟨bi,bt⟩ := mem_inter.mp mb
  by_contra ab
  rcases ht a at' (hi.1 v a ai) with rfl|ha <;> rcases ht b bt (hi.1 v b bi) with eb|hb
  · exact ab eb.symm
  · exact hi.2 v ai bi ab hb
  · subst b
    exact hi.2 v ai bi ab ha.symm
  · exact ab (h hy.ne ha (hi.1 v _ ai) hb (hi.1 v _ bi))

lemma terminal_drop {x y : α} {S U D : Finset α} {H : α → ℕ} {m : ℕ}
    (hu : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v)
    (hs : ∀ a ∈ S, G.Adj x a) (my : y ∈ S)
    (hd : D ⊆ U) (ha : ∀ v ∈ D, G.Adj y v)
    (hb : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ U) → n + m ≤ H (f (n-1)) + 2)) :
    (∀ v ∈ D, m + 1 ≤ H v) ∧ (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = y → f 1 ∈ D → (∀ i, 2 ≤ i → i < n → f i ∈ (U \ D)) → n + (m+1) ≤ H (f (n-1)) + 2) := by
  let Chain (f : ℕ → α) (n : ℕ) : Prop :=
    (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
    ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j
  let front (x : α) (f : ℕ → α) : ℕ → α := fun i => Nat.casesOn i x f
  have prepend {x : α} {f : ℕ → α} {n : ℕ} (h : Chain f n)
      (ha : G.Adj x (f 0)) (hb : ∀ i, 1 ≤ i → i < n → ¬ G.Adj x (f i) ∧ x ≠ f i) :
      Chain (front x f) (n+1) := by
    constructor
    · rintro (_|i) hi
      · exact ha
      · exact h.1 i (by omega)
    · rintro (_|i) (_|j) hj hij
      · omega
      · exact hb j (by omega) (by omega)
      · omega
      · exact h.2 i j (by omega) (by omega)
  have aux (f : ℕ → α) (n : ℕ) (hn : 2 ≤ n) (hf : Chain f n)
      (h0 : f 0 = y) (h1 : f 1 ∈ D) (hU : ∀ i, 2 ≤ i → i < n → f i ∈ U \ D) :
      n+1+m ≤ H (f (n-1))+2 := by
    have allU (i) (il : 1 ≤ i) (ir : i < n) : f i ∈ U := by
      by_cases e : i = 1
      · rw [e]
        exact hd h1
      exact (mem_sdiff.mp (hU i (by omega) ir)).1
    have last : front x f (n+1-1) = f (n-1) := by
      cases n with
      | zero => omega
      | succ j => rfl
    rw [← last]
    apply hb (front x f) (n+1) (by omega)
    · exact prepend hf (by rw [h0]; exact hs _ my) (fun i l r => hu _ (allU i l r))
    · rfl
    · change f 0 ∈ S
      rwa [h0]
    · rintro (_|i) l r
      · omega
      exact allU i (by omega) (by omega)
  constructor
  · intro v mv
    have path : Chain (front y (fun _ => v)) 2 := by
      constructor
      · intro i h
        obtain rfl : i = 0 := by omega
        exact ha _ mv
      · intros
        omega
    have small := aux _ _ le_rfl path rfl mv (by intros; omega)
    change 2+1+m ≤ H v+2 at small
    omega
  · intro f n hn hf h0 h1 hU
    have := aux f n (by omega) hf h0 h1 hU
    omega

end WowCore.Weight

namespace WowCore.Weight

variable {α : Type} [DecidableEq α]

lemma cover_sum {β : Type} [DecidableEq β] (U : Finset α) (Y : Finset β)
    (D : β → Finset α) (W H : α → ℕ)
    (many : 2 ≤ Y.card) (dis : Set.PairwiseDisjoint (Y : Set β) D)
    (cover : Y.biUnion D = U)
    (other : ∀ y ∈ Y, (∑ v ∈ U \ D y, W v) ≤ ∑ v ∈ U \ D y, H v) :
    (∑ v ∈ U, W v) ≤ ∑ v ∈ U, H v := by
  have h_sub (y : β) (hy : y ∈ Y) : D y ⊆ U := by
    intro v hv
    rw [← cover]
    exact mem_biUnion.mpr ⟨y, hy, hv⟩
  have h_piece (y : β) (hy : y ∈ Y) :
      (∑ v ∈ U, W v) + (∑ v ∈ D y, H v) ≤ (∑ v ∈ U, H v) + (∑ v ∈ D y, W v) := by
    have hW : (∑ v ∈ U \ D y, W v) + (∑ v ∈ D y, W v) = ∑ v ∈ U, W v :=
      sum_sdiff (h_sub y hy)
    have hH : (∑ v ∈ U \ D y, H v) + (∑ v ∈ D y, H v) = ∑ v ∈ U, H v :=
      sum_sdiff (h_sub y hy)
    have h_le := other y hy
    omega
  have h_sum (g : α → ℕ) : (∑ y ∈ Y, ∑ v ∈ D y, g v) = ∑ v ∈ U, g v := by
    rw [← sum_biUnion dis, cover]
  have h_all : Y.card * (∑ v ∈ U, W v) + (∑ v ∈ U, H v) ≤
      Y.card * (∑ v ∈ U, H v) + (∑ v ∈ U, W v) := by
    simpa [sum_add_distrib, sum_const, h_sum] using (sum_le_sum fun y hy => h_piece y hy)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Y.card = n + 1 := ⟨Y.card - 1, by omega⟩
  rw [hn] at many h_all
  simp only [Nat.add_mul, Nat.one_mul] at h_all
  by_contra h_not
  have h_lt : (∑ v ∈ U, H v) < ∑ v ∈ U, W v := Nat.lt_of_not_ge h_not
  have h_mul := mul_lt_mul_of_pos_left h_lt (show 0 < n by omega)
  omega

end WowCore.Weight

namespace WowCore.Weight

variable {α : Type} [DecidableEq α] (G : SimpleGraph α) (I : α → Finset α)

/-- Each end vertex has its own upper bound H on path order minus two.
The common offset m records how much of the path has already been used.
The estimate charges weight and distance against those individual bounds. -/
lemma terminal_sum (hc : G.Connected) [DecidableRel G.Adj] (h : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (x : α) (S U : Finset α) (H : α → ℕ) (m : ℕ)
    (hs : ∀ a ∈ S, G.Adj x a) (hu : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v)
    (hr : (∀ T : Finset α, T ⊆ U → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b)) (hb : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ U) → n + m ≤ H (f (n-1)) + 2)) :
    (∑ v ∈ U, ((I v ∩ (U ∪ S)).card + (G.dist x v - 3) + m)) ≤ ∑ v ∈ U, H v := by
  classical
  induction U using Finset.strongInductionOn generalizing x S m with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ne
    · simp
    by_cases hw : (∀ T : Finset α, T ⊆ U → T.Nonempty →
        (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → U ⊆ T)
    case neg =>
      push Not at hw
      obtain ⟨T,ts,tn,tc,nt⟩ := hw
      have part (V : Finset α) (lt : V ⊂ U)
          (cl : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V) :
          (∑ v ∈ V, ((I v ∩ (U ∪ S)).card + (G.dist x v - 3) + m)) ≤ ∑ v ∈ V, H v := by
        have reach : (∀ T : Finset α, T ⊆ V → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ V, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) := by
          intro A av an ac
          apply hr A (av.trans lt.1) an
          exact fun a ma b mb e => ac a ma b (cl a (av ma) b mb e) e
        have bound : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ V) → n + m ≤ H (f (n-1)) + 2) := by
          intro f n hn hf h0 h1 hU
          exact hb f n hn hf h0 h1 (fun i l r => lt.1 (hU i l r))
        refine le_trans (sum_le_sum ?_) (ih V lt x S m hs (fun v mv => hu v (lt.1 mv)) reach bound)
        intro v mv
        apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        apply card_le_card
        intro a ma
        obtain ⟨ai,m⟩ := mem_inter.mp ma
        refine mem_inter.mpr ⟨ai, ?_⟩
        exact (mem_union.mp m).elim
          (fun au => mem_union_left _ (cl v mv a au (hi.1 v a ai))) (mem_union_right _)
      have p := part T ⟨ts,nt⟩ tc
      have q := part (U \ T) (by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨v,mv⟩ := tn
        exact fun s => (mem_sdiff.mp (s (ts mv))).2 mv) (by
          intro a ma b mb e
          exact mem_sdiff.mpr ⟨mb, fun bt => (mem_sdiff.mp ma).2
            (tc b bt a (mem_sdiff.mp ma).1 e.symm)⟩)
      rw [← sum_sdiff ts, ← sum_sdiff ts (f := H)]
      exact Nat.add_le_add q p
    let D (y : α) := U.filter (G.Adj y)
    let A := S.filter (fun y => (D y).Nonempty)
    let B := A.biUnion D
    have sub (y) : D y ⊆ U := filter_subset _ _
    have adj (y) (v) (mv : v ∈ D y) : G.Adj y v := (mem_filter.mp mv).2
    have act (y) (my : y ∈ A) : y ∈ S ∧ (D y).Nonempty := mem_filter.mp my
    have touch (v) (mv : v ∈ U) (y) (my : y ∈ S) (e : G.Adj y v) : v ∈ B := by
      have m : v ∈ D y := mem_filter.mpr ⟨mv,e⟩
      exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨my,v,m⟩,m⟩
    have an : A.Nonempty := by
      obtain ⟨y,my,v,mv,e⟩ := hr U (by exact Subset.rfl) ne (by tauto)
      exact ⟨y,mem_filter.mpr ⟨my,v,mem_filter.mpr ⟨mv,e⟩⟩⟩
    have dis : Set.PairwiseDisjoint (A : Set α) D := by
      intro y my z mz yz
      apply Finset.disjoint_left.mpr
      intro v vy vz
      exact yz (h (hu v (sub y vy)).2 (hs y (act y my).1) (adj y v vy).symm
        (hs z (act z mz).1) (adj z v vz).symm)
    have bu : B ⊆ U := by
      intro v m
      obtain ⟨y,_,mv⟩ := mem_biUnion.mp m
      exact sub y mv
    have step (y) (my : y ∈ A) :
        (∀ v ∈ D y, m+1 ≤ H v) ∧
        (∑ v ∈ U \ D y, ((I v ∩ U).card + (G.dist y v - 3) + (m+1))) ≤
          ∑ v ∈ U \ D y, H v := by
      obtain ⟨ys,dn⟩ := act y my
      have hy (v) (mv : v ∈ U \ D y) : ¬ G.Adj y v ∧ y ≠ v := by
        obtain ⟨vu,vd⟩ := mem_sdiff.mp mv
        exact ⟨fun e => vd (mem_filter.mpr ⟨vu,e⟩), fun e => (hu v vu).1 (e ▸ hs y ys)⟩
      have reach : (∀ T : Finset α, T ⊆ (U \ D y) → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ (U \ D y), G.Adj a b → b ∈ T) → ∃ a ∈ (D y), ∃ b ∈ T, G.Adj a b) := by
        intro T ts tn tc
        by_contra ng
        have ut : U ⊆ T := by
          apply hw T (ts.trans sdiff_subset) tn
          intro a ma b mb e
          by_cases bd : b ∈ D y
          · exact (ng ⟨b,bd,a,ma,e.symm⟩).elim
          exact tc a ma b (mem_sdiff.mpr ⟨mb,bd⟩) e
        obtain ⟨v,mv⟩ := dn
        exact (mem_sdiff.mp (ts (ut (sub y mv)))).2 mv
      have lt : U \ D y ⊂ U := by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨v,mv⟩ := dn
        exact fun s => (mem_sdiff.mp (s (sub y mv))).2 mv
      obtain ⟨pos,bd⟩ := terminal_drop G hu hs ys (sub y) (adj y) hb
      have recBound := ih _ lt y (D y) (m+1) (adj y) hy reach bd
      rw [sdiff_union_of_subset (sub y)] at recBound
      exact ⟨pos,recBound⟩
    obtain ⟨z,mz⟩ := an
    let W (v : α) := (I v ∩ (U ∪ S)).card + (G.dist x v - 3) + m
    let C := U.filter fun v => v ∉ B ∧ G.dist x v ≤ 3
    -- Deleting one group pays for all of C in the complement.
    have other (y : α) (my : y ∈ A) :
        (∑ v ∈ U \ D y, W v) + C.card ≤ ∑ v ∈ U \ D y, H v := by
      have subB : D y ⊆ B := fun v mv => mem_biUnion.mpr ⟨y,my,mv⟩
      have xy : G.Adj x y := hs y (act y my).1
      have out (v : α) (mv : v ∈ U \ D y) :
          W v + (if v ∈ C then 1 else 0) ≤ (I v ∩ U).card + (G.dist y v - 3) + (m+1) := by
        have vu := (mem_sdiff.mp mv).1
        have spl := splitWt I U S v
        have est := hc.dist_triangle (u := x) (v := y) (w := v)
        rw [dist_eq_one_iff_adj.mpr xy] at est
        unfold W
        by_cases vb : v ∈ B
        · obtain ⟨a,ma,va⟩ := mem_biUnion.mp vb
          have hh := hc.dist_triangle (u := x) (v := a) (w := v)
          rw [dist_eq_one_iff_adj.mpr (hs a (act a ma).1), dist_eq_one_iff_adj.mpr (adj a v va)] at hh
          have sm : (I v ∩ S).card ≤ 1 := by
            apply card_le_one.mpr
            intro i mi j mj
            obtain ⟨ii,is'⟩ := mem_inter.mp mi
            obtain ⟨ji,js⟩ := mem_inter.mp mj
            exact h (hu v vu).2 (hs i is') (hi.1 v i ii) (hs j js) (hi.1 v j ji)
          rw [if_neg (show v ∉ C from fun m => (mem_filter.mp m).2.1 vb)]
          omega
        have sm : (I v ∩ S).card = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_of_forall_notMem
          intro a ma
          obtain ⟨ai,as'⟩ := mem_inter.mp ma
          exact vb (touch v vu a as' (hi.1 v a ai).symm)
        split
        · rename_i m
          have := (mem_filter.mp m).2.2
          omega
        · omega
      have csub : C ⊆ U \ D y := by
        intro v mv
        obtain ⟨vu,vb,_⟩ := mem_filter.mp mv
        exact mem_sdiff.mpr ⟨vu,fun m => vb (subB m)⟩
      have sm := (sum_le_sum out).trans (step y my).2
      have eq : (U \ D y).filter (fun v => v ∈ C) = C := by
        ext v
        exact mem_filter.trans ⟨fun z => z.2, fun z => ⟨csub z,z⟩⟩
      rwa [sum_add_distrib, ← card_filter, eq] at sm
    change (∑ v ∈ U, W v) ≤ ∑ v ∈ U, H v
    by_cases full : B = U
    · by_cases many : 2 ≤ A.card
      · apply cover_sum U A D W H many dis full
        exact fun y my => le_trans (Nat.le_add_right _ _) (other y my)
      have one : A.card ≤ 1 := by omega
      have allD (v) (mv : v ∈ U) : v ∈ D z := by
        obtain ⟨y,my,vd⟩ := mem_biUnion.mp (show v ∈ B by rwa [full])
        have ey : y = z := Finset.card_le_one.mp one y my z mz
        rwa [← ey]
      apply sum_le_sum
      intro v mv
      have vz := adj z v (allD v mv)
      have xz : G.Adj x z := hs z (act z mz).1
      have degree : (I v ∩ (U ∪ S)).card ≤ 1 := by
        apply localOne G I h hi vz
        intro a ma va
        rcases mem_union.mp ma with aU|aS
        · exact Or.inr (adj z a (allD a aU))
        · exact Or.inl (h (hu v mv).2 (hs _ aS) va xz vz.symm)
      have short := hc.dist_triangle (u := x) (v := z) (w := v)
      rw [dist_eq_one_iff_adj.mpr xz, dist_eq_one_iff_adj.mpr vz] at short
      have lower := (step z mz).1 v (allD v mv)
      dsimp [W]
      omega
    -- When a vertex is not in a boundary group, the union is smaller.
    have reachedB : (∀ T : Finset α, T ⊆ B → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ B, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) := by
      intro T ts tn _
      obtain ⟨v,mv⟩ := tn
      obtain ⟨y,my,vy⟩ := mem_biUnion.mp (ts mv)
      exact ⟨y,(act y my).1,v,mv,adj y v vy⟩
    have boundB : (∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ B) → n + m ≤ H (f (n-1)) + 2) := by
      intro f n hn hf h0 h1 hU
      exact hb f n hn hf h0 h1 fun i l r => bu (hU i l r)
    have totalB := ih B (lt_of_le_of_ne bu full) x S m hs (fun v mv => hu v (bu mv))
      reachedB boundB
    have good : ∃ y ∈ A, (∑ v ∈ D y,
        ((I v ∩ (B ∪ S)).card + (G.dist x v - 3) + m)) ≤ ∑ v ∈ D y, H v := by
      by_contra! ng
      have q := sum_lt_sum_of_nonempty (show A.Nonempty from ⟨z,mz⟩) ng
      rw [← sum_biUnion dis, ← sum_biUnion dis] at q
      exact (not_lt_of_ge totalB) q
    obtain ⟨y,my,goodY⟩ := good
    have xy : G.Adj x y := hs y (act y my).1
    have near (v) (mv : v ∈ D y) : G.dist x v ≤ 2 := by
      have hh := hc.dist_triangle (u := x) (v := y) (w := v)
      rwa [dist_eq_one_iff_adj.mpr xy, dist_eq_one_iff_adj.mpr (adj y v mv)] at hh
    have inside : (∑ v ∈ D y, W v) ≤ (∑ v ∈ D y, H v) + C.card := by
      have inc := incoming G I h hi (adj y) (show y ∉ C from
        fun m => (hu y (mem_filter.mp m).1).1 xy)
      refine le_trans ?_ (Nat.add_le_add goodY inc)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v mv
      unfold W
      rw [Nat.add_right_comm _ m ((I v ∩ C).card),
        Nat.add_right_comm _ (G.dist x v - 3) ((I v ∩ C).card)]
      apply Nat.add_le_add_right
      apply Nat.add_le_add_right
      refine le_trans ?_ (splitWt I (B ∪ S) C v)
      apply card_le_card
      intro w mw
      obtain ⟨wi,ws⟩ := mem_inter.mp mw
      refine mem_inter.mpr ⟨wi, ?_⟩
      rcases mem_union.mp ws with wu|ws
      · by_cases wb : w ∈ B
        · exact mem_union_left _ (mem_union_left _ wb)
        refine mem_union_right _ (mem_filter.mpr ⟨wu,wb,?_⟩)
        have hh := hc.dist_triangle (u := x) (v := v) (w := w)
        rw [dist_eq_one_iff_adj.mpr (hi.1 v w wi)] at hh
        have := near v mv
        omega
      exact mem_union_left _ (mem_union_right _ ws)
    have rest := other y my
    rw [← sum_sdiff (sub y), ← sum_sdiff (sub y) (f := H)]
    omega

end WowCore.Weight

-- Removing U loses its internal weight and at most two units per crossing edge.
namespace WowCore

variable {α : Type} [DecidableEq α]

lemma cut_score (G : SimpleGraph α) [DecidableRel G.Adj] (I : α → Finset α)
    (hI : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) (k : ℕ) (A : Finset α)
    (dense : k * A.card < ∑ v ∈ A, (I v ∩ A).card)
    (hmin : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (U : Finset α) (hU : U ⊆ A) (ne : U.Nonempty) :
    k * U.card < ∑ v ∈ U, ((I v ∩ U).card + 2 * ((A \ U).filter (G.Adj v)).card) := by
  let W := A \ U
  have hW : W ⊆ A := sdiff_subset
  have h_disjoint : Disjoint U W := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvU hvW
    exact (mem_sdiff.mp hvW).2 hvU
  have h_union : U ∪ W = A := by
    ext v
    constructor
    · intro hv
      rcases mem_union.mp hv with hvU | hvW
      · exact hU hvU
      · exact hW hvW
    · intro hv
      by_cases hvU : v ∈ U
      · exact mem_union.mpr (Or.inl hvU)
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hv, hvU⟩))
  have h_proper : W ⊂ A := by
    refine lt_of_le_of_ne hW ?_
    obtain ⟨v, hv⟩ := ne
    intro he
    have hvW : v ∈ W := by rw [he]; exact hU hv
    exact (mem_sdiff.mp hvW).2 hv
  have h_card : A.card = U.card + W.card := by
    rw [← h_union, card_union_of_disjoint h_disjoint]
  have h_sum (g : α → ℕ) : (∑ v ∈ A, g v) = (∑ v ∈ U, g v) + ∑ v ∈ W, g v := by
    rw [← h_union, sum_union h_disjoint]
  have h_partition (v : α) : (I v ∩ A).card = (I v ∩ U).card + (I v ∩ W).card := by
    have h_parts : (I v ∩ U) ∪ (I v ∩ W) = I v ∩ A := by
      rw [← h_union]
      ext x
      simp only [mem_inter, mem_union]
      tauto
    have h_separate : Disjoint (I v ∩ U) (I v ∩ W) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxU hxW
      exact Finset.disjoint_left.mp h_disjoint (mem_inter.mp hxU).2 (mem_inter.mp hxW).2
    rw [← h_parts, card_union_of_disjoint h_separate]
  have h_edges (X : Finset α) (v : α) :
      (I v ∩ X).card ≤ (X.filter (G.Adj v)).card := by
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨(mem_inter.mp hw).2, hI.1 v w (mem_inter.mp hw).1⟩
  have h_symm : (∑ v ∈ W, (U.filter (G.Adj v)).card) =
      ∑ v ∈ U, (W.filter (G.Adj v)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    exact if_congr (show G.Adj w v ↔ G.Adj v w from ⟨Adj.symm, Adj.symm⟩) rfl rfl
  have h_out : (∑ v ∈ U, (I v ∩ W).card) ≤ ∑ v ∈ U, (W.filter (G.Adj v)).card :=
    sum_le_sum fun v _ => h_edges W v
  have h_in : (∑ v ∈ W, (I v ∩ U).card) ≤ ∑ v ∈ U, (W.filter (G.Adj v)).card := by
    rw [← h_symm]
    exact sum_le_sum fun v _ => h_edges U v
  have h_rest := hmin W h_proper
  rw [h_card, Nat.mul_add, h_sum] at dense
  simp only [h_partition, sum_add_distrib] at dense
  change k * U.card < ∑ v ∈ U, ((I v ∩ U).card + 2 * (W.filter (G.Adj v)).card)
  rw [sum_add_distrib, ← mul_sum]
  omega

end WowCore

-- Minimize the vertex set first, then maximize each independent neighborhood inside it.
namespace WowCore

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

end WowCore

namespace WowCore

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

end WowCore


-- Case k = 4.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/437799 (via LTS Wiki)
-- Credit: @flash631

-- In a connected graph without four-cycles, suppose every induced path
-- has at most seven vertices. Take a nonempty connected induced subgraph A.
-- If every vertex in A has at least three independent neighbors in A,
-- its mean neighborhood independence within A is at most four.
--
-- Counting builds on @xor2k and @akhtyamovpavel,
-- the minimal subgraph idea of @mattdax, and @MrSeizy and @jagong-cmu
-- for the parent path lemmas. See also the public arguments on R3.H3,
-- notes 3468741 and 3469630, both written by @flash631.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/436713

open SimpleGraph Finset
namespace RadThree

section
variable {α : Type}

/-- Two different vertices have at most one common neighbor. -/
def Thin (G : SimpleGraph α) : Prop :=
  ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

def Miss (G : SimpleGraph α) (x y : α) : Prop := ¬ G.Adj x y ∧ x ≠ y

def Choice (G : SimpleGraph α) (A : Finset α) (v : α) (I : Finset α) : Prop :=
  I ⊆ A ∧ (∀ a ∈ I, G.Adj v a) ∧ G.IsIndepSet (I : Set α)

def AtLeast (G : SimpleGraph α) (A : Finset α) (v : α) (n : ℕ) : Prop :=
  ∃ I : Finset α, Choice G A v I ∧ n ≤ I.card

lemma Miss.symm {G : SimpleGraph α} {x y : α} (h : Miss G x y) : Miss G y x :=
  ⟨fun a => h.1 a.symm, h.2.symm⟩

end

section

variable {α : Type} [DecidableEq α]

lemma extend_choice (G : SimpleGraph α) (thin : Thin G) (A : Finset α) (v : α)
    (T : Finset α) (hT : Choice G A v T) (n : ℕ) (hn : AtLeast G A v n) :
    ∃ J : Finset α, Choice G A v J ∧ T ⊆ J ∧ n ≤ J.card := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ, hJn⟩ := hn
    exact ⟨J, hJ, Finset.empty_subset J, hJn⟩
  | @insert a T _ ih =>
    have hTsub : T ⊆ insert a T := fun _ hx => Finset.mem_insert.mpr (Or.inr hx)
    have haT : a ∈ insert a T := by simp
    have hva : G.Adj v a := hT.2.1 a haT
    have hT' : Choice G A v T :=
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

end

section

variable {α : Type} [DecidableEq α]

lemma third (G : SimpleGraph α) (thin : Thin G) (A : Finset α) (v a b : α)
    (h : AtLeast G A v 3) (ha : a ∈ A) (hb : b ∈ A)
    (ea : G.Adj v a) (eb : G.Adj v b) (nab : ¬ G.Adj a b) :
    ∃ w ∈ A, G.Adj v w ∧ Miss G w a ∧ Miss G w b := by
  let T : Finset α := {a, b}
  have hmem (x : α) : x ∈ T ↔ x = a ∨ x = b := by simp [T]
  have hT : Choice G A v T := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases (hmem x).1 hx with rfl | rfl
      · exact ha
      · exact hb
    · intro x hx
      rcases (hmem x).1 hx with rfl | rfl
      · exact ea
      · exact eb
    · intro x hx y hy hxy
      rcases (hmem x).1 hx with rfl | rfl <;> rcases (hmem y).1 hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact nab
      · exact fun hadj => nab hadj.symm
      · exact (hxy rfl).elim
  obtain ⟨J, hJ, hTJ, hJn⟩ := extend_choice G thin A v T hT 3 h
  have hcardT : T.card ≤ 2 := by
    simpa [T] using Finset.card_insert_le a ({b} : Finset α)
  have hw : ∃ w ∈ J, w ∉ T := by
    by_contra he
    have hs : J ⊆ T := by
      intro x hx
      by_contra hxt
      exact he ⟨x, hx, hxt⟩
    have hle := Finset.card_le_card hs
    omega
  obtain ⟨w, hwJ, hwT⟩ := hw
  have haJ : a ∈ J := hTJ ((hmem a).2 (Or.inl rfl))
  have hbJ : b ∈ J := hTJ ((hmem b).2 (Or.inr rfl))
  have hwa : w ≠ a := fun e => hwT ((hmem w).2 (Or.inl e))
  have hwb : w ≠ b := fun e => hwT ((hmem w).2 (Or.inr e))
  exact ⟨w, hJ.1 hwJ, hJ.2.1 w hwJ, ⟨hJ.2.2 hwJ haJ hwa, hwa⟩,
    ⟨hJ.2.2 hwJ hbJ hwb, hwb⟩⟩

end

section

variable {α : Type} [DecidableEq α]

lemma exact_labels (G : SimpleGraph α) (thin : Thin G) (x : α) (v : ℕ → α) (m : ℕ)
    (I : Finset α) (bound : m ≤ I.card) (near : ∀ a ∈ I, G.Adj x a)
    (far : ∀ i, i < m → x ≠ v i)
    (cover : ∀ a ∈ I, ∃ i, i < m ∧ G.Adj a (v i)) :
    I.card = m ∧ ∃ a : ℕ → α, (∀ i, i < m → a i ∈ I) ∧
      (∀ i j, i < m → j < m → (G.Adj (a i) (v j) ↔ i = j)) ∧
      (∀ w ∈ I, ∃ i, i < m ∧ w = a i) := by
  classical
  let f : α → ℕ := fun w => if hw : w ∈ I then Classical.choose (cover w hw) else 0
  have hf (w : α) (hw : w ∈ I) : f w < m ∧ G.Adj w (v (f w)) := by
    simpa only [f, dif_pos hw] using Classical.choose_spec (cover w hw)
  have inj : Set.InjOn f (↑I : Set α) := by
    intro u hu w hw he
    have huI : u ∈ I := hu
    have hwI : w ∈ I := hw
    apply thin (far (f u) (hf u huI).1) (near u huI) (hf u huI).2.symm (near w hwI)
    rw [he]
    exact (hf w hwI).2.symm
  have sub : I.image f ⊆ range m := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hf w hw).1
  have hc : (I.image f).card = I.card := card_image_of_injOn inj
  have image_eq : I.image f = range m := by
    apply eq_of_subset_of_card_le sub
    simpa only [hc, card_range] using bound
  have card_eq : I.card = m := by
    rw [← hc, image_eq, card_range]
  have pre (i : ℕ) (hi : i < m) : ∃ w ∈ I, f w = i := by
    apply mem_image.mp
    rw [image_eq]
    exact mem_range.mpr hi
  let a : ℕ → α := fun i => if hi : i < m then Classical.choose (pre i hi) else x
  have ha (i : ℕ) (hi : i < m) : a i ∈ I ∧ f (a i) = i := by
    simpa only [a, dif_pos hi] using Classical.choose_spec (pre i hi)
  have adj (i : ℕ) (hi : i < m) : G.Adj (a i) (v i) := by
    have h := (hf _ (ha i hi).1).2
    rwa [(ha i hi).2] at h
  refine ⟨card_eq, a, fun i hi => (ha i hi).1, ?_, ?_⟩
  · intro i j hi hj
    constructor
    · intro hij
      have e : a i = a j :=
        thin (far j hj) (near _ (ha i hi).1) hij.symm (near _ (ha j hj).1) (adj j hj).symm
      exact (ha i hi).2.symm.trans ((congrArg f e).trans (ha j hj).2)
    · rintro rfl
      exact adj i hi
  · intro w hw
    have hi := (hf w hw).1
    exact ⟨f w, hi, inj (show w ∈ (↑I : Set α) from hw)
        (show a (f w) ∈ (↑I : Set α) from (ha (f w) hi).1) (ha (f w) hi).2.symm⟩

end

section

variable {α : Type} [DecidableEq α]

lemma forced_labels (G : SimpleGraph α) (thin : Thin G) (A : Finset α)
    (x y : α) (v : ℕ → α) (m : ℕ) (mp : 0 < m)
    (hx : AtLeast G A x m) (hy : y ∈ A) (xy : G.Adj x y) (yv : G.Adj y (v 0))
    (far : ∀ i, i < m → Miss G x (v i))
    (hit : ∀ w ∈ A, G.Adj x w → Miss G w y → ∃ i, i < m ∧ G.Adj w (v i)) :
    ∃ l : ℕ → α, l 0 = y ∧
      (∀ i, i < m → l i ∈ A ∧ G.Adj x (l i) ∧ G.Adj (l i) (v i)) ∧
      (∀ i j, i < m → j < m → i ≠ j → Miss G (l i) (l j) ∧ Miss G (l i) (v j)) := by
  have single : Choice G A x ({y} : Finset α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact hy
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact xy
    · intro u hu w hw huw
      have h1 : u = y := Finset.mem_singleton.mp hu
      have h2 : w = y := Finset.mem_singleton.mp hw
      exact (huw (h1.trans h2.symm)).elim
  obtain ⟨J, hJ, yJ, bound⟩ := extend_choice G thin A x {y} single m hx
  have hyJ : y ∈ J := yJ (Finset.mem_singleton_self y)
  have cover (w : α) (hw : w ∈ J) : ∃ i, i < m ∧ G.Adj w (v i) := by
    by_cases eq : w = y
    · subst w
      exact ⟨0, mp, yv⟩
    · exact hit w (hJ.1 hw) (hJ.2.1 w hw) ⟨hJ.2.2 hw hyJ eq, eq⟩
  obtain ⟨_, l, hl, hadj, surj⟩ :=
    exact_labels G thin x v m J bound hJ.2.1 (fun i hi => (far i hi).2) cover
  have lzero : l 0 = y := by
    obtain ⟨i, hi, hyl⟩ := surj y hyJ
    have h : G.Adj (l i) (v 0) := by rwa [← hyl]
    have hz := (hadj i 0 hi mp).mp h
    subst i
    exact hyl.symm
  have diagonal (i : ℕ) (hi : i < m) : G.Adj (l i) (v i) :=
    (hadj i i hi hi).mpr rfl
  refine ⟨l, lzero, fun i hi => ⟨hJ.1 (hl i hi), hJ.2.1 _ (hl i hi), diagonal i hi⟩, ?_⟩
  intro i j hi hj hij
  have cross : ¬ G.Adj (l i) (v j) := fun edge => hij ((hadj i j hi hj).mp edge)
  have distinct : l i ≠ l j := by
    intro eq
    apply cross
    rw [eq]
    exact diagonal j hj
  refine ⟨⟨hJ.2.2 (hl i hi) (hl j hj) distinct, distinct⟩, cross, ?_⟩
  intro eq
  apply (far j hj).1
  rw [← eq]
  exact hJ.2.1 _ (hl i hi)

end

section

variable {α : Type} [DecidableEq α] [Fintype α]

lemma no_eight (G : SimpleGraph α) (hp : G.path ≤ 7)
    (a b c d e f g h : α)
    (eab : G.Adj a b) (ebc : G.Adj b c) (ecd : G.Adj c d)
    (ede : G.Adj d e) (eef : G.Adj e f) (efg : G.Adj f g)
    (egh : G.Adj g h) (mac : Miss G a c) (mad : Miss G a d)
    (mae : Miss G a e) (maf : Miss G a f) (mag : Miss G a g)
    (mah : Miss G a h) (mbd : Miss G b d) (mbe : Miss G b e)
    (mbf : Miss G b f) (mbg : Miss G b g) (mbh : Miss G b h)
    (mce : Miss G c e) (mcf : Miss G c f) (mcg : Miss G c g)
    (mch : Miss G c h) (mdf : Miss G d f) (mdg : Miss G d g)
    (mdh : Miss G d h) (meg : Miss G e g) (meh : Miss G e h)
    (mfh : Miss G f h) : False := by
  let v : ℕ → α := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else
    if i = 4 then e else if i = 5 then f else if i = 6 then g else h
  have near (i : ℕ) (hi : i + 1 < 8) : G.Adj (v i) (v (i+1)) := by
    have hib : i ≤ 6 := by omega
    interval_cases i <;> simp [v] <;> assumption
  have far (i j : ℕ) (hj : j < 8) (hij : i + 2 ≤ j) : Miss G (v i) (v j) := by
    have hib : i ≤ 5 := by omega
    interval_cases i <;> interval_cases j <;> first | omega | (simp [v]; assumption)
  exact (by decide : ¬ (8:ℕ) ≤ 7)
    (le_trans (W133Aux_R1_H1_R2.le_path_of_fun' G v 8 near far) hp)

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

-- The labels y,u,v,t,z on the five consecutive vertices a,b,c,d,e are independent.
-- A further neighbor w of a missing y and b forces an eight-vertex path.
lemma two_pivots (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    (x y a b c d e u v t z w : α)
    (eab : G.Adj a b) (eaw : G.Adj a w) (ebc : G.Adj b c)
    (ebu : G.Adj b u) (ecd : G.Adj c d) (ecv : G.Adj c v)
    (ede : G.Adj d e) (edt : G.Adj d t) (eez : G.Adj e z)
    (ext : G.Adj x t) (exu : G.Adj x u) (exv : G.Adj x v)
    (exy : G.Adj x y) (exz : G.Adj x z) (eya : G.Adj y a)
    (mac : Miss G a c) (mad : Miss G a d) (mae : Miss G a e)
    (mat : Miss G a t) (mau : Miss G a u) (mav : Miss G a v)
    (maz : Miss G a z) (mbd : Miss G b d) (mbe : Miss G b e)
    (mbt : Miss G b t) (mbv : Miss G b v) (mbw : Miss G b w)
    (mbz : Miss G b z) (mce : Miss G c e) (mct : Miss G c t)
    (mcu : Miss G c u) (mcz : Miss G c z) (mdu : Miss G d u)
    (mdv : Miss G d v) (met : Miss G e t) (meu : Miss G e u)
    (mev : Miss G e v) (mtz : Miss G t z) (m_ut : Miss G u t)
    (muv : Miss G u v) (muz : Miss G u z) (mvt : Miss G v t)
    (mvz : Miss G v z) (mxa : Miss G x a) (mxb : Miss G x b)
    (mxc : Miss G x c) (mxd : Miss G x d) (mxe : Miss G x e)
    (myb : Miss G y b) (myc : Miss G y c) (myd : Miss G y d)
    (mye : Miss G y e) (myu : Miss G y u) (myw : Miss G y w) : False := by
  have mxw : Miss G x w := by
    refine ⟨fun h => myw.2 (thin mxa.2 exy eya.symm h eaw), ?_⟩
    rintro rfl
    exact mxa.1 eaw.symm
  have mcw : Miss G c w := by
    refine ⟨fun h => mbw.2 (thin mac.2 eab ebc.symm eaw h), ?_⟩
    rintro rfl
    exact mac.1 eaw
  have ndw : d ≠ w := fun h => mad.1 (h.symm ▸ eaw)
  have new' : e ≠ w := fun h => mae.1 (h.symm ▸ eaw)
  have excl {p r s : α} (pw : p ≠ w) (pr : G.Adj p r) (rw : G.Adj r w)
      (ps : G.Adj p s) (rs : r ≠ s) (xs : G.Adj x s) : Miss G s w :=
    ⟨fun sw => rs (thin pw pr rw.symm ps sw.symm), fun h => mxw.1 (h ▸ xs)⟩
  have last (mvw : Miss G v w) (mzw : Miss G z w) : G.Adj e w := by
    by_contra n
    have mew : Miss G e w := ⟨n, new'⟩
    exact no_eight G hp w a b c v x z e
      eaw.symm eab ebc ecv exv.symm exz eez.symm
      mbw.symm mcw.symm mvw.symm mxw.symm mzw.symm mew.symm mac
      mav mxa.symm maz mae mbv mxb.symm mbz
      mbe mxc.symm mcz mce mvz mev.symm mxe
  by_cases edw : G.Adj d w
  · have mvw := excl mcw.2 ecd edw ecv mdv.2 exv
    have ndz : d ≠ z := fun h => mxd.1 (h.symm ▸ exz)
    have mzw := excl new' ede.symm edw eez ndz exz
    have eew := last mvw mzw
    have mtw := excl ndw ede eew edt met.2 ext
    exact no_eight G hp t x v c b a w e
      ext.symm exv ecv.symm ebc.symm eab.symm eaw eew.symm
      mvt.symm mct.symm mbt.symm mat.symm mtw met.symm mxc
      mxb mxa mxw mxe mbv.symm mav.symm mvw
      mev.symm mac.symm mcw mce mbw mbe mae
  have mdw : Miss G d w := ⟨edw, ndw⟩
  by_cases euw : G.Adj u w
  · have mvw := excl mxw.2 exu euw exv muv.2 exv
    have mzw := excl mxw.2 exu euw exz muz.2 exz
    have eew := last mvw mzw
    have mtw := excl ndw ede eew edt met.2 ext
    exact no_eight G hp v x t d e w a b
      exv.symm ext edt.symm ede eew eaw.symm eab
      mvt mdv.symm mev.symm mvw mav.symm mbv.symm mxd
      mxe mxw mxa mxb met.symm mtw mat.symm
      mbt.symm mdw mad.symm mbd.symm mae.symm mbe.symm mbw.symm
  have muw : Miss G u w := ⟨euw, fun h => mxw.1 (h ▸ exu)⟩
  have n : ¬ G.Adj e w := by
    intro eew
    exact no_eight G hp y x u b c d e w
      exy.symm exu ebu.symm ebc ecd ede eew
      myu myb myc myd mye myw mxb
      mxc mxd mxe mxw mcu.symm mdu.symm meu.symm
      muw mbd mbe mbw mce mcw mdw
  have mew : Miss G e w := ⟨n, new'⟩
  have mtw : Miss G t w := by
    refine ⟨?_, fun h => mxw.1 (h ▸ ext)⟩
    intro etw
    exact n (last (excl mxw.2 ext etw exv mvt.2.symm exv) (excl mxw.2 ext etw exz mtz.2 exz))
  exact no_eight G hp w a b u x t d e
    eaw.symm eab ebu exu.symm ext edt.symm ede
    mbw.symm muw.symm mxw.symm mtw.symm mdw.symm mew.symm mau
    mxa.symm mat mad mae mxb.symm mbt mbd
    mbe m_ut mdu.symm meu.symm mxd mxe met.symm

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

lemma no_high_seven (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    (x y a b c d e : α) (hx : AtLeast G univ x 5) (ha : AtLeast G univ a 3)
    (exy : G.Adj x y) (eya : G.Adj y a) (eab : G.Adj a b)
    (ebc : G.Adj b c) (ecd : G.Adj c d) (ede : G.Adj d e)
    (mxa : Miss G x a) (mxb : Miss G x b) (mxc : Miss G x c)
    (mxd : Miss G x d) (mxe : Miss G x e) (myb : Miss G y b)
    (myc : Miss G y c) (myd : Miss G y d) (mye : Miss G y e)
    (mac : Miss G a c) (mad : Miss G a d) (mae : Miss G a e)
    (mbd : Miss G b d) (mbe : Miss G b e) (mce : Miss G c e) : False := by
  let f : ℕ → α := fun i => if i = 0 then a else if i = 1 then b else
    if i = 2 then c else if i = 3 then d else e
  have far (i : ℕ) (h : i < 5) : Miss G x (f i) := by
    interval_cases i <;> simp [f] <;> assumption
  have hit (s : α) (_ : s ∈ (univ : Finset α)) (xs : G.Adj x s) (sy : Miss G s y) :
      ∃ i, i < 5 ∧ G.Adj s (f i) := by
    by_contra n
    have miss (i : ℕ) (hi : i < 5) : Miss G s (f i) :=
      ⟨fun h => n ⟨i, hi, h⟩, fun h => (far i hi).1 (h ▸ xs)⟩
    exact no_eight G hp s x y a b c d e xs.symm exy eya eab ebc ecd ede
      sy (miss 0 (by decide)) (miss 1 (by decide)) (miss 2 (by decide))
      (miss 3 (by decide)) (miss 4 (by decide))
      mxa mxb mxc mxd mxe myb myc myd mye mac mad mae mbd mbe mce
  obtain ⟨l,eq,hl,sep⟩ := forced_labels G thin univ x y f 5 (by decide)
    hx (mem_univ y) exy eya far hit
  obtain ⟨w,_,eaw,mwy,mwb⟩ := third G thin univ a y b ha (mem_univ y) (mem_univ b)
    eya.symm eab myb.1
  have myu : Miss G y (l 1) := eq ▸ (sep 0 1 (by decide) (by decide) (by decide)).1
  exact two_pivots G thin hp x y a b c d e (l 1) (l 2) (l 3) (l 4) w
    eab eaw
    ebc (hl 1 (by decide)).2.2.symm
    ecd (hl 2 (by decide)).2.2.symm
    ede (hl 3 (by decide)).2.2.symm
    (hl 4 (by decide)).2.2.symm (hl 3 (by decide)).2.1
    (hl 1 (by decide)).2.1 (hl 2 (by decide)).2.1
    exy (hl 4 (by decide)).2.1
    eya mac
    mad mae
    (sep 3 0 (by decide) (by decide) (by decide)).2.symm (sep 1 0 (by decide) (by decide) (by decide)).2.symm
    (sep 2 0 (by decide) (by decide) (by decide)).2.symm (sep 4 0 (by decide) (by decide) (by decide)).2.symm
    mbd mbe
    (sep 3 1 (by decide) (by decide) (by decide)).2.symm (sep 2 1 (by decide) (by decide) (by decide)).2.symm
    mwb.symm (sep 4 1 (by decide) (by decide) (by decide)).2.symm
    mce (sep 3 2 (by decide) (by decide) (by decide)).2.symm
    (sep 1 2 (by decide) (by decide) (by decide)).2.symm (sep 4 2 (by decide) (by decide) (by decide)).2.symm
    (sep 1 3 (by decide) (by decide) (by decide)).2.symm (sep 2 3 (by decide) (by decide) (by decide)).2.symm
    (sep 3 4 (by decide) (by decide) (by decide)).2.symm (sep 1 4 (by decide) (by decide) (by decide)).2.symm
    (sep 2 4 (by decide) (by decide) (by decide)).2.symm (sep 3 4 (by decide) (by decide) (by decide)).1
    (sep 1 3 (by decide) (by decide) (by decide)).1 (sep 1 2 (by decide) (by decide) (by decide)).1
    (sep 1 4 (by decide) (by decide) (by decide)).1 (sep 2 3 (by decide) (by decide) (by decide)).1
    (sep 2 4 (by decide) (by decide) (by decide)).1 mxa
    mxb mxc
    mxd mxe
    myb myc
    myd mye
    myu mwy.symm

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

structure Arm (G : SimpleGraph α) (x y a b c d : α) : Prop where
  exy : G.Adj x y
  eya : G.Adj y a
  eab : G.Adj a b
  ebc : G.Adj b c
  ecd : G.Adj c d
  mxa : Miss G x a
  mxb : Miss G x b
  mxc : Miss G x c
  mxd : Miss G x d
  myb : Miss G y b
  myc : Miss G y c
  myd : Miss G y d
  mac : Miss G a c
  mad : Miss G a d
  mbd : Miss G b d

structure Spare (G : SimpleGraph α) (x y a b c d z : α) : Prop where
  ezx : G.Adj z x
  mzy : Miss G z y
  mza : Miss G z a
  mzb : Miss G z b
  mzc : Miss G z c
  mzd : Miss G z d

-- Every choice other than x at a spare hits one of the last three places.
-- A high y reduces this to the last two.
lemma last_contacts (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    {x y a b c d z : α} (arm : Arm G x y a b c d) (spare : Spare G x y a b c d z)
    (hx : AtLeast G univ x 5)
    (hz : AtLeast G univ z 3) (w : α) (hw : AtLeast G univ w 3)
    (ezw : G.Adj z w) (mwx : Miss G w x) :
    (G.Adj w b ∧ ¬ AtLeast G univ y 5) ∨ (G.Adj w c ∨ G.Adj w d) := by
  obtain ⟨exy,eya,eab,ebc,ecd,mxa,mxb,mxc,mxd,myb,myc,myd,mac,mad,mbd⟩ := arm
  obtain ⟨ezx,mzy,mza,mzb,mzc,mzd⟩ := spare
  have mwy : Miss G w y := by
    refine ⟨fun e => mzy.2 (thin mwx.2 ezw.symm ezx.symm e exy), ?_⟩
    exact fun h => mzy.1 (h ▸ ezw)
  by_cases h : G.Adj w c ∨ G.Adj w d
  · exact Or.inr h
  have mwc : Miss G w c := ⟨fun e => h (Or.inl e), fun e => mzc.1 (e ▸ ezw)⟩
  have mwd : Miss G w d := ⟨fun e => h (Or.inr e), fun e => mzd.1 (e ▸ ezw)⟩
  have ewb : G.Adj w b := by
    by_contra n
    have mwb : Miss G w b := ⟨n,fun e => mzb.1 (e ▸ ezw)⟩
    by_cases ewa : G.Adj w a
    · exact no_high_seven G thin hp x z w a b c d hx hw
        ezx.symm ezw ewa eab ebc ecd
        mwx.symm mxa mxb mxc mxd mza
        mzb mzc mzd mwb mwc mwd
        mac mad mbd
    have mwa : Miss G w a := ⟨ewa,fun e => mza.1 (e ▸ ezw)⟩
    exact no_eight G hp w z x y a b c d
      ezw.symm ezx exy eya eab ebc
      ecd mwx mwy mwa mwb mwc
      mwd mzy mza mzb mzc mzd
      mxa mxb mxc mxd myb myc
      myd mac mad mbd
  refine Or.inl ⟨ewb, fun hy => ?_⟩
  exact no_high_seven G thin hp y x z w b c d hy hz
    exy.symm ezx.symm ezw ewb ebc ecd
    mzy.symm mwy.symm myb myc myd mwx.symm
    mxb mxc mxd mzb mzc mzd
    mwc mwd mbd

-- Two different independent choices cannot hit c and d separately.
lemma no_separate (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    {x y a b c d z : α} (arm : Arm G x y a b c d) (spare : Spare G x y a b c d z)
    (hx : AtLeast G univ x 5)
    {p q : α} (hp' : AtLeast G univ p 3) (ha : AtLeast G univ a 3)
    (ezp : G.Adj z p) (ezq : G.Adj z q) (mxp : Miss G x p)
    (mxq : Miss G x q) (mqp : Miss G q p)
    (epd : G.Adj p d) (eqc : G.Adj q c) : False := by
  obtain ⟨exy,eya,eab,ebc,ecd,mxa,mxb,mxc,mxd,myb,myc,myd,mac,mad,mbd⟩ := arm
  obtain ⟨ezx,mzy,mza,mzb,mzc,mzd⟩ := spare
  have mpc : Miss G p c :=
    ⟨fun e => mqp.2 (thin mzc.2 ezq eqc.symm ezp e.symm),fun e => mzc.1 (e ▸ ezp)⟩
  have mqd : Miss G q d :=
    ⟨fun e => mqp.2 (thin mzd.2 ezq e.symm ezp epd.symm),fun e => mzd.1 (e ▸ ezq)⟩
  have mpb : Miss G p b :=
    ⟨fun e => mpc.2 (thin mbd.2 e.symm epd.symm ebc ecd.symm),fun e => mzb.1 (e ▸ ezp)⟩
  have mqa : Miss G q a :=
    ⟨fun e => mzb.1 ((thin mac.2 e.symm eqc.symm eab ebc.symm) ▸ ezq),
      fun e => mza.1 (e ▸ ezq)⟩
  have mpy : Miss G p y :=
    ⟨fun e => mzy.2 (thin mxp.2 ezx.symm ezp.symm exy e),fun e => mzy.1 (e ▸ ezp)⟩
  have mqy : Miss G q y :=
    ⟨fun e => mzy.2 (thin mxq.2 ezx.symm ezq.symm exy e),fun e => mzy.1 (e ▸ ezq)⟩
  have epa : G.Adj p a := by
    by_contra n
    have mpa : Miss G p a := ⟨n,fun e => mza.1 (e ▸ ezp)⟩
    exact no_high_seven G thin hp x z p d c b a hx hp'
      ezx.symm ezp epd ecd.symm ebc.symm eab.symm
      mxp mxd mxc mxb mxa mzd
      mzc mzb mza mpc mpb mpa
      mbd.symm mad.symm mac.symm
  exact no_high_seven G thin hp x y a p d c q hx ha
    exy eya epa.symm epd ecd.symm eqc.symm
    mxa mxp mxd mxc mxq mpy.symm
    myd myc mqy.symm mad mac mqa.symm
    mpc mqp.symm mqd.symm

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

lemma spare_bounds (G : SimpleGraph α) (thin : Thin G) (hp : G.path ≤ 7)
    {x y a b c d z : α} (arm : Arm G x y a b c d) (spare : Spare G x y a b c d z)
    (hx : AtLeast G univ x 5)
    {A : Finset α} (low : ∀ v ∈ A, AtLeast G univ v 3)
    (mx : x ∈ A) (ma : a ∈ A)
    (n : ℕ) (hn : 3 ≤ n) (hz : AtLeast G A z n) :
    n ≤ 3 ∧ ¬ AtLeast G univ y 5 := by
  classical
  have single : Choice G A z ({x} : Finset α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact mx
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact spare.ezx
    · intro u hu w hw huw
      have eu : u = x := Finset.mem_singleton.mp hu
      have ew : w = x := Finset.mem_singleton.mp hw
      exact (huw (eu.trans ew.symm)).elim
  have hz3 : AtLeast G univ z 3 := by
    obtain ⟨I, hI, cardI⟩ := hz
    exact ⟨I, ⟨fun _ _ => Finset.mem_univ _, hI.2⟩, hn.trans cardI⟩
  obtain ⟨J, hJ, includeX, cardJ⟩ := extend_choice G thin A z {x} single n hz
  have hxJ : x ∈ J := includeX (Finset.mem_singleton_self x)
  let S := J.erase x
  have eraseCard : S.card + 1 = J.card := Finset.card_erase_add_one hxJ
  have inJ {p : α} (hpS : p ∈ S) : p ∈ J := (Finset.mem_erase.mp hpS).2
  have adjZ {p : α} (hpS : p ∈ S) : G.Adj z p := hJ.2.1 p (inJ hpS)
  have lowS {p : α} (hpS : p ∈ S) : AtLeast G univ p 3 := low p (hJ.1 (inJ hpS))
  have missX {p : α} (hpS : p ∈ S) : Miss G x p :=
    have ne : x ≠ p := (Finset.mem_erase.mp hpS).1.symm
    ⟨hJ.2.2 hxJ (inJ hpS) ne, ne⟩
  have contacts {p : α} (hpS : p ∈ S) :
      (G.Adj p b ∧ ¬ AtLeast G univ y 5) ∨ (G.Adj p c ∨ G.Adj p d) :=
    last_contacts G thin hp arm spare hx hz3 p (lowS hpS) (adjZ hpS) (missX hpS).symm
  have same {v p q : α} (hzv : z ≠ v) (hpS : p ∈ S) (hqS : q ∈ S)
      (epv : G.Adj p v) (eqv : G.Adj q v) : p = q :=
    thin hzv (adjZ hpS) epv.symm (adjZ hqS) eqv.symm
  have separate {p q : α} (hpS : p ∈ S) (hqS : q ∈ S)
      (epd : G.Adj p d) (eqc : G.Adj q c) : p = q := by
    by_contra ne
    have hqp : q ≠ p := fun e => ne e.symm
    exact no_separate G thin hp arm spare hx (lowS hpS) (low a ma)
      (adjZ hpS) (adjZ hqS) (missX hpS) (missX hqS)
      ⟨hJ.2.2 (inJ hqS) (inJ hpS) hqp, hqp⟩ epd eqc
  let B := S.filter (fun p => G.Adj p b)
  let C := S.filter (fun p => G.Adj p c ∨ G.Adj p d)
  have smallB : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hpB q hqB
    obtain ⟨hpS, epb⟩ := Finset.mem_filter.mp hpB
    obtain ⟨hqS, eqb⟩ := Finset.mem_filter.mp hqB
    exact same spare.mzb.2 hpS hqS epb eqb
  have smallC : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hpC q hqC
    obtain ⟨hpS, ep⟩ := Finset.mem_filter.mp hpC
    obtain ⟨hqS, eq⟩ := Finset.mem_filter.mp hqC
    rcases ep with epc | epd
    · rcases eq with eqc | eqd
      · exact same spare.mzc.2 hpS hqS epc eqc
      · exact (separate hqS hpS eqd epc).symm
    · rcases eq with eqc | eqd
      · exact separate hpS hqS epd eqc
      · exact same spare.mzd.2 hpS hqS epd eqd
  have cover : S ⊆ B ∪ C := by
    intro p hpS
    rcases contacts hpS with ⟨epb, _⟩ | ep
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpS, epb⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpS, ep⟩))
  have total : S.card ≤ B.card + C.card :=
    (Finset.card_le_card cover).trans (Finset.card_union_le B C)
  refine ⟨by omega, ?_⟩
  intro highY
  have coverC : S ⊆ C := by
    intro p hpS
    rcases contacts hpS with ⟨_, notHighY⟩ | ep
    · exact (notHighY highY).elim
    · exact Finset.mem_filter.mpr ⟨hpS, ep⟩
  have totalC : S.card ≤ C.card := Finset.card_le_card coverC
  omega

end

section

variable {α : Type} [DecidableEq α]

lemma closed_split (G : SimpleGraph α) (U D : Finset α) (sub : D ⊆ U) :
    ∃ C : Finset α, D ⊆ C ∧ C ⊆ U ∧
      (∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C) ∧
      (∀ a ∈ U \ C, ∀ b ∈ U, G.Adj a b → b ∈ U \ C) ∧
      (∀ T : Finset α, T ⊆ C \ D → T.Nonempty →
        (∀ a ∈ T, ∀ b ∈ C \ D, G.Adj a b → b ∈ T) → ∃ a ∈ D, ∃ b ∈ T, G.Adj a b) := by
  classical
  let F : Finset (Finset α) := U.powerset.filter (fun C =>
    D ⊆ C ∧ ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C)
  have hU : U ∈ F := by
    simp only [F, mem_filter, mem_powerset]
    exact ⟨Subset.rfl, sub, fun _ _ _ hb _ => hb⟩
  obtain ⟨C, hCF, hmin⟩ := Finset.exists_min_image F Finset.card ⟨U, hU⟩
  have hC : C ⊆ U ∧ D ⊆ C ∧ ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C := by
    simpa only [F, mem_filter, mem_powerset] using hCF
  refine ⟨C, hC.2.1, hC.1, hC.2.2, ?_, ?_⟩
  · intro a ha b hb hab
    refine mem_sdiff.mpr ⟨hb, ?_⟩
    intro hbC
    have haC := hC.2.2 b hbC a (mem_sdiff.mp ha).1 hab.symm
    exact (mem_sdiff.mp ha).2 haC
  · intro T hTC hT hclosed
    by_contra hcontact
    have hno : ∀ a ∈ D, ∀ b ∈ T, ¬ G.Adj a b := by
      simpa only [not_exists, not_and] using hcontact
    have hDC : D ⊆ C \ T := by
      intro a ha
      refine mem_sdiff.mpr ⟨hC.2.1 ha, ?_⟩
      intro haT
      exact (mem_sdiff.mp (hTC haT)).2 ha
    have hsmaller : C \ T ∈ F := by
      simp only [F, mem_filter, mem_powerset]
      refine ⟨fun a ha => hC.1 (mem_sdiff.mp ha).1, hDC, ?_⟩
      intro a ha b hb hab
      have haC := (mem_sdiff.mp ha).1
      have haT := (mem_sdiff.mp ha).2
      have hbC := hC.2.2 a haC b hb hab
      refine mem_sdiff.mpr ⟨hbC, ?_⟩
      intro hbT
      have haD : a ∉ D := by
        intro haD
        exact hno a haD b hbT hab
      have haT' := hclosed b hbT a (mem_sdiff.mpr ⟨haC, haD⟩) hab.symm
      exact haT haT'
    have hproper : C \ T ⊂ C := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨sdiff_subset, ?_⟩
      intro heq
      obtain ⟨a, haT⟩ := hT
      have haC := (mem_sdiff.mp (hTC haT)).1
      have : a ∈ C \ T := by
        rw [heq]
        exact haC
      exact (mem_sdiff.mp this).2 haT
    have := hmin (C \ T) hsmaller
    have := Finset.card_lt_card hproper
    omega

end

section

variable {α : Type} [DecidableEq α]

lemma finish_scores (w : α → ℕ) (x : α) (S U Z H : Finset α)
    (bad : 4 * (1 + S.card + U.card) < w x + (∑ v ∈ S, w v) + ∑ v ∈ U, w v)
    (zs : Z ⊆ S) (many : w x ≤ Z.card + 4) (low : ∀ z ∈ Z, w z ≤ 3)
    (high : ∀ v, v ∈ H ↔ v ∈ S ∧ 5 ≤ w v) (few : H.card ≤ 3)
    (bound : (∑ v ∈ U, w v) ≤ 4 * U.card)
    (loss : ∀ i ∈ H, (∑ v ∈ U, w v) + 3 * w i ≤ 4 * U.card + 3) :
    False := by
  classical
  let D := 4 * U.card - ∑ v ∈ U, w v
  have hD : D + (∑ v ∈ U, w v) = 4 * U.card := by
    dsimp [D]
    omega
  have hsH : H ⊆ S := by
    intro v hv
    exact ((high v).mp hv).1
  have hzfilter : S.filter (fun v => v ∈ Z) = Z := by
    ext v
    simp only [mem_filter]
    constructor
    · exact fun h => h.2
    · intro hv
      exact ⟨zs hv, hv⟩
  have hhfilter : S.filter (fun v => v ∈ H) = H := by
    ext v
    simp only [mem_filter]
    constructor
    · exact fun h => h.2
    · intro hv
      exact ⟨hsH hv, hv⟩
  have hpoint : ∀ v ∈ S, 3 * w v + (if v ∈ Z then 3 else 0) ≤
      12 + (if v ∈ H then D else 0) := by
    intro v hv
    by_cases hz : v ∈ Z
    · have hl := low v hz
      have hn : v ∉ H := by
        intro h
        have hh := ((high v).mp h).2
        omega
      simp only [hz, hn, if_true, if_false]
      omega
    · by_cases hh : v ∈ H
      · have hl := loss v hh
        simp only [hz, hh, if_true, if_false]
        omega
      · have hl : w v < 5 := by
          by_contra hn
          have : v ∈ H := (high v).mpr ⟨hv, by omega⟩
          exact hh this
        simp only [hz, hh, if_false]
        omega
  have hsum := Finset.sum_le_sum hpoint
  have hzsum : (∑ v ∈ S, (if v ∈ Z then 3 else 0)) = 3 * Z.card := by
    rw [← Finset.sum_filter]
    rw [hzfilter]
    simp [Nat.mul_comm]
  have hhsum : (∑ v ∈ S, (if v ∈ H then D else 0)) = H.card * D := by
    rw [← Finset.sum_filter]
    rw [hhfilter]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hzsum, hhsum] at hsum
  simp [← Finset.mul_sum] at hsum
  have hfew : H.card * D ≤ 3 * D := Nat.mul_le_mul_right D few
  omega

end

section
variable {α : Type} [DecidableEq α]

structure Partition (G : SimpleGraph α) (A : Finset α) (x : α)
    (S U : Finset α) : Prop where
  root : x ∈ A
  near : ∀ v, v ∈ S ↔ v ∈ A ∧ G.Adj x v
  far : ∀ v, v ∈ U ↔ v ∈ A ∧ Miss G x v

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma Partition.parts (p : Partition G A x S U) (v : α) (m : v ∈ A) :
    v = x ∨ v ∈ S ∨ v ∈ U := by
  by_cases h : v = x
  · exact .inl h
  by_cases e : G.Adj x v
  · exact .inr (.inl ((p.near v).2 ⟨m,e⟩))
  exact .inr (.inr ((p.far v).2 ⟨m,e,Ne.symm h⟩))

lemma Partition.totals (p : Partition G A x S U) (w : α → ℕ) :
    A.card = 1 + S.card + U.card ∧ (∑ v ∈ A, w v) = w x + (∑ v ∈ S, w v) + ∑ v ∈ U, w v := by
  have sep : Disjoint S U := disjoint_left.mpr fun v vs vu =>
    ((p.far v).1 vu).2.1 ((p.near v).1 vs).2
  have no : x ∉ S ∪ U := by
    intro m
    rcases mem_union.mp m with m | m
    · exact ((p.near x).1 m).2.ne rfl
    · exact ((p.far x).1 m).2.2 rfl
  have cover : A = insert x (S ∪ U) := by
    ext v
    rw [mem_insert,mem_union]
    refine ⟨p.parts v, ?_⟩
    rintro (rfl|vs|vu)
    · exact p.root
    · exact ((p.near v).1 vs).1
    · exact ((p.far v).1 vu).1
  rw [cover,card_insert_of_notMem no,card_union_of_disjoint sep,
    sum_insert no,sum_union sep]
  omega

variable [Fintype α]

structure Setting (G : SimpleGraph α) (A : Finset α) (I : α → Finset α) : Prop where
  conn : G.Connected
  thin : Thin G
  path : G.path ≤ 7
  choices : (∀ v, ∀ u ∈ I v, G.Adj v u) ∧ ∀ v, G.IsIndepSet (I v : Set α)
  inside : ∀ v, I v ⊆ A
  floorI : ∀ v ∈ A, 3 ≤ (I v).card
  closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
    (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T

lemma Setting.global (t : Setting G A I) {v : α} {n : ℕ} (h : n ≤ (I v).card) :
    AtLeast G univ v n :=
  ⟨I v, ⟨subset_univ _,t.choices.1 v,t.choices.2 v⟩, h⟩

lemma Setting.low (t : Setting G A I) (v : α) (hv : v ∈ A) :
    AtLeast G univ v 3 := t.global (t.floorI v hv)

lemma Setting.local_choice (t : Setting G A I) (v : α) : AtLeast G A v (I v).card :=
  ⟨I v, ⟨t.inside v,t.choices.1 v,t.choices.2 v⟩, le_rfl⟩

end

section
variable {α : Type}

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma contact_card [DecidableRel G.Adj] (thin : Thin G) (T : Finset α)
    (near : ∀ u ∈ T, G.Adj x u) {v : α} (neq : x ≠ v) :
    (T.filter (fun u => G.Adj u v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu w hw
  obtain ⟨huT, euv⟩ := Finset.mem_filter.mp hu
  obtain ⟨hwT, ewv⟩ := Finset.mem_filter.mp hw
  exact thin neq (near u huT) euv.symm (near w hwT) ewv.symm

variable [DecidableEq α] [Fintype α]

lemma arm_spares (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {y a b c d : α} (ys : y ∈ S) (ma : a ∈ A) (arm : Arm G x y a b c d) :
    (I y).card ≤ 4 ∧ ∃ Z : Finset α, Z ⊆ S ∧ (I x).card ≤ Z.card + 4 ∧
      ∀ z ∈ Z, (I z).card ≤ 3 := by
  classical
  have yA := ((p.near y).mp ys).1
  have single : Choice G A x ({y} : Finset α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact yA
    · intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact arm.exy
    · intro u hu w hw ne
      exact (ne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim
  obtain ⟨J, hJ, subJ, cardJ⟩ :=
    extend_choice G t.thin A x {y} single (I x).card (t.local_choice x)
  have hyJ : y ∈ J := subJ (Finset.mem_singleton_self y)
  let F (v : α) := J.filter (fun u => G.Adj u v)
  let Z := J.filter (fun z => ¬ (G.Adj z a ∨ G.Adj z b ∨ G.Adj z c ∨ G.Adj z d))
  have cover : J ⊆ Z ∪ ((F a ∪ F b) ∪ (F c ∪ F d)) := by
    intro z hz
    simp only [Finset.mem_union, F, Z, Finset.mem_filter, hz, true_and]
    tauto
  have bound : (I x).card ≤ Z.card + 4 := by
    have all := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have outer := Finset.card_union_le (F a ∪ F b) (F c ∪ F d)
    have ab := Finset.card_union_le (F a) (F b)
    have cd := Finset.card_union_le (F c) (F d)
    have ca : (F a).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxa.2
    have cb : (F b).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxb.2
    have cc : (F c).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxc.2
    have cd' : (F d).card ≤ 1 := contact_card t.thin J hJ.2.1 arm.mxd.2
    omega
  have spareBound (z : α) (hz : z ∈ Z) : (I z).card ≤ 3 ∧ ¬ AtLeast G univ y 5 := by
    obtain ⟨hzJ, no⟩ := Finset.mem_filter.mp hz
    have ez := hJ.2.1 z hzJ
    have different {v : α} (miss : Miss G x v) : z ≠ v :=
      fun eq => miss.1 (eq ▸ ez)
    have ney : z ≠ y := fun eq => no (Or.inl (eq.symm ▸ arm.eya))
    have sp : Spare G x y a b c d z :=
      ⟨ez.symm, ⟨hJ.2.2 hzJ hyJ ney, ney⟩,
        ⟨fun e => no (Or.inl e), different arm.mxa⟩,
        ⟨fun e => no (Or.inr (Or.inl e)), different arm.mxb⟩,
        ⟨fun e => no (Or.inr (Or.inr (Or.inl e))), different arm.mxc⟩,
        ⟨fun e => no (Or.inr (Or.inr (Or.inr e))), different arm.mxd⟩⟩
    exact spare_bounds G t.thin t.path arm sp (t.global hx) t.low p.root ma
      (I z).card (t.floorI z (hJ.1 hzJ)) (t.local_choice z)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  refine ⟨?_, Z, ?_, bound, fun w hw => (spareBound w hw).1⟩
  · by_contra h
    exact (spareBound z hz).2 (t.global (show 5 ≤ (I y).card by omega))
  · intro w hw
    have hwJ : w ∈ J := (Finset.mem_filter.mp hw).1
    exact (p.near w).mpr ⟨hJ.1 hwJ, hJ.2.1 w hwJ⟩

lemma few_high (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {y a b c d : α} (ys : y ∈ S) (ma : a ∈ A) (md : d ∈ A) (arm : Arm G x y a b c d)
    (H : Finset α) (high : ∀ v, v ∈ H ↔ v ∈ S ∧ 5 ≤ (I v).card) :
    H.card ≤ 3 := by
  classical
  have lowY := (arm_spares t p hx ys ma arm).1
  have contact (i : α) (hi : i ∈ H) : G.Adj i y ∨ G.Adj i b ∨ G.Adj i c := by
    obtain ⟨his, highI⟩ := (high i).mp hi
    obtain ⟨mi, exi⟩ := (p.near i).mp his
    by_contra no
    have niy : i ≠ y := by
      intro eq
      subst i
      omega
    have different {v : α} (miss : Miss G x v) : i ≠ v :=
      fun eq => miss.1 (eq ▸ exi)
    have mia : Miss G i a :=
      ⟨fun e => niy (t.thin arm.mxa.2 exi e.symm arm.exy arm.eya.symm), different arm.mxa⟩
    have mib : Miss G i b := ⟨fun e => no (Or.inr (Or.inl e)), different arm.mxb⟩
    have mic : Miss G i c := ⟨fun e => no (Or.inr (Or.inr e)), different arm.mxc⟩
    by_cases eid : G.Adj i d
    · have reversed : Arm G x i d c b a :=
        ⟨exi, eid, arm.ecd.symm, arm.ebc.symm, arm.eab.symm,
          arm.mxd, arm.mxc, arm.mxb, arm.mxa, mic, mib, mia,
          arm.mbd.symm, arm.mad.symm, arm.mac.symm⟩
      have lowI := (arm_spares t p hx his md reversed).1
      omega
    · have sp : Spare G x y a b c d i :=
        ⟨exi.symm, ⟨fun e => no (Or.inl e), niy⟩, mia, mib, mic, ⟨eid, different arm.mxd⟩⟩
      have lowI := (spare_bounds G t.thin t.path arm sp (t.global hx) t.low p.root ma
        (I i).card (t.floorI i mi) (t.local_choice i)).1
      omega
  let F (v : α) := H.filter (fun u => G.Adj u v)
  have cover : H ⊆ F y ∪ (F b ∪ F c) := by
    intro i hi
    simpa only [Finset.mem_union, F, Finset.mem_filter, hi, true_and] using contact i hi
  have nearH (i : α) (hi : i ∈ H) : G.Adj x i := ((p.near i).mp ((high i).mp hi).1).2
  have smallY : (F y).card ≤ 1 := contact_card t.thin H nearH arm.exy.ne
  have smallB : (F b).card ≤ 1 := contact_card t.thin H nearH arm.mxb.2
  have smallC : (F c).card ≤ 1 := contact_card t.thin H nearH arm.mxc.2
  have all := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have bc := Finset.card_union_le (F b) (F c)
  omega

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

open WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma outside (p : Partition G A x S U) (t : Setting G A I) {V : Finset α}
    (vu : V ⊆ U) (vc : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V) :
    (∀ v ∈ V, I v ⊆ V ∪ S) ∧
    (∀ T : Finset α, T ⊆ V → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ V, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) := by
  classical
  constructor
  · intro v hv a ha
    have va := t.choices.1 v a ha
    rcases p.parts a (t.inside v ha) with rfl | haS | haU
    · exact False.elim (((p.far v).1 (vu hv)).2.1 va.symm)
    · exact mem_union.mpr (Or.inr haS)
    · exact mem_union.mpr (Or.inl (vc v hv a haU va))
  · intro T hTV hn hc
    by_contra hno
    have hnone : ∀ a ∈ S, ∀ b ∈ T, ¬ G.Adj a b := by
      simpa only [not_exists, not_and] using hno
    have hTA : T ⊆ A := fun v hv => ((p.far v).1 (vu (hTV hv))).1
    have hclose : ∀ a ∈ T, ∀ b ∈ A, G.Adj a b → b ∈ T := by
      intro a ha b hb hab
      rcases p.parts b hb with rfl | hbS | hbU
      · exact False.elim (((p.far a).1 (vu (hTV ha))).2.1 hab.symm)
      · exact False.elim (hnone b hbS a ha hab.symm)
      · exact hc a ha b (vc a (hTV ha) b hbU hab) hab
    have hxT := t.closed T hTA hn hclose p.root
    exact ((p.far x).1 (vu (hTV hxT))).2.2 rfl
lemma near_count (p : Partition G A x S U) (t : Setting G A I) [DecidableRel G.Adj] :
    (I x).card ≤ S.card ∧ (∑ v ∈ S, (I v).card) ≤ S.card + U.card ∧
    ∀ y ∈ S, (I y).card ≤ 1 + (U.filter (G.Adj y)).card := by
  classical
  have hxU : x ∉ U := fun hx => ((p.far x).1 hx).2.2 rfl
  have hxS : I x ⊆ S := by
    intro a ha
    exact (p.near a).2 ⟨t.inside x ha, t.choices.1 x a ha⟩
  have hone : ∀ y ∈ S, (I y ∩ (A \ U)).card ≤ 1 := by
    intro y hy
    apply localOne G I t.thin t.choices ((p.near y).1 hy).2
    intro a ha hya
    have haA := (mem_sdiff.mp ha).1
    have haU := (mem_sdiff.mp ha).2
    rcases p.parts a haA with rfl | haS | haU'
    · exact Or.inl rfl
    · exact Or.inr ((p.near a).1 haS).2
    · exact False.elim (haU haU')
  have hsplit : ∀ y, (I y).card ≤ (I y ∩ (A \ U)).card + (I y ∩ U).card := by
    intro y
    have hsub : I y ⊆ (I y ∩ (A \ U)) ∪ (I y ∩ U) := by
      intro a ha
      by_cases h : a ∈ U
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨ha, h⟩))
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha, mem_sdiff.mpr ⟨t.inside y ha, h⟩⟩))
    exact le_trans (card_le_card hsub) (card_union_le _ _)
  have hinter : ∀ y, (I y ∩ U).card ≤ (U.filter (G.Adj y)).card := by
    intro y
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_inter.mp ha).2, t.choices.1 y a (mem_inter.mp ha).1⟩
  have hin := incoming G I t.thin t.choices (fun y hy => ((p.near y).1 hy).2) hxU
  refine ⟨card_le_card hxS, ?_, ?_⟩
  · calc
      (∑ v ∈ S, (I v).card) ≤ ∑ v ∈ S, ((I v ∩ (A \ U)).card + (I v ∩ U).card) :=
        sum_le_sum (fun y _ => hsplit y)
      _ = (∑ v ∈ S, (I v ∩ (A \ U)).card) + ∑ v ∈ S, (I v ∩ U).card := sum_add_distrib
      _ ≤ S.card + U.card := by
        have hsum : (∑ v ∈ S, (I v ∩ (A \ U)).card) ≤ S.card := by
          calc
            _ ≤ ∑ _v ∈ S, 1 := sum_le_sum hone
            _ = _ := by simp
        exact Nat.add_le_add hsum hin
  · intro y hy
    exact le_trans (hsplit y) (Nat.add_le_add (hone y hy) (hinter y))

end

section
variable {α : Type}

open WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

structure Route (G : SimpleGraph α) (x : α) (S U : Finset α) (f : ℕ → α) (n : ℕ) : Prop where
  edge : ∀ i, i + 1 < n → G.Adj (f i) (f (i+1))
  skip : ∀ i j, j < n → i + 2 ≤ j → Miss G (f i) (f j)
  src : f 0 = x
  first : f 1 ∈ S
  later : ∀ i, 2 ≤ i → i < n → f i ∈ U

variable {f : ℕ → α} {n : ℕ}


lemma Route.arm (r : Route G x S U f n) (h : 6 ≤ n) :
    Arm G x (f 1) (f 2) (f 3) (f 4) (f 5) := by
  rw [← r.src]
  exact ⟨(r.edge 0 (by omega)),
    (r.edge 1 (by omega)), (r.edge 2 (by omega)),
    (r.edge 3 (by omega)), (r.edge 4 (by omega)),
    (r.skip 0 2 (by omega) (by decide)), (r.skip 0 3 (by omega) (by decide)),
    (r.skip 0 4 (by omega) (by decide)), (r.skip 0 5 (by omega) (by decide)),
    (r.skip 1 3 (by omega) (by decide)), (r.skip 1 4 (by omega) (by decide)),
    (r.skip 1 5 (by omega) (by decide)), (r.skip 2 4 (by omega) (by decide)),
    (r.skip 2 5 (by omega) (by decide)), (r.skip 3 5 (by omega) (by decide))⟩

variable [DecidableEq α] [Fintype α]

lemma Route.six (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    (r : Route G x S U f n) : n ≤ 6 := by
  by_contra! h
  have ha := t.low (f 2) (((p.far _).1 (r.later 2 (by decide) (by omega))).1)
  have hx' : AtLeast G univ (f 0) 5 := by
    rw [r.src]
    exact t.global hx
  exact no_high_seven G t.thin t.path (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) hx' ha
    (r.edge 0 (by omega)) (r.edge 1 (by omega))
    (r.edge 2 (by omega)) (r.edge 3 (by omega))
    (r.edge 4 (by omega)) (r.edge 5 (by omega))
    (r.skip 0 2 (by omega) (by decide)) (r.skip 0 3 (by omega) (by decide))
    (r.skip 0 4 (by omega) (by decide)) (r.skip 0 5 (by omega) (by decide))
    (r.skip 0 6 (by omega) (by decide)) (r.skip 1 3 (by omega) (by decide))
    (r.skip 1 4 (by omega) (by decide)) (r.skip 1 5 (by omega) (by decide))
    (r.skip 1 6 (by omega) (by decide)) (r.skip 2 4 (by omega) (by decide))
    (r.skip 2 5 (by omega) (by decide)) (r.skip 2 6 (by omega) (by decide))
    (r.skip 3 5 (by omega) (by decide)) (r.skip 3 6 (by omega) (by decide))
    (r.skip 4 6 (by omega) (by decide))

lemma route_score (t : Setting G A I) [DecidableRel G.Adj] (x : α) (S U : Finset α)
    (hs : ∀ v ∈ S, G.Adj x v) (hu : ∀ v ∈ U, Miss G x v)
    (hr : ∀ T : Finset α, T ⊆ U → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b)
    (k : ℕ) (h : ∀ f n, 3 ≤ n → Route G x S U f n → n ≤ k + 2) :
    (∑ v ∈ U, (I v ∩ (U ∪ S)).card) ≤ k * U.card := by
  have z := terminal_sum G I t.conn t.thin t.choices x S U (fun _ => k) 0 hs hu hr
    (fun f n hn hf h0 h1 hU => h f n hn ⟨hf.1,hf.2,h0,h1,hU⟩)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at z
  refine le_trans (sum_le_sum ?_) z
  intro v _
  exact Nat.le_add_right _ _

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

open WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma score_piece (t : Setting G A I) (p : Partition G A x S U) [DecidableRel G.Adj]
    {V : Finset α} (vu : V ⊆ U) (cl : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V)
    (k : ℕ) (hb : ∀ f n, 3 ≤ n → Route G x S U f n → n ≤ k+2) :
    (∑ v ∈ V, (I v).card) ≤ k * V.card := by
  obtain ⟨sub,reach⟩ := outside p t vu cl
  have sc := route_score t x S V (fun y m => ((p.near _).1 m).2)
    (fun u m => ((p.far _).1 (vu m)).2) reach k (by
      intro f n hn r
      exact hb f n hn ⟨r.edge,r.skip,r.src,r.first,fun i l h => vu (r.later i l h)⟩)
  refine le_trans (sum_le_sum ?_) sc
  intro v mv
  rw [inter_eq_left.mpr (sub v mv)]

lemma branch_count (t : Setting G A I) (p : Partition G A x S U)
    [DecidableRel G.Adj] {y : α} (ys : y ∈ S) {C D : Finset α} (cu : C ⊆ U)
    (cc : ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C)
    (dc : D ⊆ C) (yd : ∀ v ∈ D, G.Adj y v) :
    (∑ v ∈ D, (I v).card) ≤ C.card ∧
    ∀ v ∈ C \ D, (I v).card ≤ (I v ∩ ((C \ D) ∪ D)).card + 1 := by
  have sub := (outside p t cu cc).1
  have xy := ((p.near y).1 ys).2
  have yu : y ∉ C := fun my => ((p.far _).1 (cu my)).2.1 xy
  have adj (u) (hu : u ∈ S) := ((p.near _).1 hu).2
  have uniq {v a : α} (mv : v ∈ D) (ma : a ∈ S) (va : G.Adj v a) : a = y :=
    t.thin ((p.far _).1 (cu (dc mv))).2.2 (adj a ma) va xy (yd v mv).symm
  constructor
  · have cross := incoming G I t.thin t.choices yd
      (show y ∉ C \ D from fun h => yu (mem_sdiff.mp h).1)
    have tot : (∑ v ∈ D, (I v).card) ≤ ∑ v ∈ D, (1 + (I v ∩ (C \ D)).card) := by
      apply sum_le_sum
      intro v mv
      have one := localOne G I t.thin t.choices (yd v mv) (T := D ∪ S) (by
        intro a ma e
        rcases mem_union.mp ma with m | m
        · exact Or.inr (yd a m)
        · exact Or.inl (uniq mv m e))
      have cover : I v ⊆ (D ∪ S) ∪ (C \ D) := by
        intro a ma
        rcases mem_union.mp (sub v (dc mv) ma) with aC | aS
        · by_cases m : a ∈ D
          · exact mem_union_left _ (mem_union_left _ m)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨aC,m⟩)
        · exact mem_union_left _ (mem_union_right _ aS)
      have z := splitWt I (D ∪ S) (C \ D) v
      rw [inter_eq_left.mpr cover] at z
      exact le_trans z (Nat.add_le_add_right one _)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at tot
    have m := card_sdiff_add_card_eq_card dc
    omega
  · intro v mv
    have uv := (mem_sdiff.mp mv).1
    have one : (I v ∩ S).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ma b mb
      obtain ⟨ia,sa⟩ := mem_inter.mp ma
      obtain ⟨ib,sb⟩ := mem_inter.mp mb
      exact t.thin ((p.far _).1 (cu uv)).2.2 (adj a sa) (t.choices.1 v a ia)
        (adj b sb) (t.choices.1 v b ib)
    have z := splitWt I C S v
    rw [inter_eq_left.mpr (sub v uv)] at z
    rw [sdiff_union_of_subset dc]
    exact le_trans z (Nat.add_le_add_left one _)

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

open WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma first_low (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {f : ℕ → α} {n : ℕ} (r : Route G x S U f n) (h : 6 ≤ n) :
    (I (f 1)).card ≤ 4 :=
  (arm_spares t p hx r.first ((p.far _).mp (r.later 2 (by decide) (by omega))).1
    (r.arm h)).1

lemma second_budget (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    {y : α} (ys : y ∈ S) (hy : 5 ≤ (I y).card)
    {C D : Finset α} (cu : C ⊆ U) (dc : D ⊆ C) (adj : ∀ v ∈ D, G.Adj y v)
    (f : ℕ → α) (n : ℕ) (hn : 3 ≤ n) (r : Route G y D (C \ D) f n) : n ≤ 2 + 2 := by
  have near : ∀ z ∈ ({y} : Finset α), G.Adj x z := by
    intro z mz
    rw [mem_singleton.mp mz]
    exact ((p.near y).1 ys).2
  have far : ∀ v ∈ C, ¬ G.Adj x v ∧ x ≠ v := fun v m => ((p.far v).1 (cu m)).2
  have drop := terminal_drop G (H := fun _ => 3) (m := 0) far near (mem_singleton_self y)
    dc adj (by
      intro q l _ path src fst rest
      have e := mem_singleton.mp fst
      have rt : Route G x S U q l := ⟨path.1,path.2,src,e.symm ▸ ys,
        fun i lo hi => cu (rest i lo hi)⟩
      have low : 6 ≤ l → (I y).card ≤ 4 := by
        intro long
        rw [← e]
        exact first_low t p hx rt long
      dsimp
      omega)
  have z := drop.2 f n hn ⟨r.edge,r.skip⟩ r.src r.first r.later
  dsimp at z
  omega

lemma high_loss (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card)
    [DecidableRel G.Adj] (y : α) (ys : y ∈ S) (hy : 5 ≤ (I y).card) :
    (∑ v ∈ U, (I v).card) + 3 * (I y).card ≤ 4 * U.card + 3 := by
  let D := U.filter (G.Adj y)
  have du : D ⊆ U := filter_subset _ _
  have yd (v) (m : v ∈ D) := (mem_filter.mp m).2
  obtain ⟨C,dc,cu,cc,cl,reach⟩ := closed_split G U D du
  have rest := score_piece t p (V := U \ C) sdiff_subset cl 4
    (fun _ _ _ r => r.six t p hx)
  have detached (v : α) (mv : v ∈ C \ D) : Miss G y v := by
    obtain ⟨mc,nd⟩ := mem_sdiff.mp mv
    refine ⟨fun e => nd (mem_filter.mpr ⟨cu mc,e⟩), ?_⟩
    exact fun eq => ((p.far _).mp (cu mc)).2.1 (eq ▸ ((p.near y).mp ys).2)
  have budget := route_score t y D (C \ D) yd detached reach 2
    (second_budget t p hx ys hy cu dc yd)
  obtain ⟨first,loss⟩ := branch_count t p ys cu cc dc yd
  have bound := sum_le_sum loss
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at bound
  have cardD := card_sdiff_add_card_eq_card dc
  have cardC := card_sdiff_add_card_eq_card cu
  have part := sum_sdiff dc (f := fun v => (I v).card)
  have total := sum_sdiff cu (f := fun v => (I v).card)
  have ysize : (I y).card ≤ 1 + D.card := (near_count p t).2.2 y ys
  omega

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma enough (t : Setting G A I) (p : Partition G A x S U) (hx : 5 ≤ (I x).card) [DecidableRel G.Adj]
    (bad : 4 * A.card < ∑ v ∈ A, (I v).card) :
    ∃ f n, Route G x S U f n ∧ 6 ≤ n := by
  by_contra no
  have hb : ∀ f n, 3 ≤ n → Route G x S U f n → n ≤ 3 + 2 := by
    intro f n _ r
    by_contra! h
    exact no ⟨f,n,r,by omega⟩
  have su := score_piece t p (V := U) Subset.rfl (fun _ _ _ m _ => m) 3 hb
  obtain ⟨sx,ss,_⟩ := near_count p t
  obtain ⟨card,split⟩ := p.totals (fun v => (I v).card)
  omega

lemma mean_four (t : Setting G A I) :
    (∑ v ∈ A, (I v).card) ≤ 4 * A.card := by
  classical
  by_contra! bad
  obtain ⟨x,mx,hx⟩ : ∃ x ∈ A, 5 ≤ (I x).card := by
    by_contra! no
    have b : (∑ v ∈ A, (I v).card) ≤ ∑ _v ∈ A, 4 :=
      sum_le_sum fun v mv => Nat.le_of_lt_succ (no v mv)
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at b
    exact (not_le_of_gt bad) b
  let S := A.filter (G.Adj x)
  let U := A.filter (Miss G x)
  have p : Partition G A x S U := ⟨mx,fun _ => mem_filter,fun _ => mem_filter⟩
  obtain ⟨f,n,r,six⟩ := enough t p hx bad
  have a := ((p.far _).mp (r.later 2 (by decide) (by omega))).1
  have d := ((p.far _).mp (r.later 5 (by decide) (by omega))).1
  obtain ⟨_,Z,zs,many,low⟩ := arm_spares t p hx r.first a (r.arm six)
  let H := S.filter (fun v => 5 ≤ (I v).card)
  have high (v : α) : v ∈ H ↔ v ∈ S ∧ 5 ≤ (I v).card := mem_filter
  have few := few_high t p hx r.first a d (r.arm six) H high
  have su := score_piece t p (V := U) Subset.rfl (fun _ _ _ m _ => m) 4
    (fun _ _ _ rt => rt.six t p hx)
  obtain ⟨card,split⟩ := p.totals (fun v => (I v).card)
  rw [card,split] at bad
  exact finish_scores (fun v => (I v).card) x S U Z H bad zs many low high few su
    (fun i hi => high_loss t p hx i ((high i).mp hi).1 ((high i).mp hi).2)

end

end RadThree


-- Case k ≥ 5.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/439299
-- Step WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2.H3: hypothesis H3 of reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2
-- Credit: @flash631

-- Let the score at v be the largest number of independent neighbors in A.
-- With no four-cycle and no induced path on k+4 vertices, a minimal set A
-- of mean score above k cannot exist under the local hypotheses below.
-- The radius in H3 supplies the path bound. The argument works for k ≥ 5.
--
-- The path count uses @xor2k and @akhtyamovpavel, the minimal set argument
-- uses @mattdax, and the earlier path lemmas are due to @MrSeizy and
-- @jagong-cmu. The reduction supplies the terminal weight estimate.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/436713

-- Credit: @flash631, earlier k = 4 proof, adapted to k ≥ 5.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/437799
-- Uses the rooted path argument of @xor2k and @akhtyamovpavel as in PR 436713.
open SimpleGraph Finset
namespace HighCase

-- 1. Independent neighborhoods, deletion, and rooted paths.

section
variable {α : Type}

/-- Two different vertices have at most one common neighbor. -/
def Thin (G : SimpleGraph α) : Prop :=
  ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

def Miss (G : SimpleGraph α) (x y : α) : Prop := ¬ G.Adj x y ∧ x ≠ y

def Choice (G : SimpleGraph α) (A : Finset α) (v : α) (I : Finset α) : Prop :=
  I ⊆ A ∧ (∀ a ∈ I, G.Adj v a) ∧ G.IsIndepSet (I : Set α)

def AtLeast (G : SimpleGraph α) (A : Finset α) (v : α) (n : ℕ) : Prop :=
  ∃ I : Finset α, Choice G A v I ∧ n ≤ I.card

lemma Miss.symm {G : SimpleGraph α} {x y : α} (h : Miss G x y) : Miss G y x :=
  ⟨fun a => h.1 a.symm, h.2.symm⟩

end

section

variable {α : Type} [DecidableEq α]

lemma extend_choice (G : SimpleGraph α) (thin : Thin G) (A : Finset α) (v : α)
    (T : Finset α) (hT : Choice G A v T) (n : ℕ) (hn : AtLeast G A v n) :
    ∃ J : Finset α, Choice G A v J ∧ T ⊆ J ∧ n ≤ J.card := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨J, hJ, hJn⟩ := hn
    exact ⟨J, hJ, Finset.empty_subset J, hJn⟩
  | @insert a T _ ih =>
    have hTsub : T ⊆ insert a T := fun _ hx => Finset.mem_insert.mpr (Or.inr hx)
    have haT : a ∈ insert a T := by simp
    have hva : G.Adj v a := hT.2.1 a haT
    have hT' : Choice G A v T :=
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

end

section

variable {α : Type} [DecidableEq α]

lemma exact_labels (G : SimpleGraph α) (thin : Thin G) (x : α) (v : ℕ → α) (m : ℕ)
    (I : Finset α) (bound : m ≤ I.card) (near : ∀ a ∈ I, G.Adj x a)
    (far : ∀ i, i < m → x ≠ v i)
    (cover : ∀ a ∈ I, ∃ i, i < m ∧ G.Adj a (v i)) :
    I.card = m ∧ ∃ a : ℕ → α, (∀ i, i < m → a i ∈ I) ∧
      (∀ i j, i < m → j < m → (G.Adj (a i) (v j) ↔ i = j)) ∧
      (∀ w ∈ I, ∃ i, i < m ∧ w = a i) := by
  classical
  let f : α → ℕ := fun w => if hw : w ∈ I then Classical.choose (cover w hw) else 0
  have hf (w : α) (hw : w ∈ I) : f w < m ∧ G.Adj w (v (f w)) := by
    simpa only [f, dif_pos hw] using Classical.choose_spec (cover w hw)
  have inj : Set.InjOn f (↑I : Set α) := by
    intro u hu w hw he
    have huI : u ∈ I := hu
    have hwI : w ∈ I := hw
    apply thin (far (f u) (hf u huI).1) (near u huI) (hf u huI).2.symm (near w hwI)
    rw [he]
    exact (hf w hwI).2.symm
  have sub : I.image f ⊆ range m := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hf w hw).1
  have hc : (I.image f).card = I.card := card_image_of_injOn inj
  have image_eq : I.image f = range m := by
    apply eq_of_subset_of_card_le sub
    simpa only [hc, card_range] using bound
  have card_eq : I.card = m := by
    rw [← hc, image_eq, card_range]
  have pre (i : ℕ) (hi : i < m) : ∃ w ∈ I, f w = i := by
    apply mem_image.mp
    rw [image_eq]
    exact mem_range.mpr hi
  let a : ℕ → α := fun i => if hi : i < m then Classical.choose (pre i hi) else x
  have ha (i : ℕ) (hi : i < m) : a i ∈ I ∧ f (a i) = i := by
    simpa only [a, dif_pos hi] using Classical.choose_spec (pre i hi)
  have adj (i : ℕ) (hi : i < m) : G.Adj (a i) (v i) := by
    have h := (hf _ (ha i hi).1).2
    rwa [(ha i hi).2] at h
  refine ⟨card_eq, a, fun i hi => (ha i hi).1, ?_, ?_⟩
  · intro i j hi hj
    constructor
    · intro hij
      have e : a i = a j :=
        thin (far j hj) (near _ (ha i hi).1) hij.symm (near _ (ha j hj).1) (adj j hj).symm
      exact (ha i hi).2.symm.trans ((congrArg f e).trans (ha j hj).2)
    · rintro rfl
      exact adj i hi
  · intro w hw
    have hi := (hf w hw).1
    exact ⟨f w, hi, inj (show w ∈ (↑I : Set α) from hw)
        (show a (f w) ∈ (↑I : Set α) from (ha (f w) hi).1) (ha (f w) hi).2.symm⟩

end

section

variable {α : Type} [DecidableEq α]

lemma forced_labels (G : SimpleGraph α) (thin : Thin G) (A : Finset α)
    (x y : α) (v : ℕ → α) (m : ℕ) (mp : 0 < m)
    (hx : AtLeast G A x m) (hy : y ∈ A) (xy : G.Adj x y) (yv : G.Adj y (v 0))
    (far : ∀ i, i < m → Miss G x (v i))
    (hit : ∀ w ∈ A, G.Adj x w → Miss G w y → ∃ i, i < m ∧ G.Adj w (v i)) :
    ∃ l : ℕ → α, l 0 = y ∧
      (∀ i, i < m → l i ∈ A ∧ G.Adj x (l i) ∧ G.Adj (l i) (v i)) ∧
      (∀ i j, i < m → j < m → i ≠ j → Miss G (l i) (l j) ∧ Miss G (l i) (v j)) := by
  have single : Choice G A x ({y} : Finset α) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact hy
    · intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact xy
    · intro u hu w hw huw
      have h1 : u = y := Finset.mem_singleton.mp hu
      have h2 : w = y := Finset.mem_singleton.mp hw
      exact (huw (h1.trans h2.symm)).elim
  obtain ⟨J, hJ, yJ, bound⟩ := extend_choice G thin A x {y} single m hx
  have hyJ : y ∈ J := yJ (Finset.mem_singleton_self y)
  have cover (w : α) (hw : w ∈ J) : ∃ i, i < m ∧ G.Adj w (v i) := by
    by_cases eq : w = y
    · subst w
      exact ⟨0, mp, yv⟩
    · exact hit w (hJ.1 hw) (hJ.2.1 w hw) ⟨hJ.2.2 hw hyJ eq, eq⟩
  obtain ⟨_, l, hl, hadj, surj⟩ :=
    exact_labels G thin x v m J bound hJ.2.1 (fun i hi => (far i hi).2) cover
  have lzero : l 0 = y := by
    obtain ⟨i, hi, hyl⟩ := surj y hyJ
    have h : G.Adj (l i) (v 0) := by rwa [← hyl]
    have hz := (hadj i 0 hi mp).mp h
    subst i
    exact hyl.symm
  have diagonal (i : ℕ) (hi : i < m) : G.Adj (l i) (v i) :=
    (hadj i i hi hi).mpr rfl
  refine ⟨l, lzero, fun i hi => ⟨hJ.1 (hl i hi), hJ.2.1 _ (hl i hi), diagonal i hi⟩, ?_⟩
  intro i j hi hj hij
  have cross : ¬ G.Adj (l i) (v j) := fun edge => hij ((hadj i j hi hj).mp edge)
  have distinct : l i ≠ l j := by
    intro eq
    apply cross
    rw [eq]
    exact diagonal j hj
  refine ⟨⟨hJ.2.2 (hl i hi) (hl j hj) distinct, distinct⟩, cross, ?_⟩
  intro eq
  apply (far j hj).1
  rw [← eq]
  exact hJ.2.1 _ (hl i hi)

end
section
variable {α : Type} [DecidableEq α]

structure Partition (G : SimpleGraph α) (A : Finset α) (x : α)
    (S U : Finset α) : Prop where
  root : x ∈ A
  near : ∀ v, v ∈ S ↔ v ∈ A ∧ G.Adj x v
  far : ∀ v, v ∈ U ↔ v ∈ A ∧ Miss G x v

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma Partition.parts (p : Partition G A x S U) (v : α) (m : v ∈ A) :
    v = x ∨ v ∈ S ∨ v ∈ U := by
  by_cases h : v = x
  · exact .inl h
  by_cases e : G.Adj x v
  · exact .inr (.inl ((p.near v).2 ⟨m,e⟩))
  exact .inr (.inr ((p.far v).2 ⟨m,e,Ne.symm h⟩))

lemma Partition.totals (p : Partition G A x S U) (w : α → ℕ) :
    A.card = 1 + S.card + U.card ∧ (∑ v ∈ A, w v) = w x + (∑ v ∈ S, w v) + ∑ v ∈ U, w v := by
  have sep : Disjoint S U := disjoint_left.mpr fun v vs vu =>
    ((p.far v).1 vu).2.1 ((p.near v).1 vs).2
  have no : x ∉ S ∪ U := by
    intro m
    rcases mem_union.mp m with m | m
    · exact ((p.near x).1 m).2.ne rfl
    · exact ((p.far x).1 m).2.2 rfl
  have cover : A = insert x (S ∪ U) := by
    ext v
    rw [mem_insert,mem_union]
    refine ⟨p.parts v, ?_⟩
    rintro (rfl|vs|vu)
    · exact p.root
    · exact ((p.near v).1 vs).1
    · exact ((p.far v).1 vu).1
  rw [cover,card_insert_of_notMem no,card_union_of_disjoint sep,
    sum_insert no,sum_union sep]
  omega

variable [Fintype α]

variable {k : ℕ}

structure Setting (G : SimpleGraph α) (A : Finset α) (I : α → Finset α) (k : ℕ) : Prop where
  conn : G.Connected
  thin : Thin G
  path : G.path ≤ k + 3
  five : 5 ≤ k
  large : k * A.card < ∑ v ∈ A, (I v).card
  minimal : ∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
    ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
    (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card
  maximum : ∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
    G.IsIndepSet (S : Set α) → S.card ≤ (I v).card
  half : ∀ v ∈ A, k < 2 * (I v).card
  choices : (∀ v, ∀ u ∈ I v, G.Adj v u) ∧ ∀ v, G.IsIndepSet (I v : Set α)
  inside : ∀ v, I v ⊆ A
  floorI : ∀ v ∈ A, 3 ≤ (I v).card
  closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
    (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T

lemma Setting.global (t : Setting G A I k) {v : α} {n : ℕ} (h : n ≤ (I v).card) :
    AtLeast G univ v n :=
  ⟨I v, ⟨subset_univ _,t.choices.1 v,t.choices.2 v⟩, h⟩

lemma Setting.low (t : Setting G A I k) (v : α) (hv : v ∈ A) :
    AtLeast G univ v 3 := t.global (t.floorI v hv)

lemma Setting.local_choice (t : Setting G A I k) (v : α) : AtLeast G A v (I v).card :=
  ⟨I v, ⟨t.inside v,t.choices.1 v,t.choices.2 v⟩, le_rfl⟩

end

section
variable {α : Type}

variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

lemma contact_card [DecidableRel G.Adj] (thin : Thin G) (T : Finset α)
    (near : ∀ u ∈ T, G.Adj x u) {v : α} (neq : x ≠ v) :
    (T.filter (fun u => G.Adj u v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu w hw
  obtain ⟨huT, euv⟩ := Finset.mem_filter.mp hu
  obtain ⟨hwT, ewv⟩ := Finset.mem_filter.mp hw
  exact thin neq (near u huT) euv.symm (near w hwT) ewv.symm

end

section
variable {α : Type} [DecidableEq α] [Fintype α]

open WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

variable {k : ℕ}

lemma outside (p : Partition G A x S U) (t : Setting G A I k) {V : Finset α}
    (vu : V ⊆ U) (vc : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V) :
    (∀ v ∈ V, I v ⊆ V ∪ S) ∧
    (∀ T : Finset α, T ⊆ V → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ V, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b) := by
  classical
  constructor
  · intro v hv a ha
    have va := t.choices.1 v a ha
    rcases p.parts a (t.inside v ha) with rfl | haS | haU
    · exact False.elim (((p.far v).1 (vu hv)).2.1 va.symm)
    · exact mem_union.mpr (Or.inr haS)
    · exact mem_union.mpr (Or.inl (vc v hv a haU va))
  · intro T hTV hn hc
    by_contra hno
    have hnone : ∀ a ∈ S, ∀ b ∈ T, ¬ G.Adj a b := by
      simpa only [not_exists, not_and] using hno
    have hTA : T ⊆ A := fun v hv => ((p.far v).1 (vu (hTV hv))).1
    have hclose : ∀ a ∈ T, ∀ b ∈ A, G.Adj a b → b ∈ T := by
      intro a ha b hb hab
      rcases p.parts b hb with rfl | hbS | hbU
      · exact False.elim (((p.far a).1 (vu (hTV ha))).2.1 hab.symm)
      · exact False.elim (hnone b hbS a ha hab.symm)
      · exact hc a ha b (vc a (hTV ha) b hbU hab) hab
    have hxT := t.closed T hTA hn hclose p.root
    exact ((p.far x).1 (vu (hTV hxT))).2.2 rfl
lemma near_count (p : Partition G A x S U) (t : Setting G A I k) [DecidableRel G.Adj] :
    (I x).card ≤ S.card ∧ (∑ v ∈ S, (I v).card) ≤ S.card + U.card ∧
    ∀ y ∈ S, (I y).card ≤ 1 + (U.filter (G.Adj y)).card := by
  classical
  have hxU : x ∉ U := fun hx => ((p.far x).1 hx).2.2 rfl
  have hxS : I x ⊆ S := by
    intro a ha
    exact (p.near a).2 ⟨t.inside x ha, t.choices.1 x a ha⟩
  have hone : ∀ y ∈ S, (I y ∩ (A \ U)).card ≤ 1 := by
    intro y hy
    apply localOne G I t.thin t.choices ((p.near y).1 hy).2
    intro a ha hya
    have haA := (mem_sdiff.mp ha).1
    have haU := (mem_sdiff.mp ha).2
    rcases p.parts a haA with rfl | haS | haU'
    · exact Or.inl rfl
    · exact Or.inr ((p.near a).1 haS).2
    · exact False.elim (haU haU')
  have hsplit : ∀ y, (I y).card ≤ (I y ∩ (A \ U)).card + (I y ∩ U).card := by
    intro y
    have hsub : I y ⊆ (I y ∩ (A \ U)) ∪ (I y ∩ U) := by
      intro a ha
      by_cases h : a ∈ U
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨ha, h⟩))
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha, mem_sdiff.mpr ⟨t.inside y ha, h⟩⟩))
    exact le_trans (card_le_card hsub) (card_union_le _ _)
  have hinter : ∀ y, (I y ∩ U).card ≤ (U.filter (G.Adj y)).card := by
    intro y
    apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_inter.mp ha).2, t.choices.1 y a (mem_inter.mp ha).1⟩
  have hin := incoming G I t.thin t.choices (fun y hy => ((p.near y).1 hy).2) hxU
  refine ⟨card_le_card hxS, ?_, ?_⟩
  · calc
      (∑ v ∈ S, (I v).card) ≤ ∑ v ∈ S, ((I v ∩ (A \ U)).card + (I v ∩ U).card) :=
        sum_le_sum (fun y _ => hsplit y)
      _ = (∑ v ∈ S, (I v ∩ (A \ U)).card) + ∑ v ∈ S, (I v ∩ U).card := sum_add_distrib
      _ ≤ S.card + U.card := by
        have hsum : (∑ v ∈ S, (I v ∩ (A \ U)).card) ≤ S.card := by
          calc
            _ ≤ ∑ _v ∈ S, 1 := sum_le_sum hone
            _ = _ := by simp
        exact Nat.add_le_add hsum hin
  · intro y hy
    exact le_trans (hsplit y) (Nat.add_le_add (hone y hy) (hinter y))

end

section
variable {α : Type}

open WowCore.Weight
variable {G : SimpleGraph α} {A : Finset α} {I : α → Finset α} {x : α} {S U : Finset α}

structure Route (G : SimpleGraph α) (x : α) (S U : Finset α) (f : ℕ → α) (n : ℕ) : Prop where
  edge : ∀ i, i + 1 < n → G.Adj (f i) (f (i+1))
  skip : ∀ i j, j < n → i + 2 ≤ j → Miss G (f i) (f j)
  src : f 0 = x
  first : f 1 ∈ S
  later : ∀ i, 2 ≤ i → i < n → f i ∈ U

variable [DecidableEq α] [Fintype α]

lemma route_score {k₀ : ℕ} (t : Setting G A I k₀) [DecidableRel G.Adj] (x : α) (S U : Finset α)
    (hs : ∀ v ∈ S, G.Adj x v) (hu : ∀ v ∈ U, Miss G x v)
    (hr : ∀ T : Finset α, T ⊆ U → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b)
    (k : ℕ) (h : ∀ f n, 3 ≤ n → Route G x S U f n → n ≤ k + 2) :
    (∑ v ∈ U, (I v ∩ (U ∪ S)).card) ≤ k * U.card := by
  have z := terminal_sum G I t.conn t.thin t.choices x S U (fun _ => k) 0 hs hu hr
    (fun f n hn hf h0 h1 hU => h f n hn ⟨hf.1,hf.2,h0,h1,hU⟩)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at z
  refine le_trans (sum_le_sum ?_) z
  intro v _
  exact Nat.le_add_right _ _

end

/-- An induced path of order n inside A, indexed from zero. -/
structure ChainIn {α : Type} (G : SimpleGraph α) (A : Finset α) (f : ℕ → α) (n : ℕ) : Prop where
  mem : ∀ i, i < n → f i ∈ A
  edge : ∀ i, i + 1 < n → G.Adj (f i) (f (i+1))
  skip : ∀ i j, j < n → i + 2 ≤ j → Miss G (f i) (f j)

def Short {α : Type} (G : SimpleGraph α) (A : Finset α) (I : α → Finset α) (k : ℕ) : Prop :=
  ∀ f : ℕ → α, ChainIn G A f (k+3) → k < (I (f 0)).card → False

open W133Aux_R1_H1_R2

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

/-- Each deleted vertex is charged for its row and its occurrences in retained rows. -/
lemma deletion_cost (t : Setting G A I k) (D : Finset α) (hDA : D ⊆ A) (hD : D.Nonempty)
    (J : α → Finset α) (hJ : ∀ v, Choice G A v (J v) ∧ (I v).card ≤ (J v).card) :
    k * D.card < (∑ v ∈ D, (I v).card) +
      ∑ a ∈ D, ((A \ D).filter (fun v => a ∈ J v)).card := by
  classical
  let T := A \ D
  have hTD : Disjoint T D := disjoint_left.mpr fun _ hv hd => (mem_sdiff.mp hv).2 hd
  have hcover : T ∪ D = A := by
    ext v
    simp only [T, mem_union, mem_sdiff]
    constructor
    · exact fun h => h.elim And.left (fun hd => hDA hd)
    · intro hv
      by_cases hd : v ∈ D
      · exact Or.inr hd
      · exact Or.inl ⟨hv, hd⟩
  have hTA : T ⊂ A := by
    refine lt_of_le_of_ne (fun _ hv => (mem_sdiff.mp hv).1) ?_
    obtain ⟨d, hd⟩ := hD
    intro he
    have hm : d ∈ T := he.symm ▸ (hDA hd)
    exact (mem_sdiff.mp hm).2 hd
  have hbudget : k * A.card = k * T.card + k * D.card := by
    calc
      k * A.card = k * (T ∪ D).card := by rw [hcover]
      _ = _ := by rw [card_union_of_disjoint hTD, Nat.mul_add]
  have hsplit : (∑ v ∈ A, (I v).card) =
      (∑ v ∈ T, (I v).card) + ∑ v ∈ D, (I v).card := by
    rw [← sum_union hTD, hcover]
  have hrows : (∑ v ∈ T, (I v).card) ≤
      (∑ v ∈ T, (J v ∩ T).card) + ∑ v ∈ T, (J v ∩ D).card := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    refine (hJ v).2.trans ?_
    have hpart : (J v ∩ T) ∪ (J v ∩ D) = J v := by
      ext a
      constructor
      · intro ha
        rcases mem_union.mp ha with ha | ha
        · exact (mem_inter.mp ha).1
        · exact (mem_inter.mp ha).1
      · intro ha
        have hmem : a ∈ T ∪ D := hcover.symm ▸ ((hJ v).1.1 ha)
        rcases mem_union.mp hmem with hT | hD'
        · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha, hT⟩))
        · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨ha, hD'⟩))
    calc
      (J v).card = ((J v ∩ T) ∪ (J v ∩ D)).card := congrArg Finset.card hpart.symm
      _ ≤ _ := card_union_le _ _
  have hcolumns : (∑ v ∈ T, (J v ∩ D).card) =
      ∑ a ∈ D, (T.filter (fun v => a ∈ J v)).card := by
    calc
      _ = ∑ v ∈ T, (D.filter (fun a => a ∈ J v)).card := by
        apply sum_congr rfl
        intro v _
        congr 1
        ext a
        simp [and_comm]
      _ = _ := by
        simp only [card_filter]
        exact sum_comm
  have hminimal := t.minimal T hTA J
    ⟨fun v => (hJ v).1.2.1, fun v => (hJ v).1.2.2⟩
  have hlarge := t.large
  change k * D.card < (∑ v ∈ D, (I v).card) +
    ∑ a ∈ D, (T.filter (fun v => a ∈ J v)).card
  omega

lemma odd_minimum (t : Setting G A I k) (odd : k % 2 = 1)
    {x : α} (mx : x ∈ A) (hx : (I x).card ≤ k/2+1) :
    (∀ a ∈ A, ∀ b ∈ A, G.Adj x a → G.Adj x b → ¬ G.Adj a b) ∧
    ∀ y ∈ A, G.Adj x y → k/2+2 ≤ (I y).card := by
  classical
  have hminimum {z : α} (mz : z ∈ A) (hz : (I z).card ≤ k/2+1) :
      ∀ a ∈ A, G.Adj z a → a ∈ I z ∧ ∀ b ∈ A, G.Adj z b → ¬ G.Adj a b := by
    let F := (I z).filter (fun a => ∀ b ∈ A, G.Adj z b → ¬ G.Adj a b)
    -- A neighbor that misses all of I z must already belong to I z.
    have hinsertion (a : α) (ha : a ∈ A) (hza : G.Adj z a)
        (hfree : ∀ b ∈ I z, ¬ G.Adj a b) : a ∈ I z := by
      by_contra hnot
      have hnew : Choice G A z (insert a (I z)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro b hb
          rcases mem_insert.mp hb with rfl | hb
          · exact ha
          · exact t.inside z hb
        · intro b hb
          rcases mem_insert.mp hb with rfl | hb
          · exact hza
          · exact t.choices.1 z b hb
        · intro b hb c hc hne
          have hbCases : b = a ∨ b ∈ I z := mem_insert.mp hb
          have hcCases : c = a ∨ c ∈ I z := mem_insert.mp hc
          rcases hbCases with hab | hb'
          · rcases hcCases with hac | hc'
            · exact (hne (hab.trans hac.symm)).elim
            · exact fun hadj => hfree c hc' (hab ▸ hadj)
          · rcases hcCases with hac | hc'
            · exact fun hadj => hfree b hb' (hac ▸ hadj.symm)
            · exact t.choices.2 z hb' hc' hne
      have hmax := t.maximum z mz _ hnew.1 hnew.2.1 hnew.2.2
      rw [card_insert_of_notMem hnot] at hmax
      omega
    -- A row at a common neighbor can retain its size while avoiding z.
    have hchoose : ∀ v, ∃ J : Finset α, Choice G A v J ∧ (I v).card ≤ J.card ∧
        (z ∈ J → v ∈ A → v ∈ F) := by
      intro v
      by_cases htriangle : ∃ b ∈ A, G.Adj z b ∧ G.Adj v b
      · obtain ⟨b, hb, hzb, hvb⟩ := htriangle
        have hsingle : Choice G A v {b} := by
          refine ⟨singleton_subset_iff.mpr hb, ?_, ?_⟩
          · intro a ha
            obtain rfl := mem_singleton.mp ha
            exact hvb
          · intro a ha c hc hne
            have ea : a = b := mem_singleton.mp ha
            have ec : c = b := mem_singleton.mp hc
            exact (hne (ea.trans ec.symm)).elim
        obtain ⟨J, hJ, hbJ, hsize⟩ :=
          extend_choice G t.thin A v {b} hsingle (I v).card (t.local_choice v)
        refine ⟨J, hJ, hsize, ?_⟩
        intro hzJ _
        exact (hJ.2.2 hzJ (hbJ (mem_singleton_self b)) hzb.ne hzb).elim
      · refine ⟨I v, ⟨t.inside v, t.choices.1 v, t.choices.2 v⟩, le_rfl, ?_⟩
        intro hzI hv
        have hfree (b : α) (hb : b ∈ A) (hzb : G.Adj z b) : ¬ G.Adj v b :=
          fun hvb => htriangle ⟨b, hb, hzb, hvb⟩
        have hvI := hinsertion v hv (t.choices.1 v z hzI).symm
          (fun b hb => hfree b (t.inside z hb) (t.choices.1 z b hb))
        exact mem_filter.mpr ⟨hvI, hfree⟩
    choose J hJ hIJ hF using hchoose
    have hsingle := deletion_cost t {z} (singleton_subset_iff.mpr mz) (by simp) J
      (fun v => ⟨hJ v, hIJ v⟩)
    simp only [card_singleton, Nat.mul_one, sum_singleton] at hsingle
    have hcount : ((A \ {z}).filter (fun v => z ∈ J v)).card ≤ F.card := by
      apply card_le_card
      intro v hv
      obtain ⟨hT, hzJ⟩ := mem_filter.mp hv
      exact hF v hzJ (mem_sdiff.mp hT).1
    have hcard : (I z).card ≤ F.card := by omega
    have hfull : F = I z := eq_of_subset_of_card_le (filter_subset _ _) hcard
    have hfree (a : α) (ha : a ∈ I z) :
        ∀ b ∈ A, G.Adj z b → ¬ G.Adj a b := by
      have haF : a ∈ F := hfull.symm ▸ ha
      exact (mem_filter.mp haF).2
    intro a ha hza
    have haI := hinsertion a ha hza (fun b hb hab => hfree b hb a ha hza hab.symm)
    exact ⟨haI, hfree a haI⟩
  have xmin := hminimum mx hx
  refine ⟨fun a ha b hb hxa hxb => (xmin a ha hxa).2 b hb hxb, ?_⟩
  intro y my hxy
  by_contra hy
  have hy' : (I y).card ≤ k/2+1 := by omega
  have ymin := hminimum my hy'
  have hyx : y ∈ I x := (xmin y my hxy).1
  have hxy' : x ∈ I y := (ymin x mx hxy.symm).1
  -- For adjacent minimum vertices, each removed column excludes the other vertex.
  let D : Finset α := {x, y}
  have hDA : D ⊆ A := by
    intro v hv
    simp only [D, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mx
    · exact my
  have hD : D.Nonempty := ⟨x, by simp [D]⟩
  have hnot : x ∉ ({y} : Finset α) := by simpa only [mem_singleton] using hxy.ne
  have hpair := deletion_cost t D hDA hD I
    (fun v => ⟨⟨t.inside v, t.choices.1 v, t.choices.2 v⟩, le_rfl⟩)
  have hdcard : D.card = 2 := by
    change (insert x ({y} : Finset α)).card = 2
    rw [card_insert_of_notMem hnot, card_singleton]
  have hremoved : (∑ v ∈ D, (I v).card) = (I x).card + (I y).card := by
    simp only [D, sum_insert hnot, sum_singleton]
  have hcolumns : (∑ a ∈ D, ((A \ D).filter (fun v => a ∈ I v)).card) =
      ((A \ D).filter (fun v => x ∈ I v)).card + ((A \ D).filter (fun v => y ∈ I v)).card := by
    simp only [D, sum_insert hnot, sum_singleton]
  have hcolx : ((A \ D).filter (fun v => x ∈ I v)).card ≤ ((I x).erase y).card := by
    apply card_le_card
    intro v hv
    obtain ⟨hT, hvx⟩ := mem_filter.mp hv
    obtain ⟨hvA, hvD⟩ := mem_sdiff.mp hT
    exact mem_erase.mpr ⟨fun e => hvD (by simp [D, e]),
      (xmin v hvA (t.choices.1 v x hvx).symm).1⟩
  have hcoly : ((A \ D).filter (fun v => y ∈ I v)).card ≤ ((I y).erase x).card := by
    apply card_le_card
    intro v hv
    obtain ⟨hT, hvy⟩ := mem_filter.mp hv
    obtain ⟨hvA, hvD⟩ := mem_sdiff.mp hT
    exact mem_erase.mpr ⟨fun e => hvD (by simp [D, e]),
      (ymin v hvA (t.choices.1 v y hvy).symm).1⟩
  have hcx := card_erase_add_one hyx
  have hcy := card_erase_add_one hxy'
  rw [hdcard, hremoved, hcolumns] at hpair
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

variable {f : ℕ → α} {n : ℕ} {x : α}

lemma ChainIn.bound (p : ChainIn G A f n) : n ≤ G.path :=
  le_path_of_fun' G f n p.edge p.skip

section
omit [Fintype α] [DecidableEq α]

lemma ChainIn.take (p : ChainIn G A f n) {m : ℕ} (h : m ≤ n) : ChainIn G A f m :=
  ⟨fun i hi => p.mem i (hi.trans_le h), fun i hi => p.edge i (hi.trans_le h),
   fun i j hj dij => p.skip i j (hj.trans_le h) dij⟩

lemma ChainIn.reverse (p : ChainIn G A f n) :
    ChainIn G A (fun i => f (n - 1 - i)) n := by
  refine ⟨fun i hi => p.mem _ (by omega), ?_, ?_⟩
  · intro i hi
    have he := (p.edge (n - 1 - (i+1)) (by omega)).symm
    rwa [show n - 1 - (i+1) + 1 = n - 1 - i by omega] at he
  · intro i j hj dij
    exact (p.skip (n - 1 - j) (n - 1 - i) (by omega) (by omega)).symm

lemma ChainIn.push (p : ChainIn G A f n) (mx : x ∈ A) (e : G.Adj x (f 0))
    (sk : ∀ i, 1 ≤ i → i < n → Miss G x (f i)) :
    ChainIn G A (fun i => if i = 0 then x else f (i-1)) (n+1) := by
  constructor
  · rintro (_|i) hi
    · exact mx
    · exact p.mem i (by omega)
  · rintro (_|i) hi
    · exact e
    · exact p.edge i (by omega)
  · rintro (_|i) (_|j) hj dij
    · omega
    · exact sk j (by omega) (by omega)
    · omega
    · exact p.skip i j (by omega) (by omega)

end

omit [Fintype α] [DecidableEq α] in
lemma Short.len (s : Short G A I k) (p : ChainIn G A f n) (high : k < (I (f 0)).card) :
    n ≤ k+2 := by
  by_contra! h
  exact s f (p.take (by omega)) high

/-- The k vertices after the first edge can block at most k choices at the root. -/
lemma spares (t : Setting G A I k) (p : ChainIn G A f (k+2)) :
    ∃ Z : Finset α, Choice G A (f 0) Z ∧ (I (f 0)).card ≤ k+Z.card ∧
      ∀ z ∈ Z, ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i) := by
  classical
  have hk := t.five
  have one : Choice G A (f 0) {f 1} := by
    refine ⟨singleton_subset_iff.mpr (p.mem 1 (by omega)), ?_, ?_⟩
    · intro z hz
      rw [mem_singleton.mp hz]
      exact p.edge 0 (by omega)
    · intro a ha b hb ne
      exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  obtain ⟨T, ht, sub, ct⟩ := extend_choice G t.thin A (f 0) _ one _ (t.local_choice _)
  have first : f 1 ∈ T := sub (mem_singleton_self _)
  let B := fun i => T.filter (fun z => G.Adj z (f (i+2)))
  let F := (range k).biUnion B
  have small : F.card ≤ k := by
    refine (card_biUnion_le).trans ?_
    have hb : ∀ i ∈ range k, (B i).card ≤ 1 := by
      intro i hi
      exact contact_card t.thin T ht.2.1 (p.skip 0 (i+2) (by have := mem_range.mp hi; omega) (by omega)).2
    simpa using (sum_le_sum hb)
  have f1 : f 1 ∈ F := mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),
    mem_filter.mpr ⟨first,p.edge 1 (by omega)⟩⟩
  refine ⟨T \ F, ⟨fun _ m => ht.1 (mem_sdiff.mp m).1,
    fun _ m => ht.2.1 _ (mem_sdiff.mp m).1,
    fun _ ha _ hb => ht.2.2 (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1⟩, ?_, ?_⟩
  · have he := card_sdiff_add_card_inter T F
    have hl : (T ∩ F).card ≤ F.card := card_le_card inter_subset_right
    omega
  · intro z mz i hi hik
    obtain ⟨zt, zf⟩ := mem_sdiff.mp mz
    by_cases hi1 : i = 1
    · subst i
      have ne : z ≠ f 1 := by rintro rfl; exact zf f1
      exact ⟨ht.2.2 zt first ne,ne⟩
    have hf := p.skip 0 i hik (by omega)
    have ez := ht.2.1 z zt
    refine ⟨?_, fun h => hf.1 (h ▸ ez)⟩
    intro e
    apply zf
    refine mem_biUnion.mpr ⟨i-2, mem_range.mpr (by omega), mem_filter.mpr ⟨zt,?_⟩⟩
    rwa [show i-2+2 = i by omega]

lemma end_low (t : Setting G A I k) (s : Short G A I k) (p : ChainIn G A f (k+2))
    (high : k < (I (f 0)).card) : (I (f (k+1))).card ≤ k := by
  by_contra! last
  let g := fun i => f (k+2-1-i)
  have q : ChainIn G A g (k+2) := p.reverse
  obtain ⟨Z, choice, size, miss⟩ := spares t q
  have start : g 0 = f (k+1) := by simp [g]
  rw [start] at size
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < Z.card by omega)
  have r := q.push (choice.1 mz) (choice.2.1 z mz).symm (miss z mz)
  apply s _ r.reverse
  simpa [g] using high

end

-- 2. A longest path on k+3 vertices cannot start at a high vertex.

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

structure Labelled (G : SimpleGraph α) (A : Finset α) (x : α) (a v : ℕ → α) (m : ℕ) : Prop where
  root : x ∈ A
  chain : ChainIn G A v m
  far : ∀ i, i < m → Miss G x (v i)
  lab : ∀ i, i < m → a i ∈ A ∧ G.Adj x (a i) ∧ G.Adj (a i) (v i)
  off : ∀ i j, i < m → j < m → i ≠ j → Miss G (a i) (a j) ∧ Miss G (a i) (v j)

namespace Labelled

variable {x w : α} {a v : ℕ → α} {m n : ℕ}

section
omit [Fintype α] [DecidableEq α]

def front (z : α) (f : ℕ → α) : ℕ → α := fun i => Nat.casesOn i z f

lemma addFront {z : α} {f : ℕ → α} (c : ChainIn G A f n) (hz : z ∈ A)
    (e : G.Adj z (f 0)) (far : ∀ i, 1 ≤ i → i < n → Miss G z (f i)) :
    ChainIn G A (front z f) (n+1) := by
  constructor
  · rintro (_|i) hi
    · exact hz
    · exact c.mem i (by omega)
  · rintro (_|i) hi
    · exact e
    · exact c.edge i (by omega)
  · rintro (_|i) (_|j) hj hij
    · omega
    · exact far j (by omega) (by omega)
    · omega
    · exact c.skip i j (by omega) (by omega)

def splice (f : ℕ → α) (m : ℕ) (g : ℕ → α) (i : ℕ) : α :=
  if i < m then f i else g (i-m)

lemma joinPieces {f g : ℕ → α} (c : ChainIn G A f m) (d : ChainIn G A g n)
    (e : ∀ i, i+1 = m → G.Adj (f i) (g 0))
    (far : ∀ i j, i < m → j < n → i+2 ≤ m+j → Miss G (f i) (g j)) :
    ChainIn G A (splice f m g) (m+n) := by
  constructor
  · intro i hi
    unfold splice
    split
    · exact c.mem i (by omega)
    · exact d.mem (i-m) (by omega)
  · intro i hi
    by_cases h : i + 1 < m
    · rw [splice, if_pos (by omega), splice, if_pos h]
      exact c.edge i h
    by_cases h' : i < m
    · rw [splice, if_pos h', splice, if_neg h, show i+1-m = 0 by omega]
      exact e i (by omega)
    rw [splice, if_neg h', splice, if_neg h, show i+1-m = i-m+1 by omega]
    exact d.edge _ (by omega)
  · intro i j hj hij
    by_cases h : j < m
    · rw [splice, if_pos (by omega), splice, if_pos h]
      exact c.skip i j h hij
    by_cases h' : i < m
    · rw [splice, if_pos h', splice, if_neg h]
      exact far i (j-m) h' (by omega) (by omega)
    rw [splice, if_neg h', splice, if_neg h]
    exact d.skip _ _ (by omega) (by omega)

lemma addLabels (p : Labelled G A x a v (k+1)) {r s : ℕ}
    (hr : r ≤ k) (hs : s ≤ k) (ne : r ≠ s) {f : ℕ → α} (c : ChainIn G A f n)
    (start : f 0 = v s) (fx : ∀ i, i < n → Miss G x (f i))
    (fr : ∀ i, i < n → Miss G (a r) (f i))
    (fs : ∀ i, 1 ≤ i → i < n → Miss G (a s) (f i)) :
    ChainIn G A (front (a r) (front x (front (a s) f))) (n+3) := by
  obtain ⟨mr,xr,_⟩ := p.lab r (by omega)
  obtain ⟨ms,xs,sv⟩ := p.lab s (by omega)
  have c₁ := addFront c ms (by rw [start]; exact sv) fs
  have c₂ := addFront c₁ p.root xs (by
    rintro (_|i) lo hi
    · omega
    · exact fx i (by omega))
  apply addFront c₂ mr xr.symm
  rintro (_|_|i) lo hi
  · omega
  · exact (p.off r s (by omega) (by omega) ne).1
  · exact fr i (by omega)

lemma leftPiece (p : Labelled G A x a v (k+1)) {r : ℕ} (hr : r ≤ k) :
    ChainIn G A v r :=
  ⟨fun i _hi => p.chain.mem i (by omega), fun i _hi => p.chain.edge i (by omega),
    fun i j _hj hij => p.chain.skip i j (by omega) hij⟩

lemma rightPiece (p : Labelled G A x a v (k+1)) (r : ℕ) :
    ChainIn G A (fun i => v (r+1+i)) (k-r) :=
  ⟨fun i _hi => p.chain.mem _ (by omega), fun i _hi => p.chain.edge (r+1+i) (by omega),
    fun i j _hj _hij => p.chain.skip _ _ (by omega) (by omega)⟩

lemma backPiece (p : Labelled G A x a v (k+1)) {r : ℕ} (hr : r ≤ k) :
    ChainIn G A (fun i => v (r-1-i)) r := by
  constructor
  · intro i hi
    exact p.chain.mem _ (by omega)
  · intro i hi
    rw [show r-1-i = r-1-(i+1)+1 by omega]
    exact (p.chain.edge _ (by omega)).symm
  · intro i j hj hij
    exact (p.chain.skip (r-1-j) (r-1-i) (by omega) (by omega)).symm

end

lemma overrun (t : Setting G A I k) {f : ℕ → α} (c : ChainIn G A f n) (hn : k+4 ≤ n) :
    False :=
  (show ¬ k+4 ≤ k+3 by omega) (hn.trans ((le_path_of_fun' G f n c.edge c.skip).trans t.path))

/-- Omit v r, replace it by two labels and x, and add w at the left end. -/
lemma omitInside (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    {r : ℕ} (lo : 1 ≤ r) (hi : r < k) (mw : w ∈ A) (ew : G.Adj (v 0) w)
    (wx : Miss G w x) (wl : Miss G w (a (r-1))) (wr : Miss G w (a (r+1)))
    (avoid : ∀ j, 1 ≤ j → j ≤ k → j ≠ r → Miss G w (v j)) : False := by
  have c := addFront (p.leftPiece hi.le) mw ew.symm
    (fun i il _ih => avoid i il (by omega) (by omega))
  have d := p.addLabels (r := r-1) (s := r+1) (by omega) (by omega) (by omega)
    (p.rightPiece r) rfl (fun i _ih => p.far _ (by omega))
    (fun i _ih => (p.off (r-1) (r+1+i) (by omega) (by omega) (by omega)).2)
    (fun i _il _ih => (p.off (r+1) (r+1+i) (by omega) (by omega) (by omega)).2)
  refine overrun t (joinPieces c d ?_ ?_) (by omega)
  · rintro (_|i) e
    · omega
    · obtain rfl : i = r-1 := by omega
      exact (p.lab _ (by omega)).2.2.symm
  · rintro (_|i) (_|_|_|j) _hi _hj _sep
    · exact wl
    · exact wx
    · exact wr
    · exact avoid (r+1+j) (by omega) (by omega) (by omega)
    · exact (p.off (r-1) i (by omega) (by omega) (by omega)).2.symm
    · exact (p.far i (by omega)).symm
    · exact (p.off (r+1) i (by omega) (by omega) (by omega)).2.symm
    · exact p.chain.skip i (r+1+j) (by omega) (by omega)

/-- Join two pieces of v through w. The unused label a r extends the x end. -/
lemma omitVia (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    {r s : ℕ} (hr : r ≤ k) (hs : s ≤ k) (ne : r ≠ s)
    (mw : w ∈ A) (wx : Miss G w x) (wr : Miss G w (a r)) (ws : Miss G w (a s))
    (f g : ℕ → ℕ) (hm : 0 < m) (size : m+n = k)
    (c : ChainIn G A (fun i => v (f i)) m) (d : ChainIn G A (fun j => v (g j)) n)
    (start : f 0 = s)
    (left : ∀ i, i < m → f i ≤ k ∧ r ≠ f i ∧ (1 ≤ i → s ≠ f i))
    (right : ∀ j, j < n → g j ≤ k ∧ r ≠ g j ∧ s ≠ g j)
    (last : ∀ i, i+1 = m → G.Adj (v (f i)) w) (next : G.Adj w (v (g 0)))
    (before : ∀ i, i+1 < m → Miss G w (v (f i)))
    (after : ∀ j, 1 ≤ j → j < n → Miss G w (v (g j)))
    (cross : ∀ i j, i < m → j < n → Miss G (v (f i)) (v (g j))) : False := by
  let u := splice (fun i => v (f i)) m (front w (fun j => v (g j)))
  have cu : ChainIn G A u (m+(n+1)) := by
    refine joinPieces c (addFront d mw next after) last ?_
    rintro i (_|j) hi hj sep
    · exact (before i (by omega)).symm
    · exact cross i j hi (by omega)
  have first : u 0 = v s := by rw [show u 0 = v (f 0) from if_pos hm, start]
  have used (i : ℕ) (hi : i < m+(n+1)) :
      u i = w ∨ ∃ j, u i = v j ∧ j ≤ k ∧ r ≠ j ∧ (1 ≤ i → s ≠ j) := by
    unfold u splice
    split
    · exact Or.inr ⟨f i, rfl, left i (by omega)⟩
    · cases h : i-m with
      | zero => exact Or.inl rfl
      | succ j =>
        obtain ⟨ub,nr,ns⟩ := right j (by omega)
        exact Or.inr ⟨g j,rfl,ub,nr,fun _ => ns⟩
  refine overrun t (p.addLabels hr hs ne cu first ?_ ?_ ?_) (by omega)
  · intro i hi
    rcases used i hi with eq | ⟨j,eq,hj,_⟩
    · rw [eq]; exact wx.symm
    · rw [eq]; exact p.far j (by omega)
  · intro i hi
    rcases used i hi with eq | ⟨j,eq,hj,nr,_⟩
    · rw [eq]; exact wr.symm
    · rw [eq]; exact (p.off r j (by omega) (by omega) nr).2
  · intro i lo hi
    rcases used i hi with eq | ⟨j,eq,hj,_,ns⟩
    · rw [eq]; exact ws.symm
    · rw [eq]; exact (p.off s j (by omega) (by omega) (ns lo)).2

/-- Open the cycle v₀,…,vₖ,w at r and start with v (r+1). -/
lemma omitCycle (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    {r : ℕ} (hi : r < k) (mw : w ∈ A) (ew : G.Adj (v 0) w) (wk : G.Adj w (v k))
    (wx : Miss G w x) (wr : Miss G w (a r)) (ws : Miss G w (a (r+1)))
    (avoid : ∀ j, 1 ≤ j → j < k → j ≠ r → Miss G w (v j)) : False := by
  refine omitVia t p hi.le (by omega) (by omega) mw wx wr ws
    (fun i => r+1+i) id (m := k-r) (n := r) (by omega) (by omega)
    (p.rightPiece r) (p.leftPiece hi.le) rfl ?_ ?_ ?_ ew.symm ?_ ?_ ?_
  · intro i h
    omega
  · intro j h
    dsimp only [id]
    omega
  · intro i h
    rw [show r+1+i = k by omega]
    exact wk.symm
  · intro i h
    exact avoid (r+1+i) (by omega) (by omega) (by omega)
  · intro j jl jh
    exact avoid j jl (by omega) (by omega)
  · intro i j ih jh
    exact (p.chain.skip j (r+1+i) (by omega) (by omega)).symm

/-- Reverse the segment before the two consecutive contacts and join through w. -/
lemma omitConsecutive (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    {r : ℕ} (lo : 1 ≤ r) (hi : r < k) (mw : w ∈ A) (ew : G.Adj (v 0) w)
    (e : G.Adj w (v (r+1))) (wx : Miss G w x)
    (wr : Miss G w (a r)) (ws : Miss G w (a (r-1)))
    (avoid : ∀ j, 1 ≤ j → j ≤ k → j ≠ r → j ≠ r+1 → Miss G w (v j)) : False := by
  refine omitVia t p hi.le (by omega) (by omega) mw wx wr ws
    (fun i => r-1-i) (fun j => r+1+j) (m := r) (n := k-r) (by omega) (by omega)
    (p.backPiece hi.le) (p.rightPiece r) (by omega) ?_ ?_ ?_ e ?_ ?_ ?_
  · intro i h
    omega
  · intro j h
    omega
  · intro i h
    rw [show r-1-i = 0 by omega]
    exact ew
  · intro i h
    exact avoid (r-1-i) (by omega) (by omega) (by omega) (by omega)
  · intro j jl jh
    exact avoid (r+1+j) (by omega) (by omega) (by omega) (by omega)
  · intro i j ih jh
    exact p.chain.skip (r-1-i) (r+1+j) (by omega) (by omega)

/-- Information at v₀ that is common to the three omissions. -/
structure Initial (G : SimpleGraph α) (A : Finset α) (x w : α) (v : ℕ → α) (k : ℕ) : Prop where
  mem : w ∈ A
  edge : G.Adj (v 0) w
  root : Miss G w x
  out : ∀ i, i ≤ k → w ≠ v i
  low : ∀ i, 1 ≤ i → i ≤ 2 → Miss G w (v i)

lemma initialFacts (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (mw : w ∈ A) (ew : G.Adj (v 0) w) (wa : Miss G w (a 0)) (wb : Miss G w (v 1)) :
    Initial G A x w v k := by
  have hk := t.five
  have out (i) (hi : i ≤ k) : w ≠ v i := by
    by_cases e : i = 0
    · rw [e]; exact ew.ne.symm
    by_cases f : i = 1
    · rw [f]; exact wb.2
    intro eq
    exact (p.chain.skip 0 i (by omega) (by omega)).1 (eq ▸ ew)
  refine ⟨mw,ew,⟨?_,?_⟩,out,?_⟩
  · intro e
    obtain ⟨_,xa,av⟩ := p.lab 0 (by omega)
    exact wa.2 (t.thin (p.far 0 (by omega)).2 e.symm ew xa av.symm)
  · intro e
    exact (p.far 0 (by omega)).1 (e ▸ ew.symm)
  · intro i lo hi
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact wb
    refine ⟨?_,out 2 (by omega)⟩
    intro e
    exact (p.chain.skip 0 2 (by omega) (by omega)).2
      (t.thin wb.2 ew.symm (p.chain.edge 0 (by omega)).symm e (p.chain.edge 1 (by omega)))

/-- The only possible label adjacent to w belongs to at most one of two disjoint pairs. -/
lemma sparePair (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (h : Initial G A x w v k) (i j l u : ℕ)
    (bounds : i ≤ k ∧ j ≤ k ∧ l ≤ k ∧ u ≤ k) (dis : i ≠ l ∧ i ≠ u ∧ j ≠ l ∧ j ≠ u) :
    (Miss G w (a i) ∧ Miss G w (a j)) ∨ (Miss G w (a l) ∧ Miss G w (a u)) := by
  have ne (b) (hb : b ≤ k) : w ≠ a b := by
    intro eq
    exact h.root.1 (eq.symm ▸ (p.lab b (by omega)).2.1.symm)
  have free (b) (hb : b ≤ k) (eb : G.Adj w (a b)) (c) (hc : c ≤ k) (bc : b ≠ c) :
      Miss G w (a c) :=
    ⟨fun ec => (p.off b c (by omega) (by omega) bc).1.2
      (t.thin h.root.2 eb (p.lab b (by omega)).2.1 ec (p.lab c (by omega)).2.1),ne c hc⟩
  obtain ⟨hi,hj,hl,hu⟩ := bounds
  obtain ⟨il,iu,jl,ju⟩ := dis
  by_cases ei : G.Adj w (a i)
  · exact Or.inr ⟨free i hi ei l hl il,free i hi ei u hu iu⟩
  by_cases ej : G.Adj w (a j)
  · exact Or.inr ⟨free j hj ej l hl jl,free j hj ej u hu ju⟩
  exact Or.inl ⟨⟨ei,ne i hi⟩,⟨ej,ne j hj⟩⟩

/-- A contact forbids the labels at both neighboring positions. -/
lemma besideContact (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (h : Initial G A x w v k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (e : G.Adj w (v i)) (step : G.Adj (v i) (v j)) : Miss G w (a j) := by
  obtain ⟨_,xa,av⟩ := p.lab j (by omega)
  refine ⟨?_,fun eq => h.root.1 (eq.symm ▸ xa.symm)⟩
  intro ea
  have eq := t.thin (h.out j hj) e step.symm ea av.symm
  exact (p.far i (by omega)).1 (eq.symm ▸ xa)

lemma oneContact (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (h : Initial G A x w v k) : ∃ i, 3 ≤ i ∧ i ≤ k ∧ G.Adj w (v i) := by
  have hk := t.five
  by_contra none
  have avoid (j) (lo : 1 ≤ j) (hi : j ≤ k) : Miss G w (v j) := by
    by_cases e : j ≤ 2
    · exact h.low j lo e
    exact ⟨fun edge => none ⟨j,by omega,hi,edge⟩, h.out j hi⟩
  rcases sparePair t p h 1 3 2 4 (by omega) (by omega) with ⟨l,r⟩ | ⟨l,r⟩
  · exact omitInside t p (r := 2) (by omega) (by omega) h.mem h.edge h.root l r
      (fun j lo hi _ => avoid j lo hi)
  · exact omitInside t p (r := 3) (by omega) (by omega) h.mem h.edge h.root l r
      (fun j lo hi _ => avoid j lo hi)

lemma anotherContact (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (h : Initial G A x w v k) {r : ℕ} (lo : 3 ≤ r) (hi : r ≤ k) (e : G.Adj w (v r)) :
    ∃ j, 3 ≤ j ∧ j ≤ k ∧ j ≠ r ∧ G.Adj w (v j) := by
  have hk := t.five
  by_contra only
  have avoid (j) (jl : 1 ≤ j) (jh : j ≤ k) (ne : j ≠ r) : Miss G w (v j) := by
    by_cases b : j ≤ 2
    · exact h.low j jl b
    exact ⟨fun edge => only ⟨j,by omega,jh,ne,edge⟩, h.out j jh⟩
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · have prev : G.Adj (v r) (v (r-1)) := by
      have step := (p.chain.edge (r-1) (by omega)).symm
      rwa [show r-1+1 = r by omega] at step
    exact omitInside t p (by omega) lt h.mem h.edge h.root
      (besideContact t p h hi (by omega) e prev)
      (besideContact t p h hi (by omega) e (p.chain.edge r (by omega))) avoid
  · rcases sparePair t p h 1 2 3 4 (by omega) (by omega) with ⟨l,r⟩ | ⟨l,r⟩
    · exact omitCycle t p (r := 1) (by omega) h.mem h.edge e h.root l r
        (fun j jl jh _ => avoid j jl jh.le jh.ne)
    · exact omitCycle t p (r := 3) (by omega) h.mem h.edge e h.root l r
        (fun j jl jh _ => avoid j jl jh.le jh.ne)

lemma contactGap (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (h : Initial G A x w v k) {i j : ℕ} (lo : 3 ≤ i) (lt : i < j) (hi : j ≤ k)
    (ei : G.Adj w (v i)) (ej : G.Adj w (v j))
    (only : ∀ l, 3 ≤ l → l ≤ k → G.Adj w (v l) → l = i ∨ l = j) : i+3 ≤ j := by
  by_contra small
  rcases (show j = i+2 ∨ j = i+1 by omega) with rfl | rfl
  · exact (p.chain.skip i (i+2) (by omega) (by omega)).2
      (t.thin (h.out (i+1) (by omega)) ei (p.chain.edge i (by omega)).symm ej
        (p.chain.edge (i+1) (by omega)))
  · have prev := (p.chain.edge (i-1) (by omega)).symm
    rw [show i-1+1 = i by omega] at prev
    refine omitConsecutive t p (by omega) (by omega) h.mem h.edge ej h.root
      (besideContact t p h hi (by omega) ej (p.chain.edge i (by omega)).symm)
      (besideContact t p h (by omega) (by omega) ei prev) ?_
    intro l ll lh ni nj
    by_cases b : l ≤ 2
    · exact h.low l ll b
    exact ⟨fun e => (only l (by omega) lh e).elim ni nj, h.out l lh⟩

end Labelled

lemma first_contacts (t : Setting G A I k) {x w : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) (mw : w ∈ A) (ew : G.Adj (v 0) w)
    (wa : Miss G w (a 0)) (wb : Miss G w (v 1)) :
    ∃ i j : ℕ, 3 ≤ i ∧ i < j ∧ j ≤ k ∧ G.Adj w (v i) ∧ G.Adj w (v j) ∧
      ((∀ l, 3 ≤ l → l ≤ k → G.Adj w (v l) → l = i ∨ l = j) → i+3 ≤ j) := by
  have h := p.initialFacts t mw ew wa wb
  obtain ⟨i,li,hi,ei⟩ := p.oneContact t h
  obtain ⟨j,lj,hj,ne,ej⟩ := p.anotherContact t h li hi ei
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact ⟨j,i,lj,lt,hi,ej,ei,p.contactGap t h lj lt hi ej ei⟩
  · exact ⟨i,j,li,gt,hj,ei,ej,p.contactGap t h li gt hj ei ej⟩

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

namespace Labelled

variable {x : α} {a v : ℕ → α}

/-- Erase a₀ and v₁ from an independent neighborhood containing both of them. -/
lemma chooseExtras (t : Setting G A I k) (p : Labelled G A x a v (k+1)) :
    ∃ E : Finset α, (I (v 0)).card ≤ E.card + 2 ∧
      ∀ w ∈ E, w ∈ A ∧ G.Adj (v 0) w ∧ Miss G w (a 0) ∧ Miss G w (v 1) := by
  have hk := t.five
  obtain ⟨ma,_,ea⟩ := p.lab 0 (by omega)
  have mb := p.chain.mem 1 (by omega)
  have eb := p.chain.edge 0 (by omega)
  have ab := (p.off 0 1 (by omega) (by omega) (by omega)).2
  let T : Finset α := {a 0, v 1}
  have mem (w : α) : w ∈ T ↔ w = a 0 ∨ w = v 1 := by simp [T]
  have choice : Choice G A (v 0) T := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases (mem w).1 hw with rfl | rfl
      · exact ma
      · exact mb
    · intro w hw
      rcases (mem w).1 hw with rfl | rfl
      · exact ea.symm
      · exact eb
    · intro w hw z hz ne
      rcases (mem w).1 hw with rfl | rfl <;> rcases (mem z).1 hz with rfl | rfl
      · exact (ne rfl).elim
      · exact ab.1
      · exact ab.symm.1
      · exact (ne rfl).elim
  obtain ⟨J,c,sub,lb⟩ := extend_choice G t.thin A (v 0) T choice _ (t.local_choice _)
  have aj : a 0 ∈ J := sub ((mem _).2 (.inl rfl))
  have bj : v 1 ∈ J := sub ((mem _).2 (.inr rfl))
  have b' : v 1 ∈ J.erase (a 0) := mem_erase.mpr ⟨ab.2.symm,bj⟩
  refine ⟨(J.erase (a 0)).erase (v 1),?_,?_⟩
  · have ca := card_erase_add_one aj
    have cb := card_erase_add_one b'
    omega
  · intro w hw
    obtain ⟨nb,hw'⟩ := mem_erase.mp hw
    obtain ⟨na,wj⟩ := mem_erase.mp hw'
    exact ⟨c.1 wj,c.2.1 w wj,⟨c.2.2 wj aj na,na⟩,⟨c.2.2 wj bj nb,nb⟩⟩

/-- A neighbor outside the chosen set also has to touch a position from 3 to k. -/
lemma anyContact (t : Setting G A I k) (p : Labelled G A x a v (k+1)) {w : α}
    (mw : w ∈ A) (ew : G.Adj (v 0) w) (na : w ≠ a 0) (nb : w ≠ v 1) :
    ∃ i, 3 ≤ i ∧ i ≤ k ∧ G.Adj w (v i) := by
  have hk := t.five
  obtain ⟨_,xa,av⟩ := p.lab 0 (by omega)
  have wx : Miss G w x := by
    refine ⟨fun e => na (t.thin (p.far 0 (by omega)).2 e.symm ew xa av.symm),?_⟩
    intro eq
    exact (p.far 0 (by omega)).1 (eq ▸ ew.symm)
  have out (i) (hi : i ≤ k) : w ≠ v i := by
    by_cases e : i = 0
    · rw [e]; exact ew.ne.symm
    by_cases f : i = 1
    · rw [f]; exact nb
    intro eq
    exact (p.chain.skip 0 i (by omega) (by omega)).1 (eq ▸ ew)
  have eb := p.chain.edge 0 (by omega)
  have bc := p.chain.edge 1 (by omega)
  have wc : Miss G w (v 2) := by
    refine ⟨?_,out 2 (by omega)⟩
    intro e
    exact (p.chain.skip 0 2 (by omega) (by omega)).2 (t.thin nb ew.symm eb.symm e bc)
  by_cases wb : G.Adj w (v 1)
  · have wa : Miss G w (a 0) :=
      ⟨fun e => (p.off 0 1 (by omega) (by omega) (by omega)).2.2
        (t.thin ew.ne.symm e av.symm wb eb),na⟩
    obtain ⟨_,xc,cv⟩ := p.lab 2 (by omega)
    have label : Miss G w (a 2) := by
      refine ⟨?_,fun eq => wx.1 (eq.symm ▸ xc.symm)⟩
      intro e
      exact (p.off 2 1 (by omega) (by omega) (by omega)).2.2
        (t.thin wc.2 e cv.symm wb bc.symm)
    by_contra none
    refine p.omitInside t (r := 1) (by omega) (by omega) mw ew wx wa label ?_
    intro j jl jh ne
    by_cases eq : j = 2
    · rw [eq]; exact wc
    exact ⟨fun e => none ⟨j,by omega,jh,e⟩,out j jh⟩
  · refine p.oneContact t ⟨mw,ew,wx,out,?_⟩
    intro i lo hi
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact ⟨wb,nb⟩
    · exact wc

omit [Fintype α] [DecidableEq α] in
/-- Count disjoint sets of at least two positions. Equality leaves no unused position
and each set contains exactly two elements. -/
lemma tightSlots (E : Finset α) (S : Finset ℕ) (D : α → Finset ℕ)
    (many : ∀ w ∈ E, 2 ≤ (D w).card) (sub : ∀ w ∈ E, D w ⊆ S)
    (uniq : ∀ w ∈ E, ∀ z ∈ E, ∀ i ∈ D w, i ∈ D z → w = z) :
    2 * E.card ≤ S.card ∧
    (2 * E.card = S.card → ∀ i ∈ S, ∃ w ∈ E, i ∈ D w ∧
      ∃ j ∈ D w, j ≠ i ∧ ∀ l ∈ D w, l = i ∨ l = j) := by
  have dis : Set.PairwiseDisjoint (E : Set α) D := by
    intro w hw z hz ne
    exact disjoint_left.mpr fun i hi hj => ne (uniq w hw z hz i hi hj)
  have inc : E.biUnion D ⊆ S := by
    intro i hi
    obtain ⟨w,hw,wi⟩ := mem_biUnion.mp hi
    exact sub w hw wi
  have count : (E.biUnion D).card = ∑ w ∈ E, (D w).card := card_biUnion dis
  have twice : (∑ _w ∈ E, 2 : ℕ) = 2 * E.card := by
    rw [sum_const,smul_eq_mul,Nat.mul_comm]
  have low := sum_le_sum many
  have high := card_le_card inc
  refine ⟨by omega,?_⟩
  intro eq i hi
  have full : E.biUnion D = S := eq_of_subset_of_card_le inc (by omega)
  obtain ⟨w,hw,wi⟩ := mem_biUnion.mp (show i ∈ E.biUnion D by rwa [full])
  have two : (D w).card ≤ 2 := by
    by_contra! lt
    have strict := sum_lt_sum many ⟨w,hw,lt⟩
    omega
  have pos := many w hw
  have er := card_erase_add_one wi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((D w).erase i).card by omega)
  obtain ⟨ne,wj⟩ := mem_erase.mp hj
  refine ⟨w,hw,wi,j,wj,ne,?_⟩
  intro l hl
  by_cases e : l = i
  · exact .inl e
  have one : ((D w).erase i).card ≤ 1 := by omega
  exact .inr (card_le_one.mp one l (mem_erase.mpr ⟨e,hl⟩) j hj)

end Labelled

lemma endpoint (t : Setting G A I k) {x : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) :
    (I (v 0)).card = k/2+1 ∧
    (∀ w ∈ A, G.Adj (v 0) w → w ≠ a 0 → w ≠ v 1 →
       Miss G w (a 0) ∧ Miss G w (v 1)) ∧
    (k % 2 = 0 → ∀ i, 3 ≤ i → i ≤ k → ∃ w ∈ A, G.Adj (v 0) w ∧
       w ≠ a 0 ∧ w ≠ v 1 ∧ G.Adj w (v i) ∧
       ∃ j, 3 ≤ j ∧ j ≤ k ∧ j ≠ i ∧ G.Adj w (v j) ∧
         ∀ l, 3 ≤ l → l ≤ k → G.Adj w (v l) → l = i ∨ l = j) := by
  classical
  have hk := t.five
  obtain ⟨E,size,extra⟩ := p.chooseExtras t
  let S := Icc 3 k
  have slots : S.card = k - 2 := by
    unfold S
    rw [Nat.card_Icc]
    omega
  let D (w : α) := S.filter fun i => G.Adj w (v i)
  have mem (w : α) (i : ℕ) : i ∈ D w ↔ 3 ≤ i ∧ i ≤ k ∧ G.Adj w (v i) := by
    simp only [D,S,mem_filter,mem_Icc,and_assoc]
  have many (w) (hw : w ∈ E) : 2 ≤ (D w).card := by
    obtain ⟨mw,ew,wa,wb⟩ := extra w hw
    obtain ⟨i,j,lo,lt,hi,ei,ej,_⟩ := first_contacts t p mw ew wa wb
    have wi := (mem w i).2 ⟨lo,by omega,ei⟩
    have wj := (mem w j).2 ⟨by omega,hi,ej⟩
    by_contra! few
    exact lt.ne (card_le_one.mp (show (D w).card ≤ 1 by omega) i wi j wj)
  have same {w z : α} (ew : G.Adj (v 0) w) (ez : G.Adj (v 0) z)
      {i : ℕ} (wi : i ∈ D w) (zi : i ∈ D z) : w = z := by
    obtain ⟨lo,hi,ei⟩ := (mem w i).1 wi
    exact t.thin (p.chain.skip 0 i (by omega) (by omega)).2 ew ei.symm ez
      ((mem z i).1 zi).2.2.symm
  obtain ⟨bound,cover⟩ := Labelled.tightSlots E S D many (fun _ _ => filter_subset _ _)
    (fun w hw z hz _ wi zi => same (extra w hw).2.1 (extra z hz).2.1 wi zi)
  have mv := p.chain.mem 0 (by omega)
  have lower := t.half _ mv
  have score : (I (v 0)).card = k/2+1 := by omega
  refine ⟨score,?_,?_⟩
  · intro w mw ew na nb
    by_cases even : k % 2 = 0
    · obtain ⟨i,lo,hi,ei⟩ := p.anyContact t mw ew na nb
      obtain ⟨z,hz,zi,_⟩ := cover (by omega) i (mem_Icc.mpr ⟨lo,hi⟩)
      obtain ⟨_,ez,za,zb⟩ := extra z hz
      have eq := same ew ez ((mem w i).2 ⟨lo,hi,ei⟩) zi
      rw [eq]
      exact ⟨za,zb⟩
    · have ind := (odd_minimum t (by omega) mv score.le).1
      obtain ⟨ma,_,av⟩ := p.lab 0 (by omega)
      exact ⟨⟨ind w mw _ ma ew av.symm, na⟩,
        ⟨ind w mw _ (p.chain.mem 1 (by omega)) ew (p.chain.edge 0 (by omega)), nb⟩⟩
  · intro even i lo hi
    obtain ⟨w,hw,wi,j,wj,ne,only⟩ := cover (by omega) i (mem_Icc.mpr ⟨lo,hi⟩)
    obtain ⟨mw,ew,wa,wb⟩ := extra w hw
    obtain ⟨jl,jh,ej⟩ := (mem w j).1 wj
    exact ⟨w,mw,ew,wa.2,wb.2,((mem w i).1 wi).2.2,j,jl,jh,ne,ej,
      fun l ll lh e => only l ((mem w l).2 ⟨ll,lh,e⟩)⟩

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

omit [Fintype α] [DecidableEq α] in
lemma Labelled.rev {x : α} {a v : ℕ → α} (p : Labelled G A x a v (k+1)) :
    Labelled G A x (fun i => a (k-i)) (fun i => v (k-i)) (k+1) := by
  refine ⟨p.root,p.chain.reverse,?_,?_,?_⟩
  · intro i hi
    exact p.far (k-i) (by omega)
  · intro i hi
    exact p.lab (k-i) (by omega)
  · intro i j hi hj ne
    exact p.off (k-i) (k-j) (by omega) (by omega) (by omega)

namespace Labelled

variable {x w : α} {a v : ℕ → α} {i : ℕ}

/-- Start with w, vᵢ, …, v₀, a₀, x. Skip v (i+1), then enter the remaining
segment through a s. Either direction of traversal gives the same obstruction. -/
lemma suffixBlock (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (mw : w ∈ A) (wx : Miss G w x) (ew : G.Adj w (v i)) (hi : i+3 ≤ k)
    (avoid : ∀ j, j ≤ k → j ≠ i → Miss G w (v j)) (wa : Miss G w (a 0))
    (s : ℕ) (f : ℕ → ℕ) (q : ChainIn G A (fun j => v (f j)) (k-(i+1)))
    (start : f 0 = s)
    (idx : ∀ j, j < k-(i+1) → i+2 ≤ f j ∧ f j ≤ k ∧ (1 ≤ j → s ≠ f j)) :
    G.Adj w (a s) := by
  by_contra no
  obtain ⟨lo,hs,_⟩ := idx 0 (by omega)
  rw [start] at lo hs
  have ws : Miss G w (a s) := by
    refine ⟨no,?_⟩
    intro eq
    exact wx.1 (eq.symm ▸ (p.lab s (by omega)).2.1.symm)
  have pre : ChainIn G A (fun j => v (i-j)) (i+1) := p.backPiece (r := i+1) (by omega)
  have c := addFront pre mw ew
    (fun j _jl _jh => avoid (i-j) (by omega) (by omega))
  have d := p.addLabels (r := 0) (s := s) (by omega) hs (by omega) q
    (congrArg v start) (fun j jh => p.far _ (Nat.lt_succ_of_le (idx j jh).2.1))
    (by
      intro j jh
      obtain ⟨low,high,_⟩ := idx j jh
      exact (p.off 0 (f j) (by omega) (by omega) (by omega)).2)
    (by
      intro j jl jh
      obtain ⟨_,high,ne⟩ := idx j jh
      exact (p.off s (f j) (by omega) (by omega) (ne jl)).2)
  refine overrun t (joinPieces c d ?_ ?_) (by omega)
  · rintro (_|j) e
    · omega
    · have last : i-j = 0 := by omega
      change G.Adj (v (i-j)) (a 0)
      rw [last]
      exact (p.lab 0 (by omega)).2.2.symm
  · rintro (_|j) (_|_|_|l) hj hl sep
    · exact wa
    · exact wx
    · exact ws
    · obtain ⟨low,high,_⟩ := idx l (by omega)
      exact avoid (f l) high (by omega)
    · exact (p.off 0 (i-j) (by omega) (by omega) (by omega)).2.symm
    · exact (p.far (i-j) (by omega)).symm
    · exact (p.off s (i-j) (by omega) (by omega) (by omega)).2.symm
    · obtain ⟨low,high,_⟩ := idx l (by omega)
      exact p.chain.skip (i-j) (f l) (by omega) (by omega)

lemma singleLeft (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (mw : w ∈ A) (wx : Miss G w x) (out : ∀ j, j ≤ k → w ≠ v j)
    (ew : G.Adj w (v i)) (only : ∀ j, j ≤ k → G.Adj w (v j) → j = i)
    (hi : i+3 ≤ k) : 2 ≤ i ∧ G.Adj w (a 0) := by
  have na : w ≠ a 0 := fun eq => wx.1 (eq.symm ▸ (p.lab 0 (by omega)).2.1.symm)
  have nz : i ≠ 0 := by
    intro eq
    subst i
    obtain ⟨j,jl,jh,e⟩ := p.anyContact t mw ew.symm na (out 1 (by omega))
    have := only j jh e
    omega
  have wa : G.Adj w (a 0) := by
    by_contra no
    have avoid (j) (jh : j ≤ k) (ne : j ≠ i) : Miss G w (v j) :=
      ⟨fun e => ne (only j jh e),out j jh⟩
    have force := p.suffixBlock t mw wx ew hi avoid ⟨no,na⟩
    have left := force (i+2) (fun j => i+2+j) (p.rightPiece (i+1)) rfl
      (by intro j jh; omega)
    have right := force k (fun j => k-j) (p.rev.leftPiece (by omega)) rfl
      (by intro j jh; omega)
    exact (p.off (i+2) k (by omega) (by omega) (by omega)).1.2
      (t.thin wx.2 left (p.lab _ (by omega)).2.1 right (p.lab _ (by omega)).2.1)
  refine ⟨?_,wa⟩
  by_contra small
  obtain rfl : i = 1 := by omega
  exact (p.off 0 1 (by omega) (by omega) (by omega)).2.2
    (t.thin (out 0 (by omega)) wa (p.lab 0 (by omega)).2.2.symm ew
      (p.chain.edge 0 (by omega)))

end Labelled

lemma singleton_contact (t : Setting G A I k) {x w : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) (mw : w ∈ A) (wx : Miss G w x)
    (out : ∀ j, j ≤ k → w ≠ v j) {i : ℕ} (hi : i ≤ k) (ew : G.Adj w (v i))
    (only : ∀ j, j ≤ k → G.Adj w (v j) → j = i) :
    (i = 2 ∧ G.Adj w (a 0)) ∨ (i = k-2 ∧ G.Adj w (a k)) := by
  have hk := t.five
  have right (hr : k-i+3 ≤ k) : 2 ≤ k-i ∧ G.Adj w (a k) := by
    have e : G.Adj w (v (k-(k-i))) := by rwa [show k-(k-i) = i by omega]
    refine p.rev.singleLeft t mw wx (fun j _ => out (k-j) (by omega)) e ?_ hr
    intro j jh ej
    have := only (k-j) (by omega) ej
    omega
  by_cases h : i+3 ≤ k
  · obtain ⟨lo,left⟩ := p.singleLeft t mw wx out ew only h
    by_cases r : k-i+3 ≤ k
    · exact False.elim ((p.off 0 k (by omega) (by omega) (by omega)).1.2
        (t.thin wx.2 left (p.lab 0 (by omega)).2.1 (right r).2 (p.lab k (by omega)).2.1))
    exact .inl ⟨by omega,left⟩
  · obtain ⟨lo,edge⟩ := right (by omega)
    exact .inr ⟨by omega,edge⟩

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

namespace Labelled

variable {x w u : α} {a v : ℕ → α} {i : ℕ}

/-- At the join, w takes the label of the omitted vertex v i. -/
def turnIndex (k i j : ℕ) : ℕ :=
  if j < k-i then i+1+j else if j = k-i then i else j-(k-i)-1

def turned (k i : ℕ) (v : ℕ → α) (w : α) : ℕ → α :=
  splice (fun j => v (i+1+j)) (k-i) (front w v)

lemma turnBound (hi : i ≤ k) {j : ℕ} (hj : j ≤ k) : turnIndex k i j ≤ k := by
  unfold turnIndex
  split_ifs <;> omega

lemma turnInj (hi : i ≤ k) {j l : ℕ} (hj : j ≤ k) (hl : l ≤ k)
    (eq : turnIndex k i j = turnIndex k i l) : j = l := by
  unfold turnIndex at eq
  split_ifs at eq <;> omega

lemma turnHit (hi : i ≤ k) {j : ℕ} (hj : j ≤ k) (ne : j ≠ i) :
    ∃ l, l ≤ k ∧ turnIndex k i l = j := by
  by_cases lt : i < j
  · refine ⟨j-(i+1),by omega,?_⟩
    unfold turnIndex
    split_ifs <;> omega
  · refine ⟨k-i+1+j,by omega,?_⟩
    unfold turnIndex
    split_ifs <;> omega

omit [Fintype α] [DecidableEq α] in
lemma turnedAt (hi : i ≤ k) {j : ℕ} (hj : j ≤ k) :
    turned k i v w j = if turnIndex k i j = i then w else v (turnIndex k i j) := by
  unfold turned splice turnIndex
  by_cases lt : j < k-i
  · rw [if_pos lt,if_pos lt,if_neg (by omega)]
  rw [if_neg lt,if_neg lt]
  cases h : j-(k-i) with
  | zero =>
    rw [if_pos (show j = k-i by omega), if_pos rfl]
    rfl
  | succ l =>
    rw [if_neg (show j ≠ k-i by omega), if_neg (by omega)]
    rfl

lemma otherLabel (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (ux : Miss G u x) (hi : i ≤ k) (eu : G.Adj (a i) u) {j : ℕ} (hj : j ≤ k)
    (ne : i ≠ j) : Miss G (a j) u := by
  have xj := (p.lab j (by omega)).2.1
  refine ⟨fun e => (p.off i j (by omega) (by omega) ne).1.2
    (t.thin ux.2 eu.symm (p.lab i (by omega)).2.1 e.symm xj),?_⟩
  intro eq
  exact ux.1 (eq ▸ xj.symm)

/-- Transport the original labels, replacing the vertex under label i by w. -/
lemma transportLabels (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (hi : i ≤ k) (wx : Miss G w x) (aw : G.Adj (a i) w)
    (c : ChainIn G A (turned k i v w) (k+1)) :
    Labelled G A x (fun j => a (turnIndex k i j)) (turned k i v w) (k+1) := by
  refine ⟨p.root,c,?_,?_,?_⟩
  · intro j hj
    rw [turnedAt hi (Nat.le_of_lt_succ hj)]
    split
    · exact wx.symm
    · exact p.far _ (Nat.lt_succ_of_le (turnBound hi (Nat.le_of_lt_succ hj)))
  · intro j hj
    obtain ⟨ma,xa,av⟩ := p.lab (turnIndex k i j) (Nat.lt_succ_of_le (turnBound hi (Nat.le_of_lt_succ hj)))
    refine ⟨ma,xa,?_⟩
    rw [turnedAt hi (Nat.le_of_lt_succ hj)]
    split
    · rename_i eq
      rw [eq]
      exact aw
    · exact av
  · intro j l hj hl ne
    have bj := turnBound hi (show j ≤ k by omega)
    have bl := turnBound hi (show l ≤ k by omega)
    have nl : turnIndex k i j ≠ turnIndex k i l :=
      fun eq => ne (turnInj hi (by omega) (by omega) eq)
    obtain ⟨aa,av⟩ := p.off _ _ (Nat.lt_succ_of_le bj) (Nat.lt_succ_of_le bl) nl
    refine ⟨aa,?_⟩
    rw [turnedAt hi (Nat.le_of_lt_succ hl)]
    split
    · rename_i eq
      exact p.otherLabel t wx hi aw bj (by rw [eq] at nl; exact nl.symm)
    · exact av

/-- Cut the path at v i and connect v k to v₀ through w. The omitted label
must touch w, since otherwise it would extend the path at x. -/
lemma rotateList (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (lo : 3 ≤ i) (hi : i+3 ≤ k)
    (mw : w ∈ A) (ew : G.Adj (v 0) w) (wi : G.Adj w (v i)) (wk : G.Adj w (v k))
    (only : ∀ j, j ≤ k → G.Adj w (v j) → j = 0 ∨ j = i ∨ j = k) :
    Labelled G A x (fun j => a (turnIndex k i j)) (turned k i v w) (k+1) := by
  have ik : i ≤ k := by omega
  have na : w ≠ a 0 := by
    intro eq
    exact (p.off 0 i (by omega) (by omega) (by omega)).2.1 (eq ▸ wi)
  have nb : w ≠ v 1 := by
    intro eq
    exact (p.chain.skip 1 i (by omega) (by omega)).1 (eq ▸ wi)
  obtain ⟨wa,wb⟩ := (endpoint t p).2.1 w mw ew na nb
  have h := p.initialFacts t mw ew wa wb
  have avoid (j) (jl : 1 ≤ j) (jh : j < k) (ne : j ≠ i) : Miss G w (v j) := by
    refine ⟨?_,h.out j jh.le⟩
    intro e
    have := only j jh.le e
    omega
  have aw : G.Adj (a i) w := by
    by_contra no
    have wi' : Miss G w (a i) := by
      refine ⟨fun e => no e.symm,?_⟩
      intro eq
      exact h.root.1 (eq.symm ▸ (p.lab i (by omega)).2.1.symm)
    exact p.omitCycle t (r := i) (by omega) mw ew wk h.root wi'
      (p.besideContact t h ik (by omega) wi (p.chain.edge i (by omega))) avoid
  apply p.transportLabels t ik h.root aw
  have right := addFront (p.leftPiece ik) mw ew.symm
    (fun j jl _jh => avoid j jl (by omega) (by omega))
  have chain : ChainIn G A (turned k i v w) (k-i+(i+1)) := by
    refine joinPieces (p.rightPiece i) right ?_ ?_
    · intro j hj
      rw [show i+1+j = k by omega]
      exact wk.symm
    · rintro j (_|l) hj hl sep
      · exact (avoid (i+1+j) (by omega) (by omega) (by omega)).symm
      · exact (p.chain.skip l (i+1+j) (by omega) (by omega)).symm
  rwa [show k-i+(i+1) = k+1 by omega] at chain

/-- A contact survives deletion of v i. It cannot be the only one on the
rotated path, whose two endpoint labels both differ from a₀. -/
lemma rotatedPair (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (lo : 3 ≤ i) (hi : i+3 ≤ k)
    (q : Labelled G A x (fun j => a (turnIndex k i j)) (turned k i v w) (k+1))
    (mu : u ∈ A) (eu : G.Adj (a 0) u) (ux : Miss G u x)
    (uw : Miss G u w) (out : ∀ j, j ≤ k → u ≠ v j)
    (hit : ∃ j, 2 ≤ j ∧ j ≤ k ∧ G.Adj u (v j)) :
    ∃ r s, r ≤ k ∧ s ≤ k ∧ r ≠ i ∧ s ≠ i ∧ r ≠ s ∧ G.Adj u (v r) ∧ G.Adj u (v s) := by
  have ik : i ≤ k := by omega
  have survives : ∃ r, r ≤ k ∧ r ≠ i ∧ G.Adj u (v r) := by
    by_contra none
    have only (l) (lh : l ≤ k) (e : G.Adj u (v l)) : l = i := by
      by_contra ne
      exact none ⟨l,lh,ne,e⟩
    obtain ⟨j,_,jh,ej⟩ := hit
    have ui : G.Adj u (v i) := by rwa [← only j jh ej]
    rcases singleton_contact t p mu ux out ik ui only with ⟨eq,_⟩ | ⟨eq,_⟩ <;> omega
  obtain ⟨r,rh,ri,er⟩ := survives
  obtain ⟨l,lh,idx⟩ := turnHit ik rh ri
  have el : G.Adj u (turned k i v w l) := by
    rw [turnedAt ik lh,idx,if_neg ri]
    exact er
  have outside (b) (bh : b ≤ k) : u ≠ turned k i v w b := by
    rw [turnedAt ik bh]
    split
    · exact uw.2
    · exact out _ (turnBound ik bh)
  by_contra none
  have one (b) (bh : b ≤ k) (e : G.Adj u (turned k i v w b)) : b = l := by
    rw [turnedAt ik bh] at e
    split at e
    · exact (uw.1 e).elim
    · rename_i ne
      apply turnInj ik bh lh
      rw [idx]
      by_contra diff
      exact none ⟨r,turnIndex k i b,rh,turnBound ik bh,ri,ne,Ne.symm diff,er,e⟩
  rcases singleton_contact t q mu ux outside lh el one with ⟨_,e⟩ | ⟨_,e⟩
  · have ne : 0 ≠ turnIndex k i 0 := by unfold turnIndex; split_ifs <;> omega
    exact (p.otherLabel t ux (by omega) eu (turnBound ik (Nat.zero_le k)) ne).1 e.symm
  · have ne : 0 ≠ turnIndex k i k := by unfold turnIndex; split_ifs <;> omega
    exact (p.otherLabel t ux (by omega) eu (turnBound ik le_rfl) ne).1 e.symm

end Labelled

lemma rotation_gain (t : Setting G A I k) {x w : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) {i : ℕ} (lo : 3 ≤ i) (hi : i+3 ≤ k)
    (mw : w ∈ A) (ew : G.Adj (v 0) w) (wi : G.Adj w (v i)) (wk : G.Adj w (v k))
    (only : ∀ j, j ≤ k → G.Adj w (v j) → j = 0 ∨ j = i ∨ j = k)
    {u : α} (mu : u ∈ A) (eu : G.Adj (a 0) u) (ux : Miss G u x) (uv : Miss G u (v 0))
    (hit : ∃ j, 2 ≤ j ∧ j ≤ k ∧ G.Adj u (v j)) :
    ∃ r s, 2 ≤ r ∧ r < s ∧ s < k ∧ r ≠ i ∧ s ≠ i ∧ G.Adj u (v r) ∧ G.Adj u (v s) := by
  have out (j) (jh : j ≤ k) : u ≠ v j := by
    by_cases eq : j = 0
    · rw [eq]; exact uv.2
    intro e
    exact (p.off 0 j (by omega) (by omega) (Ne.symm eq)).2.1 (e ▸ eu)
  have av := (p.lab 0 (by omega)).2.2
  have low (j) (e : G.Adj u (v j)) : 2 ≤ j := by
    by_contra small
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact uv.1 e
    · exact uv.2 (t.thin (p.off 0 1 (by omega) (by omega) (by omega)).2.2
        eu e.symm av (p.chain.edge 0 (by omega)).symm)
  have na : a 0 ≠ w := by
    intro eq
    exact (p.off 0 i (by omega) (by omega) (by omega)).2.1 (eq.symm ▸ wi)
  have uw : Miss G u w := by
    refine ⟨fun e => uv.2 (t.thin na eu e.symm av ew.symm),?_⟩
    intro eq
    exact uv.1 (eq.symm ▸ ew.symm)
  by_cases uk : G.Adj u (v k)
  · have ui : ¬ G.Adj u (v i) := fun e =>
      uw.2 (t.thin (p.chain.skip i k (by omega) (by omega)).2 e.symm uk.symm wi.symm wk.symm)
    have nu : u ≠ a k := fun eq => ux.1 (eq.symm ▸ (p.lab k (by omega)).2.1.symm)
    obtain ⟨ua,ub⟩ := (endpoint t p.rev).2.1 u mu uk.symm nu (out (k-1) (by omega))
    obtain ⟨r,s,rl,rs,sh,er,es,_⟩ := first_contacts t p.rev mu uk.symm ua ub
    have nr : k-r ≠ i := by
      intro eq
      apply ui
      rw [← eq]
      exact er
    have ns : k-s ≠ i := by
      intro eq
      apply ui
      rw [← eq]
      exact es
    exact ⟨k-s,k-r,low (k-s) es,by omega,by omega,ns,nr,es,er⟩
  · have q := p.rotateList t lo hi mw ew wi wk only
    obtain ⟨r,s,rh,sh,ri,si,ne,er,es⟩ := p.rotatedPair t lo hi q mu eu ux uw out hit
    have rk : r < k := lt_of_le_of_ne rh (fun eq => uk (eq ▸ er))
    have sk : s < k := lt_of_le_of_ne sh (fun eq => uk (eq ▸ es))
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact ⟨r,s,low r er,lt,sk,ri,si,er,es⟩
    · exact ⟨s,r,low s es,gt,rk,si,ri,es,er⟩

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

/-- Extend an independent pair to a maximum choice, then keep only the extra vertices. -/
lemma extras_after_pair (t : Setting G A I k) {z a b : α}
    (ma : a ∈ A) (mb : b ∈ A) (ea : G.Adj z a) (eb : G.Adj z b) (ab : Miss G a b) :
    ∃ E : Finset α, (I z).card ≤ E.card+2 ∧
      ∀ w ∈ E, w ∈ A ∧ G.Adj z w ∧ Miss G w a ∧ Miss G w b := by
  let T : Finset α := {a,b}
  have mem (w : α) : w ∈ T ↔ w = a ∨ w = b := by simp [T]
  have choice : Choice G A z T := by
    refine ⟨?_,?_,?_⟩
    · intro w hw
      rcases (mem w).1 hw with rfl | rfl
      · exact ma
      · exact mb
    · intro w hw
      rcases (mem w).1 hw with rfl | rfl
      · exact ea
      · exact eb
    · intro w hw u hu ne
      rcases (mem w).1 hw with rfl | rfl <;> rcases (mem u).1 hu with rfl | rfl
      · exact (ne rfl).elim
      · exact ab.1
      · exact ab.symm.1
      · exact (ne rfl).elim
  obtain ⟨J,c,sub,lb⟩ := extend_choice G t.thin A z T choice _ (t.local_choice z)
  have aj : a ∈ J := sub ((mem _).2 (.inl rfl))
  have bj : b ∈ J := sub ((mem _).2 (.inr rfl))
  have b' : b ∈ J.erase a := mem_erase.mpr ⟨ab.2.symm,bj⟩
  refine ⟨(J.erase a).erase b,?_,?_⟩
  · have ca := card_erase_add_one aj
    have cb := card_erase_add_one b'
    omega
  · intro w hw
    obtain ⟨nb,hw'⟩ := mem_erase.mp hw
    obtain ⟨na,wj⟩ := mem_erase.mp hw'
    exact ⟨c.1 wj,c.2.1 w wj,⟨c.2.2 wj aj na,na⟩,⟨c.2.2 wj bj nb,nb⟩⟩

lemma label_contacts (t : Setting G A I k) {x : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) :
    ∃ Z : Finset α, (I (a 0)).card ≤ Z.card+2 ∧ ∀ u ∈ Z, u ∈ A ∧ G.Adj (a 0) u ∧
      Miss G u x ∧ Miss G u (v 0) ∧ (∀ j, j ≤ k → u ≠ v j) ∧
      (∀ j, j ≤ k → G.Adj u (v j) → 2 ≤ j) ∧
      ∃ j, 2 ≤ j ∧ j ≤ k ∧ G.Adj u (v j) := by
  have hk := t.five
  obtain ⟨_,xa,av⟩ := p.lab 0 (by omega)
  obtain ⟨mk,_,endEdge⟩ := p.lab k (by omega)
  obtain ⟨Z,sz,extra⟩ := extras_after_pair t p.root (p.chain.mem 0 (by omega))
    xa.symm av (p.far 0 (by omega))
  refine ⟨Z,sz,?_⟩
  intro u hu
  obtain ⟨mu,eu,ux,uv⟩ := extra u hu
  have out (j) (jh : j ≤ k) : u ≠ v j := by
    by_cases eq : j = 0
    · rw [eq]; exact uv.2
    intro e
    exact (p.off 0 j (by omega) (by omega) (Ne.symm eq)).2.1 (e ▸ eu)
  have low (j) (_jh : j ≤ k) (e : G.Adj u (v j)) : 2 ≤ j := by
    by_contra small
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact uv.1 e
    · exact uv.2 (t.thin (p.off 0 1 (by omega) (by omega) (by omega)).2.2
        eu e.symm av (p.chain.edge 0 (by omega)).symm)
  refine ⟨mu,eu,ux,uv,out,low,?_⟩
  by_contra none
  -- With no contact the vertices u, a₀, v₀, …, vₖ, aₖ form an overlong path.
  have avoid (j) (jh : j ≤ k) : Miss G u (v j) :=
    ⟨fun e => none ⟨j,low j jh e,jh,e⟩,out j jh⟩
  have c := Labelled.addFront p.chain (p.lab 0 (by omega)).1 av
    (fun j _jl jh => (p.off 0 j (by omega) jh (by omega)).2)
  have d := Labelled.addFront c mu eu.symm (by
    rintro (_|j) jl jh
    · omega
    · exact avoid j (by omega))
  have last : ChainIn G A (fun _ => a k) 1 :=
    ⟨fun _ _ => mk, by intros; omega, by intros; omega⟩
  refine Labelled.overrun t (Labelled.joinPieces d last ?_ ?_) (by omega)
  · rintro (_|_|j) eq
    · omega
    · omega
    · obtain rfl : j = k := by omega
      exact endEdge.symm
  · rintro (_|_|j) l hj hl sep
    · exact (p.otherLabel t ux (i := 0) (by omega) eu (j := k) le_rfl (by omega)).symm
    · exact (p.off 0 k (by omega) (by omega) (by omega)).1
    · exact (p.off k j (by omega) (by omega) (by omega)).2.symm

lemma no_triple (t : Setting G A I k) {x w : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) {i : ℕ} (lo : 3 ≤ i) (hi : i+3 ≤ k)
    (mw : w ∈ A) (ew : G.Adj (v 0) w) (wi : G.Adj w (v i)) (wk : G.Adj w (v k))
    (only : ∀ j, j ≤ k → G.Adj w (v j) → j = 0 ∨ j = i ∨ j = k) : False := by
  classical
  obtain ⟨Z,sz,extra⟩ := label_contacts t p
  let S := (Icc 2 (k-1)).erase i
  have slots : S.card = k-3 := by
    have h := card_erase_add_one (show i ∈ Icc 2 (k-1) from mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [Nat.card_Icc] at h
    unfold S
    omega
  let D (u : α) := S.filter (fun j => G.Adj u (v j))
  have mem (u : α) (j : ℕ) : j ∈ D u ↔ (j ≠ i ∧ 2 ≤ j ∧ j ≤ k-1) ∧ G.Adj u (v j) := by
    simp only [D,S,mem_filter,mem_erase,mem_Icc]
  have many (u) (hu : u ∈ Z) : 2 ≤ (D u).card := by
    obtain ⟨mu,eu,ux,uv,_,_,hit⟩ := extra u hu
    obtain ⟨r,s,rl,rs,sh,ri,si,er,es⟩ :=
      rotation_gain t p lo hi mw ew wi wk only mu eu ux uv hit
    have mr := (mem u r).2 ⟨⟨ri,rl,by omega⟩,er⟩
    have ms := (mem u s).2 ⟨⟨si,by omega,by omega⟩,es⟩
    by_contra! few
    exact rs.ne (card_le_one.mp (show (D u).card ≤ 1 by omega) r mr s ms)
  have bound : 2 * Z.card ≤ S.card := by
    refine (Labelled.tightSlots Z S D many (fun _ _ => filter_subset _ _) ?_).1
    intro u hu z hz j uj zj
    obtain ⟨⟨_,jl,jh⟩,e⟩ := (mem u j).1 uj
    exact t.thin (p.off 0 j (by omega) (by omega) (by omega)).2.2
      (extra u hu).2.1 e.symm (extra z hz).2.1 ((mem z j).1 zj).2.symm
  obtain ⟨ma,_,av⟩ := p.lab 0 (by omega)
  have half := t.half _ ma
  by_cases odd : k % 2 = 1
  · have min := odd_minimum t odd (p.chain.mem 0 (by omega)) (endpoint t p).1.le
    have lower := min.2 _ ma av.symm
    omega
  · omega

lemma labelled_odd (t : Setting G A I k) {x : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) : k % 2 = 1 := by
  have hk := t.five
  by_contra ne
  obtain ⟨w,mw,ew,na,nb,wk,i,lo,ik,ni,wi,pair⟩ :=
    (endpoint t p).2.2 (by omega) k (by omega) le_rfl
  obtain ⟨wa,wb⟩ := (endpoint t p).2.1 w mw ew na nb
  obtain ⟨r,s,rl,rs,sh,er,es,gap⟩ := first_contacts t p mw ew wa wb
  have hr := pair r rl (by omega) er
  have hs := pair s (by omega) sh es
  have sep : r+3 ≤ s := by
    apply gap
    intro l ll lh e
    have := pair l ll lh e
    omega
  refine no_triple t p lo (by omega) mw ew wi wk ?_
  intro j jh e
  by_cases jl : 3 ≤ j
  · have := pair j jl jh e
    omega
  left
  by_contra nz
  exact ((p.initialFacts t mw ew wa wb).low j (by omega) (by omega)).1 e

lemma odd_label_spare (t : Setting G A I k) {x : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) :
    ∃ u ∈ A, G.Adj (a 0) u ∧ Miss G u x ∧ (∀ j, j ≤ k → u ≠ v j) ∧
      ∀ j, j ≤ k → (G.Adj u (v j) ↔ j = 2) := by
  classical
  have hk := t.five
  have odd := labelled_odd t p
  obtain ⟨ma,_,av⟩ := p.lab 0 (by omega)
  have min := odd_minimum t odd (p.chain.mem 0 (by omega)) (endpoint t p).1.le
  have lower := min.2 _ ma av.symm
  obtain ⟨Z,sz,extra⟩ := label_contacts t p
  let S := Icc 2 k
  have slots : S.card = k-1 := by
    unfold S
    rw [Nat.card_Icc]
    omega
  let D (u : α) := S.filter (fun j => G.Adj u (v j))
  have mem (u : α) (j : ℕ) : j ∈ D u ↔ 2 ≤ j ∧ j ≤ k ∧ G.Adj u (v j) := by
    simp only [D,S,mem_filter,mem_Icc,and_assoc]
  by_contra none
  have many (u) (hu : u ∈ Z) : 2 ≤ (D u).card := by
    obtain ⟨mu,eu,ux,_,out,low,j,jl,jh,ej⟩ := extra u hu
    by_contra! few
    have one : (D u).card ≤ 1 := by omega
    have only (l) (lh : l ≤ k) (e : G.Adj u (v l)) : l = j :=
      card_le_one.mp one l ((mem u l).2 ⟨low l lh e,lh,e⟩) j ((mem u j).2 ⟨jl,jh,ej⟩)
    rcases singleton_contact t p mu ux out jh ej only with ⟨eq,_⟩ | ⟨_,ek⟩
    · apply none
      refine ⟨u,mu,eu,ux,out,?_⟩
      intro l lh
      refine ⟨fun e => (only l lh e).trans eq,?_⟩
      intro el
      rwa [el,← eq]
    · exact (p.otherLabel t ux (i := 0) (by omega) eu (j := k) le_rfl (by omega)).1 ek.symm
  have uniq (u) (hu : u ∈ Z) (z) (hz : z ∈ Z) (j) (uj : j ∈ D u) (zj : j ∈ D z) :
      u = z := by
    obtain ⟨jl,jh,e⟩ := (mem u j).1 uj
    exact t.thin (p.off 0 j (by omega) (by omega) (by omega)).2.2
      (extra u hu).2.1 e.symm (extra z hz).2.1 ((mem z j).1 zj).2.2.symm
  obtain ⟨bound,cover⟩ := Labelled.tightSlots Z S D many (fun _ _ => filter_subset _ _) uniq
  -- Equality would put k in a pair. Seen from vₖ, this neighbor has two more contacts.
  obtain ⟨u,hu,uk,j,_,_,pair⟩ := cover (by omega) k (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  obtain ⟨mu,_,ux,_,out,low,_⟩ := extra u hu
  have ek := ((mem u k).1 uk).2.2
  have na : u ≠ a k := fun eq => ux.1 (eq.symm ▸ (p.lab k (by omega)).2.1.symm)
  obtain ⟨ua,ub⟩ := (endpoint t p.rev).2.1 u mu ek.symm na (out (k-1) (by omega))
  obtain ⟨r,s,rl,rs,sh,er,es,_⟩ := first_contacts t p.rev mu ek.symm ua ub
  have hr := pair (k-r) ((mem u _).2 ⟨low (k-r) (by omega) er,by omega,er⟩)
  have hs := pair (k-s) ((mem u _).2 ⟨low (k-s) (by omega) es,by omega,es⟩)
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

/-- Even after discarding the far endpoint, an extra neighbor has two contacts.
Otherwise its only contacts are the two ends and one interior position. -/
lemma Labelled.innerContacts (t : Setting G A I k) {x w : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) (mw : w ∈ A) (ew : G.Adj (v 0) w)
    (wa : Miss G w (a 0)) (wb : Miss G w (v 1)) :
    ∃ r s, 3 ≤ r ∧ r < s ∧ s < k ∧ G.Adj w (v r) ∧ G.Adj w (v s) := by
  obtain ⟨r,s,rl,rs,sh,er,es,gap⟩ := first_contacts t p mw ew wa wb
  rcases Nat.lt_or_eq_of_le sh with lt | eqs
  · exact ⟨r,s,rl,rs,lt,er,es⟩
  subst s
  by_contra none
  have only (j) (jl : 3 ≤ j) (jh : j ≤ k) (e : G.Adj w (v j)) : j = r ∨ j = k := by
    by_cases eq : j = k
    · exact .inr eq
    left
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact none ⟨j,r,jl,lt,rs,e,er⟩
    · exact none ⟨r,j,rl,gt,by omega,er,e⟩
  refine no_triple t p rl (gap only) mw ew er es ?_
  intro j jh e
  by_cases jl : 3 ≤ j
  · exact .inr (only j jl jh e)
  left
  by_contra nz
  exact ((p.initialFacts t mw ew wa wb).low j (by omega) (by omega)).1 e

lemma second_contact (t : Setting G A I k) {x : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) :
    ∃ q ∈ A, G.Adj (v k) q ∧ q ≠ a k ∧ q ≠ v (k-1) ∧ G.Adj q (v 1) ∧
      ∃ i, 2 ≤ i ∧ i+3 ≤ k ∧ G.Adj q (v i) ∧
        ∀ j, 2 ≤ j → j+3 ≤ k → G.Adj q (v j) → j = i := by
  classical
  have hk := t.five
  have odd := labelled_odd t p
  have score : (I (v k)).card = k/2+1 := (endpoint t p.rev).1
  obtain ⟨E,size,extra⟩ := p.rev.chooseExtras t
  change (I (v k)).card ≤ E.card+2 at size
  -- Count from vₖ. The original positions 1 through k−3 now run from k−1 down to 3.
  let S := Icc 3 (k-1)
  have slots : S.card = k-3 := by
    unfold S
    rw [Nat.card_Icc]
    omega
  let D (w : α) := S.filter (fun j => G.Adj w (v (k-j)))
  have mem (w : α) (j : ℕ) : j ∈ D w ↔ 3 ≤ j ∧ j ≤ k-1 ∧ G.Adj w (v (k-j)) := by
    simp only [D,S,mem_filter,mem_Icc,and_assoc]
  have many (w) (hw : w ∈ E) : 2 ≤ (D w).card := by
    obtain ⟨mw,ew,wa,wb⟩ := extra w hw
    obtain ⟨r,s,rl,rs,sh,er,es⟩ := p.rev.innerContacts t mw ew wa wb
    have wr := (mem w r).2 ⟨rl,by omega,er⟩
    have ws := (mem w s).2 ⟨by omega,by omega,es⟩
    by_contra! few
    exact rs.ne (card_le_one.mp (show (D w).card ≤ 1 by omega) r wr s ws)
  have uniq (w) (hw : w ∈ E) (z) (hz : z ∈ E) (j) (wj : j ∈ D w) (zj : j ∈ D z) :
      w = z := by
    obtain ⟨jl,jh,e⟩ := (mem w j).1 wj
    exact t.thin (p.rev.chain.skip 0 j (by omega) (by omega)).2
      (extra w hw).2.1 e.symm (extra z hz).2.1 ((mem z j).1 zj).2.2.symm
  obtain ⟨bound,cover⟩ := Labelled.tightSlots E S D many (fun _ _ => filter_subset _ _) uniq
  obtain ⟨q,hq,q1,r,qr,ne,pair⟩ :=
    cover (by omega) (k-1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  obtain ⟨mq,eq,qa,qb⟩ := extra q hq
  have e1 := ((mem q _).1 q1).2.2
  rw [show k-(k-1) = 1 by omega] at e1
  obtain ⟨rl,rh,er⟩ := (mem q _).1 qr
  refine ⟨q,mq,eq,qa.2,qb.2,e1,k-r,by omega,by omega,er,?_⟩
  intro j jl jh e
  have hit : k-j ∈ D q := by
    refine (mem q _).2 ⟨by omega,by omega,?_⟩
    rwa [show k-(k-j) = j by omega]
  have := pair (k-j) hit
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

namespace Labelled

variable {x u w : α} {a v : ℕ → α}

/-- Replace only the first two positions of a list. -/
def replacePair (w u : α) (v : ℕ → α) : ℕ → α :=
  front w (front u (fun j => v (2+j)))

omit [Fintype α] [DecidableEq α] in
lemma keepTail {j : ℕ} (lo : 2 ≤ j) : replacePair w u v j = v j := by
  rcases j with _|_|j
  · omega
  · omega
  · exact congrArg v (show 2+j = j+2 by omega)

lemma replaceChain (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (mu : u ∈ A) (out : ∀ j, j ≤ k → u ≠ v j)
    (only : ∀ j, j ≤ k → (G.Adj u (v j) ↔ j = 2))
    (mw : w ∈ A) (uw : G.Adj u w) (avoid : ∀ j, j ≤ k → Miss G w (v j)) :
    ChainIn G A (replacePair w u v) (k+1) := by
  have hk := t.five
  have u2 := (only 2 (by omega)).2 rfl
  have c := addFront (p.rightPiece 1) mu u2 (by
    intro j jl jh
    refine ⟨?_,out (2+j) (by omega)⟩
    intro e
    have := (only (2+j) (by omega)).1 e
    omega)
  have d := addFront c mw uw.symm (by
    rintro (_|j) jl jh
    · omega
    · exact avoid (2+j) (by omega))
  rw [show k-1+1+1 = k+1 by omega] at d
  exact d

/-- An edge to the last label gives the forbidden path w, aₖ, vₖ, …, v₀, a₀. -/
lemma missLastLabel (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (mw : w ∈ A) (wa : Miss G w (a 0)) (wx : Miss G w x)
    (avoid : ∀ j, j ≤ k → Miss G w (v j)) : Miss G w (a k) := by
  have hk := t.five
  obtain ⟨mk,xk,ak⟩ := p.lab k (by omega)
  refine ⟨?_,fun eq => wx.1 (eq.symm ▸ xk.symm)⟩
  intro e
  have c := addFront p.rev.chain mk ak (by
    intro j jl jh
    exact (p.off k (k-j) (by omega) (by omega) (by omega)).2)
  have d := addFront c mw e (by
    rintro (_|j) jl jh
    · omega
    · exact avoid (k-j) (by omega))
  have last : ChainIn G A (fun _ => a 0) 1 :=
    ⟨fun _ _ => (p.lab 0 (by omega)).1, by intros; omega, by intros; omega⟩
  refine overrun t (joinPieces d last ?_ ?_) (by omega)
  · rintro (_|_|j) eq
    · omega
    · omega
    · change G.Adj (v (k-j)) (a 0)
      rw [show k-j = 0 by omega]
      exact (p.lab 0 (by omega)).2.2.symm
  · rintro (_|_|j) l hj hl sep
    · exact wa
    · exact (p.off k 0 (by omega) (by omega) (by omega)).1
    · exact (p.off 0 (k-j) (by omega) (by omega) (by omega)).2.symm

/-- Unless w touches a₁, the new chain continues through aₖ, x and a₁. -/
lemma forceSecondLabel (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (au : G.Adj (a 0) u) (ux : Miss G u x) (mw : w ∈ A)
    (wa : Miss G w (a 0)) (wx : Miss G w x) (avoid : ∀ j, j ≤ k → Miss G w (v j))
    (c : ChainIn G A (replacePair w u v) (k+1)) : G.Adj (a 1) w := by
  have hk := t.five
  obtain ⟨m1,x1,_⟩ := p.lab 1 (by omega)
  obtain ⟨mk,xk,ak⟩ := p.lab k (by omega)
  by_contra no
  have w1 : Miss G w (a 1) := ⟨fun e => no e.symm,fun eq => wx.1 (eq.symm ▸ x1.symm)⟩
  have last : ChainIn G A (fun _ => a 1) 1 :=
    ⟨fun _ _ => m1, by intros; omega, by intros; omega⟩
  have d := addFront last p.root x1 (by intros; omega)
  have e := addFront d mk xk.symm (by
    rintro (_|j) jl jh
    · omega
    · exact (p.off k 1 (by omega) (by omega) (by omega)).1)
  refine overrun t (joinPieces c e ?_ ?_) (by omega)
  · intro j eq
    have h : j = k := by omega
    rw [keepTail (show 2 ≤ j by omega),h]
    exact ak.symm
  · rintro (_|_|j) (_|_|l) hj hl sep
    · change Miss G w (a k)
      exact p.missLastLabel t mw wa wx avoid
    · exact wx
    · exact w1
    · exact (p.otherLabel t ux (i := 0) (by omega) au (j := k) le_rfl (by omega)).symm
    · exact ux
    · exact (p.otherLabel t ux (i := 0) (by omega) au (j := 1) (by omega) (by omega)).symm
    · exact (p.off k (2+j) (by omega) (by omega) (by omega)).2.symm
    · exact (p.far (2+j) (by omega)).symm
    · exact (p.off 1 (2+j) (by omega) (by omega) (by omega)).2.symm

/-- The vertices w and u use the two original labels in reverse order. -/
lemma pairLabels (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (au : G.Adj (a 0) u) (ux : Miss G u x) (aw : G.Adj (a 1) w) (wx : Miss G w x)
    (c : ChainIn G A (replacePair w u v) (k+1)) :
    Labelled G A x (replacePair (a 1) (a 0) a) (replacePair w u v) (k+1) := by
  have hk := t.five
  refine ⟨p.root,c,?_,?_,?_⟩
  · rintro (_|_|j) jh
    · exact wx.symm
    · exact ux.symm
    · exact p.far (2+j) (by omega)
  · rintro (_|_|j) jh
    · obtain ⟨m,e,_⟩ := p.lab 1 (by omega)
      exact ⟨m,e,aw⟩
    · obtain ⟨m,e,_⟩ := p.lab 0 (by omega)
      exact ⟨m,e,au⟩
    · exact p.lab (2+j) (by omega)
  · rintro (_|_|j) (_|_|l) jh lh ne
    · omega
    · exact ⟨(p.off 1 0 (by omega) (by omega) (by omega)).1,
        p.otherLabel t ux (i := 0) (by omega) au (j := 1) (by omega) (by omega)⟩
    · exact p.off 1 (2+l) (by omega) (by omega) (by omega)
    · exact ⟨(p.off 0 1 (by omega) (by omega) (by omega)).1,
        p.otherLabel t wx (i := 1) (by omega) aw (j := 0) (by omega) (by omega)⟩
    · omega
    · exact p.off 0 (2+l) (by omega) (by omega) (by omega)
    · exact ⟨(p.off (2+j) 1 (by omega) (by omega) (by omega)).1,
        p.otherLabel t wx (i := 1) (by omega) aw (j := 2+j) (by omega) (by omega)⟩
    · exact ⟨(p.off (2+j) 0 (by omega) (by omega) (by omega)).1,
        p.otherLabel t ux (i := 0) (by omega) au (j := 2+j) (by omega) (by omega)⟩
    · exact p.off (2+j) (2+l) (by omega) (by omega) (by omega)

/-- The neighbor q of vₖ loses its contact at position 1. Neither of the
new first two vertices can be adjacent to q, by uniqueness of common neighbors. -/
lemma noReplacement (t : Setting G A I k) (p : Labelled G A x a v (k+1))
    (out : ∀ j, j ≤ k → u ≠ v j) (u2 : G.Adj u (v 2))
    (aw : G.Adj (a 1) w) (nw : w ≠ v 1)
    (d : Labelled G A x (replacePair (a 1) (a 0) a) (replacePair w u v) (k+1)) : False := by
  have hk := t.five
  obtain ⟨q,mq,kq,qa,qb,q1,i,_,_,_,only⟩ := second_contact t p
  have nqw : ¬ G.Adj q w := by
    have ne : q ≠ a 1 := by
      intro eq
      exact (p.off 1 k (by omega) (by omega) (by omega)).2.1 (eq ▸ kq.symm)
    exact fun e => nw (t.thin ne e aw q1 (p.lab 1 (by omega)).2.2)
  have nqu : ¬ G.Adj q u := by
    have ne : q ≠ v 2 := by
      intro eq
      exact (p.chain.skip 2 k (by omega) (by omega)).1 (eq ▸ kq.symm)
    exact fun e => out 1 (by omega) (t.thin ne e u2.symm q1 (p.chain.edge 1 (by omega)).symm)
  have unique (j) (jh : j+3 ≤ k) (e : G.Adj q (replacePair w u v j)) : j = i := by
    by_cases lo : 2 ≤ j
    · rw [keepTail lo] at e
      exact only j lo jh e
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact (nqw e).elim
    · exact (nqu e).elim
  have eq : G.Adj (replacePair w u v k) q := by rwa [keepTail (show 2 ≤ k by omega)]
  have na : q ≠ replacePair (a 1) (a 0) a k := by rwa [keepTail (show 2 ≤ k by omega)]
  have nb : q ≠ replacePair w u v (k-1) := by rwa [keepTail (show 2 ≤ k-1 by omega)]
  obtain ⟨ma,mb⟩ := (endpoint t d.rev).2.1 q mq eq na nb
  obtain ⟨r,s,rl,rs,sh,er,es,_⟩ := first_contacts t d.rev mq eq ma mb
  have hr := unique (k-r) (by omega) er
  have hs := unique (k-s) (by omega) es
  omega

end Labelled

lemma third_contacts (t : Setting G A I k) {x u : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1))
    (mu : u ∈ A) (au : G.Adj (a 0) u) (ux : Miss G u x)
    (out : ∀ j, j ≤ k → u ≠ v j) (only : ∀ j, j ≤ k → (G.Adj u (v j) ↔ j = 2)) :
    ∃ W : Finset α, (I u).card ≤ W.card+2 ∧
      ∀ w ∈ W, w ∈ A ∧ G.Adj u w ∧ Miss G w (a 0) ∧ Miss G w (v 2) ∧
        Miss G w x ∧ (∀ j, j ≤ k → w ≠ v j) ∧
        (∀ j, j ≤ k → G.Adj w (v j) → 4 ≤ j) ∧
        ∃ j, 4 ≤ j ∧ j ≤ k ∧ G.Adj w (v j) := by
  have hk := t.five
  obtain ⟨ma,xa,av⟩ := p.lab 0 (by omega)
  have u2 := (only 2 (by omega)).2 rfl
  obtain ⟨W,size,extra⟩ := extras_after_pair t ma (p.chain.mem 2 (by omega)) au.symm u2
    (p.off 0 2 (by omega) (by omega) (by omega)).2
  refine ⟨W,size,?_⟩
  intro w hw
  obtain ⟨mw,uw,wa,w2⟩ := extra w hw
  have wx : Miss G w x := by
    refine ⟨fun e => wa.2 (t.thin ux.2 uw e.symm au.symm xa),?_⟩
    intro eq
    exact ux.1 (eq ▸ uw)
  have outside (j) (jh : j ≤ k) : w ≠ v j := by
    intro eq
    have hj := (only j jh).1 (eq ▸ uw)
    exact w2.2 (eq.trans (congrArg v hj))
  have low (j) (jh : j ≤ k) (e : G.Adj w (v j)) : 4 ≤ j := by
    by_contra small
    have common {z : α} (uz : G.Adj u z) (jz : G.Adj (v j) z) : w = z :=
      t.thin (out j jh) uw e.symm uz jz
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact wa.2 (common au.symm av.symm)
    · exact w2.2 (common u2 (p.chain.edge 1 (by omega)))
    · exact w2.1 e
    · exact w2.2 (common u2 (p.chain.edge 2 (by omega)).symm)
  refine ⟨mw,uw,wa,w2,wx,outside,low,?_⟩
  by_contra none
  have avoid (j) (jh : j ≤ k) : Miss G w (v j) :=
    ⟨fun e => none ⟨j,low j jh e,jh,e⟩,outside j jh⟩
  have c := p.replaceChain t mu out only mw uw avoid
  have aw := p.forceSecondLabel t au ux mw wa wx avoid c
  have d := p.pairLabels t au ux aw wx c
  exact p.noReplacement t out u2 aw (outside 1 (by omega)) d

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma low_contact (t : Setting G A I k) {x u : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1))
    (mu : u ∈ A) (au : G.Adj (a 0) u) (ux : Miss G u x)
    (out : ∀ j, j ≤ k → u ≠ v j) (only : ∀ j, j ≤ k → (G.Adj u (v j) ↔ j = 2)) :
    (I u).card = k/2+1 ∧ ∀ z ∈ A, G.Adj (a k) z → G.Adj z (v (k-2)) → G.Adj u z := by
  classical
  have hk := t.five
  have odd := labelled_odd t p
  have half := t.half _ mu
  obtain ⟨W,size,extra⟩ := third_contacts t p mu au ux out only
  let S := Icc 4 k
  have slots : S.card = k-3 := by
    unfold S
    rw [Nat.card_Icc]
    omega
  let D (w : α) := S.filter fun j => G.Adj w (v j)
  have mem (w : α) (j : ℕ) : j ∈ D w ↔ 4 ≤ j ∧ j ≤ k ∧ G.Adj w (v j) := by
    simp only [D,S,mem_filter,mem_Icc,and_assoc]
  have uniq (w) (hw : w ∈ W) (z) (hz : z ∈ W) (j) (wj : j ∈ D w) (zj : j ∈ D z) :
      w = z := by
    obtain ⟨_,jh,e⟩ := (mem w j).1 wj
    exact t.thin (out j jh) (extra w hw).2.1 e.symm (extra z hz).2.1 ((mem z j).1 zj).2.2.symm
  -- Without a singleton, the count is tight and the last position belongs to a pair.
  have exists_one : ∃ w ∈ W, (D w).card ≤ 1 := by
    by_contra none
    have many (w) (hw : w ∈ W) : 2 ≤ (D w).card := by
      by_contra! few
      exact none ⟨w,hw,by omega⟩
    obtain ⟨bound,cover⟩ := Labelled.tightSlots W S D many (fun _ _ => filter_subset _ _) uniq
    obtain ⟨w,hw,wk,j,_,_,pair⟩ := cover (by omega) k (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    obtain ⟨mw,_,_,_,wx,outw,low,_⟩ := extra w hw
    have e := ((mem w k).1 wk).2.2
    have na : w ≠ a k := fun eq => wx.1 (eq.symm ▸ (p.lab k (by omega)).2.1.symm)
    obtain ⟨wa,wb⟩ := (endpoint t p.rev).2.1 w mw e.symm na (outw (k-1) (by omega))
    obtain ⟨r,s,rl,rs,sh,er,es,_⟩ := first_contacts t p.rev mw e.symm wa wb
    have hr := pair (k-r) ((mem w _).2 ⟨low (k-r) (by omega) er,by omega,er⟩)
    have hs := pair (k-s) ((mem w _).2 ⟨low (k-s) (by omega) es,by omega,es⟩)
    omega
  have singleton (w) (hw : w ∈ W) (few : (D w).card ≤ 1) :
      G.Adj (a k) w ∧ k-2 ∈ D w := by
    obtain ⟨mw,_,_,_,wx,outw,low,j,jl,jh,ej⟩ := extra w hw
    have wj := (mem w j).2 ⟨jl,jh,ej⟩
    have single (l) (lh : l ≤ k) (e : G.Adj w (v l)) : l = j :=
      card_le_one.mp few l ((mem w l).2 ⟨low l lh e,lh,e⟩) j wj
    rcases singleton_contact t p mw wx outw jh ej single with ⟨eq,_⟩ | ⟨eq,ak⟩
    · omega
    · exact ⟨ak.symm,eq ▸ wj⟩
  obtain ⟨w,hw,few⟩ := exists_one
  obtain ⟨aw,wi⟩ := singleton w hw few
  -- Remove this vertex and its one occupied position before counting the other contacts.
  have many (z) (hz : z ∈ W.erase w) : 2 ≤ (D z).card := by
    obtain ⟨ne,hz'⟩ := mem_erase.mp hz
    by_contra! small
    exact ne (uniq z hz' w hw _ (singleton z hz' (by omega)).2 wi)
  have sub (z) (hz : z ∈ W.erase w) : D z ⊆ S.erase (k-2) := by
    obtain ⟨ne,hz'⟩ := mem_erase.mp hz
    intro j zj
    refine mem_erase.mpr ⟨?_,(mem_filter.mp zj).1⟩
    intro eq
    exact ne (uniq z hz' w hw j zj (eq.symm ▸ wi))
  have bound := (Labelled.tightSlots (W.erase w) (S.erase (k-2)) D many sub
    (fun z hz y hy => uniq z (mem_erase.mp hz).2 y (mem_erase.mp hy).2)).1
  have cardW := card_erase_add_one hw
  have cardS := card_erase_add_one (show k-2 ∈ S from (mem_filter.mp wi).1)
  refine ⟨by omega,?_⟩
  intro z _mz az ez
  have zw := t.thin (p.off k (k-2) (by omega) (by omega) (by omega)).2.2
    az ez.symm aw ((mem w _).1 wi).2.2.symm
  rw [zw]
  exact (extra w hw).2.1

lemma no_labelled (t : Setting G A I k) {x : α} {a v : ℕ → α}
    (p : Labelled G A x a v (k+1)) : False := by
  have hk := t.five
  obtain ⟨u,mu,au,ux,out,single⟩ := odd_label_spare t p
  obtain ⟨z,mz,az,zx,outz,singlez⟩ := odd_label_spare t p.rev
  obtain ⟨score,link⟩ := low_contact t p mu au ux out single
  have other := (low_contact t p.rev mz az zx outz singlez).1
  have uz := link z mz az ((singlez 2 (by omega)).2 rfl)
  have lower := (odd_minimum t (labelled_odd t p) mu score.le).2 z mz uz
  omega

lemma all_short (t : Setting G A I k) : Short G A I k := by
  intro f p high
  let v (i : ℕ) := f (2+i)
  have c : ChainIn G A v (k+1) :=
    ⟨fun i _hi => p.mem (2+i) (by omega), fun i _hi => p.edge (2+i) (by omega),
      fun i j _hj _sep => p.skip (2+i) (2+j) (by omega) (by omega)⟩
  have far (i) (_hi : i < k+1) : Miss G (f 0) (v i) :=
    p.skip 0 (2+i) (by omega) (by omega)
  have large : AtLeast G A (f 0) (k+1) :=
    ⟨I (f 0),⟨t.inside _,t.choices.1 _,t.choices.2 _⟩,high⟩
  have hit (w) (mw : w ∈ A) (e : G.Adj (f 0) w) (m : Miss G w (f 1)) :
      ∃ i, i < k+1 ∧ G.Adj w (v i) := by
    by_contra none
    have away (j) (jl : 1 ≤ j) (jh : j < k+3) : Miss G w (f j) := by
      by_cases eq : j = 1
      · rwa [eq]
      refine ⟨?_,fun eq' => (p.skip 0 j jh (by omega)).1 (eq' ▸ e)⟩
      intro edge
      apply none
      refine ⟨j-2,by omega,?_⟩
      unfold v
      rwa [show 2+(j-2) = j by omega]
    have impossible := (p.push mw e.symm away).bound.trans t.path
    omega
  obtain ⟨a,_,lab,off⟩ := forced_labels G t.thin A (f 0) (f 1) v (k+1) (by omega) large
    (p.mem 1 (by omega)) (p.edge 0 (by omega)) (p.edge 1 (by omega)) far hit
  exact no_labelled t (x := f 0) (a := a) (v := v) ⟨p.mem 0 (by omega),c,far,lab,off⟩

end

-- 3. Start at a high vertex and find a path of order k+2 through a high neighbor.

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

variable {x : α} {S U C : Finset α} {f : ℕ → α} {n : ℕ}

omit [Fintype α] [DecidableEq α] in
lemma Route.inside (p : Partition G A x S U) (sub : C ⊆ U)
    (q : Route G x S C f n) : ChainIn G A f n := by
  refine ⟨?_,q.edge,q.skip⟩
  intro i hi
  rcases i with _|(_|i)
  · rw [q.src]
    exact p.root
  · exact ((p.near _).mp q.first).1
  · exact ((p.far _).mp (sub (q.later _ (by omega) hi))).1

lemma near_two (t : Setting G A I k) (p : Partition G A x S U) [DecidableRel G.Adj]
    {y : α} (my : y ∈ S) : 2 ≤ (U.filter (G.Adj y)).card := by
  have h := (near_count p t).2.2 y my
  have := t.floorI y (((p.near _).mp my).1)
  omega

/-- Every nonempty union of components outside the closed neighborhood
    supports a path of order k + 2 beginning at the root. -/
lemma piece_arm (t : Setting G A I k) (p : Partition G A x S U)
    (sub : C ⊆ U) (ne : C.Nonempty) (cl : ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C) :
    ∃ f : ℕ → α, Route G x S C f (k+2) := by
  classical
  have cs : C ⊆ A := fun v mv => ((p.far _).1 (sub mv)).1
  have cost := deletion_cost t C cs ne I
    (fun v => ⟨⟨t.inside v,t.choices.1 v,t.choices.2 v⟩,le_rfl⟩)
  have loss : (∑ a ∈ C, ((A \ C).filter (fun v => a ∈ I v)).card) ≤ C.card := by
    have out (a : α) (ma : a ∈ C) (v : α) (mv : v ∈ (A \ C).filter (fun v => a ∈ I v)) :
        G.Adj x v ∧ G.Adj a v := by
      obtain ⟨vc, vi⟩ := mem_filter.mp mv
      obtain ⟨va,vnc⟩ := mem_sdiff.mp vc
      have e := (t.choices.1 v a vi).symm
      refine ⟨?_,e⟩
      rcases p.parts v va with rfl|vs|vu
      · exact (((p.far a).1 (sub ma)).2.1 e.symm).elim
      · exact ((p.near _).1 vs).2
      exact (vnc (cl a ma v vu e)).elim
    calc
      _ ≤ ∑ _a ∈ C, 1 := by
        refine sum_le_sum fun a ma => card_le_one.mpr ?_
        intro v mv w mw
        have v' := out a ma v mv
        have w' := out a ma w mw
        exact t.thin (((p.far _).mp (sub ma)).2.2) v'.1 v'.2 w'.1 w'.2
      _ = _ := by simp
  obtain ⟨ins, reach⟩ := outside p t sub cl
  have hk := t.five
  by_contra no
  have small := route_score t x S C (fun v m => ((p.near _).mp m).2)
    (fun v m => ((p.far _).mp (sub m)).2) reach (k-1) (by
      intro f n _ q
      by_contra! h
      have hn : k+2 ≤ n := by omega
      exact no ⟨f,fun i hi => q.edge i (hi.trans_le hn),fun i j hj hij =>
        q.skip i j (hj.trans_le hn) hij,q.src,q.first,
        fun i lo hi => q.later i lo (hi.trans_le hn)⟩)
  have he : (∑ v ∈ C, (I v ∩ (C ∪ S)).card) = ∑ v ∈ C, (I v).card := by
    exact sum_congr rfl fun v mv => by rw [inter_eq_left.mpr (ins v mv)]
  rw [he, Nat.sub_mul, one_mul] at small
  have hc : C.card ≤ k*C.card := by simpa using Nat.mul_le_mul_right C.card (show 1 ≤ k by omega)
  omega

lemma far_deficit (t : Setting G A I k) (p : Partition G A x S U)
    (s : Short G A I k) (hi : k < (I x).card) :
    (∑ v ∈ U, (I v).card) + (U.filter (fun v => k < (I v).card)).card ≤ k*U.card := by
  classical
  obtain ⟨ins, reach⟩ := outside p t (Subset.refl U) fun _ _ _ m _ => m
  let H := fun v => if k < (I v).card then k-1 else k
  have hk := t.five
  have h := terminal_sum G I t.conn t.thin t.choices x S U H 0
    (fun _ m => ((p.near _).mp m).2) (fun _ m => ((p.far _).mp m).2) reach (by
      intro f n _ hf e0 e1 rest
      have q : Route G x S U f n := ⟨hf.1,hf.2,e0,e1,rest⟩
      have a := q.inside p (Subset.refl U)
      have h0 : k < (I (f 0)).card := e0.symm ▸ hi
      have hlen := s.len a h0
      by_cases he : n = k+2
      · subst n
        have hel := end_low t s a h0
        rw [show k+2-1 = k+1 by omega]
        dsimp [H]
        split <;> omega
      dsimp [H]
      split <;> omega)
  have low : (∑ v ∈ U, (I v).card) ≤ ∑ v ∈ U, H v := by
    refine le_trans (sum_le_sum ?_) h
    intro v mv
    rw [inter_eq_left.mpr (ins v mv)]
    omega
  have tot : (∑ v ∈ U, H v) + (U.filter (fun v => k < (I v).card)).card = k*U.card := by
    have e : (U.filter (fun v => k < (I v).card)).card =
        ∑ v ∈ U, if k < (I v).card then 1 else (0 : ℕ) := by
      simp only [← card_filter]
    rw [e, ← sum_add_distrib]
    calc
      _ = ∑ _v ∈ U, k := by
        apply sum_congr rfl
        intro v _
        dsimp [H]
        split <;> omega
      _ = _ := by simp [mul_comm]
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

variable {x y : α} {S U C : Finset α} {f : ℕ → α}

/-- If a neighbor of x misses a whole union of components, it must be
    paired with the first neighbor on every long rooted path there. -/
lemma inactive_pair (t : Setting G A I k) (p : Partition G A x S U)
    (sub : C ⊆ U) (cl : ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C)
    (q : Route G x S C f (k+2)) (my : y ∈ S)
    (miss : ∀ v ∈ C, ¬ G.Adj y v) : G.Adj y (f 1) := by
  classical
  have hk := t.five
  obtain ⟨ma,xy⟩ := (p.near _).mp my
  have ne : y ≠ f 1 := by
    rintro rfl
    exact miss (f 2) (q.later 2 (by omega) (by omega)) (q.edge 1 (by omega))
  by_contra no
  have qy : ∀ i, 1 ≤ i → i < k+2 → Miss G y (f i) := by
    intro i hi hin
    by_cases he : i = 1
    · rw [he]; exact ⟨no,ne⟩
    have m := q.later i (by omega) hin
    exact ⟨miss _ m,fun e => ((p.far _).mp (sub m)).2.1 (e ▸ xy)⟩
  have e0 : G.Adj y (f 0) := by rw [q.src]; exact xy.symm
  have path := (q.inside p sub).push ma e0 qy
  have sz := near_two t p my
  obtain ⟨w,mw⟩ := card_pos.mp (show 0 < (U.filter (G.Adj y)).card by omega)
  obtain ⟨wu,yw⟩ := mem_filter.mp mw
  obtain ⟨wa,xw⟩ := (p.far _).mp wu
  have wnc : w ∉ C := fun m => miss w m yw
  have ext := path.push wa yw.symm (by
    intro i hi hin
    rw [if_neg (by omega : i ≠ 0)]
    rcases Nat.lt_trichotomy (i-1) 1 with e|e|e
    · rw [show i-1 = 0 by omega, q.src]
      exact xw.symm
    · rw [e]
      have xf := ((p.near _).mp q.first).2
      refine ⟨fun a => ne (t.thin xw.2 xy yw.symm xf a), ?_⟩
      intro eq
      exact xw.1 (eq.symm ▸ xf)
    · have m := q.later (i-1) (by omega) (by omega)
      exact ⟨fun a => wnc (cl _ m _ wu a.symm),fun a => wnc (a.symm ▸ m)⟩)
  have := ext.bound.trans t.path
  omega

lemma active_pair (t : Setting G A I k) (p : Partition G A x S U)
    (sub : C ⊆ U) (ne : C.Nonempty)
    (cl : ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C)
    {z : α} (my : y ∈ S) (mz : z ∈ S) (neq : y ≠ z) :
    ∃ v ∈ C, G.Adj y v ∨ G.Adj z v := by
  obtain ⟨f,q⟩ := piece_arm t p sub ne cl
  by_contra! bad
  have ey := inactive_pair t p sub cl q my (fun v mv => (bad v mv).1)
  have ez := inactive_pair t p sub cl q mz (fun v mv => (bad v mv).2)
  have xf := ((p.near _).mp q.first).2
  exact neq (t.thin xf.ne ((p.near _).mp my).2 ey.symm ((p.near _).mp mz).2 ez.symm)

lemma onward (t : Setting G A I k) (p : Partition G A x S U) {u v : α}
    (mu : u ∈ A) (mv : v ∈ U) (uv : G.Adj u v) :
    ∃ w ∈ U, G.Adj v w ∧ Miss G w u := by
  classical
  obtain ⟨va,xv⟩ := (p.far _).mp mv
  have one : Choice G A v {u} := by
    refine ⟨singleton_subset_iff.mpr mu, fun w mw => (mem_singleton.mp mw).symm ▸ uv.symm, ?_⟩
    intro a ha b hb ne
    exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  obtain ⟨L,l,sub,sz⟩ := extend_choice G t.thin A v _ one _
    (show AtLeast G A v 3 from ⟨I v,⟨t.inside v,t.choices.1 v,t.choices.2 v⟩,t.floorI v va⟩)
  have lu := sub (mem_singleton_self _)
  by_contra no
  have near (w : α) (mw : w ∈ L.erase u) : G.Adj x w ∧ G.Adj v w := by
    obtain ⟨ne,lw⟩ := mem_erase.mp mw
    have e := l.2.1 w lw
    refine ⟨?_,e⟩
    rcases p.parts w (l.1 lw) with rfl|ws|wu
    · exact (xv.1 e.symm).elim
    · exact ((p.near _).mp ws).2
    exact (no ⟨w,wu,e,l.2.2 lw lu ne,ne⟩).elim
  have small : (L.erase u).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact t.thin xv.2 (near a ha).1 (near a ha).2 (near b hb).1 (near b hb).2
  rw [card_erase_of_mem lu] at small
  omega

variable {D : Finset α}

lemma other_first (t : Setting G A I k) (p : Partition G A x S U)
    (cs : C ⊆ U) (ds : D ⊆ U) (cd : ∀ c ∈ C, ∀ d ∈ D, Miss G d c)
    (dcl : ∀ d ∈ D, ∀ v ∈ U, G.Adj d v → v ∈ D)
    (q : Route G x S C f (k+2)) (d : α) (md : d ∈ D) : ¬ G.Adj (f 1) d := by
  intro yd
  have hk := t.five
  have qa := q.inside p cs
  have dy := ((p.far _).mp (ds md)).1
  obtain ⟨u,mu,du,uy⟩ := onward t p (qa.mem 1 (by omega)) (ds md) yd
  have ud := dcl _ md _ mu du
  obtain ⟨v,mv,uv,vd⟩ := onward t p dy mu du
  have vD := dcl _ ud _ mv uv
  have vy : Miss G v (f 1) := by
    refine ⟨?_,fun e => vd.1 (e.symm ▸ yd)⟩
    intro a
    exact vd.2 (t.thin uy.2 uv a.symm du.symm yd)
  have tail : ChainIn G A (fun i => f (i+1)) (k+1) :=
    ⟨fun i mi => qa.mem (i+1) (by omega),fun i mi => q.edge (i+1) (by omega),
      fun i j hj hij => q.skip (i+1) (j+1) (by omega) (by omega)⟩
  have t1 := tail.push dy yd.symm (fun i hi ih =>
    cd _ (q.later (i+1) (by omega) (by omega)) _ md)
  have t2 := t1.push (((p.far _).mp mu).1) du.symm (by
    rintro (_|(_|i)) hi ih
    · omega
    · exact uy
    · exact cd _ (q.later (i+2) (by omega) (by omega)) _ ud)
  have t3 := t2.push (((p.far _).mp mv).1) uv.symm (by
    rintro (_|(_|(_|i))) hi ih
    · omega
    · exact vd
    · exact vy
    · exact cd _ (q.later (i+2) (by omega) (by omega)) _ vD)
  have := t3.bound.trans t.path
  omega

lemma other_spare (t : Setting G A I k) (p : Partition G A x S U)
    (cs : C ⊆ U) (ds : D ⊆ U) (cd : ∀ c ∈ C, ∀ d ∈ D, Miss G d c)
    (q : Route G x S C f (k+2)) {z : α} (mz : z ∈ S)
    (ms : ∀ j, 1 ≤ j → j < k+2 → Miss G z (f j))
    (d : α) (md : d ∈ D) : ¬ G.Adj z d := by
  intro zd
  obtain ⟨za,xz⟩ := (p.near _).mp mz
  obtain ⟨da,xd⟩ := (p.far _).mp (ds md)
  have xf := ((p.near _).mp q.first).2
  have df : Miss G d (f 1) := by
    refine ⟨?_, fun e => xd.1 (e.symm ▸ xf)⟩
    intro a
    exact (ms 1 (by omega) (by omega)).2 (t.thin xd.2 xz zd.symm xf a)
  have t1 := (q.inside p cs).push za (by rw [q.src]; exact xz.symm) ms
  have t2 := t1.push da zd.symm (by
    rintro (_|(_|(_|i))) hi ih
    · omega
    · exact (show Miss G d (f 0) by rw [q.src]; exact xd.symm)
    · exact df
    · exact cd _ (q.later (i+2) (by omega) (by omega)) _ md)
  have := t2.bound.trans t.path
  omega

lemma outside_connected (t : Setting G A I k) (p : Partition G A x S U)
    (hi : k < (I x).card) (C : Finset α) (cs : C ⊆ U) (ne : C.Nonempty)
    (cl : ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C) : U ⊆ C := by
  classical
  by_contra no
  let D := U \ C
  have dn : D.Nonempty := sdiff_nonempty.mpr no
  have ds : D ⊆ U := sdiff_subset
  have dcl : ∀ a ∈ D, ∀ b ∈ U, G.Adj a b → b ∈ D :=
    fun _ ma _ mb e => mem_sdiff.mpr ⟨mb,fun m =>
      (mem_sdiff.mp ma).2 (cl _ m _ (ds ma) e.symm)⟩
  have cd : ∀ a ∈ C, ∀ b ∈ D, Miss G b a := by
    intro a ma b mb
    exact ⟨fun e => (mem_sdiff.mp mb).2 (cl _ ma _ (ds mb) e.symm),
           fun e => (mem_sdiff.mp mb).2 (e.symm ▸ ma)⟩
  obtain ⟨f,q⟩ := piece_arm t p cs ne cl
  obtain ⟨Z,ch,sz,miss⟩ := spares t (q.inside p cs)
  rw [q.src] at ch sz
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < Z.card by omega)
  have zs := (p.near z).mpr ⟨ch.1 mz,ch.2.1 z mz⟩
  obtain ⟨d,md,e|e⟩ := active_pair t p ds dn dcl zs q.first
    (miss z mz 1 (by omega) (by omega)).2
  · exact other_spare t p cs ds cd q zs (miss z mz) d md e
  · exact other_first t p cs ds cd dcl q d md e

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open Labelled

section
variable {f : ℕ → α} {z w : α}

omit [Fintype α] [DecidableEq α] in
lemma spare_choice_misses (thin : Thin G) (p : ChainIn G A f (k+2))
    (ez : G.Adj (f 0) z) (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (ew : G.Adj z w) (wx : Miss G w (f 0)) :
    Miss G w (f 1) ∧ ∀ i, 1 ≤ i → i < k+2 → w ≠ f i := by
  have out (i) (lo : 1 ≤ i) (hi : i < k+2) : w ≠ f i :=
    fun eq => (miss i lo hi).1 (eq ▸ ew)
  refine ⟨⟨?_,out 1 le_rfl (by omega)⟩,out⟩
  intro e
  exact (miss 1 le_rfl (by omega)).2 (thin wx.2 ew.symm ez e (p.edge 0 (by omega)))

/-- Without a contact, w and the spare prepend two vertices to the arm. -/
lemma spare_choice_hits (t : Setting G A I k) (p : ChainIn G A f (k+2))
    (mz : z ∈ A) (ez : G.Adj (f 0) z) (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (mw : w ∈ A) (ew : G.Adj z w) (wx : Miss G w (f 0)) :
    ∃ i, 2 ≤ i ∧ i < k+2 ∧ G.Adj w (f i) := by
  obtain ⟨wy,out⟩ := spare_choice_misses t.thin p ez miss ew wx
  by_contra none
  refine overrun t (addFront (addFront p mz ez.symm miss) mw ew.symm ?_) le_rfl
  rintro (_|_|_|i) lo hi
  · omega
  · exact wx
  · exact wy
  · exact ⟨fun e => none ⟨i+2,by omega,by omega,e⟩,out (i+2) (by omega) (by omega)⟩

/-- A sole contact at either end lets x start a longer path via z and w. -/
lemma spare_choice_not_end (t : Setting G A I k) (s : Short G A I k)
    (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card)
    (mz : z ∈ A) (ez : G.Adj (f 0) z) (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (mw : w ∈ A) (ew : G.Adj z w) (wx : Miss G w (f 0))
    (j : ℕ) (endpt : j = 2 ∨ j = k+1) :
    ∃ i, 2 ≤ i ∧ i < k+2 ∧ i ≠ j ∧ G.Adj w (f i) := by
  by_contra none
  obtain ⟨i,lo,up,e⟩ := spare_choice_hits t p mz ez miss mw ew wx
  have ij : i = j := by
    by_contra ne
    exact none ⟨i,lo,up,ne,e⟩
  rw [ij] at e
  have out := (spare_choice_misses t.thin p ez miss ew wx).2
  have bad (r : ℕ → ℕ) (q : ChainIn G A (fun l => f (r l)) k) (start : r 0 = j)
      (idx : ∀ l, l < k → 2 ≤ r l ∧ r l < k+2 ∧ (1 ≤ l → r l ≠ j)) : False := by
    have c := addFront q mw (by rw [start]; exact e) (by
      intro l hl hu
      obtain ⟨a,b,h⟩ := idx l hu
      exact ⟨fun edge => none ⟨r l,a,b,h hl,edge⟩,out _ (by omega) b⟩)
    have d := addFront c mz ew (by
      rintro (_|l) hl hu
      · omega
      · obtain ⟨a,b,_⟩ := idx l (by omega)
        exact miss _ (by omega) b)
    refine s _ (addFront d (p.mem 0 (by omega)) ez ?_) hi
    rintro (_|_|l) hl hu
    · omega
    · exact wx.symm
    · obtain ⟨a,b,_⟩ := idx l (by omega)
      exact p.skip 0 _ b a
  have c : ChainIn G A (fun l => f (2+l)) k :=
    ⟨fun l _hl => p.mem _ (by omega),fun l _hl => p.edge (2+l) (by omega),
      fun l m _hm _sep => p.skip _ _ (by omega) (by omega)⟩
  rcases endpt with hj | hj
  · exact bad (fun l => 2+l) c hj.symm (by intro l hl; omega)
  · have hk := t.five
    exact bad (fun l => 2+(k-1-l)) c.reverse (by omega) (by intro l hl; omega)

omit [Fintype α] [DecidableEq α] in
/-- Skip f 3, go from f 2 through a to the last vertex, and return to f 4
before ending at b. The detour gains one vertex and keeps the high start. -/
lemma spare_detour (s : Short G A I k) (hk : 5 ≤ k)
    (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card)
    {a b : α} (ma : a ∈ A) (mb : b ∈ A) (ab : Miss G a b)
    (first : G.Adj a (f 2)) (last : G.Adj a (f (k+1))) (finish : G.Adj b (f 4))
    (early : ∀ i, i < 2 → Miss G a (f i))
    (middle : ∀ i, 4 ≤ i → i < k+1 → Miss G a (f i))
    (off : ∀ i, i < k+2 → i ≠ 4 → Miss G b (f i)) : False := by
  have r : ChainIn G A (fun i => f (k+1-i)) (k-2) := by
    constructor
    · intro i h
      exact p.mem _ (by omega)
    · intro i h
      rw [show k+1-i = k+1-(i+1)+1 by omega]
      exact (p.edge _ (by omega)).symm
    · intro i j hj sep
      exact (p.skip (k+1-j) (k+1-i) (by omega) (by omega)).symm
  have one : ChainIn G A (fun _ => b) 1 :=
    ⟨fun _ _ => mb,by intros; omega,by intros; omega⟩
  have tailPath := joinPieces r one (by
    intro i h
    rw [show k+1-i = 4 by omega]
    exact finish.symm) (by
    intro i j ih jh sep
    exact (off (k+1-i) (by omega) (by omega)).symm)
  have right := addFront tailPath ma (by
    rw [splice, if_pos (by omega)]
    exact last) (by
    intro i lo up
    unfold splice
    split
    · exact middle (k+1-i) (by omega) (by omega)
    · exact ab)
  have q := joinPieces (p.take (m := 3) (by omega)) right (by
    intro i h
    obtain rfl : i = 2 := by omega
    exact first.symm) (by
    rintro i (_|j) ih jh sep
    · exact (early i (by omega)).symm
    · change Miss G (f i) (splice (fun l => f (k+1-l)) (k-2) (fun _ => b) j)
      unfold splice
      split
      · exact p.skip i (k+1-j) (by omega) (by omega)
      · exact (off i (by omega) (by omega)).symm)
  have := s.len q hi
  omega

end

lemma spare_lower (t : Setting G A I k) (s : Short G A I k)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card)
    {z : α} (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i)) :
    (I z).card < k := by
  by_contra! large
  have hk := t.five
  have one : Choice G A z {f 0} := by
    refine ⟨singleton_subset_iff.mpr (p.mem 0 (by omega)),?_,?_⟩
    · intro w hw
      rw [mem_singleton.mp hw]
      exact ez.symm
    · intro a ha b hb ne
      exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  obtain ⟨J,hJ,sub,size⟩ := extend_choice G t.thin A z _ one _ (t.local_choice z)
  have xJ := sub (mem_singleton_self _)
  let W := J.erase (f 0)
  have bound : k-1 ≤ W.card := by
    have : W.card + 1 = J.card := card_erase_add_one xJ
    omega
  have inJ (w) (hw : w ∈ W) : w ∈ J := (mem_erase.mp hw).2
  have near (w) (hw : w ∈ W) := hJ.2.1 w (inJ w hw)
  have root (w) (hw : w ∈ W) : Miss G w (f 0) := by
    have ne := (mem_erase.mp hw).1
    exact ⟨hJ.2.2 (inJ w hw) xJ ne,ne⟩
  have other (w) (hw : w ∈ W) :=
    spare_choice_not_end t s p hi mz ez miss (hJ.1 (inJ w hw)) (near w hw) (root w hw)
  -- Delete f 2. Every choice still has a contact, so the suffix has exact labels.
  have cover (w) (hw : w ∈ W) : ∃ i, i < k-1 ∧ G.Adj w (f (3+i)) := by
    obtain ⟨i,lo,up,ne,e⟩ := other w hw 2 (Or.inl rfl)
    refine ⟨i-3,by omega,?_⟩
    rwa [show 3+(i-3) = i by omega]
  obtain ⟨_,l,hl,hit,_⟩ := exact_labels G t.thin z (fun i => f (3+i)) (k-1)
    W bound near (fun i _h => (miss (3+i) (by omega) (by omega)).2) cover
  have contact (r i : ℕ) (hr : r < k-1) (lo : 3 ≤ i) (up : i < k+2) :
      G.Adj (l r) (f i) ↔ r = i-3 := by
    have h := hit r (i-3) hr (by omega)
    rwa [show 3+(i-3) = i by omega] at h
  let a := l (k-2)
  let b := l 1
  have ha : a ∈ W := hl _ (by omega)
  have hb : b ∈ W := hl _ (by omega)
  have last : G.Adj a (f (k+1)) :=
    (contact (k-2) _ (by omega) (by omega) (by omega)).mpr (by omega)
  have finish : G.Adj b (f 4) :=
    (contact 1 _ (by omega) (by omega) (by omega)).mpr rfl
  -- The last label must have a second contact. Only f 2 remains.
  have first : G.Adj a (f 2) := by
    obtain ⟨i,lo,up,ne,e⟩ := other a ha (k+1) (Or.inr rfl)
    by_cases eq : i = 2
    · rwa [eq] at e
    have := (contact (k-2) i (by omega) (by omega) up).mp e
    omega
  have ne : a ≠ b := by
    intro eq
    rw [← eq] at finish
    have := (contact (k-2) 4 (by omega) (by omega) (by omega)).mp finish
    omega
  have ab : Miss G a b := ⟨hJ.2.2 (inJ a ha) (inJ b hb) ne,ne⟩
  have early (w) (hw : w ∈ W) (i : ℕ) (h : i < 2) : Miss G w (f i) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact root w hw
    · exact (spare_choice_misses t.thin p ez miss (near w hw) (root w hw)).1
  have out (w) (hw : w ∈ W) :=
    (spare_choice_misses t.thin p ez miss (near w hw) (root w hw)).2
  refine spare_detour s hk p hi (hJ.1 (inJ a ha)) (hJ.1 (inJ b hb)) ab first last finish
    (early a ha) ?_ ?_
  · intro i lo up
    refine ⟨?_,out a ha i (by omega) (by omega)⟩
    intro e
    have := (contact (k-2) i (by omega) (by omega) (by omega)).mp e
    omega
  · intro i up neq
    by_cases low : i < 2
    · exact early b hb i low
    refine ⟨?_,out b hb i (by omega) up⟩
    intro e
    by_cases eq : i = 2
    · rw [eq] at e
      exact ne (t.thin (miss 2 (by omega) (by omega)).2 (near a ha) first.symm
        (near b hb) e.symm)
    have := (contact 1 i (by omega) (by omega) up).mp e
    omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

variable {x y : α} {S U : Finset α}

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/437799
-- Credit: @flash631
lemma branch_count (t : Setting G A I k) (p : Partition G A x S U)
    [DecidableRel G.Adj] {y : α} (ys : y ∈ S) {C D : Finset α} (cu : C ⊆ U)
    (cc : ∀ a ∈ C, ∀ b ∈ U, G.Adj a b → b ∈ C)
    (dc : D ⊆ C) (yd : ∀ v ∈ D, G.Adj y v) :
    (∑ v ∈ D, (I v).card) ≤ C.card ∧
    ∀ v ∈ C \ D, (I v).card ≤ (I v ∩ ((C \ D) ∪ D)).card + 1 := by
  have sub := (outside p t cu cc).1
  have xy := ((p.near y).1 ys).2
  have yu : y ∉ C := fun my => ((p.far _).1 (cu my)).2.1 xy
  have adj (u) (hu : u ∈ S) := ((p.near _).1 hu).2
  have uniq {v a : α} (mv : v ∈ D) (ma : a ∈ S) (va : G.Adj v a) : a = y :=
    t.thin ((p.far _).1 (cu (dc mv))).2.2 (adj a ma) va xy (yd v mv).symm
  constructor
  · have cross := incoming G I t.thin t.choices yd
      (show y ∉ C \ D from fun h => yu (mem_sdiff.mp h).1)
    have tot : (∑ v ∈ D, (I v).card) ≤ ∑ v ∈ D, (1 + (I v ∩ (C \ D)).card) := by
      apply sum_le_sum
      intro v mv
      have one := localOne G I t.thin t.choices (yd v mv) (T := D ∪ S) (by
        intro a ma e
        rcases mem_union.mp ma with m | m
        · exact Or.inr (yd a m)
        · exact Or.inl (uniq mv m e))
      have cover : I v ⊆ (D ∪ S) ∪ (C \ D) := by
        intro a ma
        rcases mem_union.mp (sub v (dc mv) ma) with aC | aS
        · by_cases m : a ∈ D
          · exact mem_union_left _ (mem_union_left _ m)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨aC,m⟩)
        · exact mem_union_left _ (mem_union_right _ aS)
      have z := splitWt I (D ∪ S) (C \ D) v
      rw [inter_eq_left.mpr cover] at z
      exact le_trans z (Nat.add_le_add_right one _)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at tot
    have m := card_sdiff_add_card_eq_card dc
    omega
  · intro v mv
    have uv := (mem_sdiff.mp mv).1
    have one : (I v ∩ S).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ma b mb
      obtain ⟨ia,sa⟩ := mem_inter.mp ma
      obtain ⟨ib,sb⟩ := mem_inter.mp mb
      exact t.thin ((p.far _).1 (cu uv)).2.2 (adj a sa) (t.choices.1 v a ia)
        (adj b sb) (t.choices.1 v b ib)
    have z := splitWt I C S v
    rw [inter_eq_left.mpr (sub v uv)] at z
    rw [sdiff_union_of_subset dc]
    exact le_trans z (Nat.add_le_add_left one _)

lemma next_boundary (t : Setting G A I k) (p : Partition G A x S U)
    (hi : k < (I x).card) {D : Finset α} (ds : D ⊆ U) (ne : D.Nonempty) :
    ∀ T : Finset α, T ⊆ U \ D → T.Nonempty →
      (∀ a ∈ T, ∀ b ∈ U \ D, G.Adj a b → b ∈ T) → ∃ a ∈ D, ∃ b ∈ T, G.Adj a b := by
  intro T ts tn tc
  by_contra no
  have us : U ⊆ T := by
    refine outside_connected t p hi T (ts.trans sdiff_subset) tn ?_
    intro v mv w mw e
    by_cases wd : w ∈ D
    · exact (no ⟨w,wd,v,mv,e.symm⟩).elim
    exact tc v mv w (mem_sdiff.mpr ⟨mw,wd⟩) e
  obtain ⟨v,mv⟩ := ne
  exact (mem_sdiff.mp (ts (us (ds mv)))).2 mv

lemma lost_branch (t : Setting G A I k) (p : Partition G A x S U) [DecidableRel G.Adj]
    (hi : k < (I x).card) (ys : y ∈ S)
    (no : ∀ f, Route G x S U f (k+2) → f 1 ≠ y) :
    (∑ v ∈ U, (I v).card) + (k-1)*(U.filter (G.Adj y)).card ≤ k*U.card := by
  let D := U.filter (G.Adj y)
  have hk := t.five
  have du : D ⊆ U := filter_subset _ _
  have yd (v) (m : v ∈ D) := (mem_filter.mp m).2
  have far : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v := fun v m => ((p.far v).1 m).2
  have near : ∀ v ∈ ({y} : Finset α), G.Adj x v := by
    intro v mv
    rw [mem_singleton.mp mv]
    exact ((p.near _).mp ys).2
  have drop := terminal_drop G (H := fun _ => k-1) (m := 0) far near (mem_singleton_self y)
    du yd (by
      intro f n _ path src fst rest
      have e := mem_singleton.mp fst
      dsimp
      by_contra! h
      have hn : k+2 ≤ n := by omega
      apply no f _ e
      exact ⟨fun i j => path.1 i (j.trans_le hn),fun i j m ij =>
        path.2 i j (m.trans_le hn) ij,src,e.symm ▸ ys,
        fun i lo m => rest i lo (m.trans_le hn)⟩)
  have reach := next_boundary t p hi du (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (near_two t p ys)))
  have det (v) (mv : v ∈ U \ D) : Miss G y v := by
    obtain ⟨m,a⟩ := mem_sdiff.mp mv
    refine ⟨fun e => a (mem_filter.mpr ⟨m,e⟩),?_⟩
    exact fun e => (far _ m).1 (e ▸ ((p.near _).mp ys).2)
  have budget := route_score t y D (U \ D) yd det reach (k-2) (by
    intro f n hn r
    have z := drop.2 f n hn ⟨r.edge,r.skip⟩ r.src r.first r.later
    dsimp at z
    omega)
  obtain ⟨first,loss⟩ := branch_count t p ys (Subset.refl U) (fun _ _ _ m _ => m) du yd
  have bound := sum_le_sum loss
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at bound
  have cardD := card_sdiff_add_card_eq_card du
  have part := sum_sdiff du (f := fun v => (I v).card)
  change (∑ v ∈ U, (I v).card) + (k-1)*D.card ≤ k*U.card
  have alg : U.card + ((k-2) * (U \ D).card + (U \ D).card) + (k-1)*D.card = k*U.card := by
    have a := Nat.mul_le_mul_right (U \ D).card (show 2 ≤ k by omega)
    have b := Nat.mul_le_mul_right D.card (show 1 ≤ k by omega)
    have c := congrArg (k * ·) cardD
    rw [Nat.mul_add] at c
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

variable {x : α} {S U : Finset α}

omit [Fintype α] in
lemma deficit_cost {b : ℕ} {Z : Finset α} (sub : Z ⊆ S)
    (low : ∀ v ∈ Z, (I v).card + b ≤ k) :
    (∑ v ∈ S, (I v).card) + b*Z.card ≤ k*S.card + ∑ v ∈ S, ((I v).card - k) := by
  have ht : ∑ v ∈ S, (if v ∈ Z then b else (0:ℕ)) = b*Z.card := by
    rw [← sum_filter]
    have he : (S.filter (fun v => v ∈ Z)) = Z := by
      ext v
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
    rw [he,sum_const,smul_eq_mul,mul_comm]
  have hs : (∑ _v ∈ S, k) = k*S.card := by simp [mul_comm]
  rw [← ht,← hs,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  split
  · rename_i m
    exact (low v m).trans (Nat.le_add_right _ _)
  · omega

lemma spare_balance (t : Setting G A I k) (p : Partition G A x S U)
    (s : Short G A I k) (hi : k < (I x).card)
    {f : ℕ → α} (q : Route G x S U f (k+2)) :
    k*U.card < (∑ v ∈ U, (I v).card) + ∑ y ∈ S, ((I y).card - k) := by
  have a := q.inside p (Subset.refl U)
  obtain ⟨Z,ch,sz,miss⟩ := spares t a
  have hx : k < (I (f 0)).card := by rwa [q.src]
  have low (z : α) (mz : z ∈ Z) : (I z).card + 1 ≤ k :=
    spare_lower t s a hx (ch.1 mz) (ch.2.1 z mz) (miss z mz)
  rw [q.src] at ch sz
  have sub : Z ⊆ S := fun z mz => (p.near z).mpr ⟨ch.1 mz,ch.2.1 z mz⟩
  have cost := deficit_cost sub low
  obtain ⟨card,total⟩ := p.totals fun v => (I v).card
  have large := t.large
  rw [card,Nat.mul_add,Nat.mul_add,mul_one,total] at large
  omega

lemma few_if_low (t : Setting G A I k) (p : Partition G A x S U)
    (s : Short G A I k)
    {f : ℕ → α} (q : Route G x S U f (k+2))
    (low : ∀ g, Route G x S U g (k+2) → (I (g 1)).card ≤ k) :
    (S.filter (fun v => k < (I v).card)).card ≤ k-1 := by
  classical
  have hk := t.five
  have a := q.inside p (Subset.refl U)
  have e0 : G.Adj x (f 1) := ((p.near _).1 q.first).2
  have net := low _ q
  have block {y : α} (ys : y ∈ S) (hy : k < (I y).card) :
      G.Adj y (f 1) ∨ ∃ i ∈ Icc 3 k, G.Adj y (f i) := by
    by_contra! bad
    obtain ⟨ya,xy⟩ := (p.near _).1 ys
    have ny : y ≠ f 1 := by rintro rfl; omega
    have miss (i : ℕ) (mi : 2 ≤ i) (li : i ≤ k) : Miss G y (f i) := by
      have xf := ((p.far _).1 (q.later i mi (by omega))).2
      refine ⟨?_,fun h => xf.1 (h ▸ xy)⟩
      intro e
      by_cases h : i = 2
      · subst i
        exact ny (t.thin xf.2 xy e.symm e0 (q.edge 1 (by omega)).symm)
      exact bad.2 i (mem_Icc.mpr ⟨by omega,li⟩) e
    by_cases last : G.Adj y (f (k+1))
    · let g := fun i => if i = 0 then x else if i = 1 then y else f (k+3-i)
      have gg (i : ℕ) (hi : 2 ≤ i) : g i = f (k+3-i) := by
        dsimp only [g]
        rw [if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ 1)]
      have rev : Route G x S U g (k+2) := by
        refine ⟨?_,?_,rfl,ys,?_⟩
        · rintro (_|(_|i)) mi
          · exact xy
          · change G.Adj y (g 2)
            rw [gg 2 (by decide),show k+3-2=k+1 by omega]
            exact last
          · have e := (q.edge (k+3-(i+2+1)) (by omega)).symm
            rw [gg _ (by omega),gg _ (by omega)]
            rwa [show k+3-(i+2+1)+1 = k+3-(i+2) by omega] at e
        · intro i j mj dij
          rw [gg j (by omega)]
          rcases i with _|(_|i)
          · exact ((p.far _).1 (q.later (k+3-j) (by omega) (by omega))).2
          · exact miss (k+3-j) (by omega) (by omega)
          · rw [gg _ (by omega)]
            exact (q.skip (k+3-j) (k+3-(i+2)) (by omega) (by omega)).symm
        · intro i mi li
          rw [gg i mi]
          exact q.later _ (by omega) (by omega)
      exact (not_le.mpr hy) (low g rev)
    have ext := a.push ya (show G.Adj y (f 0) by rw [q.src]; exact xy.symm) (by
      intro i mi li
      by_cases e : i = 1
      · rw [e]; exact ⟨bad.1,ny⟩
      by_cases e' : i = k+1
      · rw [e']
        exact ⟨last,fun e => ((p.far _).1 (q.later (k+1) (by omega) (by omega))).2.1 (e ▸ xy)⟩
      exact miss i (by omega) (by omega))
    exact s _ ext hy
  let B := fun i => S.filter (fun v => G.Adj v (f i))
  have sub : S.filter (fun v => k < (I v).card) ⊆ B 1 ∪ (Icc 3 k).biUnion B := by
    intro y my
    obtain ⟨ys,hy⟩ := mem_filter.mp my
    rcases block ys hy with e|⟨i,mi,e⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨ys,e⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mi,mem_filter.mpr ⟨ys,e⟩⟩)
  have near (y : α) (m : y ∈ S) := ((p.near y).mp m).2
  have c1 : (B 1).card ≤ 1 := contact_card t.thin S near e0.ne
  have c : ((Icc 3 k).biUnion B).card ≤ k-2 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ Icc 3 k, 1 := by
        apply sum_le_sum
        intro i m
        obtain ⟨l,h⟩ := mem_Icc.mp m
        exact contact_card t.thin S near (((p.far _).1 (q.later i (by omega) (by omega))).2.2)
      _ = k-2 := by simp [Nat.card_Icc]
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- A high vertex has an arm of order k+2 through another high vertex. -/
lemma high_first (t : Setting G A I k) (p : Partition G A x S U)
    (s : Short G A I k) (hi : k < (I x).card) :
    ∃ f, Route G x S U f (k+2) ∧ k < (I (f 1)).card := by
  classical
  have hk := t.five
  have su := (near_count p t).1
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < S.card by omega)
  have ua := (near_two t p ma).trans (card_le_card (filter_subset _ _))
  obtain ⟨f,q⟩ := piece_arm t p (Subset.refl U) (card_pos.mp (by omega)) (fun _ _ _ m _ => m)
  have bal := spare_balance t p s hi q
  have du := far_deficit t p s hi
  by_contra! low
  let H := S.filter (fun v => k < (I v).card)
  have few : H.card ≤ k-1 := few_if_low t p s q low
  have total : (∑ v ∈ S, ((I v).card-k)) = ∑ v ∈ H, ((I v).card-k) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v mv n
    have h : (I v).card ≤ k := not_lt.mp (fun e => n (mem_filter.mpr ⟨mv,e⟩))
    omega
  rw [total] at bal
  have hn : H.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at bal
    omega
  obtain ⟨y,my,top⟩ := H.exists_max_image (fun v => (I v).card-k) hn
  obtain ⟨ys,hy⟩ := mem_filter.mp my
  have ysize := (near_count p t).2.2 y ys
  have branch := lost_branch t p hi ys (by
    intro g r h
    have := low g r
    rw [h] at this
    omega)
  have cap : (∑ v ∈ H, ((I v).card-k)) ≤ (k-1)*(U.filter (G.Adj y)).card := by
    calc
      _ ≤ ∑ _v ∈ H, ((I y).card-k) := sum_le_sum top
      _ = H.card*((I y).card-k) := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul few (by omega)
  omega

end

-- 4. Bound the scores of neighbors missing the rest of this path.

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open Labelled

structure SpareSingle (G : SimpleGraph α) (A : Finset α) (z w : α) (f : ℕ → α) (k j : ℕ) :
    Prop where
  mem : w ∈ A
  near : G.Adj z w
  edge : G.Adj w (f j)
  off : ∀ i, i < k+2 → i ≠ j → Miss G w (f i)

section
variable {f : ℕ → α} {z w u : α}

omit [Fintype α] [DecidableEq α] in
/-- A sole contact at f 3 yields the path f 1, f 0, z, w, f 3, …, f (k+1). -/
lemma spare_singleton_three (s : Short G A I k) (hk : 5 ≤ k)
    (p : ChainIn G A f (k+2)) (hy : k < (I (f 1)).card)
    (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (h : SpareSingle G A z w f k 3) : False := by
  have tailPath : ChainIn G A (fun i => f (3+i)) (k-1) :=
    ⟨fun i _hi => p.mem _ (by omega),fun i _hi => p.edge (3+i) (by omega),
      fun i j _hj _sep => p.skip _ _ (by omega) (by omega)⟩
  have c := addFront tailPath h.mem h.edge
    (fun i _lo _up => h.off (3+i) (by omega) (by omega))
  have d := addFront c mz h.near (by
    rintro (_|i) lo up
    · omega
    · exact miss (3+i) (by omega) (by omega))
  have e := addFront d (p.mem 0 (by omega)) ez (by
    rintro (_|_|i) lo up
    · omega
    · exact (h.off 0 (by omega) (by omega)).symm
    · exact p.skip 0 (3+i) (by omega) (by omega))
  have q := addFront e (p.mem 1 (by omega)) (p.edge 0 (by omega)).symm (by
    rintro (_|_|_|i) lo up
    · omega
    · exact (miss 1 (by omega) (by omega)).symm
    · exact (h.off 1 (by omega) (by omega)).symm
    · exact p.skip 1 (3+i) (by omega) (by omega))
  have := s.len q hy
  omega

omit [Fintype α] [DecidableEq α] in
/-- Replace f (j+1) by w,u if adjacent, or by w,z,u otherwise.
In the second case start at f 1 to avoid the edge from f 0 to z. -/
lemma spare_singleton_gap (s : Short G A I k)
    (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card) (hy : k < (I (f 1)).card)
    (mz : z ∈ A) (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    {j : ℕ} (lo : 4 ≤ j) (up : j+2 ≤ k)
    (hw : SpareSingle G A z w f k j) (hu : SpareSingle G A z u f k (j+2)) : False := by
  have tailPath : ChainIn G A (fun i => f (j+2+i)) (k-j) :=
    ⟨fun i _h => p.mem _ (by omega),fun i _h => p.edge (j+2+i) (by omega),
      fun i l _hl _sep => p.skip _ _ (by omega) (by omega)⟩
  have c := addFront tailPath hu.mem hu.edge
    (fun i _l _h => hu.off (j+2+i) (by omega) (by omega))
  by_cases e : G.Adj w u
  · have d := addFront c hw.mem e (by
      rintro (_|i) il ih
      · omega
      · exact hw.off (j+2+i) (by omega) (by omega))
    have q := joinPieces (p.take (m := j+1) (by omega)) d (by
      intro i h
      obtain rfl : i = j := by omega
      exact hw.edge.symm) (by
      rintro i (_|_|l) ih lh sep
      · exact (hw.off i (by omega) (by omega)).symm
      · exact (hu.off i (by omega) (by omega)).symm
      · exact p.skip i (j+2+l) (by omega) (by omega))
    have := s.len q (by rw [splice,if_pos (by omega)]; exact hi)
    omega
  have ne : w ≠ u := by
    intro eq
    exact (hw.off (j+2) (by omega) (by omega)).1 (eq.symm ▸ hu.edge)
  have d := addFront c mz hu.near (by
    rintro (_|i) il ih
    · omega
    · exact miss (j+2+i) (by omega) (by omega))
  have right := addFront d hw.mem hw.near.symm (by
    rintro (_|_|i) il ih
    · omega
    · exact ⟨e,ne⟩
    · exact hw.off (j+2+i) (by omega) (by omega))
  have left : ChainIn G A (fun i => f (1+i)) j :=
    ⟨fun i _h => p.mem _ (by omega),fun i _h => p.edge (1+i) (by omega),
      fun i l _hl _sep => p.skip _ _ (by omega) (by omega)⟩
  have q := joinPieces left right (by
    intro i h
    rw [show 1+i = j by omega]
    exact hw.edge.symm) (by
    rintro i (_|_|_|l) ih lh sep
    · exact (hw.off (1+i) (by omega) (by omega)).symm
    · exact (miss (1+i) (by omega) (by omega)).symm
    · exact (hu.off (1+i) (by omega) (by omega)).symm
    · exact p.skip (1+i) (j+2+l) (by omega) (by omega))
  have := s.len q (by rw [splice,if_pos (by omega)]; exact hy)
  omega

end

omit [Fintype α] [DecidableEq α] in
/-- Pair equal parities within each block of four positions, starting with 4 and 6. -/
lemma spare_singleton_bound (hk : 5 ≤ k) (S : Finset α) (i : α → ℕ)
    (inj : Set.InjOn i (S : Set α)) (bounds : ∀ w ∈ S, 4 ≤ i w ∧ i w ≤ k)
    (gap : ∀ w ∈ S, ∀ u ∈ S, i w + 2 ≠ i u) :
    S.card + 1 + 2 * ((k+1)/4) ≤ k := by
  let code (w : α) := 2 * (i w / 4) + i w % 2 - 2
  have distinct : Set.InjOn code (S : Set α) := by
    intro w hw u hu eq
    obtain ⟨lw,_⟩ := bounds w hw
    obtain ⟨lu,_⟩ := bounds u hu
    have a := gap w hw u hu
    have b := gap u hu w hw
    apply inj hw hu
    unfold code at eq
    have block : i w / 4 = i u / 4 := by omega
    have parity : i w % 2 = i u % 2 := by omega
    omega
  have sub : S.image code ⊆ range (k - 1 - 2 * ((k+1)/4)) := by
    intro n hn
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hn
    obtain ⟨lo,up⟩ := bounds w hw
    apply mem_range.mpr
    unfold code
    omega
  have h := card_le_card sub
  rw [card_image_of_injOn distinct, card_range] at h
  omega

lemma spare_card (t : Setting G A I k) (s : Short G A I k)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card)
    (hy : k < (I (f 1)).card)
    {z : α} (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (D : Finset α) (dprop : ∀ w ∈ D, w ∈ A ∧ G.Adj z w ∧ Miss G w (f 0)) :
    D.card + 1 + (k+1)/4 ≤ k := by
  classical
  have hk := t.five
  let C (w : α) := (Icc 2 (k+1)).filter (fun j => G.Adj w (f j))
  have contact (w : α) (i : ℕ) : i ∈ C w ↔ 2 ≤ i ∧ i < k+2 ∧ G.Adj w (f i) := by
    simp only [C,mem_filter,mem_Icc,and_assoc,Nat.lt_succ_iff]
  have uniq (w) (hw : w ∈ D) (u) (hu : u ∈ D) (i) (a : i ∈ C w) (b : i ∈ C u) :
      w = u := by
    obtain ⟨lo,up,e⟩ := (contact w i).mp a
    exact t.thin (miss i (by omega) up).2 (dprop w hw).2.1 e.symm
      (dprop u hu).2.1 ((contact u i).mp b).2.2.symm
  have total : (∑ w ∈ D, (C w).card) ≤ k := by
    have dis : Set.PairwiseDisjoint (D : Set α) C := by
      intro w hw u hu ne
      exact disjoint_left.mpr fun i a b => ne (uniq w hw u hu i a b)
    have sub : D.biUnion C ⊆ Icc 2 (k+1) := by
      intro i hi'
      obtain ⟨w,_,a⟩ := mem_biUnion.mp hi'
      exact (mem_filter.mp a).1
    have h := card_le_card sub
    rw [card_biUnion dis,Nat.card_Icc] at h
    omega
  let S := D.filter (fun w => (C w).card = 1)
  have count : 2 * D.card ≤ k + S.card := by
    have low (w) (hw : w ∈ D) :
        2 ≤ (C w).card + (if (C w).card = 1 then 1 else 0) := by
      obtain ⟨mw,ew,wx⟩ := dprop w hw
      obtain ⟨i,h⟩ := spare_choice_hits t p mz ez miss mw ew wx
      have pos := card_pos.mpr (show (C w).Nonempty from ⟨i,(contact w i).mpr h⟩)
      split <;> omega
    have h := sum_le_sum low
    rw [sum_add_distrib, ← card_filter, sum_const,smul_eq_mul,Nat.mul_comm] at h
    exact h.trans (Nat.add_le_add_right total S.card)
  have inD (w) (hw : w ∈ S) : w ∈ D := (mem_filter.mp hw).1
  have single (w) (hw : w ∈ S) : ∃ i, C w = {i} :=
    card_eq_one.mp (mem_filter.mp hw).2
  let idx (w : α) := if h : w ∈ S then Classical.choose (single w h) else 0
  have eq (w) (hw : w ∈ S) : C w = {idx w} := by
    simpa only [idx,dif_pos hw] using Classical.choose_spec (single w hw)
  have atIdx (w) (hw : w ∈ S) : idx w ∈ C w := by
    rw [eq w hw]
    exact mem_singleton_self _
  have info (w) (hw : w ∈ S) : SpareSingle G A z w f k (idx w) := by
    obtain ⟨mw,ew,wx⟩ := dprop w (inD w hw)
    obtain ⟨wy,out⟩ := spare_choice_misses t.thin p ez miss ew wx
    refine ⟨mw,ew,((contact w _).mp (atIdx w hw)).2.2,?_⟩
    intro i up ne
    by_cases zero : i = 0
    · rw [zero]; exact wx
    by_cases one : i = 1
    · rw [one]; exact wy
    refine ⟨?_,out i (by omega) up⟩
    intro edge
    have h := (contact w i).mpr ⟨by omega,up,edge⟩
    rw [eq w hw] at h
    exact ne (mem_singleton.mp h)
  have bounds (w) (hw : w ∈ S) : 4 ≤ idx w ∧ idx w ≤ k := by
    obtain ⟨lo,up,_⟩ := (contact w _).mp (atIdx w hw)
    have h := info w hw
    have ends : ¬ (idx w = 2 ∨ idx w = k+1) := by
      intro endpt
      obtain ⟨i,_,ih,ne,e⟩ := spare_choice_not_end t s p hi mz ez miss h.mem h.near
        (dprop w (inD w hw)).2.2 (idx w) endpt
      exact (h.off i ih ne).1 e
    have three : idx w ≠ 3 := by
      intro e
      rw [e] at h
      exact spare_singleton_three s hk p hy mz ez miss h
    omega
  have inj : Set.InjOn idx (S : Set α) := by
    intro w hw u hu e
    apply uniq w (inD w hw) u (inD u hu) (idx w) (atIdx w hw)
    rw [e]
    exact atIdx u hu
  have gap (w) (hw : w ∈ S) (u) (hu : u ∈ S) : idx w + 2 ≠ idx u := by
    intro e
    have h := info u hu
    have upper := (bounds u hu).2
    rw [← e] at h upper
    exact spare_singleton_gap s p hi hy mz miss (bounds w hw).1 upper (info w hw) h
  have := spare_singleton_bound hk S idx inj bounds gap
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open Labelled

section
variable {f : ℕ → α} {z w : α}

/-- If the last contact is at f 3, start at f 1 and omit f 2. -/
lemma late_spare_choice (t : Setting G A I k) (s : Short G A I k)
    (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card) (hy : k < (I (f 1)).card)
    (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (mw : w ∈ A) (ew : G.Adj z w) (wx : Miss G w (f 0)) :
    ∃ i, 4 ≤ i ∧ i < k+2 ∧ G.Adj w (f i) := by
  have hk := t.five
  by_contra none
  obtain ⟨i,lo,up,ne,e⟩ := spare_choice_not_end t s p hi mz ez miss mw ew wx 2 (.inl rfl)
  have eq : i = 3 := by
    by_contra diff
    exact none ⟨i,by omega,up,e⟩
  subst i
  obtain ⟨wy,out⟩ := spare_choice_misses t.thin p ez miss ew wx
  have tailPath : ChainIn G A (fun j => f (3+j)) (k-1) :=
    ⟨fun j _h => p.mem _ (by omega),fun j _h => p.edge (3+j) (by omega),
      fun j l _h _sep => p.skip _ _ (by omega) (by omega)⟩
  have c := addFront tailPath mw e (by
    intro j jl jh
    exact ⟨fun a => none ⟨3+j,by omega,by omega,a⟩,out (3+j) (by omega) (by omega)⟩)
  have d := addFront c mz ew (by
    rintro (_|j) jl jh
    · omega
    · exact miss (3+j) (by omega) (by omega))
  have left := addFront d (p.mem 0 (by omega)) ez (by
    rintro (_|_|j) jl jh
    · omega
    · exact wx.symm
    · exact p.skip 0 (3+j) (by omega) (by omega))
  have q := addFront left (p.mem 1 (by omega)) (p.edge 0 (by omega)).symm (by
    rintro (_|_|_|j) jl jh
    · omega
    · exact (miss 1 (by omega) (by omega)).symm
    · exact wy.symm
    · exact p.skip 1 (3+j) (by omega) (by omega))
  have := s.len q hy
  omega

omit [Fintype α] [DecidableEq α] in
/-- Omit f (r+1), enter the reversed tail through a, and finish at b.
Both choices may touch the omitted position. -/
lemma spare_return (s : Short G A I k) (p : ChainIn G A f (k+2))
    (hi : k < (I (f 0)).card) {r : ℕ} (up : r+2 ≤ k+1)
    {a b : α} (ma : a ∈ A) (mb : b ∈ A) (ab : Miss G a b)
    (first : G.Adj a (f r)) (last : G.Adj a (f (k+1))) (finish : G.Adj b (f (r+2)))
    (early : ∀ i, i < r → Miss G a (f i))
    (middle : ∀ i, r+2 ≤ i → i < k+1 → Miss G a (f i))
    (off : ∀ i, i < k+2 → i ≠ r+1 → i ≠ r+2 → Miss G b (f i)) : False := by
  have rev : ChainIn G A (fun i => f (k+1-i)) (k-r) :=
    p.reverse.take (m := k-r) (by omega)
  have one : ChainIn G A (fun _ => b) 1 :=
    ⟨fun _ _ => mb, by intros; omega, by intros; omega⟩
  have tailPath := joinPieces rev one (by
    intro i h
    rw [show k+1-i = r+2 by omega]
    exact finish.symm) (by
    intro i j ih jh sep
    exact (off (k+1-i) (by omega) (by omega) (by omega)).symm)
  have right := addFront tailPath ma (by
    rw [splice,if_pos (by omega)]
    exact last) (by
    intro i lo ih
    unfold splice
    split
    · exact middle (k+1-i) (by omega) (by omega)
    · exact ab)
  have q := joinPieces (p.take (m := r+1) (by omega)) right (by
    intro i h
    have eq : i = r := by omega
    rw [eq]
    exact first.symm) (by
    rintro i (_|j) ih jh sep
    · exact (early i (by omega)).symm
    · change Miss G (f i) (splice (fun l => f (k+1-l)) (k-r) (fun _ => b) j)
      unfold splice
      split
      · exact p.skip i (k+1-j) (by omega) (by omega)
      · exact (off i (by omega) (by omega) (by omega)).symm)
  have := s.len q (by rw [splice,if_pos (by omega)]; exact hi)
  omega

end

/-- Each position after f 3 has a unique choice, and these choices are independent. -/
lemma spare_late_labels (t : Setting G A I k) (s : Short G A I k)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card)
    (hy : k < (I (f 1)).card)
    {z : α} (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i)) (hz : k-1 ≤ (I z).card) :
    ∃ q : ℕ → α, (∀ j, 4 ≤ j → j < k+2 →
        q j ∈ A ∧ G.Adj z (q j) ∧ Miss G (q j) (f 0) ∧ G.Adj (q j) (f j) ∧
        ∀ i, 4 ≤ i → i < k+2 → G.Adj (q j) (f i) → i = j) ∧
      ∀ j l, 4 ≤ j → j < k+2 → 4 ≤ l → l < k+2 → j ≠ l → Miss G (q j) (q l) := by
  have hk := t.five
  have one : Choice G A z {f 0} := by
    refine ⟨singleton_subset_iff.mpr (p.mem 0 (by omega)),?_,?_⟩
    · intro w hw
      rw [mem_singleton.mp hw]
      exact ez.symm
    · intro a ha b hb ne
      exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  obtain ⟨J,hJ,sub,size⟩ := extend_choice G t.thin A z _ one _ (t.local_choice z)
  have xJ := sub (mem_singleton_self _)
  let W := J.erase (f 0)
  have bound : k-2 ≤ W.card := by
    have : W.card + 1 = J.card := card_erase_add_one xJ
    omega
  have inJ (w) (hw : w ∈ W) : w ∈ J := (mem_erase.mp hw).2
  have near (w) (hw : w ∈ W) := hJ.2.1 w (inJ w hw)
  have root (w) (hw : w ∈ W) : Miss G w (f 0) := by
    have ne := (mem_erase.mp hw).1
    exact ⟨hJ.2.2 (inJ w hw) xJ ne,ne⟩
  have cover (w) (hw : w ∈ W) : ∃ i, i < k-2 ∧ G.Adj w (f (4+i)) := by
    obtain ⟨i,lo,up,e⟩ := late_spare_choice t s p hi hy mz ez miss
      (hJ.1 (inJ w hw)) (near w hw) (root w hw)
    refine ⟨i-4,by omega,?_⟩
    rwa [show 4+(i-4) = i by omega]
  obtain ⟨_,l,hl,hit,_⟩ := exact_labels G t.thin z (fun i => f (4+i)) (k-2)
    W bound near (fun i _h => (miss (4+i) (by omega) (by omega)).2) cover
  let q (j : ℕ) := l (j-4)
  have mem (j) (_jh : j < k+2) : q j ∈ W := hl (j-4) (by omega)
  have contact (j i) (jl : 4 ≤ j) (jh : j < k+2) (il : 4 ≤ i) (ih : i < k+2) :
      G.Adj (q j) (f i) ↔ i = j := by
    have h := hit (j-4) (i-4) (by omega) (by omega)
    rw [show 4+(i-4) = i by omega] at h
    exact h.trans (by omega)
  refine ⟨q,?_,?_⟩
  · intro j jl jh
    have m := mem j jh
    exact ⟨hJ.1 (inJ _ m),near _ m,root _ m,(contact j j jl jh jl jh).2 rfl,
      fun i il ih => (contact j i jl jh il ih).1⟩
  · intro j r jl jh rl rh ne
    have diff : q j ≠ q r := by
      intro eq
      apply ne
      apply (contact r j rl rh jl jh).1
      rw [← eq]
      exact (contact j j jl jh jl jh).2 rfl
    exact ⟨hJ.2.2 (inJ _ (mem j jh)) (inJ _ (mem r rh)) diff,diff⟩

lemma short_spare (t : Setting G A I k) (s : Short G A I k)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card)
    (hy : k < (I (f 1)).card)
    {z : α} (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i)) (hz : k-1 ≤ (I z).card) :
    k = 5 ∧ ∃ w ∈ A, G.Adj z w ∧ Miss G w (f 0) ∧ G.Adj w (f 2) ∧ G.Adj w (f 5) := by
  have hk := t.five
  obtain ⟨q,info,apart⟩ := spare_late_labels t s p hi hy mz ez miss hz
  have outside (j) (jl : 4 ≤ j) (jh : j < k+2) (i) (ih : i < k+2) : q j ≠ f i := by
    obtain ⟨_,e,wx,_⟩ := info j jl jh
    by_cases eq : i = 0
    · rw [eq]; exact wx.2
    exact (spare_choice_misses t.thin p ez miss e wx).2 i (by omega) ih
  have pos (j) (jl : 4 ≤ j) (jh : j < k+2) (i) (ih : i < k+2)
      (edge : G.Adj (q j) (f i)) : i = 2 ∨ i = 3 ∨ i = j := by
    obtain ⟨_,e,wx,_,only⟩ := info j jl jh
    by_cases il : 4 ≤ i
    · exact .inr (.inr (only i il ih edge))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | eq
    · exact (wx.1 edge).elim
    · exact ((spare_choice_misses t.thin p ez miss e wx).1.1 edge).elim
    · omega
  have unique {j l i : ℕ} (jl : 4 ≤ j) (jh : j < k+2) (ll : 4 ≤ l) (lh : l < k+2)
      (il : 1 ≤ i) (ih : i < k+2) (ej : G.Adj (q j) (f i)) (el : G.Adj (q l) (f i)) :
      j = l := by
    by_contra ne
    exact (apart j l jl jh ll lh ne).2 (t.thin (miss i il ih).2
      (info j jl jh).2.1 ej.symm (info l ll lh).2.1 el.symm)
  obtain ⟨ma,za,ax,al,onlyA⟩ := info (k+1) (by omega) (by omega)
  obtain ⟨mb,_,_,b4,_⟩ := info 4 (by omega) (by omega)
  obtain ⟨mc,zc,cx,c5,_⟩ := info 5 (by omega) (by omega)
  have mid (i) (il : 4 ≤ i) (ih : i < k+1) : Miss G (q (k+1)) (f i) :=
    ⟨fun e => ih.ne (onlyA i il (by omega) e), outside _ (by omega) (by omega) i (by omega)⟩
  -- A contact with f 2 permits a return to f 4, omitting f 3.
  have no2 : ¬ G.Adj (q (k+1)) (f 2) := by
    intro e
    refine spare_return s p hi (r := 2) (by omega) ma mb
      (apart _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) e al b4 ?_ mid ?_
    · intro i ih
      refine ⟨?_,outside (k+1) (by omega) (by omega) i (by omega)⟩
      intro a
      have := pos _ (by omega) (by omega) i (by omega) a
      omega
    · intro i ih ne3 ne4
      refine ⟨?_,outside 4 (by omega) (by omega) i ih⟩
      intro a
      have := pos _ (by omega) (by omega) i ih a
      have eq : i = 2 := by omega
      subst i
      have bad := unique (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e a
      omega
  have yes3 : G.Adj (q (k+1)) (f 3) := by
    obtain ⟨i,lo,up,ne,e⟩ :=
      spare_choice_not_end t s p hi mz ez miss ma za ax (k+1) (.inr rfl)
    have h := pos _ (by omega) (by omega) i up e
    have diff : i ≠ 2 := fun eq => no2 (eq ▸ e)
    rwa [show i = 3 by omega] at e
  -- The return to f 5 forces its choice to block the retained position f 2.
  have yes2 : G.Adj (q 5) (f 2) := by
    by_contra no
    refine spare_return s p hi (r := 3) (by omega) ma mc
      (apart _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) yes3 al c5 ?_
      (fun i il ih => mid i (by omega) ih) ?_
    · intro i ih
      refine ⟨?_,outside (k+1) (by omega) (by omega) i (by omega)⟩
      intro a
      have := pos _ (by omega) (by omega) i (by omega) a
      exact no2 ((show i = 2 by omega) ▸ a)
    · intro i ih _ne4 ne5
      refine ⟨?_,outside 5 (by omega) (by omega) i ih⟩
      intro a
      have := pos _ (by omega) (by omega) i ih a
      have diff : i ≠ 2 := fun eq => no (eq ▸ a)
      have eq : i = 3 := by omega
      subst i
      have bad := unique (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) yes3 a
      omega
  refine ⟨?_,q 5,mc,zc,cx,yes2,c5⟩
  by_contra ne
  have single (j) (jl : 4 ≤ j) (jh : j ≤ k) (nj : j ≠ 5) : SpareSingle G A z (q j) f k j := by
    obtain ⟨m,e,_,hit,_⟩ := info j jl (by omega)
    refine ⟨m,e,hit,?_⟩
    intro i ih ni
    refine ⟨?_,outside j jl (by omega) i ih⟩
    intro a
    rcases pos j jl (by omega) i ih a with rfl | rfl | eq
    · exact nj (unique jl (by omega) (by omega) (by omega) (by omega) (by omega) a yes2)
    · have bad := unique jl (by omega) (by omega) (by omega) (by omega) (by omega) a yes3
      omega
    · exact ni eq
  exact spare_singleton_gap s p hi hy mz miss (j := 4) (by omega) (by omega)
    (single 4 (by omega) (by omega) (by omega)) (single 6 (by omega) (by omega) (by omega))

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma both_deficits (t : Setting G A I k) {x : α} {S U : Finset α}
    (p : Partition G A x S U) (s : Short G A I k) (hi : k < (I x).card)
    {f : ℕ → α} (q : Route G x S U f (k+2)) (hy : k < (I (f 1)).card) :
    ∃ Z : Finset α, Z ⊆ S ∧
      (∀ z ∈ Z, (I z).card + (k+1)/4 ≤ k) ∧
      (I x).card ≤ k+Z.card ∧ S.card ≤ k+1+Z.card ∧
      (S.filter (fun v => k < (I v).card)).card ≤ k+1 ∧
      (6 ≤ k → ∀ z ∈ Z, (I z).card + 2 ≤ k) := by
  classical
  have hk := t.five
  have path := q.inside p (Subset.refl U)
  have root_high : k < (I (f 0)).card := by simpa only [q.src] using hi
  let Z := S.filter (fun z => ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
  have z_mem (z : α) : z ∈ Z ↔ z ∈ S ∧ ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i) := by
    simp only [Z, mem_filter]
  have z_sub : Z ⊆ S := fun z hz => ((z_mem z).mp hz).1
  have root_choices : (I x).card ≤ k+Z.card := by
    obtain ⟨T, choices, size, miss⟩ := spares t path
    rw [q.src] at choices size
    have subT : T ⊆ Z := by
      intro z hz
      exact (z_mem z).mpr ⟨(p.near z).mpr ⟨choices.1 hz, choices.2.1 z hz⟩, miss z hz⟩
    exact size.trans (Nat.add_le_add_left (card_le_card subT) k)
  have score (z : α) (hz : z ∈ Z) : (I z).card + (k+1)/4 ≤ k := by
    obtain ⟨hzS, miss⟩ := (z_mem z).mp hz
    obtain ⟨hzA, hxz⟩ := (p.near z).mp hzS
    have near := (near_count p t).2.2 z hzS
    have spare := spare_card t s path root_high hy hzA (by simpa only [q.src] using hxz)
      miss (U.filter (G.Adj z)) (by
        intro v hv
        obtain ⟨hvU, hzv⟩ := mem_filter.mp hv
        obtain ⟨hvA, hxv⟩ := (p.far v).mp hvU
        exact ⟨hvA, hzv, by simpa only [q.src] using hxv.symm⟩)
    omega
  let B (i : ℕ) := S.filter (fun z => G.Adj z (f (i+1)))
  let C := (range (k+1)).biUnion B
  have small : C.card ≤ k+1 := by
    refine card_biUnion_le.trans ?_
    have per_position (i : ℕ) (hiR : i ∈ range (k+1)) : (B i).card ≤ 1 := by
      have hi_lt := mem_range.mp hiR
      have distinct : x ≠ f (i+1) := by
        by_cases hi0 : i = 0
        · subst i
          exact ((p.near _).mp q.first).2.ne
        · simpa only [q.src] using (q.skip 0 (i+1) (by omega) (by omega)).2
      exact contact_card t.thin S (fun z hz => ((p.near z).mp hz).2) distinct
    simpa using sum_le_sum per_position
  have hits : S \ Z ⊆ C := by
    intro z hz
    obtain ⟨hzS, hzZ⟩ := mem_sdiff.mp hz
    by_contra hzC
    apply hzZ
    refine (z_mem z).mpr ⟨hzS, ?_⟩
    intro i hil hiu
    refine ⟨?_, ?_⟩
    · intro h
      apply hzC
      refine mem_biUnion.mpr ⟨i-1, mem_range.mpr (by omega), mem_filter.mpr ⟨hzS, ?_⟩⟩
      rwa [show i-1+1 = i by omega]
    · intro h
      by_cases hi1 : i = 1
      · subst i
        subst z
        exact hzC (mem_biUnion.mpr ⟨1, mem_range.mpr (by omega),
          mem_filter.mpr ⟨q.first, q.edge 1 (by omega)⟩⟩)
      · have hx := ((p.near z).mp hzS).2
        rw [h, ← q.src] at hx
        exact (q.skip 0 i hiu (by omega)).1 hx
  have rest : (S \ Z).card ≤ k+1 := (card_le_card hits).trans small
  refine ⟨Z, z_sub, score, root_choices, ?_, ?_, ?_⟩
  · have pieces := card_sdiff_add_card_eq_card z_sub
    omega
  · refine (card_le_card ?_).trans rest
    intro z hz
    obtain ⟨hzS, high⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzS, ?_⟩
    intro hzZ
    have low := score z hzZ
    omega
  · intro six z mz
    obtain ⟨hzS, miss⟩ := (z_mem z).mp mz
    obtain ⟨hzA, hxz⟩ := (p.near z).mp hzS
    by_contra! bad
    have eq := (short_spare t s path root_high hy hzA (by simpa only [q.src] using hxz)
      miss (by omega)).1
    omega

end

-- 5. Sum the deficits of the components beyond the first neighborhood.

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

-- A triangle at i lets v retain a maximum choice entirely inside U.
private lemma inner_restore (t : Setting G A I k) {x i v w : α} {S U : Finset α}
    (p : Partition G A x S U) (hi : i ∈ S) (hv : v ∈ U) (hw : w ∈ U)
    (hiv : G.Adj i v) (hiw : G.Adj i w) (hvw : G.Adj v w) :
    AtLeast G U v (I v).card := by
  have one : Choice G A v {w} := by
    refine ⟨singleton_subset_iff.mpr ((p.far _).mp hw).1, ?_, ?_⟩
    · intro a ha
      rw [mem_singleton.mp ha]
      exact hvw
    · intro a ha b hb ne
      exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  obtain ⟨J,hJ,inc,hsize⟩ := extend_choice G t.thin A v {w} one _ (t.local_choice v)
  refine ⟨J, ⟨?_,hJ.2.1,hJ.2.2⟩,hsize⟩
  intro a ha
  have hxv := ((p.far _).mp hv).2
  have hva := hJ.2.1 a ha
  rcases p.parts a (hJ.1 ha) with hax | haS | haU
  · rw [hax] at hva
    exact (hxv.1 hva.symm).elim
  · have eq : a = i := t.thin hxv.2 ((p.near _).mp haS).2 hva
      ((p.near _).mp hi).2 hiv.symm
    subst a
    exact (hJ.2.2 ha (inc (mem_singleton_self w)) hiw.ne hiw).elim
  · exact haU

-- The vertices that lose a choice at i, together with x, form a choice at i.
private lemma inner_capacity (t : Setting G A I k) {x i : α} {S U D : Finset α}
    (p : Partition G A x S U) (hi : i ∈ S) (sub : D ⊆ U)
    (bad : ∀ v ∈ D, ¬ AtLeast G U v (I v).card) [DecidableRel G.Adj] :
    (D.filter (G.Adj i)).card + 1 ≤ (I i).card := by
  let B := D.filter (G.Adj i)
  have far (v : α) (hv : v ∈ B) := (p.far v).mp (sub (mem_filter.mp hv).1)
  have hx : x ∉ B := fun h => (far x h).2.2 rfl
  change B.card + 1 ≤ _
  rw [← card_insert_of_notMem hx]
  apply t.maximum i ((p.near i).mp hi).1
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact p.root
    · exact (far v hv).1
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ((p.near _).mp hi).2.symm
    · exact (mem_filter.mp hv).2
  · intro v hv w hw _ hvw
    rcases mem_insert.mp hv with hvx | hv
    · subst v
      rcases mem_insert.mp hw with hwx | hw
      · exact hvw.ne hwx.symm
      · exact (far w hw).2.1 hvw
    rcases mem_insert.mp hw with hwx | hw
    · subst w
      exact (far v hv).2.1 hvw.symm
    obtain ⟨vd,iv⟩ := mem_filter.mp hv
    obtain ⟨wd,iw⟩ := mem_filter.mp hw
    exact bad v vd (inner_restore t p hi (sub vd) (sub wd) iv iw hvw)

lemma inner_choices (t : Setting G A I k) {x : α} {S U : Finset α}
    (p : Partition G A x S U) :
    ∃ (W : Finset α) (J : α → Finset α), W ⊆ U ∧
      ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) ∧
      (∀ v ∈ U, J v ⊆ U ∧ (I v).card ≤ (J v).card + (if v ∈ W then 0 else 1)) ∧
      (∀ v ∈ U, v ∉ W → ∃ i ∈ S, G.Adj i v) ∧
      S.card + U.card ≤ (∑ i ∈ S, (I i).card) + W.card := by
  classical
  let W := U.filter (fun v => AtLeast G U v (I v).card)
  have sub : W ⊆ U := filter_subset _ _
  have bad (v : α) (hv : v ∈ U) (hn : v ∉ W) : ¬ AtLeast G U v (I v).card :=
    fun h => hn (mem_filter.mpr ⟨hv,h⟩)
  have lost (v : α) (hv : v ∈ U) (a : α) (ha : a ∈ I v \ U) : a ∈ S := by
    obtain ⟨haI,haU⟩ := mem_sdiff.mp ha
    rcases p.parts a (t.inside v haI) with hax | haS | haU'
    · subst a
      exact (((p.far _).mp hv).2.1 (t.choices.1 v x haI).symm).elim
    · exact haS
    · exact (haU haU').elim
  have touch (v : α) (hv : v ∈ U) (hn : v ∉ W) : ∃ i ∈ S, G.Adj i v := by
    by_contra h
    apply bad v hv hn
    refine ⟨I v, ⟨?_,t.choices.1 v,t.choices.2 v⟩,le_rfl⟩
    intro a ha
    by_contra haU
    exact h ⟨a, lost v hv a (mem_sdiff.mpr ⟨ha,haU⟩), (t.choices.1 v a ha).symm⟩
  have rows : ∀ v, ∃ B : Finset α, Choice G U v B ∧
      (v ∈ U → (I v).card ≤ B.card + (if v ∈ W then 0 else 1)) := by
    intro v
    by_cases hw : v ∈ W
    · obtain ⟨B,hB,hl⟩ := (mem_filter.mp hw).2
      exact ⟨B,hB, fun _ => by simpa only [if_pos hw, Nat.add_zero] using hl⟩
    refine ⟨I v ∩ U, ⟨inter_subset_right, fun a ha => t.choices.1 v a (mem_inter.mp ha).1,
      fun _ ha _ hb => t.choices.2 v (mem_inter.mp ha).1 (mem_inter.mp hb).1⟩, ?_⟩
    intro hv
    have hsmall : (I v \ U).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      exact t.thin ((p.far _).mp hv).2.2
        ((p.near _).mp (lost v hv a ha)).2 (t.choices.1 v a (mem_sdiff.mp ha).1)
        ((p.near _).mp (lost v hv b hb)).2 (t.choices.1 v b (mem_sdiff.mp hb).1)
    rw [if_neg hw]
    have hsplit := card_sdiff_add_card_inter (I v) U
    omega
  choose J hJ size using rows
  refine ⟨W, J, sub, ⟨fun v => (hJ v).2.1, fun v => (hJ v).2.2⟩,
    fun v hv => ⟨(hJ v).1,size v hv⟩, touch, ?_⟩
  let D := U \ W
  let B := fun i => D.filter (G.Adj i)
  have cover : D ⊆ S.biUnion B := by
    intro v hv
    obtain ⟨hvU,hvW⟩ := mem_sdiff.mp hv
    obtain ⟨i,hi,hadj⟩ := touch v hvU hvW
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hv,hadj⟩⟩
  have bound : D.card ≤ ∑ i ∈ S, (B i).card := (card_le_card cover).trans card_biUnion_le
  have capacity (i : α) (hi : i ∈ S) : (B i).card + 1 ≤ (I i).card :=
    inner_capacity t p hi (show D ⊆ U from fun _ hv => (mem_sdiff.mp hv).1)
      (fun v hv => bad v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2)
  have total := sum_le_sum capacity
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one] at total
  have parts : D.card + W.card = U.card := by
    simpa only [D, inter_eq_right.mpr sub] using card_sdiff_add_card_inter U W
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

lemma inner_budget (t : Setting G A I k) {x y : α} {S U : Finset α}
    (p : Partition G A x S U) (s : Short G A I k)
    (hi : k < (I x).card) (ys : y ∈ S)
    (W : Finset α) (J : α → Finset α) (wu : W ⊆ U)
    (ch : (∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α))
    (size : ∀ v ∈ U, J v ⊆ U ∧ (I v).card ≤ (J v).card + (if v ∈ W then 0 else 1))
    (D : Finset α) (g : ∀ v, v ∈ D ↔ v ∈ U ∧ G.Adj y v) :
    (∑ v ∈ U \ D, ((I v).card + (if k < (I v).card then 1 else 0))) +
      (W \ D).card ≤ k*(U \ D).card := by
  classical
  have hk := t.five
  have du : D ⊆ U := fun v hv => ((g v).mp hv).1
  have yd (v : α) (hv : v ∈ D) : G.Adj y v := ((g v).mp hv).2
  have xy := ((p.near _).mp ys).2
  have far : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v := fun v hv => ((p.far v).mp hv).2
  have near : ∀ a ∈ ({y} : Finset α), G.Adj x a := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact xy
  let H := fun v => if k < (I v).card then k-1 else k
  -- Dropping the root charges one unit against each endpoint's own allowance.
  have drop := terminal_drop G (H := H) (m := 0) far near (mem_singleton_self y)
    du yd (by
      intro f n _ hf src fst rest
      have e := mem_singleton.mp fst
      have q : Route G x S U f n := ⟨hf.1,hf.2,src,e.symm ▸ ys,rest⟩
      have a := q.inside p (Subset.refl U)
      have h0 : k < (I (f 0)).card := src.symm ▸ hi
      have len := s.len a h0
      by_cases he : n = k+2
      · subst n
        have last := end_low t s a h0
        rw [show k+2-1 = k+1 by omega]
        dsimp [H]
        split <;> omega
      dsimp [H]
      split <;> omega)
  have dne : D.Nonempty := by
    have eqD : D = U.filter (G.Adj y) := by
      ext v
      rw [mem_filter, g]
    rw [eqD]
    exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (near_two t p ys))
  have reach := next_boundary t p hi du dne
  have misses (v : α) (hv : v ∈ U \ D) : ¬ G.Adj y v ∧ y ≠ v := by
    obtain ⟨vu,vd⟩ := mem_sdiff.mp hv
    exact ⟨fun h => vd ((g v).mpr ⟨vu,h⟩), fun h => (far _ vu).1 (h ▸ xy)⟩
  have budget := terminal_sum G J t.conn t.thin ch y D (U \ D) H 1 yd misses reach drop.2
  rw [sdiff_union_of_subset du] at budget
  have paid : (∑ v ∈ U \ D, ((I v).card + (if v ∈ W then 1 else 0))) ≤
      ∑ v ∈ U \ D, H v := by
    refine le_trans (sum_le_sum ?_) budget
    intro v hv
    obtain ⟨ins,loss⟩ := size v (mem_sdiff.mp hv).1
    rw [inter_eq_left.mpr ins]
    by_cases vw : v ∈ W <;> simp only [vw, if_true, if_false] at loss ⊢ <;> omega
  have saved : (∑ v ∈ U \ D, if v ∈ W then 1 else (0 : ℕ)) = (W \ D).card := by
    have eqW : (U \ D).filter (fun v => v ∈ W) = W \ D := by
      ext v
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨wu h.1,h.2⟩,h.1⟩⟩
    rw [← sum_filter, eqW, sum_const, smul_eq_mul, Nat.mul_one]
  have total : (∑ v ∈ U \ D, H v) +
      (∑ v ∈ U \ D, if k < (I v).card then 1 else (0 : ℕ)) = k*(U \ D).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ U \ D, k := by
        apply sum_congr rfl
        intro v _
        dsimp [H]
        split <;> omega
      _ = _ := by simp [mul_comm]
  rw [sum_add_distrib, saved] at paid
  rw [sum_add_distrib]
  omega

end

section
lemma sum_through_groups {α : Type} [DecidableEq α]
    (U S W : Finset α) (D : α → Finset α) (w : α → ℕ) (k : ℕ)
    (ks : k+1 ≤ S.card) (kp : 0 < k) (sub : W ⊆ U)
    (du : ∀ i ∈ S, D i ⊆ U)
    (dis : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ D i, v ∈ D j → i = j)
    (cover : ∀ v ∈ U, v ∉ W → ∃ i ∈ S, v ∈ D i)
    (floor : ∀ v ∈ U, k ≤ 2*w v)
    (part : ∀ i ∈ S, (∑ v ∈ U \ D i, w v) + (W \ D i).card ≤ k*(U \ D i).card) :
    2*(∑ v ∈ U, w v)+W.card ≤ 2*(k*U.card) := by
  let B := S.biUnion D
  let E := U \ B
  let t := S.card - 1
  have ht : S.card = t+1 := by dsimp [t]; omega
  have kt : k ≤ t := by dsimp [t]; omega
  have tp : 0 < t := kp.trans_le kt
  have b_sub : B ⊆ U := by
    intro v hv
    obtain ⟨i, hi, hvD⟩ := mem_biUnion.mp hv
    exact du i hi hvD
  have e_sub : E ⊆ W := by
    intro v hv
    obtain ⟨hvU, hvB⟩ := mem_sdiff.mp hv
    by_contra hvW
    obtain ⟨i, hi, hvD⟩ := cover v hvU hvW
    exact hvB (mem_biUnion.mpr ⟨i, hi, hvD⟩)
  have groups_disjoint : Set.PairwiseDisjoint (S : Set α) D := by
    intro i hi j hj hne
    exact disjoint_left.mpr (fun v hvI hvJ => hne (dis i hi j hj v hvI hvJ))
  have occurrences (f : α → ℕ) :
      (∑ i ∈ S, ∑ v ∈ U \ D i, f v) = t*(∑ v ∈ U, f v) + ∑ v ∈ E, f v := by
    have groups : (∑ i ∈ S, ∑ v ∈ D i, f v) = ∑ v ∈ B, f v := by
      rw [← sum_biUnion groups_disjoint]
    have outside : (∑ v ∈ E, f v) + (∑ v ∈ B, f v) = ∑ v ∈ U, f v :=
      sum_sdiff b_sub
    have totals : (∑ i ∈ S, ((∑ v ∈ U \ D i, f v) + ∑ v ∈ D i, f v)) =
        ∑ _ ∈ S, ∑ v ∈ U, f v :=
      sum_congr rfl (fun i hi => sum_sdiff (du i hi))
    rw [sum_add_distrib, groups, sum_const, nsmul_eq_mul, Nat.cast_id,
      ht, Nat.add_mul, Nat.one_mul] at totals
    omega
  have filter_U : U.filter (fun v => v ∈ W) = W := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
  have filter_E : E.filter (fun v => v ∈ W) = E := filter_eq_self.mpr e_sub
  have filter_group (i : α) : (U \ D i).filter (fun v => v ∈ W) = W \ D i := by
    ext v
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  have w_counts : (∑ i ∈ S, (W \ D i).card) = t*W.card + E.card := by
    simpa only [← card_filter, filter_group, filter_U, filter_E] using
      occurrences (fun v => if v ∈ W then 1 else 0)
  have u_counts : (∑ i ∈ S, (U \ D i).card) = t*U.card + E.card := by
    simpa only [← card_eq_sum_ones] using occurrences (fun _ => 1)
  have parts := sum_le_sum part
  rw [sum_add_distrib, ← mul_sum, occurrences w, w_counts, u_counts, Nat.mul_add] at parts
  have e_weight : k*E.card ≤ 2*(∑ v ∈ E, w v) := calc
    _ = ∑ _ ∈ E, k := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    _ ≤ ∑ v ∈ E, 2*w v := sum_le_sum (fun v hv => floor v (mem_sdiff.mp hv).1)
    _ = _ := by rw [mul_sum]
  have e_card : k*E.card ≤ t*W.card := Nat.mul_le_mul kt (card_le_card e_sub)
  have twice : t*(2*(∑ v ∈ U, w v)) + 2*(∑ v ∈ E, w v) + 2*(t*W.card) + 2*E.card ≤
      t*(2*(k*U.card)) + 2*(k*E.card) := by
    convert Nat.mul_le_mul_left 2 parts using 1 <;> ring
  have scaled : t*(2*(∑ v ∈ U, w v) + W.card) ≤ t*(2*(k*U.card)) := by
    rw [Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left scaled tp

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma local_budget (t : Setting G A I k) {x : α} {S U : Finset α}
    (p : Partition G A x S U) (s : Short G A I k) (hi : k < (I x).card) :
    S.card+U.card + 2*((∑ v ∈ U, (I v).card) + (U.filter (fun v => k < (I v).card)).card)
      ≤ (∑ i ∈ S, (I i).card) + 2*(k*U.card) := by
  classical
  obtain ⟨W,J,wu,ch,size,touch,cap⟩ := inner_choices t p
  let D := fun i => U.filter (G.Adj i)
  let w := fun v => (I v).card + (if k < (I v).card then 1 else 0)
  have ks : k+1 ≤ S.card := Nat.le_trans hi (near_count p t).1
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 5) t.five
  have dis (i : α) (mi : i ∈ S) (j : α) (mj : j ∈ S)
      (v : α) (vi : v ∈ D i) (vj : v ∈ D j) : i = j := by
    obtain ⟨vu,iv⟩ := mem_filter.mp vi
    exact t.thin ((p.far _).mp vu).2.2 ((p.near _).mp mi).2 iv.symm
      ((p.near _).mp mj).2 (mem_filter.mp vj).2.symm
  have cover (v : α) (vu : v ∈ U) (vw : v ∉ W) : ∃ i ∈ S, v ∈ D i := by
    obtain ⟨i,mi,iv⟩ := touch v vu vw
    exact ⟨i,mi,mem_filter.mpr ⟨vu,iv⟩⟩
  have floor (v : α) (vu : v ∈ U) : k ≤ 2*w v := by
    have h := t.half v ((p.far _).mp vu).1
    unfold w
    omega
  have part (i : α) (mi : i ∈ S) :
      (∑ v ∈ U \ D i, w v) + (W \ D i).card ≤ k*(U \ D i).card :=
    inner_budget t p s hi mi W J wu ch size (D i) (fun _ => mem_filter)
  have total := sum_through_groups U S W D w k ks kp wu
    (fun _ _ => filter_subset _ _) dis cover floor part
  unfold w at total
  rw [sum_add_distrib, ← card_filter] at total
  omega

end

section
lemma order_bounds (k b n h e s u g r a c z P Q : ℕ)
    (hb : 1 ≤ b) (h3 : 3*b ≤ k) (hn : n = 1+s+u) (hh : h = 1+g+r)
    (he : k+e ≤ s) (hg : 1 ≤ g) (hgk : g ≤ k+1) (hQ : Q = g+P)
    (large : k*n < k+e+a+c) (near : a ≤ s+u) (far : c+r ≤ k*u)
    (budget : s+u+2*(c+r) ≤ a+2*(k*u))
    (cost : a+b*z ≤ k*s+P) (xe : e ≤ z) (sz : s ≤ k+1+z) :
    h+(k-1)*(k+e) ≤ n ∧ h+(b-1)*e ≤ Q ∧
      b*n+(k-b)*h ≤ b*(k^2+k)+(k-b)*e+k*Q := by
  have ll : k*s+k*u+1 ≤ e+a+c := by
    rw [hn,Nat.mul_add,Nat.mul_add,mul_one] at large
    omega
  have lower := Nat.mul_le_mul_left k he
  have ecost := Nat.mul_le_mul_left b xe
  have hcs : a+b*s ≤ k*s+P+b*(k+1) := by
    have hz := Nat.mul_le_mul_left b sz
    rw [Nat.mul_add] at hz
    omega
  have hs : b*s+k*u+1 ≤ b*(k+1)+P+e+c := by omega
  have ht : n+b*s+2*c+2*r ≤ k*s+P+b*(k+1)+2*(k*u)+1 := by omega
  refine ⟨?_,?_,?_⟩
  · have hk := Nat.mul_le_mul_right (k+e) (show 1 ≤ k by omega)
    rw [one_mul] at hk
    rw [Nat.sub_mul,one_mul]
    omega
  · have hm := Nat.mul_le_mul_right e hb
    rw [one_mul] at hm
    rw [Nat.sub_mul,one_mul]
    omega
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h3
    subst k
    rw [show 3*b+d-b = 2*b+d by omega,hh,hQ]
    linarith only [Nat.mul_le_mul_left b ht, Nat.mul_le_mul_left (2*b+d) hs,
      Nat.mul_le_mul_left d far, Nat.mul_le_mul_left b hg]

end

-- 6. Count pairs sharing a neighbor, first with weights and then without.

section
private lemma sum_row_indicator {V : Type} [DecidableEq V]
    (C F : Finset V) (x : ℝ) :
    (∑ v ∈ C, if v ∈ F then x else 0) = x * (F ∩ C).card := by
  have filtered : C.filter (fun v => v ∈ F) = F ∩ C := by
    ext v
    simp only [mem_filter, mem_inter, and_comm]
  rw [← sum_filter, filtered, sum_const, nsmul_eq_mul, mul_comm]

lemma row_square {ι V : Type} [DecidableEq V]
    (R : Finset ι) (C : Finset V) (F : ι → Finset V) (w : ι → ℝ)
    (inside : ∀ i ∈ R, F i ⊆ C)
    (thin : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (F i ∩ F j).card ≤ 1)
    (nn : ∀ i ∈ R, 0 ≤ w i) :
    (∑ v ∈ C, (∑ i ∈ R, if v ∈ F i then w i else 0)^2) ≤
      (∑ i ∈ R, w i)^2 + ∑ i ∈ R, ((F i).card - (1:ℝ)) * (w i)^2 := by
  classical
  let a (v : V) (i : ι) : ℝ := if v ∈ F i then w i else 0
  have pair_count (i : ι) (hi : i ∈ R) (j : ι) :
      (∑ v ∈ C, a v i * a v j) = w i * w j * (F i ∩ F j).card := by
    calc
      _ = ∑ v ∈ C, if v ∈ F i ∩ F j then w i * w j else 0 := by
        apply sum_congr rfl
        intro v _
        by_cases hvi : v ∈ F i <;> by_cases hvj : v ∈ F j <;>
          simp [a, mem_inter, hvi, hvj]
      _ = _ := by
        rw [sum_row_indicator, inter_eq_left.mpr
          (fun _ hv => inside i hi (mem_inter.mp hv).1)]
  have pair_bound (i : ι) (hi : i ∈ R) (j : ι) (hj : j ∈ R) :
      w i * w j * (F i ∩ F j).card ≤
        w i * w j + (if j = i then ((F i).card - (1:ℝ)) * (w i)^2 else 0) := by
    by_cases eq : j = i
    · subst j
      rw [inter_self, if_pos rfl]
      apply le_of_eq
      ring
    · rw [if_neg eq, add_zero]
      have hcard : ((F i ∩ F j).card : ℝ) ≤ 1 := by
        exact_mod_cast thin i hi j hj (Ne.symm eq)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hcard (mul_nonneg (nn i hi) (nn j hj))
  have row_total (i : ι) (hi : i ∈ R) :
      (∑ j ∈ R, (w i * w j + (if j = i then ((F i).card - (1:ℝ)) * (w i)^2 else 0))) =
      w i * (∑ j ∈ R, w j) + ((F i).card - (1:ℝ)) * (w i)^2 := by
    rw [sum_add_distrib, ← mul_sum]
    simp [hi]
  change (∑ v ∈ C, (∑ i ∈ R, a v i)^2) ≤ _
  calc
    _ = ∑ v ∈ C, ∑ i ∈ R, ∑ j ∈ R, a v i * a v j := by
      apply sum_congr rfl
      intro v _
      rw [pow_two, sum_mul]
      simp only [mul_sum]
    _ = ∑ i ∈ R, ∑ j ∈ R, ∑ v ∈ C, a v i * a v j := by
      rw [sum_comm (s := C) (t := R)]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ i ∈ R, ∑ j ∈ R, (w i * w j +
          (if j = i then ((F i).card - (1:ℝ)) * (w i)^2 else 0)) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact (pair_count i hi j).le.trans (pair_bound i hi j hj)
    _ = ∑ i ∈ R, (w i * (∑ j ∈ R, w j) + ((F i).card - (1:ℝ)) * (w i)^2) :=
      sum_congr rfl row_total
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← pow_two]

private lemma sum_sq_div_card_le {V : Type} (C : Finset V) (a : V → ℝ) :
    (∑ v ∈ C, a v)^2 / C.card ≤ ∑ v ∈ C, (a v)^2 := by
  simpa [nsmul_eq_mul] using
    Finset.sq_sum_div_le_sum_sq_div C a (g := fun _ => 1) (fun _ _ => zero_lt_one)

lemma row_split {ι V : Type} [DecidableEq V]
    (R : Finset ι) (C D : Finset V) (F : ι → Finset V) (w : ι → ℝ)
    (sep : Disjoint C D)
    (inside : ∀ i ∈ R, F i ⊆ C ∪ D)
    (thin : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (F i ∩ F j).card ≤ 1)
    (nn : ∀ i ∈ R, 0 ≤ w i) :
    (∑ i ∈ R, w i * (F i ∩ C).card)^2 / C.card +
    (∑ i ∈ R, w i * (F i ∩ D).card)^2 / D.card ≤
      (∑ i ∈ R, w i)^2 + ∑ i ∈ R, ((F i).card - (1:ℝ)) * (w i)^2 := by
  let a (v : V) : ℝ := ∑ i ∈ R, if v ∈ F i then w i else 0
  have column_total (T : Finset V) :
      (∑ v ∈ T, a v) = ∑ i ∈ R, w i * (F i ∩ T).card := by
    change (∑ v ∈ T, ∑ i ∈ R, if v ∈ F i then w i else 0) = _
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_row_indicator T (F i) (w i))
  calc
    _ ≤ (∑ v ∈ C, (a v)^2) + ∑ v ∈ D, (a v)^2 := by
      rw [← column_total C, ← column_total D]
      exact add_le_add (sum_sq_div_card_le C a) (sum_sq_div_card_le D a)
    _ = ∑ v ∈ C ∪ D, (a v)^2 := (sum_union sep).symm
    _ ≤ _ := row_square R (C ∪ D) F w inside thin nn

end

section
lemma count_columns {α : Type} [DecidableEq α]
    (G : SimpleGraph α) (thin : Thin G) (X Y A : Finset α)
    (F P N : α → Finset α) (g e : α → ℝ) (h b j d k : ℝ)
    (hX : (X.card : ℝ) = h) (hp : 0 < h) (bp : 0 < b) (jp : 0 < j)
    (hd : Disjoint X Y) (hs : b*Y.card ≤ h*j)
    (ex : ∀ x ∈ X, ((P x).card : ℝ) = e x ∧ P x ⊆ Y ∧ ∀ y ∈ P x, G.Adj x y)
    (gx : ∀ x ∈ X, ((F x).card : ℝ) = g x ∧ ∀ y, y ∈ F x ↔ y ∈ X ∧ G.Adj x y)
    (nx : ∀ x ∈ X, ((N x).card : ℝ) = k+e x ∧ N x ⊆ A ∧ ∀ y ∈ N x, G.Adj x y)
    (he : ∀ x ∈ X, 1 ≤ e x)
    (ej : (∑ x ∈ X, e x) = h*j) (gd : (∑ x ∈ X, g x) = h*d) :
    (∑ x ∈ X, (g x)^2) + b*h*j ≤ h^2 + h*(d+j-1) ∧
    (∑ x ∈ X, g x*(e x+1))^2 / h +
        b*(∑ x ∈ X, e x*(e x+1))^2 / (h*j) ≤ (∑ x ∈ X, (e x+1))^2 +
        ∑ x ∈ X, (g x+e x-1)*(e x+1)^2 ∧
    h*(k+j)^2 ≤ (A.card : ℝ)*(h+k+j-1) := by
  classical
  let Q (x : α) : Finset α := F x ∪ P x
  have f_sub (x : α) (hx : x ∈ X) : F x ⊆ X :=
    fun y hy => (((gx x hx).2 y).mp hy).1
  have q_sub (x : α) (hx : x ∈ X) : Q x ⊆ X ∪ Y := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact mem_union_left _ (f_sub x hx hy)
    · exact mem_union_right _ ((ex x hx).2.1 hy)
  have q_adj (x : α) (hx : x ∈ X) (y : α) (hy : y ∈ Q x) : G.Adj x y := by
    rcases mem_union.mp hy with hy | hy
    · exact (((gx x hx).2 y).mp hy).2
    · exact (ex x hx).2.2 y hy
  have q_card (x : α) (hx : x ∈ X) : ((Q x).card : ℝ) = g x + e x := by
    have sep : Disjoint (F x) (P x) := disjoint_left.mpr fun y hF hP =>
      disjoint_left.mp hd (f_sub x hx hF) ((ex x hx).2.1 hP)
    change ((F x ∪ P x).card : ℝ) = g x + e x
    rw [card_union_of_disjoint sep, Nat.cast_add, (gx x hx).1, (ex x hx).1]
  have q_x (x : α) (hx : x ∈ X) : Q x ∩ X = F x := by
    ext y
    simp only [Q, mem_inter, mem_union]
    refine ⟨?_, fun hy => ⟨Or.inl hy, f_sub x hx hy⟩⟩
    rintro ⟨hy | hy, hyX⟩
    · exact hy
    · exact (disjoint_left.mp hd hyX ((ex x hx).2.1 hy)).elim
  have q_y (x : α) (hx : x ∈ X) : Q x ∩ Y = P x := by
    ext y
    simp only [Q, mem_inter, mem_union]
    refine ⟨?_, fun hy => ⟨Or.inr hy, (ex x hx).2.1 hy⟩⟩
    rintro ⟨hy | hy, hyY⟩
    · exact (disjoint_left.mp hd (f_sub x hx hy) hyY).elim
    · exact hy
  have thin_rows (S : α → Finset α) (adj : ∀ x ∈ X, ∀ y ∈ S x, G.Adj x y) :
      ∀ x ∈ X, ∀ z ∈ X, x ≠ z → (S x ∩ S z).card ≤ 1 := by
    intro x hx z hz hne
    apply card_le_one.mpr
    intro u hu v hv
    exact thin hne (adj x hx u (mem_inter.mp hu).1) (adj z hz u (mem_inter.mp hu).2)
      (adj x hx v (mem_inter.mp hv).1) (adj z hz v (mem_inter.mp hv).2)
  have x_pos : 0 < (X.card : ℝ) := by rwa [hX]
  have x_ne : X.Nonempty := card_pos.mp (by exact_mod_cast x_pos)
  obtain ⟨u, hu⟩ := x_ne
  have y_pos : 0 < (Y.card : ℝ) := by
    have y_ge : (1 : ℝ) ≤ Y.card := calc
      _ ≤ e u := he u hu
      _ = (P u).card := (ex u hu).1.symm
      _ ≤ Y.card := by exact_mod_cast card_le_card (ex u hu).2.1
    exact zero_lt_one.trans_le y_ge
  have hj_pos : 0 < h*j := mul_pos hp jp
  have denom_le : (Y.card : ℝ) ≤ h*j/b := by
    apply (le_div_iff₀ bp).2
    simpa only [mul_comm (Y.card : ℝ) b] using hs
  have y_div (t : ℝ) : b*t^2/(h*j) ≤ t^2/Y.card := calc
    _ = t^2/(h*j/b) := by rw [div_div_eq_mul_div, mul_comm (t^2) b]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) y_pos denom_le
  refine ⟨?_, ?_, ?_⟩
  · let mass (y : α) : ℝ := ∑ x ∈ X, if y ∈ Q x then 1 else 0
    have mass_x (y : α) (hy : y ∈ X) : mass y = g y := by
      have filtered : X.filter (fun x => y ∈ Q x) = F y := by
        ext x
        rw [mem_filter]
        constructor
        · rintro ⟨hx, hq⟩
          exact ((gx y hy).2 x).mpr ⟨hx, (q_adj x hx y hq).symm⟩
        · intro hxy
          obtain ⟨hx, eyx⟩ := ((gx y hy).2 x).mp hxy
          have hyF : y ∈ F x := ((gx x hx).2 y).mpr ⟨hy, eyx.symm⟩
          exact ⟨hx, mem_union_left _ hyF⟩
      change (∑ x ∈ X, if y ∈ Q x then (1 : ℝ) else 0) = g y
      rw [← sum_filter, filtered, sum_const, nsmul_eq_mul, mul_one, (gx y hy).1]
    have mass_y : (∑ y ∈ Y, mass y) = h*j := by
      change (∑ y ∈ Y, ∑ x ∈ X, if y ∈ Q x then (1 : ℝ) else 0) = _
      rw [sum_comm, ← ej]
      apply sum_congr rfl
      intro x hx
      have filtered : Y.filter (fun y => y ∈ Q x) = P x := by
        rw [← q_y x hx]
        ext y
        simp only [mem_filter, mem_inter, and_comm]
      rw [← sum_filter, filtered, sum_const, nsmul_eq_mul, mul_one, (ex x hx).1]
    have y_sq : b*h*j ≤ ∑ y ∈ Y, (mass y)^2 := calc
      _ = b*(h*j)^2/(h*j) := by
        apply (eq_div_iff hj_pos.ne').2
        ring
      _ ≤ (h*j)^2/Y.card := y_div _
      _ = (∑ y ∈ Y, mass y)^2/Y.card := by rw [mass_y]
      _ ≤ _ := by
        simpa [nsmul_eq_mul] using
          Finset.sq_sum_div_le_sum_sq_div Y mass (g := fun _ => 1) (fun _ _ => zero_lt_one)
    have correction : (∑ x ∈ X, ((Q x).card - (1:ℝ))) = h*(d+j-1) := calc
      _ = ∑ x ∈ X, (g x + e x - 1) := sum_congr rfl (fun x hx => by rw [q_card x hx])
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, gd, ej, sum_const, nsmul_eq_mul, mul_one, hX]
        ring
    have bound : (∑ y ∈ X ∪ Y, (mass y)^2) ≤ h^2 + h*(d+j-1) := by
      simpa only [sum_const, nsmul_eq_mul, mul_one, one_pow, hX, correction] using
        row_square X (X ∪ Y) Q (fun _ => (1:ℝ)) q_sub (thin_rows Q q_adj)
          (fun _ _ => zero_le_one)
    have x_sq : (∑ y ∈ X, (mass y)^2) = ∑ x ∈ X, (g x)^2 :=
      sum_congr rfl (fun y hy => congrArg (fun t : ℝ => t^2) (mass_x y hy))
    calc
      _ ≤ (∑ y ∈ X, (mass y)^2) + ∑ y ∈ Y, (mass y)^2 := by
        rw [x_sq]
        exact add_le_add le_rfl y_sq
      _ = ∑ y ∈ X ∪ Y, (mass y)^2 := (sum_union hd).symm
      _ ≤ _ := bound
  · let w (x : α) : ℝ := e x + 1
    have w_nn (x : α) (hx : x ∈ X) : 0 ≤ w x := by
      dsimp [w]
      linarith only [he x hx]
    have wx : (∑ x ∈ X, w x * (Q x ∩ X).card) = ∑ x ∈ X, g x * w x := by
      apply sum_congr rfl
      intro x hx
      rw [q_x x hx, (gx x hx).1, mul_comm]
    have wy : (∑ x ∈ X, w x * (Q x ∩ Y).card) = ∑ x ∈ X, e x * w x := by
      apply sum_congr rfl
      intro x hx
      rw [q_y x hx, (ex x hx).1, mul_comm]
    have wc : (∑ x ∈ X, ((Q x).card - (1:ℝ)) * (w x)^2) =
        ∑ x ∈ X, (g x + e x - 1) * (w x)^2 :=
      sum_congr rfl (fun x hx => by rw [q_card x hx])
    have bound := row_split X X Y Q w hd q_sub (thin_rows Q q_adj) w_nn
    rw [wx, wy, hX, wc] at bound
    exact (add_le_add le_rfl (y_div (∑ x ∈ X, e x * w x))).trans bound
  · have n_sum : (∑ x ∈ X, ((N x).card : ℝ)) = h*(k+j) := calc
      _ = ∑ x ∈ X, (k + e x) := sum_congr rfl (fun x hx => (nx x hx).1)
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, hX, ej]
        ring
    have n_sum_a : (∑ x ∈ X, ((N x ∩ A).card : ℝ)) = h*(k+j) := by
      refine (sum_congr rfl ?_).trans n_sum
      intro x hx
      rw [inter_eq_left.mpr (nx x hx).2.1]
    by_cases a_empty : A = ∅
    · have hzero : 0 = h*(k+j) := by simpa [a_empty] using n_sum_a
      have kj_zero : k+j = 0 := (mul_eq_zero.mp hzero.symm).resolve_left hp.ne'
      simp [a_empty, kj_zero]
    · have a_pos : 0 < (A.card : ℝ) := by
        exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr a_empty)
      have n_sub : ∀ x ∈ X, N x ⊆ A ∪ (∅ : Finset α) := by
        intro x hx
        rw [union_empty]
        exact (nx x hx).2.1
      have n_correction : (∑ x ∈ X, ((N x).card - (1:ℝ))) = h*(k+j) - h := by
        rw [sum_sub_distrib, n_sum, sum_const, nsmul_eq_mul, mul_one, hX]
      have bound : (h*(k+j))^2/A.card ≤ h^2 + (h*(k+j) - h) := by
        simpa only [one_mul, card_empty, Nat.cast_zero, div_zero, add_zero, one_pow, mul_one,
          sum_const, nsmul_eq_mul, hX, n_sum_a, n_correction] using
          row_split X A (∅ : Finset α) N (fun _ => (1:ℝ)) (by simp) n_sub
            (thin_rows N (fun x hx => (nx x hx).2.2)) (fun _ _ => zero_le_one)
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        _ = (h*(k+j))^2 := by ring
        _ ≤ _ := (div_le_iff₀ a_pos).1 bound
        _ = _ := by ring

end

section
private lemma incidence_cancel {a b d : ℝ} (hd : 0 < d) (h : d*a ≤ d*b) : a ≤ b := by
  by_contra! hba
  exact (not_le.mpr (mul_lt_mul_of_pos_left hba hd)) h

-- The two nonnegative terms combine to remove the square of e.
private lemma incidence_pair {e g M : ℝ} (he : 1 ≤ e ∧ e ≤ M) :
    4*(g*(e+1))+4*g ≤ 4*g^2+(M+5)*e+(4-M) := by
  linarith only [sq_nonneg (2*g-e-2), mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr he.1)]

-- Expand at j, retaining the linear term until the sum over X is taken.
private lemma incidence_diagonal {e g j k M : ℝ} (he : e ≤ M) (hg : g ≤ k+1) :
    (g+e-1)*(e+1)^2 ≤
      2*(j+1)*(g*(e+1)) - (j+1)^2*g + (j-1)*(j+1)^2 +
        ((j+1)^2+2*(j+1)*(j-1))*(e-j) + (k+M+2*j+2)*(e-j)^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (e-j)),
    mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg (e-j))]

private lemma incidence_normalize {h m j u b s d : ℝ} (hh : 0 < h) (hm : 0 < m) (hj : 0 < j)
    (hw : (h*m*u)^2/h + b*(h*m*s)^2/(h*j) ≤ (h*m)^2 + h*m^2*d) :
    u^2 + b*s^2/j ≤ h+d := by
  apply incidence_cancel (mul_pos hh (pow_pos hm 2))
  calc
    h*m^2*(u^2+b*s^2/j) = (h*m*u)^2/h + b*(h*m*s)^2/(h*j) := by
      field_simp
    _ ≤ _ := hw
    _ = h*m^2*(h+d) := by ring

private lemma incidence_expand {j b r : ℝ} (hj : 0 < j) :
    b*(j+(j+1)*r)^2/j = b*j+2*b*(j+1)*r+b*(j+1)^2*r^2/j := by
  field_simp
  ring

lemma incidence_bounds_weighted {α : Type} (X : Finset α) (e g : α → ℝ)
    (k b c j M h G u Z r : ℝ) (hc : c = b-1)
    (hX : (X.card : ℝ) = h) (hh : 0 < h) (hj : 1 ≤ j)
    (he : ∀ x ∈ X, 1 ≤ e x ∧ e x ≤ M)
    (hg : ∀ x ∈ X, 1 ≤ g x ∧ g x ≤ k+1)
    (ej : (∑ x ∈ X, e x) = h*j)
    (eg : (∑ x ∈ X, g x) = h*G)
    (eu : (∑ x ∈ X, g x * (e x+1)) = h*(j+1)*u)
    (er : (∑ x ∈ X, (e x-j)^2) = h*(j+1)^2*r)
    (ez : Z = (j+1)*u-h)
    (hsq : (∑ x ∈ X, (g x)^2) + b*h*j ≤ h^2 + h*(G+j-1))
    (hw : (∑ x ∈ X, g x*(e x+1))^2 / h +
        b*(∑ x ∈ X, e x*(e x+1))^2 / (h*j) ≤ (∑ x ∈ X, (e x+1))^2 +
        ∑ x ∈ X, (g x+e x-1)*(e x+1)^2) :
    1+c*j ≤ h ∧ 4*Z+(4*c-5)*j ≤ M*(j-1) ∧
      (u-1)^2+c*j+G+(2*c*(j+1)-M-k)*r + b*(j+1)^2*r^2/j ≤ h := by
  have h₁ : 1+c*j ≤ h := by
    have hgg : (∑ x ∈ X, g x) ≤ ∑ x ∈ X, (g x)^2 := by
      apply sum_le_sum
      intro x hx
      have hl := (hg x hx).1
      linarith only [hl, sq_nonneg (g x-1)]
    rw [hc]
    apply incidence_cancel hh
    linarith only [hgg, eg, hsq]
  refine ⟨h₁, ?_, ?_⟩
  · have hp : (∑ x ∈ X, (4*(g x*(e x+1))+4*g x)) ≤
        ∑ x ∈ X, (4*(g x)^2+(M+5)*e x+(4-M)) :=
      sum_le_sum (fun x hx => incidence_pair (he x hx))
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul,
      hX, eu, eg, ej] at hp
    rw [hc, ez]
    apply incidence_cancel hh
    linarith only [hp, hsq]
  · have hj₀ : 0 < j := by linarith only [hj]
    have hm : 0 < j+1 := by linarith only [hj]
    have hsum : (∑ x ∈ X, (e x+1)) = h*(j+1) := by
      rw [sum_add_distrib, ej, sum_const, nsmul_eq_mul, hX]
      ring
    have hspare : (∑ x ∈ X, e x*(e x+1)) = h*(j+1)*(j+(j+1)*r) := by
      calc
        _ = ∑ x ∈ X, ((e x-j)^2+(2*j+1)*e x-j^2) := by
          apply sum_congr rfl
          intro x _
          ring
        _ = _ := by
          rw [sum_sub_distrib, sum_add_distrib, er, ← mul_sum, ej, sum_const, nsmul_eq_mul, hX]
          ring
    have hcenter : (∑ x ∈ X, (e x-j)) = 0 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hX, ej, sub_self]
    have hd : (∑ x ∈ X, (g x+e x-1)*(e x+1)^2) ≤
        h*(j+1)^2*(2*u-G+j-1+(k+M+2*j+2)*r) := by
      calc
        _ ≤ ∑ x ∈ X, (2*(j+1)*(g x*(e x+1))-(j+1)^2*g x+(j-1)*(j+1)^2+
            ((j+1)^2+2*(j+1)*(j-1))*(e x-j)+(k+M+2*j+2)*(e x-j)^2) :=
          sum_le_sum (fun x hx => incidence_diagonal (he x hx).2 (hg x hx).2)
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib,
            ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul, hX, ← mul_sum, ← mul_sum,
            eu, eg, hcenter, er]
          ring
    rw [eu, hspare, hsum] at hw
    have hw' := incidence_normalize hh hm hj₀ (hw.trans (add_le_add le_rfl hd))
    rw [incidence_expand hj₀] at hw'
    rw [hc]
    linarith only [hw']

end

section
lemma sum_high_neighbors {α : Type} [DecidableEq α]
    (G : SimpleGraph α) (X : Finset α) (F : α → Finset α) (w : α → ℝ)
    (gx : ∀ x ∈ X, ∀ y, y ∈ F x ↔ y ∈ X ∧ G.Adj x y) :
    (∑ x ∈ X, ∑ y ∈ F x, w y) = ∑ y ∈ X, ((F y).card : ℝ)*w y := by
  calc
    _ = ∑ x ∈ X, ∑ y ∈ X, if y ∈ F x then w y else 0 := by
      apply sum_congr rfl
      intro x hx
      have ht : X.filter (fun y => y ∈ F x) = F x := by
        ext y
        rw [mem_filter]
        exact ⟨And.right, fun hy => ⟨((gx x hx y).mp hy).1, hy⟩⟩
      rw [← sum_filter, ht]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      have ht : X.filter (fun x => y ∈ F x) = F y := by
        ext x
        rw [mem_filter, gx y hy x]
        constructor
        · rintro ⟨hx, he⟩
          exact ⟨hx, ((gx x hx y).mp he).2.symm⟩
        · rintro ⟨hx, he⟩
          exact ⟨hx, (gx x hx y).mpr ⟨hy, he.symm⟩⟩
      rw [← sum_filter, ht, sum_const, nsmul_eq_mul]

lemma cancel_high_factor {h a b : ℝ} (hh : 0 < h) (h₁ : h*a ≤ h*b) : a ≤ b := by
  by_contra! hn
  exact (not_le.mpr (mul_lt_mul_of_pos_left hn hh)) h₁

lemma mean_identity {h T : ℝ} (hh : 0 < h) : T = h*(T/h) := by
  field_simp

-- The high-neighbor mean u uses weights e x + 1.
lemma high_mean_bounds {α : Type} {X : Finset α} {e g : α → ℝ}
    {k M h j d u : ℝ} (hX : (X.card : ℝ) = h) (hh : 0 < h)
    (he : ∀ x ∈ X, 1 ≤ e x ∧ e x ≤ M)
    (hg : ∀ x ∈ X, 1 ≤ g x ∧ g x ≤ k+1)
    (ej : (∑ x ∈ X, e x) = h*j)
    (eg : (∑ x ∈ X, g x) = h*d)
    (eu : (∑ x ∈ X, g x * (e x+1)) = h*(j+1)*u) :
    1 ≤ j ∧ j ≤ M ∧ 1 ≤ d ∧ (j+1)*u ≤ (M+1)*d ∧ 1 ≤ u ∧ u ≤ k+1 := by
  have lower (v : α → ℝ) (m : ℝ) (hv : ∀ x ∈ X, 1 ≤ v x)
      (ev : (∑ x ∈ X, v x) = h*m) : 1 ≤ m := by
    have hl : (∑ _x ∈ X, (1:ℝ)) ≤ ∑ x ∈ X, v x := sum_le_sum hv
    rw [sum_const, nsmul_eq_mul, hX, ev] at hl
    exact cancel_high_factor hh hl
  have hj := lower e j (fun x hx => (he x hx).1) ej
  have hd := lower g d (fun x hx => (hg x hx).1) eg
  have hw : (∑ x ∈ X, (e x+1)) = h*(j+1) := by
    rw [sum_add_distrib, ej, sum_const, nsmul_eq_mul, hX]
    ring
  have hw₀ : 0 < h*(j+1) := mul_pos hh (by linarith only [hj])
  have hw₁ (x : α) (hx : x ∈ X) : 0 ≤ e x+1 := by linarith only [(he x hx).1]
  refine ⟨hj, ?_, hd, ?_, ?_, ?_⟩
  · have hl : (∑ x ∈ X, e x) ≤ ∑ _x ∈ X, M :=
      sum_le_sum (fun x hx => (he x hx).2)
    rw [sum_const, nsmul_eq_mul, hX, ej] at hl
    exact cancel_high_factor hh hl
  · have hl : (∑ x ∈ X, g x*(e x+1)) ≤ ∑ x ∈ X, g x*(M+1) := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (add_le_add (he x hx).2 le_rfl)
        (by linarith only [(hg x hx).1])
    rw [← sum_mul, eu, eg] at hl
    apply cancel_high_factor hh
    linarith only [hl]
  · have hl : (∑ x ∈ X, (e x+1)) ≤ ∑ x ∈ X, g x*(e x+1) := by
      apply sum_le_sum
      intro x hx
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg x hx).1 (hw₁ x hx)
    rw [hw, eu] at hl
    apply cancel_high_factor hw₀
    rwa [mul_one]
  · have hl : (∑ x ∈ X, g x*(e x+1)) ≤ ∑ x ∈ X, (k+1)*(e x+1) :=
      sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (hg x hx).2 (hw₁ x hx))
    rw [← mul_sum, hw, eu] at hl
    apply cancel_high_factor hw₀
    linarith only [hl]

end

-- 7. For k ≥ 11 the order bounds contradict the incidence estimates.

section
private noncomputable def orderGap (a x t H : ℝ) : ℝ :=
  3*H*(a+x)^2 - (H+a+x-1)*(3*a^2+3*a+(a-3)*x+a*(t+1)*(x+1)-(a-3)*H)

-- The difference from the chord through 11 and 14 factors explicitly.
private lemma gap_endpoints {a x t H : ℝ} (ha : 11 ≤ a) (ha' : a ≤ 14)
    (hx : 0 ≤ x) (hz : 2*x ≤ (t+1)*(x+1)-H)
    (h : 0 < orderGap 11 x t H ∧ 0 < orderGap 14 x t H) :
    0 < orderGap a x t H := by
  rcases ha'.eq_or_lt with rfl | hlt
  · exact h.2
  have chord : 3 * orderGap a x t H =
      (14-a)*orderGap 11 x t H + (a-11)*orderGap 14 x t H +
      3*(a-11)*(14-a)*(3*(a+25)+4*x+((t+1)*(x+1)-H)) := by
    unfold orderGap
    ring
  have h₁ := mul_pos (sub_pos.mpr hlt) h.1
  have h₂ := mul_nonneg (sub_nonneg.mpr ha) h.2.le
  have h₃ : 0 ≤ 3*(a-11)*(14-a)*(3*(a+25)+4*x+((t+1)*(x+1)-H)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha))
      (sub_nonneg.mpr hlt.le)) (by linarith only [ha, hx, hz])
  have hp := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h₁ h₂) h₃
  rw [← chord] at hp
  linarith only [hp]

-- For large t the same completed square works at both endpoints.
private lemma gap_upper {t y A B C : ℝ} (ht : 7 ≤ t) (ht' : t ≤ 14) (hy : 0 ≤ y)
    (hA : 2*t^2 ≤ A) (hB : -4*t^3 ≤ B) (hC : 30*t^3 ≤ C) :
    0 < 6*y^3+A*y^2+B*y+C := by
  have ht₀ : 0 < t := by linarith
  have h₁ : 0 < 15-t := by linarith
  calc
    0 < 6*y^3+2*t^2*(y-t)^2+2*t^3*(15-t) := by positivity
    _ = 6*y^3+2*t^2*y^2+(-4*t^3)*y+30*t^3 := by ring
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hA (sq_nonneg y))) (mul_le_mul_of_nonneg_right hB hy)) hC

-- Two squares pay for the negative cubic term.
private lemma gap_squares {z : ℝ} (hz : 0 ≤ z) :
    0 < 48*z^6+528*z^5+1407*z^4-7185*z^3+3045*z^2+7203*z+2058 := by
  calc
    0 < 450*z*(z^2-4)^2 + 325*z^2*(2*z-3)^2 +
        (48*z^6+78*z^5+107*z^4+315*z^3+120*z^2+3*z+2058) := by positivity
    _ = _ := by ring

-- Multiply by z³ to use z*y ≥ 7 without introducing division.
private lemma gap_lower {z y A B C : ℝ} (hz : 0 < z) (hz' : z ≤ 4) (hzy : 7 ≤ z*y)
    (hA : 147 ≤ A) (hB : 435+126*z-12*z^2-8*z^3 ≤ B)
    (hC : 48*z^3+584*z^2+1491*z-8067 ≤ C) :
    0 < 6*y^3+A*y^2+B*y+C := by
  have hB₀ : 0 ≤ 435+126*z-12*z^2-8*z^3 := by
    have h₁ : 0 ≤ 4-z := sub_nonneg.mpr hz'
    have h₂ : 0 ≤ (4-z)*(8*z^2+44*z+50) := by positivity
    linarith only [h₂]
  have hB' : (435+126*z-12*z^2-8*z^3)*7 ≤ B*(z*y) :=
    mul_le_mul hB hzy (by norm_num) (hB₀.trans hB)
  have hA' : 147*(7:ℝ)^2 ≤ A*(z*y)^2 :=
    mul_le_mul hA (pow_le_pow_left₀ (by norm_num) hzy 2) (by norm_num)
      (le_trans (by norm_num) hA)
  have h₃ := pow_le_pow_left₀ (by norm_num) hzy 3
  have hp : 0 < z^3 * (6*y^3+A*y^2+B*y+C) := by
    calc
      0 < 48*z^6+528*z^5+1407*z^4-7185*z^3+3045*z^2+7203*z+2058 := gap_squares hz.le
      _ = 6*7^3 + z*(147*7^2) + z^2*((435+126*z-12*z^2-8*z^3)*7) +
          z^3*(48*z^3+584*z^2+1491*z-8067) := by ring
      _ ≤ 6*(z*y)^3 + z*(A*(z*y)^2) + z^2*(B*(z*y)) + z^3*C :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃ (by norm_num))
          (mul_le_mul_of_nonneg_left hA' hz.le)) (mul_le_mul_of_nonneg_left hB' (sq_nonneg z)))
          (mul_le_mul_of_nonneg_left hC (pow_nonneg hz.le 3))
      _ = _ := by ring
  exact pos_of_mul_pos_right hp (pow_nonneg hz.le 3)

-- At x = y+t+2 each endpoint has leading term 6*y³.
private lemma gap_E11 {t y : ℝ} (ht : 3 < t) (ht' : t ≤ 14) (hy : 0 ≤ y)
    (hzy : 7 ≤ (t-3)*y) :
    0 < orderGap 11 (y+t+2) t (t^2+2*(y+t+2)+2) := by
  have expand : orderGap 11 (y+t+2) t (t^2+2*(y+t+2)+2) =
      6*y^3 + 3*(t^2-5*t+55)*y^2 + (-5*t^3+51*t^2+33*t+237)*y +
      (39*t^3+122*t^2-357*t-4104) := by unfold orderGap; ring
  rw [expand]
  rcases le_total 7 t with hi | lo
  · apply gap_upper hi ht' hy
    · linarith only [sq_nonneg (t-7), ht']
    · linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht'), sq_nonneg t, hi]
    · have h : 0 ≤ t-7 := sub_nonneg.mpr hi
      linarith only [pow_nonneg h 3, sq_nonneg (t-7), h]
  · have h : 0 < t-3 := sub_pos.mpr ht
    have h' : t-3 ≤ 4 := by linarith only [lo]
    apply gap_lower h h' hzy
    · linarith only [mul_nonneg (show 0 ≤ t-2 by linarith only [ht]) h.le]
    · linarith only [pow_nonneg h.le 3, sq_nonneg (t-3), h]
    · have hk : 0 ≤ 4-(t-3) := sub_nonneg.mpr h'
      have hm : 0 ≤ (4-(t-3))*(9*(t-3)^2+147*(t-3)+651) := by positivity
      linarith only [hm]

private lemma gap_E14 {t y : ℝ} (ht : 3 < t) (ht' : t ≤ 14) (hy : 0 ≤ y)
    (hzy : 7 ≤ (t-3)*y) :
    0 < orderGap 14 (y+t+2) t (t^2+2*(y+t+2)+2) := by
  have expand : orderGap 14 (y+t+2) t (t^2+2*(y+t+2)+2) =
      6*y^3 + 3*(t^2-8*t+67)*y^2 + (-8*t^3+60*t^2-18*t+165)*y +
      (48*t^3+152*t^2-717*t-8580) := by unfold orderGap; ring
  rw [expand]
  rcases le_total 7 t with hi | lo
  · apply gap_upper hi ht' hy
    · linarith only [sq_nonneg (t-12)]
    · linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht'), sq_nonneg (2*t-5), hi]
    · have h : 0 ≤ t-7 := sub_nonneg.mpr hi
      linarith only [pow_nonneg h 3, sq_nonneg (t-7), h]
  · apply gap_lower (sub_pos.mpr ht) (by linarith only [lo]) hzy
    · linarith only [sq_nonneg (t-4)]
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)

private lemma gap_E {x t : ℝ} (hx : 0 ≤ x) (ht' : t ≤ 14)
    (hz : 2*x ≤ (t+1)*(x+1)-(t^2+2*x+2)) :
    0 < orderGap 11 x t (t^2+2*x+2) ∧ 0 < orderGap 14 x t (t^2+2*x+2) := by
  have htx : 0 < (t-3)*x := by linarith only [hz, sq_nonneg (2*t-1)]
  have ht : 3 < t := sub_pos.mp (pos_of_mul_pos_left htx hx)
  let y := x-t-2
  have hzy : 7 ≤ (t-3)*y := by unfold y; linarith only [hz]
  have hy : 0 ≤ y :=
    (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hzy) (sub_nonneg.mpr ht.le)).le
  have he : x = y+t+2 := by unfold y; ring
  rw [he]
  exact ⟨gap_E11 ht ht' hy hzy, gap_E14 ht ht' hy hzy⟩

-- For x = s+35, set t = 14*p. Each coefficient in s is a sum
-- of nonnegative monomials in p and q = 1-p.
private lemma gap_F11 {p s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 ≤ s) :
    0 < orderGap 11 (s+35) (14*p) ((14*p)^2+4*(s+35)/3) := by
  let q := 1-p
  have hq : 0 ≤ q := sub_nonneg.mpr hp'
  have hc : 0 < 8*(261220*q^4+473155*p*q^3+1259523*p^2*q^2+922009*p^3*q+220165*p^4) := by
    rcases hp.eq_or_lt with he | h
    · have h : 0 < q := by unfold q; linarith only [he]
      positivity
    · positivity
  have expand : 9*orderGap 11 (s+35) (14*p) ((14*p)^2+4*(s+35)/3) =
      36*s^3 + (4397*q^2+5560*p*q+6455*p^2)*s^2 +
      (170549*q^3+268173*p*q^2+529791*p^2*q+160511*p^3)*s +
      8*(261220*q^4+473155*p*q^3+1259523*p^2*q^2+922009*p^3*q+220165*p^4) := by
    unfold orderGap q
    ring
  refine pos_of_mul_pos_right ?_ (show (0:ℝ) ≤ 9 by norm_num)
  rw [expand]
  exact add_pos_of_nonneg_of_pos (by positivity) hc

private lemma gap_F14 {p s : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 0 ≤ s) :
    0 < orderGap 14 (s+35) (14*p) ((14*p)^2+4*(s+35)/3) := by
  let q := 1-p
  have hq : 0 ≤ q := sub_nonneg.mpr hp'
  have hc : 0 < 112*(19361*q^4+23768*p*q^3+69147*p^2*q^2+33302*p^3*q+2519*p^4) := by
    rcases hp.eq_or_lt with he | h
    · have h : 0 < q := by unfold q; linarith only [he]
      positivity
    · positivity
  have expand : 9*orderGap 14 (s+35) (14*p) ((14*p)^2+4*(s+35)/3) =
      36*s^3 + 7*(653*q^2+718*p*q+821*p^2)*s^2 +
      (179993*q^3+224811*p*q^2+455307*p^2*q+64745*p^3)*s +
      112*(19361*q^4+23768*p*q^3+69147*p^2*q^2+33302*p^3*q+2519*p^4) := by
    unfold orderGap q
    ring
  refine pos_of_mul_pos_right ?_ (show (0:ℝ) ≤ 9 by norm_num)
  rw [expand]
  exact add_pos_of_nonneg_of_pos (by positivity) hc

lemma poly_positive (a x t H : ℝ) (ha : 11 ≤ a) (ha' : a ≤ 14)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 14)
    (hz : 2*x ≤ (t+1)*(x+1)-H)
    (hcases : H = t^2+2*x+2 ∨ (H = t^2+4*x/3 ∧ 35 ≤ x)) :
    0 < 3*H*(a+x)^2 - (H+a+x-1)*(3*a^2+3*a+(a-3)*x+a*(t+1)*(x+1)-(a-3)*H) := by
  apply gap_endpoints ha ha' hx hz
  rcases hcases with rfl | ⟨rfl, hx'⟩
  · exact gap_E hx ht' hz
  · have hp : 0 ≤ t/14 := by positivity
    have hp' : t/14 ≤ 1 := by linarith only [ht']
    have hs : 0 ≤ x-35 := sub_nonneg.mpr hx'
    rw [show x = x-35+35 by ring, show t = 14*(t/14) by ring]
    exact ⟨gap_F11 hp hp' hs, gap_F14 hp hp' hs⟩

end

section
private lemma scalar_cancel {a b d : ℝ} (hd : 0 < d) (h : d*a ≤ d*b) : a ≤ b := by
  by_contra! hba
  exact (not_le.mpr (mul_lt_mul_of_pos_left hba hd)) h

-- Eliminate M when the coefficient of the slack W is nonpositive.
private lemma scalar_j_bound {k j W K M c : ℝ} (hk : 11 ≤ k) (hj : 1 ≤ j) (hw : 0 ≤ W)
    (hM : (k-1)*M ≤ (k-1)*j+2*k+K*W)
    (hB : (8*c-5)*j+4*W ≤ M*(j-1)) (hK : K*(j-1) ≤ 4*(k-1)) :
    (8*c-5)*j ≤ (j+11/5)*(j-1) := by
  have hk' : 0 < k-1 := by linarith only [hk]
  have hj' : 0 ≤ j-1 := sub_nonneg.mpr hj
  have h₁ : 2*k ≤ (k-1)*(11/5) := by linarith only [hk]
  apply scalar_cancel hk'
  linarith only [mul_le_mul_of_nonneg_right hM hj', mul_le_mul_of_nonneg_left hB hk'.le,
    mul_le_mul_of_nonneg_right hK hw, mul_le_mul_of_nonneg_right h₁ hj']

-- First keep a uniform lower bound even if the linear term in r is negative.
private lemma scalar_small_square {j M k G r t h : ℝ}
    (hj : 10 ≤ j) (hM : M ≤ 8+5*j) (hk : k ≤ 14) (hg : 1 ≤ G) (hr : 0 ≤ r)
    (hC : t^2+2*j+G+(4*(j+1)-M-k)*r+3*(j+1)^2*r^2/j ≤ h) :
    t^2+4*j/3+1 ≤ h := by
  have hj' : 0 < j := by linarith only [hj]
  have hlin : -(28/11)*(j+1) ≤ 4*(j+1)-M-k := by linarith only [hj, hM, hk]
  have hdiv : 3*(j+1)^2*r^2/j ≤ h-(t^2+2*j+G+(4*(j+1)-M-k)*r) := by
    linarith only [hC]
  have hs := (div_le_iff₀ hj').mp hdiv
  apply scalar_cancel hj'
  linarith only [hs, mul_le_mul_of_nonneg_right hlin (mul_nonneg hr hj'.le),
    mul_le_mul_of_nonneg_right hg hj'.le, sq_nonneg (3*(j+1)*r-14/11*j), sq_nonneg j]

-- With the variance term gone, the order estimates force G to be at least two.
private lemma scalar_small_improve {j Z u h M G : ℝ}
    (hj : 10 ≤ j) (hj' : j ≤ 35) (hz : 2*j ≤ Z) (eqZ : Z = (j+1)*u-h)
    (hM : M ≤ j+11/5+11/30*(Z-2*j)) (hg : 1 ≤ G) (hjM : j ≤ M)
    (hgu : (j+1)*u ≤ (M+1)*G) (hh : (u-1)^2+2*j+G ≤ h) :
    (u-1)^2+2*j+2 ≤ h := by
  have hquad := mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hj')
  have hl : 2*(M+1) ≤ h+2*j := by
    linarith only [hM, eqZ, hh, hg, hquad, hj, hj', sq_nonneg (52*(u-1)-11*(j+1))]
  have hG : 2 ≤ G := by
    apply scalar_cancel (show 0 < M+1 by linarith only [hj, hjM])
    linarith only [hl, hz, eqZ, hgu]
  linarith only [hh, hG]

private lemma scalar_small {k K j M h G u Z r : ℝ}
    (hk : 11 ≤ k) (hk' : k ≤ 14) (heK : K = k/3) (hj : 1 ≤ j) (hjM : j ≤ M)
    (hg : 1 ≤ G) (hgu : (j+1)*u ≤ (M+1)*G) (hr : 0 ≤ r)
    (eqZ : Z = (j+1)*u-h) (hz : 2*j ≤ Z)
    (hM : (k-1)*M ≤ (k-1)*j+2*k+K*(Z-2*j))
    (hB : (8*2-5)*j+4*(Z-2*j) ≤ M*(j-1))
    (hH : (k-1)*M ≤ (2+K)*k+(K*(k+2-2)-1)*j)
    (hC : (u-1)^2+2*j+G+(4*(j+1)-M-k)*r+3*(j+1)^2*r^2/j ≤ h)
    (hC' : M+k ≤ 4*(j+1) → (u-1)^2+2*j+G ≤ h) :
    (u-1)^2+2*j+2 ≤ h ∨ (35 ≤ j ∧ (u-1)^2+4*j/3 ≤ h) := by
  have hk₁ : 0 < k-1 := by linarith only [hk]
  have hj₀ : 0 ≤ j := by linarith only [hj]
  have hrK : K ≤ 11/30*(k-1) := by linarith only [hk, heK]
  have hj₁ : 10 ≤ j := by
    by_contra! hc
    have hcoef : K*(j-1) ≤ 4*(k-1) := by
      have hK0 : 0 ≤ K := by linarith only [hk, heK]
      linarith only [mul_le_mul_of_nonneg_left hc.le hK0, hrK, hk]
    have hjb := scalar_j_bound (c := 2) hk hj (sub_nonneg.mpr hz) hM hB hcoef
    linarith only [hjb, hc, mul_le_mul_of_nonneg_right hc.le hj₀]
  have hM₁ : M ≤ 8+5*j := by
    have hh₁ : (2+K)*k ≤ 8*(k-1) := by
      have hK : 2+K ≤ 20/3 := by linarith only [heK, hk']
      linarith only [mul_le_mul_of_nonneg_right hK (show 0 ≤ k by linarith only [hk]), hk]
    have hh₂ : K*(k+2-2)-1 ≤ 5*(k-1) := by
      rw [heK]
      linarith only [hk', mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')]
    apply scalar_cancel hk₁
    linarith only [hH, hh₁, mul_le_mul_of_nonneg_right hh₂ hj₀]
  have hI := scalar_small_square hj₁ hM₁ hk' hg hr hC
  rcases le_total 35 j with hj₂ | hj₂
  · exact Or.inr ⟨hj₂, by linarith only [hI]⟩
  have hM₂ : M ≤ j+11/5+11/30*(Z-2*j) := by
    apply scalar_cancel hk₁
    linarith only [hM, hk, mul_le_mul_of_nonneg_right hrK (sub_nonneg.mpr hz)]
  have hD : M+k ≤ 4*(j+1) := by
    have hquad := mul_nonneg (sub_nonneg.mpr hj₁) (sub_nonneg.mpr hj₂)
    linarith only [hM₂, eqZ, hI, hk', hquad, hj₂, sq_nonneg (2*(u-1)-(j+1))]
  exact Or.inl (scalar_small_improve hj₁ hj₂ hz eqZ hM₂ hg hjM hgu (hC' hD))

private lemma scalar_large {k b c K j M h G u Z : ℝ}
    (hb : 4 ≤ b) (eqc : c = b-1) (eqK : K*b = k)
    (hdiv : k ≤ 4*b+2) (hdiv2 : 4*b ≤ k+1) (hK₀ : 0 ≤ K)
    (hj : 1 ≤ j) (hg : 1 ≤ G) (hz : c*j ≤ Z)
    (hM : (k-1)*M ≤ (k-1)*j+2*k+K*(Z-c*j))
    (hB : (8*c-5)*j+4*(Z-c*j) ≤ M*(j-1))
    (hH : (k-1)*M ≤ (2+K)*k+(K*(k+2-c)-1)*j)
    (hC' : M+k ≤ 2*c*(j+1) → (u-1)^2+c*j+G ≤ h) :
    1 ≤ k/14 ∧ 2*(k/14) ≤ c ∧ 3*(k/14)*K ≤ k ∧
      (u-1)^2+2*(k/14)*j+2*(k/14)^2 ≤ h := by
  have hk : 15 ≤ k := by linarith only [hb, hdiv2]
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hk₁ : 0 < k-1 := by linarith only [hk]
  have hj₀ : 0 ≤ j := by linarith only [hj]
  have hc : 3 ≤ c := by linarith only [eqc, hb]
  have hc' : k/6 ≤ c := by linarith only [eqc, hdiv, hb]
  have hK : K ≤ 9/2 := by
    apply scalar_cancel (show 0 < b by linarith only [hb])
    linarith only [eqK, hdiv, hb]
  have hj' : 12*(k/14) < j := by
    by_contra! hjs
    have hcoef : K*(j-1) ≤ 4*(k-1) := by
      linarith only [mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hj), hjs, hk]
    have hjb := scalar_j_bound (show 11 ≤ k by linarith only [hk]) hj
      (sub_nonneg.mpr hz) hM hB hcoef
    have hcf : j+6/5 ≤ 8*c-5 := by linarith only [hc', hk, hjs]
    linarith only [hjb, mul_le_mul_of_nonneg_right hcf hj₀]
  have hM' : M ≤ 7+(9/2)*j := by
    have h₁ : (2+K)*k ≤ 7*(k-1) := by
      linarith only [mul_le_mul_of_nonneg_right hK hk₀, hk]
    have h₂ : K*(k+2-c)-1 ≤ (9/2)*(k-1) := by
      have hle : k+2-c ≤ k-1 := by linarith only [hc]
      linarith only [mul_le_mul_of_nonneg_left hle hK₀,
        mul_le_mul_of_nonneg_right hK hk₁.le]
    apply scalar_cancel hk₁
    linarith only [hH, h₁, mul_le_mul_of_nonneg_right h₂ hj₀]
  have hlin : M+k ≤ 2*c*(j+1) := by
    linarith only [hM', hk, hj', mul_le_mul_of_nonneg_right hc
      (show 0 ≤ j+1 by linarith only [hj])]
  refine ⟨by linarith only [hk], by linarith only [hc', hk],
    by linarith only [mul_le_mul_of_nonneg_right hK hk₀, hk], ?_⟩
  linarith only [hC' hlin, hg, mul_le_mul_of_nonneg_right hc' hj₀,
    mul_le_mul_of_nonneg_left hj'.le hk₀, sq_nonneg k]

lemma scalar_lower (k b c K j M h G u Z r : ℝ)
    (hk : 11 ≤ k) (hb : 3 ≤ b) (eqc : c = b-1) (eqK : K*b = k)
    (hdiv : k ≤ 4*b+2) (hdiv2 : 4*b ≤ k+1) (hbint : b = 3 ∨ 4 ≤ b)
    (hj : 1 ≤ j) (hjM : j ≤ M) (hh : 1+c*j ≤ h)
    (hg : 1 ≤ G) (hgu : (j+1)*u ≤ (M+1)*G)
    (huk : u ≤ k+1) (hr : 0 ≤ r)
    (eqZ : Z = (j+1)*u-h) (hz : c*j ≤ Z)
    (hA : (k-1)*(k+M) ≤ k^2+k+(K-1)*j+K*Z)
    (hB : 4*Z+(4*c-5)*j ≤ M*(j-1))
    (hC : (u-1)^2+c*j+G+(2*c*(j+1)-M-k)*r + b*(j+1)^2*r^2/j ≤ h) :
    ∃ L : ℝ, 1 ≤ L ∧ 11*L ≤ k ∧ k ≤ 14*L ∧ 2*L ≤ c ∧ 3*L*K ≤ k ∧
      ((u-1)^2+2*L*j+2*L^2 ≤ h ∨ (35*L ≤ j ∧ (u-1)^2+4*L*j/3 ≤ h)) := by
  have hb₀ : 0 < b := by linarith only [hb]
  have hj₀ : 0 ≤ j := by linarith only [hj]
  have hK₀ : 0 ≤ K := by
    apply scalar_cancel hb₀
    linarith only [eqK, hk]
  have hkj : K*(c+1)*j = k*j := by
    rw [eqc, sub_add_cancel, eqK]
  have hM : (k-1)*M ≤ (k-1)*j+2*k+K*(Z-c*j) := by
    linarith only [hA, hkj]
  have hB' : (8*c-5)*j+4*(Z-c*j) ≤ M*(j-1) := by linarith only [hB]
  have hZmax : Z ≤ k+(k+1-c)*j := by
    linarith only [eqZ, hh, mul_le_mul_of_nonneg_left huk
      (show 0 ≤ j+1 by linarith only [hj])]
  have hH : (k-1)*M ≤ (2+K)*k+(K*(k+2-c)-1)*j := by
    linarith only [hA, mul_le_mul_of_nonneg_left hZmax hK₀]
  have hC' : M+k ≤ 2*c*(j+1) → (u-1)^2+c*j+G ≤ h := by
    intro hlin
    have hq : 0 ≤ b*(j+1)^2*r^2/j :=
      div_nonneg (mul_nonneg (mul_nonneg hb₀.le (sq_nonneg _)) (sq_nonneg _)) hj₀
    have hl : 0 ≤ 2*c*(j+1)-M-k := by linarith only [hlin]
    linarith only [hC, hq, mul_nonneg hl hr]
  rcases hbint with hb₃ | hb₄
  · have hk' : k ≤ 14 := by linarith only [hdiv, hb₃]
    have hc : c = 2 := by linarith only [eqc, hb₃]
    rw [hb₃] at eqK
    have hK : K = k/3 := by linarith only [eqK]
    rw [hc] at hz hM hB' hH hC' hC
    rw [hb₃, show (2:ℝ)*2 = 4 by norm_num] at hC
    rw [show (2:ℝ)*2 = 4 by norm_num] at hC'
    have hs := scalar_small hk hk' hK hj hjM hg hgu hr eqZ hz hM hB' hH hC hC'
    refine ⟨1, le_rfl, by linarith only [hk], by linarith only [hk'],
      by linarith only [hc], by linarith only [hK], ?_⟩
    simpa only [one_pow, mul_one] using hs
  · obtain ⟨h₁,h₂,h₃,h₄⟩ :=
      scalar_large hb₄ eqc eqK hdiv hdiv2 hK₀ hj hg hz hM hB' hH hC'
    exact ⟨k/14, h₁, by linarith only [hk], by linarith, h₂, h₃, Or.inl h₄⟩

end

section
-- The normalized lower bound stays valid after decreasing S to H.
private lemma order_lower {a x δ S H N : ℝ} (ha : 11 ≤ a) (hx : 0 ≤ x)
    (hd : δ ≤ 1) (hS : 0 < S) (hN : 0 ≤ N) (hH : 0 ≤ H) (hHS : H ≤ S)
    (hD : S*(a+x)^2 ≤ N*(S+δ*(a+x)-δ^2)) :
    H*(a+x)^2 ≤ N*(H+a+x-1) := by
  have he : S+δ*(a+x)-δ^2 ≤ S+a+x-1 := by
    have hi : 0 ≤ a+x-1-δ := by linarith only [ha, hx, hd]
    linarith only [mul_nonneg (sub_nonneg.mpr hd) hi]
  have hb := hD.trans (mul_le_mul_of_nonneg_left he hN)
  have hc : 0 ≤ N*(a+x-1)*(S-H) :=
    mul_nonneg (mul_nonneg hN (by linarith only [ha, hx])) (sub_nonneg.mpr hHS)
  by_contra! hlt
  linarith only [mul_lt_mul_of_pos_left hlt hS, mul_le_mul_of_nonneg_left hb hH, hc]

-- Replace δ by 1 and S by H. Now K has nonnegative coefficient,
-- so the inequality 3*K ≤ a gives the required upper bound.
private lemma order_normalized {a x t δ K S H W N : ℝ}
    (ha : 11 ≤ a) (ha' : a ≤ 14) (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 14)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hS : 0 < S) (hN : 0 ≤ N)
    (hK : 1 ≤ K) (hK' : 3*K ≤ a)
    (eqW : W = (x+δ)*(t+δ)-S) (hw : 2*x ≤ W)
    (hA : N-S ≤ a^2+δ*a+(K-1)*δ*x+K*W)
    (hD : S*(a+x)^2 ≤ N*(S+δ*(a+x)-δ^2))
    (hHS : H ≤ S) (hcases : H = t^2+2*x+2 ∨ (H = t^2+4*x/3 ∧ 35 ≤ x)) : False := by
  have hH : 0 ≤ H := by
    rcases hcases with rfl | ⟨rfl, _⟩ <;> positivity
  have hprod : (x+δ)*(t+δ) ≤ (x+1)*(t+1) :=
    mul_le_mul (add_le_add le_rfl hd') (add_le_add le_rfl hd') (by positivity) (by positivity)
  have hz : 2*x ≤ (t+1)*(x+1)-H := by linarith only [hw, eqW, hprod, hHS]
  have hU : 3*N ≤ 3*a^2+3*a+(a-3)*x+a*(t+1)*(x+1)-(a-3)*H := by
    have hcoef : 0 ≤ x+(t+1)*(x+1)-H := by linarith only [hx, hz]
    have hK₀ : 0 ≤ K := by linarith only [hK]
    have ha₀ : 0 ≤ a := by linarith only [ha]
    have hm := sub_nonneg.mpr hK
    rw [eqW] at hA
    linarith only [hA, mul_le_mul_of_nonneg_right hd' ha₀,
      mul_le_mul_of_nonneg_right hd' (mul_nonneg hm hx),
      mul_le_mul_of_nonneg_left hprod hK₀, mul_le_mul_of_nonneg_left hHS hm,
      mul_le_mul_of_nonneg_right hK' hcoef]
  have hL := order_lower ha hx hd' hS hN hH hHS hD
  have hpos : 0 ≤ H+a+x-1 := by linarith only [ha, hx, hH]
  have hP := poly_positive a x t H ha ha' hx ht ht' hz hcases
  linarith only [hP, hL, mul_le_mul_of_nonneg_left hU hpos]

lemma scalar_impossible (k b c K j M h G u Z r n : ℝ)
    (hk : 11 ≤ k) (hb : 3 ≤ b) (eqc : c = b-1) (eqK : K*b = k)
    (hdiv : k ≤ 4*b+2) (hdiv2 : 4*b ≤ k+1) (hbint : b = 3 ∨ 4 ≤ b)
    (hj : 1 ≤ j) (hjM : j ≤ M) (hh : 1+c*j ≤ h)
    (hg : 1 ≤ G) (hgu : (j+1)*u ≤ (M+1)*G)
    (hu : 1 ≤ u) (huk : u ≤ k+1) (hr : 0 ≤ r)
    (eqZ : Z = (j+1)*u-h) (hz : c*j ≤ Z)
    (hA1 : (k-1)*(k+M) ≤ n-h) (hA2 : n-h ≤ k^2+k+(K-1)*j+K*Z)
    (hD : h*(k+j)^2 ≤ n*(h+k+j-1))
    (hB : 4*Z+(4*c-5)*j ≤ M*(j-1))
    (hC : (u-1)^2+c*j+G+(2*c*(j+1)-M-k)*r + b*(j+1)^2*r^2/j ≤ h) : False := by
  obtain ⟨L, hL, hkL, hkL', hcL, hKL, hcases⟩ :=
    scalar_lower k b c K j M h G u Z r hk hb eqc eqK hdiv hdiv2 hbint hj hjM hh hg hgu
      huk hr eqZ hz (hA1.trans hA2) hB hC
  have hL₀ : 0 < L := by linarith only [hL]
  have hj₀ : 0 ≤ j := by linarith only [hj]
  have hh₀ : 0 < h := by
    linarith only [hh, mul_nonneg (show 0 ≤ c by linarith only [hcL, hL]) hj₀]
  have hn₀ : 0 ≤ n := by
    have hkm : 0 ≤ (k-1)*(k+M) :=
      mul_nonneg (by linarith only [hk]) (by linarith only [hk, hj, hjM])
    linarith only [hkm, hA1, hh₀]
  have hK : 1 ≤ K := by
    by_contra! hlt
    have hb₀ : 0 < b := by linarith only [hb]
    linarith only [eqK, mul_lt_mul_of_pos_right hlt hb₀, hdiv2, hk]
  let a := k/L
  let x := j/L
  let t := (u-1)/L
  let δ := 1/L
  let S := h/L^2
  let N := n/L^2
  let W := Z/L^2
  have ha : 11 ≤ a := (le_div_iff₀ hL₀).mpr hkL
  have ha' : a ≤ 14 := (div_le_iff₀ hL₀).mpr hkL'
  have hx : 0 ≤ x := div_nonneg hj₀ hL₀.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hL₀.le
  have ht' : t ≤ 14 := (div_le_iff₀ hL₀).mpr (by linarith only [huk, hkL'])
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := (div_le_iff₀ hL₀).mpr (by simpa using hL)
  have hS : 0 < S := by unfold S; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hK' : 3*K ≤ a := (le_div_iff₀ hL₀).mpr (by linarith only [hKL])
  have eqW : W = (x+δ)*(t+δ)-S := by
    unfold W x δ t S
    field_simp
    linarith only [eqZ]
  have hw : 2*x ≤ W := by
    unfold x W
    field_simp
    linarith only [hz, mul_le_mul_of_nonneg_right hcL hj₀]
  have hA' : N-S ≤ a^2+δ*a+(K-1)*δ*x+K*W := by
    unfold N S a δ x W
    field_simp
    linarith only [hA2]
  have hD' : S*(a+x)^2 ≤ N*(S+δ*(a+x)-δ^2) := by
    unfold S a x N δ
    field_simp
    linarith only [hD]
  have hnorm := fun H => order_normalized (H := H) ha ha' hx ht ht' hd hd' hS hN hK hK'
    eqW hw hA' hD'
  rcases hcases with he | ⟨hj', hf⟩
  · refine hnorm _ ?_ (Or.inl rfl)
    unfold t x S
    field_simp
    linarith only [he]
  · refine hnorm _ ?_
      (Or.inr ⟨rfl, (le_div_iff₀ hL₀).mpr hj'⟩)
    unfold t x S
    field_simp
    linarith only [hf]

end

section
private lemma high_order_bounds {α : Type} {X : Finset α} {e W : α → ℝ}
    {k b K n h j u : ℝ} (hX : (X.card : ℝ) = h) (hh : 0 < h) (hb : 0 < b)
    (eK : K*b = k) (ej : (∑ x ∈ X, e x) = h*j) (ew : (∑ x ∈ X, W x) = h*(j+1)*u)
    (hz : ∀ x ∈ X, h+(b-1)*e x ≤ W x)
    (hu : ∀ x ∈ X, b*n+(k-b)*h ≤ b*(k^2+k)+(k-b)*e x+k*W x) :
    (b-1)*j ≤ (j+1)*u-h ∧ n-h ≤ k^2+k+(K-1)*j+K*((j+1)*u-h) := by
  constructor
  · have ht : (∑ x ∈ X, (h+(b-1)*e x)) ≤ ∑ x ∈ X, W x := sum_le_sum hz
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hX, ← mul_sum, ej, ew] at ht
    apply cancel_high_factor hh
    linarith only [ht]
  · have ht : (∑ _x ∈ X, (b*n+(k-b)*h)) ≤
        ∑ x ∈ X, (b*(k^2+k)+(k-b)*e x+k*W x) := sum_le_sum hu
    rw [sum_const, nsmul_eq_mul, hX, sum_add_distrib, sum_add_distrib, sum_const,
      nsmul_eq_mul, hX, ← mul_sum, ← mul_sum, ej, ew] at ht
    have hl : b*n+(k-b)*h ≤ b*(k^2+k)+(k-b)*j+k*((j+1)*u) := by
      apply cancel_high_factor hh
      linarith only [ht]
    have hkj : K*b*j = k*j := by rw [eK]
    have hku : K*b*((j+1)*u-h) = k*((j+1)*u-h) := by rw [eK]
    apply cancel_high_factor hb
    linarith only [hl, hkj, hku]

-- Keep the order and incidence calculations over the reals after casting the input.
private lemma impossible_high_real {α : Type} [DecidableEq α]
    (G : SimpleGraph α) (thin : Thin G) (X Y A : Finset α) (F P N : α → Finset α)
    (e : α → ℝ) (k b M h : ℝ) (hk : 11 ≤ k) (hb : 3 ≤ b)
    (hdiv : k ≤ 4*b+2) (hdiv2 : 4*b ≤ k+1) (hbint : b = 3 ∨ 4 ≤ b)
    (hX : (X.card : ℝ) = h) (hh : 0 < h)
    (hd : Disjoint X Y) (hs : b*Y.card ≤ ∑ x ∈ X, e x)
    (ex : ∀ x ∈ X, ((P x).card : ℝ) = e x ∧ P x ⊆ Y ∧ ∀ y ∈ P x, G.Adj x y)
    (gx : ∀ x ∈ X, ∀ y, y ∈ F x ↔ y ∈ X ∧ G.Adj x y)
    (nx : ∀ x ∈ X, ((N x).card : ℝ) = k+e x ∧ N x ⊆ A ∧ ∀ y ∈ N x, G.Adj x y)
    (he : ∀ x ∈ X, 1 ≤ e x ∧ e x ≤ M)
    (hg : ∀ x ∈ X, 1 ≤ ((F x).card : ℝ) ∧ ((F x).card : ℝ) ≤ k+1)
    (hl : (k-1)*(k+M) ≤ A.card-h)
    (hz : ∀ x ∈ X, h+(b-1)*e x ≤ ∑ y ∈ F x, (e y+1))
    (hu : ∀ x ∈ X, b*A.card+(k-b)*h ≤
      b*(k^2+k)+(k-b)*e x+k*(∑ y ∈ F x, (e y+1))) : False := by
  let g (x : α) : ℝ := (F x).card
  let j := (∑ x ∈ X, e x)/h
  let d := (∑ x ∈ X, g x)/h
  let u := (∑ x ∈ X, g x*(e x+1))/(h*(j+1))
  let r := (∑ x ∈ X, (e x-j)^2)/(h*(j+1)^2)
  let K := k/b
  have bp : 0 < b := by linarith only [hb]
  have eK : K*b = k := div_mul_cancel₀ k bp.ne'
  have ej : (∑ x ∈ X, e x) = h*j := mean_identity hh
  have eg : (∑ x ∈ X, g x) = h*d := mean_identity hh
  have jp : 0 < j := by
    have ht : (∑ _x ∈ X, (1:ℝ)) ≤ ∑ x ∈ X, e x := sum_le_sum (fun x hx => (he x hx).1)
    rw [sum_const, nsmul_eq_mul, hX, ej] at ht
    exact zero_lt_one.trans_le (cancel_high_factor hh ht)
  have hp : 0 < j+1 := by linarith only [jp]
  have eu : (∑ x ∈ X, g x*(e x+1)) = h*(j+1)*u := mean_identity (mul_pos hh hp)
  have rp : 0 < h*(j+1)^2 := mul_pos hh (pow_pos hp 2)
  have er : (∑ x ∈ X, (e x-j)^2) = h*(j+1)^2*r := mean_identity rp
  have hr : 0 ≤ r := div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) rp.le
  obtain ⟨hj,hjM,hg₁,hgu,hu₁,huk⟩ := high_mean_bounds hX hh he hg ej eg eu
  have ew : (∑ x ∈ X, ∑ y ∈ F x, (e y+1)) = h*(j+1)*u :=
    (sum_high_neighbors G X F (fun y => e y+1) gx).trans eu
  obtain ⟨hz',hu'⟩ := high_order_bounds hX hh bp eK ej ew hz hu
  obtain ⟨hsq,hw,hD⟩ := count_columns G thin X Y A F P N g e h b j d k hX hh bp jp
    hd (hs.trans_eq ej) ex (fun x hx => ⟨rfl, gx x hx⟩) nx (fun x hx => (he x hx).1) ej eg
  obtain ⟨hh',hB,hC⟩ := incidence_bounds_weighted X e g k b (b-1) j M h d u
    ((j+1)*u-h) r rfl hX hh hj he hg ej eg eu er rfl hsq hw
  exact scalar_impossible k b (b-1) K j M h d u ((j+1)*u-h) r A.card hk hb rfl eK
    hdiv hdiv2 hbint hj hjM hh' hg₁ hgu hu₁ huk hr rfl hz' hl hu' hD hB hC

lemma impossible_high_set {α : Type} [DecidableEq α]
    (G : SimpleGraph α) (thin : Thin G) (X Y A : Finset α) (F P N : α → Finset α)
    (e : α → ℕ) (k b : ℕ) (hk : 11 ≤ k) (be : b = (k+1)/4) (ne : X.Nonempty)
    (hd : Disjoint X Y) (hs : b*Y.card ≤ ∑ x ∈ X, e x)
    (ex : ∀ x ∈ X, (P x).card = e x ∧ P x ⊆ Y ∧ ∀ y ∈ P x, G.Adj x y)
    (gx : ∀ x ∈ X, ∀ y, y ∈ F x ↔ y ∈ X ∧ G.Adj x y)
    (nx : ∀ x ∈ X, (N x).card = k+e x ∧ N x ⊆ A ∧ ∀ y ∈ N x, G.Adj x y)
    (he : ∀ x ∈ X, 1 ≤ e x)
    (hg : ∀ x ∈ X, 1 ≤ (F x).card ∧ (F x).card ≤ k+1)
    (hl : ∀ x ∈ X, X.card+(k-1)*(k+e x) ≤ A.card)
    (hz : ∀ x ∈ X, X.card+(b-1)*e x ≤ ∑ y ∈ F x, (e y+1))
    (hu : ∀ x ∈ X, b*A.card+(k-b)*X.card ≤
      b*(k^2+k)+(k-b)*e x+k*(∑ y ∈ F x, (e y+1))) : False := by
  obtain ⟨x₀,hx₀,hmax⟩ := X.exists_max_image e ne
  have hb : 3 ≤ b := by omega
  have hbint : b = 3 ∨ 4 ≤ b := by omega
  have hdiv : k ≤ 4*b+2 := by omega
  have hdiv2 : 4*b ≤ k+1 := by omega
  have hkm : (k:ℝ)-1 = ↑(k-1) := by rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hbm : (b:ℝ)-1 = ↑(b-1) := by rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  have hkb : (k:ℝ)-b = ↑(k-b) := by rw [Nat.cast_sub (by omega : b ≤ k)]
  refine impossible_high_real G thin X Y A F P N (fun x => (e x:ℝ)) k b (e x₀) X.card
    (by exact_mod_cast hk) (by exact_mod_cast hb) (by exact_mod_cast hdiv)
    (by exact_mod_cast hdiv2) (by exact_mod_cast hbint) rfl
    (by exact_mod_cast card_pos.mpr ne) hd (by exact_mod_cast hs) ?_ gx ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact ⟨by exact_mod_cast (ex x hx).1, (ex x hx).2⟩
  · intro x hx
    exact ⟨by exact_mod_cast (nx x hx).1, (nx x hx).2⟩
  · intro x hx
    exact ⟨by exact_mod_cast he x hx, by exact_mod_cast hmax x hx⟩
  · intro x hx
    exact ⟨by exact_mod_cast (hg x hx).1, by exact_mod_cast (hg x hx).2⟩
  · rw [hkm, le_sub_iff_add_le, add_comm]
    exact_mod_cast hl x₀ hx₀
  · intro x hx
    rw [hbm]
    exact_mod_cast hz x hx
  · intro x hx
    rw [hkb]
    exact_mod_cast hu x hx

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

omit [Fintype α] [DecidableEq α] in
private lemma sum_excess (B : Finset α) :
    (∑ v ∈ B, ((I v).card-k)) =
      ∑ v ∈ B.filter (fun v => k < (I v).card), ((I v).card-k) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro v hv hnot
  exact Nat.sub_eq_zero_of_le (not_lt.mp (fun h => hnot (mem_filter.mpr ⟨hv, h⟩)))

lemma local_high (t : Setting G A I k) {x : α} {S U : Finset α}
    (p : Partition G A x S U) (s : Short G A I k) (hi : k < (I x).card)
    (hk : 11 ≤ k) (X F : Finset α)
    (hx : X = A.filter (fun v => k < (I v).card))
    (hf : F = S.filter (fun v => k < (I v).card)) :
    (∃ T : Finset α, T ⊆ S ∧ T.card = (I x).card-k ∧
        ∀ z ∈ T, (I z).card + (k+1)/4 ≤ k) ∧
    (1 ≤ F.card ∧ F.card ≤ k+1) ∧
    X.card+(k-1)*(k+((I x).card-k)) ≤ A.card ∧
    X.card+((k+1)/4-1)*((I x).card-k) ≤ (∑ y ∈ F, ((I y).card-k+1)) ∧
    (k+1)/4*A.card+(k-(k+1)/4)*X.card ≤
      (k+1)/4*(k^2+k)+(k-(k+1)/4)*((I x).card-k)+k*(∑ y ∈ F, ((I y).card-k+1)) := by
  classical
  obtain ⟨f, q, hy⟩ := high_first t p s hi
  obtain ⟨Z, z_sub, z_low, zx, sz, hgk, _⟩ := both_deficits t p s hi q hy
  let e (y : α) := (I y).card-k
  have root_score : k + e x = (I x).card := by dsimp [e]; omega
  have eZ : e x ≤ Z.card := by dsimp [e]; omega
  obtain ⟨T, t_sub, t_card⟩ := exists_subset_card_eq eZ
  have f_pos : 1 ≤ F.card := by
    rw [hf]
    exact card_pos.mpr ⟨f 1, mem_filter.mpr ⟨q.first, hy⟩⟩
  have f_max : F.card ≤ k+1 := by rwa [hf]
  have high_total :=
    (p.totals (fun v => if k < (I v).card then (1:ℕ) else 0)).2
  simp only [← card_filter, if_pos hi] at high_total
  rw [← hx, ← hf] at high_total
  have q_total : (∑ y ∈ F, (e y+1)) = F.card + ∑ y ∈ F, e y := by
    rw [sum_add_distrib, ← card_eq_sum_ones, Nat.add_comm]
  have totals := p.totals (fun v => (I v).card)
  have large := t.large
  rw [totals.2, ← root_score] at large
  have near := near_count p t
  have cost := deficit_cost z_sub z_low
  rw [sum_excess, ← hf] at cost
  have bounds := order_bounds k ((k+1)/4) A.card X.card (e x) S.card U.card F.card
    (U.filter (fun v => k < (I v).card)).card (∑ v ∈ S, (I v).card)
    (∑ v ∈ U, (I v).card) Z.card (∑ v ∈ F, e v) (∑ v ∈ F, (e v+1))
    (by omega) (by omega) totals.1 high_total (by rw [root_score]; exact near.1) f_pos f_max
    q_total large near.2.1 (far_deficit t p s hi) (local_budget t p s hi) cost eZ sz
  exact ⟨⟨T, t_sub.trans z_sub, t_card, fun z hz => z_low z (t_sub hz)⟩,
    ⟨f_pos, f_max⟩, bounds⟩

lemma no_large (t : Setting G A I k) (s : Short G A I k) (hk : 11 ≤ k) : False := by
  classical
  let b := (k+1)/4
  let e (x : α) := (I x).card-k
  let X := A.filter (fun v => k < (I v).card)
  let Y := A.filter (fun v => (I v).card+b ≤ k)
  let F (x : α) := X.filter (G.Adj x)
  have x_mem (x : α) : x ∈ X ↔ x ∈ A ∧ k < (I x).card := by
    simp only [X, mem_filter]
  have y_mem (y : α) : y ∈ Y ↔ y ∈ A ∧ (I y).card+b ≤ k := by
    simp only [Y, mem_filter]
  have hdis : Disjoint X Y := disjoint_left.mpr fun v hx hy => by
    have high := ((x_mem v).mp hx).2
    have low := ((y_mem v).mp hy).2
    omega
  have y_sub : Y ⊆ A := fun y hy => ((y_mem y).mp hy).1
  have surplus : b*Y.card < ∑ x ∈ X, e x := by
    have cost := deficit_cost y_sub (fun y hy => ((y_mem y).mp hy).2)
    rw [sum_excess] at cost
    change _ + _ ≤ _ + ∑ x ∈ X, e x at cost
    have large := t.large
    omega
  have ne : X.Nonempty := by
    by_contra h
    have empty := not_nonempty_iff_eq_empty.mp h
    simp [empty] at surplus
  have rows (x : α) (hx : x ∈ X) :
      (∃ T : Finset α, T.card = e x ∧ T ⊆ Y ∧ ∀ y ∈ T, G.Adj x y) ∧
      (1 ≤ (F x).card ∧ (F x).card ≤ k+1) ∧
      X.card+(k-1)*(k+e x) ≤ A.card ∧
      X.card+(b-1)*e x ≤ (∑ y ∈ F x, (e y+1)) ∧
      b*A.card+(k-b)*X.card ≤ b*(k^2+k)+(k-b)*e x+k*(∑ y ∈ F x, (e y+1)) := by
    obtain ⟨hxA, hxhigh⟩ := (x_mem x).mp hx
    let S := A.filter (G.Adj x)
    let U := A.filter (Miss G x)
    have p : Partition G A x S U := ⟨hxA,
      fun y => by simp only [S, mem_filter], fun y => by simp only [U, mem_filter]⟩
    have f_eq : F x = S.filter (fun y => k < (I y).card) := by
      ext y
      simp only [F, X, S, mem_filter, and_assoc, and_comm]
    obtain ⟨⟨T, t_sub, t_card, low⟩, hg, hl, hz, hu⟩ :=
      local_high t p s hxhigh hk X (F x) rfl f_eq
    have t_near (y : α) (hy : y ∈ T) : y ∈ A ∧ G.Adj x y := (p.near y).mp (t_sub hy)
    have t_low : T ⊆ Y := fun y hy => (y_mem y).mpr ⟨(t_near y hy).1, low y hy⟩
    exact ⟨⟨T, t_card, t_low, fun y hy => (t_near y hy).2⟩, hg, hl, hz, hu⟩
  have pick : ∀ x ∈ X, ∃ T : Finset α, T.card = e x ∧ T ⊆ Y ∧ ∀ y ∈ T, G.Adj x y :=
    fun x hx => (rows x hx).1
  choose! P p_card p_low p_near using pick
  have e_pos (x : α) (hx : x ∈ X) : 1 ≤ e x := by
    have high := ((x_mem x).mp hx).2
    dsimp [e]
    omega
  have n_card (x : α) (hx : x ∈ X) : (I x).card = k + e x := by
    have high := ((x_mem x).mp hx).2
    dsimp [e]
    omega
  exact impossible_high_set G t.thin X Y A F P I e k b hk rfl ne hdis surplus.le
    (fun x hx => ⟨p_card x hx, p_low x hx, p_near x hx⟩)
    (fun x _ y => by simp only [F, mem_filter])
    (fun x hx => ⟨n_card x hx, t.inside x, t.choices.1 x⟩) e_pos
    (fun x hx => (rows x hx).2.1) (fun x hx => (rows x hx).2.2.1)
    (fun x hx => (rows x hx).2.2.2.1) (fun x hx => (rows x hx).2.2.2.2)

end

-- 8. Refine the count for 6 ≤ k ≤ 10 by charging the first two neighborhoods.

section
lemma group_charge {α : Type} [DecidableEq α]
    (U S W : Finset α) (D : α → Finset α) (w : α → ℕ) (k d M : ℕ) (C V : α → ℕ)
    (hs : 1 ≤ S.card) (hd : 1 ≤ d) (sub : W ⊆ U)
    (du : ∀ i ∈ S, D i ⊆ U)
    (dis : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ D i, v ∈ D j → i = j)
    (cover : ∀ v ∈ U, v ∉ W → ∃ i ∈ S, v ∈ D i)
    (floor : ∀ v ∈ U, k ≤ w v + d)
    (part : ∀ i ∈ S, M*((∑ v ∈ U \ D i, w v) + (W \ D i).card) + C i ≤
      M*(k*(U \ D i).card) + V i) :
    M*((S.card-1)*((∑ v ∈ U, w v) + W.card)) + (∑ i ∈ S, C i) ≤
      M*((S.card-1)*(k*U.card) + (d-1)*W.card) + ∑ i ∈ S, V i := by
  let B := S.biUnion D
  let E := U \ B
  let t := S.card - 1
  have ht : S.card = t+1 := by dsimp [t]; omega
  have b_sub : B ⊆ U := by
    intro v hv
    obtain ⟨i, hi, hvD⟩ := mem_biUnion.mp hv
    exact du i hi hvD
  have e_sub : E ⊆ W := by
    intro v hv
    obtain ⟨hvU, hvB⟩ := mem_sdiff.mp hv
    by_contra hvW
    obtain ⟨i, hi, hvD⟩ := cover v hvU hvW
    exact hvB (mem_biUnion.mpr ⟨i, hi, hvD⟩)
  have groups_disjoint : Set.PairwiseDisjoint (S : Set α) D := by
    intro i hi j hj hne
    exact disjoint_left.mpr (fun v hvI hvJ => hne (dis i hi j hj v hvI hvJ))
  have occurrences (f : α → ℕ) :
      (∑ i ∈ S, ∑ v ∈ U \ D i, f v) = t*(∑ v ∈ U, f v) + ∑ v ∈ E, f v := by
    have groups : (∑ i ∈ S, ∑ v ∈ D i, f v) = ∑ v ∈ B, f v := by
      rw [← sum_biUnion groups_disjoint]
    have outside : (∑ v ∈ E, f v) + (∑ v ∈ B, f v) = ∑ v ∈ U, f v :=
      sum_sdiff b_sub
    have totals : (∑ i ∈ S, ((∑ v ∈ U \ D i, f v) + ∑ v ∈ D i, f v)) =
        ∑ _ ∈ S, ∑ v ∈ U, f v :=
      sum_congr rfl (fun i hi => sum_sdiff (du i hi))
    rw [sum_add_distrib, groups, sum_const, nsmul_eq_mul, Nat.cast_id,
      ht, Nat.add_mul, Nat.one_mul] at totals
    omega
  have filter_U : U.filter (fun v => v ∈ W) = W := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
  have filter_E : E.filter (fun v => v ∈ W) = E := filter_eq_self.mpr e_sub
  have filter_group (i : α) : (U \ D i).filter (fun v => v ∈ W) = W \ D i := by
    ext v
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
  have w_counts : (∑ i ∈ S, (W \ D i).card) = t*W.card + E.card := by
    simpa only [← card_filter, filter_group, filter_U, filter_E] using
      occurrences (fun v => if v ∈ W then 1 else 0)
  have u_counts : (∑ i ∈ S, (U \ D i).card) = t*U.card + E.card := by
    simpa only [← card_eq_sum_ones] using occurrences (fun _ => 1)
  have parts := sum_le_sum part
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, occurrences w, w_counts,
      sum_add_distrib, ← mul_sum, ← mul_sum, u_counts] at parts
  let r := d - 1
  have efloor : k*E.card ≤ (∑ v ∈ E, w v) + E.card + r*W.card := by
    have ecount := Nat.mul_le_mul_left r (card_le_card e_sub)
    have z : (∑ _v ∈ E, k) ≤ (∑ v ∈ E, (w v + (1+r))) := by
      apply sum_le_sum
      intro v hv
      have := floor v (mem_sdiff.mp hv).1
      unfold r
      omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm,sum_add_distrib,sum_const,
      nsmul_eq_mul,Nat.cast_id,Nat.mul_comm E.card,Nat.add_mul,Nat.one_mul] at z
    omega
  change M*(t*_) + _ ≤ M*(t*_ + r*_) + _
  linarith only [parts,Nat.mul_le_mul_left M efloor]

lemma deep_charge {α : Type} [DecidableEq α]
    (U S W : Finset α) (D : α → Finset α) (w : α → ℕ) (k d : ℕ)
    (hs : d+1 ≤ S.card) (hd : 1 ≤ d) (sub : W ⊆ U)
    (du : ∀ i ∈ S, D i ⊆ U)
    (dis : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ D i, v ∈ D j → i = j)
    (cover : ∀ v ∈ U, v ∉ W → ∃ i ∈ S, v ∈ D i)
    (floor : ∀ v ∈ U, k ≤ w v + d)
    (part : ∀ i ∈ S, (∑ v ∈ U \ D i, w v) + (W \ D i).card ≤ k*(U \ D i).card) :
    d*(∑ v ∈ U, w v)+W.card ≤ d*(k*U.card) := by
  have base := group_charge U S W D w k d 1 (fun _ => 0) (fun _ => 0)
    (by omega) hd sub du dis cover floor (fun i hi => by simpa using part i hi)
  simp only [one_mul,sum_const_zero,add_zero] at base
  let m := S.card - 1
  let r := d - 1
  have main : m*((∑ v ∈ U, w v)+W.card) ≤ m*(k*U.card)+r*W.card := base
  have hm : 0 < m := by unfold m; omega
  have rr : (m+d*r) ≤ d*m := by
    have a : r+1 = d := by unfold r; omega
    have b := Nat.mul_le_mul_left r (show d ≤ m by unfold m; omega)
    linarith only [b,congrArg (fun v => v*m) a]
  apply Nat.le_of_mul_le_mul_left _ hm
  linarith only [Nat.mul_le_mul_left d main,Nat.mul_le_mul_right W.card rr]

end

section
lemma across_pieces {α : Type} [DecidableEq α] (G : SimpleGraph α)
    (U : Finset α) (w b : α → ℕ)
    (piece : ∀ C : Finset α, C ⊆ U → C.Nonempty →
      (∀ a ∈ C, ∀ z ∈ U, G.Adj a z → z ∈ C) →
      (∀ T : Finset α, T ⊆ C → T.Nonempty →
        (∀ a ∈ T, ∀ z ∈ C, G.Adj a z → z ∈ T) → C ⊆ T) →
      (∑ v ∈ C, w v) ≤ ∑ v ∈ C, b v) :
    (∑ v ∈ U, w v) ≤ ∑ v ∈ U, b v := by
  have result (C : Finset α) (sub : C ⊆ U)
      (cl : ∀ a ∈ C, ∀ z ∈ U, G.Adj a z → z ∈ C) :
      (∑ v ∈ C, w v) ≤ ∑ v ∈ C, b v := by
    induction C using Finset.strongInductionOn with
    | _ C ih =>
      by_cases ne : C.Nonempty
      · by_cases conn : ∀ T : Finset α, T ⊆ C → T.Nonempty →
            (∀ a ∈ T, ∀ z ∈ C, G.Adj a z → z ∈ T) → C ⊆ T
        · exact piece C sub ne cl conn
        push Not at conn
        obtain ⟨T,ts,tn,tc,notall⟩ := conn
        have left := ih T ⟨ts,notall⟩ (ts.trans sub)
          (fun a ha z hz e => tc a ha z (cl a (ts ha) z hz e) e)
        have smaller : C \ T ⊂ C := by
          refine ⟨sdiff_subset, ?_⟩
          obtain ⟨a,ha⟩ := tn
          exact fun h => (mem_sdiff.mp (h (ts ha))).2 ha
        have right := ih (C \ T) smaller (sdiff_subset.trans sub) (by
          intro a ha z hz e
          obtain ⟨ac,at'⟩ := mem_sdiff.mp ha
          exact mem_sdiff.mpr ⟨cl a ac z hz e, fun h => at' (tc z h a ac e.symm)⟩)
        rw [← sum_sdiff ts, ← sum_sdiff ts (f := b)]
        exact Nat.add_le_add right left
      · simp [not_nonempty_iff_eq_empty.mp ne]
  exact result U (Subset.refl U) (fun _ _ _ h _ => h)

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

def billed {α : Type} [DecidableEq α] (I : α → Finset α) (W : Finset α) (k : ℕ) (v : α) :=
  (I v).card + (if v ∈ W then 1 else 0) + (if k < (I v).card then 1 else 0)

variable {x y : α} {S U D W R C : Finset α} {J K : α → Finset α}

structure Second (G : SimpleGraph α) (A : Finset α) (I : α → Finset α) (k : ℕ)
    (x y : α) (S U D W R : Finset α) (J K : α → Finset α) : Prop where
  p : Partition G A x S U
  hi : k < (I x).card
  ys : y ∈ S
  memD : ∀ v, v ∈ D ↔ v ∈ U ∧ G.Adj y v
  ch : (∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)
  size : ∀ v ∈ U, J v ⊆ U ∧ (I v).card ≤ (J v).card + (if v ∈ W then 0 else 1)
  ch' : (∀ v, ∀ a ∈ K v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (K v : Set α)
  size' : ∀ v ∈ U \ D, K v ⊆ U \ D ∧ (J v).card ≤ (K v).card + (if v ∈ R then 0 else 1)
  touch : ∀ v ∈ U \ D, v ∉ R → ∃ a ∈ D, G.Adj a v

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

-- Among the choices besides a, at most one can touch x and at most one can touch z.
private lemma onward_avoid (t : Setting G A I k) {x a v z : α} {S U : Finset α}
    (p : Partition G A x S U) (six : 6 ≤ k) (ma : a ∈ A) (mv : v ∈ U)
    (av : G.Adj a v) (vz : Miss G v z) :
    ∃ w ∈ U, G.Adj v w ∧ Miss G w a ∧ Miss G w z := by
  classical
  obtain ⟨va,xv⟩ := (p.far _).mp mv
  have one : Choice G A v {a} := by
    refine ⟨singleton_subset_iff.mpr ma, ?_, ?_⟩
    · intro b hb
      rw [mem_singleton.mp hb]
      exact av.symm
    · intro b hb c hc ne
      exact (ne ((mem_singleton.mp hb).trans (mem_singleton.mp hc).symm)).elim
  obtain ⟨J,cj,sub,size⟩ := extend_choice G t.thin A v _ one _ (t.local_choice v)
  have aj : a ∈ J := sub (mem_singleton_self _)
  have row (w : α) (hw : w ∈ J.erase a) := cj.2.1 w (mem_erase.mp hw).2
  have cx := contact_card t.thin (J.erase a) row xv.2.symm
  have cz := contact_card t.thin (J.erase a) row vz.2
  by_contra no
  have cover : J.erase a ⊆ (J.erase a).filter (fun w => G.Adj w x) ∪
      (J.erase a).filter (fun w => G.Adj w z) := by
    intro w hw
    by_cases wx : G.Adj w x
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,wx⟩)
    by_cases wz : G.Adj w z
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,wz⟩)
    obtain ⟨wa,wj⟩ := mem_erase.mp hw
    have vw := row w hw
    have wu : w ∈ U := (p.far _).mpr ⟨cj.1 wj,fun h => wx h.symm,
      fun e => xv.1 (e.symm ▸ vw.symm)⟩
    exact (no ⟨w,wu,vw,⟨cj.2.2 wj aj wa,wa⟩,wz,fun e => vz.1 (e ▸ vw)⟩).elim
  have small := (card_le_card cover).trans (card_union_le _ _)
  have half := t.half v va
  have er := card_erase_add_one aj
  omega

-- An inactive member of D must meet the first vertex of the arm after y.
private lemma arm_forced_pair (t : Setting G A I k) {x y : α} {S U D C : Finset α}
    (p : Partition G A x S U) (ys : y ∈ S) (six : 6 ≤ k)
    (memD : ∀ v, v ∈ D ↔ v ∈ U ∧ G.Adj y v)
    (sub : C ⊆ U \ D)
    (cl : ∀ a ∈ C, ∀ b ∈ U \ D, G.Adj a b → b ∈ C)
    {f : ℕ → α} (q : Route G y D C f (k+1))
    {a : α} (ad : a ∈ D) (miss : ∀ v ∈ C, ¬ G.Adj a v) :
    G.Adj a (f 1) := by
  by_contra no
  obtain ⟨au,ya⟩ := (memD _).mp ad
  obtain ⟨fu,yf⟩ := (memD _).mp q.first
  have ya' := ((p.near _).mp ys).1
  have aa := ((p.far _).mp au).1
  have af : a ≠ f 1 := by
    intro e
    have h : G.Adj a (f 2) := by rw [e]; exact q.edge 1 (by omega)
    exact miss _ (q.later 2 (by omega) (by omega)) h
  obtain ⟨v,vu,av,vy⟩ := onward t p ya' au ya
  have vf : Miss G v (f 1) := by
    refine ⟨fun e => af (t.thin vy.2 av.symm ya e yf), ?_⟩
    intro e
    exact vy.1 (e.symm ▸ yf.symm)
  obtain ⟨w,wu,vw,wa,wf⟩ := onward_avoid t p six aa vu av vf
  have wy : Miss G w y := by
    refine ⟨fun e => wa.2 (t.thin vy.2 vw e.symm av.symm ya), ?_⟩
    intro e
    exact vy.1 (e ▸ vw)
  have vd : v ∈ U \ D := mem_sdiff.mpr ⟨vu,fun h => vy.1 ((memD _).mp h).2.symm⟩
  have wd : w ∈ U \ D := mem_sdiff.mpr ⟨wu,fun h => wy.1 ((memD _).mp h).2.symm⟩
  have vc : v ∉ C := fun h => miss v h av
  have wc : w ∉ C := fun h => vc (cl w h v vd vw.symm)
  have outsideC {b : α} (bd : b ∈ U \ D) (bc : b ∉ C) (c : α) (cc : c ∈ C) :
      Miss G b c := ⟨fun h => bc (cl c cc b bd h.symm),fun e => bc (e.symm ▸ cc)⟩
  have path : ChainIn G A f (k+1) := by
    refine ⟨?_,q.edge,q.skip⟩
    rintro (_|(_|i)) h
    · rw [q.src]
      exact ya'
    · exact ((p.far _).mp fu).1
    · exact ((p.far _).mp (mem_sdiff.mp (sub (q.later _ (by omega) h))).1).1
  have t1 := path.push aa (by rw [q.src]; exact ya.symm) (by
    rintro (_|(_|i)) lo hi
    · omega
    · exact ⟨no,af⟩
    · have m := q.later (i+2) (by omega) hi
      exact ⟨miss _ m,fun e => (mem_sdiff.mp (sub m)).2 (e ▸ ad)⟩)
  have t2 := t1.push (((p.far _).mp vu).1) av.symm (by
    rintro (_|(_|(_|i))) lo hi
    · omega
    · exact (show Miss G v (f 0) by rw [q.src]; exact vy)
    · exact vf
    · exact outsideC vd vc _ (q.later (i+2) (by omega) (by omega)))
  have t3 := t2.push (((p.far _).mp wu).1) vw.symm (by
    rintro (_|(_|(_|(_|i)))) lo hi
    · omega
    · exact wa
    · exact (show Miss G w (f 0) by rw [q.src]; exact wy)
    · exact wf
    · exact outsideC wd wc _ (q.later (i+2) (by omega) (by omega)))
  have := t3.bound.trans t.path
  omega

lemma arm_active (t : Setting G A I k) {x y : α} {S U D C : Finset α}
    (p : Partition G A x S U) (ys : y ∈ S) (six : 6 ≤ k)
    (memD : ∀ v, v ∈ D ↔ v ∈ U ∧ G.Adj y v)
    (sub : C ⊆ U \ D)
    (cl : ∀ a ∈ C, ∀ b ∈ U \ D, G.Adj a b → b ∈ C)
    {f : ℕ → α} (q : Route G y D C f (k+1))
    (L : Finset α) (memL : ∀ v, v ∈ L ↔ v ∈ D ∧ ∃ w ∈ C, G.Adj v w) :
    (I y).card ≤ L.card+1 := by
  obtain ⟨fu,yf⟩ := (memD _).mp q.first
  obtain ⟨fa,xf⟩ := (p.far _).mp fu
  have xy := ((p.near _).mp ys).2
  let T : Finset α := {x, f 1}
  have pair (a : α) : a ∈ T ↔ a = x ∨ a = f 1 := by simp [T]
  have ct : Choice G A y T := by
    refine ⟨?_,?_,?_⟩
    · intro a ha
      rcases (pair _).mp ha with rfl | rfl
      · exact p.root
      · exact fa
    · intro a ha
      rcases (pair _).mp ha with rfl | rfl
      · exact xy.symm
      · exact yf
    · intro a ha b hb ne
      rcases (pair _).mp ha with rfl | rfl <;> rcases (pair _).mp hb with rfl | rfl
      · exact (ne rfl).elim
      · exact xf.1
      · exact xf.symm.1
      · exact (ne rfl).elim
  obtain ⟨J,cj,tj,size⟩ := extend_choice G t.thin A y T ct _ (t.local_choice y)
  have xj : x ∈ J := tj ((pair _).mpr (Or.inl rfl))
  have fj : f 1 ∈ J := tj ((pair _).mpr (Or.inr rfl))
  have inc : J ⊆ insert x L := by
    intro a ha
    by_cases eq : a = x
    · exact mem_insert.mpr (Or.inl eq)
    have ne : x ≠ a := Ne.symm eq
    have au : a ∈ U := (p.far _).mpr ⟨cj.1 ha,cj.2.2 xj ha ne,ne⟩
    have ad : a ∈ D := (memD _).mpr ⟨au,cj.2.1 a ha⟩
    refine mem_insert.mpr (Or.inr ((memL a).mpr ⟨ad,?_⟩))
    by_contra! miss
    have af := arm_forced_pair t p ys six memD sub cl q ad miss
    exact cj.2.2 ha fj af.ne af
  exact size.trans ((card_le_card inc).trans (card_insert_le _ _))

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma next_choices (t : Setting G A I k) {x y : α} {S U D : Finset α}
    (p : Partition G A x S U) (ys : y ∈ S)
    (memD : ∀ v, v ∈ D ↔ v ∈ U ∧ G.Adj y v)
    (J : α → Finset α) (ch : ∀ v ∈ U, Choice G U v (J v)) :
    ∃ (R : Finset α) (K : α → Finset α), R ⊆ U \ D ∧
      ((∀ v, ∀ a ∈ K v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (K v : Set α)) ∧
      (∀ v ∈ U \ D, K v ⊆ U \ D ∧ (J v).card ≤ (K v).card + (if v ∈ R then 0 else 1)) ∧
      (∀ v ∈ U \ D, v ∉ R → ∃ a ∈ D, G.Adj a v) ∧
      U.card ≤ (∑ a ∈ D, (I a).card) + R.card := by
  classical
  have yA := ((p.near y).mp ys).1
  have y_not_U : y ∉ U := fun hy => ((p.far y).mp hy).2.1 ((p.near y).mp ys).2
  have u_inside {v : α} (hv : v ∈ U) : v ∈ A := ((p.far v).mp hv).1
  have d_sub : D ⊆ U := fun v hv => ((memD v).mp hv).1
  have miss_y (v : α) (hv : v ∈ U \ D) : Miss G y v := by
    obtain ⟨hvU, hvD⟩ := mem_sdiff.mp hv
    exact ⟨fun h => hvD ((memD v).mpr ⟨hvU, h⟩), fun h => y_not_U (h.symm ▸ hvU)⟩
  have restore {a v w : α} (ha : a ∈ D) (hv : v ∈ U \ D) (hw : w ∈ U \ D)
      (hav : G.Adj a v) (haw : G.Adj a w) (hvw : G.Adj v w) :
      AtLeast G (U \ D) v (J v).card := by
    have one : Choice G U v {w} := by
      refine ⟨singleton_subset_iff.mpr (mem_sdiff.mp hw).1, ?_, ?_⟩
      · intro z hz
        rw [mem_singleton.mp hz]
        exact hvw
      · intro z hz b hb hne
        exact (hne ((mem_singleton.mp hz).trans (mem_singleton.mp hb).symm)).elim
    have enough : AtLeast G U v (J v).card := ⟨J v, ch v (mem_sdiff.mp hv).1, le_rfl⟩
    obtain ⟨L, hL, wL, large⟩ := extend_choice G t.thin U v {w} one _ enough
    refine ⟨L, ⟨?_, hL.2.1, hL.2.2⟩, large⟩
    intro b hb
    refine mem_sdiff.mpr ⟨hL.1 hb, ?_⟩
    intro hbD
    have eq : b = a := t.thin (miss_y v hv).2 ((memD b).mp hbD).2 (hL.2.1 b hb)
      ((memD a).mp ha).2 hav.symm
    subst b
    exact hL.2.2 hb (wL (mem_singleton_self w)) haw.ne haw
  let R := (U \ D).filter (fun v => AtLeast G (U \ D) v (J v).card)
  have r_sub : R ⊆ U \ D := filter_subset _ _
  have bad (v : α) (hv : v ∈ U \ D) (hn : v ∉ R) : ¬ AtLeast G (U \ D) v (J v).card :=
    fun h => hn (mem_filter.mpr ⟨hv, h⟩)
  have touch (v : α) (hv : v ∈ U \ D) (hn : v ∉ R) : ∃ a ∈ D, G.Adj a v := by
    by_contra h
    have choice := ch v (mem_sdiff.mp hv).1
    apply bad v hv hn
    refine ⟨J v, ⟨?_, choice.2.1, choice.2.2⟩, le_rfl⟩
    intro a ha
    exact mem_sdiff.mpr ⟨choice.1 ha, fun haD => h ⟨a, haD, (choice.2.1 a ha).symm⟩⟩
  have rows (v : α) : ∃ L : Finset α, Choice G (U \ D) v L ∧
      (v ∈ U \ D → (J v).card ≤ L.card + (if v ∈ R then 0 else 1)) := by
    by_cases hv : v ∈ U \ D
    · by_cases hr : v ∈ R
      · obtain ⟨L, hL, large⟩ := (mem_filter.mp hr).2
        exact ⟨L, hL, fun _ => by simpa only [if_pos hr, Nat.add_zero] using large⟩
      · have choice := ch v (mem_sdiff.mp hv).1
        refine ⟨J v \ D, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro a ha
          obtain ⟨haJ, haD⟩ := mem_sdiff.mp ha
          exact mem_sdiff.mpr ⟨choice.1 haJ, haD⟩
        · exact fun a ha => choice.2.1 a (mem_sdiff.mp ha).1
        · exact fun _ ha _ hb => choice.2.2 (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
        · intro _
          have small : (J v ∩ D).card ≤ 1 := by
            apply card_le_one.mpr
            intro a ha b hb
            obtain ⟨haJ, haD⟩ := mem_inter.mp ha
            obtain ⟨hbJ, hbD⟩ := mem_inter.mp hb
            exact t.thin (miss_y v hv).2 ((memD a).mp haD).2 (choice.2.1 a haJ)
              ((memD b).mp hbD).2 (choice.2.1 b hbJ)
          have split := card_sdiff_add_card_inter (J v) D
          rw [if_neg hr]
          omega
    · exact ⟨∅, ⟨empty_subset _, by simp, by simp⟩, fun h => (hv h).elim⟩
  choose K hK size using rows
  refine ⟨R, K, r_sub, ⟨fun v => (hK v).2.1, fun v => (hK v).2.2⟩,
    fun v hv => ⟨(hK v).1, size v hv⟩, touch, ?_⟩
  let W := (U \ D) \ R
  let B (a : α) := W.filter (G.Adj a)
  have b_rem {a v : α} (hv : v ∈ B a) : v ∈ U \ D :=
    (mem_sdiff.mp (mem_filter.mp hv).1).1
  have cover : W ⊆ D.biUnion B := by
    intro v hv
    obtain ⟨hvUD, hvR⟩ := mem_sdiff.mp hv
    obtain ⟨a, ha, hav⟩ := touch v hvUD hvR
    exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hv, hav⟩⟩
  have bound : W.card ≤ ∑ a ∈ D, (B a).card := (card_le_card cover).trans card_biUnion_le
  have capacity (a : α) (ha : a ∈ D) : (B a).card + 1 ≤ (I a).card := by
    obtain ⟨haU, hya⟩ := (memD a).mp ha
    have no : y ∉ B a := fun h => y_not_U (mem_sdiff.mp (b_rem h)).1
    rw [← card_insert_of_notMem no]
    apply t.maximum a (u_inside haU)
    · intro v hv
      rcases mem_insert.mp hv with hvy | hv
      · subst v
        exact yA
      · exact u_inside (mem_sdiff.mp (b_rem hv)).1
    · intro v hv
      rcases mem_insert.mp hv with hvy | hv
      · subst v
        exact hya.symm
      · exact (mem_filter.mp hv).2
    · intro v hv w hw _ hvw
      rcases mem_insert.mp hv with hvy | hv
      · subst v
        rcases mem_insert.mp hw with hwy | hw
        · exact hvw.ne hwy.symm
        · exact (miss_y w (b_rem hw)).1 hvw
      rcases mem_insert.mp hw with hwy | hw
      · subst w
        exact (miss_y v (b_rem hv)).1 hvw.symm
      obtain ⟨hvW, hav⟩ := mem_filter.mp hv
      obtain ⟨_, haw⟩ := mem_filter.mp hw
      exact bad v (b_rem hv) (mem_sdiff.mp hvW).2
        (restore ha (b_rem hv) (b_rem hw) hav haw hvw)
  have total := sum_le_sum capacity
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one] at total
  have remaining : W.card + R.card = (U \ D).card := card_sdiff_add_card_eq_card r_sub
  have all_U := card_sdiff_add_card_eq_card d_sub
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

variable {x y : α} {S U D W R C : Finset α} {J K : α → Finset α}

lemma second_drop (t : Setting G A I k) (s : Short G A I k)
    (q : Second G A I k x y S U D W R J K)
    (sub : C ⊆ U \ D)
    (cl : ∀ a ∈ C, ∀ b ∈ U \ D, G.Adj a b → b ∈ C)
    (conn : ∀ T : Finset α, T ⊆ C → T.Nonempty →
      (∀ a ∈ T, ∀ z ∈ C, G.Adj a z → z ∈ T) → C ⊆ T)
    {a : α} (ad : a ∈ D) (B : Finset α)
    (memB : ∀ v, v ∈ B ↔ v ∈ C ∧ G.Adj a v) (ne : B.Nonempty) :
    (∑ v ∈ C \ B, billed I W k v) + ((C ∩ R) \ B).card ≤ k*(C \ B).card := by
  classical
  have hk := t.five
  have du : D ⊆ U := fun v hv => ((q.memD v).mp hv).1
  have yd (v : α) (hv : v ∈ D) : G.Adj y v := ((q.memD v).mp hv).2
  have bc : B ⊆ C := fun v hv => ((memB v).mp hv).1
  have ab (v : α) (hv : v ∈ B) : G.Adj a v := ((memB v).mp hv).2
  have near (v : α) (hv : v ∈ S) := ((q.p.near v).mp hv).2
  have far : ∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v := fun v hv => ((q.p.far v).mp hv).2
  let H := fun v => if k < (I v).card then k-1 else k
  have first := terminal_drop G (H := H) (m := 0) far near q.ys du yd (by
    intro f n _ hf src fst rest
    have route : Route G x S U f n := ⟨hf.1,hf.2,src,fst,rest⟩
    have path := route.inside q.p (Subset.refl U)
    have h0 : k < (I (f 0)).card := src.symm ▸ q.hi
    have len := s.len path h0
    by_cases he : n = k+2
    · subst n
      have last := end_low t s path h0
      rw [show k+2-1 = k+1 by omega]
      dsimp [H]
      split <;> omega
    dsimp [H]
    split <;> omega)
  have yc (v : α) (hv : v ∈ C) : ¬ G.Adj y v ∧ y ≠ v := by
    obtain ⟨vu,vd⟩ := mem_sdiff.mp (sub hv)
    exact ⟨fun e => vd ((q.memD v).mpr ⟨vu,e⟩),fun e => (far _ vu).1 (e ▸ near y q.ys)⟩
  -- Restrict the residual set to C before dropping the second vertex.
  have second := terminal_drop G (H := H) (m := 1) yc yd ad bc ab (by
    intro f n hn path src fst rest
    exact first.2 f n hn path src fst (fun i l h => sub (rest i l h)))
  have misses (v : α) (hv : v ∈ C \ B) : ¬ G.Adj a v ∧ a ≠ v := by
    obtain ⟨vc,vb⟩ := mem_sdiff.mp hv
    exact ⟨fun e => vb ((memB v).mpr ⟨vc,e⟩),fun e => (mem_sdiff.mp (sub vc)).2 (e ▸ ad)⟩
  have reach : ∀ T : Finset α, T ⊆ C \ B → T.Nonempty →
      (∀ u ∈ T, ∀ v ∈ C \ B, G.Adj u v → v ∈ T) → ∃ u ∈ B, ∃ v ∈ T, G.Adj u v := by
    intro T ts tn tc
    by_contra no
    have ct : C ⊆ T := by
      refine conn T (ts.trans sdiff_subset) tn ?_
      intro u ut v vc uv
      by_cases vb : v ∈ B
      · exact (no ⟨v,vb,u,ut,uv.symm⟩).elim
      exact tc u ut v (mem_sdiff.mpr ⟨vc,vb⟩) uv
    obtain ⟨v,vb⟩ := ne
    exact (mem_sdiff.mp (ts (ct (bc vb)))).2 vb
  have budget := terminal_sum G K t.conn t.thin q.ch' a B (C \ B) H 2 ab misses reach second.2
  rw [sdiff_union_of_subset bc] at budget
  have paid : (∑ v ∈ C \ B, ((I v).card + (if v ∈ W then 1 else 0) +
      (if v ∈ R then 1 else 0))) ≤ ∑ v ∈ C \ B, H v := by
    refine le_trans (sum_le_sum ?_) budget
    intro v hv
    have vc := (mem_sdiff.mp hv).1
    have vd := sub vc
    obtain ⟨ins,loss₂⟩ := q.size' v vd
    have loss₁ := (q.size v (mem_sdiff.mp vd).1).2
    have inside : K v ⊆ C := fun w hw => cl v vc w (ins hw) (q.ch'.1 v w hw)
    rw [inter_eq_left.mpr inside]
    by_cases vw : v ∈ W <;> by_cases vr : v ∈ R <;>
      simp only [vw,vr,if_true,if_false] at loss₁ loss₂ ⊢ <;> omega
  have saved : (∑ v ∈ C \ B, if v ∈ R then 1 else (0 : ℕ)) = ((C ∩ R) \ B).card := by
    have eqR : (C \ B).filter (fun v => v ∈ R) = (C ∩ R) \ B := by
      ext v
      simp only [mem_filter, mem_sdiff, mem_inter, and_assoc, and_comm]
    rw [← card_filter, eqR]
  have total : (∑ v ∈ C \ B, H v) +
      (∑ v ∈ C \ B, if k < (I v).card then 1 else (0 : ℕ)) = k*(C \ B).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ C \ B, k := by
        apply sum_congr rfl
        intro v _
        dsimp [H]
        split <;> omega
      _ = _ := by simp [mul_comm]
  rw [sum_add_distrib, saved] at paid
  unfold billed
  rw [sum_add_distrib]
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

variable {x y : α} {S U D W R C : Finset α} {J K : α → Finset α}

lemma no_arm_loss (t : Setting G A I k)
    (q : Second G A I k x y S U D W R J K)
    (sub : C ⊆ U \ D)
    (cl : ∀ a ∈ C, ∀ b ∈ U \ D, G.Adj a b → b ∈ C)
    (no : ¬∃ f, Route G y D C f (k+1)) :
    (k-1)/2*(∑ v ∈ C, billed I W k v) + (C ∩ R).card ≤
      (k-1)/2*(k*C.card) := by
  classical
  have hk := t.five
  have d_sub : D ⊆ U := fun a ha => ((q.memD a).mp ha).1
  have c_sub : C ⊆ U := sub.trans sdiff_subset
  have near (a : α) (ha : a ∈ D) : G.Adj y a := ((q.memD a).mp ha).2
  have far (v : α) (hv : v ∈ C) : ¬ G.Adj y v ∧ y ≠ v := by
    obtain ⟨hvU, hvD⟩ := mem_sdiff.mp (sub hv)
    have xy := ((q.p.near y).mp q.ys).2
    exact ⟨fun h => hvD ((q.memD v).mpr ⟨hvU, h⟩), fun h => ((q.p.far v).mp hvU).2.1 (h ▸ xy)⟩
  have d_ne : D.Nonempty := by
    have d_eq : D = U.filter (G.Adj y) := by
      ext v
      rw [mem_filter, q.memD]
    rw [d_eq]
    exact card_pos.mp ((by decide : 0 < 2).trans_le (near_two t q.p q.ys))
  have reach (T : Finset α) (tc : T ⊆ C) (tn : T.Nonempty)
      (closed : ∀ a ∈ T, ∀ b ∈ C, G.Adj a b → b ∈ T) : ∃ a ∈ D, ∃ b ∈ T, G.Adj a b := by
    apply next_boundary t q.p q.hi d_sub d_ne T (tc.trans sub) tn
    exact fun a ha b hb e => closed a ha b (cl a (tc ha) b hb e) e
  have terminal := terminal_sum G J t.conn t.thin q.ch y D C (fun _ => k-1) 1 near far reach (by
    intro f n _ hf h0 h1 tail
    have len : n ≤ k := by
      by_contra! h
      have le : k+1 ≤ n := by omega
      exact no ⟨f, ⟨fun i hi => hf.1 i (hi.trans_le le),
        fun i j hj hij => hf.2 i j (hj.trans_le le) hij, h0, h1,
        fun i imin imax => tail i imin (imax.trans_le le)⟩⟩
    omega)
  let m0 (v : α) := (I v).card + (if v ∈ W then 1 else 0)
  have j_sub (v : α) (hv : v ∈ C) : J v ⊆ C ∪ D := by
    intro a ha
    have haU := (q.size v (c_sub hv)).1 ha
    by_cases haD : a ∈ D
    · exact mem_union_right _ haD
    · exact mem_union_left _ (cl v hv a (mem_sdiff.mpr ⟨haU, haD⟩) (q.ch.1 v a ha))
  have paid : (∑ v ∈ C, m0 v) ≤ (k-1)*C.card := calc
    _ ≤ ∑ v ∈ C, ((J v ∩ (C ∪ D)).card + (G.dist y v - 3) + 1) := by
      apply sum_le_sum
      intro v hv
      have loss := (q.size v (c_sub hv)).2
      rw [inter_eq_left.mpr (j_sub v hv)]
      dsimp [m0]
      by_cases hw : v ∈ W <;> simp only [hw, if_true, if_false] at loss ⊢ <;> omega
    _ ≤ ∑ _ ∈ C, (k-1) := terminal
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  let d := (k-1)/2
  let high (v : α) : ℕ := if k < (I v).card then 1 else 0
  have d_le : d ≤ k := by dsimp [d]; omega
  have lower (v : α) (hv : v ∈ C) : k-d + d*high v ≤ m0 v := by
    have floor := t.half v ((q.p.far v).mp (c_sub hv)).1
    dsimp [high, d, m0]
    by_cases h : k < (I v).card <;> simp only [h, if_true, if_false, Nat.mul_one, Nat.mul_zero] <;>
      omega
  have low_sum : (k-d)*C.card + d*(∑ v ∈ C, high v) ≤ ∑ v ∈ C, m0 v := by
    have h := sum_le_sum lower
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm C.card (k-d), ← mul_sum] at h
    exact h
  have split_d : (k-d)*C.card + d*C.card = k*C.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel d_le]
  have split_one : (k-1)*C.card + C.card = k*C.card := calc
    _ = (k-1+1)*C.card := by rw [Nat.add_mul, Nat.one_mul]
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have slack : d*(∑ v ∈ C, high v) + C.card ≤ d*C.card := by
    have h := low_sum.trans paid
    omega
  have billed_eq : (∑ v ∈ C, billed I W k v) =
      (∑ v ∈ C, m0 v) + ∑ v ∈ C, high v := by
    simp only [billed, m0, high, sum_add_distrib]
  have scaled := Nat.mul_le_mul_left d paid
  have inter_le : (C ∩ R).card ≤ C.card := card_le_card inter_subset_left
  change d*(∑ v ∈ C, billed I W k v) + (C ∩ R).card ≤ d*(k*C.card)
  rw [billed_eq, Nat.mul_add]
  calc
    _ ≤ d*((k-1)*C.card) + d*C.card := by omega
    _ = _ := by rw [← Nat.mul_add, split_one]

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

variable {x y : α} {S U D W R C : Finset α} {J K : α → Finset α}

lemma component_loss (t : Setting G A I k) (s : Short G A I k)
    (q : Second G A I k x y S U D W R J K)
    (sub : C ⊆ U \ D)
    (cl : ∀ a ∈ C, ∀ b ∈ U \ D, G.Adj a b → b ∈ C)
    (conn : ∀ T : Finset α, T ⊆ C → T.Nonempty →
      (∀ a ∈ T, ∀ z ∈ C, G.Adj a z → z ∈ T) → C ⊆ T)
    (six : 6 ≤ k) (big : (k-1)/2 + 2 ≤ (I y).card) :
    (k-1)/2*(∑ v ∈ C, billed I W k v) + (C ∩ R).card ≤
      (k-1)/2*(k*C.card) := by
  classical
  by_cases yes : ∃ f, Route G y D C f (k+1)
  swap
  · exact no_arm_loss t q sub cl yes
  obtain ⟨f,r⟩ := yes
  let L := D.filter (fun a => ∃ v ∈ C, G.Adj a v)
  have active (a : α) : a ∈ L ↔ a ∈ D ∧ ∃ v ∈ C, G.Adj a v := by
    simp only [L,mem_filter]
  have count := arm_active t q.p q.ys six q.memD sub cl r L active
  let B (a : α) := C.filter (G.Adj a)
  have group (a v : α) : v ∈ B a ↔ v ∈ C ∧ G.Adj a v := by
    simp only [B,mem_filter]
  have unique (a : α) (ma : a ∈ L) (b : α) (mb : b ∈ L)
      (v : α) (va : v ∈ B a) (vb : v ∈ B b) : a = b := by
    obtain ⟨vc,av⟩ := (group _ _).mp va
    have ya := ((q.memD a).mp ((active _).mp ma).1).2
    have yb := ((q.memD b).mp ((active _).mp mb).1).2
    have vu := (mem_sdiff.mp (sub vc)).1
    have xy := ((q.p.near _).mp q.ys).2
    have ne : y ≠ v := fun eq => ((q.p.far _).mp vu).2.1 (eq ▸ xy)
    exact t.thin ne ya av.symm yb ((group _ _).mp vb).2.symm
  have cover (v : α) (vc : v ∈ C) (vr : v ∉ C ∩ R) : ∃ a ∈ L, v ∈ B a := by
    obtain ⟨a,ad,av⟩ := q.touch v (sub vc) (fun e => vr (mem_inter.mpr ⟨vc,e⟩))
    exact ⟨a,(active a).mpr ⟨ad,v,vc,av⟩,(group _ _).mpr ⟨vc,av⟩⟩
  have floor (v : α) (vc : v ∈ C) : k ≤ billed I W k v + (k-1)/2 := by
    have := t.half v ((q.p.far _).mp (mem_sdiff.mp (sub vc)).1).1
    unfold billed
    omega
  apply deep_charge C L (C ∩ R) B (billed I W k) k ((k-1)/2) (by omega)
    (by omega) inter_subset_left (fun _ _ => filter_subset _ _) unique cover floor
  intro a ha
  obtain ⟨ad,v,vc,av⟩ := (active _).mp ha
  exact second_drop t s q sub cl conn ad (B a) (group a) ⟨v,(group _ _).mpr ⟨vc,av⟩⟩

lemma label_loss (t : Setting G A I k) (s : Short G A I k)
    (q : Second G A I k x y S U D W R J K)
    (six : 6 ≤ k) (big : (k-1)/2 + 2 ≤ (I y).card) (rsub : R ⊆ U \ D) :
    (k-1)/2*(∑ v ∈ U \ D, billed I W k v) + R.card ≤
      (k-1)/2*(k*(U \ D).card) := by
  let d := (k-1)/2
  let w (v : α) := d * billed I W k v + if v ∈ R then 1 else 0
  have form (C : Finset α) : (∑ v ∈ C, w v) =
      d*(∑ v ∈ C, billed I W k v) + (C ∩ R).card := by
    have same : C.filter (fun v => v ∈ R) = C ∩ R := by
      ext v
      exact mem_filter.trans mem_inter.symm
    simp only [w,sum_add_distrib,← mul_sum,← card_filter,same]
  have bud (C : Finset α) : (∑ _v ∈ C, d*k) = d*(k*C.card) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm C.card,Nat.mul_assoc]
  have h : (∑ v ∈ U \ D, w v) ≤ ∑ _v ∈ U \ D, d*k := by
    apply across_pieces G
    intro C sub _ cl conn
    rw [form,bud]
    exact component_loss t s q sub cl conn six big
  rwa [form,bud,inter_eq_right.mpr rsub] at h

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma budget_at_label (t : Setting G A I k) (s : Short G A I k) {x y : α}
    {S U D W : Finset α} {J : α → Finset α} (p : Partition G A x S U)
    (hi : k < (I x).card) (ys : y ∈ S) (six : 6 ≤ k)
    (memD : ∀ v, v ∈ D ↔ v ∈ U ∧ G.Adj y v)
    (wu : W ⊆ U) (ch : (∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α))
    (size : ∀ v ∈ U, J v ⊆ U ∧ (I v).card ≤ (J v).card + (if v ∈ W then 0 else 1)) :
    (k-1)/2*((∑ v ∈ U \ D, ((I v).card + if k < (I v).card then 1 else 0)) +
      (W \ D).card) + U.card ≤
    (k-1)/2*(k*(U \ D).card) + ((∑ a ∈ D, (I a).card) +
      if (I y).card ≤ (k-1)/2+1 then U.card else 0) := by
  classical
  by_cases small : (I y).card ≤ (k-1)/2+1
  · rw [if_pos small]
    have bound := Nat.mul_le_mul_left ((k-1)/2) (inner_budget t p s hi ys W J wu ch size D memD)
    omega
  · have big : (k-1)/2+2 ≤ (I y).card := by omega
    obtain ⟨R, K, r_sub, k_ch, k_size, touch, capacity⟩ :=
      next_choices t p ys memD J (fun v hv => ⟨(size v hv).1, ch.1 v, ch.2 v⟩)
    have q : Second G A I k x y S U D W R J K :=
      ⟨p, hi, ys, memD, ch, size, k_ch, k_size, touch⟩
    have loss := label_loss t s q six big r_sub
    have w_filter : (U \ D).filter (fun v => v ∈ W) = W \ D := by
      ext v
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨wu h.1, h.2⟩, h.1⟩⟩
    have billed_sum : (∑ v ∈ U \ D, billed I W k v) =
        (∑ v ∈ U \ D, ((I v).card + if k < (I v).card then 1 else 0)) + (W \ D).card := by
      simp only [billed, sum_add_distrib, ← card_filter, w_filter]
      omega
    rw [billed_sum] at loss
    rw [if_neg small]
    omega

lemma total_budget (t : Setting G A I k) {x : α} {S U : Finset α}
    (p : Partition G A x S U) (s : Short G A I k) (hi : k < (I x).card)
    (six : 6 ≤ k) (B r d : ℕ) (hd : d = (k-1)/2)
    (hB : B = (S.filter (fun y => (I y).card ≤ d+1)).card)
    (hr : r = (U.filter (fun v => k < (I v).card)).card) :
    ∃ W : ℕ, S.card+U.card ≤ (∑ i ∈ S, (I i).card) + W ∧
      d*((S.card-1)*((∑ v ∈ U, (I v).card)+r+W)) + S.card*U.card ≤
        d*((S.card-1)*(k*U.card)+(d-1)*W)+k*U.card+B*U.card := by
  classical
  obtain ⟨W, J, wu, ch, size, touch, capacity⟩ := inner_choices t p
  let D (i : α) := U.filter (G.Adj i)
  let w (v : α) := (I v).card + (if k < (I v).card then 1 else 0)
  let V (i : α) := (∑ a ∈ D i, (I a).card) + if (I i).card ≤ d+1 then U.card else 0
  have hs : 1 ≤ S.card := by
    have near := (near_count p t).1
    omega
  have dp : 1 ≤ d := by omega
  have d_sub (i : α) : D i ⊆ U := filter_subset _ _
  have dis (i : α) (mi : i ∈ S) (j : α) (mj : j ∈ S)
      (v : α) (vi : v ∈ D i) (vj : v ∈ D j) : i = j := by
    obtain ⟨vu, iv⟩ := mem_filter.mp vi
    exact t.thin ((p.far _).mp vu).2.2 ((p.near _).mp mi).2 iv.symm
      ((p.near _).mp mj).2 (mem_filter.mp vj).2.symm
  have cover (v : α) (vu : v ∈ U) (vw : v ∉ W) : ∃ i ∈ S, v ∈ D i := by
    obtain ⟨i, mi, iv⟩ := touch v vu vw
    exact ⟨i, mi, mem_filter.mpr ⟨vu, iv⟩⟩
  have floor (v : α) (vu : v ∈ U) : k ≤ w v + d := by
    have h := t.half v ((p.far v).mp vu).1
    dsimp [w]
    omega
  have part (i : α) (mi : i ∈ S) :
      d*((∑ v ∈ U \ D i, w v) + (W \ D i).card) + U.card ≤
        d*(k*(U \ D i).card) + V i := by
    simpa only [hd, w, V] using
      budget_at_label t s p hi mi six (D := D i) (fun _ => mem_filter) wu ch size
  have total := group_charge U S W D w k d d (fun _ => U.card) V hs dp wu
    (fun i _ => d_sub i) dis cover floor part
  have group_disjoint : Set.PairwiseDisjoint (S : Set α) D := by
    intro i mi j mj ne
    exact disjoint_left.mpr (fun v vi vj => ne (dis i mi j mj v vi vj))
  have group_sub : S.biUnion D ⊆ U := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
    exact d_sub i hvi
  have group_bound : (∑ i ∈ S, ∑ a ∈ D i, (I a).card) ≤ k*U.card := calc
    _ = ∑ a ∈ S.biUnion D, (I a).card := (sum_biUnion group_disjoint).symm
    _ ≤ ∑ a ∈ U, (I a).card :=
      sum_le_sum_of_subset_of_nonneg group_sub (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by have h := far_deficit t p s hi; omega
  have v_bound : (∑ i ∈ S, V i) ≤ k*U.card+B*U.card := calc
    _ = (∑ i ∈ S, ∑ a ∈ D i, (I a).card) + B*U.card := by
      unfold V
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← hB]
    _ ≤ _ := Nat.add_le_add_right group_bound _
  refine ⟨W.card, capacity, ?_⟩
  unfold w at total
  rw [sum_add_distrib, ← card_filter, ← hr, sum_const, smul_eq_mul] at total
  omega

end

section
lemma second_saving (k d s B e N L W : ℕ)
    (ks : 6 ≤ k) (dk : d = (k-1)/2) (se : k+e ≤ s)
    (order : (k-1)*s+L ≤ N+e)
    (budget : d*((s-1)*W) + s*N ≤ d*((s-1)*L+(d-1)*W)+k*N+B*N) :
    40*s+10*min W (2*L) ≤ 40*k+40*B+20*L+e := by
  by_cases low : s ≤ k+B
  · omega
  let z := s-(k+B)
  let m := s-1
  have sz : s = k+B+z := by unfold z; omega
  have sm : s = m+1 := by unfold m; omega
  have em : e ≤ m := by omega
  have dm : 2*(d-1) ≤ m := by omega
  have zm : z ≤ m := by omega
  have b : d*m*W + 2*z*N ≤ 2*(d*m)*L := by
    change d*(m*W) + _ ≤ d*(m*L+(d-1)*W)+_+_ at budget
    rw [sz] at budget
    linarith only [budget, Nat.mul_le_mul_left d (Nat.mul_le_mul_right W dm)]
  have pos : 0 < d*m := Nat.mul_pos (by omega) (by omega)
  by_cases six : k = 6
  · have h : 4*m ≤ N := by
      rw [six] at order
      omega
    rw [show d = 2 by omega] at b
    have h' : 2*m*(4*z+W) ≤ 2*m*(2*L) := by
      linarith only [b, Nat.mul_le_mul_left z h]
    rw [show d = 2 by omega] at pos
    have := Nat.le_of_mul_le_mul_left h' pos
    omega
  have g : 3*m ≤ d*m := Nat.mul_le_mul_right _ (by omega)
  have g' : 3*e ≤ d*m := by omega
  have g₀ : 2*d*m+L ≤ N+e := by
    have b₀ := Nat.mul_le_mul (show 2*d ≤ k-1 by omega) (show m ≤ s by omega)
    omega
  have g₁ : d*m*(4*z+W) + 2*z*L ≤ d*m*(2*L) + 2*z*e := by
    linarith only [b,Nat.mul_le_mul_left z g₀]
  by_cases good : 4*z+W ≤ 2*L
  · omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 2*L ≤ 4*z+W by omega)
  rw [hu] at g₁
  have g₂ : d*m*u+4*z*z ≤ 2*z*e+z*u := by
    linarith only [g₁,Nat.mul_le_mul_left z (show 4*z ≤ 2*L+u by omega)]
  have sq : 21*z*e ≤ 3*e*e+40*z*z := by
    linarith only [two_mul_le_add_sq (2*e) (7*z), Nat.zero_le (z*z)]
  by_contra bad
  have less : e < 10*u := by omega
  have strong := Nat.mul_lt_mul_of_pos_left less (show 0 < d*m-z by omega)
  rw [Nat.sub_mul (d*m) z e, Nat.sub_mul (d*m) z (10*u)] at strong
  have mul₀ := Nat.mul_le_mul_right e (show z ≤ d*m by omega)
  have mul₁ := Nat.mul_le_mul_right (10*u) (show z ≤ d*m by omega)
  have h' : d*m*e + z*(10*u) < d*m*(10*u)+z*e := by omega
  linarith only [h',g₂,sq,Nat.mul_le_mul_right e g']

lemma tight_order (k d n h e s N g r a b B W T Q P : ℕ)
    (ks : 6 ≤ k) (dk : d = (k-1)/2) (hn : n = 1+s+N) (hh : h = 1+g+r)
    (se : k+e ≤ s) (hg : 1 ≤ g) (hgk : g ≤ k+1)
    (large : k*n < k+e+a+b) (near : a ≤ s+N) (far : b+r ≤ k*N)
    (pay : s+N+2*(b+r) ≤ a+2*(k*N))
    (co : s+N ≤ a+W)
    (budget : d*((s-1)*(b+r+W)) + s*N ≤ d*((s-1)*(k*N)+(d-1)*W)+k*N+B*N)
    (cost : a+g+2*e+2*B+P ≤ k*s+Q+T)
    (more : (k-4)*s ≤ (k-4)*(k+1+e)+3*P) :
    h+(k-1)*(k+e) ≤ n ∧ 20*h+59*e ≤ 20*(Q+T) ∧
    10*n+20*h+40+79*e ≤ 10*(k^2+k)+10*k*e+30*(Q+T) := by
  have ll : k*s+k*N+1 ≤ e+a+b := by
    rw [hn,Nat.mul_add,Nat.mul_add,mul_one] at large
    omega
  let L := k*N-(b+r)
  have hL : k*N = b+r+L := by unfold L; omega
  have lower := Nat.mul_le_mul_left k se
  have hkp := Nat.mul_le_mul_right s (show 1 ≤ k by omega)
  rw [one_mul] at hkp
  have order : (k-1)*s+L ≤ N+e := by
    rw [Nat.sub_mul,one_mul]
    omega
  have z : d*((s-1)*W)+s*N ≤ d*((s-1)*L+(d-1)*W)+k*N+B*N := by
    rw [hL] at budget
    rw [hL]
    linarith only [budget]
  have paid := second_saving k d s B e N L W ks dk se order z
  have cap : s+N ≤ a+min W (2*L) := by omega
  have c : 20*h+59*e ≤ 20*(Q+T) := by omega
  refine ⟨?_,c,?_⟩
  · have hk := Nat.mul_le_mul_right (k+e) (show 1 ≤ k by omega)
    rw [one_mul] at hk
    rw [Nat.sub_mul,one_mul]
    omega
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    have h : (k-4)*s ≤ (k-4)*(k+1+e)+3*P := more
    rw [hv,show 4+v-4 = v by omega] at h
    rw [hv] at ll cost hL paid ⊢
    linarith only [ll,cost,h,hn,hh,hg,cap,paid,hL,
      Nat.zero_le B,Nat.zero_le P]

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma chosen_cost (t : Setting G A I k) (six : 6 ≤ k) (ten : k ≤ 10)
    (S Z T : Finset α) (sa : S ⊆ A) (sub : Z ⊆ S)
    (low : ∀ z ∈ Z, (I z).card+2 ≤ k) (ts : T ⊆ Z) (sz : S.card ≤ k+1+Z.card)
    (F : Finset α) (hf : F = S.filter (fun v => k < (I v).card)) :
    ∃ P : ℕ,
      (∑ v ∈ S, (I v).card)+F.card+2*T.card+
        2*(S.filter (fun v => (I v).card ≤ (k-1)/2+1)).card+P ≤
        k*S.card+(∑ y ∈ F, ((I y).card-k+1))+
          (T.filter (fun v => k = 7 ∧ (I v).card = 4)).card ∧
      (k-4)*S.card ≤ (k-4)*(k+1+T.card)+3*P := by
  classical
  let c : ℕ := if k = 7 then 1 else 2
  let H := T.filter (fun v => k = 7 ∧ (I v).card = 4)
  have c_le : c ≤ 2 := by dsimp [c]; split <;> omega
  have point (v : α) (hv : v ∈ S) :
      (I v).card + (if k < (I v).card then 1 else 0) +
        (if v ∈ T then 2 else 0) + (if (I v).card ≤ (k-1)/2+1 then 2 else 0) +
        (if v ∈ Z \ T then c else 0) ≤
        k + (if k < (I v).card then (I v).card-k+1 else 0) + (if v ∈ H then 1 else 0) := by
    have half := t.half v (sa hv)
    have minimum (h : (I v).card ≤ (k-1)/2+1) :
        (k = 7 ∧ (I v).card = 4) ∨ (k = 9 ∧ (I v).card = 5) := by omega
    by_cases hvT : v ∈ T
    · have score := low v (ts hvT)
      have not_high : ¬ k < (I v).card := by omega
      have not_rest : v ∉ Z \ T := fun h => (mem_sdiff.mp h).2 hvT
      by_cases hm : (I v).card ≤ (k-1)/2+1
      · rcases minimum hm with ⟨hk, hc⟩ | ⟨hk, hc⟩ <;>
          simp [H, hvT, not_rest, hk, hc]
      · simp [H, hvT, not_high, not_rest, hm]; omega
    · by_cases hvZ : v ∈ Z \ T
      · have score := low v (mem_sdiff.mp hvZ).1
        have not_high : ¬ k < (I v).card := by omega
        by_cases hm : (I v).card ≤ (k-1)/2+1
        · rcases minimum hm with ⟨hk, hc⟩ | ⟨hk, hc⟩ <;>
            simp [H, hvT, hvZ, hk, hc, c]
        · simp [H, hvT, hvZ, not_high, hm]; omega
      · by_cases high : k < (I v).card
        · have not_min : ¬ (I v).card ≤ (k-1)/2+1 := by omega
          simp [H, hvT, hvZ, high, not_min]; omega
        · by_cases hm : (I v).card ≤ (k-1)/2+1 <;>
            simp [H, hvT, hvZ, high, hm] <;> omega
  have charge (Q : Finset α) (qs : Q ⊆ S) (m : ℕ) :
      (∑ v ∈ S, if v ∈ Q then m else 0) = m*Q.card := by
    have filtered : S.filter (fun v => v ∈ Q) = Q := by
      ext v
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨qs h, h⟩⟩
    rw [← sum_filter, filtered, sum_const, smul_eq_mul, Nat.mul_comm]
  have min_sum : (∑ v ∈ S, if (I v).card ≤ (k-1)/2+1 then (2:ℕ) else 0) =
      2*(S.filter (fun v => (I v).card ≤ (k-1)/2+1)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
  refine ⟨c*(Z \ T).card, ?_, ?_⟩
  · have total := sum_le_sum point
    have h_sub : H ⊆ S := (filter_subset _ _).trans (ts.trans sub)
    have rest_sub : Z \ T ⊆ S := sdiff_subset.trans sub
    simp only [sum_add_distrib] at total
    rw [charge T (ts.trans sub), charge (Z \ T) rest_sub, min_sum,
      charge H h_sub, Nat.one_mul, ← card_filter, ← hf, ← sum_filter, ← hf,
      sum_const, smul_eq_mul, Nat.mul_comm S.card k] at total
    exact total
  · have parts := card_sdiff_add_card_eq_card ts
    have s_bound : S.card ≤ k+1+T.card+(Z \ T).card := by omega
    have coeff : k-4 ≤ 3*c := by dsimp [c]; split <;> omega
    calc
      _ ≤ (k-4)*(k+1+T.card+(Z \ T).card) := Nat.mul_le_mul_left (k-4) s_bound
      _ = (k-4)*(k+1+T.card)+(k-4)*(Z \ T).card := by rw [Nat.mul_add]
      _ ≤ _ := by
        simpa only [Nat.mul_assoc] using
          Nat.add_le_add_left (Nat.mul_le_mul_right (Z \ T).card coeff) ((k-4)*(k+1+T.card))

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma local_middle (t : Setting G A I k) {x : α} {S U : Finset α}
    (p : Partition G A x S U) (s : Short G A I k) (hi : k < (I x).card)
    (six : 6 ≤ k) (ten : k ≤ 10) (X F : Finset α)
    (hx : X = A.filter (fun v => k < (I v).card))
    (hf : F = S.filter (fun v => k < (I v).card)) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = (I x).card-k ∧ (∀ z ∈ T, (I z).card+2 ≤ k) ∧
      (1 ≤ F.card ∧ F.card ≤ k+1) ∧
      X.card+(k-1)*(k+((I x).card-k)) ≤ A.card ∧
      20*X.card+59*((I x).card-k) ≤ 20*((∑ y ∈ F, ((I y).card-k+1))+
        (T.filter (fun v => k = 7 ∧ (I v).card = 4)).card) ∧
      10*A.card+20*X.card+40+79*((I x).card-k) ≤ 10*(k^2+k)+10*k*((I x).card-k)+
        30*((∑ y ∈ F, ((I y).card-k+1))+(T.filter (fun v => k = 7 ∧ (I v).card = 4)).card) := by
  classical
  obtain ⟨f, q, hy⟩ := high_first t p s hi
  obtain ⟨Z, z_sub, _, zx, sz, hgk, z_low⟩ := both_deficits t p s hi q hy
  let e := (I x).card-k
  let d := (k-1)/2
  let B := (S.filter (fun y => (I y).card ≤ d+1)).card
  let r := (U.filter (fun v => k < (I v).card)).card
  have root_score : k + e = (I x).card := by dsimp [e]; omega
  have eZ : e ≤ Z.card := by dsimp [e]; omega
  obtain ⟨T, t_sub, t_card⟩ := exists_subset_card_eq eZ
  have f_pos : 1 ≤ F.card := by
    rw [hf]
    exact card_pos.mpr ⟨f 1, mem_filter.mpr ⟨q.first, hy⟩⟩
  have f_max : F.card ≤ k+1 := by rwa [hf]
  have high_total :=
    (p.totals (fun v => if k < (I v).card then (1:ℕ) else 0)).2
  simp only [← card_filter, if_pos hi] at high_total
  rw [← hx, ← hf] at high_total
  have totals := p.totals (fun v => (I v).card)
  have large := t.large
  rw [totals.2, ← root_score] at large
  have near := near_count p t
  obtain ⟨W, co, budget⟩ := total_budget t p s hi six B r d rfl rfl rfl
  obtain ⟨P, cost, more⟩ := chosen_cost t six ten S Z T (fun v hv => ((p.near v).mp hv).1)
    z_sub (z_low six) t_sub sz F hf
  rw [t_card] at cost more
  have bounds := tight_order k d A.card X.card e S.card U.card F.card r
    (∑ v ∈ S, (I v).card) (∑ v ∈ U, (I v).card) B W
    (T.filter (fun v => k = 7 ∧ (I v).card = 4)).card (∑ y ∈ F, ((I y).card-k+1)) P
    six rfl totals.1 high_total (by rw [root_score]; exact near.1) f_pos f_max
    large near.2.1 (far_deficit t p s hi) (local_budget t p s hi) co budget cost more
  exact ⟨T, t_sub.trans z_sub, t_card, fun z hz => z_low six z (t_sub hz),
    ⟨f_pos, f_max⟩, bounds⟩

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma low_columns (t : Setting G A I k) (X Y : Finset α)
    (hx : X = A.filter (fun v => k < (I v).card))
    (hy : Y = A.filter (fun v => (I v).card+2 ≤ k)) (P : α → Finset α)
    (hp : ∀ x ∈ X, P x ⊆ Y ∧ ∀ y ∈ P x, G.Adj x y) :
    8*Y.card+(∑ x ∈ X, ((P x).filter (fun y => k = 7 ∧ (I y).card = 4)).card) ≤
      4*(∑ x ∈ X, ((I x).card-k)) := by
  classical
  let R := Y.filter (fun v => k = 7 ∧ (I v).card = 4)
  have x_mem (v : α) : v ∈ X ↔ v ∈ A ∧ k < (I v).card := by rw [hx, mem_filter]
  have y_mem (v : α) : v ∈ Y ↔ v ∈ A ∧ (I v).card+2 ≤ k := by rw [hy, mem_filter]
  have r_mem (v : α) : v ∈ R ↔ v ∈ Y ∧ k = 7 ∧ (I v).card = 4 := by
    simp only [R, mem_filter]
  have x_sub : X ⊆ A := fun v hv => ((x_mem v).mp hv).1
  have y_sub : Y ⊆ A := fun v hv => ((y_mem v).mp hv).1
  have r_sub : R ⊆ A := (filter_subset _ _).trans y_sub
  have filtered {B : Finset α} (sub : B ⊆ A) : A.filter (fun v => v ∈ B) = B := by
    ext v
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
  have balance : 2*Y.card+R.card ≤ ∑ v ∈ X, ((I v).card-k) := by
    have per_vertex (v : α) (hv : v ∈ A) :
        (I v).card + (if v ∈ Y then 2 else 0) + (if v ∈ R then 1 else 0) ≤
          k + (if v ∈ X then (I v).card-k else 0) := by
      by_cases hvR : v ∈ R
      · obtain ⟨hvY, hk, hcard⟩ := (r_mem v).mp hvR
        simp [hvR, hvY, hk, hcard]
      · by_cases hvY : v ∈ Y
        · have low := ((y_mem v).mp hvY).2
          simp only [if_pos hvY, if_neg hvR, Nat.add_zero]
          omega
        · simp only [if_neg hvY, if_neg hvR, Nat.add_zero]
          by_cases hvX : v ∈ X
          · have high := ((x_mem v).mp hvX).2
            rw [if_pos hvX]
            omega
          · have nhigh : ¬ k < (I v).card := fun h => hvX ((x_mem v).mpr ⟨hv, h⟩)
            rw [if_neg hvX, Nat.add_zero]
            omega
    have total := sum_le_sum per_vertex
    simp only [sum_add_distrib] at total
    rw [← sum_filter, filtered y_sub, sum_const, smul_eq_mul, Nat.mul_comm Y.card 2,
      ← card_filter, filtered r_sub, ← sum_filter, filtered x_sub,
      sum_const, smul_eq_mul, Nat.mul_comm A.card k] at total
    have large := t.large
    omega
  let N (y : α) := X.filter (fun x => y ∈ P x)
  have row (x : α) (hxX : x ∈ X) :
      (P x).filter (fun y => k = 7 ∧ (I y).card = 4) = R.filter (fun y => y ∈ P x) := by
    ext y
    simp only [R, mem_filter]
    exact ⟨fun h => ⟨⟨(hp x hxX).1 h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have incidences : (∑ x ∈ X, ((P x).filter (fun y => k = 7 ∧ (I y).card = 4)).card) =
      ∑ y ∈ R, (N y).card := calc
    _ = ∑ x ∈ X, (R.filter (fun y => y ∈ P x)).card :=
      sum_congr rfl (fun x hxX => congrArg Finset.card (row x hxX))
    _ = _ := by simp only [N, card_filter]; exact sum_comm
  have column (y : α) (hyR : y ∈ R) : (N y).card ≤ 4 := by
    obtain ⟨hyY, hk, hcard⟩ := (r_mem y).mp hyR
    have ya := y_sub hyY
    have independent := (odd_minimum t (by omega : k % 2 = 1) ya
      (by omega : (I y).card ≤ k/2+1)).1
    have neighbor (x : α) (hxN : x ∈ N y) : x ∈ A ∧ G.Adj y x := by
      obtain ⟨hxX, hxy⟩ := mem_filter.mp hxN
      exact ⟨x_sub hxX, ((hp x hxX).2 y hxy).symm⟩
    rw [← hcard]
    refine t.maximum y ya (N y) (fun x hxN => (neighbor x hxN).1) (fun x hxN => (neighbor x hxN).2) ?_
    intro a ha b hb _
    obtain ⟨haA, hya⟩ := neighbor a ha
    obtain ⟨hbA, hyb⟩ := neighbor b hb
    exact independent a haA b hbA hya hyb
  have incidence_bound : (∑ y ∈ R, (N y).card) ≤ 4*R.card := calc
    _ ≤ ∑ _y ∈ R, 4 := sum_le_sum column
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  rw [incidences]
  omega

end

-- 9. At k = 5 first force excess at least three, then use three spare neighbors.

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

variable {x y : α} {S U D W R C : Finset α} {J K : α → Finset α}

lemma component_cap (t : Setting G A I k)
    (q : Second G A I k x y S U D W R J K)
    (sub : C ⊆ U \ D)
    (cl : ∀ a ∈ C, ∀ b ∈ U \ D, G.Adj a b → b ∈ C)
    {a : α} (ad : a ∈ D) (B : Finset α) (memB : ∀ v, v ∈ B ↔ v ∈ C ∧ G.Adj a v) :
    (∑ v ∈ B, billed I W k v) ≤ C.card+2*B.card := by
  classical
  have bs : B ⊆ C := fun v mv => ((memB v).mp mv).1
  have ae : ∀ v ∈ B, G.Adj a v := fun v mv => ((memB v).mp mv).2
  have miss : a ∉ C := fun m => (mem_sdiff.mp (sub m)).2 ad
  have once := incoming G J t.thin q.ch ae
    (show a ∉ C \ B from fun m => miss (mem_sdiff.mp m).1)
  have per (v : α) (mv : v ∈ B) :
      billed I W k v ≤ (J v ∩ (C \ B)).card + 3 := by
    obtain ⟨vu,vd⟩ := mem_sdiff.mp (sub (bs mv))
    have ya := ((q.memD a).mp ad).2
    have ne : y ≠ v := fun e => ((q.p.far _).mp vu).2.1
      (e ▸ ((q.p.near _).mp q.ys).2)
    have localone : (J v ∩ (D ∪ B)).card ≤ 1 := by
      apply localOne G J t.thin q.ch (ae _ mv)
      intro b mb vb
      rcases mem_union.mp mb with md|mb
      · exact .inl (t.thin ne ((q.memD b).mp md).2 vb ya (ae v mv).symm)
      · exact .inr (ae _ mb)
    obtain ⟨ju,loss⟩ := q.size v vu
    have cover : J v ⊆ (J v ∩ (D ∪ B)) ∪ (J v ∩ (C \ B)) := by
      intro b mb
      by_cases bd : b ∈ D
      · exact mem_union_left _ (mem_inter.mpr ⟨mb,mem_union_left _ bd⟩)
      by_cases bb : b ∈ B
      · exact mem_union_left _ (mem_inter.mpr ⟨mb,mem_union_right _ bb⟩)
      have bc := cl v (bs mv) b (mem_sdiff.mpr ⟨ju mb,bd⟩) (q.ch.1 v b mb)
      exact mem_union_right _ (mem_inter.mpr ⟨mb,mem_sdiff.mpr ⟨bc,bb⟩⟩)
    have l := (card_le_card cover).trans (card_union_le _ _)
    unfold billed
    by_cases h : v ∈ W <;> simp only [h,if_true,if_false] at loss ⊢ <;> split <;> omega
  have h := sum_le_sum per
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm B.card] at h
  have card := card_sdiff_add_card_eq_card bs
  omega

lemma component_five (t : Setting G A I k) (s : Short G A I k)
    (q : Second G A I k x y S U D W R J K)
    (sub : C ⊆ U \ D)
    (cl : ∀ a ∈ C, ∀ b ∈ U \ D, G.Adj a b → b ∈ C)
    (conn : ∀ T : Finset α, T ⊆ C → T.Nonempty →
      (∀ a ∈ T, ∀ z ∈ C, G.Adj a z → z ∈ T) → C ⊆ T) (ne : C.Nonempty) (five : k = 5) :
    (U.card+2)*(∑ v ∈ C, billed I W k v) + (C ∩ R).card ≤
      (U.card+2)*(k*C.card) := by
  classical
  let L := D.filter (fun a => ∃ v ∈ C, G.Adj a v)
  have active (a : α) : a ∈ L ↔ a ∈ D ∧ ∃ v ∈ C, G.Adj a v := by
    simp only [L,mem_filter]
  let B (a : α) := C.filter (G.Adj a)
  have group (a v : α) : v ∈ B a ↔ v ∈ C ∧ G.Adj a v := by
    simp only [B,mem_filter]
  have unique (a : α) (ma : a ∈ L) (b : α) (mb : b ∈ L)
      (v : α) (va : v ∈ B a) (vb : v ∈ B b) : a = b := by
    obtain ⟨vc,av⟩ := (group _ _).mp va
    have ya := ((q.memD a).mp ((active _).mp ma).1).2
    have yb := ((q.memD b).mp ((active _).mp mb).1).2
    have vu := (mem_sdiff.mp (sub vc)).1
    have xy := ((q.p.near _).mp q.ys).2
    have ne : y ≠ v := fun eq => ((q.p.far _).mp vu).2.1 (eq ▸ xy)
    exact t.thin ne ya av.symm yb ((group _ _).mp vb).2.symm
  have cover (v : α) (vc : v ∈ C) (vr : v ∉ C ∩ R) : ∃ a ∈ L, v ∈ B a := by
    obtain ⟨a,ad,av⟩ := q.touch v (sub vc) (fun e => vr (mem_inter.mpr ⟨vc,e⟩))
    exact ⟨a,(active a).mpr ⟨ad,v,vc,av⟩,(group _ _).mpr ⟨vc,av⟩⟩
  have floor (v : α) (vc : v ∈ C) : k ≤ billed I W k v + (k-1)/2 := by
    have := t.half v ((q.p.far _).mp (mem_sdiff.mp (sub vc)).1).1
    unfold billed
    omega
  by_cases many : 3 ≤ L.card
  · have paid : (k-1)/2*(∑ v ∈ C, billed I W k v)+(C ∩ R).card ≤
        (k-1)/2*(k*C.card) := by
      apply deep_charge C L (C ∩ R) B (billed I W k) k ((k-1)/2) (by omega)
        (by omega) inter_subset_left (fun _ _ => filter_subset _ _) unique cover floor
      intro a ha
      obtain ⟨ad,v,vc,av⟩ := (active _).mp ha
      exact second_drop t s q sub cl conn ad (B a) (group a) ⟨v,(group _ _).mpr ⟨vc,av⟩⟩
    rw [five] at paid ⊢
    have tot : (∑ v ∈ C, billed I W 5 v) ≤ 5*C.card := by omega
    linarith only [paid,Nat.mul_le_mul_left U.card tot]
  have du : D ⊆ U := fun a ma => ((q.memD a).mp ma).1
  have dne : D.Nonempty := by
    have eq : D = U.filter (G.Adj y) := by
      ext v
      rw [q.memD,mem_filter]
    rw [eq]
    exact card_pos.mp ((by decide : 0 < 2).trans_le (near_two t q.p q.ys))
  obtain ⟨a,ad,v,vc,av⟩ := next_boundary t q.p q.hi du dne C sub ne cl
  have ln : L.Nonempty := ⟨a,(active a).mpr ⟨ad,v,vc,av⟩⟩
  obtain ⟨b,bl,mx⟩ := L.exists_max_image (fun a => (B a).card) ln
  obtain ⟨bd,u,uc,bu⟩ := (active b).mp bl
  have np : (B b).Nonempty := ⟨u,(group b u).mpr ⟨uc,bu⟩⟩
  have bs : B b ⊆ C := filter_subset _ _
  have coverC : C ⊆ L.biUnion B ∪ ((C ∩ R) \ B b) := by
    intro w wc
    by_cases m : w ∈ B b
    · exact mem_union_left _ (mem_biUnion.mpr ⟨b,bl,m⟩)
    by_cases wr : w ∈ C ∩ R
    · exact mem_union_right _ (mem_sdiff.mpr ⟨wr,m⟩)
    exact mem_union_left _ (mem_biUnion.mpr (cover w wc wr))
  have small : (L.biUnion B).card ≤ 2*(B b).card := by
    apply card_biUnion_le.trans
    have size := sum_le_sum mx
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at size
    exact size.trans (Nat.mul_le_mul_right _ (by omega))
  have length := (card_le_card coverC).trans (card_union_le _ _)
  have cap := component_cap t q sub cl bd (B b) (group b)
  have loss := second_drop t s q sub cl conn bd (B b) (group b) np
  have sums := sum_sdiff bs (f := billed I W k)
  have cards := card_sdiff_add_card_eq_card bs
  have one := card_pos.mpr np
  have strict : (∑ v ∈ C, billed I W k v) + 1 ≤ k*C.card := by
    rw [five] at loss cap sums ⊢
    omega
  have subU : C ∩ R ⊆ U := inter_subset_left.trans (sub.trans sdiff_subset)
  have result := Nat.mul_le_mul_left (U.card+2) strict
  rw [Nat.mul_add, Nat.mul_one] at result
  have := card_le_card subU
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open WowCore.Weight

variable {x y : α} {S U D W R C : Finset α} {J K : α → Finset α}

lemma label_five (t : Setting G A I k) (s : Short G A I k)
    (q : Second G A I k x y S U D W R J K)
    (five : k = 5) (rsub : R ⊆ U \ D) :
    (U.card+2)*(∑ v ∈ U \ D, billed I W k v) + R.card ≤
      (U.card+2)*(k*(U \ D).card) := by
  let d := (U.card+2)
  let w (v : α) := d * billed I W k v + if v ∈ R then 1 else 0
  have form (C : Finset α) : (∑ v ∈ C, w v) =
      d*(∑ v ∈ C, billed I W k v) + (C ∩ R).card := by
    have same : C.filter (fun v => v ∈ R) = C ∩ R := by
      ext v
      exact mem_filter.trans mem_inter.symm
    simp only [w,sum_add_distrib,← mul_sum,← card_filter,same]
  have bud (C : Finset α) : (∑ _v ∈ C, d*k) = d*(k*C.card) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm C.card,Nat.mul_assoc]
  have h : (∑ v ∈ U \ D, w v) ≤ ∑ _v ∈ U \ D, d*k := by
    apply across_pieces G
    intro C sub ne cl conn
    rw [form,bud]
    exact component_five t s q sub cl conn ne five
  rwa [form,bud,inter_eq_right.mpr rsub] at h

lemma strict_five (t : Setting G A I k) (s : Short G A I k) (five : k = 5)
    {x : α} {S U : Finset α} (p : Partition G A x S U) (hi : k < (I x).card) :
    (∑ v ∈ U, (I v).card) + (U.filter (fun v => k < (I v).card)).card < k*U.card := by
  classical
  obtain ⟨W, J, wu, ch, size, touch, capacity⟩ := inner_choices t p
  let D (i : α) := U.filter (G.Adj i)
  let w (v : α) := (I v).card + (if k < (I v).card then 1 else 0)
  let V (i : α) := (∑ a ∈ D i, (I a).card)
  let d := (k-1)/2
  have hs : 1 ≤ S.card := by
    have near := (near_count p t).1
    omega
  have dp : 1 ≤ d := by unfold d; omega
  have d_sub (i : α) : D i ⊆ U := filter_subset _ _
  have dis (i : α) (mi : i ∈ S) (j : α) (mj : j ∈ S)
      (v : α) (vi : v ∈ D i) (vj : v ∈ D j) : i = j := by
    obtain ⟨vu, iv⟩ := mem_filter.mp vi
    exact t.thin ((p.far _).mp vu).2.2 ((p.near _).mp mi).2 iv.symm
      ((p.near _).mp mj).2 (mem_filter.mp vj).2.symm
  have cover (v : α) (vu : v ∈ U) (vw : v ∉ W) : ∃ i ∈ S, v ∈ D i := by
    obtain ⟨i, mi, iv⟩ := touch v vu vw
    exact ⟨i, mi, mem_filter.mpr ⟨vu, iv⟩⟩
  have floor (v : α) (vu : v ∈ U) : k ≤ w v + d := by
    have h := t.half v ((p.far v).mp vu).1
    dsimp [w,d]
    omega
  have part (i : α) (mi : i ∈ S) :
      (U.card+2)*((∑ v ∈ U \ D i, w v) + (W \ D i).card) + U.card ≤
        (U.card+2)*(k*(U \ D i).card) + V i := by
    obtain ⟨R, K, r_sub, k_ch, k_size, touch, capacity⟩ :=
      next_choices t p mi (D := D i) (fun _ => mem_filter) J (fun v hv => ⟨(size v hv).1, ch.1 v, ch.2 v⟩)
    have q : Second G A I k x i S U (D i) W R J K :=
      ⟨p, hi, mi, (fun v => by simp only [D,mem_filter]), ch, size, k_ch, k_size, touch⟩
    have loss := label_five t s q five r_sub
    have w_filter : (U \ (D i)).filter (fun v => v ∈ W) = W \ (D i) := by
      ext v
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨wu h.1, h.2⟩, h.1⟩⟩
    have billed_sum : (∑ v ∈ U \ (D i), billed I W k v) =
        (∑ v ∈ U \ (D i), ((I v).card + if k < (I v).card then 1 else 0)) + (W \ (D i)).card := by
      simp only [billed, sum_add_distrib, ← card_filter, w_filter]
      omega
    rw [billed_sum] at loss
    dsimp [w,V,D] at loss capacity ⊢
    omega
  have total := group_charge U S W D w k d (U.card+2) (fun _ => U.card) V hs dp wu
    (fun i _ => d_sub i) dis cover floor part
  have group_disjoint : Set.PairwiseDisjoint (S : Set α) D := by
    intro i mi j mj ne
    exact disjoint_left.mpr (fun v vi vj => ne (dis i mi j mj v vi vj))
  have group_sub : S.biUnion D ⊆ U := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
    exact d_sub i hvi
  have group_bound : (∑ i ∈ S, ∑ a ∈ D i, (I a).card) ≤ k*U.card := calc
    _ = ∑ a ∈ S.biUnion D, (I a).card := (sum_biUnion group_disjoint).symm
    _ ≤ ∑ a ∈ U, (I a).card :=
      sum_le_sum_of_subset_of_nonneg group_sub (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by have h := far_deficit t p s hi; omega
  have g : (∑ i ∈ S, V i) ≤ k*U.card := group_bound
  have pos : 0 < U.card := by
    obtain ⟨f,q,_⟩ := high_first t p s hi
    exact card_pos.mpr ⟨f 2,q.later 2 le_rfl (by omega)⟩
  have near := (near_count p t).1
  have many := Nat.mul_lt_mul_of_pos_right (show k < S.card by omega) pos
  unfold w at total
  rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at total
  by_contra! bad
  have dw : (d-1)*W.card ≤ (S.card-1)*W.card := by
    apply Nat.mul_le_mul_right
    unfold d
    omega
  have hh := Nat.mul_le_mul_left (S.card-1) bad
  have larger := Nat.mul_le_mul_left (U.card+2) (Nat.add_le_add hh dw)
  rw [← Nat.mul_add] at larger
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

-- The integer p cannot lie strictly between consecutive integers.
private lemma small_column_product (p a b : ℕ) (lo : a ≤ b) (hi : b ≤ a+1) :
    p*(a+b) ≤ p^2+a*b := by
  have fact : (p:ℤ)*((a:ℤ)+b) ≤ (p:ℤ)^2+(a:ℤ)*b := by
    rcases (show (p:ℤ) ≤ a ∧ (p:ℤ) ≤ b ∨ (a:ℤ) ≤ p ∧ (b:ℤ) ≤ p by omega) with
      ⟨ha,hb⟩ | ⟨ha,hb⟩
    · linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    · linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  exact_mod_cast fact

private lemma small_column_sum {α : Type} [DecidableEq α]
    (X C : Finset α) (Q : α → Finset α) (w : α → ℕ) :
    (∑ y ∈ C, (X.filter (fun x => y ∈ Q x)).card * w y) =
      ∑ x ∈ X, ∑ y ∈ Q x ∩ C, w y := by
  calc
    _ = ∑ y ∈ C, ∑ x ∈ X, if y ∈ Q x then w y else 0 := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      have eq : C.filter (fun y => y ∈ Q x) = Q x ∩ C := by
        ext y
        simp only [mem_filter, mem_inter, and_comm]
      rw [← sum_filter, eq]

private lemma small_row_bound {α : Type} [DecidableEq α]
    (X C : Finset α) (Q : α → Finset α) (inside : ∀ x ∈ X, Q x ⊆ C)
    (thin : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → (Q x ∩ Q z).card ≤ 1) :
    (∑ y ∈ C, (X.filter (fun x => y ∈ Q x)).card^2) + X.card ≤
      X.card^2 + ∑ x ∈ X, (Q x).card := by
  have bound := row_square X C Q (fun _ => (1:ℝ)) inside thin (fun _ _ => zero_le_one)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, one_pow, mul_one,
    sum_sub_distrib] at bound
  rw [← add_sub_assoc, le_sub_iff_add_le] at bound
  exact_mod_cast bound

lemma small_excess_impossible {α : Type} [DecidableEq α]
    (G : SimpleGraph α) (thin : Thin G) (X Y : Finset α) (F P : α → Finset α)
    (e β : α → ℕ)
    (dis : Disjoint X Y) (hs : (∑ y ∈ Y, β y) < ∑ x ∈ X, e x)
    (ex : ∀ x ∈ X, (P x).card = e x ∧ P x ⊆ Y ∧ ∀ y ∈ P x, G.Adj x y)
    (gx : ∀ x ∈ X, ∀ y, y ∈ F x ↔ y ∈ X ∧ G.Adj x y)
    (he : ∀ x ∈ X, 1 ≤ e x ∧ e x ≤ 2)
    (hb : ∀ y ∈ Y, 1 ≤ β y ∧ β y ≤ 2)
    (cost : ∀ x ∈ X, 2*e x ≤ 1 + ∑ y ∈ P x, β y)
    (hz : ∀ x ∈ X, X.card+e x ≤ ∑ y ∈ F x, (e y+1)) : False := by
  let Q := fun x => F x ∪ P x
  let p := fun y => (X.filter (fun x => y ∈ Q x)).card
  have fx (x : α) (hx : x ∈ X) : F x ⊆ X := fun y hy => ((gx x hx y).mp hy).1
  have inside (x : α) (hx : x ∈ X) : Q x ⊆ X ∪ Y :=
    union_subset_union (fx x hx) (ex x hx).2.1
  have adj (x : α) (hx : x ∈ X) (y : α) (hy : y ∈ Q x) : G.Adj x y := by
    rcases mem_union.mp hy with hy | hy
    · exact ((gx x hx y).mp hy).2
    · exact (ex x hx).2.2 y hy
  have pair (x : α) (hx : x ∈ X) (z : α) (hz' : z ∈ X) (ne : x ≠ z) :
      (Q x ∩ Q z).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y hy w hw
    exact thin ne (adj x hx y (mem_inter.mp hy).1) (adj z hz' y (mem_inter.mp hy).2)
      (adj x hx w (mem_inter.mp hw).1) (adj z hz' w (mem_inter.mp hw).2)
  have left (x : α) (hx : x ∈ X) : Q x ∩ X = F x := by
    ext y
    simp only [Q,mem_inter,mem_union]
    refine ⟨?_, fun hy => ⟨Or.inl hy,fx x hx hy⟩⟩
    rintro ⟨hy|hy,hyX⟩
    · exact hy
    · exact (disjoint_left.mp dis hyX ((ex x hx).2.1 hy)).elim
  have right (x : α) (hx : x ∈ X) : Q x ∩ Y = P x := by
    ext y
    simp only [Q,mem_inter,mem_union]
    refine ⟨?_, fun hy => ⟨Or.inr hy,(ex x hx).2.1 hy⟩⟩
    rintro ⟨hy|hy,hyY⟩
    · exact (disjoint_left.mp dis (fx x hx hy) hyY).elim
    · exact hy
  have px (x : α) (hx : x ∈ X) : p x = (F x).card := by
    have eq : X.filter (fun y => x ∈ Q y) = F x := by
      ext y
      rw [mem_filter, gx x hx y]
      constructor
      · exact fun h => ⟨h.1,(adj _ h.1 _ h.2).symm⟩
      · rintro ⟨hy,hxy⟩
        exact ⟨hy,mem_union_left _ ((gx y hy x).mpr ⟨hx,hxy.symm⟩)⟩
    exact congrArg Finset.card eq
  have count (x : α) (hx : x ∈ X) : (Q x).card = p x + e x := by
    have sep : Disjoint (F x) (P x) := disjoint_left.mpr (fun y hy hz' =>
      disjoint_left.mp dis (fx x hx hy) ((ex x hx).2.1 hz'))
    rw [px x hx, ← (ex x hx).1]
    exact card_union_of_disjoint sep
  have bound : (∑ y ∈ X ∪ Y, (p y)^2) + X.card ≤ X.card^2 + ∑ x ∈ X, (Q x).card :=
    small_row_bound X (X ∪ Y) Q inside pair
  rw [sum_union dis, sum_congr rfl count, sum_add_distrib] at bound
  -- High columns. The weighted row totals are bounded below by hz.
  have hx : (∑ x ∈ X, (X.card + e x)) ≤ ∑ y ∈ X, p y * (e y + 1) := by
    unfold p
    rw [small_column_sum]
    apply sum_le_sum
    intro x mx
    rw [left x mx]
    exact hz x mx
  have hx' : (∑ y ∈ X, (p y * (e y + 1) + p y)) ≤ ∑ y ∈ X, ((p y)^2 + 2*e y) := by
    apply sum_le_sum
    intro y hy
    have h := small_column_product (p y) (e y) 2 (he y hy).2 (by have := (he y hy).1; omega)
    linarith only [h]
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← pow_two] at hx
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hx'
  -- Low columns. Include each selected spare's own deficit in its weight.
  have hy : (∑ x ∈ X, 3*e x) ≤ (∑ _x ∈ X, 1) + ∑ y ∈ Y, p y * (1+β y) := by
    unfold p
    rw [small_column_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x mx
    rw [right x mx, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one, (ex x mx).1]
    have := cost x mx
    omega
  have hy' : (∑ y ∈ Y, p y*(1+β y)) ≤ ∑ y ∈ Y, ((p y)^2 + β y) := by
    apply sum_le_sum
    intro y my
    simpa only [Nat.one_mul] using small_column_product (p y) 1 (β y) (hb y my).1 (hb y my).2
  rw [← mul_sum, sum_const, smul_eq_mul, Nat.mul_one] at hy
  rw [sum_add_distrib] at hy'
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

omit [Fintype α] [DecidableEq α] in
private lemma five_balance (I : α → Finset α) (k : ℕ) (B : Finset α) :
    (∑ v ∈ B, (I v).card) + (∑ v ∈ B.filter (fun v => (I v).card < k), (k-(I v).card)) =
      k*B.card + ∑ v ∈ B.filter (fun v => k < (I v).card), ((I v).card-k) := by
  have base : (∑ _v ∈ B, k) = k*B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [sum_filter, sum_filter, ← base, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  split_ifs <;> omega

private lemma five_spare_cost (t : Setting G A I k) (s : Short G A I k)
    {x : α} {S U : Finset α} (p : Partition G A x S U) (hi : k < (I x).card) :
    ∃ T : Finset α, T.card = (I x).card-k ∧
      T ⊆ S.filter (fun y => (I y).card < k) ∧
      2*((I x).card-k) ≤ 1 + ∑ y ∈ T, (k-(I y).card) := by
  obtain ⟨f,q,hy⟩ := high_first t p s hi
  have a := q.inside p (Subset.refl U)
  have hx : k < (I (f 0)).card := by rwa [q.src]
  obtain ⟨Z,ch,sz,miss⟩ := spares t a
  rw [q.src] at sz
  obtain ⟨T,sub,num⟩ := exists_subset_card_eq (show (I x).card-k ≤ Z.card by omega)
  have low (y) (m : y ∈ T) : (I y).card < k :=
    spare_lower t s a hx (ch.1 (sub m)) (ch.2.1 _ (sub m)) (miss _ (sub m))
  refine ⟨T,num,?_,?_⟩
  · intro y m
    have edge := ch.2.1 y (sub m)
    rw [q.src] at edge
    exact mem_filter.mpr ⟨(p.near y).mpr ⟨ch.1 (sub m),edge⟩, low y m⟩
  -- The two arm positions determine w, and w and the root determine the spare.
  have at_most : (T.filter (fun y => k-1 ≤ (I y).card)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y my z mz
    obtain ⟨yt,yl⟩ := mem_filter.mp my
    obtain ⟨zt,zl⟩ := mem_filter.mp mz
    have ey := ch.2.1 y (sub yt)
    have ez := ch.2.1 z (sub zt)
    obtain ⟨_,w,_,yw,wx,w2,w5⟩ :=
      short_spare t s a hx hy (ch.1 (sub yt)) ey (miss _ (sub yt)) yl
    obtain ⟨_,u,_,zu,_,u2,u5⟩ :=
      short_spare t s a hx hy (ch.1 (sub zt)) ez (miss _ (sub zt)) zl
    have hk := t.five
    have eq : w = u := t.thin (a.skip 2 5 (by omega) (by omega)).2
      w2.symm w5.symm u2.symm u5.symm
    subst u
    exact t.thin wx.2 yw.symm ey zu.symm ez
  have total : (∑ _y ∈ T, (2:ℕ)) ≤
      ∑ y ∈ T, ((if k-1 ≤ (I y).card then 1 else 0) + (k-(I y).card)) := by
    apply sum_le_sum
    intro y m
    have := low y m
    split <;> omega
  rw [sum_const, smul_eq_mul, mul_comm, num, sum_add_distrib, ← card_filter] at total
  omega

lemma large_at_five (t : Setting G A I k) (s : Short G A I k) (five : k = 5)
    (strict : ∀ {x : α} {S U : Finset α}, Partition G A x S U → k < (I x).card →
      (∑ v ∈ U, (I v).card) + (U.filter (fun v => k < (I v).card)).card < k*U.card) :
    ∃ x ∈ A, k+3 ≤ (I x).card := by
  classical
  by_contra no
  let e := fun y => (I y).card-k
  let β := fun y => k-(I y).card
  let X := A.filter (fun y => k < (I y).card)
  let Y := A.filter (fun y => (I y).card < k)
  let F := fun x => X.filter (G.Adj x)
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro y high low
    exact (mem_filter.mp high).2.asymm (mem_filter.mp low).2
  have surplus : (∑ y ∈ Y, β y) < ∑ y ∈ X, e y := by
    have bal := five_balance I k A
    change (∑ y ∈ A, (I y).card) + (∑ y ∈ Y, β y) = k*A.card + ∑ y ∈ X, e y at bal
    have := t.large
    omega
  have he (x : α) (m : x ∈ X) : 1 ≤ e x ∧ e x ≤ 2 := by
    obtain ⟨mx,hi⟩ := mem_filter.mp m
    have small : ¬ k+3 ≤ (I x).card := fun h => no ⟨x,mx,h⟩
    dsimp [e]
    omega
  have hb (y : α) (m : y ∈ Y) : 1 ≤ β y ∧ β y ≤ 2 := by
    obtain ⟨my,lo⟩ := mem_filter.mp m
    have := t.floorI y my
    dsimp [β]
    omega
  have rows (x : α) (m : x ∈ X) :
      (∃ T : Finset α, T.card = e x ∧ T ⊆ Y ∧ (∀ y ∈ T, G.Adj x y) ∧
        2*e x ≤ 1 + ∑ y ∈ T, β y) ∧
      X.card+e x ≤ ∑ y ∈ F x, (e y+1) := by
    obtain ⟨mx,hi⟩ := mem_filter.mp m
    let S := A.filter (G.Adj x)
    let U := A.filter (Miss G x)
    have p : Partition G A x S U := ⟨mx, fun y => by simp only [S,mem_filter],
      fun y => by simp only [U,mem_filter]⟩
    obtain ⟨T,num,sub,cost⟩ := five_spare_cost t s p hi
    have near (y) (m : y ∈ T) : y ∈ A ∧ G.Adj x y :=
      (p.near y).mp (mem_filter.mp (sub m)).1
    refine ⟨⟨T,num,fun y h => mem_filter.mpr ⟨(near y h).1,(mem_filter.mp (sub h)).2⟩,
      fun y h => (near y h).2,cost⟩,?_⟩
    have f_eq : F x = S.filter (fun y => k < (I y).card) := by
      ext y
      simp only [F,X,S,mem_filter,and_assoc,and_comm]
    have taxes : (∑ y ∈ T, β y) ≤ ∑ y ∈ S.filter (fun y => (I y).card < k), β y :=
      sum_le_sum_of_subset sub
    have high_total := (p.totals (fun y => if k < (I y).card then (1:ℕ) else 0)).2
    simp only [← card_filter, if_pos hi] at high_total
    have far := strict p hi
    obtain ⟨card,total⟩ := p.totals (fun y => (I y).card)
    have large := t.large
    rw [card,Nat.mul_add,Nat.mul_add,Nat.mul_one,total] at large
    have bal := five_balance I k S
    rw [f_eq,sum_add_distrib,← card_eq_sum_ones]
    dsimp only [X,e,β] at taxes ⊢
    omega
  have pick : ∀ x ∈ X, ∃ T : Finset α, T.card = e x ∧ T ⊆ Y ∧
      (∀ y ∈ T, G.Adj x y) ∧ 2*e x ≤ 1 + ∑ y ∈ T, β y := fun x m => (rows x m).1
  choose! P num sub edge cost using pick
  exact small_excess_impossible G t.thin X Y F P e β dis surplus
    (fun x m => ⟨num x m,sub x m,edge x m⟩)
    (fun x _ y => by simp only [F,mem_filter]) he hb cost (fun x m => (rows x m).2)

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

namespace PureFive

variable {f : ℕ → α} {z a u b : α} {W T : Finset α}

section
omit [Fintype α] [DecidableEq α]

/-- For a concrete path this expands to the nonedges from one vertex. -/
def Away (G : SimpleGraph α) (x : α) : List α → Prop
  | [] => True
  | y :: ys => Miss G x y ∧ Away G x ys

inductive Trail (G : SimpleGraph α) (A : Finset α) : List α → Prop
  | last {x : α} (m : x ∈ A) : Trail G A [x]
  | step {x y : α} {ys : List α} (m : x ∈ A) (e : G.Adj x y)
      (far : Away G x ys) (tail : Trail G A (y :: ys)) : Trail G A (x :: y :: ys)

def readAt (d : α) : List α → ℕ → α
  | [] => fun _ => d
  | x :: xs => Labelled.front x (readAt d xs)

lemma awayAt {xs : List α} (d : α) (h : Away G u xs) (j : ℕ) (hj : j < xs.length) :
    Miss G u (readAt d xs j) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons y ys ih =>
    rw [Away] at h
    cases j with
    | zero => exact h.1
    | succ i => exact ih h.2 i (Nat.lt_of_succ_lt_succ hj)

lemma Trail.chain {xs : List α} (h : Trail G A xs) (d : α) :
    ChainIn G A (readAt d xs) xs.length := by
  induction h with
  | @last x m =>
    change ChainIn G A _ 1
    refine ⟨?_,by intros; omega,by intros; omega⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact m
  | @step x y ys m e far _ ih =>
    apply Labelled.addFront ih m e
    rintro (_|j) jl jh
    · omega
    · exact awayAt d far j (Nat.lt_of_succ_lt_succ jh)

end

structure Base (G : SimpleGraph α) (A : Finset α) (I : α → Finset α) (f : ℕ → α) : Prop where
  t : Setting G A I 5
  s : Short G A I 5
  p : ChainIn G A f 7
  hx : 5 < (I (f 0)).card
  hy : 5 < (I (f 1)).card

lemma Base.no8 (c : Base G A I f) {x : α} (high : 5 < (I x).card)
    (xs : List α) (size : xs.length = 7) (h : Trail G A (x :: xs)) : False := by
  have bound := c.s.len (h.chain x) high
  rw [List.length_cons,size] at bound
  omega

lemma Base.no9 (c : Base G A I f) (xs : List α) (size : xs.length = 9)
    (h : Trail G A xs) : False :=
  Labelled.overrun c.t (h.chain (f 0)) size.ge

lemma Base.m (c : Base G A I f) (j : ℕ) (jh : j < 7 := by decide) : f j ∈ A :=
  c.p.mem j jh

lemma Base.e (c : Base G A I f) (j : ℕ) (jh : j+1 < 7 := by decide) :
    G.Adj (f j) (f (j+1)) := c.p.edge j jh

lemma Base.far (c : Base G A I f) (i j : ℕ) (jh : j < 7 := by decide)
    (sep : i+2 ≤ j := by decide) : Miss G (f i) (f j) := c.p.skip i j jh sep

structure Pick (G : SimpleGraph α) (A : Finset α) (f : ℕ → α) (z u : α) : Prop where
  m : u ∈ A
  e : G.Adj z u
  x : Miss G u (f 0)
  y : Miss G u (f 1)
  out : ∀ i, 1 ≤ i → i < 7 → u ≠ f i
  late : G.Adj u (f 4) ∨ G.Adj u (f 5) ∨ G.Adj u (f 6)

structure Pack (G : SimpleGraph α) (A : Finset α) (f : ℕ → α) (z : α) (W : Finset α) : Prop where
  m : z ∈ A
  e : G.Adj (f 0) z
  off : ∀ i, 1 ≤ i → i < 7 → Miss G z (f i)
  many : 2 ≤ W.card
  pick : ∀ u ∈ W, Pick G A f z u
  ind : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → Miss G u v

omit [Fintype α] [DecidableEq α] in
lemma Pack.far (Z : Pack G A f z W) (j : ℕ) (jl : 1 ≤ j := by decide)
    (jh : j < 7 := by decide) : Miss G z (f j) := Z.off j jl jh

omit [Fintype α] [DecidableEq α] in
lemma Pick.neg (cu : Pick G A f z u) (j : ℕ) (h : ¬ G.Adj u (f j))
    (jl : 1 ≤ j := by decide) (jh : j < 7 := by decide) : Miss G u (f j) :=
  ⟨h,cu.out j jl jh⟩

lemma Base.pack (c : Base G A I f) (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < 7 → Miss G z (f i)) :
    ∃ W : Finset α, Pack G A f z W ∧ (I z).card ≤ W.card+1 := by
  have one : Choice G A z {f 0} := by
    refine ⟨singleton_subset_iff.mpr (c.m 0),?_,?_⟩
    · intro w hw
      rw [mem_singleton.mp hw]
      exact ez.symm
    · intro w hw u hu ne
      exact (ne ((mem_singleton.mp hw).trans (mem_singleton.mp hu).symm)).elim
  obtain ⟨J,hJ,sub,size⟩ := extend_choice G c.t.thin A z _ one _ (c.t.local_choice z)
  have mem := sub (mem_singleton_self _)
  have card := card_erase_add_one mem
  have low := c.t.floorI z mz
  refine ⟨J.erase (f 0),⟨mz,ez,miss,by omega,?_,?_⟩,by omega⟩
  · intro w hw
    obtain ⟨ne,wj⟩ := mem_erase.mp hw
    have e := hJ.2.1 w wj
    have root : Miss G w (f 0) := ⟨hJ.2.2 wj mem ne,ne⟩
    obtain ⟨wy,out⟩ := spare_choice_misses c.t.thin c.p ez miss e root
    obtain ⟨i,il,ih,ei⟩ := late_spare_choice c.t c.s c.p c.hx c.hy mz ez miss (hJ.1 wj) e root
    refine ⟨hJ.1 wj,e,root,wy,out,?_⟩
    rcases (show i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl | rfl | rfl
    · exact .inl ei
    · exact .inr (.inl ei)
    · exact .inr (.inr ei)
  · intro w hw v hv ne
    exact ⟨hJ.2.2 (mem_erase.mp hw).2 (mem_erase.mp hv).2 ne,ne⟩

lemma Pick.other (cu : Pick G A f z u) (c : Base G A I f) (Z : Pack G A f z W) (P : Pack G A f a T)
    (za : Miss G z a) : Miss G u a := by
  refine ⟨fun e => za.2 (c.t.thin cu.x.2 cu.e.symm Z.e e P.e),?_⟩
  intro eq
  exact cu.x.1 (eq.symm ▸ P.e.symm)

lemma Pick.separate (cu : Pick G A f z u) (c : Base G A I f) (P : Pack G A f a T)
    (za : Miss G z a) (Z : Pack G A f z W) (cb : Pick G A f a b) : u ≠ b := by
  intro eq
  exact (cu.other c Z P za).1 (eq.symm ▸ cb.e.symm)

lemma Pick.across (cu : Pick G A f z u) (c : Base G A I f) (cb : Pick G A f a b)
    (ne : u ≠ b) {i j : ℕ} (ui : G.Adj u (f i)) (bj : G.Adj b (f j))
    (step : G.Adj (f i) (f j)) (il : 1 ≤ i := by decide) (ih : i < 7 := by decide)
    (jl : 1 ≤ j := by decide) (jh : j < 7 := by decide) : Miss G u b :=
  ⟨fun e => cb.out i il ih (c.t.thin (cu.out j jl jh) e bj.symm ui step.symm),ne⟩

lemma Pick.before (cu : Pick G A f z u) (c : Base G A I f) (j : ℕ)
    (e : G.Adj u (f (j+2))) (jl : 1 ≤ j := by decide)
    (jh : j+2 < 7 := by decide) : Miss G u (f j) := by
  refine ⟨?_,cu.out j jl (by omega)⟩
  intro a
  exact (c.p.skip j (j+2) jh le_rfl).2
    (c.t.thin (cu.out (j+1) (by omega) (by omega)) a (c.p.edge j (by omega)).symm e
      (c.p.edge (j+1) jh))

/-- Row 1. A choice meeting the last position must meet f 3 or f 5. -/
lemma Pick.penultimate (cu : Pick G A f z u) (c : Base G A I f) (Z : Pack G A f z W)
    (u6 : G.Adj u (f 6)) (u5 : Miss G u (f 5)) : G.Adj u (f 3) := by
  by_contra no
  have u3 := cu.neg 3 no
  have u4 := cu.before c 4 u6
  exact c.no8 c.hy [f 0,z,u,f 6,f 5,f 4,f 3] rfl <|
    .step (c.m 1) (c.e 0).symm ⟨(Z.far 1).symm,cu.y.symm,c.far 1 6,c.far 1 5,c.far 1 4,c.far 1 3,trivial⟩ <|
    .step (c.m 0) Z.e ⟨cu.x.symm,c.far 0 6,c.far 0 5,c.far 0 4,c.far 0 3,trivial⟩ <|
    .step Z.m cu.e ⟨Z.far 6,Z.far 5,Z.far 4,Z.far 3,trivial⟩ <|
    .step cu.m u6 ⟨u5,u4,u3,trivial⟩ <|
    .step (c.m 6) (c.e 5).symm ⟨(c.far 4 6).symm,(c.far 3 6).symm,trivial⟩ <|
    .step (c.m 5) (c.e 4).symm ⟨(c.far 3 5).symm,trivial⟩ <|
    .step (c.m 4) (c.e 3).symm trivial <|
    .last (c.m 3)

lemma Pack.none6 (P : Pack G A f a T) (c : Base G A I f) :
    ∃ b ∈ T, Miss G b (f 6) := by
  by_contra none
  have hit (w) (hw : w ∈ T) : G.Adj w (f 6) := by
    by_contra no
    exact none ⟨w,hw,(P.pick w hw).neg 6 no⟩
  have small : T.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    c.t.thin (P.far 6).2 (P.pick u hu).e (hit u hu).symm (P.pick v hv).e (hit v hv).symm
  exact (by decide : ¬ 2 ≤ 1) (P.many.trans small)

/-- Rows 2–6. Any choice meeting f 6 also meets f 5. -/
lemma Pick.sixFive (cu : Pick G A f z u) (c : Base G A I f)
    (Z : Pack G A f z W) (P : Pack G A f a T) (za : Miss G z a)
    (u6 : G.Adj u (f 6)) : G.Adj u (f 5) := by
  by_contra bad
  have u5 := cu.neg 5 bad
  have u3 := cu.penultimate c Z u6 u5
  have u4 := cu.before c 4 u6
  obtain ⟨b,hb,b6⟩ := P.none6 c
  have cb := P.pick b hb
  have ua := cu.other c Z P za
  have bz := cb.other c P Z za.symm
  have sep := cu.separate c P za Z cb
  by_cases no4 : ¬ G.Adj b (f 4)
  · have b4 := cb.neg 4 no4
    have b5 := (cb.late.resolve_left no4).resolve_right b6.1
    have b3 := cb.before c 3 b5
    have ub := cu.across c cb sep u6 b5 (c.e 5).symm
    exact c.no8 c.hy [f 0,z,u,f 3,f 4,f 5,b] rfl <|
      .step (c.m 1) (c.e 0).symm ⟨(Z.far 1).symm,cu.y.symm,c.far 1 3,c.far 1 4,c.far 1 5,cb.y.symm,trivial⟩ <|
      .step (c.m 0) Z.e ⟨cu.x.symm,c.far 0 3,c.far 0 4,c.far 0 5,cb.x.symm,trivial⟩ <|
      .step Z.m cu.e ⟨Z.far 3,Z.far 4,Z.far 5,bz.symm,trivial⟩ <|
      .step cu.m u3 ⟨u4,u5,ub,trivial⟩ <|
      .step (c.m 3) (c.e 3) ⟨c.far 3 5,b3.symm,trivial⟩ <|
      .step (c.m 4) (c.e 4) ⟨b4.symm,trivial⟩ <|
      .step (c.m 5) b5.symm trivial <|
      .last cb.m
  have b4 := not_not.mp no4
  have ub := cu.across c cb sep u3 b4 (c.e 3)
  by_cases b5 : G.Adj b (f 5)
  · have b3 := cb.before c 3 b5
    exact c.no8 c.hy [f 0,a,b,f 4,f 3,u,f 6] rfl <|
      .step (c.m 1) (c.e 0).symm ⟨(P.far 1).symm,cb.y.symm,c.far 1 4,c.far 1 3,cu.y.symm,c.far 1 6,trivial⟩ <|
      .step (c.m 0) P.e ⟨cb.x.symm,c.far 0 4,c.far 0 3,cu.x.symm,c.far 0 6,trivial⟩ <|
      .step P.m cb.e ⟨P.far 4,P.far 3,ua.symm,P.far 6,trivial⟩ <|
      .step cb.m b4 ⟨b3,ub.symm,b6,trivial⟩ <|
      .step (c.m 4) (c.e 3).symm ⟨u4.symm,c.far 4 6,trivial⟩ <|
      .step (c.m 3) u3.symm ⟨c.far 3 6,trivial⟩ <|
      .step cu.m u6 trivial <|
      .last (c.m 6)
  have b5 := cb.neg 5 b5
  by_cases u2 : G.Adj u (f 2)
  · have b2 := cb.before c 2 b4
    exact c.no8 c.hx [f 1,f 2,u,f 6,f 5,f 4,b] rfl <|
      .step (c.m 0) (c.e 0) ⟨c.far 0 2,cu.x.symm,c.far 0 6,c.far 0 5,c.far 0 4,cb.x.symm,trivial⟩ <|
      .step (c.m 1) (c.e 1) ⟨cu.y.symm,c.far 1 6,c.far 1 5,c.far 1 4,cb.y.symm,trivial⟩ <|
      .step (c.m 2) u2.symm ⟨c.far 2 6,c.far 2 5,c.far 2 4,b2.symm,trivial⟩ <|
      .step cu.m u6 ⟨u5,u4,ub,trivial⟩ <|
      .step (c.m 6) (c.e 5).symm ⟨(c.far 4 6).symm,b6.symm,trivial⟩ <|
      .step (c.m 5) (c.e 4).symm ⟨b5.symm,trivial⟩ <|
      .step (c.m 4) b4.symm trivial <|
      .last cb.m
  by_cases b3 : G.Adj b (f 3)
  · exact c.no8 c.hy [f 0,a,b,f 3,u,f 6,f 5] rfl <|
      .step (c.m 1) (c.e 0).symm ⟨(P.far 1).symm,cb.y.symm,c.far 1 3,cu.y.symm,c.far 1 6,c.far 1 5,trivial⟩ <|
      .step (c.m 0) P.e ⟨cb.x.symm,c.far 0 3,cu.x.symm,c.far 0 6,c.far 0 5,trivial⟩ <|
      .step P.m cb.e ⟨P.far 3,ua.symm,P.far 6,P.far 5,trivial⟩ <|
      .step cb.m b3 ⟨ub.symm,b6,b5,trivial⟩ <|
      .step (c.m 3) u3.symm ⟨c.far 3 6,c.far 3 5,trivial⟩ <|
      .step cu.m u6 ⟨u5,trivial⟩ <|
      .step (c.m 6) (c.e 5).symm trivial <|
      .last (c.m 5)
  exact c.no8 c.hy [f 0,z,u,f 6,f 5,f 4,b] rfl <|
    .step (c.m 1) (c.e 0).symm ⟨(Z.far 1).symm,cu.y.symm,c.far 1 6,c.far 1 5,c.far 1 4,cb.y.symm,trivial⟩ <|
    .step (c.m 0) Z.e ⟨cu.x.symm,c.far 0 6,c.far 0 5,c.far 0 4,cb.x.symm,trivial⟩ <|
    .step Z.m cu.e ⟨Z.far 6,Z.far 5,Z.far 4,bz.symm,trivial⟩ <|
    .step cu.m u6 ⟨u5,u4,ub,trivial⟩ <|
    .step (c.m 6) (c.e 5).symm ⟨(c.far 4 6).symm,b6.symm,trivial⟩ <|
    .step (c.m 5) (c.e 4).symm ⟨b5.symm,trivial⟩ <|
    .step (c.m 4) b4.symm trivial <|
    .last cb.m

variable {v d : α}

/-- When no choice meets f 6, the two remaining positions determine the choices. -/
structure Duo (G : SimpleGraph α) (A : Finset α) (f : ℕ → α) (z u v : α) : Prop where
  left : Pick G A f z u
  right : Pick G A f z v
  sep : Miss G u v
  l2 : Miss G u (f 2)
  l4 : G.Adj u (f 4)
  l5 : Miss G u (f 5)
  l6 : Miss G u (f 6)
  r3 : Miss G v (f 3)
  r4 : Miss G v (f 4)
  r5 : G.Adj v (f 5)
  r6 : Miss G v (f 6)

lemma Pack.duo (Z : Pack G A f z W) (c : Base G A I f)
    (no6 : ∀ u ∈ W, Miss G u (f 6)) : W.card = 2 ∧ ∃ u v, Duo G A f z u v := by
  have cover (w) (hw : w ∈ W) : ∃ i, i < 2 ∧ G.Adj w (f (4+i)) := by
    rcases (Z.pick w hw).late with e|e|e
    · exact ⟨0,by decide,e⟩
    · exact ⟨1,by decide,e⟩
    · exact ((no6 w hw).1 e).elim
  obtain ⟨size,r,mem,hit,_⟩ := exact_labels G c.t.thin z (fun i => f (4+i)) 2 W
    Z.many (fun w hw => (Z.pick w hw).e) (fun i hi => (Z.off (4+i) (by omega) (by omega)).2) cover
  have m0 := mem 0 (by decide)
  have m1 := mem 1 (by decide)
  have cu := Z.pick _ m0
  have cv := Z.pick _ m1
  have u4 : G.Adj (r 0) (f 4) := (hit 0 0 (by decide) (by decide)).mpr rfl
  have v5 : G.Adj (r 1) (f 5) := (hit 1 1 (by decide) (by decide)).mpr rfl
  have u5 := cu.neg 5 fun e => (by decide : (0:ℕ) ≠ 1) ((hit 0 1 (by decide) (by decide)).mp e)
  have v4 := cv.neg 4 fun e => (by decide : (1:ℕ) ≠ 0) ((hit 1 0 (by decide) (by decide)).mp e)
  have ne : r 0 ≠ r 1 := fun h => u5.1 (h.symm ▸ v5)
  exact ⟨size,r 0,r 1,cu,cv,Z.ind _ m0 _ m1 ne,cu.before c 2 u4,u4,u5,no6 _ m0,
    cv.before c 3 v5,v4,v5,no6 _ m1⟩

/-- Rows 7–10. A last contact would exhaust the opposite choices at f 4 and f 5. -/
lemma Pack.no6 (Z : Pack G A f z W) (c : Base G A I f)
    (P : Pack G A f a T) (za : Miss G z a) (u : α) (hu : u ∈ W) : Miss G u (f 6) := by
  have cu := Z.pick _ hu
  refine cu.neg 6 ?_
  intro u6
  have u5 := cu.sixFive c Z P za u6
  have no6 (b) (hb : b ∈ T) : Miss G b (f 6) := by
    have cb := P.pick b hb
    refine cb.neg 6 ?_
    intro b6
    have b5 := cb.sixFive c P Z za.symm b6
    exact cu.separate c P za Z cb (c.t.thin (c.e 5).ne u5.symm u6.symm b5.symm b6.symm)
  obtain ⟨_,b,d,cb,cd,bd,b2,b4,b5,b6,d3,d4,d5,d6⟩ := P.duo c no6
  have ua := cu.other c Z P za
  have u3 := cu.before c 3 u5
  have u4 := cu.before c 4 u6
  by_cases no3 : ¬ G.Adj b (f 3)
  · have b3 := cb.neg 3 no3
    have ub := cu.across c cb (cu.separate c P za Z cb) u5 b4 (c.e 4).symm
    by_cases u2 : G.Adj u (f 2)
    · exact c.no8 c.hx [a,b,f 4,f 3,f 2,u,f 6] rfl <|
        .step (c.m 0) P.e ⟨cb.x.symm,c.far 0 4,c.far 0 3,c.far 0 2,cu.x.symm,c.far 0 6,trivial⟩ <|
        .step P.m cb.e ⟨P.far 4,P.far 3,P.far 2,ua.symm,P.far 6,trivial⟩ <|
        .step cb.m b4 ⟨b3,b2,ub.symm,b6,trivial⟩ <|
        .step (c.m 4) (c.e 3).symm ⟨(c.far 2 4).symm,u4.symm,c.far 4 6,trivial⟩ <|
        .step (c.m 3) (c.e 2).symm ⟨u3.symm,c.far 3 6,trivial⟩ <|
        .step (c.m 2) u2.symm ⟨c.far 2 6,trivial⟩ <|
        .step cu.m u6 trivial <|
        .last (c.m 6)
    have u2 := cu.neg 2 u2
    have bz := cb.other c P Z za.symm
    exact c.no9 [f 2,f 3,f 4,b,a,f 0,z,u,f 6] rfl <|
      .step (c.m 2) (c.e 2) ⟨c.far 2 4,b2.symm,(P.far 2).symm,(c.far 0 2).symm,(Z.far 2).symm,u2.symm,c.far 2 6,trivial⟩ <|
      .step (c.m 3) (c.e 3) ⟨b3.symm,(P.far 3).symm,(c.far 0 3).symm,(Z.far 3).symm,u3.symm,c.far 3 6,trivial⟩ <|
      .step (c.m 4) b4.symm ⟨(P.far 4).symm,(c.far 0 4).symm,(Z.far 4).symm,u4.symm,c.far 4 6,trivial⟩ <|
      .step cb.m cb.e.symm ⟨cb.x,bz,ub.symm,b6,trivial⟩ <|
      .step P.m P.e.symm ⟨za.symm,ua.symm,P.far 6,trivial⟩ <|
      .step (c.m 0) Z.e ⟨cu.x.symm,c.far 0 6,trivial⟩ <|
      .step Z.m cu.e ⟨Z.far 6,trivial⟩ <|
      .step cu.m u6 trivial <|
      .last (c.m 6)
  have b3 := not_not.mp no3
  by_cases no2 : ¬ G.Adj d (f 2)
  · have d2 := cd.neg 2 no2
    exact c.no8 c.hy [f 2,f 3,b,a,d,f 5,f 6] rfl <|
      .step (c.m 1) (c.e 1) ⟨c.far 1 3,cb.y.symm,(P.far 1).symm,cd.y.symm,c.far 1 5,c.far 1 6,trivial⟩ <|
      .step (c.m 2) (c.e 2) ⟨b2.symm,(P.far 2).symm,d2.symm,c.far 2 5,c.far 2 6,trivial⟩ <|
      .step (c.m 3) b3.symm ⟨(P.far 3).symm,d3.symm,c.far 3 5,c.far 3 6,trivial⟩ <|
      .step cb.m cb.e.symm ⟨bd,b5,b6,trivial⟩ <|
      .step P.m cd.e ⟨P.far 5,P.far 6,trivial⟩ <|
      .step cd.m d5 ⟨d6,trivial⟩ <|
      .step (c.m 5) (c.e 5) trivial <|
      .last (c.m 6)
  have d2 := not_not.mp no2
  have dz := cd.other c P Z za.symm
  have sep := cu.separate c P za Z cd
  have ud := cu.across c cd sep u6 d5 (c.e 5).symm
  have u2 := cu.neg 2 fun e => sep (c.t.thin (c.far 2 5).2 e.symm u5.symm d2.symm d5.symm)
  exact c.no9 [f 4,f 3,f 2,d,a,f 0,z,u,f 6] rfl <|
    .step (c.m 4) (c.e 3).symm ⟨(c.far 2 4).symm,d4.symm,(P.far 4).symm,(c.far 0 4).symm,(Z.far 4).symm,u4.symm,c.far 4 6,trivial⟩ <|
    .step (c.m 3) (c.e 2).symm ⟨d3.symm,(P.far 3).symm,(c.far 0 3).symm,(Z.far 3).symm,u3.symm,c.far 3 6,trivial⟩ <|
    .step (c.m 2) d2.symm ⟨(P.far 2).symm,(c.far 0 2).symm,(Z.far 2).symm,u2.symm,c.far 2 6,trivial⟩ <|
    .step cd.m cd.e.symm ⟨cd.x,dz,ud.symm,d6,trivial⟩ <|
    .step P.m P.e.symm ⟨za.symm,ua.symm,P.far 6,trivial⟩ <|
    .step (c.m 0) Z.e ⟨cu.x.symm,c.far 0 6,trivial⟩ <|
    .step Z.m cu.e ⟨Z.far 6,trivial⟩ <|
    .step cu.m u6 trivial <|
    .last (c.m 6)

/-- Rows 11 and 12. The choice at f 4 has no earlier contact. -/
lemma Duo.missThree (L : Duo G A f z u v) (c : Base G A I f)
    (Z : Pack G A f z W) (P : Pack G A f a T) (za : Miss G z a)
    (R : Duo G A f a b d) : Miss G u (f 3) := by
  obtain ⟨cu,_,_,u2,u4,u5,u6,_,_,_,_⟩ := L
  obtain ⟨_,cd,_,_,_,_,_,d3,_,d5,d6⟩ := R
  refine cu.neg 3 ?_
  intro u3
  have dz := cd.other c P Z za.symm
  have ud := cu.across c cd (cu.separate c P za Z cd) u4 d5 (c.e 4)
  by_cases d2 : G.Adj d (f 2)
  · exact c.no8 c.hx [z,u,f 3,f 2,d,f 5,f 6] rfl <|
      .step (c.m 0) Z.e ⟨cu.x.symm,c.far 0 3,c.far 0 2,cd.x.symm,c.far 0 5,c.far 0 6,trivial⟩ <|
      .step Z.m cu.e ⟨Z.far 3,Z.far 2,dz.symm,Z.far 5,Z.far 6,trivial⟩ <|
      .step cu.m u3 ⟨u2,ud,u5,u6,trivial⟩ <|
      .step (c.m 3) (c.e 2).symm ⟨d3.symm,c.far 3 5,c.far 3 6,trivial⟩ <|
      .step (c.m 2) d2.symm ⟨c.far 2 5,c.far 2 6,trivial⟩ <|
      .step cd.m d5 ⟨d6,trivial⟩ <|
      .step (c.m 5) (c.e 5) trivial <|
      .last (c.m 6)
  have d2 := cd.neg 2 d2
  have ua := cu.other c Z P za
  exact c.no9 [f 2,f 3,u,z,f 0,a,d,f 5,f 6] rfl <|
    .step (c.m 2) (c.e 2) ⟨u2.symm,(Z.far 2).symm,(c.far 0 2).symm,(P.far 2).symm,d2.symm,c.far 2 5,c.far 2 6,trivial⟩ <|
    .step (c.m 3) u3.symm ⟨(Z.far 3).symm,(c.far 0 3).symm,(P.far 3).symm,d3.symm,c.far 3 5,c.far 3 6,trivial⟩ <|
    .step cu.m cu.e.symm ⟨cu.x,ua,ud,u5,u6,trivial⟩ <|
    .step Z.m Z.e.symm ⟨za,dz.symm,Z.far 5,Z.far 6,trivial⟩ <|
    .step (c.m 0) P.e ⟨cd.x.symm,c.far 0 5,c.far 0 6,trivial⟩ <|
    .step P.m cd.e ⟨P.far 5,P.far 6,trivial⟩ <|
    .step cd.m d5 ⟨d6,trivial⟩ <|
    .step (c.m 5) (c.e 5) trivial <|
    .last (c.m 6)

/-- Rows 13–15. A contact at f 2 is impossible regardless of the remaining cross edges. -/
lemma Duo.missTwo (R : Duo G A f a b d) (c : Base G A I f)
    (Z : Pack G A f z W) (P : Pack G A f a T) (za : Miss G z a)
    (L : Duo G A f z u v) : Miss G d (f 2) := by
  have b3 := R.missThree c P Z za.symm L
  obtain ⟨cu,cv,uv,u2,u4,u5,_,v3,v4,v5,_⟩ := L
  obtain ⟨cb,cd,bd,b2,b4,b5,_,d3,d4,d5,_⟩ := R
  refine cd.neg 2 ?_
  intro d2
  have dz := cd.other c P Z za.symm
  have bz := cb.other c P Z za.symm
  have sep := cv.separate c P za Z cd
  have v2 := cv.neg 2 fun e => sep (c.t.thin (c.far 2 5).2 e.symm v5.symm d2.symm d5.symm)
  have vb := cv.across c cb (cv.separate c P za Z cb) v5 b4 (c.e 4).symm
  by_cases vd : G.Adj v d
  · exact c.no8 c.hx [z,v,d,f 2,f 3,f 4,b] rfl <|
      .step (c.m 0) Z.e ⟨cv.x.symm,cd.x.symm,c.far 0 2,c.far 0 3,c.far 0 4,cb.x.symm,trivial⟩ <|
      .step Z.m cv.e ⟨dz.symm,Z.far 2,Z.far 3,Z.far 4,bz.symm,trivial⟩ <|
      .step cv.m vd ⟨v2,v3,v4,vb,trivial⟩ <|
      .step cd.m d2 ⟨d3,d4,bd.symm,trivial⟩ <|
      .step (c.m 2) (c.e 2) ⟨c.far 2 4,b2.symm,trivial⟩ <|
      .step (c.m 3) (c.e 3) ⟨b3.symm,trivial⟩ <|
      .step (c.m 4) b4.symm trivial <|
      .last cb.m
  have vd : Miss G v d := ⟨vd,sep⟩
  have ud := cu.across c cd (cu.separate c P za Z cd) u4 d5 (c.e 4)
  by_cases ub : G.Adj u b
  · exact c.no8 c.hy [f 2,d,f 5,v,z,u,b] rfl <|
      .step (c.m 1) (c.e 1) ⟨cd.y.symm,c.far 1 5,cv.y.symm,(Z.far 1).symm,cu.y.symm,cb.y.symm,trivial⟩ <|
      .step (c.m 2) d2.symm ⟨c.far 2 5,v2.symm,(Z.far 2).symm,u2.symm,b2.symm,trivial⟩ <|
      .step cd.m d5 ⟨vd.symm,dz,ud.symm,bd.symm,trivial⟩ <|
      .step (c.m 5) v5.symm ⟨(Z.far 5).symm,u5.symm,b5.symm,trivial⟩ <|
      .step cv.m cv.e.symm ⟨uv.symm,vb,trivial⟩ <|
      .step Z.m cu.e ⟨bz.symm,trivial⟩ <|
      .step cu.m ub trivial <|
      .last cb.m
  have ub : Miss G u b := ⟨ub,cu.separate c P za Z cb⟩
  have ua := cu.other c Z P za
  exact c.no8 c.hy [f 2,d,a,b,f 4,u,z] rfl <|
    .step (c.m 1) (c.e 1) ⟨cd.y.symm,(P.far 1).symm,cb.y.symm,c.far 1 4,cu.y.symm,(Z.far 1).symm,trivial⟩ <|
    .step (c.m 2) d2.symm ⟨(P.far 2).symm,b2.symm,c.far 2 4,u2.symm,(Z.far 2).symm,trivial⟩ <|
    .step cd.m cd.e.symm ⟨bd.symm,d4,ud.symm,dz,trivial⟩ <|
    .step P.m cb.e ⟨P.far 4,ua.symm,za.symm,trivial⟩ <|
    .step cb.m b4 ⟨ub.symm,bz,trivial⟩ <|
    .step (c.m 4) u4.symm ⟨(Z.far 4).symm,trivial⟩ <|
    .step cu.m cu.e.symm trivial <|
    .last Z.m

end PureFive

open PureFive

lemma pure_pair (t : Setting G A I k) (s : Short G A I k)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) (hi : k < (I (f 0)).card)
    (hy : k < (I (f 1)).card)
    {z : α} (mz : z ∈ A) (ez : G.Adj (f 0) z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (five : k = 5)
    {a : α} (ma : a ∈ A) (ea : G.Adj (f 0) a)
    (am : ∀ i, 1 ≤ i → i < k+2 → Miss G a (f i))
    (za : Miss G z a) :
    (I z).card = 3 ∧ (∃ u v, SpareSingle G A z u f k 4 ∧ SpareSingle G A z v f k 5) := by
  subst k
  have c : Base G A I f := ⟨t,s,p,hi,hy⟩
  obtain ⟨W,Z,bound⟩ := c.pack mz ez miss
  obtain ⟨T,P,_⟩ := c.pack ma ea am
  obtain ⟨size,u,v,L⟩ := Z.duo c (Z.no6 c P za)
  obtain ⟨_,b,d,R⟩ := P.duo c (P.no6 c Z za.symm)
  refine ⟨?_,u,v,⟨L.left.m,L.left.e,L.l4,?_⟩,⟨L.right.m,L.right.e,L.r5,?_⟩⟩
  · have low := t.floorI z mz
    omega
  · intro i ih ne
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact L.left.x
    · exact L.left.y
    · exact L.l2
    · exact L.missThree c Z P za R
    · exact L.l5
    · exact L.l6
  · intro i ih ne
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact L.right.x
    · exact L.right.y
    · exact L.missTwo c P Z za.symm R
    · exact L.r3
    · exact L.r4
    · exact L.r6

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

open Labelled

-- Read the path backwards while prepending its vertices.
omit [Fintype α] [DecidableEq α] in
private lemma three_path (s : Short G A I k) (five : k = 5)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) (hy : k < (I (f 1)).card)
    {z b v w u : α} (hv : SpareSingle G A z v f k 5)
    (hw : SpareSingle G A b w f k 4)
    (mb : b ∈ A) (xb : G.Adj (f 0) b)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G b (f i))
    (mu : u ∈ A) (vu : G.Adj v u) (ux : Miss G u (f 0)) (uy : Miss G u (f 1))
    (u4 : Miss G u (f 4)) (u5 : Miss G u (f 5))
    (bv : Miss G b v) (bu : Miss G b u) (wv : Miss G w v) (wu : Miss G w u) : False := by
  have one : ChainIn G A (fun _ => u) 1 :=
    ⟨fun _ _ => mu, by intros; omega, by intros; omega⟩
  have c2 := addFront one hv.mem vu (by intros; omega)
  have c3 := addFront c2 (p.mem 5 (by omega)) hv.edge.symm (by
    rintro (_|_|i) lo up
    · omega
    · exact u5.symm
    · omega)
  have c4 := addFront c3 (p.mem 4 (by omega)) (p.edge 4 (by omega)) (by
    rintro (_|_|_|i) lo up
    · omega
    · exact (hv.off 4 (by omega) (by decide)).symm
    · exact u4.symm
    · omega)
  have c5 := addFront c4 hw.mem hw.edge (by
    rintro (_|_|_|_|i) lo up
    · omega
    · exact hw.off 5 (by omega) (by decide)
    · exact wv
    · exact wu
    · omega)
  have c6 := addFront c5 mb hw.near (by
    rintro (_|_|_|_|_|i) lo up
    · omega
    · exact miss 4 (by decide) (by omega)
    · exact miss 5 (by decide) (by omega)
    · exact bv
    · exact bu
    · omega)
  have c7 := addFront c6 (p.mem 0 (by omega)) xb (by
    rintro (_|_|_|_|_|_|i) lo up
    · omega
    · exact (hw.off 0 (by omega) (by decide)).symm
    · exact p.skip 0 4 (by omega) (by decide)
    · exact p.skip 0 5 (by omega) (by decide)
    · exact (hv.off 0 (by omega) (by decide)).symm
    · exact ux.symm
    · omega)
  have c8 := addFront c7 (p.mem 1 (by omega)) (p.edge 0 (by omega)).symm (by
    rintro (_|_|_|_|_|_|_|i) lo up
    · omega
    · exact (miss 1 (by decide) (by omega)).symm
    · exact (hw.off 1 (by omega) (by decide)).symm
    · exact p.skip 1 4 (by omega) (by decide)
    · exact p.skip 1 5 (by omega) (by decide)
    · exact (hv.off 1 (by omega) (by decide)).symm
    · exact uy.symm
    · omega)
  subst k
  exact s _ c8 hy

-- At least four independent neighbors are available at the contact v.
private lemma three_tail (t : Setting G A I k) (five : k = 5)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) {z v : α}
    (mz : z ∈ A) (xz : G.Adj (f 0) z) (z5 : Miss G z (f 5))
    (small : (I z).card = 3) (hv : SpareSingle G A z v f k 5) :
    ∃ u ∈ A, G.Adj v u ∧ Miss G u (f 0) ∧ Miss G u (f 1) ∧
      Miss G u (f 4) ∧ Miss G u (f 5) := by
  have big := (odd_minimum t (by omega) mz (by omega)).2 v hv.mem hv.near
  have init : Choice G A v {z,f 5} := by
    have mem (a) (ma : a ∈ ({z,f 5} : Finset α)) : a = z ∨ a = f 5 := by simpa using ma
    refine ⟨?_,?_,?_⟩
    · intro a ma
      rcases mem a ma with rfl | eq
      · exact mz
      · rw [eq]; exact p.mem 5 (by omega)
    · intro a ma
      rcases mem a ma with rfl | eq
      · exact hv.near.symm
      · rw [eq]; exact hv.edge
    · intro a ma b mb ne
      rcases mem a ma with rfl | ha <;> rcases mem b mb with rfl | hb
      · exact (ne rfl).elim
      · rw [hb]; exact z5.1
      · rw [ha]; exact z5.symm.1
      · exact (ne (ha.trans hb.symm)).elim
  obtain ⟨J,ch,sub,num⟩ := extend_choice G t.thin A v _ init _ (t.local_choice v)
  have zj : z ∈ J := sub (by simp)
  have fj : f 5 ∈ J := sub (by simp)
  let T := (J.erase z).erase (f 5)
  have size : 2 ≤ T.card := by
    have a := card_erase_add_one zj
    have b : T.card + 1 = (J.erase z).card :=
      card_erase_add_one (mem_erase.mpr ⟨z5.2.symm,fj⟩)
    omega
  have inJ (a) (ma : a ∈ T) : a ∈ J := (mem_erase.mp (mem_erase.mp ma).2).2
  have vy := hv.off 1 (by omega) (by decide)
  have exists_u : ∃ u ∈ T, ¬ G.Adj u (f 1) := by
    by_contra! all
    have at_most : T.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ma b mb
      exact t.thin vy.2 (ch.2.1 a (inJ a ma)) (all a ma).symm
        (ch.2.1 b (inJ b mb)) (all b mb).symm
    omega
  obtain ⟨u,mu,no⟩ := exists_u
  have vu := ch.2.1 u (inJ u mu)
  have vx := hv.off 0 (by omega) (by decide)
  have v4 := hv.off 4 (by omega) (by decide)
  have ne {a : α} (h : Miss G v a) : u ≠ a := fun eq => h.1 (eq ▸ vu)
  obtain ⟨u5,rest⟩ := mem_erase.mp mu
  have uz := (mem_erase.mp rest).1
  refine ⟨u,ch.1 (inJ u mu),vu,⟨?_,ne vx⟩,⟨no,ne vy⟩,⟨?_,ne v4⟩,
    ⟨ch.2.2 (inJ u mu) fj u5,u5⟩⟩
  · intro h
    exact uz (t.thin vx.2 vu h.symm hv.near.symm xz)
  · intro h
    exact u5 (t.thin v4.2 vu h.symm hv.edge (p.edge 4 (by omega)))

-- A minimum spare cannot have a fourth neighbor in A.
private lemma three_full (t : Setting G A I k) (five : k = 5)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) {b w r u : α}
    (mb : b ∈ A) (xb : G.Adj (f 0) b) (small : (I b).card = 3)
    (hw : SpareSingle G A b w f k 4) (hr : SpareSingle G A b r f k 5)
    (mu : u ∈ A) (ux : Miss G u (f 0)) (u4 : Miss G u (f 4)) (u5 : Miss G u (f 5)) :
    Miss G b u := by
  have uw : u ≠ w := fun eq => u4.1 (eq ▸ hw.edge)
  have ur : u ≠ r := fun eq => u5.1 (eq ▸ hr.edge)
  have xw := (hw.off 0 (by omega) (by decide)).2.symm
  have xr := (hr.off 0 (by omega) (by decide)).2.symm
  have wr : w ≠ r := fun eq => (hr.off 4 (by omega) (by decide)).1 (eq ▸ hw.edge)
  refine ⟨?_,fun eq => ux.1 (eq ▸ xb.symm)⟩
  intro bu
  let D : Finset α := {u,f 0,w,r}
  have info (a) (ma : a ∈ D) : a ∈ A ∧ G.Adj b a := by
    simp only [D,mem_insert,mem_singleton] at ma
    rcases ma with h | h | h | h
    · rw [h]; exact ⟨mu,bu⟩
    · rw [h]; exact ⟨p.mem 0 (by omega),xb.symm⟩
    · rw [h]; exact ⟨hw.mem,hw.near⟩
    · rw [h]; exact ⟨hr.mem,hr.near⟩
  have indep := (odd_minimum t (by omega) mb (by omega)).1
  have maxD := t.maximum b mb D (fun a h => (info a h).1) (fun a h => (info a h).2)
    (fun a ha c hc _ => indep a (info a ha).1 c (info c hc).1 (info a ha).2 (info c hc).2)
  have size : D.card = 4 := by
    unfold D
    rw [card_insert_of_notMem (by simp [ux.2,uw,ur]),card_insert_of_notMem (by simp [xw,xr]),
      card_insert_of_notMem (by simp [wr]),card_singleton]
  omega

-- A different spare b must use the edge from its choice w to the fixed tail u.
private lemma three_contact (t : Setting G A I k) (s : Short G A I k) (five : k = 5)
    {f : ℕ → α} (p : ChainIn G A f (k+2)) (hy : k < (I (f 1)).card)
    {z b v w r u : α} (xz : G.Adj (f 0) z) (hv : SpareSingle G A z v f k 5)
    (mb : b ∈ A) (xb : G.Adj (f 0) b) (ne : b ≠ z)
    (miss : ∀ i, 1 ≤ i → i < k+2 → Miss G b (f i))
    (small : (I b).card = 3) (hw : SpareSingle G A b w f k 4)
    (hr : SpareSingle G A b r f k 5)
    (mu : u ∈ A) (vu : G.Adj v u) (ux : Miss G u (f 0)) (uy : Miss G u (f 1))
    (u4 : Miss G u (f 4)) (u5 : Miss G u (f 5)) : G.Adj u w := by
  by_contra no
  have vx := hv.off 0 (by omega) (by decide)
  have v4 := hv.off 4 (by omega) (by decide)
  have bv : Miss G b v := by
    refine ⟨?_,fun eq => vx.1 (eq ▸ xb.symm)⟩
    intro e
    exact ne (t.thin vx.2 e.symm xb hv.near.symm xz)
  have wv : Miss G w v := by
    refine ⟨?_,fun eq => v4.1 (eq ▸ hw.edge)⟩
    intro e
    exact (hw.off 5 (by omega) (by decide)).2
      (t.thin v4.2 e.symm hw.edge.symm hv.edge (p.edge 4 (by omega)))
  have wu : Miss G w u := ⟨fun e => no e.symm,fun eq => u4.1 (eq ▸ hw.edge)⟩
  have bu := three_full t five p mb xb small hw hr mu ux u4 u5
  exact three_path s five p hy hv hw mb xb miss mu vu ux uy u4 u5 bv bu wv wu

lemma no_three_at_five (t : Setting G A I k) (s : Short G A I k)
    (five : k = 5) {f : ℕ → α} (p : ChainIn G A f (k+2)) (hy : k < (I (f 1)).card)
    (Z : Finset α) (ch : Choice G A (f 0) Z) (sz : 3 ≤ Z.card)
    (miss : ∀ z ∈ Z, ∀ i, 1 ≤ i → i < k+2 → Miss G z (f i))
    (pure : ∀ z ∈ Z, (I z).card = 3 ∧
      ∃ u v, SpareSingle G A z u f k 4 ∧ SpareSingle G A z v f k 5) : False := by
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨small,_,v,_,hv⟩ := pure z mz
  have xz := ch.2.1 z mz
  obtain ⟨u,mu,vu,ux,uy,u4,u5⟩ := three_tail t five p (ch.1 mz) xz
    (miss z mz 5 (by decide) (by omega)) small hv
  have contact (b) (m : b ∈ Z.erase z) :
      ∃ w, G.Adj b w ∧ G.Adj u w ∧ G.Adj (f 4) w ∧ w ≠ f 0 := by
    obtain ⟨ne,mb⟩ := mem_erase.mp m
    obtain ⟨low,w,r,hw,hr⟩ := pure b mb
    have edge := three_contact t s five p hy xz hv (ch.1 mb) (ch.2.1 _ mb) ne
      (miss b mb) low hw hr mu vu ux uy u4 u5
    exact ⟨w,hw.near,edge,hw.edge.symm,(hw.off 0 (by omega) (by decide)).2⟩
  have bound : (Z.erase z).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro b mb c mc
    obtain ⟨w,bw,uw,fw,wx⟩ := contact b mb
    obtain ⟨r,cr,ur,fr,_⟩ := contact c mc
    have eq := t.thin u4.2 uw fw ur fr
    subst r
    exact t.thin wx bw.symm (ch.2.1 _ (mem_erase.mp mb).2)
      cr.symm (ch.2.1 _ (mem_erase.mp mc).2)
  have := card_erase_add_one mz
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma no_five (t : Setting G A I k) (s : Short G A I k) (five : k = 5) : False := by
  classical
  obtain ⟨x,mx,high⟩ := large_at_five t s five (strict_five t s five)
  let S := A.filter (G.Adj x)
  let U := A.filter (Miss G x)
  have p : Partition G A x S U := ⟨mx,fun y => by simp only [S,mem_filter],
    fun y => by simp only [U,mem_filter]⟩
  obtain ⟨f,q,hy⟩ := high_first t p s (by omega)
  have a := q.inside p (Subset.refl U)
  obtain ⟨Z,ch,sz,miss⟩ := spares t a
  rw [← q.src] at high
  have three : 3 ≤ Z.card := by omega
  apply no_three_at_five t s five a hy Z ch three miss
  intro z mz
  have num := card_erase_add_one mz
  obtain ⟨b,mb⟩ := card_pos.mp (show 0 < (Z.erase z).card by omega)
  obtain ⟨ne,bz⟩ := mem_erase.mp mb
  exact pure_pair t s a (by omega) hy (ch.1 mz) (ch.2.1 _ mz) (miss _ mz) five
    (ch.1 bz) (ch.2.1 _ bz) (miss _ bz) ⟨ch.2.2 mz bz ne.symm,ne.symm⟩

end

-- 10. Bound the mean excess and interpolate the remaining polynomial inequalities.

def MiddleExit : Prop :=
  ∀ (k j p t h M n G r : ℝ)
    (_ : 6 ≤ k) (_ : k ≤ 10) (_ : k = 7 ∨ p = 0) (_ : 0 ≤ p) (_ : 2*p ≤ j)
    (_ : 1 ≤ j) (_ : j ≤ M) (_ : 0 ≤ t) (_ : t ≤ k)
    (_ : 1 ≤ G) (_ : (j+1)*(t+1) ≤ (M+1)*G) (_ : 0 ≤ r)
    (_ : 1+j+p ≤ h) (_ : h+(k-1)*(k+M) ≤ n)
    (_ : h+59/20*j ≤ (j+1)*(t+1)+2*p)
    (_ : n+2*h ≤ k^2+k-1+(k-49/10)*j+3*(j+1)*t+6*p)
    (_ : 4*((j+1)*(t+1)-h)-j+4*p ≤ M*(j-1))
    (_ : t^2+j+p+G+(2*(j+1)+2*p-M-k)*r+2*(j+1)^2*r^2/j ≤ h),
    h*(k+j)^2 ≤ n*(h+k+j-1) → False

section
private lemma middle_l_cancel {a b d : ℝ} (hd : 0 < d) (h : d*a ≤ d*b) : a ≤ b := by
  by_contra! hba
  exact (not_le.mpr (mul_lt_mul_of_pos_left hba hd)) h

-- If j is small, the two bounds on M eliminate the nonnegative slack W.
private lemma middle_l_j {k j M W : ℝ} (hk : 6 ≤ k) (hj : 1 ≤ j) (hw : 0 ≤ W)
    (lo : 44/5*j+4*W ≤ M*(j-1))
    (hi : (k-1)*M ≤ 2*k-4+(k+19/20)*j+3*W) : 6 ≤ j := by
  by_contra! small
  have hk₁ : 0 < k-1 := by linarith only [hk]
  have h₁ : 3*(j-1) ≤ 4*(k-1) := by linarith only [small,hk]
  have h₂ : (k-1)*M ≤ 10*(k-1)+3*W := by
    have pos : 0 ≤ k+19/20 := by linarith only [hk]
    linarith only [hi,mul_le_mul_of_nonneg_left small.le pos,hk]
  have h₃ : 44/5*j ≤ 10*(j-1) := by
    apply middle_l_cancel hk₁
    linarith only [mul_le_mul_of_nonneg_left lo hk₁.le,
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hj),mul_le_mul_of_nonneg_right h₁ hw]
  linarith only [small,h₃]

-- Complete the square in the nonnegative parameter r.
private lemma middle_l_square {j D t p h G r : ℝ} (hj : 1 ≤ j) (hr : 0 ≤ r)
    (hc : t^2+j+p+G-D*r+2*(j+1)^2*r^2/j ≤ h) (a : ℝ) (ha : D ≤ a*(j+1)) :
    t^2+j+p+G ≤ h+a^2*j/8 := by
  have pos : 0 < j := by linarith only [hj]
  have hdiv : 2*(j+1)^2*r^2/j ≤ h-(t^2+j+p+G-D*r) := by linarith only [hc]
  apply middle_l_cancel pos
  linarith only [(div_le_iff₀ pos).mp hdiv,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hr pos.le),sq_nonneg (4*(j+1)*r-a*j)]

-- Bound t*(j+1-t) by k*(j-6)+49/4 and improve the coefficient of D.
private lemma middle_l_step {k j D t c a : ℝ}
    (hk : 6 ≤ k) (hk' : k ≤ 10) (hj : 6 ≤ j) (ht : t ≤ k)
    (bd : (k-1)*D ≤ k^2-k-2-(k+29/10+3*c)*j+3*t*(j+1-t))
    (ha : 0 ≤ a) (coef : 2*k-29/10-3*c ≤ a*(k-1)) : D ≤ a*(j+1) := by
  have pos : 0 < k-1 := by linarith only [hk]
  have hj₀ : 0 ≤ j := by linarith only [hj]
  apply middle_l_cancel pos
  linarith only [bd,hk,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk'),
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hj),sq_nonneg (t-7/2),
    mul_le_mul_of_nonneg_right coef hj₀,mul_nonneg ha pos.le]

-- On [13,20] a square centered at 7 suffices for the sharper estimate.
private lemma middle_l_twenty {k j D t : ℝ}
    (hk : 6 ≤ k) (hk' : k ≤ 10) (hj : 13 ≤ j) (hj' : j ≤ 20) (ht : t ≤ k)
    (bd : (k-1)*D ≤ k^2-k-2-(k+29/10+3*(1/2))*j+3*t*(j+1-t)) :
    D ≤ 89/100*(j+1) := by
  apply middle_l_cancel (show 0 < k-1 by linarith only [hk])
  linarith only [bd,hk,hk',hj',mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk'),
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hj'),
    mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hj),sq_nonneg (t-7)]

-- For j ≤ 13, the full interval bounds on both variables control the two quadratics.
private lemma middle_l_small {k j D t p h M G : ℝ}
    (hk : 6 ≤ k) (hk' : k ≤ 10) (h₇ : k = 7 ∨ p = 0) (hp' : 2*p ≤ j)
    (hj : 6 ≤ j) (hj' : j ≤ 13) (hM : j ≤ M) (hg : 1 ≤ G)
    (hgu : (j+1)*(t+1) ≤ (M+1)*G) (hw : h+59/20*j ≤ (j+1)*(t+1)+2*p)
    (eq : D = M+k-2*(j+1)-2*p)
    (bd : ∀ c : ℝ, t^2+c*j+p+1 ≤ h →
      (k-1)*D ≤ k^2-k-2-(k+29/10+3*c)*j+3*t*(j+1-t))
    (sq : ∀ a : ℝ, D ≤ a*(j+1) → t^2+j+p+G ≤ h+a^2*j/8)
    (base : t^2+1/2*j+p+1 ≤ h) :
    t^2+j+p+1 ≤ h ∧ 15/2 ≤ j ∧ (p = 0 → 9 ≤ j) := by
  have pos : 0 < k-1 := by linarith only [hk]
  have kquad := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk')
  have jquad := mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hj')
  have tquad := sq_nonneg (2*t-(j+1))
  have d₁ : D ≤ 3/4*(j+1) := by
    apply middle_l_cancel pos
    linarith only [bd _ base,hk,hk',hj,hj',kquad,jquad,tquad,
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hj),
      mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hj')]
  have better : t^2+7/8*j+p+1 ≤ h := by linarith only [sq _ d₁,hg,hj]
  have htime : 93/40*j ≤ t*(j+1-t) := by linarith only [better,hw,hp']
  have j₇ : 7 ≤ j := by
    by_contra! small
    linarith only [htime,tquad,mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr small.le),small]
  have t₂ : 12/5 ≤ t := by
    by_contra! small
    have pos' : 0 ≤ j+1-t-12/5 := by linarith only [small,j₇]
    linarith only [htime,mul_nonneg (sub_nonneg.mpr small.le) pos',hj']
  have jquad' := mul_nonneg (sub_nonneg.mpr j₇) (sub_nonneg.mpr hj')
  have prod := mul_le_mul_of_nonneg_left t₂ (show 0 ≤ j+1 by linarith only [hj])
  have mpos : 0 < M+1 := by linarith only [hM,hj]
  have sharper := bd _ better
  have full : t^2+j+p+1 ≤ h := by
    rcases h₇ with seven | zero
    · have d₂ : D ≤ 3/10*(j+1) := by
        apply middle_l_cancel pos
        rw [seven] at sharper ⊢
        linarith only [sharper,j₇,hj',jquad',tquad]
      have g₂ : 23/20 ≤ G := by
        apply middle_l_cancel mpos
        linarith only [prod,hgu,eq,d₂,seven,hp',hj',j₇]
      linarith only [sq _ d₂,g₂,hj']
    · have d₂ : D ≤ 2/5*(j+1) := by
        apply middle_l_cancel pos
        linarith only [sharper,hk,hk',j₇,hj',kquad,jquad',tquad,
          mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr j₇),
          mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hj')]
      have g₂ : 13/10 ≤ G := by
        apply middle_l_cancel mpos
        linarith only [prod,hgu,eq,d₂,zero,hk,hj]
      linarith only [sq _ d₂,g₂,hj']
  refine ⟨full,?_,?_⟩
  · by_contra! small
    linarith only [hw,full,hp',tquad,small,
      mul_nonneg (sub_nonneg.mpr j₇) (sub_nonneg.mpr small.le)]
  · intro zero
    by_contra! small
    linarith only [hw,full,zero,tquad,j₇,small,
      mul_nonneg (sub_nonneg.mpr j₇) (sub_nonneg.mpr small.le)]

lemma middle_lower (k j p t h M n G r : ℝ)
    (hk : 6 ≤ k) (hk' : k ≤ 10) (h₇ : k = 7 ∨ p = 0) (hp : 0 ≤ p) (hp' : 2*p ≤ j)
    (hj : 1 ≤ j) (hM : j ≤ M) (ht : 0 ≤ t) (ht' : t ≤ k)
    (hg : 1 ≤ G) (hgu : (j+1)*(t+1) ≤ (M+1)*G) (hr : 0 ≤ r)
    (hf : 1+j+p ≤ h) (hl : h+(k-1)*(k+M) ≤ n)
    (hw : h+59/20*j ≤ (j+1)*(t+1)+2*p)
    (hu : n+2*h ≤ k^2+k-1+(k-49/10)*j+3*(j+1)*t+6*p)
    (hb : 4*((j+1)*(t+1)-h)-j+4*p ≤ M*(j-1))
    (hc : t^2+j+p+G+(2*(j+1)+2*p-M-k)*r+2*(j+1)^2*r^2/j ≤ h) :
    t^2+3/5*j+p+1 ≤ h ∧
    (13 ≤ j → j ≤ 20 → t^2+9/10*j+p+1 ≤ h) ∧
    (j ≤ 13 → t^2+j+p+1 ≤ h ∧ 15/2 ≤ j ∧ (p = 0 → 9 ≤ j)) := by
  let W := (j+1)*(t+1)-h+2*p-59/20*j
  have w₀ : 0 ≤ W := by unfold W; linarith only [hw]
  have lo : 44/5*j+4*W ≤ M*(j-1) := by unfold W; linarith only [hb,hp']
  have hi : (k-1)*M ≤ 2*k-4+(k+19/20)*j+3*W := by unfold W; linarith only [hl,hu]
  have j₆ := middle_l_j hk hj w₀ lo hi
  let D := M+k-2*(j+1)-2*p
  have raw : (k-1)*D ≤ k^2-k+1-(k+29/10)*j+3*(j+1)*t-3*h := by
    unfold D
    linarith only [hl,hu,mul_nonneg (show 0 ≤ 2*k-8 by linarith only [hk]) hp]
  have bd (c : ℝ) (hh : t^2+c*j+p+1 ≤ h) :
      (k-1)*D ≤ k^2-k-2-(k+29/10+3*c)*j+3*t*(j+1-t) := by
    linarith only [raw,hh,hp]
  have hc' : t^2+j+p+G-D*r+2*(j+1)^2*r^2/j ≤ h := by
    unfold D
    linarith only [hc]
  have sq := middle_l_square hj hr hc'
  have first : D ≤ 10/3*(j+1) := by
    apply middle_l_cancel (show 0 < k-1 by linarith only [hk])
    linarith only [raw,hf,hp,hk,hk',j₆,
      mul_le_mul (le_refl (j+1)) ht' ht (show 0 ≤ j+1 by linarith only [hj]),
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk'),
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr j₆)]
  have h₁ : t^2+(-1/2)*j+p+1 ≤ h := by linarith only [sq _ first,j₆,hg]
  have d₂ : D ≤ 9/4*(j+1) :=
    middle_l_step hk hk' j₆ ht' (bd _ h₁) (by norm_num) (by linarith only [hk])
  have h₂ : t^2+1/3*j+p+1 ≤ h := by linarith only [sq _ d₂,j₆,hg]
  have d₃ : D ≤ 9/5*(j+1) :=
    middle_l_step hk hk' j₆ ht' (bd _ h₂) (by norm_num) (by linarith only [hk'])
  have h₃ : t^2+1/2*j+p+1 ≤ h := by linarith only [sq _ d₃,j₆,hg]
  have d₄ : D ≤ 16/9*(j+1) :=
    middle_l_step hk hk' j₆ ht' (bd _ h₃) (by norm_num) (by linarith only [hk'])
  refine ⟨?_,?_,?_⟩
  · linarith only [sq _ d₄,j₆,hg]
  · intro jl ju
    have d := middle_l_twenty hk hk' jl ju ht' (bd _ h₃)
    linarith only [sq _ d,j₆,hg]
  · intro ju
    exact middle_l_small hk hk' h₇ hp' j₆ ju hM hg hgu hw (D := D) rfl bd sq h₃

end

section
-- Substitute a lower bound H for the number of high vertices in the order bound.
noncomputable def middleGap (k j t H v : ℝ) : ℝ :=
  H*(k+j)^2-(H+k+j-1)*(k^2+k-1+v+3*(j+1)*t-2*H)

-- Write a cubic in j in the Bernstein basis, with x = j - left, y = right - j.
private lemma middle_blend {x y a b c d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < x+y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < a*y^3+b*x*y^2+c*x^2*y+d*x^3 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h] at hz ⊢
    have yy : 0 < y := by linarith only [hz]
    simpa using mul_pos ha (pow_pos yy 3)
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hd (pow_pos h 3))

-- For the first six endpoints the four coefficients are positive quartics in t.
-- Each line uses two explicit squares, leaving a strictly positive constant.
lemma end_gap_1 (j t : ℝ) (hj : 9 ≤ j) (hu : j ≤ 13) :
    0 < middleGap 6 j t (t^2+j+1) (11/10*j)-
      200*((j+1)*t-t^2-59/20*j) := by
  have a : 0 < 20*t^4 - 300*t^3 + 4421*t^2 - 27200*t + 68184 := by
    linarith only [sq_nonneg (2*t^2 - 15*t), sq_nonneg (103*t - 425)]
  have b : 0 < 60*t^4 - 1020*t^3 + 14659*t^2 - 94880*t + 247544 := by
    linarith only [sq_nonneg (2*t^2 - 17*t), sq_nonneg (2581*t - 11860)]
  have c : 0 < 60*t^4 - 1140*t^3 + 16215*t^2 - 109120*t + 297224 := by
    linarith only [sq_nonneg (2*t^2 - 19*t), sq_nonneg (135*t - 682)]
  have d : 0 < 20*t^4 - 420*t^3 + 5977*t^2 - 41440*t + 118504 := by
    linarith only [sq_nonneg (2*t^2 - 21*t), sq_nonneg (943*t - 5180)]
  have mix := middle_blend (sub_nonneg.mpr hj) (sub_nonneg.mpr hu) (by linarith only []) a b c d
  unfold middleGap
  linarith only [mix]

lemma end_gap_2 (j t : ℝ) (hj : 9 ≤ j) (hu : j ≤ 13) :
    0 < middleGap 10 j t (t^2+j+1) (51/10*j)-
      200*((j+1)*t-t^2-59/20*j) := by
  have a : 0 < 20*t^4 - 300*t^3 + 4821*t^2 - 28400*t + 51428 := by
    linarith only [sq_nonneg (2*t^2 - 15*t + 24), sq_nonneg (201*t - 775)]
  have b : 0 < 60*t^4 - 1020*t^3 + 16019*t^2 - 98960*t + 193260 := by
    linarith only [sq_nonneg (2*t^2 - 17*t + 40), sq_nonneg (2321*t - 9820)]
  have c : 0 < 60*t^4 - 1140*t^3 + 17735*t^2 - 113680*t + 238924 := by
    linarith only [sq_nonneg (2*t^2 - 19*t + 56), sq_nonneg (16*t - 73)]
  have d : 0 < 20*t^4 - 420*t^3 + 6537*t^2 - 43120*t + 97732 := by
    linarith only [sq_nonneg (2*t^2 - 21*t + 32), sq_nonneg (71*t - 350)]
  have mix := middle_blend (sub_nonneg.mpr hj) (sub_nonneg.mpr hu) (by linarith only []) a b c d
  unfold middleGap
  linarith only [mix]

lemma end_gap_3 (j t : ℝ) (hj : 15/2 ≤ j) (hu : j ≤ 13) :
    0 < middleGap 7 j t (t^2+j+1) (21/10*j) := by
  have a : 0 < 80*t^4 - 1020*t^3 + 8020*t^2 - 22440*t + 24185 := by
    linarith only [sq_nonneg (8*t^2 - 51*t + 32), sq_nonneg (367*t - 816)]
  have b : 0 < 240*t^4 - 3720*t^3 + 31298*t^2 - 93060*t + 148906 := by
    linarith only [sq_nonneg (4*t^2 - 31*t), sq_nonneg (16883*t - 46530)]
  have c : 0 < 240*t^4 - 4380*t^3 + 39746*t^2 - 126060*t + 270390 := by
    linarith only [sq_nonneg (8*t^2 - 73*t), sq_nonneg (79049*t - 252120)]
  have d : 0 < 80*t^4 - 1680*t^3 + 16468*t^2 - 55440*t + 152324 := by
    linarith only [sq_nonneg (2*t^2 - 21*t + 66), sq_nonneg (t)]
  have mix := middle_blend (sub_nonneg.mpr hj) (sub_nonneg.mpr hu) (by linarith only []) a b c d
  unfold middleGap
  linarith only [mix]

lemma end_gap_4 (j t : ℝ) (hj : 15/2 ≤ j) (hu : j ≤ 13) :
    0 < middleGap 7 j t (t^2+j+j/2+1) (21/10*j+6*(j/2)) := by
  have a : 0 < 160*t^4 - 2040*t^3 + 15440*t^2 - 52530*t + 64420 := by
    linarith only [sq_nonneg (8*t^2 - 51*t + 80), sq_nonneg (5*t - 14)]
  have b : 0 < 480*t^4 - 7440*t^3 + 60356*t^2 - 219630*t + 388917 := by
    linarith only [sq_nonneg (4*t^2 - 31*t), sq_nonneg (31526*t - 109815)]
  have c : 0 < 480*t^4 - 8760*t^3 + 76812*t^2 - 299820*t + 706784 := by
    linarith only [sq_nonneg (8*t^2 - 73*t), sq_nonneg (24563*t - 99940)]
  have d : 0 < 160*t^4 - 3360*t^3 + 31896*t^2 - 132720*t + 402252 := by
    linarith only [sq_nonneg (2*t^2 - 21*t), sq_nonneg (594*t - 2765)]
  have mix := middle_blend (sub_nonneg.mpr hj) (sub_nonneg.mpr hu) (by linarith only []) a b c d
  unfold middleGap
  linarith only [mix]

lemma end_gap_5 (j t : ℝ) (hj : 13 ≤ j) (hu : j ≤ 20) :
    0 < middleGap 6 j t (t^2+9/10*j+1) (51/10*j) := by
  have a : 0 < 200*t^4 - 4200*t^3 + 34050*t^2 - 128940*t + 207037 := by
    linarith only [sq_nonneg (2*t^2 - 21*t + 46), sq_nonneg (40*t - 231)]
  have b : 0 < 600*t^4 - 14700*t^3 + 129100*t^2 - 507150*t + 1006517 := by
    linarith only [sq_nonneg (4*t^2 - 49*t + 120), sq_nonneg (5*t - 54)]
  have c : 0 < 600*t^4 - 16800*t^3 + 160950*t^2 - 655410*t + 1591010 := by
    linarith only [sq_nonneg (t^2 - 14*t + 23), sq_nonneg (50*t - 427)]
  have d : 0 < 200*t^4 - 6300*t^3 + 65900*t^2 - 277200*t + 822400 := by
    linarith only [sq_nonneg (4*t^2 - 63*t + 92), sq_nonneg (3*t - 28)]
  have mix := middle_blend (sub_nonneg.mpr hj) (sub_nonneg.mpr hu) (by linarith only []) a b c d
  unfold middleGap
  linarith only [mix]

lemma end_gap_6 (j t : ℝ) (hj : 13 ≤ j) (hu : j ≤ 20) :
    0 < middleGap 10 j t (t^2+9/10*j+1) (51/10*j) := by
  have a : 0 < 200*t^4 - 4200*t^3 + 44850*t^2 - 145740*t + 151677 := by
    linarith only [sq_nonneg (2*t^2 - 21*t + 30), sq_nonneg (80*t - 197)]
  have b : 0 < 600*t^4 - 14700*t^3 + 167100*t^2 - 565950*t + 917717 := by
    linarith only [sq_nonneg (4*t^2 - 49*t + 116), sq_nonneg (23*t - 38)]
  have c : 0 < 600*t^4 - 16800*t^3 + 204550*t^2 - 722610*t + 1614770 := by
    linarith only [sq_nonneg (t^2 - 14*t), sq_nonneg (470*t - 1953)]
  have d : 0 < 200*t^4 - 6300*t^3 + 82300*t^2 - 302400*t + 879600 := by
    linarith only [sq_nonneg (4*t^2 - 63*t + 192), sq_nonneg (t)]
  have mix := middle_blend (sub_nonneg.mpr hj) (sub_nonneg.mpr hu) (by linarith only []) a b c d
  unfold middleGap
  linarith only [mix]

-- On j ≥ 20 expand in j - 20. Here t ≤ 10 bounds the cubic term.
lemma end_gap_7 (j t : ℝ) (hj : 20 ≤ j) (ht : t ≤ 10) :
    0 < middleGap 6 j t (t^2+3/5*j+1) (51/10*j) := by
  have bound := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)
  have a : 0 < 50*t^2 - 240*t + 1898 := by
    linarith only [sq_nonneg (5*t - 12)]
  have b : 0 < -150*t^3 + 2565*t^2 - 10740*t + 37310 := by
    linarith only [sq_nonneg (71*t - 358), bound]
  have c : 0 < 100*t^4 - 3150*t^3 + 31750*t^2 - 119700*t + 217100 := by
    linarith only [sq_nonneg (4*t^2 - 61*t + 144), sq_nonneg (47*t - 792), bound]
  have x := sub_nonneg.mpr hj
  unfold middleGap
  linarith only [mul_nonneg a.le (sq_nonneg (j-20)), mul_nonneg b.le x, c, pow_nonneg x 3]

lemma end_gap_8 (j t : ℝ) (hj : 20 ≤ j) (ht : t ≤ 10) :
    0 < middleGap 10 j t (t^2+3/5*j+1) (51/10*j) := by
  have bound := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)
  have a : 0 < 50*t^2 - 240*t + 2138 := by
    linarith only [sq_nonneg (5*t - 12)]
  have b : 0 < -150*t^3 + 2965*t^2 - 11340*t + 43010 := by
    linarith only [sq_nonneg (293*t - 1134), bound]
  have c : 0 < 100*t^4 - 3150*t^3 + 39950*t^2 - 132300*t + 196500 := by
    linarith only [sq_nonneg (4*t^2 - 63*t + 168), sq_nonneg (t)]
  have x := sub_nonneg.mpr hj
  unfold middleGap
  linarith only [mul_nonneg a.le (sq_nonneg (j-20)), mul_nonneg b.le x, c, pow_nonneg x 3]

end

section
-- As a function of k this cubic is above the chord through 6 and 10.
private lemma middle_chord {k j t H w v : ℝ}
    (hk : 6 ≤ k) (hk' : k ≤ 10) (hj : 1 ≤ j) (hv : 0 ≤ v)
    (a : 0 < middleGap 6 j t H w)
    (b : 0 < middleGap 10 j t H (w+4*v)) :
    0 < middleGap k j t H (w+(k-6)*v) := by
  rcases hk'.eq_or_lt with rfl | lt
  · rw [show (10:ℝ)-6 = 4 by norm_num]
    exact b
  have p := mul_pos (sub_pos.mpr lt) a
  have q := mul_nonneg (sub_nonneg.mpr hk) b.le
  have r := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hk'))
    (show 0 ≤ k+16+j+v by linarith only [hk, hj, hv])
  unfold middleGap at p q ⊢
  linarith only [p,q,r]

-- At k = 7 allow all proportions p between zero and j/2.
private lemma middle_seven {j p t : ℝ}
    (hj : 15/2 ≤ j) (hu : j ≤ 13) (hp : 0 ≤ p) (hp' : 2*p ≤ j) :
    0 < middleGap 7 j t (t^2+j+p+1) (21/10*j+6*p) := by
  have a := end_gap_3 j t hj hu
  have b := end_gap_4 j t hj hu
  rcases hp'.eq_or_lt with eq | lt
  · rw [show p = j/2 by linarith only [eq]]
    exact b
  have jp : 0 < j := by linarith only [hj]
  refine pos_of_mul_pos_right ?_ jp.le
  have r := mul_pos (sub_pos.mpr lt) a
  have s := mul_nonneg hp b.le
  have d := mul_nonneg (mul_nonneg jp.le hp) (sub_nonneg.mpr hp')
  unfold middleGap at r s ⊢
  linarith only [r,s,d]

private lemma middle_gap_pos (k j p t h : ℝ)
    (hk : 6 ≤ k) (hk' : k ≤ 10) (h7 : k = 7 ∨ p = 0) (hp : 0 ≤ p) (hp' : 2*p ≤ j)
    (hj : 1 ≤ j) (ht : 0 ≤ t) (ht' : t ≤ k)
    (hw : h+59/20*j ≤ (j+1)*(t+1)+2*p)
    (h1 : t^2+3/5*j+p+1 ≤ h)
    (h2 : 13 ≤ j → j ≤ 20 → t^2+9/10*j+p+1 ≤ h)
    (h3 : j ≤ 13 → t^2+j+p+1 ≤ h ∧ 15/2 ≤ j ∧ (p = 0 → 9 ≤ j)) :
    ∃ H : ℝ, 0 < H ∧ H ≤ h ∧
      0 < H*(k+j)^2-(H+k+j-1)*(k^2+k-1+(k-49/10)*j+6*p+3*(j+1)*t-2*H) := by
  have jt := pow_nonneg ht 2
  rcases le_total j 13 with small | large
  · obtain ⟨le,j75,j9⟩ := h3 small
    refine ⟨t^2+j+p+1,by linarith only [jt,hp,hj],le,?_⟩
    rcases h7 with seven | zero
    · subst k
      have exact7 := middle_seven (t := t) j75 small hp hp'
      unfold middleGap at exact7
      linarith only [exact7]
    · subst p
      have sl : 0 ≤ (j+1)*t-t^2-59/20*j := by linarith only [hw,le]
      have a : 0 < middleGap 6 j t (t^2+j+1) (11/10*j) := by
        linarith only [end_gap_1 j t (j9 rfl) small,sl]
      have b : 0 < middleGap 10 j t (t^2+j+1) (11/10*j+4*j) := by
        rw [show 11/10*j+4*j = 51/10*j by ring]
        linarith only [end_gap_2 j t (j9 rfl) small,sl]
      have w := middle_chord hk hk' hj (show 0 ≤ j by linarith only [hj]) a b
      unfold middleGap at w
      linarith only [w]
  have cap : (k-49/10)*j+6*p ≤ 51/10*j := by
    rcases h7 with seven | zero
    · rw [seven]
      linarith only [hp']
    · linarith only [zero,mul_le_mul_of_nonneg_right hk' (show 0 ≤ j by linarith only [hj])]
  have limits : ∃ H, 0 < H ∧ H ≤ h ∧
      0 < middleGap 6 j t H (51/10*j) ∧ 0 < middleGap 10 j t H (51/10*j) := by
    rcases le_total j 20 with mid | big
    · exact ⟨t^2+9/10*j+1,by linarith only [jt,hj],by linarith only [h2 large mid,hp],
        end_gap_5 j t large mid,end_gap_6 j t large mid⟩
    · exact ⟨t^2+3/5*j+1,by linarith only [jt,hj],by linarith only [h1,hp],
        end_gap_7 j t big (ht'.trans hk'),end_gap_8 j t big (ht'.trans hk')⟩
  obtain ⟨H,hpH,le,a,b⟩ := limits
  have w := middle_chord hk hk' hj (le_refl (0:ℝ)) a (by simpa using b)
  refine ⟨H,hpH,le,?_⟩
  unfold middleGap at w
  linarith only [w,mul_le_mul_of_nonneg_left cap
    (show 0 ≤ H+k+j-1 by linarith only [hpH,hj,hk])]

-- Transfer the column-pair inequality down from h to H.
lemma middle_exit : MiddleExit := by
  intro k j p t h M n G r hk hk' h7 hp hp' hj hM ht ht' hg hgu hr hf hl hw hu hb hc hd
  obtain ⟨l₁,l₂,l₃⟩ := middle_lower k j p t h M n G r hk hk' h7 hp hp' hj hM ht ht'
    hg hgu hr hf hl hw hu hb hc
  obtain ⟨H,pos,le,gap⟩ := middle_gap_pos k j p t h hk hk' h7 hp hp' hj ht ht' hw l₁ l₂ l₃
  have hh := pos.trans_le le
  have nn : 0 ≤ n := by
    have np : 0 ≤ (k-1)*(k+M) := mul_nonneg (by linarith only [hk]) (by linarith only [hk,hj,hM])
    linarith only [hh,np,hl]
  have dn := mul_nonneg (sub_nonneg.mpr le)
    (mul_nonneg nn (show 0 ≤ k+j-1 by linarith only [hk,hj]))
  have cap : H*(k+j)^2 ≤ n*(H+k+j-1) := by
    by_contra! bad
    linarith only [mul_le_mul_of_nonneg_left hd pos.le,mul_lt_mul_of_pos_left bad hh,dn]
  have nz := mul_le_mul_of_nonneg_left hu (show 0 ≤ H+k+j-1 by linarith only [pos,hk,hj])
  linarith only [gap,cap,nz,mul_nonneg (sub_nonneg.mpr le)
    (show 0 ≤ H+k+j-1 by linarith only [pos,hk,hj])]

end

-- 11. Average the graph counts and conclude.

section
lemma impossible_middle_set {α : Type} [DecidableEq α]
    (exitBound : MiddleExit) (G : SimpleGraph α) (thin : Thin G) (X Y A : Finset α)
    (F P N : α → Finset α) (e a : α → ℕ) (k : ℕ) (hk : 6 ≤ k) (hk' : k ≤ 10)
    (ne : X.Nonempty) (hd : Disjoint X Y)
    (hs : 8*Y.card+(∑ x ∈ X, a x) ≤ 4*(∑ x ∈ X, e x))
    (ha : ∀ x ∈ X, a x ≤ e x ∧ (k = 7 ∨ a x = 0))
    (ex : ∀ x ∈ X, (P x).card = e x ∧ P x ⊆ Y ∧ ∀ y ∈ P x, G.Adj x y)
    (gx : ∀ x ∈ X, ∀ y, y ∈ F x ↔ y ∈ X ∧ G.Adj x y)
    (nx : ∀ x ∈ X, (N x).card = k+e x ∧ N x ⊆ A ∧ ∀ y ∈ N x, G.Adj x y)
    (he : ∀ x ∈ X, 1 ≤ e x)
    (hg : ∀ x ∈ X, 1 ≤ (F x).card ∧ (F x).card ≤ k+1)
    (hl : ∀ x ∈ X, X.card+(k-1)*(k+e x) ≤ A.card)
    (hz : ∀ x ∈ X, 20*X.card+59*e x ≤ 20*((∑ y ∈ F x, (e y+1))+a x))
    (hu : ∀ x ∈ X, 10*A.card+20*X.card+40+79*e x ≤
      10*(k^2+k)+10*k*e x+30*((∑ y ∈ F x, (e y+1))+a x)) : False := by
  obtain ⟨x₀, hx₀, hmax⟩ := X.exists_max_image e ne
  let E (x : α) : ℝ := e x
  let L (x : α) : ℝ := a x
  let K : ℝ := k
  let M : ℝ := e x₀
  let h : ℝ := X.card
  let n : ℝ := A.card
  let g (x : α) : ℝ := (F x).card
  let j := (∑ x ∈ X, E x)/h
  let d := (∑ x ∈ X, g x)/h
  let u := (∑ x ∈ X, g x*(E x+1))/(h*(j+1))
  let r := (∑ x ∈ X, (E x-j)^2)/(h*(j+1)^2)
  let p := (∑ x ∈ X, L x)/(2*h)
  let b := 2+p/j
  let c := b-1
  have hX : (X.card : ℝ) = h := rfl
  have hh : 0 < h := by
    dsimp [h]
    exact_mod_cast card_pos.mpr ne
  have hK : (6:ℝ) ≤ K := by
    dsimp [K]
    exact_mod_cast hk
  have hK' : K ≤ (10:ℝ) := by
    dsimp [K]
    exact_mod_cast hk'
  have heR (x : α) (hx : x ∈ X) : 1 ≤ E x ∧ E x ≤ M := by
    dsimp [E, M]
    exact ⟨by exact_mod_cast he x hx, by exact_mod_cast hmax x hx⟩
  have hgR (x : α) (hx : x ∈ X) : 1 ≤ g x ∧ g x ≤ K+1 := by
    dsimp [g, K]
    exact ⟨by exact_mod_cast (hg x hx).1, by exact_mod_cast (hg x hx).2⟩
  have ej : (∑ x ∈ X, E x) = h*j := mean_identity hh
  have eg : (∑ x ∈ X, g x) = h*d := mean_identity hh
  have jp : 0 < j := by
    have hl' : (∑ _x ∈ X, (1:ℝ)) ≤ ∑ x ∈ X, E x :=
      sum_le_sum (fun x hx => (heR x hx).1)
    rw [sum_const, nsmul_eq_mul, hX, ej] at hl'
    exact zero_lt_one.trans_le (cancel_high_factor hh hl')
  have j₁p : 0 < j+1 := by linarith only [jp]
  have eu : (∑ x ∈ X, g x*(E x+1)) = h*(j+1)*u := mean_identity (mul_pos hh j₁p)
  have rp : 0 < h*(j+1)^2 := mul_pos hh (pow_pos j₁p 2)
  have er : (∑ x ∈ X, (E x-j)^2) = h*(j+1)^2*r := mean_identity rp
  have hr : 0 ≤ r := div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) rp.le
  obtain ⟨hj, hjM, hd₁, hdu, hu₁, huk⟩ := high_mean_bounds hX hh heR hgR ej eg eu
  have ea : (∑ x ∈ X, L x) = 2*h*p := mean_identity (mul_pos (by norm_num) hh)
  have hp₀ : 0 ≤ p := div_nonneg (sum_nonneg (fun x _ => Nat.cast_nonneg (a x)))
    (mul_nonneg (by norm_num) hh.le)
  have hpj : 2*p ≤ j := by
    have hsum : (∑ x ∈ X, L x) ≤ ∑ x ∈ X, E x := by
      apply sum_le_sum
      intro x hx
      dsimp [L, E]
      exact_mod_cast (ha x hx).1
    rw [ea, ej] at hsum
    apply cancel_high_factor hh
    linarith only [hsum]
  have pk : K = 7 ∨ p = 0 := by
    by_cases hk7 : k = 7
    · exact Or.inl (by simp [K, hk7])
    · right
      have azero : (∑ x ∈ X, L x) = 0 := by
        apply sum_eq_zero
        intro x hx
        simp [L, ((ha x hx).2).resolve_left hk7]
      simp only [p, azero, zero_div]
  have p_div_nn : 0 ≤ p/j := div_nonneg hp₀ jp.le
  have hb : 2 ≤ b := by dsimp [b]; linarith only [p_div_nn]
  have bp : 0 < b := by linarith only [hb]
  have ep : (p/j)*j = p := div_mul_cancel₀ p jp.ne'
  have cj : c*j = j+p := by dsimp [c, b]; linarith only [ep]
  have hsR : 8*(Y.card : ℝ) + (∑ x ∈ X, L x) ≤ 4*(∑ x ∈ X, E x) := by
    dsimp [L, E]
    exact_mod_cast hs
  rw [ea, ej] at hsR
  have twoY : 2*(Y.card : ℝ) ≤ h*j := by
    have hp_h := mul_nonneg hh.le hp₀
    linarith only [hsR, hp_h]
  have pY : (p/j)*(Y.card : ℝ) ≤ h*p/2 := by
    have hm := mul_le_mul_of_nonneg_left twoY p_div_nn
    have eq := congrArg (fun v : ℝ => h*v) ep
    linarith only [hm, eq]
  have hs_b : b*(Y.card : ℝ) ≤ h*j := by dsimp [b]; linarith only [hsR, pY]
  have exR (x : α) (hx : x ∈ X) :
      ((P x).card : ℝ) = E x ∧ P x ⊆ Y ∧ ∀ y ∈ P x, G.Adj x y :=
    ⟨by dsimp [E]; exact_mod_cast (ex x hx).1, (ex x hx).2⟩
  have nxR (x : α) (hx : x ∈ X) :
      ((N x).card : ℝ) = K+E x ∧ N x ⊆ A ∧ ∀ y ∈ N x, G.Adj x y :=
    ⟨by dsimp [K, E]; exact_mod_cast (nx x hx).1, (nx x hx).2⟩
  obtain ⟨hsq, hw, hD⟩ := count_columns G thin X Y A F P N g E h b j d K hX hh bp jp
    hd hs_b exR (fun x hx => ⟨rfl, gx x hx⟩) nxR (fun x hx => (heR x hx).1) ej eg
  obtain ⟨h_inc, hZ, hC⟩ := incidence_bounds_weighted X E g K b c j M h d u
    ((j+1)*u-h) r rfl hX hh hj heR hgR ej eg eu er rfl hsq hw
  have h_lower : h+(K-1)*(K+M) ≤ n := by
    have k_sub : K-1 = ((k-1 : ℕ) : ℝ) := by
      dsimp [K]
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [k_sub]
    dsimp [h, K, M, n]
    exact_mod_cast hl x₀ hx₀
  have ew : (∑ x ∈ X, ∑ y ∈ F x, (E y+1)) = h*(j+1)*u :=
    (sum_high_neighbors G X F (fun y => E y+1) gx).trans eu
  have z_order : h+59/20*j ≤ (j+1)*u+2*p := by
    have point (x : α) (hx : x ∈ X) : h+59/20*E x ≤ (∑ y ∈ F x, (E y+1))+L x := by
      have hpoint : 20*h+59*E x ≤ 20*((∑ y ∈ F x, (E y+1))+L x) := by
        dsimp [h, E, L]
        exact_mod_cast hz x hx
      linarith only [hpoint]
    have total := sum_le_sum point
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hX, ← mul_sum, ej,
      sum_add_distrib, ew, ea] at total
    apply cancel_high_factor hh
    linarith only [total]
  have upper : n+2*h ≤ K^2+K-1+(K-49/10)*j+3*(j+1)*(u-1)+6*p := by
    have point (x : α) (hx : x ∈ X) :
        n+2*h+4+(79/10)*E x ≤ K^2+K+K*E x+3*((∑ y ∈ F x, (E y+1))+L x) := by
      have hpoint : 10*n+20*h+40+79*E x ≤
          10*(K^2+K)+10*K*E x+30*((∑ y ∈ F x, (E y+1))+L x) := by
        dsimp [n, h, K, E, L]
        exact_mod_cast hu x hx
      linarith only [hpoint]
    have total := sum_le_sum point
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hX, ← mul_sum, ej] at total
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hX,
      ← mul_sum, ← mul_sum, ej, sum_add_distrib, ew, ea] at total
    have avg : n+2*h+4+(79/10)*j ≤ K^2+K+K*j+3*((j+1)*u+2*p) := by
      apply cancel_high_factor hh
      linarith only [total]
    linarith only [avg]
  have c_coeff : 2*(j+1)+2*p ≤ 2*c*(j+1) := by
    dsimp [c, b]
    linarith only [ep, p_div_nn]
  have c_term := mul_le_mul_of_nonneg_right c_coeff hr
  have b_term : 2*(j+1)^2*r^2/j ≤ b*(j+1)^2*r^2/j := calc
    _ = 2*((j+1)^2*r^2/j) := by ring
    _ ≤ b*((j+1)^2*r^2/j) :=
      mul_le_mul_of_nonneg_right hb (div_nonneg (mul_nonneg (sq_nonneg (j+1)) (sq_nonneg r)) jp.le)
    _ = _ := by ring
  have variance_bound : (u-1)^2+j+p+d+(2*(j+1)+2*p-M-K)*r+2*(j+1)^2*r^2/j ≤ h := by
    linarith only [hC, cj, c_term, b_term]
  unfold MiddleExit at exitBound
  exact exitBound K j p (u-1) h M n d r hK hK' pk hp₀ hpj hj hjM
    (by linarith only [hu₁]) (by linarith only [huk]) hd₁
    (by simpa only [sub_add_cancel] using hdu) hr (by linarith only [h_inc, cj]) h_lower
    (by simpa only [sub_add_cancel] using z_order) upper
    (by rw [sub_add_cancel]; linarith only [hZ, cj]) variance_bound hD

end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {A : Finset α} {I : α → Finset α} {k : ℕ}

lemma no_middle (t : Setting G A I k) (s : Short G A I k)
    (six : 6 ≤ k) (ten : k ≤ 10) : False := by
  classical
  let e (x : α) := (I x).card-k
  let X := A.filter (fun v => k < (I v).card)
  let Y := A.filter (fun v => (I v).card+2 ≤ k)
  let F (x : α) := X.filter (G.Adj x)
  let a (T : Finset α) := (T.filter (fun y => k = 7 ∧ (I y).card = 4)).card
  have x_mem (x : α) : x ∈ X ↔ x ∈ A ∧ k < (I x).card := mem_filter
  have y_mem (y : α) : y ∈ Y ↔ y ∈ A ∧ (I y).card+2 ≤ k := mem_filter
  have hdis : Disjoint X Y := disjoint_left.mpr fun v hx hy => by
    have high := ((x_mem v).mp hx).2
    have low := ((y_mem v).mp hy).2
    omega
  have ne : X.Nonempty := by
    by_contra no
    have cap : (∑ v ∈ A, (I v).card) ≤ ∑ _v ∈ A, k := by
      apply sum_le_sum
      intro v m
      exact le_of_not_gt fun high => no ⟨v,(x_mem v).mpr ⟨m,high⟩⟩
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at cap
    exact (not_lt_of_ge cap) t.large
  have rows : ∀ x ∈ X, ∃ T : Finset α, T.card = e x ∧ T ⊆ Y ∧ (∀ y ∈ T, G.Adj x y) ∧
      (1 ≤ (F x).card ∧ (F x).card ≤ k+1) ∧
      X.card+(k-1)*(k+e x) ≤ A.card ∧
      20*X.card+59*e x ≤ 20*((∑ y ∈ F x, (e y+1))+a T) ∧
      10*A.card+20*X.card+40+79*e x ≤
        10*(k^2+k)+10*k*e x+30*((∑ y ∈ F x, (e y+1))+a T) := by
    intro x hx
    obtain ⟨hxA,hxhigh⟩ := (x_mem x).mp hx
    let S := A.filter (G.Adj x)
    let U := A.filter (Miss G x)
    have p : Partition G A x S U := ⟨hxA,
      fun y => by simp only [S,mem_filter],fun y => by simp only [U,mem_filter]⟩
    have f_eq : F x = S.filter (fun y => k < (I y).card) := by
      ext y
      simp only [F,X,S,mem_filter,and_assoc,and_comm]
    obtain ⟨T,sub,num,low,rest⟩ := local_middle t p s hxhigh six ten X (F x) rfl f_eq
    have near (y : α) (hy : y ∈ T) : y ∈ A ∧ G.Adj x y := (p.near y).mp (sub hy)
    exact ⟨T,num,fun y hy => (y_mem y).mpr ⟨(near y hy).1,low y hy⟩,fun y hy => (near y hy).2,
      rest⟩
  choose! P num sub edge deg lower cost budget using rows
  have total := low_columns t X Y rfl rfl P (fun x hx => ⟨sub x hx,edge x hx⟩)
  have ha (x : α) (hx : x ∈ X) : a (P x) ≤ e x ∧ (k = 7 ∨ a (P x) = 0) := by
    refine ⟨(card_filter_le _ _).trans_eq (num x hx),?_⟩
    by_cases seven : k = 7
    · exact Or.inl seven
    · exact Or.inr (by simp [a,seven])
  have e_pos (x : α) (hx : x ∈ X) : 1 ≤ e x := by
    have := ((x_mem x).mp hx).2
    dsimp [e]
    omega
  have n_card (x : α) (hx : x ∈ X) : (I x).card = k+e x := by
    have := ((x_mem x).mp hx).2
    dsimp [e]
    omega
  exact impossible_middle_set middle_exit G t.thin X Y A F P I e (fun x => a (P x))
    k six ten ne hdis total ha (fun x hx => ⟨num x hx,sub x hx,edge x hx⟩)
    (fun x _ y => by simp only [F,mem_filter])
    (fun x hx => ⟨n_card x hx,t.inside x,t.choices.1 x⟩)
    e_pos deg lower cost budget

end

end HighCase

open HighCase WowCore

-- The argument takes a path bound as input. Radius is used only at the end.
lemma mean_bound_three {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected) (thin : Thin G)
    (k : ℕ) (hk : 4 ≤ k) (hp : G.path ≤ k + 3) : G.l ≤ (k : ℝ) := by
  by_contra! bad
  classical
  obtain ⟨A, I, hi, inc, dense, hmin, hm⟩ := minimum_witness G k bad
  have score : k * A.card < ∑ v ∈ A, (I v ∩ A).card := by
    rw [sum_congr rfl (g := fun v => (I v).card) (fun v _ => by
      rw [inter_eq_left.mpr (inc v)])]
    exact dense
  have minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card :=
    fun T st => hmin T st I hi
  have floorI := independent_floor G thin k A I hi inc dense hmin hm
  have closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T := by
    intro T ta tn cl
    by_contra ns
    have m := minimal T ⟨ta, ns⟩
    have cut := cut_score G I hi k A score minimal T ta tn
    have zero (v : α) (mv : v ∈ T) : ((A \ T).filter (G.Adj v)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨mw, e⟩ := mem_filter.mp hw
      obtain ⟨ma, nt⟩ := mem_sdiff.mp mw
      exact nt (cl v mv w ma e)
    rw [sum_congr rfl (g := fun v => (I v ∩ T).card)
      (fun v mv => by rw [zero v mv, card_empty, Nat.mul_zero, add_zero])] at cut
    exact (not_lt_of_ge m) cut
  rcases hk.eq_or_lt with eq | five
  · subst k
    apply (not_le_of_gt dense)
    exact RadThree.mean_four (G := G) (A := A) (I := I)
      ⟨hc, thin, hp, hi, inc, fun v mv => by have := floorI v mv; omega, closed⟩
  have lower : 5 ≤ k := five
  have t : Setting G A I k :=
    ⟨hc,thin,hp,lower,dense,hmin,hm,floorI,hi,inc,fun v mv => by
      have := floorI v mv
      omega, closed⟩
  have s := all_short t
  rcases le_or_gt k 10 with lo | up
  · rcases lower.eq_or_lt with eq | six
    · exact no_five t s eq.symm
    · exact no_middle t s six lo
  · exact no_large t s up

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R3.H3 := by
  intro α _ _ _ G _ hc h4 hr hp _ _ _ _ _ _ _ _
  have thin : Thin G := by
    intro x y a b xy xa ya xb yb
    by_contra ab
    exact h4 ⟨x,a,y,b,xa.ne,xy,xb.ne,ya.ne.symm,ab,yb.ne,xa,ya.symm,yb,xb.symm⟩
  let k := G.path - G.radius.toNat
  have len : G.radius.toNat + k = G.path := by omega
  have bound := mean_bound_three G hc thin k (by omega) (by omega)
  calc
    _ ≤ (G.radius.toNat : ℝ) + (k : ℝ) := add_le_add le_rfl bound
    _ = (G.path : ℝ) := by exact_mod_cast len
