import OMAReductions.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2

-- Reduction WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2.H4.R1 of step WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2.H4
-- Credit: @flash631
-- Credit: @MrSeizy and @jagong-cmu for the underlying path and neighborhood lemmas,
-- @mattdax for the minimal core, @xor2k and @akhtyamovpavel for rooted counting.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/573835f79f0c11f2c791e1fd5500f0db72202516/reductions/WrittenOnTheWallII.GraphConjecture133.conjecture133.R1.H1.R2.H2.R2.lean

-- Write r for the radius and k for the number of vertices in a longest induced path minus r.
-- CoreSeparation bounds small separators and the mean on sets with no edges to the core.
-- PathCover excludes a dominating longest induced path when r is at least five.
-- DensePath rules out k at least 10^10 by counting extensions of an induced path in the core.
-- CoreOrder preserves a strict global violation on a bounded induced subgraph, keeping
-- the radius and path order. The bound is finite but too large for enumeration.
-- The remaining cases are r = 4, 5 ≤ r < k, and 5 ≤ r with r equal to k or k+1.

namespace OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2_H4_R1

open SimpleGraph Finset OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2
open OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.WowCore
namespace CoreSeparation

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma join_arms (G : SimpleGraph α) (x : α) (C D : Finset α)
    (dis : Disjoint C D) (sep : ∀ v ∈ C, ∀ w ∈ D, ¬ G.Adj v w)
    (f g : ℕ → α) (p q : ℕ)
    (f0 : f 0 = x) (g0 : g 0 = x)
    (ef : ∀ i, i < p → G.Adj (f i) (f (i+1)))
    (sf : ∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (mf : ∀ i, 1 ≤ i → i ≤ p → f i ∈ C)
    (eg : ∀ i, i < q → G.Adj (g i) (g (i+1)))
    (sg : ∀ i j, j ≤ q → i + 2 ≤ j → ¬ G.Adj (g i) (g j) ∧ g i ≠ g j)
    (mg : ∀ i, 1 ≤ i → i ≤ q → g i ∈ D) :
    p + q + 1 ≤ G.path := by
  let h : ℕ → α := fun i => if i ≤ p then f (p-i) else g (i-p)
  have left (i : ℕ) (hi : i ≤ p) : h i = f (p-i) := if_pos hi
  have right (i : ℕ) (hi : p ≤ i) : h i = g (i-p) := by
    rcases hi.eq_or_lt with eq | lt
    · subst i
      rw [left _ le_rfl, Nat.sub_self, f0, g0]
    · exact if_neg (not_le.mpr lt)
  apply le_path_of_fun' G h
  · intro i e
    rcases lt_or_ge i p with l | r
    · rw [left i l.le, left (i+1) l, show p-i = p-(i+1)+1 by omega]
      exact (ef _ (by omega)).symm
    · rw [right i r, right (i+1) (by omega), show i+1-p = i-p+1 by omega]
      exact eg _ (by omega)
  · intro i j top gap
    by_cases l : j ≤ p
    · rw [left _ (show i ≤ p by omega), left _ l]
      have a := sf (p-j) (p-i) (by omega) (by omega)
      exact ⟨fun e => a.1 e.symm, a.2.symm⟩
    by_cases r : p ≤ i
    · rw [right _ r, right j (by omega)]
      exact sg _ _ (by omega) (by omega)
    rw [left i (by omega), right j (by omega)]
    have m := mf (p-i) (by omega) (by omega)
    have n := mg (j-p) (by omega) (by omega)
    exact ⟨sep _ m _ n, fun e => disjoint_left.mp dis (e ▸ m) n⟩

lemma max_arm (G : SimpleGraph α) (x : α) (C : Finset α)
    (ex : ∃ z ∈ C, G.Adj x z) :
    ∃ (p : ℕ) (f : ℕ → α), 1 ≤ p ∧ f 0 = x ∧
      (∀ i, i < p → G.Adj (f i) (f (i+1))) ∧
      (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
      (∀ i, 1 ≤ i → i ≤ p → f i ∈ C) ∧
      (∀ (f : ℕ → α) (q : ℕ), (∀ i, i < q → G.Adj (f i) (f (i+1))) →
        (∀ i j, j ≤ q → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
        f 0 = x → (∀ i, 1 ≤ i → i ≤ q → f i ∈ C) → q ≤ p) := by
  classical
  let arm (q : ℕ) : Prop := ∃ f : ℕ → α, f 0 = x ∧
    (∀ i, i < q → G.Adj (f i) (f (i+1))) ∧
    (∀ i j, j ≤ q → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
    (∀ i, 1 ≤ i → i ≤ q → f i ∈ C)
  let S := (range (G.path+1)).filter arm
  have valid (q : ℕ) (a : arm q) : q ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,a⟩
    obtain ⟨f,_,edge,skip,_⟩ := a
    have b := le_path_of_fun' G f (q+1) (fun i hi => edge i (by omega))
      (fun i j h e => skip i j (by omega) e)
    omega
  have one : 1 ∈ S := by
    obtain ⟨z,m,e⟩ := ex
    apply valid
    refine ⟨fun i => if i = 0 then x else z, rfl, ?_, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      simpa [this] using e
    · intro i j hj h
      omega
    · intro i lo hi
      have : i = 1 := by omega
      simpa [this] using m
  obtain ⟨p,mp,mx⟩ := S.exists_max_image id ⟨1,one⟩
  obtain ⟨f,e,a,b,c⟩ := (mem_filter.mp mp).2
  exact ⟨p,f,mx 1 one,e,a,b,c,fun g q u v w y => mx q (valid q ⟨g,w,u,v,y⟩)⟩

lemma join_private (G : SimpleGraph α) (x y z : α) (C D : Finset α)
    (nx : x ∉ D) (ny : y ∉ C) (xy : x ≠ y)
    (fx : ∀ v ∈ D, ¬ G.Adj x v) (fy : ∀ v ∈ C, ¬ G.Adj y v)
    (zx : G.Adj z x) (zy : G.Adj z y)
    (zc : ∀ v ∈ C, ¬ G.Adj z v ∧ z ≠ v)
    (zd : ∀ v ∈ D, ¬ G.Adj z v ∧ z ≠ v)
    (dis : Disjoint C D) (sep : ∀ v ∈ C, ∀ w ∈ D, ¬ G.Adj v w)
    (f g : ℕ → α) (p q : ℕ)
    (f0 : f 0 = x) (g0 : g 0 = y)
    (ef : ∀ i, i < p → G.Adj (f i) (f (i+1)))
    (sf : ∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (mf : ∀ i, 1 ≤ i → i ≤ p → f i ∈ C)
    (eg : ∀ i, i < q → G.Adj (g i) (g (i+1)))
    (sg : ∀ i j, j ≤ q → i + 2 ≤ j → ¬ G.Adj (g i) (g j) ∧ g i ≠ g j)
    (mg : ∀ i, 1 ≤ i → i ≤ q → g i ∈ D) :
    p + q + 2 ≤ G.path := by
  classical
  let front (a : α) (h : ℕ → α) (i : ℕ) : α := Nat.casesOn i a h
  have prepend {a b : α} {V : Finset α} {h : ℕ → α} {r : ℕ}
      (h0 : h 0 = b) (ab : G.Adj a b)
      (far : ∀ v ∈ V, ¬ G.Adj a v ∧ a ≠ v)
      (edges : ∀ i, i < r → G.Adj (h i) (h (i+1)))
      (skip : ∀ i j, j ≤ r → i + 2 ≤ j → ¬ G.Adj (h i) (h j) ∧ h i ≠ h j)
      (mem : ∀ i, 1 ≤ i → i ≤ r → h i ∈ V) :
      (∀ i, i < r+1 → G.Adj (front a h i) (front a h (i+1))) ∧
      (∀ i j, j ≤ r+1 → i + 2 ≤ j → ¬ G.Adj (front a h i) (front a h j) ∧
        front a h i ≠ front a h j) ∧
      (∀ i, 1 ≤ i → i ≤ r+1 → front a h i ∈ insert b V) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · change G.Adj a (h 0)
        rwa [h0]
      · exact edges i (by omega)
    · rintro (_ | i) (_ | j) hj gap
      · omega
      · exact far (h j) (mem j (by omega) (by omega))
      · omega
      · exact skip i j (by omega) (by omega)
    · rintro (_ | i) ilo ihi
      · omega
      · change h i ∈ insert b V
        by_cases iz : i = 0
        · rw [iz, h0]
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem i (by omega) (by omega))
  by_cases adjacent : G.Adj x y
  · obtain ⟨eg', sg', mg'⟩ := prepend g0 adjacent
      (fun v hv => ⟨fx v hv, fun e => nx (e.symm ▸ hv)⟩) eg sg mg
    have apart : Disjoint C (insert y D) := disjoint_left.mpr (by
      intro v hvC hvD
      rcases mem_insert.mp hvD with e | hv
      · subst v
        exact ny hvC
      · exact disjoint_left.mp dis hvC hv)
    have miss (v : α) (hv : v ∈ C) (w : α) (hw : w ∈ insert y D) : ¬ G.Adj v w := by
      intro edge
      rcases mem_insert.mp hw with e | hw
      · subst w
        exact fy v hv edge.symm
      · exact sep v hv w hw edge
    have joined := join_arms G x C (insert y D) apart miss f (front x g) p (q+1)
      f0 rfl ef sf mf eg' sg' mg'
    omega
  · obtain ⟨ef', sf', mf'⟩ := prepend f0 zx zc ef sf mf
    obtain ⟨eg', sg', mg'⟩ := prepend g0 zy zd eg sg mg
    have apart : Disjoint (insert x C) (insert y D) := disjoint_left.mpr (by
      intro v hvC hvD
      rcases mem_insert.mp hvC with e | hvC
      · subst v
        exact (mem_insert.mp hvD).elim xy nx
      · rcases mem_insert.mp hvD with e | hvD
        · subst v
          exact ny hvC
        · exact disjoint_left.mp dis hvC hvD)
    have miss (v : α) (hv : v ∈ insert x C) (w : α) (hw : w ∈ insert y D) :
        ¬ G.Adj v w := by
      intro edge
      rcases mem_insert.mp hv with e | hv
      · subst v
        rcases mem_insert.mp hw with e | hw
        · subst w
          exact adjacent edge
        · exact fx w hw edge
      · rcases mem_insert.mp hw with e | hw
        · subst w
          exact fy v hv edge.symm
        · exact sep v hv w hw edge
    have joined := join_arms G z (insert x C) (insert y D) apart miss
      (front z f) (front z g) (p+1) (q+1) rfl rfl ef' sf' mf' eg' sg' mg'
    omega

lemma link_arms (G : SimpleGraph α) (A C D : Finset α) (m n : ℕ)
    (closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T)
    (ca : C ⊆ A) (cn : C.Nonempty) (da : D ⊆ A) (dn : D.Nonempty)
    (dis : Disjoint C D) (sep : ∀ v ∈ C, ∀ w ∈ D, ¬ G.Adj v w)
    (left : ∀ x ∈ A, x ∉ C → (∃ v ∈ C, G.Adj x v) →
      ∃ (p : ℕ) (f : ℕ → α), m ≤ p ∧ f 0 = x ∧
        (∀ i, i < p → G.Adj (f i) (f (i+1))) ∧
        (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
        (∀ i, 1 ≤ i → i ≤ p → f i ∈ C))
    (right : ∀ x ∈ A, x ∉ D → (∃ v ∈ D, G.Adj x v) →
      ∃ (p : ℕ) (f : ℕ → α), n ≤ p ∧ f 0 = x ∧
        (∀ i, i < p → G.Adj (f i) (f (i+1))) ∧
        (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
        (∀ i, 1 ≤ i → i ≤ p → f i ∈ D)) :
    m+n+1 ≤ G.path := by
  classical
  let HasLeft (X : Finset α) : Prop :=
    ∀ x ∈ A, x ∉ X → (∃ v ∈ X, G.Adj x v) →
      ∃ (p : ℕ) (f : ℕ → α), m ≤ p ∧ f 0 = x ∧
        (∀ i, i < p → G.Adj (f i) (f (i+1))) ∧
        (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
        (∀ i, 1 ≤ i → i ≤ p → f i ∈ X)
  let candidates := A.powerset.filter (fun X =>
    C ⊆ X ∧ Disjoint X D ∧ (∀ v ∈ X, ∀ w ∈ D, ¬ G.Adj v w) ∧ HasLeft X)
  have mem_candidates (X : Finset α) : X ∈ candidates ↔
      X ⊆ A ∧ C ⊆ X ∧ Disjoint X D ∧ (∀ v ∈ X, ∀ w ∈ D, ¬ G.Adj v w) ∧ HasLeft X := by
    simp only [candidates, mem_filter, mem_powerset]
  have c_mem : C ∈ candidates := (mem_candidates C).mpr ⟨ca, Subset.rfl, dis, sep, left⟩
  obtain ⟨X, hx, maximal⟩ := candidates.exists_max_image Finset.card ⟨C, c_mem⟩
  obtain ⟨x_sub, c_sub, x_dis, x_sep, x_left⟩ := (mem_candidates X).mp hx
  have boundary : ∃ a ∈ A, a ∉ X ∧ ∃ v ∈ X, G.Adj a v := by
    by_contra no
    have hclosed (v : α) (hv : v ∈ X) (w : α) (hw : w ∈ A) (e : G.Adj v w) : w ∈ X := by
      by_contra h
      exact no ⟨w, hw, h, v, hv, e.symm⟩
    obtain ⟨d, hd⟩ := dn
    exact disjoint_left.mp x_dis (closed X x_sub (cn.mono c_sub) hclosed (da hd)) hd
  obtain ⟨a, haA, haX, touchX⟩ := boundary
  obtain ⟨p, f, hmp, f0, ef, sf, mf⟩ := x_left a haA haX touchX
  have haD : a ∉ D := by
    intro h
    obtain ⟨v, hv, e⟩ := touchX
    exact x_sep v hv a h e.symm
  by_cases touchD : ∃ v ∈ D, G.Adj a v
  · obtain ⟨q, g, hnq, g0, eg, sg, mg⟩ := right a haA haD touchD
    have joined := join_arms G a X D x_dis x_sep f g p q f0 g0 ef sf mf eg sg mg
    omega
  · have larger_left : HasLeft (insert a X) := by
      intro y hyA hyout hytouch
      have hyX : y ∉ X := fun h => hyout (mem_insert_of_mem h)
      by_cases y_touches_X : ∃ v ∈ X, G.Adj y v
      · obtain ⟨q, g, hmq, g0, eg, sg, mg⟩ := x_left y hyA hyX y_touches_X
        exact ⟨q, g, hmq, g0, eg, sg, fun i lo hi => mem_insert_of_mem (mg i lo hi)⟩
      · obtain ⟨v, hv, e⟩ := hytouch
        have ya : G.Adj y a := by
          rcases mem_insert.mp hv with hv | hv
          · rwa [← hv]
          · exact (y_touches_X ⟨v, hv, e⟩).elim
        have far (v : α) (hv : v ∈ X) : ¬ G.Adj y v ∧ y ≠ v :=
          ⟨fun edge => y_touches_X ⟨v, hv, edge⟩, fun eq => hyX (eq.symm ▸ hv)⟩
        let g (i : ℕ) : α := Nat.casesOn i y f
        refine ⟨p+1, g, by omega, rfl, ?_, ?_, ?_⟩
        · rintro (_ | i) hi
          · change G.Adj y (f 0)
            rwa [f0]
          · exact ef i (by omega)
        · rintro (_ | i) (_ | j) hj gap
          · omega
          · exact far (f j) (mf j (by omega) (by omega))
          · omega
          · exact sf i j (by omega) (by omega)
        · rintro (_ | i) ilo ihi
          · omega
          · change f i ∈ insert a X
            by_cases iz : i = 0
            · rw [iz, f0]
              exact mem_insert_self _ _
            · exact mem_insert_of_mem (mf i (by omega) (by omega))
    have larger : insert a X ∈ candidates := by
      refine (mem_candidates _).mpr
        ⟨insert_subset haA x_sub, fun v hv => mem_insert_of_mem (c_sub hv), ?_, ?_, larger_left⟩
      · apply Finset.disjoint_left.mpr
        intro v hv vD
        rcases mem_insert.mp hv with eq | vX
        · subst v
          exact haD vD
        · exact disjoint_left.mp x_dis vX vD
      · intro v hv w hw edge
        rcases mem_insert.mp hv with eq | vX
        · subst v
          exact touchD ⟨w, hw, edge⟩
        · exact x_sep v vX w hw edge
    have card_bound := maximal _ larger
    rw [card_insert_of_notMem haX] at card_bound
    omega

end

section
variable {α : Type} [DecidableEq α]

/-- Count choices on one side of a cut, with losses for distance and for each
    neighbor of the root. Here p counts the vertices after the root. -/
lemma internal_count (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (C : Finset α) (x : α) (x_not_C : x ∉ C)
    (reach : ∀ T : Finset α, T ⊆ C → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ T) → ∃ z ∈ T, G.Adj x z)
    (p : ℕ) (hp : 1 ≤ p)
    (cap : ∀ (f : ℕ → α) (q : ℕ), (∀ i, i < q → G.Adj (f i) (f (i+1))) →
        (∀ i j, j ≤ q → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
        f 0 = x → (∀ i, 1 ≤ i → i ≤ q → f i ∈ C) → q ≤ p) :
    (∑ v ∈ C, ((I v ∩ insert x C).card + (G.dist x v - 3))) + (p-1)*(C.filter (G.Adj x)).card ≤ p*C.card := by
  classical
  let T := C.filter (G.Adj x)
  let U := C \ T
  have t_sub : T ⊆ C := filter_subset _ _
  have u_sub : U ⊆ C := sdiff_subset
  have near (v : α) (hv : v ∈ T) : G.Adj x v := (mem_filter.mp hv).2
  have far (v : α) (hv : v ∈ U) : ¬ G.Adj x v ∧ x ≠ v := by
    obtain ⟨hvC, hvT⟩ := mem_sdiff.mp hv
    exact ⟨fun h => hvT (mem_filter.mpr ⟨hvC, h⟩), fun e => x_not_C (e.symm ▸ hvC)⟩
  have reachU (V : Finset α) (vu : V ⊆ U) (vn : V.Nonempty)
      (closed : ∀ a ∈ V, ∀ b ∈ U, G.Adj a b → b ∈ V) :
      ∃ a ∈ T, ∃ b ∈ V, G.Adj a b := by
    by_contra h
    have closedC (a : α) (ha : a ∈ V) (b : α) (hb : b ∈ C) (e : G.Adj a b) : b ∈ V := by
      by_cases hbT : b ∈ T
      · exact (h ⟨b, hbT, a, ha, e.symm⟩).elim
      · exact closed a ha b (mem_sdiff.mpr ⟨hb, hbT⟩) e
    obtain ⟨z, hz, e⟩ := reach V (vu.trans u_sub) vn closedC
    exact (far z (vu hz)).1 e
  have u_t : U ∪ T = C := sdiff_union_of_subset t_sub
  have terminal := Weight.terminal_sum G I hc thin hi x T U (fun _ => p-1) 0 near far reachU (by
    intro f n hn route src fst tail
    have len := cap f (n-1) (fun i il => route.1 i (by omega))
      (fun i j ju sep => route.2 i j (by omega) sep) src (by
        intro i il iu
        by_cases e : i = 1
        · rw [e]
          exact t_sub fst
        · exact u_sub (tail i (by omega) (by omega)))
    omega)
  rw [u_t] at terminal
  let row (v : α) := (I v ∩ insert x C).card + (G.dist x v-3)
  have u_internal : (∑ v ∈ U, row v) ≤ (p-1)*U.card := calc
    _ ≤ ∑ v ∈ U, ((I v ∩ C).card + (G.dist x v-3) + 0) := by
      apply sum_le_sum
      intro v hv
      rw [Nat.add_zero]
      apply Nat.add_le_add_right
      apply card_le_card
      intro a ha
      obtain ⟨ai,ac⟩ := mem_inter.mp ha
      refine mem_inter.mpr ⟨ai,?_⟩
      rcases mem_insert.mp ac with ax|ac
      · subst a
        exact ((far v hv).1 (hi.1 v x ai).symm).elim
      exact ac
    _ ≤ ∑ _v ∈ U, (p-1) := terminal
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have t_incoming : (∑ v ∈ T, (I v ∩ U).card) ≤ U.card :=
    Weight.incoming G I thin hi near (fun hv => x_not_C (u_sub hv))
  have t_row (v : α) (hv : v ∈ T) : row v ≤ 1 + (I v ∩ U).card := by
    have at_most_one : (I v ∩ insert x T).card ≤ 1 := by
      apply Weight.localOne G I thin hi (near v hv)
      intro a ha _
      exact (mem_insert.mp ha).elim Or.inl (fun h => Or.inr (near a h))
    have cover : insert x C = insert x T ∪ U := by
      rw [insert_union, union_comm T U, u_t]
    unfold row
    rw [dist_eq_one_iff_adj.mpr (near v hv), cover]
    have := Weight.splitWt I (insert x T) U v
    omega
  have total := sum_le_sum t_row
  conv_rhs at total => rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one]
  have part : (∑ v ∈ U, row v) + (∑ v ∈ T, row v) = ∑ v ∈ C, row v := by
    rw [← sum_union (show Disjoint U T from sdiff_disjoint),u_t]
  have cards : U.card + T.card = C.card := card_sdiff_add_card_eq_card t_sub
  have eq : p*C.card = (p-1)*U.card + (p-1)*T.card + C.card := by
    rw [← mul_add, cards, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  change (∑ v ∈ C, row v) + (p-1)*T.card ≤ p*C.card
  omega

lemma dense_part (G : SimpleGraph α) (I : α → Finset α)
    (adj : ∀ v, ∀ a ∈ I v, G.Adj v a) (C : Finset α) (m : ℕ)
    (ne : C.Nonempty) (dense : m*C.card ≤ ∑ v ∈ C, (I v ∩ C).card) :
    ∃ T : Finset α, T ⊆ C ∧ T.Nonempty ∧ (m*T.card ≤ ∑ v ∈ T, (I v ∩ T).card) ∧
      (∀ B : Finset α, B ⊆ T → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ T, G.Adj v w → w ∈ B) → T ⊆ B) := by
  classical
  let row (U : Finset α) (v : α) := (I v ∩ U).card
  let good := C.powerset.filter fun U => U.Nonempty ∧ m*U.card ≤ ∑ v ∈ U, row U v
  have full : C ∈ good :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl C),ne,dense⟩
  obtain ⟨T,mt,mn⟩ := good.exists_min_image Finset.card ⟨C,full⟩
  obtain ⟨p,tn,td⟩ := mem_filter.mp mt
  have tc := mem_powerset.mp p
  refine ⟨T,tc,tn,td,?_⟩
  intro B bt bn closed
  by_contra nt
  have low (R : Finset α) (rt : R ⊂ T) (rn : R.Nonempty)
      (cl : ∀ v ∈ R, ∀ w ∈ T, G.Adj v w → w ∈ R) :
      (∑ v ∈ R, row T v) < m*R.card := by
    have same (v : α) (hv : v ∈ R) : row T v ≤ row R v := by
      apply card_le_card
      intro a ha
      obtain ⟨ai,at'⟩ := mem_inter.mp ha
      exact mem_inter.mpr ⟨ai,cl v hv a at' (adj v a ai)⟩
    by_contra! big
    have mr : R ∈ good := mem_filter.mpr
      ⟨mem_powerset.mpr (rt.1.trans tc),rn,big.trans (sum_le_sum same)⟩
    exact (not_lt_of_ge (mn R mr)) (card_lt_card rt)
  have first := low B ⟨bt,nt⟩ bn closed
  have second := low (T \ B) (by
    refine ⟨sdiff_subset,?_⟩
    obtain ⟨v,hv⟩ := bn
    exact fun h => (mem_sdiff.mp (h (bt hv))).2 hv) (sdiff_nonempty.mpr nt) (by
      intro v hv w hw e
      exact mem_sdiff.mpr ⟨hw,fun wb => (mem_sdiff.mp hv).2
        (closed w wb v (mem_sdiff.mp hv).1 e.symm)⟩)
  have lt := Nat.add_lt_add second first
  rw [sum_sdiff bt, ← mul_add,card_sdiff_add_card_eq_card bt] at lt
  exact (not_lt_of_ge td) lt

lemma arm_score (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A C W : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (ca : C ⊆ A) (ne : C.Nonempty) (dis : Disjoint C W)
    (cut : ∀ v ∈ C, ∀ w ∈ A, G.Adj v w → w ∈ C ∨ w ∈ W)
    (x : α) (hx : x ∈ W)
    (reach : ∀ T : Finset α, T ⊆ C → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ T) → ∃ z ∈ T, G.Adj x z)
    (p : ℕ) (hp : 1 ≤ p)
    (cap : ∀ (f : ℕ → α) (q : ℕ), (∀ i, i < q → G.Adj (f i) (f (i+1))) →
        (∀ i j, j ≤ q → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
        f 0 = x → (∀ i, 1 ≤ i → i ≤ q → f i ∈ C) → q ≤ p) :
    k*C.card + p*(C.filter (G.Adj x)).card <
      p*C.card + 2*(∑ w ∈ W, (C.filter (G.Adj w)).card) := by
  classical
  let B := A \ C
  let T := C.filter (G.Adj x)
  let W₀ := W.erase x
  let E := ∑ w ∈ W, (C.filter (G.Adj w)).card
  have x_not_C : x ∉ C := fun h => disjoint_left.mp dis h hx
  have edges (V : Finset α) (v : α) : (I v ∩ V).card ≤ (V.filter (G.Adj v)).card := by
    apply card_le_card
    intro a ha
    obtain ⟨haI, haV⟩ := mem_inter.mp ha
    exact mem_filter.mpr ⟨haV, hi.1 v a haI⟩
  have dense : k*C.card < (∑ v ∈ C, (I v).card) + E := by
    have b_union : B ∪ C = A := sdiff_union_of_subset ca
    have proper : B ⊂ A := by
      refine lt_of_le_of_ne sdiff_subset ?_
      obtain ⟨v, hv⟩ := ne
      intro same
      have hvB : v ∈ B := same.symm ▸ ca hv
      exact (mem_sdiff.mp hvB).2 hv
    have rows (v : α) : (I v).card = (I v ∩ B).card + (I v ∩ C).card := by
      have partition : (I v ∩ B) ∪ (I v ∩ C) = I v := by
        rw [← inter_union_distrib_left, b_union, inter_eq_left.mpr (inc v)]
      have sep : Disjoint (I v ∩ B) (I v ∩ C) := disjoint_left.mpr fun a ha hb =>
        (mem_sdiff.mp (mem_inter.mp ha).2).2 (mem_inter.mp hb).2
      rw [← card_union_of_disjoint sep, partition]
    have incoming_edge (v : α) (hv : v ∈ B) :
        (I v ∩ C).card ≤ if v ∈ W then (C.filter (G.Adj v)).card else 0 := by
      by_cases hvW : v ∈ W
      · simpa only [if_pos hvW] using edges C v
      · have empty : I v ∩ C = ∅ := by
          apply eq_empty_of_forall_notMem
          intro a ha
          obtain ⟨haI, haC⟩ := mem_inter.mp ha
          obtain ⟨hvA, hvC⟩ := mem_sdiff.mp hv
          exact (cut a haC v hvA (hi.1 v a haI).symm).elim hvC hvW
        simp [empty, hvW]
    have incoming_bound : (∑ v ∈ B, (I v ∩ C).card) ≤ E := calc
      _ ≤ ∑ v ∈ B, if v ∈ W then (C.filter (G.Adj v)).card else 0 :=
        sum_le_sum incoming_edge
      _ = ∑ v ∈ B.filter (fun v => v ∈ W), (C.filter (G.Adj v)).card := by
        rw [sum_filter]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun _ hv => (mem_filter.mp hv).2) (fun _ _ _ => Nat.zero_le _)
    have b_total : (∑ v ∈ B, (I v).card) =
        (∑ v ∈ B, (I v ∩ B).card) + ∑ v ∈ B, (I v ∩ C).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun v _ => rows v)
    have split_score : (∑ v ∈ B, (I v).card) + (∑ v ∈ C, (I v).card) =
        ∑ v ∈ A, (I v).card := sum_sdiff ca
    have budget : k*A.card = k*B.card + k*C.card := by
      have parts : B.card + C.card = A.card := card_sdiff_add_card_eq_card ca
      rw [← parts, Nat.mul_add]
    have min_score := minimal B proper
    omega
  have outgoing : (∑ v ∈ C, (I v ∩ W₀).card) + T.card ≤ E := by
    have edge_sum : (∑ v ∈ C, (I v ∩ W₀).card) ≤
        ∑ w ∈ W₀, (C.filter (G.Adj w)).card := calc
      _ ≤ ∑ v ∈ C, (W₀.filter (G.Adj v)).card := sum_le_sum (fun v _ => edges W₀ v)
      _ = _ := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl (fun w _ => sum_congr rfl (fun v _ => ?_))
        exact if_congr (show G.Adj v w ↔ G.Adj w v from ⟨Adj.symm, Adj.symm⟩) rfl rfl
    have split_edges : (∑ w ∈ W₀, (C.filter (G.Adj w)).card) + T.card = E :=
      sum_erase_add W (fun w => (C.filter (G.Adj w)).card) hx
    exact (Nat.add_le_add_right edge_sum T.card).trans_eq split_edges
  have internal := internal_count G hc thin I hi C x x_not_C reach p hp cap
  have row (v : α) (hv : v ∈ C) : (I v).card ≤
      ((I v ∩ insert x C).card + (G.dist x v - 3)) + (I v ∩ W₀).card := by
    refine le_trans ?_ (Nat.add_le_add_right (Nat.le_add_right _ _) _)
    refine le_trans ?_ (Weight.splitWt I (insert x C) W₀ v)
    apply card_le_card
    intro a ha
    refine mem_inter.mpr ⟨ha,?_⟩
    rcases cut v hv a (inc v ha) (hi.1 v a ha) with c | w
    · exact mem_union_left _ (mem_insert_of_mem c)
    by_cases ax : a = x
    · exact mem_union_left _ (mem_insert.mpr (Or.inl ax))
    · exact mem_union_right _ (mem_erase.mpr ⟨ax,w⟩)
  have sum := sum_le_sum row
  rw [sum_add_distrib] at sum
  have eq : (p-1)*T.card + T.card = p*T.card := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hp]
  dsimp only [T] at eq outgoing
  omega

lemma sector_arm (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (z : α) (C T : Finset α) (ca : C ⊆ A) (ne : C.Nonempty)
    (near : ∀ a ∈ T, G.Adj z a)
    (far : ∀ v ∈ C, ¬ G.Adj z v ∧ z ≠ v)
    (cut : ∀ v ∈ C, ∀ w ∈ A, G.Adj v w → w ∉ C → G.Adj z w)
    (reach : ∀ B : Finset α, B ⊆ C → B.Nonempty →
      (∀ v ∈ B, ∀ w ∈ C, G.Adj v w → w ∈ B) → ∃ a ∈ T, ∃ b ∈ B, G.Adj a b)
    (m : ℕ) (pos : 1 ≤ m)
    (score : m+1 ≤ k ∨ (m ≤ k ∧ ∀ w ∈ A, G.Adj z w → w ∈ T)) :
    ∃ x ∈ T, ∃ (p : ℕ) (f : ℕ → α), m ≤ p ∧ f 0 = x ∧
      (∀ i, i < p → G.Adj (f i) (f (i+1))) ∧
      (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
      (∀ i, 1 ≤ i → i ≤ p → f i ∈ C) := by
  classical
  let B := A \ C
  let S := B.filter (G.Adj z)
  have xn : z ∉ C := fun hz => (far z hz).2 rfl
  have sn : ∀ v ∈ S, G.Adj z v := fun v hv => (mem_filter.mp hv).2
  have prop : B ⊂ A := by
    refine ⟨sdiff_subset, ?_⟩
    obtain ⟨a, ha⟩ := ne
    exact fun h => (mem_sdiff.mp (h (ca ha))).2 ha
  have incoming : (∑ v ∈ B, (I v ∩ C).card) ≤ C.card := by
    have eq : (∑ v ∈ S, (I v ∩ C).card) = ∑ v ∈ B, (I v ∩ C).card := by
      apply sum_subset (filter_subset _ _)
      intro v hv h
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨wi,wc⟩ := mem_inter.mp hw
      obtain ⟨va,vc⟩ := mem_sdiff.mp hv
      exact h (mem_filter.mpr ⟨hv,cut w wc v va (hi.1 v w wi).symm vc⟩)
    rw [← eq]
    exact Weight.incoming G I thin hi sn xn
  have high : k*C.card < (∑ v ∈ C, (I v).card) + C.card := by
    have mb := minimal B prop
    have part : (∑ v ∈ B, (I v).card) + (∑ v ∈ C, (I v).card) =
        ∑ v ∈ A, (I v).card := sum_sdiff ca
    have rows : (∑ v ∈ B, (I v).card) ≤
        (∑ v ∈ B, (I v ∩ B).card) + ∑ v ∈ B, (I v ∩ C).card := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      have one := Weight.splitWt I B C v
      rwa [show B ∪ C = A from sdiff_union_of_subset ca, inter_eq_left.mpr (inc v)] at one
    have cards : B.card + C.card = A.card := card_sdiff_add_card_eq_card ca
    rw [← cards, mul_add] at large
    omega
  by_contra impossible
  have up := Weight.terminal_sum G I hc thin hi z T C (fun _ => m-1) 0 near far reach (by
    intro f n hn route src fst tail
    have mx : n-2 < m := by
      by_contra! big
      apply impossible
      refine ⟨f 1,fst,n-2,fun i => f (i+1),big,rfl,?_,?_,?_⟩
      · intro i il
        exact route.1 (i+1) (by omega)
      · intro i j jl gap
        exact route.2 (i+1) (j+1) (by omega) (by omega)
      · intro i low hi
        exact tail (i+1) (by omega) (by omega)
    omega)
  have upper : (∑ v ∈ C, (I v ∩ (C ∪ T)).card) ≤ (m-1)*C.card := calc
    _ ≤ ∑ v ∈ C, ((I v ∩ (C ∪ T)).card + (G.dist z v-3) + 0) :=
      sum_le_sum fun v _ => by omega
    _ ≤ ∑ _v ∈ C, (m-1) := up
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have full : m*C.card = (m-1)*C.card + C.card := by
    calc
      _ = (m-1+1)*C.card := by rw [Nat.sub_add_cancel pos]
      _ = _ := by rw [add_mul,one_mul]
  rcases score with left | ⟨right,all⟩
  · have row (v : α) (hv : v ∈ C) : (I v).card ≤ (I v ∩ (C ∪ T)).card + 1 := by
      have one : (I v ∩ S).card ≤ 1 := by
        apply card_le_one.mpr
        intro i mi j mj
        obtain ⟨ii,is'⟩ := mem_inter.mp mi
        obtain ⟨ji,js⟩ := mem_inter.mp mj
        exact thin (far v hv).2 (sn i is') (hi.1 v i ii) (sn j js) (hi.1 v j ji)
      refine le_trans ?_ (Nat.add_le_add_left one _)
      refine le_trans ?_ (Weight.splitWt I (C ∪ T) S v)
      apply card_le_card
      intro a ha
      refine mem_inter.mpr ⟨ha,?_⟩
      by_cases ac : a ∈ C
      · exact mem_union_left _ (mem_union_left _ ac)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨inc v ha,ac⟩,
          cut v hv a (inc v ha) (hi.1 v a ha) ac⟩)
    have total := sum_le_sum row
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at total
    have step := Nat.mul_le_mul_right C.card left
    rw [add_mul,one_mul] at step
    omega
  · have row (v : α) (hv : v ∈ C) : (I v).card ≤ (I v ∩ (C ∪ T)).card := by
      apply card_le_card
      intro a ha
      refine mem_inter.mpr ⟨ha,?_⟩
      by_cases ac : a ∈ C
      · exact mem_union_left _ ac
      · exact mem_union_right _ (all a (inc v ha) (cut v hv a (inc v ha) (hi.1 v a ha) ac))
    have total := sum_le_sum row
    have step := Nat.mul_le_mul_right C.card right
    omega

lemma sector_piece (G : SimpleGraph α) (D : Finset α) (x : α) (hx : ∃ a ∈ D, G.Adj x a) :
    ∃ C : Finset α, C ⊆ D ∧ C.Nonempty ∧
      (∀ v ∈ C, ∀ w ∈ D, G.Adj v w → w ∈ C) ∧
      (∀ B : Finset α, B ⊆ C → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ C, G.Adj v w → w ∈ B) → ∃ a ∈ ({x} : Finset α), ∃ b ∈ B, G.Adj a b) := by
  classical
  obtain ⟨d, hd, hxd⟩ := hx
  let candidates := D.powerset.filter fun C =>
    d ∈ C ∧ ∀ v ∈ C, ∀ w ∈ D, G.Adj v w → w ∈ C
  have mem_candidates (C : Finset α) : C ∈ candidates ↔
      C ⊆ D ∧ d ∈ C ∧ ∀ v ∈ C, ∀ w ∈ D, G.Adj v w → w ∈ C := by
    simp only [candidates, mem_filter, mem_powerset]
  have d_candidate : D ∈ candidates :=
    (mem_candidates D).mpr ⟨Subset.rfl, hd, fun _ _ _ hw _ => hw⟩
  obtain ⟨C, hc, minimal⟩ := candidates.exists_min_image Finset.card ⟨D, d_candidate⟩
  obtain ⟨c_sub, hdC, c_closed⟩ := (mem_candidates C).mp hc
  refine ⟨C, c_sub, ⟨d, hdC⟩, c_closed, ?_⟩
  intro B b_sub b_ne b_closed
  have hdB : d ∈ B := by
    by_contra h
    have closed : ∀ v ∈ C \ B, ∀ w ∈ D, G.Adj v w → w ∈ C \ B := by
      intro v hv w hw edge
      obtain ⟨hvC, hvB⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨c_closed v hvC w hw edge,
        fun hwB => hvB (b_closed w hwB v hvC edge.symm)⟩
    have complement : C \ B ∈ candidates := (mem_candidates (C \ B)).mpr
      ⟨sdiff_subset.trans c_sub, mem_sdiff.mpr ⟨hdC, h⟩, closed⟩
    have smaller : C \ B ⊂ C := by
      refine lt_of_le_of_ne sdiff_subset ?_
      obtain ⟨b, hb⟩ := b_ne
      intro eq
      have hb' : b ∈ C \ B := eq.symm ▸ b_sub hb
      exact (mem_sdiff.mp hb').2 hb
    exact (not_lt_of_ge (minimal _ complement)) (card_lt_card smaller)
  exact ⟨x, mem_singleton_self x, d, hdB, hxd⟩

end

/-- Linearize the reciprocal bound before summing over the possible entrances. -/
lemma mean_arms {β : Type} (W : Finset β) (hw : W.Nonempty)
    (k n : ℕ) (size : 2*W.card ≤ k) (p t : β → ℕ)
    (ht : ∀ x ∈ W, t x ≤ n)
    (row : ∀ x ∈ W, k*n + p x*t x < p x*n + 2*(∑ y ∈ W, t y)) :
    k*W.card < ∑ x ∈ W, p x := by
  let E := ∑ x ∈ W, t x
  have e : E ≤ W.card*n := by
    simpa only [sum_const, smul_eq_mul] using sum_le_sum ht
  have le : 2*E ≤ k*n := by
    have m := Nat.mul_le_mul_right n size
    rw [mul_assoc] at m
    omega
  have less (x : β) (mx : x ∈ W) : t x < n := by
    by_contra! h
    have hrow : k*n + p x*t x < p x*n + 2*E := row x mx
    have := Nat.mul_le_mul_left (p x) h
    omega
  have e' : E < W.card*n := by
    simpa only [sum_const, smul_eq_mul] using sum_lt_sum_of_nonempty hw less
  let a := k*n - 2*E
  have eq : a + 2*E = k*n := Nat.sub_add_cancel le
  have pos : 0 < a := by
    have m := Nat.mul_le_mul_right n size
    rw [mul_assoc] at m
    omega
  have tangent (x : β) (mx : x ∈ W) :
      2*k*a + k^2*t x < a*p x + k^2*n := by
    let b := n - t x
    have eb : b + t x = n := Nat.sub_add_cancel (ht x mx)
    have strong : a < p x*b := by
      have hrow : k*n + p x*t x < p x*n + 2*E := row x mx
      have eg := congrArg (p x * ·) eb
      rw [mul_add] at eg
      omega
    have sq : 2*a*(k*b) ≤ a^2 + (k*b)^2 := by
      suffices h : (2:ℤ)*a*((k:ℤ)*b) ≤ (a:ℤ)^2 + ((k:ℤ)*b)^2 by exact_mod_cast h
      nlinarith only [sq_nonneg ((a:ℤ) - (k:ℤ)*b)]
    have step : 2*k*a < a*p x + k^2*b := by
      suffices h : 2*k*a*b < (a*p x + k^2*b)*b from Nat.lt_of_mul_lt_mul_right h
      nlinarith only [sq, Nat.mul_lt_mul_of_pos_left strong pos]
    nlinarith only [step, congrArg (k^2 * ·) eb]
  have sum := sum_lt_sum_of_nonempty hw tangent
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    ← mul_sum, ← mul_sum] at sum
  change W.card*(2*k*a) + k^2*E < a*(∑ x ∈ W, p x) + W.card*(k^2*n) at sum
  by_contra! bad
  nlinarith only [sum, Nat.mul_le_mul_left a bad, congrArg ((k*W.card) * ·) eq,
    Nat.mul_le_mul_right (k*E) size]

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma side_arms (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A C W : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (ca : C ⊆ A) (ne : C.Nonempty) (wn : W.Nonempty) (small : 2*W.card ≤ k) (dis : Disjoint C W)
    (cut : ∀ v ∈ C, ∀ w ∈ A, G.Adj v w → w ∈ C ∨ w ∈ W)
    (reach : ∀ x ∈ W, ∀ T : Finset α, T ⊆ C → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ T) → ∃ z ∈ T, G.Adj x z) :
    ∃ (p : α → ℕ) (f : α → ℕ → α), k * W.card < ∑ x ∈ W, p x ∧
      ∀ x ∈ W, f x 0 = x ∧
      (∀ i, i < p x → G.Adj (f x i) (f x (i+1))) ∧
      (∀ i j, j ≤ p x → i + 2 ≤ j → ¬ G.Adj (f x i) (f x j) ∧ f x i ≠ f x j) ∧
      (∀ i, 1 ≤ i → i ≤ p x → f x i ∈ C) := by
  classical
  obtain ⟨c, _⟩ := id ne
  let : Nonempty α := ⟨c⟩
  choose! p f pos start edge skip mem cap using fun x (hx : x ∈ W) =>
    max_arm G x C (reach x hx C (Subset.refl C) ne (fun _ _ _ m _ => m))
  refine ⟨p,f,?_,fun x hx => ⟨start x hx,edge x hx,skip x hx,mem x hx⟩⟩
  apply mean_arms W wn k C.card small p (fun x => (C.filter (G.Adj x)).card)
  · exact fun _ _ => card_filter_le _ _
  · intro x hx
    exact arm_score G hc thin I hi k A C W inc large minimal ca ne dis cut x hx
      (reach x hx) (p x) (pos x hx) (cap x hx)

/-- A minimal strict violation with no induced path on 2k+2 vertices remains connected
    after deletion of any set of at most k/2 vertices. -/
lemma core_connected (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T)
    (length : G.path ≤ 2*k + 1) :
    ∀ W : Finset α, W ⊆ A → 2*W.card ≤ k →
      ∀ T : Finset α, T ⊆ A \ W → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ A \ W, G.Adj v w → w ∈ T) → A \ W ⊆ T := by
  classical
  intro W₀ sub₀ small₀ T₀ ht₀ ne₀ cl₀
  by_contra h₀
  let bad (Y : Finset α) := ∃ T : Finset α, T ⊆ A \ Y ∧ T.Nonempty ∧
    (∀ v ∈ T, ∀ w ∈ A \ Y, G.Adj v w → w ∈ T) ∧ ¬ A \ Y ⊆ T
  let cuts := A.powerset.filter bad
  have init : W₀ ∈ cuts :=
    mem_filter.mpr ⟨mem_powerset.mpr sub₀,T₀,ht₀,ne₀,cl₀,h₀⟩
  obtain ⟨W,mW,mn⟩ := cuts.exists_min_image Finset.card ⟨W₀,init⟩
  have wa : W ⊆ A := mem_powerset.mp (mem_filter.mp mW).1
  have small : 2*W.card ≤ k := (Nat.mul_le_mul_left 2 (mn W₀ init)).trans small₀
  obtain ⟨C,subC,cn,clC,pc⟩ := (mem_filter.mp mW).2
  have wn : W.Nonempty := by
    by_contra h
    have e : W = ∅ := not_nonempty_iff_eq_empty.mp h
    simp only [e, sdiff_empty] at subC clC pc
    exact pc (closed C subC cn clC)
  have reach (B : Finset α) (sub : B ⊆ A \ W)
      (cl : ∀ v ∈ B, ∀ w ∈ A \ W, G.Adj v w → w ∈ B) (proper : ¬ A \ W ⊆ B)
      (x : α) (hx : x ∈ W) (T : Finset α) (tb : T ⊆ B) (tn : T.Nonempty)
      (ct : ∀ v ∈ T, ∀ w ∈ B, G.Adj v w → w ∈ T) : ∃ z ∈ T, G.Adj x z := by
    by_contra no
    have ext : A \ W ⊆ A \ W.erase x := by
      intro v hv
      obtain ⟨va,vw⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨va, fun m => vw (mem_erase.mp m).2⟩
    have cl' : ∀ v ∈ T, ∀ w ∈ A \ W.erase x, G.Adj v w → w ∈ T := by
      intro v hv w hw e
      have wx : w ≠ x := fun eq => no ⟨v,hv,eq ▸ e.symm⟩
      have m := mem_sdiff.mp hw
      have hw' : w ∈ A \ W :=
        mem_sdiff.mpr ⟨m.1,fun mw => m.2 (mem_erase.mpr ⟨wx,mw⟩)⟩
      exact ct v hv w (cl v (tb hv) w hw' e) e
    have lt : W.erase x ∈ cuts := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans wa),T,(tb.trans sub).trans ext,tn,
        cl',fun h => proper ((ext.trans h).trans tb)⟩
    exact (not_le.mpr (card_erase_lt_of_mem hx)) (mn _ lt)
  have cut (B : Finset α) (cl : ∀ v ∈ B, ∀ w ∈ A \ W, G.Adj v w → w ∈ B) :
      ∀ v ∈ B, ∀ w ∈ A, G.Adj v w → w ∈ B ∨ w ∈ W := by
    intro v hv w hw e
    exact or_iff_not_imp_right.mpr fun m => cl v hv w (mem_sdiff.mpr ⟨hw,m⟩) e
  let D := (A \ W) \ C
  have dn : D.Nonempty := sdiff_nonempty.mpr pc
  have subD : D ⊆ A \ W := sdiff_subset
  have sep (v : α) (hv : v ∈ C) (w : α) (hw : w ∈ D) : ¬ G.Adj v w :=
    fun e => (mem_sdiff.mp hw).2 (clC v hv w (subD hw) e)
  have clD : ∀ v ∈ D, ∀ w ∈ A \ W, G.Adj v w → w ∈ D :=
    fun v hv w hw e => mem_sdiff.mpr ⟨hw,fun wc => sep w wc v hv e.symm⟩
  have pd : ¬ A \ W ⊆ D := by
    obtain ⟨v,hv⟩ := cn
    exact fun h => (mem_sdiff.mp (h (subC hv))).2 hv
  have dis (B : Finset α) (sub : B ⊆ A \ W) : Disjoint B W :=
    disjoint_left.mpr fun _ hv => (mem_sdiff.mp (sub hv)).2
  obtain ⟨p,f,pbig,pf⟩ := side_arms G hc thin I hi k A C W inc large minimal
    (subC.trans sdiff_subset) cn wn small (dis C subC) (cut C clC) (reach C subC clC pc)
  obtain ⟨q,g,qbig,qg⟩ := side_arms G hc thin I hi k A D W inc large minimal
    (subD.trans sdiff_subset) dn wn small (dis D subD) (cut D clD) (reach D subD clD pd)
  have both (x : α) (hx : x ∈ W) : p x + q x ≤ 2*k := by
    obtain ⟨sf,ef,af,mf⟩ := pf x hx
    obtain ⟨sg,eg,ag,mg⟩ := qg x hx
    have h := join_arms G x C D sdiff_disjoint.symm sep (f x) (g x) (p x) (q x)
      sf sg ef af mf eg ag mg
    omega
  have total := sum_le_sum both
  rw [sum_add_distrib, sum_const, smul_eq_mul] at total
  nlinarith only [pbig,qbig,total]

/-- With fewer than 2k vertices on every induced path, deleting the closed
    neighborhood of any vertex leaves at most one component in the core. -/
lemma outside_connected (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T)
    (hk : 2 ≤ k) (length : G.path < 2*k) :
    ∀ (z : α) (U : Finset α), (∀ v, v ∈ U ↔ v ∈ A ∧ ¬ G.Adj z v ∧ z ≠ v) →
      ∀ T : Finset α, T ⊆ U → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T := by
  classical
  intro z U defU C cu cn clC
  by_contra pc
  let D := U \ C
  let S := A.filter (G.Adj z)
  have sn : ∀ v ∈ S, G.Adj z v := fun v hv => (mem_filter.mp hv).2
  have ua : U ⊆ A := fun _ h => ((defU _).mp h).1
  have far (v : α) (hv : v ∈ U) : ¬ G.Adj z v ∧ z ≠ v := ((defU v).mp hv).2
  have cut (L : Finset α) (lu : L ⊆ U) (cl : ∀ v ∈ L, ∀ w ∈ U, G.Adj v w → w ∈ L)
      (v : α) (hv : v ∈ L) (w : α) (hw : w ∈ A) (e : G.Adj v w) (out : w ∉ L) :
      G.Adj z w := by
    by_contra miss
    have zw : z ≠ w := fun eq => (far v (lu hv)).1 (eq.symm ▸ e.symm)
    exact out (cl v hv w ((defU w).mpr ⟨hw,miss,zw⟩) e)
  have strong (L : Finset α) (lu : L ⊆ U) (ln : L.Nonempty)
      (cl : ∀ v ∈ L, ∀ w ∈ U, G.Adj v w → w ∈ L) (pl : ¬ U ⊆ L) :
      ∃ x ∈ S, ∃ (p : ℕ) (f : ℕ → α), k ≤ p ∧ f 0 = x ∧
        (∀ i, i < p → G.Adj (f i) (f (i+1))) ∧
        (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
        (∀ i, 1 ≤ i → i ≤ p → f i ∈ L) := by
    refine sector_arm G hc thin I hi k A inc large minimal z L S (lu.trans ua) ln sn
      (fun v hv => far v (lu hv)) (cut L lu cl) ?_ k (by omega)
      (Or.inr ⟨le_rfl, fun _ m e => mem_filter.mpr ⟨m,e⟩⟩)
    intro B bl bn bc
    by_contra no
    apply pl
    apply Subset.trans ua
    apply Subset.trans _ bl
    apply closed B (bl.trans (lu.trans ua)) bn
    intro v hv w hw e
    by_cases wl : w ∈ L
    · exact bc v hv w wl e
    exact (no ⟨w,mem_filter.mpr ⟨hw,cut L lu cl v (bl hv) w hw e wl⟩,v,hv,e.symm⟩).elim
  have exclusive (L R : Finset α) (ru : R ⊆ U)
      (cl : ∀ v ∈ R, ∀ w ∈ U, G.Adj v w → w ∈ R)
      (dis : Disjoint L R) (sep : ∀ v ∈ L, ∀ w ∈ R, ¬ G.Adj v w)
      (x : α) (hx : x ∈ S) (p : ℕ) (f : ℕ → α) (big : k ≤ p) (src : f 0 = x)
      (ef : ∀ i, i < p → G.Adj (f i) (f (i+1)))
      (sf : ∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
      (mf : ∀ i, 1 ≤ i → i ≤ p → f i ∈ L) : ∀ v ∈ R, ¬ G.Adj x v := by
    intro v hv e
    obtain ⟨T,tr,tn,tc,reach⟩ := sector_piece G R x ⟨v,hv,e⟩
    have tu := tr.trans ru
    have tc' : ∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T :=
      fun a ha b hb ed => tc a ha b (cl a (tr ha) b hb ed) ed
    obtain ⟨y,hy,q,g,qb,gs,eg,sg,mg⟩ := sector_arm G hc thin I hi k A inc large minimal
      z T {x} (tu.trans ua) tn (by simpa using sn x hx) (fun v h => far v (tu h))
      (cut T tu tc') reach (k-1) (by omega) (Or.inl (by omega))
    rw [mem_singleton] at hy
    subst y
    have h := join_arms G x L T (Disjoint.mono_right tr dis)
      (fun a ha b hb => sep a ha b (tr hb)) f g p q src gs ef sf mf eg sg mg
    omega
  have du : D ⊆ U := sdiff_subset
  have dn : D.Nonempty := sdiff_nonempty.mpr pc
  have sd : Disjoint C D := sdiff_disjoint.symm
  have sep (v : α) (hv : v ∈ C) (w : α) (hw : w ∈ D) : ¬ G.Adj v w :=
    fun e => (mem_sdiff.mp hw).2 (clC v hv w (du hw) e)
  have clD : ∀ v ∈ D, ∀ w ∈ U, G.Adj v w → w ∈ D :=
    fun v hv w hw e => mem_sdiff.mpr ⟨hw,fun wc => sep w wc v hv e.symm⟩
  have pd : ¬ U ⊆ D := by
    obtain ⟨v,hv⟩ := cn
    exact fun h => (mem_sdiff.mp (h (cu hv))).2 hv
  obtain ⟨x,hx,p,f,pb,fs,ef,sf,mf⟩ := strong C cu cn clC pc
  obtain ⟨y,hy,q,g,qb,gs,eg,sg,mg⟩ := strong D du dn clD pd
  have xmiss := exclusive C D du clD sd sep x hx p f pb fs ef sf mf
  have ymiss := exclusive D C cu clC sd.symm
    (fun v hv w hw e => sep w hw v hv e.symm) y hy q g qb gs eg sg mg
  have xy : x ≠ y := by
    have e : G.Adj (g 0) (g 1) := eg 0 (by omega)
    rw [gs] at e
    exact fun eq => xmiss _ (mg 1 le_rfl (by omega)) (eq.symm ▸ e)
  have h := join_private G x y z C D (fun m => (far x (du m)).1 (sn x hx))
    (fun m => (far y (cu m)).1 (sn y hy)) xy xmiss ymiss (sn x hx) (sn y hy)
    (fun v m => far v (cu m)) (fun v m => far v (du m)) sd sep f g p q fs gs ef sf mf eg sg mg
  omega

lemma dense_arms (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (C : Finset α) (m : ℕ) (hm : 2 ≤ m)
    (ne : C.Nonempty) (dense : m*C.card ≤ ∑ v ∈ C, (I v ∩ C).card) :
    ∃ T : Finset α, T ⊆ C ∧ T.Nonempty ∧
      (∀ x, x ∉ T → (∃ v ∈ T, G.Adj x v) →
      ∃ (p : ℕ) (f : ℕ → α), m+1 ≤ p ∧ f 0 = x ∧
        (∀ i, i < p → G.Adj (f i) (f (i+1))) ∧
        (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) ∧
        (∀ i, 1 ≤ i → i ≤ p → f i ∈ T)) := by
  classical
  obtain ⟨T,tc,tn,td,cl⟩ := dense_part G I hi.1 C m ne dense
  refine ⟨T,tc,tn,?_⟩
  intro x xn ex
  obtain ⟨p,f,hp,src,step,skip,inside,cap⟩ := max_arm G x T ex
  refine ⟨p,f,?_,src,step,skip,inside⟩
  obtain ⟨v,hv,e⟩ := ex
  have arm := internal_count G hc thin I hi T x xn
    (fun B bt bn bc => ⟨v,cl B bt bn bc hv,e⟩) p hp cap
  have num : 0 < (T.filter (G.Adj x)).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩⟩
  have rows : m*T.card ≤ ∑ v ∈ T, ((I v ∩ insert x T).card + (G.dist x v - 3)) := by
    apply td.trans
    apply sum_le_sum
    intro w _
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact card_le_card fun a ha => mem_inter.mpr
      ⟨(mem_inter.mp ha).1,mem_insert_of_mem (mem_inter.mp ha).2⟩
  have pt : m ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr tn)
    exact rows.trans ((Nat.le_add_right _ _).trans arm)
  have pos := Nat.mul_pos (show 0 < p-1 by omega) num
  have lt : m*T.card < p*T.card :=
    lt_of_le_of_lt rows (lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) arm)
  exact Nat.lt_of_mul_lt_mul_right lt

/-- Two disjoint sets without any edges between them give an induced path
    whose order exceeds the sum of their two integer score bounds by three. -/
lemma two_regions (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (A C D : Finset α) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T)
    (ca : C ⊆ A) (cn : C.Nonempty) (da : D ⊆ A) (dn : D.Nonempty)
    (dis : Disjoint C D) (sep : ∀ v ∈ C, ∀ w ∈ D, ¬ G.Adj v w)
    (left : m*C.card ≤ ∑ v ∈ C, (I v ∩ C).card)
    (right : n*D.card ≤ ∑ v ∈ D, (I v ∩ D).card) :
    m+n+3 ≤ G.path := by
  obtain ⟨X,xc,xn,xa⟩ := dense_arms G hc thin I hi C m hm cn left
  obtain ⟨Y,yd,yn,ya⟩ := dense_arms G hc thin I hi D n hn dn right
  have h := link_arms G A X Y (m+1) (n+1) closed (xc.trans ca) xn (yd.trans da) yn
    (Disjoint.mono xc yd dis) (fun v hv w hw => sep v (xc hv) w (yd hw))
    (fun x _ => xa x) (fun y _ => ya y)
  omega

/-- Every nonempty set outside the closed neighborhood of a set of mean
    score at least k has mean score strictly below r minus two. -/
lemma far_budget (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (A : Finset α) (k r : ℕ) (hk : 2 ≤ k) (hr : 4 ≤ r) (cap : G.path ≤ k+r)
    (ne : A.Nonempty) (inc : ∀ v, I v ⊆ A)
    (large : k*A.card ≤ ∑ v ∈ A, (I v).card) :
    ∀ D : Finset α, D.Nonempty → Disjoint A D → (∀ v ∈ A, ∀ w ∈ D, ¬ G.Adj v w) →
      ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ D, (J v ∩ D).card) < (r-2)*D.card := by
  classical
  intro D dn dis sep J hj
  by_contra! right
  let K (v : α) := if v ∈ D then J v else I v
  have kn : (∀ v, ∀ a ∈ K v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (K v : Set α) := by
    constructor
    · intro v
      by_cases m : v ∈ D
      · simpa only [K, if_pos m] using hj.1 v
      · simpa only [K, if_neg m] using hi.1 v
    · intro v
      by_cases m : v ∈ D
      · simpa only [K, if_pos m] using hj.2 v
      · simpa only [K, if_neg m] using hi.2 v
  have closed (T : Finset α) (_ : T ⊆ univ) (tn : T.Nonempty)
      (cl : ∀ v ∈ T, ∀ w ∈ univ, G.Adj v w → w ∈ T) : univ ⊆ T := by
    intro w hw
    clear hw
    obtain ⟨a,ha⟩ := tn
    obtain ⟨p⟩ := hc a w
    induction p with
    | nil => exact ha
    | @cons a b w e p ih => exact ih (cl a ha b (mem_univ _) e)
  have kA : k*A.card ≤ ∑ v ∈ A, (K v ∩ A).card := by
    apply large.trans_eq
    refine sum_congr rfl ?_
    intro v hv
    rw [show K v = I v from if_neg (disjoint_left.mp dis hv), inter_eq_left.mpr (inc v)]
  have kD : (r-2)*D.card ≤ ∑ v ∈ D, (K v ∩ D).card := by
    apply right.trans_eq
    refine sum_congr rfl ?_
    intro v hv
    rw [show K v = J v from if_pos hv]
  have h := two_regions G hc thin K kn univ A D k (r-2) hk (by omega) closed
    (subset_univ _) ne (subset_univ _) dn dis sep kA kD
  omega

/-- A short path bound also prevents separations by unions of neighborhoods. -/
lemma many_outside (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (closed : ∀ T : Finset α, T ⊆ A → T.Nonempty →
       (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T)
    (s : ℕ) (hk : 2*s+2 ≤ k) (length : G.path + 4*s < 2*k + 3) :
    ∀ Z : Finset α, Z.card ≤ s →
      ∀ U : Finset α, (∀ v, v ∈ U ↔ v ∈ A ∧ ∀ z ∈ Z, ¬ G.Adj z v ∧ z ≠ v) →
        ∀ T : Finset α, T ⊆ U → T.Nonempty →
          (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T := by
  classical
  intro Z size U defU C cu cn clC
  by_contra pc
  have ua : U ⊆ A := fun _ h => ((defU _).mp h).1
  have full : k*A.card < ∑ v ∈ A, (I v ∩ A).card := by
    apply large.trans_eq
    exact sum_congr rfl fun v _ => by rw [inter_eq_left.mpr (inc v)]
  have lower (B : Finset α) (bu : B ⊆ U) (bn : B.Nonempty)
      (cl : ∀ v ∈ B, ∀ w ∈ U, G.Adj v w → w ∈ B) :
      (k-2*s)*B.card ≤ ∑ v ∈ B, (I v ∩ B).card := by
    have cut := cut_score G I hi k A full minimal B (bu.trans ua) bn
    have bound (v : α) (hv : v ∈ B) :
        ((A \ B).filter (G.Adj v)).card ≤ s := by
      let F := (A \ B).filter (G.Adj v)
      let L (z : α) := F.filter (G.Adj z)
      have far := ((defU v).mp (bu hv)).2
      have one (z : α) (hz : z ∈ Z) : (L z).card ≤ 1 := by
        apply card_le_one.mpr
        intro i mi j mj
        obtain ⟨if',zi⟩ := mem_filter.mp mi
        obtain ⟨jf',zj⟩ := mem_filter.mp mj
        exact thin (far z hz).2 zi (mem_filter.mp if').2 zj (mem_filter.mp jf').2
      have sub : F ⊆ Z.biUnion L := by
        intro w hw
        obtain ⟨ab,e⟩ := mem_filter.mp hw
        obtain ⟨wa,wb⟩ := mem_sdiff.mp ab
        by_contra no
        apply wb
        refine cl v hv w ((defU w).mpr ⟨wa,?_⟩) e
        intro z hz
        refine ⟨fun a => no (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hw,a⟩⟩),?_⟩
        exact fun eq => (far z hz).1 (eq.symm ▸ e.symm)
      calc
        _ ≤ (Z.biUnion L).card := card_le_card sub
        _ ≤ ∑ z ∈ Z, (L z).card := card_biUnion_le
        _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum one
        _ ≤ s := by simpa using size
    have capped := cut.trans_le (sum_le_sum (fun v hv =>
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (bound v hv)) (I v ∩ B).card))
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm B.card] at capped
    have eq : (k-2*s)*B.card + (2*s)*B.card = k*B.card := by
      rw [← add_mul,Nat.sub_add_cancel (by omega : 2*s ≤ k)]
    omega
  let D := U \ C
  have du : D ⊆ U := sdiff_subset
  have dn : D.Nonempty := sdiff_nonempty.mpr pc
  have sep (v : α) (hv : v ∈ C) (w : α) (hw : w ∈ D) : ¬ G.Adj v w :=
    fun e => (mem_sdiff.mp hw).2 (clC v hv w (du hw) e)
  have clD : ∀ v ∈ D, ∀ w ∈ U, G.Adj v w → w ∈ D :=
    fun v hv w hw e => mem_sdiff.mpr ⟨hw,fun wc => sep w wc v hv e.symm⟩
  have h := two_regions G hc thin I hi A C D (k-2*s) (k-2*s) (by omega) (by omega)
    closed (cu.trans ua) cn (du.trans ua) dn sdiff_disjoint.symm sep
    (lower C cu cn clC) (lower D du dn clD)
  omega

end

end CoreSeparation

namespace PathCover

section
variable {α : Type}

lemma slot_dist (G : SimpleGraph α) (hc : G.Connected) (f : ℕ → α) (n : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) : G.dist (f i) (f j) + i ≤ j := by
  induction j, ij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have tri := hc.dist_triangle (u := f i) (v := f j) (w := f (j+1))
    rw [dist_eq_one_iff_adj.mpr (step j jn)] at tri
    have := ih (by omega)
    omega

end

section
variable {α : Type} [Fintype α]

lemma coverage (G : SimpleGraph α) (hc : G.Connected) (f : ℕ → α) (n k r : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (hk : 4 ≤ k) (hr : 5 ≤ r) (rad : G.radius.toNat = r)
    (num : n+1 = r+k) (bal : 2*r ≤ n+2)
    (all : ∀ y, (∃ i, 0 < i ∧ i < n ∧ G.Adj y (f i)) ∨
      (G.Adj y (f 0) ∧ G.Adj y (f n)))
    (x : α) (V : Finset ℕ) (useV : ∀ j ∈ V, j ≤ n ∧ G.dist x (f j) ≤ 2) :
    V.card ≤ k+2 ∧ (k+2 ≤ V.card →
      ∀ a b, a ≤ n → b ≤ n → a ∉ V → b ∉ V → b < a + (r-2)) := by
  classical
  obtain ⟨y,far⟩ := turn_radius_witness G hc x
  rw [rad] at far
  let D := range (n+1) \ V
  have vs : V ⊆ range (n+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (useV j hj).1)
  have tot : D.card + V.card = n+1 := by
    rw [show D = range (n+1) \ V from rfl,card_sdiff_add_card_eq_card vs,card_range]
  have miss (i j : ℕ) (il : i ≤ n) (jl : j ≤ n) (e : G.Adj y (f i))
      (l : i+4 ≤ j+r) (u : j+4 ≤ i+r) : j ∈ D := by
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro m
    have t₁ := hc.dist_triangle (u := x) (v := f j) (w := y)
    have t₂ := hc.dist_triangle (u := f j) (v := f i) (w := y)
    rw [dist_eq_one_iff_adj.mpr e.symm] at t₂
    have := (useV j m).2
    rcases le_total j i with h|h
    · have := slot_dist G hc f n step j i h il
      omega
    · rw [(SimpleGraph.dist_comm : G.dist (f j) (f i) = G.dist (f i) (f j))] at t₂
      have := slot_dist G hc f n step i j h jl
      omega
  rcases all y with ⟨i,ip,il,e⟩ | ⟨e₀,en⟩
  · obtain ⟨a,b,ab,bn,wide,lo,up⟩ :
        ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧ b+3 = a+r ∧ i+4 ≤ a+r ∧ b+4 ≤ i+r := by
      by_cases h : i+r ≤ n+4
      · exact ⟨i-1,i+r-4,by omega,by omega,by omega,by omega,by omega⟩
      · exact ⟨i+4-r,i+1,by omega,by omega,by omega,by omega,by omega⟩
    have sub : Icc a b ⊆ D := by
      intro j hj
      obtain ⟨aj,jb⟩ := mem_Icc.mp hj
      exact miss i j (by omega) (by omega) e (by omega) (by omega)
    have ct : (Icc a b).card = r-2 := by rw [Nat.card_Icc]; omega
    have le := card_le_card sub
    refine ⟨by omega,?_⟩
    intro high c d cn dn cv dv
    have eq := eq_of_subset_of_card_le sub (by omega)
    have u : c ∈ Icc a b := eq.symm ▸ (show c ∈ D from
      mem_sdiff.mpr ⟨mem_range.mpr (by omega),cv⟩)
    have v : d ∈ Icc a b := eq.symm ▸ (show d ∈ D from
      mem_sdiff.mpr ⟨mem_range.mpr (by omega),dv⟩)
    have := (mem_Icc.mp u).1
    have := (mem_Icc.mp v).2
    omega
  · have sub : Icc 0 (r-4) ∪ Icc (n-1) n ⊆ D := by
      intro j hj
      rcases mem_union.mp hj with l|u
      · have := (mem_Icc.mp l).2
        exact miss 0 j (by omega) (by omega) e₀ (by omega) (by omega)
      · obtain ⟨a,b⟩ := mem_Icc.mp u
        exact miss n j le_rfl b en (by omega) (by omega)
    have dis : Disjoint (Icc 0 (r-4)) (Icc (n-1) n) := by
      apply Finset.disjoint_left.mpr
      intro j l u
      have := (mem_Icc.mp l).2
      have := (mem_Icc.mp u).1
      omega
    have le := card_le_card sub
    rw [card_union_of_disjoint dis,Nat.card_Icc,Nat.card_Icc] at le
    exact ⟨by omega, fun h => by omega⟩

end

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma inside_slot (G : SimpleGraph α) (f : ℕ → α) (n : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (cap : G.path ≤ n+1)
    (x : α) (i : ℕ) (outside : ∀ l, l ≤ n → x ≠ f l)
    (contact : ∀ l, l ≤ n → (G.Adj x (f l) ↔ l = i)) (hi : i ≤ n) : 0 < i ∧ i < n := by
  constructor
  · by_contra! h
    have i0 : i = 0 := by omega
    let g (l : ℕ) : α := Nat.casesOn l x f
    have longer : n+2 ≤ G.path := by
      apply le_path_of_fun' G g
      · rintro (_ | l) hl
        · exact (contact 0 (by omega)).mpr i0.symm
        · exact step l (by omega)
      · rintro (_ | l) (_ | r) hr gap
        · omega
        · change ¬ G.Adj x (f r) ∧ x ≠ f r
          have rn : r ≤ n := by omega
          refine ⟨?_, outside r rn⟩
          intro e
          have eq := (contact r rn).mp e
          omega
        · omega
        · exact skip l r (by omega) (by omega)
    omega
  · by_contra! h
    have i_end : i = n := by omega
    let g (l : ℕ) : α := if l ≤ n then f l else x
    have same (l : ℕ) (hl : l ≤ n) : g l = f l := if_pos hl
    have last (l : ℕ) (hl : n < l) : g l = x := if_neg (not_le.mpr hl)
    have longer : n+2 ≤ G.path := by
      apply le_path_of_fun' G g
      · intro l hl
        by_cases e : l = n
        · subst l
          rw [same _ le_rfl, last _ (by omega)]
          exact ((contact n le_rfl).mpr i_end.symm).symm
        · rw [same _ (by omega), same _ (by omega)]
          exact step l (by omega)
      · intro l r hr gap
        by_cases e : r ≤ n
        · rw [same _ (by omega), same _ e]
          exact skip l r e gap
        · have ln : l ≤ n := by omega
          rw [same _ ln, last _ (by omega)]
          refine ⟨?_, (outside l ln).symm⟩
          intro edge
          have eq := (contact l ln).mp edge.symm
          omega
    omega

lemma skip_two_slots (G : SimpleGraph α) (f : ℕ → α) (n : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (cap : G.path ≤ n+1)
    (x y : α) (i j : ℕ) (outX : ∀ l, l ≤ n → x ≠ f l)
    (outY : ∀ l, l ≤ n → y ≠ f l)
    (oneX : ∀ l, l ≤ n → (G.Adj x (f l) ↔ l = i))
    (oneY : ∀ l, l ≤ n → (G.Adj y (f l) ↔ l = j))
    (hi : i ≤ n) (hj : j ≤ n) (xy : G.Adj x y) : i+2 ≠ j ∧ j+2 ≠ i := by
  have forward (a b : α) (s t : ℕ)
      (outA : ∀ l, l ≤ n → a ≠ f l) (outB : ∀ l, l ≤ n → b ≠ f l)
      (oneA : ∀ l, l ≤ n → (G.Adj a (f l) ↔ l = s))
      (oneB : ∀ l, l ≤ n → (G.Adj b (f l) ↔ l = t))
      (ht : t ≤ n) (ab : G.Adj a b) (eq : s+2 = t) : False := by
    subst t
    let g (l : ℕ) : α :=
      if l ≤ s then f l else if l = s+1 then a else if l = s+2 then b else f (l-1)
    have left (l : ℕ) (hl : l ≤ s) : g l = f l := if_pos hl
    have at_a : g (s+1) = a := by
      simp only [g, if_neg (show ¬ s+1 ≤ s by omega), if_true]
    have at_b : g (s+2) = b := by
      simp only [g, if_neg (show ¬ s+2 ≤ s by omega),
        if_neg (show s+2 ≠ s+1 by omega), if_true]
    have right (l : ℕ) (hl : s+3 ≤ l) : g l = f (l-1) := by
      simp only [g, if_neg (show ¬ l ≤ s by omega), if_neg (show l ≠ s+1 by omega),
        if_neg (show l ≠ s+2 by omega)]
    have miss_a (l : ℕ) (hl : l ≤ n) (ne : l ≠ s) : ¬ G.Adj a (f l) ∧ a ≠ f l :=
      ⟨fun h => ne ((oneA l hl).mp h), outA l hl⟩
    have miss_b (l : ℕ) (hl : l ≤ n) (ne : l ≠ s+2) : ¬ G.Adj b (f l) ∧ b ≠ f l :=
      ⟨fun h => ne ((oneB l hl).mp h), outB l hl⟩
    have reverse_miss {v w : α} (h : ¬ G.Adj v w ∧ v ≠ w) : ¬ G.Adj w v ∧ w ≠ v :=
      ⟨fun e => h.1 e.symm, h.2.symm⟩
    have longer : n+2 ≤ G.path := by
      apply le_path_of_fun' G g
      · intro l hl
        rcases lt_trichotomy l s with lt | equal | gt
        · rw [left _ (by omega), left _ (by omega)]
          exact step l (by omega)
        · subst l
          rw [left _ le_rfl, at_a]
          exact ((oneA s (by omega)).mpr rfl).symm
        · by_cases ea : l = s+1
          · rw [ea, at_a, at_b]
            exact ab
          · by_cases eb : l = s+2
            · rw [eb, at_b, right _ (by omega), show s+2+1-1 = s+2 by omega]
              exact (oneB (s+2) ht).mpr rfl
            · rw [right _ (by omega), right _ (by omega), show l+1-1 = l-1+1 by omega]
              exact step _ (by omega)
      · intro l r hr gap
        by_cases rleft : r ≤ s
        · rw [left _ (by omega), left _ rleft]
          exact skip l r (by omega) gap
        by_cases lright : s+3 ≤ l
        · rw [right _ lright, right _ (by omega)]
          exact skip (l-1) (r-1) (by omega) (by omega)
        by_cases lleft : l ≤ s
        · rw [left _ lleft]
          by_cases ea : r = s+1
          · rw [ea, at_a]
            exact reverse_miss (miss_a l (by omega) (by omega))
          · by_cases eb : r = s+2
            · rw [eb, at_b]
              exact reverse_miss (miss_b l (by omega) (by omega))
            · rw [right _ (by omega)]
              exact skip l (r-1) (by omega) (by omega)
        have lr : l = s+1 ∨ l = s+2 := by omega
        rw [right r (by omega)]
        rcases lr with eq | eq
        · rw [eq, at_a]
          exact miss_a (r-1) (by omega) (by omega)
        · rw [eq, at_b]
          exact miss_b (r-1) (by omega) (by omega)
    omega
  exact ⟨forward x y i j outX outY oneX oneY hj xy,
    forward y x j i outY outX oneY oneX hi xy.symm⟩

end

section
variable {α : Type} [DecidableEq α]

lemma covered_choices (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (f : ℕ → α) (n : ℕ) (x : α) (R T : Finset α) (B : Finset ℕ)
    (near : ∀ y ∈ T, G.Adj x y)
    (base : ∀ j ∈ B, j ≤ n ∧
      (x = f j ∨ f j ∈ T ∨ ∃ a ∈ T, G.Adj a (f j)))
    (has : ∀ a ∈ I x, a ∉ R → a ∉ T → ∃ j, j ≤ n ∧ G.Adj a (f j) ∧ x ≠ f j) :
    ∃ (L : Finset α) (V : Finset ℕ),
      L ⊆ I x ∧ (I x).card ≤ R.card + T.card + L.card ∧
      (∀ j ∈ V, j ≤ n ∧ G.dist x (f j) ≤ 2) ∧
      B.card + L.card ≤ V.card ∧
      (V.card ≤ B.card + L.card → ∀ j ∈ V, j ∉ B →
        ∃ a ∈ L, ∀ l, l ≤ n → ((G.Adj a (f l) ∧ x ≠ f l) ↔ l = j)) := by
  classical
  let K (b : α) := (I x).filter fun a => a = b ∨ G.Adj b a
  let L := I x \ (R ∪ T.biUnion K)
  have one (b : α) (hb : b ∈ T) : (K b).card ≤ 1 := by
    have h := Weight.localOne G I thin hi (near b hb).symm (T := K b)
      (fun a ha _ => (mem_filter.mp ha).2)
    rwa [inter_eq_right.mpr (show K b ⊆ I x from filter_subset _ _)] at h
  have small : (T.biUnion K).card ≤ T.card := calc
    _ ≤ ∑ b ∈ T, (K b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ T, 1 := sum_le_sum one
    _ = _ := by simp
  have sub : L ⊆ I x := sdiff_subset
  have fresh (a : α) (ha : a ∈ L) (b : α) (hb : b ∈ T) : a ≠ b ∧ ¬ G.Adj b a := by
    have nope : ¬ (a = b ∨ G.Adj b a) := fun h =>
      (mem_sdiff.mp ha).2 (mem_union_right _
        (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨sub ha,h⟩⟩))
    exact not_or.mp nope
  have size : (I x).card ≤ R.card + T.card + L.card := by
    have cov : I x ⊆ (R ∪ T.biUnion K) ∪ L := by
      intro a ha
      by_cases h : a ∈ R ∪ T.biUnion K
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_sdiff.mpr ⟨ha,h⟩)
    have h₁ := card_le_card cov
    have h₂ := card_union_le (R ∪ T.biUnion K) L
    have h₃ := card_union_le R (T.biUnion K)
    omega
  let J (a : α) := (range (n+1)).filter fun i => G.Adj a (f i) ∧ x ≠ f i
  have spec (a : α) (i : ℕ) : i ∈ J a ↔ i ≤ n ∧ G.Adj a (f i) ∧ x ≠ f i := by
    simp only [J,mem_filter,mem_range,Nat.lt_succ_iff]
  have non (a : α) (ha : a ∈ L) : 1 ≤ (J a).card := by
    obtain ⟨j,hj⟩ := has a (sub ha)
      (fun m => (mem_sdiff.mp ha).2 (mem_union_left _ m))
      (fun m => (fresh a ha a m).1 rfl)
    exact card_pos.mpr ⟨j,(spec a j).mpr hj⟩
  have pair : Set.PairwiseDisjoint (L : Set α) J := by
    intro a ha b hb ab
    apply Finset.disjoint_left.mpr
    intro j ja jb
    obtain ⟨_,ea,ne⟩ := (spec a j).mp ja
    have eb := ((spec b j).mp jb).2.1
    exact ab (thin ne (hi.1 x a (sub ha)) ea.symm (hi.1 x b (sub hb)) eb.symm)
  have dis : Disjoint B (L.biUnion J) := by
    apply Finset.disjoint_left.mpr
    intro j jb jl
    obtain ⟨a,ha,ja⟩ := mem_biUnion.mp jl
    obtain ⟨_,ea,ne⟩ := (spec a j).mp ja
    rcases (base j jb).2 with e|t|⟨b,bt,be⟩
    · exact ne e
    · exact (fresh a ha (f j) t).2 ea.symm
    · exact (fresh a ha b bt).1 (thin ne (hi.1 x a (sub ha)) ea.symm (near b bt) be.symm)
  let V := B ∪ L.biUnion J
  have tot : V.card = B.card + ∑ a ∈ L, (J a).card := by
    rw [show V = B ∪ L.biUnion J from rfl,card_union_of_disjoint dis,card_biUnion pair]
  have two (a : α) (j : ℕ) (e : G.Adj x a) (h : G.Adj a (f j)) : G.dist x (f j) ≤ 2 := by
    have d := hc.dist_triangle (u := x) (v := a) (w := f j)
    rwa [dist_eq_one_iff_adj.mpr e,dist_eq_one_iff_adj.mpr h] at d
  refine ⟨L,V,sub,size,?_,?_,?_⟩
  · intro j hj
    rcases mem_union.mp hj with b|l
    · obtain ⟨jn,h⟩ := base j b
      refine ⟨jn,?_⟩
      rcases h with h|h|⟨a,m,e⟩
      · rw [h,dist_self]
        omega
      · rw [dist_eq_one_iff_adj.mpr (near _ h)]
        omega
      exact two a j (near a m) e
    · obtain ⟨a,ha,ja⟩ := mem_biUnion.mp l
      obtain ⟨jn,e,_⟩ := (spec a j).mp ja
      exact ⟨jn,two a j (hi.1 x a (sub ha)) e⟩
  · have h := sum_le_sum non
    rw [sum_const,smul_eq_mul,mul_one] at h
    omega
  · intro tight j jv jb
    obtain ⟨a,ha,ja⟩ := mem_biUnion.mp ((mem_union.mp jv).resolve_left jb)
    have smallJ : (J a).card ≤ 1 := by
      by_contra! h
      have all : (∑ _b ∈ L, 1) < ∑ b ∈ L, (J b).card :=
        sum_lt_sum non ⟨a,ha,h⟩
      rw [sum_const,smul_eq_mul,mul_one] at all
      omega
    refine ⟨a,ha,?_⟩
    intro l hl
    exact ⟨fun h => card_le_one.mp smallJ l ((spec a l).mpr ⟨hl,h⟩) j ja,
      fun h => h.symm ▸ ((spec a j).mp ja).2⟩

end

section
variable {α : Type}

lemma seq_inj (G : SimpleGraph α) (f : ℕ → α) (n : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) :
    ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j := by
  have lt (i j : ℕ) (o : i < j) (hj : j ≤ n) : f i ≠ f j := by
    by_cases h : j = i+1
    · rw [h]
      exact (step _ (by omega)).ne
    exact (skip i j hj (by omega)).2
  intro i j hi hj eq
  by_contra ne
  exact (Nat.lt_or_gt_of_ne ne).elim (fun h => lt i j h hj eq) (fun h => lt j i h hi eq.symm)

end

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma all_slots (G : SimpleGraph α) (f : ℕ → α) (n : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (cap : G.path ≤ n+1) (long : 5 ≤ n)
    (dom : ∀ x, (∀ j, j ≤ n → x ≠ f j) → ∃ i, i ≤ n ∧ G.Adj x (f i)) :
    ∀ y, (∃ i, 0 < i ∧ i < n ∧ G.Adj y (f i)) ∨
      (G.Adj y (f 0) ∧ G.Adj y (f n)) := by
  intro y
  by_cases u : ∃ i, 0 < i ∧ i < n ∧ G.Adj y (f i)
  · exact Or.inl u
  apply Or.inr
  have out (j : ℕ) (jn : j ≤ n) : y ≠ f j := by
    intro eq
    apply u
    rw [eq]
    by_cases h : j+1 < n
    · exact ⟨j+1,by omega,h,step j (by omega)⟩
    have e := (step (j-1) (by omega)).symm
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at e
    exact ⟨j-1, by omega, by omega, e⟩
  obtain ⟨i,il,yi⟩ := dom y out
  have endpt (j : ℕ) (jl : j ≤ n) (e : G.Adj y (f j)) : j = 0 ∨ j = n := by
    by_contra h
    exact u ⟨j,by omega,by omega,e⟩
  by_contra no
  have unique (l : ℕ) (ln : l ≤ n) : G.Adj y (f l) ↔ l = i := by
    refine ⟨fun e => ?_,fun h => h.symm ▸ yi⟩
    rcases endpt i il yi with h|h <;> rcases endpt l ln e with g|g
    · omega
    · rw [h] at yi
      rw [g] at e
      exact (no ⟨yi,e⟩).elim
    · rw [h] at yi
      rw [g] at e
      exact (no ⟨e,yi⟩).elim
    · omega
  obtain ⟨a,b⟩ := inside_slot G f n step skip cap y i out unique il
  exact u ⟨i,a,b,yi⟩

lemma singleton_gap (G : SimpleGraph α) (f : ℕ → α) (n : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (cap : G.path ≤ n+1) (k r : ℕ) (hk : 4 ≤ k) (hr : 5 ≤ r)
    (num : n+1 = r+k) (x : α) (i : ℕ) (lo : 0 < i) (up : i < n)
    (out : ∀ j, j ≤ n → x ≠ f j) (one : ∀ j, j ≤ n → (G.Adj x (f j) ↔ j = i))
    (V : Finset ℕ)
    (spread : ∀ a b, a ≤ n → b ≤ n → a ∉ V → b ∉ V → b < a + (r-2))
    (extra : ∀ j ∈ V, j ∉ Icc (i-1) (i+1) →
      ∃ a, G.Adj x a ∧ ∀ l, l ≤ n → (G.Adj a (f l) ↔ l = j)) :
    False := by
  have avoid (j : ℕ) (jn : j ≤ n) (outside : j ∉ Icc (i-1) (i+1))
      (bad : j = 0 ∨ j = n ∨ i+2 = j ∨ j+2 = i) : j ∉ V := by
    intro jv
    obtain ⟨a,xa,slot⟩ := extra j jv outside
    have outA (l : ℕ) (ln : l ≤ n) : a ≠ f l := by
      intro eq
      have e := (slot j jn).mpr rfl
      have same := (one l ln).mp (eq ▸ xa)
      subst l
      rw [eq] at e
      rw [mem_Icc] at outside
      by_cases h : j < i
      · exact (skip j i (by omega) (by omega)).1 e.symm
      · exact (skip i j jn (by omega)).1 e
    obtain ⟨a₁,a₂⟩ := inside_slot G f n step skip cap a j outA slot jn
    obtain ⟨b₁,b₂⟩ := skip_two_slots G f n step skip cap x a i j out outA one slot
      (by omega) jn xa
    omega
  have sep (a b : ℕ) (le : a ≤ n) (hi : b ≤ n) (av : a ∉ V) (bv : b ∉ V)
      (wide : a + (r-2) ≤ b) : False := not_lt_of_ge wide (spread a b le hi av bv)
  by_cases h : i = 1
  · refine sep 3 n (by omega) le_rfl ?_ ?_ (by omega)
    · refine avoid 3 (by omega) ?_ (by omega)
      rw [mem_Icc]; omega
    · refine avoid n le_rfl ?_ (by omega)
      rw [mem_Icc]; omega
  have zero := avoid 0 (by omega) (by rw [mem_Icc];omega) (Or.inl rfl)
  by_cases g : i+1 = n
  · refine sep 0 (n-3) (by omega) (by omega) zero ?_ (by omega)
    refine avoid (n-3) (by omega) ?_ (by omega)
    rw [mem_Icc];omega
  refine sep 0 n (by omega) le_rfl zero ?_ (by omega)
  refine avoid n le_rfl ?_ (by omega)
  rw [mem_Icc];omega

end

section
variable {α : Type} [DecidableEq α]

lemma path_block (G : SimpleGraph α) (f : ℕ → α) (n : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (long : 5 ≤ n) (i : ℕ) (ip : i ≤ n) :
    ∃ (T : Finset α) (B : Finset ℕ), T.card + 2 ≤ B.card ∧
      (∀ y ∈ T, G.Adj (f i) y) ∧
      (∀ j ∈ B, j ≤ n ∧ (f i = f j ∨ f j ∈ T ∨ ∃ a ∈ T, G.Adj a (f j))) ∧
      (∀ j, j ≤ n → G.Adj (f i) (f j) → f j ∈ T) := by
  classical
  let J := (range (n+1)).filter (fun j => j+1 = i ∨ i+1 = j)
  let T := J.image f
  let B := Icc (i-2) (min n (i+2))
  have j_mem (j : ℕ) : j ∈ J ↔ j ≤ n ∧ (j+1 = i ∨ i+1 = j) := by
    simp only [J, mem_filter, mem_range, Nat.lt_succ_iff]
  have neighbor (j : ℕ) (jn : j ≤ n) (side : j+1 = i ∨ i+1 = j) : f j ∈ T :=
    mem_image.mpr ⟨j, (j_mem j).mpr ⟨jn, side⟩, rfl⟩
  have adj_slot (j : ℕ) (jn : j ≤ n) (side : j+1 = i ∨ i+1 = j) : G.Adj (f i) (f j) := by
    rcases side with eq | eq
    · have e := step j (by omega)
      rw [eq] at e
      exact e.symm
    · rw [← eq]
      exact step i (by omega)
  have t_size : T.card ≤ J.card := card_image_le
  have b_card : B.card = min n (i+2)+1-(i-2) := Nat.card_Icc _ _
  have enough : T.card + 2 ≤ B.card := by
    by_cases first : i = 0
    · have j_sub : J ⊆ {i+1} := by
        intro j hj
        have h := (j_mem j).mp hj
        exact mem_singleton.mpr (by omega)
      have j_bound : J.card ≤ 1 := by simpa only [card_singleton] using card_le_card j_sub
      rw [first, min_eq_right (by omega : 0+2 ≤ n)] at b_card
      omega
    · by_cases last : i = n
      · have j_sub : J ⊆ {i-1} := by
          intro j hj
          have h := (j_mem j).mp hj
          exact mem_singleton.mpr (by omega)
        have j_bound : J.card ≤ 1 := by simpa only [card_singleton] using card_le_card j_sub
        rw [last, min_eq_left (by omega : n ≤ n+2)] at b_card
        omega
      · have j_sub : J ⊆ ({i-1, i+1} : Finset ℕ) := by
          intro j hj
          have h := (j_mem j).mp hj
          simp only [mem_insert, mem_singleton]
          omega
        have j_bound : J.card ≤ 2 :=
          (card_le_card j_sub).trans (by
            simpa only [card_singleton] using (card_insert_le (i-1) ({i+1} : Finset ℕ)))
        by_cases h : i+2 ≤ n
        · rw [min_eq_right h] at b_card
          omega
        · rw [min_eq_left (by omega : n ≤ i+2)] at b_card
          omega
  refine ⟨T, B, enough, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact adj_slot j ((j_mem j).mp hj).1 ((j_mem j).mp hj).2
  · intro j hj
    obtain ⟨lo, up⟩ := mem_Icc.mp hj
    have jn := up.trans (min_le_left n (i+2))
    have ji := up.trans (min_le_right n (i+2))
    refine ⟨jn, ?_⟩
    have positions : j+2 = i ∨ j+1 = i ∨ j = i ∨ i+1 = j ∨ i+2 = j := by omega
    rcases positions with h | h | h | h | h
    · exact Or.inr (Or.inr ⟨f (j+1), neighbor (j+1) (by omega) (Or.inl h),
        (step j (by omega)).symm⟩)
    · exact Or.inr (Or.inl (neighbor j jn (Or.inl h)))
    · exact Or.inl (congrArg f h.symm)
    · exact Or.inr (Or.inl (neighbor j jn (Or.inr h)))
    · exact Or.inr (Or.inr ⟨f (i+1), neighbor (i+1) (by omega) (Or.inr rfl), by
        rw [← h]
        exact step (i+1) (by omega)⟩)
  · intro j jn edge
    apply neighbor j jn
    by_contra! h
    rcases Nat.lt_trichotomy j i with less | eq | greater
    · exact (skip j i ip (by omega)).1 edge.symm
    · exact edge.ne (congrArg f eq.symm)
    · exact (skip i j jn (by omega)).1 edge

end

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma exterior_score (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (f : ℕ → α) (n k r : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (cap : G.path ≤ n+1)
    (hk : 4 ≤ k) (hr : 5 ≤ r) (rad : G.radius.toNat = r)
    (num : n+1 = r+k) (bal : 2*r ≤ n+2)
    (all : ∀ y, (∃ i, 0 < i ∧ i < n ∧ G.Adj y (f i)) ∨
      (G.Adj y (f 0) ∧ G.Adj y (f n)))
    (x : α) (out : ∀ j, j ≤ n → x ≠ f j) :
    (I x).card ≤ k ∧ ((∃ i, i ≤ n ∧ ∀ j, j ≤ n → (G.Adj x (f j) ↔ j = i)) →
      (I x).card < k) := by
  classical
  have pick (a : α) : ∃ j, j ≤ n ∧ G.Adj a (f j) ∧ x ≠ f j := by
    rcases all a with ⟨i,_,il,e⟩|⟨e,_⟩
    · exact ⟨i,il.le,e,out i il.le⟩
    exact ⟨0,Nat.zero_le _,e,out 0 (Nat.zero_le _)⟩
  rcases all x with ⟨i,lo,up,e⟩ | ⟨e₀,en⟩
  · let T := ({f i} : Finset α)
    let B := Icc (i-1) (i+1)
    have near : ∀ a ∈ T, G.Adj x a := by simpa [T] using e
    have base (j : ℕ) (jb : j ∈ B) : j ≤ n ∧
        (x = f j ∨ f j ∈ T ∨ ∃ a ∈ T, G.Adj a (f j)) := by
      obtain ⟨jl,ju⟩ := mem_Icc.mp jb
      refine ⟨by omega,Or.inr ?_⟩
      rcases lt_trichotomy j i with h|h|h
      · have p := (step j (by omega)).symm
        rw [show j+1=i by omega] at p
        exact Or.inr ⟨f i,mem_singleton_self _,p⟩
      · subst j
        exact Or.inl (mem_singleton_self _)
      · rw [show j=i+1 by omega]
        exact Or.inr ⟨f i,mem_singleton_self _,step i up⟩
    obtain ⟨L,V,li,size,vis,count,eq⟩ :=
      covered_choices G hc thin I hi f n x ∅ T B near base (fun a _ _ _ => pick a)
    have bound := coverage G hc f n k r step hk hr rad num bal all x V vis
    have ts : T.card = 1 := card_singleton _
    have bs : B.card = 3 := by unfold B; rw [Nat.card_Icc]; omega
    rw [card_empty] at size
    refine ⟨by omega,?_⟩
    rintro ⟨u,_,single⟩
    have same := (single i up.le).mp e
    subst u
    by_contra! big
    apply singleton_gap G f n step skip cap k r hk hr num x i lo up out single V
      (bound.2 (by omega))
    intro j jv jb
    obtain ⟨a,ha,label⟩ := eq (by omega) j jv jb
    refine ⟨a,hi.1 x a (li ha),?_⟩
    intro l hl
    exact ⟨fun e => (label l hl).mp ⟨e,out l hl⟩, fun e => ((label l hl).mpr e).1⟩
  · let T := ({f 0,f n} : Finset α)
    let B := Icc 0 1 ∪ Icc (n-1) n
    have near : ∀ a ∈ T, G.Adj x a := by simp [T,e₀,en]
    have base (j : ℕ) (jb : j ∈ B) : j ≤ n ∧
        (x = f j ∨ f j ∈ T ∨ ∃ a ∈ T, G.Adj a (f j)) := by
      rcases mem_union.mp jb with l|h
      · obtain ⟨_,u⟩ := mem_Icc.mp l
        by_cases z : j = 0
        · subst j
          exact ⟨by omega,Or.inr (Or.inl (mem_insert_self _ _))⟩
        rw [show j=1 by omega]
        exact ⟨by omega,Or.inr (Or.inr ⟨f 0,mem_insert_self _ _,step 0 (by omega)⟩)⟩
      · obtain ⟨u,v⟩ := mem_Icc.mp h
        have last : f n ∈ T := mem_insert_of_mem (mem_singleton_self _)
        by_cases z : j = n
        · subst j
          exact ⟨le_rfl,Or.inr (Or.inl last)⟩
        have p := (step j (by omega)).symm
        rw [show j+1=n by omega] at p
        exact ⟨v,Or.inr (Or.inr ⟨f n,last,p⟩)⟩
    obtain ⟨L,V,_,size,vis,count,_⟩ :=
      covered_choices G hc thin I hi f n x ∅ T B near base (fun a _ _ _ => pick a)
    have bound := (coverage G hc f n k r step hk hr rad num bal all x V vis).1
    have ts : T.card ≤ 2 := by simpa using card_insert_le (f 0) ({f n} : Finset α)
    have bs : B.card = 4 := by
      have dis : Disjoint (Icc 0 1) (Icc (n-1) n) := Finset.disjoint_left.mpr (by
        intro j jl ju
        have := (mem_Icc.mp jl).2
        have := (mem_Icc.mp ju).1
        omega)
      unfold B
      rw [card_union_of_disjoint dis,Nat.card_Icc,Nat.card_Icc]
      omega
    rw [card_empty] at size
    refine ⟨by omega,?_⟩
    rintro ⟨i,_,one⟩
    have z := (one 0 (by omega)).mp e₀
    have u := (one n le_rfl).mp en
    omega

lemma dominating_mean (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (f : ℕ → α) (n k r : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (cap : G.path ≤ n+1)
    (hk : 4 ≤ k) (hr : 5 ≤ r) (rad : G.radius.toNat = r)
    (num : n+1 = r+k) (bal : 2*r ≤ n+2)
    (dom : ∀ x, (∀ j, j ≤ n → x ≠ f j) → ∃ i, i ≤ n ∧ G.Adj x (f i)) :
    (∑ v, (I v).card) ≤ k * Fintype.card α := by
  classical
  have all := all_slots G f n step skip cap (by omega) dom
  let bills (v : α) := (I v).filter fun a =>
    (∀ j, j ≤ n → a ≠ f j) ∧ ∀ j, j ≤ n → G.Adj a (f j) → v = f j
  let Z := univ.biUnion bills
  have sep : (↑(univ : Finset α) : Set α).PairwiseDisjoint bills := by
    intro v _ w _ ne
    apply Finset.disjoint_left.mpr
    intro a av aw
    obtain ⟨-,out,h⟩ := mem_filter.mp av
    obtain ⟨j,up,e⟩ := dom a out
    exact ne ((h j up e).trans ((mem_filter.mp aw).2.2 j up e).symm)
  have charge (x : α) (_ : x ∈ (univ : Finset α)) :
      (I x).card + (if x ∈ Z then 1 else 0) ≤ k + (bills x).card := by
    by_cases out : ∀ j, j ≤ n → x ≠ f j
    · have pair := exterior_score G hc thin I hi f n k r step skip cap hk hr rad num bal all x out
      split
      next xz =>
        obtain ⟨v,_,m⟩ := mem_biUnion.mp xz
        obtain ⟨i,ip,e⟩ := dom x out
        have only := (mem_filter.mp m).2.2
        have sm := pair.2 ⟨i,ip,by
          intro j jp
          refine ⟨fun t => seq_inj G f n step skip j i jp ip
            ((only j jp t).symm.trans (only i ip e)),?_⟩
          rintro rfl
          exact e⟩
        omega
      next => omega
    · push Not at out
      obtain ⟨i,ip,rfl⟩ := out
      have free : f i ∉ Z := by
        intro m
        obtain ⟨v,_,b⟩ := mem_biUnion.mp m
        exact (mem_filter.mp b).2.1 i ip rfl
      rw [if_neg free,add_zero]
      obtain ⟨T,B,bs,near,base,contacts⟩ := path_block G f n step skip (by omega) i ip
      have pick (a : α) (ha : a ∈ I (f i)) (no : a ∉ bills (f i)) (at' : a ∉ T) :
          ∃ j, j ≤ n ∧ G.Adj a (f j) ∧ f i ≠ f j := by
        by_contra lack
        apply no
        refine mem_filter.mpr ⟨ha,?_,?_⟩
        · intro j jp eq
          subst a
          exact at' (contacts j jp (hi.1 (f i) (f j) ha))
        · intro j jp e
          exact Classical.byContradiction fun ne => lack ⟨j,jp,e,ne⟩
      obtain ⟨L,V,_,size,vis,count,_⟩ :=
        covered_choices G hc thin I hi f n (f i) (bills (f i)) T B near base pick
      have bound := (coverage G hc f n k r step hk hr rad num bal all (f i) V vis).1
      omega
  have total := sum_le_sum charge
  rw [sum_add_distrib,sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,← card_biUnion sep,card_univ,mul_comm] at total
  exact Nat.le_of_add_le_add_right total

lemma has_remote_vertex (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (f : ℕ → α) (n k r : ℕ)
    (step : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (cap : G.path ≤ n+1)
    (hk : 4 ≤ k) (hr : 5 ≤ r) (rad : G.radius.toNat = r)
    (num : n+1 = r+k) (bal : 2*r ≤ n+2)
    (total : k * Fintype.card α < ∑ v, indepNeighborsCard G v) :
    ∃ x, ∀ j, j ≤ n → x ≠ f j ∧ ¬ G.Adj x (f j) := by
  classical
  by_contra no
  have dom (x : α) (out : ∀ j, j ≤ n → x ≠ f j) : ∃ i, i ≤ n ∧ G.Adj x (f i) := by
    by_contra none
    exact no ⟨x,fun j hj => ⟨out j hj,fun e => none ⟨j,hj,e⟩⟩⟩
  obtain ⟨J,hJ⟩ := Classical.axiomOfChoice
    (OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.exists_indepNeighbors G)
  have bound := dominating_mean G hc thin J ⟨fun v => (hJ v).1,fun v => (hJ v).2.1⟩ f n k r
    step skip cap hk hr rad num bal dom
  have sz (v : α) := (hJ v).2.2
  simp only [sz] at bound
  exact Nat.not_lt.mpr bound total

end

end PathCover

namespace DensePath

open CoreSeparation

-- A neighborhood consists of a matching and isolated vertices. A second maximum choice reverses
-- the matched pairs.

section
variable {α : Type} [DecidableEq α]

lemma adjacent_in_choice (G : SimpleGraph α) (v a : α) (A U : Finset α)
    (good : ∀ b ∈ U, G.Adj v b) (ind : G.IsIndepSet (U : Set α)) (sub : U ⊆ A)
    (mx : ∀ T : Finset α, T ⊆ A → (∀ b ∈ T, G.Adj v b) → G.IsIndepSet (T : Set α) →
      T.card ≤ U.card)
    (ma : a ∈ A) (edge : G.Adj v a) (miss : a ∉ U) : ∃ b ∈ U, G.Adj a b := by
  classical
  by_contra no
  have pair : G.IsIndepSet (↑(insert a U) : Set α) := by
    intro x hx y hy ne e
    rcases mem_insert.mp hx with rfl|xu <;> rcases mem_insert.mp hy with eq|yu
    · exact ne eq.symm
    · exact no ⟨y,yu,e⟩
    · subst y
      exact no ⟨x,xu,e.symm⟩
    · exact ind xu yu ne e
  have := mx (insert a U) (insert_subset ma sub)
    (by
      intro x hx
      rcases mem_insert.mp hx with rfl|m
      · exact edge
      exact good x m) pair
  rw [card_insert_of_notMem miss] at this
  omega

lemma pair_choice (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (v : α) (A U : Finset α) (good : ∀ b ∈ U, G.Adj v b)
    (ind : G.IsIndepSet (U : Set α)) (sub : U ⊆ A)
    (mx : ∀ T : Finset α, T ⊆ A → (∀ b ∈ T, G.Adj v b) → G.IsIndepSet (T : Set α) →
      T.card ≤ U.card) :
    ∃ V : Finset α, (∀ b ∈ V, G.Adj v b) ∧ G.IsIndepSet (V : Set α) ∧ V ⊆ A ∧
      V.card = U.card ∧ ∀ a ∈ A, G.Adj v a →
        ((a ∈ U ∧ a ∈ V) ↔ ¬ ∃ z ∈ A, G.Adj v z ∧ G.Adj a z) ∧ (a ∈ U ∨ a ∈ V) := by
  classical
  let alone (a : α) := ¬ ∃ z ∈ A, G.Adj v z ∧ G.Adj a z
  let V := A.filter fun b => G.Adj v b ∧ (b ∉ U ∨ alone b)
  have vs : V ⊆ A := filter_subset _ _
  have vg (b : α) (m : b ∈ V) : G.Adj v b := (mem_filter.mp m).2.1
  have vi : G.IsIndepSet (V : Set α) := by
    intro a ha b hb _ e
    have miss := ((mem_filter.mp ha).2.2).resolve_right
      (fun no => no ⟨b,vs hb,vg b hb,e⟩)
    obtain ⟨c,hc,ac⟩ := adjacent_in_choice G v a A U good ind sub mx (vs ha) (vg a ha) miss
    have eq := thin (vg a ha).ne (good c hc) ac (vg b hb) e
    subst c
    have al := ((mem_filter.mp hb).2.2).resolve_left (fun n => n hc)
    exact al ⟨a,vs ha,vg a ha,e.symm⟩
  have bound : U.card ≤ V.card := by
    let K (b : α) := U.filter fun a => a = b ∨ G.Adj b a
    have one (b : α) (mb : b ∈ V) : (K b).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha c hc
      obtain ⟨au,p⟩ := mem_filter.mp ha
      obtain ⟨cu,q⟩ := mem_filter.mp hc
      by_contra ne
      rcases p with rfl|ba <;> rcases q with eq|bc
      · exact ne eq.symm
      · exact ind au cu ne bc
      · subst c
        exact ind au cu ne ba.symm
      · exact ne (thin (vg b mb).ne (good a au) ba (good c cu) bc)
    have cover : U ⊆ V.biUnion K := by
      intro a au
      by_cases h : alone a
      · exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨sub au,good a au,Or.inr h⟩,
          mem_filter.mpr ⟨au,Or.inl rfl⟩⟩
      unfold alone at h
      obtain ⟨b,mb,vb,ab⟩ := not_not.mp h
      have miss : b ∉ U := fun m => ind au m ab.ne ab
      exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mb,vb,Or.inl miss⟩,
        mem_filter.mpr ⟨au,Or.inr ab.symm⟩⟩
    calc
      _ ≤ (V.biUnion K).card := card_le_card cover
      _ ≤ ∑ b ∈ V, (K b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ V, 1 := sum_le_sum one
      _ = _ := by simp
  refine ⟨V,vg,vi,vs,le_antisymm (mx V vs vg vi) bound,?_⟩
  intro a ma va
  have am (h : alone a) : a ∈ U := by
    by_contra miss
    obtain ⟨b,bm,ab⟩ := adjacent_in_choice G v a A U good ind sub mx ma va miss
    exact h ⟨b,sub bm,good b bm,ab⟩
  refine ⟨⟨fun p => ((mem_filter.mp p.2).2.2).resolve_left (fun n => n p.1),
    fun h => ⟨am h,mem_filter.mpr ⟨ma,va,Or.inr h⟩⟩⟩,?_⟩
  exact or_iff_not_imp_left.mpr fun n => mem_filter.mpr ⟨ma,va,Or.inl n⟩

end

-- Averaging the choices gives symmetric weights. A fresh independent choice dominates any row
-- restricted to a subset.

section
variable {α : Type} [DecidableEq α]

lemma two_choices (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (A : Finset α)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (sub : ∀ v, I v ⊆ A)
    (mx : ∀ v ∈ A, ∀ T : Finset α, T ⊆ A → (∀ b ∈ T, G.Adj v b) → G.IsIndepSet (T : Set α) →
      T.card ≤ (I v).card) :
    ∃ (w : α → α → ℝ), (∀ v a, 0 ≤ w v a ∧ w v a ≤ 1) ∧ (∀ v a, w v a = w a v) ∧
      (∀ v a, ¬ G.Adj v a → w v a = 0) ∧
      (∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1 : ℝ) ≤ 2 * w v a) ∧
      (∀ v ∈ A, ∑ a ∈ A, w v a = ((I v).card : ℝ)) ∧
      (∀ T : Finset α, ∃ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) ∧
        ∀ v ∈ A, ∑ a ∈ T, w v a ≤ ((J v ∩ T).card : ℝ)) := by
  classical
  have pick (v : α) : ∃ V : Finset α, (∀ b ∈ V, G.Adj v b) ∧ G.IsIndepSet (V : Set α) ∧
      V ⊆ A ∧ (v ∈ A → V.card = (I v).card ∧ ∀ a ∈ A, G.Adj v a →
        ((a ∈ I v ∧ a ∈ V) ↔ ¬ ∃ z ∈ A, G.Adj v z ∧ G.Adj a z) ∧ (a ∈ I v ∨ a ∈ V)) := by
    by_cases va : v ∈ A
    · obtain ⟨V,g,j,s,p⟩ := pair_choice G thin v A (I v) (hi.1 _) (hi.2 _) (sub v) (mx v va)
      exact ⟨V,g,j,s,fun _ => p⟩
    exact ⟨I v,hi.1 _,hi.2 _,sub v,fun m => (va m).elim⟩
  obtain ⟨K,hK⟩ := Classical.axiomOfChoice pick
  let w (v a : α) : ℝ := if v ∈ A then
    ((if a ∈ I v then 1 else 0) + (if a ∈ K v then 1 else 0))/2 else 0
  have zero (v a : α) (no : ¬ G.Adj v a) : w v a = 0 := by
    have m : a ∉ I v := fun h => no (hi.1 _ _ h)
    have n : a ∉ K v := fun h => no ((hK v).1 _ h)
    simp [w,m,n]
  have miss (v a : α) (no : a ∉ A) : w v a = 0 := by
    have m : a ∉ I v := fun h => no (sub _ h)
    have n : a ∉ K v := fun h => no ((hK v).2.2.1 h)
    simp [w,m,n]
  have value (v a : α) (mv : v ∈ A) (ma : a ∈ A) (e : G.Adj v a) :
      w v a = if ∃ z ∈ A, G.Adj v z ∧ G.Adj a z then 1/2 else 1 := by
    obtain ⟨both,one⟩ := ((hK v).2.2.2 mv).2 a ma e
    unfold w
    rw [if_pos mv]
    by_cases tri : ∃ z ∈ A, G.Adj v z ∧ G.Adj a z
    · rw [if_pos tri]
      rcases one with l|r
      · have m : a ∉ K v := fun h => both.mp ⟨l,h⟩ tri
        simp [l,m]
      · have m : a ∉ I v := fun h => both.mp ⟨h,r⟩ tri
        simp [r,m]
    · rw [if_neg tri]
      obtain ⟨l,r⟩ := both.mpr tri
      norm_num [l,r]
  have sum_w (v : α) (mv : v ∈ A) (T : Finset α) :
      ∑ a ∈ T, w v a = (((I v ∩ T).card : ℝ) + ((K v ∩ T).card : ℝ))/2 := by
    have cnt (S : Finset α) : (∑ a ∈ T, if a ∈ S then (1 : ℝ) else 0) =
        ((S ∩ T).card : ℝ) := by
      rw [← sum_filter,filter_mem_eq_inter,inter_comm]
      simp
    simp only [w,if_pos mv,div_eq_mul_inv,← sum_mul,sum_add_distrib,cnt]
  refine ⟨w,?_,?_,zero,?_,?_,?_⟩
  · intro v a
    unfold w
    split_ifs <;> norm_num
  · intro v a
    by_cases mv : v ∈ A
    · by_cases ma : a ∈ A
      · by_cases e : G.Adj v a
        · rw [value v a mv ma e, value a v ma mv e.symm]
          have p : (∃ z ∈ A, G.Adj v z ∧ G.Adj a z) ↔ ∃ z ∈ A, G.Adj a z ∧ G.Adj v z := by
            simp only [and_comm]
          simp only [p]
        rw [zero v a e,zero a v (fun h => e h.symm)]
      rw [miss v a ma]
      simp [w,ma]
    rw [miss a v mv]
    simp [w,mv]
  · intro v mv a ma e
    rw [value v a mv ma e]
    split <;> norm_num
  · intro v mv
    rw [sum_w v mv,inter_eq_left.mpr (sub v),inter_eq_left.mpr (hK v).2.2.1,
      ((hK v).2.2.2 mv).1]
    ring
  · intro T
    let J (v : α) := if (I v ∩ T).card ≤ (K v ∩ T).card then K v else I v
    refine ⟨J,⟨?_,?_⟩,?_⟩
    · intro v
      unfold J
      split
      · exact (hK v).1
      · exact hi.1 v
    · intro v
      unfold J
      split
      · exact (hK v).2.1
      · exact hi.2 v
    intro v mv
    rw [sum_w v mv]
    unfold J
    split
    next h =>
      have c : ((I v ∩ T).card : ℝ) ≤ (K v ∩ T).card := by exact_mod_cast h
      linarith only [c]
    next h =>
      have c : ((K v ∩ T).card : ℝ) ≤ (I v ∩ T).card := by exact_mod_cast le_of_not_ge h
      linarith only [c]

end

-- Choose a connected component preserving an additive lower bound.

section
variable {α : Type} [DecidableEq α]

lemma component_rich (G : SimpleGraph α)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (T : Finset α) (tn : T.Nonempty) (f : α → ℝ) (dense : 0 ≤ ∑ a ∈ T, f a) :
    ∃ V, C T V ∧ 0 ≤ ∑ a ∈ V, f a := by
  classical
  let F := T.powerset.filter fun V => V.Nonempty ∧ (0 ≤ ∑ a ∈ V, f a) ∧
    ∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V
  have first : T ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),tn,dense,fun _ _ _ hw _ => hw⟩
  obtain ⟨V,vm,mi⟩ := F.exists_min_image Finset.card ⟨T,first⟩
  obtain ⟨p,vn,weight,closed⟩ := mem_filter.mp vm
  have vt := mem_powerset.mp p
  refine ⟨V,(cmp T V).mpr ⟨vt,vn,closed,?_⟩,weight⟩
  intro B bv bn edges
  by_contra no
  have negative (R : Finset α) (rv : R ⊂ V) (rn : R.Nonempty)
      (cl : ∀ v ∈ R, ∀ w ∈ V, G.Adj v w → w ∈ R) : (∑ a ∈ R, f a) < 0 := by
    by_contra! bad
    have ok : R ∈ F := mem_filter.mpr
      ⟨mem_powerset.mpr (rv.1.trans vt),rn,bad,fun v hv w hw adj =>
        cl v hv w (closed v (rv.1 hv) w hw adj) adj⟩
    exact (not_lt_of_ge (mi R ok)) (card_lt_card rv)
  have h := negative B ⟨bv,no⟩ bn edges
  have q := negative (V \ B) (by
    refine ⟨sdiff_subset,?_⟩
    obtain ⟨b,bm⟩ := bn
    exact fun z => (mem_sdiff.mp (z (bv bm))).2 bm) (sdiff_nonempty.mpr no) (by
      intro v vm w wm e
      exact mem_sdiff.mpr ⟨wm,fun mb => (mem_sdiff.mp vm).2
        (edges w mb v (mem_sdiff.mp vm).1 e.symm)⟩)
  linarith only [h,q,weight,sum_sdiff bv (f := f)]

lemma component_sum (G : SimpleGraph α)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (T Z : Finset α) (zt : Z ⊆ T) (cl : ∀ v ∈ Z, ∀ a ∈ T, G.Adj v a → a ∈ Z)
    (f : α → ℝ) (valid : ∀ V, C T V → V ⊆ Z → 0 ≤ ∑ a ∈ V, f a) :
    0 ≤ ∑ a ∈ Z, f a := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    rcases Z.eq_empty_or_nonempty with rfl|zn
    · simp
    obtain ⟨V,cV,_⟩ := component_rich G C cmp Z zn (fun _ => 0) (by simp)
    obtain ⟨vz,vn,clV,conn⟩ := (cmp Z V).mp cV
    have full : C T V := (cmp T V).mpr
      ⟨vz.trans zt,vn,fun v hv w hw e => clV v hv w (cl v (vz hv) w hw e) e,conn⟩
    have small : Z \ V ⊂ Z := by
      obtain ⟨b,bm⟩ := vn
      exact ⟨sdiff_subset,fun z => (mem_sdiff.mp (z (vz bm))).2 bm⟩
    have lo := ih (Z \ V) small (small.1.trans zt) (by
      intro v hv w hw e
      exact mem_sdiff.mpr ⟨cl v (small.1 hv) w hw e,
        fun wb => (mem_sdiff.mp hv).2 (clV w wb v (small.1 hv) e.symm)⟩)
      (fun B cb bz => valid B cb (bz.trans small.1))
    rw [← sum_sdiff vz (f := f)]
    exact add_nonneg lo (valid V full vz)

lemma active_rows (G : SimpleGraph α) [DecidableRel G.Adj]
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ) (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (T B V : Finset α) (sub : B ⊆ T) (cv : C (T \ B) V) :
    ∀ v ∈ V, (∑ a ∈ T, w v a) = ∑ a ∈ V ∪ L B V, w v a := by
  intro v hv
  obtain ⟨s,_,cl,_⟩ := (cmp _ _).mp cv
  have sub' : V ∪ L B V ⊆ T := union_subset (s.trans sdiff_subset)
    (fun z hz => sub ((live B V z).mp hz).1)
  symm
  apply sum_subset sub'
  intro a at' no
  apply wn
  intro e
  apply no
  by_cases h : a ∈ B
  · apply mem_union_right
    apply (live B V a).mpr
    rw [grp]
    exact ⟨h,v,mem_filter.mpr ⟨hv,e.symm⟩⟩
  exact mem_union_left _ (cl v hv a (mem_sdiff.mpr ⟨at',h⟩) e)

end

section
variable {α : Type}

lemma degree_majorant (G : SimpleGraph α) [DecidableRel G.Adj]
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (v : α) (T : Finset α) : (∑ a ∈ T, w v a) ≤ ((T.filter (G.Adj v)).card : ℝ) := by
  have eq : (∑ a ∈ T, w v a) = ∑ a ∈ T.filter (G.Adj v), w v a := by
    symm
    exact sum_subset (filter_subset _ _) fun a at' n =>
      wn v a (fun e => n (mem_filter.mpr ⟨at',e⟩))
  rw [eq]
  exact le_trans (sum_le_sum (fun a (_ : a ∈ T.filter (G.Adj v)) => (wb v a).2))
    (by simp)

variable [DecidableEq α]

lemma star_mass (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (A : Finset α) (x : α) (B : Finset α)
    (star : ∀ v, v ∈ B ↔ v ∈ A ∧ (v = x ∨ G.Adj x v)) :
    (∑ v ∈ B, ∑ a ∈ A, w v a) ≤ (A.card : ℝ) + 2 * B.card := by
  classical
  have ba : B ⊆ A := fun v hv => ((star v).mp hv).1
  have bound (v : α) (m : v ∈ A) :
      (∑ a ∈ B, w v a) ≤ 1 + (if v ∈ B then (1:ℝ) else 0) +
        (if v = x then (B.card : ℝ) else 0) := by
    apply (degree_majorant G w wb wn v B).trans
    by_cases h : v = x
    · rw [if_pos h]
      have p : ((B.filter (G.Adj v)).card : ℝ) ≤ B.card := by
        exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      split <;> linarith
    rw [if_neg h,add_zero]
    let E := B.filter (G.Adj v)
    have one : (E.erase x).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨na,ma⟩ := mem_erase.mp ha
      obtain ⟨nb,mb⟩ := mem_erase.mp hb
      obtain ⟨ab,va⟩ := mem_filter.mp ma
      obtain ⟨bb,vb⟩ := mem_filter.mp mb
      exact thin h va (((star a).mp ab).2.resolve_left na)
        vb (((star b).mp bb).2.resolve_left nb)
    change (E.card : ℝ) ≤ _
    by_cases vm : v ∈ B
    · rw [if_pos vm]
      have sub : E ⊆ insert x (E.erase x) := fun a ha => mem_insert.mpr
        (or_iff_not_imp_left.mpr fun n => mem_erase.mpr ⟨n,ha⟩)
      have n : E.card ≤ 1+1 := (card_le_card sub).trans
        ((card_insert_le _ _).trans (Nat.add_le_add_right one 1))
      exact_mod_cast n
    rw [if_neg vm,add_zero]
    have no : x ∉ E := fun hx => vm ((star v).mpr ⟨m,Or.inr (mem_filter.mp hx).2.symm⟩)
    rw [erase_eq_of_notMem no] at one
    exact_mod_cast one
  rw [sum_comm]
  have sw : (∑ v ∈ A, ∑ a ∈ B, w a v) = ∑ v ∈ A, ∑ a ∈ B, w v a :=
    sum_congr rfl fun v _ => sum_congr rfl fun a _ => ws _ _
  rw [sw]
  have sub := sum_le_sum bound
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr ba] at sub
  by_cases m : x ∈ A
  · simp [m] at sub
    linarith
  · simp [m] at sub
    linarith [show (0:ℝ) ≤ B.card by positivity]

end

-- Counting ordered pairs of neighbors uses the absence of a second common
-- neighbor.

section
variable {α : Type}

lemma real_card_filter {β : Type} (S : Finset β) (p : β → Prop) [DecidablePred p] :
    ((S.filter p).card : ℝ) = ∑ v ∈ S, if p v then (1:ℝ) else 0 := by
  rw [card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro v _
  by_cases hv : p v <;> simp [hv]

lemma edges_flip (G : SimpleGraph α) [DecidableRel G.Adj] (U T : Finset α) :
    (∑ v ∈ U, ((T.filter (G.Adj v)).card : ℝ)) =
      ∑ v ∈ T, ((U.filter (G.Adj v)).card : ℝ) := by
  simp only [real_card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  exact if_congr (show G.Adj w v ↔ G.Adj v w from ⟨Adj.symm, Adj.symm⟩) rfl rfl

variable [DecidableEq α]

lemma wedge_sum (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (U T : Finset α) :
    (∑ v ∈ U, ((T.filter (G.Adj v)).card : ℝ) ^ 2) ≤
      (T.card : ℝ) ^ 2 + ∑ v ∈ U, ((T.filter (G.Adj v)).card : ℝ) := by
  let a (v x : α) : ℝ := if G.Adj v x then 1 else 0
  have pair_bound (x y : α) : (∑ v ∈ U, a v x * a v y) ≤
      1 + (if y = x then ((U.filter (G.Adj x)).card : ℝ) else 0) := by
    have pair_count : (∑ v ∈ U, a v x * a v y) =
        ((U.filter (fun v => G.Adj x v ∧ G.Adj y v)).card : ℝ) := by
      rw [real_card_filter]
      apply sum_congr rfl
      intro v _
      have ex : G.Adj v x ↔ G.Adj x v := ⟨Adj.symm, Adj.symm⟩
      have ey : G.Adj v y ↔ G.Adj y v := ⟨Adj.symm, Adj.symm⟩
      by_cases hx : G.Adj x v <;> by_cases hy : G.Adj y v <;> simp [a, ex, ey, hx, hy]
    rw [pair_count]
    by_cases eq : y = x
    · subst y
      rw [if_pos rfl]
      simp only [and_self]
      linarith
    · rw [if_neg eq, add_zero]
      have common : (U.filter (fun v => G.Adj x v ∧ G.Adj y v)).card ≤ 1 := by
        apply card_le_one.mpr
        intro u hu v hv
        obtain ⟨_, hxu, hyu⟩ := mem_filter.mp hu
        obtain ⟨_, hxv, hyv⟩ := mem_filter.mp hv
        exact thin (Ne.symm eq) hxu hyu hxv hyv
      exact_mod_cast common
  have row_bound (x : α) (hx : x ∈ T) :
      (∑ y ∈ T, (1 + if y = x then ((U.filter (G.Adj x)).card : ℝ) else 0)) =
        (T.card : ℝ) + (U.filter (G.Adj x)).card := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    simp [hx]
  calc
    _ = ∑ v ∈ U, ∑ x ∈ T, ∑ y ∈ T, a v x * a v y := by
      apply sum_congr rfl
      intro v _
      rw [real_card_filter, pow_two, sum_mul]
      simp only [mul_sum, a]
    _ = ∑ x ∈ T, ∑ y ∈ T, ∑ v ∈ U, a v x * a v y := by
      rw [sum_comm (s := U) (t := T)]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, (1 + if y = x then ((U.filter (G.Adj x)).card : ℝ) else 0) :=
      sum_le_sum (fun x _ => sum_le_sum (fun y _ => pair_bound x y))
    _ = ∑ x ∈ T, ((T.card : ℝ) + (U.filter (G.Adj x)).card) := sum_congr rfl row_bound
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← pow_two, ← edges_flip G U T]

lemma wedge_mean (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (U T : Finset α) :
    (∑ v ∈ T, ((U.filter (G.Adj v)).card : ℝ)) ^ 2 ≤
      (U.card : ℝ) * ((T.card : ℝ) ^ 2 + ∑ v ∈ T, ((U.filter (G.Adj v)).card : ℝ)) := by
  rw [← edges_flip G U T]
  let degree (v : α) : ℝ := (T.filter (G.Adj v)).card
  have cauchy : (∑ v ∈ U, degree v)^2 ≤ (U.card : ℝ) * ∑ v ∈ U, (degree v)^2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) degree
  exact cauchy.trans (mul_le_mul_of_nonneg_left (wedge_sum G thin U T) (Nat.cast_nonneg _))

lemma neighbors_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (U : Finset α) (l : ℝ) (small : ∀ v ∈ U, l ≤ ((U.filter (G.Adj v)).card : ℝ)) (z : α) :
    (l-1) * ((U.filter (G.Adj z)).card : ℝ) ≤ U.card := by
  let T := U.filter (G.Adj z)
  let V := U.erase z
  have lose_at_most_one (v : α) : ((U.filter (G.Adj v)).card : ℝ) ≤
      ((V.filter (G.Adj v)).card : ℝ) + 1 := by
    have sub : U.filter (G.Adj v) ⊆ insert z (V.filter (G.Adj v)) := by
      intro w hw
      obtain ⟨hwU, evw⟩ := mem_filter.mp hw
      by_cases eq : w = z
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨eq, hwU⟩, evw⟩)
    exact_mod_cast (card_le_card sub).trans (card_insert_le z (V.filter (G.Adj v)))
  have lower (v : α) (hv : v ∈ T) : l-1 ≤ ((V.filter (G.Adj v)).card : ℝ) := by
    linarith only [small v (mem_filter.mp hv).1, lose_at_most_one v]
  have upper (v : α) (hv : v ∈ V) : ((T.filter (G.Adj v)).card : ℝ) ≤ 1 := by
    have hcard : (T.filter (G.Adj v)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨haT, eva⟩ := mem_filter.mp ha
      obtain ⟨hbT, evb⟩ := mem_filter.mp hb
      exact thin (mem_erase.mp hv).1.symm (mem_filter.mp haT).2 eva (mem_filter.mp hbT).2 evb
    exact_mod_cast hcard
  calc
    _ = ∑ _v ∈ T, (l-1) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ T, ((V.filter (G.Adj v)).card : ℝ) := sum_le_sum lower
    _ = ∑ v ∈ V, ((T.filter (G.Adj v)).card : ℝ) := edges_flip G T V
    _ ≤ ∑ _v ∈ V, (1:ℝ) := sum_le_sum upper
    _ = (V.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by exact_mod_cast card_le_card (erase_subset z U)

end

-- A weighted second moment and an independent bound on the excess above ck control the number of
-- small sets with high reach.

section
variable {α : Type} [DecidableEq α]

lemma reach_weighted_pairs (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (U : Finset α) (w : α → ℝ)
    (wn : ∀ v ∈ U, 0 ≤ w v ∧ w v ≤ ((U.filter (G.Adj v)).card : ℝ)) :
    (∑ z ∈ U, (∑ v ∈ U.filter (G.Adj z), w v)^2) ≤
      (∑ v ∈ U, w v)^2 + ∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ)^3 := by
  let d (v : α) : ℝ := (U.filter (G.Adj v)).card
  let a (z v : α) : ℝ := if G.Adj z v then w v else 0
  have row (z : α) : (∑ v ∈ U.filter (G.Adj z), w v) = ∑ v ∈ U, a z v := sum_filter _ _
  have pair_bound (x : α) (hx : x ∈ U) (y : α) (hy : y ∈ U) :
      (∑ z ∈ U, a z x * a z y) ≤ w x*w y + (if y = x then (d x)^3 else 0) := by
    have pair_count : (∑ z ∈ U, a z x * a z y) =
        w x*w y*((U.filter (fun z => G.Adj x z ∧ G.Adj y z)).card : ℝ) := calc
      _ = ∑ z ∈ U, if G.Adj x z ∧ G.Adj y z then w x*w y else 0 := by
        apply sum_congr rfl
        intro z _
        have ex : G.Adj z x ↔ G.Adj x z := ⟨Adj.symm, Adj.symm⟩
        have ey : G.Adj z y ↔ G.Adj y z := ⟨Adj.symm, Adj.symm⟩
        by_cases px : G.Adj x z <;> by_cases py : G.Adj y z <;> simp [a, ex, ey, px, py]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [pair_count]
    by_cases eq : y = x
    · subst y
      rw [if_pos rfl]
      simp only [and_self]
      change w x*w x*d x ≤ w x*w x + (d x)^3
      have major : w x ^ 2 ≤ d x ^ 2 := pow_le_pow_left₀ (wn x hx).1 (wn x hx).2 2
      have dn : 0 ≤ d x := Nat.cast_nonneg _
      linarith only [mul_le_mul_of_nonneg_right major dn, sq_nonneg (w x)]
    · rw [if_neg eq, add_zero]
      have common : ((U.filter (fun z => G.Adj x z ∧ G.Adj y z)).card : ℝ) ≤ 1 := by
        have bound : (U.filter (fun z => G.Adj x z ∧ G.Adj y z)).card ≤ 1 := by
          apply card_le_one.mpr
          intro u hu v hv
          obtain ⟨_, hxu, hyu⟩ := mem_filter.mp hu
          obtain ⟨_, hxv, hyv⟩ := mem_filter.mp hv
          exact thin (Ne.symm eq) hxu hyu hxv hyv
        exact_mod_cast bound
      have nn := mul_nonneg (wn x hx).1 (wn y hy).1
      simpa only [mul_one] using mul_le_mul_of_nonneg_left common nn
  have row_total (x : α) (hx : x ∈ U) :
      (∑ y ∈ U, (w x*w y + (if y = x then (d x)^3 else 0))) =
        w x*(∑ y ∈ U, w y) + (d x)^3 := by
    rw [sum_add_distrib, ← mul_sum]
    simp [hx]
  calc
    _ = ∑ z ∈ U, ∑ x ∈ U, ∑ y ∈ U, a z x * a z y := by
      apply sum_congr rfl
      intro z _
      rw [row, pow_two, sum_mul]
      simp only [mul_sum]
    _ = ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U, a z x * a z y := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ x ∈ U, ∑ y ∈ U, (w x*w y + (if y = x then (d x)^3 else 0)) :=
      sum_le_sum (fun x hx => sum_le_sum (pair_bound x hx))
    _ = ∑ x ∈ U, (w x*(∑ y ∈ U, w y) + (d x)^3) := sum_congr rfl row_total
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← pow_two]

lemma reach_moment (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (U : Finset α) (k : ℝ) (hk : 10^10 ≤ k) (np : 0 < (U.card : ℝ))
    (maxD : ∀ z, ((D U z).card : ℝ)*k ≤ 2.01*U.card)
    (w : α → ℝ) (wn : ∀ v ∈ U, 0 ≤ w v ∧ w v ≤ ((D U v).card : ℝ))
    (mass : (∑ v ∈ U, w v) ≤ 1.0001*k*U.card) :
    (∑ z ∈ U, (∑ v ∈ D U z, w v)^2) ≤
      1.001*k^2*(U.card:ℝ)^2 + 0.000000001*(U.card:ℝ)^3 := by
  let N : ℝ := U.card
  let d (v : α) : ℝ := (U.filter (G.Adj v)).card
  have kp : 0 < k := by linarith only [hk]
  have bound (v : α) : d v ≤ 0.0000000005*N := by
    have maxv := maxD v
    rw [grp] at maxv
    change d v*k ≤ 2.01*N at maxv
    have dn : 0 ≤ d v := Nat.cast_nonneg _
    change 0 < N at np
    linarith only [mul_le_mul_of_nonneg_left hk dn, maxv, np]
  have degree : (∑ v ∈ U, d v) ≤ N^2 := calc
    _ ≤ ∑ _v ∈ U, N := by
      apply sum_le_sum
      intro v _
      dsimp only [d, N]
      exact_mod_cast card_le_card (filter_subset (G.Adj v) U)
    _ = _ := by dsimp only [N]; rw [sum_const, nsmul_eq_mul, ← pow_two]
  have squares : (∑ v ∈ U, (d v)^2) ≤ 2*N^2 := by
    have ws : (∑ v ∈ U, (d v)^2) ≤ N^2 + ∑ v ∈ U, d v := wedge_sum G thin U U
    linarith only [ws, degree]
  have cubes : (∑ v ∈ U, (d v)^3) ≤ 0.000000001*N^3 := calc
    _ ≤ ∑ v ∈ U, (0.0000000005*N)*(d v)^2 := by
      apply sum_le_sum
      intro v _
      linarith only [mul_le_mul_of_nonneg_right (bound v) (sq_nonneg (d v))]
    _ = (0.0000000005*N)*(∑ v ∈ U, (d v)^2) := (mul_sum ..).symm
    _ ≤ _ := by
      have pn : 0 ≤ 0.0000000005*N := by dsimp [N]; positivity
      linarith only [mul_le_mul_of_nonneg_left squares pn]
  have nonneg : 0 ≤ ∑ v ∈ U, w v := sum_nonneg (fun v hv => (wn v hv).1)
  have mass_sq : (∑ v ∈ U, w v)^2 ≤ 1.001*k^2*(U.card:ℝ)^2 := by
    have scale := pow_le_pow_left₀ nonneg mass 2
    linarith only [scale, sq_nonneg (k*(U.card:ℝ))]
  simp only [grp] at wn ⊢
  exact (reach_weighted_pairs G thin U w wn).trans (add_le_add mass_sq cubes)

lemma reach_tail_scalar (N m t E : ℝ) (np : 0 < N) (mn : 0 ≤ m) (tp : 0 < t)
    (small : N ≤ t^2) (wedges : E^2 ≤ N*(m^2+E)) :
    E - m*t ≤ N := by
  by_contra! h
  have pos : 0 ≤ m*t := mul_nonneg mn tp.le
  have large : m*t < E-N := by linarith only [h]
  have diff : 0 < E-N := lt_of_le_of_lt pos large
  have square := mul_lt_mul_of_pos_right large diff
  have prod := mul_le_mul_of_nonneg_left large.le pos
  have gap := mul_pos np diff
  have lower := mul_le_mul_of_nonneg_left small (sq_nonneg m)
  linarith only [square, prod, gap, lower, wedges]

lemma reach_tail_sum (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (U : Finset α) (np : 0 < (U.card : ℝ))
    (w : α → ℝ) (wn : ∀ v ∈ U, w v ≤ ((U.filter (G.Adj v)).card : ℝ))
    (t : ℝ) (tp : 0 < t) (small : (U.card : ℝ) ≤ t^2) :
    (∑ v ∈ U, if t < w v then w v - t else 0) ≤ (U.card : ℝ) := by
  let T := U.filter (fun v => t < w v)
  let d (v : α) : ℝ := (U.filter (G.Adj v)).card
  have high : (∑ v ∈ T, d v) - (T.card : ℝ)*t ≤ (U.card : ℝ) :=
    reach_tail_scalar _ _ _ _ np (Nat.cast_nonneg _) tp small (wedge_mean G thin U T)
  rw [← sum_filter]
  calc
    _ ≤ ∑ v ∈ T, (d v-t) := by
      apply sum_le_sum
      intro v hv
      exact sub_le_sub (wn v (mem_filter.mp hv).1) le_rfl
    _ ≤ _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; exact high

lemma reach_weighted_flip {ι : Type} (G : SimpleGraph ι) [DecidableRel G.Adj]
    (U : Finset ι) (r : ι → ℝ) :
    (∑ z ∈ U, ∑ v ∈ U.filter (G.Adj z), r v) =
      ∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) * r v := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  calc
    _ = ∑ z ∈ U, if G.Adj v z then r v else 0 := by
      apply sum_congr rfl
      intro z _
      exact if_congr (show G.Adj z v ↔ G.Adj v z from ⟨Adj.symm, Adj.symm⟩) rfl rfl
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]

lemma reach_large_scalar (N k p c b m : ℝ) (np : 0 < N) (cp : 0 < c) (pp : 0 < p)
    (hi : 1.001+0.000000001*c^2 ≤ b*p^2*c^2)
    (large : (c*k)^2 ≤ N)
    (moment : m*(p*N)^2 ≤ 1.001*k^2*N^2 + 0.000000001*N^3) :
    m ≤ b*N := by
  have factor : 0 < (p*N)^2*c^2 := by positivity
  have top := mul_le_mul_of_nonneg_right hi (pow_pos np 3).le
  have changeN := mul_le_mul_of_nonneg_right large (sq_nonneg N)
  have scaled := mul_le_mul_of_nonneg_right moment (sq_nonneg c)
  apply (mul_le_mul_iff_right₀ factor).mp
  linarith only [top, changeN, scaled]

lemma reach_low_scalar (N k b m : ℝ) (np : 0 < N) (hk : 10^10 ≤ k)
    (lo : 0.00000001 ≤ b)
    (bound : m*(0.04*N)*k ≤ 2.01*N*N) :
    m ≤ b*N := by
  have more : 100 ≤ b*k := by
    have step := mul_le_mul_of_nonneg_right hk (show 0 ≤ b by linarith only [lo])
    linarith only [lo, step]
  have kp : 0 < k := by linarith only [hk]
  have target := mul_le_mul_of_nonneg_right more (sq_nonneg N)
  apply (mul_le_mul_iff_right₀ (mul_pos np kp)).mp
  linarith only [bound, target, sq_nonneg N]

lemma reach_small (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (U : Finset α) (k : ℝ) (hk : 10^10 ≤ k) (np : 0 < (U.card : ℝ))
    (maxD : ∀ z, ((D U z).card : ℝ)*k ≤ 2.01*U.card)
    (w : α → ℝ) (wn : ∀ v ∈ U, 0 ≤ w v ∧ w v ≤ ((D U v).card : ℝ))
    (mass : (∑ v ∈ U, w v) ≤ 1.0001*k*U.card)
    (R : Finset α) (ru : R ⊆ U)
    (a p c b : ℝ) (cp : 0 < c) (pp : 0 < p)
    (margin : c*a+0.04 ≤ p) (lo : 0.00000001 ≤ b)
    (hi : 1.001+0.000000001*c^2 ≤ b*p^2*c^2)
    (reach : ∀ z ∈ R, ∃ T : Finset α, T ⊆ D U z ∧
      (T.card : ℝ)*k ≤ a*U.card ∧ p*U.card ≤ ∑ v ∈ T, w v) :
    (R.card : ℝ) ≤ b*U.card := by
  have kp : 0 < k := by linarith only [hk]
  have sub (z : α) : D U z ⊆ U := by rw [grp]; exact filter_subset _ _
  by_cases small : (U.card : ℝ) ≤ (c*k)^2
  · let r (v : α) : ℝ := if c*k < w v then w v - c*k else 0
    have rn (v : α) : 0 ≤ r v := by
      dsimp only [r]
      split
      · exact sub_nonneg.mpr (le_of_lt (by assumption))
      · exact le_rfl
    have cap : (∑ v ∈ U, r v) ≤ (U.card : ℝ) := by
      apply reach_tail_sum G thin U np w _ _ (mul_pos cp kp) small
      intro v hv
      simpa only [grp] using (wn v hv).2
    have row (z : α) (hz : z ∈ R) :
        0.04*(U.card : ℝ) ≤ ∑ v ∈ D U z, r v := by
      obtain ⟨T, td, size, lower⟩ := reach z hz
      have part : (∑ v ∈ T, (w v-c*k)) ≤ ∑ v ∈ T, r v := by
        apply sum_le_sum
        intro v _
        dsimp only [r]
        split
        · exact le_rfl
        · exact sub_nonpos.mpr (le_of_not_gt (by assumption))
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at part
      have inc : (∑ v ∈ T, r v) ≤ ∑ v ∈ D U z, r v :=
        sum_le_sum_of_subset_of_nonneg td (fun v _ _ => rn v)
      linarith only [part, inc, lower, mul_le_mul_of_nonneg_left size cp.le,
        mul_le_mul_of_nonneg_right margin np.le]
    have total : (R.card : ℝ)*(0.04*U.card) ≤ ∑ z ∈ U, ∑ v ∈ D U z, r v := calc
      _ = ∑ _z ∈ R, 0.04*(U.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ R, ∑ v ∈ D U z, r v := sum_le_sum row
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ru
        (fun _ _ _ => sum_nonneg (fun v _ => rn v))
    have flip : (∑ z ∈ U, ∑ v ∈ D U z, r v) =
        ∑ v ∈ U, ((D U v).card : ℝ) * r v := by
      simp only [grp]
      exact reach_weighted_flip G U r
    rw [flip] at total
    apply reach_low_scalar _ _ _ _ np hk lo
    calc
      _ ≤ (∑ v ∈ U, ((D U v).card : ℝ) * r v)*k :=
        mul_le_mul_of_nonneg_right total kp.le
      _ ≤ ∑ v ∈ U, 2.01*(U.card : ℝ)*r v := by
        rw [sum_mul]
        apply sum_le_sum
        intro v _
        linarith only [mul_le_mul_of_nonneg_right (maxD v) (rn v)]
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left cap (by positivity)
  · have moment := reach_moment G thin D grp U k hk np maxD w wn mass
    apply reach_large_scalar _ _ _ _ _ _ np cp pp hi (le_of_not_ge small)
    calc
      _ = ∑ _z ∈ R, (p*(U.card : ℝ))^2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ R, (∑ v ∈ D U z, w v)^2 := by
        apply sum_le_sum
        intro z hz
        obtain ⟨T, td, _, lower⟩ := reach z hz
        exact pow_le_pow_left₀ (mul_pos pp np).le (lower.trans
          (sum_le_sum_of_subset_of_nonneg td (fun v hv _ => (wn v (sub z hv)).1))) 2
      _ ≤ ∑ z ∈ U, (∑ v ∈ D U z, w v)^2 :=
        sum_le_sum_of_subset_of_nonneg ru (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := moment

end

-- Use a common reference vertex to control the total size missed by the chosen
-- components.

section
variable {α : Type} [DecidableEq α]

lemma large_components (G : SimpleGraph α)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (U S : Finset α) (un : U.Nonempty) (R : α → Finset α)
    (rs : ∀ y ∈ S, R y ⊆ U ∧ (R y).Nonempty) (b : ℕ)
    (cut : ∀ a ∈ U, ∀ z ∈ U, ∀ Y : Finset α, Y ⊆ S →
      (∀ y ∈ Y, ¬ ∃ V, C (R y) V ∧ a ∈ V ∧ z ∈ V) → Y.card ≤ b) :
    ∃ V : α → Finset α, (∀ y ∈ S, C (R y) (V y)) ∧
      (∑ y ∈ S, ((U.card : ℝ) - (V y).card)) ≤ (b : ℝ) * U.card := by
  classical
  obtain ⟨a, ha⟩ := un
  have common_sub {T V W : Finset α} (cv : C T V) (cw : C T W)
      (av : a ∈ V) (aw : a ∈ W) : V ⊆ W := by
    obtain ⟨vt, _, _, connected⟩ := (cmp T V).mp cv
    obtain ⟨_, _, closed, _⟩ := (cmp T W).mp cw
    have bound := connected (V ∩ W) inter_subset_left ⟨a, mem_inter.mpr ⟨av, aw⟩⟩ (by
      intro v hv w hw e
      exact mem_inter.mpr ⟨hw, closed v (mem_inter.mp hv).2 w (vt hw) e⟩)
    exact bound.trans inter_subset_right
  have pick (y : α) (hy : y ∈ S) :
      ∃ V, C (R y) V ∧ ((∃ W, C (R y) W ∧ a ∈ W) → a ∈ V) := by
    by_cases exists_at_a : ∃ W, C (R y) W ∧ a ∈ W
    · obtain ⟨V, cv, av⟩ := exists_at_a
      exact ⟨V, cv, fun _ => av⟩
    · obtain ⟨V, cv, _⟩ := component_rich G C cmp (R y) (rs y hy).2 (fun _ => 0) (by simp)
      exact ⟨V, cv, fun h => (exists_at_a h).elim⟩
  choose! V cv preferred using pick
  have v_sub (y : α) (hy : y ∈ S) : V y ⊆ U :=
    ((cmp (R y) (V y)).mp (cv y hy)).1.trans (rs y hy).1
  let missing (z : α) := S.filter (fun y => z ∉ V y)
  have missing_bound (z : α) (hz : z ∈ U) : (missing z).card ≤ b := by
    apply cut a ha z hz (missing z) (filter_subset _ _)
    intro y hy
    obtain ⟨hyS, absent⟩ := mem_filter.mp hy
    rintro ⟨W, cw, aw, zw⟩
    have av := preferred y hyS ⟨W, cw, aw⟩
    exact absent (common_sub cw (cv y hyS) aw av zw)
  have swap : (∑ y ∈ S, (U \ V y).card) = ∑ z ∈ U, (missing z).card := by
    have filtered (y : α) : U \ V y = U.filter (fun z => z ∉ V y) := by
      ext z
      simp only [mem_sdiff, mem_filter]
    simp only [filtered, missing, card_filter]
    exact sum_comm
  have count : (∑ z ∈ U, (missing z).card) ≤ b*U.card := calc
    _ ≤ ∑ _z ∈ U, b := sum_le_sum missing_bound
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have real_sum : (∑ y ∈ S, ((U.card : ℝ) - (V y).card)) =
      (((∑ y ∈ S, (U \ V y).card) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro y hy
    have parts : ((U \ V y).card : ℝ) + (V y).card = (U.card : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card (v_sub y hy)
    linarith only [parts]
  refine ⟨V, cv, ?_⟩
  rw [real_sum, swap]
  exact_mod_cast count

end

section
variable {α : Type} [DecidableEq α]

lemma size_from_mean (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (U S : Finset α) (un : U.Nonempty)
    (one : ∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y)
    (m : ℝ) (hm : 2 ≤ m)
    (weight : m * U.card ≤ ∑ v ∈ U, ∑ a ∈ U ∪ S, w v a) :
    (m-2)^2 ≤ (U.card : ℝ) := by
  let N : ℝ := U.card
  let d (v : α) : ℝ := (U.filter (G.Adj v)).card
  let X := ∑ v ∈ U, d v
  have np : 0 < N := by dsimp [N]; exact_mod_cast card_pos.mpr un
  have row (v : α) (hv : v ∈ U) : (∑ a ∈ U ∪ S, w v a) ≤ d v + 1 := by
    refine (degree_majorant G w wb wn v (U ∪ S)).trans ?_
    have filtered : (U ∪ S).filter (G.Adj v) =
        U.filter (G.Adj v) ∪ S.filter (G.Adj v) := by
      ext a
      simp only [mem_filter, mem_union]
      tauto
    have single : (S.filter (G.Adj v)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxS, evx⟩ := mem_filter.mp hx
      obtain ⟨hyS, evy⟩ := mem_filter.mp hy
      exact one v hv x hxS y hyS evx.symm evy.symm
    rw [filtered]
    dsimp [d]
    exact_mod_cast (card_union_le (U.filter (G.Adj v)) (S.filter (G.Adj v))).trans
      (Nat.add_le_add_left single _)
  have m_total : m*N ≤ X+N := calc
    _ ≤ ∑ v ∈ U, ∑ a ∈ U ∪ S, w v a := weight
    _ ≤ ∑ v ∈ U, (d v+1) := sum_le_sum row
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have mass : (m-1)*N ≤ X := by linarith only [m_total]
  have at_least_N : N ≤ X := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ m-1 by linarith only [hm]) np.le
    linarith only [h, mass]
  have cmp : 0 ≤ (X-(m-1)*N)*(X+(m-1)*N-N) := by
    apply mul_nonneg (sub_nonneg.mpr mass)
    have h := mul_nonneg (show 0 ≤ m-1 by linarith only [hm]) np.le
    linarith only [at_least_N, h]
  have second : X^2 ≤ N*(N^2+X) := wedge_mean G thin U U
  have gain := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg N)
  change (m-2)^2 ≤ N
  apply (mul_le_mul_iff_left₀ (pow_pos np 2)).mp
  linarith only [cmp, second, gain]

lemma interior_estimates (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (t : ℕ) (ht : 25*t ≤ k)
    (U : Finset α) (ua : U ⊂ A) (un : U.Nonempty)
    (lost : ∀ v ∈ U, (D (A \ U) v).card ≤ t+1) :
    (∀ v ∈ U, 0.45 * (k:ℝ) ≤ ∑ a ∈ U, w v a) ∧
    (∀ v ∈ U, 0.45 * (k:ℝ) ≤ ((D U v).card : ℝ)) ∧
    (∀ z, ((D U z).card : ℝ)*k ≤ 3*(U.card : ℝ)) ∧
    (∑ v ∈ U, ((D U v).card : ℝ)) ≤ 2 * (k:ℝ)*U.card ∧
    0.19 * (k:ℝ)^2 ≤ (U.card : ℝ) := by
  let K : ℝ := k
  have hkR : (10000:ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have htR : 25*(t:ℝ) ≤ K := by dsimp [K]; exact_mod_cast ht
  have row_weight (v : α) (hv : v ∈ U) : 0.45*K ≤ ∑ a ∈ U, w v a := by
    have whole := minA v (ua.1 hv)
    change K < _ at whole
    have outside := degree_majorant G w wb wn v (A \ U)
    rw [← grp (A \ U) v] at outside
    have missed : ((D (A \ U) v).card : ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast lost v hv
    have split := sum_sdiff ua.1 (f := w v)
    linarith only [whole, outside, missed, split, htR, hkR]
  have row_degree (v : α) (hv : v ∈ U) : 0.45*K ≤ ((D U v).card : ℝ) := by
    rw [grp]
    exact (row_weight v hv).trans (degree_majorant G w wb wn v U)
  have max_deg (z : α) : ((D U z).card : ℝ)*K ≤ 3*(U.card : ℝ) := by
    have h := neighbors_bound G thin U (0.45*K)
      (fun v hv => by simpa only [grp] using row_degree v hv) z
    rw [← grp U z] at h
    have factor : K ≤ 3*(0.45*K-1) := by linarith only [hkR]
    have bound := mul_le_mul_of_nonneg_right factor (Nat.cast_nonneg (D U z).card)
    linarith only [bound, h]
  have upper_row (v : α) (hv : v ∈ U) :
      ((D U v).card : ℝ) ≤ 2*∑ a ∈ U, w v a := by
    have sub : D U v ⊆ U := by rw [grp]; exact filter_subset _ _
    have filtered : (∑ a ∈ U, w v a) = ∑ a ∈ D U v, w v a := by
      symm
      apply sum_subset sub
      intro a ha missing
      exact wn v a (fun edge => missing (by rw [grp]; exact mem_filter.mpr ⟨ha, edge⟩))
    rw [filtered, mul_sum]
    calc
      _ = ∑ _a ∈ D U v, (1:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have ha' : a ∈ U.filter (G.Adj v) := by rwa [grp] at ha
        exact posA v (ua.1 hv) a (ua.1 (sub ha)) (mem_filter.mp ha').2
  have avg : (∑ v ∈ U, ((D U v).card : ℝ)) ≤ 2*K*U.card := by
    have h := sum_le_sum upper_row
    rw [← mul_sum, ← mass U U] at h
    simpa only [mul_assoc] using h.trans
      (mul_le_mul_of_nonneg_left (subA U ua) (show (0:ℝ) ≤ 2 by norm_num))
  have mean : (0.45*K)*U.card ≤ ∑ v ∈ U, ∑ a ∈ U ∪ (∅ : Finset α), w v a := calc
    _ = ∑ _v ∈ U, (0.45*K) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by simpa only [union_empty] using sum_le_sum row_weight
  have size := size_from_mean G thin w wb wn U ∅ un (by simp) (0.45*K)
    (by linarith only [hkR]) mean
  refine ⟨row_weight, row_degree, max_deg, avg, ?_⟩
  have sq := mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ K by linarith only [hkR])
  change 0.19*K^2 ≤ (U.card : ℝ)
  nlinarith only [size, sq, hkR]

end

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma early_root (G : SimpleGraph α) (hc : G.Connected)
    (k : ℕ) (len : G.path = G.radius.toNat + k)
    (A : Finset α) (ne : A.Nonempty)
    (near : ∀ a ∈ A, ∀ b ∈ A, G.dist a b ≤ 19)
    (has : ∀ v ∈ A, ∃ a ∈ A, G.Adj v a) :
    ∃ x, (∃ a ∈ A, G.Adj x a) ∧
      ∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
        ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
          ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
        f 0 = x → (∀ i, 1 ≤ i → i < n → f i ∈ A) → n ≤ k+20+2 := by
  classical
  obtain ⟨a, ha⟩ := ne
  by_cases small : G.radius.toNat ≤ 22
  · refine ⟨a, has a ha, ?_⟩
    intro f n _ chain _ _
    have path := le_path_of_fun' G f n chain.1 chain.2
    omega
  obtain ⟨y, hy⟩ := turn_radius_witness G hc a
  have predecessor (v : α) (positive : 0 < G.dist y v) :
      ∃ u, G.Adj u v ∧ G.dist y u+1 = G.dist y v := by
    have ne_vy : v ≠ y := by
      intro e
      subst v
      simp at positive
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v y
    obtain ⟨u, e, tail, eq⟩ := Walk.exists_eq_cons_of_ne ne_vy p
    rw [eq, Walk.length_cons, (SimpleGraph.dist_comm : G.dist v y = G.dist y v)] at hp
    have upper : G.dist y u ≤ tail.length := by
      rw [dist_comm]
      exact dist_le tail
    have lower := hc.dist_triangle (u := y) (v := u) (w := v)
    rw [dist_eq_one_iff_adj.mpr e.symm] at lower
    exact ⟨u, e.symm, by omega⟩
  have extend (r : ℕ) : ∀ (f : ℕ → α) (n : ℕ), G.dist y (f 0) = r →
      (∀ i, i+1 < n → G.Adj (f i) (f (i+1))) →
      (∀ i j, j < n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      (∀ i, 1 ≤ i → i < n → r < G.dist y (f i)) → n+r ≤ G.path := by
    induction r with
    | zero =>
      intro f n _ edges skip _
      simpa only [Nat.add_zero] using le_path_of_fun' G f n edges skip
    | succ r ih =>
      intro f n root edges skip far
      obtain ⟨u, e, dist⟩ := predecessor (f 0) (by omega)
      have ru : G.dist y u = r := by omega
      let g (i : ℕ) : α := Nat.casesOn i u f
      have longer := ih g (n+1) ru ?_ ?_ ?_
      · omega
      · rintro (_ | i) hi
        · exact e
        · exact edges i (by omega)
      · rintro (_ | i) (_ | j) hj gap
        · omega
        · have farther := far j (by omega) (by omega)
          change ¬ G.Adj u (f j) ∧ u ≠ f j
          constructor
          · intro edge
            have tri := hc.dist_triangle (u := y) (v := u) (w := f j)
            rw [dist_eq_one_iff_adj.mpr edge] at tri
            omega
          · intro eq
            rw [← eq] at farther
            omega
        · omega
        · exact skip i j (by omega) (by omega)
      · rintro (_ | i) il iu
        · omega
        · change r < G.dist y (f i)
          by_cases iz : i = 0
          · rw [iz, root]
            omega
          · have farther := far i (by omega) (by omega)
            omega
  obtain ⟨v, hv, nearest⟩ := A.exists_min_image (G.dist y) ⟨a, ha⟩
  have min_distance : G.radius.toNat ≤ 19+G.dist y v := by
    have triangle := hc.dist_triangle (u := a) (v := v) (w := y)
    rw [(SimpleGraph.dist_comm : G.dist v y = G.dist y v)] at triangle
    have bound := near a ha v hv
    omega
  obtain ⟨x, ex, dx⟩ := predecessor v (by omega)
  refine ⟨x, ⟨v, hv, ex⟩, ?_⟩
  intro f n _ chain root tail
  have far (i : ℕ) (il : 1 ≤ i) (iu : i < n) : G.dist y x < G.dist y (f i) := by
    have closer := nearest (f i) (tail i il iu)
    omega
  have path := extend (G.dist y x) f n (by rw [root]) chain.1 chain.2 far
  omega

end

section
variable {α : Type} [DecidableEq α]

lemma start_piece (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (k : ℕ) (hk : 4 ≤ k) (A : Finset α) (conn : C A A)
    (large : (k : ℝ)*A.card < ∑ v ∈ A, ∑ a ∈ A, w v a)
    (x : α) (ne : ∃ a ∈ A, G.Adj x a) :
    ∃ U S, U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ 1) ∧
      (∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v) ∧ (∀ a ∈ S, G.Adj x a) ∧
      ((k : ℝ)-1)*U.card ≤ ∑ v ∈ U, ∑ a ∈ U ∪ S, w v a := by
  classical
  let B := A.filter fun v => v = x ∨ G.Adj x v
  have star (v : α) : v ∈ B ↔ v ∈ A ∧ (v = x ∨ G.Adj x v) := mem_filter
  have ba : B ⊆ A := filter_subset _ _
  obtain ⟨a,ma,ea⟩ := ne
  have ab : a ∈ B := (star a).mpr ⟨ma,Or.inr ea⟩
  have sm := star_mass G thin w wb ws wn A x B star
  have tot := sum_sdiff ba (f := fun v => ∑ a ∈ A, w v a)
  have size : ((A \ B).card : ℝ) + B.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ba
  have k3 : (3:ℝ) ≤ k := by exact_mod_cast show 3 ≤ k by omega
  let f (v : α) := (∑ a ∈ A, w v a) - ((k : ℝ)-1)
  have rich : 0 < ∑ v ∈ A \ B, f v := by
    unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [tot,sm,large,size,congrArg (fun z : ℝ => (k : ℝ) * z) size,
      mul_le_mul_of_nonneg_right k3 (show (0:ℝ) ≤ B.card by positivity)]
  have rest : (A \ B).Nonempty := by
    by_contra n
    rw [not_nonempty_iff_eq_empty.mp n,sum_empty] at rich
    exact lt_irrefl _ rich
  obtain ⟨U,cu,good⟩ := component_rich G C cmp (A \ B) rest f rich.le
  obtain ⟨sub,un,cl,reach⟩ := (cmp _ _).mp cu
  have ua : U ⊆ A := sub.trans sdiff_subset
  have far (v : α) (vm : v ∈ U) : ¬ G.Adj x v ∧ x ≠ v := by
    have no (p : v = x ∨ G.Adj x v) := (mem_sdiff.mp (sub vm)).2
      ((star v).mpr ⟨ua vm,p⟩)
    exact ⟨fun e => no (Or.inr e),fun eq => no (Or.inl eq.symm)⟩
  have lost (v : α) (vm : v ∈ U) (z : α) (za : z ∈ A) (zu : z ∉ U) (e : G.Adj v z) :
      G.Adj x z := by
    have zb : z ∈ B := Classical.byContradiction fun no =>
      zu (cl v vm z (mem_sdiff.mpr ⟨za,no⟩) e)
    exact ((star z).mp zb).2.resolve_left (fun eq => (far v vm).1 (eq ▸ e.symm))
  let S := L B U
  have sa : S ⊆ A := fun v vm => ba ((live _ _ _).mp vm).1
  have ns : S.Nonempty := by
    by_contra miss
    have all := ((cmp A A).mp conn).2.2.2 U ua un (by
      intro v vm z za e
      by_contra no
      have zb := (star z).mpr ⟨za,Or.inr (lost v vm z za no e)⟩
      apply miss
      refine ⟨z,(live B U z).mpr ⟨zb,?_⟩⟩
      rw [grp]
      exact ⟨v,mem_filter.mpr ⟨vm,e.symm⟩⟩)
    exact (mem_sdiff.mp (sub (all ma))).2 ab
  refine ⟨U,S,ua,sa,(cmp U U).mpr ⟨Subset.rfl,un,fun _ _ _ m _ => m,reach⟩,
    ns,fun y ys => ((live B U y).mp ys).2,?_,far,?_,?_⟩
  · intro v vm
    rw [grp]
    apply card_le_one.mpr
    intro b mb c mc
    obtain ⟨sb,e⟩ := mem_filter.mp mb
    obtain ⟨sc,g⟩ := mem_filter.mp mc
    exact thin (far v vm).2 (lost v vm b (mem_sdiff.mp sb).1 (mem_sdiff.mp sb).2 e) e
      (lost v vm c (mem_sdiff.mp sc).1 (mem_sdiff.mp sc).2 g) g
  · intro y my
    obtain ⟨by',d⟩ := (live B U y).mp my
    rw [grp] at d
    obtain ⟨v,vd⟩ := d
    obtain ⟨vm,e⟩ := mem_filter.mp vd
    exact ((star y).mp by').2.resolve_left (fun eq => (far v vm).1 (eq ▸ e))
  · unfold f at good
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at good
    have eq := sum_congr (show U = U from rfl) (active_rows G C cmp D grp L live w wn A B U ba cu)
    unfold S
    rw [← eq]
    linarith only [good]

end

-- A shortest path cannot cross too many separating groups. Two disjoint arms would extend it
-- past the path bound.

section
variable {α : Type}

namespace CutTools

lemma FewCut_component [Fintype α] [DecidableEq α] (G : SimpleGraph α) (W : Finset α) (a : α) (aw : a ∈ W) :
    ∃ V : Finset α, V ⊆ W ∧ a ∈ V ∧
      (∀ v ∈ V, ∀ w ∈ W, G.Adj v w → w ∈ V) ∧
      (∀ T : Finset α, T ⊆ V → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ V, G.Adj v w → w ∈ T) → V ⊆ T) := by
  classical
  let F := W.powerset.filter fun C =>
    a ∈ C ∧ ∀ v ∈ C, ∀ w ∈ W, G.Adj v w → w ∈ C
  have mem (C : Finset α) : C ∈ F ↔
      C ⊆ W ∧ a ∈ C ∧ ∀ v ∈ C, ∀ w ∈ W, G.Adj v w → w ∈ C := by
    simp only [F,mem_filter,mem_powerset]
  have wf := (mem W).mpr ⟨Subset.rfl,aw,fun _ _ _ hw _ => hw⟩
  obtain ⟨V,mv,small⟩ := F.exists_min_image Finset.card ⟨W,wf⟩
  obtain ⟨vw,av,cl⟩ := (mem V).mp mv
  refine ⟨V,vw,av,cl,?_⟩
  intro T tv tn tc
  have at' : a ∈ T := by
    by_contra n
    have cf : V \ T ∈ F := by
      refine (mem _).mpr ⟨sdiff_subset.trans vw,mem_sdiff.mpr ⟨av,n⟩,?_⟩
      intro v hv w hw e
      obtain ⟨vV,vt⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨cl v vV w hw e,fun m => vt (tc w m v vV e.symm)⟩
    have less : V \ T ⊂ V := by
      refine lt_of_le_of_ne sdiff_subset ?_
      obtain ⟨z,mz⟩ := tn
      intro h
      have zm : z ∈ V \ T := h.symm ▸ tv mz
      exact (mem_sdiff.mp zm).2 mz
    exact (not_lt_of_ge (small _ cf)) (card_lt_card less)
  have tm := (mem T).mpr ⟨tv.trans vw,at',
    fun v m w hw e => tc v m w (cl v (tv m) w hw e) e⟩
  exact (eq_of_subset_of_card_le tv (small T tm)).symm.subset

/- Count the path positions near one vertex by their distinct distance labels. -/
lemma FewCut_range (Q : Finset α) (d : α → ℕ)
    (inj : ∀ v ∈ Q, ∀ w ∈ Q, d v = d w → v = w)
    (i r : ℕ) :
    (Q.filter fun z => d z ≤ i+r ∧ i ≤ d z+r).card ≤ 2*r+1 := by
  let T := Q.filter fun z => d z ≤ i+r ∧ i ≤ d z+r
  have sub : T.image d ⊆ Icc (i-r) (i+r) := by
    intro j mj
    obtain ⟨v,mv,rfl⟩ := mem_image.mp mj
    obtain ⟨_,p,q⟩ := mem_filter.mp mv
    exact mem_Icc.mpr ⟨by omega,p⟩
  have eq : (T.image d).card = T.card :=
    card_image_of_injOn fun v mv w mw => inj v (mem_filter.mp mv).1 w (mem_filter.mp mw).1
  have le := card_le_card sub
  rw [eq,Nat.card_Icc] at le
  change T.card ≤ _
  omega

/- Distances measured using only vertices of U certify the positions of the shortest path. -/
lemma FewCut_geo (G : SimpleGraph α) (U : Finset α)
    (conn : ∀ T : Finset α, T ⊆ U → T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T)
    (a b : α) (au : a ∈ U) (bu : b ∈ U) :
    ∃ (d : α → ℕ) (n : ℕ) (f : ℕ → α),
      (∀ v ∈ U, ∀ w ∈ U, G.Adj v w → d w ≤ d v + 1) ∧
      f 0 = a ∧ f n = b ∧ (∀ i, i ≤ n → f i ∈ U) ∧
      (∀ i, i < n → G.Adj (f i) (f (i+1))) ∧ (∀ i, i ≤ n → d (f i) = i) := by
  classical
  let W (v : α) (j : ℕ) := ∃ g : ℕ → α, g 0 = a ∧ g j = v ∧
    (∀ i, i ≤ j → g i ∈ U) ∧ ∀ i, i < j → G.Adj (g i) (g (i+1))
  have start : W a 0 := ⟨fun _ => a,rfl,rfl,fun _ _ => au,fun _ h => by omega⟩
  have step (v w : α) (n : ℕ) (p : W v n) (wu : w ∈ U) (e : G.Adj v w) :
      W w (n+1) := by
    obtain ⟨g,src,dst,m,ed⟩ := p
    refine ⟨fun i => if i ≤ n then g i else w,?_,?_,?_,?_⟩
    · exact (if_pos (Nat.zero_le n)).trans src
    · exact if_neg (by omega)
    · intro i _
      change (if i ≤ n then g i else w) ∈ U
      split
      · exact m i (by omega)
      · exact wu
    · intro i h
      change G.Adj (if i ≤ n then g i else w) (if i+1 ≤ n then g (i+1) else w)
      rw [if_pos (show i ≤ n by omega)]
      rcases lt_or_eq_of_le (show i ≤ n by omega) with l|eq
      · rw [if_pos (show i+1 ≤ n from l)]
        exact ed i l
      · rw [eq, if_neg (by omega : ¬n+1 ≤ n),dst]
        exact e
  let T := U.filter fun v => ∃ n, W v n
  have sub : U ⊆ T := by
    apply conn T (filter_subset _ _) ⟨a,mem_filter.mpr ⟨au,0,start⟩⟩
    intro v mv w mw e
    obtain ⟨n,p⟩ := (mem_filter.mp mv).2
    exact mem_filter.mpr ⟨mw,n+1,step _ _ n p mw e⟩
  have shortest (v : α) (h : v ∈ U) : ∃ m, W v m ∧ ∀ j, W v j → m ≤ j := by
    have ex : ∃ n, W v n := (mem_filter.mp (sub h)).2
    exact ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
  choose! d hd using shortest
  have lip (v : α) (mv : v ∈ U) (w : α) (mw : w ∈ U) (e : G.Adj v w) :
      d w ≤ d v + 1 :=
    (hd w mw).2 _ (step _ _ _ (hd v mv).1 mw e)
  obtain ⟨f,src,dst,m,ed⟩ := (hd b bu).1
  refine ⟨d,d b,f,lip,src,dst,m,ed,?_⟩
  have slope (i j : ℕ) (ij : i ≤ j) (top : j ≤ d b) : d (f j)+i ≤ d (f i)+j := by
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have e := lip _ (m j (by omega)) _ (m _ top) (ed j top)
      have := ih (by omega)
      omega
  intro i hi
  have up := slope 0 i (Nat.zero_le _) hi
  have down := slope i _ hi le_rfl
  rw [src] at up
  rw [dst] at down
  have := (hd a au).2 _ start
  omega

variable [DecidableEq α]

/- The arm grows from x itself. Vertices in R may touch x, but every other contact
   with the central path is forbidden. One extra lost neighbor pays for x. -/
lemma FewCut_avoid (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (U Q P R : Finset α) (d : α → ℕ)
    (lip : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → d w ≤ d v + 1)
    (qu : Q ⊆ U) (inj : ∀ v ∈ Q, ∀ w ∈ Q, d v = d w → v = w)
    (x y : α) (xy : x ∈ P) (xq : x ∈ Q) (yu : y ∉ U)
    (low : 10 ≤ (U.filter (G.Adj x)).card)
    (ps : P ⊆ U \ U.filter (G.Adj y))
    (cl : ∀ v ∈ P, ∀ w ∈ U \ U.filter (G.Adj y), G.Adj v w → w ∈ P)
    (hr : ∀ w, w ∈ R ↔ w ∈ P ∧ w ∉ Q ∧ ∀ z ∈ Q, z ≠ x → ¬ G.Adj z w) :
    (∃ w ∈ R, G.Adj x w) ∧ ∀ v ∈ R, ((U \ R).filter (G.Adj v)).card ≤ 7 := by
  classical
  let near (v : α) (r : ℕ) := Q.filter fun z => d z ≤ d v+r ∧ d v ≤ d z+r
  have bad (v : α) (pv : v ∈ P) (nq : v = x ∨ v ∉ Q)
      (T : Finset α) (cover : ∀ w ∈ Q, G.Adj v w → w ∈ T) :
      ((U \ R).filter (G.Adj v)).card ≤ T.card + 6 := by
    have vu : v ∈ U := (mem_sdiff.mp (ps pv)).1
    let Z := insert y ((near v 2).erase x)
    let F (z : α) := (U.filter (G.Adj v)).filter (G.Adj z)
    have small (z : α) (mz : z ∈ Z) : (F z).card ≤ 1 := by
      have vn : v ≠ z := by
        rintro rfl
        rcases mem_insert.mp mz with h|h
        · exact yu (h ▸ vu)
        · obtain ⟨n,m⟩ := mem_erase.mp h
          exact nq.elim n (fun e => e (mem_filter.mp m).1)
      apply card_le_one.mpr
      intro i mi j mj
      obtain ⟨iv,iz⟩ := mem_filter.mp mi
      obtain ⟨jv,jz⟩ := mem_filter.mp mj
      exact thin vn (mem_filter.mp iv).2 iz (mem_filter.mp jv).2 jz
    have sub : (U \ R).filter (G.Adj v) ⊆ T ∪ Z.biUnion F := by
      intro w mw
      obtain ⟨wr,e⟩ := mem_filter.mp mw
      obtain ⟨wu,wn⟩ := mem_sdiff.mp wr
      by_cases wq : w ∈ Q
      · exact mem_union.mpr (Or.inl (cover w wq e))
      apply mem_union.mpr
      right
      apply mem_biUnion.mpr
      by_cases yw : G.Adj y w
      · exact ⟨y,mem_insert_self _ _,mem_filter.mpr ⟨mem_filter.mpr ⟨wu,e⟩,yw⟩⟩
      have wp := cl v pv w (mem_sdiff.mpr ⟨wu,fun m => yw (mem_filter.mp m).2⟩) e
      by_contra no
      apply wn
      refine (hr w).mpr ⟨wp,wq,?_⟩
      intro z zq zx zw
      have zu := qu zq
      have a := lip _ vu _ wu e
      have b := lip _ wu _ vu e.symm
      have c := lip _ zu _ wu zw
      have d' := lip _ wu _ zu zw.symm
      have mz : z ∈ near v 2 := mem_filter.mpr ⟨zq,by omega,by omega⟩
      exact no ⟨z,mem_insert_of_mem (mem_erase.mpr ⟨zx,mz⟩),
        mem_filter.mpr ⟨mem_filter.mpr ⟨wu,e⟩,zw⟩⟩
    have size : Z.card ≤ 6 := by
      have a : (near v 2).card ≤ 5 := FewCut_range Q d inj _ 2
      have b := card_le_card (erase_subset x (near v 2))
      exact (card_insert_le y _).trans (by omega)
    have ub : (Z.biUnion F).card ≤ 6 := calc
      _ ≤ ∑ z ∈ Z, (F z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Z, 1 := sum_le_sum small
      _ ≤ 6 := by simpa using size
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ub _))
  constructor
  · by_contra no
    have xu := qu xq
    have cap := bad x xy (Or.inl rfl) (near x 1) (fun w wq e =>
      mem_filter.mpr ⟨wq,lip _ xu _ (qu wq) e,lip _ (qu wq) _ xu e.symm⟩)
    have size : (near x 1).card ≤ 3 := FewCut_range Q d inj _ 1
    have sub : U.filter (G.Adj x) ⊆ (U \ R).filter (G.Adj x) := by
      intro w mw
      obtain ⟨wu,e⟩ := mem_filter.mp mw
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨wu,fun m => no ⟨w,m,e⟩⟩,e⟩
    have := card_le_card sub
    omega
  · intro v mv
    obtain ⟨pv,vq,clean⟩ := (hr v).mp mv
    have cap := bad v pv (Or.inr vq) {x} (by
      intro w wq e
      exact mem_singleton.mpr (Classical.byContradiction fun n => clean w wq n e.symm))
    simpa using cap

variable [Fintype α]

lemma FewCut_arm (G : SimpleGraph α) (hc : G.Connected) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (x : α) (R : Finset α) (ra : R ⊆ A) (xn : x ∉ R) (ex : ∃ w ∈ R, G.Adj x w)
    (s : ℕ) (enough : 2*s ≤ k)
    (loss : ∀ v ∈ R, ((A \ R).filter (G.Adj v)).card ≤ s) :
    ∃ (p : ℕ) (g : ℕ → α), k-2*s ≤ p ∧ g 0 = x ∧
      (∀ i, i < p → G.Adj (g i) (g (i+1))) ∧
      (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (g i) (g j) ∧ g i ≠ g j) ∧
      (∀ i, 1 ≤ i → i ≤ p → g i ∈ R) := by
  classical
  obtain ⟨C,cr,cn,cl,reach⟩ := sector_piece G R x ex
  have rx (T : Finset α) (sub : T ⊆ C) (ne : T.Nonempty)
      (closed : ∀ v ∈ T, ∀ w ∈ C, G.Adj v w → w ∈ T) : ∃ z ∈ T, G.Adj x z := by
    obtain ⟨a,ma,z,mz,e⟩ := reach T sub ne closed
    rw [mem_singleton.mp ma] at e
    exact ⟨z,mz,e⟩
  have exC := rx C Subset.rfl cn (fun _ _ _ mw _ => mw)
  obtain ⟨p,g,hp,src,ed,skip,mem,cap⟩ := max_arm G x C exC
  refine ⟨p,g,?_,src,ed,skip,fun i l r => cr (mem i l r)⟩
  have full : k*A.card < ∑ v ∈ A, (I v ∩ A).card := by
    apply large.trans_eq
    exact sum_congr rfl fun v _ => by rw [inter_eq_left.mpr (inc v)]
  have cut := cut_score G I hi k A full minimal C (cr.trans ra) cn
  have bound (v : α) (mv : v ∈ C) :
      ((A \ C).filter (G.Adj v)).card ≤ s := by
    apply le_trans _ (loss v (cr mv))
    apply card_le_card
    intro w mw
    obtain ⟨wc,e⟩ := mem_filter.mp mw
    obtain ⟨wa,wn⟩ := mem_sdiff.mp wc
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨wa,fun m => wn (cl v mv w m e)⟩,e⟩
  have capped := cut.trans_le (sum_le_sum (fun v hv =>
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (bound v hv)) (I v ∩ C).card))
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm C.card] at capped
  have eq : (k-2*s)*C.card + (2*s)*C.card = k*C.card := by
    rw [← add_mul,Nat.sub_add_cancel enough]
  have arm := internal_count G hc thin I hi C x (fun m => xn (cr m)) rx p hp cap
  have rows : (∑ v ∈ C, (I v ∩ C).card) ≤
      ∑ v ∈ C, ((I v ∩ insert x C).card + (G.dist x v - 3)) := by
    apply sum_le_sum
    intro w _
    refine le_trans ?_ (Nat.le_add_right _ _)
    exact card_le_card fun a ha => mem_inter.mpr
      ⟨(mem_inter.mp ha).1,mem_insert_of_mem (mem_inter.mp ha).2⟩
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr cn)
  exact (show (k-2*s)*C.card ≤ ∑ v ∈ C, (I v ∩ C).card by omega).trans
    (rows.trans ((Nat.le_add_right _ _).trans arm))

/-- Concatenate the first arm in reverse, the shortest path, and the second arm. -/
lemma FewCut_join (G : SimpleGraph α) (n p q : ℕ) (f g h : ℕ → α)
    (src : g 0 = f 0) (dst : h 0 = f n)
    (ef : ∀ i, i < n → G.Adj (f i) (f (i+1)))
    (sf : ∀ i j, j ≤ n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
    (eg : ∀ i, i < p → G.Adj (g i) (g (i+1)))
    (sg : ∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (g i) (g j) ∧ g i ≠ g j)
    (eh : ∀ i, i < q → G.Adj (h i) (h (i+1)))
    (sh : ∀ i j, j ≤ q → i + 2 ≤ j → ¬ G.Adj (h i) (h j) ∧ h i ≠ h j)
    (gf : ∀ i j, 1 ≤ i → i ≤ p → 1 ≤ j → j ≤ n → ¬ G.Adj (g i) (f j) ∧ g i ≠ f j)
    (fh : ∀ i j, i < n → 1 ≤ j → j ≤ q → ¬ G.Adj (f i) (h j) ∧ f i ≠ h j)
    (gh : ∀ i j, 1 ≤ i → i ≤ p → 1 ≤ j → j ≤ q → ¬ G.Adj (g i) (h j) ∧ g i ≠ h j) :
    p + n + q + 1 ≤ G.path := by
  let r : ℕ → α := fun i =>
    if i ≤ p then g (p-i) else if i ≤ p+n then f (i-p) else h (i-(p+n))
  have left (i : ℕ) (l : i ≤ p) : r i = g (p-i) := if_pos l
  have mid (i : ℕ) (l : p ≤ i) (u : i ≤ p+n) : r i = f (i-p) := by
    rcases l.eq_or_lt with eq|lt
    · subst i
      rw [left p le_rfl,Nat.sub_self,src]
    · exact (if_neg (not_le.mpr lt)).trans (if_pos u)
  have right (i : ℕ) (u : p+n ≤ i) : r i = h (i-(p+n)) := by
    rcases u.eq_or_lt with eq|lt
    · subst i
      rw [mid _ (by omega) le_rfl,Nat.sub_self,dst,show p+n-p=n by omega]
    · exact (if_neg (by omega : ¬ i ≤ p)).trans (if_neg (not_le.mpr lt))
  apply le_path_of_fun' G r
  · intro i bound
    by_cases l : i < p
    · rw [left i l.le,left _ l,show p-i=p-(i+1)+1 by omega]
      exact (eg _ (by omega)).symm
    by_cases m : i < p+n
    · rw [mid i (by omega) m.le,mid (i+1) (by omega) m,show i+1-p=i-p+1 by omega]
      exact ef _ (by omega)
    rw [right i (by omega),right (i+1) (by omega),show i+1-(p+n)=i-(p+n)+1 by omega]
    exact eh _ (by omega)
  · intro i j top gap
    by_cases l : j ≤ p
    · rw [left i (by omega),left j l]
      have a := sg (p-j) (p-i) (by omega) (by omega)
      exact ⟨fun e => a.1 e.symm,a.2.symm⟩
    by_cases u : p+n ≤ i
    · rw [right i u,right j (by omega)]
      exact sh _ _ (by omega) (by omega)
    by_cases a : i < p
    · rw [left i a.le]
      by_cases b : j ≤ p+n
      · rw [mid j (by omega) b]
        exact gf _ _ (by omega) (by omega) (by omega) (by omega)
      rw [right j (by omega)]
      exact gh _ _ (by omega) (by omega) (by omega) (by omega)
    rw [mid i (by omega) (by omega)]
    by_cases b : j ≤ p+n
    · rw [mid j (by omega) b]
      exact sf _ _ (by omega) (by omega)
    rw [right j (by omega)]
    exact fh _ _ (by omega) (by omega) (by omega)

end CutTools

open CutTools

variable [Fintype α] [DecidableEq α]

lemma few_cut_labels (G : SimpleGraph α) (hc : G.Connected) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A : Finset α) (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (length : G.path ≤ 2*k + 1)
    (U S : Finset α) (ua : U ⊆ A) (outside : Disjoint S U)
    (conn : ∀ T : Finset α, T ⊆ U → T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T)
    (low : ∀ v ∈ U, 10 ≤ (U.filter (G.Adj v)).card)
    (t : ℕ) (enough : 2*t + 20 ≤ k)
    (lost : ∀ v ∈ U, ((A \ U).filter (G.Adj v)).card ≤ t+1)
    (one : ∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y)
    (a b : α) (au : a ∈ U) (bu : b ∈ U)
    (Y : Finset α) (ys : Y ⊆ S)
    (breaks : ∀ y ∈ Y, ¬ ∃ V : Finset α, V ⊆ U \ U.filter (G.Adj y) ∧ a ∈ V ∧ b ∈ V ∧
      ∀ T : Finset α, T ⊆ V → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ V, G.Adj v w → w ∈ T) → V ⊆ T) :
    Y.card ≤ 4*t+40 := by
  classical
  by_contra small
  have count (T : Finset α) (tu : T ⊆ U)
      (hit : ∀ y ∈ Y, ∃ v ∈ T, G.Adj y v) : Y.card ≤ T.card := by
    let F (v : α) := Y.filter fun y => G.Adj y v
    have cover : Y ⊆ T.biUnion F := by
      intro y my
      obtain ⟨v,mv,e⟩ := hit y my
      exact mem_biUnion.mpr ⟨v,mv,mem_filter.mpr ⟨my,e⟩⟩
    have ub (v : α) (mv : v ∈ T) : (F v).card ≤ 1 := by
      apply card_le_one.mpr
      intro x mx y my
      obtain ⟨xY,ex⟩ := mem_filter.mp mx
      obtain ⟨yY,ey⟩ := mem_filter.mp my
      exact one v (tu mv) x (ys xY) y (ys yY) ex ey
    calc
      _ ≤ (T.biUnion F).card := card_le_card cover
      _ ≤ ∑ v ∈ T, (F v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ T, 1 := sum_le_sum ub
      _ = T.card := by simp
  obtain ⟨d,n,f,lip,src,dst,m,ed,rank⟩ := FewCut_geo G U conn a b au bu
  let Q := (range (n+1)).image f
  have mq (i : ℕ) (hi : i ≤ n) : f i ∈ Q :=
    mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have qu : Q ⊆ U := by
    intro v mv
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mv
    exact m i (Nat.le_of_lt_succ (mem_range.mp mi))
  have inj : ∀ v ∈ Q, ∀ w ∈ Q, d v = d w → v = w := by
    intro v mv w mw e
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mv
    obtain ⟨j,mj,rfl⟩ := mem_image.mp mw
    rw [rank _ (Nat.le_of_lt_succ (mem_range.mp mi)),
        rank _ (Nat.le_of_lt_succ (mem_range.mp mj))] at e
    exact congrArg f e
  have hits (y : α) (my : y ∈ Y) : ∃ v ∈ Q, G.Adj y v := by
    by_contra no
    let W := U \ U.filter (G.Adj y)
    have stay (i : ℕ) (hi : i ≤ n) : f i ∈ W :=
      mem_sdiff.mpr ⟨m i hi,fun x => no ⟨f i,mq i hi,(mem_filter.mp x).2⟩⟩
    obtain ⟨V,vw,av,cl,vc⟩ := FewCut_component G W a (src ▸ stay 0 (Nat.zero_le _))
    have inside (i : ℕ) (hi : i ≤ n) : f i ∈ V := by
      induction i with
      | zero => exact src.symm ▸ av
      | succ i ih => exact cl _ (ih (by omega)) _ (stay _ hi) (ed i hi)
    exact breaks y my ⟨V,vw,av,dst ▸ inside _ le_rfl,vc⟩
  have yc := count Q qu hits
  have yb : Y.card ≤ n+1 := yc.trans (card_image_le.trans (card_range _).le)
  have ex : ∃ y ∈ Y, ¬ G.Adj y a ∧ ¬ G.Adj y b := by
    by_contra no
    have tu : ({a,b} : Finset α) ⊆ U := by
      intro v mv
      rcases mem_insert.mp mv with rfl|mv
      · exact au
      · rw [mem_singleton.mp mv]
        exact bu
    have ub := count {a,b} tu (by
      intro y my
      by_cases e : G.Adj y a
      · exact ⟨a,mem_insert_self _ _,e⟩
      have ey : G.Adj y b := Classical.byContradiction fun n => no ⟨y,my,e,n⟩
      exact ⟨b,mem_insert_of_mem (mem_singleton_self _),ey⟩)
    have two : ({a,b} : Finset α).card ≤ 2 := by
      simpa using card_insert_le a ({b} : Finset α)
    omega
  obtain ⟨y,my,ya,yb'⟩ := ex
  have yu : y ∉ U := disjoint_left.mp outside (ys my)
  let W := U \ U.filter (G.Adj y)
  have aw : a ∈ W := mem_sdiff.mpr ⟨au,fun h => ya (mem_filter.mp h).2⟩
  have bw : b ∈ W := mem_sdiff.mpr ⟨bu,fun h => yb' (mem_filter.mp h).2⟩
  obtain ⟨C,cw,ac,cl,cc⟩ := FewCut_component G W a aw
  let D := W \ C
  have bd : b ∈ D := mem_sdiff.mpr ⟨bw,fun m => breaks y my ⟨C,cw,ac,m,cc⟩⟩
  have dl : ∀ v ∈ D, ∀ w ∈ W, G.Adj v w → w ∈ D := by
    intro v hv w hw e
    obtain ⟨vw,vc⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨hw,fun wc => vc (cl _ wc _ vw e.symm)⟩
  have each (x : α) (P : Finset α) (xp : x ∈ P) (xq : x ∈ Q) (pw : P ⊆ W)
      (closed : ∀ v ∈ P, ∀ w ∈ W, G.Adj v w → w ∈ P) :
      ∃ (p : ℕ) (g : ℕ → α), k-2*(t+8) ≤ p ∧ g 0 = x ∧
        (∀ i, i < p → G.Adj (g i) (g (i+1))) ∧
        (∀ i j, j ≤ p → i + 2 ≤ j → ¬ G.Adj (g i) (g j) ∧ g i ≠ g j) ∧
        (∀ i, 1 ≤ i → i ≤ p → g i ∈ P ∧ g i ∉ Q ∧
          ∀ z ∈ Q, z ≠ x → ¬ G.Adj z (g i)) := by
    let R := P.filter fun v => v ∉ Q ∧ ∀ z ∈ Q, z ≠ x → ¬ G.Adj z v
    have hr (w : α) : w ∈ R ↔ w ∈ P ∧ w ∉ Q ∧ ∀ z ∈ Q, z ≠ x → ¬ G.Adj z w :=
      mem_filter
    have ru : R ⊆ U := (filter_subset _ _).trans (pw.trans sdiff_subset)
    have xn : x ∉ R := fun m => ((hr _).mp m).2.1 xq
    obtain ⟨exR,lR⟩ := FewCut_avoid G thin U Q P R d lip qu inj x y xp xq yu
      (low x (qu xq)) pw closed hr
    have loss (v : α) (mv : v ∈ R) :
        ((A \ R).filter (G.Adj v)).card ≤ t+8 := by
      have sub : (A \ R).filter (G.Adj v) ⊆
          ((A \ U).filter (G.Adj v)) ∪ ((U \ R).filter (G.Adj v)) := by
        intro w mw
        obtain ⟨wr,e⟩ := mem_filter.mp mw
        obtain ⟨wa,wn⟩ := mem_sdiff.mp wr
        by_cases wu : w ∈ U
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨wu,wn⟩,e⟩))
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨wa,wu⟩,e⟩))
      have add := Nat.add_le_add (lost _ (ru mv)) (lR _ mv)
      exact (card_le_card sub).trans ((card_union_le _ _).trans add)
    obtain ⟨p,g,hp,start,e,s,inside⟩ :=
      FewCut_arm G hc thin I hi k A inc large minimal x R (ru.trans ua) xn exR (t+8)
        (by omega) loss
    exact ⟨p,g,hp,start,e,s,fun i l r => (hr _).mp (inside _ l r)⟩
  obtain ⟨p,g,hp,g0,eg,sg,mg⟩ := each a C ac (src ▸ mq 0 (Nat.zero_le _)) cw cl
  obtain ⟨q,h,hq,h0,eh,sh,mh⟩ := each b D bd (dst ▸ mq n le_rfl) sdiff_subset dl
  have skip (i j : ℕ) (top : j ≤ n) (gap : i+2 ≤ j) :
      ¬ G.Adj (f i) (f j) ∧ f i ≠ f j := by
    have u := rank i (by omega)
    have v := rank j top
    constructor
    · intro e
      have := lip _ (m i (by omega)) _ (m j top) e
      omega
    · intro e
      rw [e] at u
      omega
  have gf (i j : ℕ) (l : 1 ≤ i) (r : i ≤ p) (lo : 1 ≤ j) (up : j ≤ n) :
      ¬ G.Adj (g i) (f j) ∧ g i ≠ f j := by
    obtain ⟨_,nq,far⟩ := mg i l r
    have ne : f j ≠ a := by
      intro e
      have v := rank j up
      rw [e,← src,rank _ (Nat.zero_le _)] at v
      omega
    exact ⟨fun e => far _ (mq _ up) ne e.symm,fun e => nq (e.symm ▸ mq _ up)⟩
  have fh (i j : ℕ) (u : i < n) (lo : 1 ≤ j) (up : j ≤ q) :
      ¬ G.Adj (f i) (h j) ∧ f i ≠ h j := by
    obtain ⟨_,nq,far⟩ := mh j lo up
    have ne : f i ≠ b := by
      intro e
      have v := rank i u.le
      rw [e,← dst,rank _ le_rfl] at v
      omega
    exact ⟨far _ (mq _ u.le) ne,fun e => nq (e ▸ mq _ u.le)⟩
  have gh (i j : ℕ) (l : 1 ≤ i) (r : i ≤ p) (lo : 1 ≤ j) (up : j ≤ q) :
      ¬ G.Adj (g i) (h j) ∧ g i ≠ h j := by
    have gc := (mg i l r).1
    obtain ⟨hw,hn⟩ := mem_sdiff.mp (mh j lo up).1
    exact ⟨fun e => hn (cl _ gc _ hw e),fun e => hn (e ▸ gc)⟩
  have joined := FewCut_join G n p q f g h (g0.trans src.symm) (h0.trans dst.symm)
    ed skip eg sg eh sh gf fh gh
  omega

end

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma choose_components (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (hc : G.Connected) (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (length : G.path ≤ 2*k + 1)
    (t : ℕ) (ht : 25*t ≤ k) (U S : Finset α) (ua : U ⊆ A) (cu : C U U)
    (outside : Disjoint S U)
    (one : ∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y)
    (lost : ∀ v ∈ U, (D (A \ U) v).card ≤ t+1)
    (low : ∀ v ∈ U, 0.45*(k:ℝ) ≤ ((D U v).card : ℝ))
    (rest : ∀ y ∈ S, (U \ D U y).Nonempty) :
    ∃ V : α → Finset α, (∀ y ∈ S, C (U \ D U y) (V y)) ∧
      (∑ y ∈ S, ((U.card : ℝ) - (V y).card)) ≤ (4*(t:ℝ)+40)*U.card := by
  obtain ⟨_,un,_,conn⟩ := (cmp U U).mp cu
  have low' (v : α) (mv : v ∈ U) : 10 ≤ (U.filter (G.Adj v)).card := by
    rw [← grp]
    have big : (10000:ℝ) ≤ k := by exact_mod_cast hk
    have h : (10:ℝ) ≤ ((D U v).card : ℝ) := by linarith only [big,low v mv]
    exact_mod_cast h
  have lost' (v : α) (mv : v ∈ U) : ((A \ U).filter (G.Adj v)).card ≤ t+1 := by
    rw [← grp]
    exact lost v mv
  have bound : ((4*t+40 : ℕ) : ℝ) = 4*(t:ℝ)+40 := by norm_num
  rw [← bound]
  refine large_components G C cmp U S un (fun y => U \ D U y)
    (fun y my => ⟨sdiff_subset,rest y my⟩) (4*t+40) ?_
  intro a au b bu Y ys none
  apply few_cut_labels G hc thin I hi k A inc large minimal length U S ua outside conn
    low' t (by omega) lost' one a b au bu Y ys
  intro y my
  rintro ⟨V,vs,av,bv,connected⟩
  rw [← grp] at vs
  obtain ⟨W,ws,aw,closed,whole⟩ := CutTools.FewCut_component G _ a (vs av)
  -- W is closed in the remainder. Its intersection with V contains a,
  -- so connectedness forces every vertex of V, including b, into W.
  have sub : V ⊆ V ∩ W := by
    apply connected (V ∩ W) inter_subset_left ⟨a,mem_inter.mpr ⟨av,aw⟩⟩
    intro v mv w mw e
    exact mem_inter.mpr ⟨mw,closed v (mem_inter.mp mv).2 w (vs mw) e⟩
  exact none y my ⟨W,(cmp _ _).mpr ⟨ws,⟨a,aw⟩,closed,whole⟩,aw,(mem_inter.mp (sub bv)).2⟩

end

-- A state has an interior U, an active boundary S, and a depth t. Removing the neighbors of y in
-- S produces the next interiors.

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma start_states (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (hk : 4 ≤ k) (len : G.path = G.radius.toNat + k)
    (A : Finset α)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (wc : ∀ T : Finset α, ∃ J : α → Finset α,
      ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) ∧
      ∀ v ∈ A, ∑ a ∈ T, w v a ≤ ((J v ∩ T).card : ℝ))
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (conn : C A A) (near : ∀ a ∈ A, ∀ b ∈ A, G.dist a b ≤ 19)
    (has : ∀ v ∈ A, ∃ a ∈ A, G.Adj v a)
    (large : (k : ℝ)*A.card < M A A) :
    ∃ P : ℕ → Finset α → Finset α → Prop,
      (∃ U S, P 0 U S ∧ ((k : ℝ)-1)*U.card ≤ M U (U ∪ S)) ∧
      (∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card) ∧
      (∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V)) := by
  classical
  let P (t : ℕ) (U S : Finset α) : Prop :=
    U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧
    (∀ y ∈ S, (D U y).Nonempty) ∧
    (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
    ∃ x, (∀ v ∈ U, ¬ G.Adj x v ∧ x ≠ v) ∧ (∀ a ∈ S, G.Adj x a) ∧
    ∀ (f : ℕ → α) (n : ℕ), 3 ≤ n →
      ((∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) ∧
         ∀ i j, j < n → i + 2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) →
      f 0 = x → f 1 ∈ S → (∀ i, 2 ≤ i → i < n → f i ∈ U) → n+t ≤ k+20+2
  have group (T : Finset α) (y a : α) : a ∈ D T y ↔ a ∈ T ∧ G.Adj y a := by
    rw [grp,mem_filter]
  refine ⟨P,?_,?_,?_⟩
  · obtain ⟨x,xn,cap⟩ := early_root G hc k len A ((cmp _ _).mp conn).2.1 near has
    rw [mass] at large
    obtain ⟨U,S,ua,sa,cu,sn,act,lost,far,ns,sz⟩ :=
      start_piece G thin C cmp D grp L live w wb ws wn k hk A conn large x xn
    refine ⟨U,S,⟨ua,sa,cu,sn,act,lost,x,far,ns,?_⟩,by rwa [mass]⟩
    intro f n hn chain f0 f1 rest
    apply cap f n hn chain f0
    intro i one ip
    by_cases e : i = 1
    · subst i
      exact sa f1
    exact ua (rest i (by omega) ip)
  · rintro t U S ⟨ua,sa,cu,sn,act,lost,x,far,ns,cap⟩
    have outside : Disjoint S U := Finset.disjoint_left.mpr
      (fun v vs vu => (far v vu).1 (ns _ vs))
    refine ⟨ua,sa,cu,sn,outside,act,?_,lost,?_⟩
    · intro v vu a aS b bS av bv
      exact thin (far v vu).2 (ns a aS) av.symm (ns b bS) bv.symm
    obtain ⟨J,hJ,wt⟩ := wc (U ∪ S)
    have reach (T : Finset α) (tu : T ⊆ U) (tn : T.Nonempty)
        (cl : ∀ a ∈ T, ∀ b ∈ U, G.Adj a b → b ∈ T) :
        ∃ a ∈ S, ∃ b ∈ T, G.Adj a b := by
      obtain ⟨a,aS⟩ := sn
      obtain ⟨b,bD⟩ := act a aS
      obtain ⟨bu,e⟩ := (group U a b).mp bD
      exact ⟨a,aS,b,((cmp _ _).mp cu).2.2.2 T tu tn cl bu,e⟩
    have raw := Weight.terminal_sum G J hc thin hJ x S U (fun _ => k+20) t ns far reach cap
    have bound : (∑ v ∈ U, ((J v ∩ (U ∪ S)).card + t)) ≤ ∑ _v ∈ U, (k+20) := by
      exact le_trans (sum_le_sum fun v _ =>
        Nat.add_le_add_right (Nat.le_add_right _ (G.dist x v - 3)) t) raw
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bound
    have lift : (∑ v ∈ U, ((J v ∩ (U ∪ S)).card : ℝ)) + (U.card:ℝ)*t ≤
        (U.card:ℝ)*((k:ℝ)+20) := by exact_mod_cast bound
    rw [mass]
    apply le_trans (sum_le_sum fun v hv => wt v (ua hv))
    linarith only [lift]
  · rintro t U S ⟨ua,_,cu,_,act,lost,x,far,ns,cap⟩ y ys V cv
    obtain ⟨vs,vn,cl,reach⟩ := (cmp _ _).mp cv
    have vu : V ⊆ U := vs.trans sdiff_subset
    have du : D U y ⊆ U := fun a ha => ((group _ _ _).mp ha).1
    have hit : ∀ a ∈ D U y, G.Adj y a := fun a ha => ((group _ _ _).mp ha).2
    let T := L (D U y) V
    have td : T ⊆ D U y := fun a ha => ((live _ _ _).mp ha).1
    have fv (v : α) (mv : v ∈ V) : ¬ G.Adj y v ∧ y ≠ v := by
      exact ⟨fun e => (mem_sdiff.mp (vs mv)).2 ((group U y v).mpr ⟨vu mv,e⟩),
        fun eq => (far v (vu mv)).1 (eq ▸ ns _ ys)⟩
    have nt : T.Nonempty := by
      by_contra no
      have all := ((cmp _ _).mp cu).2.2.2 V vu vn (by
        intro v mv b bu e
        by_cases m : b ∈ D U y
        · exact (no ⟨b,(live _ _ _).mpr ⟨m,v,(group _ _ _).mpr ⟨mv,e.symm⟩⟩⟩).elim
        exact cl v mv b (mem_sdiff.mpr ⟨bu,m⟩) e)
      obtain ⟨a,ad⟩ := act y ys
      exact (mem_sdiff.mp (vs (all (du ad)))).2 ad
    refine ⟨vu.trans ua,(td.trans du).trans ua,
      (cmp V V).mpr ⟨Subset.rfl,vn,fun _ _ _ m _ => m,reach⟩,nt,
      fun a ha => ((live _ _ _).mp ha).2,?_,y,fv,fun a ha => hit a (td ha),?_⟩
    · intro v mv
      have sub : D (A \ V) v ⊆ D (A \ U) v ∪ D (D U y) v := by
        intro b hb
        obtain ⟨sb,e⟩ := (group _ _ _).mp hb
        obtain ⟨ba,nb⟩ := mem_sdiff.mp sb
        by_cases h : b ∈ U
        · exact mem_union_right _ ((group _ _ _).mpr
            ⟨Classical.byContradiction fun m => nb (cl v mv b (mem_sdiff.mpr ⟨h,m⟩) e),e⟩)
        exact mem_union_left _ ((group _ _ _).mpr ⟨mem_sdiff.mpr ⟨ba,h⟩,e⟩)
      have small : (D (D U y) v).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ad,ea⟩ := (group _ _ _).mp ha
        obtain ⟨bd,eb⟩ := (group _ _ _).mp hb
        exact thin (fv v mv).2 (hit a ad) ea (hit b bd) eb
      exact (card_le_card sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add (lost v (vu mv)) small))
    · intro f n hn chain f0 f1 rest
      exact (Weight.terminal_drop G (H := fun _ => k+20) (m := t)
        far ns ys du hit cap).2 f n hn chain f0 (td f1) (fun i il ir => vs (rest i il ir))

end

section
variable {α : Type}

lemma sums_switch (w : α → α → ℝ) (ws : ∀ v a, w v a = w a v)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (U T : Finset α) : M U T = M T U := by
  rw [mass,mass,sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => ws v a

lemma weight_apart (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (p : α) (U : Finset α) (pu : p ∉ U) (Y : Finset α) (ys : Y ⊆ U)
    (near : ∀ v ∈ Y, G.Adj p v) : M U Y ≤ U.card ∧ M Y Y ≤ Y.card := by
  have bound (T : Finset α) (tu : T ⊆ U) : M T Y ≤ T.card := by
    rw [mass]
    calc
      _ ≤ ∑ _v ∈ T, (1:ℝ) := by
        apply sum_le_sum
        intro v vt
        apply (degree_majorant G w wb wn v Y).trans
        have one : (Y.filter (G.Adj v)).card ≤ 1 := by
          apply card_le_one.mpr
          intro a ma b mb
          obtain ⟨ay,ea⟩ := mem_filter.mp ma
          obtain ⟨by',eb⟩ := mem_filter.mp mb
          exact thin (show p ≠ v from fun eq => pu (eq.symm ▸ tu vt)) (near _ ay) ea
            (near _ by') eb
        exact_mod_cast one
      _ = _ := by simp
  exact ⟨bound U Subset.rfl,bound Y ys⟩

variable [DecidableEq α]

lemma group_totals (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (U S : Finset α) (dis : Disjoint S U)
    (one : ∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y)
    (l : ℝ) (wl : ∀ v ∈ U, l ≤ ∑ a ∈ U, w v a) :
    (M U (U ∪ S) = M U U + M U S) ∧
    0 ≤ M U S ∧ M U S ≤ (∑ y ∈ S, ((D U y).card : ℝ)) ∧
    (∑ y ∈ S, ((D U y).card : ℝ)) ≤ (U.card : ℝ) ∧
    (∑ y ∈ S, M (D U y) U) + l * ((U.card : ℝ) - (∑ y ∈ S, ((D U y).card : ℝ))) ≤ M U U ∧
    ∀ y ∈ S, M (D U y) U ≤ U.card := by
  classical
  have group (y v : α) : v ∈ D U y ↔ v ∈ U ∧ G.Adj y v := by
    rw [grp,mem_filter]
  have pair : Set.PairwiseDisjoint (S : Set α) (D U) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v va vb
    obtain ⟨vu,ea⟩ := (group a v).mp va
    exact ne (one v vu a ha b hb ea ((group b v).mp vb).2)
  let B := S.biUnion (D U)
  have bu : B ⊆ U := by
    intro v hv
    obtain ⟨y,_,vy⟩ := mem_biUnion.mp hv
    exact ((group y v).mp vy).1
  have card : (B.card : ℝ) = ∑ y ∈ S, ((D U y).card : ℝ) := by
    unfold B
    rw [card_biUnion pair,Nat.cast_sum]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [mass,sum_union dis.symm,sum_add_distrib]
  · rw [mass]
    exact sum_nonneg (fun v _ => sum_nonneg (fun a _ => (wb v a).1))
  · rw [sums_switch w ws M mass U S,mass]
    apply sum_le_sum
    intro y _
    rw [grp]
    exact degree_majorant G w wb wn y U
  · rw [← card]
    exact Nat.cast_le.mpr (card_le_card bu)
  · have eq : (∑ y ∈ S, M (D U y) U) = ∑ v ∈ B, ∑ a ∈ U, w v a := by
      simp only [mass,B,sum_biUnion pair]
    rw [eq,← card,mass]
    have low : l * ((U.card : ℝ) - B.card) ≤ ∑ v ∈ U \ B, ∑ a ∈ U, w v a := by
      have size : ((U \ B).card : ℝ) + B.card = U.card := by
        exact_mod_cast card_sdiff_add_card_eq_card bu
      have h := sum_le_sum (s := U \ B) fun v hv => wl v (mem_sdiff.mp hv).1
      rw [sum_const,nsmul_eq_mul] at h
      rw [show (U.card : ℝ) - B.card = ((U \ B).card : ℝ)
        from (eq_sub_of_add_eq size).symm, mul_comm]
      exact h
    rw [← sum_sdiff bu (f := fun v => ∑ a ∈ U, w v a),add_comm]
    exact add_le_add low le_rfl
  · intro y ys
    have n : y ∉ U := Finset.disjoint_left.mp dis ys
    rw [sums_switch w ws M mass (D U y) U]
    exact (weight_apart G thin w wb wn M mass y U n (D U y)
      (fun v hv => ((group y v).mp hv).1) (fun v hv => ((group y v).mp hv).2)).1

end

-- Compare the change in mean deficit with the mass removed at a boundary vertex, even when the
-- interior splits.

section
variable {α : Type} [DecidableEq α]
lemma cut_balance (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (U : Finset α) (y : α) (yu : y ∉ U)
    (B T : Finset α) (group : B = D U y) (rest : T = U \ B) (tn : T.Nonempty)
    (μ q F : ℝ) (total : M U U = μ*U.card - q)
    (defF : F = M B U - (μ-1)*B.card)
    (x : Finset α → ℝ) (rate : ∀ V, C T V →
      (μ-1-x V)*V.card = M V (V ∪ L B V)) :
    (∀ V, C T V → M B U - ((U.card : ℝ) - V.card) ≤ M V (L B V) ∧
      M V (L B V) ≤ M B U) ∧
    (C T T → x T*T.card = F-U.card+q) ∧
    (∀ e : ℝ, (∀ V, C T V → -e ≤ x V) →
      0 ≤ F-U.card+q+e*T.card ∧
      ∀ V, C T V → (x V+e)*V.card ≤ F-U.card+q+e*T.card) ∧
    (∀ h : ℝ, F+q-M B U ≤ h*T.card →
      ∃ V, C T V ∧ (x V+1-h)*V.card ≤ M V (L B V)) := by
  have bu : B ⊆ U := by rw [group,grp]; exact filter_subset _ _
  have tu : T ⊆ U := by rw [rest]; exact sdiff_subset
  have card : (T.card : ℝ) + B.card = U.card := by
    rw [rest]
    exact_mod_cast card_sdiff_add_card_eq_card bu
  have bound (V : Finset α) (vu : V ⊆ U) :
      M B U - ((U.card : ℝ) - V.card) ≤ M V B ∧ M V B ≤ M B U := by
    have eq : M (U \ V) B + M V B = M B U := by
      rw [sums_switch w ws M mass B U]
      simp only [mass,sum_sdiff vu]
    have bot : 0 ≤ M (U \ V) B := by
      rw [mass]
      exact sum_nonneg fun v _ => sum_nonneg fun a _ => (wb v a).1
    have top : M (U \ V) B ≤ ((U \ V).card : ℝ) := by
      rw [mass]
      calc
        _ ≤ ∑ _v ∈ U \ V, (1:ℝ) := by
          apply sum_le_sum
          intro v hv
          apply (degree_majorant G w wb wn v B).trans
          have cv : (B.filter (G.Adj v)).card ≤ 1 := by
            apply card_le_one.mpr
            intro a ha b hb
            obtain ⟨ma,ea⟩ := mem_filter.mp ha
            obtain ⟨mb,eb⟩ := mem_filter.mp hb
            rw [group,grp] at ma mb
            have ne : y ≠ v := fun h => yu (h.symm ▸ (mem_sdiff.mp hv).1)
            exact thin ne (mem_filter.mp ma).2 ea (mem_filter.mp mb).2 eb
          exact_mod_cast cv
        _ = _ := by simp
    have sub : ((U \ V).card : ℝ) + V.card = U.card := by
      exact_mod_cast card_sdiff_add_card_eq_card vu
    constructor <;> linarith only [top,sub,eq,bot]
  have rem (V : Finset α) : M V (L B V) = M V B := by
    simp only [mass]
    apply sum_congr rfl
    intro v hv
    apply sum_subset (fun a ha => ((live B V a).mp ha).1)
    intro a ha no
    apply wn
    intro h
    apply no
    apply (live _ _ _).mpr
    rw [grp]
    exact ⟨ha,v,mem_filter.mpr ⟨hv,h.symm⟩⟩
  have rate' (V : Finset α) (cv : C T V) :
      (μ-1-x V)*V.card = M V U := by
    rw [rate V cv,mass,mass]
    exact sum_congr rfl fun v hv =>
      (active_rows G C cmp D grp L live w wn U B V bu (rest ▸ cv) v hv).symm
  have addT : M T U + M B U = M U U := by
    rw [rest]
    simp only [mass,sum_sdiff bu]
  have main : (μ-1)*T.card - M T U = F-U.card+q := by
    linarith only [total,defF,addT,card,congrArg (fun n => μ*n) card]
  refine ⟨?_,?_,?_,?_⟩
  · intro V cv
    rw [rem]
    exact bound V (((cmp _ _).mp cv).1.trans tu)
  · intro ct
    linarith only [rate' T ct,main]
  · intro e floorX
    let f := fun v => (μ-1+e) - ∑ a ∈ U, w v a
    have eq (V : Finset α) : (∑ v ∈ V, f v) = (μ-1+e)*V.card - M V U := by
      simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,mass,mul_comm]
    have sumV (V : Finset α) (cv : C T V) : (∑ v ∈ V, f v) = (x V+e)*V.card := by
      rw [eq,← rate' V cv]
      ring
    have sumT : (∑ v ∈ T, f v) = F-U.card+q+e*T.card := by
      rw [eq,← main]
      ring
    have pos (V : Finset α) (cv : C T V) : 0 ≤ ∑ v ∈ V, f v := by
      rw [sumV V cv]
      exact mul_nonneg (by linarith only [floorX V cv]) (Nat.cast_nonneg _)
    rw [← sumT]
    refine ⟨component_sum G C cmp T T Subset.rfl (fun _ _ _ h _ => h) f
      (fun V cv _ => pos V cv),?_⟩
    intro V cv
    obtain ⟨vt,_,cl,_⟩ := (cmp T V).mp cv
    have lower := component_sum G C cmp T (T \ V) sdiff_subset (by
      intro v hv a ha e'
      exact mem_sdiff.mpr ⟨ha,fun va => (mem_sdiff.mp hv).2
        (cl a va v (mem_sdiff.mp hv).1 e'.symm)⟩) f (fun W cw _ => pos W cw)
    rw [← sumV V cv,← sum_sdiff vt (f := f)]
    exact le_add_of_nonneg_left lower
  · intro h hh
    let f := fun v => (∑ a ∈ U, w v a) + (∑ a ∈ B, w v a) - (μ-h)
    have eq (V : Finset α) :
        (∑ v ∈ V, f v) = M V U + M V B - (μ-h)*V.card := by
      simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,mass,mul_comm]
      ring
    have ht : 0 ≤ ∑ v ∈ T, f v := by
      rw [eq]
      linarith only [main,hh,(bound T tu).1]
    obtain ⟨V,cv,p⟩ := component_rich G C cmp T tn f ht
    refine ⟨V,cv,?_⟩
    rw [eq,← rate' V cv] at p
    rw [rem]
    linarith only [p]

end

-- Collect the estimates used at each shallow state. The function r measures the deficit from the
-- depth-dependent upper bound.

section
variable {α : Type} [DecidableEq α]
lemma state_bounds (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (t : ℕ) (U S : Finset α) (pu : P t U S) (ht : 25*t ≤ k)
    (m : ℝ) (me : m = (k:ℝ)+20-t-r t U S) (F : α → ℝ)
    (defF : ∀ y ∈ S, F y = M (D U y) U - (m-1)*(D U y).card) :
    (0 ≤ r t U S) ∧ 0 < (U.card : ℝ) ∧
    (∀ v ∈ U, 0.45*(k:ℝ) ≤ ((D U v).card : ℝ)) ∧
    (∀ z, ((D U z).card : ℝ)*k ≤ 3*(U.card : ℝ)) ∧
    (∑ v ∈ U, ((D U v).card : ℝ)) ≤ 2*(k:ℝ)*U.card ∧
    0.19*(k:ℝ)^2 ≤ (U.card : ℝ) ∧
    (2 ≤ m → (m-2)^2 ≤ (U.card : ℝ)) ∧
    0 ≤ M U S ∧ M U S ≤ (∑ y ∈ S, ((D U y).card : ℝ)) ∧
    (∑ y ∈ S, ((D U y).card : ℝ)) ≤ (U.card : ℝ) ∧
    (∑ y ∈ S, M (D U y) U) + 0.45*(k:ℝ) *
      ((U.card : ℝ) - (∑ y ∈ S, ((D U y).card : ℝ))) ≤ m*U.card - M U S ∧
    (∀ y ∈ S, (0 ≤ M (D U y) U ∧ M (D U y) U ≤ U.card ∧
      M (D U y) U * k ≤ 3*(U.card : ℝ)*(D U y).card)) ∧
    (∀ y ∈ S, (U \ D U y).Nonempty ∧
      (((U \ D U y).card : ℝ) + (D U y).card = U.card) ∧
      0.999 * (U.card : ℝ) ≤ ((U \ D U y).card : ℝ)) ∧
    ∀ y ∈ S, ∀ T, T = U \ D U y →
      let x := fun V => r (t+1) V (L (D U y) V) - r t U S
      (∀ V, C T V → M (D U y) U - ((U.card : ℝ)-V.card) ≤ M V (L (D U y) V) ∧
        M V (L (D U y) V) ≤ M (D U y) U) ∧
      (C T T → x T*T.card = F y-U.card+M U S) ∧
      (∀ e : ℝ, (∀ V, C T V → -e ≤ x V) →
        0 ≤ F y-U.card+M U S+e*T.card ∧
        ∀ V, C T V → (x V+e)*V.card ≤ F y-U.card+M U S+e*T.card) ∧
      (∀ h : ℝ, F y+M U S-M (D U y) U ≤ h*T.card →
        ∃ V, C T V ∧ (x V+1-h)*V.card ≤ M V (L (D U y) V)) := by
  obtain ⟨ua,sa,cu,sn,dis,_,one,lost,upper⟩ := info t U S pu
  have un := ((cmp _ _).mp cu).2.1
  have strict : U ⊂ A := by
    obtain ⟨y,hy⟩ := sn
    exact ⟨ua,fun bad => Finset.disjoint_left.mp dis hy (bad (sa hy))⟩
  have np : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr un)
  have kp : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have mu : m*U.card = M U (U ∪ S) := by rw [me,sl]
  have nonneg : 0 ≤ r t U S := by
    apply le_of_mul_le_mul_right _ np
    linarith only [sl t U S,upper]
  obtain ⟨wl,low,maxD,degree,size⟩ :=
    interior_estimates G thin w wb wn M mass D grp k hk A minA posA subA t ht U strict un lost
  obtain ⟨total,pos,part,tot,budget,rows⟩ :=
    group_totals G thin w wb ws wn M mass D grp U S dis one (0.45*k) wl
  have internal : M U U = m*U.card - M U S := by linarith only [mu,total]
  rw [internal] at budget
  have rest (y : α) (_ : y ∈ S) :
      (U \ D U y).Nonempty ∧ (((U \ D U y).card : ℝ) + (D U y).card = U.card) ∧
      0.999 * (U.card : ℝ) ≤ ((U \ D U y).card : ℝ) := by
    have sub : D U y ⊆ U := by rw [grp]; exact filter_subset _ _
    have card : ((U \ D U y).card : ℝ) + (D U y).card = U.card := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    have lo : 0.999 * (U.card : ℝ) ≤ ((U \ D U y).card : ℝ) := by
      linarith only [maxD y,card,mul_le_mul_of_nonneg_left kp
        (Nat.cast_nonneg (α := ℝ) (D U y).card),np]
    have nn : 0 < ((U \ D U y).card : ℝ) := by linarith only [lo,np]
    exact ⟨card_pos.mp (Nat.cast_pos.mp nn),card,lo⟩
  refine ⟨nonneg,np,low,maxD,degree,size,?_,pos,part,tot,budget,?_,rest,?_⟩
  · intro hm
    exact size_from_mean G thin w wb wn U S un one m hm (by rw [mu,mass])
  · intro y hy
    refine ⟨?_,rows y hy,?_⟩
    · rw [mass]
      exact sum_nonneg fun v _ => sum_nonneg fun a _ => (wb v a).1
    rw [mass,sum_mul]
    calc
      _ ≤ ∑ _v ∈ D U y, 3*(U.card : ℝ) := by
        apply sum_le_sum
        intro v _
        apply le_trans (mul_le_mul_of_nonneg_right
          (degree_majorant G w wb wn v U) (Nat.cast_nonneg _))
        simpa only [grp] using maxD v
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  · intro y hy T eq
    refine cut_balance G thin C cmp D grp L live w wb ws wn M mass U y
      (Finset.disjoint_left.mp dis hy) (D U y) T rfl eq
      (by rw [eq]; exact (rest y hy).1) m (M U S) (F y) internal (defF y hy)
      (fun V => r (t+1) V (L (D U y) V) - r t U S) ?_
    intro V _
    rw [← sl (t+1) V (L (D U y) V),me,Nat.cast_add,Nat.cast_one]
    ring

end

-- Separate states with at least 0.75k boundary vertices from the rest.

section
lemma finite_loss_split {β : Type} (S : Finset β) (sn : S.Nonempty) (k N μ q η : ℝ)
    (hk : 10000 ≤ k) (lo : 0.96*k ≤ μ-1) (up : μ ≤ 1.001*k)
    (d A F : β → ℝ)
    (pos : 0 ≤ q) (part : q ≤ ∑ y ∈ S, d y) (total : (∑ y ∈ S, d y) ≤ N)
    (rows : ∀ y ∈ S, A y ≤ N)
    (budget : (∑ y ∈ S, A y) + 0.45*k*(N - ∑ y ∈ S, d y) ≤ μ*N - q)
    (defF : ∀ y ∈ S, F y = A y - (μ-1)*d y)
    (floorF : ∀ y ∈ S, N-q-η*N ≤ F y) :
    ((∑ y ∈ S, F y) ≤ S.card * (N-q)) ∧
    ((S.card : ℝ) < 0.75*k → (∑ y ∈ S, d y) ≤ 4*η*N) ∧
    (0.75*k ≤ (S.card : ℝ) → (1-4*η)*N ≤ q) := by
  let s : ℝ := S.card
  let B := ∑ y ∈ S, d y
  let Z := ∑ y ∈ S, F y
  have sp : 0 < s := Nat.cast_pos.mpr (card_pos.mpr sn)
  have bp : 0 ≤ B := pos.trans part
  have np : q ≤ N := part.trans total
  have eq : Z = (∑ y ∈ S, A y) - (μ-1)*B := by
    unfold Z B
    rw [sum_congr rfl defF,sum_sub_distrib,← mul_sum]
  have f : s * (N-q-η*N) ≤ Z := by
    have hh := sum_le_sum floorF
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh
  rcases lt_or_ge s (0.75*k) with small|large
  · have ub : (∑ y ∈ S, A y) ≤ s * N := by
      have hh := sum_le_sum rows
      rw [sum_const,nsmul_eq_mul] at hh
      exact hh
    have gap : 1.25*s ≤ μ-1 := by linarith only [lo,hk,small]
    have drop : Z + 0.25*s*B ≤ s*(N-q) := by
      linarith only [eq,ub,mul_le_mul_of_nonneg_right gap bp,
        mul_le_mul_of_nonneg_left (show q ≤ B from part) sp.le]
    refine ⟨by change Z ≤ s*(N-q); linarith only [drop,mul_nonneg sp.le bp],?_,
      fun h => (not_le_of_gt small h).elim⟩
    intro _
    apply le_of_mul_le_mul_left _ sp
    change s * B ≤ _
    linarith only [f,drop]
  · have gap : μ-0.45*k ≤ 0.75*s := by linarith only [up,large,hk]
    have sd : 1 ≤ 0.75*s := by linarith only [large,hk]
    change (∑ y ∈ S, A y) + 0.45*k*(N-B) ≤ μ*N - q at budget
    have drop : Z + 0.25*s*(N-q) ≤ s*(N-q) := by
      linarith only [eq,budget,mul_le_mul_of_nonneg_right gap
        (show 0 ≤ N-B from sub_nonneg.mpr total),
        mul_le_mul_of_nonneg_right sd (show 0 ≤ B-q from sub_nonneg.mpr part)]
    refine ⟨by change Z ≤ s*(N-q); linarith only [drop,mul_nonneg sp.le (sub_nonneg.mpr np)],
      fun h => (not_lt_of_ge large h).elim,?_⟩
    intro _
    apply le_of_mul_le_mul_left _ sp
    linarith only [f,drop]

lemma finite_light_loss (k N μ η d A F : ℝ)
    (hk : 10000 ≤ k) (np : 0 < N) (lo : 0.96*k ≤ μ-1)
    (ep : 0 ≤ η) (small : η ≤ 0.02)
    (maxA : A ≤ N) (hit : A*k ≤ 3*N*d)
    (defF : F = A - (μ-1)*d) (bd : 0 ≤ d) (floorF : (1-5*η)*N ≤ F) :
    (1-5*η)*N ≤ A ∧ d*k ≤ 5.25*η*N ∧ k^2 ≤ 20*η*N := by
  have kp : 0 < k := by linarith
  have lo' : 0 ≤ μ-1 := by linarith
  have ca : (1-5*η)*N ≤ A := by
    linarith only [floorF,defF,mul_nonneg lo' bd]
  have cd : d*k ≤ 5.25*η*N := by
    linarith only [mul_le_mul_of_nonneg_right lo bd,defF,maxA,floorF,mul_nonneg ep np.le]
  have am : 0.9*N ≤ A := by linarith only [ca,mul_le_mul_of_nonneg_right small np.le,np]
  have b : 0.9*N*k ≤ 3*N*d := (mul_le_mul_of_nonneg_right am kp.le).trans hit
  refine ⟨ca,cd,?_⟩
  apply le_of_mul_le_mul_left _ np
  linarith only [mul_le_mul_of_nonneg_right b kp.le,mul_le_mul_of_nonneg_left cd np.le,
    mul_nonneg ep (sq_nonneg N)]

variable {α : Type} [DecidableEq α]
lemma finite_state_split (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (t : ℕ) (U S : Finset α) (pu : P t U S) (ht : 25*t ≤ k)
    (m : ℝ) (me : m = (k:ℝ)+20-t-r t U S) (F : α → ℝ)
    (defF : ∀ y ∈ S, F y = M (D U y) U - (m-1)*(D U y).card)
    (lo : 0.96*(k:ℝ) ≤ m-1) (up : m ≤ 1.001*(k:ℝ))
    (e : ℝ) (ep : 0 ≤ e) (es : e ≤ 0.02)
    (floorX : ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      -e ≤ r (t+1) V (L (D U y) V) - r t U S) :
    (∀ y ∈ S, (U.card : ℝ) - M U S - e*U.card ≤ F y) ∧
    ((∑ y ∈ S, F y) ≤ (S.card : ℝ)*((U.card : ℝ)-M U S)) ∧
    (0.75*(k:ℝ) ≤ (S.card : ℝ) → (1-4*e)*U.card ≤ M U S) ∧
    ((S.card : ℝ) < 0.75*(k:ℝ) → M U S ≤ 4*e*U.card ∧ (k:ℝ)^2 ≤ 20*e*U.card ∧
      ∀ y ∈ S, (1-5*e)*U.card ≤ M (D U y) U ∧ ((D U y).card : ℝ)*k ≤ 5.25*e*U.card) := by
  obtain ⟨_,np,_,_,_,_,_,pos,part,tot,budget,rows,_,flow⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m me F defF
  have sn := (info t U S pu).2.2.2.1
  have kp : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have floorF (y : α) (hy : y ∈ S) : (U.card : ℝ) - M U S - e*U.card ≤ F y := by
    have h := ((flow y hy _ rfl).2.2.1 e (floorX y hy)).1
    have small : ((U \ D U y).card : ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    linarith only [h,mul_le_mul_of_nonneg_left small ep]
  obtain ⟨allF,small,big⟩ := finite_loss_split S sn k U.card m (M U S) e kp lo up
    (fun y => ((D U y).card : ℝ)) (fun y => M (D U y) U) F pos part tot
    (fun y hy => (rows y hy).2.1) budget defF floorF
  refine ⟨floorF,allF,big,?_⟩
  intro h
  have mx := part.trans (small h)
  have aux (y : α) (hy : y ∈ S) :=
    finite_light_loss k U.card m e (D U y).card (M (D U y) U) (F y)
      kp np lo ep es (rows y hy).2.1 (rows y hy).2.2 (defF y hy)
      (Nat.cast_nonneg _) (by linarith only [floorF y hy,mx])
  obtain ⟨v,hv⟩ := sn
  exact ⟨mx,(aux v hv).2.2,fun y hy => ⟨(aux y hy).1,(aux y hy).2.1⟩⟩

end

section
variable {α : Type} [DecidableEq α]

lemma minimize_states (A : Finset α)
    (P : ℕ → Finset α → Finset α → Prop)
    (sub : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A)
    (t₀ : ℕ) (U₀ S₀ : Finset α) (init : P t₀ U₀ S₀)
    (k : ℕ) (ht : 25*t₀ ≤ k) (J : ℕ → Finset α → Finset α → ℝ) :
    ∃ t U S, P t U S ∧ t₀ ≤ t ∧ 25*t ≤ k ∧ U ⊆ U₀ ∧ J t U S ≤ J t₀ U₀ S₀ ∧
      ∀ u V T, P u V T → t₀ ≤ u → 25*u ≤ k → V ⊆ U₀ → J t U S ≤ J u V T := by
  classical
  let states := ((range (k+1)).product (A.powerset.product A.powerset)).filter
    (fun s => P s.1 s.2.1 s.2.2 ∧ t₀ ≤ s.1 ∧ 25*s.1 ≤ k ∧ s.2.1 ⊆ U₀)
  have mem_states (u : ℕ) (V T : Finset α) :
      (u, V, T) ∈ states ↔ P u V T ∧ t₀ ≤ u ∧ 25*u ≤ k ∧ V ⊆ U₀ := by
    constructor
    · intro h
      exact (mem_filter.mp h).2
    · rintro ⟨hP, hl, hu, hV⟩
      obtain ⟨vA, tA⟩ := sub u V T hP
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_product.mpr ⟨mem_powerset.mpr vA, mem_powerset.mpr tA⟩⟩, hP, hl, hu, hV⟩
  have start : (t₀, U₀, S₀) ∈ states :=
    (mem_states t₀ U₀ S₀).mpr ⟨init, le_rfl, ht, Subset.rfl⟩
  obtain ⟨s, hs, best⟩ := states.exists_min_image (fun s => J s.1 s.2.1 s.2.2)
    ⟨(t₀, U₀, S₀), start⟩
  rcases s with ⟨t, U, S⟩
  obtain ⟨hp, hl, hu, hU⟩ := (mem_states t U S).mp hs
  exact ⟨t, U, S, hp, hl, hu, hU, best _ start,
    fun u V T hP h₁ h₂ hV => best _ ((mem_states u V T).mpr ⟨hP, h₁, h₂, hV⟩)⟩

lemma no_split (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (U : Finset α) (y : α) (yu : y ∉ U) (T : Finset α) (rest : T = U \ D U y)
    (tn : T.Nonempty) (low : ∀ v ∈ U, 2 ≤ (D U v).card)
    (big : ∀ V, C T V → (U.card : ℝ) < 2*V.card) :
    C T T ∧ L (D U y) T = D U y := by
  classical
  have t_sub : T ⊆ U := by rw [rest]; exact sdiff_subset
  obtain ⟨V, cv, _⟩ := component_rich G C cmp T tn (fun _ => 0) (by simp)
  obtain ⟨vt, _, closed, _⟩ := (cmp T V).mp cv
  have full : V = T := by
    by_contra diff
    have left : (T \ V).Nonempty := sdiff_nonempty.mpr (fun h => diff (Subset.antisymm vt h))
    obtain ⟨W, cw, _⟩ := component_rich G C cmp (T \ V) left (fun _ => 0) (by simp)
    obtain ⟨w_sub, wn, wc, connected⟩ := (cmp (T \ V) W).mp cw
    have complete : C T W := by
      refine (cmp T W).mpr ⟨w_sub.trans sdiff_subset, wn, ?_, connected⟩
      intro v hv w hw e
      have hv' := mem_sdiff.mp (w_sub hv)
      exact wc v hv w (mem_sdiff.mpr ⟨hw, fun h => hv'.2 (closed w h v hv'.1 e.symm)⟩) e
    have dis : Disjoint V W := Finset.disjoint_left.mpr
      (fun z zv zw => (mem_sdiff.mp (w_sub zw)).2 zv)
    have union : V ∪ W ⊆ U :=
      union_subset (vt.trans t_sub) ((w_sub.trans sdiff_subset).trans t_sub)
    have bound := card_le_card union
    rw [card_union_of_disjoint dis] at bound
    have real_bound : (V.card : ℝ) + W.card ≤ (U.card : ℝ) := by exact_mod_cast bound
    linarith only [big V cv, big W complete, real_bound]
  rw [full] at cv
  refine ⟨cv, ?_⟩
  have group_mem (x v : α) : v ∈ D U x ↔ v ∈ U ∧ G.Adj x v := by rw [grp, mem_filter]
  ext z
  rw [live]
  refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
  have zU := ((group_mem y z).mp hz).1
  have ne : z ≠ y := fun e => yu (e ▸ zU)
  by_contra empty
  have all : D U z ⊆ D U y := by
    intro v hv
    obtain ⟨vU, ezv⟩ := (group_mem z v).mp hv
    by_contra out
    have vT : v ∈ T := by rw [rest]; exact mem_sdiff.mpr ⟨vU, out⟩
    apply empty
    refine ⟨v, ?_⟩
    rw [grp]
    exact mem_filter.mpr ⟨vT, ezv⟩
  have one : (D U z).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    exact thin ne ((group_mem z v).mp hv).2 ((group_mem y v).mp (all hv)).2
      ((group_mem z w).mp hw).2 ((group_mem y w).mp (all hw)).2
  have at_least_two := low z zU
  omega

end

-- Scalar comparisons for the second minimum, including the estimate that prevents a
-- split.

section
lemma finite_guard (k t₀ t N₀ N r₀ r β E : ℝ)
    (hk : 10^10 ≤ k) (b : β = 1/10^6)
    (t0 : 0 ≤ t₀) (t0' : t₀ ≤ 710000) (later : t₀ ≤ t)
    (initial : 0.9997*k^2 ≤ N₀) (size : N ≤ N₀) (endN : N₀ ≤ 1.6*k^2)
    (low : 0 ≤ r) (high : r₀ ≤ 22) (es : E ≤ 0.02)
    (near : k*r + β*max (0.55*(t-t₀)*k) (1.012*k^2-N-1.30*(t-t₀)*k) ≤
      k*r₀ + β*max 0 (1.012*k^2-N₀) + E*k) :
    r ≤ 0.016*β*k ∧ t-t₀ ≤ 0.03*k ∧ 25*(t+1) ≤ k ∧
    0.969*k ≤ k+20-t ∧ k+20-t ≤ 1.000001*k ∧ 0.96*k ≤ k+20-t-r-1 ∧ N ≤ 1.6*k^2 := by
  norm_num at hk
  have kp : 0 < k := by linarith only [hk]
  have βp : 0 < β := by rw [b]; norm_num
  have βle : β ≤ 0.001 := by rw [b]; norm_num
  let current := max (0.55*(t-t₀)*k) (1.012*k^2-N-1.30*(t-t₀)*k)
  let start := max 0 (1.012*k^2-N₀)
  have first_le : 0.55*(t-t₀)*k ≤ current := le_max_left _ _
  have start_le : start ≤ 0.0123*k^2 := by
    apply max_le
    · exact mul_nonneg (by norm_num) (sq_nonneg k)
    · linarith only [initial]
  have allowance : r₀+E ≤ 0.0037*β*k := by
    rw [b]
    norm_num
    linarith only [hk, high, es]
  change k*r + β*current ≤ k*r₀ + β*start + E*k at near
  have combined : k*r+β*(0.55*(t-t₀)*k) ≤ 0.016*β*k^2 := by
    have lower := mul_le_mul_of_nonneg_left first_le βp.le
    have upper := mul_le_mul_of_nonneg_left start_le βp.le
    have extra := mul_le_mul_of_nonneg_right allowance kp.le
    linarith only [near, lower, upper, extra]
  have cancelled : r + β*(0.55*(t-t₀)) ≤ 0.016*β*k := by
    apply (mul_le_mul_iff_right₀ kp).mp
    linarith only [combined]
  have depth_nn : 0 ≤ β*(0.55*(t-t₀)) :=
    mul_nonneg βp.le (mul_nonneg (by norm_num) (sub_nonneg.mpr later))
  have r_limit : r ≤ 0.016*β*k := by linarith only [cancelled, depth_nn]
  have depth : t-t₀ ≤ 0.03*k := by
    apply (mul_le_mul_iff_right₀ βp).mp
    linarith only [cancelled, low, mul_nonneg βp.le kp.le]
  have base_depth : t₀+1 ≤ 0.0001*k := by linarith only [hk, t0']
  have r_small : r ≤ 0.001*k := by
    have scale := mul_le_mul_of_nonneg_right βle kp.le
    linarith only [r_limit, scale, kp]
  exact ⟨r_limit, depth, by linarith only [depth, base_depth, kp],
    by linarith only [depth, base_depth, kp], by linarith only [t0, later, hk],
    by linarith only [depth, base_depth, r_small, kp], size.trans endN⟩

lemma finite_piece (k N v t r x β : ℝ)
    (hk : 10^10 ≤ k) (b : β = 1/10^6)
    (lo : 0.969*k ≤ k+20-t) (sz : N ≤ 1.6*k^2) (nz : 0 < N)
    (rl : 0 ≤ r) (ru : r ≤ 0.016*β*k)
    (vs : 0.19*k^2 ≤ v) (cost : x*v ≤ N+r*N)
    (limit : 2 ≤ k+20-(t+1)-x → (k+20-(t+1)-x-2)^2 ≤ v) :
    N < 2*v := by
  norm_num at hk
  have kp : 0 < k := by linarith only [hk]
  have βle : β ≤ 0.001 := by rw [b]; norm_num
  have small_r : r ≤ 0.0001*k := by
    have scale := mul_le_mul_of_nonneg_right βle kp.le
    linarith only [ru, scale, kp]
  have factor : 1+r ≤ 0.001*k := by linarith only [small_r, hk]
  have cap_mul : x*v ≤ (0.001*k)*(1.6*k^2) := calc
    _ ≤ N+r*N := cost
    _ ≤ 1.6*k^2+r*(1.6*k^2) := add_le_add sz (mul_le_mul_of_nonneg_left sz rl)
    _ = (1+r)*(1.6*k^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right factor (nz.le.trans sz)
  have vp : 0 < v := (mul_pos (by norm_num) (pow_pos kp 2)).trans_le vs
  have x_small : x ≤ 0.01*k := by
    have floor_mul := mul_le_mul_of_nonneg_left vs (show 0 ≤ 0.01*k by linarith only [kp])
    apply (mul_le_mul_iff_left₀ vp).mp
    linarith only [cap_mul, floor_mul, pow_nonneg kp.le 3]
  have arg : 2 ≤ k+20-(t+1)-x := by linarith only [lo, x_small, hk]
  have lower : 0.95*k ≤ k+20-(t+1)-x-2 := by linarith only [lo, x_small, hk]
  have sq_lower := pow_le_pow_left₀ (show 0 ≤ 0.95*k by linarith only [kp]) lower 2
  have v_large := sq_lower.trans (limit arg)
  linarith only [sz, v_large, pow_pos kp 2]

lemma finite_step (k N d u : ℝ) (kp : 0 < k) (dp : 0 ≤ d) (ds : d ≤ 4.8*k) :
    let Δ := max (0.55*(u+1)*k) (1.012*k^2-(N-d)-1.30*(u+1)*k) -
      max (0.55*u*k) (1.012*k^2-N-1.30*u*k);
    -4*k ≤ Δ ∧ Δ ≤ 4*k := by
  let A := 0.55*u*k
  let B := 1.012*k^2-N-1.30*u*k
  let A' := 0.55*(u+1)*k
  let B' := 1.012*k^2-(N-d)-1.30*(u+1)*k
  have hA : A' = A+0.55*k := by dsimp [A', A]; ring
  have hB : B' = B+d-1.30*k := by dsimp [B', B]; ring
  have lower : max A B ≤ max A' B' + 4*k := by
    apply max_le
    · linarith only [le_max_left A' B', hA, kp]
    · linarith only [le_max_right A' B', hB, dp, kp]
  have upper : max A' B' ≤ max A B + 4*k := by
    apply max_le
    · linarith only [le_max_left A B, hA, kp]
    · linarith only [le_max_right A B, hB, ds, kp]
  change -4*k ≤ max A' B' - max A B ∧ max A' B' - max A B ≤ 4*k
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

lemma finite_mean {α : Type} (S : Finset α)
    (k N δ β : ℝ) (hk : 10^10 ≤ k) (np : 0 < N) (hp : 0 < β)
    (lo : 0 ≤ δ) (hi : δ ≤ 0.016*β*k)
    (d z : α → ℝ) (dz : ∀ y ∈ S, 0 ≤ d y ∧ d y*k ≤ 3*N ∧ 0 ≤ z y)
    (balance : (∑ y ∈ S, (z y - δ)*(N-d y)) ≤ 0) :
    (∑ y ∈ S, (z y - δ)) ≤ 0.05*β*S.card := by
  norm_num at hk
  have kp : 0 < k := by linarith only [hk]
  have tp : 0 < (k-3)*N := mul_pos (by linarith only [hk]) np
  have allowance : 3*δ*N ≤ (k-3)*N*(0.05*β) := by
    have hb := mul_le_mul_of_nonneg_right hk hp.le
    have bound : 3*δ ≤ (k-3)*(0.05*β) := by linarith only [hi, hb, hp]
    linarith only [mul_le_mul_of_nonneg_right bound np.le]
  have row (y : α) (hy : y ∈ S) :
      (k-3)*N*(z y - δ) ≤ k*((z y - δ)*(N-d y)) + (k-3)*N*(0.05*β) := by
    obtain ⟨dy, small, zy⟩ := dz y hy
    have zr := mul_le_mul_of_nonneg_left small zy
    have dr := mul_nonneg (mul_nonneg lo dy) kp.le
    linarith only [zr, dr, allowance]
  have total := sum_le_sum row
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at total
  apply (mul_le_mul_iff_right₀ tp).mp
  linarith only [total, mul_nonpos_of_nonneg_of_nonpos kp.le balance]

end

-- A linear estimate for the number of labels can be applied at both the minimum and its
-- children.

section
lemma finite_count {α : Type} (S : Finset α)
    (k N h E : ℝ) (hk : 10^10 ≤ k) (np : 0 < N) (ep : 0.000005 ≤ E)
    (q x : α → ℝ)
    (hx : (∑ y ∈ S, x y) ≤ 2*E*k*S.card)
    (hq : (∑ y ∈ S, q y) ≤ h*N)
    (row : ∀ y ∈ S, 0 ≤ x y ∧ 0 ≤ q y ∧
      (x y ≤ 0.02*k → (k-4*x y)*(0.99999999*N) ≤ k*q y)) :
    (S.card : ℝ) ≤ h + 101*E*S.card := by
  have kp : 0 < k := by linarith only [hk]
  have row' (y : α) (hy : y ∈ S) : 0.99999999*k*N - (50*N)*x y ≤ k*q y := by
    obtain ⟨xn, qn, hit⟩ := row y hy
    by_cases good : x y ≤ 0.02*k
    · linarith only [hit good, mul_nonneg xn np.le]
    · have large := mul_le_mul_of_nonneg_right (le_of_not_ge good) np.le
      linarith only [large, mul_nonneg kp.le qn, mul_nonneg kp.le np.le]
  have total := sum_le_sum row'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum] at total
  have upper := mul_le_mul_of_nonneg_left hq kp.le
  have extra := mul_le_mul_of_nonneg_left hx (show 0 ≤ 50*N by linarith only [np])
  have factor := mul_pos kp np
  have sc : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have slack := mul_le_mul_of_nonneg_right ep (mul_nonneg factor.le sc)
  apply (mul_le_mul_iff_right₀ factor).mp
  linarith only [total, upper, extra, slack, mul_nonneg factor.le sc]

lemma finite_drift {α : Type} (S : Finset α) (sn : S.Nonempty)
    (k N h u β : ℝ) (hk : 10^10 ≤ k) (np : 0 < N) (hp : β = 1/10^6)
    (hh : 0.969*k ≤ h) (hu : 0 ≤ u) (hu' : u ≤ 0.03*k) (top : h ≤ k-u+20)
    (d x z : α → ℝ) (hd : ∀ y ∈ S, 0 ≤ d y ∧ d y ≤ 4.8*k ∧ 5*β*k ≤ x y)
    (sz : (S.card : ℝ) ≤ h + 101*(5*β)*S.card)
    (coverN : (1-4*(5*β))*N ≤ (∑ y ∈ S, d y))
    (hx : (∑ y ∈ S, x y) ≤ 2*(5*β)*k*S.card)
    (hz : (∑ y ∈ S, z y) ≤ 0.05*β*S.card)
    (hit : ∀ y ∈ S, x y ≤ 0.02*k → k*d y ≤ k*(h-1)+101*x y*d y)
    (cost : ∀ y ∈ S, x y - 5*β*k = k*z y + β*(
      max (0.55*(u+1)*k) (1.012*k^2-(N-d y)-1.30*(u+1)*k) -
      max (0.55*u*k) (1.012*k^2-N-1.30*u*k))) :
    False := by
  norm_num at hk
  have kp : 0 < k := by linarith only [hk]
  have βp : 0 < β := by rw [hp]; norm_num
  have sp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr sn
  have hn : 0 ≤ h := by linarith only [hh, kp]
  rw [hp] at sz coverN hx
  norm_num at sz coverN hx
  have row_degree (y : α) (hy : y ∈ S) : d y ≤ h+(101*4.8)*x y := by
    obtain ⟨dn, dy, xl⟩ := hd y hy
    have xn := (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) βp.le) kp.le).trans xl
    apply (mul_le_mul_iff_right₀ kp).mp
    by_cases good : x y ≤ 0.02*k
    · have upper := mul_le_mul_of_nonneg_left dy (mul_nonneg (by norm_num : (0:ℝ) ≤ 101) xn)
      linarith only [hit y hy good, upper, kp]
    · have large := mul_le_mul_of_nonneg_left (le_of_not_ge good)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 101*4.8) kp.le)
      have upper := mul_le_mul_of_nonneg_left dy kp.le
      linarith only [large, upper, sq_nonneg k, mul_nonneg kp.le hn]
  have mean_d : (∑ y ∈ S, d y) ≤ 1.0053*h*S.card := by
    have total := sum_le_sum row_degree
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at total
    have upper := mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 101*4.8)
    have hscale := mul_le_mul_of_nonneg_right hh sp.le
    linarith only [total, upper, hscale, mul_nonneg kp.le sp.le]
  have s_bound : (S.card : ℝ) ≤ 1.00052*h := by linarith only [sz, sp]
  have size : N ≤ 1.006*h^2 := by
    have bound := coverN.trans (mean_d.trans
      (mul_le_mul_of_nonneg_left s_bound (show 0 ≤ 1.0053*h by linarith only [hn])))
    linarith only [bound, np]
  have hs : h^2 ≤ (k-u+20)^2 := pow_le_pow_left₀ hn top 2
  have n_bound : N ≤ 1.006*(k-u+20)^2 := by linarith only [size, hs]
  have branch : N + 1.85*(u+1)*k ≤ 1.007*k^2 := by
    have quad := mul_le_mul_of_nonneg_right hk kp.le
    have us := mul_le_mul_of_nonneg_right hu' hu
    have prod := mul_nonneg hu kp.le
    linarith only [n_bound, hk, quad, us, prod, hu]
  have old : 0.55*u*k ≤ 1.012*k^2-N-1.30*u*k := by
    linarith only [branch, sq_nonneg k, kp]
  have row (y : α) (hy : y ∈ S) : x y - 5*β*k = k*z y + β*(d y - 1.30*k) := by
    have new : 0.55*(u+1)*k ≤ 1.012*k^2-(N-d y)-1.30*(u+1)*k := by
      linarith only [branch, (hd y hy).1, sq_nonneg k]
    have eq := cost y hy
    rw [max_eq_right new, max_eq_right old] at eq
    linarith only [eq]
  have total := sum_congr (rfl : S = S) row
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, nsmul_eq_mul] at total
  have scale : 1.0053*h ≤ 1.01*k := by linarith only [hk, top, hu]
  have upper_d := mean_d.trans (mul_le_mul_of_nonneg_right scale sp.le)
  have xp : 0 ≤ ∑ y ∈ S, (x y - 5*β*k) :=
    sum_nonneg (fun y hy => sub_nonneg.mpr (hd y hy).2.2)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at xp
  linarith only [total, xp, mul_le_mul_of_nonneg_left upper_d βp.le,
    mul_le_mul_of_nonneg_left hz kp.le, mul_pos (mul_pos βp kp) sp]

end

-- Use the size penalty at later depths. On the relevant branch of the maximum the mean change is
-- strictly negative.

section
variable {α : Type} [DecidableEq α]

lemma finite_second_single (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (t : ℕ) (U S : Finset α) (pu : P t U S) (ht : 25*t ≤ k)
    (m : ℝ) (me : m = (k:ℝ)+20-t-r t U S) (F : α → ℝ)
    (defF : ∀ y ∈ S, F y = M (D U y) U - (m-1)*(D U y).card)
    (huge : 10^10 ≤ k) (β : ℝ) (b : β = 1/10^6)
    (step : 25*(t+1) ≤ k) (lo : 0.969*(k:ℝ) ≤ (k:ℝ)+20-t)
    (rl : r t U S ≤ 0.016*β*k) (sz : (U.card : ℝ) ≤ 1.6*(k:ℝ)^2)
    (mp : 1 ≤ m) :
    ∀ y ∈ S, ∀ T, T = U \ D U y →
      (∀ V, C T V → V = T) ∧ L (D U y) T = D U y ∧ P (t+1) T (D U y) ∧
      0 ≤ r (t+1) T (D U y) ∧ M T (D U y) ≤ M (D U y) U ∧
      (r (t+1) T (D U y) - r t U S)*T.card = F y-U.card+M U S := by
  obtain ⟨rp,np,low,_,_,_,_,_,part,tot,_,rows,rest,flow⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m me F defF
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  intro y hy T eq
  have tn : T.Nonempty := by rw [eq]; exact (rest y hy).1
  have tu : T ⊆ U := by rw [eq]; exact sdiff_subset
  have tv : (T.card : ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card tu)
  have yu : y ∉ U := Finset.disjoint_left.mp (info _ _ _ pu).2.2.2.2.1 hy
  let B := D U y
  obtain ⟨qh,rate,floorX,_⟩ := flow y hy T eq
  have child (V : Finset α) (cv : C T V) : P (t+1) V (L B V) :=
    nextP _ _ _ pu y hy V (eq ▸ cv)
  have dataV (V : Finset α) (cv : C T V) :
      let x := r (t+1) V (L B V)
      0 ≤ x ∧ 0.19*(k:ℝ)^2 ≤ V.card ∧
      (2 ≤ (k:ℝ)+20-((t:ℝ)+1)-x → ((k:ℝ)+20-((t:ℝ)+1)-x-2)^2 ≤ (V.card : ℝ)) := by
    let m' := (k:ℝ)+20-((t+1:ℕ):ℝ)-r (t+1) V (L B V)
    obtain ⟨nn,_,_,_,_,size,lim,_⟩ :=
      state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
        (t+1) V (L B V) (child V cv) step m' rfl
        (fun z => M (D V z) V - (m'-1)*(D V z).card) (fun _ _ => rfl)
    refine ⟨nn,size,?_⟩
    simpa only [m',Nat.cast_add,Nat.cast_one] using lim
  have budget := (floorX (r t U S) (by
    intro V cv
    have nn : 0 ≤ r (t+1) V (L (D U y) V) := (dataV V cv).1
    linarith only [nn])).2
  have top : F y ≤ U.card := by
    rw [defF y hy]
    exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr mp)
      (Nat.cast_nonneg _))).trans (rows y hy).2.1
  have big (V : Finset α) (cv : C T V) : (U.card : ℝ) < 2*V.card := by
    obtain ⟨_,szV,limV⟩ := dataV V cv
    refine finite_piece k U.card V.card t (r t U S) (r (t+1) V (L (D U y) V))
      β kr b lo sz np rp rl szV ?_ limV
    linarith only [budget V cv,top,part.trans tot,mul_le_mul_of_nonneg_left tv rp]
  have deg (v : α) (hv : v ∈ U) : 2 ≤ (D U v).card := by
    have h : (2:ℝ) ≤ (D U v).card := by linarith only [kr,low v hv]
    exact_mod_cast h
  obtain ⟨ct,active⟩ := no_split G thin C cmp D grp L live U y yu T eq tn deg big
  have conn := ((cmp _ _).mp ct).2.2.2
  have same (V : Finset α) (cv : C T V) : V = T := by
    obtain ⟨vt,vn,closed,_⟩ := (cmp _ _).mp cv
    exact Subset.antisymm vt (conn V vt vn closed)
  have pt := child T ct
  have pos := (dataV T ct).1
  have qa := (qh T ct).2
  have eqn := rate ct
  unfold B at pt pos
  dsimp only at eqn
  rw [active] at pt pos qa eqn
  exact ⟨same,active,pt,pos,qa,eqn⟩

lemma finite_second_rows (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (β : ℝ) (b : β = 1/10^6)
    (t₀ : ℕ) (base : Finset α) (start : (t₀:ℝ) ≤ 710000)
    (initial : 0.9997*(k:ℝ)^2 ≤ base.card) (endN : (base.card : ℝ) ≤ 1.6*(k:ℝ)^2)
    (J : ℝ) (first : J ≤ (k:ℝ)*22 + β*max 0 (1.012*(k:ℝ)^2-base.card))
    (X : ℕ → Finset α → Finset α → ℝ)
    (form : ∀ t U S, X t U S = (k:ℝ)*r t U S + β*
      max (0.55*((t:ℝ)-t₀)*k) (1.012*(k:ℝ)^2-U.card-1.30*((t:ℝ)-t₀)*k) - J + 5*β*k)
    (minimum : ∀ u V T, P u V T → t₀ ≤ u → 25*u ≤ k → V ⊆ base → 5*β*k ≤ X u V T)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (later : t₀ ≤ t) (ht : 25*t ≤ k)
    (ub : U ⊆ base) (E : ℝ) (_ep : 5*β ≤ E) (es : E ≤ 0.02)
    (near : X t U S ≤ E*k)
    (T : α → Finset α) (eqT : ∀ y, T y = U \ D U y)
    (d x z : α → ℝ)
    (defd : ∀ y, d y = (D U y).card)
    (defx : ∀ y, x y = X (t+1) (T y) (D U y))
    (defz : ∀ y, z y = r (t+1) (T y) (D U y))
    (m : ℝ) (me : m = (k:ℝ)+20-t-r t U S) (F : α → ℝ)
    (defF : ∀ y ∈ S, F y = M (D U y) U - (m-1)*(D U y).card) :
    r t U S ≤ 0.016*β*k ∧ (t:ℝ)-t₀ ≤ 0.03*k ∧ 25*(t+1) ≤ k ∧
    0.969*(k:ℝ) ≤ (k:ℝ)+20-t ∧ (k:ℝ)+20-t ≤ 1.000001*k ∧
    0.96*(k:ℝ) ≤ m-1 ∧ (U.card : ℝ) ≤ 1.6*(k:ℝ)^2 ∧
    (∀ y ∈ S, ∀ V, C (U \ D U y) V →
      -E ≤ r (t+1) V (L (D U y) V) - r t U S) ∧
    ∀ y ∈ S, P (t+1) (T y) (D U y) ∧ 0 ≤ d y ∧ d y ≤ 4.8*k ∧
      5*β*k ≤ x y ∧ 0 ≤ z y ∧ d y*k ≤ 3*U.card ∧ 0 ≤ M (T y) (D U y) ∧
      M (T y) (D U y) ≤ M (D U y) U ∧
      (z y-r t U S)*((U.card : ℝ)-d y) = F y-U.card+M U S ∧
      0.99999999 * (U.card : ℝ) ≤ (T y).card ∧
      x y - X t U S ≤ (k:ℝ)*(z y - r t U S) + β*(4*k) ∧
      (x y - X t U S = (k:ℝ)*(z y - r t U S) + β*(
        max (0.55*((t:ℝ)-t₀+1)*k) (1.012*(k:ℝ)^2-((U.card : ℝ)-d y)-1.30*((t:ℝ)-t₀+1)*k) -
        max (0.55*((t:ℝ)-t₀)*k) (1.012*(k:ℝ)^2-U.card-1.30*((t:ℝ)-t₀)*k))) := by
  obtain ⟨nn,np,_,maxD,_,_,_,_,_,_,_,_,rest,_⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m me F defF
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  have kp : 0 < (k:ℝ) := by linarith only [kr]
  have bp : 0 < β := by rw [b]; norm_num
  have near' := near
  rw [form] at near'
  obtain ⟨rl,depth,stepR,lo,up,floorM,sz⟩ :=
    finite_guard k t₀ t base.card U.card 22 (r t U S) β E kr b
      (Nat.cast_nonneg _) start (Nat.cast_le.mpr later) initial
      (Nat.cast_le.mpr (card_le_card ub)) endN nn le_rfl es (by linarith only [first,near',mul_pos bp kp])
  have step : 25*(t+1) ≤ k := by exact_mod_cast stepR
  rw [← me] at floorM
  have single := finite_second_single G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
    t U S pu ht m me F defF huge β b step lo rl sz (by linarith only [floorM,kr])
  have card (y : α) (hy : y ∈ S) : ((T y).card : ℝ) = (U.card : ℝ) - d y := by
    rw [eqT,defd]
    exact eq_sub_of_add_eq (rest y hy).2.1
  have dp (y : α) : 0 ≤ d y := by rw [defd]; exact Nat.cast_nonneg _
  have dm (y : α) : d y*k ≤ 3*U.card := by rw [defd]; exact maxD y
  have ds (y : α) : d y ≤ 4.8*k := by
    apply le_of_mul_le_mul_right _ kp
    linarith only [dm y,sz]
  have xmin (y : α) (hy : y ∈ S) : 5*β*k ≤ x y := by
    rw [defx]
    have su : T y ⊆ U := by rw [eqT]; exact sdiff_subset
    exact minimum _ _ _ (single y hy (T y) (eqT y)).2.2.1 (by omega) step (su.trans ub)
  let u := (t:ℝ)-t₀
  let Δ := fun y => max (0.55*(u+1)*k) (1.012*(k:ℝ)^2-((U.card : ℝ)-d y)-1.30*(u+1)*k) -
        max (0.55*u*k) (1.012*(k:ℝ)^2-U.card-1.30*u*k)
  have diff (y : α) (hy : y ∈ S) :
      x y - X t U S = (k:ℝ)*(z y - r t U S) + β*Δ y := by
    unfold Δ u
    rw [defx,defz,form,form,card y hy,Nat.cast_add,Nat.cast_one,
      show (t:ℝ)+1-t₀ = (t:ℝ)-t₀+1 by ring]
    ring
  have upper (y : α) : Δ y ≤ 4*k :=
    (finite_step k U.card (d y) u kp (dp y) (ds y)).2
  refine ⟨rl,depth,step,lo,up,floorM,sz,?_,?_⟩
  · intro y hy V cv
    obtain ⟨onlyT,liveT,_⟩ := single y hy (T y) (eqT y)
    have cv' : C (T y) V := by rw [eqT]; exact cv
    rw [onlyT V cv',liveT,← defz]
    apply le_of_mul_le_mul_left _ kp
    linarith only [diff y hy,xmin y hy,near,mul_le_mul_of_nonneg_left (upper y) bp.le,
      mul_pos bp kp]
  · intro y hy
    obtain ⟨_,_,p,pos,q,rate⟩ := single y hy (T y) (eqT y)
    refine ⟨p,dp y,ds y,xmin y hy,by rw [defz]; exact pos,dm y,?_,q,?_,?_,?_,diff y hy⟩
    · rw [mass]
      exact sum_nonneg fun v _ => sum_nonneg fun u _ => (wb v u).1
    · rw [defz,← card y hy]
      exact rate
    · rw [card y hy]
      linarith only [dm y,mul_le_mul_of_nonneg_left kr (dp y),np]
    · linarith only [diff y hy,mul_le_mul_of_nonneg_left (upper y) bp.le]

lemma finite_second_stats (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (β : ℝ) (b : β = 1/10^6)
    (t₀ : ℕ) (base : Finset α) (start : (t₀:ℝ) ≤ 710000)
    (initial : 0.9997*(k:ℝ)^2 ≤ base.card) (endN : (base.card : ℝ) ≤ 1.6*(k:ℝ)^2)
    (J : ℝ) (first : J ≤ (k:ℝ)*22 + β*max 0 (1.012*(k:ℝ)^2-base.card))
    (X : ℕ → Finset α → Finset α → ℝ)
    (form : ∀ t U S, X t U S = (k:ℝ)*r t U S + β*
      max (0.55*((t:ℝ)-t₀)*k) (1.012*(k:ℝ)^2-U.card-1.30*((t:ℝ)-t₀)*k) - J + 5*β*k)
    (minimum : ∀ u V T, P u V T → t₀ ≤ u → 25*u ≤ k → V ⊆ base → 5*β*k ≤ X u V T)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (later : t₀ ≤ t) (ht : 25*t ≤ k)
    (ub : U ⊆ base) (E : ℝ) (ep : 5*β ≤ E) (es : E ≤ 0.02)
    (near : X t U S ≤ E*k)
    (T : α → Finset α) (eqT : ∀ y, T y = U \ D U y)
    (d x z : α → ℝ)
    (defd : ∀ y, d y = (D U y).card)
    (defx : ∀ y, x y = X (t+1) (T y) (D U y))
    (defz : ∀ y, z y = r (t+1) (T y) (D U y)) :
    (t:ℝ)-t₀ ≤ 0.03*k ∧ 0.969*(k:ℝ) ≤ (k:ℝ)+20-t ∧
    25*(t+1) ≤ k ∧ 0 < (U.card : ℝ) ∧ (1-4*E)*U.card ≤ M U S ∧
    M U S ≤ (∑ y ∈ S, d y) ∧
    (∑ y ∈ S, M (T y) (D U y)) ≤ ((k:ℝ)+20-t)*U.card ∧
    (∑ y ∈ S, x y) ≤ 2*E*k*S.card ∧
    (∑ y ∈ S, (z y - r t U S)) ≤ 0.05*β*S.card ∧
    ∀ y ∈ S, P (t+1) (T y) (D U y) ∧ 0 ≤ d y ∧ d y ≤ 4.8*k ∧
      5*β*k ≤ x y ∧ 0 ≤ M (T y) (D U y) ∧
      0.99999999 * (U.card : ℝ) ≤ (T y).card ∧
      (x y - X t U S = (k:ℝ)*(z y - r t U S) + β*(
        max (0.55*((t:ℝ)-t₀+1)*k) (1.012*(k:ℝ)^2-((U.card : ℝ)-d y)-1.30*((t:ℝ)-t₀+1)*k) -
        max (0.55*((t:ℝ)-t₀)*k) (1.012*(k:ℝ)^2-U.card-1.30*((t:ℝ)-t₀)*k))) := by
  let m := (k:ℝ)+20-t-r t U S
  let F := fun y => M (D U y) U - (m-1)*(D U y).card
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  have kp : 0 < (k:ℝ) := by linarith only [kr]
  have bp : 0 < β := by rw [b]; norm_num
  have pe : 0 < E := by linarith only [bp,ep]
  have sn := (info _ _ _ pu).2.2.2.1
  obtain ⟨nn,np,_,_,_,_,_,pos,part,tot,budget,_⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m rfl F (fun _ _ => rfl)
  obtain ⟨rl,depth,step,lo,up,floorM,sz,bound,rows⟩ :=
    finite_second_rows G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge β b t₀ base start initial endN J first X form minimum
      t U S pu later ht ub E ep es near T eqT d x z defd defx defz m rfl F (fun _ _ => rfl)
  have boundM : m ≤ 1.001*(k:ℝ) := by unfold m; linarith only [nn,up,kr]
  obtain ⟨_,allF,heavy,small⟩ :=
    finite_state_split G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m rfl F (fun _ _ => rfl) floorM boundM E pe.le es bound
  have hit : (1-4*E)*U.card ≤ M U S := by
    rcases le_or_gt (0.75*(k:ℝ)) (S.card : ℝ) with h|h
    · linarith only [heavy h,mul_pos pe np]
    linarith only [(small h).2.1,mul_le_mul_of_nonneg_right es np.le,sz,np]
  have ad (y : α) (hy : y ∈ S) :
      0 ≤ d y ∧ d y*k ≤ 3*U.card ∧ 0 ≤ z y := by
    obtain ⟨_,pd,_,_,pz,md,_⟩ := rows y hy
    exact ⟨pd,md,pz⟩
  have addZ : (∑ y ∈ S, (z y - r t U S)*((U.card : ℝ)-d y)) ≤ 0 := by
    have eq (y : α) (hy : y ∈ S) :
        (z y-r t U S)*((U.card : ℝ)-d y) = F y-U.card+M U S := by
      obtain ⟨_,_,_,_,_,_,_,_,rate,_⟩ := rows y hy
      exact rate
    rw [sum_congr rfl eq,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    linarith only [allF]
  have drift := finite_mean S k U.card (r t U S) β kr
    np bp nn rl d z ad addZ
  refine ⟨depth,lo,step,np,hit,?_,?_,?_,drift,?_⟩
  · simpa only [defd] using part
  · have reduce : (∑ y ∈ S, M (T y) (D U y)) ≤ ∑ y ∈ S, M (D U y) U := by
      apply sum_le_sum
      intro y hy
      obtain ⟨_,_,_,_,_,_,_,q,_⟩ := rows y hy
      exact q
    have room := mul_nonneg (show 0 ≤ 0.45*(k:ℝ) by positivity) (sub_nonneg.mpr tot)
    unfold m at budget
    linarith only [reduce,budget,room,pos,mul_nonneg nn np.le]
  · have boundX (y : α) (hy : y ∈ S) :
        x y - X t U S ≤ (k:ℝ)*(z y - r t U S) + β*(4*k) := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,bnd,_⟩ := rows y hy
      exact bnd
    have boundAll := sum_le_sum boundX
    rw [sum_sub_distrib,sum_const,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      nsmul_eq_mul] at boundAll
    have sc : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
    linarith only [boundAll,mul_le_mul_of_nonneg_left drift kp.le,
      mul_le_mul_of_nonneg_right near sc,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ep kp.le) sc,
      mul_nonneg (mul_nonneg bp.le kp.le) sc]
  · intro y hy
    obtain ⟨p,pd,maxd,px,_,_,pq,_,_,big,_,cost⟩ := rows y hy
    exact ⟨p,pd,maxd,px,pq,big,cost⟩

lemma finite_second_count (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (β : ℝ) (b : β = 1/10^6)
    (t₀ : ℕ) (base : Finset α) (start : (t₀:ℝ) ≤ 710000)
    (initial : 0.9997*(k:ℝ)^2 ≤ base.card) (endN : (base.card : ℝ) ≤ 1.6*(k:ℝ)^2)
    (J : ℝ) (first : J ≤ (k:ℝ)*22 + β*max 0 (1.012*(k:ℝ)^2-base.card))
    (X : ℕ → Finset α → Finset α → ℝ)
    (form : ∀ t U S, X t U S = (k:ℝ)*r t U S + β*
      max (0.55*((t:ℝ)-t₀)*k) (1.012*(k:ℝ)^2-U.card-1.30*((t:ℝ)-t₀)*k) - J + 5*β*k)
    (minimum : ∀ u V T, P u V T → t₀ ≤ u → 25*u ≤ k → V ⊆ base → 5*β*k ≤ X u V T)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (later : t₀ ≤ t) (ht : 25*t ≤ k)
    (ub : U ⊆ base) (E : ℝ) (ep : 5*β ≤ E) (es : E ≤ 0.02)
    (near : X t U S ≤ E*k) :
    (S.card : ℝ) ≤ ((k:ℝ)+20-t) + 101*E*S.card := by
  let T := fun y => U \ D U y
  let d := fun y => ((D U y).card : ℝ)
  let x := fun y => X (t+1) (T y) (D U y)
  let z := fun y => r (t+1) (T y) (D U y)
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  have kp : 0 < (k:ℝ) := by linarith only [kr]
  have bp : 0 < β := by rw [b]; norm_num
  have baseE : 0.000005 ≤ E := by rw [b] at ep; linarith only [ep]
  obtain ⟨_,_,step,np,_,_,qsum,xsum,_,rows⟩ :=
    finite_second_stats G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge β b t₀ base start initial endN J first X form minimum
      t U S pu later ht ub E ep es near
      T (fun _ => rfl) d x z (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine finite_count S k U.card ((k:ℝ)+20-t) E kr np baseE
    (fun y => M (T y) (D U y)) x xsum qsum ?_
  intro y hy
  obtain ⟨pv,_,_,xp,qp,big,_⟩ := rows y hy
  refine ⟨(show 0 ≤ 5*β*k by positivity).trans xp,qp,?_⟩
  intro good
  let V := T y
  let B := D U y
  let R := fun z => V \ D V z
  have vb : V ⊆ base := sdiff_subset.trans ub
  let E' := x y / (k:ℝ)
  have low : 5*β ≤ E' := (le_div_iff₀ kp).mpr xp
  have up : E' ≤ 0.02 := (div_le_iff₀ kp).mpr good
  have eq : E'*(k:ℝ) = x y := div_mul_cancel₀ _ kp.ne'
  have near' : X (t+1) V B ≤ E'*(k:ℝ) := eq.ge
  obtain ⟨_,_,_,_,hit,_⟩ :=
    finite_second_stats G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge β b t₀ base start initial endN J first X form minimum
      (t+1) V B pv (by omega) step vb E' low up near'
      R (fun _ => rfl) (fun z => ((D V z).card : ℝ))
      (fun z => X (t+1+1) (R z) (D V z)) (fun z => r (t+1+1) (R z) (D V z))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  change 0.99999999 * (U.card : ℝ) ≤ V.card at big
  have nn : 0 ≤ 1-4*E' := by linarith only [up]
  have cmpHit := (mul_le_mul_of_nonneg_left big nn).trans hit
  have res := mul_le_mul_of_nonneg_left cmpHit kp.le
  rw [← eq]
  change ((k:ℝ)-4*(E'*k))*(0.99999999*U.card) ≤ (k:ℝ)*M V B
  linarith only [res]

lemma finite_second_exact (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (β : ℝ) (b : β = 1/10^6)
    (t₀ : ℕ) (base : Finset α) (start : (t₀:ℝ) ≤ 710000)
    (initial : 0.9997*(k:ℝ)^2 ≤ base.card) (endN : (base.card : ℝ) ≤ 1.6*(k:ℝ)^2)
    (J : ℝ) (first : J ≤ (k:ℝ)*22 + β*max 0 (1.012*(k:ℝ)^2-base.card))
    (X : ℕ → Finset α → Finset α → ℝ)
    (form : ∀ t U S, X t U S = (k:ℝ)*r t U S + β*
      max (0.55*((t:ℝ)-t₀)*k) (1.012*(k:ℝ)^2-U.card-1.30*((t:ℝ)-t₀)*k) - J + 5*β*k)
    (minimum : ∀ u V T, P u V T → t₀ ≤ u → 25*u ≤ k → V ⊆ base → 5*β*k ≤ X u V T)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (later : t₀ ≤ t) (ht : 25*t ≤ k)
    (ub : U ⊆ base) (best : X t U S = 5*β*k) :
    False := by
  let T := fun y => U \ D U y
  let d := fun y => ((D U y).card : ℝ)
  let x := fun y => X (t+1) (T y) (D U y)
  let z := fun y => r (t+1) (T y) (D U y)
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  have kp : 0 < (k:ℝ) := by linarith only [kr]
  have sn := (info _ _ _ pu).2.2.2.1
  have bs : 5*β ≤ 0.02 := by rw [b]; norm_num
  have near : X t U S ≤ 5*β*k := best.le
  obtain ⟨depth,lo,step,np,hit,part,_,xsum,drift,rows⟩ :=
    finite_second_stats G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge β b t₀ base start initial endN J first X form minimum
      t U S pu later ht ub (5*β) le_rfl bs near
      T (fun _ => rfl) d x z (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have count := finite_second_count G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge β b t₀ base start initial endN J first X form minimum
    t U S pu later ht ub (5*β) le_rfl bs near
  have ar : (t₀:ℝ) ≤ t := Nat.cast_le.mpr later
  refine finite_drift S sn k U.card ((k:ℝ)+20-t) ((t:ℝ)-t₀) β
    kr np b lo (sub_nonneg.mpr ar)
    depth (by linarith only [Nat.cast_nonneg (α := ℝ) t₀]) d x (fun y => z y - r t U S)
    ?_ count (hit.trans part) xsum drift ?_ ?_
  · intro y hy
    obtain ⟨_,dp,ds,xp,_⟩ := rows y hy
    exact ⟨dp,ds,xp⟩
  · intro y hy good
    have vb : T y ⊆ base := sdiff_subset.trans ub
    let E' := x y / (k:ℝ)
    have low : 5*β ≤ E' := (le_div_iff₀ kp).mpr (rows y hy).2.2.2.1
    have up : E' ≤ 0.02 := (div_le_iff₀ kp).mpr good
    have eq : E'*(k:ℝ) = x y := div_mul_cancel₀ _ kp.ne'
    have size :=
      finite_second_count G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge β b t₀ base start initial endN J first X form minimum
        (t+1) (T y) (D U y) (rows y hy).1 (by omega) step vb E' low up eq.ge
    rw [Nat.cast_add,Nat.cast_one] at size
    change d y ≤ (k:ℝ)+20-((t:ℝ)+1) + 101*E'*d y at size
    rw [← eq]
    linarith only [mul_le_mul_of_nonneg_left size kp.le]
  · intro y hy
    obtain ⟨_,_,_,_,_,_,cost⟩ := rows y hy
    rw [best] at cost
    exact cost

lemma finite_second_minimum (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k)
    (t₀ : ℕ) (base S₀ : Finset α) (init : P t₀ base S₀) (dep : 25*t₀ ≤ k)
    (start : (t₀:ℝ) ≤ 710000) (cost₀ : r t₀ base S₀ ≤ 22)
    (initial : 0.9997*(k:ℝ)^2 ≤ base.card) (endN : (base.card : ℝ) ≤ 1.6*(k:ℝ)^2) :
    False := by
  let β : ℝ := 1/10^6
  let obj := fun (t : ℕ) (U S : Finset α) => (k:ℝ)*r t U S + β*
    max (0.55*((t:ℝ)-t₀)*k) (1.012*(k:ℝ)^2-U.card-1.30*((t:ℝ)-t₀)*k)
  have sub (t U S) (p : P t U S) : U ⊆ A ∧ S ⊆ A :=
    ⟨(info _ _ _ p).1,(info _ _ _ p).2.1⟩
  obtain ⟨t,U,S,p,later,ht,ub,least,mi⟩ := minimize_states A P sub t₀ base S₀ init k dep obj
  let J := obj t U S
  let X := fun t U S => obj t U S - J + 5*β*k
  have first : J ≤ (k:ℝ)*22 + β*max 0 (1.012*(k:ℝ)^2-base.card) := by
    apply le_trans least
    simp only [obj,sub_self,mul_zero,zero_mul,sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_left cost₀ (Nat.cast_nonneg _)) le_rfl
  have minimum (u V T) (pv : P u V T) (ge : t₀ ≤ u) (bd : 25*u ≤ k)
      (vb : V ⊆ base) : 5*β*k ≤ X u V T :=
    le_add_of_nonneg_left (sub_nonneg.mpr (mi _ _ _ pv ge bd vb))
  exact finite_second_exact G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
    huge β rfl t₀ base start initial endN J first X (fun _ _ _ => rfl) minimum
    t U S p later ht ub (by dsimp only [X,J]; rw [sub_self,zero_add])

end

section
variable {α : Type} [DecidableEq α]

lemma finite_missed (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (U V R : Finset α) (y : α) (yu : y ∉ U) (ru : R ⊆ D U y) (vu : V ⊆ U)
    (k : ℝ) (low : ∀ v ∈ U, 0.45*k ≤ ((D U v).card : ℝ)) :
    0.45*k*R.card ≤ (U.card : ℝ)-V.card + (∑ z ∈ R, ((D V z).card : ℝ)) := by
  have near (z : α) (mz : z ∈ R) : z ∈ U ∧ G.Adj y z := by
    have m := ru mz
    rw [grp] at m
    exact mem_filter.mp m
  have one (v : α) (mv : v ∈ U \ V) : ((R.filter (G.Adj v)).card : ℝ) ≤ 1 := by
    have ne : y ≠ v := fun h => yu (h.symm ▸ (mem_sdiff.mp mv).1)
    have cap : (R.filter (G.Adj v)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i mi j mj
      obtain ⟨ir,ei⟩ := mem_filter.mp mi
      obtain ⟨jr,ej⟩ := mem_filter.mp mj
      exact thin ne (near i ir).2 ei (near j jr).2 ej
    exact_mod_cast cap
  have size : ((U \ V).card : ℝ) + V.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card vu
  have cap : (∑ v ∈ U \ V, ((R.filter (G.Adj v)).card : ℝ)) ≤
      (U.card : ℝ) - V.card := calc
    _ ≤ ∑ _v ∈ U \ V, (1:ℝ) := sum_le_sum one
    _ = ((U \ V).card : ℝ) := by simp
    _ = _ := eq_sub_of_add_eq size
  calc
    _ = ∑ _z ∈ R, 0.45*k := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ R, ((D U z).card : ℝ) :=
      sum_le_sum (fun z mz => low z (near z mz).1)
    _ = ∑ v ∈ U, ((R.filter (G.Adj v)).card : ℝ) := by
      simp only [grp]
      exact edges_flip G R U
    _ = (∑ v ∈ U \ V, ((R.filter (G.Adj v)).card : ℝ)) +
        ∑ v ∈ V, ((R.filter (G.Adj v)).card : ℝ) :=
      (sum_sdiff vu (f := fun v => ((R.filter (G.Adj v)).card : ℝ))).symm
    _ ≤ _ := by
      apply add_le_add cap
      simp only [grp]
      exact (edges_flip G V R).le

lemma finite_active (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (U S : Finset α) (dis : Disjoint S U)
    (one : ∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y)
    (V : α → Finset α) (sub : ∀ y ∈ S, V y ⊆ U \ D U y)
    (k : ℝ) (kp : 0 < k) (low : ∀ v ∈ U, 0.45*k ≤ ((D U v).card : ℝ))
    (miss : (∑ y ∈ S, ((U.card : ℝ)-(V y).card)) ≤ 0.00029*k*U.card) :
    (∑ y ∈ S, (((D U y).card : ℝ)- (L (D U y) (V y)).card)) ≤ 0.00065*U.card ∧
    ∀ R : Finset α, R ⊆ S →
      ∃ Z : Finset α, Z ⊆ U ∧
        (∀ z ∈ Z, ∃ y ∈ R, z ∈ L (D U y) (V y)) ∧
        (∀ f : α → ℝ, (∑ y ∈ R, ∑ z ∈ L (D U y) (V y), f z) = ∑ z ∈ Z, f z) ∧
        (∑ y ∈ R, ((L (D U y) (V y)).card : ℝ)) = (Z.card : ℝ) := by
  let F (y : α) := L (D U y) (V y)
  have mem (y z : α) : z ∈ F y ↔ z ∈ D U y ∧ (D (V y) z).Nonempty :=
    live _ _ _
  have fd (y : α) : F y ⊆ D U y := fun z mz => ((mem y z).mp mz).1
  have near (y z : α) (mz : z ∈ F y) : z ∈ U ∧ G.Adj y z := by
    have m := fd y mz
    rw [grp] at m
    exact mem_filter.mp m
  constructor
  · have charge (y : α) (my : y ∈ S) :
        0.45*k*(((D U y).card : ℝ)-(F y).card) ≤ (U.card : ℝ)-(V y).card := by
      have bound := finite_missed G thin D grp U (V y) (D U y \ F y) y
        (disjoint_left.mp dis my) sdiff_subset ((sub y my).trans sdiff_subset) k low
      have none : (∑ z ∈ D U y \ F y, ((D (V y) z).card : ℝ)) = 0 := by
        apply sum_eq_zero
        intro z mz
        obtain ⟨zd,zn⟩ := mem_sdiff.mp mz
        have empty : D (V y) z = ∅ :=
          not_nonempty_iff_eq_empty.mp (fun e => zn ((mem y z).mpr ⟨zd,e⟩))
        rw [empty,card_empty,Nat.cast_zero]
      have size : ((D U y \ F y).card : ℝ) + (F y).card = (D U y).card := by
        exact_mod_cast card_sdiff_add_card_eq_card (fd y)
      rw [none,add_zero,eq_sub_of_add_eq size] at bound
      exact bound
    have charged := sum_le_sum charge
    rw [← mul_sum] at charged
    change (∑ y ∈ S, (((D U y).card : ℝ)-(F y).card)) ≤ 0.00065*U.card
    apply (mul_le_mul_iff_right₀ kp).mp
    have nn : 0 ≤ k * (U.card : ℝ) := mul_nonneg kp.le (Nat.cast_nonneg _)
    linarith only [charged,miss,nn]
  · intro R rs
    have pair : Set.PairwiseDisjoint (R : Set α) F := by
      intro x mx y my ne
      apply Finset.disjoint_left.mpr
      intro z zx zy
      obtain ⟨zu,xz⟩ := near x z zx
      exact ne (one z zu x (rs mx) y (rs my) xz (near y z zy).2)
    refine ⟨R.biUnion F,?_,?_,?_,?_⟩
    · intro z mz
      obtain ⟨y,_,zy⟩ := mem_biUnion.mp mz
      exact (near y z zy).1
    · intro z mz
      exact mem_biUnion.mp mz
    · intro f
      exact (sum_biUnion pair (f := f)).symm
    · rw [card_biUnion pair,Nat.cast_sum]

end

section
variable {α : Type} [DecidableEq α]

lemma finite_moments (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (huge : 10^10 ≤ k) (U : Finset α) (np : 0 < (U.card : ℝ))
    (maxD : ∀ z, ((D U z).card : ℝ)*k ≤ 2.01*U.card)
    (mu : M U U ≤ 1.0001*k*U.card)
    (f : α → ℝ) (fdef : ∀ z, f z = M (D U z) U) :
    (∑ z ∈ U, (f z)^2) ≤ 1.001*(k:ℝ)^2*(U.card:ℝ)^2 + 0.000000001*(U.card:ℝ)^3 ∧
    (∀ V : Finset α, V ⊆ U → ∀ z, M (D V z) V ≤ f z) ∧
    (∀ Z : Finset α, Z ⊆ U → ∀ a p c b : ℝ,
      0 < c → 0 < p → c*a+0.04 ≤ p → 0.00000001 ≤ b →
      1.001+0.000000001*c^2 ≤ b*p^2*c^2 →
      (∀ z ∈ Z, ∃ V : Finset α, V ⊆ U ∧
        ((D V z).card : ℝ)*k ≤ a*U.card ∧ p*U.card ≤ M (D V z) V) →
      (Z.card : ℝ) ≤ b*U.card) := by
  classical
  let weight (v : α) : ℝ := ∑ a ∈ U, w v a
  have hk : (10 : ℝ)^10 ≤ (k : ℝ) := by exact_mod_cast huge
  have weightBound : ∀ v ∈ U, 0 ≤ weight v ∧ weight v ≤ ((D U v).card : ℝ) := by
    intro v _
    refine ⟨sum_nonneg (fun a _ => (wb v a).1), ?_⟩
    rw [grp]
    exact degree_majorant G w wb wn v U
  have weightMass : (∑ v ∈ U, weight v) ≤ 1.0001*(k : ℝ)*U.card := by
    simpa only [mass, weight] using mu
  have subsetD (V : Finset α) (vu : V ⊆ U) (z : α) : D V z ⊆ D U z := by
    simp only [grp]
    intro v hv
    obtain ⟨hV, hAdj⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨vu hV, hAdj⟩
  have weightMono (V : Finset α) (vu : V ⊆ U) (T : Finset α) :
      M T V ≤ ∑ v ∈ T, weight v := by
    rw [mass]
    exact sum_le_sum fun v _ =>
      sum_le_sum_of_subset_of_nonneg vu (fun a _ _ => (wb v a).1)
  have weightNonneg (v : α) : 0 ≤ weight v := sum_nonneg fun a _ => (wb v a).1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [fdef, mass, weight] using
      reach_moment G thin D grp U k hk np maxD weight weightBound weightMass
  · intro V vu z
    calc
      M (D V z) V ≤ ∑ v ∈ D V z, weight v := weightMono V vu (D V z)
      _ ≤ ∑ v ∈ D U z, weight v :=
        sum_le_sum_of_subset_of_nonneg (subsetD V vu z) (fun v _ _ => weightNonneg v)
      _ = f z := by rw [fdef, mass]
  · intro Z zu a p c b cp pp margin lo hi reach
    apply reach_small G thin D grp U k hk np maxD weight weightBound weightMass
      Z zu a p c b cp pp margin lo hi
    intro z hz
    obtain ⟨V, vu, size, lower⟩ := reach z hz
    exact ⟨D V z, subsetD V vu z, size, lower.trans (weightMono V vu (D V z))⟩

end

-- Charge the cost of each exceptional label once, inside its group.

section
variable {α : Type}

lemma finite_child_bound (T : Finset α) (N n k e : ℝ)
    (W E f : α → ℝ) (Low : α → Prop)
    (np : 0 < N) (nv : n ≤ N)
    (rows : ∀ z ∈ T, 0 ≤ W z ∧ W z ≤ n ∧ 0 ≤ E z ∧
      (0.9*n ≤ W z → E z ≤ 0.015 → ¬ Low z → (1-4*E z)*W z ≤ f z))
    (miss : (∑ z ∈ T, (n-W z)) ≤ 0.00029*k*n)
    (err : (∑ z ∈ T, E z * W z) ≤ (e+0.00003)*T.card*n)
    (bad : ∀ R : Finset α, R ⊆ T →
      (∀ z ∈ R, 0.9*n ≤ W z ∧ E z ≤ 0.015 ∧ Low z) →
      0.45*k*R.card ≤ N-n+0.025*N) :
    ∃ b : ℝ, 0.45*k*b ≤ N-n+0.025*N ∧
      T.card*N^2 ≤ (∑ z ∈ T, (f z)^2) + 2*T.card*N*(N-n) +
        10*N*(0.00029*k*n) + 75*N*((e+0.00003)*T.card*n) + b*N^2 := by
  classical
  let R := T.filter (fun z => 0.9*n ≤ W z ∧ E z ≤ 0.015 ∧ Low z)
  refine ⟨(R.card : ℝ), bad R (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2), ?_⟩
  have pointwise : ∀ z ∈ T, N^2 ≤ (f z)^2 + 2*N*(N-n) +
      10*N*(n-W z) + 75*N*(E z*W z) + (if z ∈ R then N^2 else 0) := by
    intro z hz
    obtain ⟨wp, wn, ep, lower⟩ := rows z hz
    have nw : 0 ≤ n-W z := sub_nonneg.mpr wn
    have ew : 0 ≤ E z*W z := mul_nonneg ep wp
    have n2 : 0 ≤ N-n := sub_nonneg.mpr nv
    have ind : 0 ≤ (if z ∈ R then N^2 else 0) := by
      split_ifs <;> positivity
    by_cases ht : 0.9*n ≤ W z
    · by_cases he : E z ≤ 0.015
      · by_cases hl : Low z
        · have hr : z ∈ R := mem_filter.mpr ⟨hz, ht, he, hl⟩
          rw [if_pos hr]
          nlinarith only [sq_nonneg (f z), mul_nonneg np.le n2,
            mul_nonneg np.le nw, mul_nonneg np.le ew]
        · have good : N ≤ f z + (N-n) + (n-W z) + 4*(E z*W z) := by
            nlinarith only [lower ht he hl]
          have twice := mul_le_mul_of_nonneg_left good (show 0 ≤ 2*N by positivity)
          nlinarith only [twice, sq_nonneg (N-f z), mul_nonneg np.le nw,
            mul_nonneg np.le ew, ind]
      · have largeErr : 0.015*(0.9*n) ≤ E z*W z :=
          mul_le_mul (le_of_lt (lt_of_not_ge he)) ht (by linarith only [wp, wn]) ep
        have cap : N ≤ 2*(N-n) + 75*(E z*W z) := by
          linarith only [largeErr, nv, wp, wn]
        have times := mul_le_mul_of_nonneg_left cap np.le
        nlinarith only [times, sq_nonneg (f z), mul_nonneg np.le nw, ind]
    · have cap : N ≤ 2*(N-n) + 10*(n-W z) := by
        linarith only [lt_of_not_ge ht, nv]
      have times := mul_le_mul_of_nonneg_left cap np.le
      nlinarith only [times, sq_nonneg (f z), mul_nonneg np.le ew, ind]
  have charge : (∑ z ∈ T, (if z ∈ R then N^2 else 0)) = R.card*N^2 := by
    have fr : T.filter (fun z => z ∈ R) = R := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun hz => ⟨(mem_filter.mp hz).1, hz⟩⟩
    rw [← sum_filter, fr, sum_const, nsmul_eq_mul]
  have summed := sum_le_sum pointwise
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at summed
  rw [charge] at summed
  have miss' := mul_le_mul_of_nonneg_left miss (show 0 ≤ 10*N by positivity)
  have err' := mul_le_mul_of_nonneg_left err (show 0 ≤ 75*N by positivity)
  calc
    _ ≤ (∑ z ∈ T, (f z)^2) + 2*T.card*N*(N-n) +
        10*N*(∑ z ∈ T, (n-W z)) + 75*N*(∑ z ∈ T, E z*W z) + R.card*N^2 := by
      linarith only [summed]
    _ ≤ _ := by linarith only [miss', err']

end

-- After two levels of selection the squared reach has total at least 0.70 times the cube of the
-- interior size.

section
variable {α : Type}

lemma finite_order_positive (S : Finset α) (k N : ℝ) (d A F V s e g : α → ℝ)
    (kp : 0 < k) (np : 0 < N)
    (rows : ∀ y ∈ S, 0 ≤ s y ∧ s y ≤ d y ∧ d y*k ≤ 1.001*N ∧ 0 ≤ A y ∧
      0 ≤ V y ∧ V y ≤ N ∧ 0 ≤ e y ∧ 0 ≤ g y ∧
      -(0.00019*N) ≤ F y ∧ -(0.551*k*d y) ≤ F y ∧ e y * V y ≤ 0.00022*N + F y)
    (mass : (∑ y ∈ S, A y) ≤ 1.0001*k*N)
    (total : (∑ y ∈ S, F y) ≤ 0.00042*k*N)
    (miss : (∑ y ∈ S, (N-V y)) ≤ 0.00029*k*N)
    (inactive : (∑ y ∈ S, (d y-s y)) ≤ 0.00065*N)
    (poor0 : ∀ R : Finset α, R ⊆ S →
      (∀ y ∈ R, A y ≤ 0.8*N ∧ 0.9*N ≤ V y ∧ F y ≤ 0) →
      (∑ y ∈ R, s y) ≤ 0.000004*N) :
    (∑ y ∈ S, max (F y) 0) ≤ 0.0011*k*N := by
  classical
  let P (y : α) := A y ≤ 0.8*N ∧ 0.9*N ≤ V y ∧ F y ≤ 0
  have bound := poor0 (S.filter P) (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  rw [sum_filter] at bound
  have row (y : α) (hy : y ∈ S) :
      max (F y) 0 ≤ F y + 0.00024*A y + 0.0019*(N - V y) +
        0.551*k*(d y-s y) + 0.551*k*(if P y then s y else 0) := by
    obtain ⟨sy, sd, _, ap, _, vn, _, _, f1, f2, _⟩ := rows y hy
    have ds := mul_nonneg kp.le (sub_nonneg.mpr sd)
    have bonus : 0 ≤ k*(if P y then s y else 0) := by
      apply mul_nonneg kp.le
      split <;> first | exact sy | exact le_rfl
    apply max_le
    · linarith only [ap, vn, ds, bonus]
    by_cases fp : F y ≤ 0
    · by_cases va : 0.9*N ≤ V y
      · by_cases ac : A y ≤ 0.8*N
        · rw [if_pos (show P y from ⟨ac, va, fp⟩)]
          linarith only [ap, vn, f2]
        · linarith only [ac, np, vn, ds, bonus, f1]
      · linarith only [va, ap, ds, bonus, f1]
    · linarith only [fp, ap, vn, ds, bonus]
  have all_rows := sum_le_sum row
  simp only [sum_add_distrib, ← mul_sum, P] at all_rows
  linarith only [all_rows, total, mass, miss, mul_le_mul_of_nonneg_left inactive kp.le,
    mul_le_mul_of_nonneg_left bound kp.le, mul_pos kp np]

lemma finite_order_coverage (S : Finset α) (k N : ℝ) (d A F V s e g : α → ℝ)
    (kp : 0 < k) (np : 0 < N)
    (rows : ∀ y ∈ S, 0 ≤ s y ∧ s y ≤ d y ∧ d y*k ≤ 1.001*N ∧ 0 ≤ A y ∧
      0 ≤ V y ∧ V y ≤ N ∧ 0 ≤ e y ∧ 0 ≤ g y ∧
      -(0.00019*N) ≤ F y ∧ -(0.551*k*d y) ≤ F y ∧ e y * V y ≤ 0.00022*N + F y)
    (cov : 0.99924*N ≤ ∑ y ∈ S, d y)
    (miss : (∑ y ∈ S, (N-V y)) ≤ 0.00029*k*N)
    (inactive : (∑ y ∈ S, (d y-s y)) ≤ 0.00065*N)
    (poor1 : ∀ R : Finset α, R ⊆ S →
      (∀ y ∈ R, A y ≤ 0.8*N ∧ 0.9*N ≤ V y ∧ F y ≤ 0.012*N) →
      (∑ y ∈ R, s y) ≤ 0.012*N)
    (pos : (∑ y ∈ S, max (F y) 0) ≤ 0.0011*k*N) :
    0.89*N ≤ ∑ y ∈ S.filter (fun y => 0.8*N < A y ∧ 0.9*N ≤ V y), s y := by
  classical
  let P (y : α) := A y ≤ 0.8*N ∧ 0.9*N ≤ V y ∧ F y ≤ 0.012*N
  have bound := poor1 (S.filter P) (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)
  rw [sum_filter] at bound
  have row (y : α) (hy : y ∈ S) :
      k*s y ≤ k*(if 0.8*N < A y ∧ 0.9*N ≤ V y then s y else 0) +
        k*(if P y then s y else 0) + 10.01*(N-V y) + 84*max (F y) 0 := by
    obtain ⟨sy, sd, dk, _, _, vn, _⟩ := rows y hy
    have sk := (mul_le_mul_of_nonneg_right sd kp.le).trans dk
    have fp : 0 ≤ max (F y) 0 := le_max_right _ _
    have cost : 0 ≤ k*(if P y then s y else 0) := by
      apply mul_nonneg kp.le
      split <;> first | exact sy | exact le_rfl
    by_cases good : 0.8*N < A y ∧ 0.9*N ≤ V y
    · rw [if_pos good]
      linarith only [cost, vn, fp]
    rw [if_neg good]
    by_cases va : 0.9*N ≤ V y
    · have ac : A y ≤ 0.8*N := le_of_not_gt fun h => good ⟨h, va⟩
      by_cases fc : F y ≤ 0.012*N
      · rw [if_pos (show P y from ⟨ac, va, fc⟩)]
        linarith only [vn, fp]
      · linarith only [np, cost, vn, sk, fc, le_max_left (F y) 0]
    · linarith only [sk, cost, fp, va]
  have all_rows := sum_le_sum row
  simp only [sum_add_distrib, ← mul_sum, P] at all_rows
  rw [sum_sub_distrib] at inactive
  rw [sum_filter]
  apply (mul_le_mul_iff_right₀ kp).mp
  linarith only [all_rows, miss, pos, mul_le_mul_of_nonneg_left bound kp.le,
    mul_le_mul_of_nonneg_left cov kp.le, mul_le_mul_of_nonneg_left inactive kp.le,
    mul_pos kp np]

lemma finite_order_costs (S W : Finset α) (ws : W ⊆ S)
    (k N : ℝ) (d A F V s e g : α → ℝ) (kp : 0 < k) (np : 0 < N)
    (rows : ∀ y ∈ S, 0 ≤ s y ∧ s y ≤ d y ∧ d y*k ≤ 1.001*N ∧ 0 ≤ A y ∧
      0 ≤ V y ∧ V y ≤ N ∧ 0 ≤ e y ∧ 0 ≤ g y ∧
      -(0.00019*N) ≤ F y ∧ -(0.551*k*d y) ≤ F y ∧ e y * V y ≤ 0.00022*N + F y)
    (sumd : (∑ y ∈ S, d y) ≤ N)
    (miss : (∑ y ∈ S, (N-V y)) ≤ 0.00029*k*N)
    (pos : (∑ y ∈ S, max (F y) 0) ≤ 0.0011*k*N) :
    (∑ y ∈ W, s y*(N-V y)) ≤ 0.00030*N^2 ∧
    (∑ y ∈ W, (e y+0.00003)*s y*V y) ≤ 0.0014*N^2 := by
  have gap (y : α) (hy : y ∈ S) :
      k*(s y*(N-V y)) ≤ (1.001*N)*(N-V y) := by
    obtain ⟨_, sd, dk, _, _, vn, _⟩ := rows y hy
    have sk := (mul_le_mul_of_nonneg_right sd kp.le).trans dk
    linarith only [mul_le_mul_of_nonneg_right sk (sub_nonneg.mpr vn)]
  have energy (y : α) (hy : y ∈ S) :
      k*((e y+0.00003)*s y*V y) ≤
        (0.00025*k*N)*d y + (1.001*N)*max (F y) 0 := by
    obtain ⟨sy, sd, dk, _, _, vn, _, _, _, _, ev⟩ := rows y hy
    have sk := (mul_le_mul_of_nonneg_right sd kp.le).trans dk
    have step : (e y+0.00003)*V y ≤ 0.00025*N + max (F y) 0 := by
      linarith only [ev, vn, le_max_left (F y) 0]
    have base := mul_le_mul_of_nonneg_right step (mul_nonneg kp.le sy)
    have main := mul_le_mul_of_nonneg_right sd (mul_nonneg kp.le np.le)
    have err := mul_le_mul_of_nonneg_right sk (le_max_right (F y) 0)
    linarith only [base, main, err]
  constructor
  · have all_gap := sum_le_sum gap
    rw [← mul_sum, ← mul_sum] at all_gap
    have rest : (∑ y ∈ W, s y*(N-V y)) ≤ ∑ y ∈ S, s y*(N-V y) := by
      apply sum_le_sum_of_subset_of_nonneg ws
      intro y hy _
      obtain ⟨sy, _, _, _, _, vn, _⟩ := rows y hy
      exact mul_nonneg sy (sub_nonneg.mpr vn)
    refine rest.trans ?_
    apply (mul_le_mul_iff_right₀ kp).mp
    linarith only [all_gap, mul_le_mul_of_nonneg_left miss np.le,
      mul_pos kp (pow_pos np 2)]
  · have all_energy := sum_le_sum energy
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at all_energy
    have rest : (∑ y ∈ W, (e y+0.00003)*s y*V y) ≤
        ∑ y ∈ S, (e y+0.00003)*s y*V y := by
      apply sum_le_sum_of_subset_of_nonneg ws
      intro y hy _
      obtain ⟨sy, _, _, _, vp, _, ep, _⟩ := rows y hy
      positivity
    refine rest.trans ?_
    apply (mul_le_mul_iff_right₀ kp).mp
    linarith only [all_energy, mul_le_mul_of_nonneg_left pos np.le,
      mul_le_mul_of_nonneg_left sumd (mul_nonneg kp.le np.le), mul_pos kp (pow_pos np 2)]

lemma finite_order_row (k N s e V g b : ℝ) (kp : 0 < k) (np : 0 < N)
    (vn : V ≤ N) (bb : 0.45*k*b ≤ N-V+0.025*N)
    (body : s*N^2 ≤ g + 2*s*N*(N-V) + 10*N*(0.00029*k*V) +
          75*N*((e+0.00003)*s*V) + b*N^2) :
    (0.45*k*N^2)*s ≤ (0.45*k)*g + (0.9*k*N)*(s*(N-V)) +
      (0.001305*k^2*N+0.025*N^2)*N + (33.75*k*N)*((e+0.00003)*s*V) + N^2*(N-V) := by
  have left := mul_le_mul_of_nonneg_left body kp.le
  have exc := mul_le_mul_of_nonneg_right bb (sq_nonneg N)
  have cap := mul_le_mul_of_nonneg_right vn (mul_nonneg (sq_nonneg k) np.le)
  linarith only [left, exc, cap]

lemma finite_order_finish (k N L G D M E X : ℝ)
    (kp : 0 < k) (np : 0 < N) (nl : 0.9997*k^2 ≤ N)
    (count : 0.89*N ≤ L)
    (mass : M ≤ 1.251*k*N) (miss : X ≤ 0.00029*k*N)
    (gap : D ≤ 0.00030*N^2) (energy : E ≤ 0.0014*N^2)
    (moment : G ≤ 1.001*k^2*N^2 + 0.000000001*N^3)
    (bound : (0.45*k*N^2)*L ≤ (0.45*k)*G + (0.9*k*N)*D +
      (0.001305*k^2*N+0.025*N^2)*M + (33.75*k*N)*E + N^2*X) :
    N ≤ 1.6*k^2 := by
  have left := mul_le_mul_of_nonneg_right count (mul_nonneg kp.le (sq_nonneg N))
  have cost := mul_le_mul_of_nonneg_right gap (mul_nonneg kp.le np.le)
  have upper := mul_le_mul_of_nonneg_right energy (mul_nonneg kp.le np.le)
  have charge := mul_le_mul_of_nonneg_right miss (sq_nonneg N)
  have pos : 0 ≤ 0.001305*k^2*N+0.025*N^2 := by positivity
  have size := mul_le_mul_of_nonneg_left mass pos
  have prior := mul_le_mul_of_nonneg_right nl (mul_nonneg kp.le (sq_nonneg N))
  have strong : 0.70*N^3 ≤ G := by
    apply (mul_le_mul_iff_right₀ kp).mp
    linarith only [left, bound, cost, upper, charge, size, prior, mul_pos kp (pow_pos np 3)]
  apply (mul_le_mul_iff_right₀ (pow_pos np 2)).mp
  linarith only [strong, moment, pow_pos np 3]

lemma finite_order_bound (S : Finset α) (k N : ℝ) (d A F V s e g : α → ℝ)
    (kp : 10^10 ≤ k) (np : 0 < N) (nl : 0.9997*k^2 ≤ N)
    (rows : ∀ y ∈ S, 0 ≤ s y ∧ s y ≤ d y ∧ d y*k ≤ 1.001*N ∧ 0 ≤ A y ∧
      0 ≤ V y ∧ V y ≤ N ∧ 0 ≤ e y ∧ 0 ≤ g y ∧
      -(0.00019*N) ≤ F y ∧ -(0.551*k*d y) ≤ F y ∧ e y * V y ≤ 0.00022*N + F y)
    (mass : (∑ y ∈ S, A y) ≤ 1.0001*k*N)
    (cov : 0.99924*N ≤ ∑ y ∈ S, d y) (sumd : (∑ y ∈ S, d y) ≤ N)
    (total : (∑ y ∈ S, F y) ≤ 0.00042*k*N)
    (miss : (∑ y ∈ S, (N-V y)) ≤ 0.00029*k*N)
    (inactive : (∑ y ∈ S, (d y-s y)) ≤ 0.00065*N)
    (poor0 : ∀ R : Finset α, R ⊆ S →
      (∀ y ∈ R, A y ≤ 0.8*N ∧ 0.9*N ≤ V y ∧ F y ≤ 0) →
      (∑ y ∈ R, s y) ≤ 0.000004*N)
    (poor1 : ∀ R : Finset α, R ⊆ S →
      (∀ y ∈ R, A y ≤ 0.8*N ∧ 0.9*N ≤ V y ∧ F y ≤ 0.012*N) →
      (∑ y ∈ R, s y) ≤ 0.012*N)
    (child : ∀ y ∈ S, 0.8*N < A y → 0.9*N ≤ V y →
      ∃ b : ℝ, 0.45*k*b ≤ N-V y+0.025*N ∧
        s y*N^2 ≤ g y + 2*s y*N*(N-V y) + 10*N*(0.00029*k*V y) +
          75*N*((e y+0.00003)*s y*V y) + b*N^2)
    (moment : (∑ y ∈ S, g y) ≤ 1.001*k^2*N^2 + 0.000000001*N^3) :
    N ≤ 1.6*k^2 := by
  have kpos : 0 < k := by linarith only [kp]
  have pos := finite_order_positive S k N d A F V s e g kpos np rows mass total miss inactive poor0
  let W := S.filter (fun y => 0.8*N < A y ∧ 0.9*N ≤ V y)
  have ws : W ⊆ S := filter_subset _ _
  have count : 0.89*N ≤ ∑ y ∈ W, s y :=
    finite_order_coverage S k N d A F V s e g kpos np rows cov miss inactive poor1 pos
  obtain ⟨gap, energy⟩ :=
    finite_order_costs S W ws k N d A F V s e g kpos np rows sumd miss pos
  have weight : (∑ _y ∈ W, N) ≤ 1.251*k*N := by
    have lower : (∑ _y ∈ W, 0.8*N) ≤ ∑ y ∈ S, A y := calc
      _ ≤ ∑ y ∈ W, A y := by
        apply sum_le_sum
        intro y hy
        exact (mem_filter.mp hy).2.1.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ws (fun y hy _ => (rows y hy).2.2.2.1)
    rw [sum_const, nsmul_eq_mul] at lower ⊢
    linarith only [lower, mass, mul_pos kpos np]
  have rest : (∑ y ∈ W, (N-V y)) ≤ 0.00029*k*N := by
    refine le_trans ?_ miss
    apply sum_le_sum_of_subset_of_nonneg ws
    intro y hy _
    obtain ⟨_, _, _, _, _, vn, _⟩ := rows y hy
    exact sub_nonneg.mpr vn
  have upper : (∑ y ∈ W, g y) ≤ 1.001*k^2*N^2 + 0.000000001*N^3 := by
    refine le_trans ?_ moment
    apply sum_le_sum_of_subset_of_nonneg ws
    intro y hy _
    obtain ⟨_, _, _, _, _, _, _, gp, _⟩ := rows y hy
    exact gp
  have row (y : α) (hy : y ∈ W) :
      (0.45*k*N^2)*s y ≤ (0.45*k)*g y + (0.9*k*N)*(s y*(N-V y)) +
      (0.001305*k^2*N+0.025*N^2)*N + (33.75*k*N)*((e y+0.00003)*s y*V y) +
      N^2*(N-V y) := by
    obtain ⟨hs, rich, large⟩ := mem_filter.mp hy
    obtain ⟨b, bb, body⟩ := child y hs rich large
    obtain ⟨_, _, _, _, _, vn, _⟩ := rows y hs
    exact finite_order_row k N (s y) (e y) (V y) (g y) b kpos np vn bb body
  have all_rows := sum_le_sum row
  simp only [sum_add_distrib, ← mul_sum] at all_rows
  exact finite_order_finish k N _ _ _ _ _ _ kpos np nl count weight rest gap energy upper all_rows

end

-- The first objective is the deficit plus 0.00003 per step. The error E includes one extra
-- step.

section
variable {α : Type} [DecidableEq α]
lemma shallow (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (J : ℝ) (base : Finset α) (jup : J ≤ 21)
    (E : ℕ → Finset α → Finset α → ℝ)
    (formula : ∀ t U S, E t U S = r t U S + 0.00003*t - J + 0.00003)
    (minimum : ∀ u V T, P u V T → 25*u ≤ k → V ⊆ base → 0.00003 ≤ E u V T)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (time : t ≤ 710000) (ub : U ⊆ base) (eh : E t U S ≤ 2)
    (m : ℝ) (me : m = (k:ℝ)+20-t-r t U S) (F : α → ℝ)
    (defF : ∀ y ∈ S, F y = M (D U y) U - (m-1)*(D U y).card) :
    25*t ≤ k ∧ 25*(t+1) ≤ k ∧ (4*(t:ℝ)+40 ≤ 0.00029*k) ∧
    0 ≤ E t U S ∧ r t U S ≤ 23 ∧ 0.9999*(k:ℝ) ≤ m-1 ∧ m ≤ 1.0001*(k:ℝ) ∧
    0.9997*(k:ℝ)^2 ≤ U.card ∧
    (∀ z, ((D U z).card : ℝ)*k ≤ 2.01*U.card) ∧
    (∀ y ∈ S, (U.card:ℝ) - M U S - E t U S*U.card ≤ F y ∧
      -(0.551*(k:ℝ)*(D U y).card) ≤ F y) ∧
    (∑ y ∈ S, F y) ≤ (S.card:ℝ)*((U.card:ℝ)-M U S) ∧
    (0.75*(k:ℝ) ≤ (S.card:ℝ) → (1-4*E t U S)*U.card ≤ M U S) ∧
    ((S.card:ℝ) < 0.75*(k:ℝ) → M U S ≤ 4*E t U S*U.card ∧
      ∀ y ∈ S, (1-5*E t U S)*U.card ≤ M (D U y) U ∧
        ((D U y).card : ℝ)*k ≤ 5.25*E t U S*U.card) ∧
    ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      0 ≤ E (t+1) V (L (D U y) V) ∧ M V (L (D U y) V) ≤ M (D U y) U ∧
      E (t+1) V (L (D U y) V)*V.card ≤
        (E t U S+0.00003)*U.card + F y-U.card+M U S := by
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  have tr : (t:ℝ) ≤ 710000 := by exact_mod_cast time
  have ht : 25*t ≤ k := by omega
  have step : 25*(t+1) ≤ k := by omega
  have miss : 4*(t:ℝ)+40 ≤ 0.00029*k := by linarith only [kr,tr]
  have ep : 0 ≤ E t U S := by linarith only [minimum t U S pu ht ub]
  obtain ⟨ua,_,_,sn,_,_,_,lost,_⟩ := info t U S pu
  obtain ⟨nn,np,_,_,_,_,size,pos,part,tot,budget,rows,rest,flow⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m me F defF
  have r23 : r t U S ≤ 23 := by
    linarith only [jup,eh,formula t U S,Nat.cast_nonneg (α := ℝ) t]
  have lo : 0.9999*(k:ℝ) ≤ m-1 := by linarith only [kr,tr,r23,me]
  have up : m ≤ 1.0001*(k:ℝ) := by
    linarith only [me,kr,nn,Nat.cast_nonneg (α := ℝ) t]
  have bound : 0.9997*(k:ℝ)^2 ≤ U.card := by
    have slk : 0.99989*(k:ℝ) ≤ m-2 := by linarith only [kr,lo]
    have h := (pow_le_pow_left₀ (show 0 ≤ 0.99989*(k:ℝ) by positivity) slk 2).trans
      (size (by linarith only [lo,kr]))
    linarith only [h,sq_nonneg (k:ℝ)]
  have wl (v : α) (hv : v ∈ U) : 0.499*(k:ℝ) ≤ ∑ a ∈ U, w v a := by
    have outside := degree_majorant G w wb wn v (A \ U)
    rw [← grp] at outside
    have l : ((D (A \ U) v).card : ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast lost v hv
    linarith only [minA v (ua hv),outside,l,sum_sdiff ua (f := w v),kr,tr]
  have dm (z : α) : ((D U z).card : ℝ)*k ≤ 2.01*U.card := by
    have h := neighbors_bound G thin U (0.499*k)
      (fun v hv => (wl v hv).trans (degree_majorant G w wb wn v U)) z
    rw [← grp] at h
    linarith only [h,mul_le_mul_of_nonneg_right kr
      (Nat.cast_nonneg (α := ℝ) (D U z).card)]
  have next (y : α) (hy : y ∈ S) (V : Finset α) (cv : C (U \ D U y) V) :
      0.00003 ≤ E (t+1) V (L (D U y) V) :=
    minimum _ _ _ (nextP _ _ _ pu y hy V cv) step
      ((((cmp _ _).mp cv).1.trans sdiff_subset).trans ub)
  have shift (y : α) (V : Finset α) :
      E (t+1) V (L (D U y) V) =
        r (t+1) V (L (D U y) V)-r t U S+E t U S+0.00003 := by
    rw [formula,formula,Nat.cast_add,Nat.cast_one]
    ring
  have cost (y : α) (hy : y ∈ S) :=
    (flow y hy _ rfl).2.2.1 (E t U S) (by
      intro V cv
      linarith only [shift y V,next y hy V cv])
  have subT (y : α) : ((U \ D U y).card : ℝ) ≤ U.card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  have floorF (y : α) (hy : y ∈ S) : (U.card:ℝ) - M U S - E t U S*U.card ≤ F y := by
    linarith only [(cost y hy).1,mul_le_mul_of_nonneg_left (subT y) ep]
  obtain ⟨sumF,little,heavy⟩ :=
    finite_loss_split S sn k U.card m (M U S) (E t U S) (by exact_mod_cast hk)
      (by linarith only [lo,kr]) (by linarith only [up,kr])
      (fun y => ((D U y).card : ℝ)) (fun y => M (D U y) U) F
      pos part tot (fun y hy => (rows y hy).2.1) budget defF floorF
  refine ⟨ht,step,miss,ep,r23,lo,up,bound,dm,?_,sumF,heavy,?_,?_⟩
  · intro y hy
    have sub : D U y ⊆ U := by rw [grp]; exact filter_subset _ _
    have h := sum_le_sum (s := D U y) (fun v hv => wl v (sub hv))
    rw [sum_const,nsmul_eq_mul,← mass] at h
    refine ⟨floorF y hy,?_⟩
    have dp : 0 ≤ ((D U y).card : ℝ) := Nat.cast_nonneg _
    linarith only [h,defF y hy,mul_le_mul_of_nonneg_right up dp,dp,
      mul_le_mul_of_nonneg_right kr dp]
  · intro small
    have q := part.trans (little small)
    refine ⟨q,?_⟩
    intro y hy
    have p : 0 ≤ ((D U y).card : ℝ) := Nat.cast_nonneg _
    have low := mul_le_mul_of_nonneg_right lo p
    constructor <;> linarith only [floorF y hy,q,defF y hy,low,(rows y hy).2.1,
      mul_le_mul_of_nonneg_right kr p,p,mul_nonneg ep np.le]
  · intro y hy V cv
    have vn : (V.card:ℝ) ≤ U.card := (Nat.cast_le.mpr
      (card_le_card ((cmp _ _).mp cv).1)).trans (subT y)
    refine ⟨by linarith only [next y hy V cv],((flow y hy _ rfl).1 V cv).2,?_⟩
    rw [shift]
    linarith only [(cost y hy).2 V cv,vn,mul_le_mul_of_nonneg_left (subT y) ep]

end

-- At the minimum or one level below, the boundary has at least 0.75k
-- labels.

section
variable {α : Type} [DecidableEq α]
lemma shallow_start (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (J : ℝ) (base : Finset α) (jup : J ≤ 21)
    (E : ℕ → Finset α → Finset α → ℝ)
    (formula : ∀ t U S, E t U S = r t U S + 0.00003*t - J + 0.00003)
    (minimum : ∀ u V T, P u V T → 25*u ≤ k → V ⊆ base → 0.00003 ≤ E u V T)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (ht : 25*t ≤ k)
    (ub : U ⊆ base) (exactJ : r t U S + 0.00003*t = J) :
    ∃ u V T, P u V T ∧ u ≤ 700001 ∧ V ⊆ base ∧
      E u V T ≤ 0.00019 ∧ 0.75*(k:ℝ) ≤ (T.card:ℝ) := by
  let m := (k:ℝ)+20-t-r t U S
  let F := fun y => M (D U y) U - (m-1)*(D U y).card
  obtain ⟨nn,np,_,_,_,_,_,_,_,_,_,_,rest,flow⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m rfl F (fun _ _ => rfl)
  have time : t ≤ 700000 := by
    have z : (t:ℝ) ≤ 700000 := by linarith only [exactJ,jup,nn]
    exact_mod_cast z
  have err : E t U S = 0.00003 := by
    rw [formula,exactJ]
    ring
  rcases le_or_gt (0.75*(k:ℝ)) (S.card:ℝ) with hit|no
  · exact ⟨t,U,S,pu,by omega,ub,by linarith only [err],hit⟩
  obtain ⟨_,step,_,_,_,lo,_,_,_,_,_,_,small,_⟩ :=
    shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum
      t U S pu (by omega) ub (by linarith only [err]) m rfl F (fun _ _ => rfl)
  obtain ⟨y,hy⟩ := (info t U S pu).2.2.2.1
  have gap : 0 ≤ m-1 := by linarith only [lo,Nat.cast_nonneg (α := ℝ) k]
  have q := (small no).1
  rw [err] at q
  have good : F y + M U S - M (D U y) U ≤ 0.000123*(U \ D U y).card := by
    unfold F
    linarith only [q,mul_nonneg gap (Nat.cast_nonneg (α := ℝ) (D U y).card),
      (rest y hy).2.2,np]
  obtain ⟨V,cv,hv⟩ := (flow y hy _ rfl).2.2.2 (0.000123) good
  let T := L (D U y) V
  have pv : P (t+1) V T := nextP _ _ _ pu y hy V cv
  have vb := (((cmp _ _).mp cv).1.trans sdiff_subset).trans ub
  let n := (k:ℝ)+20-((t+1:ℕ):ℝ)-r (t+1) V T
  let H := fun z => M (D V z) V - (n-1)*(D V z).card
  obtain ⟨_,vp,_,_,_,_,_,_,part,tot,_⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      (t+1) V T pv step n rfl H (fun _ _ => rfl)
  change (r (t+1) V T - r t U S + 1 - 0.000123)*V.card ≤ M V T at hv
  have near : E (t+1) V T ≤ 0.00019 := by
    have diff : r (t+1) V T - r t U S + 1 - 0.000123 ≤ 1 :=
      le_of_mul_le_mul_right (by rw [one_mul]; exact hv.trans (part.trans tot)) vp
    rw [formula,Nat.cast_add,Nat.cast_one]
    linarith only [exactJ,diff]
  refine ⟨t+1,V,T,pv,by omega,vb,near,?_⟩
  by_contra! noV
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,smallV,_⟩ :=
    shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum
      (t+1) V T pv (by omega) vb (by linarith only [near]) n rfl H (fun _ _ => rfl)
  have cmpV : r (t+1) V T - r t U S + 1 - 0.000123 ≤ 4*E (t+1) V T :=
    le_of_mul_le_mul_right (hv.trans (smallV noV).1) vp
  have minV := minimum _ _ _ pv step vb
  have form := formula (t+1) V T
  rw [Nat.cast_add,Nat.cast_one] at form
  linarith only [exactJ,minV,form,cmpV,near]

end

-- Choose components simultaneously and keep the total error weighted by their
-- sizes.

section
variable {α : Type} [Fintype α] [DecidableEq α]
lemma shallow_layer (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (J : ℝ) (base : Finset α) (jup : J ≤ 21)
    (E : ℕ → Finset α → Finset α → ℝ)
    (formula : ∀ t U S, E t U S = r t U S + 0.00003*t - J + 0.00003)
    (minimum : ∀ u V T, P u V T → 25*u ≤ k → V ⊆ base → 0.00003 ≤ E u V T)
    (hc : G.Connected) (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (length : G.path ≤ 2*k + 1)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (time : t ≤ 700002) (ub : U ⊆ base) (eh : E t U S ≤ 2) :
    ∃ V : α → Finset α, (∀ y ∈ S, C (U \ D U y) (V y)) ∧
      (∑ y ∈ S, ((U.card:ℝ)-(V y).card)) ≤ 0.00029*(k:ℝ)*U.card ∧
      (∑ y ∈ S, E (t+1) (V y) (L (D U y) (V y)) * (V y).card) ≤
        (E t U S+0.00003)*S.card*U.card ∧
      (∑ y ∈ S, (((D U y).card : ℝ)- (L (D U y) (V y)).card)) ≤ 0.00065*U.card ∧
    ∀ R : Finset α, R ⊆ S →
      ∃ Z : Finset α, Z ⊆ U ∧
        (∀ z ∈ Z, ∃ y ∈ R, z ∈ L (D U y) (V y)) ∧
        (∀ f : α → ℝ, (∑ y ∈ R, ∑ z ∈ L (D U y) (V y), f z) = ∑ z ∈ Z, f z) ∧
        (∑ y ∈ R, ((L (D U y) (V y)).card : ℝ)) = (Z.card : ℝ) := by
  let m := (k:ℝ)+20-t-r t U S
  let F := fun y => M (D U y) U - (m-1)*(D U y).card
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  have kp : 0 < (k:ℝ) := by linarith only [kr]
  obtain ⟨ht,_,tb,_,_,_,_,_,_,_,sumF,_,_,flow⟩ :=
    shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum
      t U S pu (by omega) ub eh m rfl F (fun _ _ => rfl)
  obtain ⟨ua,_,cu,_,dis,_,one,lost,_⟩ := info t U S pu
  obtain ⟨_,np,low,_,_,_,_,_,_,_,_,_,rest,_⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m rfl F (fun _ _ => rfl)
  obtain ⟨V,chosen,miss⟩ := choose_components G thin C cmp D grp k hk A
    hc I hi inc large minimal length t ht U S ua cu dis one lost low (fun y hy => (rest y hy).1)
  have bound := miss.trans (mul_le_mul_of_nonneg_right tb np.le)
  have sub (y : α) (hy : y ∈ S) := ((cmp _ _).mp (chosen y hy)).1
  refine ⟨V,chosen,bound,?_,finite_active G thin D grp L live U S dis one V sub k kp low bound⟩
  have h := sum_le_sum (s := S) fun y hy => (flow y hy (V y) (chosen y hy)).2.2
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib] at h
  simp only [sum_const,nsmul_eq_mul] at h
  linarith only [h,sumF]

end

-- Count the exceptional labels for one fixed large component. Within that component the next
-- groups are disjoint.

section
variable {α : Type} [Fintype α] [DecidableEq α]
lemma shallow_child (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (J : ℝ) (base : Finset α) (jup : J ≤ 21)
    (E : ℕ → Finset α → Finset α → ℝ)
    (formula : ∀ t U S, E t U S = r t U S + 0.00003*t - J + 0.00003)
    (minimum : ∀ u V T, P u V T → 25*u ≤ k → V ⊆ base → 0.00003 ≤ E u V T)
    (hc : G.Connected) (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (length : G.path ≤ 2*k + 1)
    (t : ℕ) (U V T : Finset α) (pv : P t V T) (time : t ≤ 700002)
    (vb : V ⊆ base) (eh : E t V T ≤ 2)
    (y : α) (yu : y ∉ U) (su : T ⊆ D U y) (vu : V ⊆ U)
    (np : 0 < (U.card:ℝ)) (big : 0.9*(U.card:ℝ) ≤ V.card)
    (low : ∀ v ∈ U, 0.45*(k:ℝ) ≤ ((D U v).card : ℝ))
    (f : α → ℝ) (mono : ∀ B : Finset α, B ⊆ U → ∀ z, M (D B z) B ≤ f z)
    (reach : ∀ Z : Finset α, Z ⊆ U → ∀ a p c b : ℝ,
      0 < c → 0 < p → c*a+0.04 ≤ p → 0.00000001 ≤ b →
      1.001+0.000000001*c^2 ≤ b*p^2*c^2 →
      (∀ z ∈ Z, ∃ V : Finset α, V ⊆ U ∧
        ((D V z).card : ℝ)*k ≤ a*U.card ∧ p*U.card ≤ M (D V z) V) →
      (Z.card : ℝ) ≤ b*U.card) :
    ∃ b : ℝ, 0.45*(k:ℝ)*b ≤ (U.card:ℝ)-V.card+0.025*U.card ∧
      (T.card:ℝ)*(U.card:ℝ)^2 ≤ (∑ z ∈ T, (f z)^2) +
        2*(T.card:ℝ)*(U.card:ℝ)*((U.card:ℝ)-V.card) + 10*(U.card:ℝ)*(0.00029*(k:ℝ)*V.card) +
        75*(U.card:ℝ)*((E t V T+0.00003)*T.card*V.card) + b*(U.card:ℝ)^2 := by
  have vn : (V.card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card vu)
  obtain ⟨W,chosen,miss,err,inactive,sets⟩ :=
    shallow_layer G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum hc I hi inc large minimal length
      t V T pv time vb eh
  let B := fun z => L (D V z) (W z)
  let ε := fun z => E (t+1) (W z) (B z)
  let Low := fun z => ((B z).card:ℝ) < 0.75*(k:ℝ)
  have sub (z : α) (hz : z ∈ T) : W z ⊆ V := ((cmp _ _).mp (chosen z hz)).1.trans sdiff_subset
  have pw (z : α) (hz : z ∈ T) : P (t+1) (W z) (B z) :=
    nextP _ _ _ pv z hz _ (chosen z hz)
  have nonneg (z : α) (hz : z ∈ T) : 0 ≤ ε z := by
    have ht' : 25*(t+1) ≤ k := by omega
    exact le_trans (by norm_num) (minimum _ _ _ (pw z hz) ht' ((sub z hz).trans vb))
  have localState (z : α) (hz : z ∈ T) (sm : ε z ≤ 0.015) :=
    shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum
      (t+1) (W z) (B z) (pw z hz) (by omega) ((sub z hz).trans vb)
      (sm.trans (by norm_num))
      ((k:ℝ)+20-((t+1:ℕ):ℝ)-r (t+1) (W z) (B z)) rfl
      (fun a => M (D (W z) a) (W z) -
        ((k:ℝ)+20-((t+1:ℕ):ℝ)-r (t+1) (W z) (B z)-1)*(D (W z) a).card)
      (fun _ _ => rfl)
  refine finite_child_bound T U.card V.card k (E t V T)
    (fun z => ((W z).card:ℝ)) ε f Low np vn ?_ miss err ?_
  · intro z hz
    refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card (sub z hz)),nonneg z hz,?_⟩
    intro _ small high
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,heavy,_⟩ := localState z hz small
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,flow⟩ :=
      shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum
        t V T pv (by omega) vb eh ((k:ℝ)+20-t-r t V T) rfl
        (fun a => M (D V a) V - ((k:ℝ)+20-t-r t V T-1)*(D V a).card) (fun _ _ => rfl)
    exact (heavy (le_of_not_gt high)).trans
      (((flow _ hz _ (chosen z hz)).2.1).trans (mono V vu z))
  · intro R rt bad
    obtain ⟨Z,zv,rep,_,count⟩ := sets R rt
    have reachZ : (Z.card:ℝ) ≤ 0.024*U.card := by
      refine reach Z (zv.trans vu) 0.079 0.745 8.9 0.024
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      intro a ha
      obtain ⟨z,hz,az⟩ := rep a ha
      obtain ⟨size,sm,little⟩ := bad z hz
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,light,_⟩ := localState z (rt hz) sm
      obtain ⟨hit,deg⟩ := (light little).2 a az
      have wu := (sub z (rt hz)).trans vu
      have wv : ((W z).card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card wu)
      change E (t+1) (W z) (B z) ≤ 0.015 at sm
      have ep := mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg (α := ℝ) (W z).card)
      refine ⟨W z,wu,?_,?_⟩
      · linarith only [deg,ep,wv,np]
      · linarith only [hit,ep,size,big,np]
    have loss : (∑ z ∈ R, (((D V z).card:ℝ)- (L (D V z) (W z)).card)) ≤
        0.00065*V.card := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg rt ?_) inactive
      intro z _ _
      apply sub_nonneg.mpr
      apply Nat.cast_le.mpr
      exact card_le_card (fun a ha => ((live _ _ _).mp ha).1)
    rw [sum_sub_distrib,count] at loss
    have qty := finite_missed G thin D grp U V R y yu (rt.trans su) vu k low
    linarith only [qty,vn,loss,reachZ,np]

end

-- Bound the active members of low-mass groups at two different thresholds.

section
variable {α : Type} [DecidableEq α]

lemma shallow_poor (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (J : ℝ) (base : Finset α) (jup : J ≤ 21)
    (E : ℕ → Finset α → Finset α → ℝ)
    (formula : ∀ t U S, E t U S = r t U S + 0.00003*t - J + 0.00003)
    (minimum : ∀ u V T, P u V T → 25*u ≤ k → V ⊆ base → 0.00003 ≤ E u V T)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (time : t ≤ 700001) (ub : U ⊆ base) (eh : E t U S ≤ 0.00019)
    (m : ℝ) (me : m = (k:ℝ)+20-t-r t U S) (F : α → ℝ)
    (defF : ∀ y ∈ S, F y = M (D U y) U - (m-1)*(D U y).card)
    (V : α → Finset α) (chosen : ∀ y ∈ S, C (U \ D U y) (V y))
    (sets : ∀ R : Finset α, R ⊆ S →
      ∃ Z : Finset α, Z ⊆ U ∧
        (∀ z ∈ Z, ∃ y ∈ R, z ∈ L (D U y) (V y)) ∧
        (∀ f : α → ℝ, (∑ y ∈ R, ∑ z ∈ L (D U y) (V y), f z) = ∑ z ∈ Z, f z) ∧
        (∑ y ∈ R, ((L (D U y) (V y)).card : ℝ)) = (Z.card : ℝ))
    (reach : ∀ Z : Finset α, Z ⊆ U → ∀ a p c b : ℝ,
      0 < c → 0 < p → c*a+0.04 ≤ p → 0.00000001 ≤ b →
      1.001+0.000000001*c^2 ≤ b*p^2*c^2 →
      (∀ z ∈ Z, ∃ V : Finset α, V ⊆ U ∧
        ((D V z).card : ℝ)*k ≤ a*U.card ∧ p*U.card ≤ M (D V z) V) →
      (Z.card : ℝ) ≤ b*U.card) :
    (∀ R : Finset α, R ⊆ S →
      (∀ y ∈ R, M (D U y) U ≤ 0.8*U.card ∧ 0.9*(U.card : ℝ) ≤ (V y).card ∧ F y ≤ 0) →
      (∑ y ∈ R, ((L (D U y) (V y)).card:ℝ)) ≤ 0.000004*U.card) ∧
    (∀ R : Finset α, R ⊆ S →
      (∀ y ∈ R, M (D U y) U ≤ 0.8*U.card ∧ 0.9*(U.card : ℝ) ≤ (V y).card ∧ F y ≤ 0.012*U.card) →
      (∑ y ∈ R, ((L (D U y) (V y)).card:ℝ)) ≤ 0.012*U.card) := by
  obtain ⟨ht,_,_,_,_,_,_,_,_,_,_,_,_,transfer⟩ :=
    shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
      huge J base jup E formula minimum t U S pu (by omega) ub (by linarith only [eh]) m me F defF
  obtain ⟨_,np,_,_,_,_,_,_,part,tot,_,_,_,_⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m me F defF
  have q : M U S ≤ (U.card:ℝ) := part.trans tot
  -- Keep the error multiplied by the child size. Both reach tests compare
  -- their bounds against the original size, so no division is needed.
  have test (R : Finset α) (rs : R ⊆ S) (f a p c b : ℝ)
      (cap : f ≤ 0.012) (da : 5.25*(0.00022+f) ≤ a)
      (dp : p ≤ 0.9-5*(0.00022+f)) (cp : 0 < c) (pp : 0 < p)
      (gap : c*a+0.04 ≤ p) (bp : 0.00000001 ≤ b)
      (moment : 1.001+0.000000001*c^2 ≤ b*p^2*c^2)
      (poor : ∀ y ∈ R, M (D U y) U ≤ 0.8*U.card ∧
        0.9*(U.card : ℝ) ≤ (V y).card ∧ F y ≤ f*U.card) :
      (∑ y ∈ R, ((L (D U y) (V y)).card:ℝ)) ≤ b*U.card := by
    obtain ⟨Z,zu,member,_,size⟩ := sets R rs
    rw [size]
    apply reach Z zu a p c b cp pp gap bp moment
    intro z mz
    obtain ⟨y,my,zy⟩ := member z mz
    obtain ⟨light,big,small⟩ := poor y my
    have ys := rs my
    have cv := chosen y ys
    have vu := ((cmp _ _).mp cv).1.trans sdiff_subset
    let T := L (D U y) (V y)
    have pv : P (t+1) (V y) T := nextP _ _ _ pu y ys _ cv
    obtain ⟨_,cover,cost⟩ := transfer y ys (V y) cv
    have bound : E (t+1) (V y) T * (V y).card ≤ (0.00022+f)*U.card := by
      apply cost.trans
      linarith only [q,small,mul_le_mul_of_nonneg_right eh np.le]
    have err : E (t+1) (V y) T * (V y).card ≤ 0.01222*U.card := by
      exact bound.trans (mul_le_mul_of_nonneg_right (by linarith only [cap]) np.le)
    have vp : 0 < ((V y).card:ℝ) := lt_of_lt_of_le (by linarith only [np]) big
    have near : E (t+1) (V y) T ≤ 2 := by
      apply le_of_mul_le_mul_right _ vp
      linarith only [err,big,np]
    let n := (k:ℝ)+20-((t+1:ℕ):ℝ)-r (t+1) (V y) T
    let H := fun x => M (D (V y) x) (V y) - (n-1)*(D (V y) x).card
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,high,low,_⟩ :=
      shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
        huge J base jup E formula minimum (t+1) (V y) T pv (by omega) (vu.trans ub)
        near n rfl H (fun _ _ => rfl)
    have few : (T.card:ℝ) < 0.75*(k:ℝ) := by
      by_contra! many
      have cov : M (V y) T ≤ 0.8*U.card := cover.trans light
      linarith only [high many,cov,big,err,np]
    obtain ⟨mass_z,size_z⟩ := (low few).2 z zy
    refine ⟨V y,vu,?_,?_⟩
    · linarith only [size_z,bound,mul_le_mul_of_nonneg_right da np.le]
    · linarith only [mass_z,big,bound,mul_le_mul_of_nonneg_right dp np.le]
  constructor
  · intro R rs poor
    refine test R rs 0 0.0013 0.89 650 0.000004 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simpa only [zero_mul] using poor
  · intro R rs poor
    exact test R rs 0.012 0.072 0.835 11 0.012 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) poor

end

-- The moment estimate and the costs of the two levels bound the order by 1.6 times the square of
-- k.

section
variable {α : Type} [Fintype α] [DecidableEq α]
lemma shallow_order (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (huge : 10^10 ≤ k) (J : ℝ) (base : Finset α) (jup : J ≤ 21)
    (E : ℕ → Finset α → Finset α → ℝ)
    (formula : ∀ t U S, E t U S = r t U S + 0.00003*t - J + 0.00003)
    (minimum : ∀ u V T, P u V T → 25*u ≤ k → V ⊆ base → 0.00003 ≤ E u V T)
    (hc : G.Connected) (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (length : G.path ≤ 2*k + 1)
    (t : ℕ) (U S : Finset α) (pu : P t U S) (time : t ≤ 700001) (ub : U ⊆ base) (eh : E t U S ≤ 0.00019)
    (m : ℝ) (me : m = (k:ℝ)+20-t-r t U S) (F : α → ℝ)
    (defF : ∀ y ∈ S, F y = M (D U y) U - (m-1)*(D U y).card)
    (heavy : 0.75*(k:ℝ) ≤ (S.card:ℝ)) :
    r t U S ≤ 22 ∧ 0.9997*(k:ℝ)^2 ≤ U.card ∧ (U.card:ℝ) ≤ 1.6*(k:ℝ)^2 := by
  have kr : (10:ℝ)^10 ≤ k := by exact_mod_cast huge
  have kp : 0 < (k:ℝ) := by linarith only [kr]
  have weak : E t U S ≤ 2 := by linarith only [eh]
  obtain ⟨ht,_,_,_,_,_,up,nl,maxD,floorF,_,high,_,flow⟩ :=
    shallow G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum
      t U S pu (by omega) ub weak m me F defF
  have r22 : r t U S ≤ 22 := by
    linarith only [eh,jup,formula t U S,Nat.cast_nonneg (α := ℝ) t]
  refine ⟨r22,nl,?_⟩
  obtain ⟨_,np,low,_,_,_,_,pos,part,tot,budget,rows,_⟩ :=
    state_bounds G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info r sl
      t U S pu ht m me F defF
  obtain ⟨ua,sa,_,sn,dis,_⟩ := info t U S pu
  have proper : U ⊂ A := by
    obtain ⟨y,hy⟩ := sn
    exact ⟨ua,fun bad => Finset.disjoint_left.mp dis hy (bad (sa hy))⟩
  have mu : M U U ≤ 1.0001*(k:ℝ)*U.card := by
    linarith only [subA U proper,mul_pos kp np]
  let f := fun z => M (D U z) U
  obtain ⟨moment,mono,reach⟩ :=
    finite_moments G thin D grp w wb wn M mass k huge U np maxD mu f (fun _ => rfl)
  obtain ⟨V,chosen,miss,_,inactive,sets⟩ :=
    shallow_layer G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum hc I hi inc large minimal length
      t U S pu (by omega) ub weak
  let B := fun y => L (D U y) (V y)
  have vu (y : α) (hy : y ∈ S) : V y ⊆ U := ((cmp _ _).mp (chosen y hy)).1.trans sdiff_subset
  have bs (y : α) : B y ⊆ D U y := fun a ha => ((live _ _ _).mp ha).1
  obtain ⟨poor0,poor1⟩ :=
    shallow_poor G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum
      t U S pu time ub eh m me F defF V chosen sets reach
  have qmax := part.trans tot
  have qmin : 0.99924*(U.card:ℝ) ≤ M U S := by
    linarith only [high heavy,mul_le_mul_of_nonneg_right eh np.le]
  have top (y : α) (hy : y ∈ S) :
      E (t+1) (V y) (B y)*(V y).card ≤ 0.00022*U.card+F y := by
    have cap := (flow y hy _ (chosen y hy)).2.2
    unfold B
    linarith only [cap,qmax,mul_le_mul_of_nonneg_right eh np.le]
  have bottom (y : α) (hy : y ∈ S) : -(0.00019*(U.card:ℝ)) ≤ F y := by
    linarith only [(floorF y hy).1,qmax,mul_le_mul_of_nonneg_right eh np.le]
  let d := fun y => ((D U y).card:ℝ)
  let Z := ∑ y ∈ S, d y
  change M U S ≤ Z at part
  change Z ≤ U.card at tot
  change (∑ y ∈ S, M (D U y) U) + 0.45*(k:ℝ)*((U.card : ℝ)-Z) ≤
    m*U.card-M U S at budget
  have totalF : (∑ y ∈ S, F y) ≤ 0.00042*(k:ℝ)*U.card := by
    have eq : (∑ y ∈ S, F y) = (∑ y ∈ S, M (D U y) U) - (m-1)*Z := by
      rw [sum_congr rfl defF,sum_sub_distrib,← mul_sum]
    have c₁ : m - 0.45*(k:ℝ) ≤ 0.5501*k := by linarith only [up]
    have c₂ : (1:ℝ) ≤ 0.5501*k := by linarith only [kr]
    linarith only [eq,budget,mul_le_mul_of_nonneg_right c₁ (sub_nonneg.mpr tot),
      mul_le_mul_of_nonneg_right c₂ (sub_nonneg.mpr part),
      mul_le_mul_of_nonneg_left qmin kp.le,mul_pos kp np]
  refine finite_order_bound S k U.card d (fun y => M (D U y) U) F
    (fun y => ((V y).card:ℝ)) (fun y => ((B y).card:ℝ))
    (fun y => E (t+1) (V y) (B y)) (fun y => ∑ z ∈ B y, (f z)^2)
    kr np nl ?_ ?_ (qmin.trans part) tot totalF miss inactive poor0 poor1 ?_ ?_
  · intro y hy
    refine ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card (bs y)),?_,(rows y hy).1,
      Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card (vu y hy)),
      (flow y hy _ (chosen y hy)).1,sum_nonneg (fun z _ => sq_nonneg (f z)),bottom y hy,
      (floorF y hy).2,top y hy⟩
    unfold d
    have lo : 0.9999*(k:ℝ) ≤ m-1 := by
      have tr : (t:ℝ) ≤ 700001 := by exact_mod_cast time
      linarith only [kr,tr,me,r22]
    linarith only [defF y hy,bottom y hy,(rows y hy).2.1,np,
      mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α := ℝ) (D U y).card)]
  · have room := mul_nonneg (show 0 ≤ 0.45*(k:ℝ) by positivity) (sub_nonneg.mpr tot)
    linarith only [budget,room,pos,mul_le_mul_of_nonneg_right up np.le]
  · intro y hy _ big
    have cap : E (t+1) (V y) (B y) ≤ 2 := by
      have vp : 0 < ((V y).card:ℝ) := by linarith only [big,np]
      apply le_of_mul_le_mul_right _ vp
      have p := mul_nonneg (sub_nonneg.mpr (show 1 ≤ m by
        have tr : (t:ℝ) ≤ 700001 := by exact_mod_cast time
        linarith only [kr,tr,r22,me])) (Nat.cast_nonneg (α := ℝ) (D U y).card)
      linarith only [top y hy,defF y hy,p,(rows y hy).2.1,big,np]
    exact shallow_child G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl huge J base jup E formula minimum hc I hi inc large minimal length
      (t+1) U (V y) (B y) (nextP _ _ _ pu y hy _ (chosen y hy)) (by omega)
      ((vu y hy).trans ub) cap y (Finset.disjoint_left.mp dis hy)
      (bs y) (vu y hy) np big low f mono reach
  · obtain ⟨Z',zu,_,sum,_⟩ := sets S Subset.rfl
    unfold B
    rw [sum (fun z => (f z)^2)]
    exact (sum_le_sum_of_subset_of_nonneg zu (fun z _ _ => sq_nonneg (f z))).trans moment

end

-- Apply the two minimizations to the symmetric weights of a minimal
-- violation.

section
variable {α : Type} [Fintype α] [DecidableEq α]
lemma finite_first (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (C : Finset α → Finset α → Prop)
    (cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B)
    (D : Finset α → α → Finset α)
    (grp : ∀ T v, D T v = T.filter (G.Adj v))
    (L : Finset α → Finset α → Finset α)
    (live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty)
    (w : α → α → ℝ)
    (wb : ∀ v a, 0 ≤ w v a ∧ w v a ≤ 1)
    (ws : ∀ v a, w v a = w a v)
    (wn : ∀ v a, ¬ G.Adj v a → w v a = 0)
    (M : Finset α → Finset α → ℝ)
    (mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a)
    (k : ℕ) (hk : 10000 ≤ k) (A : Finset α)
    (minA : ∀ v ∈ A, (k : ℝ) < 2 * ∑ a ∈ A, w v a)
    (posA : ∀ v ∈ A, ∀ a ∈ A, G.Adj v a → (1:ℝ) ≤ 2*w v a)
    (subA : ∀ T : Finset α, T ⊂ A → M T T ≤ (k : ℝ)*T.card)
    (P : ℕ → Finset α → Finset α → Prop)
    (info : ∀ t U S, P t U S → U ⊆ A ∧ S ⊆ A ∧ C U U ∧ S.Nonempty ∧ Disjoint S U ∧
      (∀ y ∈ S, (D U y).Nonempty) ∧
      (∀ v ∈ U, ∀ x ∈ S, ∀ y ∈ S, G.Adj x v → G.Adj y v → x = y) ∧
      (∀ v ∈ U, (D (A \ U) v).card ≤ t+1) ∧
      M U (U ∪ S) ≤ ((k : ℝ)+20-t)*U.card)
    (nextP : ∀ t U S, P t U S → ∀ y ∈ S, ∀ V, C (U \ D U y) V →
      P (t+1) V (L (D U y) V))
    (r : ℕ → Finset α → Finset α → ℝ)
    (sl : ∀ t U S, ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S))
    (hc : G.Connected) (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (inc : ∀ v, I v ⊆ A)
    (large : k * A.card < ∑ v ∈ A, (I v).card)
    (minimal : ∀ T : Finset α, T ⊂ A → (∑ v ∈ T, (I v ∩ T).card) ≤ k * T.card)
    (length : G.path ≤ 2*k + 1)
    (huge : 10^10 ≤ k)
    (init : ∃ U S, P 0 U S ∧ ((k : ℝ)-1)*U.card ≤ M U (U ∪ S)) :
    False := by
  obtain ⟨U₀,S₀,initial,root⟩ := init
  have cn := (info _ _ _ initial).2.2.1
  have np : 0 < (U₀.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ((cmp _ _).mp cn).2.1)
  have first : r 0 U₀ S₀ ≤ 21 := by
    have h := sl 0 U₀ S₀
    rw [Nat.cast_zero] at h
    apply le_of_mul_le_mul_right _ np
    linarith only [h,root]
  have sub (t U S) (p : P t U S) : U ⊆ A ∧ S ⊆ A :=
    ⟨(info t U S p).1,(info t U S p).2.1⟩
  obtain ⟨t,U,S,pu,_,ht,ub,least,mi⟩ :=
    minimize_states A P sub 0 U₀ S₀ initial k (by omega)
      (fun t U S => r t U S + 0.00003*t)
  let J := r t U S + 0.00003*t
  have jup : J ≤ 21 := by
    exact least.trans (by simpa only [Nat.cast_zero,mul_zero,add_zero] using first)
  let E := fun (u : ℕ) (V T : Finset α) => r u V T + 0.00003*u - J + 0.00003
  have minimum (u V T) (p : P u V T) (hu : 25*u ≤ k) (vb : V ⊆ U₀) :
      0.00003 ≤ E u V T := by
    have h : J ≤ r u V T + 0.00003*u := mi u V T p (Nat.zero_le _) hu vb
    unfold E
    linarith only [h]
  obtain ⟨v,W,Z,pw,hv,wb',near,big⟩ :=
    shallow_start G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
      huge J U₀ jup E (fun _ _ _ => rfl) minimum t U S pu ht ub rfl
  let m := (k:ℝ)+20-v-r v W Z
  let F := fun y => M (D W y) W - (m-1)*(D W y).card
  obtain ⟨bound,low,high⟩ :=
    shallow_order G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
      huge J U₀ jup E (fun _ _ _ => rfl) minimum hc I hi inc large minimal length
      v W Z pw hv wb' near m rfl F (fun _ _ => rfl) big
  have start : v ≤ 710000 := by omega
  exact finite_second_minimum G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
    huge v W Z pw (by omega) (by exact_mod_cast start) bound low high

lemma finite_gap
    (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k : ℕ) (A : Finset α) (I : α → Finset α)
    (len : G.path = G.radius.toNat + k) (length : G.path ≤ 2*k+1)
    (an : A.Nonempty)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (inc : ∀ v, I v ⊆ A)
    (sub : ∀ T : Finset α, T ⊂ A → ∀ J : α → Finset α,
        ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
        (∑ v ∈ T, (J v ∩ T).card) ≤ k * T.card)
    (mx : ∀ v ∈ A, ∀ S : Finset α, S ⊆ A → (∀ a ∈ S, G.Adj v a) →
        G.IsIndepSet (S : Set α) → S.card ≤ (I v).card)
    (deg : ∀ x ∈ A, k < 2 * (I x).card)
    (near : ∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19)
    (conn : ∀ T : Finset α, T ⊆ A → T.Nonempty →
        (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T)
    (large : k * A.card < ∑ v ∈ A, (I v).card) : k < 10^10 := by
  classical
  by_contra! huge
  have hk : 10000 ≤ k := le_trans (by norm_num) huge
  let C := fun (T V : Finset α) => V ⊆ T ∧ V.Nonempty ∧
    (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
    ∀ B : Finset α, B ⊆ V → B.Nonempty →
      (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B
  let D := fun (T : Finset α) v => T.filter (G.Adj v)
  let L := fun (B T : Finset α) => B.filter fun v => (D T v).Nonempty
  have cmp : ∀ T V, C T V ↔ V ⊆ T ∧ V.Nonempty ∧
      (∀ v ∈ V, ∀ w ∈ T, G.Adj v w → w ∈ V) ∧
      ∀ B : Finset α, B ⊆ V → B.Nonempty →
        (∀ v ∈ B, ∀ w ∈ V, G.Adj v w → w ∈ B) → V ⊆ B := fun _ _ => Iff.rfl
  have grp : ∀ T v, D T v = T.filter (G.Adj v) := fun _ _ => rfl
  have live : ∀ B T v, v ∈ L B T ↔ v ∈ B ∧ (D T v).Nonempty := fun _ _ _ => mem_filter
  have connected : C A A := ⟨Subset.refl _,an,fun _ _ _ hw _ => hw,conn⟩
  have has (v : α) (hv : v ∈ A) : ∃ a ∈ A, G.Adj v a := by
    have h := deg v hv
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (I v).card)
    exact ⟨a,inc v ha,hi.1 v a ha⟩
  obtain ⟨w,wb,ws,wn,posA,counts,wc⟩ := two_choices G thin A I hi inc mx
  let M := fun (T R : Finset α) => ∑ v ∈ T, ∑ a ∈ R, w v a
  have mass : ∀ T R, M T R = ∑ v ∈ T, ∑ a ∈ R, w v a := fun _ _ => rfl
  have largeM : (k:ℝ)*A.card < M A A := by
    rw [mass,sum_congr rfl counts]
    exact_mod_cast large
  have minA (v : α) (hv : v ∈ A) : (k:ℝ) < 2 * ∑ a ∈ A, w v a := by
    rw [counts v hv]
    exact_mod_cast deg v hv
  have minimal (T : Finset α) (h : T ⊂ A) :
      (∑ v ∈ T, (I v ∩ T).card) ≤ k*T.card := sub T h I hi
  have subA (T : Finset α) (h : T ⊂ A) : M T T ≤ (k:ℝ)*T.card := by
    obtain ⟨J,hJ,bound⟩ := wc T
    rw [mass]
    apply le_trans (sum_le_sum fun v hv => bound v (h.1 hv))
    exact_mod_cast sub T h J hJ
  obtain ⟨P,init,info,nextP⟩ :=
    start_states G hc thin k (by omega) len A C cmp D grp L live w wb ws wn wc M mass
      connected near has largeM
  let r := fun (t : ℕ) (U S : Finset α) =>
    (k:ℝ)+20-t-M U (U ∪ S)/U.card
  have sl (t : ℕ) (U S : Finset α) :
      ((k : ℝ)+20-t-r t U S)*U.card = M U (U ∪ S) := by
    rcases U.eq_empty_or_nonempty with rfl|un
    · simp [mass]
    have pos : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr un)
    unfold r
    rw [sub_sub_cancel,div_mul_cancel₀ _ pos.ne']
  exact finite_first G thin C cmp D grp L live w wb ws wn M mass k hk A minA posA subA P info nextP r sl
    hc I hi inc large minimal length huge init

end

end DensePath

namespace CoreOrder

-- Bound the length of an ordinary path, where chords are allowed.
-- Every induced subgraph has a vertex of degree at most the induced path bound.

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma bounded_orientation_seed (G : SimpleGraph α) [DecidableRel G.Adj]
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (p : ℕ) (cap : G.path ≤ p) (T : Finset α) (tn : T.Nonempty) :
    ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ p := by
  by_contra! large
  obtain ⟨a, ha⟩ := tn
  have grow (n : ℕ) (hn : n ≤ p) : ∃ f : ℕ → α,
      (∀ i, i ≤ n → f i ∈ T) ∧
      (∀ i, i < n → G.Adj (f i) (f (i+1))) ∧
      (∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) := by
    induction n with
    | zero =>
      exact ⟨fun _ => a, fun _ _ => ha, fun _ h => by omega, fun _ _ h e => by omega⟩
    | succ n ih =>
      obtain ⟨f, inside, edge, skip⟩ := ih (by omega)
      let N := T.filter (G.Adj (f 0))
      let F (i : ℕ) := N.filter (G.Adj (f (i+1)))
      have one (i : ℕ) (hi : i ∈ range n) : (F i).card ≤ 1 := by
        have lt := mem_range.mp hi
        have ne : f 0 ≠ f (i+1) := by
          by_cases iz : i = 0
          · subst i
            exact (edge 0 (by omega)).ne
          exact (skip 0 (i+1) (by omega) (by omega)).2
        apply card_le_one.mpr
        intro x hx y hy
        obtain ⟨xn,ex⟩ := mem_filter.mp hx
        obtain ⟨yn,ey⟩ := mem_filter.mp hy
        exact thin ne (mem_filter.mp xn).2 ex (mem_filter.mp yn).2 ey
      have count : ((range n).biUnion F).card ≤ n := by
        calc
          _ ≤ ∑ i ∈ range n, (F i).card := card_biUnion_le
          _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum one
          _ = n := by simp
      have fresh : ∃ u ∈ N, u ∉ insert (f 1) ((range n).biUnion F) := by
        by_contra! locked
        have incl : N ⊆ insert (f 1) ((range n).biUnion F) := fun u hu => locked u hu
        have size : N.card ≤ n+1 := (card_le_card incl).trans
          ((card_insert_le _ _).trans (Nat.add_le_add_right count 1))
        exact (large (f 0) (inside 0 (by omega))).not_ge (size.trans hn)
      obtain ⟨u, hu, free⟩ := fresh
      obtain ⟨ut, eu⟩ := mem_filter.mp hu
      refine ⟨fun i => Nat.casesOn i u f, ?_, ?_, ?_⟩
      · rintro (_ | i) hi
        · exact ut
        · exact inside i (by omega)
      · rintro (_ | i) hi
        · exact eu.symm
        · exact edge i (by omega)
      · rintro (_ | i) (_ | j) hj gap
        · omega
        · change ¬ G.Adj u (f j) ∧ u ≠ f j
          constructor
          · intro adj
            apply free
            apply mem_insert_of_mem
            apply mem_biUnion.mpr
            refine ⟨j-1, mem_range.mpr (by omega), ?_⟩
            apply mem_filter.mpr
            rw [show j-1+1 = j by omega]
            exact ⟨hu, adj.symm⟩
          · intro eq
            by_cases j1 : j = 1
            · exact free (mem_insert.mpr (Or.inl (j1 ▸ eq : u = f 1)))
            exact (skip 0 j (by omega) (by omega)).1 (eq ▸ eu)
        · omega
        · exact skip i j (by omega) (by omega)
  obtain ⟨f, _, edge, skip⟩ := grow p le_rfl
  have longer := le_path_of_fun' G f (p+1)
    (fun i hi => edge i (by omega)) (fun i j hj e => skip i j (by omega) e)
  omega

lemma bounded_orientation (G : SimpleGraph α)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (p : ℕ) (cap : G.path ≤ p) :
    ∃ out : α → Finset α, (∀ x ∈ (univ : Finset α), (out x).card ≤ p) ∧
      ∀ x ∈ (univ : Finset α), ∀ y ∈ (univ : Finset α), G.Adj x y → y ∈ out x ∨ x ∈ out y := by
  classical
  suffices all : ∀ T : Finset α, ∃ out : α → Finset α, (∀ x ∈ T, (out x).card ≤ p) ∧
      ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → y ∈ out x ∨ x ∈ out y from all univ
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | tn
    · exact ⟨fun _ => ∅, by simp⟩
    obtain ⟨v, vt, low⟩ := bounded_orientation_seed G thin p cap T tn
    have et : T.erase v ⊂ T :=
      ⟨erase_subset _ _, fun h => notMem_erase v T (h vt)⟩
    obtain ⟨out, bound, cover⟩ := ih (T.erase v) et
    refine ⟨fun x => if x = v then T.filter (G.Adj v) else out x, ?_, ?_⟩
    · intro x hx
      by_cases xv : x = v
      · simp only [if_pos xv]
        exact low
      · simp only [if_neg xv]
        exact bound x (mem_erase.mpr ⟨xv,hx⟩)
    · intro x hx y hy xy
      by_cases xv : x = v
      · subst x
        left
        simp only
        exact mem_filter.mpr ⟨hy,xy⟩
      by_cases yv : y = v
      · subst y
        right
        simp only
        exact mem_filter.mpr ⟨hx,xy.symm⟩
      simp only [if_neg xv, if_neg yv]
      exact cover x (mem_erase.mpr ⟨xv,hx⟩) y (mem_erase.mpr ⟨yv,hy⟩) xy

end

-- Credit: Nešetřil and Ossona de Mendez, using the two directions of a path as in
-- Hunter, Milojević, Sudakov and Tomon, Long induced paths in K_{s,s}-free graphs, Lemma 2.3.
-- Source: https://arxiv.org/abs/2411.19173
-- Here we count possible farthest first steps along a path with an explicit order bound.

section
variable {α : Type} [DecidableEq α]

lemma chain_one (G : SimpleGraph α) (A : Finset α) (d p : ℕ)
    (out : α → Finset α) (degree : ∀ x ∈ A, (out x).card ≤ d)
    (f : ℕ → α) (n : ℕ) (mem : ∀ i, i < n → f i ∈ A)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (step : ∀ i, i + 1 < n → G.Adj (f i) (f (i+1)))
    (bound : ∀ (s : ℕ → ℕ) (m : ℕ),
      (∀ i, i < m → s i < n) →
      (∀ i j, j < m → i < j → s i < s j) →
      (∀ i, i+1 < m → G.Adj (f (s i)) (f (s (i+1)))) →
      (∀ i j, j < m → i+2 ≤ j → G.Adj (f (s i)) (f (s j)) →
        f (s j) ∉ out (f (s i))) → m ≤ p) :
    n ≤ (d+2)^p := by
  classical
  let D (i : ℕ) := (range n).filter fun j =>
    i < j ∧ G.Adj (f i) (f j) ∧ f j ∈ out (f i)
  let N (i : ℕ) := insert (i+1) (D i)
  have small (i : ℕ) (hi : i < n) : (N i).card ≤ d+1 := by
    have sub : (D i).image f ⊆ out (f i) := by
      intro v mv
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mv
      exact (mem_filter.mp mj).2.2.2
    have eq : ((D i).image f).card = (D i).card := by
      apply card_image_of_injOn
      intro a ma b mb
      exact inj a b (mem_range.mp (mem_filter.mp ma).1) (mem_range.mp (mem_filter.mp mb).1)
    have le := (card_le_card sub).trans (degree _ (mem i hi))
    rw [eq] at le
    exact (card_insert_le _ _).trans (Nat.succ_le_succ le)
  have edge (i j : ℕ) (hj : j < n) (ne : j ∈ N i) : G.Adj (f i) (f j) := by
    rcases mem_insert.mp ne with eq|m
    · subst j
      exact step i hj
    · exact (mem_filter.mp m).2.2.1
  -- For each target choose the last possible first hop at or before it.
  -- No later position up to the target can then be a chord from the start.
  have count (r i : ℕ) (T : Finset ℕ)
      (bounds : ∀ j ∈ T, i ≤ j ∧ j < n)
      (limit : ∀ j ∈ T, ∀ (s : ℕ → ℕ) (l : ℕ), s 0 = i →
        (∀ a, a ≤ l → s a ≤ j) →
        (∀ a b, b ≤ l → a < b → s a < s b) →
        (∀ a, a < l → G.Adj (f (s a)) (f (s (a+1)))) →
        (∀ a b, b ≤ l → a+2 ≤ b → G.Adj (f (s a)) (f (s b)) →
          f (s b) ∉ out (f (s a))) → l+1 ≤ r) :
      T.card ≤ (d+2)^r := by
    induction r generalizing i T with
    | zero =>
      rcases T.eq_empty_or_nonempty with h|⟨j,mj⟩
      · rw [h,card_empty]
        exact Nat.zero_le _
      have h := limit j mj (fun _ => i) 0 rfl (fun _ _ => (bounds j mj).1)
        (by intros; omega) (by intros; omega) (by intros; omega)
      omega
    | succ r ih =>
      rcases T.eq_empty_or_nonempty with h|⟨k,mk⟩
      · rw [h,card_empty]
        exact Nat.zero_le _
      have hi := lt_of_le_of_lt (bounds k mk).1 (bounds k mk).2
      let B (y : ℕ) := T.filter fun j =>
        i < y ∧ y ≤ j ∧ ∀ z ∈ N i, z ≤ j → z ≤ y
      have cover : T ⊆ insert i ((N i).biUnion B) := by
        intro j mj
        rcases (bounds j mj).1.eq_or_lt with eq|lt
        · exact mem_insert.mpr (Or.inl eq.symm)
        let F := (N i).filter fun z => z ≤ j
        have top : i+1 ∈ F := mem_filter.mpr ⟨mem_insert_self _ _,lt⟩
        obtain ⟨y,my,last⟩ := F.exists_max_image (fun z => z) ⟨i+1,top⟩
        obtain ⟨yn,yj⟩ := mem_filter.mp my
        have iy : i < y := last _ top
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,yn,mem_filter.mpr
          ⟨mj,iy,yj,fun z zn zj => last z (mem_filter.mpr ⟨zn,zj⟩)⟩⟩)
      have child (y : ℕ) (yn : y ∈ N i) : (B y).card ≤ (d+2)^r := by
        apply ih y (B y)
        · intro j mj
          obtain ⟨jt,_,yj,_⟩ := mem_filter.mp mj
          exact ⟨yj,(bounds j jt).2⟩
        intro j mj s l src top inc adj skip
        obtain ⟨jt,iy,yj,last⟩ := mem_filter.mp mj
        have jn := (bounds j jt).2
        let u (a : ℕ) := if a = 0 then i else s (a-1)
        have first : u 0 = i := rfl
        have later (a : ℕ) : u (a+1) = s a := by simp [u]
        have target : (l+1)+1 ≤ r+1 := by
          apply limit j jt u (l+1) first
          · intro a ha
            cases a with
            | zero => exact (bounds j jt).1
            | succ a => rw [later]; exact top a (by omega)
          · intro a b hb ab
            cases b with
            | zero => omega
            | succ b =>
              rw [later]
              cases a with
              | zero =>
                rw [first]
                by_cases zero : b = 0
                · rw [zero,src]
                  exact iy
                have e := inc 0 b (by omega) (by omega)
                rw [src] at e
                exact iy.trans e
              | succ a =>
                rw [later]
                exact inc a b (by omega) (by omega)
          · intro a ha
            rw [later]
            cases a with
            | zero =>
              rw [first,src]
              exact edge i y (by omega) yn
            | succ a =>
              rw [later]
              exact adj a (by omega)
          · intro a b hb ab
            cases b with
            | zero => omega
            | succ b =>
              rw [later]
              cases a with
              | zero =>
                rw [first]
                intro e memOut
                have bj := top b (by omega)
                have lt := inc 0 b (by omega) (by omega)
                rw [src] at lt
                have nbor : s b ∈ N i := mem_insert_of_mem (mem_filter.mpr
                  ⟨mem_range.mpr (bj.trans_lt jn),iy.trans lt,e,memOut⟩)
                exact (not_le_of_gt lt) (last _ nbor bj)
              | succ a =>
                rw [later]
                exact skip a b (by omega) (by omega)
        omega
      have union : ((N i).biUnion B).card ≤ (d+1)*(d+2)^r := calc
        _ ≤ ∑ y ∈ N i, (B y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ N i, (d+2)^r := sum_le_sum child
        _ = (N i).card*(d+2)^r := by rw [sum_const,smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (small i hi)
      have pos : 0 < (d+2)^r := by positivity
      have h := (card_le_card cover).trans (card_insert_le _ _)
      have eq : (d+2)^(r+1) = (d+1)*(d+2)^r + (d+2)^r := by ring
      omega
  have total : (range n).card ≤ (d+2)^p := by
    apply count p 0 (range n) (fun j mj => ⟨Nat.zero_le _,mem_range.mp mj⟩)
    intro j mj s l _ top inc adj skip
    exact bound s (l+1)
      (fun a ha => (top a (by omega)).trans_lt (mem_range.mp mj))
      (fun a b hb => inc a b (by omega))
      (fun a ha => adj a (by omega))
      (fun a b hb => skip a b (by omega))
  rwa [card_range] at total

variable [Fintype α]

lemma chain_cap (G : SimpleGraph α) (A : Finset α) (d p : ℕ)
    (out : α → Finset α) (degree : ∀ x ∈ A, (out x).card ≤ d)
    (orient : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → y ∈ out x ∨ x ∈ out y)
    (cap : G.path ≤ p)
    (f : ℕ → α) (n : ℕ) (mem : ∀ i, i < n → f i ∈ A)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j)
    (step : ∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) :
    n ≤ (d+2)^((d+2)^p) := by
  apply chain_one G A d ((d+2)^p) out degree f n mem inj step
  intro s m slots inc adj skip
  let g (i : ℕ) := f (s (m-1-i))
  have inside (i : ℕ) (hi : i < m) : g i ∈ A := mem _ (slots _ (by omega))
  have distinct (i j : ℕ) (hi : i < m) (hj : j < m) (e : g i = g j) : i = j := by
    have eq := inj (s (m-1-i)) (s (m-1-j)) (slots _ (by omega)) (slots _ (by omega)) e
    rcases lt_trichotomy i j with lt|eq'|gt
    · have := inc (m-1-j) (m-1-i) (by omega) (by omega)
      omega
    · exact eq'
    · have := inc (m-1-i) (m-1-j) (by omega) (by omega)
      omega
  have reverseStep (i : ℕ) (hi : i+1 < m) : G.Adj (g i) (g (i+1)) := by
    unfold g
    rw [show m-1-i=m-1-(i+1)+1 by omega]
    exact (adj _ (by omega)).symm
  -- In reverse order any chord must be an outgoing edge. The second
  -- application removes these chords while preserving the consecutive edges.
  apply chain_one G A d p out degree g m inside distinct reverseStep
  intro t l valid grow walk noForward
  apply le_trans _ cap
  apply le_path_of_fun' G (fun i => g (t i)) l walk
  intro i j top gap
  have left := valid i (by omega)
  have right := valid j top
  have next := grow i (i+1) (by omega) (by omega)
  have after := grow (i+1) j top (by omega)
  have diff : t i + 2 ≤ t j := by omega
  change ¬ G.Adj (g (t i)) (g (t j)) ∧ g (t i) ≠ g (t j)
  constructor
  · intro e
    rcases orient _ (inside _ left) _ (inside _ right) e with fw|bw
    · exact noForward i j top gap e fw
    · exact skip (m-1-t j) (m-1-t i) (by omega) (by omega) e.symm bw
  · intro e
    have := distinct _ _ left right e
    omega

end

-- After a path prefix is deleted, bound the number of remaining vertices in terms of
-- the largest component. Repeat after extending the prefix into each component.

section
variable {α : Type} [DecidableEq α]

lemma capped_tree (G : SimpleGraph α) (A : Finset α) (M H : ℕ)
    (an : A.Nonempty)
    (conn : ∀ T : Finset α, T ⊆ A → T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T)
    (paths : ∀ (f : ℕ → α) (n : ℕ), (∀ i, i < n → f i ∈ A) →
      (∀ i j, i < n → j < n → f i = f j → i = j) →
      (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) → n ≤ H)
    (cover : ∀ (W U : Finset α), W ⊆ A → W.card ≤ H → U ⊆ A \ W →
      (∀ x ∈ U, ∀ y ∈ A \ W, G.Adj x y → y ∈ U) →
      ∀ m : ℕ, (∀ C : Finset α, C ⊆ U → C.Nonempty →
        (∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C) →
        (∀ T : Finset α, T ⊆ C → T.Nonempty →
          (∀ x ∈ T, ∀ y ∈ C, G.Adj x y → y ∈ T) → C ⊆ T) → C.card ≤ m) →
      U.card ≤ M*m) :
    A.card ≤ (M+1)^H := by
  have bound (t : ℕ) :
      ∀ (f : ℕ → α) (n : ℕ), n + t = H →
      ∀ (W B : Finset α) (x : α), W ⊆ A → W.card ≤ n → B ⊆ A \ W → x ∈ B →
      (∀ a ∈ B, ∀ b ∈ A \ W, G.Adj a b → b ∈ B) →
      (∀ T : Finset α, T ⊆ B → T.Nonempty →
        (∀ a ∈ T, ∀ b ∈ B, G.Adj a b → b ∈ T) → B ⊆ T) →
      (∀ i, i < n → f i ∈ W) →
      (∀ i j, i < n → j < n → f i = f j → i = j) →
      (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) →
      (∀ i, i + 1 = n → G.Adj (f i) x) → B.card ≤ (M+1)^t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
    intro f n h W B x wa wn bw xb closed connected memf inj step last
    let g := fun i => if i < n then f i else x
    have gx : g n = x := if_neg (lt_irrefl _)
    have gf (i : ℕ) (lt : i < n) : g i = f i := if_pos lt
    have fresh := (mem_sdiff.mp (bw xb)).2
    have xa := (mem_sdiff.mp (bw xb)).1
    have gm (i : ℕ) (hi : i < n+1) : g i ∈ insert x W := by
      rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with lt|eq
      · rw [gf i lt]
        exact mem_insert_of_mem (memf i lt)
      · rw [eq, gx]
        exact mem_insert_self _ _
    have gi (i j : ℕ) (hi : i < n+1) (hj : j < n+1) (eq : g i = g j) : i = j := by
      rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with il|ie <;>
        rcases Nat.lt_or_eq_of_le (show j ≤ n by omega) with jl|je
      · rw [gf i il, gf j jl] at eq
        exact inj i j il jl eq
      · rw [gf i il, je, gx] at eq
        exact False.elim (fresh (eq ▸ memf i il))
      · rw [ie, gx, gf j jl] at eq
        exact False.elim (fresh (eq.symm ▸ memf j jl))
      · exact ie.trans je.symm
    have gs (i : ℕ) (hi : i+1 < n+1) : G.Adj (g i) (g (i+1)) := by
      rw [gf i (by omega)]
      rcases Nat.lt_or_eq_of_le (show i+1 ≤ n by omega) with lt|eq
      · rw [gf _ lt]
        exact step i lt
      · rw [eq, gx]
        exact last i eq
    have w' : insert x W ⊆ A := insert_subset xa wa
    have nxt := paths g (n+1) (fun i hi => w' (gm i hi)) gi gs
    cases t with
    | zero => omega
    | succ t =>
      have wn' : (insert x W).card ≤ n+1 := by
        rw [card_insert_of_notMem fresh]
        omega
      have sub : B.erase x ⊆ A \ insert x W := by
        intro v hv
        obtain ⟨ne,vb⟩ := mem_erase.mp hv
        obtain ⟨va,nw⟩ := mem_sdiff.mp (bw vb)
        exact mem_sdiff.mpr ⟨va,fun hh => (mem_insert.mp hh).elim ne nw⟩
      have cl : ∀ a ∈ B.erase x, ∀ b ∈ A \ insert x W, G.Adj a b → b ∈ B.erase x := by
        intro a ha b hb e
        obtain ⟨ba,bn⟩ := mem_sdiff.mp hb
        have ne : b ≠ x := fun eq => bn (mem_insert.mpr (.inl eq))
        have nw : b ∉ W := fun m => bn (mem_insert.mpr (.inr m))
        exact mem_erase.mpr ⟨ne,closed a (mem_erase.mp ha).2 b (mem_sdiff.mpr ⟨ba,nw⟩) e⟩
      have small : (B.erase x).card ≤ M*(M+1)^t := by
        apply cover (insert x W) (B.erase x) w' (wn'.trans nxt) sub cl
        intro C cu cn closeC connectC
        have touch : ∃ y ∈ C, G.Adj x y := by
          by_contra! avoid
          have bc := connected C (cu.trans (erase_subset _ _)) cn (by
            intro a ha b hb e
            have ne : b ≠ x := by
              intro eq
              exact avoid a ha (eq ▸ e.symm)
            exact closeC a ha b (mem_erase.mpr ⟨ne,hb⟩) e)
          exact (mem_erase.mp (cu (bc xb))).1 rfl
        obtain ⟨y,yc,edge⟩ := touch
        apply ih t (by omega) g (n+1) (by omega) (insert x W) C y w' wn' (cu.trans sub) yc
          (fun a ha b hb e => closeC a ha b (cl a (cu ha) b hb e) e)
          connectC gm gi gs
        intro i eq
        rw [show i = n by omega, gx]
        exact edge
      have pos : 0 < (M+1)^t := by positivity
      have sz := card_erase_add_one xb
      rw [pow_succ', add_mul, one_mul]
      omega
  obtain ⟨x,xa⟩ := an
  exact bound H (fun _ => x) 0 (by omega) ∅ A x (empty_subset _) le_rfl
    (by simp) xa (fun _ _ _ hw _ => (mem_sdiff.mp hw).1) conn (by intros; omega)
    (by intros; omega) (by intros; omega) (by intros; omega)

end

-- Keep a minimal set providing a distant vertex for every possible center.
-- Witnesses with the same truncated distances to the prefix stay together unless
-- there are at most two of them.

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma far_transport {β : Type} (G : SimpleGraph β) (hc : G.Connected) (W C : Finset β)
    (closed : ∀ v ∈ C, ∀ z, z ∉ W → G.Adj v z → z ∈ C)
    (a b : β) (avoids : ∀ w ∈ W, G.dist a b < G.dist a w + G.dist w b) :
    a ∈ C ↔ b ∈ C := by
  have start (v z : β) (p : G.Walk v z)
      (off : ∀ w ∈ W, p.length < G.dist v w + G.dist w z) : v ∉ W := by
    intro vw
    have h := off v vw
    rw [dist_self, zero_add] at h
    exact (not_lt_of_ge (dist_le p)) h
  have along (v z : β) (p : G.Walk v z)
      (off : ∀ w ∈ W, p.length < G.dist v w + G.dist w z) : v ∈ C ↔ z ∈ C := by
    induction p with
    | nil => rfl
    | @cons v u z e p ih =>
      have vn := start v z (.cons e p) off
      have shorter (w : β) (mw : w ∈ W) : p.length < G.dist u w + G.dist w z := by
        have h := off w mw
        rw [Walk.length_cons] at h
        have tr := hc.dist_triangle (u := v) (v := u) (w := w)
        rw [dist_eq_one_iff_adj.mpr e] at tr
        omega
      have un := start u z p shorter
      exact Iff.trans ⟨fun m => closed v m u un e, fun m => closed u m v vn e.symm⟩
        (ih shorter)
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  exact along a b p (by rw [hp]; exact avoids)

lemma far_witnesses [Nonempty α] (G : SimpleGraph α) (hc : G.Connected) (r H : ℕ)
    (rad : ∀ v : α, ∃ w : α, r ≤ G.dist v w)
    (paths : ∀ (f : ℕ → α) (n : ℕ), (∀ i, i < n → f i ∈ (univ : Finset α)) →
      (∀ i j, i < n → j < n → f i = f j → i = j) →
      (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) → n ≤ H) :
    ∃ S : Finset α, S.card ≤ (2*(r+1)+2)^H ∧
      ∀ v : α, ∃ w ∈ S, r ≤ G.dist v w := by
  classical
  let K := (univ : Finset α).powerset.filter fun M =>
    ∀ v : α, ∃ w ∈ M, r ≤ G.dist v w
  have spec (M : Finset α) : M ∈ K ↔ ∀ v : α, ∃ w ∈ M, r ≤ G.dist v w := by
    simp [K]
  have full : univ ∈ K := (spec _).mpr (by simpa using rad)
  obtain ⟨S, hs, best⟩ := K.exists_min_image Finset.card ⟨univ, full⟩
  have covers := (spec S).mp hs
  refine ⟨S, ?_, covers⟩
  have uniqueFar (u : α) (um : u ∈ S) :
      ∃ a, r ≤ G.dist a u ∧ ∀ y ∈ S, y ≠ u → G.dist a y < r := by
    have fails : ¬ ∀ v : α, ∃ w ∈ S.erase u, r ≤ G.dist v w :=
      fun h => (not_lt_of_ge (best _ ((spec _).mpr h))) (card_erase_lt_of_mem um)
    push Not at fails
    obtain ⟨a, near⟩ := fails
    have short (y : α) (ys : y ∈ S) (ne : y ≠ u) : G.dist a y < r :=
      near y (mem_erase.mpr ⟨ne, ys⟩)
    obtain ⟨y, ys, far⟩ := covers a
    have eq : y = u := Classical.byContradiction fun ne => (not_lt_of_ge far) (short y ys ne)
    exact ⟨a, eq ▸ far, short⟩
  -- A third member forces the two given members to stay in the same component.
  have together (X M : Finset α) (ms : M ⊆ S)
      (same : ∀ w ∈ X, ∀ y ∈ M, ∀ z ∈ M, min r (G.dist w y) = min r (G.dist w z))
      (many : 2 < M.card) (y : α) (ym : y ∈ M) (z : α) (zm : z ∈ M) :
      y ∉ X ∧ ∀ C : Finset α, (∀ v ∈ C, ∀ b, b ∉ X → G.Adj v b → b ∈ C) →
        y ∈ C → z ∈ C := by
    have small : ({y,z} : Finset α).card ≤ 2 := by
      simpa using card_insert_le y ({z} : Finset α)
    have extra : ¬ M ⊆ ({y,z} : Finset α) :=
      fun sub => (not_lt_of_ge ((card_le_card sub).trans small)) many
    obtain ⟨u, hu⟩ := sdiff_nonempty.mpr extra
    obtain ⟨um, out⟩ := mem_sdiff.mp hu
    have yu : y ≠ u := fun e => out (mem_insert.mpr (.inl e.symm))
    have zu : z ≠ u := fun e => out (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))
    obtain ⟨a, far, near⟩ := uniqueFar u (ms um)
    have off (v : α) (vm : v ∈ M) (ne : v ≠ u) (w : α) (wx : w ∈ X) :
        G.dist a v < G.dist a w + G.dist w v := by
      have h := same w wx u um v vm
      have tr := hc.dist_triangle (u := a) (v := w) (w := u)
      have lt := near v (ms vm) ne
      omega
    constructor
    · intro yx
      have h := off y ym yu y yx
      simp at h
    · intro C closed yc
      have ac := (far_transport G hc X C closed a y (off y ym yu)).mpr yc
      exact (far_transport G hc X C closed a z (off z zm zu)).mp ac
  have bound (t : ℕ) :
      ∀ (f : ℕ → α) (n : ℕ), n + t = H →
      ∀ (W B M : Finset α) (x : α), (∀ b ∈ B, b ∉ W) → x ∈ B →
      (∀ a ∈ B, ∀ b, b ∉ W → G.Adj a b → b ∈ B) →
      (∀ T : Finset α, T ⊆ B → T.Nonempty →
        (∀ a ∈ T, ∀ b ∈ B, G.Adj a b → b ∈ T) → B ⊆ T) →
      (∀ i, i < n → f i ∈ W) →
      (∀ i j, i < n → j < n → f i = f j → i = j) →
      (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) →
      (∀ i, i + 1 = n → G.Adj (f i) x) →
      M ⊆ S → M ⊆ B →
      (∀ w ∈ W, ∀ y ∈ M, ∀ z ∈ M, min r (G.dist w y) = min r (G.dist w z)) →
      M.card ≤ (2*(r+1)+2)^t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
    intro f n h W B M x bw xb closed connected memf inj step last ms mb same
    let g := fun i => if i < n then f i else x
    have gx : g n = x := if_neg (lt_irrefl _)
    have gf (i : ℕ) (lt : i < n) : g i = f i := if_pos lt
    have fresh := bw x xb
    have gm (i : ℕ) (hi : i < n+1) : g i ∈ insert x W := by
      rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with lt|eq
      · rw [gf i lt]
        exact mem_insert_of_mem (memf i lt)
      · rw [eq, gx]
        exact mem_insert_self _ _
    have gi (i j : ℕ) (hi : i < n+1) (hj : j < n+1) (eq : g i = g j) : i = j := by
      rcases Nat.lt_or_eq_of_le (show i ≤ n by omega) with il|ie <;>
        rcases Nat.lt_or_eq_of_le (show j ≤ n by omega) with jl|je
      · rw [gf i il, gf j jl] at eq
        exact inj i j il jl eq
      · rw [gf i il, je, gx] at eq
        exact False.elim (fresh (eq ▸ memf i il))
      · rw [ie, gx, gf j jl] at eq
        exact False.elim (fresh (eq.symm ▸ memf j jl))
      · exact ie.trans je.symm
    have gs (i : ℕ) (hi : i+1 < n+1) : G.Adj (g i) (g (i+1)) := by
      rw [gf i (by omega)]
      rcases Nat.lt_or_eq_of_le (show i+1 ≤ n by omega) with lt|eq
      · rw [gf _ lt]
        exact step i lt
      · rw [eq, gx]
        exact last i eq
    have nxt := paths g (n+1) (fun _ _ => mem_univ _) gi gs
    cases t with
    | zero => omega
    | succ t =>
      let F (i : ℕ) := M.filter fun y => min r (G.dist x y) = i
      have part : M ⊆ (range (r+1)).biUnion F := by
        intro y ym
        exact mem_biUnion.mpr ⟨min r (G.dist x y),
          mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)), mem_filter.mpr ⟨ym,rfl⟩⟩
      have pos : 0 < (2*(r+1)+2)^t := by positivity
      have size (i : ℕ) : (F i).card ≤ 2*(2*(r+1)+2)^t := by
        by_cases small : (F i).card ≤ 2
        · omega
        have fm : F i ⊆ M := filter_subset _ _
        have equal : ∀ w ∈ insert x W, ∀ y ∈ F i, ∀ z ∈ F i,
            min r (G.dist w y) = min r (G.dist w z) := by
          intro w mw y my z mz
          rcases mem_insert.mp mw with eq|mw
          · rw [eq]
            exact (mem_filter.mp my).2.trans (mem_filter.mp mz).2.symm
          · exact same w mw y (fm my) z (fm mz)
        have keep := together (insert x W) (F i) (fm.trans ms) equal (lt_of_not_ge small)
        obtain ⟨y, fy⟩ := card_pos.mp (show 0 < (F i).card by omega)
        have yb : y ∈ B.erase x := mem_erase.mpr
          ⟨fun eq => (keep y fy y fy).1 (mem_insert.mpr (.inl eq)), mb (fm fy)⟩
        obtain ⟨C,cu,yc,closeC,connectC⟩ := DensePath.CutTools.FewCut_component G (B.erase x) y yb
        have cn : C.Nonempty := ⟨y, yc⟩
        have disj (v : α) (hv : v ∈ C) : v ∉ insert x W := by
          obtain ⟨ne, vb⟩ := mem_erase.mp (cu hv)
          exact fun h' => (mem_insert.mp h').elim ne (bw v vb)
        have cl (a : α) (ha : a ∈ C) (b : α) (nb : b ∉ insert x W)
            (e : G.Adj a b) : b ∈ C := by
          have ne : b ≠ x := fun eq => nb (mem_insert.mpr (.inl eq))
          have nw : b ∉ W := fun m => nb (mem_insert.mpr (.inr m))
          exact closeC a ha b (mem_erase.mpr
            ⟨ne,closed a (mem_erase.mp (cu ha)).2 b nw e⟩) e
        have fc : F i ⊆ C := fun z fz => (keep y fy z fz).2 C cl yc
        have touch : ∃ y ∈ C, G.Adj x y := by
          by_contra! avoid
          have bc := connected C (cu.trans (erase_subset _ _)) cn (by
            intro a ha b hb e
            have ne : b ≠ x := by
              intro eq
              exact avoid a ha (eq ▸ e.symm)
            exact closeC a ha b (mem_erase.mpr ⟨ne,hb⟩) e)
          exact (mem_erase.mp (cu (bc xb))).1 rfl
        obtain ⟨v,vc,edge⟩ := touch
        have recBound := ih t (by omega) g (n+1) (by omega) (insert x W) C (F i) v
          disj vc cl connectC gm gi gs (by
            intro j eq
            rw [show j = n by omega, gx]
            exact edge) (fm.trans ms) fc equal
        omega
      calc
        M.card ≤ ((range (r+1)).biUnion F).card := card_le_card part
        _ ≤ ∑ i ∈ range (r+1), (F i).card := card_biUnion_le
        _ ≤ ∑ _i ∈ range (r+1), 2*(2*(r+1)+2)^t := sum_le_sum fun i _ => size i
        _ = (r+1)*(2*(2*(r+1)+2)^t) := by rw [sum_const, card_range, smul_eq_mul]
        _ ≤ (2*(r+1)+2)^(t+1) := by
          rw [pow_succ', ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)
  have connected (T : Finset α) (_ : T ⊆ univ) (tn : T.Nonempty)
      (cl : ∀ v ∈ T, ∀ w ∈ univ, G.Adj v w → w ∈ T) : univ ⊆ T := by
    obtain ⟨a,ha⟩ := tn
    intro w _
    exact (far_transport G hc ∅ T (fun v m b _ => cl v m b (mem_univ _)) a w
      (by simp)).mp ha
  obtain ⟨x⟩ := ‹Nonempty α›
  exact bound H (fun _ => x) 0 (by omega) ∅ univ S x (by simp) (mem_univ _)
    (fun _ _ b _ _ => mem_univ b) connected (by intros; omega) (by intros; omega)
    (by intros; omega) (by intros; omega) (Subset.refl _) (subset_univ _) (by simp)

end

-- Pin a set K including the deleted prefix W. Each component disjoint from K must pay
-- for its own size plus at least one extra unit of score. Count the choices in both
-- directions across the cut. The other components each use a distinct vertex of K.

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma fixed_score (G : SimpleGraph α) (I : α → Finset α)
    (hi : ∀ v, ∀ a ∈ I v, G.Adj v a) (k : ℕ) (A : Finset α)
    (large : k*A.card < ∑ v ∈ A, (I v ∩ A).card)
    (W K U : Finset α) (wk : W ⊆ K) (ka : K ⊆ A) (uw : U ⊆ A \ W)
    (closed : ∀ x ∈ U, ∀ y ∈ A \ W, G.Adj x y → y ∈ U)
    (minimal : ∀ T : Finset α, K ⊆ T → T ⊂ A →
      (∀ x ∈ T, x ∉ K → ∀ y ∈ A \ W, G.Adj x y → y ∈ T) →
      (∑ v ∈ T, (I v ∩ T).card) ≤ k*T.card)
    (m : ℕ)
    (small : ∀ C : Finset α, C ⊆ U → C.Nonempty →
      (∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C) →
      (∀ T : Finset α, T ⊆ C → T.Nonempty →
        (∀ x ∈ T, ∀ y ∈ C, G.Adj x y → y ∈ T) → C ⊆ T) → C.card ≤ m) :
    U.card ≤ ((k+1)*K.card+1)*m := by
  classical
  let total : ℤ := ∑ v ∈ A, ((I v ∩ A).card : ℤ)
  let D : ℤ := total - (k : ℤ)*A.card
  let drop (C : Finset α) (v a : α) : ℤ := if v ∈ C ∨ a ∈ C then 1 else 0
  let lost (C : Finset α) : ℤ := ∑ v ∈ A, ∑ a ∈ I v ∩ A, drop C v a
  let loss (C : Finset α) : ℤ := lost C - (k : ℤ)*C.card
  let kept (T : Finset α) : ℤ := ∑ v ∈ T, ((I v ∩ T).card : ℤ)
  have tp : (k : ℤ)*A.card < total := by dsimp [total]; exact_mod_cast large
  have dp : 0 < D := by dsimp [D]; omega
  have emptyLoss : loss ∅ = 0 := by simp [loss, lost, drop]
  have remaining (C : Finset α) :
      (∑ v ∈ A, ∑ a ∈ I v ∩ A, (1 - drop C v a)) = kept (A \ C) := calc
    _ = ∑ v ∈ A, (if v ∈ C then 0 else ((I v ∩ (A \ C)).card : ℤ)) := by
      apply sum_congr rfl
      intro v _
      by_cases hv : v ∈ C
      · simp [drop, hv]
      · have parts : (I v ∩ A).filter (fun a => a ∉ C) = I v ∩ (A \ C) := by
          ext a
          simp only [mem_filter, mem_inter, mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩
        simp only [drop, hv, false_or, if_false, ← parts, card_filter, Nat.cast_sum]
        apply sum_congr rfl
        intro a _
        by_cases ha : a ∈ C <;> simp [ha]
    _ = ∑ v ∈ A \ C, (if v ∈ C then 0 else ((I v ∩ (A \ C)).card : ℤ)) := by
      symm
      apply sum_subset sdiff_subset
      intro v hv hvc
      have hm : v ∈ C := by
        by_contra he
        exact hvc (mem_sdiff.mpr ⟨hv,he⟩)
      simp [hm]
    _ = kept (A \ C) := by
      apply sum_congr rfl
      intro v hv
      simp [(mem_sdiff.mp hv).2]
  have totalSplit (C : Finset α) : lost C + kept (A \ C) = total := by
    rw [← remaining]
    simp only [lost, total, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp
  have lossIdentity (C : Finset α) (ca : C ⊆ A) :
      loss C = D + (k : ℤ)*(A \ C).card - kept (A \ C) := by
    have cards : ((A \ C).card : ℤ) + C.card = A.card := by
      exact_mod_cast card_sdiff_add_card_eq_card ca
    have cardTerms := congrArg ((k : ℤ) * ·) cards
    rw [mul_add] at cardTerms
    have sumTerms := totalSplit C
    dsimp only [loss, D]
    omega
  have lossLower (C : Finset α) (ca : C ⊆ A) (cn : C.Nonempty) (ck : Disjoint C K)
      (ccl : ∀ x ∈ C, ∀ y ∈ A \ W, G.Adj x y → y ∈ C) : D ≤ loss C := by
    obtain ⟨v,hv⟩ := cn
    have proper : A \ C ⊂ A :=
      ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub (ca hv))).2 hv⟩
    have pin : K ⊆ A \ C := fun x hx =>
      mem_sdiff.mpr ⟨ka hx, fun h => Finset.disjoint_left.mp ck h hx⟩
    have stay : ∀ x ∈ A \ C, x ∉ K → ∀ y ∈ A \ W, G.Adj x y → y ∈ A \ C := by
      intro x hx xk y hy e
      obtain ⟨xa,xc⟩ := mem_sdiff.mp hx
      have xw : x ∈ A \ W := mem_sdiff.mpr ⟨xa, fun h => xk (wk h)⟩
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun yc => xc (ccl y yc x xw e.symm)⟩
    have low : kept (A \ C) ≤ (k : ℤ)*(A \ C).card := by
      dsimp [kept]
      exact_mod_cast minimal (A \ C) pin proper stay
    rw [lossIdentity C ca]
    omega
  have lossAdd (C B : Finset α) (sep : Disjoint C B)
      (anti : ∀ v ∈ C, ∀ a ∈ B, ¬ G.Adj v a) :
      loss (C ∪ B) = loss C + loss B := by
    have together (v a : α) (hai : a ∈ I v ∩ A) :
        drop (C ∪ B) v a = drop C v a + drop B v a := by
      have mem : (v ∈ C ∪ B ∨ a ∈ C ∪ B) ↔ (v ∈ C ∨ a ∈ C) ∨ (v ∈ B ∨ a ∈ B) := by
        simp only [mem_union]
        tauto
      have apart : ¬((v ∈ C ∨ a ∈ C) ∧ (v ∈ B ∨ a ∈ B)) := by
        rintro ⟨vc | ac, vb | ab⟩
        · exact (Finset.disjoint_left.mp sep vc vb)
        · exact anti v vc a ab (hi v a (mem_inter.mp hai).1)
        · exact anti a ac v vb (hi v a (mem_inter.mp hai).1).symm
        · exact (Finset.disjoint_left.mp sep ac ab)
      simp only [drop, mem]
      by_cases hc : v ∈ C ∨ a ∈ C
      · have hb : ¬ (v ∈ B ∨ a ∈ B) := fun h => apart ⟨hc,h⟩
        simp [hc, hb]
      · by_cases hb : v ∈ B ∨ a ∈ B <;> simp [hc, hb]
    have sumAdd : lost (C ∪ B) = lost C + lost B := by
      simp only [lost, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => sum_congr rfl fun a ha => together v a ha
    dsimp only [loss]
    rw [sumAdd, card_union_of_disjoint sep, Nat.cast_add]
    ring
  have ua : U ⊆ A := uw.trans sdiff_subset
  have inductiveBound : ∀ V : Finset α, V ⊆ U →
      (∀ x ∈ V, ∀ y ∈ U, G.Adj x y → y ∈ V) →
      ∃ R : Finset α, R ⊆ V ∧ Disjoint R K ∧
        (∀ x ∈ R, ∀ y ∈ U, G.Adj x y → y ∈ R) ∧
        (R.card : ℤ)*D ≤ (m : ℤ)*loss R ∧ V.card ≤ R.card + (V ∩ K).card*m := by
    intro V
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      intro vu vc
      rcases V.eq_empty_or_nonempty with rfl | ⟨v,hv⟩
      · exact ⟨∅, by simp, by simp, by simp, by simp [emptyLoss], by simp⟩
      obtain ⟨C,cv,hc,cc,conn⟩ := DensePath.CutTools.FewCut_component G V v hv
      let B := V \ C
      have bt : B ⊂ V :=
        ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub (cv hc))).2 hc⟩
      have anti : ∀ x ∈ C, ∀ y ∈ B, ¬ G.Adj x y := by
        intro x hx y hy e
        exact (mem_sdiff.mp hy).2 (cc x hx y (bt.1 hy) e)
      have bcl : ∀ x ∈ B, ∀ y ∈ U, G.Adj x y → y ∈ B := by
        intro x hx y hy e
        exact mem_sdiff.mpr ⟨vc x (bt.1 hx) y hy e, fun h => anti y h x hx e.symm⟩
      obtain ⟨R,rb,rk,rcl,rloss,rsize⟩ := ih B bt (bt.1.trans vu) bcl
      have ccl : ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C :=
        fun x hx y hy e => cc x hx y (vc x (cv hx) y hy e) e
      have top : C.card ≤ m := small C (cv.trans vu) ⟨v,hc⟩ ccl conn
      have sep : Disjoint C B :=
        Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
      have whole : C ∪ B = V := by rw [union_comm]; exact sdiff_union_of_subset cv
      have cards : V.card = C.card + B.card := by rw [← whole, card_union_of_disjoint sep]
      by_cases ck : Disjoint C K
      · have cr : Disjoint C R :=
          Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp sep hx (rb hy)
        refine ⟨C ∪ R, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          exact (mem_union.mp hx).elim (fun h => cv h) (fun h => bt.1 (rb h))
        · apply Finset.disjoint_left.mpr
          intro x hx hk
          exact (mem_union.mp hx).elim
            (fun h => Finset.disjoint_left.mp ck h hk) (fun h => Finset.disjoint_left.mp rk h hk)
        · intro x hx y hy e
          exact mem_union.mpr ((mem_union.mp hx).elim
            (fun h => Or.inl (ccl x h y hy e)) (fun h => Or.inr (rcl x h y hy e)))
        · have p : D ≤ loss C :=
            lossLower C (cv.trans (vu.trans ua)) ⟨v,hc⟩ ck
              (fun x hx y hy e => ccl x hx y (closed x (vu (cv hx)) y hy e) e)
          have piece : (C.card : ℤ)*D ≤ (m : ℤ)*loss C :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast top) dp.le).trans
              (mul_le_mul_of_nonneg_left p (by positivity))
          rw [card_union_of_disjoint cr, Nat.cast_add, add_mul,
            lossAdd C R cr (fun x hx y hy => anti x hx y (rb hy)), mul_add]
          exact add_le_add piece rloss
        · have bk : (B ∩ K).card ≤ (V ∩ K).card := by
            apply card_le_card
            intro x hx
            exact mem_inter.mpr ⟨bt.1 (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
          have marks := Nat.mul_le_mul_right m bk
          rw [cards, card_union_of_disjoint cr]
          omega
      · refine ⟨R, rb.trans bt.1, rk, rcl, rloss, ?_⟩
        have cn : (C ∩ K).Nonempty := by
          by_contra h
          exact ck (Finset.disjoint_left.mpr fun x hx hk => h ⟨x,mem_inter.mpr ⟨hx,hk⟩⟩)
        have cp : 1 ≤ (C ∩ K).card := card_pos.mpr cn
        have charge : C.card ≤ (C ∩ K).card*m :=
          top.trans (by simpa only [one_mul] using Nat.mul_le_mul_right m cp)
        have psep : Disjoint (C ∩ K) (B ∩ K) :=
          Finset.disjoint_left.mpr fun _ hx hy =>
            Finset.disjoint_left.mp sep (mem_inter.mp hx).1 (mem_inter.mp hy).1
        have pins : (V ∩ K).card = (C ∩ K).card + (B ∩ K).card := by
          rw [← whole, inter_comm (C ∪ B), inter_union_distrib_left,
            inter_comm K C, inter_comm K B, card_union_of_disjoint psep]
        rw [cards, pins, Nat.add_mul]
        omega
  obtain ⟨R,ru,rk,rcl,rloss,rsize⟩ := inductiveBound U Subset.rfl (fun _ _ _ hy _ => hy)
  let T := K ∪ R
  have ta : T ⊆ A := fun x hx => (mem_union.mp hx).elim (fun h => ka h) (fun h => ua (ru h))
  have kt : K ⊆ T := fun _ hx => mem_union.mpr (Or.inl hx)
  have touched (x : α) (hx : x ∈ R) (y : α) (hy : y ∈ A) (e : G.Adj x y) : y ∈ T := by
    by_cases yk : y ∈ K
    · exact kt yk
    · have yn : y ∈ A \ W := mem_sdiff.mpr ⟨hy,fun h => yk (wk h)⟩
      exact mem_union.mpr (Or.inr (rcl x hx y (closed x (ru hx) y yn e) e))
  have keptCount (v : α) :
      (∑ a ∈ I v ∩ A, (if a ∈ T then (1 : ℤ) else 0)) = ((I v ∩ T).card : ℤ) := by
    have eq : (I v ∩ A).filter (fun a => a ∈ T) = I v ∩ T := by
      ext a
      simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,ta h.2⟩,h.2⟩⟩
    rw [← eq, card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro a _
    by_cases h : a ∈ T <;> simp [h]
  have lostBound : lost R ≤ kept T := calc
    _ ≤ ∑ v ∈ A, (if v ∈ T then ((I v ∩ T).card : ℤ) else 0) := by
      apply sum_le_sum
      intro v hv
      have edge (a : α) (ha : a ∈ I v ∩ A) (hit : v ∈ R ∨ a ∈ R) : v ∈ T ∧ a ∈ T := by
        have va := hi v a (mem_inter.mp ha).1
        rcases hit with h | h
        · exact ⟨mem_union.mpr (Or.inr h), touched v h a (mem_inter.mp ha).2 va⟩
        · exact ⟨touched a h v hv va.symm, mem_union.mpr (Or.inr h)⟩
      by_cases vt : v ∈ T
      · rw [if_pos vt, ← keptCount]
        apply sum_le_sum
        intro a ha
        by_cases hit : v ∈ R ∨ a ∈ R
        · simp [drop, hit, (edge a ha hit).2]
        · by_cases at' : a ∈ T <;> simp [drop, hit, at']
      · rw [if_neg vt]
        apply sum_nonpos
        intro a ha
        have hit : ¬(v ∈ R ∨ a ∈ R) := fun h => vt (edge a ha h).1
        simp [drop, hit]
    _ = kept T := by
      have eq : A.filter (fun v => v ∈ T) = T := by
        ext v
        simp only [mem_filter]
        exact ⟨And.right, fun h => ⟨ta h,h⟩⟩
      rw [← sum_filter, eq]
  have top : kept T ≤ D + (k : ℤ)*T.card := by
    by_cases h : T = A
    · rw [h]
      dsimp [kept, D, total]
      exact le_of_eq (by ring)
    · have stay : ∀ x ∈ T, x ∉ K → ∀ y ∈ A \ W, G.Adj x y → y ∈ T := by
        intro x hx xk y hy e
        exact touched x ((mem_union.mp hx).resolve_left xk) y (mem_sdiff.mp hy).1 e
      have low : kept T ≤ (k : ℤ)*T.card := by
        dsimp [kept]
        exact_mod_cast minimal T kt (lt_of_le_of_ne ta h) stay
      omega
  have cards : T.card = K.card + R.card := card_union_of_disjoint rk.symm
  have lossCap : loss R ≤ ((k : ℤ)*K.card+1)*D := by
    have h := lostBound.trans top
    rw [cards, Nat.cast_add, mul_add] at h
    have lin : loss R ≤ D + (k : ℤ)*K.card := by dsimp only [loss]; omega
    have d1 : (1 : ℤ) ≤ D := by omega
    have pad := mul_le_mul_of_nonneg_left d1 (show 0 ≤ (k : ℤ)*K.card by positivity)
    rw [mul_one] at pad
    calc
      _ ≤ D + (k : ℤ)*K.card := lin
      _ ≤ D + ((k : ℤ)*K.card)*D := add_le_add (le_refl D) pad
      _ = _ := by ring
  have product : (R.card : ℤ)*D ≤ (((k : ℤ)*K.card+1)*m)*D := calc
    _ ≤ (m : ℤ)*loss R := rloss
    _ ≤ (m : ℤ)*(((k : ℤ)*K.card+1)*D) := mul_le_mul_of_nonneg_left lossCap (by positivity)
    _ = _ := by ring
  have rcap : R.card ≤ (k*K.card+1)*m := by exact_mod_cast le_of_mul_le_mul_right product dp
  have pins := Nat.mul_le_mul_right m (card_le_card (inter_subset_right : U ∩ K ⊆ K))
  calc
    U.card ≤ R.card + (U ∩ K).card*m := rsize
    _ ≤ (k*K.card+1)*m + K.card*m := Nat.add_le_add rcap pins
    _ = _ := by ring

end

-- Close a set under predecessors on shortest paths to a center. Choose a smallest
-- closed set that contains the marked vertices and retains strict excess.

section
variable {α : Type} [DecidableEq α]

lemma keep_parents (A Y : Finset α) (D : α → ℕ) (p : α → α) (r : ℕ)
    (ya : Y ⊆ A) (stable : ∀ v ∈ A, p v ∈ A)
    (rank : ∀ v, D v ≤ r) (down : ∀ v, p v = v ∨ D (p v) < D v) :
    ∃ K : Finset α, Y ⊆ K ∧ K ⊆ A ∧ (∀ v ∈ K, p v ∈ K) ∧ K.card ≤ (r+1)*Y.card := by
  have one (n : ℕ) : ∀ x ∈ A, D x ≤ n → ∃ K : Finset α,
      x ∈ K ∧ K ⊆ A ∧ (∀ v ∈ K, p v ∈ K) ∧ K.card ≤ n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
    intro x hx dx
    rcases down x with eq|lt
    · exact ⟨{x},mem_singleton_self _,singleton_subset_iff.mpr hx,
        fun v hv => by rw [mem_singleton.mp hv,eq]; exact mem_singleton_self _,by simp⟩
    obtain ⟨K,pk,ka,st,sz⟩ := ih (D (p x)) (by omega) (p x) (stable x hx) le_rfl
    refine ⟨insert x K,mem_insert_self _ _,insert_subset hx ka,?_,?_⟩
    · intro v hv
      apply mem_insert_of_mem
      rcases mem_insert.mp hv with rfl|vk
      · exact pk
      · exact st _ vk
    · exact (card_insert_le _ _).trans (by omega)
  induction Y using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,empty_subset _,by simp,by simp⟩
  | @insert x Y hx ih =>
    obtain ⟨xa,sub⟩ := insert_subset_iff.mp ya
    obtain ⟨T,yt,ta,st,ts⟩ := ih sub
    obtain ⟨K,xk,ka,sk,ks⟩ := one r x xa (rank x)
    refine ⟨T ∪ K,insert_subset (mem_union_right _ xk) (yt.trans subset_union_left),
      union_subset ta ka,?_,?_⟩
    · intro v hv
      exact (mem_union.mp hv).elim (fun t => mem_union_left _ (st v t))
        (fun w => mem_union_right _ (sk v w))
    · rw [card_insert_of_notMem hx,mul_add,mul_one]
      exact (card_union_le _ _).trans (Nat.add_le_add ts ks)

variable [Fintype α]

lemma small_support (G : SimpleGraph α) (I : α → Finset α)
    (hi : ∀ v, ∀ a ∈ I v, G.Adj v a) (k r H : ℕ)
    (large : k*Fintype.card α < ∑ v, (I v).card)
    (c : α) (p : α → α) (D : α → ℕ)
    (rank : ∀ v, D v ≤ r) (pc : p c = c)
    (prev : ∀ v, v ≠ c → G.Adj v (p v) ∧ D (p v) < D v)
    (Y : Finset α) (cy : c ∈ Y)
    (paths : ∀ (f : ℕ → α) (n : ℕ), (∀ i, i < n → f i ∈ (univ : Finset α)) →
      (∀ i j, i < n → j < n → f i = f j → i = j) →
      (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) → n ≤ H) :
    ∃ A : Finset α, Y ⊆ A ∧ (∀ v ∈ A, p v ∈ A) ∧
      k*A.card < ∑ v ∈ A, (I v ∩ A).card ∧
      A.card ≤ ((k+1)*((r+1)*(Y.card+H))+2)^H := by
  classical
  let F := (univ : Finset α).powerset.filter fun A =>
    Y ⊆ A ∧ (∀ v ∈ A, p v ∈ A) ∧ k*A.card < ∑ v ∈ A, (I v ∩ A).card
  have mem (A : Finset α) : A ∈ F ↔
      Y ⊆ A ∧ (∀ v ∈ A, p v ∈ A) ∧ k*A.card < ∑ v ∈ A, (I v ∩ A).card := by
    simp only [F,mem_filter,mem_powerset,subset_univ,true_and]
  have start : univ ∈ F := (mem _).mpr
    ⟨subset_univ _,fun _ _ => mem_univ _,by simpa using large⟩
  obtain ⟨A,af,best⟩ := F.exists_min_image Finset.card ⟨univ,start⟩
  obtain ⟨ya,stable,dense⟩ := (mem A).mp af
  have ca := ya cy
  have down (v : α) : p v = v ∨ D (p v) < D v := by
    by_cases e : v = c
    · subst v
      exact Or.inl pc
    exact Or.inr (prev v e).2
  have connected : ∀ T : Finset α, T ⊆ A → T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ A, G.Adj v w → w ∈ T) → A ⊆ T := by
    intro T ta tn closed
    obtain ⟨x,xt,low⟩ := T.exists_min_image D tn
    have ct : c ∈ T := by
      by_cases h : x = c
      · exact h ▸ xt
      obtain ⟨e,lt⟩ := prev x h
      exact False.elim ((Nat.not_le.mpr lt) (low _ (closed _ xt _ (stable _ (ta xt)) e)))
    have descend (t : ℕ) : ∀ v ∈ A, D v = t → v ∈ T := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
      intro v va h
      by_cases eq : v = c
      · exact eq.symm ▸ ct
      obtain ⟨e,lt⟩ := prev v eq
      exact closed _ (ih (D (p v)) (by omega) _ (stable _ va) rfl) _ va e.symm
    exact fun v hv => descend (D v) v hv rfl
  refine ⟨A,ya,stable,dense,?_⟩
  let M := (k+1)*((r+1)*(Y.card+H))+1
  refine capped_tree G A M H ⟨c,ca⟩ connected
    (fun f n _ h e => paths f n (fun _ _ => mem_univ _) h e) ?_
  intro W U wa size uw closed m small
  obtain ⟨K,yk,ka,fixed,bound⟩ := keep_parents A (Y ∪ W) D p r
    (union_subset ya wa) stable rank down
  have wk : W ⊆ K := subset_union_right.trans yk
  have cost : K.card ≤ (r+1)*(Y.card+H) :=
    bound.trans (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add_left size _)))
  have pay : (k+1)*K.card+1 ≤ M := Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _
  refine le_trans ?_ (Nat.mul_le_mul_right m pay)
  refine fixed_score G I hi k A dense W K U wk ka uw closed ?_ m small
  intro T kt ta stay
  by_contra! overage
  have tf : T ∈ F := by
    refine (mem T).mpr ⟨(subset_union_left.trans yk).trans kt,?_,overage⟩
    intro v vt
    by_cases vk : v ∈ K
    · exact kt (fixed _ vk)
    have ne : v ≠ c := fun e => vk (e.symm ▸ yk (mem_union_left _ cy))
    by_cases pw : p v ∈ W
    · exact kt (wk pw)
    exact stay v vt vk _ (mem_sdiff.mpr ⟨stable _ (ta.1 vt),pw⟩) (prev v ne).1
  exact (Nat.not_le.mpr (card_lt_card ta)) (best _ tf)

end

-- Paths to the center keep the radius from increasing. Distant witnesses keep it
-- from decreasing.

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma center_parent [Nonempty α] (G : SimpleGraph α) (hc : G.Connected) (r : ℕ)
    (rad : G.radius.toNat = r) :
    ∃ (c : α) (p : α → α), (∀ v, G.dist v c ≤ r) ∧ p c = c ∧
      ∀ v, v ≠ c → G.Adj v (p v) ∧ G.dist (p v) c + 1 = G.dist v c := by
  classical
  obtain ⟨c, _, best⟩ := exists_min_image (univ : Finset α) G.eccent univ_nonempty
  have ec : G.eccent c = G.radius := by
    apply le_antisymm _ G.radius_le_eccent
    exact le_iInf fun v => best v (mem_univ v)
  have finite : G.radius ≠ ⊤ := by
    obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite c
    rw [← ec, ← hv, ← (hc c v).coe_dist_eq_edist]
    exact ENat.natCast_ne_top _
  have center (v : α) : G.dist v c ≤ r := by
    have bound : G.edist c v ≤ G.eccent c := le_iSup (fun w => G.edist c w) v
    rw [ec, ← (hc c v).coe_dist_eq_edist] at bound
    rw [dist_comm, ← rad]
    simpa using ENat.toNat_le_toNat bound finite
  have step (v : α) : ∃ w, (v = c → w = c) ∧
      (v ≠ c → G.Adj v w ∧ G.dist w c + 1 = G.dist v c) := by
    by_cases eq : v = c
    · exact ⟨c, fun _ => rfl, fun ne => (ne eq).elim⟩
    obtain ⟨f, start, finish, _, rank, edge⟩ := exists_geodesic2 G hc v c
    have pos : 0 < G.dist v c := by
      by_contra! small
      rw [show G.dist v c = 0 by omega, start] at finish
      exact eq finish
    refine ⟨f 1, fun e => (eq e).elim, fun _ => ⟨?_, ?_⟩⟩
    · simpa only [start] using edge 0 pos
    · rw [rank 1 pos]
      omega
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice step
  exact ⟨c, p, center, (hp c).1 rfl, fun v => (hp v).2⟩

lemma keep_radius (G : SimpleGraph α) (hc : G.Connected) (r : ℕ)
    (c : α) (p : α → α) (center : ∀ v, G.dist v c ≤ r)
    (prev : ∀ v, v ≠ c → G.Adj v (p v) ∧ G.dist (p v) c + 1 = G.dist v c)
    (A : Finset α) (ca : c ∈ A) (closed : ∀ x ∈ A, p x ∈ A)
    (far : ∀ v : α, ∃ w ∈ A, r ≤ G.dist v w) :
    (G.induce (A : Set α)).Connected ∧ (G.induce (A : Set α)).radius.toNat = r := by
  classical
  let H := G.induce (A : Set α)
  let z : (A : Set α) := ⟨c, ca⟩
  have route (n : ℕ) : ∀ v : (A : Set α), G.dist v.val c ≤ n →
      ∃ q : H.Walk v z, q.length = G.dist v.val c := by
    induction n with
    | zero =>
      intro v hv
      have eq : v = z := by
        apply Subtype.ext
        by_contra ne
        have down := (prev v.val ne).2
        omega
      subst v
      exact ⟨.nil, by simp [z]⟩
    | succ n ih =>
      intro v hv
      by_cases eq : v.val = c
      · have vz : v = z := Subtype.ext eq
        subst v
        exact ⟨.nil, by simp [z]⟩
      obtain ⟨adj, down⟩ := prev v.val eq
      let w : (A : Set α) := ⟨p v.val, closed v.val v.property⟩
      have ew : H.Adj v w := adj
      obtain ⟨q, hq⟩ := ih w (show G.dist (p v.val) c ≤ n by omega)
      refine ⟨.cons ew q, ?_⟩
      rw [Walk.length_cons, hq]
      exact down
  have reach (v : (A : Set α)) : H.Reachable v z := by
    obtain ⟨q, _⟩ := route r v (center v.val)
    exact ⟨q⟩
  let : Nonempty (A : Set α) := ⟨z⟩
  have conn : H.Connected := ⟨fun v w => (reach v).trans (reach w).symm⟩
  have upper : H.radius ≤ (r : ℕ∞) := by
    apply le_trans (show H.radius ≤ H.eccent z from H.radius_le_eccent)
    apply iSup_le
    intro v
    obtain ⟨q, hq⟩ := route r v (center v.val)
    have len : q.reverse.length ≤ r := by
      rw [Walk.length_reverse, hq]
      exact center v.val
    exact (edist_le q.reverse).trans (by exact_mod_cast len)
  let inc : H →g G := ⟨Subtype.val, fun {_ _} e => e⟩
  have lower : (r : ℕ∞) ≤ H.radius := by
    apply le_iInf
    intro v
    obtain ⟨w, hw, dist⟩ := far v.val
    let y : (A : Set α) := ⟨w, hw⟩
    have transfer : G.edist v.val w ≤ H.edist v y :=
      OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.edist_hom_le inc v y
    rw [← (hc v.val w).coe_dist_eq_edist] at transfer
    have big : (r : ℕ∞) ≤ H.edist v y := le_trans (by exact_mod_cast dist) transfer
    exact big.trans (le_iSup (fun u => H.edist v u) y)
  refine ⟨conn, ?_⟩
  change H.radius.toNat = r
  rw [le_antisymm upper lower]
  simp

end

-- Keep one longest induced path and restrict each independent choice to the selected set.

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma pin_path [Nonempty α] (G : SimpleGraph α) (hp : 0 < G.path) :
    ∃ Q : Finset α, Q.card ≤ G.path ∧
      ∀ A : Finset α, Q ⊆ A → (G.induce (A : Set α)).path = G.path := by

  classical
  let n := G.path - 1
  have size : n + 1 = G.path := by dsimp [n]; omega
  have witness : ∃ e : Fin (n + 1) → α, Function.Injective e ∧
      ∀ i j : Fin (n + 1), G.Adj (e i) (e j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    by_contra h
    have shorter := path_le_of_not_exists_inducedPath_succ G n h
    omega
  obtain ⟨e, inj, adj⟩ := witness
  let E : Fin (n + 1) ↪ α := ⟨e, inj⟩
  let Q := (univ : Finset (Fin (n + 1))).map E
  refine ⟨Q, ?_, ?_⟩
  · simp only [Q, card_map, card_univ, Fintype.card_fin, size, le_rfl]
  · intro A qa
    let lift (i : Fin (n + 1)) : (A : Set α) :=
      ⟨e i, qa (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
    have embed : (G.induce (A : Set α)).isInducedPath (List.ofFn lift) := by
      refine ⟨?_, ?_⟩
      · rw [List.nodup_ofFn]
        exact fun i j h => inj (congrArg Subtype.val h)
      · intro i j
        have hi : (i : ℕ) < n+1 := by simpa using i.isLt
        have hj : (j : ℕ) < n+1 := by simpa using j.isLt
        simpa only [List.get_eq_getElem, List.getElem_ofFn, induce_adj, lift] using
          adj ⟨i,hi⟩ ⟨j,hj⟩
    have lower := length_le_path_of_isInducedPath (G.induce (A : Set α)) (List.ofFn lift) embed
    exact le_antisymm (path_induce_le G (A : Set α)) (by simpa only [List.length_ofFn, size] using lower)

end

section
variable {α : Type} [DecidableEq α]

lemma score_subset (G : SimpleGraph α) (I : α → Finset α)
    (hi : (∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α))
    (k : ℕ) (A : Finset α) (an : A.Nonempty)
    (large : k*A.card < ∑ v ∈ A, (I v ∩ A).card) :
    (k : ℝ) < SimpleGraph.l (G.induce (A : Set α)) := by

  classical
  let J (v : (A : Set α)) : Finset (A : Set α) := (I v).subtype (fun a => a ∈ (A : Set α))
  have count (v : (A : Set α)) : (J v).card = (I v ∩ A).card := by
    dsimp only [J]
    rw [card_subtype]
    congr 1
  have row (v : (A : Set α)) : (I v ∩ A).card ≤ indepNeighborsCard (G.induce (A : Set α)) v := by
    rw [← count]
    apply OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.card_le_indepNeighborsCard
    · intro x hx
      exact hi.1 _ _ (mem_subtype.mp hx)
    · intro x hx y hy hne
      rw [Finset.mem_coe, Finset.mem_subtype] at hx hy
      exact hi.2 v hx hy (fun e => hne (Subtype.ext e))
  have summed : (∑ v ∈ A, (I v ∩ A).card) ≤
      ∑ v : (A : Set α), indepNeighborsCard (G.induce (A : Set α)) v := by
    rw [← sum_attach A (fun v => (I v ∩ A).card)]
    exact sum_le_sum (fun v _ => row v)
  have pos : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr an
  change (k : ℝ) < averageIndepNeighbors (G.induce (A : Set α))
  have cA : Fintype.card (A : Set α) = A.card := by
    change A.attach.card = A.card
    simp
  rw [averageIndepNeighbors, cA, lt_div_iff₀ pos]
  simp only [indepNeighbors]
  exact_mod_cast large.trans_le summed

end

-- Compress the whole graph before choosing a new minimal core inside it.

section
variable {α : Type} [Fintype α] [DecidableEq α]

lemma bounded_witness [Nontrivial α] (G : SimpleGraph α) (hc : G.Connected)
    (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
    (k r p H : ℕ)
    (rad : G.radius.toNat = r) (hp : G.path = p) (hr : 4 ≤ r) (len : p = r+k)
    (height : H = (p+2)^((p+2)^p))
    (total : k * Fintype.card α < ∑ v, indepNeighborsCard G v) :
    ∃ A : Finset α, Nontrivial (↥A) ∧ (G.induce (A : Set α)).Connected ∧
      (G.induce (A : Set α)).radius.toNat = r ∧ (G.induce (A : Set α)).path = p ∧
      (k : ℝ) < SimpleGraph.l (G.induce (A : Set α)) ∧
      A.card ≤ ((k+1)*((r+1)*((2*(r+1)+2)^H+p+1+H))+2)^H := by
  classical
  obtain ⟨out,degree,orient⟩ := bounded_orientation G thin p hp.le
  have paths : ∀ (f : ℕ → α) (n : ℕ), (∀ i, i < n → f i ∈ (univ : Finset α)) →
      (∀ i j, i < n → j < n → f i = f j → i = j) →
      (∀ i, i + 1 < n → G.Adj (f i) (f (i+1))) → n ≤ H := by
    rw [height]
    exact chain_cap G univ p p out degree orient hp.le
  obtain ⟨S,sc,far⟩ := far_witnesses G hc r H
    (fun v => rad ▸ turn_radius_witness G hc v) paths
  obtain ⟨Q,qc,preserve⟩ := pin_path G (by omega)
  obtain ⟨c,b,rank,bc,prev⟩ := center_parent G hc r rad
  let Y := insert c (S ∪ Q)
  have cy : c ∈ Y := mem_insert_self _ _
  have size : Y.card ≤ (2*(r+1)+2)^H+p+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add sc (qc.trans hp.le))) 1)
  obtain ⟨I,hI⟩ := Classical.axiomOfChoice
    (OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1.exists_indepNeighbors G)
  have hi : ∀ v, ∀ a ∈ I v, G.Adj v a := fun v => (hI v).1
  have large : k*Fintype.card α < ∑ v, (I v).card :=
    total.trans_eq (sum_congr rfl (fun v _ => (hI v).2.2.symm))
  obtain ⟨A,ya,closed,excess,sz⟩ := small_support G I hi k r H large c b
    (fun v => G.dist v c) rank bc
    (fun v ne => ⟨(prev v ne).1,by have := (prev v ne).2; omega⟩) Y cy paths
  have sa : S ⊆ A := fun v hv => ya (mem_insert_of_mem (mem_union_left _ hv))
  have qa : Q ⊆ A := fun v hv => ya (mem_insert_of_mem (mem_union_right _ hv))
  have distant (v : α) : ∃ w ∈ A, r ≤ G.dist v w := by
    obtain ⟨w,ws,d⟩ := far v
    exact ⟨w,sa ws,d⟩
  have ca := ya cy
  obtain ⟨hw,rr⟩ := keep_radius G hc r c b rank prev A ca closed distant
  have nt : Nontrivial (↥A) := by
    obtain ⟨v,va,dist⟩ := distant c
    refine ⟨⟨⟨c,ca⟩,⟨v,va⟩,?_⟩⟩
    intro eq
    have ce : c = v := congrArg Subtype.val eq
    rw [ce,dist_self] at dist
    omega
  exact ⟨A,nt,hw,rr,(preserve A qa).trans hp,score_subset G I
    ⟨hi,fun v => (hI v).2.1⟩ k A ⟨c,ca⟩ excess,
    sz.trans (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right size H))) 2) H)⟩

end

end CoreOrder

-- For radius four we still allow a dominating path.
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    let r := G.radius.toNat
    let p := G.path
    let h := (p+2)^((p+2)^p)
    G.Connected →
    (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    ∀ (k : ℕ) (A : Finset α) (I : α → Finset α),
    4 ≤ k → k < 10^10 → r = 4 →
    p = r+k →
    Fintype.card α ≤ ((k+1)*((r+1)*((2*(r+1)+2)^h+p+1+h))+2)^h →
    k * Fintype.card α < ∑ v, indepNeighborsCard G v →
    A.Nonempty → ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) →
    (∀ v, I v ⊆ A) →
    (∀ T ⊂ A, ∀ J : α → Finset α,
      ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ T, (J v ∩ T).card) ≤ k*T.card) →
    (∀ v ∈ A, ∀ S ⊆ A, (∀ a ∈ S, G.Adj v a) → G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) →
    (∀ x ∈ A, k < 2*(I x).card) →
    (∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19) →
    (∀ x ∈ A, ∀ y, G.dist x y ≤ r+7) →
    (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z) →
    (∀ W ⊆ A, 2*W.card ≤ k → ∀ T ⊆ A \ W, T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ A \ W, G.Adj v w → w ∈ T) → A \ W ⊆ T) →
    (∀ D : Finset α, D.Nonempty → Disjoint A D → (∀ v ∈ A, ∀ w ∈ D, ¬ G.Adj v w) →
      ∀ J : α → Finset α, ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ D, (J v ∩ D).card) < (r-2)*D.card) →
    (∀ s : ℕ, 2*s+2 ≤ k → p+4*s < 2*k+3 → ∀ Z : Finset α, Z.card ≤ s →
      ∀ U : Finset α, (∀ v, v ∈ U ↔ v ∈ A ∧ ∀ z ∈ Z, ¬ G.Adj z v ∧ z ≠ v) →
      ∀ T ⊆ U, T.Nonempty → (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T) →
    (r < k → ∀ (z : α) (U : Finset α), (∀ v, v ∈ U ↔ v ∈ A ∧ ¬ G.Adj z v ∧ z ≠ v) →
      ∀ T ⊆ U, T.Nonempty → (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T) →
    (∑ v ∈ A, (I v).card) ≤ k*A.card

-- Here every longest induced path misses a closed neighborhood. Removing a closed
-- neighborhood also preserves connectivity in the core whenever vertices remain.
def H2 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    let r := G.radius.toNat
    let p := G.path
    let h := (p+2)^((p+2)^p)
    G.Connected →
    (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    ∀ (k : ℕ) (A : Finset α) (I : α → Finset α),
    4 ≤ k → k < 10^10 → 5 ≤ r → r < k →
    p = r+k →
    Fintype.card α ≤ ((k+1)*((r+1)*((2*(r+1)+2)^h+p+1+h))+2)^h →
    k * Fintype.card α < ∑ v, indepNeighborsCard G v →
    A.Nonempty → ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) →
    (∀ v, I v ⊆ A) →
    (∀ T ⊂ A, ∀ J : α → Finset α,
      ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ T, (J v ∩ T).card) ≤ k*T.card) →
    (∀ v ∈ A, ∀ S ⊆ A, (∀ a ∈ S, G.Adj v a) → G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) →
    (∀ x ∈ A, k < 2*(I x).card) →
    (∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19) →
    (∀ x ∈ A, ∀ y, G.dist x y ≤ r+7) →
    (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z) →
    (∀ W ⊆ A, 2*W.card ≤ k → ∀ T ⊆ A \ W, T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ A \ W, G.Adj v w → w ∈ T) → A \ W ⊆ T) →
    (∀ D : Finset α, D.Nonempty → Disjoint A D → (∀ v ∈ A, ∀ w ∈ D, ¬ G.Adj v w) →
      ∀ J : α → Finset α, ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ D, (J v ∩ D).card) < (r-2)*D.card) →
    (∀ (f : ℕ → α) (n : ℕ), (∀ i, i < n → G.Adj (f i) (f (i+1))) →
      (∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) → p = n+1 →
      ∃ x, ∀ j, j ≤ n → x ≠ f j ∧ ¬ G.Adj x (f j)) →
    (∀ s : ℕ, 2*s+2 ≤ k → p+4*s < 2*k+3 → ∀ Z : Finset α, Z.card ≤ s →
      ∀ U : Finset α, (∀ v, v ∈ U ↔ v ∈ A ∧ ∀ z ∈ Z, ¬ G.Adj z v ∧ z ≠ v) →
      ∀ T ⊆ U, T.Nonempty → (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T) →
    (∀ (z : α) (U : Finset α), (∀ v, v ∈ U ↔ v ∈ A ∧ ¬ G.Adj z v ∧ z ≠ v) →
      ∀ T ⊆ U, T.Nonempty → (∀ v ∈ T, ∀ w ∈ U, G.Adj v w → w ∈ T) → U ⊆ T) →
    (∑ v ∈ A, (I v).card) ≤ k*A.card

-- At the upper edge of the radius range, we retain connectivity after small deletions.
def H3 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
    let r := G.radius.toNat
    let p := G.path
    let h := (p+2)^((p+2)^p)
    G.Connected →
    (∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b) →
    ∀ (k : ℕ) (A : Finset α) (I : α → Finset α),
    4 ≤ k → k < 10^10 → 5 ≤ r → k ≤ r → r ≤ k+1 →
    p = r+k →
    Fintype.card α ≤ ((k+1)*((r+1)*((2*(r+1)+2)^h+p+1+h))+2)^h →
    k * Fintype.card α < ∑ v, indepNeighborsCard G v →
    A.Nonempty → ((∀ v, ∀ a ∈ I v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (I v : Set α)) →
    (∀ v, I v ⊆ A) →
    (∀ T ⊂ A, ∀ J : α → Finset α,
      ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ T, (J v ∩ T).card) ≤ k*T.card) →
    (∀ v ∈ A, ∀ S ⊆ A, (∀ a ∈ S, G.Adj v a) → G.IsIndepSet (S : Set α) → S.card ≤ (I v).card) →
    (∀ x ∈ A, k < 2*(I x).card) →
    (∀ x ∈ A, ∀ y ∈ A, G.dist x y ≤ 19) →
    (∀ x ∈ A, ∀ y, G.dist x y ≤ r+7) →
    (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → ¬ G.Adj y z) →
    (∀ W ⊆ A, 2*W.card ≤ k → ∀ T ⊆ A \ W, T.Nonempty →
      (∀ v ∈ T, ∀ w ∈ A \ W, G.Adj v w → w ∈ T) → A \ W ⊆ T) →
    (∀ D : Finset α, D.Nonempty → Disjoint A D → (∀ v ∈ A, ∀ w ∈ D, ¬ G.Adj v w) →
      ∀ J : α → Finset α, ((∀ v, ∀ a ∈ J v, G.Adj v a) ∧ ∀ v, G.IsIndepSet (J v : Set α)) →
      (∑ v ∈ D, (J v ∩ D).card) < (r-2)*D.card) →
    (∀ (f : ℕ → α) (n : ℕ), (∀ i, i < n → G.Adj (f i) (f (i+1))) →
      (∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j) → p = n+1 →
      ∃ x, ∀ j, j ≤ n → x ≠ f j ∧ ¬ G.Adj x (f j)) →
    (∑ v ∈ A, (I v).card) ≤ k*A.card

theorem main : H1 → H2 → H3 → OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.H4 := by
  intro h1 h2 h3
  have smallCase {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
      (hc : G.Connected)
      (thin : ∀ ⦃x y a b : α⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b)
      (k : ℕ) (hr : 4 ≤ G.radius.toNat) (hk : 4 ≤ k) (bound : k < 10^10)
      (len : G.path = G.radius.toNat + k) (bal : 2*G.radius.toNat-1 ≤ G.path)
      (smallN : let r := G.radius.toNat
                let p := G.path
                let h := (p+2)^((p+2)^p)
                Fintype.card α ≤ ((k+1)*((r+1)*((2*(r+1)+2)^h+p+1+h))+2)^h)
      (bad : (k : ℝ) < G.l) : False := by
    classical
    obtain ⟨A,I,an,hi,inc,large,sub,mx,deg,near,toAll,far,conn⟩ :=
      localized_core G hc thin k len (by omega) (by omega) bal bad
    have total : k*Fintype.card α < ∑ v, indepNeighborsCard G v :=
      lt_of_not_ge fun le => bad.not_ge (mean_of_sum G k le)
    have length : G.path ≤ 2*k+1 := by omega
    have minimal (T : Finset α) (h : T ⊂ A) := sub T h I hi
    have core := CoreSeparation.core_connected G hc thin I hi k A inc large minimal conn length
    have budget := CoreSeparation.far_budget G hc thin I hi A k G.radius.toNat
      (by omega) hr (by omega) an inc large.le
    have outside (lt : G.radius.toNat < k) :=
      CoreSeparation.outside_connected G hc thin I hi k A inc large minimal conn (by omega) (by omega)
    have many (s : ℕ) (ok : 2*s+2 ≤ k) (sz : G.path+4*s < 2*k+3) :=
      CoreSeparation.many_outside G hc thin I hi k A inc large minimal conn s ok sz
    have remote (hr' : 5 ≤ G.radius.toNat) (f : ℕ → α) (n : ℕ)
        (edges : ∀ i, i < n → G.Adj (f i) (f (i+1)))
        (skip : ∀ i j, j ≤ n → i+2 ≤ j → ¬ G.Adj (f i) (f j) ∧ f i ≠ f j)
        (cap : G.path = n+1) :=
      PathCover.has_remote_vertex G hc thin f n k G.radius.toNat edges skip cap.le hk hr' rfl
        (by omega) (by omega) total
    apply Nat.not_le.mpr large
    by_cases four : G.radius.toNat = 4
    · exact h1 G hc thin k A I hk bound four len smallN total an hi inc sub mx deg near toAll far core
        budget many outside
    have ge : 5 ≤ G.radius.toNat := by omega
    rcases lt_or_ge G.radius.toNat k with lt|gt
    · exact h2 G hc thin k A I hk bound ge lt len smallN total an hi inc sub mx deg near toAll far core
        budget (remote ge) many (outside lt)
    · exact h3 G hc thin k A I hk bound ge gt (by omega) len smallN total an hi inc sub mx deg near toAll
        far core budget (remote ge)
  unfold OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2.H4
  intro α _ _ _ G hc thin k A I hr hk len bal total an hi inc sub mx deg near _ _ conn
  by_contra! large
  have length : G.path ≤ 2*k+1 := by omega
  have bound := DensePath.finite_gap G hc thin k A I len length an hi inc sub mx deg near conn large
  obtain ⟨B,nt,bconn,br,bp,bad,sz⟩ := CoreOrder.bounded_witness G hc thin k G.radius.toNat
    G.path _ rfl rfl hr len rfl total
  let _ : Nontrivial (↥B) := nt
  let F : SimpleGraph (↥B) := G.induce (B : Set α)
  have tr : ∀ ⦃x y a b : ↥B⦄, x ≠ y → F.Adj x a → F.Adj y a → F.Adj x b → F.Adj y b → a = b := by
    intro x y a b ne xa ya xb yb
    exact Subtype.ext (thin (x := x.val) (y := y.val) (a := a.val) (b := b.val)
      (fun eq => ne (Subtype.ext eq)) xa ya xb yb)
  change F.radius.toNat = G.radius.toNat at br
  change F.path = G.path at bp
  refine smallCase (α := ↥B) F bconn tr k (by rw [br]; exact hr) hk bound
    (by rw [bp,br]; exact len) (by rw [bp,br]; exact bal) ?_ bad
  dsimp only
  rw [bp,br,Fintype.card_coe]
  exact sz

end OMA.R_WrittenOnTheWallII_GraphConjecture133_conjecture133_R1_H1_R2_H2_R2_H4_R1
