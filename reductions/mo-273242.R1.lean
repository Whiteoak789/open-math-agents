import OMAStatements.S_mo_273242

-- Reduction mo-273242.R1 of A possible characterization of weakly compact cardinals
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_273242_R1

open Cardinal Set

universe u

/- The two questions concern a small structure with a well-ordered point
   set X and an index set I for matrices M. A set is read off a diagonal.
   The auxiliary relations D on the indices include evaluation and are
   closed under Boolean operations, composition and countable unions.
   The two boundedness conditions concern choosing witnesses on an initial
   segment and listing all the patterns on such a segment.

   A matrix is rich if for every two unbounded diagonals one can find a
   row in one with unboundedly many entries in the other, in either order.
   The test matrix C can give every natural label on a countable list of
   unbounded diagonals at once, though its row index need not lie on them.

   The first question asks for two rich pieces from internal splitting.
   The second asks whether some cell of a finite nontrivial partition
   into rich cells can itself be cut into two rich pieces.

   In descendCut we close under witnesses to both success and failure.
   A successful indexed cut in this smaller structure then works on the
   original sets. The argument in manyCells needs no common intersection
   of a decreasing sequence of full sets. -/

def H1 : Prop :=
  ∀ (X I : Type) [LinearOrder X] [WellFoundedLT X] [LinearOrder I] [WellFoundedLT I]
    (e : X → I) (v : I → X) (M : I → X → X → Prop) (D : Set (I → I → Prop)),
    (∀ x, v (e x) = x) →
    (∀ i, (fun a _ => a = i) ∈ D) →
    (fun i j => e (v i) = j) ∈ D → (fun i j => v i < v j) ∈ D → (fun i j => i < j) ∈ D →
    (∀ R ∈ D, ∀ S ∈ D, (fun i j => ¬ R i j) ∈ D ∧ (fun i j => R j i) ∈ D ∧
      (fun i j => R i j ∧ S i j) ∈ D ∧ (fun i j => ∃ k, R i k ∧ S k j) ∈ D) →
    (∃ L T : I → I, (∀ i j, ∃ k, L k = i ∧ T k = j) ∧
      (fun i j => L i = j) ∈ D ∧ (fun i j => T i = j) ∈ D ∧
      (fun i j => M i (v (L j)) (v (T j))) ∈ D) →
    (∀ R ∈ D, ∃ b, ∀ x y, M b x y ↔ R (e x) (e y)) →
    (∀ f : ℕ → I → I → Prop, (∀ n, f n ∈ D) → (fun i j => ∃ n, f n i j) ∈ D) →
    (∀ a x, (∀ z < x, ∃ y, M a z y) → ∃ w, ∀ z < x, ∃ y < w, M a z y) →
    (∃ t, ∀ x, ∃ y, ∀ a, ∃ b < y, ∀ z < x, M t b z ↔ M a z z) →
    let ub := fun A : X → Prop => ∀ x, ∃ y, x < y ∧ A y
    let Z := fun a x => M a x x
    let hit := fun (R : X → X → Prop) a b => ∃ i, Z a i ∧ ub (fun x => Z b x ∧ R i x)
    let rich := fun R => ∀ a b, ub (Z a) → ub (Z b) → hit R a b ∨ hit R b a
    (∃ C : X → X → ℕ, (∀ n, ∃ j, ∀ x y, M j x y ↔ C x y = n) ∧
      ∀ d : ℕ → I, (∀ n, ub (Z (d n))) → ∃ i, ∀ n m, ub (fun y => Z (d n) y ∧ C i y = m)) →
    (∃ r, ∀ a, ub (Z a) → hit (M r) a a ∧ hit (fun x y => ¬ M r x y) a a) →
    ∃ s, rich (M s) ∧ rich (fun x y => ¬ M s x y)

def H2 : Prop :=
  ∀ (X I : Type) [LinearOrder X] [WellFoundedLT X] [LinearOrder I] [WellFoundedLT I]
    (e : X → I) (v : I → X) (M : I → X → X → Prop) (D : Set (I → I → Prop)),
    (∀ x, v (e x) = x) →
    (∀ i, (fun a _ => a = i) ∈ D) →
    (fun i j => e (v i) = j) ∈ D → (fun i j => v i < v j) ∈ D → (fun i j => i < j) ∈ D →
    (∀ R ∈ D, ∀ S ∈ D, (fun i j => ¬ R i j) ∈ D ∧ (fun i j => R j i) ∈ D ∧
      (fun i j => R i j ∧ S i j) ∈ D ∧ (fun i j => ∃ k, R i k ∧ S k j) ∈ D) →
    (∃ L T : I → I, (∀ i j, ∃ k, L k = i ∧ T k = j) ∧
      (fun i j => L i = j) ∈ D ∧ (fun i j => T i = j) ∈ D ∧
      (fun i j => M i (v (L j)) (v (T j))) ∈ D) →
    (∀ R ∈ D, ∃ b, ∀ x y, M b x y ↔ R (e x) (e y)) →
    (∀ f : ℕ → I → I → Prop, (∀ n, f n ∈ D) → (fun i j => ∃ n, f n i j) ∈ D) →
    (∀ a x, (∀ z < x, ∃ y, M a z y) → ∃ w, ∀ z < x, ∃ y < w, M a z y) →
    (∃ t, ∀ x, ∃ y, ∀ a, ∃ b < y, ∀ z < x, M t b z ↔ M a z z) →
    let ub := fun A : X → Prop => ∀ x, ∃ y, x < y ∧ A y
    let Z := fun a x => M a x x
    let hit := fun (R : X → X → Prop) a b => ∃ i, Z a i ∧ ub (fun x => Z b x ∧ R i x)
    let rich := fun R => ∀ a b, ub (Z a) → ub (Z b) → hit R a b ∨ hit R b a
    (∃ C : X → X → ℕ, (∀ n, ∃ j, ∀ x y, M j x y ↔ C x y = n) ∧
      ∀ d : ℕ → I, (∀ n, ub (Z (d n))) → ∃ i, ∀ n m, ub (fun y => Z (d n) y ∧ C i y = m)) →
    ∀ P : Set I, P.Finite → P.Nontrivial → (∀ i ∈ P, rich (M i)) →
      (∀ x y, ∃! i, i ∈ P ∧ M i x y) →
      ∃ i ∈ P, ∃ s, rich (fun x y => M i x y ∧ M s x y) ∧ rich (fun x y => M i x y ∧ ¬ M s x y)

variable {α : Type u}

private lemma fewUnion {ι : Type u} (k : (#α).IsInaccessible)
    (s : ι → Set α) (hi : #ι < #α) (hs : ∀ i, #(s i) < #α) :
    #(⋃ i, s i) < #α :=
  lt_of_le_of_lt mk_iUnion_le_sum_mk (sum_lt_of_isRegular k.isRegular hi hs)

private lemma fewPair (k : (#α).IsInaccessible) {s t : Set α}
    (hs : #s < #α) (ht : #t < #α) : #↥(s ∪ t) < #α :=
  (mk_union_le s t).trans_lt (add_lt_of_lt k.aleph0_lt.le hs ht)

private lemma outsideSmall {s t : Set α} (hs : #s = #α) (ht : #t < #α) :
    ∃ x ∈ s, x ∉ t := by
  apply not_subset.mp
  intro sub
  exact (mk_le_mk_of_subset sub).not_gt (by rw [hs]; exact ht)

private lemma bigBit (k : (#α).IsInaccessible) {s : Set α} (hs : #s = #α)
    (f : α → Bool) : ∃ b, #{x ∈ s | f x = b} = #α := by
  by_contra! h
  have small (b : Bool) := lt_of_le_of_ne (mk_set_le {x ∈ s | f x = b}) (h b)
  obtain ⟨x,hx,hout⟩ := outsideSmall hs (fewPair k (small false) (small true))
  cases e : f x with
  | false => exact hout (Or.inl ⟨hx,e⟩)
  | true => exact hout (Or.inr ⟨hx,e⟩)

private lemma buildClique (S : Set α) (R : α → α → Prop) (sym : ∀ x y, R x y → R y x)
    (step : ∀ s : Set α, #s < #α → ∃ y ∈ S, y ∉ s ∧ ∀ x ∈ s, x ∈ S → R x y) :
    ∃ A : Set α, #A = #α ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y := by
  classical
  obtain ⟨ord, wf, hα⟩ := exists_ord_eq_type_lt α
  have advance (i : α) (g : ∀ j : α, j < i → α) :
      ∃ y ∈ S, y ∉ range (fun j : Iio i => g j j.2) ∧
        ∀ x ∈ range (fun j : Iio i => g j j.2), x ∈ S → R x y :=
    step _ (mk_range_le.trans_lt (mk_Iio_lt i hα))
  choose pickPt spec using advance
  let p : α → α := wellFounded_lt.fix (C := fun _ : α => α) pickPt
  have key (i : α) : p i ∈ S ∧ p i ∉ p '' Iio i ∧ ∀ x ∈ p '' Iio i, x ∈ S → R x (p i) := by
    have h := spec i (fun j _ => p j)
    have e : p i = pickPt i (fun j _ => p j) := WellFounded.fix_eq _ _ _
    rw [e, image_eq_range]
    exact h
  have apart {i j : α} (lt : i < j) : p i ≠ p j :=
    fun e => (key j).2.1 ⟨i,lt,e⟩
  have pair {i j : α} (lt : i < j) : R (p i) (p j) :=
    (key j).2.2 _ ⟨i,lt,rfl⟩ (key i).1
  have inj : Function.Injective p := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => apart h e.symm) (le_of_not_gt fun h => apart h e)
  refine ⟨range p, mk_range_eq _ inj, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
  rcases lt_or_gt_of_ne (fun e : i = j => ne (congrArg p e)) with h | h
  · exact pair h
  · exact sym _ _ (pair h)

private lemma internalSplit (k : (#α).IsInaccessible) (f : α → α → Bool)
    (sym : ∀ x y, f x y = f y x)
    (bad : ¬ ∃ A : Set α, #A = #α ∧ ∃ b, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y = b)
    (B : Set α) (big : #B = #α) :
    ∃ a ∈ B, ∀ b, #{x ∈ B | f a x = b} = #α := by
  classical
  by_contra! h
  choose g hg using fun a => bigBit k big (f a)
  obtain ⟨c, hc⟩ := bigBit k big g
  let S := {a ∈ B | g a = c}
  let T := fun a => {x ∈ B | a ∈ S ∧ f a x ≠ c}
  have few (a : α) : #(T a) < #α := by
    by_cases ha : a ∈ S
    · obtain ⟨b, hb⟩ := h a ha.1
      have ne : b ≠ c := fun e => hb (by rw [e, ← ha.2]; exact hg a)
      apply lt_of_le_of_lt _ (lt_of_le_of_ne (mk_set_le _) hb)
      apply mk_le_mk_of_subset
      rintro x ⟨hx,_,hx'⟩
      exact ⟨hx, by
        generalize f a x = d at hx' ⊢
        revert ne hx'
        clear * - b c d
        cases b <;> cases c <;> cases d <;> decide⟩
    · have he : T a = ∅ := by ext x; simp [T, ha]
      simpa [he] using k.pos
  have step (s : Set α) (hs : #s < #α) :
      ∃ y ∈ S, y ∉ s ∧ ∀ x ∈ s, x ∈ S → f x y = c := by
    have thin := fewUnion k (fun x : s => T x) hs (fun x => few x)
    obtain ⟨y,hy,out⟩ := outsideSmall hc (fewPair k hs thin)
    refine ⟨y,hy,fun hys => out (Or.inl hys),?_⟩
    intro x hx hS
    by_contra hxy
    exact out (Or.inr (mem_iUnion.mpr ⟨⟨x,hx⟩,hy.1,hS,hxy⟩))
  obtain ⟨A,hA,H⟩ := buildClique S (fun x y => f x y = c)
    (fun x y hxy => (sym y x).trans hxy) step
  exact bad ⟨A,hA,c,H⟩

private lemma countableWords (k : (#α).IsInaccessible) : #(ℕ → α) = #α := by
  classical
  obtain ⟨ord,wf,hα⟩ := exists_ord_eq_type_lt α
  let W (i : α) := range (fun v : ℕ → Iio i => fun n => (v n).val)
  have small (i : α) : #(W i) < #α := by
    refine mk_range_le.trans_lt ?_
    rw [mk_arrow, mk_nat, lift_uzero, lift_aleph0]
    apply lt_of_le_of_lt (power_le_power_right (cantor _).le)
    rw [← power_mul]
    exact k.isStrongPrelimit (mul_lt_of_lt k.aleph0_lt.le (mk_Iio_lt i hα) k.aleph0_lt)
  have cover : (univ : Set (ℕ → α)) ⊆ ⋃ i, W i := by
    intro v _
    let J := ULift.{u} ℕ
    have hj : #J < #α := by simpa [J] using k.aleph0_lt
    have thin := fewUnion k (fun j : J => Iio (v j.down) ∪ {v j.down}) hj (fun j =>
      fewPair k (mk_Iio_lt _ hα) (by rw [mk_singleton]; simpa using k.nat_lt 1))
    obtain ⟨i,_,hi⟩ := outsideSmall mk_univ thin
    have h (n : ℕ) : v n < i := by
      by_contra! hn
      apply hi
      refine mem_iUnion.mpr ⟨⟨n⟩,?_⟩
      exact hn.lt_or_eq.imp_right mem_singleton_iff.mpr
    exact mem_iUnion.mpr ⟨i,fun n => ⟨v n,h n⟩,rfl⟩
  apply le_antisymm
  · rw [← mk_univ]
    refine (mk_le_mk_of_subset cover).trans ((mk_iUnion_le W).trans ?_)
    exact (mul_le_mul_right (ciSup_le' fun i => (small i).le) _).trans_eq
      (mul_eq_self k.aleph0_lt.le)
  · exact mk_le_of_injective (f := fun x : α => fun _ : ℕ => x)
      (fun _ _ e => congrFun e 0)

-- A single countable list of pivots gives a full fibre for every natural
-- number on any one prescribed large B.
private lemma traceOn (f : α → α → Bool) (readPivot : (ℕ → α) → α → ℕ)
    (first : ∀ (v : ℕ → α) (x : α) (n : ℕ), f (v n) x = false →
      (∀ j < n, f (v j) x = true) → readPivot v x = n)
    (split : ∀ B : Set α, #B = #α → ∃ a ∈ B, ∀ b, #{x ∈ B | f a x = b} = #α)
    (B : Set α) (big : #B = #α) :
    ∃ v : ℕ → α, ∀ n, #{x ∈ B | readPivot v x = n} = #α := by
  classical
  let T := {A : Set α // #A = #α}
  choose a _ ha using (fun A : T => split A.val A.property)
  let shrink (A : T) : T := ⟨{x ∈ A.val | f (a A) x = true}, ha A true⟩
  let L : ℕ → T := Nat.rec (motive := fun _ => T) ⟨B,big⟩ (fun _ A => shrink A)
  let v (n : ℕ) := a (L n)
  have dec : Antitone (fun n => (L n).val) :=
    antitone_nat_of_succ_le (fun _ _ hx => hx.1)
  refine ⟨v, fun n => le_antisymm (mk_set_le _) ?_⟩
  apply le_trans (ha (L n) false).symm.le
  apply mk_le_mk_of_subset
  rintro x ⟨hx,hf⟩
  refine ⟨dec (Nat.zero_le n) hx, first v x n hf ?_⟩
  intro j hj
  exact (show x ∈ (L (j+1)).val from dec hj hx).2

private lemma fullFibre {β : Type u} (k : (#α).IsInaccessible)
    (hβ : #β < #α) (p : α → β) (B : Set α) (big : #B = #α) :
    ∃ b, #{x ∈ B | p x = b} = #α := by
  by_contra! h
  have thin := fewUnion k (fun b => {x ∈ B | p x = b}) hβ
    (fun b => lt_of_le_of_ne (mk_set_le _) (h b))
  obtain ⟨x,hx,out⟩ := outsideSmall big thin
  exact out (mem_iUnion.mpr ⟨p x,hx,rfl⟩)

private lemma distinctRepresentatives {β : Type*} (S : ℕ → Set β)
    (large : ∀ n, (S n).Infinite) :
    ∃ p : ℕ → β, Function.Injective p ∧ ∀ n, p n ∈ S n := by
  classical
  have avail (n : ℕ) (v : ∀ m : ℕ, m < n → β) :
      ∃ x ∈ S n, x ∉ range (fun m : Iio n => v m m.2) :=
    (large n).exists_notMem_finite (finite_range _)
  choose pick hp using avail
  let p : ℕ → β := wellFounded_lt.fix (C := fun _ : ℕ => β) pick
  have spec (n : ℕ) : p n ∈ S n ∧ p n ∉ p '' Iio n := by
    have e : p n = pick n (fun m _ => p m) := WellFounded.fix_eq _ _ _
    rw [e, image_eq_range]
    exact hp _ (fun m _ => p m)
  refine ⟨p,?_,fun n => (spec n).1⟩
  intro m n h
  exact le_antisymm (le_of_not_gt fun lt => (spec m).2 ⟨n,lt,h.symm⟩)
    (le_of_not_gt fun lt => (spec n).2 ⟨m,lt,h⟩)

private lemma simultaneousRows (k : (#α).IsInaccessible) (f : α → α → Bool)
    (split : ∀ B : Set α, #B = #α → ∃ a ∈ B, ∀ b, #{x ∈ B | f a x = b} = #α) :
    ∃ C : α → α → ℕ, ∀ B : ℕ → Set α, (∀ n, #(B n) = #α) →
      ∃ i, ∀ n, #{x ∈ B n | C i x = n} = #α := by
  classical
  let readPivot (v : ℕ → α) (x : α) :=
    if h : ∃ n, f (v n) x = false then Nat.find h else 0
  have first (v : ℕ → α) (x : α) (n : ℕ) (hf : f (v n) x = false)
      (prev : ∀ j < n, f (v j) x = true) : readPivot v x = n := by
    have hit : ∃ j, f (v j) x = false := ⟨n,hf⟩
    unfold readPivot
    rw [dif_pos hit]
    apply le_antisymm (Nat.find_min' hit hf)
    by_contra! h
    exact Bool.false_ne_true ((Nat.find_spec hit).symm.trans (prev _ h))
  let W := ULift.{u} (ℕ → ℕ)
  have w : #W < #α := by
    dsimp [W]
    simp only [mk_arrow, mk_nat, lift_aleph0, aleph0_power_aleph0, ← two_power_aleph0,
      lift_two_power]
    exact k.isStrongPrelimit k.aleph0_lt
  let V := ℕ → ℕ → α
  have v : #V = #α := by
    dsimp [V]
    rw [mk_arrow, countableWords k, ← mk_arrow, countableWords k]
  let P := V × (ℕ → W)
  have cardP : #P = #α := by
    have ww : #(ℕ → W) ≤ #α := by
      apply le_trans _ (countableWords k).le
      rw [mk_arrow, mk_arrow, lift_uzero, lift_uzero]
      exact power_le_power_right w.le
    apply le_antisymm
    · dsimp [P]
      rw [mk_prod, lift_id, lift_id, v]
      exact (mul_le_mul_right ww _).trans_eq (mul_eq_self k.aleph0_lt.le)
    · exact v.symm.le.trans (mk_le_of_injective (f := fun a : V =>
        (a,fun _ : ℕ => (⟨fun _ => 0⟩ : W))) (fun _ _ e => congrArg Prod.fst e))
  obtain ⟨e⟩ := Cardinal.eq.mp cardP.symm
  let evalP (a : V) (x : α) : W := ⟨fun n => readPivot (a n) x⟩
  let test (p : P) (x : α) := Function.invFun p.2 (evalP p.1 x)
  refine ⟨fun i => test (e i), ?_⟩
  intro B big
  choose a ha using fun n => traceOn f readPivot first split _ (big n)
  let S (n : ℕ) := {r : W | #{x ∈ B n | evalP a x = r} = #α}
  have rich (n : ℕ) : (S n).Infinite := by
    have wit (m : ℕ) : ∃ r ∈ S n, r.down n = m := by
      obtain ⟨r,hr⟩ := fullFibre k w (evalP a) _ (ha n m)
      obtain ⟨x,hx,_⟩ := outsideSmall hr (t := ∅) (by simpa using k.pos)
      refine ⟨r, ?_, ?_⟩
      · exact le_antisymm (mk_set_le _) (hr.symm.le.trans
          (mk_le_mk_of_subset (fun _ hy => ⟨hy.1.1, hy.2⟩)))
      · rw [← hx.2]
        exact hx.1.2
    choose r hr er using wit
    have inj : Function.Injective r := Function.LeftInverse.injective
      (g := fun r : W => r.down n) er
    exact (infinite_range_of_injective inj).mono (range_subset_iff.mpr hr)
  obtain ⟨p,hp,good⟩ := distinctRepresentatives S rich
  obtain ⟨i,hi⟩ := e.surjective (a,p)
  refine ⟨i, fun n => le_antisymm (mk_set_le _) ?_⟩
  have pn : #{x ∈ B n | evalP a x = p n} = #α := good n
  apply le_trans pn.symm.le
  apply mk_le_mk_of_subset
  rintro x ⟨hx,ex⟩
  refine ⟨hx,?_⟩
  change test (e i) x = n
  rw [hi]
  change Function.invFun p (evalP a x) = n
  rw [ex, Function.leftInverse_invFun hp n]

-- Countably many arbitrary large sets can be split into all countably
-- many colours simultaneously by one row, with full fibres throughout.
private lemma allLabels (C : α → α → ℕ)
    (realize : ∀ B : ℕ → Set α, (∀ n, #(B n) = #α) →
      ∃ i, ∀ n, #{x ∈ B n | C i x = n} = #α) :
    ∃ t : α → α → ℕ, ∀ B : ℕ → Set α, (∀ n, #(B n) = #α) →
      ∃ i, ∀ n m, #{x ∈ B n | t i x = m} = #α := by
  refine ⟨fun i x => (Nat.unpair (C i x)).2, ?_⟩
  intro B hB
  obtain ⟨i,hi⟩ := realize (fun n => B (Nat.unpair n).1) (fun _ => hB _)
  refine ⟨i, fun n m => le_antisymm (mk_set_le _) ?_⟩
  have e := hi (Nat.pair n m)
  rw [Nat.unpair_pair] at e
  apply le_trans e.symm.le
  apply mk_le_mk_of_subset
  rintro x ⟨hx,h⟩
  exact ⟨hx, by simp only [h,Nat.unpair_pair]⟩

-- If every finite partition into large cells has some splittable cell,
-- then there are countably many disjoint large cells. At each stage keep
-- a side admitting no finite partition into unsplittable cells.
private lemma manyCells (large : (α → Set α) → Prop)
    (mono : ∀ {R S}, large R → (∀ i, R i ⊆ S i) → large S)
    (top : large (fun _ => univ))
    (step : ∀ P : Set (α → Set α), P.Finite →
      (∀ R ∈ P, large R) → (∀ i x, ∃! R, R ∈ P ∧ x ∈ R i) →
      ∃ R ∈ P, ∃ S : α → Set α, large (fun i => R i ∩ S i) ∧ large (fun i => R i \ S i)) :
    ∃ c : α → α → ℕ, ∀ n, large (fun i => {x | c i x = n}) := by
  classical
  let cuts (R : α → Set α) := ∃ S : α → Set α,
    large (fun i => R i ∩ S i) ∧ large (fun i => R i \ S i)
  let closed (R : α → Set α) := ∃ P : Set (α → Set α), P.Finite ∧
    (∀ M ∈ P, large M ∧ ¬ cuts M) ∧ (∀ M ∈ P, ∀ i, M i ⊆ R i) ∧
    (∀ i, ∀ x ∈ R i, ∃! M, M ∈ P ∧ x ∈ M i)
  have start : ¬ closed (fun _ => univ) := by
    rintro ⟨P,fin,h,_,part⟩
    obtain ⟨R,hR,cut⟩ := step P fin (fun M hM => (h M hM).1)
      (fun i x => part i x (mem_univ x))
    exact (h R hR).2 cut
  have join (R S : α → Set α) (l : closed (fun i => R i ∩ S i))
      (r : closed (fun i => R i \ S i)) : closed R := by
    obtain ⟨P,pfin,hp,ps,partp⟩ := l
    obtain ⟨Q,qfin,hq,qs,partq⟩ := r
    refine ⟨P ∪ Q,pfin.union qfin,?_,?_,?_⟩
    · rintro M (m | m)
      · exact hp M m
      · exact hq M m
    · rintro M (m | m) i x hx
      · exact (ps M m i hx).1
      · exact (qs M m i hx).1
    intro i x hx
    by_cases e : x ∈ S i
    · obtain ⟨M,⟨m,hm⟩,u⟩ := partp i x ⟨hx,e⟩
      refine ⟨M,⟨Or.inl m,hm⟩,?_⟩
      rintro N ⟨n | n,hN⟩
      · exact u N ⟨n,hN⟩
      · exact False.elim ((qs N n i hN).2 e)
    · obtain ⟨M,⟨m,hm⟩,u⟩ := partq i x ⟨hx,e⟩
      refine ⟨M,⟨Or.inr m,hm⟩,?_⟩
      rintro N ⟨n | n,hN⟩
      · exact False.elim (e (ps N n i hN).2)
      · exact u N ⟨n,hN⟩
  let T := {R : α → Set α // large R ∧ ¬ closed R}
  have advance (r : T) : ∃ s : T, (∀ i, s.val i ⊆ r.val i) ∧
      large (fun i => r.val i \ s.val i) := by
    have cut : cuts r.val := by
      by_contra no
      refine r.property.2 ⟨{r.val},finite_singleton _,?_,?_,?_⟩
      · intro M hM
        rw [mem_singleton_iff.mp hM]
        exact ⟨r.property.1,no⟩
      · intro M hM i
        rw [mem_singleton_iff.mp hM]
      · intro i x hx
        exact ⟨_,⟨mem_singleton _,hx⟩,fun _ h => mem_singleton_iff.mp h.1⟩
    obtain ⟨S,hl,hr⟩ := cut
    by_cases cl : closed (fun i => r.val i ∩ S i)
    · have cr : ¬ closed (fun i => r.val i \ S i) := fun h => r.property.2 (join _ S cl h)
      refine ⟨⟨_,hr,cr⟩, fun _ _ hx => hx.1, ?_⟩
      exact mono hl (fun _ _ hx => ⟨hx.1,fun e => e.2 hx.2⟩)
    · refine ⟨⟨_,hl,cl⟩, fun _ _ hx => hx.1, ?_⟩
      exact mono hr (fun _ _ hx => ⟨hx.1,fun e => hx.2 e.2⟩)
  choose shrink hshrink hpiece using advance
  let q : ℕ → T := Nat.rec (motive := fun _ => T) ⟨_,top,start⟩ (fun _ r => shrink r)
  have dec (i : α) : Antitone (fun n => (q n).val i) :=
    antitone_nat_of_succ_le (fun n => hshrink (q n) i)
  let piece (n : ℕ) (i : α) := (q n).val i \ (q (n+1)).val i
  have unique (i x : α) {m n : ℕ} (hm : x ∈ piece m i) (hn : x ∈ piece n i) :
      m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim (hm.2 (dec i h hn.1))
    · exact h
    · exact False.elim (hn.2 (dec i h hm.1))
  let c (i x : α) := if h : ∃ n, x ∈ piece n i then h.choose else 0
  refine ⟨c, fun n => mono (hpiece (q n)) ?_⟩
  intro i x hx
  have e : ∃ m, x ∈ piece m i := ⟨n,hx⟩
  change c i x = n
  exact (dif_pos e).trans (unique i x e.choose_spec hx)

-- Orient by the initial well-order. Either direction suffices, since a
-- full fibre contains a point later than the row index.
private lemma mixedToPairs (k : (#α).IsInaccessible)
    (c : α → α → ℕ)
    (rich : ∀ n, ∀ A B : Set α, #A = #α → #B = #α →
      (∃ i ∈ A, #{x ∈ B | c i x = n} = #α) ∨ (∃ i ∈ B, #{x ∈ A | c i x = n} = #α)) :
    ∃ d : α → α → ℕ, (∀ x y, d x y = d y x) ∧
      ∀ A B : Set α, #A = #α → #B = #α → ∀ n, ∃ i ∈ A, ∃ x ∈ B, i ≠ x ∧ d i x = n := by
  classical
  obtain ⟨ord,wf,hα⟩ := exists_ord_eq_type_lt α
  let d (x y : α) := if x < y then c x y else c y x
  have sym (x y : α) : d x y = d y x := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [d,h,not_lt_of_ge h.le]
    · rfl
    · simp [d,h,not_lt_of_ge h.le]
  have later (B : Set α) (n : ℕ) (i : α) (e : #{x ∈ B | c i x = n} = #α) :
      ∃ x ∈ B, i ≠ x ∧ d i x = n := by
    have few : #↥({i} : Set α) < #α := by
      rw [mk_singleton]
      simpa using k.nat_lt 1
    obtain ⟨x,hx,out⟩ := outsideSmall e (fewPair k (mk_Iio_lt i hα) few)
    have ix : i < x := lt_of_le_of_ne (le_of_not_gt fun t => out (Or.inl t))
      (fun eq => out (Or.inr (mem_singleton_iff.mpr eq.symm)))
    exact ⟨x,hx.1,ix.ne,(if_pos ix).trans hx.2⟩
  refine ⟨d,sym,?_⟩
  intro A B ha hb n
  rcases rich n A B ha hb with ⟨i,hi,e⟩ | ⟨i,hi,e⟩
  · exact ⟨i,hi,later B n i e⟩
  · obtain ⟨x,hx,ne,h⟩ := later A n i e
    exact ⟨x,hx,i,hi,ne.symm,(sym x i).trans h⟩

-- Close a set under countable operations. The evaluation trees
-- themselves live in Type, even when the values do not.
private lemma littleHull {Y : Type u} (a : Y) (F : (ℕ → Y) → ℕ → Y) :
    ∃ S : Set Y, Small.{0} S ∧ a ∈ S ∧
      ∀ v : ℕ → Y, (∀ n, v n ∈ S) → ∀ n, F v n ∈ S := by
  classical
  let B : Option ℕ → Type := fun t => match t with
    | none => Empty
    | some _ => ℕ
  let op : (Σ t, B t → Y) → Y := fun p =>
    match p with
    | ⟨none,_⟩ => a
    | ⟨some n,v⟩ => F v n
  let ev : WType B → Y := WType.elim Y op
  refine ⟨range ev, inferInstance, ⟨WType.mk none Empty.elim, rfl⟩, ?_⟩
  intro v hv n
  choose w hw using hv
  exact ⟨WType.mk (some n) w, congrArg (fun z => F z n) (funext hw)⟩

private lemma smallIndex {Y : Type u} (s : Set Y) [Small.{0} s] :
    ∃ (X : Type) (a : X ↪ Y), range a = s := by
  let e := (equivShrink.{0} s).symm
  refine ⟨Shrink.{0} s, e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s)), ?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x).property
  · intro hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

private lemma hullThree {Y Z : Type u} (a : α) (b : Y) (c : Z)
    (F : (ℕ → α) → (ℕ → Y) → (ℕ → Z) → ℕ → α)
    (G : (ℕ → α) → (ℕ → Y) → (ℕ → Z) → ℕ → Y)
    (H : (ℕ → α) → (ℕ → Y) → (ℕ → Z) → ℕ → Z) :
    ∃ (X I : Type) (p : X ↪ α) (q : I ↪ Y) (D : Set Z),
      a ∈ range p ∧ b ∈ range q ∧ c ∈ D ∧
      ∀ (x : ℕ → α) (y : ℕ → Y) (z : ℕ → Z),
        (∀ i, x i ∈ range p) → (∀ i, y i ∈ range q) → (∀ i, z i ∈ D) →
        ∀ n, F x y z n ∈ range p ∧ G x y z n ∈ range q ∧ H x y z n ∈ D := by
  classical
  let op (v : ℕ → α × Y × Z) (n : ℕ) :=
    let x := fun i => (v (3*i)).1
    let y := fun i => (v (3*i+1)).2.1
    let z := fun i => (v (3*i+2)).2.2
    (F x y z n, G x y z n, H x y z n)
  obtain ⟨S,hs,ha,hc⟩ := littleHull (a,b,c) op
  let _ := hs
  obtain ⟨X,p,hp⟩ := smallIndex (Prod.fst '' S)
  obtain ⟨I,q,hq⟩ := smallIndex ((fun u => u.2.1) '' S)
  refine ⟨X,I,p,q,(fun u => u.2.2) '' S,?_⟩
  rw [hp,hq]
  refine ⟨⟨_,ha,rfl⟩,⟨_,ha,rfl⟩,⟨_,ha,rfl⟩,?_⟩
  intro x y z hx hy hz n
  choose Xs hxS ex using hx
  choose Ys hyS ey using hy
  choose Zs hzS ez using hz
  let v (i : ℕ) := if i%3 = 0 then Xs (i/3) else if i%3 = 1 then Ys (i/3) else Zs (i/3)
  have hv (i) : v i ∈ S := by
    unfold v
    split
    · exact hxS _
    · split
      · exact hyS _
      · exact hzS _
  have e1 : (fun i => (v (3*i)).1) = x := by
    funext i
    simpa [v] using ex i
  have e2 : (fun i => (v (3*i+1)).2.1) = y := by
    funext i
    have t : (3*i+1)/3 = i := by omega
    simp [v,t,ey]
  have e3 : (fun i => (v (3*i+2)).2.2) = z := by
    funext i
    have t : (3*i+2)/3 = i := by omega
    simp [v,t,ez]
  have h := hc v hv n
  change (F _ _ _ n, G _ _ _ n, H _ _ _ n) ∈ S at h
  rw [e1,e2,e3] at h
  exact ⟨⟨_,h,rfl⟩,⟨_,h,rfl⟩,⟨_,h,rfl⟩⟩

private lemma bigUnbounded [LinearOrder α] [WellFoundedLT α]
    (k : (#α).IsInaccessible) (e : (#α).ord = Ordinal.type (fun x y : α => x < y)) (A : Set α) :
    #A = #α ↔ ∀ x, ∃ y, x < y ∧ y ∈ A := by
  have few (x : α) : #↥(Iio x ∪ {x} : Set α) < #α :=
    fewPair k (mk_Iio_lt x e) (by rw [mk_singleton]; simpa using k.nat_lt 1)
  constructor
  · intro h x
    obtain ⟨y,hy,out⟩ := outsideSmall h (few x)
    exact ⟨y,lt_of_not_ge (fun le => out (le.lt_or_eq.imp_right mem_singleton_iff.mpr)),hy⟩
  intro co
  apply le_antisymm (mk_set_le _)
  by_contra! thin
  have sm := fewUnion k (fun i : A => Iio (i : α) ∪ {i.val}) thin fun i => few i
  obtain ⟨x,_,out⟩ := outsideSmall mk_univ sm
  obtain ⟨y,hy,h⟩ := co x
  exact out (mem_iUnion.mpr ⟨⟨y,h⟩,Or.inl hy⟩)

private lemma boundedChoice [LinearOrder α] [WellFoundedLT α]
    (k : (#α).IsInaccessible) (e : (#α).ord = Ordinal.type (fun x y : α => x < y))
    (f : α → α) (x : α) : ∃ w, ∀ i < x, f i < w := by
  have s : #(f '' Iio x) < #α := mk_image_le.trans_lt (mk_Iio_lt x e)
  have h := mt (bigUnbounded k e (f '' Iio x)).mpr s.ne
  push Not at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨w,hw,_⟩ := (bigUnbounded k e _).mp mk_univ y
  exact ⟨w, fun i hi => lt_of_le_of_lt (le_of_not_gt fun gt => hy _ gt ⟨i,hi,rfl⟩) hw⟩

private lemma codeInitial [LinearOrder α] [WellFoundedLT α]
    (k : (#α).IsInaccessible) (e : (#α).ord = Ordinal.type (fun x y : α => x < y)) :
    ∃ t : α → Set α, ∀ x, ∃ y, ∀ a : α → Set α, ∃ b < y,
      ∀ z < x, z ∈ t b ↔ z ∈ a z := by
  classical
  let pieces (x : α) := range (fun P : Set (Iio x) => (fun z : Iio x => (z : α)) '' P)
  have few (x) : #(pieces x) < #α := by
    refine mk_range_le.trans_lt ?_
    rw [mk_set]
    exact k.isStrongPrelimit (mk_Iio_lt x e)
  let all := ⋃ x, pieces x
  have h : #all ≤ #α :=
    (mk_iUnion_le pieces).trans ((mul_le_mul_right (ciSup_le' fun x => (few x).le) _).trans_eq
      (mul_eq_self k.aleph0_lt.le))
  obtain ⟨g⟩ := h
  have ne : Nonempty α := by
    obtain ⟨x,_,_⟩ := outsideSmall (α := α) mk_univ (t := ∅) (by simpa using k.pos)
    exact ⟨x⟩
  have : Nonempty all := by
    obtain ⟨x⟩ := ne
    exact ⟨_,mem_iUnion.mpr ⟨x,∅,rfl⟩⟩
  refine ⟨fun b => (Function.invFun g b).val, ?_⟩
  intro x
  let j (P : Set (Iio x)) : all :=
    ⟨(fun z : Iio x => (z : α)) '' P,mem_iUnion.mpr ⟨x,P,rfl⟩⟩
  have sm : #(range (g ∘ j)) < #α := by
    refine mk_range_le.trans_lt ?_
    rw [mk_set]
    exact k.isStrongPrelimit (mk_Iio_lt x e)
  have bad := mt (bigUnbounded k e _).mpr sm.ne
  push Not at bad
  obtain ⟨v,hv⟩ := bad
  obtain ⟨y,hy,_⟩ := (bigUnbounded k e _).mp mk_univ v
  refine ⟨y,fun a => ?_⟩
  let P := {z : Iio x | z.val ∈ a z.val}
  refine ⟨g (j P), lt_of_le_of_lt (le_of_not_gt fun gt => hv _ gt ⟨P,rfl⟩) hy, ?_⟩
  intro z hz
  dsimp only
  rw [Function.leftInverse_invFun g.injective]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · exact fun h => ⟨⟨z,hz⟩,h,rfl⟩

-- Retain the comparison of all full sets by taking a small family
-- of matrices closed under witnesses to each failed comparison.
set_option maxHeartbeats 6000000 in
private lemma descendCut (base : H1) (refinePart : H2) (k : (#α).IsInaccessible)
    (f : α → α → Bool)
    (split : ∀ B : Set α, #B = #α → ∃ a ∈ B, ∀ b, #{x ∈ B | f a x = b} = #α)
    (C : α → α → ℕ) (many : ∀ B : ℕ → Set α, (∀ n, #(B n) = #α) →
      ∃ j, ∀ n m, #{x ∈ B n | C j x = m} = #α) :
    let large := fun R : α → Set α => ∀ A B : Set α, #A = #α → #B = #α →
      (∃ i ∈ A, #{x ∈ B | x ∈ R i} = #α) ∨ (∃ i ∈ B, #{x ∈ A | x ∈ R i} = #α)
    ∀ P : Set (α → Set α), P.Finite → (∀ R ∈ P, large R) →
      (∀ i x, ∃! R, R ∈ P ∧ x ∈ R i) →
      ∃ R ∈ P, ∃ S : α → Set α, large (fun i => R i ∩ S i) ∧ large (fun i => R i \ S i) := by
  classical
  intro large P fin hP partition
  obtain ⟨ord, wf, hα⟩ := exists_ord_eq_type_lt α
  have nonempty : Nonempty α := mk_ne_zero_iff.mp k.ne_zero
  let o := Classical.arbitrary α
  let Mat := α → Set α
  let Rel := Mat → Mat → Prop
  let ids (x : α) : Mat := fun _ => {x}
  have inj : Function.Injective ids := by
    intro x y eq
    exact singleton_eq_singleton_iff.mp (congrFun eq o)
  let pt : Mat → α := Function.invFun ids
  have ptid : Function.LeftInverse pt ids := Function.leftInverse_invFun inj
  have inf : ℵ₀ ≤ #Mat := k.aleph0_lt.le.trans (mk_le_of_injective inj)
  have dup : #(Mat × Mat) = #Mat := by rw [mk_prod, lift_id, mul_eq_self inf]
  obtain ⟨pair⟩ := Cardinal.eq.mp dup
  let left (r : Mat) := (pair.symm r).1
  let right (r : Mat) := (pair.symm r).2
  obtain ⟨ordM, wfM, _⟩ := exists_ord_eq_type_lt Mat
  let diag (a : Mat) : Set α := {x | x ∈ a x}
  let box (s : Set α) : Mat := fun _ => s
  let fibre (r b : Mat) (i : α) := {x ∈ diag b | x ∈ r i}
  let hit (r a b : Mat) := ∃ i ∈ diag a, #(fibre r b i) = #α
  let bin : Mat := fun i => {x | f i x = true}
  obtain ⟨r₀,⟨hr₀,_⟩,_⟩ := partition o o
  obtain ⟨parts,hparts⟩ := fin.countable.exists_eq_range ⟨r₀,hr₀⟩
  obtain ⟨t,ht⟩ := codeInitial k hα
  -- Select Skolem witnesses in the large structure.
  have row (r a b : Mat) : ∃ i, hit r a b → i ∈ diag a ∧ #(fibre r b i) = #α := by
    by_cases h : hit r a b
    · obtain ⟨i,hi,e⟩ := h
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    · exact ⟨o,fun e => False.elim (h e)⟩
  choose pick hpick using row
  have fail (r : Mat) : ∃ a b : Mat, ¬ large r →
      #(diag a) = #α ∧ #(diag b) = #α ∧ ¬ hit r a b ∧ ¬ hit r b a := by
    by_cases h : large r
    · exact ⟨r,r,fun e => False.elim (e h)⟩
    · unfold large at h
      push Not at h
      obtain ⟨a,b,ha,hb,u,v⟩ := h
      exact ⟨box a,box b,fun _ => ⟨ha,hb, by rintro ⟨i,hx,e⟩; exact u i hx e,
        by rintro ⟨i,hx,e⟩; exact v i hx e⟩⟩
  choose failA failB failure using fail
  have bound (a : Mat) : ∃ w, #(diag a) ≠ #α → ∀ x ∈ diag a, x ≤ w := by
    by_cases h : #(diag a) = #α
    · exact ⟨o,fun e => False.elim (e h)⟩
    · rw [bigUnbounded k hα] at h
      push Not at h
      obtain ⟨w,hw⟩ := h
      exact ⟨w,fun _ x hx => le_of_not_gt fun z => hw x z hx⟩
  choose bd hbd using bound
  have above (a : Mat) (x : α) : ∃ y, #(diag a) = #α → x < y ∧ y ∈ diag a := by
    by_cases h : #(diag a) = #α
    · obtain ⟨y,hy⟩ := (bigUnbounded k hα _).mp h x
      exact ⟨y,fun _ => hy⟩
    · exact ⟨o,fun e => False.elim (h e)⟩
  choose up hup using above
  have realize (a : ℕ → Mat) : ∃ i, (∀ n, #(diag (a n)) = #α) →
      ∀ n m, #{x ∈ diag (a n) | C i x = m} = #α := by
    by_cases h : ∀ n, #(diag (a n)) = #α
    · obtain ⟨i,hi⟩ := many (fun n => diag (a n)) h
      exact ⟨i,fun _ => hi⟩
    · exact ⟨o,fun e => False.elim (h e)⟩
  choose probe hprobe using realize
  have select (r : Mat) (z : α) : ∃ x, (∃ y, y ∈ r z) → x ∈ r z := by
    by_cases h : ∃ y, y ∈ r z
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨o,fun e => False.elim (h e)⟩
  choose sel hsel using select
  choose cap hcap using fun r => boundedChoice k hα (sel r)
  choose hi code hcode using ht
  have compose (r s : Rel) (i j : Mat) : ∃ a, (∃ b, r i b ∧ s b j) → r i a ∧ s a j := by
    by_cases h : ∃ b, r i b ∧ s b j
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨i,fun e => False.elim (h e)⟩
  choose witness hwit using compose
  let emptyRel : Rel := fun _ _ => False
  -- The closure operations on points, matrix indices and relations.
  let opX (x : ℕ → α) (y : ℕ → Mat) (_z : ℕ → Rel) (_n l : ℕ) : α :=
    match l with
    | 0 => pt (y 0)
    | 1 => pick (y 0) (y 1) (y 2)
    | 2 => bd (y 0)
    | 3 => up (y 0) (x 0)
    | 4 => probe y
    | 5 => sel (y 0) (x 0)
    | 6 => cap (y 0) (x 0)
    | 7 => hi (x 0)
    | 8 => code (x 0) (y 0)
    | _ => o
  let opY (x : ℕ → α) (y : ℕ → Mat) (z : ℕ → Rel) (n l : ℕ) : Mat :=
    match l with
    | 0 => ids (x 0)
    | 1 => left (y 0)
    | 2 => right (y 0)
    | 3 => pair (y 0,y 1)
    | 4 => fun a b => z 0 (ids a) (ids b)
    | 5 => witness (z 0) (z 1) (y 0) (y 1)
    | 6 => failA (y 0)
    | 7 => failB (y 0)
    | 8 => box (fibre (y 0) (y 1) (x 0))
    | 9 => fun i => (y 0 i)ᶜ
    | 10 => fun i => y 0 i ∩ y 1 i
    | 11 => fun i => y 0 i \ y 1 i
    | 12 => parts n
    | 13 => t
    | 14 => fun i => {a | C i a = n}
    | _ => bin
  let opZ (_x : ℕ → α) (y : ℕ → Mat) (z : ℕ → Rel) (_n l : ℕ) : Rel :=
    match l with
    | 0 => fun i _ => i = y 0
    | 1 => fun i j => ids (pt i) = j
    | 2 => fun i j => pt i < pt j
    | 3 => fun i j => @LT.lt Mat ordM.toLT i j
    | 4 => fun i j => ¬ z 0 i j
    | 5 => fun i j => z 0 j i
    | 6 => fun i j => z 0 i j ∧ z 1 i j
    | 7 => fun i j => ∃ u, z 0 i u ∧ z 1 u j
    | 8 => fun i j => left i = j
    | 9 => fun i j => right i = j
    | 10 => fun i j => pt (right j) ∈ i (pt (left j))
    | 11 => fun i j => ∃ n, z n i j
    | _ => emptyRel
  obtain ⟨X,I,p,q,D,po,qb,de,close⟩ := hullThree o bin emptyRel
    (fun x y z n => opX x y z (Nat.unpair n).1 (Nat.unpair n).2)
    (fun x y z n => opY x y z (Nat.unpair n).1 (Nat.unpair n).2)
    (fun x y z n => opZ x y z (Nat.unpair n).1 (Nat.unpair n).2)
  obtain ⟨x₀,h₀⟩ := po
  obtain ⟨b₀,hb₀⟩ := qb
  have nx : Nonempty X := ⟨x₀⟩
  have ni : Nonempty I := ⟨b₀⟩
  let _ : LinearOrder X := LinearOrder.lift' p p.injective
  let _ : WellFoundedLT X := ⟨InvImage.wf p wellFounded_lt⟩
  let _ : LinearOrder I := LinearOrder.lift' q q.injective
  let _ : WellFoundedLT I := ⟨InvImage.wf q (@wellFounded_lt Mat ordM.toLT wfM)⟩
  let three (a b c : I) (i : ℕ) := q (if i = 0 then a else if i = 1 then b else c)
  let two (r s : Rel) (i : ℕ) := if i = 0 then r else s
  have cl (x : X) (a b c : I) (r s : Rel) (hr : r ∈ D) (hs : s ∈ D) (n l : ℕ) :
      opX (fun _ => p x) (three a b c) (two r s) n l ∈ range p ∧
      opY (fun _ => p x) (three a b c) (two r s) n l ∈ range q ∧
      opZ (fun _ => p x) (three a b c) (two r s) n l ∈ D := by
    have h := close (fun _ => p x) (three a b c) (two r s)
      (fun _ => mem_range_self x) (fun _ => mem_range_self _) (fun i => by
        unfold two
        split
        · exact hr
        · exact hs) (Nat.pair n l)
    rw [Nat.unpair_pair] at h
    exact h
  have cl₀ (x : X) (a b c : I) (l : ℕ) := cl x a b c emptyRel emptyRel de de 0 l

  let M (i : I) (x y : X) := p y ∈ q i (p x)
  let ub (A : X → Prop) := ∀ x, ∃ y, x < y ∧ A y
  let Z (a : I) (x : X) := M a x x
  let hits (R : X → X → Prop) (a b : I) := ∃ i, Z a i ∧ ub (fun x => Z b x ∧ R i x)
  let rich (R : X → X → Prop) := ∀ a b, ub (Z a) → ub (Z b) → hits R a b ∨ hits R b a
  have full (a : I) : ub (Z a) ↔ #(diag (q a)) = #α := by
    constructor
    · intro h
      by_contra ne
      have m : bd (q a) ∈ range p := (cl₀ x₀ a a a 2).1
      obtain ⟨w,hw⟩ := m
      obtain ⟨y,hy,e⟩ := h w
      have wrong := hbd (q a) ne (p y) e
      rw [← hw] at wrong
      exact wrong.not_gt hy
    · intro h x
      have m : up (q a) (p x) ∈ range p := (cl₀ x a a a 3).1
      obtain ⟨y,hy⟩ := m
      have ok := hup (q a) (p x) h
      rw [← hy] at ok
      exact ⟨y,ok⟩
  have reflectHit (r a b : I) : hits (M r) a b ↔ hit (q r) (q a) (q b) := by
    have eq (i : X) : ub (fun x => Z b x ∧ M r i x) ↔ #(fibre (q r) (q b) (p i)) = #α := by
      have m : box (fibre (q r) (q b) (p i)) ∈ range q := (cl₀ i r b b 8).2.1
      obtain ⟨d,hd⟩ := m
      have h := full d
      unfold Z M at h
      rw [hd] at h
      exact h
    constructor
    · rintro ⟨i,hi,hi'⟩
      exact ⟨p i,hi,(eq i).mp hi'⟩
    · intro h
      have m : pick (q r) (q a) (q b) ∈ range p := (cl₀ x₀ r a b 1).1
      obtain ⟨i,hi⟩ := m
      have ok := hpick (q r) (q a) (q b) h
      rw [← hi] at ok
      exact ⟨i,ok.1,(eq i).mpr ok.2⟩
  have transfer (r : I) : rich (M r) ↔ large (q r) := by
    constructor
    · intro h
      by_contra ne
      have ma : failA (q r) ∈ range q := (cl₀ x₀ r r r 6).2.1
      have mb : failB (q r) ∈ range q := (cl₀ x₀ r r r 7).2.1
      obtain ⟨a,ha⟩ := ma
      obtain ⟨b,hb⟩ := mb
      have bad := failure (q r) ne
      rw [← ha,← hb] at bad
      rcases h a b ((full a).mpr bad.1) ((full b).mpr bad.2.1) with u | v
      · exact bad.2.2.1 ((reflectHit r a b).mp u)
      · exact bad.2.2.2 ((reflectHit r b a).mp v)
    · intro h a b ha hb
      exact (h _ _ ((full a).mp ha) ((full b).mp hb)).imp
        (reflectHit r a b).mpr (reflectHit r b a).mpr
  have trace (R : Mat) (h : R ∈ range q) :
      rich (fun x y => p y ∈ R (p x)) ↔ large R := by
    obtain ⟨r,rfl⟩ := h
    exact transfer r

  -- The index structure carries Boolean operations, projections and
  -- composition, so its codes include restrictions of definable tests.
  let e (x : X) := Function.invFun q (ids (p x))
  let v (i : I) := Function.invFun p (pt (q i))
  have qe (x) : q (e x) = ids (p x) := Function.invFun_eq (cl₀ x b₀ b₀ b₀ 0).2.1
  have pv (i) : p (v i) = pt (q i) := Function.invFun_eq (cl₀ x₀ i i i 0).1
  have ve (x) : v (e x) = x := p.injective (by rw [pv,qe,ptid (p x)] )
  let restr (r : Rel) (i j : I) := r (q i) (q j)
  let T := restr '' D
  have point (i : I) : (fun a _ => a = i) ∈ T := by
    refine ⟨fun a _ => a = q i, (cl₀ x₀ i i i 0).2.2, ?_⟩
    funext a b
    exact propext q.injective.eq_iff
  have graph : (fun i j => e (v i) = j) ∈ T := by
    refine ⟨fun i j => ids (pt i) = j, (cl₀ x₀ b₀ b₀ b₀ 1).2.2, ?_⟩
    funext i j
    change (ids (pt (q i)) = q j) = _
    exact propext (by rw [← pv,← qe]; exact q.injective.eq_iff)
  have cmp : (fun i j => v i < v j) ∈ T := by
    refine ⟨fun i j => pt i < pt j,(cl₀ x₀ b₀ b₀ b₀ 2).2.2,?_⟩
    funext i j
    change (pt (q i) < pt (q j)) = (p (v i) < p (v j))
    rw [pv,pv]
  have ordI : (fun i j => i < j) ∈ T :=
    ⟨fun i j => @LT.lt Mat ordM.toLT i j,(cl₀ x₀ b₀ b₀ b₀ 3).2.2,rfl⟩
  have alg : ∀ R ∈ T, ∀ S ∈ T, (fun i j => ¬ R i j) ∈ T ∧ (fun i j => R j i) ∈ T ∧
      (fun i j => R i j ∧ S i j) ∈ T ∧ (fun i j => ∃ k, R i k ∧ S k j) ∈ T := by
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    have h := cl x₀ b₀ b₀ b₀ r s hr hs 0
    refine ⟨⟨fun i j => ¬r i j,(h 4).2.2,rfl⟩, ⟨fun i j => r j i,(h 5).2.2,rfl⟩,
      ⟨fun i j => r i j ∧ s i j,(h 6).2.2,rfl⟩, ⟨fun i j => ∃ a, r i a ∧ s a j,(h 7).2.2,?_⟩⟩
    funext i j
    apply propext
    constructor
    · intro h'
      have m : witness r s (q i) (q j) ∈ range q := (cl x₀ i j j r s hr hs 0 5).2.1
      obtain ⟨a,ha⟩ := m
      have h'' := hwit r s (q i) (q j) h'
      rw [← ha] at h''
      exact ⟨a,h''⟩
    · rintro ⟨a,ha⟩
      exact ⟨q a,ha⟩

  let L (i : I) := Function.invFun q (left (q i))
  let U (i : I) := Function.invFun q (right (q i))
  have qL (i) : q (L i) = left (q i) := Function.invFun_eq (cl₀ x₀ i i i 1).2.1
  have qU (i) : q (U i) = right (q i) := Function.invFun_eq (cl₀ x₀ i i i 2).2.1
  have onto (i j) : ∃ a, L a = i ∧ U a = j := by
    have m : pair (q i,q j) ∈ range q := (cl₀ x₀ i j j 3).2.1
    obtain ⟨a,ha⟩ := m
    refine ⟨a,q.injective ?_,q.injective ?_⟩
    · rw [qL,ha]
      simp [left]
    · rw [qU,ha]
      simp [right]
  have leftGraph : (fun i j => L i = j) ∈ T := by
    refine ⟨fun i j => left i = j,(cl₀ x₀ b₀ b₀ b₀ 8).2.2,?_⟩
    funext i j
    exact propext (by dsimp only [restr]; rw [← qL]; exact q.injective.eq_iff)
  have rightGraph : (fun i j => U i = j) ∈ T := by
    refine ⟨fun i j => right i = j,(cl₀ x₀ b₀ b₀ b₀ 9).2.2,?_⟩
    funext i j
    exact propext (by dsimp only [restr]; rw [← qU]; exact q.injective.eq_iff)
  have evaluation : (fun i j => M i (v (L j)) (v (U j))) ∈ T := by
    refine ⟨fun i j => pt (right j) ∈ i (pt (left j)),(cl₀ x₀ b₀ b₀ b₀ 10).2.2,?_⟩
    funext i j
    unfold M
    rw [pv,pv,qU,qL]
  have restrict : ∀ R ∈ T, ∃ b, ∀ x y, M b x y ↔ R (e x) (e y) := by
    rintro _ ⟨r,hr,rfl⟩
    have m : (fun a b => r (ids a) (ids b)) ∈ range q :=
      (cl x₀ b₀ b₀ b₀ r r hr hr 0 4).2.1
    obtain ⟨b,hb⟩ := m
    refine ⟨b,fun x y => ?_⟩
    unfold M restr
    rw [qe,qe,hb]
    rfl
  have unions (g : ℕ → I → I → Prop) (hg : ∀ n, g n ∈ T) :
      (fun i j => ∃ n, g n i j) ∈ T := by
    choose r hr er using hg
    have m : (fun i j => ∃ n, r n i j) ∈ D := by
      have h := (close (fun _ => p x₀) (fun _ => q b₀) r (fun _ => mem_range_self _)
        (fun _ => mem_range_self _) hr (Nat.pair 0 11)).2.2
      rw [Nat.unpair_pair] at h
      exact h
    exact ⟨_,m,by rw [← funext er]⟩

  have reg (a : I) (x : X) (h : ∀ z < x, ∃ y, M a z y) :
      ∃ w, ∀ z < x, ∃ y < w, M a z y := by
    have mc : cap (q a) (p x) ∈ range p := (cl₀ x a a a 6).1
    obtain ⟨w,hw⟩ := mc
    refine ⟨w,?_⟩
    intro z hz
    obtain ⟨u,hu⟩ := h z hz
    have ms : sel (q a) (p z) ∈ range p := (cl₀ z a a a 5).1
    obtain ⟨y,hy⟩ := ms
    have lt := hcap (q a) (p x) (p z) hz
    have mem := hsel (q a) (p z) ⟨p u,hu⟩
    rw [← hy,← hw] at lt
    rw [← hy] at mem
    exact ⟨y,lt,mem⟩
  have codes : ∃ s, ∀ x, ∃ y, ∀ a, ∃ b < y, ∀ z < x, M s b z ↔ M a z z := by
    have mt : t ∈ range q := (cl₀ x₀ b₀ b₀ b₀ 13).2.1
    obtain ⟨s,hs⟩ := mt
    refine ⟨s,fun x => ?_⟩
    have my : hi (p x) ∈ range p := (cl₀ x b₀ b₀ b₀ 7).1
    obtain ⟨y,hy⟩ := my
    refine ⟨y,fun a => ?_⟩
    have mb : code (p x) (q a) ∈ range p := (cl₀ x a a a 8).1
    obtain ⟨b,hb⟩ := mb
    have ok := hcode (p x) (q a)
    rw [← hy,← hb,← hs] at ok
    exact ⟨b,ok.1,fun z hz => ok.2 (p z) hz⟩
  let c (x y : X) := C (p x) (p y)
  have clr (n) : ∃ j, ∀ x y, M j x y ↔ c x y = n := by
    have mc : (fun i => {x | C i x = n}) ∈ range q :=
      (cl x₀ b₀ b₀ b₀ emptyRel emptyRel de de n 14).2.1
    obtain ⟨j,hj⟩ := mc
    refine ⟨j,fun x y => ?_⟩
    unfold M
    rw [hj]
    rfl
  have tall (d : ℕ → I) (hd : ∀ n, ub (Z (d n))) :
      ∃ i, ∀ n m, ub (fun y => Z (d n) y ∧ c i y = m) := by
    let a := fun n => q (d n)
    have big := hprobe a (fun n => (full _).mp (hd n))
    have m : probe a ∈ range p := by
      have h := (close (fun _ => p x₀) a (fun _ => emptyRel) (fun _ => mem_range_self _)
        (fun _ => mem_range_self _) (fun _ => de) (Nat.pair 0 4)).1
      rw [Nat.unpair_pair] at h
      exact h
    obtain ⟨i,hi'⟩ := m
    rw [← hi'] at big
    refine ⟨i,fun n j => ?_⟩
    have mc : (fun row => {x | C row x = j}) ∈ range q :=
      (cl x₀ b₀ b₀ b₀ emptyRel emptyRel de de j 14).2.1
    obtain ⟨r,hr⟩ := mc
    have mf : box (fibre (q r) (q (d n)) (p i)) ∈ range q := (cl₀ i r (d n) r 8).2.1
    obtain ⟨u,hu⟩ := mf
    have ok := full u
    unfold Z M at ok
    rw [hu,hr] at ok
    exact ok.mpr (big n j)
  have bbase := base X I e v M T ve point graph cmp ordI alg
    ⟨L,U,onto,leftGraph,rightGraph,evaluation⟩ restrict unions reg codes ⟨c,clr,tall⟩
  have bstep := refinePart X I e v M T ve point graph cmp ordI alg
    ⟨L,U,onto,leftGraph,rightGraph,evaluation⟩ restrict unions reg codes ⟨c,clr,tall⟩

  have available (R : Mat) (h : R ∈ P) : R ∈ range q := by
    rw [hparts] at h
    obtain ⟨n,rfl⟩ := h
    exact (cl x₀ b₀ b₀ b₀ emptyRel emptyRel de de n 12).2.1
  let Q := q ⁻¹' P
  have part (x y : X) : ∃! i, i ∈ Q ∧ M i x y := by
    obtain ⟨r,⟨hr,h⟩,u⟩ := partition (p x) (p y)
    obtain ⟨i,rfl⟩ := available r hr
    exact ⟨i,⟨hr,h⟩,fun j hj => q.injective (u (q j) hj)⟩
  by_cases multi : Q.Nontrivial
  · have good (i : I) (hi : i ∈ Q) : rich (M i) := (transfer i).mpr (hP _ hi)
    have fq : Q.Finite := fin.preimage q.injective.injOn
    obtain ⟨i,hi',s,l,r⟩ := bstep Q fq multi good part
    have le : (fun a => q i a ∩ q s a) ∈ range q := (cl₀ x₀ i s s 10).2.1
    have ri : (fun a => q i a \ q s a) ∈ range q := (cl₀ x₀ i s s 11).2.1
    exact ⟨q i,hi',q s,(trace _ le).mp l,(trace _ ri).mp r⟩
  · have initial (a : I) (ha : ub (Z a)) :
        hits (M b₀) a a ∧ hits (fun x y => ¬ M b₀ x y) a a := by
      obtain ⟨i,hi',hf⟩ := split _ ((full a).mp ha)
      have mc : (fun i => (q b₀ i)ᶜ) ∈ range q := (cl₀ x₀ b₀ b₀ b₀ 9).2.1
      obtain ⟨b,hb⟩ := mc
      have t1 : hit (q b₀) (q a) (q a) := by
        rw [hb₀]
        exact ⟨i,hi',hf true⟩
      have t2 : hit (q b) (q a) (q a) := by
        rw [hb,hb₀]
        refine ⟨i,hi',le_antisymm (mk_set_le _) ((hf false).symm.le.trans ?_)⟩
        apply mk_le_mk_of_subset
        intro y hy
        exact ⟨hy.1, fun h => Bool.false_ne_true (hy.2.symm.trans h)⟩
      refine ⟨(reflectHit b₀ a a).mpr t1,?_⟩
      have h := (reflectHit b a a).mpr t2
      unfold M at h
      rw [hb] at h
      exact h
    obtain ⟨s,l,r⟩ := bbase ⟨b₀,initial⟩
    have mc : (fun i => (q s i)ᶜ) ∈ range q := (cl₀ x₀ s s s 9).2.1
    obtain ⟨i,hi'⟩ := available r₀ hr₀
    have fullR : r₀ = fun _ => Set.univ := by
      funext a
      apply eq_univ_of_forall
      intro x
      obtain ⟨R,⟨hr,hx⟩,_⟩ := partition a x
      obtain ⟨j,hj⟩ := available R hr
      have ei : i ∈ Q := show q i ∈ P by rwa [hi']
      have ej : j ∈ Q := show q j ∈ P by rwa [hj]
      have eq : i = j := Classical.byContradiction fun ne => multi ⟨i,ei,j,ej,ne⟩
      rw [← hi',eq,hj]
      exact hx
    refine ⟨r₀,hr₀,q s,?_,?_⟩
    · simpa only [fullR,univ_inter] using (transfer s).mp l
    · simpa only [fullR,compl_eq_univ_sdiff] using (trace _ mc).mp r

private lemma fromBinary (base : H1) (refinePart : H2)
    (k : (#α).IsInaccessible) (f : α → α → Bool)
    (sym : ∀ x y, f x y = f y x)
    (bad : ¬ ∃ A : Set α, #A = #α ∧ ∃ b, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → f x y = b) :
    ∃ d : α → α → ℕ, (∀ x y, d x y = d y x) ∧
      ∀ A B : Set α, #A = #α → #B = #α → ∀ n, ∃ i ∈ A, ∃ x ∈ B, i ≠ x ∧ d i x = n := by
  classical
  obtain ⟨C,hC⟩ := simultaneousRows k f (internalSplit k f sym bad)
  obtain ⟨t,ht⟩ := allLabels C hC
  have step := descendCut base refinePart k f (internalSplit k f sym bad) t ht
  let large := fun R : α → Set α => ∀ A B : Set α, #A = #α → #B = #α →
      (∃ i ∈ A, #{x ∈ B | x ∈ R i} = #α) ∨ (∃ i ∈ B, #{x ∈ A | x ∈ R i} = #α)
  have grow {R S : α → Set α} (sub : ∀ i, R i ⊆ S i) {B : Set α} {i : α}
      (h : #{x ∈ B | x ∈ R i} = #α) : #{x ∈ B | x ∈ S i} = #α :=
    le_antisymm (mk_set_le _) (h.symm.le.trans
      (mk_le_mk_of_subset fun _ hx => ⟨hx.1,sub i hx.2⟩))
  have mono : ∀ {R S}, large R → (∀ i, R i ⊆ S i) → large S := by
    intro R S hr sub A B ha hb
    rcases hr A B ha hb with ⟨i,hi,e⟩ | ⟨i,hi,e⟩
    · exact Or.inl ⟨i,hi,grow sub e⟩
    · exact Or.inr ⟨i,hi,grow sub e⟩
  have top : large (fun _ => Set.univ) := by
    intro A B ha hb
    obtain ⟨i,hi,_⟩ := outsideSmall ha (t := ∅) (by simpa using k.pos)
    exact Or.inl ⟨i,hi,by simpa using hb⟩
  obtain ⟨c,hc⟩ := manyCells large mono top step
  exact mixedToPairs k c hc

theorem main : H1 → H2 → type_of% @OMA.S_mo_273242.main := by
  intro base refinePart α k
  suffices h : (OMA.S_mo_273242.FiniteRectangle α ∨ OMA.S_mo_273242.OmitsColour α) →
      OMA.S_mo_273242.HasHomogeneous α from
    ⟨fun r => h (Or.inl r), fun s => h (Or.inr s)⟩
  intro hyp f sym
  by_contra bad
  obtain ⟨d,hd,onto⟩ := fromBinary base refinePart k f sym bad
  rcases hyp with rect | missing
  · obtain ⟨A,B,ha,hb,small⟩ := rect d
    apply Set.infinite_univ (α := ℕ)
    apply small.subset
    intro n _
    obtain ⟨i,hi,x,hx,_,e⟩ := onto A B ha hb n
    exact ⟨i,hi,x,hx,e⟩
  · obtain ⟨A,ha,n,miss⟩ := missing d hd
    obtain ⟨i,hi,x,hx,ne,e⟩ := onto A A ha ha n
    exact miss i hi x hx ne e

end OMA.R_mo_273242_R1
