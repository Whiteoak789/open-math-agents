import OMAStatements.S_mo_151192_c2

namespace OMA.S_mo_151192_c2
open Finset

variable {k N s : ℕ} {p q : Profile k}

/- 一个向量可以由单叶树和二元合并得到。先证明递推保留所有极小向量。 -/
inductive Built (k : ℕ) : Profile k → Prop
  | leaf : Built k (tip k)
  | node {a b} : Built k a → Built k b → Built k (fork a b)

lemma at_fin (p : Profile k) (i : Fin (k+1)) : countAt p i = p.1 i := dif_pos i.is_le

lemma at_tip {i : ℕ} (hi : i ≤ k) : countAt (tip k) i = 1 := dif_pos hi

lemma at_zero (p q : Profile k) : countAt (fork p q) 0 = 0 := dif_pos k.zero_le

lemma at_next {i : ℕ} (hi : i+1 ≤ k) (p q : Profile k) :
    countAt (fork p q) (i+1) = countAt p i + countAt q i := dif_pos hi

lemma increasing (hp : Built k p) (i : ℕ) (h : i < k) : countAt p i ≤ countAt p (i+1) := by
  induction hp generalizing i with
  | leaf => rw [at_tip h.le, at_tip h]
  | node _ _ L R =>
    cases i
    · simp [at_zero]
    · rw [at_next h.le, at_next h]
      exact add_le_add (L _ (by omega)) (R _ (by omega))

lemma bounds (hp : Built k p) : (∀ i ≤ k, countAt p i ≤ 2^i) ∧ p.2 ≤ 2^(k+1) := by
  induction hp with
  | leaf => exact ⟨fun i hi => (at_tip hi).trans_le Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  | node _ _ L R =>
    have := L.1 k le_rfl
    have := R.1 k le_rfl
    refine ⟨?_, max_le (max_le L.2 R.2) (by rw [pow_succ]; omega)⟩
    rintro (_|i) hi
    · simp [at_zero]
    · have := L.1 i (by omega)
      have := R.1 i (by omega)
      rw [at_next hi, pow_succ]
      omega

def Sound (S : Finset (Profile k)) := ∀ p ∈ S, Built k p

lemma saturated (n : ℕ) (S : Finset (Profile k)) (h : Sound S)
    (hn : (2^(k+1)+1)^(k+2) < n + S.card) :
    S ⊆ closure n S ∧ Sound (closure n S) ∧ expand (closure n S) = closure n S := by
  induction n generalizing S with
  | zero =>
    have : S ⊆ Iic (fun _ => 2^(k+1)) ×ˢ Iic (2^(k+1)) := fun p hp => by
      obtain ⟨f,g⟩ := bounds (h p hp)
      exact mem_product.2 ⟨mem_Iic.2 fun i => (at_fin p i ▸ f i i.is_le).trans
        (Nat.pow_le_pow_right two_pos (by omega)), mem_Iic.2 g⟩
    have := card_le_card this
    simp [Pi.card_Iic, ← pow_succ, add_assoc] at this
    omega
  | succ n ih =>
    simp only [closure]
    split_ifs with he
    · exact ⟨subset_rfl, h, he⟩
    have sub : S ⊆ expand S := subset_union_left
    have := card_lt_card (sub.ssubset_of_ne (Ne.symm he))
    obtain ⟨a,b⟩ := ih (expand S) (forall_mem_union.2 ⟨h, forall_mem_image.2 fun z hz => by
      obtain ⟨x,y⟩ := mem_product.1 hz
      exact .node (h _ (mem_filter.1 x).1) (h _ (mem_filter.1 y).1)⟩) (by omega)
    exact ⟨sub.trans a, b⟩

lemma stable (k : ℕ) : {tip k} ⊆ profiles k ∧ Sound (profiles k) ∧ expand (profiles k) = profiles k :=
  saturated _ _ (by simp [Sound, Built.leaf]) (by simp)

lemma smaller {S : Finset (Profile k)} (hp : p ∈ S) : ∃ r ∈ frontier S, r ≤ p := by
  obtain ⟨r, hr, h, m⟩ := S.exists_le_minimal hp
  exact ⟨r, mem_filter.2 ⟨h, fun q hq e => have f : q ≤ r := ⟨e.2,e.1⟩; le_antisymm f (m hq f)⟩, hr⟩

lemma at_mono (h : p ≤ q) (i : ℕ) : countAt p i ≤ countAt q i := by
  unfold countAt; split
  exacts [h.1 _, le_rfl]

lemma fork_mono {p' q' : Profile k} (h : p ≤ p') (g : q ≤ q') : fork p q ≤ fork p' q' := by
  refine ⟨fun i => ?_, max_le_max (max_le_max h.2 g.2) (add_le_add (at_mono h k) (at_mono g k))⟩
  simp only [fork]
  split
  exacts [le_rfl, add_le_add (at_mono h _) (at_mono g _)]

lemma represented (hp : Built k p) : ∃ r ∈ profiles k, r ≤ p := by
  induction hp with
  | leaf => exact ⟨_, (stable k).1 (mem_singleton_self _), le_rfl⟩
  | node _ _ L R =>
    obtain ⟨_, ha, h⟩ := L
    obtain ⟨_, hb, g⟩ := R
    obtain ⟨a, ha', h'⟩ := smaller ha
    obtain ⟨b, hb', g'⟩ := smaller hb
    refine ⟨fork a b, ?_, fork_mono (h'.trans h) (g'.trans g)⟩
    rw [← (stable k).2.2]
    exact mem_union_right _ (mem_image.2 ⟨(a,b), mk_mem_product ha' hb', rfl⟩)

lemma cost_le (hp : Built k p) (hz : p.1 = 0) : ∃ d ∈ costs k, d ≤ p.2 := by
  obtain ⟨r, hr, h⟩ := represented hp
  exact ⟨r.2, mem_image_of_mem _ (mem_filter.2 ⟨hr, le_bot_iff.1 (h.1.trans_eq hz)⟩), h.2⟩

/- 在逐层扩大的候选集合中，同时为左右两棵子树预留互不相交的名额。 -/
lemma extend_two {D L R : Finset (Fin N)} {m n : ℕ}
    (hL : L ⊆ D) (hR : R ⊆ D) (hd : Disjoint L R)
    (hm : L.card ≤ m) (hn : R.card ≤ n) (hc : m+n ≤ D.card) :
    ∃ U V, L ⊆ U ∧ R ⊆ V ∧ U ⊆ D ∧ V ⊆ D ∧ Disjoint U V ∧ U.card = m ∧ V.card = n := by
  obtain ⟨U,l,u,cu⟩ := exists_subsuperset_card_eq (subset_sdiff.2 ⟨hL,hd⟩) hm
    (by have := le_card_sdiff R D; omega)
  rw [subset_sdiff] at u
  obtain ⟨V,r,v,cv⟩ := exists_subsuperset_card_eq (subset_sdiff.2 ⟨hR,u.2.symm⟩) hn
    (by have := le_card_sdiff U D; omega)
  rw [subset_sdiff] at v
  exact ⟨U,V,l,r,u.1,v.1,v.2.symm,cu,cv⟩

lemma reserve (hp : Built k p) (hq : Built k q) (F : ℕ → Finset (Fin N))
    (hF : Monotone F) (cap : ∀ i ≤ k, countAt p i + countAt q i ≤ (F i).card)
    (n : ℕ) (hn : n ≤ k+1) :
    ∃ U V, Disjoint U V ∧ (∀ i < n, countAt p i ≤ (U ∩ F i).card ∧ countAt q i ≤ (V ∩ F i).card) ∧
      (n ≤ k → U ⊆ F n ∧ V ⊆ F n ∧ U.card ≤ countAt p n ∧ V.card ≤ countAt q n) := by
  induction n with
  | zero => exact ⟨∅,∅,by simp⟩
  | succ n ih =>
    have hn : n ≤ k := by omega
    obtain ⟨L,R,d,h,g⟩ := ih (by omega)
    obtain ⟨hl,hr,cl,cr⟩ := g hn
    obtain ⟨U,V,l,r,u,v,du,cu,cv⟩ := extend_two hl hr d cl cr (cap n hn)
    refine ⟨U,V,du,fun i hi => ?_,fun t => ⟨u.trans (hF n.le_succ), v.trans (hF n.le_succ),
      cu.le.trans (increasing hp n t), cv.le.trans (increasing hq n t)⟩⟩
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with t | rfl
    · exact ⟨(h i t).1.trans (card_le_card (inter_subset_inter_right l)),
        (h i t).2.trans (card_le_card (inter_subset_inter_right r))⟩
    · simp [inter_eq_left.2, u, v, cu, cv]

variable {S : Finset (Fin N)} {a : State N}

def window (t : ℕ) (S : Finset (Fin N)) (a : State N) (i : ℕ) :=
  S.filter fun x => t ≤ a x + i

def Fits (S : Finset (Fin N)) (a : State N) (p : Profile k) :=
  p.2 ≤ S.card ∧ ∀ i ≤ k, countAt p i ≤ (window (k+1) S a i).card

lemma split_cap (h : Fits S a (fork p q)) (i : ℕ) (hi : i ≤ k) :
    countAt p i + countAt q i ≤ (window k S a i).card := by
  rcases hi.eq_or_lt with rfl | lt
  · rw [window, filter_true_of_mem (by intros; omega)]
    exact (le_max_right _ _).trans h.1
  · simpa [at_next lt, window, ← Nat.add_assoc] using h.2 (i+1) lt

lemma branch_fits {U : Finset (Fin N)} {Q : Query N} {b : Bool}
    (hc : p.2 ≤ S.card) (r : ∀ i ≤ k, countAt p i ≤ (U ∩ window k S a i).card)
    (wrong : ∀ x ∈ U, Q x ≠ b) : Fits S (move k a Q b) p := by
  refine ⟨hc, fun i hi => (r i hi).trans (card_le_card fun x hx => ?_)⟩
  obtain ⟨u,w⟩ := mem_inter.1 hx
  obtain ⟨v,w⟩ := mem_filter.1 w
  refine mem_filter.2 ⟨v, ?_⟩
  simp only [move, if_neg (wrong x u)]
  split <;> omega

lemma make_query (hp : Built k p) (hq : Built k q) (h : Fits S a (fork p q)) :
    ∃ Q, Fits S (move k a Q false) p ∧ Fits S (move k a Q true) q := by
  obtain ⟨U,V,d,u,-⟩ := reserve hp hq (window k S a)
    (fun i j h => monotone_filter_right _ fun x _ _ => by omega) (split_cap h) (k+1) le_rfl
  have hc := max_le_iff.1 (max_le_iff.1 h.1).1
  exact ⟨(· ∈ U), branch_fits hc.1 (fun i hi => (u i (by omega)).1) (by simp),
    branch_fits hc.2 (fun i hi => (u i (by omega)).2) fun x hx => by simp [disjoint_right.1 d hx]⟩

lemma live_move (a : State N) (Q : Query N) (b : Bool) : live k (move k a Q b) ⊆ live k a :=
  monotone_filter_right _ fun x _ h => by simp only [move] at h; split at h <;> omega

/- 任意满足名额条件的向量都能迫使 S 至少损失一个候选。
   叶子处接上任意处理较小集合的后续策略。 -/
lemma force_drop (hp : Built k p) (fit : Fits S a p) (sub : live k a ⊆ S)
    (nextWin : ∀ b : State N, live k b ⊂ S → Wins k N s b) : Wins k N s a := by
  induction hp generalizing a with
  | leaf =>
    obtain ⟨x,hx⟩ := one_le_card.1 ((at_tip k.zero_le).ge.trans (fit.2 0 k.zero_le))
    obtain ⟨u,v⟩ := mem_filter.1 hx
    refine nextWin a ⟨sub, fun hs => ?_⟩
    have := (mem_filter.1 (hs u)).2
    omega
  | node hp hq L R =>
    obtain ⟨Q,hl,hr⟩ := make_query hp hq fit
    exact .ask a Q (L hl ((live_move a Q _).trans sub)) (R hr ((live_move a Q _).trans sub))

lemma upper (h : answer k ≤ s) (a : State N) : Wins k N s a := by
  have trees (n : ℕ) : ∃ p : Profile k, Built k p ∧ ∀ i ≤ k, i < n → countAt p i = 0 := by
    induction n with
    | zero => exact ⟨_, .leaf, by intros; omega⟩
    | succ n ih =>
      obtain ⟨p,hp,h⟩ := ih
      refine ⟨_, .node hp hp, ?_⟩
      rintro (_|i) hi hn
      exacts [at_zero _ _, by rw [at_next hi, h i (by omega) (by omega)]]
  obtain ⟨p,hp,z⟩ := trees (k+1)
  obtain ⟨c,hc,-⟩ := cost_le hp (funext fun i => (at_fin p i).symm.trans (z i i.is_le i.isLt))
  obtain ⟨d,hd⟩ := min_of_mem hc
  obtain ⟨q,hq,rfl⟩ := mem_image.1 (mem_of_min hd)
  obtain ⟨mem,hz⟩ := mem_filter.1 hq
  rw [answer, hd] at h
  change q.2 - 1 ≤ s at h
  induction hn : (live k a).card using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hs : (live k a).card ≤ s
    · exact .stop a hs
    exact force_drop ((stable k).2.1 q mem) ⟨by omega, fun i _ => by simp [countAt, hz]⟩
      subset_rfl fun b hb => ih _ (hn ▸ card_lt_card hb) b rfl

/- 反向从任意策略提取叶数向量。S 中所有候选尚存时，同一候选
   不可能在两个回答下都增长年龄，故两边的近叶需求必须相加。 -/
lemma combine {Q : Query N} (alive : S ⊆ live k a)
    (hl : Fits S (move k a Q false) p) (hr : Fits S (move k a Q true) q) :
    Fits S a (fork p q) := by
  have cap (i : ℕ) (hi : i ≤ k) : countAt p i + countAt q i ≤ (window k S a i).card := by
    have side (b : Bool) (x : Fin N) (hx : x ∈ window (k+1) S (move k a Q b) i) :
        x ∈ window k S a i ∧ Q x ≠ b := by
      obtain ⟨u,v⟩ := mem_filter.1 hx
      have := (mem_filter.1 (alive u)).2
      rw [move, if_neg this.not_gt] at v
      split at v
      · omega
      · exact ⟨mem_filter.2 ⟨u,by omega⟩,‹_›⟩
    have h := card_le_card (union_subset (fun x h => (side false x h).1) fun x h => (side true x h).1)
    rw [card_union_of_disjoint (disjoint_left.2 fun x u v =>
      (Q x).eq_false_or_eq_true.elim (side _ x v).2 (side _ x u).2)] at h
    exact (add_le_add (hl.2 i hi) (hr.2 i hi)).trans h
  refine ⟨max_le (max_le hl.1 hr.1) ((cap k le_rfl).trans (card_filter_le _ _)), ?_⟩
  rintro (_|i) hi
  · simp [at_zero]
  · simpa [at_next hi, window, ← Nat.add_assoc] using cap i (by omega)

lemma extract_profile (hw : Wins k N s a) (hs : s < S.card) :
    ∃ p : Profile k, Built k p ∧ Fits S a p := by
  have finish (b : State N) (h : ¬ S ⊆ live k b) : Fits S b (tip k) := by
    obtain ⟨x,hx,hb⟩ := not_subset.1 h
    simp [live] at hb
    refine ⟨card_pos.2 ⟨x,hx⟩, fun i hi => ?_⟩
    rw [at_tip hi]
    exact card_pos.2 ⟨x,mem_filter.2 ⟨hx,by omega⟩⟩
  induction hw with
  | stop a ha => exact ⟨_, .leaf, finish a fun sub => ((card_le_card sub).trans ha).not_gt hs⟩
  | ask a Q _ _ L R =>
    by_cases h : S ⊆ live k a
    · obtain ⟨p,hp,fp⟩ := L
      obtain ⟨q,hq,fq⟩ := R
      exact ⟨_, .node hp hq, combine h fp fq⟩
    · exact ⟨_, .leaf, finish a h⟩

lemma lower (hw : Wins k N s 0) (hs : s < N) : answer k ≤ s := by
  obtain ⟨S,-,hc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := s+1) (by simpa)
  obtain ⟨p,hp,h⟩ := extract_profile (S := S) hw (by omega)
  have hz : p.1 = 0 := by
    funext i
    simpa [at_fin, window, i.isLt.not_ge] using h.2 i i.is_le
  obtain ⟨d,hd,e⟩ := cost_le hp hz
  have := (WithTop.untopD_le (a := 0) (min_le hd)).trans (e.trans h.1)
  unfold answer
  omega

end OMA.S_mo_151192_c2

theorem OMA.solution : type_of% @OMA.S_mo_151192_c2.main := by
  intro k N s
  rw [min_le_iff]
  refine ⟨fun hw => or_iff_not_imp_left.2 fun h => OMA.S_mo_151192_c2.lower hw (not_le.1 h), ?_⟩
  rintro (hs | hs)
  exacts [.stop _ ((Finset.card_le_univ _).trans (by simpa)), OMA.S_mo_151192_c2.upper hs _]
