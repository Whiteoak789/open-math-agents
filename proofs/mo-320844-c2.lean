import OMAStatements.S_mo_320844_c2

open Set Topology
open scoped Cardinal
open OMA.S_mo_320844_c2

namespace OMA.P_mo_320844_c2

noncomputable section

/-! The bound at each countable ordinal has finite sublevel sets. It dominates
each earlier bound on its domain, up to an additive constant. -/

abbrev K : Type := (Cardinal.aleph 1).ord.ToType

theorem initial_countable (a : K) : Countable (Iio a) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  have h := Cardinal.mk_Iio_toType_ord_lt a
  exact Cardinal.lt_aleph_one_iff.mp h

theorem strict_bound {s : Set K} (hs : s.Countable) : ∃ a, ∀ i ∈ s, i < a := by
  apply not_isCofinal_iff.mp
  intro h
  have hc := Order.cof_le h
  rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord] at hc
  have hh := hc.trans (Cardinal.mk_le_aleph0_iff.mpr hs)
  exact Cardinal.aleph0_lt_aleph_one.not_ge hh

instance : Nonempty K := by
  rw [Ordinal.nonempty_toType_iff]
  exact ne_of_gt (Cardinal.ord_pos.2 (Cardinal.aleph_pos _))

abbrev codes (a : K) : Encodable (Iio a) :=
  letI := initial_countable a
  Encodable.ofCountable _

def capBody (a : K) (rec : ∀ b < a, K → ℕ) (i : K) : ℕ :=
  if hi : i < a then
    letI := codes a
    let k := Encodable.encode (⟨i, hi⟩ : Iio a)
    k + ∑ t ∈ Finset.range (k + 1),
      match Encodable.decode (α := Iio a) t with
      | some b => rec b b.2 i
      | none => 0
  else 0

def cap (a : K) : K → ℕ := wellFounded_lt.fix capBody a

theorem cap_eq (a i : K) :
    cap a i = capBody a (fun b _ => cap b) i := by
  rw [cap, WellFounded.fix_eq]
  rfl

theorem encode_le_cap {a i : K} (hi : i < a) :
    @Encodable.encode (Iio a) (codes a) ⟨i, hi⟩ ≤ cap a i := by
  rw [cap_eq, capBody, dif_pos hi]
  exact Nat.le_add_right _ _

theorem cap_small (a : K) (m : ℕ) : {i | i < a ∧ cap a i ≤ m}.Finite := by
  letI := codes a
  have h₀ : {x : Iio a | Encodable.encode x ≤ m}.Finite :=
    (finite_Iic m).preimage Encodable.encode_injective.injOn
  apply (h₀.image Subtype.val).subset
  intro i hi
  exact ⟨⟨i, hi.1⟩, (encode_le_cap hi.1).trans hi.2, rfl⟩

theorem cap_mono_add {a b : K} (hab : a < b) :
    ∃ n : ℕ, ∀ i < a, cap a i ≤ cap b i + n := by
  classical
  letI := codes b
  let t := Encodable.encode (⟨a, hab⟩ : Iio b)
  let s : Set (Iio b) := {i | Encodable.encode i < t}
  have hs : s.Finite := (finite_Iio t).preimage Encodable.encode_injective.injOn
  obtain ⟨n, hn⟩ := (hs.image (fun i : Iio b => cap a i.val)).bddAbove
  refine ⟨n, fun i hi => ?_⟩
  have hib := hi.trans hab
  let k := Encodable.encode (⟨i, hib⟩ : Iio b)
  by_cases hk : k < t
  · exact (hn ⟨⟨i, hib⟩, hk, rfl⟩).trans (Nat.le_add_left _ _)
  · rw [cap_eq b i, capBody, dif_pos hib]
    have ht : t ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hsum := Finset.single_le_sum
      (f := fun j => match Encodable.decode (α := Iio b) j with
        | some c => cap c i
        | none => 0) (fun _ _ => Nat.zero_le _) ht
    change (match Encodable.decode (α := Iio b) t with
      | some c => cap c i
      | none => 0) ≤ _ at hsum
    simp only [t, Encodable.encodek] at hsum
    exact hsum.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

abbrev E := ℕ × ℕ
abbrev M := ℕ × ℚ

/-! The first entry at a coordinate enlarges the bounds on earlier signals.
First use discrete signal indices, then give the signals the rational topology. -/

def valid (x : K → E) : Prop :=
  ∀ i j, i < j → (x i).2 ≤ cap j i + (x j).1

def Z : Set (K → E) := {x | valid x}

theorem zero_valid : (fun _ => (0, 0)) ∈ Z := by
  intro i j hij
  exact Nat.zero_le _

theorem isClosed_valid {J : Type*} (idx : J → K) :
    IsClosed {x : J → E | ∀ i j, idx i < idx j →
      (x i).2 ≤ cap (idx j) (idx i) + (x j).1} := by
  rw [show {x : J → E | ∀ i j, idx i < idx j →
      (x i).2 ≤ cap (idx j) (idx i) + (x j).1} =
      ⋂ i, ⋂ j, {x : J → E | idx i < idx j →
      (x i).2 ≤ cap (idx j) (idx i) + (x j).1} by ext; simp]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  change IsClosed ((fun x : J → E => (x i, x j)) ⁻¹'
    {p : E × E | idx i < idx j → p.1.2 ≤ cap (idx j) (idx i) + p.2.1})
  exact (isClosed_discrete {p : E × E | idx i < idx j →
      p.1.2 ≤ cap (idx j) (idx i) + p.2.1}).preimage
      ((continuous_apply i).prodMk (continuous_apply j))

theorem open_box {I V : Type*} [TopologicalSpace V] (p : Finset (I × V))
    [DiscreteTopology V] : IsOpen {x : I → V | ∀ v ∈ p, x v.1 = v.2} := by
  rw [show {x : I → V | ∀ v ∈ p, x v.1 = v.2} =
      ⋂ v ∈ (p : Set (I × V)), {x : I → V | x v.1 = v.2} by ext; simp]
  refine p.finite_toSet.isOpen_biInter fun v _ => ?_
  change IsOpen ((fun x : I → V => x v.1) ⁻¹' {v.2})
  exact (isOpen_discrete _).preimage (continuous_apply v.1)

theorem finite_cylinder {I V : Type*} [TopologicalSpace V]
    {W : Set (I → V)} {U : Set W} (hU : IsOpen U) (x : W) (hx : x ∈ U) :
    ∃ s : Finset I, ∃ O : I → Set V,
      (∀ i ∈ s, IsOpen (O i) ∧ x.val i ∈ O i) ∧
      ∀ y : W, (∀ i ∈ s, y.val i ∈ O i) → y ∈ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨s, O, ho, hs⟩ := isOpen_pi_iff.mp hV x.val hx
  exact ⟨s, O, ho, fun y hy => hs hy⟩

def box {I V : Type*} {W : Set (I → V)} (p : Finset (I × V)) : Set W :=
  {x | ∀ v ∈ p, x.val v.1 = v.2}

theorem isOpen_box {I V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    {W : Set (I → V)} (p : Finset (I × V)) : IsOpen (box (W := W) p) :=
  (open_box p).preimage continuous_subtype_val

theorem exists_box {I V : Type*} [TopologicalSpace V]
    {W : Set (I → V)} {U : Set W} (hU : IsOpen U) (x : W) (hx : x ∈ U) :
    ∃ p : Finset (I × V), x ∈ box p ∧ box p ⊆ U := by
  classical
  obtain ⟨s, O, ho, hs⟩ := finite_cylinder hU x hx
  refine ⟨s.image (fun i => (i, x.val i)), ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rfl
  · intro y hy
    apply hs
    intro i hi
    rw [hy (i, x.val i) (Finset.mem_image_of_mem _ hi)]
    exact (ho i hi).2

abbrev Pat (I : Type) := Finset (I × E)

def dom (p : Pat K) : Finset K := p.image Prod.fst

theorem mem_dom {p : Pat K} {i : K} : i ∈ dom p ↔ ∃ v, (i, v) ∈ p := by
  simp [dom, Finset.mem_image, Prod.exists, eq_comm]

def bounded (p : Pat K) (m : ℕ) : Prop := ∀ v ∈ p, v.2.2 ≤ m

theorem exists_bound (p : Pat K) : ∃ m, bounded p m :=
  ⟨p.sup fun v => v.2.2, fun _ h => Finset.le_sup (f := fun v => v.2.2) h⟩

theorem extend_finite (s : Finset K) (v : K → E)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i < j → (v i).2 ≤ cap j i + (v j).1) :
    ∃ x : Z, ∀ i ∈ s, x.val i = v i := by
  classical
  let m := s.sup fun i => (v i).2
  let x i := if i ∈ s then v i else (m, 0)
  refine ⟨⟨x, ?_⟩, fun i hi => if_pos hi⟩
  intro i j hij
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simpa [x, hi, hj] using hv i hi j hj hij
    · have h : (v i).2 ≤ m := Finset.le_sup (f := fun i => (v i).2) hi
      simpa [x, hi, hj] using h.trans (Nat.le_add_left m (cap j i))
  · simp [x, hi]

/-! Close a countable initial segment under finite requests for cylinders.
To merge a chosen cylinder with a cylinder reaching beyond the segment, only
finitely many signal positions need extra checks. -/

structure Query (I : Type) where
  root : Pat I
  guard : Finset I
  allow : Pat I
  bound : ℕ
  index : ℕ
  deriving Countable

def Query.lift {a : K} (q : Query (Iio a)) : Query K :=
  ⟨q.root.image (Prod.map Subtype.val id), q.guard.image Subtype.val,
    q.allow.image (Prod.map Subtype.val id), q.bound, q.index⟩

def Good (U : ℕ → Set Z) (q : Query K) (p : Pat K) : Prop :=
  box p ⊆ U q.index ∧ (box (W := Z) p ∩ box q.root).Nonempty ∧
    bounded p q.bound ∧ ∀ v ∈ p, v.1 ∈ q.guard → v ∈ q.allow

def pick (U : ℕ → Set Z) (q : Query K) : Pat K := by
  classical
  exact if h : ∃ p, Good U q p then h.choose else ∅

theorem pick_good {U : ℕ → Set Z} {q : Query K} (h : ∃ p, Good U q p) :
    Good U q (pick U q) := by
  rw [pick, dif_pos h]
  exact h.choose_spec

def adjacent (U : ℕ → Set Z) (a : K) : Set K :=
  {a} ∪ ⋃ q : Query (Iio a), (dom (pick U q.lift) : Set K)

theorem adjacent_countable (U : ℕ → Set Z) (a : K) : (adjacent U a).Countable := by
  letI := initial_countable a
  exact (countable_singleton a).union (countable_iUnion fun q =>
    (dom (pick U q.lift)).finite_toSet.countable)

def next (U : ℕ → Set Z) (a : K) : K :=
  (strict_bound (adjacent_countable U a)).choose

theorem next_lt (U : ℕ → Set Z) (a : K) : a < next U a :=
  (strict_bound (adjacent_countable U a)).choose_spec a (Or.inl rfl)

theorem pick_lt {U : ℕ → Set Z} {a : K} (q : Query (Iio a)) {i : K}
    (hi : i ∈ dom (pick U q.lift)) : i < next U a :=
  (strict_bound (adjacent_countable U a)).choose_spec i (Or.inr (mem_iUnion.mpr ⟨q, hi⟩))

def stages (U : ℕ → Set Z) (a : K) : ℕ → K
  | 0 => a
  | n + 1 => next U (stages U a n)

theorem stages_mono (U : ℕ → Set Z) (a : K) : Monotone (stages U a) :=
  monotone_nat_of_le_succ fun n => (next_lt U (stages U a n)).le

theorem stage_cut (U : ℕ → Set Z) (a : K) :
    ∃ b, (∀ n, stages U a n < b) ∧ ∀ i < b, ∃ n, i < stages U a n := by
  obtain ⟨c, hc⟩ := strict_bound (countable_range (stages U a))
  let S : Set K := {b | ∀ n, stages U a n < b}
  obtain ⟨b, hb, hmin⟩ := wellFounded_lt.has_min S ⟨c, fun n => hc _ (mem_range_self n)⟩
  refine ⟨b, hb, fun i hi => ?_⟩
  have h := hmin i
  by_contra! contra
  apply h (show i ∈ S from fun n => (next_lt U (stages U a n)).trans_le (contra (n + 1)))
  exact hi

theorem fin_below_stage {U : ℕ → Set Z} {a b : K}
    (hb : ∀ i < b, ∃ n, i < stages U a n)
    (s : Finset K) (hs : ∀ i ∈ s, i < b) : ∃ n, ∀ i ∈ s, i < stages U a n := by
  classical
  choose k hk using fun i : {i // i ∈ s} => hb i (hs i i.2)
  refine ⟨s.attach.sup k, fun i hi => (hk ⟨i, hi⟩).trans_le ?_⟩
  exact stages_mono U a (Finset.le_sup (Finset.mem_attach s ⟨i, hi⟩))

def liftPat {a : K} (p : Pat (Iio a)) : Pat K :=
  p.image (Prod.map Subtype.val id)

def lowerPat {a : K} (p : Pat K) (hp : ∀ i ∈ dom p, i < a) : Pat (Iio a) :=
  p.attach.image fun v =>
    (⟨v.val.1, hp _ (mem_dom.mpr ⟨v.val.2, v.2⟩)⟩, v.val.2)

theorem lift_lower {a : K} (p : Pat K) (hp : ∀ i ∈ dom p, i < a) :
    liftPat (lowerPat p hp) = p := by
  rw [liftPat, lowerPat, Finset.image_image]
  ext v
  simp

theorem lift_query {q : Query K} {a : K}
    (hr : ∀ i ∈ dom q.root, i < a) (hg : ∀ i ∈ q.guard, i < a)
    (hl : ∀ i ∈ dom q.allow, i < a) :
    ∃ r : Query (Iio a), r.lift = q := by
  classical
  let g : Finset (Iio a) := q.guard.attach.image fun i => ⟨i.val, hg i.val i.2⟩
  have hg' : g.image Subtype.val = q.guard := by
    dsimp only [g]
    rw [Finset.image_image]
    ext i
    simp
  refine ⟨⟨lowerPat q.root hr, g, lowerPat q.allow hl, q.bound, q.index⟩, ?_⟩
  cases q
  simp only [Query.lift]
  rw [← liftPat, lift_lower, hg', ← liftPat, lift_lower]

def sliceOpen (b : K) (V : Set Z) : Set (Iio b → E) :=
  ⋃ (p : Pat (Iio b)) (_ : box (W := Z) (liftPat p) ⊆ V),
    {y | ∀ v ∈ p, y v.1 = v.2}

theorem sliceOpen_isOpen (b : K) (V : Set Z) : IsOpen (sliceOpen b V) :=
  isOpen_iUnion fun p => isOpen_iUnion fun _ => open_box p

theorem sliceOpen_subset {b : K} {V : Set Z} {x : Z}
    (hx : (fun i : Iio b => x.val i) ∈ sliceOpen b V) : x ∈ V := by
  simp only [sliceOpen, mem_iUnion, mem_ofPred_eq] at hx
  obtain ⟨p, hp, hx⟩ := hx
  apply hp
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact hx w hw

theorem mem_sliceOpen {b : K} {V : Set Z} {x : Z} {p : Pat K}
    (hp : ∀ i ∈ dom p, i < b) (hV : box (W := Z) p ⊆ V) (hx : x ∈ box p) :
    (fun i : Iio b => x.val i) ∈ sliceOpen b V := by
  have he := lift_lower p hp
  simp only [sliceOpen, mem_iUnion, mem_ofPred_eq]
  refine ⟨lowerPat p hp, by simpa only [he] using hV, fun v hv => ?_⟩
  apply hx (Prod.map Subtype.val id v)
  rw [← he]
  exact Finset.mem_image_of_mem _ hv

theorem dense_slice_pullback (U : ℕ → Set Z) (ho : ∀ n, IsOpen (U n))
    (hd : ∀ n, Dense (U n)) (a b : K)
    (hba : ∀ n, stages U a n < b) (hb : ∀ i < b, ∃ n, i < stages U a n) (n : ℕ) :
    Dense {x : Z | (fun i : Iio b => x.val i) ∈ sliceOpen b (U n)} := by
  classical
  apply dense_iff_inter_open.mpr
  intro V hV hne
  obtain ⟨w, hw⟩ := hne
  obtain ⟨p, hwp, hpV⟩ := exists_box hV w hw
  obtain ⟨x, hxp, hxn⟩ := (dense_iff_inter_open.mp (hd n)) (box p) (isOpen_box p) ⟨w, hwp⟩
  obtain ⟨q, hxq, hqU⟩ := exists_box (ho n) x hxn
  obtain ⟨m, hm⟩ := exists_bound q
  let bad : Set K := {i | i < b ∧ ∃ v ∈ p, i < v.1 ∧ cap v.1 i ≤ m}
  have hbad : bad.Finite := by
    apply (p.finite_toSet.biUnion fun v _ => cap_small v.1 m).subset
    rintro i ⟨_, v, hv, hi⟩
    exact mem_iUnion₂.mpr ⟨v, hv, hi⟩
  let g := hbad.toFinset
  let r := p.filter fun v => v.1 < b
  let l := q.filter fun v => v.1 ∈ g
  let t : Query K := ⟨r, g, l, m, n⟩
  have hr : ∀ i ∈ dom r, i < b := by
    intro i hi
    obtain ⟨v, hv⟩ := mem_dom.mp hi
    exact (Finset.mem_filter.mp hv).2
  have hg : ∀ i ∈ g, i < b := fun i hi => (hbad.mem_toFinset.mp hi).1
  have hl : ∀ i ∈ dom l, i < b := by
    intro i hi
    obtain ⟨v, hv⟩ := mem_dom.mp hi
    exact hg i (Finset.mem_filter.mp hv).2
  obtain ⟨k, hk⟩ := fin_below_stage hb (dom r ∪ g ∪ dom l) (by
    intro i hi
    simp only [Finset.mem_union] at hi
    rcases hi with (hi | hi) | hi
    · exact hr i hi
    · exact hg i hi
    · exact hl i hi)
  obtain ⟨t', ht'⟩ := lift_query (q := t)
    (fun i hi => hk i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    (fun i hi => hk i (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
    (fun i hi => hk i (Finset.mem_union_right _ hi))
  let q' := pick U t
  have hq'b : ∀ i ∈ dom q', i < b := by
    intro i hi
    have hh : i ∈ dom (pick U t'.lift) := by rwa [ht']
    exact (pick_lt t' hh).trans (hba (k + 1))
  have hgood : Good U t q' := pick_good ⟨q, hqU,
    ⟨x, hxq, fun v hv => hxp v (Finset.mem_filter.mp hv).1⟩,
    hm, fun v hv hvg => Finset.mem_filter.mpr ⟨hv, hvg⟩⟩
  obtain ⟨y, hyq', hyr⟩ := hgood.2.1
  have same : ∀ i ∈ dom p, i < b → y.val i = x.val i := by
    intro i hi hib
    obtain ⟨v, hv⟩ := mem_dom.mp hi
    exact (hyr (i, v) (Finset.mem_filter.mpr ⟨hv, hib⟩)).trans (hxp (i, v) hv).symm
  let v i := if i < b then y.val i else x.val i
  obtain ⟨z, hz⟩ := extend_finite (dom p ∪ dom q') v (by
    intro i hi j hj hij
    by_cases hjb : j < b
    · have hib := hij.trans hjb
      simpa [v, hjb, hib] using y.property i j hij
    by_cases hib : i < b
    · simp only [v, if_pos hib, if_neg hjb]
      have hjp : j ∈ dom p := (Finset.mem_union.mp hj).resolve_right
        (fun hjq => hjb (hq'b j hjq))
      by_cases hip : i ∈ dom p
      · rw [same i hip hib]
        exact x.property i j hij
      obtain ⟨vi, hvi⟩ := mem_dom.mp ((Finset.mem_union.mp hi).resolve_left hip)
      by_cases hig : i ∈ g
      · have hvl : (i, vi) ∈ l := hgood.2.2.2 (i, vi) hvi hig
        rw [hyq' (i, vi) hvi, ← hxq (i, vi) (Finset.mem_filter.mp hvl).1]
        exact x.property i j hij
      · obtain ⟨vj, hvj⟩ := mem_dom.mp hjp
        have hc : m < cap j i := by
          apply lt_of_not_ge
          intro hc
          exact hig (hbad.mem_toFinset.mpr ⟨hib, (j, vj), hvj, hij, hc⟩)
        rw [hyq' (i, vi) hvi]
        exact ((hgood.2.2.1 (i, vi) hvi).trans hc.le).trans (Nat.le_add_right _ _)
    · simpa [v, hib, hjb] using x.property i j hij)
  refine ⟨z, hpV (fun w hw => ?_), mem_sliceOpen hq'b hgood.1 (fun w hw => ?_)⟩
  · have hwdom := (mem_dom (p := p)).mpr ⟨w.2, (show (w.1, w.2) ∈ p by simpa using hw)⟩
    rw [hz w.1 (Finset.mem_union_left _ hwdom)]
    by_cases hwb : w.1 < b
    · simp only [v, if_pos hwb, same w.1 hwdom hwb]
      exact hxp w hw
    · simp only [v, if_neg hwb]
      exact hxp w hw
  · have hwdom := (mem_dom (p := q')).mpr ⟨w.2, (show (w.1, w.2) ∈ q' by simpa using hw)⟩
    rw [hz w.1 (Finset.mem_union_right _ hwdom)]
    simp only [v, if_pos (hq'b w.1 hwdom)]
    exact hyq' w hw

/-! Fixing the label at the cut bounds every earlier signal. The closed
space of restrictions extends to the full space by domination of the bounds. -/

def Cut (b : K) (m : ℕ) : Set (Iio b → E) :=
  {y | (∀ i j : Iio b, i.val < j.val → (y i).2 ≤ cap j i + (y j).1) ∧
    ∀ i : Iio b, (y i).2 ≤ cap b i + m}

theorem cut_closed (b : K) (m : ℕ) : IsClosed (Cut b m) := by
  rw [show Cut b m = {y : Iio b → E | ∀ i j : Iio b,
      i.val < j.val → (y i).2 ≤ cap j i + (y j).1} ∩
      ⋂ i : Iio b, (fun y : Iio b → E => y i) ⁻¹' {p : E | p.2 ≤ cap b i + m} by
    ext; simp [Cut]]
  exact (isClosed_valid Subtype.val).inter
    (isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply i))

theorem extend_cut {b : K} {m : ℕ} (y : Cut b m) :
    ∃ x : Z, (x.val b).1 = m ∧ ∀ i : Iio b, x.val i = y.val i := by
  classical
  let N (j : K) := if hb : b < j then (cap_mono_add hb).choose + m else m
  let x (i : K) := if hi : i < b then y.val ⟨i, hi⟩ else (N i, 0)
  refine ⟨⟨x, ?_⟩, by simp [x, N], fun i => dif_pos i.2⟩
  intro i j hij
  by_cases hib : i < b
  · by_cases hjb : j < b
    · simpa only [x, dif_pos hib, dif_pos hjb] using y.property.1 ⟨i, hib⟩ ⟨j, hjb⟩ hij
    · have he := y.property.2 ⟨i, hib⟩
      rcases (not_lt.mp hjb).eq_or_lt with rfl | hbj
      · simpa [x, N, hib] using he
      · have hcap : cap b i ≤ cap j i + (cap_mono_add hbj).choose :=
          (cap_mono_add hbj).choose_spec i hib
        simp only [x, dif_pos hib, dif_neg hjb, N, dif_pos hbj]
        change (y.val ⟨i, hib⟩).2 ≤ cap b i + m at he
        exact he.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_right hcap m)
  · simp [x, hib]

def restrictAt (b : K) (x : Z) : Iio b → E := fun i => x.val i

theorem restrictAt_continuous (b : K) : Continuous (restrictAt b) :=
  continuous_pi fun i => (continuous_apply i.val).comp continuous_subtype_val

theorem restrictAt_mem {b : K} {m : ℕ} {x : Z} (hx : (x.val b).1 = m) :
    restrictAt b x ∈ Cut b m := by
  refine ⟨fun i j hij => x.property i j hij, fun i => ?_⟩
  simpa only [restrictAt, ← hx] using x.property i b i.2

theorem cut_dense {b : K} {m : ℕ} {V : Set (Iio b → E)}
    (h : Dense ((restrictAt b) ⁻¹' V)) :
    Dense ((Subtype.val : Cut b m → (Iio b → E)) ⁻¹' V) := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx, hxy⟩ := extend_cut y
  let T := (restrictAt b) ⁻¹' O ∩ {x : Z | (x.val b).1 = m}
  have ht : IsOpen T := (hO.preimage (restrictAt_continuous b)).inter
    ((isOpen_discrete ({m} : Set ℕ)).preimage
      (continuous_fst.comp ((continuous_apply b).comp continuous_subtype_val)))
  have hr : restrictAt b x = y.val := funext hxy
  obtain ⟨z, hzo, hzv⟩ := h.inter_open_nonempty T ht
    ⟨x, show restrictAt b x ∈ O from hr.symm ▸ hy, hx⟩
  exact ⟨⟨restrictAt b z, restrictAt_mem hzo.2⟩, hzo.1, hzv⟩

theorem Z_baire : BaireSpace Z := by
  classical
  constructor
  intro U ho hd
  apply dense_iff_inter_open.mpr
  intro V hV hne
  obtain ⟨w, hw⟩ := hne
  obtain ⟨p, hwp, hpV⟩ := exists_box hV w hw
  obtain ⟨a, ha⟩ := strict_bound (dom p).finite_toSet.countable
  obtain ⟨b, hba, hb⟩ := stage_cut U a
  let m := (w.val b).1
  let := initial_countable b
  let : CompleteSpace (Cut b m) := (cut_closed b m).completeSpace_coe
  let W n : Set (Cut b m) := Subtype.val ⁻¹' sliceOpen b (U n)
  have hd' : ∀ n, Dense (W n) := fun n =>
    cut_dense (dense_slice_pullback U ho hd a b hba hb n)
  have ho' : ∀ n, IsOpen (W n) := fun n =>
    (sliceOpen_isOpen b (U n)).preimage continuous_subtype_val
  let hpb : ∀ i ∈ dom p, i < b := fun i hi => (ha i hi).trans (hba 0)
  let O : Set (Cut b m) := box (lowerPat p hpb)
  have hO : O.Nonempty := by
    refine ⟨⟨restrictAt b w, restrictAt_mem rfl⟩, fun v hv => ?_⟩
    apply hwp (Prod.map Subtype.val id v)
    rw [← lift_lower p hpb]
    exact Finset.mem_image_of_mem _ hv
  obtain ⟨y, hyO, hyW⟩ := (dense_iInter_of_isOpen_nat ho' hd').inter_open_nonempty
    O (isOpen_box _) hO
  obtain ⟨z, _, hz⟩ := extend_cut y
  have hzy : restrictAt b z = y.val := funext hz
  refine ⟨z, hpV (fun v hv => ?_), mem_iInter.mpr fun n => sliceOpen_subset (b := b) ?_⟩
  · rw [← lift_lower p hpb] at hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (hz w.1).trans (hyO w hw)
  · change restrictAt b z ∈ sliceOpen b (U n)
    rw [hzy]
    exact mem_iInter.mp hyW n

def rational : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm

def showPoint (x : K → E) : K → M :=
  fun i => ((x i).1, rational (x i).2)

def hidePoint (x : K → M) : K → E :=
  fun i => ((x i).1, rational.symm (x i).2)

theorem hide_show (x : K → E) : hidePoint (showPoint x) = x := by
  funext i
  simp [hidePoint, showPoint]

theorem show_hide (x : K → M) : showPoint (hidePoint x) = x := by
  funext i
  simp [hidePoint, showPoint]

def X : Set (K → M) := showPoint '' Z

theorem X_nonempty : X.Nonempty :=
  ⟨_, ⟨_, zero_valid, rfl⟩⟩

theorem hide_valid (x : X) : hidePoint x.val ∈ Z := by
  obtain ⟨y, hy, hxy⟩ := x.property
  rw [← hxy, hide_show]
  exact hy

theorem label_cont (i : K) : Continuous fun x : X => (x.val i).1 :=
  continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)

theorem signal_cont (i : K) : Continuous fun x : X => (x.val i).2 :=
  continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val)

def allowed (d : ℕ) : Set ℚ := rational '' Iic d

theorem allowed_finite (d : ℕ) : (allowed d).Finite := (finite_Iic d).image rational

theorem mem_allowed (q : ℚ) (d : ℕ) : q ∈ allowed d ↔ rational.symm q ≤ d := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa using hk
  · intro h
    exact ⟨rational.symm q, h, rational.apply_symm_apply q⟩

theorem hide_continuous : Continuous (fun x : X => hidePoint x.val) := by
  apply continuous_pi
  intro i
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  obtain ⟨j, hj⟩ := strict_bound (countable_singleton i)
  have hij := hj i rfl
  let d := cap j i + (x.val j).1
  let bad := allowed d \ {(x.val i).2}
  let V : Set X := (fun y : X => (y.val j).1) ⁻¹' {(x.val j).1} ∩
    ((fun y : X => (y.val i).1) ⁻¹' {(x.val i).1} ∩
      (fun y : X => (y.val i).2) ⁻¹' badᶜ)
  have hbad : IsClosed bad := ((allowed_finite d).subset sdiff_subset).isClosed
  have hV : IsOpen V := ((isOpen_discrete _).preimage (label_cont j)).inter
    (((isOpen_discrete _).preimage (label_cont i)).inter
      (hbad.isOpen_compl.preimage (signal_cont i)))
  refine ⟨V, hV, ?_, fun y hy => ?_⟩
  · exact ⟨rfl, rfl, fun h => h.2 rfl⟩
  · have hji : (y.val j).1 = (x.val j).1 := hy.1
    have hxi : (y.val i).1 = (x.val i).1 := hy.2.1
    have hq : (y.val i).2 ∈ allowed d := by
      rw [mem_allowed]
      simpa [hidePoint, d, hji] using hide_valid y i j hij
    have he : (y.val i).2 = (x.val i).2 := by
      by_contra hne
      exact hy.2.2 ⟨hq, hne⟩
    exact Prod.ext hxi (congrArg rational.symm he)

def homeoZX : Z ≃ₜ X where
  toFun x := ⟨showPoint x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun x := ⟨hidePoint x.val, hide_valid x⟩
  left_inv x := Subtype.ext (hide_show x.val)
  right_inv x := Subtype.ext (show_hide x.val)
  continuous_toFun := (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun z : E => (z.1, rational z.2))).comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := hide_continuous.subtype_mk _

theorem baire_implies_BaireSp {Y : Type*} [TopologicalSpace Y] [BaireSpace Y] : BaireSp Y := by
  intro U hU hUne h
  let := hU.baireSpace
  obtain ⟨F, hF, hc⟩ := h
  have hd := dense_iInter_of_isOpen_nat
    (f := fun n => (F n)ᶜ) (fun n => (hF n).1.isOpen_compl)
    (fun n => interior_eq_empty_iff_dense_compl.mp (hF n).2)
  obtain ⟨x, hx⟩ := hUne
  let : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨v, hv⟩ := hd.nonempty
  have hcover : v ∈ ⋃ n, F n := by rw [hc]; trivial
  obtain ⟨n, hn⟩ := mem_iUnion.mp hcover
  exact (mem_iInter.mp hv n) hn

theorem rat_open_outside {O : Set M} (hO : IsOpen O) {n : ℕ} {q : ℚ}
    (hq : (n, q) ∈ O) (d : ℕ) :
    ∃ r : ℚ, (n, r) ∈ O ∧ r ∉ allowed d := by
  let V := (fun r : ℚ => (n, r)) ⁻¹' O
  have hV : IsOpen V := hO.preimage (continuous_const.prodMk continuous_id)
  have hd : Dense (allowed d)ᶜ := by
    have he : (allowed d)ᶜ = univ \ allowed d := by ext; simp
    rw [he]
    exact (dense_univ (X := ℚ)).sdiff_finite (allowed_finite d)
  obtain ⟨r, hr, hr'⟩ := hd.inter_open_nonempty V hV ⟨q, hq⟩
  exact ⟨r, hr, hr'⟩

/-! The label at an upper bound gives a countable closed cover. In a finite
projected cylinder the largest retained signal can avoid any finite list. -/

theorem proj_meager (A : Set K) (hA : A.Nonempty) (hc : A.Countable) :
    MeagerSp (proj X A) := by
  classical
  obtain ⟨b, hb⟩ := strict_bound hc
  let F (n : ℕ) : Set (proj X A) :=
    {x | ∀ i : A, (x.val i).2 ∈ allowed (cap b i + n)}
  refine ⟨F, fun n => ⟨?_, ?_⟩, ?_⟩
  · rw [show F n = (⋂ i : A, (fun x : proj X A => (x.val i).2) ⁻¹'
      allowed (cap b i + n)) by ext; simp [F]]
    exact isClosed_iInter fun i => (allowed_finite _).isClosed.preimage
      (continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val))
  · apply interior_eq_empty_iff_dense_compl.mpr
    apply dense_iff_inter_open.mpr
    intro V hV hne
    obtain ⟨y, hy⟩ := hne
    obtain ⟨s, O, hO, hs⟩ := finite_cylinder hV y hy
    obtain ⟨u, hu, hmap⟩ := y.property
    let w : X := ⟨u, hu⟩
    let x := hidePoint u
    have hx : x ∈ Z := hide_valid w
    have hxy : ∀ i : A, showPoint x i = y.val i := by
      intro i
      rw [show_hide]
      exact congrFun hmap i
    obtain ⟨a₀, ha₀⟩ := hA
    let t : Finset A := insert ⟨a₀, ha₀⟩ s
    obtain ⟨j, hj, hjmax⟩ := t.exists_max_image (fun i : A => i.val) (by simp [t])
    have hjbound : ∀ i ∈ t, i.val ≤ j.val := hjmax
    let B := t.image (fun i : A => i.val)
    let d := cap b j + n
    have good : ∃ r : ℚ, r ∉ allowed d ∧
        (j ∈ s → ((x j).1, r) ∈ O j) := by
      by_cases hjs : j ∈ s
      · have hh := (hO j hjs).2
        rw [← hxy j] at hh
        obtain ⟨r, hro, hr⟩ := rat_open_outside (hO j hjs).1 hh d
        exact ⟨r, hr, fun _ => hro⟩
      · obtain ⟨r, _, hr⟩ := rat_open_outside isOpen_univ
          (mem_univ ((x j).1, 0)) d
        exact ⟨r, hr, fun h => (hjs h).elim⟩
    obtain ⟨r, hr, hrO⟩ := good
    let v (i : K) : E := ( (x i).1, if i = j.val then rational.symm r else (x i).2 )
    obtain ⟨z, hz⟩ := extend_finite B v (by
      intro i hi k hk hik
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
      have hci := hjbound c hc
      have hne : i ≠ j.val := fun hi => hik.not_ge (hi ▸ hci)
      simpa [v, hne] using hx i c hik)
    let z' : proj X A :=
      ⟨fun i => showPoint z.val i, ⟨showPoint z.val, ⟨z.val, z.property, rfl⟩, rfl⟩⟩
    refine ⟨z', hs z' (fun i hi => ?_), fun h => ?_⟩
    · have hi' : i.val ∈ B := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hi)
      change showPoint z.val i ∈ O i
      rw [showPoint, hz i hi']
      by_cases hij : i = j
      · subst i
        simpa [v] using hrO hi
      · have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        simpa [v, hij', showPoint] using (show showPoint x i ∈ O i by
          rw [hxy i]; exact (hO i hi).2)
    · have hbj : j.val ∈ B := Finset.mem_image_of_mem _ hj
      specialize h j
      change rational (z.val j).2 ∈ allowed d at h
      rw [hz j hbj] at h
      exact hr (by simpa [v] using h)
  · apply eq_univ_of_forall
    intro y
    obtain ⟨u, hu, hmap⟩ := y.property
    let x : X := ⟨u, hu⟩
    refine mem_iUnion.mpr ⟨(u b).1, fun i => ?_⟩
    have hi := hide_valid x i b (hb i i.2)
    rw [← congrFun hmap i, mem_allowed]
    exact hi

end

end OMA.P_mo_320844_c2

theorem OMA.solution : type_of% @OMA.S_mo_320844_c2.main := by
  open OMA.P_mo_320844_c2 in
  let := Z_baire
  let := homeoZX.baireSpace
  exact ⟨M, inferInstance, K, X, inferInstance, inferInstance,
    inferInstance, X_nonempty, baire_implies_BaireSp, proj_meager⟩
