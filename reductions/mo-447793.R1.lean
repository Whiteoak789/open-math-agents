import OMAStatements.S_mo_447793
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Reduce
import Mathlib.Computability.PartrecCode
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Basic

-- Reduction mo-447793.R1 of What are all the order types of maximal chains of $\Delta^0_2$ sets?
-- Credit: @MonMothma1ABY

open OMA.S_mo_447793

-- Start with a bounded ideal and a list of potential upper bounds.
-- At each stage diagonalize on the surviving markers of a maximal c.e. set.
-- A computable preimage sees a finite part of this support or can recover
-- all but finitely many of its values. This gives a minimal degree.
-- Insert one such jump at the start of the block indexed by each nonnegative integer.
-- Splitting a preimage by its low bit gives cancellation and exact covers.
-- The first bounding stage then locates every comparable degree. Adding a
-- point at the front of any block preserves its order type.

namespace OMA.R_mo_447793_R1

-- A computable presentation of Harrison's ordering.
-- J. Harrison, Recursive pseudo-well-orderings (1968).
-- The comparison is non-strict. The choice of the isomorphism need not be effective.
def H1 : Prop :=
  ∃ r : ℕ → ℕ → Bool, Computable₂ r ∧
    ∃ e : ((Unit ⊕ₗ ℚ) ×ₗ churchKleene.ToType) ≃ ℕ,
      ∀ x y, r (e x) (e y) = true ↔ x ≤ y

-- The linear order case of Lachlan's initial segment theorem.
-- A. H. Lachlan, Recursively enumerable many-one degrees (1972), Cor. 3, Thm. 3 and §2.
-- Adjoin a new cap to the given order. The finite subchains containing both endpoints
-- and successive finite prefixes give effective finite distributive lattices with
-- join-preserving inclusions. Take the new top as W. Preimages of c.e. sets are
-- c.e. under total computable functions. Only nonconstant representatives are used.
def H2 : Prop :=
  ∀ r : ℕ → ℕ → Bool, Computable₂ r →
    (∀ i, r i i = true) →
    (∀ i j, r i j = true → r j i = true → i = j) →
    (∀ i j k, r i j = true → r j k = true → r i k = true) →
    (∀ i j, r i j = true ∨ r j i = true) →
    (∃ z, ∀ i, r z i = true) →
    ∃ (W : Set ℕ) (P : ℕ → Set ℕ), DeltaTwo W ∧
      (∀ i, ManyOneLE (P i) W) ∧ (∀ i, (∃ n, n ∈ P i) ∧ ∃ m, m ∉ P i) ∧
      (∀ i j, ManyOneLE (P i) (P j) ↔ r i j = true) ∧
      ∀ i A, (∃ n, n ∈ A) → (∃ m, m ∉ A) → ManyOneLE A (P i) →
        ∃ j, ManyOneLE A (P j) ∧ ManyOneLE (P j) A

-- Disjoint sum, using bit zero for the left component.
variable {A B C D X Y : Set ℕ}

lemma reflM (A : Set ℕ) : ManyOneLE A A := ⟨id, Computable.id, fun _ => Iff.rfl⟩

lemma trM (h : ManyOneLE A B) (k : ManyOneLE B C) : ManyOneLE A C := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, d⟩ := k
  exact ⟨_, hg.comp hf, fun n => (e n).trans (d _)⟩

lemma negM (h : ManyOneLE A B) (a : ∃ i, i ∉ A) : ∃ i, i ∉ B := by
  obtain ⟨f, _, e⟩ := h
  obtain ⟨i, hi⟩ := a
  exact ⟨f i, fun k => hi ((e i).mpr k)⟩

lemma posM (h : ManyOneLE A B) (a : ∃ i, i ∈ A) : ∃ i, i ∈ B := by
  obtain ⟨f, _, e⟩ := h
  obtain ⟨i, hi⟩ := a
  exact ⟨f i, (e i).mp hi⟩

lemma leftM (A B : Set ℕ) :
    ManyOneLE A {n : ℕ | if n.bodd then n.div2 ∈ B else n.div2 ∈ A} := by
  refine ⟨Nat.bit false, ?_, fun n => by simp⟩
  exact Primrec.nat_double.to_comp

lemma rightM (A B : Set ℕ) :
    ManyOneLE B {n : ℕ | if n.bodd then n.div2 ∈ B else n.div2 ∈ A} := by
  refine ⟨Nat.bit true, ?_, fun n => by simp⟩
  exact Primrec.nat_double_succ.to_comp

lemma lubM (a : ManyOneLE A C) (b : ManyOneLE B C) :
    ManyOneLE {n : ℕ | if n.bodd then n.div2 ∈ B else n.div2 ∈ A} C := by
  obtain ⟨f, hf, e⟩ := a
  obtain ⟨g, hg, d⟩ := b
  refine ⟨_, Computable.cond Computable.nat_bodd (hg.comp Computable.nat_div2)
    (hf.comp Computable.nat_div2), fun n => ?_⟩
  cases hn : n.bodd <;> simp [hn, e, d]

lemma deltaMix (a : DeltaTwo A) (b : DeltaTwo B) :
    DeltaTwo {n : ℕ | if n.bodd then n.div2 ∈ B else n.div2 ∈ A} := by
  obtain ⟨f, hf, e⟩ := a
  obtain ⟨g, hg, d⟩ := b
  refine ⟨fun n t => cond n.bodd (g n.div2 t) (f n.div2 t), ?_, fun n => ?_⟩
  · exact Computable.cond (Computable.nat_bodd.comp Computable.fst)
      (hg.comp (Computable.nat_div2.comp Computable.fst) Computable.snd)
      (hf.comp (Computable.nat_div2.comp Computable.fst) Computable.snd)
  · obtain ⟨i, hi⟩ := e n.div2
    obtain ⟨j, hj⟩ := d n.div2
    refine ⟨max i j, fun t ht => ?_⟩
    obtain ⟨a', b'⟩ := max_le_iff.mp ht
    cases hn : n.bodd <;> simp [hn, hi t a', hj t b']

lemma splitM (h : ManyOneLE C {n : ℕ | if n.bodd then n.div2 ∈ B else n.div2 ∈ A})
    (b : ∃ i, i ∉ B) (c : ∃ i, i ∉ C) :
    ∃ Y, ManyOneLE Y B ∧ ManyOneLE Y C ∧
      ManyOneLE C {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ A} := by
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨j, hj⟩ := b
  obtain ⟨k, hk⟩ := c
  let Y : Set ℕ := {n | (f n).bodd = true ∧ n ∈ C}
  refine ⟨Y, ⟨_, (Computable.nat_bodd.comp hf).cond (Computable.nat_div2.comp hf)
      (Computable.const j), fun n => ?_⟩,
    ⟨_, (Computable.nat_bodd.comp hf).cond Computable.id
      (Computable.const k), fun n => ?_⟩, ?_⟩
  · cases hn : (f n).bodd <;> simp [Y, hn, hj, e]
  · cases hn : (f n).bodd <;> simp [Y, hn, hk]
  · have he : Computable (Nat.bit false) := Primrec.nat_double.to_comp
    have ho : Computable (Nat.bit true) := Primrec.nat_double_succ.to_comp
    refine ⟨_, (Computable.nat_bodd.comp hf).cond ho (he.comp (Computable.nat_div2.comp hf)),
      fun n => ?_⟩
    cases hn : (f n).bodd <;> simp [Y, hn, e]

lemma escapeStep (a : ManyOneLE X A) (c : ∃ i, i ∉ C)
    (b : ∃ i, i ∉ B)
    (h : ∀ Y, ManyOneLE Y B → ManyOneLE Y X ∨ ManyOneLE B Y)
    (k : ManyOneLE C {n : ℕ | if n.bodd then n.div2 ∈ B else n.div2 ∈ A}) :
    ManyOneLE C A ∨ ManyOneLE B C := by
  obtain ⟨Y, yb, yc, ay⟩ := splitM k b c
  rcases h Y yb with hy | hy
  · exact Or.inl (trM ay (lubM (reflM A) (trM hy a)))
  · exact Or.inr (trM hy yc)

lemma emptyM (a : ∃ i, i ∉ A) : ManyOneLE ∅ A := by
  obtain ⟨i, hi⟩ := a
  exact ⟨_, Computable.const i, fun n => by simp [hi]⟩

lemma dropEmpty (a : ManyOneLE A ∅) : A = ∅ := by
  obtain ⟨f, _, e⟩ := a
  exact Set.eq_empty_of_forall_notMem fun i hi => (e i).mp hi

-- No effective listing is asserted. Encode one chosen approximation per set.
lemma funConstDelta : DeltaTwo ∅ :=
  ⟨fun _ _ => false, Computable.const false, fun x => ⟨0, fun t _ => by simp⟩⟩

lemma coverDelta : ∃ G : ℕ → Set ℕ, (∀ n, DeltaTwo (G n)) ∧
    ∀ A, DeltaTwo A → ∃ n, G n = A := by
  classical
  let S := {A : Set ℕ // DeltaTwo A}
  have spec : ∀ A : S, ∃ f : ℕ → ℕ, Computable f ∧
      ∀ x, ∃ k, ∀ t : ℕ, k ≤ t → (f (Encodable.encode (x,t)) = Encodable.encode true ↔ x ∈ A.val) := by
    intro A
    obtain ⟨p, hp, e⟩ := A.property
    refine ⟨_, Computable.encode.comp (Computable.comp (f := fun z : ℕ × ℕ => p z.1 z.2) hp
      (Computable.ofNat (ℕ × ℕ))), fun x => ?_⟩
    obtain ⟨k, hk⟩ := e x
    refine ⟨k, fun t ht => ?_⟩
    simp only [Denumerable.ofNat_encode, Encodable.encode_injective.eq_iff, hk t ht]
  choose f hf ef using spec
  choose c hc using fun A => Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (hf A))
  have hinj : Function.Injective c := by
    intro A B h
    have eq : f A = f B := by
      funext t
      have he := congrArg (fun i : Nat.Partrec.Code => i.eval t) h
      simp only [hc] at he
      exact Part.some_injective he
    apply Subtype.ext
    ext x
    obtain ⟨i, hi⟩ := ef A x
    obtain ⟨j, hj⟩ := ef B x
    rw [← hi (max i j) (le_max_left ..), ← hj (max i j) (le_max_right ..), eq]
  have : Countable S := hinj.countable
  have : Nonempty S := ⟨⟨∅, funConstDelta⟩⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat S
  refine ⟨fun n => (g n).val, fun n => (g n).property, fun A hA => ?_⟩
  obtain ⟨n, hn⟩ := hg ⟨A,hA⟩
  exact ⟨n, congrArg Subtype.val hn⟩

-- Friedberg's maximal set construction via finite binary membership scores.
-- Compare the treatment of maximal sets in Cenzer and Remmel, Effectively Closed Sets,
-- Theorem 1.11.14. Here we schedule one pair at a time, repeating every pair.
open Nat.Partrec.Code in
lemma scores :
    ∃ w : ℕ × ℕ → ℕ → ℕ, Primrec₂ w ∧
      (∀ a n, w a n < 2^n) ∧
      (∀ s t x n, s ≤ t → w (s,x) n ≤ w (t,x) n) ∧
      (∀ s x y n m, n ≤ m → w (s,x) n < w (s,y) n → w (s,x) m < w (s,y) m) ∧
      ∀ f : ℕ → ℕ, Computable f → ∃ k, ∀ x y,
        (∃ u, ∀ s ≥ u, w (s,x) k = w (s,y) k) → (x ∈ Set.range f ↔ y ∈ Set.range f) := by
  let bit := fun a : ℕ × ℕ => fun i =>
    (evaln a.1 (Denumerable.ofNat Nat.Partrec.Code i) a.2).isSome
  have hb : Primrec₂ bit :=
    Primrec.option_isSome.comp (primrec_evaln.comp
      (((Primrec.fst.comp Primrec.fst).pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.fst)))
  let w : ℕ × ℕ → ℕ → ℕ := fun (a : ℕ × ℕ) (n : ℕ) =>
    Nat.rec 0 (fun i v => cond (bit a i) (2*v+1) (2*v)) n
  have hw : Primrec₂ w :=
    Primrec.nat_rec (α := ℕ × ℕ) (β := ℕ) (Primrec.const 0)
      (g := fun a v => cond (bit a v.1) (2*v.2+1) (2*v.2))
      (Primrec.cond (hb.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_double_succ.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd)))
  have recw (a n) : w a (n+1) = cond (bit a n) (2*w a n+1) (2*w a n) := rfl
  have mono (s t x n) (le : s ≤ t) (h : bit (s,x) n = true) : bit (t,x) n = true := by
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨z,evaln_mono le hz⟩
  refine ⟨w,hw,?_,?_,?_,?_⟩
  · intro a n
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      rw [recw,pow_succ]
      cases bit a n <;> simp only [cond_true,cond_false] <;> omega
  · intro s t x n le
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [recw,recw]
      have h := mono s t x n le
      cases h1 : bit (s,x) n <;> cases h2 : bit (t,x) n <;>
        simp [h1,h2] at h ⊢ <;> omega
  · intro s x y n m le lt
    induction m,le using Nat.le_induction with
    | base => exact lt
    | succ m _ ih =>
      rw [recw,recw]
      cases bit (s,x) m <;> cases bit (s,y) m <;> simp only [cond_true,cond_false] <;> omega
  · intro f hf
    let test := fun x i : ℕ => Part.some (decide (f i = x))
    have testP : Partrec₂ test :=
      Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd) Computable.fst
    obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (Partrec.rfind testP))
    let j := Encodable.encode c
    have dom (x) : x ∈ Set.range f ↔ ∃ s, bit (s,x) j = true := by
      have hx : x ∈ Set.range f ↔ (c.eval x).Dom := by
        rw [hc]
        change _ ↔ (Nat.rfind (test x)).Dom
        refine Iff.trans ?_ (Nat.rfind_dom (p := test x)).symm
        simp [test, Set.mem_range]
      rw [hx,Part.dom_iff_mem]
      constructor
      · rintro ⟨z,hz⟩
        obtain ⟨s,hs⟩ := evaln_complete.mp hz
        exact ⟨s,by simp [bit,j,Option.mem_def.mp hs]⟩
      · rintro ⟨s,hs⟩
        obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨z,evaln_sound (k := s) (by simpa [j,Option.mem_def] using hz)⟩
    refine ⟨j+1,fun x y eq => ?_⟩
    obtain ⟨u,hu⟩ := eq
    have hb' (s) (le : u ≤ s) : bit (s,x) j = bit (s,y) j := by
      have h := hu s le
      rw [recw,recw] at h
      cases h1 : bit (s,x) j <;> cases h2 : bit (s,y) j <;>
        simp [h1,h2] at h ⊢ <;> omega
    rw [dom,dom]
    constructor
    · rintro ⟨s,hs⟩
      exact ⟨max s u,(hb' _ (le_max_right ..)) ▸ mono s _ _ _ (le_max_left ..) hs⟩
    · rintro ⟨s,hs⟩
      exact ⟨max s u,(hb' _ (le_max_right ..)).symm ▸ mono s _ _ _ (le_max_left ..) hs⟩

-- A fair schedule of pairs and a list of deletions, most recent first.
lemma moving (w : ℕ × ℕ → ℕ → ℕ) (hw : Primrec₂ w) :
    ∃ m : ℕ → ℕ → ℕ, Primrec₂ m ∧ (∀ s, StrictMono (m s)) ∧
    (∀ s, ∃ i j : ℕ, i ≤ j ∧
      (i < j → w (s,m s i) i < w (s,m s j) i) ∧
      ∀ n, m (s+1) n = m s (if n < i then n else n + (j-i))) ∧
    (∀ i j t : ℕ, i < j → ∃ s ≥ t,
      w (s,m s i) i < w (s,m s j) i → m (s+1) i = m s j) := by
  let applyMove := fun n : ℕ => fun q : ℕ × ℕ =>
    cond (decide (n < q.1)) n (n + (q.2-q.1))
  have hp : Primrec₂ applyMove :=
    Primrec.cond (Primrec.nat_lt.decide.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      Primrec.fst (Primrec.nat_add.comp Primrec.fst (Primrec.nat_sub.comp
        (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))
  let read := fun l : List (ℕ × ℕ) => fun n => l.foldl applyMove n
  have hr : Primrec₂ read := Primrec.list_foldl (h := fun _ v => applyMove v.1 v.2)
    Primrec.fst Primrec.snd (hp.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  let pair := fun s : ℕ => s.unpair.1.unpair
  have hpa : Primrec pair := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  let move := fun (s : ℕ) (l : List (ℕ × ℕ)) =>
    let a := pair s
    cond (decide (a.1 < a.2))
      (cond (decide (w (s,read l a.1) a.1 < w (s,read l a.2) a.1)) a (0,0)) (0,0)
  have hm : Primrec₂ move := by
    have hi : Primrec (fun z : ℕ × List (ℕ × ℕ) => (pair z.1).1) :=
      Primrec.fst.comp (hpa.comp Primrec.fst)
    have hj : Primrec (fun z : ℕ × List (ℕ × ℕ) => (pair z.1).2) :=
      Primrec.snd.comp (hpa.comp Primrec.fst)
    exact Primrec.cond (Primrec.nat_lt.decide.comp hi hj)
      (Primrec.cond (Primrec.nat_lt.decide.comp
        (hw.comp (Primrec.fst.pair (hr.comp Primrec.snd hi)) hi)
        (hw.comp (Primrec.fst.pair (hr.comp Primrec.snd hj)) hi))
        (hpa.comp Primrec.fst) (Primrec.const _)) (Primrec.const _)
  let l : ℕ → List (ℕ × ℕ) := fun s : ℕ => Nat.rec ([] : List (ℕ × ℕ)) (fun t acc => move t acc :: acc) s
  have hl : Primrec l :=
    (Primrec.nat_rec (α := ℕ) (Primrec.const ([] : List (ℕ × ℕ)))
      (g := fun _ v => move v.1 v.2 :: v.2)
      (Primrec.list_cons.comp (hm.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))).comp
      (Primrec.const 0) Primrec.id
  let m := fun s => read (l s)
  have rule (s : ℕ) (n : ℕ) : m (s+1) n = m s (applyMove n (move s (l s))) := rfl
  have step (s : ℕ) : ∃ i j : ℕ, i ≤ j ∧
      (i < j → w (s,m s i) i < w (s,m s j) i) ∧
      ∀ n, m (s+1) n = m s (if n < i then n else n + (j-i)) := by
    have choose (s) : (move s (l s)).1 ≤ (move s (l s)).2 ∧
        ((move s (l s)).1 < (move s (l s)).2 →
          w (s,m s (move s (l s)).1) (move s (l s)).1 <
          w (s,m s (move s (l s)).2) (move s (l s)).1) := by
      by_cases a : (pair s).1 < (pair s).2
      · by_cases d : w (s,m s (pair s).1) (pair s).1 < w (s,m s (pair s).2) (pair s).1
        · simp only [move, a, m, decide_true, cond_true] at d ⊢
          simp [d,a.le]
        · simp only [m] at d
          simp [move,a,d]
      simp [move,a]
    refine ⟨_,_,(choose s).1,(choose s).2,fun n => ?_⟩
    rw [rule]
    by_cases h : n < (move s (l s)).1 <;> simp [applyMove,h]
  refine ⟨m,hr.comp (hl.comp Primrec.fst) Primrec.snd,?_,step,?_⟩
  · intro s
    induction s with
    | zero => exact fun _ _ h => h
    | succ s ih =>
      obtain ⟨i,j,ij,_,eq⟩ := step s
      intro a b h
      rw [eq,eq]
      apply ih
      split_ifs <;> omega
  · intro i j t lt
    let s := Nat.pair (Nat.pair i j) t
    have eq : pair s = (i,j) := by simp [pair,s]
    refine ⟨s,Nat.right_le_pair _ _,fun h => ?_⟩
    have he : move s (l s) = (i,j) := by
      change w (s,read (l s) i) i < w (s,read (l s) j) i at h
      simp [move,eq,lt,h]
    rw [rule, he]
    simp [applyMove, Nat.add_sub_of_le lt.le]

lemma stabilizes (a : ℕ → ℕ) (k b : ℕ) (ub : ∀ i, a i < b)
    (mono : ∀ i ≥ k, a i ≤ a (i+1)) :
    ∃ t ≥ k, ∀ s ≥ t, a s = a t := by
  classical
  let P := fun n => ∃ i ≥ k, a i = n
  obtain ⟨t,ht,e⟩ := Nat.findGreatest_spec (P := P) (n := b) (ub k).le
    (show P (a k) from ⟨k,le_rfl,rfl⟩)
  refine ⟨t,ht,fun s hs => le_antisymm ?_ ?_⟩
  · rw [e]
    exact Nat.le_findGreatest (ub s).le ⟨s,le_trans ht hs,rfl⟩
  induction s,hs using Nat.le_induction with
  | base => exact le_rfl
  | succ n le ih => exact le_trans ih (mono n (le_trans ht le))

-- After earlier positions stabilize, each move here strictly improves a bounded score.
lemma limits (w : ℕ × ℕ → ℕ → ℕ)
    (ub : ∀ a n, w a n < 2^n) (mono : ∀ s t x n, s ≤ t → w (s,x) n ≤ w (t,x) n)
    (m : ℕ → ℕ → ℕ) (ms : ∀ s, StrictMono (m s))
    (step : ∀ s, ∃ i j : ℕ, i ≤ j ∧
      (i < j → w (s,m s i) i < w (s,m s j) i) ∧
      ∀ n, m (s+1) n = m s (if n < i then n else n + (j-i))) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ n, ∃ u, ∀ s ≥ u, ∀ i ≤ n, m s i = a i := by
  have finite (n) : ∃ t, ∀ s ≥ t, ∀ i < n, m s i = m t i := by
    induction n with
    | zero => exact ⟨0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      let sc := fun s => w (s,m s n) n
      have improve (s) (hs : k ≤ s) : m (s+1) n = m s n ∨ sc s < sc (s+1) := by
        obtain ⟨i,j,ij,cmp,eq⟩ := step s
        rcases ij.eq_or_lt with h|h
        · left
          rw [eq,h]
          simp
        rcases lt_trichotomy n i with lt|e|gt
        · left
          rw [eq,if_pos lt]
        · right
          subst i
          apply lt_of_lt_of_le (cmp h)
          change w (s,m s j) n ≤ w (s+1,m (s+1) n) n
          rw [eq,if_neg (lt_irrefl _),Nat.add_sub_of_le ij]
          exact mono _ _ _ _ (Nat.le_succ _)
        · have he := (hk _ (Nat.le.step hs) i gt).trans (hk s hs i gt).symm
          rw [eq] at he
          have := (ms s).injective he
          split_ifs at this <;> omega
      have sm (s) (hs : k ≤ s) : sc s ≤ sc (s+1) := by
        rcases improve s hs with h|h
        · unfold sc
          rw [h]
          exact mono _ _ _ _ (Nat.le_succ _)
        exact h.le
      obtain ⟨t,kt,ht⟩ := stabilizes sc k (2^n) (fun i => ub _ _) sm
      refine ⟨t,fun s hs i hi => ?_⟩
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with h|h
      · subst i
        induction s,hs using Nat.le_induction with
        | base => rfl
        | succ s hs ih =>
          rcases improve s (le_trans kt hs) with e|e
          · exact e.trans ih
          rw [ht _ hs,ht _ (Nat.le.step hs)] at e
          exact (lt_irrefl _ e).elim
      exact (hk _ (le_trans kt hs) _ h).trans (hk _ kt _ h).symm
  choose t ht using finite
  let a := fun n => m (t (n+1)) n
  have all (n) : ∃ u, ∀ s ≥ u, ∀ i ≤ n, m s i = a i := by
    refine ⟨t (n+1),fun s hs i hi => ?_⟩
    let v := max s (t (i+1))
    have vs : s ≤ v := le_max_left ..
    have vi : t (i+1) ≤ v := le_max_right ..
    exact ((ht (n+1) s hs i (Nat.lt_succ_of_le hi)).trans
      (ht (n+1) v (le_trans hs vs) i (Nat.lt_succ_of_le hi)).symm).trans (ht (i+1) v vi i (Nat.lt_succ_self _))
  refine ⟨a,?_,all⟩
  intro i j h
  obtain ⟨s,hs⟩ := all j
  rw [← hs _ le_rfl i h.le,← hs _ le_rfl j le_rfl]
  exact ms _ h

-- Check whether a number still occurs among the first n+1 positions.
lemma imageTest (m : ℕ → ℕ → ℕ) (hm : Primrec₂ m) :
    ∃ p : ℕ → ℕ → Bool, Computable₂ p ∧
      ∀ n s, p n s = true ↔ ∃ i ≤ n, m s i = n := by
  let q : ℕ × ℕ → ℕ → Bool := fun a : ℕ × ℕ => fun k =>
    Nat.rec false (fun i v => cond (decide (m a.2 i = a.1)) true v) k
  have h : Primrec₂ q :=
    Primrec.nat_rec (α := ℕ × ℕ) (β := Bool) (Primrec.const false)
      (g := fun a v => cond (decide (m a.2 v.1 = a.1)) true v.2)
      (Primrec.cond (Primrec.eq.decide.comp
        (hm.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst))
        (Primrec.const true) (Primrec.snd.comp Primrec.snd))
  have he (n s k) : q (n,s) k = true ↔ ∃ i < k, m s i = n := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      change cond (decide (m s k = n)) true (q (n,s) k) = true ↔ _
      by_cases eq : m s k = n
      · exact iff_of_true (by simp [eq]) ⟨k,Nat.lt_succ_self _,eq⟩
      simp only [eq, decide_false, cond_false, ih]
      constructor
      · rintro ⟨i,lt,h'⟩
        exact ⟨i,lt.trans (Nat.lt_succ_self _),h'⟩
      rintro ⟨i,lt,h'⟩
      exact ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun e => eq (e ▸ h')),h'⟩
  exact ⟨fun n s => q (n,s) (n+1), (h.comp Primrec.id (Primrec.succ.comp Primrec.fst)).to_comp,
    fun n s => by simpa only [Nat.lt_succ_iff] using he n s (n+1)⟩

-- On final positions each fixed prefix score eventually decreases weakly, then settles.
lemma cohesiveLimit (w : ℕ × ℕ → ℕ → ℕ)
    (ub : ∀ a n, w a n < 2^n) (mono : ∀ s t x n, s ≤ t → w (s,x) n ≤ w (t,x) n)
    (grow : ∀ s x y n m, n ≤ m → w (s,x) n < w (s,y) n → w (s,x) m < w (s,y) m)
    (sep : ∀ f : ℕ → ℕ, Computable f → ∃ k, ∀ x y,
        (∃ u, ∀ s ≥ u, w (s,x) k = w (s,y) k) → (x ∈ Set.range f ↔ y ∈ Set.range f))
    (m : ℕ → ℕ → ℕ)
    (fair : ∀ i j t : ℕ, i < j → ∃ s ≥ t,
      w (s,m s i) i < w (s,m s j) i → m (s+1) i = m s j)
    (a : ℕ → ℕ) (ha : StrictMono a) (lim : ∀ n, ∃ u, ∀ s ≥ u, ∀ i ≤ n, m s i = a i)
    (f : ℕ → ℕ) (hf : Computable f) :
    ∃ N, ∀ j ≥ N, a j ∈ Set.range f ↔ a N ∈ Set.range f := by
  classical
  obtain ⟨k,hk⟩ := sep f hf
  choose t _ ht using fun i => stabilizes (fun s => w (s,a i) k) 0 (2^k) (fun s => ub _ _)
    (fun s _ => mono s (s+1) _ _ (Nat.le_succ _))
  let v := fun i => w (t i,a i) k
  have dec (i j : ℕ) (hi : k ≤ i) (lt : i < j) : v j ≤ v i := by
    by_contra! h
    obtain ⟨b,hb⟩ := lim j
    obtain ⟨s,hs,eq⟩ := fair i j (max b (max (t i) (t j))) lt
    obtain ⟨bs,ts⟩ := max_le_iff.mp hs
    obtain ⟨is',js⟩ := max_le_iff.mp ts
    have h' : w (s,m s i) i < w (s,m s j) i := by
      rw [hb s bs i lt.le,hb s bs j le_rfl]
      apply grow s _ _ k i hi
      rw [ht i s is',ht j s js]
      exact h
    have bad := eq h'
    rw [hb _ (Nat.le.step bs) _ lt.le,hb _ bs j le_rfl] at bad
    exact lt.ne (ha.injective bad)
  have ex : ∃ n, ∃ i ≥ k, v i = n := ⟨_,k,le_rfl,rfl⟩
  obtain ⟨i,hi,eq⟩ := Nat.find_spec ex
  refine ⟨i,fun j hj => hk _ _ ?_⟩
  have eq' : v j = v i := by
    rcases hj.eq_or_lt with e|e
    · rw [e]
    apply le_antisymm (dec _ _ hi e)
    rw [eq]
    exact Nat.find_min' ex ⟨j,le_trans hi hj,rfl⟩
  refine ⟨max (t j) (t i),fun s hs => ?_⟩
  obtain ⟨sj,si⟩ := max_le_iff.mp hs
  rw [ht j s sj,ht i s si]
  exact eq'

lemma friedberg :
  ∃ p : ℕ → ℕ → Bool, Computable₂ p ∧
    (∀ n, (∀ t, p n t = true) ∨ ∃ k, ∀ t ≥ k, p n t = false) ∧
    (∀ k, ∃ n ≥ k, ∀ t, p n t = true) ∧
    ∀ f : ℕ → ℕ, Computable f → ∃ k : ℕ,
      (∀ n ≥ k, (∀ t, p n t = true) → n ∉ Set.range f) ∨
      (∀ n ≥ k, (∀ t, p n t = true) → n ∈ Set.range f) := by
  classical
  obtain ⟨w,hw,ub,mono,grow,sep⟩ := scores
  obtain ⟨m,hm,ms,step,fair⟩ := moving w hw
  obtain ⟨a,ha,lim⟩ := limits w ub mono m ms step
  obtain ⟨p,hp,spec⟩ := imageTest m hm
  have before (n s t) (le : s ≤ t) (ht : p n t = true) : p n s = true := by
    induction t,le using Nat.le_induction with
    | base => exact ht
    | succ t _ ih =>
      obtain ⟨i,hi,eq⟩ := (spec n (t+1)).mp ht
      obtain ⟨u,v,_,_,e⟩ := step t
      rw [e] at eq
      exact ih ((spec n t).mpr ⟨_,eq ▸ (ms t).id_le _,eq⟩)
  have eq (n) : (∀ s, p n s = true) ↔ n ∈ Set.range a := by
    constructor
    · intro h
      obtain ⟨s,hs⟩ := lim n
      obtain ⟨i,hi,e⟩ := (spec n s).mp (h s)
      exact ⟨i,(hs s le_rfl i hi).symm.trans e⟩
    rintro ⟨i,rfl⟩ t
    obtain ⟨s,hs⟩ := lim i
    exact before _ _ (max t s) (le_max_left ..)
      ((spec _ _).mpr ⟨i,ha.id_le i,hs _ (le_max_right ..) i le_rfl⟩)
  refine ⟨p,hp,?_,fun k => ⟨a k,ha.id_le k,(eq _).mpr ⟨k,rfl⟩⟩,?_⟩
  · intro n
    by_cases h : ∀ t, p n t = true
    · exact .inl h
    push Not at h
    obtain ⟨s,hs⟩ := h
    right
    exact ⟨s,fun t le => Bool.eq_false_iff.mpr fun ht => hs (before n s t le ht)⟩
  intro f hf
  obtain ⟨i,hi⟩ := cohesiveLimit w ub mono grow sep m fair a ha lim f hf
  refine ⟨a i,?_⟩
  by_cases h : a i ∈ Set.range f
  · right
    intro n le hn
    obtain ⟨j,rfl⟩ := (eq n).mp hn
    exact (hi j (ha.le_iff_le.mp le)).mpr h
  left
  intro n le hn
  obtain ⟨j,rfl⟩ := (eq n).mp hn
  exact fun v => h ((hi j (ha.le_iff_le.mp le)).mp v)

-- Preimages of a coloring of a cohesive support.
lemma patch (f g : ℕ → ℕ) (hf : Computable f) (hg : Computable g)
    (b : ∃ i, i ∈ B) (d : ∃ i, i ∉ B) (k : ℕ)
    (h : ∀ n, k ≤ f n → (f n ∈ A ↔ g n ∈ B)) :
    ManyOneLE {n | f n ∈ A} B := by
  induction k generalizing g with
  | zero => exact ⟨g, hg, fun n => h n (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ : ∃ v, k ∈ A ↔ v ∈ B := by
      by_cases hk : k ∈ A
      · obtain ⟨i,hi⟩ := b
        exact ⟨i, iff_of_true hk hi⟩
      obtain ⟨i,hi⟩ := d
      exact ⟨i, iff_of_false hk hi⟩
    apply ih _ (Computable.cond (Primrec.eq.decide.to_comp.comp hf (Computable.const k))
      (Computable.const v) hg)
    intro n hn
    rcases hn.eq_or_lt with he|he
    · simp [← he, hv]
    · simp [ne_of_gt he, h n he]

lemma supportMinimal (p : ℕ → ℕ → Bool) (hp : Computable₂ p)
    (cut : ∀ f : ℕ → ℕ, Computable f → ∃ k : ℕ,
      (∀ n ≥ k, (∀ t, p n t = true) → n ∉ Set.range f) ∨
      (∀ n ≥ k, (∀ t, p n t = true) → n ∈ Set.range f))
    (supp : ∀ n ∈ D, ∀ t, p n t = true)
    (xb : ∃ i, i ∈ X) (xd : ∃ i, i ∉ X)
    (h : ManyOneLE Y D) : ManyOneLE Y X ∨ ManyOneLE D Y := by
  obtain ⟨f,hf,e⟩ := h
  have he : Y = {n | f n ∈ D} := Set.ext e
  obtain ⟨k,hk|hk⟩ := cut f hf
  · left
    obtain ⟨j,hj⟩ := xd
    rw [he]
    refine patch f _ hf (Computable.const j) xb ⟨j,hj⟩ k (fun n hn => ?_)
    exact iff_of_false (fun h => hk _ hn (supp _ h) ⟨n,rfl⟩) hj
  by_cases yp : ∃ i, i ∈ Y
  case neg =>
    left
    obtain ⟨j,hj⟩ := xd
    exact ⟨_, Computable.const j, fun n => iff_of_false (fun h => yp ⟨n,h⟩) hj⟩
  by_cases yn : ∃ i, i ∉ Y
  case neg =>
    left
    obtain ⟨j,hj⟩ := xb
    exact ⟨_, Computable.const j, fun n => iff_of_true (by by_contra h; exact yn ⟨n,h⟩) hj⟩
  right
  obtain ⟨j,hj⟩ := yn
  let test := fun n t : ℕ =>
    cond (decide (n < k)) true (cond (decide (f t = n)) true (cond (p n t) false true))
  have ht : Computable₂ test :=
    Computable.cond (Primrec.nat_lt.decide.to_comp.comp Computable.fst (Computable.const k))
      (Computable.const true)
      (Computable.cond (Primrec.eq.decide.to_comp.comp (hf.comp Computable.snd) Computable.fst)
        (Computable.const true) (Computable.cond hp (Computable.const false) (Computable.const true)))
  have ex : ∀ n, ∃ t, test n t = true := by
    intro n
    by_cases hn : n < k
    · exact ⟨0, by simp [test,hn]⟩
    by_cases h : ∀ t, p n t = true
    · obtain ⟨t,et⟩ := hk n (le_of_not_gt hn) h
      exact ⟨t, by simp [test, et]⟩
    push Not at h
    obtain ⟨t,et⟩ := h
    refine ⟨t, ?_⟩
    by_cases eq : f t = n <;> simp [test, eq, et, hn]
  let u := fun n => Nat.find (ex n)
  have hu : Computable u := Computable.find (P := fun n t => test n t = true)
    (Computable.computablePred (Primrec.eq.decide.to_comp.comp ht (Computable.const true))) ex
  have hyes : ∀ n ≥ k, n ∈ D → f (u n) = n := by
    intro n hn h
    have eq : test n (u n) = true := Nat.find_spec (ex n)
    by_contra hne
    simp [test,not_lt.mpr hn,hne,supp n h] at eq
  change ManyOneLE {n | id n ∈ D} Y
  refine patch (A := D) id _ Computable.id (Computable.cond
    (Primrec.eq.decide.to_comp.comp (hf.comp hu) Computable.id) hu (Computable.const j))
    yp ⟨j,hj⟩ k ?_
  intro n hn
  by_cases hfn : f (u n) = n
  · simp [e, hfn]
  · have hd : n ∉ D := fun h => hfn (hyes n hn h)
    simp [hfn,hj,hd]

-- Number the surviving positions by counting their predecessors.

lemma tallySpec (s : ℕ → Bool) (hs : ∀ k, ∃ n ≥ k, s n = true) (i : ℕ) :
    let tally (f : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun i v => cond (f i) (v+1) v) n
    ∃ n, s n = true ∧ tally s n = i := by
  intro tally
  classical
  have nextHit (k : ℕ) : ∃ n, s n = true ∧ tally s n = tally s k := by
    let m := Nat.find (hs k)
    have hm : k ≤ m ∧ s m = true := Nat.find_spec (hs k)
    have sub : ∀ n, k ≤ n → n ≤ m → tally s n = tally s k := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ n hn ih =>
        intro hn'
        have h' : s n ≠ true := fun h => Nat.find_min (hs k) hn' ⟨hn, h⟩
        change cond (s n) (tally s n + 1) (tally s n) = _
        simp [h',ih (Nat.le_of_succ_le hn')]
    exact ⟨m,hm.2,sub m hm.1 le_rfl⟩
  induction i with
  | zero => exact nextHit 0
  | succ i ih =>
    obtain ⟨n,hn,en⟩ := ih
    change tally s n = i at en
    obtain ⟨m,hm,em⟩ := nextHit (n+1)
    refine ⟨m,hm,em.trans ?_⟩
    change cond (s n) (tally s n + 1) (tally s n) = _
    simp [hn,en]

lemma tallyLimit (p : ℕ → ℕ → Bool) (s : ℕ → Bool)
    (h : ∀ n, ∃ k, ∀ t ≥ k, p n t = s n) (n : ℕ) :
    let tally (f : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun i v => cond (f i) (v+1) v) n
    ∃ k, ∀ t ≥ k, tally (fun i => p i t) n = tally s n := by
  intro tally
  induction n with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := h n
    refine ⟨max i j, fun t ht => ?_⟩
    obtain ⟨a,b⟩ := max_le_iff.mp ht
    change cond (p n t) (tally (fun i => p i t) n + 1) (tally (fun i => p i t) n) =
      cond (s n) (tally s n + 1) (tally s n)
    change ∀ t ≥ i, tally (fun x => p x t) n = tally s n at hi
    rw [hi t a,hj t b]

lemma tallyComp (p : ℕ → ℕ → Bool) (hp : Computable₂ p) :
    let tally (f : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun i v => cond (f i) (v+1) v) n
    Computable₂ (fun n t => tally (fun i => p i t) n) := by
  intro tally
  have h : Computable₂ (fun a : ℕ × ℕ => fun v : ℕ × ℕ =>
      cond (p v.1 a.2) (v.2+1) v.2) :=
    Computable.cond (hp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst))
      (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  exact Computable.nat_rec Computable.fst (Computable.const 0) h

open Nat.Partrec.Code in
lemma diagonal (p : ℕ → ℕ → Bool) (hp : Computable₂ p)
    (stab : ∀ n, (∀ t, p n t = true) ∨ ∃ k, ∀ t ≥ k, p n t = false)
    (hi : ∀ k, ∃ n ≥ k, ∀ t, p n t = true)
    (a : DeltaTwo A) :
    ∃ D, DeltaTwo D ∧ (∀ n ∈ D, ∀ t, p n t = true) ∧ ¬ManyOneLE D A := by
  let tally := (fun (f : ℕ → Bool) (n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun i v => cond (f i) (v+1) v) n)
  classical
  obtain ⟨u, hu, eu⟩ := a
  let s := fun n => decide (∀ t, p n t = true)
  have hs : ∀ n, ∃ k, ∀ t ≥ k, p n t = s n := by
    intro n
    rcases stab n with h|⟨k,h⟩
    · exact ⟨0, fun t _ => by simp [s,h]⟩
    have hn : ¬∀ t, p n t = true := fun w => by simpa [h k le_rfl] using w k
    exact ⟨k,fun t ht => by simp [s,hn,h t ht]⟩
  let c := fun n => Denumerable.ofNat Nat.Partrec.Code (tally s n)
  let D := {n | s n = true ∧ ∃ y ∈ (c n).eval n, y ∉ A}
  refine ⟨D, ?_, fun n h => of_decide_eq_true h.1, ?_⟩
  · let v := fun n t => evaln t (Denumerable.ofNat Nat.Partrec.Code (tally (fun i => p i t) n)) n
    have hv : Computable₂ v := primrec_evaln.to_comp.comp ((Computable.snd.pair
      ((Computable.ofNat Nat.Partrec.Code).comp (tallyComp p hp))).pair Computable.fst)
    let b := fun n t => cond (p n t)
      (((v n t).map (fun y => cond (u y t) false true)).getD false) false
    have hb : Computable₂ b := by
      have hh : Computable₂ (fun r : ℕ × ℕ => fun y =>
          cond (u y r.2) false true) :=
        Computable.cond (hu.comp Computable.snd (Computable.snd.comp Computable.fst))
          (Computable.const false) (Computable.const true)
      exact Computable.cond hp ((Computable.option_map hv hh).option_getD
        (Computable.const false)) (Computable.const false)
    refine ⟨b,hb,fun n => ?_⟩
    obtain ⟨i,hi'⟩ := hs n
    obtain ⟨j,hj⟩ := tallyLimit p s hs n
    change ∀ t ≥ j, tally (fun x => p x t) n = tally s n at hj
    have hvt : ∀ t ≥ j, v n t = evaln t (c n) n := by
      intro t ht
      simp only [v,c,hj t ht]
    by_cases hex : ∃ y, y ∈ (c n).eval n
    · obtain ⟨y,hy⟩ := hex
      obtain ⟨l,hl⟩ := evaln_complete.mp hy
      obtain ⟨m,hm⟩ := eu y
      have he : n ∈ D ↔ s n = true ∧ y ∉ A := by
        refine ⟨fun h => ⟨h.1,?_⟩, fun h => ⟨h.1,y,hy,h.2⟩⟩
        obtain ⟨z,hz,ez⟩ := h.2
        rwa [Part.mem_unique hy hz]
      refine ⟨max (max i j) (max l m), fun t ht => ?_⟩
      obtain ⟨hij,hlm⟩ := max_le_iff.mp ht
      obtain ⟨it,jt⟩ := max_le_iff.mp hij
      obtain ⟨lt',mt⟩ := max_le_iff.mp hlm
      have ht' : v n t = some y := (hvt t jt).trans (evaln_mono lt' hl)
      rw [he, ← hm t mt]
      cases se : s n <;> cases ue : u y t <;> simp [b,ht',hi' t it,se,ue]
    · refine ⟨j,fun t ht => ?_⟩
      have hn : v n t = none := by
        rw [hvt t ht]
        cases h : evaln t (c n) n with
        | none => rfl
        | some y => exact (hex ⟨y,evaln_sound h⟩).elim
      have hd : n ∉ D := fun h => hex ⟨h.2.choose,h.2.choose_spec.1⟩
      cases h : p n t <;> simp [b,hn,h,hd]
  · rintro ⟨f,hf,e⟩
    obtain ⟨z,hz⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
    have ss : ∀ k, ∃ n ≥ k, s n = true := by
      intro k
      obtain ⟨n,hn,en⟩ := hi k
      exact ⟨n,hn,decide_eq_true en⟩
    obtain ⟨n, hn, en⟩ := tallySpec s ss (Encodable.encode z)
    change tally s n = Encodable.encode z at en
    have hc : c n = z := by simp [c,en]
    have h : f n ∈ (c n).eval n := by rw [hc,hz]; exact Part.mem_some _
    have no : f n ∉ A := by
      intro ha
      obtain ⟨y,hy,ey⟩ := ((e n).mpr ha).2
      exact ey ((Part.mem_unique h hy) ▸ ha)
    exact no ((e n).mp ⟨hn, f n,h,no⟩)

-- Avoid the preceding stage joined with the cap, and the next candidate bound.
lemma makeStages (p : ℕ → ℕ → Bool) (hp : Computable₂ p)
    (stab : ∀ n, (∀ t, p n t = true) ∨ ∃ k, ∀ t ≥ k, p n t = false)
    (hi : ∀ k, ∃ n ≥ k, ∀ t, p n t = true)
    (cut : ∀ f : ℕ → ℕ, Computable f → ∃ k : ℕ,
      (∀ n ≥ k, (∀ t, p n t = true) → n ∉ Set.range f) ∨
      (∀ n ≥ k, (∀ t, p n t = true) → n ∈ Set.range f))
    (d : DeltaTwo D) (dw : ManyOneLE D X) (w : DeltaTwo X)
    (dp : ∃ i, i ∈ D) (dn : ∃ i, i ∉ D)
    (G : ℕ → Set ℕ) (hg : ∀ n, DeltaTwo (G n)) :
    let mix := (fun X Y : Set ℕ => {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ X})
    ∃ V : ℕ → Set ℕ, V 0 = D ∧ (∀ i, DeltaTwo (V i)) ∧
      ∀ i, ManyOneLE (V i) (V (i+1)) ∧
        (¬ManyOneLE (V (i+1)) (mix X (V i))) ∧ (¬ManyOneLE (V (i+1)) (G i)) ∧
        ∀ Y C, ManyOneLE D Y → ManyOneLE (V i) Y → (∃ n, n ∉ C) →
          ManyOneLE C (mix Y (V (i+1))) → ManyOneLE C Y ∨ ManyOneLE (V (i+1)) (mix Y C) := by
  intro mix
  classical
  let S := {A : Set ℕ // DeltaTwo A}
  have step (i : ℕ) (a : S) :
      ∃ b : S, ManyOneLE a.val b.val ∧
        (¬ManyOneLE b.val (mix X a.val)) ∧ (¬ManyOneLE b.val (G i)) ∧
        ∀ Y C, ManyOneLE D Y → ManyOneLE a.val Y → (∃ n, n ∉ C) →
          ManyOneLE C (mix Y b.val) → ManyOneLE C Y ∨ ManyOneLE b.val (mix Y C) := by
    let T := mix (mix X a.val) (G i)
    obtain ⟨B,b,hB,ne⟩ := diagonal p hp stab hi (deltaMix (deltaMix w a.property) (hg i))
    have bt : ManyOneLE D T := trM dw (trM (leftM _ _) (leftM _ _))
    have bn : ∃ n, n ∉ B := by
      by_contra no
      obtain ⟨v,hv⟩ := posM bt dp
      exact ne ⟨_,Computable.const v,fun n =>
        iff_of_true (by by_contra h; exact no ⟨n,h⟩) hv⟩
    refine ⟨⟨mix a.val B,deltaMix a.property b⟩,leftM _ _,
      fun e => ne (trM (rightM _ _) (trM e (leftM _ _))),
      fun e => ne (trM (rightM _ _) (trM e (rightM _ _))),?_⟩
    intro Y C dy ay cn cy
    have cy' := trM cy (lubM (leftM Y B) (lubM (trM ay (leftM Y B)) (rightM Y B)))
    rcases escapeStep dy cn bn (fun _ => supportMinimal p hp cut hB dp dn) cy' with h|h
    · exact Or.inl h
    exact Or.inr (lubM (trM ay (leftM _ _)) (trM h (rightM _ _)))
  choose nextV hn using step
  let v : ℕ → S := Nat.rec ⟨D,d⟩ nextV
  exact ⟨fun i => (v i).val, rfl, fun i => (v i).property, fun i => hn i (v i)⟩

-- Copies at different stages have the product order and exact vertical covers.
lemma grid {L : Type} [LinearOrder L] (z : L) (hz : ∀ x, z ≤ x)
    (P : L → Set ℕ) (W : Set ℕ) (sub : ∀ x, ManyOneLE (P x) W)
    (ord : ∀ x y, ManyOneLE (P x) (P y) ↔ x ≤ y)
    (pp : ∃ i, i ∈ P z) (pn : ∃ i, i ∉ P z)
    (ideal : ∀ x A, (∃ i, i ∈ A) → (∃ i, i ∉ A) → ManyOneLE A (P x) →
      ∃ y, ManyOneLE A (P y) ∧ ManyOneLE (P y) A)
    (V : ℕ → Set ℕ) (v0 : V 0 = P z)
    (G : ℕ → Set ℕ)
    (step : let mix := (fun X Y : Set ℕ => {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ X})
      ∀ i, ManyOneLE (V i) (V (i+1)) ∧
        (¬ManyOneLE (V (i+1)) (mix W (V i))) ∧ (¬ManyOneLE (V (i+1)) (G i)) ∧
        ∀ Y C, ManyOneLE (P z) Y → ManyOneLE (V i) Y → (∃ n, n ∉ C) →
          ManyOneLE C (mix Y (V (i+1))) → ManyOneLE C Y ∨ ManyOneLE (V (i+1)) (mix Y C)) :
    let mix := (fun X Y : Set ℕ => {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ X})
    let F := fun x n => mix (P x) (V n)
    (∀ x i y j, ManyOneLE (F x i) (F y j) ↔ x ≤ y ∧ i ≤ j) ∧
    (∀ x i A, ManyOneLE (F x i) A → ManyOneLE A (F x (i+1)) →
      ManyOneLE A (F x i) ∨ ManyOneLE (F x (i+1)) A) ∧
    (∀ x i A, ManyOneLE (V i) A → ManyOneLE A (F x i) →
      ∃ y, ManyOneLE A (F y i) ∧ ManyOneLE (F y i) A) := by
  intro mix F
  have vm {i j : ℕ} (h : i ≤ j) : ManyOneLE (V i) (V j) := by
    induction j,h using Nat.le_induction with
    | base => exact reflM _
    | succ j _ ih => exact trM ih (step j).1
  have botP (x) := (ord z x).mpr (hz x)
  have botV (i) : ManyOneLE (P z) (V i) := v0 ▸ vm (Nat.zero_le i)
  have negP (x) := negM (botP x) pn
  have negF (x i) := negM (leftM (P x) (V i)) (negP x)
  have cancel (x y : L) (j : ℕ) (h : ManyOneLE (P x) (F y j)) : x ≤ y := by
    induction j with
    | zero =>
      apply (ord x y).mp
      exact trM h (lubM (reflM _) (v0.symm ▸ botP y))
    | succ j ih =>
      have d : ManyOneLE (F y j) (mix W (V j)) := lubM (trM (sub y) (leftM _ _)) (rightM _ _)
      have k := (step j).2.2.2 (F y j) (P x) (trM (botP y) (leftM _ _)) (rightM _ _)
        (negP x) (trM h (lubM (trM (leftM _ _) (leftM _ _)) (rightM _ _)))
      rcases k with h'|h'
      · exact ih h'
      exact ((step j).2.1 (trM h' (lubM d (trM (sub x) (leftM _ _))))).elim
  refine ⟨?_,?_,?_⟩
  · intro x i y j
    constructor
    · intro h
      refine ⟨cancel x y j (trM (leftM _ _) h),le_of_not_gt fun hj => ?_⟩
      exact (step j).2.1 (trM (vm hj) (trM (rightM _ _) (trM h
        (lubM (trM (sub y) (leftM _ _)) (rightM _ _)))))
    · rintro ⟨h,k⟩
      exact lubM (trM ((ord x y).mpr h) (leftM _ _)) (trM (vm k) (rightM _ _))
  · intro x i A ha hb
    have k := (step i).2.2.2 (F x i) A (trM (botP x) (leftM _ _)) (rightM _ _)
      (negM ha (negF x i)) (trM hb (lubM (trM (leftM _ _) (leftM _ _)) (rightM _ _)))
    rcases k with h|h
    · exact Or.inl h
    exact Or.inr (lubM (trM (leftM _ _) ha) (trM h (lubM ha (reflM _))))
  · intro x i A ha hb
    have az := trM (botV i) ha
    obtain ⟨Y, yx, ya, ay⟩ := splitM (trM hb (lubM (rightM _ _) (leftM _ _)))
      (negP x) (negM az pn)
    obtain ⟨y,hy,ky⟩ := ideal x (mix (P z) Y) (posM (leftM _ _) pp) (negM (leftM _ _) pn)
      (lubM (botP x) yx)
    exact ⟨y,trM ay (lubM (rightM _ _) (trM (rightM _ _) (trM hy (leftM _ _)))),
      lubM (trM ky (lubM az ya)) ha⟩

-- Take the first upper bound among the lower copies of the marked points.
lemma saturated {L : Type} [LinearOrder L] (z : L)
    (P : L → Set ℕ)
    (bottom : ∀ A : Set ℕ, (∃ i, i ∈ A) → (∃ i, i ∉ A) → ManyOneLE (P z) A)
    (V : ℕ → Set ℕ) (v0 : V 0 = P z)
    (G : ℕ → Set ℕ) (hall : ∀ A, DeltaTwo A → ∃ n, G n = A)
    (avoid : ∀ i, ¬ManyOneLE (V (i+1)) (G i))
    (t : ℕ → L) (mt : StrictMono t)
    (s : L → ℕ) (hs : ∀ x i, s x ≤ i ↔ x < t i)
    (gridProp : let mix := (fun X Y : Set ℕ => {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ X})
      let F := fun x n => mix (P x) (V n)
      (∀ x i y j, ManyOneLE (F x i) (F y j) ↔ x ≤ y ∧ i ≤ j) ∧
      (∀ x i A, ManyOneLE (F x i) A → ManyOneLE A (F x (i+1)) →
        ManyOneLE A (F x i) ∨ ManyOneLE (F x (i+1)) A) ∧
      (∀ x i A, ManyOneLE (V i) A → ManyOneLE A (F x i) →
        ∃ y, ManyOneLE A (F y i) ∧ ManyOneLE (F y i) A))
    (C : Set (Set ℕ)) (mem : let mix := (fun X Y : Set ℕ => {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ X})
      ∀ A, A ∈ C ↔ A = ∅ ∨
      (∃ x, mix (P x) (V (s x)) = A) ∨ (∃ i, mix (P (t i)) (V i) = A))
    (A : Set ℕ) (da : DeltaTwo A)
    (cmp : ∀ B ∈ C, ManyOneLE A B ∨ ManyOneLE B A) :
    ∃ B ∈ C, ManyOneLE A B ∧ ManyOneLE B A := by
  let mix := (fun X Y : Set ℕ => {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ X})
  classical
  let F := fun x n => mix (P x) (V n)
  obtain ⟨ord,cover,proj⟩ := gridProp
  have memT (i) : F (t i) i ∈ C := (mem _).mpr (.inr (.inr ⟨i,rfl⟩))
  have st (i) : s (t i) = i+1 := by
    apply le_antisymm ((hs _ _).mpr (mt (Nat.lt_succ_self i)))
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h => (lt_irrefl _ ((hs _ _).mp h)))
  have memS (i) : F (t i) (i+1) ∈ C :=
    (mem _).mpr (.inr (.inl ⟨t i, by rw [st]⟩))
  have e0 : ∅ ∈ C := (mem _).mpr (.inl rfl)
  have neA : ∃ i, i ∉ A := by
    rcases cmp _ e0 with h|h
    · rw [dropEmpty h]
      exact ⟨0,by simp⟩
    exact negM h ⟨0,by simp⟩
  by_cases a : ∃ i, i ∈ A
  case neg =>
    exact ⟨∅,e0,⟨_,Computable.const 0,fun n => iff_of_false (fun h => a ⟨n,h⟩)
      (by simp)⟩,emptyM neA⟩
  have vz : ManyOneLE (V 0) A := by rw [v0]; exact bottom A a neA
  have hit : ∃ i, ManyOneLE A (F (t i) i) := by
    obtain ⟨i,rfl'⟩ := hall A da
    rcases cmp _ (memS i) with h|h
    · exact ⟨i+1,trM h ((ord _ _ _ _).mpr ⟨(mt (Nat.lt_succ_self _)).le,le_rfl⟩)⟩
    exact (avoid i (rfl'.symm ▸ trM (rightM _ _) h)).elim
  let i := Nat.find hit
  have cap : ManyOneLE A (F (t i) i) := Nat.find_spec hit
  have low (k : ℕ) (hk : k < i) : ManyOneLE (F (t k) (k+1)) A := by
    have no : ¬ManyOneLE A (F (t k) k) := Nat.find_min hit hk
    rcases cmp _ (memS k) with h|h
    · exact (cover (t k) k A ((cmp _ (memT k)).resolve_left no) h).resolve_left no
    exact h
  have va (j : ℕ) (ej : i = j) : ManyOneLE (V j) A := by
    cases j with
    | zero => exact vz
    | succ j => exact trM (rightM _ _) (low j (by omega))
  obtain ⟨y,ay,ya⟩ := proj (t i) i A (va i rfl) cap
  have up := ((ord _ _ _ _).mp (trM ya cap)).1
  refine ⟨F y i,(mem _).mpr ?_,ay,ya⟩
  rcases up.eq_or_lt with h|h
  · exact .inr (.inr ⟨i,by rw [h]⟩)
  have he : s y = i := by
    apply le_antisymm ((hs _ _).mpr h)
    apply le_of_not_gt
    intro lt
    have le := ((ord _ _ _ _).mp (trM (low (s y) lt) ay)).1
    exact (not_lt_of_ge le) ((hs _ _).mp le_rfl)
  exact .inr (.inl ⟨y,by rw [he]⟩)

-- The nonconstant computable degree lies below every nonconstant set.
lemma getBottom {L : Type} [LinearOrder L] (z : L) (hz : ∀ x, z ≤ x)
    (P : L → Set ℕ) (ord : ∀ x y, ManyOneLE (P x) (P y) ↔ x ≤ y)
    (pp : ∃ i, i ∈ P z) (pn : ∃ i, i ∉ P z)
    (ideal : ∀ x A, (∃ i, i ∈ A) → (∃ i, i ∉ A) → ManyOneLE A (P x) →
      ∃ y, ManyOneLE A (P y) ∧ ManyOneLE (P y) A)
    (A : Set ℕ) (ap : ∃ i, i ∈ A) (an : ∃ i, i ∉ A) : ManyOneLE (P z) A := by
  let B := {i : ℕ | i.bodd = true}
  have red (Y : Set ℕ) (yp : ∃ i, i ∈ Y) (yn : ∃ i, i ∉ Y) : ManyOneLE B Y := by
    obtain ⟨i,hi⟩ := yp
    obtain ⟨j,hj⟩ := yn
    refine ⟨_, Computable.cond Computable.nat_bodd (Computable.const i) (Computable.const j),
      fun n => ?_⟩
    cases hn : n.bodd <;> simp [B, hn,hi,hj]
  obtain ⟨y,_,yb⟩ := ideal z B ⟨1,rfl⟩ ⟨0,by simp [B]⟩ (red _ pp pn)
  exact trM ((ord _ _).mpr (hz y)) (trM yb (red _ ap an))

-- Inserting a head at a block preserves the well-order of that block.
lemma shiftCK :
    ∃ k : churchKleene.ToType, (∀ j, k ≤ j) ∧
      Nonempty ((fun x y : churchKleene.ToType => x < y) ≃r
        Sum.Lex (fun x y : Unit => x < y) (fun x y : churchKleene.ToType => x < y)) := by
  let w : ComputableWellOrder :=
    ⟨fun x y => decide (x < y), Primrec.nat_lt.decide.to_comp,
      by simpa using (isWellOrder_lt (α := ℕ))⟩
  have hw : Ordinal.omega0 ≤ churchKleene := by
    have h := le_ciSup (f := fun v : ComputableWellOrder =>
        @Ordinal.type ℕ (fun x y => v.compare x y = true) v.wellOrder)
      (Ordinal.bddAbove_of_small) w
    simpa [w, Ordinal.type_nat_lt, churchKleene] using h
  have hpos := lt_of_lt_of_le Ordinal.omega0_pos hw
  let k : churchKleene.ToType := Ordinal.ToType.mk ⟨0,hpos⟩
  refine ⟨k,?_,Ordinal.type_eq.mp ?_⟩
  · intro j
    obtain ⟨b,rfl⟩ := Ordinal.ToType.mk.surjective j
    exact Ordinal.ToType.mk.monotone (show (⟨0,hpos⟩ : Set.Iio churchKleene) ≤ b from
      show (0 : Ordinal.{0}) ≤ b.val from bot_le)
  · rw [Ordinal.type_sum_lex, Ordinal.type_toType, Ordinal.type_eq_one_of_unique,
      Ordinal.one_add_of_omega0_le hw]

-- Reindex each block independently before assembling the lexicographic sum.
lemma trLT (h : ManyOneLT A B) (g : ManyOneLT B C) : ManyOneLT A C :=
  ⟨trM h.1 g.1, fun e => h.2 (trM g.1 e)⟩

lemma fillBlock {K : Type} [LinearOrder K]
    (e : (fun x y : K => x < y) ≃r Sum.Lex (fun x y : Unit => x < y) (fun x y : K => x < y))
    (f : K → Set ℕ) (hf : ∀ x y, x < y → ManyOneLT (f x) (f y))
    (E : Set ℕ → Prop) (hu : ∀ a b, E a → E b → a = b)
    (lt : ∀ a, E a → ∀ x, ManyOneLT a (f x)) :
    ∃ g : K → Set ℕ, (∀ x y, x < y → ManyOneLT (g x) (g y)) ∧
      ∀ a, a ∈ Set.range g ↔ a ∈ Set.range f ∨ E a := by
  by_cases h : ∃ a, E a
  · obtain ⟨a,ha⟩ := h
    let g : Unit ⊕ K → Set ℕ := Sum.elim (fun _ => a) f
    refine ⟨fun x => g (e x),?_, fun b => ?_⟩
    · intro x y hxy
      have mono : ∀ u v, Sum.Lex (fun x y : Unit => x < y) (fun x y : K => x < y) u v →
          ManyOneLT (g u) (g v) := by
        intro u v huv
        cases huv with
        | inl h' => exact (lt_irrefl _ (show () < () from h')).elim
        | inr h' => exact hf _ _ h'
        | sep _ _ => exact lt a ha _
      exact mono _ _ (e.map_rel_iff.mpr hxy)
    · constructor
      · rintro ⟨x,rfl⟩
        change g (e x) ∈ Set.range f ∨ E (g (e x))
        cases e x with
        | inl _ => exact Or.inr ha
        | inr y => exact Or.inl ⟨y,rfl⟩
      rintro (⟨y,rfl⟩|hb)
      · exact ⟨e.symm (.inr y),by simp [g]⟩
      · exact ⟨e.symm (.inl ()),by simp [g,hu a b ha hb]⟩
  · exact ⟨f,hf,fun a => ⟨Or.inl,fun h' => h'.elim id fun he => (h ⟨a,he⟩).elim⟩⟩

lemma joinBlocks {I K : Type} [LinearOrder I] [LinearOrder K]
    (e : (fun x y : K => x < y) ≃r Sum.Lex (fun x y : Unit => x < y) (fun x y : K => x < y))
    (f : I ×ₗ K → Set ℕ) (hf : ∀ x y, x < y → ManyOneLT (f x) (f y))
    (E : I → Set ℕ → Prop) (hu : ∀ i a b, E i a → E i b → a = b)
    (lo : ∀ i a, E i a → ∀ x, ManyOneLT a (f (toLex (i,x))))
    (hi : ∀ i a, E i a → ∀ j, j < i → ∀ x, ManyOneLT (f (toLex (j,x))) a) :
    ∃ g : I ×ₗ K → Set ℕ, (∀ x y, x < y → ManyOneLT (g x) (g y)) ∧
      ∀ a, a ∈ Set.range g ↔ a ∈ Set.range f ∨ ∃ i, E i a := by
  choose h hm hr using fun i => fillBlock e (fun x => f (toLex (i,x)))
    (fun x y h => hf _ _ (Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,h⟩))) (E i) (hu i) (lo i)
  let g := fun x : I ×ₗ K => h (ofLex x).1 (ofLex x).2
  have step (i j) (lt : i < j) (x y) : ManyOneLT (h i x) (h j y) := by
    have w (u) : ManyOneLT (f (toLex (i,u))) (h j y) := by
      rcases (hr j _).mp (Set.mem_range_self y) with ⟨v,hv⟩|he
      · rw [← hv]
        exact hf _ _ (Prod.Lex.toLex_lt_toLex.mpr (.inl lt))
      exact hi j _ he i lt u
    rcases (hr i _).mp (Set.mem_range_self x) with ⟨v,hv⟩|he
    · rw [← hv]
      exact w v
    exact trLT (lo i _ he x) (w x)
  refine ⟨g,?_,fun a => ?_⟩
  · intro x y xy
    obtain ⟨⟨i,u⟩,rfl⟩ := toLex.surjective x
    obtain ⟨⟨j,v⟩,rfl⟩ := toLex.surjective y
    change ManyOneLT (h i u) (h j v)
    rcases Prod.Lex.toLex_lt_toLex.mp xy with hij|⟨eq,hxy⟩
    · exact step i j hij u v
    change i = j at eq
    subst j
    exact hm i u v hxy
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨⟨i,u⟩,rfl⟩ := toLex.surjective x
    rcases (hr i _).mp (Set.mem_range_self u) with ⟨v,hv⟩|he
    · exact .inl ⟨toLex (i,v),hv⟩
    exact .inr ⟨i,he⟩
  · rintro (⟨x,rfl⟩|⟨i,he⟩)
    · obtain ⟨⟨i,u⟩,rfl⟩ := toLex.surjective x
      obtain ⟨v,hv⟩ := (hr i _).mpr (.inl ⟨u,rfl⟩)
      exact ⟨toLex (i,v),hv⟩
    obtain ⟨v,hv⟩ := (hr i _).mpr (.inr he)
    exact ⟨toLex (i,v),hv⟩

-- At a marked block use both copies of its least point.
lemma insertions {I K : Type} [LinearOrder I] [LinearOrder K]
    (e : (fun x y : K => x < y) ≃r Sum.Lex (fun x y : Unit => x < y) (fun x y : K => x < y))
    (b : I) (hb : ∀ i, b ≤ i) (k : K) (hk : ∀ j, k ≤ j)
    (r : ℕ → I) (hr : StrictMono r) (rb : ∀ n, b < r n)
    (F : I ×ₗ K → ℕ → Set ℕ) (bot : ∀ x i, ManyOneLT ∅ (F x i))
    (ord : ∀ x i y j, ManyOneLE (F x i) (F y j) ↔ x ≤ y ∧ i ≤ j)
    (s : I ×ₗ K → ℕ) (hs : ∀ x i, s x ≤ i ↔ x < toLex (r i,k)) :
    ∃ g : I ×ₗ K → Set ℕ, (∀ x y, x < y → ManyOneLT (g x) (g y)) ∧
      ∀ a, a ∈ Set.range g ↔ a = ∅ ∨
        (∃ x, F x (s x) = a) ∨ (∃ i, F (toLex (r i,k)) i = a) := by
  let t := fun i => toLex (r i,k)
  let f := fun x => F x (s x)
  have mono (x y) (h : x < y) : ManyOneLT (f x) (f y) := by
    have le : s x ≤ s y := (hs _ _).mpr (lt_trans h ((hs _ _).mp le_rfl))
    exact ⟨(ord _ _ _ _).mpr ⟨h.le,le⟩,fun g => (not_le_of_gt h) ((ord _ _ _ _).mp g).1⟩
  let E := fun i a => (i = b ∧ a = (∅ : Set ℕ)) ∨ ∃ n, i = r n ∧ F (t n) n = a
  have un (i a c) (ha : E i a) (hc : E i c) : a = c := by
    rcases ha with ⟨rfl,rfl⟩|⟨n,rfl,rfl⟩
    · rcases hc with ⟨_,rfl⟩|⟨m,hm,_⟩
      · rfl
      exact ((rb m).ne hm).elim
    · rcases hc with ⟨h,_⟩|⟨m,hm,rfl⟩
      · exact ((rb n).ne h.symm).elim
      rw [hr.injective hm]
  have lo : ∀ i a, E i a → ∀ x, ManyOneLT a (f (toLex (i,x))) := by
    rintro i a (⟨rfl,rfl⟩|⟨n,rfl,rfl⟩) x
    · exact bot _ _
    have le : t n ≤ toLex (r n,x) := Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl,hk x⟩)
    have lt : n < s (toLex (r n,x)) :=
      lt_of_not_ge fun h => not_lt_of_ge le ((hs _ _).mp h)
    exact ⟨(ord _ _ _ _).mpr ⟨le,lt.le⟩,fun g => not_le_of_gt lt ((ord _ _ _ _).mp g).2⟩
  have hi : ∀ i a, E i a → ∀ j, j < i → ∀ x, ManyOneLT (f (toLex (j,x))) a := by
    rintro i a (⟨rfl,rfl⟩|⟨n,rfl,rfl⟩) j hj x
    · exact (not_lt_of_ge (hb j) hj).elim
    have lt : toLex (j,x) < t n := Prod.Lex.toLex_lt_toLex.mpr (.inl hj)
    exact ⟨(ord _ _ _ _).mpr ⟨lt.le,(hs _ _).mpr lt⟩,
      fun g => not_le_of_gt lt ((ord _ _ _ _).mp g).1⟩
  obtain ⟨g,gm,ge⟩ := joinBlocks e f mono E un lo hi
  refine ⟨g,gm,fun a => (ge a).trans ?_⟩
  constructor
  · rintro (h|⟨i,⟨_,h⟩|⟨n,_,h⟩⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr ⟨n,h⟩)
  rintro (h|h|⟨n,h⟩)
  · exact .inr ⟨b,.inl ⟨rfl,h⟩⟩
  · exact .inl h
  · exact .inr ⟨r n,.inr ⟨n,rfl,h⟩⟩

-- Transport the bounded ideal and the final order back to the stated types.
lemma deltaDown (h : ManyOneLE A B) (b : DeltaTwo B) : DeltaTwo A := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨p,hp,u⟩ := b
  refine ⟨fun n t => p (f n) t, hp.comp (hf.comp Computable.fst) Computable.snd,fun n => ?_⟩
  obtain ⟨k,hk⟩ := u (f n)
  exact ⟨k,fun t ht => (hk t ht).trans (e n).symm⟩

lemma makeIdeal {L : Type} [LinearOrder L] (z : L) (hz : ∀ x, z ≤ x)
    (r : ℕ → ℕ → Bool) (hr : Computable₂ r) (e : L ≃ ℕ)
    (he : ∀ x y, r (e x) (e y) = true ↔ x ≤ y) (h : H2) :
    ∃ (W : Set ℕ) (P : L → Set ℕ), DeltaTwo W ∧
      (∀ i, ManyOneLE (P i) W) ∧ ((∃ n, n ∈ P z) ∧ ∃ m, m ∉ P z) ∧
      (∀ i j, ManyOneLE (P i) (P j) ↔ i ≤ j) ∧
      ∀ i A, (∃ n, n ∈ A) → (∃ m, m ∉ A) → ManyOneLE A (P i) →
        ∃ j, ManyOneLE A (P j) ∧ ManyOneLE (P j) A := by
  have inv (i j : ℕ) : r i j = true ↔ e.symm i ≤ e.symm j := by
    simpa using he (e.symm i) (e.symm j)
  obtain ⟨W,Q,d,sub,pn,ord,down⟩ := h r hr
    (fun i => (inv _ _).mpr le_rfl)
    (fun i j a b => e.symm.injective (le_antisymm ((inv _ _).mp a) ((inv _ _).mp b)))
    (fun i j k a b => (inv _ _).mpr (le_trans ((inv _ _).mp a) ((inv _ _).mp b)))
    (fun i j => (le_total (e.symm i) (e.symm j)).imp (inv _ _).mpr (inv _ _).mpr)
    ⟨e z,fun i => (inv _ _).mpr (by simpa using hz (e.symm i))⟩
  refine ⟨W,fun x => Q (e x),d,fun i => sub _,pn _,fun i j => (ord _ _).trans (he i j),?_⟩
  intro i A ap an a
  obtain ⟨j,hj⟩ := down (e i) A ap an a
  obtain ⟨y,rfl⟩ := e.surjective j
  exact ⟨y,hj⟩

lemma relH (x y : HarrisonCarrier) :
    harrisonLt x y ↔ toLex (toLex x.1,x.2) < toLex (toLex y.1,y.2) := by
  rw [Prod.Lex.toLex_lt_toLex]
  have cmp (i j : Unit ⊕ ℚ) : blockLt i j ↔ toLex i < toLex j := by
    cases i <;> cases j
    · simp [blockLt]
    · exact iff_of_true (by trivial) (Sum.Lex.inl_lt_inr _ _)
    · exact iff_of_false id Sum.Lex.not_inr_lt_inl
    · exact Sum.Lex.inr_lt_inr_iff.symm
  simp [harrisonLt,cmp]

lemma finish (g : ((Unit ⊕ₗ ℚ) ×ₗ churchKleene.ToType) → Set ℕ)
    (gm : ∀ x y, x < y → ManyOneLT (g x) (g y))
    (gd : ∀ A ∈ Set.range g, DeltaTwo A)
    (gs : ∀ A : Set ℕ, DeltaTwo A →
      (∀ B ∈ Set.range g, ManyOneLE A B ∨ ManyOneLE B A) →
      ∃ B ∈ Set.range g, ManyOneLE A B ∧ ManyOneLE B A) :
    ∃ C : Set (Set ℕ), MaximalChain C ∧
      ∃ e : HarrisonCarrier ≃ ↥C, ∀ x y, harrisonLt x y ↔ ManyOneLT (e x).1 (e y).1 := by
  have inj : Function.Injective g := by
    intro x y eq
    rcases lt_trichotomy x y with h|h|h
    · exact ((gm x y h).2 (by rw [eq]; exact reflM _)).elim
    · exact h
    · exact ((gm y x h).2 (by rw [eq]; exact reflM _)).elim
  let toH : HarrisonCarrier ≃ ((Unit ⊕ₗ ℚ) ×ₗ churchKleene.ToType) :=
    (Equiv.prodCongr toLex (Equiv.refl _)).trans toLex
  refine ⟨Set.range g,⟨gd,?_,gs⟩,toH.trans (Equiv.ofInjective g inj),?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact (lt_or_gt_of_ne (fun e => h (congrArg g e))).imp (gm x y) (gm y x)
  · intro x y
    rw [relH]
    change toH x < toH y ↔ ManyOneLT (g (toH x)) (g (toH y))
    refine ⟨gm _ _,fun h => ?_⟩
    rcases lt_trichotomy (toH x) (toH y) with h'|h'|h'
    · exact h'
    · exact (h.2 (by rw [h']; exact reflM _)).elim
    exact (h.2 (gm _ _ h').1).elim

theorem main : H1 → H2 → type_of% @OMA.S_mo_447793.main := by
  let mix := (fun X Y : Set ℕ => {n : ℕ | if n.bodd then n.div2 ∈ Y else n.div2 ∈ X})
  classical
  rintro ⟨R,hR,e,he⟩ h2
  obtain ⟨p,hp,stab,inf,coh⟩ := friedberg
  obtain ⟨k,hk,⟨shift⟩⟩ := shiftCK
  let b : Unit ⊕ₗ ℚ := toLex (Sum.inl ())
  let r : ℕ → Unit ⊕ₗ ℚ := fun n => toLex (.inr (n : ℚ))
  have rb (n) : b < r n := Sum.Lex.inl_lt_inr _ _
  have hb (i : Unit ⊕ₗ ℚ) : b ≤ i := by
    obtain ⟨a|q,rfl⟩ := toLex.surjective i
    · exact le_rfl
    exact (Sum.Lex.inl_lt_inr _ _).le
  have hr : StrictMono r := fun _ _ lt => Sum.Lex.inr_lt_inr_iff.mpr (Nat.cast_lt.mpr lt)
  let z := toLex (b,k)
  let t := fun i => toLex (r i,k)
  have hz (x) : z ≤ x := by
    obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective x
    rcases (hb i).eq_or_lt with eq|lt
    · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨eq,hk j⟩)
    exact Prod.Lex.toLex_le_toLex.mpr (.inl lt)
  have mt : StrictMono t := fun _ _ lt => Prod.Lex.toLex_lt_toLex.mpr (.inl (hr lt))
  have cofinal (x) : ∃ i, x < t i := by
    obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective x
    obtain ⟨a|q,rfl⟩ := toLex.surjective i
    · exact ⟨0,Prod.Lex.toLex_lt_toLex.mpr (.inl (rb 0))⟩
    obtain ⟨n,hn⟩ := exists_nat_gt q
    exact ⟨n,Prod.Lex.toLex_lt_toLex.mpr (.inl (Sum.Lex.inr_lt_inr_iff.mpr hn))⟩
  let s := fun x => Nat.find (cofinal x)
  have hs (x i) : s x ≤ i ↔ x < t i :=
    ⟨fun h => lt_of_lt_of_le (Nat.find_spec (cofinal x)) (mt.monotone h),
     Nat.find_min' (cofinal x)⟩
  obtain ⟨W,P,w,sub,⟨pp,pn⟩,ord,ideal⟩ := makeIdeal z hz R hR e he h2
  have d (x) := deltaDown (sub x) w
  obtain ⟨G,hg,hall⟩ := coverDelta
  obtain ⟨V,v0,dv,step⟩ := makeStages p hp stab inf coh (d z) (sub z) w pp pn G hg
  have gr := grid z hz P W sub ord pp pn ideal V v0 G step
  let F := fun x i => mix (P x) (V i)
  have bot (x i) : ManyOneLT ∅ (F x i) := by
    have le : ManyOneLE (P z) (F x i) := trM ((ord _ _).mpr (hz x)) (leftM _ _)
    refine ⟨emptyM (negM le pn), fun h => ?_⟩
    obtain ⟨j,hj⟩ := posM (trM le h) pp
    exact hj
  obtain ⟨g,gm,mem⟩ := insertions shift b hb k hk r hr rb F bot gr.1 s hs
  apply finish g gm
  · intro A h
    rcases (mem A).mp h with rfl|⟨x,rfl⟩|⟨i,rfl⟩
    · exact funConstDelta
    · exact deltaMix (d x) (dv _)
    · exact deltaMix (d _) (dv i)
  exact saturated z P (getBottom z hz P ord pp pn ideal) V v0 G hall
    (fun i => (step i).2.2.1) t mt s hs gr _ mem

end OMA.R_mo_447793_R1
