import OMAReductions.R_oeis_a067992_R6
import Mathlib

/-!
Step H4 of `oeis-a067992.R6`.

Adapted from R. Gage, "Consecutive terms of OEIS A067992 are coprime", Zenodo record 25618117
(https://zenodo.org/records/25618117), licensed CC-BY-4.0. Changes: the declarations this hypothesis does not use
were removed, the inline copy of the statement and two global linter options were dropped, and a final bridge from the
reduction's hypothesis to the source's `Blocked` predicate was added.
-/
namespace RatioBridge
def Same (x y u v : ℕ) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)
def Spent (a : ℕ → ℕ) (n x y : ℕ) : Prop :=
  ∃ k < n, Same (a k) (a (k+1)) x y
structure Trail (a : ℕ → ℕ) (n : ℕ) : Prop where
  start : a 0 = 1
  pos : ∀ i, 0 < a i
  cop : ∀ i < n, (a i).Coprime (a (i+1))
  fresh : ∀ i < n, ¬ Spent a i (a i) (a (i+1))
  least : ∀ i < n, ∀ y, 0 < y → y < a (i+1) →
    (a i).Coprime y → Spent a i (a i) y
def Blocked (a : ℕ → ℕ) (n d x y : ℕ) : Prop :=
  Trail a n ∧ 1 < d ∧ 0 < x ∧ 0 < y ∧ x ≠ y ∧ x.Coprime y ∧
  a n = d*x ∧ ¬ Spent a n x y ∧
  ∀ w, 0 < w → w < d*y → (a n).Coprime w → Spent a n (a n) w
end RatioBridge
namespace UTopNine
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
theorem swap (x y : ℕ) : ratio x y = ratio y x := min_comm _ _
theorem ordered {x y : ℕ} (hx : 0 < x) (h : x ≤ y) :
    ratio x y = (x : ℚ) / y := by
  have hy : 0 < y := hx.trans_le h
  apply min_eq_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Nat.mul_le_mul h h
theorem one_order {x y u v : ℕ}
    (hx : 0 < x) (hu : 0 < u) (h : x ≤ y) (g : u ≤ v)
    (hxy : x.Coprime y) (huv : u.Coprime v)
    (he : ratio x y = ratio u v) : x = u ∧ y = v := by
  have hy := hx.trans_le h
  have hv := hu.trans_le g
  rw [ordered hx h, ordered hu g,
    div_eq_div_iff (by positivity) (by positivity)] at he
  have e : x*v = u*y := by exact_mod_cast he
  have a := hxy.dvd_of_dvd_mul_right (m := u) (by rw [← e]; simp)
  have b := huv.dvd_of_dvd_mul_right (m := x) (by rw [e]; simp)
  have ex := Nat.dvd_antisymm a b
  subst u
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hx e.symm⟩
theorem reversed {x y u v : ℕ} (h : Same x y u v) : Same x y v u :=
  h.symm
theorem later {a : ℕ → ℕ} {n i j : ℕ} (h : Trail a n)
    (hi : i < j) (hj : j < n) (x y : ℕ)
    (he : x = a i) (hy : Same (a j) (a (j+1)) x y) :
    a (i+1) < y := by
  subst x
  have hp : 0 < y ∧ (a i).Coprime y := by
    rcases hy with ⟨e,f⟩ | ⟨e,f⟩
    · rw [← f,← e]
      exact ⟨h.pos _, h.cop j hj⟩
    · rw [← e,← f]
      exact ⟨h.pos _, (h.cop j hj).symm⟩
  have hn : ¬ Spent a j (a i) y := by
    intro hs
    apply h.fresh j hj
    rcases hy with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]
      exact hs
    · rw [e,f]
      obtain ⟨k,hk,hu⟩ := hs
      exact ⟨k,hk,reversed hu⟩
  rcases lt_trichotomy (a (i+1)) y with hlt | he | hgt
  · exact hlt
  · exact (hn ⟨i,hi,Or.inl ⟨rfl,he⟩⟩).elim
  · obtain ⟨k,hk,e⟩ := h.least i (hi.trans hj) y hp.1 hgt hp.2
    exact (hn ⟨k,hk.trans hi,e⟩).elim
theorem exhausted {a : ℕ → ℕ} {n : ℕ} (h : Trail a n)
    (low : ℕ → ℕ → Bool)
    (sym : ∀ x y, low x y = low y x)
    (init : ∀ x y z, y < z → low x z = true → low x y = true) :
    ∀ i < n, low (a i) (a (i+1)) = false → ∀ j < n, i < j →
      low (a j) (a (j+1)) = true → a i ≠ a j ∧ a i ≠ a (j+1) := by
  intro i _ hf j hj hij ht
  constructor
  · intro e
    have hlt := later h hij hj _ (a (j+1)) rfl (Or.inl ⟨e.symm,rfl⟩)
    rw [← e] at ht
    rw [init _ _ _ hlt ht] at hf
    contradiction
  · intro e
    have hlt := later h hij hj _ (a j) rfl (Or.inr ⟨rfl,e.symm⟩)
    rw [sym, ← e] at ht
    rw [init _ _ _ hlt ht] at hf
    contradiction
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBalance
open Finset
def atV (x y : ℕ) : ℤ := if x = y then 1 else 0
def flow (a : ℕ → ℕ) (l : ℕ → Bool) (x i : ℕ) : ℤ :=
  if l i then atV x (a i) - atV x (a (i+1)) else 0
def incoming (a : ℕ → ℕ) (l : ℕ → Bool) (x i : ℕ) : ℤ :=
  if l i then 0 else atV x (a (i+1))
def degree (a : ℕ → ℕ) (l : ℕ → Bool) (x i : ℕ) : ℤ :=
  if l i then atV x (a i) + atV x (a (i+1)) else 0
structure Cut (a : ℕ → ℕ) (l : ℕ → Bool) (n x k : ℕ) : Prop where
  bound : k ≤ n
  before : ∀ i < k, l i = false → x ≠ a i
  after : ∀ i, k ≤ i → i < n → l i = true →
    x ≠ a i ∧ x ≠ a (i+1)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
theorem telescope (h : ∀ i < k, l i = false → x ≠ a i) :
    ∑ i ∈ range k, flow a l x i =
      atV x (a 0) - atV x (a k) + ∑ i ∈ range k, incoming a l x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih (fun i hi => h i (by omega))]
    cases e : l k with
    | false =>
      have hz : atV x (a k) = 0 := by
        simp [atV,h k (by omega) e]
      simp only [flow,incoming,e,Bool.false_eq_true,ite_false,hz]
      ring
    | true =>
      simp only [flow,incoming,e,ite_true]
      ring
theorem balance (h : Cut a l n x k) :
    ∑ i ∈ range n, flow a l x i =
      atV x (a 0) - atV x (a k) + ∑ i ∈ range k, incoming a l x i := by
  rw [← telescope h.before]
  symm
  apply sum_subset (range_mono h.bound)
  intro i hi hni
  have hin := mem_range.mp hi
  have hki : k ≤ i := le_of_not_gt (mt mem_range.mpr hni)
  cases e : l i with
  | false => simp [flow,e]
  | true =>
    obtain ⟨ha,hb⟩ := h.after i hki hin e
    simp [flow,e,atV,ha,hb]
theorem parity :
    ∑ i ∈ range n, degree a l x i =
      ∑ i ∈ range n, flow a l x i +
        2 * ∑ i ∈ range n, (if l i then atV x (a (i+1)) else 0) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases e : l i <;> simp [flow,degree,e]
  ring
theorem nonneg (a : ℕ → ℕ) (l : ℕ → Bool) (x k : ℕ) :
    0 ≤ ∑ i ∈ range k, incoming a l x i := by
  apply sum_nonneg
  intro i _
  unfold incoming atV
  split_ifs <;> norm_num
theorem deficit (h : Cut a l n x k)
    (neg : ∑ i ∈ range n, flow a l x i < 0) :
    (∑ i ∈ range n, flow a l x i) = -1 ∧
      x ≠ a 0 ∧ x = a k ∧ Odd (∑ i ∈ range n, degree a l x i) := by
  have eq := balance h
  have nn := nonneg a l x k
  have b : (∑ i ∈ range n, flow a l x i) = -1 ∧ x ≠ a 0 ∧
      x = a k := by
    unfold atV at eq
    split_ifs at eq <;> omega
  refine ⟨b.1,b.2.1,b.2.2,?_⟩
  rw [parity,b.1]
  refine ⟨(∑ i ∈ range n, (if l i then atV x (a (i+1)) else 0))-1,?_⟩
  ring
theorem zero_sum (b : Finset ℕ)
    (hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b) :
    ∑ x ∈ b, ∑ i ∈ range n, flow a l x i = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  cases e : l i with
  | false => simp [flow,e]
  | true =>
    obtain ⟨ha,hb⟩ := hl i (mem_range.mp hi) e
    simp [flow,e,atV,sum_sub_distrib,ha,hb]
theorem all_early (b : Finset ℕ) (stop : ℕ → ℕ)
    (hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b)
    (hc : ∀ x ∈ b, Cut a l n x (stop x)) :
    ∑ x ∈ b, ∑ i ∈ range (stop x), incoming a l x i ≤ (b.card : ℤ) := by
  have bound : ∀ x ∈ b, (∑ i ∈ range (stop x), incoming a l x i) ≤
      (∑ i ∈ range n, flow a l x i) + 1 := by
    intro x hx
    rw [balance (hc x hx)]
    unfold atV
    split_ifs <;> omega
  have h := sum_le_sum bound
  rw [sum_add_distrib, zero_sum b hl] at h
  simpa using h
theorem cuts_exist (a : ℕ → ℕ) (l : ℕ → Bool) (n : ℕ)
    (exhausted : ∀ i < n, l i = false → ∀ j < n, i < j →
      l j = true → a i ≠ a j ∧ a i ≠ a (j+1)) :
    ∃ stop : ℕ → ℕ, ∀ x, Cut a l n x (stop x) ∧
      (stop x < n → x = a (stop x) ∧ l (stop x) = false) := by
  classical
  suffices h : ∀ x, ∃ k, Cut a l n x k ∧
      (k < n → x = a k ∧ l k = false) from Classical.axiomOfChoice h
  intro x
  by_cases h : ∃ i, i < n ∧ x = a i ∧ l i = false
  · obtain ⟨hi,he,hf⟩ := Nat.find_spec h
    refine ⟨Nat.find h,⟨hi.le,?_,?_⟩,fun _ => ⟨he,hf⟩⟩
    · intro i hlt hfalse heq
      exact Nat.find_min h hlt ⟨hlt.trans hi,heq,hfalse⟩
    · intro j hj hjn hjt
      have hlt : Nat.find h < j := by
        apply lt_of_le_of_ne hj
        intro e
        rw [← e,hf] at hjt
        contradiction
      rw [he]
      exact exhausted _ hi hf j hjn hlt hjt
  · refine ⟨n,⟨le_rfl,?_,?_⟩,by simp⟩
    · intro i hi hfalse he
      exact h ⟨i,hi,he,hfalse⟩
    · intro j hj hlt
      omega
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
def touches (a : ℕ → ℕ) (n w : ℕ) : Finset ℕ :=
  (range n).filter fun i => a i = w ∨ a (i+1) = w
def other (a : ℕ → ℕ) (w i : ℕ) : ℕ :=
  if a i = w then a (i+1) else a i
theorem incident {i : ℕ} (hi : i ∈ touches a n w) :
    Same (a i) (a (i+1)) w (other a w i) := by
  simp only [touches, mem_filter] at hi
  unfold other
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  · exact Or.inr ⟨rfl,hi.2.resolve_left (by assumption)⟩
theorem no_repeat (h : Trail a n) :
    Set.InjOn (other a w) (touches a n w) := by
  have lt {i j : ℕ} (hi : i ∈ touches a n w)
      (hj : j ∈ touches a n w) (hlt : i < j)
      (e : other a w i = other a w j) : False := by
    apply h.fresh j (mem_range.mp (mem_filter.mp hj).1)
    refine ⟨i,hlt,?_⟩
    have a1 := incident hi
    rw [e] at a1
    rcases incident hj with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]
      exact a1
    · rw [ha,hb]
      exact reversed a1
  intro i hi j hj he
  exact le_antisymm (le_of_not_gt (fun l => lt hj hi l he.symm))
    (le_of_not_gt (fun l => lt hi hj l he))
def Active (a : ℕ → ℕ) (n m : ℕ) : Finset ℕ :=
  ((range n).filter fun i => m ≤ a (i+1)).image a
theorem mem_active {t : ℕ} :
    t ∈ Active a n m ↔ ∃ i < n, a i = t ∧ m ≤ a (i+1) := by
  simp only [Active,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨i,⟨hi,hg⟩,ht⟩
    exact ⟨i,hi,ht,hg⟩
  · rintro ⟨i,hi,ht,hg⟩
    exact ⟨i,⟨hi,hg⟩,ht⟩
theorem nested {k : ℕ} (hm : m ≤ k) :
    Active a n k ⊆ Active a n m := by
  intro t ht
  obtain ⟨i,hi,ha,hk⟩ := mem_active.mp ht
  exact mem_active.mpr ⟨i,hi,ha,hm.trans hk⟩
variable {k t L : ℕ}
def comesFrom (a : ℕ → ℕ) (k t L : ℕ) : Finset ℕ :=
  ((range k).filter fun i => a (i+1) = t ∧ L ≤ a i).image a
def NextBack (a : ℕ → ℕ) (t i j : ℕ) : Prop :=
  i ≤ j ∧ a (j+1) = t ∧ ∀ r, i ≤ r → a (r+1) = t → j ≤ r
theorem back_exists (hk : a k = t) {i : ℕ} (hi : i < k) :
    ∃ j < k, NextBack a t i j := by
  have ex : ∃ j, i ≤ j ∧ a (j+1) = t :=
    ⟨k-1,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  have least := Nat.find_min' ex (m := k-1)
    ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
  exact ⟨Nat.find ex,by omega,(Nat.find_spec ex).1,
    (Nat.find_spec ex).2,fun _ hr he => Nat.find_min' ex ⟨hr,he⟩⟩
theorem back_unique {i j r : ℕ} (hi : a i = t) (hr : a r = t)
    (p : NextBack a t i j) (q : NextBack a t r j) : i = r := by
  have stop {x y : ℕ} (hy : a y = t)
      (f : NextBack a t x j) (g : NextBack a t y j)
      (hlt : x < y) : False := by
    have b := f.2.2 (y-1) (by omega)
      (by rwa [Nat.sub_add_cancel (by omega)])
    have := g.1
    omega
  exact le_antisymm (le_of_not_gt (stop hi q p))
    (le_of_not_gt (stop hr p q))
theorem returns_bound (h : Trail a n) (hkn : k ≤ n) (hk : a k = t)
    (hs : ∀ y ∈ s, L ≤ y ∧ Spent a k t y) :
    s.card ≤ 2 * (comesFrom a k t L).card := by
  let out := (range k).filter fun i => a i = t ∧ L ≤ a (i+1)
  let inc := comesFrom a k t L
  have sub : s ⊆ inc ∪ out.image (fun i => a (i+1)) := by
    intro y hy
    obtain ⟨hl,i,hi,he⟩ := hs y hy
    rcases he with ⟨ht,ey⟩ | ⟨ey,ht⟩
    · exact mem_union_right _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ht,ey.symm ▸ hl⟩,ey⟩)
    · exact mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ht,ey.symm ▸ hl⟩,ey⟩)
  have ret (i : ℕ) (hi : i ∈ out) :
      ∃ j < k, NextBack a t i j :=
    back_exists hk (mem_range.mp (mem_filter.mp hi).1)
  choose! f hf hb using ret
  have bound : out.card ≤ inc.card := by
    apply card_le_card_of_injOn (fun i => a (f i))
    · intro i hi
      obtain ⟨ht,hl⟩ := (mem_filter.mp hi).2
      obtain ⟨hle,he,_⟩ := hb i hi
      refine mem_image.mpr ⟨f i,mem_filter.mpr
        ⟨mem_range.mpr (hf i hi),he,?_⟩,rfl⟩
      rcases hle.eq_or_lt with e | lt
      · rw [← e,ht,← he,← e]
        exact hl
      exact hl.trans (later h lt ((hf i hi).trans_le hkn)
        t (a (f i)) ht.symm (Or.inr ⟨rfl,he⟩)).le
    · intro i hi j hj eq
      have same {x y : ℕ} (hx : x ∈ out) (hy : y ∈ out)
          (lt : f x < f y) (e : a (f x) = a (f y)) : False := by
        exact h.fresh _ ((hf y hy).trans_le hkn)
          ⟨f x,lt,Or.inl ⟨e,(hb x hx).2.1.trans (hb y hy).2.1.symm⟩⟩
      have e := le_antisymm (le_of_not_gt (same hj hi · eq.symm))
        (le_of_not_gt (same hi hj · eq))
      exact back_unique (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
        (hb i hi) (e.symm ▸ hb j hj)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans bound) _))
theorem incoming_active (hkn : k ≤ n) :
    comesFrom a k t L ⊆ (Active a n t).filter (L ≤ ·) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,he,hl⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_active.mpr
    ⟨i,(mem_range.mp hi).trans_le hkn,rfl,he.ge⟩,hl⟩
theorem active_cost (h : Trail a n) {U : ℕ}
    (ht : t ∈ Active a n U)
    (hs : ∀ y ∈ s, 0 < y ∧ L ≤ y ∧ y < U ∧ t.Coprime y) :
    s.card ≤ 2 * ((Active a n t).filter (L ≤ ·)).card := by
  obtain ⟨i,hi,rfl,hu⟩ := mem_active.mp ht
  refine (returns_bound (s := s) (L := L) h hi.le rfl ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card (incoming_active hi.le)))
  intro y hy
  obtain ⟨hp,hl,hlt,hc⟩ := hs y hy
  exact ⟨hl,h.least i hi y hp (hlt.trans_le hu) hc⟩
theorem blocked_cost {d x y : ℕ} (h : Blocked a n d x y)
    (hs : ∀ z ∈ s, 0 < z ∧ L ≤ z ∧ z < d*y ∧ (d*x).Coprime z) :
    s.card ≤ 2 * (comesFrom a n (d*x) L).card := by
  obtain ⟨ht,_,_,_,_,_,he,_,full⟩ := h
  rw [he] at full
  apply returns_bound ht le_rfl he
  intro z hz
  obtain ⟨hp,hl,hlt,hc⟩ := hs z hz
  exact ⟨hl,full z hp hlt hc⟩
open RatioBalance
def corner (m u x y : ℕ) : Bool :=
  decide (x < m ∧ y < m ∧ (x ≤ u ∨ y ≤ u))
theorem ceiling_fresh (h : Trail a n) {u x i : ℕ} (hi : i < n)
    (he : a i = x) (hu : 0 < u) (hc : x.Coprime u)
    (hf : ¬ Spent a n x u) : a (i+1) < u := by
  subst x
  rcases lt_trichotomy (a (i+1)) u with hl | e | hg
  · exact hl
  · exact (hf ⟨i,hi,Or.inl ⟨rfl,e⟩⟩).elim
  obtain ⟨j,hj,hp⟩ := h.least i hi u hu hg hc
  exact (hf ⟨j,hj.trans hi,hp⟩).elim
variable {u v : ℕ}
theorem prime_loss {w l : ℕ} (hw : 1 < w) (ht : 0 < t)
    (lt : t < w^(l+1)) (hs : ∀ z ∈ s, w ≤ z ∧ z.Prime) :
    (s.filter fun z => ¬ t.Coprime z).card ≤ l := by
  let bad := s.filter fun z => ¬ t.Coprime z
  have div := prod_primes_dvd (s := bad) t
    (fun z hz => (hs z (mem_filter.mp hz).1).2.prime) (by
      intro z hz
      obtain ⟨hz,ne⟩ := mem_filter.mp hz
      by_contra nd
      exact ne ((hs z hz).2.coprime_iff_not_dvd.mpr nd).symm)
  have le : w^bad.card ≤ t := by
    rw [← prod_const]
    exact (prod_le_prod' (fun z hz => (hs z (mem_filter.mp hz).1).1)).trans
      (Nat.le_of_dvd ht div)
  change bad.card ≤ l
  by_contra! gt
  exact lt.not_ge ((Nat.pow_le_pow_right (by omega) gt).trans le)
end RatioBridge
namespace Top64
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active active_cost blocked_cost)
open RatioBalance
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
open RatioDyadic
end RatioBridge
end Top64
namespace RatioSieve
open Finset
def free (s : Finset ℕ) (z : ℕ) : Prop :=
  ∀ p ∈ s, ¬ p ∣ z
noncomputable def allowed (s : Finset ℕ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Ioc a b).filter (free s)
theorem mem_allowed {s : Finset ℕ} {a b z : ℕ} :
    z ∈ allowed s a b ↔ (a < z ∧ z ≤ b) ∧ free s z := by
  classical
  simp only [allowed,mem_filter,mem_Ioc]
variable {s : Finset ℕ} {a b p : ℕ}
theorem sieving (hs : ∀ q ∈ s, q.Prime) (hp : p.Prime) (miss : p ∉ s)
    (a b : ℕ) :
    (allowed (insert p s) a b).card +
      (allowed s (a/p) (b/p)).card = (allowed s a b).card := by
  have eq : allowed (insert p s) a b =
      (allowed s a b).filter fun z => ¬ p ∣ z := by
    ext z
    simp [mem_allowed,free,and_assoc,and_left_comm,and_comm]
  have mul : (allowed s (a/p) (b/p)).image (p * ·) =
      (allowed s a b).filter fun z => p ∣ z := by
    ext z
    rw [mem_image,mem_filter,mem_allowed]
    constructor
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨⟨lo,hi⟩,fr⟩ := mem_allowed.mp hk
      rw [Nat.div_lt_iff_lt_mul hp.pos] at lo
      rw [Nat.le_div_iff_mul_le hp.pos] at hi
      rw [mul_comm p k]
      refine ⟨⟨⟨lo,hi⟩,?_⟩,dvd_mul_left _ _⟩
      intro q hq d
      rcases (hs q hq).dvd_mul.mp d with dl | dr
      · exact fr q hq dl
      exact miss ((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp dr ▸ hq)
    rintro ⟨⟨⟨lo,hi⟩,fr⟩,k,rfl⟩
    refine ⟨k,mem_allowed.mpr ⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hp.pos,mul_comm]
      exact lo
    · rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
      exact hi
    exact fun q hq d => fr q hq (dvd_mul_of_dvd_right d p)
  have count := congrArg Finset.card mul
  rw [card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at count
  rw [eq,count,add_comm]
  exact card_filter_add_card_filter_not _
noncomputable def density (s : Finset ℕ) : ℚ :=
  ∏ p ∈ s, (1 - 1/(p : ℚ))
theorem density_range (hs : ∀ q ∈ s, q.Prime) :
    0 ≤ density s ∧ density s ≤ 1 := by
  have bound (q : ℕ) (hq : q ∈ s) :
      0 ≤ 1 - 1/(q : ℚ) ∧ 1 - 1/(q : ℚ) ≤ 1 := by
    have h : 1 ≤ (q : ℚ) := by exact_mod_cast (hs q hq).one_lt.le
    constructor
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h
        |>.trans (by norm_num))
    exact sub_le_self _ (by positivity)
  exact ⟨prod_nonneg (fun q hq => (bound q hq).1),
    (prod_le_prod (fun q hq => (bound q hq).1)
      (fun q hq => (bound q hq).2)).trans (by simp)⟩
theorem rounding (n : ℕ) (hp : 0 < p) :
    ((n/p : ℕ) : ℚ) ≤ n/(p : ℚ) ∧
    n/(p : ℚ) ≤ ((n/p : ℕ) : ℚ)+1 := by
  have pos : 0 < (p : ℚ) := by exact_mod_cast hp
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · exact_mod_cast Nat.div_mul_le_self n p
  exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp
    (show n/p < n/p+1 by omega) |>.le
theorem discrepancy (hs : ∀ q ∈ s, q.Prime) (hab : a ≤ b) :
    |((allowed s a b).card : ℚ) - (b-a : ℚ)*density s| ≤
      2^s.card-1 := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have eq : allowed ∅ a b = Ioc a b := by
      ext z
      simp [mem_allowed,free]
    rw [eq,Nat.card_Ioc,Nat.cast_sub hab]
    simp [density]
  | @insert p s miss ih =>
    have hp := hs p (mem_insert_self _ _)
    have sub : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have first := abs_le.mp (ih sub hab)
    have second := abs_le.mp (ih sub (Nat.div_le_div_right hab : a/p ≤ b/p))
    have total : ((allowed (insert p s) a b).card : ℚ) +
        (allowed s (a/p) (b/p)).card = (allowed s a b).card := by
      exact_mod_cast sieving sub hp miss a b
    have ra := rounding a hp.pos
    have rb := rounding b hp.pos
    obtain ⟨nn,le⟩ := density_range sub
    have lower := mul_le_mul_of_nonneg_right ra.1 nn
    have upper := mul_le_mul_of_nonneg_right ra.2 nn
    have lower' := mul_le_mul_of_nonneg_right rb.1 nn
    have upper' := mul_le_mul_of_nonneg_right rb.2 nn
    have den : density (insert p s) = (1-1/(p : ℚ))*density s :=
      prod_insert miss
    rw [den,card_insert_of_notMem miss,pow_succ]
    simp only [div_eq_mul_inv] at lower upper lower' upper' ⊢
    apply abs_le.mpr
    constructor <;> linarith
theorem coprime_set {w : ℕ} (hw : 0 < w) (a b : ℕ) :
    allowed w.primeFactors a b =
      (Ioc a b).filter fun z => w.Coprime z := by
  ext z
  rw [mem_allowed,mem_filter,mem_Ioc]
  apply and_congr_right
  intro _
  constructor
  · intro fr
    by_contra h
    obtain ⟨p,hp,dp,dz⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact fr p (Nat.mem_primeFactors.mpr ⟨hp,dp,hw.ne'⟩) dz
  intro cop p hp d
  obtain ⟨pr,dw,_⟩ := Nat.mem_primeFactors.mp hp
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,dw,d⟩) cop
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top49
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top49
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top43
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top43
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top40
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top40
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top36
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top36
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top35
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top35
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top34
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top34
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top33
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top33
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top32
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top32
namespace RatioBridge
open Finset OMA.S_oeis_a067992
end RatioBridge
end UTopNine
namespace UNextThirteen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
theorem six {w : ℕ} (hw : 0 < w) (small : w ≤ 500000) :
    w.primeFactors.card ≤ 6 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 500000 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 6 < s.card at many
  have excess : (p \ s).card+1 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_succ] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
noncomputable def penalty (p : ℕ) : ℚ :=
  if p ∈ ({2,3,5,7,11,13} : Finset ℕ) then
    (16/17) / (1 - 1/(p : ℚ)) else 1
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming Cut)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
open RatioBalance
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
namespace Step30
end Step30
namespace Step29
end Step29
namespace Strong
namespace Step28
end Step28
namespace Step27
end Step27
namespace Step26
end Step26
namespace Step25
end Step25
namespace Step24
end Step24
namespace Step23
end Step23
namespace Step22
end Step22
namespace Step21
end Step21
namespace Step20
end Step20
namespace Step19
end Step19
end Strong
open Strong
end RatioBridge
end UNextThirteen
namespace UArriveSix
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (swap)
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy)
export _root_.UTopNine.RatioSieve (coprime_set)
end RatioSieve
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (other no_repeat Active mem_active)
variable {k t L : ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {u v : ℕ}
def square (m x y : ℕ) : Bool := decide (x < m ∧ y < m)
export _root_.UTopNine.RatioBridge (prime_loss)
def exits (a : ℕ → ℕ) (n m : ℕ) : Finset ℕ :=
  (Active a n m).filter (· < m)
namespace Original
open RatioDyadic
open RatioDyadic
end Original
namespace Split
open RatioDyadic
end Split
namespace Fast
open RatioDyadic
end Fast
end RatioBridge
end UArriveSix
namespace UArriveThirteen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (other no_repeat Active mem_active)
variable {k t L : ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {u v : ℕ}
export _root_.UArriveSix.RatioBridge (exits)
end RatioBridge
namespace Sieve19
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve19
namespace Sieve19
open Finset
end Sieve19
namespace Sieve19
open Finset
end Sieve19
namespace Sieve20
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve20
namespace Sieve20
open Finset
end Sieve20
namespace Sieve20
open Finset
end Sieve20
namespace Sieve23
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve23
namespace Sieve23
open Finset
end Sieve23
namespace Sieve23
open Finset
end Sieve23
namespace Sieve25
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve25
namespace Sieve25
open Finset
end Sieve25
namespace Sieve25
open Finset
end Sieve25
namespace Sieve26
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve26
namespace Sieve26
open Finset
end Sieve26
namespace Sieve26
open Finset
end Sieve26
namespace Sieve27
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve27
namespace Sieve27
open Finset
end Sieve27
namespace Sieve27
open Finset
end Sieve27
namespace Sieve28
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve28
namespace Sieve28
open Finset
end Sieve28
namespace Sieve28
open Finset
end Sieve28
namespace Sieve19
open Finset
end Sieve19
namespace Sieve20
open Finset
end Sieve20
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n u v k m t L : ℕ} {s : Finset ℕ}
namespace Cost19
end Cost19
namespace Cost20
end Cost20
namespace Cost21
end Cost21
namespace Cost22
end Cost22
namespace Cost23
end Cost23
namespace Cost24
end Cost24
namespace Cost25
end Cost25
namespace Cost26
end Cost26
namespace Cost27
end Cost27
namespace Cost28
end Cost28
namespace CostSmall19
end CostSmall19
namespace CostSmall20
end CostSmall20
namespace CostLittle19
end CostLittle19
end RatioBridge
end UArriveThirteen
namespace UFinishFour
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
def cnt (b a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cnt b a n + if b.gcd (a+n+1) = 1 then 1 else 0
def chunks (b a w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => chunks b a w n + cnt b (a+n*w) w
open Finset
theorem cnt_eq (b a l : ℕ) :
    cnt b a l = ((Ioc a (a+l)).filter fun p => b.gcd p = 1).card := by
  induction l with
  | zero => simp [cnt]
  | succ l ih =>
    have eq : Ioc a (a+(l+1)) = insert (a+l+1) (Ioc a (a+l)) := by
      ext p
      simp only [mem_Ioc,mem_insert]
      omega
    rw [cnt,ih,eq,filter_insert]
    have miss : a+l+1 ∉ (Ioc a (a+l)).filter (fun p => b.gcd p = 1) := by
      simp
    split <;> simp_all [card_insert_of_notMem]
theorem chunks_eq (b a w l : ℕ) :
    chunks b a w l = ((Ioc a (a+l*w)).filter fun p => b.gcd p = 1).card := by
  induction l with
  | zero => simp [chunks]
  | succ l ih =>
    have eq : Ioc a (a+(l+1)*w) =
        Ioc a (a+l*w) ∪ Ioc (a+l*w) (a+l*w+w) := by
      ext p
      simp only [mem_Ioc,mem_union,Nat.succ_mul]
      omega
    rw [chunks,ih,cnt_eq,eq,filter_union,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro p h1 h2
    exact (mem_Ioc.mp (mem_filter.mp h2).1).1.not_ge
      (mem_Ioc.mp (mem_filter.mp h1).1).2
theorem sound {p b : ℕ} (lo : 2 ≤ p) (hi : p ≤ b^2)
    (cop : b.factorial.gcd p = 1) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lo,?_⟩
  intro m hm ms dv
  have le : m ≤ b := by
    have := (Nat.le_sqrt.mp ms).trans hi
    nlinarith
  have bad := Nat.dvd_gcd (Nat.dvd_factorial (by omega) le) dv
  rw [cop] at bad
  have := Nat.eq_one_of_dvd_one bad
  omega
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
open Finset
namespace RatioBatch
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum cuts_exist)
end RatioBalance
namespace RatioParity
open Finset
theorem periodic_sum {G : Type} [AddCommGroup G]
    (s : Finset ℕ) (hp : ∀ t ∈ s, 0 < t)
    (f : ℕ → ℕ → G)
    (hf : ∀ t ∈ s, ∀ n, f t (n+t) = f t n)
    (m : ℕ)
    (hz : ∀ i < ∑ t ∈ s, t, ∑ t ∈ s, f t (m+i) = 0) :
    ∀ n, ∑ t ∈ s, f t n = 0 := by
  classical
  induction s using Finset.induction_on generalizing f m with
  | empty => simp
  | @insert a s ha ih =>
    have h : 0 < a := hp a (mem_insert_self _ _)
    have hp' : ∀ t ∈ s, 0 < t :=
      fun t ht => hp t (mem_insert_of_mem ht)
    have per := hf a (mem_insert_self _ _)
    have hf' : ∀ t ∈ s, ∀ n, f t (n+t) = f t n :=
      fun t ht => hf t (mem_insert_of_mem ht)
    let g := fun t n => f t (n+a) - f t n
    have hg : ∀ t ∈ s, ∀ n, g t (n+t) = g t n := by
      intro t ht n
      dsimp [g]
      rw [Nat.add_right_comm n t a, hf' t ht, hf' t ht]
    simp only [sum_insert ha] at hz ⊢
    have z : ∀ i < ∑ t ∈ s, t, ∑ t ∈ s, g t (m+i) = 0 := by
      intro i hi
      have e := hz (i+a) (by omega)
      rw [← Nat.add_assoc, per] at e
      dsimp [g]
      rw [sum_sub_distrib, sub_eq_zero]
      exact add_left_cancel (e.trans (hz i (by omega)).symm)
    have v := ih hp' g hg m z
    let F := fun n => f a n + ∑ t ∈ s, f t n
    have hper (n : ℕ) : F (n+a) = F n := by
      have w := v n
      dsimp [g] at w
      rw [sum_sub_distrib, sub_eq_zero] at w
      dsimp [F]
      rw [per, w]
    have hm (n : ℕ) : F (m+n) = 0 := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases e : n < a
        · exact hz n (by omega)
        rw [show m+n = m+(n-a)+a by omega, hper]
        exact ih _ (by omega)
    intro n
    change F n = 0
    have lift (k : ℕ) : F (n+k*a) = F n := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
    rw [← lift m, show n+m*a = m+(n+m*a-m) by
      have := Nat.le_mul_of_pos_right m h
      omega]
    apply hm
theorem odd_site (s : Finset ℕ) (hp : ∀ t ∈ s, 0 < t)
    (one : 1 ∈ s) (m : ℕ) :
    ∃ i < ∑ t ∈ s, t, Odd ((s.filter fun t =>
      Nat.Coprime (m+i) t).card) := by
  classical
  by_contra! h
  let f := fun t n : ℕ =>
    if Nat.Coprime n t then (1 : ZMod 2) else 0
  have hf : ∀ t ∈ s, ∀ n, f t (n+t) = f t n := by
    intro t _ n
    simp [f, Nat.coprime_iff_gcd_eq_one]
  have eq (n : ℕ) : ∑ t ∈ s, f t n =
      ((s.filter fun t => Nat.Coprime n t).card : ZMod 2) := by
    dsimp [f]
    rw [← sum_filter]
    simp
  have z : ∀ i < ∑ t ∈ s, t, ∑ t ∈ s, f t (m+i) = 0 := by
    intro i hi
    rw [eq, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (h i hi))
  have e := periodic_sum s hp f hf m z 0
  rw [eq] at e
  have he : s.filter (fun t => Nat.Coprime 0 t) = {1} := by
    ext t
    simp [Nat.coprime_iff_gcd_eq_one]
    rintro rfl
    exact one
  rw [he, card_singleton, Nat.cast_one] at e
  exact one_ne_zero e
theorem gap_bound (s e : Finset ℕ) (hp : ∀ t ∈ s, 0 < t)
    (one : 1 ∈ s) (m L : ℕ)
    (he : ∀ n, m ≤ n → n < m+L →
      Odd ((s.filter fun t => Nat.Coprime n t).card) → n ∈ e) :
    L < (e.card+1) * ∑ t ∈ s, t := by
  classical
  by_contra! h
  let d := ∑ t ∈ s, t
  choose j hj using fun i : ℕ => odd_site s hp one (m+i*d)
  let f := fun i => m+i*d+j i
  have bounds (i : ℕ) : m+i*d ≤ f i ∧ f i < m+(i+1)*d := by
    dsimp [f]
    have hi : j i < d := (hj i).1
    rw [Nat.succ_mul]
    omega
  have mono : StrictMono f := by
    intro i k hik
    exact lt_of_lt_of_le (bounds i).2 (le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right d hik) m) (bounds k).1)
  have maps : Set.MapsTo f (range (e.card+1)) e := by
    intro i hi
    have hi' := mem_range.mp hi
    apply he
    · exact le_trans (Nat.le_add_right _ _) (bounds i).1
    · apply lt_of_lt_of_le (bounds i).2
      exact Nat.add_le_add_left ((Nat.mul_le_mul_right d hi').trans h) _
    · exact (hj i).2
  obtain ⟨i,_,k,_,hne,heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  exact hne (mono.injective heq)
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other incident no_repeat)
structure Gap (a : ℕ → ℕ) (n m g : ℕ) (s : Finset ℕ) : Prop where
  below : ∀ t ∈ s, t < m
  active : ∀ i < n, m ≤ a (i+1) → a i ∈ s
  above : ∀ t ∈ s, ∃ i < n, a i = t ∧ m+g ≤ a (i+1)
def Extra (a : ℕ → ℕ) (n w : ℕ) (s : Finset ℕ) : Prop :=
  ∃ i < n, a i = w ∧ a (i+1) ∉ s
theorem degree_count (a : ℕ → ℕ) (n w : ℕ)
    (hn : ∀ i < n, a i = w → a (i+1) ≠ w) :
    (touches a n w).card + (if a 0 = w then 1 else 0) =
    2 * ((range n).filter (fun i => a i = w)).card +
      (if a n = w then 1 else 0) := by
  induction n with
  | zero => simp [touches]
  | succ n ih =>
    specialize ih (fun i hi => hn i (by omega))
    have hs := hn n (by omega)
    have ht : n ∉ touches a n w := by simp [touches]
    change ((range (n+1)).filter
      fun i => a i = w ∨ a (i+1) = w).card + _ = _
    rw [range_add_one,filter_insert,filter_insert]
    unfold touches at ih ht
    by_cases e : a n = w
    · simp only [e, hs e, true_or,
        ↓reduceIte, card_insert_of_notMem ht] at *
      simp at *
      omega
    · by_cases f : a (n+1) = w
      · simp [e,f] at ih ⊢
        omega
      · simp [e,f] at ih ⊢
        omega
open RatioBalance
def charged (a : ℕ → ℕ) (n m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range n).filter fun i => m ≤ a i ∧ a (i+1) ∉ s
export _root_.UArriveSix.RatioBridge (square)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
namespace Falling
end Falling
namespace Mass27
end Mass27
namespace Missing
end Missing
namespace Mass32
end Mass32
namespace Mass34
end Mass34
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active active_cost blocked_cost)
variable {b z : ℕ}
variable {u v f : ℕ}
namespace Early
namespace E32
end E32
namespace E34
end E34
namespace Boost
end Boost
end Early
namespace E27
end E27
end RatioBridge
end UFinishFour
namespace UCropTen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (free allowed mem_allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (sieving density density_range rounding discrepancy)
export _root_.UTopNine.RatioSieve (coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace ShortSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end ShortSieve
namespace ShortSieve
open Finset
end ShortSieve
namespace ShortSieve
open Finset
end ShortSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
open RatioBalance
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
namespace Cut30
open RatioDyadic
end Cut30
namespace Cut29
open RatioDyadic
end Cut29
namespace Cut28
open RatioDyadic
end Cut28
namespace Cut27
open RatioDyadic
end Cut27
namespace Cut26
open RatioDyadic
end Cut26
namespace Cut25
open RatioDyadic
end Cut25
namespace Cut24
open RatioDyadic
end Cut24
namespace Cut23
open RatioDyadic
end Cut23
namespace Cut22
open RatioDyadic
end Cut22
namespace Cut21
open RatioDyadic
end Cut21
end RatioBridge
end UCropTen
namespace UEndFive
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open Finset
export _root_.UTopNine.RatioBridge (Active)
end RatioBridge
namespace EndHigh
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active blocked_cost)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
theorem active_gap (below : ∀ x ∈ Active a n b, x < b) :
    Gap a n b 0 (Active a n b) :=
  ⟨below,fun i hi ge => mem_active.mpr ⟨i,hi,rfl,ge⟩,
    fun _ hx => mem_active.mp hx⟩
theorem first_high (ht : t ∈ Active a n c) :
    ∃ i < n, a i = t ∧ c ≤ a (i+1) ∧ t ∉ Active a i c := by
  classical
  have ex := mem_active.mp ht
  obtain ⟨hi,eq,le⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hi,eq,le,?_⟩
  intro early
  obtain ⟨j,hj,hx,ge⟩ := mem_active.mp early
  exact hj.not_ge (Nat.find_min' ex ⟨hj.trans hi,hx,ge⟩)
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace E23
open RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
def shared (b c t : ℕ) := (Ico b c).filter (t.Coprime ·)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E23
namespace E22
open RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E22
namespace E21
open RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E21
end EndHigh
namespace EndLow
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active blocked_cost)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap first_high)
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace E20
open RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E20
namespace E19
open RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E19
end EndLow
namespace Drop
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other incident no_repeat)
export _root_.UFinishFour.RatioBridge (Gap Extra degree_count)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace D22
open RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end D22
namespace D21
open RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end D21
namespace D20
open RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end D20
end Drop
namespace Gap23
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end Gap23
namespace RatioBridge
end RatioBridge
end UEndFive
namespace UPrimeFive
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
namespace Narrow
end Narrow
namespace Wide
end Wide
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (exhausted)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (nonneg cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active)
variable {k t L : ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
variable {u v : ℕ}
namespace PRows
end PRows
namespace P257
end P257
namespace P258
end P258
namespace P247
end P247
namespace P248
end P248
end RatioBridge
end UPrimeFive
namespace ULowSeven
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open Finset
end RatioBridge
namespace Bills20
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming Cut)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other no_repeat Active mem_active)
variable {k t L : ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end Bills20
namespace Bills19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active)
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end Bills19
namespace First19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active)
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end First19
namespace Second19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end Second19
namespace Crop20
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy)
export _root_.UTopNine.RatioSieve (coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
open RatioBalance
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
open RatioDyadic
end RatioBridge
end Crop20
namespace Crop19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end Crop19
namespace Low19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end Low19
namespace Strip19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end Strip19
namespace Fall19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other incident no_repeat)
export _root_.UFinishFour.RatioBridge (Gap Extra degree_count)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end Fall19
namespace RatioBridge
end RatioBridge
end ULowSeven
namespace UFarFive
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open Finset
end RatioBridge
namespace FarJoin
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom incoming_active active_cost blocked_cost)
open RatioBalance
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
open RatioDyadic
end RatioBridge
end FarJoin
namespace FarHeightPart
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (active_cost)
open RatioBalance
variable {u v : ℕ}
end RatioBridge
end FarHeightPart
namespace FarSquarePart
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed later exhausted)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (all_early cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom incoming_active active_cost blocked_cost)
open RatioBalance
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
variable {u v : ℕ}
def Visit (a : ℕ → ℕ) (n x y i : ℕ) : Prop :=
  i+1 < n ∧ a (i+1) = x ∧ y < a i ∧ a (i+2) < y
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
end FarSquarePart
namespace FarComparable
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
end FarComparable
namespace FarMid
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
end FarMid
namespace RatioBridge
end RatioBridge
end UFarFive
namespace UBoostThree
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
open Finset
namespace RatioBatch
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
namespace Falling
end Falling
namespace Mass27
end Mass27
namespace Missing
end Missing
namespace Mass25
end Mass25
namespace Mass26
end Mass26
end RatioBridge
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace Gap50
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
variable {s e : Finset ℕ} {m : ℕ}
end Rough
namespace Rough
open Finset
variable {s e : Finset ℕ} {m : ℕ}
end Rough
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
variable {b z : ℕ}
end RatioBridge
end Gap50
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active active_cost blocked_cost)
variable {b z : ℕ}
variable {u v f : ℕ}
namespace NEnd26
variable {u v f : ℕ}
end NEnd26
namespace NTransit26
variable {u v f : ℕ}
end NTransit26
namespace NBoost26
variable {u v f : ℕ}
end NBoost26
namespace NEnd25
variable {u v f : ℕ}
end NEnd25
namespace NBase25
variable {u v f : ℕ}
end NBase25
namespace NTransit25
variable {u v f : ℕ}
end NTransit25
namespace NBoost25
variable {u v f : ℕ}
end NBoost25
namespace NEnd24
variable {u v f : ℕ}
end NEnd24
namespace NBase24
variable {u v f : ℕ}
end NBase24
namespace NTransit24
variable {u v f : ℕ}
end NTransit24
namespace NBoost24
variable {u v f : ℕ}
end NBoost24
end RatioBridge
end UBoostThree
namespace UThinGrid
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (cnt chunks)
open Finset
end RatioBatch
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
end RatioBatch
open Finset
namespace RatioBatch
end RatioBatch
namespace RatioBatch
end RatioBatch
namespace RatioBatch
end RatioBatch
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
namespace RatioBatch
end RatioBatch
namespace RatioBridge
end RatioBridge
end UThinGrid
namespace ULastSevenFields
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (swap)
export _root_.UTopNine.RatioBridge (reversed later exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming Cut)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum all_early cuts_exist)
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other no_repeat)
export _root_.UFinishFour.RatioBridge (Gap)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UArriveSix.RatioBridge (square)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (free)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range)
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (discrepancy)
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set)
end RatioSieve
section
open RatioBridge RatioSieve
namespace Rpivot
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six penalty)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom NextBack back_exists back_unique)
open RatioBalance
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n u v t d p : ℕ}
open RatioBatch
end RatioBridge
end Rpivot
namespace Rnarrow
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom)
open RatioBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n u v t d p : ℕ}
open RatioBatch
end RatioBridge
end Rnarrow
namespace Rcost
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom)
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m x p : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (ceiling_fresh)
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (cnt chunks)
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b p y t d : ℕ}
open RatioBatch
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t y d : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBatch
variable {a : ℕ → ℕ} {n u v p d : ℕ}
end RatioBridge
end Rcost
namespace Rstrip
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom)
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (ceiling_fresh)
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b p y t d : ℕ}
open RatioBatch
end RatioBridge
end Rstrip
namespace Rready
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom)
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m p x : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (ceiling_fresh)
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (cnt chunks)
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b p y t d : ℕ}
open RatioBatch
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
end Rready
end
namespace Forward
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed later exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (nonneg all_early cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (other no_repeat Active mem_active)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom blocked_cost)
open RatioBalance
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
export _root_.UTopNine.RatioBridge (prime_loss)
export _root_.UArriveSix.RatioBridge (exits)
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioPeriod
open Finset
def count (x b : ℕ) := ((range b).filter (x.Coprime ·)).card
def strip (x a b : ℕ) := ((Ico a b).filter (x.Coprime ·)).card
variable {x a b d y : ℕ}
theorem split (x : ℕ) (h : a ≤ b) :
    count x b = count x a + strip x a b := by
  have e : range b = range a ∪ Ico a b := by ext; simp; omega
  unfold count strip
  rw [e,filter_union,card_union_of_disjoint]
  exact disjoint_left.mpr fun z hz ht =>
    (mem_range.mp (mem_filter.mp hz).1).not_ge
      (mem_Ico.mp (mem_filter.mp ht).1).1
theorem per (x a : ℕ) : count x (a+x) = count x a + x.totient := by
  rw [add_comm (count _ _),split x (show x ≤ a+x by omega)]
  have eq : strip x x (a+x) = count x a := by
    symm
    apply card_bij (fun i _ => i+x)
    · intro i hi
      simp only [mem_filter,mem_range,mem_Ico,
        Nat.coprime_add_self_right] at hi ⊢
      exact ⟨by omega,hi.2⟩
    · intros; omega
    intro j hj
    obtain ⟨hj,cp⟩ := mem_filter.mp hj
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    exact ⟨j-x,mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Nat.coprime_sub_self_right lo).mpr cp⟩,by omega⟩
  rw [eq]
  rfl
theorem mono (x : ℕ) (ab : a ≤ b) : count x a ≤ count x b :=
  card_le_card (filter_subset_filter _ (range_mono ab))
theorem window (d x a : ℕ) :
    count (d*x) (a+x) ≤ count (d*x) a + x.totient := by
  rw [split _ (show a ≤ a+x by omega)]
  have e := per x a
  rw [split x (show a ≤ a+x by omega)] at e
  rw [← Nat.add_left_cancel e]
  apply Nat.add_le_add_left
  apply card_le_card
  intro z hz
  obtain ⟨hz,cp⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,(Nat.coprime_mul_iff_left.mp cp).2⟩
theorem half (hx : 1 < x) (ha : 0 < a) (sm : 2*a < x)
    (cp : x.Coprime a) : 2*count x a < x.totient := by
  let s := (range a).filter (x.Coprime ·)
  let t := (range x).filter (x.Coprime ·)
  have sub : insert a (s ∪ s.image (x-·)) ⊆ t := by
    intro z hz
    apply mem_filter.mpr
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨mem_range.mpr (by omega),cp⟩
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨h,c⟩ := mem_filter.mp hz
      exact ⟨mem_range.mpr ((mem_range.mp h).trans (by omega)),c⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨h,c⟩ := mem_filter.mp hi
    have := mem_range.mp h
    have ne : i ≠ 0 := by rintro rfl; simp at c; omega
    exact ⟨mem_range.mpr (by omega),(Nat.coprime_self_sub_right
      (by omega)).mpr c⟩
  have lo (i : ℕ) (hi : i ∈ s) : i < a :=
    mem_range.mp (mem_filter.mp hi).1
  have up (i : ℕ) (hi : i ∈ s.image (x-·)) : a < i := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := lo j hj
    omega
  have dis : Disjoint s (s.image (x-·)) :=
    disjoint_left.mpr fun i hi hj => (lo i hi).not_ge (up i hj).le
  have miss : a ∉ s ∪ s.image (x-·) := fun h =>
    (mem_union.mp h).elim (fun m => (lo a m).false) (fun m => (up a m).false)
  have inj : Set.InjOn (x-·) s := by
    intro i hi j hj eq
    change x-i = x-j at eq
    have := lo i hi
    have := lo j hj
    omega
  have le := card_le_card sub
  rw [card_insert_of_notMem miss,card_union_of_disjoint dis,
    card_image_of_injOn inj] at le
  change 2*s.card < t.card
  omega
theorem squeeze (hx : 0 < x) (xy : x < y) (cp : x.Coprime y)
    (hd : 3 ≤ d) (phi : 4*x.totient ≤ (d*x).totient) :
    count (d*x) y + 2*count x y < count (d*x) (d*y) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have px := Nat.totient_pos.mpr hx
    by_cases large : 2*x < y
    · have prev := ih (y-x) (by omega) (by omega)
        ((Nat.coprime_sub_self_right xy.le).mpr cp)
      have top := per (d*x) (d*(y-x))
      rw [← mul_add,Nat.sub_add_cancel xy.le] at top
      have bot := per x (y-x)
      have cost := window d x (y-x)
      rw [Nat.sub_add_cancel xy.le] at bot cost
      omega
    have le : count x x = x.totient := rfl
    have term := per (d*x) y
    by_cases edge : y = x+x
    · have up : count (d*x) y ≤ count x y := by
        apply card_le_card
        intro z hz
        obtain ⟨hz,c⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hz,(Nat.coprime_mul_iff_left.mp c).2⟩
      have lo : count x y = 2*x.totient := by rw [edge,per,le]; omega
      have top : count (d*x) (d*y) = 2*(d*x).totient := by
        rw [edge,mul_add,per,show count (d*x) (d*x) = (d*x).totient from rfl]
        omega
      omega
    have strict : count x y < 2*x.totient := by
      have lt : count x y < count x (x+x) := by
        rw [split x (show y ≤ x+x by omega)]
        have p : 0 < strip x y (x+x) :=
          card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,cp⟩⟩
        omega
      rw [per] at lt
      omega
    by_cases far : 3*x ≤ 2*y
    · have fit : y+d*x ≤ d*y := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
        nlinarith [Nat.mul_le_mul_left k xy.le]
      have := mono (d*x) fit
      omega
    have h := half (by omega : 1 < x) (by omega : 0 < y-x)
      (by omega) ((Nat.coprime_sub_self_right xy.le).mpr cp)
    have eq := per x (y-x)
    rw [Nat.sub_add_cancel xy.le] at eq
    have diff := window d x (d*y)
    have fit : y+d*x ≤ d*y+x := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
      nlinarith [Nat.mul_le_mul_left k xy.le]
    have := mono (d*x) fit
    omega
theorem prime_step {p z : ℕ} (hp : p.Prime) :
    (p-1)*z.totient ≤ (p*z).totient := by
  by_cases h : p ∣ z
  · rw [Nat.totient_mul_of_prime_of_dvd hp h]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr h),Nat.totient_prime hp]
theorem classify (hx : 0 < x) (hd : 0 < d)
    (phi : (d*x).totient < 4*x.totient) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
  have two := prime_step (z := x) Nat.prime_two
  have three := prime_step (z := x) Nat.prime_three
  have four := Nat.totient_mul_of_prime_of_dvd Nat.prime_two
    (show 2 ∣ 2*x by simp)
  have six := prime_step (z := 2*x) Nat.prime_three
  have eight := Nat.totient_mul_of_prime_of_dvd Nat.prime_two
    (show 2 ∣ 2*(2*x) by simp)
  have nine := Nat.totient_mul_of_prime_of_dvd Nat.prime_three
    (show 3 ∣ 3*x by simp)
  have twelve := prime_step (z := 2*(2*x)) Nat.prime_three
  have eighteen := Nat.totient_mul_of_prime_of_dvd Nat.prime_three
    (show 3 ∣ 3*(2*x) by simp)
  simp only [← mul_assoc] at four six eight nine twelve eighteen
  norm_num at two three four six eight nine twelve eighteen
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d = 1
    · exact Or.inl one
    let p := d.minFac
    have pp : p.Prime := Nat.minFac_prime one
    obtain ⟨m,eq⟩ := Nat.minFac_dvd d
    change d = p*m at eq
    have pm := pp.two_le
    have pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    have lt : m < d := by nlinarith
    have lower := prime_step (z := m*x) pp
    rw [← mul_assoc,← eq] at lower
    have le : (m*x).totient ≤ (d*x).totient :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) lower
    have back : x.totient ≤ (m*x).totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos pos hx))
        (Nat.totient_dvd_of_dvd (by simp))
    have cap : p < 5 := by
      by_contra! high
      exact phi.not_ge ((Nat.mul_le_mul (by omega) back).trans lower)
    have choices := ih m lt pos (le.trans_lt phi)
    have pc : p = 2 ∨ p = 3 := by
      have bad : p ≠ 4 := by
        intro e
        rw [e] at pp
        norm_num at pp
      omega
    rcases pc with h|h <;> rw [h] at eq <;>
      rcases choices with rfl|rfl|rfl|rfl|rfl <;>
      norm_num at eq <;> rw [eq] at phi ⊢ <;> omega
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n : ℕ}
open RatioPeriod
variable {d x y : ℕ}
theorem exact_cost (bl : Blocked a n d x y) :
    strip (d*x) y (d*y) ≤ 2*count x y := by
  obtain ⟨h,hd,hx,hy,_,cp,last,fr,_⟩ := id bl
  let e := (range n).filter (fun i => a i = x)
  let f := fun i => a (i-1)
  have sub : comesFrom a n (d*x) y ⊆ e.image f := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,eq,lo⟩ := mem_filter.mp hi
    have lt := mem_range.mp hi
    have cop := h.cop i lt
    rw [eq] at cop
    have big := Nat.mul_le_mul_right x hd
    obtain ⟨j,hj,edge⟩ := h.least i lt x hx (by omega)
      (Nat.coprime_mul_iff_right.mp cop).2
    rcases edge with ⟨l,r⟩|⟨l,r⟩
    · exact mem_image.mpr ⟨j+1,mem_filter.mpr
        ⟨mem_range.mpr (by omega),r⟩,by simpa [f] using l⟩
    have := ceiling_fresh h (hj.trans lt) l hy cp fr
    omega
  have size : e.card ≤ count x y := by
    apply card_le_card_of_injOn (fun i => a (i+1))
    · intro i hi
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      have lt := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (ceiling_fresh h lt eq hy cp fr),
        eq ▸ h.cop i lt⟩
    intro i hi j hj eq
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    apply no_repeat (w := x) h
      (mem_filter.mpr ⟨hi,Or.inl ei⟩) (mem_filter.mpr ⟨hj,Or.inl ej⟩)
    simpa only [other,ei,ej,ite_true] using eq
  apply (blocked_cost (L := y) bl _).trans
  · exact Nat.mul_le_mul_left _ ((card_le_card sub).trans
      (card_image_le.trans size))
  intro z hz
  obtain ⟨hz,c⟩ := mem_filter.mp hz
  obtain ⟨lo,hi⟩ := mem_Ico.mp hz
  exact ⟨hy.trans_le lo,lo,hi,c⟩
theorem forward_totient (bl : Blocked a n d x y) (xy : x < y)
    (hd : 3 ≤ d) : (d*x).totient < 4*x.totient := by
  by_contra! phi
  have bad := RatioPeriod.squeeze bl.2.2.1 xy bl.2.2.2.2.2.1 hd phi
  have le := exact_cost bl
  rw [RatioPeriod.split _ (Nat.le_mul_of_pos_left y (by omega : 0 < d))]
    at bad
  omega
theorem forward_four (bl : Blocked a n d x y) (xy : x < y) :
    d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := by
  have hd := bl.2.1
  by_cases two : d = 2
  · exact .inl two
  have := classify bl.2.2.1 (by omega) (forward_totient bl xy (by omega))
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n d x y : ℕ}
open RatioSieve
end RatioBridge
end Forward
namespace FinalDrop
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other no_repeat)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UArriveSix.RatioBridge (square)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {x : ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap first_high)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Rough Finset
variable {a : ℕ → ℕ} {n b c : ℕ}
end RatioBridge
namespace PairWheel
open Finset
end PairWheel
namespace RatioBridge
open Finset Rough RatioSieve
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end FinalDrop
namespace RatioBridge
end RatioBridge
end ULastSevenFields
namespace USmallEighteen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed later)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active nested)
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
namespace NReserve18
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
end RatioBatch
end NReserve18
namespace NSmallStock18
open Finset
end NSmallStock18
namespace NBudget18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (penalty)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom)
open RatioBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
export _root_.UArriveSix.RatioBridge (exits)
end RatioBridge
end NBudget18
namespace NFixedEarly18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
set_option maxHeartbeats 2000000 in
theorem eight {w : ℕ} (hw : 0 < w) (small : w ≤ 146800640) :
    w.primeFactors.card ≤ 8 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 146800640 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 8 < s.card at many
  have excess : (p \ s).card+3 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_add] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
export _root_.UNextThirteen.RatioSieve (penalty)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NFixedEarly18
namespace NFixedLater18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NFixedLater18
namespace NFixedLast18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NFixedLast18
namespace NPivot18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NPivot18
namespace NLowCrop18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
open RatioBalance
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
open RatioDyadic
end RatioBridge
end NLowCrop18
namespace NLowStrip18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (Active nested)
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end NLowStrip18
namespace NFall18New
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end NFall18New
namespace NFall19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end NFall19
namespace NStrip19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end NStrip19
namespace NNine18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom blocked_cost)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end NNine18
namespace NEnd18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom incoming_active blocked_cost)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end NEnd18
namespace NBills18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end NBills18
namespace NCrop18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end NCrop18
namespace RatioBridge
end RatioBridge
end USmallEighteen
namespace RatioBridge
def Away (l r L R : ℕ) : Prop :=
  ∀ a n d u v, l ≤ u → u ≤ r → L ≤ v → v ≤ R → u < v →
    ¬ (Blocked a n d u v ∨ Blocked a n d v u)
end RatioBridge
open RatioBridge (Same Spent Trail Blocked)
namespace BandsTen
namespace RatioBatch
open Finset
export _root_.UFinishFour.RatioBatch (sound)
end RatioBatch
namespace RatioBridge
open Finset
def Pool (v V : ℕ) := (Ioo v V).filter Nat.Prime
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
def odds (b a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => odds b a n + if b.gcd (a+2*n+1) = 1 then 1 else 0
def blocks (b a w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => blocks b a w n + odds b (a+2*(n*w)) w
def sieve (b a n : ℕ) :=
  ((Ioc a (a+2*n)).filter fun p => b.gcd p = 1)
theorem odds_le (b a n : ℕ) : odds b a n ≤ (sieve b a n).card := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    have sub : sieve b a n ⊆ sieve b a (n+1) := by
      simp only [sieve]
      exact filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    rw [odds]
    split
    next h =>
      have miss : a+2*n+1 ∉ sieve b a n := by simp [sieve]
      have hit : a+2*n+1 ∈ sieve b a (n+1) :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,h⟩
      have := card_le_card (insert_subset hit sub)
      rw [card_insert_of_notMem miss] at this
      omega
    next => exact ih.trans (card_le_card sub)
theorem sieve_split (b a n w : ℕ) :
    (sieve b a (n+w)).card =
      (sieve b a n).card + (sieve b (a+2*n) w).card := by
  have eq : sieve b a (n+w) = sieve b a n ∪ sieve b (a+2*n) w := by
    ext z
    simp only [sieve,mem_union,mem_filter,mem_Ioc]
    grind
  rw [eq,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro p hp hq
  exact (mem_Ioc.mp (mem_filter.mp hq).1).1.not_ge
    (mem_Ioc.mp (mem_filter.mp hp).1).2
theorem blocks_le (b a w n : ℕ) :
    blocks b a w n ≤ (sieve b a (n*w)).card := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks,Nat.succ_mul n w,sieve_split]
    exact Nat.add_le_add ih (odds_le _ _ _)
def forkTest (l h b k r t w : ℕ) : Prop :=
  let n := k*128
  let x := blocks b.factorial h 128 k + odds b.factorial (h+2*n) r
  2 ≤ h ∧ h+2*(n+r) ≤ 2*l ∧ h+2*(n+r) ≤ b^2 ∧ t ≤ w*x
theorem fork_use {v z l h b k r t w : ℕ} (ok : forkTest l h b k r t w)
    (lo : l ≤ v) (hi : z ≤ h) : t ≤ w*(Pool z (2*v)).card := by
  obtain ⟨hh,stop,cap,num⟩ := ok
  have sub : sieve b.factorial h (k*128+r) ⊆ Pool z (2*v) := by
    intro p hp
    obtain ⟨hp,cop⟩ := mem_filter.mp hp
    obtain ⟨lt,le⟩ := mem_Ioc.mp hp
    have pr := sound (by omega) (le.trans cap) cop
    have ne : p ≠ 2*v := by
      intro eq
      have dv : 2 ∣ p := eq.symm ▸ dvd_mul_right _ _
      have := (Nat.dvd_prime pr).mp dv
      omega
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,pr⟩
  have count := card_le_card sub
  rw [sieve_split] at count
  have := blocks_le b.factorial h 128 k
  have := odds_le b.factorial (h+2*(k*128)) r
  exact num.trans (Nat.mul_le_mul_left _ (by omega))
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming Cut)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum all_early cuts_exist)
end RatioBalance
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (chunks_eq)
end RatioBatch
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
theorem seven {w : ℕ} (hw : 0 < w) (small : w ≤ 6000000) :
    w.primeFactors.card ≤ 7 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 6000000 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 7 < s.card at many
  have excess : (p \ s).card+2 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_add] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UArriveSix.RatioBridge (square)
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
def stair (m k u x y : ℕ) : Bool :=
  decide (x < m ∧ y < m ∧
    ((x < k ∧ y < k) ∨ x ≤ u ∨ y ≤ u))
def total (a : ℕ → ℕ) (n m k u x : ℕ) : ℤ :=
  ∑ i ∈ range n, flow a (fun j => stair m k u (a j) (a (j+1))) x i
theorem stair_pay (h : Trail a n) {u : ℕ} (ts : Finset ℕ)
    (hp : 0 < x) (hxm : x < m) (hu : u < k) (hk : k ≤ x)
    (cap : ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    ((ts.filter fun t => t.Coprime x).card : ℤ) ≤
      total a n m k u x + atV x (a n) := by
  let l := fun i => stair m k u (a i) (a (i+1))
  have hc : Cut a l n x n := by
    refine ⟨le_rfl,?_,by intros; omega⟩
    intro i hi high eq
    have := cap i hi eq.symm
    simp [l,stair,← eq,hxm,show a (i+1) < m by omega,this] at high
  have pay : ((ts.filter fun t => t.Coprime x).card : ℤ) ≤
      ∑ i ∈ range n, incoming a l x i := by
    let good := (range n).filter fun i => a (i+1) = x ∧ u < a i
    have cover : (ts.filter fun t => t.Coprime x) ⊆ good.image a := by
      intro t hh'
      obtain ⟨htt,hcop⟩ := mem_filter.mp hh'
      obtain ⟨hut,ha⟩ := ht t htt
      obtain ⟨i,hi,rfl,hm⟩ := mem_active.mp ha
      obtain ⟨j,hj,e⟩ := h.least i hi x hp (hxm.trans_le hm) hcop
      rcases e with ⟨e,f⟩ | ⟨e,f⟩
      · exact mem_image.mpr ⟨j,mem_filter.mpr
          ⟨mem_range.mpr (hj.trans hi),f,e.symm ▸ hut⟩,e⟩
      have := cap _ (hj.trans hi) e
      omega
    have count := (card_le_card cover).trans card_image_le
    calc
      _ ≤ (good.card : ℤ) := by exact_mod_cast count
      _ = ∑ i ∈ good, incoming a l x i := by
        symm
        trans ∑ _i ∈ good, (1 : ℤ)
        · apply sum_congr rfl
          intro i hi
          obtain ⟨_,he,hg⟩ := mem_filter.mp hi
          simp [incoming,l,stair,atV,he,hg.not_ge,
            (hu.trans_le hk).not_ge,hk.not_gt]
        simp
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        unfold incoming atV
        split_ifs <;> norm_num
  change _ ≤ (∑ i ∈ range n, flow a l x i) + _
  rw [balance hc]
  unfold atV
  split_ifs <;> omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
def Paid (a : ℕ → ℕ) (n m u i : ℕ) : Prop :=
  i < n ∧ corner m u (a i) (a (i+1)) = false ∧
  ((∃ j < n, i < j ∧ a (j+1) = a (i+1) ∧
      corner m u (a j) (a (j+1)) = true) ∨
    (a (i+1) < m ∧ ∀ j < n, a j = a (i+1) →
      corner m u (a j) (a (j+1)) = true))
noncomputable def receipts (a : ℕ → ℕ) (n m u : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range n).filter (Paid a n m u)).image fun i => (a i,a (i+1))
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
export _root_.UFarFive.FarSquarePart.RatioBridge (Visit)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active active_cost prime_loss)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
def Rows (a : ℕ → ℕ) (n u b : ℕ) : Finset ℕ :=
  (Active a n b).filter (u+1 ≤ ·)
variable {b c U V H e f : ℕ} {q : Finset ℕ}
end RatioBridge
namespace RatioParity
open Finset
export _root_.UFinishFour.RatioParity (gap_bound)
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
theorem pool_sub {b : ℕ} (le : b ≤ W) : Pool v b ⊆ Pool v W := by
  intro p hp
  obtain ⟨hp,pr⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioo.mp hp
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,r.trans_le le⟩,pr⟩
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (other)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
def cnt (x lo hi : ℕ) : ℕ := ((Ico lo hi).filter x.Coprime).card
theorem clean_band {r t lo hi z : ℕ} (bad : Finset ℕ)
    (size : bad.card ≤ z) (many : r+z ≤ cnt (u*t) lo hi) :
    r ≤ ((((Ico lo hi).filter u.Coprime) \ bad).filter t.Coprime).card := by
  have sub : (Ico lo hi).filter (u*t).Coprime ⊆
      ((((Ico lo hi).filter u.Coprime) \ bad).filter t.Coprime) ∪ bad := by
    intro y hy
    obtain ⟨hy,c⟩ := mem_filter.mp hy
    obtain ⟨cu,ct⟩ := Nat.coprime_mul_iff_left.mp c
    by_cases e : y ∈ bad
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy,cu⟩,e⟩,ct⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  unfold cnt at many
  omega
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem grid_lower {F : ℕ → ℕ} (w : 1 < u)
    (pr : ∀ p ∈ q, u < p ∧ p.Prime)
    (low : ∀ i ∈ s, 0 < F i ∧ F i < u^(e+1)) :
    s.card*(q.card-e) ≤
      ((s ×ˢ q).filter fun z => (F z.1).Coprime z.2).card := by
  have each (i : ℕ) (hi : i ∈ s) :
      q.card-e ≤ (q.filter (F i).Coprime).card := by
    have := prime_loss w (low i hi).1 (low i hi).2 (s := q)
      (fun p hp => ⟨(pr p hp).1.le,(pr p hp).2⟩)
    have := card_filter_add_card_filter_not (s := q) (F i).Coprime
    omega
  have le := sum_le_sum each
  rw [sum_const,smul_eq_mul] at le
  simp only [card_filter,sum_product] at le ⊢
  exact le
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap first_high)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {n v u t p d : ℕ} {a : ℕ → ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem clip_grid {i j p q X Y e f g B : ℕ}
    (xp : p ≤ 2*X+e) (yq : q ≤ 2*Y+f)
    (bd : i*(j-g)+X*(q-j-f)+Y*(p-i-e) ≤ B) :
    (p-e)*(q-f-g) ≤ 2*B := by
  let P := p-e
  let Q := q-f-g
  let I := min P i
  let J := min Q (j-g)
  have cost : I*J ≤ i*(j-g) := Nat.mul_le_mul (min_le_right _ _)
    (min_le_right _ _)
  have x : P*(Q-J) ≤ 2*X*(q-j-f) := by
    apply Nat.mul_le_mul <;> simp only [J,Q,P] <;> omega
  have y : Q*(P-I) ≤ 2*Y*(p-i-e) := by
    apply Nat.mul_le_mul <;> simp only [I,Q,P] <;> omega
  have pi : I+(P-I) = P := Nat.add_sub_of_le (min_le_left _ _)
  have qj : J+(Q-J) = Q := Nat.add_sub_of_le (min_le_left _ _)
  have eq : P*Q + I*J + (P-I)*(Q-J) =
      2*(I*J)+P*(Q-J)+Q*(P-I) := by
    nlinarith [congrArg (fun z => z*(Q-J)) pi,
      congrArg (fun z => z*I) qj,congrArg (fun z => z*Q) pi]
  change P*Q ≤ 2*B
  rw [mul_assoc 2 X] at x
  rw [mul_assoc 2 Y] at y
  omega
set_option maxHeartbeats 900000 in
def Roof (m : ℕ) := m+m*((m+3)*(m*m))
variable {q p r : Finset ℕ} {b c e f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
end BandsTen
namespace BandsSix
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (cnt chunks)
open Finset
export _root_.UFinishFour.RatioBatch (cnt_eq chunks_eq sound)
end RatioBatch
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
end RatioBridge
namespace RatioBridge.High
open Finset RatioBatch
end RatioBridge.High
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.BandsTen.RatioBridge (total)
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active)
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (penalty)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge.High
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.High
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.High
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge.Plain
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.Plain
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.Plain
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge.Broad
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.Broad
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.Broad
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
open Finset RatioBatch
variable {k : ℕ}
end RatioBridge.Rise
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.Rise
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.Rise
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
open RatioSieve
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {n v u t p d : ℕ} {a : ℕ → ℕ}
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {n v u d : ℕ} {a : ℕ → ℕ}
end RatioBridge.Spread
namespace RatioBridge
end RatioBridge
end BandsSix
namespace NearUnified
namespace RatioBatch
open Finset
export _root_.UFinishFour.RatioBatch (sound)
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (odds blocks sieve odds_le sieve_split blocks_le)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (all_early cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (corner ceiling_fresh)
export _root_.BandsTen.RatioBridge (Paid receipts)
export _root_.UFarFive.FarSquarePart.RatioBridge (Visit)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active prime_loss)
export _root_.BandsTen.RatioBridge (Rows)
variable {b c U V H e f : ℕ} {q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
export _root_.BandsTen.RatioBridge (grid_lower)
end RatioBridge
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (other)
open RatioBalance
export _root_.BandsTen.RatioBridge (clip_grid Roof)
variable {q p r : Finset ℕ} {b c e f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
export _root_.BandsTen.RatioBridge (pool_sub)
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
variable {q p r : Finset ℕ} {b c e f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
export _root_.BandsTen.RatioBridge (fork_use)
end RatioBridge
end NearUnified
namespace FlipUnited
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
export _root_.BandsTen.RatioBridge (fork_use)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (free allowed mem_allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (sieving coprime_set density density_range rounding discrepancy)
end RatioSieve
namespace RatioSieve
open Finset
theorem four {w : ℕ} (hw : 0 < w) (small : w ≤ 2309) :
    w.primeFactors.card ≤ 4 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11}
  have top : ∏ q ∈ p \ s, q ≤ 13^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 13^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 2309 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 2310 := by decide
  have np : p.card = 5 := by decide
  by_contra! many
  change 4 < s.card at many
  have excess : (p \ s).card ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 13) excess).trans bot
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 13) (n := (p \ s).card)
  omega
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg deficit zero_sum cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UArriveSix.RatioBridge (square)
export _root_.UTopNine.RatioBridge (ceiling_fresh)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.BandsTen.RatioBridge (stair total stair_pay)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
def debt (a : ℕ → ℕ) (n v p : ℕ) : Finset ℕ :=
  (range n).filter fun i => p ≤ a i ∧ a (i+1) < v ∧
    a (i+1) ∉ Active a n v
export _root_.UArriveSix.RatioBridge (exits)
theorem debt_limit (h : Trail a n) (le : v ≤ m) :
    (debt a n v m).card ≤ (exits a n m).card + 1 := by
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := debt a n v m
  let s := exits a n m
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b := fun _ hh => mem_range.mpr (mem_filter.mp hh).2
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    exact mem_range.mpr ((mem_filter.mp hi).2.2.1.trans_le le)
  have ex := exhausted h (square m)
    (by intros; simp [square,and_comm]) (by
      intro x y z hy hz
      simp [square] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have bound : ∀ x ∈ b, (∑ i ∈ c, atV x (a (i+1))) ≤
      (∑ i ∈ range n, flow a l x i) + (if x ∈ s then 1 else 0) +
        atV x (a n) := by
    intro x hx
    by_cases hxs : x ∈ s
    · have hz : ∑ i ∈ c, atV x (a (i+1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : x ≠ a (i+1) := by
          intro e
          exact (mem_filter.mp hi).2.2.2 (e ▸ nested le (mem_filter.mp hxs).1)
        simp [atV,hn]
      rw [hz,balance (hstop x).1]
      have hp := nonneg a l x (stop x)
      simp only [atV,hxs,↓reduceIte]
      split_ifs <;> omega
    · have he : stop x = n := by
        apply le_antisymm (hstop x).1.bound
        by_contra! ht
        obtain ⟨ha,hf⟩ := (hstop x).2 ht
        have hx' : x < m := mem_range.mp hx
        simp [l,square,← ha,hx'] at hf
        exact hxs (mem_filter.mpr
          ⟨mem_active.mpr ⟨_,ht,ha.symm,hf⟩,hx'⟩)
      have hk := (hstop x).1
      rw [he] at hk
      have hh : (∑ i ∈ c, atV x (a (i+1))) ≤
          ∑ i ∈ range n, incoming a l x i := by
        calc
          _ = ∑ i ∈ c, incoming a l x i := by
            apply sum_congr rfl
            intro i hi
            have hn := (mem_filter.mp hi).2.1
            simp [incoming,l,square,not_lt.mpr hn]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _
            unfold incoming atV
            split_ifs <;> norm_num
      rw [balance hk]
      have hp : 0 ≤ atV x (a 0) := by unfold atV; split <;> norm_num
      simp only [hxs,↓reduceIte]
      omega
  have total := sum_le_sum bound
  rw [sum_comm, sum_add_distrib, sum_add_distrib, zero_sum b hl] at total
  have counts : ∀ i ∈ c, (∑ x ∈ b, atV x (a (i+1))) = 1 := by
    intro i hi
    simp [atV,hc i hi]
  rw [sum_congr rfl counts] at total
  have sf : b.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hs hx)
  have endpt : (∑ x ∈ b, atV x (a n)) ≤ 1 := by
    simp [atV]
    split <;> norm_num
  rw [← sum_filter,sf] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  change c.card ≤ s.card + 1
  omega
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt clean_band)
theorem at_any_cut {P : Finset ℕ} (h : Trail a n)
    (le : v ≤ b)
    (hp : ∀ p ∈ P, 0 < p ∧ p < t ∧ p < v ∧ p ∉ Active a n v) :
    (∑ x ∈ (Active a n t).filter (b ≤ ·), (P.filter x.Coprime).card)
      ≤ (debt a n v b).card := by
  let xs := (Active a n t).filter (b ≤ ·)
  let pairs := (xs ×ˢ P).filter fun z => z.1.Coprime z.2
  have use : pairs ⊆ (debt a n v b).image
      (fun i => (a i,a (i+1))) := by
    rintro ⟨z,p⟩ hz
    obtain ⟨mem,cp⟩ := mem_filter.mp hz
    obtain ⟨mem,pp⟩ := mem_product.mp mem
    obtain ⟨pos,lt,pv,miss⟩ := hp p pp
    obtain ⟨act,lo⟩ := mem_filter.mp mem
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cop : (a i).Coprime p := eq.symm ▸ (show z.Coprime p from cp)
    obtain ⟨j,hj,edge⟩ := h.least i hi p (by omega) (lt.trans_le ge) cop
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by omega,by rw [r]; exact miss⟩,Prod.ext (l.trans eq) r⟩
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : pairs.card ≤ (debt a n v b).card :=
    (card_le_card use).trans card_image_le
  simpa only [pairs,card_filter,sum_product] using bound
theorem forward_cut {u d : ℕ} (bl : Blocked a n d u v)
    (vb : v ≤ b) (uv : u < v) :
    cnt (d*u) b (d*v) ≤ 2*((debt a n v b).card) := by
  obtain ⟨h,hd,hu,hv,_,cp,last,fr,full⟩ := bl
  have ud : u < d*u := by
    have := Nat.mul_le_mul_right u (show 2 ≤ d by omega)
    omega
  have paid := at_any_cut (P := {u}) (t := d*u) h vb (by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    refine ⟨hu,ud,uv,?_⟩
    intro active
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp active
    exact (ceiling_fresh h hi eq hv cp fr).not_ge ge)
  let xs := comesFrom a n (d*u) b
  have card : cnt (d*u) b (d*v) ≤ 2*xs.card := by
    unfold cnt
    apply returns_bound h le_rfl last
    intro y hy
    obtain ⟨hy,co⟩ := mem_filter.mp hy
    obtain ⟨lo,lt⟩ := mem_Ico.mp hy
    rw [last] at full
    exact ⟨lo,full y (by omega) lt co⟩
  let f := fun x : ℕ => (({u} : Finset ℕ).filter x.Coprime).card
  have all (x : ℕ) (hx : x ∈ xs) : f x = 1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,eq,_⟩ := mem_filter.mp hi
    have cop := h.cop i (mem_range.mp hi)
    rw [eq] at cop
    have ok := (Nat.coprime_mul_iff_right.mp cop).2
    have eqf : ({u} : Finset ℕ).filter (a i).Coprime = {u} := by
      ext z
      simp only [mem_filter,mem_singleton]
      exact and_iff_left_of_imp (fun e => e.symm ▸ ok)
    unfold f
    rw [eqf,card_singleton]
  have low : xs.card ≤ (debt a n v b).card := by
    have sub : xs ⊆ (Active a n (d*u)).filter (b ≤ ·) :=
      incoming_active le_rfl
    have le := sum_le_sum_of_subset sub (f := f)
    rw [sum_congr rfl all,sum_const,smul_eq_mul,mul_one] at le
    exact le.trans paid
  exact card.trans (Nat.mul_le_mul_left _ low)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
theorem step_cost (h : Trail a n) (hu : u < k) (km : k ≤ m)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    (∑ x ∈ xs, ((ts.filter fun t => t.Coprime x).card + 1)) ≤
      (exits a n k).card + (m-k) + 1 := by
  let l := fun i => stair m k u (a i) (a (i+1))
  have ex := exhausted h (stair m k u)
    (by intros; unfold stair; congr 1; apply propext; omega) (by
      intro x y z hy hz
      simp [stair] at hz ⊢
      omega)
  obtain ⟨stop,hs⟩ := cuts_exist a l n ex
  have zero : ∑ x ∈ range m, total a n m k u x = 0 := by
    apply zero_sum (l := l)
    simp only [l,stair,decide_eq_true_eq,mem_range]
    exact fun _ _ e => ⟨e.1,e.2.1⟩
  let c := fun x => (ts.filter fun t => t.Coprime x).card
  have pay (x : ℕ) (xm : x ∈ range m) :
      (if x ∈ xs then (c x : ℤ)+1 else 0) ≤
      total a n m k u x + atV x (a n) +
        (if x ∈ exits a n k then 1 else 0) +
        (if x ∈ Ico k m then 1 else 0) := by
    replace xm := mem_range.mp xm
    by_cases yes : x ∈ xs
    · obtain ⟨kx,_,cap⟩ := hx x yes
      have z := stair_pay h ts (by omega) xm hu kx cap ht
      rw [if_pos yes,if_pos (mem_Ico.mpr ⟨kx,xm⟩)]
      unfold c
      split <;> omega
    rw [if_neg yes]
    change 0 ≤ (∑ i ∈ range n, flow a l x i) + _ + _ + _
    rw [balance (hs x).1]
    have z := nonneg a l x (stop x)
    have key : x = a (stop x) → x ≠ a n → x ∉ Ico k m →
        x ∈ exits a n k := by
      intro eq ne no
      have lt := lt_of_le_of_ne (hs x).1.bound (fun e => ne (e ▸ eq))
      have bad := ((hs x).2 lt).2
      simp [l,stair,← eq,xm] at bad
      simp [xm] at no
      exact mem_filter.mpr
        ⟨mem_active.mpr ⟨_,lt,eq.symm,by omega⟩,by omega⟩
    unfold atV
    split_ifs <;> first | omega | grind
  have le := sum_le_sum pay
  have sub : xs ⊆ range m :=
    fun x h => mem_range.mpr (hx x h).2.1
  have eq : (range m).filter (· ∈ xs) = xs := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun t => ⟨sub t,t⟩⟩
  have sz : ((range m).filter (· ∈ exits a n k)).card ≤
      (exits a n k).card :=
    card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have width : ((range m).filter (· ∈ Ico k m)).card ≤ m-k := by
    rw [← Nat.card_Ico]
    exact card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have endpoint : ∑ x ∈ range m, atV x (a n) ≤ 1 := by
    simp [atV]
    split <;> omega
  simp only [sum_add_distrib,zero,← sum_filter,eq,sum_const,nsmul_eq_mul,
    mul_one] at le
  change (∑ x ∈ xs, (c x + 1)) ≤ _
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rw [← Nat.cast_sum] at le
  omega
variable {v b : ℕ}
theorem local_rows {w r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (ts : Finset ℕ) (sub : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ ts, r+w ≤ cnt (u*t) k m) :
    ts.card*r + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ w := by
    have part : c ⊆ debt a n v k := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,by omega,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge lt
    exact card_image_le.trans ((card_le_card part).trans loss)
  let xs := ((Ico k m).filter u.Coprime) \ bad
  have pay := step_cost h (uv.trans_le vk) km xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,cop⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    refine ⟨l,g,?_⟩
    intro i hi e
    by_contra! gt
    obtain ⟨j,hj,edge⟩ := h.least i hi u hu gt (e.symm ▸ cop.symm)
    rw [e] at edge
    rcases edge with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact no (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),ex.symm ▸ l,ey⟩,ex⟩)
    have := ceiling_fresh h (hj.trans hi) ex (hu.trans uv) cp fr
    omega) sub
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t ht)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at pay
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  exact (Nat.add_le_add bill large).trans
    (pay.trans (Nat.add_le_add_right (Nat.add_le_add_right size _) _))
theorem reverse_cut {w d r q : ℕ} (bl : Blocked a n d v u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m) (md : m ≤ d*v)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ comesFrom a n (d*v) (u+1),
      r+w ≤ cnt (u*t) k m) :
    cnt (d*v) (u+1) (d*u)*r + 2*q ≤ 2*(b+(m-k)+1) := by
  obtain ⟨h,hd,hv,hu,_,cp,last,fr,full⟩ := bl
  have fresh : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  let ts := comesFrom a n (d*v) (u+1)
  have sub : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m := by
    intro t ht
    obtain ⟨act,lo⟩ := mem_filter.mp (incoming_active le_rfl ht)
    exact ⟨lo,nested md act⟩
  have pay := local_rows h hu uv vk km cp.symm fresh size loss ts sub one many
  have need : cnt (d*v) (u+1) (d*u) ≤ 2*ts.card := by
    unfold cnt
    apply returns_bound h le_rfl last
    intro y hy
    obtain ⟨hy,co⟩ := mem_filter.mp hy
    obtain ⟨lo,lt⟩ := mem_Ico.mp hy
    rw [last] at full
    exact ⟨lo,full y (by omega) lt co⟩
  have := Nat.mul_le_mul_right r need
  rw [mul_assoc] at this
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other no_repeat)
export _root_.UFinishFour.RatioBridge (degree_count)
theorem exits_small (h : Trail a n) (hv : 0 < v) (hc : u.Coprime v)
    (hf : ¬ Spent a n u v) :
    ((range n).filter fun i => a i = u).card ≤ cnt u 1 v := by
  let e := (range n).filter fun i => a i = u
  have contain : e.image (fun i => a (i+1)) ⊆ (Ico 1 v).filter u.Coprime := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have cp := h.cop i (mem_range.mp hi)
    rw [he] at cp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h.pos _,ceiling_fresh h (mem_range.mp hi)
      he hv hc hf⟩,cp⟩
  have inj : Set.InjOn (fun i => a (i+1)) e := by
    intro i hi j hj eq
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    apply no_repeat (w := u) h
      (mem_filter.mpr ⟨hi,Or.inl ei⟩) (mem_filter.mpr ⟨hj,Or.inl ej⟩)
    simpa only [other,ei,ej,ite_true] using eq
  have count := card_le_card contain
  rw [card_image_of_injOn inj] at count
  exact count
theorem touches_of {t : ℕ} (used : Spent a n p t) (ne : t ≠ p) :
    t ∈ (touches a n p).image (other a p) := by
  obtain ⟨i,hi,e⟩ := used
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,?_⟩
  · unfold Same at e; omega
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> simp [other,x,y,ne]
theorem high_prime (h : Trail a n) (pr : p.Prime)
    (pk : p < k) (kp : k ≤ 2*p) (tp : 0 < T)
    (big : 2*T < (exits a n k).card) : p ∈ Active a n T := by
  have sub : exits a n k ⊆ insert p ((touches a n p).image (other a p)) := by
    intro t ht
    by_cases eq : t = p
    · exact mem_insert.mpr (.inl eq)
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp ht
    apply mem_insert_of_mem
    apply touches_of _ eq
    have cp : p.Coprime (a i) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro div
      have pos := h.pos i
      have := Nat.le_of_dvd (show 0 < a i-p by
        have := Nat.le_of_dvd pos div
        omega) (Nat.dvd_sub div (dvd_refl p))
      omega
    obtain ⟨j,hj,edge⟩ := h.least i hi p pr.pos (pk.trans_le ge) cp.symm
    exact ⟨j,hj.trans hi,reversed edge⟩
  have le := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  have num := degree_count a n p (by
    intro i hi e f
    have := h.cop i hi
    rw [e,f] at this
    exact (pr.coprime_iff_not_dvd.mp this) (dvd_refl p))
  by_contra no
  let s := (range n).filter fun i => a i = p
  have up : s.image (fun i => a (i+1)) ⊆ Ico 1 T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨h.pos _,lt_of_not_ge fun ge =>
      no (mem_active.mpr ⟨_,mem_range.mp hi,eq,ge⟩)⟩
  have inj : Set.InjOn (fun i => a (i+1)) s := by
    intro i hi j hj eq
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    apply no_repeat (w := p) h
      (mem_filter.mpr ⟨hi,Or.inl ei⟩) (mem_filter.mpr ⟨hj,Or.inl ej⟩)
    simpa only [other,ei,ej,ite_true] using eq
  have count := card_le_card up
  rw [card_image_of_injOn inj,Nat.card_Ico] at count
  unfold s at count
  split_ifs at num <;> omega
theorem threshold {P : Finset ℕ} (h : Trail a n)
    (hu : 0 < u) (uv : u < v) (cp : v.Coprime u)
    (fr : ¬ Spent a n v u) (vb : v ≤ b) (tv : T ≤ v) (tp : 0 < T)
    (pk : ∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p < k ∧ k ≤ 2*p)
    (big : 2*T < (exits a n k).card) :
    P.card * (cnt v 1 T - (2*cnt v 1 u+1)) ≤ (debt a n v b).card := by
  let W := (Ico 1 T).filter v.Coprime
  let E := (touches a n v).image (other a v)
  let Q := W \ E
  have cap : E.card ≤ 2*cnt v 1 u+1 := by
    have num := degree_count a n v (by
      intro i hi e f
      have := h.cop i hi
      rw [e,f,Nat.coprime_self] at this
      omega)
    have := exits_small h hu cp fr
    apply card_image_le.trans
    split_ifs at num <;> omega
  have info (p : ℕ) (hp : p ∈ Q) :
      0 < p ∧ p < T ∧ p < v ∧ p ∉ Active a n v := by
    obtain ⟨hp,out⟩ := mem_sdiff.mp hp
    obtain ⟨hp,cop⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ico.mp hp
    refine ⟨lo,hi,by omega,?_⟩
    intro act
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp act
    apply out
    apply touches_of _ (by omega)
    rcases ge.eq_or_lt with e|l
    · exact ⟨i,lt,Or.inr ⟨rfl,e.symm⟩⟩
    obtain ⟨j,hj,ed⟩ := h.least i lt v (by omega) l cop.symm
    exact ⟨j,hj.trans lt,reversed ed⟩
  have sub : P ⊆ (Active a n T).filter (b ≤ ·) := by
    intro p hp
    obtain ⟨pr,lo,hi,up⟩ := pk p hp
    exact mem_filter.mpr ⟨high_prime h pr hi up tp big,lo⟩
  have bill := at_any_cut h vb info
  have each (p : ℕ) (hp : p ∈ P) :
      cnt v 1 T - (2*cnt v 1 u+1) ≤ (Q.filter p.Coprime).card := by
    have eq : Q.filter p.Coprime = Q := by
      apply filter_true_of_mem
      intro y hy
      obtain ⟨pr,lo,_⟩ := pk p hp
      exact pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (info y hy).1 (by
          have := (info y hy).2.1
          omega))
    rw [eq]
    have := card_le_card (inter_subset_right : W ∩ E ⊆ E)
    have := card_sdiff_add_card_inter W E
    change W.card - _ ≤ (W \ E).card
    omega
  have tot := sum_le_sum each
  rw [sum_const,smul_eq_mul] at tot
  exact tot.trans ((sum_le_sum_of_subset sub).trans bill)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
def net (a : ℕ → ℕ) (n m x : ℕ) : ℤ :=
  ∑ i ∈ range n, flow a (fun j => square m (a j) (a (j+1))) x i
def fallen (a : ℕ → ℕ) (n m : ℕ) :=
  (exits a n m).filter fun x => net a n m x = -1
theorem debt_fallen (h : Trail a n) (le : v ≤ m) :
    (debt a n v m).card ≤ (fallen a n m).card + 1 := by
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := debt a n v m
  let s := fallen a n m
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b :=
    fun _ hh => mem_range.mpr (mem_filter.mp (mem_filter.mp hh).1).2
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    exact mem_range.mpr ((mem_filter.mp hi).2.2.1.trans_le le)
  have ex := exhausted h (square m)
    (by intros; simp [square,and_comm]) (by
      intro x y z hy hz
      simp [square] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have bound : ∀ x ∈ b, (∑ i ∈ c, atV x (a (i+1))) ≤
      (∑ i ∈ range n, flow a l x i) + (if x ∈ s then 1 else 0) +
        atV x (a n) := by
    intro x hx
    by_cases hxs : x ∈ exits a n m
    · have hz : ∑ i ∈ c, atV x (a (i+1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : x ≠ a (i+1) := by
          intro e
          exact (mem_filter.mp hi).2.2.2 (e ▸ nested le (mem_filter.mp hxs).1)
        simp [atV,hn]
      rw [hz]
      by_cases neg : (∑ i ∈ range n, flow a l x i) < 0
      · have eq := (deficit (hstop x).1 neg).1
        have mem : x ∈ s := mem_filter.mpr ⟨hxs,eq⟩
        rw [eq,if_pos mem]
        unfold atV
        split <;> omega
      unfold atV
      split_ifs <;> omega
    · have he : stop x = n := by
        apply le_antisymm (hstop x).1.bound
        by_contra! ht
        obtain ⟨ha,hf⟩ := (hstop x).2 ht
        have hx' : x < m := mem_range.mp hx
        simp [l,square,← ha,hx'] at hf
        exact hxs (mem_filter.mpr
          ⟨mem_active.mpr ⟨_,ht,ha.symm,hf⟩,hx'⟩)
      have hk := (hstop x).1
      rw [he] at hk
      have hh : (∑ i ∈ c, atV x (a (i+1))) ≤
          ∑ i ∈ range n, incoming a l x i := by
        calc
          _ = ∑ i ∈ c, incoming a l x i := by
            apply sum_congr rfl
            intro i hi
            have hn := (mem_filter.mp hi).2.1
            simp [incoming,l,square,not_lt.mpr hn]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _
            unfold incoming atV
            split_ifs <;> norm_num
      rw [balance hk]
      have hp : 0 ≤ atV x (a 0) := by unfold atV; split <;> norm_num
      split <;> omega
  have total := sum_le_sum bound
  rw [sum_comm, sum_add_distrib, sum_add_distrib, zero_sum b hl] at total
  have counts : ∀ i ∈ c, (∑ x ∈ b, atV x (a (i+1))) = 1 := by
    intro i hi
    simp [atV,hc i hi]
  rw [sum_congr rfl counts] at total
  have sf : b.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hs hx)
  have endpt : (∑ x ∈ b, atV x (a n)) ≤ 1 := by
    simp [atV]
    split <;> norm_num
  rw [← sum_filter,sf] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  change c.card ≤ s.card + 1
  omega
theorem flip (h : Trail a n) (pr : p.Prime)
    (hx : x ∈ fallen a n (p+1)) (lt : x < p) : x ∉ fallen a n p := by
  obtain ⟨hx,eq⟩ := mem_filter.mp hx
  obtain ⟨act,_⟩ := mem_filter.mp hx
  obtain ⟨j,hj,ej,ge⟩ := mem_active.mp act
  have pos : 0 < x := ej ▸ h.pos j
  have cp := (pr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt pos lt)).symm
  obtain ⟨i,hi,edge⟩ := h.least j hj p pr.pos ge
    (show (a j).Coprime p by rwa [ej])
  rw [ej] at edge
  have hin := hi.trans hj
  intro old
  have eq0 := (mem_filter.mp old).2
  let f (m : ℕ) := flow a (fun j => square m (a j) (a (j+1))) x
  have z : (∑ r ∈ range n, (f (p+1) r - f p r)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (eq.trans eq0.symm)
  have only : (∑ r ∈ range n, (f (p+1) r - f p r)) =
      f (p+1) i - f p i := by
    apply sum_eq_single_of_mem i (mem_range.mpr hin)
    intro r hr ne
    have miss : ¬ Same (a r) (a (r+1)) x p := by
      intro pair
      have swap {y z w t : ℕ} (h1 : Same y z x p) (h2 : Same w t x p) :
          Same y z w t := by unfold Same at *; omega
      rcases lt_or_gt_of_ne ne with l|g
      · exact h.fresh i hin ⟨r,l,swap pair edge⟩
      exact h.fresh r (mem_range.mp hr) ⟨i,g,swap edge pair⟩
    simp only [f,flow,square,decide_eq_true_eq,atV]
    unfold Same at miss
    split_ifs <;> omega
  rw [only] at z
  rcases edge with ⟨l,r⟩|⟨l,r⟩ <;>
    simp [f,flow,square,l,r,lt,lt.ne,lt.not_gt,atV] at z
theorem half_debt (h : Trail a n) (pr : p.Prime) (le : v ≤ p) :
    2*(debt a n v (p+1)).card ≤ (exits a n p).card+3 := by
  have sub : debt a n v (p+1) ⊆ debt a n v p := by
    intro i hi
    obtain ⟨hi,l,r⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by omega,r⟩
  have inc : fallen a n p ∪ fallen a n (p+1) ⊆ insert p (exits a n p) := by
    intro x hx
    rcases mem_union.mp hx with l|r
    · exact mem_insert_of_mem (mem_filter.mp l).1
    obtain ⟨act,lt⟩ := mem_filter.mp (mem_filter.mp r).1
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|l
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨nested (by omega) act,l⟩)
  have dis : Disjoint (fallen a n p) (fallen a n (p+1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact flip h pr hy (mem_filter.mp (mem_filter.mp hx).1).2 hx
  have bound := (card_le_card inc).trans (card_insert_le _ _)
  rw [card_union_of_disjoint dis] at bound
  have := card_le_card sub
  have := debt_fallen h le
  have := debt_fallen h (show v ≤ p+1 by omega)
  omega
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UNextThirteen.RatioSieve (penalty)
theorem sharp {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 5) : 2030/10000 ≤ density s := by
  let ps : Finset ℕ := {2,3,5,7,11,13}
  have per (p : ℕ) (hp : p ∈ s) :
      (16/17 : ℚ) ≤ (1-1/(p : ℚ))*penalty p := by
    have pr := prime p hp
    by_cases ge : 17 ≤ p
    · have big : (17 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 17) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11,13} : Finset ℕ) at miss
      rw [penalty,if_neg miss]
      linarith
    have low : p < 17 := by omega
    interval_cases p <;> norm_num [penalty] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 16/17)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h|h <;> subst p <;> norm_num [penalty]
    unfold penalty
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty p ≤ ∏ p ∈ ps, penalty p := by
    have eq : ∏ p ∈ s, penalty p =
        ∏ p ∈ ps, (if p ∈ s then penalty p else 1) := by
      rw [← prod_filter]
      symm
      apply prod_subset (fun p hp => (mem_filter.mp hp).2)
      intro p hp miss
      exact if_neg (fun h => miss (mem_filter.mpr ⟨h,hp⟩))
    rw [eq]
    apply prod_le_prod
    · intro p _
      split <;> linarith [add p]
    intro p _
    split <;> linarith [add p]
  have le := prod.trans (mul_le_mul_of_nonneg_left cost (density_range prime).1)
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 16/17)
    (by norm_num) size
  have fin := lo.trans le
  norm_num [ps,penalty] at fin
  linarith
theorem five {w : ℕ} (hw : 0 < w) (small : w ≤ 30029) :
    w.primeFactors.card ≤ 5 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 30029 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 5 < s.card at many
  have excess : (p \ s).card ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
theorem error_zero (hs : ∀ q ∈ s, q.Prime) (b : ℕ) :
    (2-2^s.card ≤ 2*((allowed s 0 b).card-(b : ℚ)*density s) ∨ s = ∅) ∧
    2*((allowed s 0 b).card-(b : ℚ)*density s) ≤ 2^s.card := by
  induction s using Finset.induction_on generalizing b with
  | empty =>
    have eq : allowed ∅ 0 b = Ioc 0 b := by ext; simp [mem_allowed,free]
    simp [eq,density]
  | @insert p s miss ih =>
    have hp := hs p (mem_insert_self _ _)
    have sub : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have total : ((allowed (insert p s) 0 b).card : ℚ) +
        (allowed s 0 (b/p)).card = (allowed s 0 b).card := by
      have := sieving sub hp miss 0 b
      rw [Nat.zero_div] at this
      exact_mod_cast this
    have rb := rounding b hp.pos
    obtain ⟨nn,le⟩ := density_range sub
    have l := mul_le_mul_of_nonneg_right rb.1 nn
    have r := mul_le_mul_of_nonneg_right rb.2 nn
    have den : density (insert p s) = (1-1/(p : ℚ))*density s :=
      prod_insert miss
    rw [den,card_insert_of_notMem miss,pow_succ]
    simp only [div_eq_mul_inv] at l r ⊢
    by_cases emp : s = ∅
    · subst s
      have eq (t : ℕ) : allowed ∅ 0 t = Ioc 0 t := by
        ext; simp [mem_allowed,free]
      simp only [eq,Nat.card_Ioc,Nat.sub_zero,density,prod_empty,card_empty,
        pow_zero] at total l r ⊢
      exact ⟨Or.inl (by linarith),by linarith⟩
    obtain ⟨a1,a2⟩ := ih sub b
    obtain ⟨b1,b2⟩ := ih sub (b/p)
    have := a1.resolve_right emp
    have := b1.resolve_right emp
    exact ⟨Or.inl (by linarith),by linarith⟩
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
theorem next_exits {p : ℕ} :
    (exits a n (p+1)).card ≤ (exits a n p).card+1 := by
  have sub : exits a n (p+1) ⊆ insert p (exits a n p) := by
    intro x hx
    obtain ⟨act,lt⟩ := mem_filter.mp hx
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|l
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨nested (by omega) act,l⟩)
  exact (card_le_card sub).trans (card_insert_le _ _)
end RatioBridge
namespace RatioSieve
open Finset
theorem scaled {w a b r e : ℕ} (hw : 0 < w) (ha : 0 < a) (hab : a ≤ b)
    (size : w.primeFactors.card ≤ e)
    (den : (r:ℚ)/10000 ≤ density w.primeFactors) :
    r*(b-a) ≤ 10000*(((Ico a b).filter w.Coprime).card+(2^e-1)) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have ab : a-1 ≤ b-1 := by omega
  have le := (abs_le.mp (discrepancy prime ab)).1
  rw [coprime_set hw,show Ioc (a-1) (b-1) = Ico a b by ext; simp; omega]
    at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have mul := mul_le_mul_of_nonneg_left den
    (show 0 ≤ ((b-1 : ℕ):ℚ)-(↑(a-1 : ℕ):ℚ) from
      sub_nonneg.mpr (by exact_mod_cast ab))
  rw [show b-a = (b-1)-(a-1) by omega,← Nat.cast_le (α := ℚ),
    Nat.cast_mul,Nat.cast_sub ab,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ 2^e by exact Nat.one_le_pow _ _ (by decide))]
  push_cast
  linarith
end RatioSieve
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u p B G : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioPeriod
variable {d x y : ℕ}
export _root_.ULastSevenFields.Forward.RatioBridge (forward_four)
end RatioBridge
namespace RoofPart
namespace InnerBatch
open Finset
end InnerBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
export _root_.BandsTen.RatioBridge (forkTest)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace InnerSieve
open Finset
def free (s : Finset ℕ) (z : ℕ) : Prop :=
  ∀ p ∈ s, ¬ p ∣ z
noncomputable def allowed (s : Finset ℕ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Ioc a b).filter (free s)
theorem mem_allowed {s : Finset ℕ} {a b z : ℕ} :
    z ∈ allowed s a b ↔ (a < z ∧ z ≤ b) ∧ free s z := by
  classical
  simp only [allowed,mem_filter,mem_Ioc]
variable {s : Finset ℕ} {a b p : ℕ}
theorem sieving (hs : ∀ q ∈ s, q.Prime) (hp : p.Prime) (miss : p ∉ s)
    (a b : ℕ) :
    (allowed (insert p s) a b).card +
      (allowed s (a/p) (b/p)).card = (allowed s a b).card := by
  have eq : allowed (insert p s) a b =
      (allowed s a b).filter fun z => ¬ p ∣ z := by
    ext z
    simp [mem_allowed,free,and_assoc,and_left_comm,and_comm]
  have mul : (allowed s (a/p) (b/p)).image (p * ·) =
      (allowed s a b).filter fun z => p ∣ z := by
    ext z
    rw [mem_image,mem_filter,mem_allowed]
    constructor
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨⟨lo,hi⟩,fr⟩ := mem_allowed.mp hk
      rw [Nat.div_lt_iff_lt_mul hp.pos] at lo
      rw [Nat.le_div_iff_mul_le hp.pos] at hi
      rw [mul_comm p k]
      refine ⟨⟨⟨lo,hi⟩,?_⟩,dvd_mul_left _ _⟩
      intro q hq d
      rcases (hs q hq).dvd_mul.mp d with dl | dr
      · exact fr q hq dl
      exact miss ((Nat.prime_dvd_prime_iff_eq (hs q hq) hp).mp dr ▸ hq)
    rintro ⟨⟨⟨lo,hi⟩,fr⟩,k,rfl⟩
    refine ⟨k,mem_allowed.mpr ⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · rw [Nat.div_lt_iff_lt_mul hp.pos,mul_comm]
      exact lo
    · rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
      exact hi
    exact fun q hq d => fr q hq (dvd_mul_of_dvd_right d p)
  have count := congrArg Finset.card mul
  rw [card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at count
  rw [eq,count,add_comm]
  exact card_filter_add_card_filter_not _
theorem coprime_set {w : ℕ} (hw : 0 < w) (a b : ℕ) :
    allowed w.primeFactors a b =
      (Ioc a b).filter fun z => w.Coprime z := by
  ext z
  rw [mem_allowed,mem_filter,mem_Ioc]
  apply and_congr_right
  intro _
  constructor
  · intro fr
    by_contra h
    obtain ⟨p,hp,dp,dz⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact fr p (Nat.mem_primeFactors.mpr ⟨hp,dp,hw.ne'⟩) dz
  intro cop p hp d
  obtain ⟨pr,dw,_⟩ := Nat.mem_primeFactors.mp hp
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pr,dw,d⟩) cop
end InnerSieve
namespace InnerBatch
open Finset
end InnerBatch
namespace InnerSieve
open Finset InnerBatch
variable {v y : ℕ}
end InnerSieve
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
noncomputable def density (s : Finset ℕ) : ℚ :=
  ∏ p ∈ s, (1 - 1/(p : ℚ))
theorem density_range (hs : ∀ q ∈ s, q.Prime) :
    0 ≤ density s ∧ density s ≤ 1 := by
  have bound (q : ℕ) (hq : q ∈ s) :
      0 ≤ 1 - 1/(q : ℚ) ∧ 1 - 1/(q : ℚ) ≤ 1 := by
    have h : 1 ≤ (q : ℚ) := by exact_mod_cast (hs q hq).one_lt.le
    constructor
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h
        |>.trans (by norm_num))
    exact sub_le_self _ (by positivity)
  exact ⟨prod_nonneg (fun q hq => (bound q hq).1),
    (prod_le_prod (fun q hq => (bound q hq).1)
      (fun q hq => (bound q hq).2)).trans (by simp)⟩
theorem rounding (n : ℕ) (hp : 0 < p) :
    ((n/p : ℕ) : ℚ) ≤ n/(p : ℚ) ∧
    n/(p : ℚ) ≤ ((n/p : ℕ) : ℚ)+1 := by
  have pos : 0 < (p : ℚ) := by exact_mod_cast hp
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · exact_mod_cast Nat.div_mul_le_self n p
  exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp
    (show n/p < n/p+1 by omega) |>.le
end InnerSieve
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace InnerBalance
open Finset
def atV (x y : ℕ) : ℤ := if x = y then 1 else 0
def flow (a : ℕ → ℕ) (l : ℕ → Bool) (x i : ℕ) : ℤ :=
  if l i then atV x (a i) - atV x (a (i+1)) else 0
def incoming (a : ℕ → ℕ) (l : ℕ → Bool) (x i : ℕ) : ℤ :=
  if l i then 0 else atV x (a (i+1))
def degree (a : ℕ → ℕ) (l : ℕ → Bool) (x i : ℕ) : ℤ :=
  if l i then atV x (a i) + atV x (a (i+1)) else 0
structure Cut (a : ℕ → ℕ) (l : ℕ → Bool) (n x k : ℕ) : Prop where
  bound : k ≤ n
  before : ∀ i < k, l i = false → x ≠ a i
  after : ∀ i, k ≤ i → i < n → l i = true →
    x ≠ a i ∧ x ≠ a (i+1)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
theorem telescope (h : ∀ i < k, l i = false → x ≠ a i) :
    ∑ i ∈ range k, flow a l x i =
      atV x (a 0) - atV x (a k) + ∑ i ∈ range k, incoming a l x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih (fun i hi => h i (by omega))]
    cases e : l k with
    | false =>
      have hz : atV x (a k) = 0 := by
        simp [atV,h k (by omega) e]
      simp only [flow,incoming,e,Bool.false_eq_true,ite_false,hz]
      ring
    | true =>
      simp only [flow,incoming,e,ite_true]
      ring
theorem balance (h : Cut a l n x k) :
    ∑ i ∈ range n, flow a l x i =
      atV x (a 0) - atV x (a k) + ∑ i ∈ range k, incoming a l x i := by
  rw [← telescope h.before]
  symm
  apply sum_subset (range_mono h.bound)
  intro i hi hni
  have hin := mem_range.mp hi
  have hki : k ≤ i := le_of_not_gt (mt mem_range.mpr hni)
  cases e : l i with
  | false => simp [flow,e]
  | true =>
    obtain ⟨ha,hb⟩ := h.after i hki hin e
    simp [flow,e,atV,ha,hb]
theorem parity :
    ∑ i ∈ range n, degree a l x i =
      ∑ i ∈ range n, flow a l x i +
        2 * ∑ i ∈ range n, (if l i then atV x (a (i+1)) else 0) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases e : l i <;> simp [flow,degree,e]
  ring
theorem nonneg (a : ℕ → ℕ) (l : ℕ → Bool) (x k : ℕ) :
    0 ≤ ∑ i ∈ range k, incoming a l x i := by
  apply sum_nonneg
  intro i _
  unfold incoming atV
  split_ifs <;> norm_num
theorem deficit (h : Cut a l n x k)
    (neg : ∑ i ∈ range n, flow a l x i < 0) :
    (∑ i ∈ range n, flow a l x i) = -1 ∧
      x ≠ a 0 ∧ x = a k ∧ Odd (∑ i ∈ range n, degree a l x i) := by
  have eq := balance h
  have nn := nonneg a l x k
  have b : (∑ i ∈ range n, flow a l x i) = -1 ∧ x ≠ a 0 ∧
      x = a k := by
    unfold atV at eq
    split_ifs at eq <;> omega
  refine ⟨b.1,b.2.1,b.2.2,?_⟩
  rw [parity,b.1]
  refine ⟨(∑ i ∈ range n, (if l i then atV x (a (i+1)) else 0))-1,?_⟩
  ring
theorem zero_sum (b : Finset ℕ)
    (hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b) :
    ∑ x ∈ b, ∑ i ∈ range n, flow a l x i = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  cases e : l i with
  | false => simp [flow,e]
  | true =>
    obtain ⟨ha,hb⟩ := hl i (mem_range.mp hi) e
    simp [flow,e,atV,sum_sub_distrib,ha,hb]
theorem cuts_exist (a : ℕ → ℕ) (l : ℕ → Bool) (n : ℕ)
    (exhausted : ∀ i < n, l i = false → ∀ j < n, i < j →
      l j = true → a i ≠ a j ∧ a i ≠ a (j+1)) :
    ∃ stop : ℕ → ℕ, ∀ x, Cut a l n x (stop x) ∧
      (stop x < n → x = a (stop x) ∧ l (stop x) = false) := by
  classical
  suffices h : ∀ x, ∃ k, Cut a l n x k ∧
      (k < n → x = a k ∧ l k = false) from Classical.axiomOfChoice h
  intro x
  by_cases h : ∃ i, i < n ∧ x = a i ∧ l i = false
  · obtain ⟨hi,he,hf⟩ := Nat.find_spec h
    refine ⟨Nat.find h,⟨hi.le,?_,?_⟩,fun _ => ⟨he,hf⟩⟩
    · intro i hlt hfalse heq
      exact Nat.find_min h hlt ⟨hlt.trans hi,heq,hfalse⟩
    · intro j hj hjn hjt
      have hlt : Nat.find h < j := by
        apply lt_of_le_of_ne hj
        intro e
        rw [← e,hf] at hjt
        contradiction
      rw [he]
      exact exhausted _ hi hf j hjn hlt hjt
  · refine ⟨n,⟨le_rfl,?_,?_⟩,by simp⟩
    · intro i hi hfalse he
      exact h ⟨i,hi,he,hfalse⟩
    · intro j hj hlt
      omega
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
noncomputable def penalty (p : ℕ) : ℚ :=
  if p ∈ ({2,3,5,7,11,13} : Finset ℕ) then
    (16/17) / (1 - 1/(p : ℚ)) else 1
theorem five {w : ℕ} (hw : 0 < w) (small : w ≤ 30029) :
    w.primeFactors.card ≤ 5 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 30029 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 5 < s.card at many
  have excess : (p \ s).card ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
end InnerSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
export _root_.FlipUnited.RatioBridge (debt_limit)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other)
export _root_.UFinishFour.RatioBridge (degree_count)
export _root_.FlipUnited.RatioBridge (exits_small touches_of high_prime)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.FlipUnited.RatioBridge (half_debt)
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.FlipUnited.RatioBridge (next_exits)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
end RoofPart
namespace BackPart
namespace InnerSieve
open Finset
export _root_.FlipUnited.RoofPart.InnerSieve (free allowed mem_allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (sieving coprime_set density density_range rounding)
theorem discrepancy (hs : ∀ q ∈ s, q.Prime) (hab : a ≤ b) :
    |((allowed s a b).card : ℚ) - (b-a : ℚ)*density s| ≤
      2^s.card-1 := by
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have eq : allowed ∅ a b = Ioc a b := by
      ext z
      simp [mem_allowed,free]
    rw [eq,Nat.card_Ioc,Nat.cast_sub hab]
    simp [density]
  | @insert p s miss ih =>
    have hp := hs p (mem_insert_self _ _)
    have sub : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have first := abs_le.mp (ih sub hab)
    have second := abs_le.mp (ih sub (Nat.div_le_div_right hab : a/p ≤ b/p))
    have total : ((allowed (insert p s) a b).card : ℚ) +
        (allowed s (a/p) (b/p)).card = (allowed s a b).card := by
      exact_mod_cast sieving sub hp miss a b
    have ra := rounding a hp.pos
    have rb := rounding b hp.pos
    obtain ⟨nn,le⟩ := density_range sub
    have lower := mul_le_mul_of_nonneg_right ra.1 nn
    have upper := mul_le_mul_of_nonneg_right ra.2 nn
    have lower' := mul_le_mul_of_nonneg_right rb.1 nn
    have upper' := mul_le_mul_of_nonneg_right rb.2 nn
    have den : density (insert p s) = (1-1/(p : ℚ))*density s :=
      prod_insert miss
    rw [den,card_insert_of_notMem miss,pow_succ]
    simp only [div_eq_mul_inv] at lower upper lower' upper' ⊢
    apply abs_le.mpr
    constructor <;> linarith
theorem scaled {w a b r e : ℕ} (hw : 0 < w) (ha : 0 < a) (hab : a ≤ b)
    (size : w.primeFactors.card ≤ e)
    (den : (r:ℚ)/10000 ≤ density w.primeFactors) :
    r*(b-a) ≤ 10000*(((Ico a b).filter w.Coprime).card+(2^e-1)) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have ab : a-1 ≤ b-1 := by omega
  have le := (abs_le.mp (discrepancy prime ab)).1
  rw [coprime_set hw,show Ioc (a-1) (b-1) = Ico a b by ext; simp; omega]
    at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have mul := mul_le_mul_of_nonneg_left den
    (show 0 ≤ ((b-1 : ℕ):ℚ)-(↑(a-1 : ℕ):ℚ) from
      sub_nonneg.mpr (by exact_mod_cast ab))
  rw [show b-a = (b-1)-(a-1) by omega,← Nat.cast_le (α := ℚ),
    Nat.cast_mul,Nat.cast_sub ab,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ 2^e by exact Nat.one_le_pow _ _ (by decide))]
  push_cast
  linarith
export _root_.FlipUnited.RoofPart.InnerSieve (five)
theorem six {w : ℕ} (hw : 0 < w) (small : w ≤ 500000) :
    w.primeFactors.card ≤ 6 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 500000 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 6 < s.card at many
  have excess : (p \ s).card+1 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_succ] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
theorem seven {w : ℕ} (hw : 0 < w) (small : w ≤ 6000000) :
    w.primeFactors.card ≤ 7 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 6000000 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 7 < s.card at many
  have excess : (p \ s).card+2 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_add] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
set_option maxHeartbeats 2000000 in
theorem eight {w : ℕ} (hw : 0 < w) (small : w ≤ 146800640) :
    w.primeFactors.card ≤ 8 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 146800640 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 8 < s.card at many
  have excess : (p \ s).card+3 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_add] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
export _root_.FlipUnited.RoofPart.InnerSieve (penalty)
theorem sharp {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    {e : ℕ} (size : s.card ≤ e) :
    (16/17:ℚ)^e ≤ density s *
      ∏ p ∈ ({2,3,5,7,11,13} : Finset ℕ), penalty p := by
  let ps : Finset ℕ := {2,3,5,7,11,13}
  have per (p : ℕ) (hp : p ∈ s) :
      (16/17 : ℚ) ≤ (1-1/(p : ℚ))*penalty p := by
    have pr := prime p hp
    by_cases ge : 17 ≤ p
    · have big : (17 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 17) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11,13} : Finset ℕ) at miss
      rw [penalty,if_neg miss]
      linarith
    have low : p < 17 := by omega
    interval_cases p <;> norm_num [penalty] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 16/17)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h|h <;> subst p <;> norm_num [penalty]
    unfold penalty
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty p ≤ ∏ p ∈ ps, penalty p := by
    have eq : ∏ p ∈ s, penalty p =
        ∏ p ∈ ps, (if p ∈ s then penalty p else 1) := by
      rw [← prod_filter]
      symm
      apply prod_subset (fun p hp => (mem_filter.mp hp).2)
      intro p hp miss
      exact if_neg (fun h => miss (mem_filter.mpr ⟨h,hp⟩))
    rw [eq]
    apply prod_le_prod
    · intro p _
      split <;> linarith [add p]
    intro p _
    split <;> linarith [add p]
  have le := prod.trans (mul_le_mul_of_nonneg_left cost (density_range prime).1)
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 16/17)
    (by norm_num) size
  exact lo.trans le
end InnerSieve
namespace RatioBridge
open Finset InnerSieve
export _root_.BandsTen.RatioBridge (cnt)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
structure Rates : Prop where
  five : ∀ {x l r : ℕ}, 0 < x → x ≤ 30029 → 0 < l → l ≤ r →
    2030*(r-l) ≤ 10000*(cnt x l r+31)
  six : ∀ {x l r : ℕ}, 0 < x → x ≤ 50000 → 0 < l → l ≤ r →
    1918*(r-l) ≤ 10000*(cnt x l r+63)
  seven : ∀ {x l r : ℕ}, 0 < x → x ≤ 6000000 → 0 < l → l ≤ r →
    1800*(r-l) ≤ 10000*(cnt x l r+127)
  eight : ∀ {x l r : ℕ}, 0 < x → x ≤ 20000000 → 0 < l → l ≤ r →
    1695*(r-l) ≤ 10000*(cnt x l r+255)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rates : Rates := by
  constructor
  · intro x l r hx cap hl hr
    have sz := five hx (by omega)
    apply scaled (r := 2030) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
  · intro x l r hx cap hl hr
    have sz := six hx (by omega)
    apply scaled (r := 1918) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
  · intro x l r hx cap hl hr
    have sz := seven hx (by omega)
    apply scaled (r := 1800) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
  · intro x l r hx cap hl hr
    have sz := eight hx (by omega)
    apply scaled (r := 1695) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
end RatioBridge
namespace InnerBatch
open Finset
end InnerBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
export _root_.BandsTen.RatioBridge (forkTest)
export _root_.BandsTen.RatioBridge (fork_use)
variable {s : Finset ℕ} {t : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace InnerBalance
open Finset
export _root_.FlipUnited.RoofPart.InnerBalance (atV flow)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.FlipUnited.RoofPart.InnerBalance (deficit zero_sum cuts_exist)
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (ceiling_fresh)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.BandsTen.RatioBridge (stair total stair_pay)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
export _root_.FlipUnited.RatioBridge (debt_limit)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (clean_band)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
def dip (a : ℕ → ℕ) (n m k u : ℕ) (xs : Finset ℕ) :=
  ((Ico k m) \ xs).filter fun x =>
    total a n m k u x = -1 ∧ x ∈ Active a n (u+1)
theorem step_cost (h : Trail a n) (hu : u < k) (km : k ≤ m)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    (∑ x ∈ xs, ((ts.filter fun t => t.Coprime x).card)) ≤
      (exits a n k).card + (dip a n m k u xs).card + 1 := by
  let l := fun i => stair m k u (a i) (a (i+1))
  have ex := exhausted h (stair m k u)
    (by intros; unfold stair; congr 1; apply propext; omega) (by
      intro x y z hy hz
      simp [stair] at hz ⊢
      omega)
  obtain ⟨stop,hs⟩ := cuts_exist a l n ex
  have zero : ∑ x ∈ range m, total a n m k u x = 0 := by
    apply zero_sum (l := l)
    simp only [l,stair,decide_eq_true_eq,mem_range]
    exact fun _ _ e => ⟨e.1,e.2.1⟩
  let c := fun x => (ts.filter fun t => t.Coprime x).card
  have pay (x : ℕ) (xm : x ∈ range m) :
      (if x ∈ xs then (c x : ℤ) else 0) ≤
      total a n m k u x + atV x (a n) +
        (if x ∈ exits a n k then 1 else 0) +
        (if x ∈ dip a n m k u xs then 1 else 0) := by
    replace xm := mem_range.mp xm
    by_cases yes : x ∈ xs
    · obtain ⟨kx,_,cap⟩ := hx x yes
      have z : ((ts.filter fun t => t.Coprime x).card : ℤ) ≤
          total a n m k u x + atV x (a n) :=
        stair_pay h ts (by omega) xm hu kx cap ht
      rw [if_pos yes]
      unfold c
      split_ifs <;> omega
    rw [if_neg yes]
    by_cases neg : total a n m k u x < 0
    · have e := deficit (hs x).1 neg
      change total a n m k u x = -1 ∧ _ at e
      rw [e.1]
      by_cases eq : x = a n
      · unfold atV; split_ifs <;> omega
      have lt := lt_of_le_of_ne (hs x).1.bound (fun z => eq (z ▸ e.2.2.1))
      have bad := ((hs x).2 lt).2
      have ed := e.2.2.1
      simp [l,stair,← ed,xm] at bad
      by_cases high : k ≤ x
      · have mem : x ∈ dip a n m k u xs := mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_Ico.mpr ⟨high,xm⟩,yes⟩,e.1,
            mem_active.mpr ⟨_,lt,ed.symm,by omega⟩⟩
        rw [if_pos mem]
        unfold atV; split_ifs <;> omega
      have mem : x ∈ exits a n k := mem_filter.mpr
        ⟨mem_active.mpr ⟨_,lt,ed.symm,by omega⟩,by omega⟩
      rw [if_pos mem]
      unfold atV; split_ifs <;> omega
    unfold atV; split_ifs <;> omega
  have le := sum_le_sum pay
  have sub : xs ⊆ range m :=
    fun x h => mem_range.mpr (hx x h).2.1
  have eq : (range m).filter (· ∈ xs) = xs := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun t => ⟨sub t,t⟩⟩
  have sz : ((range m).filter (· ∈ exits a n k)).card ≤
      (exits a n k).card :=
    card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have width : ((range m).filter (· ∈ dip a n m k u xs)).card ≤
      (dip a n m k u xs).card := by
    exact card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have endpoint : ∑ x ∈ range m, atV x (a n) ≤ 1 := by
    simp [atV]
    split <;> omega
  simp only [sum_add_distrib,zero,← sum_filter,eq,sum_const,nsmul_eq_mul,
    mul_one] at le
  change (∑ x ∈ xs, c x) ≤ _
  rw [← Nat.cast_sum] at le
  omega
theorem pair_dip {p : ℕ} (h : Trail a n) (pr : p.Prime)
    (pk : p < k) (xs : Finset ℕ)
    (hx : x ∈ dip a n m k p xs)
    (old : x ∈ dip a n m k (p-1) xs) : p ∣ x := by
  obtain ⟨hx,eq,act⟩ := mem_filter.mp hx
  obtain ⟨kx,xm⟩ := mem_Ico.mp (mem_sdiff.mp hx).1
  obtain ⟨j,hj,ej,ge⟩ := mem_active.mp act
  by_contra no
  have cp := (pr.coprime_iff_not_dvd.mpr no).symm
  obtain ⟨i,hi,edge⟩ := h.least j hj p pr.pos ge
    (show (a j).Coprime p by rwa [ej])
  rw [ej] at edge
  have hin := hi.trans hj
  have eq0 := (mem_filter.mp old).2.1
  let f (u : ℕ) := flow a (fun j => stair m k u (a j) (a (j+1))) x
  have z : (∑ r ∈ range n, (f p r - f (p-1) r)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (eq.trans eq0.symm)
  have only : (∑ r ∈ range n, (f p r - f (p-1) r)) =
      f p i - f (p-1) i := by
    apply sum_eq_single_of_mem i (mem_range.mpr hin)
    intro r hr ne
    have miss : ¬ Same (a r) (a (r+1)) x p := by
      intro pair
      have swap {y z w t : ℕ} (h1 : Same y z x p) (h2 : Same w t x p) :
          Same y z w t := by unfold Same at *; omega
      rcases lt_or_gt_of_ne ne with l|g
      · exact h.fresh i hin ⟨r,l,swap pair edge⟩
      exact h.fresh r (mem_range.mp hr) ⟨i,g,swap edge pair⟩
    by_cases l : x = a r
    · have ne : a (r+1) ≠ p := fun e => miss (.inl ⟨l.symm,e⟩)
      simp only [f,flow,stair,decide_eq_true_eq,atV,← l]
      split_ifs <;> omega
    by_cases t : x = a (r+1)
    · have ne : a r ≠ p := fun e => miss (.inr ⟨e,t.symm⟩)
      simp only [f,flow,stair,decide_eq_true_eq,atV,← t]
      split_ifs <;> omega
    simp [f,flow,atV,l,t]
  rw [only] at z
  have := pr.pos
  rcases edge with ⟨l,r⟩|⟨l,r⟩ <;>
    simp only [f,flow,stair,l,r,decide_eq_true_eq,atV] at z <;>
    split_ifs at z <;> omega
variable {v b p : ℕ}
theorem twin (h : Trail a n) (pr : p.Prime) (big : 43 ≤ p)
    (pk : p < k) (km : k ≤ m) (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) < p)
    (ht : ∀ t ∈ ts, p < t ∧ t ∈ Active a n m) :
    2*(∑ x ∈ xs, (ts.filter fun t => t.Coprime x).card) + xs.card ≤
      2*((exits a n k).card+1) + (m-k) + m/43+1 := by
  have pay (y : ℕ) (lo : p-1 ≤ y) (hi : y ≤ p) :=
    step_cost h (hi.trans_lt pk) km xs ts (by
      intro x xh
      obtain ⟨l,r,cap⟩ := hx x xh
      refine ⟨l,r,fun i lt e => ?_⟩
      have := cap i lt e
      omega) (fun t th => ⟨hi.trans_lt (ht t th).1,(ht t th).2⟩)
  let A := dip a n m k p xs
  let B := dip a n m k (p-1) xs
  have sub : A ∪ B ⊆ Ico k m \ xs := by
    intro x xx
    rcases mem_union.mp xx with l|r
    · exact (mem_filter.mp l).1
    exact (mem_filter.mp r).1
  have inner : A ∩ B ⊆ (range (m/43+1)).image (p * ·) := by
    intro x xx
    obtain ⟨l,r⟩ := mem_inter.mp xx
    have xm := (mem_Ico.mp (mem_sdiff.mp (mem_filter.mp l).1).1).2
    obtain ⟨j,eq⟩ := pair_dip h pr pk xs l r
    have := Nat.mul_le_mul_right j big
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le (by decide : 0 < 43)).mpr
        (by rw [mul_comm]; omega))),eq.symm⟩
  have le := (card_le_card inner).trans card_image_le
  rw [card_range] at le
  have inc : xs ⊆ Ico k m :=
    fun x xx => mem_Ico.mpr ⟨(hx x xx).1,(hx x xx).2.1⟩
  have size := card_le_card sub
  have := card_sdiff_add_card_eq_card inc
  rw [Nat.card_Ico] at this
  have := card_union_add_card_inter A B
  have a1 := pay p (by omega) le_rfl
  have a2 := pay (p-1) le_rfl (by omega)
  unfold A B at *
  omega
theorem local_rows {w r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (pr : p.Prime) (up : u ≤ p) (big : 43 ≤ p) (pk : p < k)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (ts : Finset ℕ) (sub : ∀ t ∈ ts, p < t ∧ t ∈ Active a n m)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ ts, r+w ≤ cnt (u*t) k m) :
    2*(ts.card*r) + q ≤ 2*(b+1)+(m-k)+m/43+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ w := by
    have part : c ⊆ debt a n v k := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,by omega,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge lt
    exact card_image_le.trans ((card_le_card part).trans loss)
  let xs := ((Ico k m).filter u.Coprime) \ bad
  have pay := twin h pr big pk km xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,cop⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    refine ⟨l,g,?_⟩
    intro i hi e
    by_contra! high
    have gt : u < a (i+1) := by
      by_contra! le
      exact no (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_range.mpr hi,by omega,by omega⟩,e⟩)
    obtain ⟨j,hj,edge⟩ := h.least i hi u hu gt (e.symm ▸ cop.symm)
    rw [e] at edge
    rcases edge with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact no (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),ex.symm ▸ l,ey⟩,ex⟩)
    have := ceiling_fresh h (hj.trans hi) ex (hu.trans uv) cp fr
    omega) sub
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t ht)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  have := Nat.mul_le_mul_left 2 bill
  omega
theorem reverse_cut {w d r q : ℕ} (bl : Blocked a n d v u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m) (md : m ≤ d*v)
    (pr : p.Prime) (up : u ≤ p) (big : 43 ≤ p) (pk : p < k)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ comesFrom a n (d*v) (p+1),
      r+w ≤ cnt (u*t) k m) :
    cnt (d*v) (p+1) (d*u)*r + q ≤ 2*(b+1)+(m-k)+m/43+1 := by
  obtain ⟨h,hd,hv,hu,_,cp,last,fr,full⟩ := bl
  have fresh : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  let ts := comesFrom a n (d*v) (p+1)
  have sub : ∀ t ∈ ts, p < t ∧ t ∈ Active a n m := by
    intro t ht
    obtain ⟨act,lo⟩ := mem_filter.mp (incoming_active le_rfl ht)
    exact ⟨lo,nested md act⟩
  have pay := local_rows h hu uv vk km cp.symm fresh pr up big pk
    size loss ts sub one many
  have need : cnt (d*v) (p+1) (d*u) ≤ 2*ts.card := by
    unfold cnt
    apply returns_bound h le_rfl last
    intro y hy
    obtain ⟨hy,co⟩ := mem_filter.mp hy
    obtain ⟨lo,lt⟩ := mem_Ico.mp hy
    rw [last] at full
    exact ⟨lo,full y (by omega) lt co⟩
  have := Nat.mul_le_mul_right r need
  rw [mul_assoc] at this
  omega
variable {c t y : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (first_high)
theorem local_returns (h : Trail a n) (_bc : b ≤ c)
    (pos : 0 < b) (tc : t < c) (ht : t ∈ Active a n c) :
    ((Ico b c).filter (t.Coprime ·)).card ≤
      2 * ((((Ico b c).filter (t.Coprime ·)) ∩ Active a n t).card +
        (exits a n c).card + 1) := by
  obtain ⟨i,hi,eq,le,out⟩ := first_high ht
  have pref : Trail a i := ⟨h.start,h.pos,
    fun j hj => h.cop j (hj.trans hi),
    fun j hj => h.fresh j (hj.trans hi),
    fun j hj => h.least j (hj.trans hi)⟩
  have sub : exits a i c ⊆ exits a n c := by
    intro z hz
    obtain ⟨act,lt⟩ := mem_filter.mp hz
    obtain ⟨j,hj,rfl,ge⟩ := mem_active.mp act
    exact mem_filter.mpr ⟨mem_active.mpr ⟨j,hj.trans hi,rfl,ge⟩,lt⟩
  have charge := debt_limit (v := c) pref le_rfl
  let xs := ((Ico b c).filter (t.Coprime ·)) ∩ Active a n t
  let ys := (debt a i c c).image a
  have cover : comesFrom a i t b ⊆ xs ∪ ys := by
    intro z hz
    obtain ⟨act,lo⟩ := mem_filter.mp (incoming_active hi.le hz)
    by_cases high : c ≤ z
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,he,_⟩ := mem_filter.mp hj
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨hj,high,by rwa [he],by rwa [he]⟩,rfl⟩)
    have cp : t.Coprime z := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,he,_⟩ := mem_filter.mp hj
      have hcop := h.cop j ((mem_range.mp hj).trans hi)
      rw [he] at hcop
      exact hcop.symm
    exact mem_union_left _ (mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,cp⟩,act⟩)
  have pay : (comesFrom a i t b).card ≤
      xs.card + (exits a n c).card + 1 := by
    have one := (card_image_le (f := a)).trans charge
    have two := card_le_card sub
    have three := (card_le_card cover).trans (card_union_le xs ys)
    unfold ys at three
    omega
  apply (returns_bound h hi.le eq _).trans (Nat.mul_le_mul_left _ pay)
  intro y hy
  obtain ⟨hy,cp⟩ := mem_filter.mp hy
  obtain ⟨lo,lt⟩ := mem_Ico.mp hy
  have used := h.least i hi y (by omega) (lt.trans_le le) (eq.symm ▸ cp)
  rw [eq] at used
  exact ⟨lo,used⟩
end RatioBridge
end BackPart
namespace RatioBridge
end RatioBridge
end FlipUnited
namespace CompositeUnited
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range)
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (discrepancy)
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set)
end RatioSieve
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active blocked_cost)
open RatioBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh prime_loss)
export _root_.UArriveSix.RatioBridge (exits)
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace Forward
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density density_range)
export _root_.FlipUnited.BackPart.InnerSieve (discrepancy)
export _root_.FlipUnited.RoofPart.InnerSieve (coprime_set)
end InnerSieve
namespace InnerSieve
open Finset
export _root_.FlipUnited.BackPart.InnerSieve (six)
export _root_.FlipUnited.RoofPart.InnerSieve (penalty)
end InnerSieve
namespace InnerSieve
open Finset
end InnerSieve
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (other Active mem_active)
variable {k t L : ℕ}
open InnerBalance
export _root_.UArriveSix.RatioBridge (exits)
end RatioBridge
namespace InnerBatch
open Finset
end InnerBatch
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n : ℕ}
open RatioPeriod
variable {d x y : ℕ}
export _root_.ULastSevenFields.Forward.RatioBridge (forward_four)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n d x y : ℕ}
open InnerSieve
end RatioBridge
end Forward
namespace RatioBridge
end RatioBridge
end CompositeUnited
namespace TinyComplete
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg zero_sum cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active)
export _root_.BandsTen.RatioBridge (stair total stair_pay)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (nested)
export _root_.UTopNine.RatioBridge (ceiling_fresh)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
export _root_.BandsTen.RatioBridge (cnt clean_band)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (chunks_eq sound)
end RatioBatch
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range discrepancy coprime_set)
end RatioSieve
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n k u v : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
set_option maxRecDepth 32768 in
theorem small_density : ∀ t : Fin 630, 0 < t.val →
    8/35 ≤ density t.val.primeFactors ∧ t.val.primeFactors.card ≤ 4 := by
  decide +kernel
set_option maxRecDepth 32768 in
theorem odd_density : ∀ y : Fin 100, 5 ≤ y.val → y.val.Prime →
    4/5 ≤ density y.val.primeFactors ∧ y.val.primeFactors.card ≤ 1 := by
  decide +kernel
theorem joint {t y : ℕ} (ht : 0 < t) (ts : t < 630)
    (hy : 0 < y) (ys : y < 100) (five : 5 ≤ y) (o : y.Prime) :
    density t.primeFactors * (4/5) ≤ density (t*y).primeFactors ∧
      (t*y).primeFactors.card ≤ 5 := by
  have lt := small_density ⟨t,ts⟩ ht
  have ly := odd_density ⟨y,ys⟩ five o
  rw [Nat.primeFactors_mul ht.ne' hy.ne']
  refine ⟨?_,(card_union_le _ _).trans (Nat.add_le_add lt.2 ly.2)⟩
  have prime {m p : ℕ} (hp : p ∈ m.primeFactors) :=
    (Nat.mem_primeFactors.mp hp).1
  have lo := (density_range (s := t.primeFactors) (fun _ h => prime h)).1
  apply (mul_le_mul_of_nonneg_left ly.1 lo).trans
  have hi := (density_range (s := t.primeFactors ∩ y.primeFactors)
    (fun _ h => prime (mem_inter.mp h).1)).2
  have nn := (density_range (s := t.primeFactors ∪ y.primeFactors) (by
    intro p hp
    rcases mem_union.mp hp with h | h <;> exact prime h)).1
  refine le_trans ?_ (mul_le_of_le_one_right nn hi)
  unfold density
  rw [prod_union_inter]
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (blocked_cost)
theorem five_product (lo : 5 ≤ u) (hi : u ≤ 42) :
    ∃ s : Finset ℕ, 4000000 < ∏ p ∈ s, p ∧
      ∀ p ∈ s, p.Prime ∧ u ≤ p ∧ p < 5*u := by
  by_cases a : u ≤ 7
  · refine ⟨{7,11,13,17,19,23},by decide,?_⟩
    intro p hp
    simp at hp
    rcases hp with h|h|h|h|h|h <;> subst p <;> exact ⟨by decide,by omega⟩
  by_cases b : u ≤ 19
  · refine ⟨{19,23,29,31,37},by decide,?_⟩
    intro p hp
    simp at hp
    rcases hp with h|h|h|h|h <;> subst p <;> exact ⟨by decide,by omega⟩
  refine ⟨{43,47,53,59},by decide,?_⟩
  intro p hp
  simp at hp
  rcases hp with h|h|h|h <;> subst p <;> exact ⟨by decide,by omega⟩
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v u d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace Tri
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {u v p r : ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {u v : ℕ}
variable {t L k : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom incoming_active)
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density)
end InnerSieve
namespace RatioBridge
open InnerSieve Finset
export _root_.TinyComplete.RatioBridge (small_density joint)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (blocked_cost)
end RatioBridge
namespace RatioPeriod
open Finset
export _root_.ULastSevenFields.Forward.RatioPeriod (count)
variable {x a b d y : ℕ}
export _root_.ULastSevenFields.Forward.RatioPeriod (split per)
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
export _root_.TinyComplete.RatioBridge (five_product)
end RatioBridge
end Tri
namespace Ten
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {u v p r : ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density density_range)
export _root_.FlipUnited.BackPart.InnerSieve (discrepancy)
export _root_.FlipUnited.RoofPart.InnerSieve (coprime_set)
end InnerSieve
namespace RatioBridge
open InnerSieve Finset
export _root_.TinyComplete.RatioBridge (small_density)
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v : ℕ}
end RatioBridge
end Ten
namespace MiniPart
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {u v p r : ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density)
export _root_.FlipUnited.BackPart.InnerSieve (discrepancy)
export _root_.FlipUnited.RoofPart.InnerSieve (coprime_set)
end InnerSieve
namespace RatioBridge
open InnerSieve Finset
export _root_.TinyComplete.RatioBridge (small_density joint)
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerSieve
variable {a : ℕ → ℕ} {n v u b t : ℕ}
def mini (u : ℕ) : Finset ℕ := if u = 6 then {7,9,11} else {9,11}
def penalty (t : ℕ) : ℚ := 2^t.primeFactors.card-1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem nine_test : ∀ z : Fin 630, 0 < z.val →
    1060*density z.val.primeFactors + penalty z.val + 60 <
    2*(1060*density (z.val*3).primeFactors - penalty (z.val*3)) := by
  decide +kernel
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.BandsTen.RatioBridge (cnt clean_band)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d : ℕ}
end RatioBridge
end MiniPart
namespace EndPart
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {u v p r : ℕ}
open InnerBalance
variable {u v : ℕ}
variable {t L k : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom incoming_active)
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u L : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (blocked_cost)
end RatioBridge
end EndPart
namespace RowPart
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active)
export _root_.UTopNine.RatioBridge (nested)
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (ceiling_fresh)
export _root_.BandsTen.RatioBridge (cnt clean_band)
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density density_range)
export _root_.FlipUnited.BackPart.InnerSieve (discrepancy)
export _root_.FlipUnited.RoofPart.InnerSieve (coprime_set)
end InnerSieve
namespace InnerSieve
open Finset
end InnerSieve
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
end RatioBridge
end RowPart
namespace RatioBridge
open Finset
end RatioBridge
namespace TwoPart
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (ceiling_fresh touches other)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active active_cost)
export _root_.BandsTen.RatioBridge (cnt clean_band)
end RatioBridge
namespace InnerBatch
open Finset
end InnerBatch
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace InnerSieve
open Finset
end InnerSieve
namespace InnerParity
open Finset
end InnerParity
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap degree_count)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
variable {k : ℕ}
variable {d : ℕ}
end RatioBridge
end TwoPart
namespace ThreePart
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {u v p r : ℕ}
open InnerBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh)
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
open InnerBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
export _root_.ULastSevenFields.Forward.RatioPeriod (prime_step)
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density density_range)
end InnerSieve
namespace RatioBridge
open Finset RatioPeriod InnerSieve
variable {a : ℕ → ℕ} {n b c t y q v d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v d : ℕ}
end RatioBridge
end ThreePart
namespace RatioBridge
variable {a : ℕ → ℕ} {n v d : ℕ}
end RatioBridge
end TinyComplete
namespace RatioBridge
end RatioBridge
namespace RatioBatch
open Finset
export _root_.UFinishFour.RatioBatch (sound)
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (odds blocks sieve odds_le sieve_split blocks_le)
def quotaDyad (v : ℕ) : Prop :=
  123 ≤ (Pool v (2*v)).card ∧ 80*v+43000 ≤ 1000*(Pool v (2*v)).card
def quotaTest (l h b k r : ℕ) : Prop :=
  let n := k*128
  let x := blocks b.factorial h 128 k + odds b.factorial (h+2*n) r
  2 ≤ h ∧ h+2*(n+r) ≤ 2*l ∧ h+2*(n+r) ≤ b^2 ∧
    123 ≤ x ∧ 80*h+43000 ≤ 1000*x
instance (l h b k r : ℕ) : Decidable (quotaTest l h b k r) := by
  unfold quotaTest
  dsimp only
  infer_instance
theorem quota_use {v l h b k r : ℕ} (ok : quotaTest l h b k r)
    (lo : l ≤ v) (hi : v ≤ h) : quotaDyad v := by
  obtain ⟨hh,stop,cap,num,lin⟩ := ok
  have sub : sieve b.factorial h (k*128+r) ⊆ Pool v (2*v) := by
    intro p hp
    obtain ⟨hp,cop⟩ := mem_filter.mp hp
    obtain ⟨lt,le⟩ := mem_Ioc.mp hp
    have pr := sound (by omega) (le.trans cap) cop
    have ne : p ≠ 2*v := by
      intro eq
      have dv : 2 ∣ p := eq.symm ▸ dvd_mul_right _ _
      have := (Nat.dvd_prime pr).mp dv
      omega
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,pr⟩
  have count := card_le_card sub
  rw [sieve_split] at count
  have := blocks_le b.factorial h 128 k
  have := odds_le b.factorial (h+2*(k*128)) r
  unfold quotaDyad
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy1 {v : ℕ} (lo : 1000 ≤ v) (hi : v ≤ 1050) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1000 1050 45 3 91) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy2 {v : ℕ} (lo : 1051 ≤ v) (hi : v ≤ 1108) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1051 1108 46 3 113) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy3 {v : ℕ} (lo : 1109 ≤ v) (hi : v ≤ 1174) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1109 1174 48 4 10) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy4 {v : ℕ} (lo : 1175 ≤ v) (hi : v ≤ 1258) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1175 1258 49 4 34) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy5 {v : ℕ} (lo : 1259 ≤ v) (hi : v ≤ 1350) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1259 1350 51 4 72) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy6 {v : ℕ} (lo : 1351 ≤ v) (hi : v ≤ 1470) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1351 1470 52 4 104) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy7 {v : ℕ} (lo : 1471 ≤ v) (hi : v ≤ 1606) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1471 1606 55 5 28) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy8 {v : ℕ} (lo : 1607 ≤ v) (hi : v ≤ 1746) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1607 1746 57 5 94) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy9 {v : ℕ} (lo : 1747 ≤ v) (hi : v ≤ 1912) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1747 1912 60 6 23) lo hi
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy10 {v : ℕ} (lo : 1913 ≤ v) (hi : v ≤ 2112) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 1913 2112 62 6 89) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy11 {v : ℕ} (lo : 2113 ≤ v) (hi : v ≤ 2346) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 2113 2346 66 7 44) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy12 {v : ℕ} (lo : 2347 ≤ v) (hi : v ≤ 2624) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 2347 2624 69 8 11) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy13 {v : ℕ} (lo : 2625 ≤ v) (hi : v ≤ 2912) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 2625 2912 73 9 17) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy14 {v : ℕ} (lo : 2913 ≤ v) (hi : v ≤ 3258) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 2913 3258 77 10 4) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy15 {v : ℕ} (lo : 3259 ≤ v) (hi : v ≤ 3636) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 3259 3636 81 11 33) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy16 {v : ℕ} (lo : 3637 ≤ v) (hi : v ≤ 4062) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 3637 4062 86 12 70) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy17 {v : ℕ} (lo : 4063 ≤ v) (hi : v ≤ 4546) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 4063 4546 91 13 126) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy18 {v : ℕ} (lo : 4547 ≤ v) (hi : v ≤ 5080) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 4547 5080 96 15 87) lo hi
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy19 {v : ℕ} (lo : 5081 ≤ v) (hi : v ≤ 5688) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 5081 5688 101 17 61) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy20 {v : ℕ} (lo : 5689 ≤ v) (hi : v ≤ 6328) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 5689 6328 107 19 93) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy21 {v : ℕ} (lo : 6329 ≤ v) (hi : v ≤ 7042) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 6329 7042 113 21 120) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy22 {v : ℕ} (lo : 7043 ≤ v) (hi : v ≤ 7840) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 7043 7840 119 24 51) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy23 {v : ℕ} (lo : 7841 ≤ v) (hi : v ≤ 8736) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 7841 8736 126 27 17) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy24 {v : ℕ} (lo : 8737 ≤ v) (hi : v ≤ 9662) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 8737 9662 133 30 66) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy25 {v : ℕ} (lo : 9663 ≤ v) (hi : v ≤ 10630) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 9663 10630 140 33 124) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy26 {v : ℕ} (lo : 10631 ≤ v) (hi : v ≤ 11724) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 10631 11724 146 37 33) lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem dy27 {v : ℕ} (lo : 11725 ≤ v) (hi : v ≤ 12900) :
    quotaDyad v := quota_use (by decide +kernel :
      quotaTest 11725 12900 154 41 27) lo hi
end RatioBridge
namespace RatioBridge
theorem dyads {v : ℕ} (lo : 1000 ≤ v) (hi : v ≤ 12500) : quotaDyad v := by
  by_cases h1 : v ≤ 1050
  · exact dy1 lo h1
  by_cases h2 : v ≤ 1108
  · exact dy2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 1174
  · exact dy3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 1258
  · exact dy4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 1350
  · exact dy5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 1470
  · exact dy6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 1606
  · exact dy7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 1746
  · exact dy8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 1912
  · exact dy9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 2112
  · exact dy10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 2346
  · exact dy11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 2624
  · exact dy12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 2912
  · exact dy13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 3258
  · exact dy14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 3636
  · exact dy15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 4062
  · exact dy16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 4546
  · exact dy17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 5080
  · exact dy18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 5688
  · exact dy19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 6328
  · exact dy20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 7042
  · exact dy21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 7840
  · exact dy22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 8736
  · exact dy23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 9662
  · exact dy24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 10630
  · exact dy25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 11724
  · exact dy26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 12900
  · exact dy27 (Nat.lt_of_not_ge h26) h27
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
theorem short_step {v l h b k r m : ℕ}
    (ok : forkTest m h b k r (14*h+2000) 1000)
    (lo : l ≤ v) (hi : v ≤ h) (hm : 2*m ≤ (116*l+99)/100) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  have sub : Pool v (2*m) ⊆ Pool v ((116*v+99)/100) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have := fork_use ok (le_refl m) hi
  have := card_le_card sub
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot1 {v : ℕ} (lo : 2500 ≤ v) (hi : v ≤ 2620) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1450 2620 54 1 12 (14*2620+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot2 {v : ℕ} (lo : 2621 ≤ v) (hi : v ≤ 2712) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1520 2712 56 1 36 (14*2712+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot3 {v : ℕ} (lo : 2713 ≤ v) (hi : v ≤ 2788) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1574 2788 57 1 52 (14*2788+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot4 {v : ℕ} (lo : 2789 ≤ v) (hi : v ≤ 2856) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1618 2856 57 1 62 (14*2856+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot5 {v : ℕ} (lo : 2857 ≤ v) (hi : v ≤ 2928) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1657 2928 58 1 65 (14*2928+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot6 {v : ℕ} (lo : 2929 ≤ v) (hi : v ≤ 3022) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1699 3022 59 1 60 (14*3022+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot7 {v : ℕ} (lo : 3023 ≤ v) (hi : v ≤ 3118) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1753 3118 60 1 66 (14*3118+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot8 {v : ℕ} (lo : 3119 ≤ v) (hi : v ≤ 3252) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1809 3252 61 1 55 (14*3252+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot9 {v : ℕ} (lo : 3253 ≤ v) (hi : v ≤ 3372) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1887 3372 62 1 73 (14*3372+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot10 {v : ℕ} (lo : 3373 ≤ v) (hi : v ≤ 3510) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 1956 3510 63 1 73 (14*3510+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot11 {v : ℕ} (lo : 3511 ≤ v) (hi : v ≤ 3630) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2036 3630 64 1 93 (14*3630+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot12 {v : ℕ} (lo : 3631 ≤ v) (hi : v ≤ 3738) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2106 3738 65 1 109 (14*3738+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot13 {v : ℕ} (lo : 3739 ≤ v) (hi : v ≤ 3862) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2169 3862 66 1 110 (14*3862+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot14 {v : ℕ} (lo : 3863 ≤ v) (hi : v ≤ 4000) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2241 4000 67 1 113 (14*4000+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot15 {v : ℕ} (lo : 4001 ≤ v) (hi : v ≤ 4126) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2321 4126 69 2 2 (14*4126+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot16 {v : ℕ} (lo : 4127 ≤ v) (hi : v ≤ 4242) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2394 4242 70 2 17 (14*4242+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot17 {v : ℕ} (lo : 4243 ≤ v) (hi : v ≤ 4356) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2461 4356 71 2 27 (14*4356+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot18 {v : ℕ} (lo : 4357 ≤ v) (hi : v ≤ 4506) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2527 4506 72 2 18 (14*4506+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot19 {v : ℕ} (lo : 4507 ≤ v) (hi : v ≤ 4642) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2614 4642 73 2 37 (14*4642+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot20 {v : ℕ} (lo : 4643 ≤ v) (hi : v ≤ 4758) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2693 4758 74 2 58 (14*4758+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot21 {v : ℕ} (lo : 4759 ≤ v) (hi : v ≤ 4930) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2760 4930 75 2 39 (14*4930+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot22 {v : ℕ} (lo : 4931 ≤ v) (hi : v ≤ 5086) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2860 5086 76 2 61 (14*5086+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot23 {v : ℕ} (lo : 5087 ≤ v) (hi : v ≤ 5280) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2950 5280 77 2 54 (14*5280+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot24 {v : ℕ} (lo : 5281 ≤ v) (hi : v ≤ 5442) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3063 5442 79 2 86 (14*5442+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot25 {v : ℕ} (lo : 5443 ≤ v) (hi : v ≤ 5640) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3157 5640 80 2 81 (14*5640+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot26 {v : ℕ} (lo : 5641 ≤ v) (hi : v ≤ 5800) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3272 5800 81 2 116 (14*5800+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot27 {v : ℕ} (lo : 5801 ≤ v) (hi : v ≤ 5980) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3365 5980 83 2 119 (14*5980+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot28 {v : ℕ} (lo : 5981 ≤ v) (hi : v ≤ 6150) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3469 6150 84 3 10 (14*6150+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot29 {v : ℕ} (lo : 6151 ≤ v) (hi : v ≤ 6328) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3568 6328 85 3 20 (14*6328+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot30 {v : ℕ} (lo : 6329 ≤ v) (hi : v ≤ 6500) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3671 6500 86 3 37 (14*6500+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot31 {v : ℕ} (lo : 6501 ≤ v) (hi : v ≤ 6678) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3771 6678 87 3 48 (14*6678+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot32 {v : ℕ} (lo : 6679 ≤ v) (hi : v ≤ 6868) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3874 6868 89 3 56 (14*6868+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot33 {v : ℕ} (lo : 6869 ≤ v) (hi : v ≤ 7042) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3984 7042 90 3 79 (14*7042+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot34 {v : ℕ} (lo : 7043 ≤ v) (hi : v ≤ 7214) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4085 7214 91 3 94 (14*7214+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot35 {v : ℕ} (lo : 7215 ≤ v) (hi : v ≤ 7432) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4185 7432 92 3 85 (14*7432+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot36 {v : ℕ} (lo : 7433 ≤ v) (hi : v ≤ 7588) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4311 7588 93 4 5 (14*7588+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot37 {v : ℕ} (lo : 7589 ≤ v) (hi : v ≤ 7784) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4402 7784 94 3 126 (14*7784+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot38 {v : ℕ} (lo : 7785 ≤ v) (hi : v ≤ 8008) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4515 8008 96 3 127 (14*8008+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot39 {v : ℕ} (lo : 8009 ≤ v) (hi : v ≤ 8232) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4645 8232 97 4 17 (14*8232+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot40 {v : ℕ} (lo : 8233 ≤ v) (hi : v ≤ 8512) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4775 8512 98 4 7 (14*8512+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot41 {v : ℕ} (lo : 8513 ≤ v) (hi : v ≤ 8778) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4938 8778 100 4 37 (14*8778+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot42 {v : ℕ} (lo : 8779 ≤ v) (hi : v ≤ 9040) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5092 9040 101 4 60 (14*9040+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot43 {v : ℕ} (lo : 9041 ≤ v) (hi : v ≤ 9292) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5244 9292 103 4 86 (14*9292+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot44 {v : ℕ} (lo : 9293 ≤ v) (hi : v ≤ 9500) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5390 9500 104 5 0 (14*9500+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot45 {v : ℕ} (lo : 9501 ≤ v) (hi : v ≤ 9718) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5511 9718 105 5 12 (14*9718+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot46 {v : ℕ} (lo : 9719 ≤ v) (hi : v ≤ 9922) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5637 9922 107 5 36 (14*9922+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot47 {v : ℕ} (lo : 9923 ≤ v) (hi : v ≤ 10140) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5755 10140 108 5 45 (14*10140+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot48 {v : ℕ} (lo : 10141 ≤ v) (hi : v ≤ 10300) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5882 10300 109 5 92 (14*10300+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot49 {v : ℕ} (lo : 10301 ≤ v) (hi : v ≤ 10498) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5975 10498 110 5 86 (14*10498+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot50 {v : ℕ} (lo : 10499 ≤ v) (hi : v ≤ 10710) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 6089 10710 111 5 94 (14*10710+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot51 {v : ℕ} (lo : 10711 ≤ v) (hi : v ≤ 10936) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 6212 10936 112 5 104 (14*10936+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot52 {v : ℕ} (lo : 10937 ≤ v) (hi : v ≤ 11196) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 6343 11196 113 5 105 (14*11196+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot53 {v : ℕ} (lo : 11197 ≤ v) (hi : v ≤ 11488) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 6494 11488 114 5 110 (14*11488+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot54 {v : ℕ} (lo : 11489 ≤ v) (hi : v ≤ 11806) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 6664 11806 116 5 121 (14*11806+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot55 {v : ℕ} (lo : 11807 ≤ v) (hi : v ≤ 12100) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 6848 12100 118 6 30 (14*12100+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot56 {v : ℕ} (lo : 12101 ≤ v) (hi : v ≤ 12408) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 7019 12408 119 6 47 (14*12408+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot57 {v : ℕ} (lo : 12409 ≤ v) (hi : v ≤ 12618) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 7197 12618 120 6 120 (14*12618+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slots {v : ℕ} (lo : 2500 ≤ v) (hi : v ≤ 12500) :
    14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card := by
  by_cases h1 : v ≤ 2620
  · exact slot1 lo h1
  by_cases h2 : v ≤ 2712
  · exact slot2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 2788
  · exact slot3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 2856
  · exact slot4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 2928
  · exact slot5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 3022
  · exact slot6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 3118
  · exact slot7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 3252
  · exact slot8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 3372
  · exact slot9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 3510
  · exact slot10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 3630
  · exact slot11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 3738
  · exact slot12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 3862
  · exact slot13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 4000
  · exact slot14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 4126
  · exact slot15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 4242
  · exact slot16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 4356
  · exact slot17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 4506
  · exact slot18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 4642
  · exact slot19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 4758
  · exact slot20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 4930
  · exact slot21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 5086
  · exact slot22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 5280
  · exact slot23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 5442
  · exact slot24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 5640
  · exact slot25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 5800
  · exact slot26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 5980
  · exact slot27 (Nat.lt_of_not_ge h26) h27
  by_cases h28 : v ≤ 6150
  · exact slot28 (Nat.lt_of_not_ge h27) h28
  by_cases h29 : v ≤ 6328
  · exact slot29 (Nat.lt_of_not_ge h28) h29
  by_cases h30 : v ≤ 6500
  · exact slot30 (Nat.lt_of_not_ge h29) h30
  by_cases h31 : v ≤ 6678
  · exact slot31 (Nat.lt_of_not_ge h30) h31
  by_cases h32 : v ≤ 6868
  · exact slot32 (Nat.lt_of_not_ge h31) h32
  by_cases h33 : v ≤ 7042
  · exact slot33 (Nat.lt_of_not_ge h32) h33
  by_cases h34 : v ≤ 7214
  · exact slot34 (Nat.lt_of_not_ge h33) h34
  by_cases h35 : v ≤ 7432
  · exact slot35 (Nat.lt_of_not_ge h34) h35
  by_cases h36 : v ≤ 7588
  · exact slot36 (Nat.lt_of_not_ge h35) h36
  by_cases h37 : v ≤ 7784
  · exact slot37 (Nat.lt_of_not_ge h36) h37
  by_cases h38 : v ≤ 8008
  · exact slot38 (Nat.lt_of_not_ge h37) h38
  by_cases h39 : v ≤ 8232
  · exact slot39 (Nat.lt_of_not_ge h38) h39
  by_cases h40 : v ≤ 8512
  · exact slot40 (Nat.lt_of_not_ge h39) h40
  by_cases h41 : v ≤ 8778
  · exact slot41 (Nat.lt_of_not_ge h40) h41
  by_cases h42 : v ≤ 9040
  · exact slot42 (Nat.lt_of_not_ge h41) h42
  by_cases h43 : v ≤ 9292
  · exact slot43 (Nat.lt_of_not_ge h42) h43
  by_cases h44 : v ≤ 9500
  · exact slot44 (Nat.lt_of_not_ge h43) h44
  by_cases h45 : v ≤ 9718
  · exact slot45 (Nat.lt_of_not_ge h44) h45
  by_cases h46 : v ≤ 9922
  · exact slot46 (Nat.lt_of_not_ge h45) h46
  by_cases h47 : v ≤ 10140
  · exact slot47 (Nat.lt_of_not_ge h46) h47
  by_cases h48 : v ≤ 10300
  · exact slot48 (Nat.lt_of_not_ge h47) h48
  by_cases h49 : v ≤ 10498
  · exact slot49 (Nat.lt_of_not_ge h48) h49
  by_cases h50 : v ≤ 10710
  · exact slot50 (Nat.lt_of_not_ge h49) h50
  by_cases h51 : v ≤ 10936
  · exact slot51 (Nat.lt_of_not_ge h50) h51
  by_cases h52 : v ≤ 11196
  · exact slot52 (Nat.lt_of_not_ge h51) h52
  by_cases h53 : v ≤ 11488
  · exact slot53 (Nat.lt_of_not_ge h52) h53
  by_cases h54 : v ≤ 11806
  · exact slot54 (Nat.lt_of_not_ge h53) h54
  by_cases h55 : v ≤ 12100
  · exact slot55 (Nat.lt_of_not_ge h54) h55
  by_cases h56 : v ≤ 12408
  · exact slot56 (Nat.lt_of_not_ge h55) h56
  by_cases h57 : v ≤ 12618
  · exact slot57 (Nat.lt_of_not_ge h56) h57
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def BridgeWindow (v : ℕ) : Prop :=
  ∃ p z : ℕ, p.Prime ∧ 172*v ≤ 100*p ∧
    100*p+24*v ≤ 100*(z+1) ∧ 5 ≤ (Pool z (2*v)).card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem window_ok {l h v p z k r : ℕ} (lo : l ≤ v) (hi : v ≤ h)
    (t : forkTest l z 160 k r 5 1)
    (ok : 2 ≤ p ∧ p ≤ 160^2 ∧ (160).factorial.gcd p = 1 ∧
      172*h ≤ 100*p ∧ 100*p+24*h ≤ 100*(z+1)) : BridgeWindow v := by
  obtain ⟨a,b,c,d,e⟩ := ok
  have := fork_use t lo le_rfl
  exact ⟨p,z,RatioBatch.sound a b c,by omega,by omega,by omega⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw1 {v : ℕ} (l : 3600 ≤ v) (h : v ≤ 3645) :
    BridgeWindow v := window_ok (p := 6271) l h
  (by decide +kernel : forkTest 3600 7150 160 0 25 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw2 {v : ℕ} (l : 3646 ≤ v) (h : v ≤ 3687) :
    BridgeWindow v := window_ok (p := 6343) l h
  (by decide +kernel : forkTest 3646 7236 160 0 28 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw3 {v : ℕ} (l : 3688 ≤ v) (h : v ≤ 3736) :
    BridgeWindow v := window_ok (p := 6427) l h
  (by decide +kernel : forkTest 3688 7330 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw4 {v : ℕ} (l : 3737 ≤ v) (h : v ≤ 3773) :
    BridgeWindow v := window_ok (p := 6491) l h
  (by decide +kernel : forkTest 3737 7416 160 0 29 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw5 {v : ℕ} (l : 3774 ≤ v) (h : v ≤ 3836) :
    BridgeWindow v := window_ok (p := 6599) l h
  (by decide +kernel : forkTest 3774 7522 160 0 13 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw6 {v : ℕ} (l : 3837 ≤ v) (h : v ≤ 3897) :
    BridgeWindow v := window_ok (p := 6703) l h
  (by decide +kernel : forkTest 3837 7638 160 0 18 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw7 {v : ℕ} (l : 3898 ≤ v) (h : v ≤ 3955) :
    BridgeWindow v := window_ok (p := 6803) l h
  (by decide +kernel : forkTest 3898 7752 160 0 22 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw8 {v : ℕ} (l : 3956 ≤ v) (h : v ≤ 4018) :
    BridgeWindow v := window_ok (p := 6911) l h
  (by decide +kernel : forkTest 3956 7876 160 0 18 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw9 {v : ℕ} (l : 4019 ≤ v) (h : v ≤ 4059) :
    BridgeWindow v := window_ok (p := 6983) l h
  (by decide +kernel : forkTest 4019 7962 160 0 38 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw10 {v : ℕ} (l : 4060 ≤ v) (h : v ≤ 4115) :
    BridgeWindow v := window_ok (p := 7079) l h
  (by decide +kernel : forkTest 4060 8088 160 0 16 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw11 {v : ℕ} (l : 4116 ≤ v) (h : v ≤ 4178) :
    BridgeWindow v := window_ok (p := 7187) l h
  (by decide +kernel : forkTest 4116 8190 160 0 21 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw12 {v : ℕ} (l : 4179 ≤ v) (h : v ≤ 4216) :
    BridgeWindow v := window_ok (p := 7253) l h
  (by decide +kernel : forkTest 4179 8296 160 0 31 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw13 {v : ℕ} (l : 4217 ≤ v) (h : v ≤ 4273) :
    BridgeWindow v := window_ok (p := 7351) l h
  (by decide +kernel : forkTest 4217 8388 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw14 {v : ℕ} (l : 4274 ≤ v) (h : v ≤ 4347) :
    BridgeWindow v := window_ok (p := 7477) l h
  (by decide +kernel : forkTest 4274 8520 160 0 14 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw15 {v : ℕ} (l : 4348 ≤ v) (h : v ≤ 4422) :
    BridgeWindow v := window_ok (p := 7607) l h
  (by decide +kernel : forkTest 4348 8668 160 0 14 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw16 {v : ℕ} (l : 4423 ≤ v) (h : v ≤ 4492) :
    BridgeWindow v := window_ok (p := 7727) l h
  (by decide +kernel : forkTest 4423 8818 160 0 14 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw17 {v : ℕ} (l : 4493 ≤ v) (h : v ≤ 4558) :
    BridgeWindow v := window_ok (p := 7841) l h
  (by decide +kernel : forkTest 4493 8940 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw18 {v : ℕ} (l : 4559 ≤ v) (h : v ≤ 4621) :
    BridgeWindow v := window_ok (p := 7949) l h
  (by decide +kernel : forkTest 4559 9058 160 0 30 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw19 {v : ℕ} (l : 4622 ≤ v) (h : v ≤ 4698) :
    BridgeWindow v := window_ok (p := 8081) l h
  (by decide +kernel : forkTest 4622 9208 160 0 18 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw20 {v : ℕ} (l : 4699 ≤ v) (h : v ≤ 4762) :
    BridgeWindow v := window_ok (p := 8191) l h
  (by decide +kernel : forkTest 4699 9348 160 0 25 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw21 {v : ℕ} (l : 4763 ≤ v) (h : v ≤ 4835) :
    BridgeWindow v := window_ok (p := 8317) l h
  (by decide +kernel : forkTest 4763 9478 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw22 {v : ℕ} (l : 4836 ≤ v) (h : v ≤ 4911) :
    BridgeWindow v := window_ok (p := 8447) l h
  (by decide +kernel : forkTest 4836 9628 160 0 22 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw23 {v : ℕ} (l : 4912 ≤ v) (h : v ≤ 4988) :
    BridgeWindow v := window_ok (p := 8581) l h
  (by decide +kernel : forkTest 4912 9786 160 0 19 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw24 {v : ℕ} (l : 4989 ≤ v) (h : v ≤ 5065) :
    BridgeWindow v := window_ok (p := 8713) l h
  (by decide +kernel : forkTest 4989 9930 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw25 {v : ℕ} (l : 5066 ≤ v) (h : v ≤ 5144) :
    BridgeWindow v := window_ok (p := 8849) l h
  (by decide +kernel : forkTest 5066 10090 160 0 21 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw26 {v : ℕ} (l : 5145 ≤ v) (h : v ≤ 5233) :
    BridgeWindow v := window_ok (p := 9001) l h
  (by decide +kernel : forkTest 5145 10258 160 0 16 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw27 {v : ℕ} (l : 5234 ≤ v) (h : v ≤ 5320) :
    BridgeWindow v := window_ok (p := 9151) l h
  (by decide +kernel : forkTest 5234 10432 160 0 18 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw28 {v : ℕ} (l : 5321 ≤ v) (h : v ≤ 5402) :
    BridgeWindow v := window_ok (p := 9293) l h
  (by decide +kernel : forkTest 5321 10606 160 0 18 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw29 {v : ℕ} (l : 5403 ≤ v) (h : v ≤ 5484) :
    BridgeWindow v := window_ok (p := 9433) l h
  (by decide +kernel : forkTest 5403 10752 160 0 27 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw30 {v : ℕ} (l : 5485 ≤ v) (h : v ≤ 5552) :
    BridgeWindow v := window_ok (p := 9551) l h
  (by decide +kernel : forkTest 5485 10908 160 0 31 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw31 {v : ℕ} (l : 5553 ≤ v) (h : v ≤ 5637) :
    BridgeWindow v := window_ok (p := 9697) l h
  (by decide +kernel : forkTest 5553 11068 160 0 19 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw32 {v : ℕ} (l : 5638 ≤ v) (h : v ≤ 5731) :
    BridgeWindow v := window_ok (p := 9859) l h
  (by decide +kernel : forkTest 5638 11242 160 0 17 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw33 {v : ℕ} (l : 5732 ≤ v) (h : v ≤ 5819) :
    BridgeWindow v := window_ok (p := 10009) l h
  (by decide +kernel : forkTest 5732 11410 160 0 27 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw34 {v : ℕ} (l : 5820 ≤ v) (h : v ≤ 5912) :
    BridgeWindow v := window_ok (p := 10169) l h
  (by decide +kernel : forkTest 5820 11592 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw35 {v : ℕ} (l : 5913 ≤ v) (h : v ≤ 6013) :
    BridgeWindow v := window_ok (p := 10343) l h
  (by decide +kernel : forkTest 5913 11788 160 0 19 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw36 {v : ℕ} (l : 6014 ≤ v) (h : v ≤ 6105) :
    BridgeWindow v := window_ok (p := 10501) l h
  (by decide +kernel : forkTest 6014 11970 160 0 29 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw37 {v : ℕ} (l : 6106 ≤ v) (h : v ≤ 6201) :
    BridgeWindow v := window_ok (p := 10667) l h
  (by decide +kernel : forkTest 6106 12160 160 0 26 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw38 {v : ℕ} (l : 6202 ≤ v) (h : v ≤ 6309) :
    BridgeWindow v := window_ok (p := 10853) l h
  (by decide +kernel : forkTest 6202 12372 160 0 16 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw39 {v : ℕ} (l : 6310 ≤ v) (h : v ≤ 6422) :
    BridgeWindow v := window_ok (p := 11047) l h
  (by decide +kernel : forkTest 6310 12588 160 0 16 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw40 {v : ℕ} (l : 6423 ≤ v) (h : v ≤ 6534) :
    BridgeWindow v := window_ok (p := 11239) l h
  (by decide +kernel : forkTest 6423 12808 160 0 19 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw41 {v : ℕ} (l : 6535 ≤ v) (h : v ≤ 6649) :
    BridgeWindow v := window_ok (p := 11437) l h
  (by decide +kernel : forkTest 6535 13032 160 0 19 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw42 {v : ℕ} (l : 6650 ≤ v) (h : v ≤ 6756) :
    BridgeWindow v := window_ok (p := 11621) l h
  (by decide +kernel : forkTest 6650 13248 160 0 26 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw43 {v : ℕ} (l : 6757 ≤ v) (h : v ≤ 6868) :
    BridgeWindow v := window_ok (p := 11813) l h
  (by decide +kernel : forkTest 6757 13468 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw44 {v : ℕ} (l : 6869 ≤ v) (h : v ≤ 6983) :
    BridgeWindow v := window_ok (p := 12011) l h
  (by decide +kernel : forkTest 6869 13708 160 0 15 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw45 {v : ℕ} (l : 6984 ≤ v) (h : v ≤ 7099) :
    BridgeWindow v := window_ok (p := 12211) l h
  (by decide +kernel : forkTest 6984 13920 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw46 {v : ℕ} (l : 7100 ≤ v) (h : v ≤ 7216) :
    BridgeWindow v := window_ok (p := 12413) l h
  (by decide +kernel : forkTest 7100 14152 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw47 {v : ℕ} (l : 7217 ≤ v) (h : v ≤ 7349) :
    BridgeWindow v := window_ok (p := 12641) l h
  (by decide +kernel : forkTest 7217 14406 160 0 14 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw48 {v : ℕ} (l : 7350 ≤ v) (h : v ≤ 7472) :
    BridgeWindow v := window_ok (p := 12853) l h
  (by decide +kernel : forkTest 7350 14652 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw49 {v : ℕ} (l : 7473 ≤ v) (h : v ≤ 7594) :
    BridgeWindow v := window_ok (p := 13063) l h
  (by decide +kernel : forkTest 7473 14890 160 0 28 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw50 {v : ℕ} (l : 7595 ≤ v) (h : v ≤ 7713) :
    BridgeWindow v := window_ok (p := 13267) l h
  (by decide +kernel : forkTest 7595 15138 160 0 26 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw51 {v : ℕ} (l : 7714 ≤ v) (h : v ≤ 7848) :
    BridgeWindow v := window_ok (p := 13499) l h
  (by decide +kernel : forkTest 7714 15382 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw52 {v : ℕ} (l : 7849 ≤ v) (h : v ≤ 7981) :
    BridgeWindow v := window_ok (p := 13729) l h
  (by decide +kernel : forkTest 7849 15660 160 0 19 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw53 {v : ℕ} (l : 7982 ≤ v) (h : v ≤ 8118) :
    BridgeWindow v := window_ok (p := 13963) l h
  (by decide +kernel : forkTest 7982 15912 160 0 26 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw54 {v : ℕ} (l : 8119 ≤ v) (h : v ≤ 8259) :
    BridgeWindow v := window_ok (p := 14207) l h
  (by decide +kernel : forkTest 8119 16192 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw55 {v : ℕ} (l : 8260 ≤ v) (h : v ≤ 8400) :
    BridgeWindow v := window_ok (p := 14449) l h
  (by decide +kernel : forkTest 8260 16476 160 0 22 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw56 {v : ℕ} (l : 8401 ≤ v) (h : v ≤ 8536) :
    BridgeWindow v := window_ok (p := 14683) l h
  (by decide +kernel : forkTest 8401 16740 160 0 31 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw57 {v : ℕ} (l : 8537 ≤ v) (h : v ≤ 8685) :
    BridgeWindow v := window_ok (p := 14939) l h
  (by decide +kernel : forkTest 8537 17028 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw58 {v : ℕ} (l : 8686 ≤ v) (h : v ≤ 8836) :
    BridgeWindow v := window_ok (p := 15199) l h
  (by decide +kernel : forkTest 8686 17326 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw59 {v : ℕ} (l : 8837 ≤ v) (h : v ≤ 8988) :
    BridgeWindow v := window_ok (p := 15461) l h
  (by decide +kernel : forkTest 8837 17622 160 0 26 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw60 {v : ℕ} (l : 8989 ≤ v) (h : v ≤ 9150) :
    BridgeWindow v := window_ok (p := 15739) l h
  (by decide +kernel : forkTest 8989 17938 160 0 20 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw61 {v : ℕ} (l : 9151 ≤ v) (h : v ≤ 9306) :
    BridgeWindow v := window_ok (p := 16007) l h
  (by decide +kernel : forkTest 9151 18256 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw62 {v : ℕ} (l : 9307 ≤ v) (h : v ≤ 9457) :
    BridgeWindow v := window_ok (p := 16267) l h
  (by decide +kernel : forkTest 9307 18540 160 0 37 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw63 {v : ℕ} (l : 9458 ≤ v) (h : v ≤ 9620) :
    BridgeWindow v := window_ok (p := 16547) l h
  (by decide +kernel : forkTest 9458 18858 160 0 29 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw64 {v : ℕ} (l : 9621 ≤ v) (h : v ≤ 9792) :
    BridgeWindow v := window_ok (p := 16843) l h
  (by decide +kernel : forkTest 9621 19210 160 0 16 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw65 {v : ℕ} (l : 9793 ≤ v) (h : v ≤ 9963) :
    BridgeWindow v := window_ok (p := 17137) l h
  (by decide +kernel : forkTest 9793 19552 160 0 17 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw66 {v : ℕ} (l : 9964 ≤ v) (h : v ≤ 10144) :
    BridgeWindow v := window_ok (p := 17449) l h
  (by decide +kernel : forkTest 9964 19888 160 0 20 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw67 {v : ℕ} (l : 10145 ≤ v) (h : v ≤ 10319) :
    BridgeWindow v := window_ok (p := 17749) l h
  (by decide +kernel : forkTest 10145 20232 160 0 29 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw68 {v : ℕ} (l : 10320 ≤ v) (h : v ≤ 10500) :
    BridgeWindow v := window_ok (p := 18061) l h
  (by decide +kernel : forkTest 10320 20592 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw69 {v : ℕ} (l : 10501 ≤ v) (h : v ≤ 10685) :
    BridgeWindow v := window_ok (p := 18379) l h
  (by decide +kernel : forkTest 10501 20958 160 0 22 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw70 {v : ℕ} (l : 10686 ≤ v) (h : v ≤ 10872) :
    BridgeWindow v := window_ok (p := 18701) l h
  (by decide +kernel : forkTest 10686 21316 160 0 28 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw71 {v : ℕ} (l : 10873 ≤ v) (h : v ≤ 11068) :
    BridgeWindow v := window_ok (p := 19037) l h
  (by decide +kernel : forkTest 10873 21700 160 0 23 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw72 {v : ℕ} (l : 11069 ≤ v) (h : v ≤ 11273) :
    BridgeWindow v := window_ok (p := 19391) l h
  (by decide +kernel : forkTest 11069 22108 160 0 15 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw73 {v : ℕ} (l : 11274 ≤ v) (h : v ≤ 11476) :
    BridgeWindow v := window_ok (p := 19739) l h
  (by decide +kernel : forkTest 11274 22500 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw74 {v : ℕ} (l : 11477 ≤ v) (h : v ≤ 11679) :
    BridgeWindow v := window_ok (p := 20089) l h
  (by decide +kernel : forkTest 11477 22900 160 0 27 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw75 {v : ℕ} (l : 11680 ≤ v) (h : v ≤ 11885) :
    BridgeWindow v := window_ok (p := 20443) l h
  (by decide +kernel : forkTest 11680 23320 160 0 20 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw76 {v : ℕ} (l : 11886 ≤ v) (h : v ≤ 12098) :
    BridgeWindow v := window_ok (p := 20809) l h
  (by decide +kernel : forkTest 11886 23742 160 0 15 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw77 {v : ℕ} (l : 12099 ≤ v) (h : v ≤ 12321) :
    BridgeWindow v := window_ok (p := 21193) l h
  (by decide +kernel : forkTest 12099 24150 160 0 24 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw78 {v : ℕ} (l : 12322 ≤ v) (h : v ≤ 12500) :
    BridgeWindow v := window_ok (p := 21559) l h
  (by decide +kernel : forkTest 12322 24570 160 0 37 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem windows {v : ℕ} (lo : 3600 ≤ v) (hi : v ≤ 12500) :
    BridgeWindow v := by
  by_cases h1 : v ≤ 3645
  · exact cw1 lo h1
  by_cases h2 : v ≤ 3687
  · exact cw2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 3736
  · exact cw3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 3773
  · exact cw4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 3836
  · exact cw5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 3897
  · exact cw6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 3955
  · exact cw7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 4018
  · exact cw8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 4059
  · exact cw9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 4115
  · exact cw10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 4178
  · exact cw11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 4216
  · exact cw12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 4273
  · exact cw13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 4347
  · exact cw14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 4422
  · exact cw15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 4492
  · exact cw16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 4558
  · exact cw17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 4621
  · exact cw18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 4698
  · exact cw19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 4762
  · exact cw20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 4835
  · exact cw21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 4911
  · exact cw22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 4988
  · exact cw23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 5065
  · exact cw24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 5144
  · exact cw25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 5233
  · exact cw26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 5320
  · exact cw27 (Nat.lt_of_not_ge h26) h27
  by_cases h28 : v ≤ 5402
  · exact cw28 (Nat.lt_of_not_ge h27) h28
  by_cases h29 : v ≤ 5484
  · exact cw29 (Nat.lt_of_not_ge h28) h29
  by_cases h30 : v ≤ 5552
  · exact cw30 (Nat.lt_of_not_ge h29) h30
  by_cases h31 : v ≤ 5637
  · exact cw31 (Nat.lt_of_not_ge h30) h31
  by_cases h32 : v ≤ 5731
  · exact cw32 (Nat.lt_of_not_ge h31) h32
  by_cases h33 : v ≤ 5819
  · exact cw33 (Nat.lt_of_not_ge h32) h33
  by_cases h34 : v ≤ 5912
  · exact cw34 (Nat.lt_of_not_ge h33) h34
  by_cases h35 : v ≤ 6013
  · exact cw35 (Nat.lt_of_not_ge h34) h35
  by_cases h36 : v ≤ 6105
  · exact cw36 (Nat.lt_of_not_ge h35) h36
  by_cases h37 : v ≤ 6201
  · exact cw37 (Nat.lt_of_not_ge h36) h37
  by_cases h38 : v ≤ 6309
  · exact cw38 (Nat.lt_of_not_ge h37) h38
  by_cases h39 : v ≤ 6422
  · exact cw39 (Nat.lt_of_not_ge h38) h39
  by_cases h40 : v ≤ 6534
  · exact cw40 (Nat.lt_of_not_ge h39) h40
  by_cases h41 : v ≤ 6649
  · exact cw41 (Nat.lt_of_not_ge h40) h41
  by_cases h42 : v ≤ 6756
  · exact cw42 (Nat.lt_of_not_ge h41) h42
  by_cases h43 : v ≤ 6868
  · exact cw43 (Nat.lt_of_not_ge h42) h43
  by_cases h44 : v ≤ 6983
  · exact cw44 (Nat.lt_of_not_ge h43) h44
  by_cases h45 : v ≤ 7099
  · exact cw45 (Nat.lt_of_not_ge h44) h45
  by_cases h46 : v ≤ 7216
  · exact cw46 (Nat.lt_of_not_ge h45) h46
  by_cases h47 : v ≤ 7349
  · exact cw47 (Nat.lt_of_not_ge h46) h47
  by_cases h48 : v ≤ 7472
  · exact cw48 (Nat.lt_of_not_ge h47) h48
  by_cases h49 : v ≤ 7594
  · exact cw49 (Nat.lt_of_not_ge h48) h49
  by_cases h50 : v ≤ 7713
  · exact cw50 (Nat.lt_of_not_ge h49) h50
  by_cases h51 : v ≤ 7848
  · exact cw51 (Nat.lt_of_not_ge h50) h51
  by_cases h52 : v ≤ 7981
  · exact cw52 (Nat.lt_of_not_ge h51) h52
  by_cases h53 : v ≤ 8118
  · exact cw53 (Nat.lt_of_not_ge h52) h53
  by_cases h54 : v ≤ 8259
  · exact cw54 (Nat.lt_of_not_ge h53) h54
  by_cases h55 : v ≤ 8400
  · exact cw55 (Nat.lt_of_not_ge h54) h55
  by_cases h56 : v ≤ 8536
  · exact cw56 (Nat.lt_of_not_ge h55) h56
  by_cases h57 : v ≤ 8685
  · exact cw57 (Nat.lt_of_not_ge h56) h57
  by_cases h58 : v ≤ 8836
  · exact cw58 (Nat.lt_of_not_ge h57) h58
  by_cases h59 : v ≤ 8988
  · exact cw59 (Nat.lt_of_not_ge h58) h59
  by_cases h60 : v ≤ 9150
  · exact cw60 (Nat.lt_of_not_ge h59) h60
  by_cases h61 : v ≤ 9306
  · exact cw61 (Nat.lt_of_not_ge h60) h61
  by_cases h62 : v ≤ 9457
  · exact cw62 (Nat.lt_of_not_ge h61) h62
  by_cases h63 : v ≤ 9620
  · exact cw63 (Nat.lt_of_not_ge h62) h63
  by_cases h64 : v ≤ 9792
  · exact cw64 (Nat.lt_of_not_ge h63) h64
  by_cases h65 : v ≤ 9963
  · exact cw65 (Nat.lt_of_not_ge h64) h65
  by_cases h66 : v ≤ 10144
  · exact cw66 (Nat.lt_of_not_ge h65) h66
  by_cases h67 : v ≤ 10319
  · exact cw67 (Nat.lt_of_not_ge h66) h67
  by_cases h68 : v ≤ 10500
  · exact cw68 (Nat.lt_of_not_ge h67) h68
  by_cases h69 : v ≤ 10685
  · exact cw69 (Nat.lt_of_not_ge h68) h69
  by_cases h70 : v ≤ 10872
  · exact cw70 (Nat.lt_of_not_ge h69) h70
  by_cases h71 : v ≤ 11068
  · exact cw71 (Nat.lt_of_not_ge h70) h71
  by_cases h72 : v ≤ 11273
  · exact cw72 (Nat.lt_of_not_ge h71) h72
  by_cases h73 : v ≤ 11476
  · exact cw73 (Nat.lt_of_not_ge h72) h73
  by_cases h74 : v ≤ 11679
  · exact cw74 (Nat.lt_of_not_ge h73) h74
  by_cases h75 : v ≤ 11885
  · exact cw75 (Nat.lt_of_not_ge h74) h75
  by_cases h76 : v ≤ 12098
  · exact cw76 (Nat.lt_of_not_ge h75) h76
  by_cases h77 : v ≤ 12321
  · exact cw77 (Nat.lt_of_not_ge h76) h77
  by_cases h78 : v ≤ 12500
  · exact cw78 (Nat.lt_of_not_ge h77) h78
  omega
namespace Early
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw1 {v : ℕ} (l : 3352 ≤ v) (h : v ≤ 3407) :
    BridgeWindow v := window_ok (p := 5861) l h
  (by decide +kernel : forkTest 3352 6678 160 0 13 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw2 {v : ℕ} (l : 3408 ≤ v) (h : v ≤ 3452) :
    BridgeWindow v := window_ok (p := 5939) l h
  (by decide +kernel : forkTest 3408 6778 160 0 19 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw3 {v : ℕ} (l : 3453 ≤ v) (h : v ≤ 3494) :
    BridgeWindow v := window_ok (p := 6011) l h
  (by decide +kernel : forkTest 3453 6862 160 0 22 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw4 {v : ℕ} (l : 3495 ≤ v) (h : v ≤ 3547) :
    BridgeWindow v := window_ok (p := 6101) l h
  (by decide +kernel : forkTest 3495 6960 160 0 15 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw5 {v : ℕ} (l : 3548 ≤ v) (h : v ≤ 3588) :
    BridgeWindow v := window_ok (p := 6173) l h
  (by decide +kernel : forkTest 3548 7038 160 0 29 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cw6 {v : ℕ} (l : 3589 ≤ v) (h : v ≤ 3600) :
    BridgeWindow v := window_ok (p := 6247) l h
  (by decide +kernel : forkTest 3589 7126 160 0 26 5 1)
  (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem windows {v : ℕ} (lo : 3352 ≤ v) (hi : v ≤ 3600) :
    BridgeWindow v := by
  by_cases h1 : v ≤ 3407
  · exact cw1 lo h1
  by_cases h2 : v ≤ 3452
  · exact cw2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 3494
  · exact cw3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 3547
  · exact cw4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 3588
  · exact cw5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 3600
  · exact cw6 (Nat.lt_of_not_ge h5) h6
  omega
end Early
namespace Image
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def quotaC (u : ℕ) := 4*u+667 < 161*((Pool u (2*u)).card-39)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem qc {u l h k r t : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest l h 40 k r t 1)
    (pay : 4*h+667 < 161*(t-39)) : quotaC u := by
  have := fork_use ok lo hi
  unfold quotaC
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem quota_all {u : ℕ} (lo : 325 ≤ u) (hi : u ≤ 399) : quotaC u := by
  by_cases h1 : u ≤ 330
  · exact qc lo h1
      (by decide +kernel : forkTest 325 330 40 1 32 52 1)
      (by decide)
  by_cases h2 : u ≤ 348
  · exact qc (Nat.lt_of_not_ge h1) h2
      (by decide +kernel : forkTest 331 348 40 1 29 52 1)
      (by decide)
  by_cases h3 : u ≤ 366
  · exact qc (Nat.lt_of_not_ge h2) h3
      (by decide +kernel : forkTest 349 366 40 1 38 53 1)
      (by decide)
  by_cases h4 : u ≤ 396
  · exact qc (Nat.lt_of_not_ge h3) h4
      (by decide +kernel : forkTest 367 396 40 1 41 53 1)
      (by decide)
  by_cases h5 : u ≤ 400
  · exact qc (Nat.lt_of_not_ge h4) h5
      (by decide +kernel : forkTest 397 400 40 1 69 60 1)
      (by decide)
  omega
end Image
namespace Composite
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def quotaC (u : ℕ) := 4*u+667 < 145*((Pool u (2*u)).card-44)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem qc {u l h k r t : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest l h 40 k r t 1)
    (pay : 4*h+667 < 145*(t-44)) : quotaC u := by
  have := fork_use ok lo hi
  unfold quotaC
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem quota_all {u : ℕ} (lo : 400 ≤ u) (hi : u ≤ 700) : quotaC u := by
  by_cases h1 : u ≤ 408
  · exact qc lo h1
      (by decide +kernel : forkTest 400 408 40 1 68 60 1)
      (by decide)
  by_cases h2 : u ≤ 418
  · exact qc (Nat.lt_of_not_ge h1) h2
      (by decide +kernel : forkTest 409 418 40 1 72 61 1)
      (by decide)
  by_cases h3 : u ≤ 438
  · exact qc (Nat.lt_of_not_ge h2) h3
      (by decide +kernel : forkTest 419 438 40 1 72 61 1)
      (by decide)
  by_cases h4 : u ≤ 462
  · exact qc (Nat.lt_of_not_ge h3) h4
      (by decide +kernel : forkTest 439 462 40 1 80 62 1)
      (by decide)
  by_cases h5 : u ≤ 498
  · exact qc (Nat.lt_of_not_ge h4) h5
      (by decide +kernel : forkTest 463 498 40 1 86 63 1)
      (by decide)
  by_cases h6 : u ≤ 568
  · exact qc (Nat.lt_of_not_ge h5) h6
      (by decide +kernel : forkTest 499 568 40 1 87 65 1)
      (by decide)
  by_cases h7 : u ≤ 672
  · exact qc (Nat.lt_of_not_ge h6) h7
      (by decide +kernel : forkTest 569 672 40 1 105 68 1)
      (by decide)
  by_cases h8 : u ≤ 700
  · exact qc (Nat.lt_of_not_ge h7) h8
      (by decide +kernel : forkTest 673 700 40 2 67 92 1)
      (by decide)
  omega
end Composite
namespace Upper
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def quotaC (u : ℕ) := 4*u+667 < 132*((Pool u (2*u)).card-55)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem qc {u l h k r t : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest l h 46 k r t 1)
    (pay : 4*h+667 < 132*(t-55)) : quotaC u := by
  have := fork_use ok lo hi
  unfold quotaC
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem quota_all {u : ℕ} (lo : 701 ≤ u) (hi : u ≤ 999) : quotaC u := by
  by_cases h1 : u ≤ 790
  · exact qc lo h1
      (by decide +kernel : forkTest 701 790 46 2 50 84 1)
      (by decide)
  by_cases h2 : u ≤ 946
  · exact qc (Nat.lt_of_not_ge h1) h2
      (by decide +kernel : forkTest 791 946 46 2 62 89 1)
      (by decide)
  by_cases h3 : u ≤ 1000
  · exact qc (Nat.lt_of_not_ge h2) h3
      (by decide +kernel : forkTest 947 1000 46 3 63 122 1)
      (by decide)
  omega
end Upper
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem middle_counts {u v : ℕ}
    (lo : 325 ≤ u) (hi : u ≤ 999) (lv : 3352 ≤ v) (hv : v ≤ 12500) :
    BridgeWindow v ∧ 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card ∧
    80*v+43000 ≤ 1000*(Pool v (2*v)).card ∧
    (u ≤ 399 → Image.quotaC u) ∧
    (400 ≤ u → u ≤ 700 → Composite.quotaC u) ∧
    (701 ≤ u → Upper.quotaC u) := by
  refine ⟨?_,slots (by omega) hv,(dyads (by omega) hv).2,
    Image.quota_all lo,fun h => Composite.quota_all h,
    fun h => Upper.quota_all h hi⟩
  rcases le_total v 3600 with h|h
  · exact Early.windows lv h
  exact windows h hv
end RatioBridge
namespace RatioBridge
theorem reversed {x y u v : ℕ} (h : Same x y u v) : Same x y v u :=
  h.symm
theorem later {a : ℕ → ℕ} {n i j : ℕ} (h : Trail a n)
    (hi : i < j) (hj : j < n) (x y : ℕ)
    (he : x = a i) (hy : Same (a j) (a (j+1)) x y) :
    a (i+1) < y := by
  subst x
  have hp : 0 < y ∧ (a i).Coprime y := by
    rcases hy with ⟨e,f⟩ | ⟨e,f⟩
    · rw [← f,← e]
      exact ⟨h.pos _, h.cop j hj⟩
    · rw [← e,← f]
      exact ⟨h.pos _, (h.cop j hj).symm⟩
  have hn : ¬ Spent a j (a i) y := by
    intro hs
    apply h.fresh j hj
    rcases hy with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]
      exact hs
    · rw [e,f]
      obtain ⟨k,hk,hu⟩ := hs
      exact ⟨k,hk,reversed hu⟩
  rcases lt_trichotomy (a (i+1)) y with hlt | he | hgt
  · exact hlt
  · exact (hn ⟨i,hi,Or.inl ⟨rfl,he⟩⟩).elim
  · obtain ⟨k,hk,e⟩ := h.least i (hi.trans hj) y hp.1 hgt hp.2
    exact (hn ⟨k,hk.trans hi,e⟩).elim
theorem exhausted {a : ℕ → ℕ} {n : ℕ} (h : Trail a n)
    (low : ℕ → ℕ → Bool)
    (sym : ∀ x y, low x y = low y x)
    (init : ∀ x y z, y < z → low x z = true → low x y = true) :
    ∀ i < n, low (a i) (a (i+1)) = false → ∀ j < n, i < j →
      low (a j) (a (j+1)) = true → a i ≠ a j ∧ a i ≠ a (j+1) := by
  intro i _ hf j hj hij ht
  constructor
  · intro e
    have hlt := later h hij hj _ (a (j+1)) rfl (Or.inl ⟨e.symm,rfl⟩)
    rw [← e] at ht
    rw [init _ _ _ hlt ht] at hf
    contradiction
  · intro e
    have hlt := later h hij hj _ (a j) rfl (Or.inr ⟨rfl,e.symm⟩)
    rw [sym, ← e] at ht
    rw [init _ _ _ hlt ht] at hf
    contradiction
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming Cut)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg deficit zero_sum all_early cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
export _root_.UTopNine.RatioBridge (corner)
theorem ceiling_fresh (h : Trail a n) {u x i : ℕ} (hi : i < n)
    (he : a i = x) (hu : 0 < u) (hc : x.Coprime u)
    (hf : ¬ Spent a n x u) : a (i+1) < u := by
  subst x
  rcases lt_trichotomy (a (i+1)) u with hl | e | hg
  · exact hl
  · exact (hf ⟨i,hi,Or.inl ⟨rfl,e⟩⟩).elim
  obtain ⟨j,hj,hp⟩ := h.least i hi u hu hg hc
  exact (hf ⟨j,hj.trans hi,hp⟩).elim
export _root_.BandsTen.RatioBridge (Paid receipts)
theorem receipt_count (h : Trail a n) :
    (receipts a n m u).card ≤ m := by
  classical
  let l := fun i => corner m u (a i) (a (i+1))
  have ex := exhausted h (corner m u)
    (by intros; unfold corner; congr 1; apply propext; tauto) (by
      intro x y z hy hz
      simp [corner] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have hl : ∀ i < n, l i = true →
      a i ∈ range m ∧ a (i+1) ∈ range m := by
    simp only [l,corner,decide_eq_true_eq,mem_range]
    exact fun _ _ e => ⟨e.1,e.2.1⟩
  have total := all_early (range m) stop hl (fun x _ => (hstop x).1)
  rw [card_range] at total
  let c := (range n).filter (Paid a n m u)
  have before (i : ℕ) (hi : i ∈ c) :
      a (i+1) ∈ range m ∧ i < stop (a (i+1)) := by
    obtain ⟨_,hin,_,proof⟩ := mem_filter.mp hi
    rcases proof with ⟨j,hj,hij,e,lo⟩|⟨lt,quiet⟩
    · refine ⟨e ▸ (hl j hj lo).2,?_⟩
      by_contra! ge
      exact ((hstop _).1.after j (ge.trans hij.le) hj lo).2 e.symm
    refine ⟨mem_range.mpr lt,?_⟩
    by_contra! ge
    obtain ⟨eq,bad⟩ := (hstop _).2 (ge.trans_lt hin)
    have good := quiet _ (ge.trans_lt hin) eq.symm
    exact Bool.false_ne_true (bad.symm.trans good)
  have bound (x : ℕ) (_hx : x ∈ range m) :
      (∑ i ∈ c, atV x (a (i+1))) ≤
        ∑ i ∈ range (stop x), incoming a l x i := by
    let d := c.filter fun i => x = a (i+1)
    have sub : d ⊆ range (stop x) := by
      intro i hi
      obtain ⟨hic,he⟩ := mem_filter.mp hi
      rw [he]
      exact mem_range.mpr (before i hic).2
    calc
      _ = ∑ i ∈ d, atV x (a (i+1)) := by
        symm
        apply sum_subset (filter_subset _ _)
        intro i hi hn
        have ne : x ≠ a (i+1) := fun e => hn (mem_filter.mpr ⟨hi,e⟩)
        simp [atV,ne]
      _ = ∑ i ∈ d, incoming a l x i := by
        apply sum_congr rfl
        intro i hi
        have e : l i = false :=
          (mem_filter.mp (mem_filter.mp hi).1).2.2.1
        simp [incoming,e]
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro i _ _
        unfold incoming atV
        split_ifs <;> norm_num
  have le := (sum_le_sum bound).trans total
  rw [sum_comm] at le
  have eq (i : ℕ) (hi : i ∈ c) :
      ∑ x ∈ range m, atV x (a (i+1)) = 1 := by
    simp [atV,(before i hi).1]
  rw [sum_congr rfl eq] at le
  simp at le
  exact card_image_le.trans (show c.card ≤ m by exact_mod_cast le)
theorem earlier_send (h : Trail a n) {i j : ℕ} (hij : i < j)
    (hj : j < n) (hlt : a (j+1) < a (i+1)) (high : a j < a i)
    (hc : (a i).Coprime (a (j+1))) :
    ∃ r < i, a r = a i ∧ a (r+1) = a (j+1) := by
  obtain ⟨r,hr,he⟩ := h.least i (hij.trans hj) _ (h.pos _) hlt hc
  rcases he with e | ⟨e,f⟩
  · exact ⟨r,hr,e⟩
  have lt := later h (hr.trans hij) hj _ (a j) e.symm
    (Or.inr ⟨rfl,rfl⟩)
  omega
theorem chronological (h : Trail a n) {i j : ℕ} (hij : i < j)
    (hj : j < n) (hlt : a (j+1) < a (i+1)) (high : a j < a i)
    (hc : (a i).Coprime (a (j+1))) (hm : a j < m)
    (hm' : a (j+1) < m) :
    (a i,a (j+1)) ∈ receipts a n (a j+1) (a j) ∪
      receipts a n m (a j) := by
  classical
  obtain ⟨r,hr,er,ef⟩ := earlier_send h hij hj hlt high hc
  have rn := (hr.trans hij).trans hj
  by_cases low : a (j+1) ≤ a j
  · apply mem_union_left
    refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr rn,
      rn,?_,Or.inl ⟨j,hj,hr.trans hij,ef.symm,?_⟩⟩,Prod.ext er ef⟩
    · simp [corner,er,show ¬ a i < a j+1 by omega]
    · simp [corner,show a (j+1) < a j+1 by omega]
  apply mem_union_right
  refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr rn,
    rn,?_,Or.inl ⟨j,hj,hr.trans hij,ef.symm,?_⟩⟩,Prod.ext er ef⟩
  · simp [corner,er,ef,high.not_ge,low]
  · simp [corner,hm,hm']
theorem prime_fan (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u) (last : a n ≠ v)
    (ps : Finset ℕ)
    (all : ∀ p ∈ ps, v < p ∧ p.Prime ∧ Spent a n p v) :
    ps.card*ps.card + 5*ps.card ≤ 2*(v+1) := by
  classical
  have visit (p : ℕ) (hp : p ∈ ps) :
      ∃ i, i+1 < n ∧ a i = p ∧ a (i+1) = v := by
    obtain ⟨lt,_,i,hi,e⟩ := all p hp
    rcases e with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨i,lt_of_le_of_ne hi (fun eq => last (eq ▸ r)),l,r⟩
    have := ceiling_fresh h hi l hu cp fr
    omega
  choose! f hf hx hy using visit
  let g := fun p => a (f p+1+1)
  have small (p : ℕ) (hp : p ∈ ps) : g p < u :=
    ceiling_fresh h (hf p hp) (hy p hp) hu cp fr
  have inj : Set.InjOn g ps := by
    intro p hp q hq same
    have early (x y : ℕ) (h1 : x ∈ ps) (h2 : y ∈ ps)
        (lt : f x < f y) (e : g x = g y) : False :=
      h.fresh _ (hf y h2) ⟨f x+1,by omega,
        Or.inl ⟨(hy x h1).trans (hy y h2).symm,e⟩⟩
    have eq := le_antisymm (le_of_not_gt (early q p hq hp · same.symm))
      (le_of_not_gt (early p q hp hq · same))
    exact (hx p hp).symm.trans ((congrArg a eq).trans (hx q hq))
  let R := receipts a n (v+1) v
  let B := ps ×ˢ ({u,v} : Finset ℕ)
  have base : B ⊆ R := by
    rintro ⟨p,y⟩ hpy
    obtain ⟨hp,hy'⟩ := mem_product.mp hpy
    obtain ⟨lt,pr,_⟩ := all p hp
    have hi : f p < n := by have := hf p hp; omega
    have hit (i : ℕ) (le : i < n) (e : a i = p)
        (z : a (i+1) = y) (yv : y ≤ v)
        (quiet : ∀ j < n, a j = y → a (j+1) < v) : (p,y) ∈ R := by
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr le,le,?_,
        Or.inr ⟨by omega,?_⟩⟩,Prod.ext e z⟩
      · simp [corner,e,show ¬ p < v+1 by omega]
      intro j hj eq
      have := quiet j hj (eq.trans z)
      simp [corner]
      omega
    simp at hy'
    rcases hy' with e|e <;> subst y
    · have pc := pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hu (uv.trans lt))
      obtain ⟨j,hj,e⟩ := h.least _ hi _ hu
        (by rw [hy p hp]; exact uv) (by rw [hx p hp]; exact pc)
      rw [hx p hp] at e
      have rev : ¬ Spent a n u v := by
        rintro ⟨k,hk,edge⟩
        exact fr ⟨k,hk,reversed edge⟩
      have quiet (k : ℕ) (hk : k < n) (eq : a k = u) :=
        ceiling_fresh h hk eq (hu.trans uv) cp.symm rev
      rcases e with ⟨l,r⟩|⟨l,r⟩
      · exact hit j (hj.trans hi) l r uv.le quiet
      have := quiet j (hj.trans hi) l
      omega
    exact hit _ hi (hx p hp) (hy p hp) le_rfl
      (fun j hj e => (ceiling_fresh h hj e hu cp fr).trans uv)
  let S := (ps ×ˢ ps).filter fun z => f z.1 ≤ f z.2
  have upper : S.card ≤ (R \ B).card := by
    apply card_le_card_of_injOn (fun z => (z.1,g z.2))
    · rintro ⟨p,q⟩ hz
      obtain ⟨hpair,le⟩ := mem_filter.mp hz
      obtain ⟨hp,hq⟩ := mem_product.mp hpair
      have low := small q hq
      obtain ⟨lt,pr,_⟩ := all p hp
      have pc := pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (h.pos (f q+1+1))
          (low.trans (uv.trans lt)))
      have recp := chronological (m := v+1) h (Nat.lt_succ_of_le le)
        (hf q hq) (by rw [hy p hp]; exact low.trans uv)
        (by rw [hy q hq,hx p hp]; exact lt)
        (by rw [hx p hp]; exact pc) (by rw [hy q hq]; omega)
        ((low.trans uv).trans (Nat.lt_succ_self _))
      rw [hy q hq,hx p hp,union_self] at recp
      apply mem_sdiff.mpr
      refine ⟨recp,?_⟩
      intro mem
      have bad : g q ∈ ({u,v} : Finset ℕ) := (mem_product.mp mem).2
      simp at bad
      omega
    intro x hx' y hy' eq
    exact Prod.ext (Prod.mk.inj eq).1 (inj
      (mem_product.mp (mem_filter.mp hx').1).2
      (mem_product.mp (mem_filter.mp hy').1).2 (Prod.mk.inj eq).2)
  let T := (ps ×ˢ ps).filter fun z => ¬ f z.1 ≤ f z.2
  have lower : T.card ≤ (S \ ps.diag).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨x,y⟩ hz
      obtain ⟨pair,no⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_product.mp pair
      refine mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨r,l⟩,(lt_of_not_ge no).le⟩,?_⟩
      simp only [Prod.swap_prod_mk,mem_diag]
      rintro ⟨_,e⟩
      exact no (by simp [e])
    exact Prod.swap_injective.injOn
  have sub : ps.diag ⊆ S := by
    rintro ⟨x,y⟩ hz
    obtain ⟨l,e⟩ := mem_diag.mp hz
    change x = y at e
    subst y
    exact mem_filter.mpr ⟨mem_product.mpr ⟨l,l⟩,le_rfl⟩
  rw [card_sdiff_of_subset sub,diag_card] at lower
  have num : S.card+T.card = ps.card*ps.card :=
    (card_filter_add_card_filter_not (s := ps ×ˢ ps)
      (fun z => f z.1 ≤ f z.2)).trans (card_product _ _)
  have eq := card_sdiff_add_card_eq_card base
  have count : B.card = ps.card*2 := by
    unfold B
    rw [card_product]
    simp [uv.ne]
  have := receipt_count (m := v+1) (u := v) h
  have := card_le_card sub
  rw [diag_card] at this
  unfold R at *
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n v m k u t L : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active)
theorem capped_cost (h : Trail a n) {u k : ℕ}
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, 0 < x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) ≤ u)
    (cut : ∀ x ∈ xs, u < m ∧ x < k ∧ (u < x ∨ m = u+1))
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n k) :
    (∑ x ∈ xs, (ts.filter (fun t => t.Coprime x)).card) ≤ m := by
  let l := fun i => corner m u (a i) (a (i+1))
  have ex := exhausted h (corner m u)
    (by intros; unfold corner; congr 1; apply propext; tauto) (by
      intro x y z hy hz
      simp [corner] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have hl : ∀ i < n, l i = true →
      a i ∈ range m ∧ a (i+1) ∈ range m := by
    simp only [l,corner,decide_eq_true_eq,mem_range]
    exact fun _ _ e => ⟨e.1,e.2.1⟩
  have total := all_early (range m) stop hl (fun x _ => (hstop x).1)
  rw [card_range] at total
  have sub : xs ⊆ range m := fun x hh => mem_range.mpr (hx x hh).2.1
  have bound (x : ℕ) (hh : x ∈ xs) :
      ((ts.filter fun t => t.Coprime x).card : ℤ) ≤
        ∑ i ∈ range (stop x), incoming a l x i := by
    obtain ⟨hp,hxm,cap⟩ := hx x hh
    obtain ⟨hum,hxk,side⟩ := cut x hh
    have eq : stop x = n := by
      apply le_antisymm (hstop x).1.bound
      by_contra! lt
      obtain ⟨he,hb⟩ := (hstop x).2 lt
      have := cap _ lt he.symm
      simp [l,corner,← he,hxm,show a (stop x+1) < m by omega,
        show a (stop x+1) ≤ u by omega] at hb
    rw [eq]
    let good := (range n).filter fun i => a (i+1) = x ∧ u < a i
    have cover : (ts.filter fun t => t.Coprime x) ⊆ good.image a := by
      intro t hh'
      obtain ⟨htt,hcop⟩ := mem_filter.mp hh'
      obtain ⟨hut,ha⟩ := ht t htt
      obtain ⟨i,hi,rfl,hm⟩ := mem_active.mp ha
      obtain ⟨j,hj,e⟩ := h.least i hi x hp (hxk.trans_le hm) hcop
      rcases e with ⟨e,f⟩ | ⟨e,f⟩
      · exact mem_image.mpr ⟨j,mem_filter.mpr
          ⟨mem_range.mpr (hj.trans hi),f,e.symm ▸ hut⟩,e⟩
      have := cap _ (hj.trans hi) e
      omega
    have count := (card_le_card cover).trans card_image_le
    calc
      _ ≤ (good.card : ℤ) := by exact_mod_cast count
      _ = ∑ i ∈ good, incoming a l x i := by
        symm
        trans ∑ _i ∈ good, (1 : ℤ)
        · apply sum_congr rfl
          intro i hi
          obtain ⟨_,he,hg⟩ := mem_filter.mp hi
          rcases side with hux | em
          · simp [incoming,l,corner,atV,he,hg.not_ge,hux.not_ge]
          · simp [incoming,l,corner,atV,he,show ¬ a i < m by omega]
        simp
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        unfold incoming atV
        split_ifs <;> norm_num
  have big := sum_le_sum_of_subset_of_nonneg
    (f := fun x => ∑ i ∈ range (stop x), incoming a l x i)
    sub (fun x _ _ => nonneg a l x (stop x))
  exact_mod_cast (sum_le_sum bound).trans (big.trans total)
theorem receiver_cost (h : Trail a n) {u k : ℕ} (hu : 0 < u)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, 0 < x ∧ x < m ∧ x.Coprime u ∧ ¬ Spent a n x u)
    (cut : ∀ x ∈ xs, u < m ∧ x < k ∧ (u < x ∨ m = u+1))
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n k) :
    (∑ x ∈ xs, (ts.filter (fun t => t.Coprime x)).card) ≤ m := by
  apply capped_cost h xs ts _ cut ht
  intro x hh
  obtain ⟨hp,hi,cop,hf⟩ := hx x hh
  exact ⟨hp,hi,fun _ lt he => (ceiling_fresh h lt he hu cop hf).le⟩
export _root_.UTopNine.RatioBridge (comesFrom NextBack back_exists back_unique incoming_active prime_loss)
theorem missing_square (h : Trail a n) (hv : 1 < v) (vm : v < m)
    (high : ∀ i ≤ n, a i < v^6)
    (full : ∀ w, 0 < w → w < m → (a n).Coprime w → Spent a n (a n) w)
    (last : m ≤ a n) (ps : Finset ℕ)
    (good : ∀ p ∈ ps, v < p ∧ p < m ∧ p.Prime ∧ ¬ Spent a n p v) :
    (ps.card-5)*(ps.card-5) ≤ m := by
  let out := (range n).filter fun i => a i = a n ∧ v+1 ≤ a (i+1)
  let inc := comesFrom a n (a n) (v+1)
  have sub : ps.filter (a n).Coprime ⊆ out.image (fun i => a (i+1)) := by
    intro p hp
    obtain ⟨hp,c⟩ := mem_filter.mp hp
    obtain ⟨l,r,pr,fr⟩ := good p hp
    obtain ⟨i,hi,e⟩ := full p pr.pos r c
    rcases e with ⟨x,y⟩|⟨x,y⟩
    · exact mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_range.mpr hi,x,by omega⟩,y⟩
    have cp := pr.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega : 0 < v) l)
    have := ceiling_fresh h hi x (by omega) cp fr
    omega
  have ret (i : ℕ) (hi : i ∈ out) :
      ∃ j < n, NextBack a (a n) i j :=
    back_exists rfl (mem_range.mp (mem_filter.mp hi).1)
  choose! f hf hb using ret
  have bound : out.card ≤ inc.card := by
    apply card_le_card_of_injOn (fun i => a (f i))
    · intro i hi
      obtain ⟨ht,hl⟩ := (mem_filter.mp hi).2
      obtain ⟨hle,he,_⟩ := hb i hi
      refine mem_image.mpr ⟨f i,mem_filter.mpr
        ⟨mem_range.mpr (hf i hi),he,?_⟩,rfl⟩
      rcases hle.eq_or_lt with e | lt
      · rw [← e,ht,← he,← e]
        exact hl
      exact hl.trans (later h lt (hf i hi)
        (a n) (a (f i)) ht.symm (Or.inr ⟨rfl,he⟩)).le
    · intro i hi j hj eq
      have same {x y : ℕ} (hx : x ∈ out) (hy : y ∈ out)
          (lt : f x < f y) (e : a (f x) = a (f y)) : False := by
        exact h.fresh _ (hf y hy)
          ⟨f x,lt,Or.inl ⟨e,(hb x hx).2.1.trans (hb y hy).2.1.symm⟩⟩
      have e := le_antisymm (le_of_not_gt (same hj hi · eq.symm))
        (le_of_not_gt (same hi hj · eq))
      exact back_unique (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
        (hb i hi) (e.symm ▸ hb j hj)
  have each (i : ℕ) (hi : i ≤ n) :
      ps.card-5 ≤ (ps.filter (a i).Coprime).card := by
    have := prime_loss (s := ps) (l := 5) hv (h.pos i) (high i hi)
      (fun p hp => ⟨(good p hp).1.le,(good p hp).2.2.1⟩)
    have := card_filter_add_card_filter_not (s := ps) (a i).Coprime
    omega
  have size := (each n le_rfl).trans ((card_le_card sub).trans
    (card_image_le.trans bound))
  have pay := receiver_cost (m := m) (k := a n) h
    (by omega : 0 < v) ps inc (by
      intro p hp
      obtain ⟨l,r,pr,fr⟩ := good p hp
      exact ⟨pr.pos,r,pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) l),fr⟩)
    (fun p hp => ⟨vm,(good p hp).2.1.trans_le last,.inl (good p hp).1⟩)
    (fun _ ht => (mem_filter.mp (incoming_active le_rfl ht)).symm)
  have le : ∑ _ ∈ inc, (ps.card-5) ≤
      ∑ x ∈ inc, (ps.filter x.Coprime).card := by
    apply sum_le_sum
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact each i (mem_range.mp (mem_filter.mp hi).1).le
  rw [sum_const,smul_eq_mul] at le
  simp only [card_filter] at le pay
  rw [sum_comm] at pay
  exact (Nat.mul_le_mul_right _ size).trans (le.trans pay)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v m d : ℕ}
theorem prime_fence (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u) (vm : v < m)
    (high : ∀ i ≤ n, a i < v^6)
    (full : ∀ w, 0 < w → w < m → (a n).Coprime w → Spent a n (a n) w)
    (last : m ≤ a n) {A B : ℕ}
    (ha : 2*(v+1) < A*A+5*A) (hb : m < B*B) :
    ((Ioo v m).filter Nat.Prime).card + 2 ≤ A+B+5 := by
  classical
  let ps := (Ioo v m).filter Nat.Prime
  let xs := ps.filter fun p => Spent a n p v
  let ys := ps.filter fun p => ¬ Spent a n p v
  have x := prime_fan h hu uv cp fr (by omega) xs (by
    intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    obtain ⟨mem,pr⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioo.mp mem).1,pr,e⟩)
  have y := missing_square h (by omega : 1 < v) vm high full last ys (by
    intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    obtain ⟨mem,pr⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioo.mp mem).1,(mem_Ioo.mp mem).2,pr,e⟩)
  have small : xs.card < A := by
    by_contra! bad
    have := Nat.mul_le_mul bad bad
    omega
  have few : ys.card-5 < B := by
    by_contra! bad
    have := Nat.mul_le_mul bad bad
    omega
  have eq : xs.card+ys.card = ps.card :=
    card_filter_add_card_filter_not (s := ps) (fun p => Spent a n p v)
  change ps.card+2 ≤ _
  omega
end RatioBridge
namespace RatioParity
open Finset
export _root_.UFinishFour.RatioParity (periodic_sum gap_bound)
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (nested)
export _root_.UArriveSix.RatioBridge (square)
export _root_.UTopNine.RatioBridge (touches other)
theorem incident {i : ℕ} (hi : i ∈ touches a n w) :
    Same (a i) (a (i+1)) w (other a w i) := by
  simp only [touches, mem_filter] at hi
  unfold other
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  · exact Or.inr ⟨rfl,hi.2.resolve_left (by assumption)⟩
theorem no_repeat (h : Trail a n) :
    Set.InjOn (other a w) (touches a n w) := by
  have lt {i j : ℕ} (hi : i ∈ touches a n w)
      (hj : j ∈ touches a n w) (hlt : i < j)
      (e : other a w i = other a w j) : False := by
    apply h.fresh j (mem_range.mp (mem_filter.mp hj).1)
    refine ⟨i,hlt,?_⟩
    have a1 := incident hi
    rw [e] at a1
    rcases incident hj with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]
      exact a1
    · rw [ha,hb]
      exact reversed a1
  intro i hi j hj he
  exact le_antisymm (le_of_not_gt (fun l => lt hj hi l he.symm))
    (le_of_not_gt (fun l => lt hi hj l he))
export _root_.UFinishFour.RatioBridge (Gap Extra)
theorem exact_neighbors (h : Trail a n) (gap : Gap a n m g s)
    (hw : m ≤ w) (hw' : w < m+g) (he : ¬ Extra a n w s) :
    (touches a n w).image (other a w) =
      s.filter (fun t => w.Coprime t) := by
  ext t
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hin := mem_range.mp (mem_filter.mp hi).1
    have hc := h.cop i hin
    rcases incident hi with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [← hb]
      rw [ha] at hc
      exact ⟨by by_contra hh; exact he ⟨i,hin,ha,hh⟩,hc⟩
    · rw [← ha]
      rw [hb] at hc
      exact ⟨gap.active i hin (hb.symm ▸ hw),hc.symm⟩
  · rintro ⟨ht,hc⟩
    obtain ⟨i,hi,ha,hg⟩ := gap.above t ht
    have hp : 0 < w := by
      exact (Nat.zero_le t).trans_lt ((gap.below t ht).trans_le hw)
    obtain ⟨j,hj,hx⟩ := h.least i hi w hp (hw'.trans_le hg)
      (by rw [ha]; exact hc.symm)
    rw [ha] at hx
    have jr : j ∈ range n := mem_range.mpr (hj.trans hi)
    have hne : t ≠ w := ((gap.below t ht).trans_le hw).ne
    rcases hx with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨j,mem_filter.mpr ⟨jr,Or.inr hy⟩,by simp [other,hx,hne]⟩
    · exact ⟨j,mem_filter.mpr ⟨jr,Or.inl hx⟩,by simp [other,hx,hy]⟩
export _root_.UFinishFour.RatioBridge (degree_count)
theorem odd_requires_exit (h : Trail a n) (gap : Gap a n m g s)
    (hm : 1 < m) (hw : m ≤ w) (hw' : w < m+g)
    (ho : Odd ((s.filter fun t => w.Coprime t).card)) :
    Extra a n w s ∨ a n = w := by
  by_contra! hh
  rw [← exact_neighbors h gap hw hw' hh.1,
    card_image_of_injOn (no_repeat h)] at ho
  have hn : ∀ i < n, a i = w → a (i+1) ≠ w := by
    intro i hi he hf
    have hb := gap.below _ (gap.active i hi (by omega))
    omega
  have hz : a 0 ≠ w := by have := h.start; omega
  have e := degree_count a n w hn
  simp [hz,hh.2] at e
  obtain ⟨k,hk⟩ := ho
  omega
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
theorem charge_bound (h : Trail a n) (gap : Gap a n m g s) :
    (charged a n m s).card ≤ s.card+1 := by
  classical
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := charged a n m s
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b := fun t ht => mem_range.mpr (gap.below t ht)
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    obtain ⟨hin,hw,_⟩ := mem_filter.mp hi
    apply mem_range.mpr
    by_contra! hx
    exact hw.not_gt (gap.below _ (gap.active i (mem_range.mp hin) hx))
  have ex := exhausted h (square m)
    (by intros; simp [square,and_comm]) (by
      intro x y z hy hz
      simp [square] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have bound : ∀ x ∈ b, (∑ i ∈ c, atV x (a (i+1))) ≤
      (∑ i ∈ range n, flow a l x i) + (if x ∈ s then 1 else 0) +
        atV x (a n) := by
    intro x hx
    by_cases hxs : x ∈ s
    · have hz : ∑ i ∈ c, atV x (a (i+1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : x ≠ a (i+1) := by
          intro e
          exact (mem_filter.mp hi).2.2 (e ▸ hxs)
        simp [atV,hn]
      rw [hz,balance (hstop x).1]
      have hp := nonneg a l x (stop x)
      simp only [atV,hxs,↓reduceIte]
      split_ifs <;> omega
    · have he : stop x = n := by
        apply le_antisymm (hstop x).1.bound
        by_contra! ht
        obtain ⟨ha,hf⟩ := (hstop x).2 ht
        have hx' : x < m := mem_range.mp hx
        simp [l,square,← ha,hx'] at hf
        exact hxs (ha.symm ▸ gap.active _ ht hf)
      have hk := (hstop x).1
      rw [he] at hk
      have hh : (∑ i ∈ c, atV x (a (i+1))) ≤
          ∑ i ∈ range n, incoming a l x i := by
        calc
          _ = ∑ i ∈ c, incoming a l x i := by
            apply sum_congr rfl
            intro i hi
            have hn := (mem_filter.mp hi).2.1
            simp [incoming,l,square,not_lt.mpr hn]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _
            unfold incoming atV
            split_ifs <;> norm_num
      rw [balance hk]
      have hp : 0 ≤ atV x (a 0) := by unfold atV; split <;> norm_num
      simp only [hxs,↓reduceIte]
      omega
  have total := sum_le_sum bound
  rw [sum_comm, sum_add_distrib, sum_add_distrib, zero_sum b hl] at total
  have counts : ∀ i ∈ c, (∑ x ∈ b, atV x (a (i+1))) = 1 := by
    intro i hi
    simp [atV,hc i hi]
  rw [sum_congr rfl counts] at total
  have sf : b.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hs hx)
  have endpt : (∑ x ∈ b, atV x (a n)) ≤ 1 := by
    simp [atV]
    split <;> norm_num
  rw [← sum_filter,sf] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  change c.card ≤ _
  omega
theorem long_gap (h : Trail a n) (gap : Gap a n m g s)
    (hm : 1 < m) (one : 1 ∈ s) :
    g < (s.card+3) * ∑ t ∈ s, t := by
  let c := charged a n m s
  let e := insert (a n) (c.image a)
  have he : e.card ≤ s.card+2 := by
    have hb : c.card ≤ s.card+1 := charge_bound h gap
    have hi : (c.image a).card ≤ c.card := card_image_le
    have hd : e.card ≤ (c.image a).card+1 := card_insert_le _ _
    omega
  have hp : ∀ t ∈ s, 0 < t := by
    intro t ht
    obtain ⟨i,_,ha,_⟩ := gap.above t ht
    rw [← ha]
    exact h.pos _
  refine lt_of_lt_of_le (RatioParity.gap_bound s e hp one m g ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro w hw hw' ho
  rcases odd_requires_exit h gap hm hw hw' ho with ⟨i,hi,hx,ht⟩ | hf
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega,ht⟩,hx⟩
  · exact hf ▸ mem_insert_self _ _
theorem force_unit (h : Trail a n) (gap : Gap a n m g s)
    (hw : m ≤ w) (hw' : w < m+g)
    (hne : a n ≠ w) (he : ¬ Extra a n w s)
    (ht : ∃ t ∈ s, w.Coprime t) : 1 ∈ s := by
  obtain ⟨t,hs,hc⟩ := ht
  have ht' : t ∈ (touches a n w).image (other a w) := by
    rw [exact_neighbors h gap hw hw' he]
    exact mem_filter.mpr ⟨hs,hc⟩
  obtain ⟨i,hi,_⟩ := mem_image.mp ht'
  obtain ⟨hin,hiw⟩ := mem_filter.mp hi
  have hin' := mem_range.mp hin
  have visit : ∃ j < n, a j = w := by
    rcases hiw with hl | hr
    · exact ⟨i,hin',hl⟩
    · exact ⟨i+1,by
        have : i+1 ≠ n := fun eq => hne (eq ▸ hr)
        omega,hr⟩
  obtain ⟨j,hj,hwj⟩ := visit
  obtain ⟨k,hk,hu⟩ : Spent a (j+1) w 1 := by
    have hp := h.pos (j+1)
    by_cases h1 : a (j+1) = 1
    · exact ⟨j,by omega,Or.inl ⟨hwj,h1⟩⟩
    obtain ⟨k,hk,hu⟩ := h.least j hj 1 (by decide) (by omega)
      (by simp)
    rw [hwj] at hu
    exact ⟨k,by omega,hu⟩
  rcases hu with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · by_contra hn
    exact he ⟨k,by omega,hx,hy.symm ▸ hn⟩
  · exact hx ▸ gap.active k (by omega) (by omega)
theorem gap_limit (h : Trail a n) (gap : Gap a n m g s)
    (hm : 1 < m) (hs : s.Nonempty) :
    g < (s.card+3) * ∑ t ∈ s, t := by
  by_contra! hlong
  apply (long_gap h gap hm _).not_ge hlong
  obtain ⟨t,ht⟩ := hs
  have hp : 0 < t := by
    obtain ⟨i,_,e,_⟩ := gap.above t ht
    exact e ▸ h.pos i
  let c := charged a n m s
  let e := insert (a n) (c.image a)
  have he : e.card ≤ s.card+2 := by
    have hb : c.card ≤ s.card+1 := charge_bound h gap
    have hi : (c.image a).card ≤ c.card := card_image_le
    have hd : e.card ≤ (c.image a).card+1 := card_insert_le _ _
    omega
  have hlen : (s.card+3)*t ≤ g :=
    (Nat.mul_le_mul_left _ (single_le_sum (f := fun x => x)
      (fun x _ => Nat.zero_le x) ht)).trans hlong
  let b := m - 2 - (m-2)%t
  have hb : b+1 < m ∧ m ≤ b+t+1 := by
    have := Nat.mod_lt (m-2) hp
    dsimp [b]
    omega
  let f := fun i => b+(i+1)*t+1
  have mono : StrictMono f := by
    intro i j hij
    exact Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (by omega) hp) _) _
  have hmapping : Set.MapsTo f (range (s.card+3)) e := by
    intro i hi
    have hi' := mem_range.mp hi
    have lower : m ≤ f i := by
      have hmul : t ≤ (i+1)*t := Nat.le_mul_of_pos_left t (by omega)
      dsimp [f]
      omega
    have upper : f i < m+g := by
      have hmul := (Nat.mul_le_mul_right t (show i+1 ≤ s.card+3 by
        omega)).trans hlen
      dsimp [f]
      omega
    by_contra hne
    have bad : ¬ Extra a n (f i) s := by
      rintro ⟨j,hj,hx,hy⟩
      exact hne (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr hj,by omega,hy⟩,hx⟩))
    have cop : (f i).Coprime t := by
      have heq : b = t*((m-2)/t) := by
        have := Nat.mod_add_div (m-2) t
        dsimp [b]
        omega
      dsimp [f]
      rw [heq,Nat.mul_comm t,← Nat.add_mul]
      simp [Nat.coprime_iff_gcd_eq_one]
    have one := force_unit h gap lower upper
      (fun eq => hne (mem_insert.mpr (Or.inl eq.symm))) bad ⟨t,ht,cop⟩
    exact (long_gap h gap hm one).not_ge hlong
  have hh := card_le_card_of_injOn f hmapping mono.injective.injOn
  rw [card_range] at hh
  omega
theorem height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size d : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : ∑ t ∈ Active a n m, t ≤ d) :
    ∀ i < n, a (i+1) < m + size*((size+3)*d) := by
  let width := (size+3)*d
  have drop (k : ℕ) (hk : m ≤ k) (hne : (Active a n k).Nonempty) :
      (Active a n (k+width)).card < (Active a n k).card := by
    have incl : Active a n k ⊆ Active a n m := nested hk
    have step : Active a n (k+width) ⊆ Active a n k :=
      nested (Nat.le_add_right _ _)
    by_contra! hle
    have back := (eq_of_subset_of_card_le step hle).symm
    have hg : Gap a n k width (Active a n k) := by
      constructor
      · exact fun t ht => (below t (incl ht)).trans_le hk
      · exact fun i hi ha => mem_active.mpr ⟨i,hi,rfl,ha⟩
      · intro t ht
        rw [back] at ht
        exact mem_active.mp ht
    apply (gap_limit h hg (hm.trans_le hk) hne).not_ge
    have count := (card_le_card incl).trans hc
    have mass := (sum_le_sum_of_subset_of_nonneg (f := fun x => x)
      incl (by intros; omega)).trans hs
    exact Nat.mul_le_mul (by omega) mass
  intro i hi
  by_contra! hbad
  have reach (j : ℕ) (hj : j ≤ size) :
      (Active a n (m+j*width)).Nonempty := by
    have hl : m+j*width ≤ a (i+1) :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right width hj) m)
        hbad
    exact ⟨a i,mem_active.mpr ⟨i,hi,rfl,hl⟩⟩
  have dec (j : ℕ) (hj : j ≤ size) :
      (Active a n (m+j*width)).card + j ≤ size := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have prev := ih (by omega)
      have lt := drop _ (Nat.le_add_right _ _) (reach j (by omega))
      rw [Nat.succ_mul,← Nat.add_assoc m (j*width) width]
      omega
  have hp := card_pos.mpr (reach size le_rfl)
  have hd := dec size le_rfl
  omega
theorem first_fence (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u) (vm : v < m)
    (hv : 6 ≤ v) (sm : m ≤ 2*v)
    (full : ∀ w, 0 < w → w < m → (a n).Coprime w → Spent a n (a n) w)
    (last : m ≤ a n) {A B : ℕ}
    (ha : 2*(v+1) < A*A+5*A) (hb : m < B*B) :
    ((Ioo v m).filter Nat.Prime).card + 2 ≤ A+B+5 := by
  classical
  let P := fun j => m ≤ a j ∧
    ∀ w, 0 < w → w < m → (a j).Coprime w → Spent a j (a j) w
  have pn : P n := ⟨last,full⟩
  have ex : ∃ j, P j := ⟨n,pn⟩
  let j := Nat.find ex
  have jn : j ≤ n := Nat.find_min' ex pn
  have pj : P j := Nat.find_spec ex
  have hj : Trail a j :=
    ⟨h.start,h.pos,fun i hi => h.cop i (hi.trans_le jn),
     fun i hi => h.fresh i (hi.trans_le jn),
     fun i hi => h.least i (hi.trans_le jn)⟩
  have below : ∀ t ∈ Active a j m, t < m := by
    intro t ht
    obtain ⟨i,hi,rfl,hg⟩ := mem_active.mp ht
    by_contra! ge
    exact Nat.find_min ex hi ⟨ge,fun w hw lt =>
      h.least i (hi.trans_le jn) w hw (lt.trans_le hg)⟩
  have sub : Active a j m ⊆ range m :=
    fun t ht => mem_range.mpr (below t ht)
  have size : (Active a j m).card ≤ m := by
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a j m, t ≤ m*m := by
    calc
      _ ≤ ∑ _t ∈ Active a j m, m := sum_le_sum (fun t ht => (below t ht).le)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right m size
  have bound : m+m*((m+3)*(m*m)) ≤ v^6 := by
    have h1 : v ≤ v^4 := Nat.le_self_pow (by decide) v
    have h2 : 26 ≤ v^2 := by nlinarith
    calc
      _ ≤ 2*v^4+2*v*((3*v)*(2*v*(2*v))) := by gcongr <;> omega
      _ = 26*v^4 := by ring
      _ ≤ v^2*v^4 := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  have high : ∀ i ≤ j, a i < v^6 := by
    intro i hi
    apply lt_of_lt_of_le _ bound
    cases i with
    | zero => rw [h.start]; omega
    | succ i => exact height hj (by omega) below m (m*m) size mass i hi
  exact prime_fence hj hu uv cp (by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi.trans_le jn,e⟩) vm high pj.2 pj.1 ha hb
theorem free_roof (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u) (vm : v < m)
    (hv : 1000 ≤ v) (sm : m ≤ 2*v)
    (many : 80*v+38000 ≤ 1000*((Ioo v m).filter Nat.Prime).card) :
    ∀ x ∈ Active a n m, x < m := by
  intro x hx
  obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp hx
  by_contra! high
  have pref : Trail a i := ⟨h.start,h.pos,
    fun j hj => h.cop j (hj.trans hi),
    fun j hj => h.fresh j (hj.trans hi),
    fun j hj => h.least j (hj.trans hi)⟩
  let A := v/25+16
  have a : 25*A ≥ v+376 := by unfold A; omega
  have b : 55 ≤ A := by omega
  have c : 2*(v+1) < A*A := by nlinarith
  have := first_fence (A := A) (B := A) pref hu uv cp (by
    rintro ⟨j,hj,e⟩
    exact fr ⟨j,hj.trans hi,e⟩) vm (by omega) sm
    (fun y hp lt => h.least i hi y hp (lt.trans_le ge)) high
    (by omega) (by omega)
  unfold A at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k d : ℕ} {s : Finset ℕ}
theorem returns_bound (h : Trail a n) (hkn : k ≤ n) (hk : a k = t)
    (hs : ∀ y ∈ s, L ≤ y ∧ Spent a k t y) :
    s.card ≤ 2 * (comesFrom a k t L).card := by
  let out := (range k).filter fun i => a i = t ∧ L ≤ a (i+1)
  let inc := comesFrom a k t L
  have sub : s ⊆ inc ∪ out.image (fun i => a (i+1)) := by
    intro y hy
    obtain ⟨hl,i,hi,he⟩ := hs y hy
    rcases he with ⟨ht,ey⟩ | ⟨ey,ht⟩
    · exact mem_union_right _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ht,ey.symm ▸ hl⟩,ey⟩)
    · exact mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ht,ey.symm ▸ hl⟩,ey⟩)
  have ret (i : ℕ) (hi : i ∈ out) :
      ∃ j < k, NextBack a t i j :=
    back_exists hk (mem_range.mp (mem_filter.mp hi).1)
  choose! f hf hb using ret
  have bound : out.card ≤ inc.card := by
    apply card_le_card_of_injOn (fun i => a (f i))
    · intro i hi
      obtain ⟨ht,hl⟩ := (mem_filter.mp hi).2
      obtain ⟨hle,he,_⟩ := hb i hi
      refine mem_image.mpr ⟨f i,mem_filter.mpr
        ⟨mem_range.mpr (hf i hi),he,?_⟩,rfl⟩
      rcases hle.eq_or_lt with e | lt
      · rw [← e,ht,← he,← e]
        exact hl
      exact hl.trans (later h lt ((hf i hi).trans_le hkn)
        t (a (f i)) ht.symm (Or.inr ⟨rfl,he⟩)).le
    · intro i hi j hj eq
      have same {x y : ℕ} (hx : x ∈ out) (hy : y ∈ out)
          (lt : f x < f y) (e : a (f x) = a (f y)) : False := by
        exact h.fresh _ ((hf y hy).trans_le hkn)
          ⟨f x,lt,Or.inl ⟨e,(hb x hx).2.1.trans (hb y hy).2.1.symm⟩⟩
      have e := le_antisymm (le_of_not_gt (same hj hi · eq.symm))
        (le_of_not_gt (same hi hj · eq))
      exact back_unique (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
        (hb i hi) (e.symm ▸ hb j hj)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans bound) _))
theorem active_cost (h : Trail a n) {U : ℕ}
    (ht : t ∈ Active a n U)
    (hs : ∀ y ∈ s, 0 < y ∧ L ≤ y ∧ y < U ∧ t.Coprime y) :
    s.card ≤ 2 * ((Active a n t).filter (L ≤ ·)).card := by
  obtain ⟨i,hi,rfl,hu⟩ := mem_active.mp ht
  refine (returns_bound (s := s) (L := L) h hi.le rfl ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card (incoming_active hi.le)))
  intro y hy
  obtain ⟨hp,hl,hlt,hc⟩ := hs y hy
  exact ⟨hl,h.least i hi y hp (hlt.trans_le hu) hc⟩
def FullTo (a : ℕ → ℕ) (n U V : ℕ) : Prop :=
  U ≤ a n ∧ ∀ y, 0 < y → y < V → (a n).Coprime y → Spent a n (a n) y
export _root_.BandsTen.RatioBridge (Rows)
structure Stock (s : Finset ℕ) (v b V H e : ℕ) : Prop where
  window : ∀ p ∈ s, v < p ∧ p < V ∧ p.Prime
  width : v < b
  cap : b ≤ V
  big : 1 < v
  height : H ≤ v^(e+1)
  reserve : e < (s.filter (b ≤ ·)).card
export _root_.BandsTen.RatioBridge (Roof)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
theorem reserve_far {r : ℕ} (vr : v ≤ r)
    (tailR : e < (Pool r W).card) (hv : 1 < v) (hw : W ≤ V)
    (high : H ≤ v^(e+1)) (many : e < (Pool v W).card) :
    ∃ b, r < b ∧ Stock (Pool v W) v b V H e ∧ b < W ∧
      (Pool v W).card ≤ (Pool v b).card+e+1 := by
  let s := Pool v W
  let tail := fun z => s.filter (z ≤ ·)
  have ex : ∃ z, (tail z).card ≤ e := by
    have empty : tail W = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact ((mem_Ioo.mp (mem_filter.mp hp).1).2).not_ge hp'
    exact ⟨W,by rw [empty,card_empty]; omega⟩
  let z := Nat.find ex
  have few : (tail z).card ≤ e := Nat.find_spec ex
  have big : v+1 < z := by
    by_contra! h
    have sub : Pool v W ⊆ tail z := by
      intro p hp
      have := (mem_Ioo.mp (mem_filter.mp hp).1).1
      exact mem_filter.mpr ⟨hp,by omega⟩
    exact many.not_ge ((card_le_card sub).trans few)
  let b := z-1
  have bz : b < z := by omega
  have keep : e < (tail b).card := lt_of_not_ge (Nat.find_min ex bz)
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_le e |>.trans_lt keep)
  obtain ⟨hp,bp⟩ := mem_filter.mp hp
  have bw := bp.trans_lt (mem_Ioo.mp (mem_filter.mp hp).1).2
  have rb : r < b := by
    by_contra! bad
    have sub : Pool r W ⊆ tail z := by
      intro p hp
      obtain ⟨w,pr⟩ := mem_filter.mp hp
      obtain ⟨l,g⟩ := mem_Ioo.mp w
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,g⟩,pr⟩,by omega⟩
    exact tailR.not_ge ((card_le_card sub).trans few)
  refine ⟨b,rb,⟨?_,by omega,bw.le.trans hw,hv,high,keep⟩,bw,?_⟩
  · intro p h
    obtain ⟨h,pr⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_Ioo.mp h
    exact ⟨l,r.trans_le hw,pr⟩
  have sub : Pool v W ⊆ insert b (Pool v b ∪ tail z) := by
    intro p hp
    by_cases eq : p = b
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases lt : p < b
    · obtain ⟨h,pr⟩ := mem_filter.mp hp
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨(mem_Ioo.mp h).1,lt⟩,pr⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega⟩)
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le (Pool v b) (tail z)
  omega
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
export _root_.UFarFive.FarSquarePart.RatioBridge (Visit)
theorem pair_charges (h : Trail a n) (huv : u < v) (hm : v < m) {i j : ℕ}
    (hi : Visit a n u v i) (hj : Visit a n v u j)
    (hc : (a i).Coprime (a (j+2))) (hd : (a j).Coprime (a (i+2))) :
    (a i,a (j+2)) ∈ receipts a n (v+1) v ∨
    (a j,a (i+2)) ∈ receipts a n (u+1) u ∪ receipts a n m u := by
  obtain ⟨hin,ei,hp,hw⟩ := hi
  obtain ⟨hjn,ej,hq,hs⟩ := hj
  change a (i+1+1) < v at hw
  change a (j+1+1) < u at hs
  rcases le_or_gt i j with le | gt
  · have z := chronological (m := v+1) h (show i < j+1 by omega)
      hjn (by omega) (by omega) hc (by omega) (by omega)
    rw [ej,union_self] at z
    exact Or.inl z
  have z := chronological (m := m) h (show j < i+1 by omega)
    hin (by omega) (by omega) hd (by omega) (by omega)
  rw [ei] at z
  exact Or.inr z
theorem combined_budget (h : Trail a n) (huv : u < v)
    (pairs : Finset (ℕ × ℕ))
    (ok : ∀ z ∈ pairs, Visit a n u v z.1 ∧ Visit a n v u z.2 ∧
      (a z.1).Coprime (a (z.2+2)) ∧ (a z.2).Coprime (a (z.1+2)))
    (hm : v < m)
    (hu : 0 < u) (extra : Finset (ℕ × ℕ))
    (fresh : ∀ z ∈ extra, v < z.1 ∧ u ≤ z.2 ∧ z.2 ≤ v ∧
      z.2.Coprime v ∧ ¬ Spent a n z.2 v ∧ z.1.Coprime z.2 ∧
      ∃ i < n, a i = z.1 ∧ z.2 < a (i+1))
    (other : Finset (ℕ × ℕ))
    (fresh2 : ∀ z ∈ other, u < z.1 ∧ v ≤ z.2 ∧ z.2 < m ∧
      z.2.Coprime u ∧ ¬ Spent a n z.2 u ∧ z.1.Coprime z.2 ∧
      ∃ i < n, a i = z.1 ∧ z.2 < a (i+1)) :
    pairs.card + extra.card + other.card ≤ v+u+m+2 := by
  classical
  let left := fun z : ℕ × ℕ => (a z.1,a (z.2+2))
  let right := fun z : ℕ × ℕ => (a z.2,a (z.1+2))
  let A := receipts a n (v+1) v
  let B := receipts a n (u+1) u ∪ receipts a n m u
  have uniq {r s : ℕ} (hr : r < n) (hs : s < n)
      (e : a r = a s) (f : a (r+1) = a (s+1)) :
      r = s := by
    rcases lt_trichotomy r s with lt | eq | gt
    · exact (h.fresh s hs ⟨r,lt,Or.inl ⟨e,f⟩⟩).elim
    · exact eq
    exact (h.fresh r hr ⟨s,gt,Or.inl ⟨e.symm,f.symm⟩⟩).elim
  have inj {x y r s : ℕ} (hr : Visit a n x y r) (hs : Visit a n x y s)
      (he : a r = a s ∨ a (r+2) = a (s+2)) : r = s := by
    obtain ⟨hr,er,_⟩ := hr
    obtain ⟨hs,es,_⟩ := hs
    rcases he with e | e
    · exact uniq (by omega) (by omega) e (er.trans es.symm)
    have := uniq hr hs (er.trans es.symm) e
    omega
  let P := fun z => left z ∈ A
  have sub : extra ⊆ A := by
    rintro ⟨t,w⟩ hz
    obtain ⟨tv,uw,wv,cw,fr,ct,i,hi,et,gt⟩ := fresh (t,w) hz
    change v < t at tv
    change w ≤ v at wv
    change u ≤ w at uw
    change a i = t at et
    change w < a (i+1) at gt
    have cap (j : ℕ) (hj : j < n) (e : a j = w) :=
      ceiling_fresh h hj e (by omega : 0 < v) cw fr
    obtain ⟨j,hj,edge⟩ := h.least i hi w (by omega) gt (et.symm ▸ ct)
    rw [et] at edge
    rcases edge with ⟨l,r⟩|⟨l,r⟩
    · refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        hj.trans hi,?_,Or.inr ⟨by omega,?_⟩⟩,Prod.ext l r⟩
      · simp [corner,l,show ¬ t < v+1 by omega]
      intro k hk e
      have := cap k hk (e.trans r)
      simp [corner]
      omega
    have := cap j (hj.trans hi) l
    omega
  have sub2 : other ⊆ B := by
    rintro ⟨t,w⟩ hz
    obtain ⟨tv,uw,wv,cw,fr,ct,i,hi,et,gt⟩ := fresh2 (t,w) hz
    change u < t at tv
    change w < m at wv
    change v ≤ w at uw
    change a i = t at et
    change w < a (i+1) at gt
    have cap (j : ℕ) (hj : j < n) (e : a j = w) :=
      ceiling_fresh h hj e hu cw fr
    obtain ⟨j,hj,edge⟩ := h.least i hi w (by omega) gt (et.symm ▸ ct)
    rw [et] at edge
    rcases edge with ⟨l,r⟩|⟨l,r⟩
    · apply mem_union_right
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        hj.trans hi,?_,Or.inr ⟨by omega,?_⟩⟩,Prod.ext l r⟩
      · simp [corner,l,r]
        omega
      intro k hk e
      have := cap k hk (e.trans r)
      simp [corner]
      omega
    have := cap j (hj.trans hi) l
    omega
  have first : (pairs.filter P).card ≤ (A \ extra).card := by
    apply card_le_card_of_injOn left
    · intro z hz
      refine mem_sdiff.mpr ⟨(mem_filter.mp hz).2,?_⟩
      intro mem
      have no : u ≤ a (z.2+2) := (fresh _ mem).2.1
      exact (ok _ (mem_filter.mp hz).1).2.1.2.2.2.not_ge no
    intro z hz w hw eq
    obtain ⟨h1,h2,_⟩ := ok z (mem_filter.mp hz).1
    obtain ⟨h3,h4,_⟩ := ok w (mem_filter.mp hw).1
    exact Prod.ext (inj h1 h3 (Or.inl (congrArg Prod.fst eq)))
      (inj h2 h4 (Or.inr (congrArg Prod.snd eq)))
  have second : (pairs.filter (fun z => ¬ P z)).card ≤ (B \ other).card := by
    apply card_le_card_of_injOn right
    · intro z hz
      obtain ⟨hh,hn⟩ := mem_filter.mp hz
      obtain ⟨h1,h2,h3,h4⟩ := ok z hh
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · exact (pair_charges h huv hm h1 h2 h3 h4).resolve_left hn
      intro mem
      have no : v ≤ a (z.1+2) := (fresh2 _ mem).2.1
      exact h1.2.2.2.not_ge no
    intro z hz w hw eq
    obtain ⟨h1,h2,_⟩ := ok z (mem_filter.mp hz).1
    obtain ⟨h3,h4,_⟩ := ok w (mem_filter.mp hw).1
    exact Prod.ext (inj h1 h3 (Or.inr (congrArg Prod.snd eq)))
      (inj h2 h4 (Or.inl (congrArg Prod.fst eq)))
  have ca : A.card ≤ v+1 := receipt_count h
  have cb : B.card ≤ u+1+m := (card_union_le _ _).trans
    (Nat.add_le_add (receipt_count h) (receipt_count h))
  have := card_filter_add_card_filter_not (s := pairs) P
  have tot := card_sdiff_add_card_eq_card sub2
  have := card_sdiff_add_card_eq_card sub
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
variable {b c U V H e f : ℕ} {q : Finset ℕ}
theorem Stock.many (hp : Stock s v b V H e) {z : ℕ}
    (hz : 0 < z) (lt : z < H) :
    s.card ≤ (s.filter z.Coprime).card + e := by
  have := prime_loss hp.big hz (lt.trans_le hp.height)
    (s := s) (fun p h => ⟨(hp.window p h).1.le,(hp.window p h).2.2⟩)
  have := card_filter_add_card_filter_not (s := s) z.Coprime
  omega
theorem two_rows (h : Trail a n) (full : FullTo a n U V)
    (hp : Stock s v b V H e) (hq : Stock q u c U H f)
    (high : ∀ i ≤ n, a i < H) :
    s.card ≤ 2*(Rows a n v c).card + e ∧
    q.card ≤ 2*(Rows a n u b).card + f := by
  have cost (l : ℕ) (r : Finset ℕ) (sub : r ⊆ s)
      (gt : ∀ p ∈ r, l < p) :
      r.card ≤ 2*(Rows a n l U).card + e := by
    have loss := prime_loss hp.big (h.pos n)
      ((high n le_rfl).trans_le hp.height) (s := r)
      (fun p h => ⟨(hp.window p (sub h)).1.le,(hp.window p (sub h)).2.2⟩)
    have eq := card_filter_add_card_filter_not (s := r) (a n).Coprime
    have inc : comesFrom a n (a n) (l+1) ⊆ Rows a n l U := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,he,hl⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_active.mpr ⟨i,mem_range.mp hi,rfl,
        full.1.trans he.ge⟩,hl⟩
    have paid := returns_bound h le_rfl rfl
      (s := r.filter (a n).Coprime) (L := l+1) (by
        intro p h
        obtain ⟨h,cp⟩ := mem_filter.mp h
        obtain ⟨_,lt,pr⟩ := hp.window p (sub h)
        exact ⟨gt p h,full.2 p pr.pos lt cp⟩)
    have := card_le_card inc
    omega
  constructor
  · have sub : Rows a n v U ⊆ Rows a n v c := by
      intro x hx
      obtain ⟨hx,gt⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl,le⟩ := mem_active.mp hx
      exact mem_filter.mpr ⟨mem_active.mpr
        ⟨i,hi,rfl,hq.cap.trans le⟩,gt⟩
    have := card_le_card sub
    have := cost v s (by exact fun _ h => h) (fun p h => (hp.window p h).1)
    omega
  have pos := hp.width
  have z := cost (b-1) (s.filter (b ≤ ·)) (filter_subset _ _) (by
    intro p h
    have := (mem_filter.mp h).2
    omega)
  have := hp.reserve
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Rows a n (b-1) U).card by omega)
  obtain ⟨hx,gt⟩ := mem_filter.mp hx
  have sub : Rows a n u x ⊆ Rows a n u b := by
    intro y hy
    obtain ⟨hy,le⟩ := mem_filter.mp hy
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp hy
    exact mem_filter.mpr ⟨mem_active.mpr ⟨i,hi,rfl,by omega⟩,le⟩
  have sz := card_le_card sub
  have bound : (q.filter x.Coprime).card ≤ 2*(Rows a n u x).card := by
    apply active_cost h hx
    intro p h
    obtain ⟨h,cp⟩ := mem_filter.mp h
    obtain ⟨lo,lt,pr⟩ := hq.window p h
    exact ⟨pr.pos,lo,lt,cp⟩
  obtain ⟨i,hi,rfl,_⟩ := mem_active.mp hx
  have := hq.many (h.pos i) (high i hi.le)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
export _root_.BandsTen.RatioBridge (grid_lower)
theorem paid_visit (h : Trail a n) (hv : 0 < v) (cp : u.Coprime v)
    (fr : ¬ Spent a n u v) (ne : a n ≠ u) {p : ℕ} (vp : v < p)
    (sp : Spent a n p u) : ∃ i, Visit a n u v i ∧ a i = p := by
  obtain ⟨i,hi,edge⟩ := sp
  rcases edge with ⟨x,y⟩|⟨x,y⟩
  · have lt : i+1 < n := lt_of_le_of_ne hi (fun e => ne (e ▸ y))
    exact ⟨i,⟨lt,y,x.symm ▸ vp,ceiling_fresh h lt y hv cp fr⟩,x⟩
  have := ceiling_fresh h hi x hv cp fr
  omega
set_option maxHeartbeats 1000000 in
theorem composite_grid {r g : ℕ} (h : Trail a n)
    (hu : 1 < u) (uv : u < v) (vb : v < b) (cap : b ≤ u^(g+1))
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p.Prime ∧ p.Coprime v ∧ p ∈ Active a n b)
    (mass : ∀ t, 0 < t → t < u →
      r ≤ ((Ioo v b).filter (u*t).Coprime).card) :
    q.card*r ≤ v+u+b+2+(b-v-1)*g := by
  classical
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  let s := (Ioo v b).filter u.Coprime
  let P := s.filter (fun p => Spent a n p u)
  have pvisit (p : ℕ) (hp : p ∈ P) : ∃ i, Visit a n u v i ∧ a i = p :=
    paid_visit h (by omega) cp fr nu
      (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      (mem_filter.mp hp).2
  have qvisit (p : ℕ) (hp : p ∈ q) : ∃ i, Visit a n v u i ∧ a i = p := by
    obtain ⟨up,_,co,act⟩ := hq p hp
    apply paid_visit h (by omega) cp.symm rev nv up
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp act
    obtain ⟨j,hj,e⟩ := h.least i hi v (by omega) (vb.trans_le ge) co
    exact ⟨j,hj.trans hi,e⟩
  choose! x hx ex using pvisit
  choose! y hy ey using qvisit
  let F := fun p => if p ∈ P then a (x p+2) else p
  let W := s ×ˢ q
  let L := W.filter (fun z => (F z.1).Coprime z.2)
  let M := W.filter (fun z => z.1.Coprime (a (y z.2+2)))
  let G := (L ∩ M).filter (fun z => z.1 ∈ P)
  let T := (L ∩ M).filter (fun z => z.1 ∉ P)
  let D := fun z : ℕ × ℕ => (x z.1,y z.2)
  have hxg (z : ℕ × ℕ) (hz : z ∈ G) : (a (D z).1,a (D z).2) = z := by
    obtain ⟨hz,p⟩ := mem_filter.mp hz
    exact Prod.ext (ex _ p) (ey _
      (mem_product.mp (mem_filter.mp (mem_inter.mp hz).1).1).2)
  have inj : Set.InjOn D G := by
    intro z hz w hw eq
    rw [← hxg z hz,← hxg w hw,eq]
  have paid := combined_budget h uv (G.image D) (by
    intro z hz
    obtain ⟨z,hgz,rfl⟩ := mem_image.mp hz
    obtain ⟨hz,p⟩ := mem_filter.mp hgz
    obtain ⟨l,m⟩ := mem_inter.mp hz
    obtain ⟨w,co⟩ := mem_filter.mp l
    have zq := (mem_product.mp w).2
    refine ⟨hx _ p,hy _ zq,?_,?_⟩
    · change (a (x z.1)).Coprime (a (y z.2+2))
      rw [ex _ p]
      exact (mem_filter.mp m).2
    change (a (y z.2)).Coprime (a (x z.1+2))
    rw [ey _ zq]
    simpa only [F,if_pos p] using co.symm) vb (by omega) ∅
    (by simp) (T.image Prod.swap) (by
      intro z hz
      obtain ⟨z,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨hz,no⟩ := mem_filter.mp ht
      obtain ⟨w,co⟩ := mem_filter.mp (mem_inter.mp hz).1
      obtain ⟨sz,qz⟩ := mem_product.mp w
      obtain ⟨win,cu⟩ := mem_filter.mp sz
      obtain ⟨lo,hi⟩ := mem_Ioo.mp win
      obtain ⟨up,_,_,act⟩ := hq _ qz
      obtain ⟨i,lt,eq,ge⟩ := mem_active.mp act
      exact ⟨up,lo.le,hi,cu.symm,fun e => no (mem_filter.mpr ⟨sz,e⟩),
        by change z.2.Coprime z.1
           simpa only [F,if_neg no] using co.symm,
        i,lt,eq,hi.trans_le ge⟩)
  rw [card_image_of_injOn inj,card_image_of_injective _ Prod.swap_injective]
    at paid
  have split : G.card+T.card = (L ∩ M).card :=
    card_filter_add_card_filter_not (s := L ∩ M) (fun z => z.1 ∈ P)
  have ll : s.card*(q.card-g) ≤ L.card := by
    apply grid_lower (F := F) hu
    · exact fun p hp => ⟨(hq p hp).1,(hq p hp).2.1⟩
    intro p hp
    unfold F
    split
    · rename_i yes
      exact ⟨h.pos _,(hx _ yes).2.2.2.trans_le (vb.le.trans cap)⟩
    obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp hp).1
    exact ⟨by omega,hi.trans_le cap⟩
  have mm : q.card*r ≤ M.card := by
    have each (p : ℕ) (hp : p ∈ q) :
        r ≤ (s.filter fun w => w.Coprime (a (y p+2))).card := by
      apply (mass _ (h.pos _) (hy p hp).2.2.2).trans
      apply card_le_card
      intro w hw
      obtain ⟨win,co⟩ := mem_filter.mp hw
      obtain ⟨c,d⟩ := Nat.coprime_mul_iff_left.mp co
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨win,c⟩,d.symm⟩
    have le := sum_le_sum each
    rw [sum_const,smul_eq_mul] at le
    unfold M W
    simp only [card_filter,sum_product] at le ⊢
    rw [sum_comm]
    exact le
  have sub : L ∪ M ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound := card_le_card sub
  unfold W at bound
  rw [card_product] at bound
  have union := card_union_add_card_inter L M
  have sz : s.card ≤ b-v-1 := by
    have z := card_filter_le (Ioo v b) u.Coprime
    rw [Nat.card_Ioo] at z
    unfold s
    omega
  have le := Nat.mul_le_mul_left s.card (show q.card ≤ q.card-g+g by omega)
  rw [mul_add] at le
  have cost := Nat.mul_le_mul_right g sz
  clear * - paid split cost ll mm le bound union
  omega
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (free allowed mem_allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (sieving coprime_set density density_range rounding discrepancy)
export _root_.FlipUnited.RatioSieve (scaled five)
export _root_.UNextThirteen.RatioSieve (six)
export _root_.BandsTen.RatioSieve (seven)
export _root_.USmallEighteen.NFixedEarly18.RatioSieve (eight)
export _root_.UNextThirteen.RatioSieve (penalty)
theorem sharp {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    {e : ℕ} (size : s.card ≤ e) :
    (16/17:ℚ)^e ≤ density s *
      ∏ p ∈ ({2,3,5,7,11,13} : Finset ℕ), penalty p := by
  let ps : Finset ℕ := {2,3,5,7,11,13}
  have per (p : ℕ) (hp : p ∈ s) :
      (16/17 : ℚ) ≤ (1-1/(p : ℚ))*penalty p := by
    have pr := prime p hp
    by_cases ge : 17 ≤ p
    · have big : (17 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 17) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11,13} : Finset ℕ) at miss
      rw [penalty,if_neg miss]
      linarith
    have low : p < 17 := by omega
    interval_cases p <;> norm_num [penalty] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 16/17)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h|h <;> subst p <;> norm_num [penalty]
    unfold penalty
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty p ≤ ∏ p ∈ ps, penalty p := by
    have eq : ∏ p ∈ s, penalty p =
        ∏ p ∈ ps, (if p ∈ s then penalty p else 1) := by
      rw [← prod_filter]
      symm
      apply prod_subset (fun p hp => (mem_filter.mp hp).2)
      intro p hp miss
      exact if_neg (fun h => miss (mem_filter.mpr ⟨h,hp⟩))
    rw [eq]
    apply prod_le_prod
    · intro p _
      split <;> linarith [add p]
    intro p _
    split <;> linarith [add p]
  have le := prod.trans (mul_le_mul_of_nonneg_left cost (density_range prime).1)
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 16/17)
    (by norm_num) size
  exact lo.trans le
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
structure MiddleRates : Prop where
  five : ∀ {x l r : ℕ}, 0 < x → x ≤ 30029 → 0 < l → l ≤ r →
    2030*(r-l) ≤ 10000*(cnt x l r+31)
  six : ∀ {x l r : ℕ}, 0 < x → x ≤ 500000 → 0 < l → l ≤ r →
    1918*(r-l) ≤ 10000*(cnt x l r+63)
  seven : ∀ {x l r : ℕ}, 0 < x → x ≤ 6000000 → 0 < l → l ≤ r →
    1800*(r-l) ≤ 10000*(cnt x l r+127)
  eight : ∀ {x l r : ℕ}, 0 < x → x ≤ 20000000 → 0 < l → l ≤ r →
    1695*(r-l) ≤ 10000*(cnt x l r+255)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rates : MiddleRates := by
  constructor
  · intro x l r hx cap hl hr
    have sz := five hx (by omega)
    apply scaled (r := 2030) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
  · intro x l r hx cap hl hr
    have sz := six hx (by omega)
    apply scaled (r := 1918) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
  · intro x l r hx cap hl hr
    have sz := seven hx (by omega)
    apply scaled (r := 1800) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
  · intro x l r hx cap hl hr
    have sz := eight hx (by omega)
    apply scaled (r := 1695) hx hl hr sz
    have z := sharp (s := x.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
    norm_num [penalty] at z
    linarith
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
theorem image_grid {r : ℕ} (h : Trail a n)
    (hu : 1 < u) (uv : u < v) (vb : v < b)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p.Prime ∧ p.Coprime v ∧ p ∈ Active a n b)
    (mass : ∀ t, 0 < t → t < u →
      r+b/u ≤ ((Ioo v b).filter (u*t).Coprime).card) :
    q.card*r ≤ v+u+b+2 := by
  classical
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  let s := (Ioo v b).filter u.Coprime
  let P := s.filter (fun p => Spent a n p u)
  have pvisit (p : ℕ) (hp : p ∈ P) : ∃ i, Visit a n u v i ∧ a i = p :=
    paid_visit h (by omega) cp fr nu
      (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      (mem_filter.mp hp).2
  have qvisit (p : ℕ) (hp : p ∈ q) : ∃ i, Visit a n v u i ∧ a i = p := by
    obtain ⟨up,_,co,act⟩ := hq p hp
    apply paid_visit h (by omega) cp.symm rev nv up
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp act
    obtain ⟨j,hj,e⟩ := h.least i hi v (by omega) (vb.trans_le ge) co
    exact ⟨j,hj.trans hi,e⟩
  choose! x hx ex using pvisit
  choose! y hy ey using qvisit
  let F := fun p => if p ∈ P then a (x p+2) else p
  let W := s ×ˢ q
  let L := W.filter (fun z => (F z.1).Coprime z.2)
  let M := W.filter (fun z => z.1.Coprime (a (y z.2+2)))
  let G := (L ∩ M).filter (fun z => z.1 ∈ P)
  let T := (L ∩ M).filter (fun z => z.1 ∉ P)
  let D := fun z : ℕ × ℕ => (x z.1,y z.2)
  have hxg (z : ℕ × ℕ) (hz : z ∈ G) : (a (D z).1,a (D z).2) = z := by
    obtain ⟨hz,p⟩ := mem_filter.mp hz
    exact Prod.ext (ex _ p) (ey _
      (mem_product.mp (mem_filter.mp (mem_inter.mp hz).1).1).2)
  have inj : Set.InjOn D G := by
    intro z hz w hw eq
    rw [← hxg z hz,← hxg w hw,eq]
  have paid := combined_budget h uv (G.image D) (by
    intro z hz
    obtain ⟨z,hgz,rfl⟩ := mem_image.mp hz
    obtain ⟨hz,p⟩ := mem_filter.mp hgz
    obtain ⟨l,m⟩ := mem_inter.mp hz
    obtain ⟨w,co⟩ := mem_filter.mp l
    have zq := (mem_product.mp w).2
    refine ⟨hx _ p,hy _ zq,?_,?_⟩
    · change (a (x z.1)).Coprime (a (y z.2+2))
      rw [ex _ p]
      exact (mem_filter.mp m).2
    change (a (y z.2)).Coprime (a (x z.1+2))
    rw [ey _ zq]
    simpa only [F,if_pos p] using co.symm) vb (by omega) ∅
    (by simp) (T.image Prod.swap) (by
      intro z hz
      obtain ⟨z,ht,rfl⟩ := mem_image.mp hz
      obtain ⟨hz,no⟩ := mem_filter.mp ht
      obtain ⟨w,co⟩ := mem_filter.mp (mem_inter.mp hz).1
      obtain ⟨sz,qz⟩ := mem_product.mp w
      obtain ⟨win,cu⟩ := mem_filter.mp sz
      obtain ⟨lo,hi⟩ := mem_Ioo.mp win
      obtain ⟨up,_,_,act⟩ := hq _ qz
      obtain ⟨i,lt,eq,ge⟩ := mem_active.mp act
      exact ⟨up,lo.le,hi,cu.symm,fun e => no (mem_filter.mpr ⟨sz,e⟩),
        by change z.2.Coprime z.1
           simpa only [F,if_neg no] using co.symm,
        i,lt,eq,hi.trans_le ge⟩)
  rw [card_image_of_injOn inj,card_image_of_injective _ Prod.swap_injective]
    at paid
  have split : G.card+T.card = (L ∩ M).card :=
    card_filter_add_card_filter_not (s := L ∩ M) (fun z => z.1 ∈ P)
  have uniq {r s : ℕ} (hr : r < n) (hs : s < n)
      (e : a r = a s) (f : a (r+1) = a (s+1)) :
      r = s := by
    rcases lt_trichotomy r s with lt | eq | gt
    · exact (h.fresh s hs ⟨r,lt,Or.inl ⟨e,f⟩⟩).elim
    · exact eq
    exact (h.fresh r hr ⟨s,gt,Or.inl ⟨e.symm,f.symm⟩⟩).elim
  have fi : Set.InjOn F s := by
    intro i hi j hj eq
    have li := (mem_Ioo.mp (mem_filter.mp hi).1).1
    have lj := (mem_Ioo.mp (mem_filter.mp hj).1).1
    unfold F at eq
    split_ifs at eq with l r r
    · have a1 := hx i l
      have a2 := hx j r
      have same := uniq a1.1 a2.1 (a1.2.1.trans a2.2.1.symm) eq
      exact (ex i l).symm.trans ((congrArg a (Nat.add_right_cancel same)).trans
        (ex j r))
    · have := (hx i l).2.2.2
      omega
    · have := (hx j r).2.2.2
      omega
    exact eq
  have each0 (p : ℕ) (hp : p ∈ q) :
      s.card ≤ (s.filter fun i => (F i).Coprime p).card + b/u := by
    let bad := s.filter fun i => ¬ (F i).Coprime p
    have sub : bad.image F ⊆ (Icc 1 (b/u)).image (p * ·) := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,no⟩ := mem_filter.mp hi
      obtain ⟨up,pr,_⟩ := hq p hp
      have pos : 0 < F i ∧ F i < b := by
        unfold F
        split
        · rename_i yes
          exact ⟨h.pos _,(hx i yes).2.2.2.trans vb⟩
        obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp hi).1
        exact ⟨by omega,r⟩
      have dv : p ∣ F i := by
        by_contra nd
        exact no (pr.coprime_iff_not_dvd.mpr nd).symm
      obtain ⟨j,e⟩ := dv
      have jp : 0 < j := Nat.pos_of_ne_zero (by
        rintro rfl
        simp at e
        omega)
      have bound : j*u ≤ b := by
        rw [mul_comm]
        exact (Nat.mul_le_mul_right j up.le).trans (by omega)
      have ju := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr bound
      exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨jp,ju⟩,e.symm⟩
    have le := (card_le_card sub).trans card_image_le
    rw [card_image_of_injOn (fi.mono (filter_subset _ _)),Nat.card_Icc] at le
    have eq := card_filter_add_card_filter_not (s := s)
      (fun i => (F i).Coprime p)
    rw [Nat.add_sub_cancel] at le
    exact eq.ge.trans (Nat.add_le_add_left le _)
  have ll : s.card*q.card ≤ L.card + q.card*(b/u) := by
    have le := sum_le_sum each0
    rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      mul_comm q.card s.card] at le
    unfold L W
    simp only [card_filter,sum_product] at le ⊢
    rw [sum_comm]
    exact le
  have mm : q.card*(r+b/u) ≤ M.card := by
    have each (p : ℕ) (hp : p ∈ q) :
        r+b/u ≤ (s.filter fun w => w.Coprime (a (y p+2))).card := by
      apply (mass _ (h.pos _) (hy p hp).2.2.2).trans
      apply card_le_card
      intro w hw
      obtain ⟨win,co⟩ := mem_filter.mp hw
      obtain ⟨c,d⟩ := Nat.coprime_mul_iff_left.mp co
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨win,c⟩,d.symm⟩
    have le := sum_le_sum each
    rw [sum_const,smul_eq_mul] at le
    unfold M W
    simp only [card_filter,sum_product] at le ⊢
    rw [sum_comm]
    exact le
  have sub : L ∪ M ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound := card_le_card sub
  unfold W at bound
  rw [card_product] at bound
  have union := card_union_add_card_inter L M
  rw [mul_add] at mm
  clear * - paid split ll mm bound union
  omega
end RatioBridge
namespace RatioBridge.Image
open Finset
theorem composite_cap {a : ℕ → ℕ} {n u v : ℕ} {q : Finset ℕ}
    (h : Trail a n) (hu : 325 ≤ u) (su : u ≤ 399)
    (lo : 3952 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p.Prime ∧ p.Coprime v ∧
      p ∈ Active a n ((43*v+24)/25)) : q.card ≤ 24 := by
  let b := (43*v+24)/25
  let r := (1130*v+9999)/10000
  have bd : b/u ≤ b/325 := Nat.div_le_div_left hu (by decide)
  have bill := image_grid (r := r) h (by omega) (by omega)
    (by unfold b; omega : v < b) cp fr nu nv hq (by
      intro t ht tu
      have small : u*t ≤ 500000 :=
        (Nat.mul_le_mul su (tu.le.trans su)).trans (by decide)
      have est := rates.six (Nat.mul_pos (by omega : 0 < u) ht) small
        (by omega : 0 < v+1) (by unfold b; omega : v+1 ≤ b)
      unfold cnt at est
      rw [show Ioo v b = Ico (v+1) b by ext; simp]
      unfold r b at *
      omega)
  by_contra! big
  have := Nat.mul_le_mul_right r (show 25 ≤ q.card by omega)
  unfold r b at *
  omega
variable {a : ℕ → ℕ} {n u v b : ℕ}
theorem composite_clash {p : ℕ}
    (h : Trail a n) (hu : 325 ≤ u) (su : u ≤ 399)
    (lo : 3952 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 161*((Pool u (2*u)).card-39))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-7) ≤ 4*u+667) : False := by
  classical
  let m := (43*v+24)/25
  let S := Pool u (2*u)
  let Q := S.filter (· ∈ Active a n m)
  let R := S.filter (· ∉ Active a n m)
  have prime (y : ℕ) (hy : y ∈ S) : u < y ∧ y < 2*u ∧ y.Prime := by
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    exact ⟨(mem_Ioo.mp hy).1,(mem_Ioo.mp hy).2,pr⟩
  have few := composite_cap (q := Q.filter v.Coprime) h (by omega) su
    lo hi cp fr nu nv (by
      intro y hy
      obtain ⟨hy,co⟩ := mem_filter.mp hy
      obtain ⟨hy,act⟩ := mem_filter.mp hy
      exact ⟨(prime y hy).1,(prime y hy).2.2,co.symm,act⟩)
  have div := prime_loss (s := Q) (by decide : 1 < 200) (by omega : 0 < v)
    (by omega : v < 200^(1+1)) (by
      intro y hy
      obtain ⟨l,_,pr⟩ := prime y (mem_filter.mp hy).1
      exact ⟨by omega,pr⟩)
  have tot := card_filter_add_card_filter_not (s := Q) v.Coprime
  have split : Q.card+R.card = S.card :=
    card_filter_add_card_filter_not (s := S) (· ∈ Active a n m)
  change 4*u+667 < 161*(S.card-39) at quota
  have many : 7 < R.card := by omega
  let A := Rows a n u b
  have force (l : ℕ) (ul : u ≤ l) (D : Finset ℕ) (dr : D ⊆ R)
      (gt : ∀ y ∈ D, l < y) (num : 7 < D.card) : ∃ t ∈ A, l < t := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
    have lt := (prime w (mem_filter.mp (dr hw)).1).2.1
    have le := gt w hw
    have stock : Stock D l (l+1) (2*u) (400000000000000000) 7 := by
      refine ⟨?_,by omega,by omega,by omega,
        le_trans (by decide : 400000000000000000 ≤ 200^8)
          (Nat.pow_le_pow_left (by omega) _),?_⟩
      · intro y hy
        exact ⟨gt y hy,(prime y (mem_filter.mp (dr hy)).1).2⟩
      exact num.trans_le (card_le_card (fun y hy =>
        mem_filter.mpr ⟨hy,gt y hy⟩))
    have cost : D.card ≤ 2*(Rows a n l b).card + 7 := by
      rcases full with f|f
      · exact (two_rows h f hp stock high).2
      exact (two_rows h f stock hp high).1
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n l b).card by omega)
    obtain ⟨act,up⟩ := mem_filter.mp ht
    exact ⟨t,mem_filter.mpr ⟨act,by omega⟩,up⟩
  obtain ⟨x,hx,_⟩ := force u le_rfl R (fun _ h => h)
    (fun y hy => (prime y (mem_filter.mp hy).1).1) many
  have ne : A.Nonempty := ⟨x,hx⟩
  let z := A.max' ne
  have za : z ∈ Active a n b := (mem_filter.mp (max'_mem A ne)).1
  let D := R.filter (z < ·)
  have tail : D.card ≤ 7 := by
    by_contra! bad
    obtain ⟨t,ht,gt⟩ := force z
      (Nat.le_of_lt (mem_filter.mp (max'_mem A ne)).2)
      D (filter_subset _ _) (fun y hy => (mem_filter.mp hy).2) bad
    exact gt.not_ge (le_max' A t ht)
  let P := R.filter (fun y => ¬ z < y)
  have part : D.card+P.card = R.card :=
    card_filter_add_card_filter_not (s := R) (z < ·)
  have pay := loss z za P (by
    intro y hy
    obtain ⟨hy,le⟩ := mem_filter.mp hy
    obtain ⟨hy,no⟩ := mem_filter.mp hy
    obtain ⟨uy,lt,pr⟩ := prime y hy
    have ne : y ≠ z := fun e => no (e.symm ▸ nested
      (by unfold m; omega : m ≤ b) za)
    exact ⟨by omega,pr,by omega,by omega,no⟩)
  have top := hp.cap
  have zb := below z za
  have uz : u+1 ≤ z := (mem_filter.mp (max'_mem A ne)).2
  have den := rates.five (by omega : 0 < z) (by omega)
    (by omega : 0 < p+1) (by omega : p+1 ≤ b)
  have bill := Nat.mul_le_mul (by omega : 161 ≤ cnt z (p+1) b)
    (by omega : S.card-39 ≤ P.card-7)
  exact quota.not_ge (bill.trans pay)
structure Parts (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  composite_clash {p b : ℕ}
    (h : Trail a n) (hu : 325 ≤ u) (su : u ≤ 399)
    (lo : 3952 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 161*((Pool u (2*u)).card-39))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-7) ≤ 4*u+667) : False
  missing_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 200^(7+1))
    (miss : ∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-7) ≤ 4*u+667
theorem composite_end {a : ℕ → ℕ} {n u v d p z : ℕ}
    (parts : Parts a n u v)
    (low : 325 ≤ u) (su : u ≤ 399) (lv : 3952 ≤ v) (hi : v ≤ 12500)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (dy : 80*v+43000 ≤ 1000*(Pool v (2*v)).card)
    (quota : 4*u+667 < 161*((Pool u (2*u)).card-39))
    (pr : p.Prime) (wide : 172*v ≤ 100*p)
    (cut : 100*p+24*v ≤ 100*(z+1)) (tail : 5 ≤ (Pool z (2*v)).card)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  have lo : 1000 ≤ v := by omega
  have hu : 0 < u := by omega
  have uv : u < v := by omega
  have pow : 400000000000000000 ≤ v^(4+1) :=
    le_trans (by decide : 400000000000000000 ≤ 3952^(4+1))
      (Nat.pow_le_pow_left lv _)
  obtain ⟨b,zb,hp,bw,sz⟩ := reserve_far (by omega : v ≤ z)
    tail (by omega) le_rfl pow (by omega)
  have many : 80*v+38000 ≤ 1000*(Pool v b).card := by omega
  have h0 : Trail a n ∧ u.Coprime v ∧ ¬ Spent a n u v ∧
      (FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u)) := by
    rcases bl with bl|bl
    · obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
      exact ⟨h,cp,fr,.inl ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
        fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
    refine ⟨h,cp.symm,?_,.inr ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
      fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  obtain ⟨h,cp,fr,full⟩ := h0
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have below := free_roof h hu uv cp.symm rev hp.width lo hp.cap many
  have base (t : ℕ) (ht : t ∈ Active a n (2*v)) : t < 2*v :=
    (below t (nested hp.cap ht)).trans_le hp.cap
  have size : (Active a n (2*v)).card ≤ 2*v := by
    have sub : Active a n (2*v) ⊆ range (2*v) :=
      fun t ht => mem_range.mpr (base t ht)
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ (2*v)*(2*v) := by
    apply (sum_le_sum (fun t ht => (base t ht).le)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have high : ∀ i ≤ n, a i < Roof (2*v) := by
    intro i hi
    cases i with
    | zero => rw [h.start]; unfold Roof; omega
    | succ i => exact height h (by omega) base _ _ size mass i hi
  have htop : ∀ i ≤ n, a i < 400000000000000000 := by
    intro i lt
    apply (high i lt).trans_le
    calc
      _ ≤ Roof (2*12500) := by unfold Roof; gcongr
      _ ≤ 400000000000000000 := by decide
  have ne : a n ≠ u ∧ a n ≠ v := by
    rcases bl with bl|bl
    · obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
      have := Nat.mul_le_mul_right u hd
      refine ⟨by omega,fun e => ?_⟩
      have dv : u ∣ v := ⟨d,by rw [← e,an,mul_comm]⟩
      have := cp.gcd_eq_one
      rw [Nat.gcd_eq_left dv] at this
      omega
    obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
    have := Nat.mul_le_mul_right v hd
    omega
  apply parts.composite_clash h low su lv hi cp fr ne.1 ne.2 hp htop
    full below wide (by omega) quota
  intro t ht P miss
  exact parts.missing_bill h (by omega) hu (by omega) (by omega)
    cp.symm rev num pr (by omega) (by omega) (by omega) ht
    (fun i li => (htop i li).trans_le (by decide)) miss
end RatioBridge.Image
namespace RatioBridge.Composite
open Finset
theorem composite_cap {a : ℕ → ℕ} {n u v : ℕ} {q : Finset ℕ}
    (h : Trail a n) (hu : 200 ≤ u) (su : u ≤ 700)
    (lo : 3600 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p.Prime ∧ p.Coprime v ∧
      p ∈ Active a n ((43*v+24)/25)) : q.card ≤ 31 := by
  let b := (43*v+24)/25
  let r := (1204*v+9999)/10000
  have cap : b ≤ u^(1+1) :=
    le_trans (by unfold b; omega : b ≤ 200^(1+1))
      (Nat.pow_le_pow_left hu _)
  have bill := composite_grid (r := r) h (by omega) (by omega)
    (by unfold b; omega : v < b) cap cp fr nu nv hq (by
      intro t ht tu
      have small : u*t ≤ 500000 :=
        (Nat.mul_le_mul su (tu.le.trans su)).trans (by decide)
      have est := rates.six (Nat.mul_pos (by omega : 0 < u) ht) small
        (by omega : 0 < v+1) (by unfold b; omega : v+1 ≤ b)
      unfold cnt at est
      rw [show Ioo v b = Ico (v+1) b by ext; simp]
      unfold r b at *
      omega)
  by_contra! big
  have := Nat.mul_le_mul_right r (show 32 ≤ q.card by omega)
  unfold r b at *
  omega
variable {a : ℕ → ℕ} {n u v b : ℕ}
theorem composite_clash {p : ℕ}
    (h : Trail a n) (hu : 400 ≤ u) (su : u ≤ 700)
    (lo : 3600 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 145*((Pool u (2*u)).card-44))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-6) ≤ 4*u+667) : False := by
  classical
  let m := (43*v+24)/25
  let S := Pool u (2*u)
  let Q := S.filter (· ∈ Active a n m)
  let R := S.filter (· ∉ Active a n m)
  have prime (y : ℕ) (hy : y ∈ S) : u < y ∧ y < 2*u ∧ y.Prime := by
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    exact ⟨(mem_Ioo.mp hy).1,(mem_Ioo.mp hy).2,pr⟩
  have few := composite_cap (q := Q.filter v.Coprime) h (by omega) su
    lo hi cp fr nu nv (by
      intro y hy
      obtain ⟨hy,co⟩ := mem_filter.mp hy
      obtain ⟨hy,act⟩ := mem_filter.mp hy
      exact ⟨(prime y hy).1,(prime y hy).2.2,co.symm,act⟩)
  have div := prime_loss (s := Q) (by decide : 1 < 400) (by omega : 0 < v)
    (by omega : v < 400^(1+1)) (by
      intro y hy
      obtain ⟨l,_,pr⟩ := prime y (mem_filter.mp hy).1
      exact ⟨by omega,pr⟩)
  have tot := card_filter_add_card_filter_not (s := Q) v.Coprime
  have split : Q.card+R.card = S.card :=
    card_filter_add_card_filter_not (s := S) (· ∈ Active a n m)
  change 4*u+667 < 145*(S.card-44) at quota
  have many : 6 < R.card := by omega
  let A := Rows a n u b
  have force (l : ℕ) (ul : u ≤ l) (D : Finset ℕ) (dr : D ⊆ R)
      (gt : ∀ y ∈ D, l < y) (num : 6 < D.card) : ∃ t ∈ A, l < t := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
    have lt := (prime w (mem_filter.mp (dr hw)).1).2.1
    have le := gt w hw
    have stock : Stock D l (l+1) (2*u) (400000000000000000) 6 := by
      refine ⟨?_,by omega,by omega,by omega,
        le_trans (by decide : 400000000000000000 ≤ 400^7)
          (Nat.pow_le_pow_left (by omega) _),?_⟩
      · intro y hy
        exact ⟨gt y hy,(prime y (mem_filter.mp (dr hy)).1).2⟩
      exact num.trans_le (card_le_card (fun y hy =>
        mem_filter.mpr ⟨hy,gt y hy⟩))
    have cost : D.card ≤ 2*(Rows a n l b).card + 6 := by
      rcases full with f|f
      · exact (two_rows h f hp stock high).2
      exact (two_rows h f stock hp high).1
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n l b).card by omega)
    obtain ⟨act,up⟩ := mem_filter.mp ht
    exact ⟨t,mem_filter.mpr ⟨act,by omega⟩,up⟩
  obtain ⟨x,hx,_⟩ := force u le_rfl R (fun _ h => h)
    (fun y hy => (prime y (mem_filter.mp hy).1).1) many
  have ne : A.Nonempty := ⟨x,hx⟩
  let z := A.max' ne
  have za : z ∈ Active a n b := (mem_filter.mp (max'_mem A ne)).1
  let D := R.filter (z < ·)
  have tail : D.card ≤ 6 := by
    by_contra! bad
    obtain ⟨t,ht,gt⟩ := force z
      (Nat.le_of_lt (mem_filter.mp (max'_mem A ne)).2)
      D (filter_subset _ _) (fun y hy => (mem_filter.mp hy).2) bad
    exact gt.not_ge (le_max' A t ht)
  let P := R.filter (fun y => ¬ z < y)
  have part : D.card+P.card = R.card :=
    card_filter_add_card_filter_not (s := R) (z < ·)
  have pay := loss z za P (by
    intro y hy
    obtain ⟨hy,le⟩ := mem_filter.mp hy
    obtain ⟨hy,no⟩ := mem_filter.mp hy
    obtain ⟨uy,lt,pr⟩ := prime y hy
    have ne : y ≠ z := fun e => no (e.symm ▸ nested
      (by unfold m; omega : m ≤ b) za)
    exact ⟨by omega,pr,by omega,by omega,no⟩)
  have top := hp.cap
  have zb := below z za
  have uz : u+1 ≤ z := (mem_filter.mp (max'_mem A ne)).2
  have den := rates.five (by omega : 0 < z) (by omega)
    (by omega : 0 < p+1) (by omega : p+1 ≤ b)
  have bill := Nat.mul_le_mul (by omega : 145 ≤ cnt z (p+1) b)
    (by omega : S.card-44 ≤ P.card-6)
  exact quota.not_ge (bill.trans pay)
structure Parts (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  composite_clash {p b : ℕ}
    (h : Trail a n) (hu : 400 ≤ u) (su : u ≤ 700)
    (lo : 3600 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 145*((Pool u (2*u)).card-44))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-6) ≤ 4*u+667) : False
  missing_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 400^(6+1))
    (miss : ∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-6) ≤ 4*u+667
theorem composite_end {a : ℕ → ℕ} {n u v d p z : ℕ}
    (parts : Parts a n u v)
    (low : 400 ≤ u) (su : u ≤ 700) (lv : 3600 ≤ v) (hi : v ≤ 12500)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (dy : 80*v+43000 ≤ 1000*(Pool v (2*v)).card)
    (quota : 4*u+667 < 145*((Pool u (2*u)).card-44))
    (pr : p.Prime) (wide : 172*v ≤ 100*p)
    (cut : 100*p+24*v ≤ 100*(z+1)) (tail : 5 ≤ (Pool z (2*v)).card)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  have lo : 1000 ≤ v := by omega
  have hu : 0 < u := by omega
  have uv : u < v := by omega
  have pow : 400000000000000000 ≤ v^(4+1) :=
    le_trans (by decide : 400000000000000000 ≤ 3600^(4+1))
      (Nat.pow_le_pow_left lv _)
  obtain ⟨b,zb,hp,bw,sz⟩ := reserve_far (by omega : v ≤ z)
    tail (by omega) le_rfl pow (by omega)
  have many : 80*v+38000 ≤ 1000*(Pool v b).card := by omega
  have h0 : Trail a n ∧ u.Coprime v ∧ ¬ Spent a n u v ∧
      (FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u)) := by
    rcases bl with bl|bl
    · obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
      exact ⟨h,cp,fr,.inl ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
        fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
    refine ⟨h,cp.symm,?_,.inr ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
      fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  obtain ⟨h,cp,fr,full⟩ := h0
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have below := free_roof h hu uv cp.symm rev hp.width lo hp.cap many
  have base (t : ℕ) (ht : t ∈ Active a n (2*v)) : t < 2*v :=
    (below t (nested hp.cap ht)).trans_le hp.cap
  have size : (Active a n (2*v)).card ≤ 2*v := by
    have sub : Active a n (2*v) ⊆ range (2*v) :=
      fun t ht => mem_range.mpr (base t ht)
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ (2*v)*(2*v) := by
    apply (sum_le_sum (fun t ht => (base t ht).le)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have high : ∀ i ≤ n, a i < Roof (2*v) := by
    intro i hi
    cases i with
    | zero => rw [h.start]; unfold Roof; omega
    | succ i => exact height h (by omega) base _ _ size mass i hi
  have htop : ∀ i ≤ n, a i < 400000000000000000 := by
    intro i lt
    apply (high i lt).trans_le
    calc
      _ ≤ Roof (2*12500) := by unfold Roof; gcongr
      _ ≤ 400000000000000000 := by decide
  have ne : a n ≠ u ∧ a n ≠ v := by
    rcases bl with bl|bl
    · obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
      have := Nat.mul_le_mul_right u hd
      refine ⟨by omega,fun e => ?_⟩
      have dv : u ∣ v := ⟨d,by rw [← e,an,mul_comm]⟩
      have := cp.gcd_eq_one
      rw [Nat.gcd_eq_left dv] at this
      omega
    obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
    have := Nat.mul_le_mul_right v hd
    omega
  apply parts.composite_clash h low su lv hi cp fr ne.1 ne.2 hp htop
    full below wide (by omega) quota
  intro t ht P miss
  exact parts.missing_bill h (by omega) hu (by omega) (by omega)
    cp.symm rev num pr (by omega) (by omega) (by omega) ht
    (fun i li => (htop i li).trans_le (by decide)) miss
end RatioBridge.Composite
namespace RatioBridge.Upper
open Finset
theorem composite_cap {a : ℕ → ℕ} {n u v : ℕ} {q : Finset ℕ}
    (h : Trail a n) (hu : 200 ≤ u) (su : u ≤ 999)
    (lo : 3352 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p.Prime ∧ p.Coprime v ∧
      p ∈ Active a n ((43*v+24)/25)) : q.card ≤ 42 := by
  let b := (43*v+24)/25
  let r := (915*v+9999)/10000
  have cap : b ≤ u^(1+1) :=
    le_trans (by unfold b; omega : b ≤ 200^(1+1))
      (Nat.pow_le_pow_left hu _)
  have bill := composite_grid (r := r) h (by omega) (by omega)
    (by unfold b; omega : v < b) cap cp fr nu nv hq (by
      intro t ht tu
      have small : u*t ≤ 6000000 :=
        (Nat.mul_le_mul su (tu.le.trans su)).trans (by decide)
      have est := rates.seven (Nat.mul_pos (by omega : 0 < u) ht) small
        (by omega : 0 < v+1) (by unfold b; omega : v+1 ≤ b)
      unfold cnt at est
      rw [show Ioo v b = Ico (v+1) b by ext; simp]
      unfold r b at *
      omega)
  by_contra! big
  have := Nat.mul_le_mul_right r (show 43 ≤ q.card by omega)
  unfold r b at *
  omega
variable {a : ℕ → ℕ} {n u v b : ℕ}
theorem composite_clash {p : ℕ}
    (h : Trail a n) (hu : 400 ≤ u) (su : u ≤ 999)
    (lo : 3352 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 132*((Pool u (2*u)).card-55))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-6) ≤ 4*u+667) : False := by
  classical
  let m := (43*v+24)/25
  let S := Pool u (2*u)
  let Q := S.filter (· ∈ Active a n m)
  let R := S.filter (· ∉ Active a n m)
  have prime (y : ℕ) (hy : y ∈ S) : u < y ∧ y < 2*u ∧ y.Prime := by
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    exact ⟨(mem_Ioo.mp hy).1,(mem_Ioo.mp hy).2,pr⟩
  have few := composite_cap (q := Q.filter v.Coprime) h (by omega) su
    lo hi cp fr nu nv (by
      intro y hy
      obtain ⟨hy,co⟩ := mem_filter.mp hy
      obtain ⟨hy,act⟩ := mem_filter.mp hy
      exact ⟨(prime y hy).1,(prime y hy).2.2,co.symm,act⟩)
  have div := prime_loss (s := Q) (by decide : 1 < 400) (by omega : 0 < v)
    (by omega : v < 400^(1+1)) (by
      intro y hy
      obtain ⟨l,_,pr⟩ := prime y (mem_filter.mp hy).1
      exact ⟨by omega,pr⟩)
  have tot := card_filter_add_card_filter_not (s := Q) v.Coprime
  have split : Q.card+R.card = S.card :=
    card_filter_add_card_filter_not (s := S) (· ∈ Active a n m)
  change 4*u+667 < 132*(S.card-55) at quota
  have many : 6 < R.card := by omega
  let A := Rows a n u b
  have force (l : ℕ) (ul : u ≤ l) (D : Finset ℕ) (dr : D ⊆ R)
      (gt : ∀ y ∈ D, l < y) (num : 6 < D.card) : ∃ t ∈ A, l < t := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
    have lt := (prime w (mem_filter.mp (dr hw)).1).2.1
    have le := gt w hw
    have stock : Stock D l (l+1) (2*u) (400000000000000000) 6 := by
      refine ⟨?_,by omega,by omega,by omega,
        le_trans (by decide : 400000000000000000 ≤ 400^7)
          (Nat.pow_le_pow_left (by omega) _),?_⟩
      · intro y hy
        exact ⟨gt y hy,(prime y (mem_filter.mp (dr hy)).1).2⟩
      exact num.trans_le (card_le_card (fun y hy =>
        mem_filter.mpr ⟨hy,gt y hy⟩))
    have cost : D.card ≤ 2*(Rows a n l b).card + 6 := by
      rcases full with f|f
      · exact (two_rows h f hp stock high).2
      exact (two_rows h f stock hp high).1
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n l b).card by omega)
    obtain ⟨act,up⟩ := mem_filter.mp ht
    exact ⟨t,mem_filter.mpr ⟨act,by omega⟩,up⟩
  obtain ⟨x,hx,_⟩ := force u le_rfl R (fun _ h => h)
    (fun y hy => (prime y (mem_filter.mp hy).1).1) many
  have ne : A.Nonempty := ⟨x,hx⟩
  let z := A.max' ne
  have za : z ∈ Active a n b := (mem_filter.mp (max'_mem A ne)).1
  let D := R.filter (z < ·)
  have tail : D.card ≤ 6 := by
    by_contra! bad
    obtain ⟨t,ht,gt⟩ := force z
      (Nat.le_of_lt (mem_filter.mp (max'_mem A ne)).2)
      D (filter_subset _ _) (fun y hy => (mem_filter.mp hy).2) bad
    exact gt.not_ge (le_max' A t ht)
  let P := R.filter (fun y => ¬ z < y)
  have part : D.card+P.card = R.card :=
    card_filter_add_card_filter_not (s := R) (z < ·)
  have pay := loss z za P (by
    intro y hy
    obtain ⟨hy,le⟩ := mem_filter.mp hy
    obtain ⟨hy,no⟩ := mem_filter.mp hy
    obtain ⟨uy,lt,pr⟩ := prime y hy
    have ne : y ≠ z := fun e => no (e.symm ▸ nested
      (by unfold m; omega : m ≤ b) za)
    exact ⟨by omega,pr,by omega,by omega,no⟩)
  have top := hp.cap
  have zb := below z za
  have uz : u+1 ≤ z := (mem_filter.mp (max'_mem A ne)).2
  have den := rates.five (by omega : 0 < z) (by omega)
    (by omega : 0 < p+1) (by omega : p+1 ≤ b)
  have bill := Nat.mul_le_mul (by omega : 132 ≤ cnt z (p+1) b)
    (by omega : S.card-55 ≤ P.card-6)
  exact quota.not_ge (bill.trans pay)
structure Parts (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  composite_clash {p b : ℕ}
    (h : Trail a n) (hu : 400 ≤ u) (su : u ≤ 999)
    (lo : 3352 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 132*((Pool u (2*u)).card-55))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-6) ≤ 4*u+667) : False
  missing_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 400^(6+1))
    (miss : ∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-6) ≤ 4*u+667
theorem composite_end {a : ℕ → ℕ} {n u v d p z : ℕ}
    (parts : Parts a n u v)
    (low : 400 ≤ u) (su : u ≤ 999) (lv : 3352 ≤ v) (hi : v ≤ 12500)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (dy : 80*v+43000 ≤ 1000*(Pool v (2*v)).card)
    (quota : 4*u+667 < 132*((Pool u (2*u)).card-55))
    (pr : p.Prime) (wide : 172*v ≤ 100*p)
    (cut : 100*p+24*v ≤ 100*(z+1)) (tail : 5 ≤ (Pool z (2*v)).card)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  have lo : 1000 ≤ v := by omega
  have hu : 0 < u := by omega
  have uv : u < v := by omega
  have pow : 400000000000000000 ≤ v^(4+1) :=
    le_trans (by decide : 400000000000000000 ≤ 3352^(4+1))
      (Nat.pow_le_pow_left lv _)
  obtain ⟨b,zb,hp,bw,sz⟩ := reserve_far (by omega : v ≤ z)
    tail (by omega) le_rfl pow (by omega)
  have many : 80*v+38000 ≤ 1000*(Pool v b).card := by omega
  have h0 : Trail a n ∧ u.Coprime v ∧ ¬ Spent a n u v ∧
      (FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u)) := by
    rcases bl with bl|bl
    · obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
      exact ⟨h,cp,fr,.inl ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
        fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
    refine ⟨h,cp.symm,?_,.inr ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
      fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  obtain ⟨h,cp,fr,full⟩ := h0
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have below := free_roof h hu uv cp.symm rev hp.width lo hp.cap many
  have base (t : ℕ) (ht : t ∈ Active a n (2*v)) : t < 2*v :=
    (below t (nested hp.cap ht)).trans_le hp.cap
  have size : (Active a n (2*v)).card ≤ 2*v := by
    have sub : Active a n (2*v) ⊆ range (2*v) :=
      fun t ht => mem_range.mpr (base t ht)
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ (2*v)*(2*v) := by
    apply (sum_le_sum (fun t ht => (base t ht).le)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have high : ∀ i ≤ n, a i < Roof (2*v) := by
    intro i hi
    cases i with
    | zero => rw [h.start]; unfold Roof; omega
    | succ i => exact height h (by omega) base _ _ size mass i hi
  have htop : ∀ i ≤ n, a i < 400000000000000000 := by
    intro i lt
    apply (high i lt).trans_le
    calc
      _ ≤ Roof (2*12500) := by unfold Roof; gcongr
      _ ≤ 400000000000000000 := by decide
  have ne : a n ≠ u ∧ a n ≠ v := by
    rcases bl with bl|bl
    · obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
      have := Nat.mul_le_mul_right u hd
      refine ⟨by omega,fun e => ?_⟩
      have dv : u ∣ v := ⟨d,by rw [← e,an,mul_comm]⟩
      have := cp.gcd_eq_one
      rw [Nat.gcd_eq_left dv] at this
      omega
    obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
    have := Nat.mul_le_mul_right v hd
    omega
  apply parts.composite_clash h low su lv hi cp fr ne.1 ne.2 hp htop
    full below wide (by omega) quota
  intro t ht P miss
  exact parts.missing_bill h (by omega) hu (by omega) (by omega)
    cp.symm rev num pr (by omega) (by omega) (by omega) ht
    (fun i li => (htop i li).trans_le (by decide)) miss
end RatioBridge.Upper
namespace RatioBridge
namespace Image
open Finset
structure Bill (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  missing_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 200^(7+1))
    (miss : ∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-7) ≤ 4*u+667
theorem close (bill : ∀ a n u v, Bill a n u v) :
    Away 325 399 3952 12500 := by
  intro a n d u v low su lv hi uv bl
  obtain ⟨⟨p,z,pr,wide,cut,tail⟩,num,dy,i,c,r⟩ :=
    middle_counts (u := u) (by omega) (by omega) (by omega) hi
  have base : 400 ≤ u ∨ u ≤ 399 := by omega
  apply composite_end _ (by omega) su lv hi num dy (i su) pr wide cut tail bl
  exact ⟨composite_clash,(bill a n u v).missing_bill⟩
end Image
namespace Composite
open Finset
structure Bill (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  missing_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 400^(6+1))
    (miss : ∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-6) ≤ 4*u+667
theorem close (bill : ∀ a n u v, Bill a n u v) :
    Away 400 700 3600 12500 := by
  intro a n d u v low su lv hi uv bl
  obtain ⟨⟨p,z,pr,wide,cut,tail⟩,num,dy,i,c,r⟩ :=
    middle_counts (u := u) (by omega) (by omega) (by omega) hi
  have base : 400 ≤ u ∨ u ≤ 399 := by omega
  apply composite_end _ (by omega) su lv hi num dy
    (c low su) pr wide cut tail bl
  exact ⟨composite_clash,(bill a n u v).missing_bill⟩
end Composite
namespace Upper
open Finset
structure Bill (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  missing_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 400^(6+1))
    (miss : ∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-6) ≤ 4*u+667
theorem close (bill : ∀ a n u v, Bill a n u v) :
    Away 701 999 3352 12500 := by
  intro a n d u v low su lv hi uv bl
  obtain ⟨⟨p,z,pr,wide,cut,tail⟩,num,dy,i,c,r⟩ :=
    middle_counts (u := u) (by omega) (by omega) (by omega) hi
  have base : 400 ≤ u ∨ u ≤ 399 := by omega
  apply composite_end _ (by omega) su lv hi num dy (r low) pr wide cut tail bl
  exact ⟨composite_clash,(bill a n u v).missing_bill⟩
end Upper
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
theorem at_any_cut {P : Finset ℕ} (h : Trail a n)
    (le : v ≤ b)
    (hp : ∀ p ∈ P, 0 < p ∧ p < t ∧ p < v ∧ p ∉ Active a n v) :
    (∑ x ∈ (Active a n t).filter (b ≤ ·), (P.filter x.Coprime).card)
      ≤ (debt a n v b).card := by
  let xs := (Active a n t).filter (b ≤ ·)
  let pairs := (xs ×ˢ P).filter fun z => z.1.Coprime z.2
  have use : pairs ⊆ (debt a n v b).image
      (fun i => (a i,a (i+1))) := by
    rintro ⟨z,p⟩ hz
    obtain ⟨mem,cp⟩ := mem_filter.mp hz
    obtain ⟨mem,pp⟩ := mem_product.mp mem
    obtain ⟨pos,lt,pv,miss⟩ := hp p pp
    obtain ⟨act,lo⟩ := mem_filter.mp mem
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cop : (a i).Coprime p := eq.symm ▸ (show z.Coprime p from cp)
    obtain ⟨j,hj,edge⟩ := h.least i hi p (by omega) (lt.trans_le ge) cop
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by omega,by rw [r]; exact miss⟩,Prod.ext (l.trans eq) r⟩
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : pairs.card ≤ (debt a n v b).card :=
    (card_le_card use).trans card_image_le
  simpa only [pairs,card_filter,sum_product] using bound
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
theorem exits_small (h : Trail a n) (hv : 0 < v) (hc : u.Coprime v)
    (hf : ¬ Spent a n u v) :
    ((range n).filter fun i => a i = u).card ≤ cnt u 1 v := by
  let e := (range n).filter fun i => a i = u
  have contain : e.image (fun i => a (i+1)) ⊆ (Ico 1 v).filter u.Coprime := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have cp := h.cop i (mem_range.mp hi)
    rw [he] at cp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h.pos _,ceiling_fresh h (mem_range.mp hi)
      he hv hc hf⟩,cp⟩
  have inj : Set.InjOn (fun i => a (i+1)) e := by
    intro i hi j hj eq
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    apply no_repeat (w := u) h
      (mem_filter.mpr ⟨hi,Or.inl ei⟩) (mem_filter.mpr ⟨hj,Or.inl ej⟩)
    simpa only [other,ei,ej,ite_true] using eq
  have count := card_le_card contain
  rw [card_image_of_injOn inj] at count
  exact count
theorem touches_of {t : ℕ} (used : Spent a n p t) (ne : t ≠ p) :
    t ∈ (touches a n p).image (other a p) := by
  obtain ⟨i,hi,e⟩ := used
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,?_⟩
  · unfold Same at e; omega
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> simp [other,x,y,ne]
theorem high_prime (h : Trail a n) (pr : p.Prime)
    (pk : p < k) (kp : k ≤ 2*p) (tp : 0 < T)
    (big : 2*T < (exits a n k).card) : p ∈ Active a n T := by
  have sub : exits a n k ⊆ insert p ((touches a n p).image (other a p)) := by
    intro t ht
    by_cases eq : t = p
    · exact mem_insert.mpr (.inl eq)
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp ht
    apply mem_insert_of_mem
    apply touches_of _ eq
    have cp : p.Coprime (a i) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro div
      have pos := h.pos i
      have := Nat.le_of_dvd (show 0 < a i-p by
        have := Nat.le_of_dvd pos div
        omega) (Nat.dvd_sub div (dvd_refl p))
      omega
    obtain ⟨j,hj,edge⟩ := h.least i hi p pr.pos (pk.trans_le ge) cp.symm
    exact ⟨j,hj.trans hi,reversed edge⟩
  have le := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  have num := degree_count a n p (by
    intro i hi e f
    have := h.cop i hi
    rw [e,f] at this
    exact (pr.coprime_iff_not_dvd.mp this) (dvd_refl p))
  by_contra no
  let s := (range n).filter fun i => a i = p
  have up : s.image (fun i => a (i+1)) ⊆ Ico 1 T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨h.pos _,lt_of_not_ge fun ge =>
      no (mem_active.mpr ⟨_,mem_range.mp hi,eq,ge⟩)⟩
  have inj : Set.InjOn (fun i => a (i+1)) s := by
    intro i hi j hj eq
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    apply no_repeat (w := p) h
      (mem_filter.mpr ⟨hi,Or.inl ei⟩) (mem_filter.mpr ⟨hj,Or.inl ej⟩)
    simpa only [other,ei,ej,ite_true] using eq
  have count := card_le_card up
  rw [card_image_of_injOn inj,Nat.card_Ico] at count
  unfold s at count
  split_ifs at num <;> omega
theorem threshold {P : Finset ℕ} (h : Trail a n)
    (hu : 0 < u) (uv : u < v) (cp : v.Coprime u)
    (fr : ¬ Spent a n v u) (vb : v ≤ b) (tv : T ≤ v) (tp : 0 < T)
    (pk : ∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p < k ∧ k ≤ 2*p)
    (big : 2*T < (exits a n k).card) :
    P.card * (cnt v 1 T - (2*cnt v 1 u+1)) ≤ (debt a n v b).card := by
  let W := (Ico 1 T).filter v.Coprime
  let E := (touches a n v).image (other a v)
  let Q := W \ E
  have cap : E.card ≤ 2*cnt v 1 u+1 := by
    have num := degree_count a n v (by
      intro i hi e f
      have := h.cop i hi
      rw [e,f,Nat.coprime_self] at this
      omega)
    have := exits_small h hu cp fr
    apply card_image_le.trans
    split_ifs at num <;> omega
  have info (p : ℕ) (hp : p ∈ Q) :
      0 < p ∧ p < T ∧ p < v ∧ p ∉ Active a n v := by
    obtain ⟨hp,out⟩ := mem_sdiff.mp hp
    obtain ⟨hp,cop⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ico.mp hp
    refine ⟨lo,hi,by omega,?_⟩
    intro act
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp act
    apply out
    apply touches_of _ (by omega)
    rcases ge.eq_or_lt with e|l
    · exact ⟨i,lt,Or.inr ⟨rfl,e.symm⟩⟩
    obtain ⟨j,hj,ed⟩ := h.least i lt v (by omega) l cop.symm
    exact ⟨j,hj.trans lt,reversed ed⟩
  have sub : P ⊆ (Active a n T).filter (b ≤ ·) := by
    intro p hp
    obtain ⟨pr,lo,hi,up⟩ := pk p hp
    exact mem_filter.mpr ⟨high_prime h pr hi up tp big,lo⟩
  have bill := at_any_cut h vb info
  have each (p : ℕ) (hp : p ∈ P) :
      cnt v 1 T - (2*cnt v 1 u+1) ≤ (Q.filter p.Coprime).card := by
    have eq : Q.filter p.Coprime = Q := by
      apply filter_true_of_mem
      intro y hy
      obtain ⟨pr,lo,_⟩ := pk p hp
      exact pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (info y hy).1 (by
          have := (info y hy).2.1
          omega))
    rw [eq]
    have := card_le_card (inter_subset_right : W ∩ E ⊆ E)
    have := card_sdiff_add_card_inter W E
    change W.card - _ ≤ (W \ E).card
    omega
  have tot := sum_le_sum each
  rw [sum_const,smul_eq_mul] at tot
  exact tot.trans ((sum_le_sum_of_subset sub).trans bill)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.FlipUnited.RatioBridge (fallen)
theorem debt_fallen (h : Trail a n) (le : v ≤ m) :
    (debt a n v m).card ≤ (fallen a n m).card + 1 := by
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := debt a n v m
  let s := fallen a n m
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b :=
    fun _ hh => mem_range.mpr (mem_filter.mp (mem_filter.mp hh).1).2
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    exact mem_range.mpr ((mem_filter.mp hi).2.2.1.trans_le le)
  have ex := exhausted h (square m)
    (by intros; simp [square,and_comm]) (by
      intro x y z hy hz
      simp [square] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have bound : ∀ x ∈ b, (∑ i ∈ c, atV x (a (i+1))) ≤
      (∑ i ∈ range n, flow a l x i) + (if x ∈ s then 1 else 0) +
        atV x (a n) := by
    intro x hx
    by_cases hxs : x ∈ exits a n m
    · have hz : ∑ i ∈ c, atV x (a (i+1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : x ≠ a (i+1) := by
          intro e
          exact (mem_filter.mp hi).2.2.2 (e ▸ nested le (mem_filter.mp hxs).1)
        simp [atV,hn]
      rw [hz]
      by_cases neg : (∑ i ∈ range n, flow a l x i) < 0
      · have eq := (deficit (hstop x).1 neg).1
        have mem : x ∈ s := mem_filter.mpr ⟨hxs,eq⟩
        rw [eq,if_pos mem]
        unfold atV
        split <;> omega
      unfold atV
      split_ifs <;> omega
    · have he : stop x = n := by
        apply le_antisymm (hstop x).1.bound
        by_contra! ht
        obtain ⟨ha,hf⟩ := (hstop x).2 ht
        have hx' : x < m := mem_range.mp hx
        simp [l,square,← ha,hx'] at hf
        exact hxs (mem_filter.mpr
          ⟨mem_active.mpr ⟨_,ht,ha.symm,hf⟩,hx'⟩)
      have hk := (hstop x).1
      rw [he] at hk
      have hh : (∑ i ∈ c, atV x (a (i+1))) ≤
          ∑ i ∈ range n, incoming a l x i := by
        calc
          _ = ∑ i ∈ c, incoming a l x i := by
            apply sum_congr rfl
            intro i hi
            have hn := (mem_filter.mp hi).2.1
            simp [incoming,l,square,not_lt.mpr hn]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _
            unfold incoming atV
            split_ifs <;> norm_num
      rw [balance hk]
      have hp : 0 ≤ atV x (a 0) := by unfold atV; split <;> norm_num
      split <;> omega
  have total := sum_le_sum bound
  rw [sum_comm, sum_add_distrib, sum_add_distrib, zero_sum b hl] at total
  have counts : ∀ i ∈ c, (∑ x ∈ b, atV x (a (i+1))) = 1 := by
    intro i hi
    simp [atV,hc i hi]
  rw [sum_congr rfl counts] at total
  have sf : b.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hs hx)
  have endpt : (∑ x ∈ b, atV x (a n)) ≤ 1 := by
    simp [atV]
    split <;> norm_num
  rw [← sum_filter,sf] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  change c.card ≤ s.card + 1
  omega
theorem flip (h : Trail a n) (pr : p.Prime)
    (hx : x ∈ fallen a n (p+1)) (lt : x < p) : x ∉ fallen a n p := by
  obtain ⟨hx,eq⟩ := mem_filter.mp hx
  obtain ⟨act,_⟩ := mem_filter.mp hx
  obtain ⟨j,hj,ej,ge⟩ := mem_active.mp act
  have pos : 0 < x := ej ▸ h.pos j
  have cp := (pr.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt pos lt)).symm
  obtain ⟨i,hi,edge⟩ := h.least j hj p pr.pos ge
    (show (a j).Coprime p by rwa [ej])
  rw [ej] at edge
  have hin := hi.trans hj
  intro old
  have eq0 := (mem_filter.mp old).2
  let f (m : ℕ) := flow a (fun j => square m (a j) (a (j+1))) x
  have z : (∑ r ∈ range n, (f (p+1) r - f p r)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (eq.trans eq0.symm)
  have only : (∑ r ∈ range n, (f (p+1) r - f p r)) =
      f (p+1) i - f p i := by
    apply sum_eq_single_of_mem i (mem_range.mpr hin)
    intro r hr ne
    have miss : ¬ Same (a r) (a (r+1)) x p := by
      intro pair
      have swap {y z w t : ℕ} (h1 : Same y z x p) (h2 : Same w t x p) :
          Same y z w t := by unfold Same at *; omega
      rcases lt_or_gt_of_ne ne with l|g
      · exact h.fresh i hin ⟨r,l,swap pair edge⟩
      exact h.fresh r (mem_range.mp hr) ⟨i,g,swap edge pair⟩
    simp only [f,flow,square,decide_eq_true_eq,atV]
    unfold Same at miss
    split_ifs <;> omega
  rw [only] at z
  rcases edge with ⟨l,r⟩|⟨l,r⟩ <;>
    simp [f,flow,square,l,r,lt,lt.ne,lt.not_gt,atV] at z
theorem half_debt (h : Trail a n) (pr : p.Prime) (le : v ≤ p) :
    2*(debt a n v (p+1)).card ≤ (exits a n p).card+3 := by
  have sub : debt a n v (p+1) ⊆ debt a n v p := by
    intro i hi
    obtain ⟨hi,l,r⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by omega,r⟩
  have inc : fallen a n p ∪ fallen a n (p+1) ⊆ insert p (exits a n p) := by
    intro x hx
    rcases mem_union.mp hx with l|r
    · exact mem_insert_of_mem (mem_filter.mp l).1
    obtain ⟨act,lt⟩ := mem_filter.mp (mem_filter.mp r).1
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|l
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨nested (by omega) act,l⟩)
  have dis : Disjoint (fallen a n p) (fallen a n (p+1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact flip h pr hy (mem_filter.mp (mem_filter.mp hx).1).2 hx
  have bound := (card_le_card inc).trans (card_insert_le _ _)
  rw [card_union_of_disjoint dis] at bound
  have := card_le_card sub
  have := debt_fallen h le
  have := debt_fallen h (show v ≤ p+1 by omega)
  omega
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
theorem sharp5 {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 5) : 2030/10000 ≤ density s := by
  let ps : Finset ℕ := {2,3,5,7,11,13}
  have per (p : ℕ) (hp : p ∈ s) :
      (16/17 : ℚ) ≤ (1-1/(p : ℚ))*penalty p := by
    have pr := prime p hp
    by_cases ge : 17 ≤ p
    · have big : (17 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 17) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11,13} : Finset ℕ) at miss
      rw [penalty,if_neg miss]
      linarith
    have low : p < 17 := by omega
    interval_cases p <;> norm_num [penalty] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 16/17)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h|h <;> subst p <;> norm_num [penalty]
    unfold penalty
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty p ≤ ∏ p ∈ ps, penalty p := by
    have eq : ∏ p ∈ s, penalty p =
        ∏ p ∈ ps, (if p ∈ s then penalty p else 1) := by
      rw [← prod_filter]
      symm
      apply prod_subset (fun p hp => (mem_filter.mp hp).2)
      intro p hp miss
      exact if_neg (fun h => miss (mem_filter.mpr ⟨h,hp⟩))
    rw [eq]
    apply prod_le_prod
    · intro p _
      split <;> linarith [add p]
    intro p _
    split <;> linarith [add p]
  have le := prod.trans (mul_le_mul_of_nonneg_left cost (density_range prime).1)
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 16/17)
    (by norm_num) size
  have fin := lo.trans le
  norm_num [ps,penalty] at fin
  linarith
export _root_.FlipUnited.RatioSieve (error_zero)
theorem parity_error (hs : ∀ q ∈ s, q.Prime) (two : 2 ∈ s) (b : ℕ) :
    density s ≤ 1/2 ∧
    2-2^s.card ≤ 4*((allowed s 0 b).card-(b : ℚ)*density s) ∧
    4*((allowed s 0 b).card-(b : ℚ)*density s) ≤ 2^s.card := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases unit : s = {2}
    · subst s
      have e : (2:ℕ) ∉ (∅ : Finset ℕ) := by simp
      have eq (t : ℕ) : allowed ∅ 0 t = Ioc 0 t := by
        ext; simp [mem_allowed,free]
      have sum := sieving (by simp) Nat.prime_two e 0 b
      rw [Nat.zero_div,eq,eq,Nat.card_Ioc,Nat.card_Ioc] at sum
      change (allowed {2} 0 b).card + (b/2-0) = b-0 at sum
      have l : (b:ℚ) ≤ 2*(allowed {2} 0 b).card := by
        exact_mod_cast (show b ≤ 2*(allowed {2} 0 b).card by omega)
      have r : 2*((allowed {2} 0 b).card:ℚ) ≤ b+1 := by
        exact_mod_cast (show 2*(allowed {2} 0 b).card ≤ b+1 by omega)
      norm_num [density]
      constructor <;> linarith
    obtain ⟨p,hp,ne⟩ : ∃ p ∈ s, p ≠ 2 := by
      by_contra! bad
      exact unit (by ext x; simp; exact ⟨bad x,fun h => h.symm ▸ two⟩)
    let t := s.erase p
    have sub := erase_ssubset hp
    have ht : ∀ q ∈ t, q.Prime := fun q h => hs q (mem_erase.mp h).2
    have mem : 2 ∈ t := mem_erase.mpr ⟨ne.symm,two⟩
    obtain ⟨half,u,v⟩ := ih t sub ht mem b
    obtain ⟨_,w,z⟩ := ih t sub ht mem (b/p)
    have miss : p ∉ t := notMem_erase _ _
    have pr := hs p hp
    have total : ((allowed (insert p t) 0 b).card : ℚ) +
        (allowed t 0 (b/p)).card = (allowed t 0 b).card := by
      have := sieving ht pr miss 0 b
      rw [Nat.zero_div] at this
      exact_mod_cast this
    have rb := rounding b pr.pos
    have nn := (density_range ht).1
    have l := mul_le_mul_of_nonneg_right rb.1 nn
    have r := mul_le_mul_of_nonneg_right rb.2 nn
    have den : density (insert p t) = (1-1/(p : ℚ))*density t :=
      prod_insert miss
    have pos : 0 ≤ (p:ℚ)⁻¹*density t := by positivity
    rw [show s = insert p t from (insert_erase hp).symm,den,
      card_insert_of_notMem miss,pow_succ]
    simp only [div_eq_mul_inv] at l r ⊢
    refine ⟨by linarith,by linarith,by linarith⟩
theorem sharp6 {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 6) : 1918/10000 ≤ density s := by
  let ps : Finset ℕ := {2,3,5,7,11,13}
  have per (p : ℕ) (hp : p ∈ s) :
      (16/17 : ℚ) ≤ (1-1/(p : ℚ))*penalty p := by
    have pr := prime p hp
    by_cases ge : 17 ≤ p
    · have big : (17 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 17) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11,13} : Finset ℕ) at miss
      rw [penalty,if_neg miss]
      linarith
    have low : p < 17 := by omega
    interval_cases p <;> norm_num [penalty] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 16/17)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h|h <;> subst p <;> norm_num [penalty]
    unfold penalty
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty p ≤ ∏ p ∈ ps, penalty p := by
    have eq : ∏ p ∈ s, penalty p =
        ∏ p ∈ ps, (if p ∈ s then penalty p else 1) := by
      rw [← prod_filter]
      symm
      apply prod_subset (fun p hp => (mem_filter.mp hp).2)
      intro p hp miss
      exact if_neg (fun h => miss (mem_filter.mpr ⟨h,hp⟩))
    rw [eq]
    apply prod_le_prod
    · intro p _
      split <;> linarith [add p]
    intro p _
    split <;> linarith [add p]
  have le := prod.trans (mul_le_mul_of_nonneg_left cost (density_range prime).1)
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 16/17)
    (by norm_num) size
  have fin := lo.trans le
  norm_num [ps,penalty] at fin
  linarith
theorem odd_gain (hs : ∀ q ∈ s, q.Prime) (no : 2 ∉ s)
    (size : s.card ≤ 5) : 3836/10000 ≤ density s := by
  have pr : ∀ q ∈ insert 2 s, q.Prime := by
    intro q h
    rcases mem_insert.mp h with rfl|r
    · exact Nat.prime_two
    exact hs q r
  have := sharp6 pr ((card_insert_le _ _).trans
    (Nat.add_le_add_right size 1))
  rw [show density (insert 2 s) = (1-1/(2:ℚ))*density s from
    prod_insert no] at this
  linarith
theorem margin {v u T : ℕ} (hu : 0 < u) (hv : 1 < v) (hi : v ≤ 30029)
    (gap : 2*u+332 ≤ T) :
    44 + 2*((Ico 1 u).filter v.Coprime).card ≤
      ((Ico 1 T).filter v.Coprime).card := by
  have prime : ∀ p ∈ v.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := five (by omega : 0 < v) hi
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := sharp5 prime size
  have upper := (error_zero prime (u-1)).2
  have lower : 2-2^v.primeFactors.card ≤
      2*((allowed v.primeFactors 0 (T-1)).card-
        ((T-1 : ℕ) : ℚ)*density v.primeFactors) := by
    rcases (error_zero prime (T-1)).1 with h|h
    · exact h
    exact False.elim ((Nat.nonempty_primeFactors.mpr hv).ne_empty h)
  have eq (n : ℕ) : allowed v.primeFactors 0 (n-1) =
      (Ico 1 n).filter v.Coprime := by
    rw [coprime_set (by omega : 0 < v),
      show Ioc 0 (n-1) = Ico 1 n by ext; simp; omega]
  rw [eq] at lower upper
  have extra := mul_le_mul_of_nonneg_right (show
    (2:ℚ)*((u-1 : ℕ) : ℚ)+333 ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+333 ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  by_cases even : 2 ∈ v.primeFactors
  · have u1 := (parity_error prime even (u-1)).2.2
    have t1 := (parity_error prime even (T-1)).2.1
    rw [eq] at u1 t1
    linarith
  have := odd_gain prime even size
  linarith
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
export _root_.FlipUnited.RatioBridge (next_exits)
theorem high_cut {k : ℕ} (low : 116*v+99 ≤ 100*k)
    (top : k ≤ 2*v) (h : Trail a n) (hu : 0 < u) (su : u ≤ 999)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card) :
    (exits a n k).card ≤ 2*(2*u+332) := by
  let P := Pool v ((116*v+99)/100)
  change 14*v+2000 ≤ 1000*P.card at num
  have ne : P.Nonempty := card_pos.mp (by omega)
  let p := P.max' ne
  let l := P.min' ne
  have pm : p ∈ P := max'_mem _ _
  have lm : l ∈ P := min'_mem _ _
  obtain ⟨pm,pr⟩ := mem_filter.mp pm
  obtain ⟨lm,lr⟩ := mem_filter.mp lm
  obtain ⟨vp,up⟩ := mem_Ioo.mp pm
  obtain ⟨vl,ul⟩ := mem_Ioo.mp lm
  have bound : (exits a n k).card ≤ 2*(2*u+332) := by
    by_contra! big
    let Q := (P.erase l).erase p
    have many : P.card ≤ Q.card+2 := by
      have e2 : (P.erase l).card ≤ Q.card+1 := by
        have := card_insert_le p Q
        apply le_trans _ this
        apply card_le_card
        intro x hx
        by_cases e : x = p
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩)
      have e3 := card_erase_add_one (show l ∈ P from min'_mem P ne)
      omega
    have use := threshold (P := Q) h hu (by omega) cp fr
      (by omega : v ≤ l+1) (by omega : 2*u+332 ≤ v) (by omega) (by
        intro x hx
        obtain ⟨xp,hx⟩ := mem_erase.mp hx
        obtain ⟨xl,hx⟩ := mem_erase.mp hx
        have ll : l ≤ x := min'_le P x hx
        have pp : x ≤ p := le_max' P x hx
        exact ⟨(mem_filter.mp hx).2,by omega,by omega,by omega⟩) big
    have half := half_debt h lr vl.le
    have sub : exits a n l ⊆ range l :=
      fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    have le := card_le_card sub
    rw [card_range] at le
    have gain := RatioSieve.margin hu (by omega : 1 < v)
      (by omega) (le_refl (2*u+332))
    unfold cnt at use
    have := Nat.mul_le_mul_left Q.card
      (show 43 ≤ ((Ico 1 (2*u+332)).filter v.Coprime).card -
        (2*((Ico 1 u).filter v.Coprime).card+1) by omega)
    omega
  exact bound
variable {s : Finset ℕ} {t : ℕ}
theorem missing_bill {p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 400^(6+1))
    (miss : ∀ y ∈ P, 400 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-6) ≤ 4*u+667 := by
  have bound := high_cut low top h hu su lo hi cp fr num
  have debt0 := half_debt h pr mp
  let X := (Active a n t).filter (p+1 ≤ ·)
  have pay : cnt t (p+1) b ≤ 2*X.card := by
    apply active_cost h act
    intro y hy
    obtain ⟨mem,co⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ico.mp mem
    exact ⟨by omega,l,r,co⟩
  have each (x : ℕ) (hx : x ∈ X) :
      P.card-6 ≤ (P.filter x.Coprime).card := by
    obtain ⟨i,lt,rfl,_⟩ := mem_active.mp (mem_filter.mp hx).1
    have := prime_loss (s := P) (by decide : 1 < 400) (h.pos i)
      (high i lt.le) (fun y hy => ⟨(miss y hy).1,(miss y hy).2.1⟩)
    have := card_filter_add_card_filter_not (s := P) (a i).Coprime
    omega
  have bill := at_any_cut (P := P) (t := t) h
    (by omega : m ≤ p+1) (by
      intro y hy
      obtain ⟨_,py,rest⟩ := miss y hy
      exact ⟨py.pos,rest⟩)
  have total := (sum_le_sum each).trans bill
  rw [sum_const,smul_eq_mul] at total
  apply (Nat.mul_le_mul_right _ pay).trans
  rw [mul_assoc]
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
variable {s : Finset ℕ} {t : ℕ}
theorem image_bill {p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 200^(7+1))
    (miss : ∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-7) ≤ 4*u+667 := by
  have bound := high_cut low top h hu su lo hi cp fr num
  have debt0 := half_debt h pr mp
  let X := (Active a n t).filter (p+1 ≤ ·)
  have pay : cnt t (p+1) b ≤ 2*X.card := by
    apply active_cost h act
    intro y hy
    obtain ⟨mem,co⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ico.mp mem
    exact ⟨by omega,l,r,co⟩
  have each (x : ℕ) (hx : x ∈ X) :
      P.card-7 ≤ (P.filter x.Coprime).card := by
    obtain ⟨i,lt,rfl,_⟩ := mem_active.mp (mem_filter.mp hx).1
    have := prime_loss (s := P) (by decide : 1 < 200) (h.pos i)
      (high i lt.le) (fun y hy => ⟨(miss y hy).1,(miss y hy).2.1⟩)
    have := card_filter_add_card_filter_not (s := P) (a i).Coprime
    omega
  have bill := at_any_cut (P := P) (t := t) h
    (by omega : m ≤ p+1) (by
      intro y hy
      obtain ⟨_,py,rest⟩ := miss y hy
      exact ⟨py.pos,rest⟩)
  have total := (sum_le_sum each).trans bill
  rw [sum_const,smul_eq_mul] at total
  apply (Nat.mul_le_mul_right _ pay).trans
  rw [mul_assoc]
  omega
end RatioBridge
namespace RatioBridge
theorem middle_three : Away 325 399 3952 12500 ∧
    Away 400 700 3600 12500 ∧ Away 701 999 3352 12500 :=
  ⟨Image.close (fun _ _ _ _ => ⟨image_bill⟩),
    Composite.close (fun _ _ _ _ => ⟨missing_bill⟩),
    Upper.close (fun _ _ _ _ => ⟨missing_bill⟩)⟩
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
theorem sweep_budget (h : Trail a n) (huv : u < v)
    (pairs : Finset (ℕ × ℕ))
    (ok : ∀ z ∈ pairs, Visit a n u v z.1 ∧ Visit a n v u z.2 ∧
      (a z.1).Coprime (a (z.2+2)) ∧ (a z.2).Coprime (a (z.1+2)))
    (hm : v < m)
    (hu : 0 < u) (extra : Finset (ℕ × ℕ))
    (fresh : ∀ z ∈ extra, v < z.1 ∧ u ≤ z.2 ∧ z.2 < 2*u ∧
      z.2.Coprime v ∧ ¬ Spent a n z.2 v ∧ z.1.Coprime z.2 ∧
      ∃ i < n, a i = z.1 ∧ z.2 < a (i+1))
    (other : Finset (ℕ × ℕ))
    (fresh2 : ∀ z ∈ other, u < z.1 ∧ v ≤ z.2 ∧ z.2 < m ∧
      z.2.Coprime u ∧ ¬ Spent a n z.2 u ∧ z.1.Coprime z.2 ∧
      ∃ i < n, a i = z.1 ∧ z.2 < a (i+1)) :
    pairs.card + extra.card + other.card ≤ v+3*u+m+2 := by
  classical
  let left := fun z : ℕ × ℕ => (a z.1,a (z.2+2))
  let right := fun z : ℕ × ℕ => (a z.2,a (z.1+2))
  let A := receipts a n (v+1) v ∪ receipts a n (2*u) v
  let B := receipts a n (u+1) u ∪ receipts a n m u
  have uniq {r s : ℕ} (hr : r < n) (hs : s < n)
      (e : a r = a s) (f : a (r+1) = a (s+1)) :
      r = s := by
    rcases lt_trichotomy r s with lt | eq | gt
    · exact (h.fresh s hs ⟨r,lt,Or.inl ⟨e,f⟩⟩).elim
    · exact eq
    exact (h.fresh r hr ⟨s,gt,Or.inl ⟨e.symm,f.symm⟩⟩).elim
  have inj {x y r s : ℕ} (hr : Visit a n x y r) (hs : Visit a n x y s)
      (he : a r = a s ∨ a (r+2) = a (s+2)) : r = s := by
    obtain ⟨hr,er,_⟩ := hr
    obtain ⟨hs,es,_⟩ := hs
    rcases he with e | e
    · exact uniq (by omega) (by omega) e (er.trans es.symm)
    have := uniq hr hs (er.trans es.symm) e
    omega
  let P := fun z => left z ∈ A
  have sub : extra ⊆ A := by
    rintro ⟨t,w⟩ hz
    obtain ⟨tv,uw,wv,cw,fr,ct,i,hi,et,gt⟩ := fresh (t,w) hz
    change v < t at tv
    change w < 2*u at wv
    change u ≤ w at uw
    change a i = t at et
    change w < a (i+1) at gt
    have cap (j : ℕ) (hj : j < n) (e : a j = w) :=
      ceiling_fresh h hj e (by omega : 0 < v) cw fr
    obtain ⟨j,hj,edge⟩ := h.least i hi w (by omega) gt (et.symm ▸ ct)
    rw [et] at edge
    rcases edge with ⟨l,r⟩|⟨l,r⟩
    · by_cases lt : v < w
      · apply mem_union_right
        refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
          hj.trans hi,?_,Or.inr ⟨by omega,?_⟩⟩,Prod.ext l r⟩
        · simp [corner,l,r]; omega
        intro k hk e
        have := cap k hk (e.trans r)
        simp [corner]; omega
      apply mem_union_left
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        hj.trans hi,?_,Or.inr ⟨by omega,?_⟩⟩,Prod.ext l r⟩
      · simp [corner,l,show ¬ t < v+1 by omega]
      intro k hk e
      have := cap k hk (e.trans r)
      simp [corner]
      omega
    have := cap j (hj.trans hi) l
    omega
  have sub2 : other ⊆ B := by
    rintro ⟨t,w⟩ hz
    obtain ⟨tv,uw,wv,cw,fr,ct,i,hi,et,gt⟩ := fresh2 (t,w) hz
    change u < t at tv
    change w < m at wv
    change v ≤ w at uw
    change a i = t at et
    change w < a (i+1) at gt
    have cap (j : ℕ) (hj : j < n) (e : a j = w) :=
      ceiling_fresh h hj e hu cw fr
    obtain ⟨j,hj,edge⟩ := h.least i hi w (by omega) gt (et.symm ▸ ct)
    rw [et] at edge
    rcases edge with ⟨l,r⟩|⟨l,r⟩
    · apply mem_union_right
      refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        hj.trans hi,?_,Or.inr ⟨by omega,?_⟩⟩,Prod.ext l r⟩
      · simp [corner,l,r]
        omega
      intro k hk e
      have := cap k hk (e.trans r)
      simp [corner]
      omega
    have := cap j (hj.trans hi) l
    omega
  have first : (pairs.filter P).card ≤ (A \ extra).card := by
    apply card_le_card_of_injOn left
    · intro z hz
      refine mem_sdiff.mpr ⟨(mem_filter.mp hz).2,?_⟩
      intro mem
      have no : u ≤ a (z.2+2) := (fresh _ mem).2.1
      exact (ok _ (mem_filter.mp hz).1).2.1.2.2.2.not_ge no
    intro z hz w hw eq
    obtain ⟨h1,h2,_⟩ := ok z (mem_filter.mp hz).1
    obtain ⟨h3,h4,_⟩ := ok w (mem_filter.mp hw).1
    exact Prod.ext (inj h1 h3 (Or.inl (congrArg Prod.fst eq)))
      (inj h2 h4 (Or.inr (congrArg Prod.snd eq)))
  have second : (pairs.filter (fun z => ¬ P z)).card ≤ (B \ other).card := by
    apply card_le_card_of_injOn right
    · intro z hz
      obtain ⟨hh,hn⟩ := mem_filter.mp hz
      obtain ⟨h1,h2,h3,h4⟩ := ok z hh
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · exact (pair_charges h huv hm h1 h2 h3 h4).resolve_left
          (fun e => hn (mem_union_left _ e))
      intro mem
      have no : v ≤ a (z.1+2) := (fresh2 _ mem).2.1
      exact h1.2.2.2.not_ge no
    intro z hz w hw eq
    obtain ⟨h1,h2,_⟩ := ok z (mem_filter.mp hz).1
    obtain ⟨h3,h4,_⟩ := ok w (mem_filter.mp hw).1
    exact Prod.ext (inj h1 h3 (Or.inr (congrArg Prod.snd eq)))
      (inj h2 h4 (Or.inl (congrArg Prod.fst eq)))
  have ca : A.card ≤ v+1+2*u := (card_union_le _ _).trans
    (Nat.add_le_add (receipt_count h) (receipt_count h))
  have cb : B.card ≤ u+1+m := (card_union_le _ _).trans
    (Nat.add_le_add (receipt_count h) (receipt_count h))
  have := card_filter_add_card_filter_not (s := pairs) P
  have tot := card_sdiff_add_card_eq_card sub2
  have := card_sdiff_add_card_eq_card sub
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
theorem grid_cost (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : ∀ p ∈ s, v < p ∧ p < b ∧ p.Prime)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p < 2*u ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (he : H ≤ v^(e+1)) (hf : H ≤ u^(f+1))
    {g : ℕ} (hg : v ≤ u^(g+1)) :
    ∃ i j, i ≤ s.card ∧ j ≤ q.card ∧
      i*(j-g) + (Rows a n v c).card*(q.card-j-f) +
        (Rows a n u b).card*(s.card-i-e) ≤ v+3*u+b+2 := by
  classical
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  let P := s.filter (fun p => Spent a n p u)
  let Q := q.filter (fun p => Spent a n p v)
  let R := s.filter (fun p => ¬ Spent a n p u)
  let S := q.filter (fun p => ¬ Spent a n p v)
  have pvisit (p : ℕ) (hp' : p ∈ P) : ∃ i, Visit a n u v i ∧ a i = p :=
    paid_visit h (by omega) cp fr nu (hp p (mem_filter.mp hp').1).1
      (mem_filter.mp hp').2
  have qvisit (p : ℕ) (hp' : p ∈ Q) : ∃ i, Visit a n v u i ∧ a i = p :=
    paid_visit h (by omega) cp.symm rev nv (hq p (mem_filter.mp hp').1).1
      (mem_filter.mp hp').2
  choose! x hx ex using pvisit
  choose! y hy ey using qvisit
  let F := fun p => a (x p+2)
  let G := (P ×ˢ Q).filter (fun z => (F z.1).Coprime z.2)
  let D := fun z : ℕ × ℕ => (x z.1,y z.2)
  let E := ((Rows a n v c) ×ˢ S).filter (fun z => z.1.Coprime z.2)
  let T := ((Rows a n u b) ×ˢ R).filter (fun z => z.1.Coprime z.2)
  have hxg (z : ℕ × ℕ) (hz : z ∈ G) : (a (D z).1,a (D z).2) = z := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hz).1
    exact Prod.ext (ex _ l) (ey _ r)
  have inj : Set.InjOn D G := by
    intro z hz w hw eq
    rw [← hxg z hz,← hxg w hw,eq]
  have paid := sweep_budget h uv (G.image D) (by
    intro z hz
    obtain ⟨z,hgz,rfl⟩ := mem_image.mp hz
    obtain ⟨hz,co⟩ := mem_filter.mp hgz
    obtain ⟨l,r⟩ := mem_product.mp hz
    refine ⟨hx _ l,hy _ r,?_,?_⟩
    · change (a (x z.1)).Coprime (a (y z.2+2))
      rw [ex _ l]
      have pr := hp _ (mem_filter.mp l).1
      exact pr.2.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (h.pos _) ((hy _ r).2.2.2.trans (uv.trans pr.1)))
    change (a (y z.2)).Coprime (F z.1)
    rw [ey _ r]
    exact co.symm) vb (by omega) E (by
      intro z hz
      obtain ⟨hz,co⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_product.mp hz
      obtain ⟨a1,a2⟩ := mem_filter.mp l
      obtain ⟨hs,miss⟩ := mem_filter.mp r
      obtain ⟨lo,lt,le,_,cop⟩ := hq _ hs
      obtain ⟨i,hi,eq,ge⟩ := mem_active.mp a1
      exact ⟨a2,lo.le,le,cop,miss,co,i,hi,eq,lt.trans_le ge⟩) T (by
      intro z hz
      obtain ⟨hz,co⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_product.mp hz
      obtain ⟨a1,a2⟩ := mem_filter.mp l
      obtain ⟨hs,miss⟩ := mem_filter.mp r
      obtain ⟨lo,lt,pr⟩ := hp _ hs
      obtain ⟨i,hi,eq,ge⟩ := mem_active.mp a1
      exact ⟨a2,lo.le,lt,pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (uv.trans lo)),miss,
        co,i,hi,eq,lt.trans_le ge⟩)
  rw [card_image_of_injOn inj] at paid
  have gg : P.card*(Q.card-g) ≤ G.card := by
    apply grid_lower (F := F) hu
    · intro p h
      have z := hq p (mem_filter.mp h).1
      exact ⟨z.1,z.2.2.2.1⟩
    exact fun p l => ⟨h.pos _,(hx p l).2.2.2.trans_le hg⟩
  have ee : (Rows a n v c).card*(S.card-f) ≤ E.card := by
    apply grid_lower (F := id) hu
    · intro p h
      have z := hq p (mem_filter.mp h).1
      exact ⟨z.1,z.2.2.2.1⟩
    intro i hi
    obtain ⟨j,hj,e,_⟩ := mem_active.mp (mem_filter.mp hi).1
    rw [← e]
    exact ⟨h.pos _,(high j hj.le).trans_le hf⟩
  have tt : (Rows a n u b).card*(R.card-e) ≤ T.card := by
    apply grid_lower (F := id) (hu.trans uv)
    · intro p h
      have z := hp p (mem_filter.mp h).1
      exact ⟨z.1,z.2.2⟩
    intro i hi
    obtain ⟨j,hj,e,_⟩ := mem_active.mp (mem_filter.mp hi).1
    rw [← e]
    exact ⟨h.pos _,(high j hj.le).trans_le he⟩
  have ps : P.card+R.card = s.card :=
    card_filter_add_card_filter_not (fun p => Spent a n p u)
  have qs : Q.card+S.card = q.card :=
    card_filter_add_card_filter_not (fun p => Spent a n p v)
  refine ⟨P.card,Q.card,by omega,by omega,?_⟩
  rw [show q.card-Q.card = S.card by omega,
    show s.card-P.card = R.card by omega]
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
export _root_.BandsTen.RatioBridge (clip_grid)
theorem cross_first (h : Trail a n) (uv : u < v) (hv : 1 < v)
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u)) :
    ∃ j ≤ n, Trail a j ∧
      (FullTo a j (2*u) (2*v) ∨ FullTo a j (2*v) (2*u)) ∧
      ∀ i ≤ j, a i < Roof (2*v) := by
  classical
  let P := fun j => FullTo a j (2*u) (2*v) ∨ FullTo a j (2*v) (2*u)
  have ex : ∃ j, P j := ⟨n,full⟩
  let j := Nat.find ex
  have jn : j ≤ n := Nat.find_min' ex full
  have hj : Trail a j :=
    ⟨h.start,h.pos,fun i hi => h.cop i (hi.trans_le jn),
     fun i hi => h.fresh i (hi.trans_le jn),
     fun i hi => h.least i (hi.trans_le jn)⟩
  refine ⟨j,jn,hj,Nat.find_spec ex,?_⟩
  let m := 2*v
  have below : ∀ t ∈ Active a j m, t < m := by
    intro t ht
    obtain ⟨i,hi,rfl,hg⟩ := mem_active.mp ht
    by_contra! ge
    exact Nat.find_min ex hi (Or.inl ⟨by omega,fun w hw lt =>
      h.least i (hi.trans_le jn) w hw (lt.trans_le hg)⟩)
  have sub : Active a j m ⊆ range m :=
    fun t ht => mem_range.mpr (below t ht)
  have size : (Active a j m).card ≤ m := by
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a j m, t ≤ m*m := by
    calc
      _ ≤ ∑ _t ∈ Active a j m, m := sum_le_sum (fun t ht => (below t ht).le)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right m size
  intro i hi
  cases i with
  | zero => rw [h.start]; unfold Roof; omega
  | succ i => exact height hj (by omega) below m (m*m) size mass i hi
variable {q p r : Finset ℕ} {b c e f : ℕ}
theorem cross_limit (uv : u < v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (hp : Stock s v b (2*v) (Roof (2*v)) e)
    (hq : Stock q u c (2*u) (Roof (2*v)) f)
    (cv : c ≤ 2*u) (hg : v < u^(g+1))
    (ps : p ⊆ s) (rq : r ⊆ q)
    (pb : ∀ z ∈ p, z < b) (rc : ∀ z ∈ r, z < c) :
    (p.card-e)*(r.card-g-f-g) ≤ 2*(v+3*u+b+2) := by
  classical
  have h0 : Trail a n ∧ u.Coprime v ∧ ¬ Spent a n u v ∧
      (FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u)) := by
    rcases bl with bl|bl
    · obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
      exact ⟨h,cp,fr,.inl ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
        fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
    refine ⟨h,cp.symm,?_,.inr ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
      fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  obtain ⟨h,cp,fr,full⟩ := h0
  obtain ⟨j,jn,hj,fj,high⟩ := cross_first h uv hp.big full
  have miss : ¬ Spent a j u v := by
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi.trans_le jn,edge⟩
  have hu := hq.big
  have nu : a j ≠ u := by
    rcases fj with fj|fj <;> have := fj.1 <;> omega
  have nv : a j ≠ v := by
    intro eq
    rcases fj with fj|fj
    · obtain ⟨i,hi,edge⟩ := fj.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact miss ⟨i,hi,reversed edge⟩
    have := fj.1
    omega
  have sizes : s.card ≤ 2*(Rows a j v c).card + e ∧
      q.card ≤ 2*(Rows a j u b).card + f := by
    rcases fj with fj|fj
    · exact two_rows hj fj hp hq high
    exact (two_rows hj fj hq hp high).symm
  let R := r.filter v.Coprime
  have le : r.card ≤ R.card+g := by
    have loss := prime_loss hu (show 0 < v by omega)
      hg (s := r)
      (fun z hz => ⟨(hq.window z (rq hz)).1.le,(hq.window z (rq hz)).2.2⟩)
    have eq : R.card+_ = r.card :=
      card_filter_add_card_filter_not (s := r) v.Coprime
    omega
  obtain ⟨i,l,_,_,cost⟩ := grid_cost hj hu uv hp.width cp miss nu nv
    (s := p) (q := R) (by
      intro z hz
      have w := hp.window z (ps hz)
      exact ⟨w.1,pb z hz,w.2.2⟩) (by
      intro z hz
      obtain ⟨hz,co⟩ := mem_filter.mp hz
      have w := hq.window z (rq hz)
      exact ⟨w.1,rc z hz,(rc z hz).trans_le cv,w.2.2,co.symm⟩)
    high hp.height hq.height hg.le
  have pl := (card_le_card ps).trans sizes.1
  have rl := (card_le_card (filter_subset v.Coprime r)).trans
    ((card_le_card rq).trans sizes.2)
  exact (Nat.mul_le_mul_left _ (show r.card-g-f-g ≤ R.card-f-g by omega)).trans
    (clip_grid pl rl cost)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
theorem reserve_cut (hv : 1 < v) (hw : W ≤ V)
    (high : H ≤ v^(e+1)) (many : e < (Pool v W).card) :
    ∃ b, Stock (Pool v W) v b V H e ∧ b < W ∧
      (Pool v W).card ≤ (Pool v b).card+e+1 := by
  let s := Pool v W
  let tail := fun z => s.filter (z ≤ ·)
  have ex : ∃ z, (tail z).card ≤ e := by
    have empty : tail W = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact ((mem_Ioo.mp (mem_filter.mp hp).1).2).not_ge hp'
    exact ⟨W,by rw [empty,card_empty]; omega⟩
  let z := Nat.find ex
  have few : (tail z).card ≤ e := Nat.find_spec ex
  have big : v+1 < z := by
    by_contra! h
    have sub : Pool v W ⊆ tail z := by
      intro p hp
      have := (mem_Ioo.mp (mem_filter.mp hp).1).1
      exact mem_filter.mpr ⟨hp,by omega⟩
    exact many.not_ge ((card_le_card sub).trans few)
  let b := z-1
  have bz : b < z := by omega
  have keep : e < (tail b).card := lt_of_not_ge (Nat.find_min ex bz)
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.zero_le e |>.trans_lt keep)
  obtain ⟨hp,bp⟩ := mem_filter.mp hp
  have bw := bp.trans_lt (mem_Ioo.mp (mem_filter.mp hp).1).2
  refine ⟨b,⟨?_,by omega,bw.le.trans hw,hv,high,keep⟩,bw,?_⟩
  · intro p h
    obtain ⟨h,pr⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_Ioo.mp h
    exact ⟨l,r.trans_le hw,pr⟩
  have sub : Pool v W ⊆ insert b (Pool v b ∪ tail z) := by
    intro p hp
    by_cases eq : p = b
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    by_cases lt : p < b
    · obtain ⟨h,pr⟩ := mem_filter.mp hp
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨(mem_Ioo.mp h).1,lt⟩,pr⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,by omega⟩)
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le (Pool v b) (tail z)
  omega
export _root_.BandsTen.RatioBridge (pool_sub)
theorem cross_count (hu : 1 < u) (uv : u < v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (w : W ≤ 2*u)
    (he : Roof (2*v) ≤ v^(e+1)) (hf : Roof (2*v) ≤ u^(f+1))
    (hg : v < u^(g+1)) :
    ((Pool v (2*v)).card-(2*e+1))*((Pool u W).card-(2*f+2*g+1)) ≤
      2*(3*v+3*u+1) := by
  by_cases p : e < (Pool v (2*v)).card
  · by_cases q : f < (Pool u W).card
    · obtain ⟨b,hb,bv,lp⟩ := reserve_cut (hu.trans uv) le_rfl he p
      obtain ⟨c,hc,cw,lq⟩ := reserve_cut hu w hf q
      have cost := cross_limit uv bl hb hc (cw.le.trans w) hg
        (pool_sub bv.le) (pool_sub cw.le)
        (fun z h => (mem_Ioo.mp (mem_filter.mp h).1).2)
        (fun z h => (mem_Ioo.mp (mem_filter.mp h).1).2)
      refine le_trans (Nat.mul_le_mul ?_ ?_) (cost.trans ?_) <;> omega
    rw [Nat.sub_eq_zero_of_le (show (Pool u W).card ≤ 2*f+2*g+1 by omega),
      mul_zero]
    omega
  rw [Nat.sub_eq_zero_of_le (show (Pool v (2*v)).card ≤ 2*e+1 by omega),
    zero_mul]
  omega
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
theorem dyad_limit (lo : 1000 ≤ u) (hi : v ≤ 12500)
    (uv : u < v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : quotaDyad u) (pv : quotaDyad v) : False := by
  have he : Roof (2*v) ≤ v^(4+1) := by
    have lv : 1000 ≤ v := by omega
    have q : v ≤ v^4 := Nat.le_self_pow (by decide) v
    unfold Roof
    calc
      _ ≤ 2*v^4+2*v*((3*v)*(2*v*(2*v))) := by gcongr <;> omega
      _ = v^4*26 := by ring
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hf : Roof (2*v) ≤ u^(7+1) := by
    calc
      _ ≤ Roof (2*12500) := by unfold Roof; gcongr
      _ ≤ 1000^(7+1) := by decide
      _ ≤ _ := Nat.pow_le_pow_left lo _
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 1000^(1+1)) (Nat.pow_le_pow_left lo _)
  have bound := cross_count (by omega) uv bl le_rfl he hf hg
  let x := (Pool v (2*v)).card-9
  let y := (Pool u (2*u)).card-17
  change x*y ≤ 2*(3*v+3*u+1) at bound
  obtain ⟨a1,a2⟩ := pu
  obtain ⟨b1,b2⟩ := pv
  have l : 80*v+34000 ≤ 1000*x := by unfold x; omega
  have r : 80*u+26000 ≤ 1000*y := by unfold y; omega
  have := Nat.mul_le_mul l r
  nlinarith [Nat.mul_le_mul lo (lo.trans uv.le)]
theorem sweep_mid (lo : 1000 ≤ u) (hi : v ≤ 12500) (uv : u < v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  dyad_limit lo hi uv bl (dyads lo (uv.le.trans hi))
    (dyads (lo.trans uv.le) hi)
structure Middle : Prop where
  image : Away 325 399 3952 12500
  composite : Away 400 700 3600 12500
  upper : Away 701 999 3352 12500
  sweep : Away 1000 12500 1000 12500
theorem middleLink : Middle :=
  ⟨middle_three.1,middle_three.2.1,middle_three.2.2,
    fun _ _ _ _ _ lo _ _ hi uv => sweep_mid lo hi uv⟩
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.BandsTen.RatioBridge (stair total)
theorem stair_pay (h : Trail a n) {u : ℕ} (ts : Finset ℕ)
    (hp : 0 < x) (hxm : x < m) (hu : u < k) (hk : k ≤ x)
    (cap : ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    ((ts.filter fun t => t.Coprime x).card : ℤ) ≤
      total a n m k u x + atV x (a n) := by
  let l := fun i => stair m k u (a i) (a (i+1))
  have hc : Cut a l n x n := by
    refine ⟨le_rfl,?_,by intros; omega⟩
    intro i hi high eq
    have := cap i hi eq.symm
    simp [l,stair,← eq,hxm,show a (i+1) < m by omega,this] at high
  have pay : ((ts.filter fun t => t.Coprime x).card : ℤ) ≤
      ∑ i ∈ range n, incoming a l x i := by
    let good := (range n).filter fun i => a (i+1) = x ∧ u < a i
    have cover : (ts.filter fun t => t.Coprime x) ⊆ good.image a := by
      intro t hh'
      obtain ⟨htt,hcop⟩ := mem_filter.mp hh'
      obtain ⟨hut,ha⟩ := ht t htt
      obtain ⟨i,hi,rfl,hm⟩ := mem_active.mp ha
      obtain ⟨j,hj,e⟩ := h.least i hi x hp (hxm.trans_le hm) hcop
      rcases e with ⟨e,f⟩ | ⟨e,f⟩
      · exact mem_image.mpr ⟨j,mem_filter.mpr
          ⟨mem_range.mpr (hj.trans hi),f,e.symm ▸ hut⟩,e⟩
      have := cap _ (hj.trans hi) e
      omega
    have count := (card_le_card cover).trans card_image_le
    calc
      _ ≤ (good.card : ℤ) := by exact_mod_cast count
      _ = ∑ i ∈ good, incoming a l x i := by
        symm
        trans ∑ _i ∈ good, (1 : ℤ)
        · apply sum_congr rfl
          intro i hi
          obtain ⟨_,he,hg⟩ := mem_filter.mp hi
          simp [incoming,l,stair,atV,he,hg.not_ge,
            (hu.trans_le hk).not_ge,hk.not_gt]
        simp
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        unfold incoming atV
        split_ifs <;> norm_num
  change _ ≤ (∑ i ∈ range n, flow a l x i) + _
  rw [balance hc]
  unfold atV
  split_ifs <;> omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
theorem debt_limit (h : Trail a n) (le : v ≤ m) :
    (debt a n v m).card ≤ (exits a n m).card + 1 := by
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := debt a n v m
  let s := exits a n m
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b := fun _ hh => mem_range.mpr (mem_filter.mp hh).2
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    exact mem_range.mpr ((mem_filter.mp hi).2.2.1.trans_le le)
  have ex := exhausted h (square m)
    (by intros; simp [square,and_comm]) (by
      intro x y z hy hz
      simp [square] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have bound : ∀ x ∈ b, (∑ i ∈ c, atV x (a (i+1))) ≤
      (∑ i ∈ range n, flow a l x i) + (if x ∈ s then 1 else 0) +
        atV x (a n) := by
    intro x hx
    by_cases hxs : x ∈ s
    · have hz : ∑ i ∈ c, atV x (a (i+1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : x ≠ a (i+1) := by
          intro e
          exact (mem_filter.mp hi).2.2.2 (e ▸ nested le (mem_filter.mp hxs).1)
        simp [atV,hn]
      rw [hz,balance (hstop x).1]
      have hp := nonneg a l x (stop x)
      simp only [atV,hxs,↓reduceIte]
      split_ifs <;> omega
    · have he : stop x = n := by
        apply le_antisymm (hstop x).1.bound
        by_contra! ht
        obtain ⟨ha,hf⟩ := (hstop x).2 ht
        have hx' : x < m := mem_range.mp hx
        simp [l,square,← ha,hx'] at hf
        exact hxs (mem_filter.mpr
          ⟨mem_active.mpr ⟨_,ht,ha.symm,hf⟩,hx'⟩)
      have hk := (hstop x).1
      rw [he] at hk
      have hh : (∑ i ∈ c, atV x (a (i+1))) ≤
          ∑ i ∈ range n, incoming a l x i := by
        calc
          _ = ∑ i ∈ c, incoming a l x i := by
            apply sum_congr rfl
            intro i hi
            have hn := (mem_filter.mp hi).2.1
            simp [incoming,l,square,not_lt.mpr hn]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _
            unfold incoming atV
            split_ifs <;> norm_num
      rw [balance hk]
      have hp : 0 ≤ atV x (a 0) := by unfold atV; split <;> norm_num
      simp only [hxs,↓reduceIte]
      omega
  have total := sum_le_sum bound
  rw [sum_comm, sum_add_distrib, sum_add_distrib, zero_sum b hl] at total
  have counts : ∀ i ∈ c, (∑ x ∈ b, atV x (a (i+1))) = 1 := by
    intro i hi
    simp [atV,hc i hi]
  rw [sum_congr rfl counts] at total
  have sf : b.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hs hx)
  have endpt : (∑ x ∈ b, atV x (a n)) ≤ 1 := by
    simp [atV]
    split <;> norm_num
  rw [← sum_filter,sf] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  change c.card ≤ s.card + 1
  omega
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (clean_band)
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.FlipUnited.BackPart.RatioBridge (dip)
theorem step_cost (h : Trail a n) (hu : u < k) (km : k ≤ m)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    (∑ x ∈ xs, ((ts.filter fun t => t.Coprime x).card)) ≤
      (exits a n k).card + (dip a n m k u xs).card + 1 := by
  let l := fun i => stair m k u (a i) (a (i+1))
  have ex := exhausted h (stair m k u)
    (by intros; unfold stair; congr 1; apply propext; omega) (by
      intro x y z hy hz
      simp [stair] at hz ⊢
      omega)
  obtain ⟨stop,hs⟩ := cuts_exist a l n ex
  have zero : ∑ x ∈ range m, total a n m k u x = 0 := by
    apply zero_sum (l := l)
    simp only [l,stair,decide_eq_true_eq,mem_range]
    exact fun _ _ e => ⟨e.1,e.2.1⟩
  let c := fun x => (ts.filter fun t => t.Coprime x).card
  have pay (x : ℕ) (xm : x ∈ range m) :
      (if x ∈ xs then (c x : ℤ) else 0) ≤
      total a n m k u x + atV x (a n) +
        (if x ∈ exits a n k then 1 else 0) +
        (if x ∈ dip a n m k u xs then 1 else 0) := by
    replace xm := mem_range.mp xm
    by_cases yes : x ∈ xs
    · obtain ⟨kx,_,cap⟩ := hx x yes
      have z := stair_pay h ts (by omega) xm hu kx cap ht
      rw [if_pos yes]
      unfold c
      split_ifs <;> omega
    rw [if_neg yes]
    by_cases neg : total a n m k u x < 0
    · have e := deficit (hs x).1 neg
      change total a n m k u x = -1 ∧ _ at e
      rw [e.1]
      by_cases eq : x = a n
      · unfold atV; split_ifs <;> omega
      have lt := lt_of_le_of_ne (hs x).1.bound (fun z => eq (z ▸ e.2.2.1))
      have bad := ((hs x).2 lt).2
      have ed := e.2.2.1
      simp [l,stair,← ed,xm] at bad
      by_cases high : k ≤ x
      · have mem : x ∈ dip a n m k u xs := mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_Ico.mpr ⟨high,xm⟩,yes⟩,e.1,
            mem_active.mpr ⟨_,lt,ed.symm,by omega⟩⟩
        rw [if_pos mem]
        unfold atV; split_ifs <;> omega
      have mem : x ∈ exits a n k := mem_filter.mpr
        ⟨mem_active.mpr ⟨_,lt,ed.symm,by omega⟩,by omega⟩
      rw [if_pos mem]
      unfold atV; split_ifs <;> omega
    unfold atV; split_ifs <;> omega
  have le := sum_le_sum pay
  have sub : xs ⊆ range m :=
    fun x h => mem_range.mpr (hx x h).2.1
  have eq : (range m).filter (· ∈ xs) = xs := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun t => ⟨sub t,t⟩⟩
  have sz : ((range m).filter (· ∈ exits a n k)).card ≤
      (exits a n k).card :=
    card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have width : ((range m).filter (· ∈ dip a n m k u xs)).card ≤
      (dip a n m k u xs).card := by
    exact card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have endpoint : ∑ x ∈ range m, atV x (a n) ≤ 1 := by
    simp [atV]
    split <;> omega
  simp only [sum_add_distrib,zero,← sum_filter,eq,sum_const,nsmul_eq_mul,
    mul_one] at le
  change (∑ x ∈ xs, c x) ≤ _
  rw [← Nat.cast_sum] at le
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (first_high)
theorem local_returns (h : Trail a n) (_bc : b ≤ c)
    (pos : 0 < b) (tc : t < c) (ht : t ∈ Active a n c) :
    ((Ico b c).filter (t.Coprime ·)).card ≤
      2 * ((((Ico b c).filter (t.Coprime ·)) ∩ Active a n t).card +
        (exits a n c).card + 1) := by
  obtain ⟨i,hi,eq,le,out⟩ := first_high ht
  have pref : Trail a i := ⟨h.start,h.pos,
    fun j hj => h.cop j (hj.trans hi),
    fun j hj => h.fresh j (hj.trans hi),
    fun j hj => h.least j (hj.trans hi)⟩
  have sub : exits a i c ⊆ exits a n c := by
    intro z hz
    obtain ⟨act,lt⟩ := mem_filter.mp hz
    obtain ⟨j,hj,rfl,ge⟩ := mem_active.mp act
    exact mem_filter.mpr ⟨mem_active.mpr ⟨j,hj.trans hi,rfl,ge⟩,lt⟩
  have charge := debt_limit (v := c) pref le_rfl
  let xs := ((Ico b c).filter (t.Coprime ·)) ∩ Active a n t
  let ys := (debt a i c c).image a
  have cover : comesFrom a i t b ⊆ xs ∪ ys := by
    intro z hz
    obtain ⟨act,lo⟩ := mem_filter.mp (incoming_active hi.le hz)
    by_cases high : c ≤ z
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,he,_⟩ := mem_filter.mp hj
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨hj,high,by rwa [he],by rwa [he]⟩,rfl⟩)
    have cp : t.Coprime z := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,he,_⟩ := mem_filter.mp hj
      have hcop := h.cop j ((mem_range.mp hj).trans hi)
      rw [he] at hcop
      exact hcop.symm
    exact mem_union_left _ (mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,cp⟩,act⟩)
  have pay : (comesFrom a i t b).card ≤
      xs.card + (exits a n c).card + 1 := by
    have one := (card_image_le (f := a)).trans charge
    have two := card_le_card sub
    have three := (card_le_card cover).trans (card_union_le xs ys)
    unfold ys at three
    omega
  apply (returns_bound h hi.le eq _).trans (Nat.mul_le_mul_left _ pay)
  intro y hy
  obtain ⟨hy,cp⟩ := mem_filter.mp hy
  obtain ⟨lo,lt⟩ := mem_Ico.mp hy
  have used := h.least i hi y (by omega) (lt.trans_le le) (eq.symm ▸ cp)
  rw [eq] at used
  exact ⟨lo,used⟩
theorem lift_far (h : Trail a n) (hb : 0 < b) (bc : b+5000 = c)
    (tc : t < c) (ht : t ∈ Active a n c)
    (pr : y.Prime) (low : 43 ≤ y) (lt : y < t) (yb : y < b)
    (eb : (exits a n b).card ≤ 104) (ec : (exits a n c).card ≤ 104)
    (many : 800 ≤ cnt t b c) : y ∈ Active a n b := by
  by_contra miss
  let xs := (Ico b c).filter t.Coprime ∩ Active a n t
  have cover : xs ⊆ (debt a n b b).image a ∪
      (Icc ((b-1)/y+1) ((c-1)/y)).image (y * ·) := by
    intro z hz
    obtain ⟨hz,act⟩ := mem_inter.mp hz
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hz).1
    by_cases dv : y ∣ z
    · obtain ⟨j,rfl⟩ := dv
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul pr.pos,mul_comm]
        omega
      rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
      omega
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cp := (pr.coprime_iff_not_dvd.mpr dv).symm
    obtain ⟨j,hj,edge⟩ := h.least i hi y pr.pos (lt.trans_le ge)
      (eq.symm ▸ cp)
    rcases edge with ⟨e,f⟩|⟨e,f⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),by omega,by omega,by rwa [f]⟩,e.trans eq⟩)
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,e,by omega⟩))
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (debt_limit h le_rfl)) card_image_le))
  rw [Nat.card_Icc] at bound
  have gap : (c-1)/y < (b-1)/y+118 := by
    rw [Nat.div_lt_iff_lt_mul pr.pos,add_mul]
    have := (Nat.div_lt_iff_lt_mul pr.pos).mp
      (show (b-1)/y < (b-1)/y+1 by omega)
    rw [add_mul,one_mul] at this
    omega
  have pay := local_returns h (by omega) hb tc ht
  change cnt t b c ≤ 2*(xs.card+(exits a n c).card+1) at pay
  omega
theorem lift_prime (h : Trail a n) (hb : 0 < b) (bc : b+1400 = c)
    (tc : t < c) (ht : t ∈ Active a n c)
    (pr : y.Prime) (low : 43 ≤ y) (lt : y < t) (yb : y < b)
    (eb : (exits a n b).card ≤ 104) (ec : (exits a n c).card ≤ 104)
    (many : 500 ≤ cnt t b c) : y ∈ Active a n b := by
  by_contra miss
  let xs := (Ico b c).filter t.Coprime ∩ Active a n t
  have cover : xs ⊆ (debt a n b b).image a ∪
      (Icc ((b-1)/y+1) ((c-1)/y)).image (y * ·) := by
    intro z hz
    obtain ⟨hz,act⟩ := mem_inter.mp hz
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hz).1
    by_cases dv : y ∣ z
    · obtain ⟨j,rfl⟩ := dv
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul pr.pos,mul_comm]
        omega
      rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
      omega
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cp := (pr.coprime_iff_not_dvd.mpr dv).symm
    obtain ⟨j,hj,edge⟩ := h.least i hi y pr.pos (lt.trans_le ge)
      (eq.symm ▸ cp)
    rcases edge with ⟨e,f⟩|⟨e,f⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),by omega,by omega,by rwa [f]⟩,e.trans eq⟩)
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,e,by omega⟩))
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (debt_limit h le_rfl)) card_image_le))
  rw [Nat.card_Icc] at bound
  have gap : (c-1)/y < (b-1)/y+34 := by
    rw [Nat.div_lt_iff_lt_mul pr.pos,add_mul]
    have := (Nat.div_lt_iff_lt_mul pr.pos).mp
      (show (b-1)/y < (b-1)/y+1 by omega)
    rw [add_mul,one_mul] at this
    omega
  have pay := local_returns h (by omega) hb tc ht
  change cnt t b c ≤ 2*(xs.card+(exits a n c).card+1) at pay
  omega
theorem lift_row (h : Trail a n) (bc : b ≤ c)
    (hb : 0 < b) (tc : t < c) (yb : y < b) (ht : t ∈ Active a n c)
    (hy : 0 < y) (lt : y < t)
    (rich : (shared b c t).card + 2*((exits a n b).card+1) +
      2*((exits a n c).card+1) <
      2*(shared b c (t*y)).card) : y ∈ Active a n b := by
  by_contra miss
  let xs := shared b c t ∩ Active a n t
  let ys := shared b c (t*y)
  have cost : (shared b c t).card ≤ 2*(xs.card+(exits a n c).card+1) :=
    local_returns h bc hb tc ht
  have sub : xs ∪ ys ⊆ shared b c t := by
    intro z hz
    rcases mem_union.mp hz with hx | hx
    · exact (mem_inter.mp hx).1
    obtain ⟨hz,cp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hz,(Nat.coprime_mul_iff_left.mp cp).1⟩
  have inter : xs ∩ ys ⊆ (debt a n b b).image a := by
    intro z hz
    obtain ⟨hz,hyz⟩ := mem_inter.mp hz
    obtain ⟨_,act⟩ := mem_inter.mp hz
    obtain ⟨hl,cop⟩ := mem_filter.mp hyz
    have lo := (mem_Ico.mp hl).1
    have cp := (Nat.coprime_mul_iff_left.mp cop).2.symm
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    obtain ⟨j,hj,edge⟩ := h.least i hi y hy (lt.trans_le ge) (eq.symm ▸ cp)
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by omega,by rw [r]; exact miss⟩,l.trans eq⟩
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : (xs ∩ ys).card ≤ (exits a n b).card+1 :=
    (card_le_card inter).trans (card_image_le.trans
      (debt_limit h le_rfl))
  have total := card_union_add_card_inter xs ys
  have := card_le_card sub
  unfold ys at *
  omega
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
theorem sevenWide {w : ℕ} (hw : 0 < w) (small : w ≤ 6150000) :
    w.primeFactors.card ≤ 7 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 6150000 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 7 < s.card at many
  have excess : (p \ s).card+2 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_add] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
theorem improved {w a b r e : ℕ} (hw : 0 < w) (ha : 0 < a)
    (ab : a ≤ b) (even : 2 ∣ w)
    (size : w.primeFactors.card ≤ e+1)
    (den : (r:ℚ)/10000 ≤ density w.primeFactors) :
    r*(b-a) ≤ 10000*(((Ico a b).filter w.Coprime).card+2^e) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,hw.ne'⟩
  have le := (parity_error prime two (b-1)).2.1
  have hi := (parity_error prime two (a-1)).2.2
  have join : allowed w.primeFactors 0 (b-1) =
      allowed w.primeFactors 0 (a-1) ∪ ((Ico a b).filter w.Coprime) := by
    rw [coprime_set hw,coprime_set hw]
    ext i
    simp only [mem_union,mem_filter,mem_Ioc,mem_Ico]
    grind
  have dis : Disjoint (allowed w.primeFactors 0 (a-1))
      ((Ico a b).filter w.Coprime) := by
    rw [coprime_set hw]
    apply disjoint_left.mpr
    simp only [mem_filter,mem_Ioc,mem_Ico]
    grind
  rw [join,card_union_of_disjoint dis,Nat.cast_add] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  rw [pow_succ] at up
  have low : a-1 ≤ b-1 := by omega
  have mul := mul_le_mul_of_nonneg_left den
    (show 0 ≤ ((b-1 : ℕ):ℚ)-(↑(a-1 : ℕ):ℚ) from
      sub_nonneg.mpr (by exact_mod_cast low))
  rw [show b-a = (b-1)-(a-1) by omega,← Nat.cast_le (α := ℚ)]
  push_cast [Nat.cast_sub low]
  linarith
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
theorem three {w : ℕ} (hw : 0 < w) (small : w ≤ 209) :
    w.primeFactors.card ≤ 3 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7}
  have top : ∏ q ∈ p \ s, q ≤ 11^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 11^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 209 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 210 := by decide
  have np : p.card = 4 := by decide
  by_contra! many
  change 3 < s.card at many
  have excess : (p \ s).card ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 11) excess).trans bot
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 11) (n := (p \ s).card)
  omega
noncomputable def penalty3 (p : ℕ) : ℚ :=
  if p ∈ ({2,3,5} : Finset ℕ) then
    (6/7) / (1 - 1/(p : ℚ)) else 1
theorem sharp3 {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 3) (t : Finset ℕ) (miss : ∀ p ∈ t, p ∉ s) :
    (6/7 : ℚ)^3 ≤ density s *
      ∏ p ∈ ({2,3,5} : Finset ℕ) \ t, penalty3 p := by
  let ps : Finset ℕ := {2,3,5}
  have per (p : ℕ) (hp : p ∈ s) :
      (6/7 : ℚ) ≤ (1-1/(p : ℚ))*penalty3 p := by
    have pr := prime p hp
    by_cases ge : 7 ≤ p
    · have big : (7 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 7) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5} : Finset ℕ) at miss
      rw [penalty3,if_neg miss]
      linarith
    have low : p < 7 := by omega
    interval_cases p <;> norm_num [penalty3] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 6/7)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty3 p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h <;> subst p <;> norm_num [penalty3]
    unfold penalty3
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty3 p ≤ ∏ p ∈ ps \ t, penalty3 p := by
    have eq : ∏ p ∈ s, penalty3 p =
        ∏ p ∈ ps \ t, (if p ∈ s then penalty3 p else 1) := by
      rw [← prod_filter]
      symm
      apply prod_subset (fun p hp => (mem_filter.mp hp).2)
      intro p hp no
      exact if_neg (fun h => no (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨h,fun ht => miss p ht hp⟩,hp⟩))
    rw [eq]
    apply prod_le_prod
    · intro p _
      split <;> linarith [add p]
    intro p _
    split <;> linarith [add p]
  have le := prod.trans (mul_le_mul_of_nonneg_left cost (density_range prime).1)
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 6/7)
    (by norm_num) size
  exact lo.trans le
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
theorem pair_dip {p : ℕ} (h : Trail a n) (pr : p.Prime)
    (pk : p < k) (xs : Finset ℕ)
    (hx : x ∈ dip a n m k p xs)
    (old : x ∈ dip a n m k (p-1) xs) : p ∣ x := by
  obtain ⟨hx,eq,act⟩ := mem_filter.mp hx
  obtain ⟨kx,xm⟩ := mem_Ico.mp (mem_sdiff.mp hx).1
  obtain ⟨j,hj,ej,ge⟩ := mem_active.mp act
  by_contra no
  have cp := (pr.coprime_iff_not_dvd.mpr no).symm
  obtain ⟨i,hi,edge⟩ := h.least j hj p pr.pos ge
    (show (a j).Coprime p by rwa [ej])
  rw [ej] at edge
  have hin := hi.trans hj
  have eq0 := (mem_filter.mp old).2.1
  let f (u : ℕ) := flow a (fun j => stair m k u (a j) (a (j+1))) x
  have z : (∑ r ∈ range n, (f p r - f (p-1) r)) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (eq.trans eq0.symm)
  have only : (∑ r ∈ range n, (f p r - f (p-1) r)) =
      f p i - f (p-1) i := by
    apply sum_eq_single_of_mem i (mem_range.mpr hin)
    intro r hr ne
    have miss : ¬ Same (a r) (a (r+1)) x p := by
      intro pair
      have swap {y z w t : ℕ} (h1 : Same y z x p) (h2 : Same w t x p) :
          Same y z w t := by unfold Same at *; omega
      rcases lt_or_gt_of_ne ne with l|g
      · exact h.fresh i hin ⟨r,l,swap pair edge⟩
      exact h.fresh r (mem_range.mp hr) ⟨i,g,swap edge pair⟩
    by_cases l : x = a r
    · have ne : a (r+1) ≠ p := fun e => miss (.inl ⟨l.symm,e⟩)
      simp only [f,flow,stair,decide_eq_true_eq,atV,← l]
      split_ifs <;> omega
    by_cases t : x = a (r+1)
    · have ne : a r ≠ p := fun e => miss (.inr ⟨e,t.symm⟩)
      simp only [f,flow,stair,decide_eq_true_eq,atV,← t]
      split_ifs <;> omega
    simp [f,flow,atV,l,t]
  rw [only] at z
  have := pr.pos
  rcases edge with ⟨l,r⟩|⟨l,r⟩ <;>
    simp only [f,flow,stair,l,r,decide_eq_true_eq,atV] at z <;>
    split_ifs at z <;> omega
variable {v b p : ℕ}
theorem twin (h : Trail a n) (pr : p.Prime) (big : 43 ≤ p)
    (pk : p < k) (km : k ≤ m) (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) < p)
    (ht : ∀ t ∈ ts, p < t ∧ t ∈ Active a n m) :
    2*(∑ x ∈ xs, (ts.filter fun t => t.Coprime x).card) + xs.card ≤
      2*((exits a n k).card+1) + (m-k) + m/43+1 := by
  have pay (y : ℕ) (lo : p-1 ≤ y) (hi : y ≤ p) :=
    step_cost h (hi.trans_lt pk) km xs ts (by
      intro x xh
      obtain ⟨l,r,cap⟩ := hx x xh
      refine ⟨l,r,fun i lt e => ?_⟩
      have := cap i lt e
      omega) (fun t th => ⟨hi.trans_lt (ht t th).1,(ht t th).2⟩)
  let A := dip a n m k p xs
  let B := dip a n m k (p-1) xs
  have sub : A ∪ B ⊆ Ico k m \ xs := by
    intro x xx
    rcases mem_union.mp xx with l|r
    · exact (mem_filter.mp l).1
    exact (mem_filter.mp r).1
  have inner : A ∩ B ⊆ (range (m/43+1)).image (p * ·) := by
    intro x xx
    obtain ⟨l,r⟩ := mem_inter.mp xx
    have xm := (mem_Ico.mp (mem_sdiff.mp (mem_filter.mp l).1).1).2
    obtain ⟨j,eq⟩ := pair_dip h pr pk xs l r
    have := Nat.mul_le_mul_right j big
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le (by decide : 0 < 43)).mpr
        (by rw [mul_comm]; omega))),eq.symm⟩
  have le := (card_le_card inner).trans card_image_le
  rw [card_range] at le
  have inc : xs ⊆ Ico k m :=
    fun x xx => mem_Ico.mpr ⟨(hx x xx).1,(hx x xx).2.1⟩
  have size := card_le_card sub
  have := card_sdiff_add_card_eq_card inc
  rw [Nat.card_Ico] at this
  have := card_union_add_card_inter A B
  have a1 := pay p (by omega) le_rfl
  have a2 := pay (p-1) le_rfl (by omega)
  unfold A B at *
  omega
theorem local_rows {w r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (pr : p.Prime) (up : u ≤ p) (big : 43 ≤ p) (pk : p < k)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (ts : Finset ℕ) (sub : ∀ t ∈ ts, p < t ∧ t ∈ Active a n m)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ ts, r+w ≤ cnt (u*t) k m) :
    2*(ts.card*r) + q ≤ 2*(b+1)+(m-k)+m/43+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ w := by
    have part : c ⊆ debt a n v k := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,by omega,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge lt
    exact card_image_le.trans ((card_le_card part).trans loss)
  let xs := ((Ico k m).filter u.Coprime) \ bad
  have pay := twin h pr big pk km xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,cop⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    refine ⟨l,g,?_⟩
    intro i hi e
    by_contra! high
    have gt : u < a (i+1) := by
      by_contra! le
      exact no (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_range.mpr hi,by omega,by omega⟩,e⟩)
    obtain ⟨j,hj,edge⟩ := h.least i hi u hu gt (e.symm ▸ cop.symm)
    rw [e] at edge
    rcases edge with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact no (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),ex.symm ▸ l,ey⟩,ex⟩)
    have := ceiling_fresh h (hj.trans hi) ex (hu.trans uv) cp fr
    omega) sub
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t ht)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  have := Nat.mul_le_mul_left 2 bill
  omega
variable {c t y : ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
structure Rates : Prop where
  all : ∀ {x l r : ℕ}, 0 < x → x ≤ 2000000 → 0 < l → l ≤ r →
    1800*(r-l) ≤ 10000*(cnt x l r+64)
  odd : ∀ {x l r : ℕ}, 0 < x → x ≤ 25000 → ¬ 2 ∣ x → 0 < l → l ≤ r →
    3836*(r-l) ≤ 10000*(cnt x l r+31)
  prime : ∀ {u t l r : ℕ}, 0 < u → u ≤ 80 → t.Prime → 43 ≤ t →
    0 < l → l ≤ r → 2600*(r-l) ≤ 10000*(cnt (u*t) l r+15)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
structure Strip (a : ℕ → ℕ) (n u v k p : ℕ) : Prop where
  trail : Trail a n
  low : 1 ≤ u
  high : u ≤ 80
  up : u ≤ p
  pr : p.Prime
  lo : 4272 ≤ v
  hi : v < 12500
  vk : v ≤ k
  kv : 3885+k ≤ 2*v
  prop : 10000*k ≤ 13456*v+21384
  cp : u.Coprime v
  fr : ¬ Spent a n u v
  size : (exits a n k).card ≤ 4*u+926
  loss : (debt a n v k).card ≤ 242+(2*v-k-3885)/15
  roof : ∀ t ∈ Active a n (2*v), t < 2*v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem few_rows (rates : Rates) (s : Strip a n u v k p)
    (sm : p = 43) (l : 2*v ≤ m+1400) (r : m ≤ 2*v) :
    (exits a n m).card ≤ 64 := by
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,_⟩ := s
  let ts := (exits a n m).filter (p < ·)
  have sub : exits a n m ⊆ range (p+1) ∪ ts := by
    intro x hx
    by_cases gt : p < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  let w := 1800*(m-k)/10000-64-(242+(2*v-k-3885)/15)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 25000) :
      w+(242+(2*v-k-3885)/15) ≤ cnt (u*t) k m := by
    have := rates.all (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul us small).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ m)
    unfold w
    omega
  have info (t : ℕ) (ht : t ∈ ts) : p < t ∧ t ∈ Active a n m :=
    ⟨(mem_filter.mp ht).2,(mem_filter.mp (mem_filter.mp ht).1).1⟩
  have pay := local_rows h (by omega) (by omega) vk (by omega : k ≤ m)
    cp fr pr up (by omega) (by omega) size loss ts info
    (many 1 (by decide) (by decide)) (by
      intro t ht
      have := (info t ht).1
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      exact many t (by omega) (by omega))
  by_contra! bad
  have := Nat.mul_le_mul_right w (show 20 ≤ ts.card by omega)
  unfold w at *
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sevenRows : Finset ℕ := {47,53,59,61,67,71,73}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem last_cap (rates : Rates) (s : Strip a n u v k 43)
    (act : t ∈ Active a n c)
    (mode : c = 2*v ∧ ¬ 2 ∣ t ∨ c = 3*v) : t ≤ 72 := by
  by_contra! high
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,roof⟩ := id s
  let j := 2*v-1400
  have eq : j+1400 = 2*v := by unfold j; omega
  have eb := few_rows rates s rfl eq.ge (by omega)
  have ec := few_rows rates s rfl (by omega) (le_refl (2*v))
  have ac := nested (by omega : 2*v ≤ c) act
  have tcap := roof t ac
  let ts := sevenRows
  have big : 7 ≤ ts.card := by decide
  have sub : ∀ y ∈ ts, 43 < y ∧ y ≤ 73 ∧ y.Prime := by decide
  have info (y : ℕ) (hy : y ∈ ts) : 43 < y ∧ y ∈ Active a n j := by
    obtain ⟨gt,lt,prime⟩ := sub y hy
    refine ⟨gt,?_⟩
    rcases (show y ≤ t by omega).eq_or_lt with e|l
    · exact e.symm ▸ nested (by omega) act
    rcases mode with ⟨_,odd⟩|far
    · apply lift_prime h (by omega) eq tcap ac prime (by omega) l
        (by omega) (eb.trans (by decide)) (ec.trans (by decide))
      have := rates.odd (by omega : 0 < t) (by omega) odd
        (by omega : 0 < j) (by omega : j ≤ 2*v)
      omega
    have both : 2*v ≤ j+5000 := by omega
    have sube : exits a n (j+5000) ⊆ exits a n (2*v) := by
      intro z hz
      have a0 := nested both (mem_filter.mp hz).1
      exact mem_filter.mpr ⟨a0,roof z a0⟩
    apply lift_far h (by omega : 0 < j) rfl (by omega)
      (nested (by omega : j+5000 ≤ c) act) prime (by omega) l
      (by omega) (eb.trans (by decide))
      ((card_le_card sube).trans (ec.trans (by decide)))
    have := rates.all (by omega : 0 < t) (by omega)
      (by omega : 0 < j) (by omega : j ≤ j+5000)
    omega
  let w := 2600*(j-k)/10000-15-(242+(2*v-k-3885)/15)
  have non : 0 < ts.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp non
  have many (t : ℕ) (ht : t ∈ ts) :
      w+(242+(2*v-k-3885)/15) ≤ cnt (u*t) k j := by
    obtain ⟨l,r,prime⟩ := sub t ht
    have := rates.prime (by omega : 0 < u) us prime (by omega)
      (by omega : 0 < k) (by omega : k ≤ j)
    unfold w
    omega
  have le : cnt (u*x) k j ≤ cnt (u*1) k j := by
    rw [mul_one]
    apply card_le_card
    intro y hy
    obtain ⟨mem,co⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem,(Nat.coprime_mul_iff_left.mp co).1⟩
  have pay := local_rows h (by omega) (by omega) vk (by omega : k ≤ j)
    cp fr pr up (by omega) (by omega) size loss ts info
    ((many x hx).trans le) many
  have := Nat.mul_le_mul_right w big
  unfold w at *
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
theorem plain_cost (h : Trail a n) (hu : u < k) (km : k ≤ m)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    (∑ x ∈ xs, ((ts.filter fun t => t.Coprime x).card + 1)) ≤
      (exits a n k).card + (m-k) + 1 := by
  let l := fun i => stair m k u (a i) (a (i+1))
  have ex := exhausted h (stair m k u)
    (by intros; unfold stair; congr 1; apply propext; omega) (by
      intro x y z hy hz
      simp [stair] at hz ⊢
      omega)
  obtain ⟨stop,hs⟩ := cuts_exist a l n ex
  have zero : ∑ x ∈ range m, total a n m k u x = 0 := by
    apply zero_sum (l := l)
    simp only [l,stair,decide_eq_true_eq,mem_range]
    exact fun _ _ e => ⟨e.1,e.2.1⟩
  let c := fun x => (ts.filter fun t => t.Coprime x).card
  have pay (x : ℕ) (xm : x ∈ range m) :
      (if x ∈ xs then (c x : ℤ)+1 else 0) ≤
      total a n m k u x + atV x (a n) +
        (if x ∈ exits a n k then 1 else 0) +
        (if x ∈ Ico k m then 1 else 0) := by
    replace xm := mem_range.mp xm
    by_cases yes : x ∈ xs
    · obtain ⟨kx,_,cap⟩ := hx x yes
      have z := stair_pay h ts (by omega) xm hu kx cap ht
      rw [if_pos yes,if_pos (mem_Ico.mpr ⟨kx,xm⟩)]
      unfold c
      split <;> omega
    rw [if_neg yes]
    change 0 ≤ (∑ i ∈ range n, flow a l x i) + _ + _ + _
    rw [balance (hs x).1]
    have z := nonneg a l x (stop x)
    have key : x = a (stop x) → x ≠ a n → x ∉ Ico k m →
        x ∈ exits a n k := by
      intro eq ne no
      have lt := lt_of_le_of_ne (hs x).1.bound (fun e => ne (e ▸ eq))
      have bad := ((hs x).2 lt).2
      simp [l,stair,← eq,xm] at bad
      simp [xm] at no
      exact mem_filter.mpr
        ⟨mem_active.mpr ⟨_,lt,eq.symm,by omega⟩,by omega⟩
    unfold atV
    split_ifs <;> first | omega | grind
  have le := sum_le_sum pay
  have sub : xs ⊆ range m :=
    fun x h => mem_range.mpr (hx x h).2.1
  have eq : (range m).filter (· ∈ xs) = xs := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun t => ⟨sub t,t⟩⟩
  have sz : ((range m).filter (· ∈ exits a n k)).card ≤
      (exits a n k).card :=
    card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have width : ((range m).filter (· ∈ Ico k m)).card ≤ m-k := by
    rw [← Nat.card_Ico]
    exact card_le_card (fun _ hh => (mem_filter.mp hh).2)
  have endpoint : ∑ x ∈ range m, atV x (a n) ≤ 1 := by
    simp [atV]
    split <;> omega
  simp only [sum_add_distrib,zero,← sum_filter,eq,sum_const,nsmul_eq_mul,
    mul_one] at le
  change (∑ x ∈ xs, (c x + 1)) ≤ _
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rw [← Nat.cast_sum] at le
  omega
variable {v b : ℕ}
theorem plain_rows {w r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (ts : Finset ℕ) (sub : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ ts, r+w ≤ cnt (u*t) k m) :
    ts.card*r + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ w := by
    have part : c ⊆ debt a n v k := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,by omega,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge lt
    exact card_image_le.trans ((card_le_card part).trans loss)
  let xs := ((Ico k m).filter u.Coprime) \ bad
  have pay := plain_cost h (uv.trans_le vk) km xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,cop⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    refine ⟨l,g,?_⟩
    intro i hi e
    by_contra! gt
    obtain ⟨j,hj,edge⟩ := h.least i hi u hu gt (e.symm ▸ cop.symm)
    rw [e] at edge
    rcases edge with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact no (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),ex.symm ▸ l,ey⟩,ex⟩)
    have := ceiling_fresh h (hj.trans hi) ex (hu.trans uv) cp fr
    omega) sub
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t ht)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at pay
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  exact (Nat.add_le_add bill large).trans
    (pay.trans (Nat.add_le_add_right (Nat.add_le_add_right size _) _))
variable {p : ℕ}
theorem price_few (rates : Rates) (s : Strip a n u v k p)
    (cut : (debt a n v k).card ≤ 151+(2*v-k-3885)/15)
    (sm : p = 43) (l : 2*v ≤ m+2040) (r : m ≤ 2*v) :
    (exits a n m).card ≤ 64 := by
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,_⟩ := s
  let ts := (exits a n m).filter (p < ·)
  have sub : exits a n m ⊆ range (p+1) ∪ ts := by
    intro x hx
    by_cases gt : p < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  let w := 1800*(m-k)/10000-64-(151+(2*v-k-3885)/15)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 25000) :
      w+(151+(2*v-k-3885)/15) ≤ cnt (u*t) k m := by
    have := rates.all (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul us small).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ m)
    unfold w
    omega
  have info (t : ℕ) (ht : t ∈ ts) : p < t ∧ t ∈ Active a n m :=
    ⟨(mem_filter.mp ht).2,(mem_filter.mp (mem_filter.mp ht).1).1⟩
  have pay := local_rows h (by omega) (by omega) vk (by omega : k ≤ m)
    cp fr pr up (by omega) (by omega) size cut ts info
    (many 1 (by decide) (by decide)) (by
      intro t ht
      have := (info t ht).1
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      exact many t (by omega) (by omega))
  by_contra! bad
  have := Nat.mul_le_mul_right w (show 20 ≤ ts.card by omega)
  unfold w at *
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
set_option maxHeartbeats 2000000 in
theorem even7 {w a b : ℕ} (hw : 0 < w) (hi : w ≤ 6150000)
    (even : 2 ∣ w) (ha : 0 < a) (ab : a ≤ b) :
    1800*(b-a) ≤ 10000*(cnt w a b+2^6) := by
  have sz := sevenWide hw (by omega)
  have z := sharp (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
  apply improved (r := 1800) hw ha ab even sz
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem odd25 {x l r : ℕ} (hx : 0 < x) (cap : x ≤ 25000)
    (odd : ¬ 2 ∣ x) (hl : 0 < l) (hr : l ≤ r) :
    3836*(r-l) ≤ 10000*(cnt x l r+31) := by
  have sz := six (by omega : 0 < 2*x) (by omega)
  have no : 2 ∉ x.primeFactors :=
    fun h => odd (Nat.mem_primeFactors.mp h).2.1
  have pr : ∀ p ∈ (2*x).primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have z := sharp pr sz
  rw [Nat.primeFactors_mul (by decide) hx.ne',
    Nat.prime_two.primeFactors,singleton_union] at sz z
  rw [card_insert_of_notMem no] at sz
  rw [show density (insert 2 x.primeFactors) =
    (1-1/(2:ℚ))*density x.primeFactors from prod_insert no] at z
  apply scaled (r := 3836) hx hl hr (by omega : x.primeFactors.card ≤ 5)
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem prime80 {u t l r : ℕ} (hu : 0 < u) (su : u ≤ 80)
    (ht : t.Prime) (big : 43 ≤ t) (hl : 0 < l) (hr : l ≤ r) :
    2600*(r-l) ≤ 10000*(cnt (u*t) l r+15) := by
  have sz := three hu (by omega)
  have pr : ∀ p ∈ u.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have z := sharp3 pr sz ∅ (by simp)
  norm_num [penalty3] at z
  have eq : (u*t).primeFactors = insert t u.primeFactors := by
    rw [mul_comm,Nat.primeFactors_mul ht.ne_zero hu.ne',
      ht.primeFactors,singleton_union]
  apply scaled (r := 2600) (Nat.mul_pos hu ht.pos) hl hr
    (show (u*t).primeFactors.card ≤ 4 by
      rw [eq]
      exact (card_insert_le _ _).trans (by omega))
  rw [eq]
  by_cases mem : t ∈ u.primeFactors
  · rw [insert_eq_of_mem mem]
    linarith
  rw [show density (insert t u.primeFactors) =
    (1-1/(t:ℚ))*density u.primeFactors from prod_insert mem]
  have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 43)
    (show (43:ℚ) ≤ t by exact_mod_cast big)
  have := mul_le_mul_of_nonneg_right le (density_range pr).1
  linarith
set_option maxHeartbeats 2000000 in
theorem odd2m {x l r : ℕ} (hx : 0 < x) (cap : x ≤ 2000000)
    (odd : ¬ 2 ∣ x) (hl : 0 < l) (hr : l ≤ r) :
    3600*(r-l) ≤ 10000*(cnt x l r+63) := by
  have sz := sevenWide (by omega : 0 < 2*x) (by omega)
  have no : 2 ∉ x.primeFactors :=
    fun h => odd (Nat.mem_primeFactors.mp h).2.1
  have pr : ∀ p ∈ (2*x).primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have z := sharp pr sz
  rw [Nat.primeFactors_mul (by decide) hx.ne',
    Nat.prime_two.primeFactors,singleton_union] at sz z
  rw [card_insert_of_notMem no] at sz
  rw [show density (insert 2 x.primeFactors) =
    (1-1/(2:ℚ))*density x.primeFactors from prod_insert no] at z
  apply scaled (r := 3600) hx hl hr (by omega : x.primeFactors.card ≤ 6)
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem tiny_rates : Rates := by
  refine ⟨?_,@odd25,@prime80⟩
  intro x l r hx hi hl hr
  by_cases dv : 2 ∣ x
  · exact even7 hx (by omega) dv hl hr
  have := odd2m hx hi dv hl hr
  omega
variable {a : ℕ → ℕ} {n v d : ℕ}
set_option maxHeartbeats 2000000 in
theorem seen_one (h : Trail a n) {i : ℕ} (hi : i < n) :
    Spent a n (a i) 1 := by
  rcases eq_or_lt_of_le (show 1 ≤ a (i+1) from h.pos _) with e|e
  · exact ⟨i,hi,Or.inl ⟨rfl,e.symm⟩⟩
  obtain ⟨j,hj,he⟩ := h.least i hi 1 (by decide) e (by simp)
  exact ⟨j,hj.trans hi,he⟩
set_option maxHeartbeats 2000000 in
theorem unit_reverse (bl : Blocked a n d v 1) : False := by
  obtain ⟨h,hd,hv,_,ne,_,an,fr,_⟩ := bl
  have big : v < d*v := by nlinarith
  cases n with
  | zero => have := h.start; omega
  | succ n =>
    have cp := h.cop n (by omega)
    rw [an] at cp
    have cv := (Nat.coprime_mul_iff_right.mp cp).2
    obtain ⟨j,hj,he⟩ := h.least n (by omega) v hv (by omega) cv
    apply fr
    rcases he with ⟨_,e⟩|⟨e,_⟩
    · rw [← e]
      exact seen_one h (by omega)
    rw [← e]
    exact seen_one h (by omega)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
theorem window_error {w b : ℕ} (L : ℕ) (hw : 0 < w) (hb : 0 < b) :
    |((shared b (b+L) w).card : ℚ) -
      L*density w.primeFactors| ≤ 2^w.primeFactors.card-1 := by
  have h := discrepancy (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (by omega : b-1 ≤ b+L-1)
  rw [coprime_set hw] at h
  have eq : Ioc (b-1) (b+L-1) = Ico b (b+L) := by
    ext; simp; omega
  have dif : ((b+L-1 : ℕ) : ℚ) - ((b-1 : ℕ) : ℚ) = L := by
    rw [Nat.cast_sub hb,
      Nat.cast_sub (by omega : 1 ≤ b+L)]
    push_cast
    ring
  rw [eq,dif] at h
  exact h
def gain (L E t y : ℕ) : Prop :=
  L*density t.primeFactors + (2^t.primeFactors.card-1) + E <
    2*(L*density (t*y).primeFactors - (2^(t*y).primeFactors.card-1))
noncomputable instance (L E t y : ℕ) : Decidable (gain L E t y) := by
  unfold gain
  infer_instance
variable {a : ℕ → ℕ} {n b t y L E : ℕ}
theorem push_row (h : Trail a n) (hb : 0 < b) (tb : t < b)
    (ht : t ∈ Active a n (b+L)) (hy : 0 < y) (lt : y < t)
    (fee : 2*((exits a n b).card+1)+2*((exits a n (b+L)).card+1) ≤ E)
    (ok : gain L E t y) : y ∈ Active a n b := by
  have pos : 0 < t := by omega
  have up := (abs_le.mp (window_error L pos hb)).2
  have lo := (abs_le.mp (window_error L (Nat.mul_pos pos hy) hb)).1
  apply lift_row h (by omega) hb (by omega) (by omega) ht hy lt
  rw [add_assoc]
  apply (Nat.add_le_add_left fee _).trans_lt
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  unfold gain at ok
  linarith
variable {u v k d : ℕ}
theorem blocked_cost {s : Finset ℕ} {d x y : ℕ} (h : Blocked a n d x y)
    (hs : ∀ z ∈ s, 0 < z ∧ L ≤ z ∧ z < d*y ∧ (d*x).Coprime z) :
    s.card ≤ 2 * (comesFrom a n (d*x) L).card := by
  obtain ⟨ht,_,_,_,_,_,he,_,full⟩ := h
  rw [he] at full
  apply returns_bound ht le_rfl he
  intro z hz
  obtain ⟨hp,hl,hlt,hc⟩ := hs z hz
  exact ⟨hl,full z hp hlt hc⟩
theorem sharp_rows (rates : Rates) (s : Strip a n u v k p)
    (sm : p = 43) (l : 2*v ≤ m+720) (r : m ≤ 2*v) :
    (exits a n m).card ≤ 54 := by
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,_⟩ := s
  let ts := (exits a n m).filter (p < ·)
  have sub : exits a n m ⊆ range (p+1) ∪ ts := by
    intro x hx
    by_cases gt : p < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  let w := 1800*(m-k)/10000-64-(242+(2*v-k-3885)/15)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 25000) :
      w+(242+(2*v-k-3885)/15) ≤ cnt (u*t) k m := by
    have := rates.all (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul us small).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ m)
    unfold w
    omega
  have info (t : ℕ) (ht : t ∈ ts) : p < t ∧ t ∈ Active a n m :=
    ⟨(mem_filter.mp ht).2,(mem_filter.mp (mem_filter.mp ht).1).1⟩
  have pay := local_rows h (by omega) (by omega) vk (by omega : k ≤ m)
    cp fr pr up (by omega) (by omega) size loss ts info
    (many 1 (by decide) (by decide)) (by
      intro t ht
      have := (info t ht).1
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      exact many t (by omega) (by omega))
  by_contra! bad
  have := Nat.mul_le_mul_right w (show 11 ≤ ts.card by omega)
  unfold w at *
  omega
theorem last_force (rates : Rates) (s : Strip a n u v k 43)
    (bl : Blocked a n d v u)
    (hy : 0 < y) (lt : y < d*u) (co : (d*v).Coprime y) :
    ∃ t, y ≤ t ∧ t ≤ 72 ∧ t.Coprime (d*v) ∧
      ∀ z, 0 < z → z ≤ t →
      (z < t → gain (if d = 2 then 720 else 4300) 220 t z) →
      z ∈ Active a n (2*v-720) := by
  have bill := blocked_cost (L := y) (s := {y}) bl (by
    intro z hz
    rw [mem_singleton.mp hz]
    exact ⟨hy,le_rfl,lt,co⟩)
  rw [card_singleton] at bill
  obtain ⟨t,ht⟩ := card_pos.mp
    (show 0 < (comesFrom a n (d*v) y).card by omega)
  obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl ht)
  obtain ⟨h,hd,_,_,_,_,_,_,_⟩ := bl
  have cop : t.Coprime (d*v) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hi',e,_⟩ := mem_filter.mp hi
    have cc := h.cop i (mem_range.mp hi')
    rwa [e] at cc
  let j := 2*v-720
  let L := if d = 2 then 720 else 4300
  have lo := s.lo
  have eq : j+720 = 2*v := by unfold j; omega
  have lim : t ≤ 72 := by
    by_cases two : d = 2
    · subst d
      exact last_cap rates s act (.inl ⟨rfl,
        Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.coprime_mul_iff_right.mp cop).1.symm⟩)
    exact last_cap rates s
      (nested (Nat.mul_le_mul_right v (by omega : 3 ≤ d)) act) (.inr rfl)
  have span : 2*v ≤ j+L ∧ j+L ≤ d*v := by
    unfold L
    split
    · subst d; omega
    have := Nat.mul_le_mul_right v (by omega : 3 ≤ d)
    omega
  refine ⟨t,ge,lim,cop,?_⟩
  intro z hz small test
  rcases small.eq_or_lt with rfl|l
  · exact nested (by omega) act
  apply push_row h (by omega : 0 < j) (by omega)
    (nested span.2 act) hz l _ (test l)
  have eb := sharp_rows rates s rfl eq.ge (by omega)
  have ec := sharp_rows rates s rfl (by omega) (le_refl (2*v))
  have sube : exits a n (j+L) ⊆ exits a n (2*v) := by
    intro x hx
    have a0 := nested span.1 (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨a0,s.roof x a0⟩
  have := card_le_card sube
  omega
def priceOK (u r z : ℕ) : Prop :=
  1320*density (u*z).primeFactors ≥
    (r:ℚ)+65+(2^(u*z).primeFactors.card-1)
noncomputable instance (u r z : ℕ) : Decidable (priceOK u r z) := by
  unfold priceOK
  infer_instance
def chosen : Finset ℕ :=
  {15,16,20,21,22,24,26,28,30,32,33,34,36,38,39,40,42}
def priced (u : ℕ) : Finset ℕ × ℕ × Finset ℕ :=
  match u with
  | 15 => ({17,19},462,{19,23,29})
  | 16 => ({17,19,23},347,{23,29,31})
  | 20 => ({23,25,29},347,{29,31,37})
  | 21 => ({23,29},462,{29,31,37})
  | 22 => ({23,29,31},347,{31,37,41})
  | 24 | 26 | 28 => ({29,31,37},347,{37,41,43})
  | 30 => ({31,37,41,43,47},231,{47,53,59})
  | 32 | 34 => ({37,41,43},347,{43,47,53})
  | 33 => ({37,41},462,{41,43,47})
  | 36 | 38 | 40 => ({41,43,47},347,{47,53,59})
  | 39 => ({41,43},462,{43,47,53})
  | _ => ({43,47,53,59},278,{59,61,67})
def labels : Finset ℕ := {17,19,23,25,29,31,37,41,43,47,53,59}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem tickets : ∀ u ∈ chosen, 15 ≤ u ∧
    let (ts,r,ps) := priced u
    1385 < ts.card*r+r ∧ (∀ z ∈ insert 1 ts, priceOK u r z) ∧
    12500 < ∏ p ∈ ps, p ∧
    ∀ p ∈ ps, p.Prime ∧ 9 ≤ p ∧ p < 2*u ∧
      ∀ z ∈ ts, u < z ∧ z ≤ p ∧ z ∈ labels := by
  decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem label_gain : ∀ x : Fin 73, ∀ y ∈ labels, y < x.val →
    gain 4300 220 x.val y ∧ (¬ 2 ∣ x.val → gain 720 220 x.val y) := by
  decide +kernel
theorem batch (rates : Rates) (s : Strip a n u v k 43)
    (bl : Blocked a n d v u) (du : d*u ≤ 127) (ok : u ∈ chosen)
    (price : ∀ (ts : Finset ℕ) (r : ℕ), 1385 < ts.card*r+r →
      (∀ z ∈ insert 1 ts, priceOK u r z) →
      (∀ z ∈ ts, u < z ∧ z ∈ Active a n (2*v-720)) → False) : False := by
  obtain ⟨low,test⟩ := tickets u ok
  generalize priced u = pack at test
  obtain ⟨ts,r,ps⟩ := pack
  obtain ⟨large,cost,huge,band⟩ := test
  have hi := s.hi
  have lo := s.lo
  have hd := bl.2.1
  have top := Nat.mul_le_mul_left d low
  rw [mul_comm d 15] at top
  have scale := Nat.mul_le_mul_right u hd
  have div : (∏ p ∈ ps, p) ∣ v := by
    apply prod_primes_dvd
    · intro z hz
      exact (band z hz).1.prime
    intro z hz
    obtain ⟨pr,l,g,rows⟩ := band z hz
    by_contra no
    have cop : (d*v).Coprime z := Nat.coprime_mul_iff_left.mpr
      ⟨(pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,
       (pr.coprime_iff_not_dvd.mpr no).symm⟩
    obtain ⟨t,ge,le,co,all⟩ := last_force rates s bl (by omega)
      (by omega) cop
    apply price ts r large cost
    intro y hy
    obtain ⟨gt,lt,mem⟩ := rows y hy
    refine ⟨gt,all y (by omega) (by omega) ?_⟩
    intro small
    have gain := label_gain ⟨t,by omega⟩ y mem small
    split
    · subst d
      exact gain.2 (Nat.prime_two.coprime_iff_not_dvd.mp
        (Nat.coprime_mul_iff_right.mp co).1.symm)
    exact gain.1
  have := Nat.le_of_dvd (by omega : 0 < v) div
  omega
theorem price_rows (rates : Rates) (s : Strip a n u v k 43)
    (cut : (debt a n v k).card ≤ 151+(2*v-k-3885)/15)
    (ts : Finset ℕ) (r : ℕ) (large : 1385 < ts.card*r+r)
    (test : ∀ z ∈ insert 1 ts, priceOK u r z)
    (rows : ∀ z ∈ ts, u < z ∧ z ∈ Active a n (2*v-720)) : False := by
  have lo := s.lo
  let b := 2*v-2040
  have bm : b+1320 = 2*v-720 := by unfold b; omega
  have vb : v ≤ b := by unfold b; omega
  have eb := price_few rates s cut rfl (by omega : 2*v ≤ b+2040)
    (by omega)
  have loss := (debt_limit s.trail vb).trans
    (Nat.add_le_add_right eb 1)
  have many (z : ℕ) (hz : z ∈ insert 1 ts) :
      r+65 ≤ cnt (u*z) b (2*v-720) := by
    have pos : 0 < z := by
      rcases mem_insert.mp hz with e|mem
      · omega
      exact Nat.zero_lt_of_lt (rows _ mem).1
    have low := (abs_le.mp (window_error 1320 (Nat.mul_pos s.low pos)
      (by omega : 0 < b))).1
    rw [bm] at low
    have ok := test _ hz
    unfold priceOK at ok
    change r+65 ≤ (shared b (2*v-720) (u*z)).card
    rw [← Nat.cast_le (α := ℚ)]
    push_cast at low ⊢
    linarith
  have := plain_rows s.trail s.low (by have := s.high; omega)
    vb (by omega : b ≤ 2*v-720) s.cp s.fr eb loss ts rows
    (many 1 (mem_insert_self _ _))
    (fun z hz => many z (mem_insert_of_mem hz))
  omega
structure Prices : Prop where
  price : ∀ {a n u v k}, Rates → Strip a n u v k 43 →
    (debt a n v k).card ≤ 151+(2*v-k-3885)/15 →
    ∀ (ts : Finset ℕ) (r : ℕ), 1385 < ts.card*r+r →
    (∀ z ∈ insert 1 ts, priceOK u r z) →
    (∀ z ∈ ts, u < z ∧ z ∈ Active a n (2*v-720)) → False
  batch : ∀ {a n d u v k}, Rates → Strip a n u v k 43 →
    Blocked a n d v u → d*u ≤ 127 → u ∈ chosen →
    (∀ (ts : Finset ℕ) (r : ℕ), 1385 < ts.card*r+r →
      (∀ z ∈ insert 1 ts, priceOK u r z) →
      (∀ z ∈ ts, u < z ∧ z ∈ Active a n (2*v-720)) → False) → False
theorem pricesLink : Prices := ⟨price_rows,batch⟩
variable {m p : ℕ}
theorem weighted {w q : ℕ} (r : ℕ → ℕ) (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (ts : Finset ℕ) (sub : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ ts, r t+w ≤ cnt (u*t) k m) :
    (∑ t ∈ ts, r t) + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ w := by
    have part : c ⊆ debt a n v k := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,by omega,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge lt
    exact card_image_le.trans ((card_le_card part).trans loss)
  let xs := ((Ico k m).filter u.Coprime) \ bad
  have pay := plain_cost h (uv.trans_le vk) km xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,cop⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    refine ⟨l,g,?_⟩
    intro i hi e
    by_contra! gt
    obtain ⟨j,hj,edge⟩ := h.least i hi u hu gt (e.symm ▸ cop.symm)
    rw [e] at edge
    rcases edge with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact no (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),ex.symm ▸ l,ey⟩,ex⟩)
    have := ceiling_fresh h (hj.trans hi) ex (hu.trans uv) cp fr
    omega) sub
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r t ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t ht)
  have bill := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at pay
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  exact (Nat.add_le_add bill large).trans
    (pay.trans (Nat.add_le_add_right (Nat.add_le_add_right size _) _))
theorem weight_few (rates : Rates) (s : Strip a n u v k p)
    (cut : (debt a n v k).card ≤ 151+(2*v-k-3885)/15)
    (sm : u ≤ 18) (l : 2*v ≤ m+2040) (r : m ≤ 2*v) :
    (exits a n m).card ≤ u+25 := by
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,_⟩ := s
  let ts := (exits a n m).filter (u < ·)
  have sub : exits a n m ⊆ range (u+1) ∪ ts := by
    intro x hx
    by_cases gt : u < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  let w := 1800*(m-k)/10000-64-(151+(2*v-k-3885)/15)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 25000) :
      w+(151+(2*v-k-3885)/15) ≤ cnt (u*t) k m := by
    have := rates.all (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul us small).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ m)
    unfold w
    omega
  have info (t : ℕ) (ht : t ∈ ts) : u < t ∧ t ∈ Active a n m :=
    ⟨(mem_filter.mp ht).2,(mem_filter.mp (mem_filter.mp ht).1).1⟩
  have pay := plain_rows h (by omega) (by omega) vk (by omega : k ≤ m)
    cp fr size cut ts info
    (many 1 (by decide) (by decide)) (by
      intro t ht
      have := (info t ht).1
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      exact many t (by omega) (by omega))
  by_contra! bad
  have := Nat.mul_le_mul_right w (show 25 ≤ ts.card by omega)
  unfold w at *
  omega
def weightOK (u r z : ℕ) : Prop :=
  1320*density (u*z).primeFactors ≥
    (r:ℚ)+(u+26)+(2^(u*z).primeFactors.card-1)
noncomputable instance (u r z : ℕ) : Decidable (weightOK u r z) := by
  unfold weightOK
  infer_instance
def finalRows (u : ℕ) : Finset ℕ :=
  if u = 6 then {7,9,11} else if u ≤ 8 then {9,11}
  else if u = 10 then {11,13} else if u = 12 then {13,17,19}
  else if u = 14 then {17,19} else {19,23,25}
def weight (u z : ℕ) : ℕ :=
  1320*(u*z).totient/(u*z) - (u+26) - (2^(u*z).primeFactors.card-1)
set_option maxRecDepth 8192 in
theorem bills : ∀ u ∈ ({4,6,8,10,12,14,18} : Finset ℕ),
    (∀ z ∈ finalRows u, u < z) ∧
    1320+(u+26) < (∑ z ∈ finalRows u, weight u z)+weight u 1 ∧
    ∀ z ∈ insert 1 (finalRows u), weightOK u (weight u z) z := by
  decide +kernel
theorem weight_rows (rates : Rates) (s : Strip a n u v k 43)
    (cut : (debt a n v k).card ≤ 151+(2*v-k-3885)/15)
    (ok : u ∈ ({4,6,8,10,12,14,18} : Finset ℕ)) :
    ¬ finalRows u ⊆ Active a n (2*v-720) := by
  intro sub
  have sm : u ≤ 18 := by simp at ok; omega
  let ts := finalRows u
  let r := weight u
  have cert := bills u ok
  have large : 1320+(u+26) < (∑ z ∈ ts, r z)+r 1 := cert.2.1
  have test : ∀ z ∈ insert 1 ts, weightOK u (r z) z := cert.2.2
  have rows (z : ℕ) (hz : z ∈ ts) : u < z ∧ z ∈ Active a n (2*v-720) :=
    ⟨cert.1 z hz,sub hz⟩
  have lo := s.lo
  let b := 2*v-2040
  have bm : b+1320 = 2*v-720 := by unfold b; omega
  have vb : v ≤ b := by unfold b; omega
  have eb := weight_few rates s cut sm (by omega : 2*v ≤ b+2040)
    (by omega)
  have loss := (debt_limit s.trail vb).trans
    (Nat.add_le_add_right eb 1)
  have many (z : ℕ) (hz : z ∈ insert 1 ts) :
      r z+(u+26) ≤ cnt (u*z) b (2*v-720) := by
    have pos : 0 < z := by
      rcases mem_insert.mp hz with e|mem
      · omega
      exact Nat.zero_lt_of_lt (rows _ mem).1
    have low := (abs_le.mp (window_error 1320 (Nat.mul_pos s.low pos)
      (by omega : 0 < b))).1
    rw [bm] at low
    have ok := test _ hz
    unfold weightOK at ok
    change r z+(u+26) ≤ (shared b (2*v-720) (u*z)).card
    rw [← Nat.cast_le (α := ℚ)]
    push_cast at low ⊢
    linarith
  have := weighted r s.trail s.low (by have := s.high; omega)
    vb (by omega : b ≤ 2*v-720) s.cp s.fr eb loss ts rows
    (many 1 (mem_insert_self _ _))
    (fun z hz => many z (mem_insert_of_mem hz))
  omega
def endLabels : Finset ℕ := {11,13,17,19,23,25}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem endGain : ∀ x : Fin 73, ∀ y ∈ endLabels, y < x.val →
    gain 4300 220 x.val y ∧ (¬ 2 ∣ x.val → gain 720 220 x.val y) := by
  decide +kernel
def need (u : ℕ) := if u = 10 then 13 else if u = 18 then 25 else 19
def largeSet (u : ℕ) : Finset ℕ :=
  if u = 10 then {13,17,19,23} else if u = 18 then {29,31,37}
  else {19,23,29}
def cases4 : Finset ℕ := {10,12,14,18}
theorem multiple10 (lo : 4310 ≤ v) (hi : v < 12500)
    (odd : ¬ 2 ∣ v) (div : 4199 ∣ v) : False := by
  obtain ⟨j,e⟩ := div
  have : j = 2 := by clear odd; omega
  subst j
  exact odd (e.symm ▸ (by decide : 2 ∣ 4199*2))
theorem multiple12 (lo : 4310 ≤ v) (hi : v < 12500)
    (odd : ¬ 2 ∣ v) (nd : ¬ 3 ∣ v) (div : 3059 ∣ v) : False := by
  obtain ⟨j,e⟩ := div
  have : j = 2 ∨ j = 3 ∨ j = 4 := by clear odd nd; omega
  subst v
  rcases this with rfl|rfl|rfl
  · exact odd (by decide)
  · exact nd (by decide)
  exact odd (by decide)
theorem multiple14 (lo : 4310 ≤ v) (hi : v < 12500)
    (div : 6555 ∣ v) : v = 6555 := by
  obtain ⟨j,e⟩ := div
  have : j = 1 := by omega
  rw [e,this,mul_one]
set_option maxHeartbeats 900000 in
theorem small_end (rates : Rates) (s : Strip a n u v k 43)
    (bl : Blocked a n d v u) (du : d*u ≤ 127) (ok : u ∈ cases4)
    (lo : 4310 ≤ v) (miss : ¬ finalRows u ⊆ Active a n (2*v-720)) :
    d = 2 ∧ u = 14 ∧ v = 6555 := by
  have table : ∀ w ∈ cases4, (∀ z ∈ finalRows w,
      0 < z ∧ z ≤ need w ∧ z ∈ endLabels) ∧
      12500 < ∏ p ∈ largeSet w, p ∧
      ∀ p ∈ largeSet w, p.Prime ∧ 13 ≤ p ∧ need w ≤ p ∧ p < 3*w := by
    decide +kernel
  obtain ⟨rows,exp,band⟩ := table u ok
  have hi := s.hi
  have hd := bl.2.1
  have cases : u = 10 ∨ u = 12 ∨ u = 14 ∨ u = 18 := by
    simpa [cases4] using ok
  have high := Nat.mul_le_mul_right u hd
  have dl := Nat.mul_le_mul_left d (by omega : 10 ≤ u)
  rw [mul_comm d 10] at dl
  have bad (y : ℕ) (l : need u ≤ y) (r : y < d*u) :
      ¬ (d*v).Coprime y := by
    intro cop
    have pos : 0 < y := by unfold need at l; split_ifs at l <;> omega
    obtain ⟨t,ge,le,co,all⟩ := last_force rates s bl pos r cop
    apply miss
    intro z hz
    obtain ⟨p,lt,mem⟩ := rows z hz
    apply all z p (by omega)
    intro sm
    have g := endGain ⟨t,by omega⟩ z mem sm
    split
    · subst d
      exact g.2 (Nat.prime_two.coprime_iff_not_dvd.mp
        (Nat.coprime_mul_iff_right.mp co).1.symm)
    exact g.1
  have prime (p : ℕ) (pr : p.Prime) (dp : d < p)
      (l : need u ≤ p) (r : p < d*u) : p ∣ v := by
    by_contra no
    exact bad p l r (Nat.coprime_mul_iff_left.mpr
      ⟨(pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) dp)).symm,
       (pr.coprime_iff_not_dvd.mpr no).symm⟩)
  have two : d = 2 := by
    by_contra ne
    have sc := Nat.mul_le_mul_right u (by omega : 3 ≤ d)
    have div : (∏ p ∈ largeSet u, p) ∣ v := by
      apply prod_primes_dvd
      · intro p hp
        exact (band p hp).1.prime
      intro p hp
      obtain ⟨pr,l,x,y⟩ := band p hp
      exact prime p pr (by omega) x (by omega)
    have := Nat.le_of_dvd (by omega : 0 < v) div
    omega
  subst d
  have odd := Nat.prime_two.coprime_iff_not_dvd.mp
    (s.cp.of_dvd_left (by omega : 2 ∣ u))
  have pow (p q : ℕ) (pr : p.Prime) (l : need u ≤ p^q)
      (r : p^q < 2*u) (gt : 2 < p) : p ∣ v := by
    by_contra no
    apply bad (p^q) l r
    exact (Nat.Coprime.pow_right q (Nat.coprime_mul_iff_left.mpr
      ⟨(pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) gt)).symm,
       (pr.coprime_iff_not_dvd.mpr no).symm⟩))
  rcases cases with rfl|rfl|rfl|rfl
  · have d1 := prime 13 (by decide) (by decide) (by decide) (by decide)
    have d2 := prime 17 (by decide) (by decide) (by decide) (by decide)
    have d3 := prime 19 (by decide) (by decide) (by decide) (by decide)
    have div : 4199 ∣ v :=
      (show Nat.Coprime (13*17) 19 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 13 17 by decide).mul_dvd_of_dvd_of_dvd d1 d2) d3
    exact False.elim (multiple10 lo hi odd div)
  · have d1 := prime 19 (by decide) (by decide) (by decide) (by decide)
    have d2 := prime 23 (by decide) (by decide) (by decide) (by decide)
    have c3 := s.cp.of_dvd_left (by decide : 3 ∣ 12)
    have d3 : 7 ∣ v := by
      by_contra no
      apply bad 21 (by decide) (by decide)
      exact Nat.coprime_mul_iff_left.mpr ⟨by decide,
        Nat.coprime_mul_iff_right.mpr ⟨c3.symm,
          ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr no).symm⟩⟩
    have div : 3059 ∣ v :=
      (show Nat.Coprime (19*23) 7 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 19 23 by decide).mul_dvd_of_dvd_of_dvd d1 d2) d3
    exact False.elim (multiple12 lo hi odd
      (Nat.prime_three.coprime_iff_not_dvd.mp c3) div)
  · have d1 := prime 19 (by decide) (by decide) (by decide) (by decide)
    have d2 := prime 23 (by decide) (by decide) (by decide) (by decide)
    have d3 := pow 5 2 (by decide) (by decide) (by decide) (by decide)
    have d4 := pow 3 3 (by decide) (by decide) (by decide) (by decide)
    have div : 6555 ∣ v :=
      (show Nat.Coprime (19*23) (5*3) by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 19 23 by decide).mul_dvd_of_dvd_of_dvd d1 d2)
        ((show Nat.Coprime 5 3 by decide).mul_dvd_of_dvd_of_dvd d3 d4)
    exact ⟨rfl,rfl,multiple14 lo hi div⟩
  have d4 := pow 3 3 (by decide) (by decide) (by decide) (by decide)
  exact False.elim (Nat.prime_three.coprime_iff_not_dvd.mp
    (s.cp.of_dvd_left (by decide : 3 ∣ 18)) d4)
theorem corner_few (rates : Rates) (s : Strip a n u v k p)
    (cut : (debt a n v k).card ≤ 95)
    (sm : u = 14) (eq : v = 6555) (ke : k = 7146)
    (l : 8760 ≤ m) (r : m ≤ 13110) :
    (exits a n m).card ≤ 31 ∧ (11360 ≤ m → (exits a n m).card ≤ 20) := by
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,_⟩ := s
  let ts := (exits a n m).filter (u < ·)
  have sub : exits a n m ⊆ Ico 1 u ∪ ts := by
    intro x hx
    by_cases gt : u < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    have act := (mem_filter.mp hx).1
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp act
    have pos := h.pos i
    have ne : x ≠ u := by
      rintro rfl
      have := ceiling_fresh h hi e (by omega) cp fr
      omega
    exact mem_union_left _ (mem_Ico.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at le
  let w := 1800*(m-k)/10000-64-(95)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 25000) :
      w+(95) ≤ cnt (u*t) k m := by
    have := rates.all (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul us small).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ m)
    unfold w
    omega
  have info (t : ℕ) (ht : t ∈ ts) : u < t ∧ t ∈ Active a n m :=
    ⟨(mem_filter.mp ht).2,(mem_filter.mp (mem_filter.mp ht).1).1⟩
  have pay := plain_rows h (by omega) (by omega) vk (by omega : k ≤ m)
    cp fr size cut ts info
    (many 1 (by decide) (by decide)) (by
      intro t ht
      have := (info t ht).1
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      exact many t (by omega) (by omega))
  constructor
  · by_contra! bad
    have := Nat.mul_le_mul_right w (show 19 ≤ ts.card by omega)
    unfold w at *
    omega
  intro high
  by_contra! bad
  have := Nat.mul_le_mul_right w (show 8 ≤ ts.card by omega)
  unfold w at *
  omega
def cornerOK (u r z : ℕ) : Prop :=
  2600*density (u*z).primeFactors ≥
    (r:ℚ)+32+(2^(u*z).primeFactors.card-1)
noncomputable instance (u r z : ℕ) : Decidable (cornerOK u r z) := by
  unfold cornerOK
  infer_instance
def cornerW (u z : ℕ) : ℕ :=
  2600*(u*z).totient/(u*z) - 32 - (2^(u*z).primeFactors.card-1)
def pair14 : Finset ℕ := {15,17}
theorem corner_price (rates : Rates) (s : Strip a n 14 6555 7146 43)
    (cut : (debt a n 6555 7146).card ≤ 95) :
    ¬ pair14 ⊆ Active a n 11360 := by
  intro sub
  have eb := (corner_few rates s cut rfl rfl rfl
    (by decide : 8760 ≤ 8760) (by decide)).1
  have loss := (debt_limit s.trail (by decide : 6555 ≤ 8760)).trans
    (Nat.add_le_add_right eb 1)
  let r := cornerW 14
  have rows (z : ℕ) (hz : z ∈ pair14) :
      14 < z ∧ z ∈ Active a n 11360 :=
    ⟨(by simp [pair14] at hz; omega),sub hz⟩
  have test : ∀ z ∈ insert 1 pair14, cornerOK 14 (r z) z := by decide +kernel
  have many (z : ℕ) (hz : z ∈ insert 1 pair14) :
      r z+32 ≤ cnt (14*z) 8760 11360 := by
    have pos : 0 < z := by simp [pair14] at hz; omega
    have low := (abs_le.mp (window_error 2600 (Nat.mul_pos s.low pos)
      (by decide : 0 < 8760))).1
    have ok := test _ hz
    unfold cornerOK at ok
    change r z+32 ≤ (shared 8760 (8760+2600) (14*z)).card
    rw [← Nat.cast_le (α := ℚ)]
    push_cast at low ⊢
    linarith
  have := weighted r s.trail s.low (by decide) (by decide)
    (by decide : 8760 ≤ 11360) s.cp s.fr eb loss pair14 rows
    (many 1 (mem_insert_self _ _))
    (fun z hz => many z (mem_insert_of_mem hz))
  have large : 2632 < (∑ z ∈ pair14, r z)+r 1 := by decide +kernel
  omega
set_option maxHeartbeats 2000000 in
theorem gain14 : ∀ z : Fin 73, 17 ≤ z.val → ¬ 2 ∣ z.val →
    ∀ y ∈ pair14, gain 1750 84 z.val y := by decide +kernel
theorem corner_end (rates : Rates) (s : Strip a n 14 6555 7146 43)
    (bl : Blocked a n 2 6555 14)
    (eb : (exits a n 11360).card ≤ 20)
    (ec : (exits a n 13110).card ≤ 20)
    (price : ¬ pair14 ⊆ Active a n 11360) : False := by
  have bill := blocked_cost (L := 17) (s := {17}) bl (by
    intro z hz
    rw [mem_singleton.mp hz]
    decide)
  rw [card_singleton] at bill
  obtain ⟨t,ht⟩ := card_pos.mp
    (show 0 < (comesFrom a n (2*6555) 17).card by omega)
  obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl ht)
  have odd : ¬ 2 ∣ t := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hi',e,_⟩ := mem_filter.mp hi
    have cc := s.trail.cop i (mem_range.mp hi')
    rw [e] at cc
    exact Nat.prime_two.coprime_iff_not_dvd.mp
      (Nat.coprime_mul_iff_right.mp cc).1.symm
  have lim := last_cap rates s act (.inl ⟨rfl,odd⟩)
  apply price
  intro z hz
  have ok := gain14 ⟨t,by omega⟩ ge odd z hz
  simp [pair14] at hz
  rcases (show z ≤ t by omega).eq_or_lt with rfl|lt
  · exact nested (by decide) act
  apply push_row (b := 11360) (L := 1750) (E := 84) s.trail
    (by decide) (by omega) act (by omega) lt _ ok
  change 2*((exits a n 11360).card+1)+2*((exits a n 13110).card+1) ≤ 84
  omega
structure LastFour : Prop where
  weights : ∀ {a n u v k}, Rates → Strip a n u v k 43 →
    (debt a n v k).card ≤ 151+(2*v-k-3885)/15 →
    u ∈ ({4,6,8,10,12,14,18} : Finset ℕ) →
    ¬ finalRows u ⊆ Active a n (2*v-720)
  small : ∀ {a n d u v k}, Rates → Strip a n u v k 43 →
    Blocked a n d v u → d*u ≤ 127 → u ∈ cases4 → 4310 ≤ v →
    ¬ finalRows u ⊆ Active a n (2*v-720) →
    d = 2 ∧ u = 14 ∧ v = 6555
  few : ∀ {a n m u v k p}, Rates → Strip a n u v k p →
    (debt a n v k).card ≤ 95 → u = 14 → v = 6555 → k = 7146 →
    8760 ≤ m → m ≤ 13110 →
    (exits a n m).card ≤ 31 ∧ (11360 ≤ m → (exits a n m).card ≤ 20)
  corner : ∀ {a n}, Rates → Strip a n 14 6555 7146 43 →
    (debt a n 6555 7146).card ≤ 95 → ¬ pair14 ⊆ Active a n 11360
  finish : ∀ {a n}, Rates → Strip a n 14 6555 7146 43 →
    Blocked a n 2 6555 14 → (exits a n 11360).card ≤ 20 →
    (exits a n 13110).card ≤ 20 → ¬ pair14 ⊆ Active a n 11360 → False
theorem fourLink : LastFour :=
  ⟨weight_rows,small_end,corner_few,corner_price,corner_end⟩
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b t y L E u v k d : ℕ}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem prime_gain : ∀ x : Fin 73, ∀ y ∈
    ({5,7,9,11,13,17,19,23,25,27,29,31,35,37,41} : Finset ℕ), y < x.val →
    gain 5000 260 x.val y ∧ (¬ 2 ∣ x.val → gain 1400 260 x.val y) := by
  decide +kernel
export _root_.TinyComplete.RatioBridge (five_product)
def topSet : Finset ℕ :=
  {73,79,83,89,97,101,103,107,109,113,127}
theorem odds_force (rates : Rates) (s : Strip a n u v k 43)
    (bl : Blocked a n d v u)
    (hy : 0 < y) (lt : y < d*u) (co : (d*v).Coprime y) :
    ∃ t, y ≤ t ∧ t ≤ 72 ∧ t.Coprime (d*v) ∧
      ∀ z, 0 < z → z ≤ t →
      (z < t → gain (if d = 2 then 1400 else 5000) 260 t z) →
      z ∈ Active a n (2*v-1400) := by
  have bill := blocked_cost (L := y) (s := {y}) bl (by
    intro z hz
    rw [mem_singleton.mp hz]
    exact ⟨hy,le_rfl,lt,co⟩)
  rw [card_singleton] at bill
  obtain ⟨t,ht⟩ := card_pos.mp
    (show 0 < (comesFrom a n (d*v) y).card by omega)
  obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl ht)
  obtain ⟨h,hd,_,_,_,_,_,_,_⟩ := bl
  have cop : t.Coprime (d*v) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hi',e,_⟩ := mem_filter.mp hi
    have cc := h.cop i (mem_range.mp hi')
    rwa [e] at cc
  let j := 2*v-1400
  let L := if d = 2 then 1400 else 5000
  have lo := s.lo
  have eq : j+1400 = 2*v := by unfold j; omega
  have lim : t ≤ 72 := by
    by_cases two : d = 2
    · subst d
      exact last_cap rates s act (.inl ⟨rfl,
        Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.coprime_mul_iff_right.mp cop).1.symm⟩)
    exact last_cap rates s
      (nested (Nat.mul_le_mul_right v (by omega : 3 ≤ d)) act) (.inr rfl)
  have span : 2*v ≤ j+L ∧ j+L ≤ d*v := by
    unfold L
    split
    · subst d; omega
    have := Nat.mul_le_mul_right v (by omega : 3 ≤ d)
    omega
  refine ⟨t,ge,lim,cop,?_⟩
  intro z hz small test
  rcases small.eq_or_lt with rfl|l
  · exact nested (by omega) act
  apply push_row h (by omega : 0 < j) (by omega)
    (nested span.2 act) hz l _ (test l)
  have eb := few_rows rates s rfl eq.ge (by omega)
  have ec := few_rows rates s rfl (by omega) (le_refl (2*v))
  have sube : exits a n (j+L) ⊆ exits a n (2*v) := by
    intro x hx
    have a0 := nested span.1 (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨a0,s.roof x a0⟩
  have := card_le_card sube
  omega
theorem small_du (rates : Rates) (s : Strip a n u v k 43)
    (bl : Blocked a n d v u) (cap : d*v < 43^11) : d*u ≤ 127 := by
  by_contra! large
  have band : ∀ p ∈ topSet, p.Prime ∧ 73 ≤ p ∧ p ≤ 127 := by decide
  have div : (∏ p ∈ topSet, p) ∣ d*v := by
    apply prod_primes_dvd
    · intro z hz
      exact (band z hz).1.prime
    intro z hz
    obtain ⟨pr,l,r⟩ := band z hz
    by_contra no
    obtain ⟨t,a,b,_⟩ := odds_force rates s bl (by omega : 0 < z)
      (by omega) (pr.coprime_iff_not_dvd.mpr no).symm
    omega
  have e : 43^11 < ∏ p ∈ topSet, p := by decide
  have := Nat.le_of_dvd (Nat.mul_pos (by have := bl.2.1; omega : 0 < d)
    (by have := s.lo; omega : 0 < v)) div
  omega
  theorem odds_supply {w : ℕ} (low : 11 ≤ u) (high : u ≤ 42)
      (hw : 3*u ≤ w) : ∃ ps : Finset ℕ, 400000 < ∏ p ∈ ps, p ∧
      ∀ p ∈ ps, p.Prime ∧ u ≤ p ∧ p < w := by
    by_cases a : u ≤ 13
    · refine ⟨{13,17,19,23,29},by decide,?_⟩
      intro p hp
      simp at hp
      rcases hp with h|h|h|h|h <;> subst p <;> exact ⟨by decide,by omega⟩
    by_cases b : u ≤ 23
    · refine ⟨{23,29,31,37},by decide,?_⟩
      intro p hp
      simp at hp
      rcases hp with h|h|h|h <;> subst p <;> exact ⟨by decide,by omega⟩
    refine ⟨{43,47,53,59},by decide,?_⟩
    intro p hp
    simp at hp
    rcases hp with h|h|h|h <;> subst p <;> exact ⟨by decide,by omega⟩
theorem prime_end (rates : Rates) (s : Strip a n u v k 43)
    (bl : Blocked a n d v u) (cap : d*v < 43^11)
    (five : 5 ≤ u) (small : u ≤ 42)
    (good : u ∈ ({5,7,9,11,13,17,19,23,25,27,29,31,35,37,41} : Finset ℕ))
    : False := by
  have top := small_du rates s bl cap
  have lo := s.lo
  have hi := s.hi
  have maxd := Nat.mul_le_mul_left d five
  rw [mul_comm d 5] at maxd
  have lim := Nat.mul_le_mul (show d ≤ 26 by omega) hi.le
  obtain ⟨h,hd,_,_,_,cp,_,_,_⟩ := id bl
  have bad (y : ℕ) (l : u ≤ y) (r : y < d*u) :
      ¬ (d*v).Coprime y := by
    intro cop
    obtain ⟨t,ge,le,co,all⟩ := odds_force rates s bl (by omega) r cop
    have hit := all u (by omega) (by omega) (by
      intro lt
      have g := prime_gain ⟨t,by omega⟩ u good lt
      split
      · subst d
        exact g.2 (Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.coprime_mul_iff_right.mp co).1.symm)
      exact g.1)
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have := ceiling_fresh h hi e (by omega : 0 < v) s.cp s.fr
    omega
  have du := Nat.mul_le_mul_right u hd
  have ge : 3 ≤ d := by
    by_contra! lt
    have cu : d.Coprime u := by
      rw [show d = 2 by omega]
      simp at good
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact bad u le_rfl (by omega) (Nat.coprime_mul_iff_left.mpr ⟨cu,cp⟩)
  have supply : ∃ ps : Finset ℕ, 400000 < ∏ p ∈ ps, p ∧
      ∀ p ∈ ps, p.Prime ∧ u ≤ p ∧ p < d*u := by
    by_cases high : 5 ≤ d
    · obtain ⟨ps,e,b⟩ := five_product five small
      exact ⟨ps,lt_trans (by decide) e,fun p hp => ⟨(b p hp).1,(b p hp).2.1,
        (b p hp).2.2.trans_le (Nat.mul_le_mul_right _ high)⟩⟩
    have scale := Nat.mul_le_mul_right u ge
    by_cases low : u ≤ 10
    · have cu : d.Coprime u ∨ u = 9 ∧ d = 3 := by
        simp at good
        have gu : u = 5 ∨ u = 7 ∨ u = 9 := by omega
        have gd : d = 3 ∨ d = 4 := by omega
        rcases gu with rfl|rfl|rfl <;> rcases gd with rfl|rfl <;> decide
      rcases cu with yes|⟨rfl,rfl⟩
      · exact False.elim (bad u le_rfl (by omega)
          (Nat.coprime_mul_iff_left.mpr ⟨yes,cp⟩))
      refine ⟨{11,13,17,19,23},?_,?_⟩
      · decide
      decide
    exact odds_supply (by omega) small scale
  obtain ⟨ps,exp,band⟩ := supply
  have cost : (∏ p ∈ ps, p) ≤ d*v := by
    apply Nat.le_of_dvd (by positivity)
    apply prod_primes_dvd
    · intro z hz
      exact (band z hz).1.prime
    intro z hz
    obtain ⟨prime,l,r⟩ := band z hz
    by_contra no
    exact bad z l (r)
      (prime.coprime_iff_not_dvd.mpr no).symm
  have large : 400000 < d*v := exp.trans_le cost
  omega
end RatioBridge
namespace RatioBridge
def oddDone : Finset ℕ :=
  {5,7,9,11,13,17,19,23,25,27,29,31,35,37,41}
structure OddTools : Prop where
  rates : Rates
  unit : ∀ {a n d v}, Blocked a n d v 1 → False
  odd : ∀ {a n d u v k}, Rates → Strip a n u v k 43 →
    Blocked a n d v u → d*v < 43^11 → 5 ≤ u → u ≤ 42 →
    u ∈ oddDone → False
  du : ∀ {a n d u v k}, Rates → Strip a n u v k 43 →
    Blocked a n d v u → d*v < 43^11 → d*u ≤ 127
theorem oddsLink : OddTools :=
  ⟨tiny_rates,unit_reverse,prime_end,small_du⟩
end RatioBridge
namespace RatioParity
open Finset
theorem odd_site18 (s : Finset ℕ) (_hp : ∀ t ∈ s, 0 < t)
    (cap : s ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ))
    (one : 1 ∈ s) (m : ℕ) :
    ∃ i < 18, Odd ((s.filter fun t =>
      Nat.Coprime (m+i) t).card) := by
  classical
  by_contra! h
  let f := fun t n : ℕ =>
    if Nat.Coprime n t then (1 : ZMod 2) else 0
  have eq (n : ℕ) : ∑ t ∈ s, f t n =
      ((s.filter fun t => Nat.Coprime n t).card : ZMod 2) := by
    dsimp [f]
    rw [← sum_filter]
    simp
  let r := fun t : ℕ => if t = 5 then 5 else if t = 7 then 7 else 6
  let p : Finset ℕ := {5,6,7}
  let g := fun d n => ∑ t ∈ s, if r t = d then f t n else 0
  have per (t : ℕ) (ht : t ∈ s) (n : ℕ) : f t (n+r t) = f t n := by
    have h := cap ht
    simp at h
    have two : Nat.Coprime (n+6) 2 ↔ Nat.Coprime n 2 := by
      rw [show n+6 = n+2+2+2 by omega]
      simp [Nat.coprime_iff_gcd_eq_one]
    have three : Nat.Coprime (n+6) 3 ↔ Nat.Coprime n 3 := by
      rw [show n+6 = n+3+3 by omega]
      simp [Nat.coprime_iff_gcd_eq_one]
    rcases h with h|h|h|h|h|h|h|h <;> subst t <;>
      simp only [r,f,show (4:ℕ) = 2*2 by decide,
        show (9:ℕ) = 3*3 by decide,Nat.coprime_mul_iff_right,and_self] <;>
      norm_num [two,three]
  have hf (d : ℕ) (_ : d ∈ p) (n : ℕ) : g d (n+d) = g d n := by
    apply sum_congr rfl
    intro t ht
    split
    · rename_i e
      rw [← e,per t ht]
    rfl
  have same (n : ℕ) : ∑ d ∈ p, g d n = ∑ t ∈ s, f t n := by
    unfold g
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    have mem : r t ∈ p := by unfold r; split_ifs <;> simp [p]
    simp [mem]
  have z : ∀ i < ∑ d ∈ p, d, ∑ d ∈ p, g d (m+i) = 0 := by
    intro i hi
    have sz : ∑ d ∈ p, d = 18 := by decide +kernel
    rw [same,eq,ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (h i (by omega)))
  have e := periodic_sum p (by decide) g hf m z 0
  rw [same] at e
  rw [eq] at e
  have he : s.filter (fun t => Nat.Coprime 0 t) = {1} := by
    ext t
    simp [Nat.coprime_iff_gcd_eq_one]
    rintro rfl
    exact one
  rw [he, card_singleton, Nat.cast_one] at e
  exact one_ne_zero e
theorem gap_bound18 (s e : Finset ℕ) (hp : ∀ t ∈ s, 0 < t)
    (cap : s ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ))
    (one : 1 ∈ s) (m L : ℕ)
    (he : ∀ n, m ≤ n → n < m+L →
      Odd ((s.filter fun t => Nat.Coprime n t).card) → n ∈ e) :
    L < (e.card+1) * 18 := by
  classical
  by_contra! h
  let d := 18
  choose j hj using fun i : ℕ => odd_site18 s hp cap one (m+i*d)
  let f := fun i => m+i*d+j i
  have bounds (i : ℕ) : m+i*d ≤ f i ∧ f i < m+(i+1)*d := by
    dsimp [f]
    have hi : j i < d := (hj i).1
    rw [Nat.succ_mul]
    omega
  have mono : StrictMono f := by
    intro i k hik
    exact lt_of_lt_of_le (bounds i).2 (le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right d hik) m) (bounds k).1)
  have maps : Set.MapsTo f (range (e.card+1)) e := by
    intro i hi
    have hi' := mem_range.mp hi
    apply he
    · exact le_trans (Nat.le_add_right _ _) (bounds i).1
    · apply lt_of_lt_of_le (bounds i).2
      exact Nat.add_le_add_left ((Nat.mul_le_mul_right d hi').trans h) _
    · exact (hj i).2
  obtain ⟨i,_,k,_,hne,heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  exact hne (mono.injective heq)
end RatioParity
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (chunks_eq)
variable {k v : ℕ}
theorem band {l h b r j : ℕ} (lo : l ≤ v) (hi : k ≤ h)
    (start : 1 ≤ h) (top : h+j ≤ b^2) (stop : h+j+2901 ≤ 2*l)
    (cert : r ≤ chunks b.factorial h 2 (j/2)) :
    r ≤ ((Ioc k (2*v-2901)).filter Nat.Prime).card := by
  rw [chunks_eq] at cert
  apply cert.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cop⟩ := mem_filter.mp hp
  obtain ⟨lt,le⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
    sound (by omega) (by omega) cop⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem pool (lo : 4344 ≤ v) (hi : v < 12500) (w : ℕ)
    (mode : v ≤ 9400 ∧ 100*k ≤ 109*v+199 ∧ w ≤ 83 ∨
      9400 < v ∧ 10000*k ≤ 13456*v+21384 ∧ w ≤ 216) :
    w < ((Ioc k (2*v-2901)).filter Nat.Prime).card := by
  rcases mode with near|far
  · apply lt_of_lt_of_le (by omega : w < 84)
    by_cases a : v < 4632
    · exact band (b := 77) (j := 738) lo (by omega : k ≤ 5049)
        (by decide) (by decide) (by decide) (by decide +kernel)
    by_cases b : v < 5189
    · exact band (b := 80) (j := 706) (by omega : 4632 ≤ v)
        (by omega : k ≤ 5657) (by decide) (by decide) (by decide)
        (by decide +kernel)
    by_cases c : v < 6136
    · exact band (b := 87) (j := 788) (by omega : 5189 ≤ v)
        (by omega : k ≤ 6689) (by decide) (by decide) (by decide)
        (by decide +kernel)
    by_cases e : v < 7925
    · exact band (b := 97) (j := 732) (by omega : 6136 ≤ v)
        (by omega : k ≤ 8639) (by decide) (by decide) (by decide)
        (by decide +kernel)
    exact band (b := 114) (j := 754) (by omega : 7925 ≤ v)
      (by omega : k ≤ 12195) (by decide) (by decide) (by decide)
      (by decide +kernel)
  apply lt_of_lt_of_le (by omega : w < 217)
  by_cases a : v < 10297
  · exact band (b := 127) (j := 2044) (by omega : 9401 ≤ v)
      (by omega : k ≤ 13857) (by decide) (by decide) (by decide)
      (by decide +kernel)
  by_cases b : v < 11568
  · exact band (b := 134) (j := 2126) (by omega : 10297 ≤ v)
      (by omega : k ≤ 15567) (by decide) (by decide) (by decide)
      (by decide +kernel)
  exact band (b := 143) (j := 2160) (by omega : 11568 ≤ v)
    (by omega : k ≤ 18075) (by decide) (by decide) (by decide)
    (by decide +kernel)
end RatioBatch
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
theorem long_gap18 (h : Trail a n) (gap : Gap a n m g s)
    (cap : s ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ))
    (hm : 1 < m) (one : 1 ∈ s) :
    g < (s.card+3) * 18 := by
  let c := charged a n m s
  let e := insert (a n) (c.image a)
  have he : e.card ≤ s.card+2 := by
    have hb : c.card ≤ s.card+1 := charge_bound h gap
    have hi : (c.image a).card ≤ c.card := card_image_le
    have hd : e.card ≤ (c.image a).card+1 := card_insert_le _ _
    omega
  have hp : ∀ t ∈ s, 0 < t := by
    intro t ht
    obtain ⟨i,_,ha,_⟩ := gap.above t ht
    rw [← ha]
    exact h.pos _
  refine lt_of_lt_of_le (RatioParity.gap_bound18 s e hp cap one m g ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro w hw hw' ho
  rcases odd_requires_exit h gap hm hw hw' ho with ⟨i,hi,hx,ht⟩ | hf
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega,ht⟩,hx⟩
  · exact hf ▸ mem_insert_self _ _
theorem gap_limit18 (h : Trail a n) (gap : Gap a n m g s)
    (cap : s ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ))
    (hm : 1 < m) (hs : s.Nonempty) :
    g < (s.card+3) * 18 := by
  by_contra! hlong
  apply (long_gap18 h gap cap hm _).not_ge hlong
  obtain ⟨t,ht⟩ := hs
  have hp : 0 < t := by
    obtain ⟨i,_,e,_⟩ := gap.above t ht
    exact e ▸ h.pos i
  let c := charged a n m s
  let e := insert (a n) (c.image a)
  have he : e.card ≤ s.card+2 := by
    have hb : c.card ≤ s.card+1 := charge_bound h gap
    have hi : (c.image a).card ≤ c.card := card_image_le
    have hd : e.card ≤ (c.image a).card+1 := card_insert_le _ _
    omega
  have hlen : (s.card+3)*t ≤ g :=
    (Nat.mul_le_mul_left _ (show t ≤ 18 from by
      have := cap ht; simp at this; omega)).trans hlong
  let b := m - 2 - (m-2)%t
  have hb : b+1 < m ∧ m ≤ b+t+1 := by
    have := Nat.mod_lt (m-2) hp
    dsimp [b]
    omega
  let f := fun i => b+(i+1)*t+1
  have mono : StrictMono f := by
    intro i j hij
    exact Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (by omega) hp) _) _
  have hmapping : Set.MapsTo f (range (s.card+3)) e := by
    intro i hi
    have hi' := mem_range.mp hi
    have lower : m ≤ f i := by
      have hmul : t ≤ (i+1)*t := Nat.le_mul_of_pos_left t (by omega)
      dsimp [f]
      omega
    have upper : f i < m+g := by
      have hmul := (Nat.mul_le_mul_right t (show i+1 ≤ s.card+3 by
        omega)).trans hlen
      dsimp [f]
      omega
    by_contra hne
    have bad : ¬ Extra a n (f i) s := by
      rintro ⟨j,hj,hx,hy⟩
      exact hne (mem_insert_of_mem (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr hj,by omega,hy⟩,hx⟩))
    have cop : (f i).Coprime t := by
      have heq : b = t*((m-2)/t) := by
        have := Nat.mod_add_div (m-2) t
        dsimp [b]
        omega
      dsimp [f]
      rw [heq,Nat.mul_comm t,← Nat.add_mul]
      simp [Nat.coprime_iff_gcd_eq_one]
    have one := force_unit h gap lower upper
      (fun eq => hne (mem_insert.mpr (Or.inl eq.symm))) bad ⟨t,ht,cop⟩
    exact (long_gap18 h gap cap hm one).not_ge hlong
  have hh := card_le_card_of_injOn f hmapping mono.injective.injOn
  rw [card_range] at hh
  omega
theorem tri_height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : Active a n m ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ)) :
    ∀ i < n, 2*a (i+1) < 2*m + size*(size+7)*18 := by
  intro i hi
  induction size generalizing m with
  | zero =>
    by_contra! bad
    have act : a i ∈ Active a n m :=
      mem_active.mpr ⟨i,hi,rfl,by simp at bad; omega⟩
    have := card_pos.mpr ⟨a i,act⟩
    omega
  | succ k ih =>
    let w := (k+1+3)*18
    have eq : (k+1)*(k+1+7)*18 = 2*w+k*(k+7)*18 := by unfold w; ring
    rw [eq]
    by_cases lo : a (i+1) < m+w
    · omega
    have sub := nested (a := a) (n := n) (Nat.le_add_right m w)
    have size : (Active a n (m+w)).card ≤ k := by
      by_contra! bad
      have back := eq_of_subset_of_card_le sub (by omega)
      have gap : Gap a n m w (Active a n m) := by
        constructor
        · exact below
        · exact fun j hj ha => mem_active.mpr ⟨j,hj,rfl,ha⟩
        · intro t ht
          rw [← back] at ht
          exact mem_active.mp ht
      have ne : (Active a n m).Nonempty :=
        ⟨a i,mem_active.mpr ⟨i,hi,rfl,by omega⟩⟩
      exact (gap_limit18 h gap hs hm ne).not_ge (Nat.mul_le_mul_right _
        (by omega))
    have lt := ih (m := m+w) (by omega)
      (fun t ht => (below t (sub ht)).trans_le (Nat.le_add_right _ _))
      size (sub.trans hs)
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
theorem mini_returns (h : Trail a n) (bc : b ≤ c)
    (below : ∀ x ∈ Active a n b, x < b) (ht : t ∈ Active a n c) :
    ((Ico b c).filter (t.Coprime ·)).card ≤
      2 * ((((Ico b c).filter (t.Coprime ·)) ∩ Active a n t).card +
        (Active a n b).card + 1) := by
  obtain ⟨i,hi,eq,le,out⟩ := first_high ht
  have pref : Trail a i := ⟨h.start,h.pos,
    fun j hj => h.cop j (hj.trans hi),
    fun j hj => h.fresh j (hj.trans hi),
    fun j hj => h.least j (hj.trans hi)⟩
  have sub : Active a i c ⊆ Active a n b := by
    intro z hz
    obtain ⟨j,hj,rfl,ge⟩ := mem_active.mp hz
    exact mem_active.mpr ⟨j,hj.trans hi,rfl,bc.trans ge⟩
  have charge := charge_bound pref (active_gap
    (fun x hx => (below x (sub hx)).trans_le bc))
  let xs := ((Ico b c).filter (t.Coprime ·)) ∩ Active a n t
  let ys := (charged a i c (Active a i c)).image a
  have cover : comesFrom a i t b ⊆ xs ∪ ys := by
    intro z hz
    obtain ⟨act,lo⟩ := mem_filter.mp (incoming_active hi.le hz)
    by_cases high : c ≤ z
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,he,_⟩ := mem_filter.mp hj
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨hj,high,by rwa [he]⟩,rfl⟩)
    have cp : t.Coprime z := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      obtain ⟨hj,he,_⟩ := mem_filter.mp hj
      have hcop := h.cop j ((mem_range.mp hj).trans hi)
      rw [he] at hcop
      exact hcop.symm
    exact mem_union_left _ (mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,cp⟩,act⟩)
  have pay : (comesFrom a i t b).card ≤
      xs.card + (Active a n b).card + 1 := by
    have one := (card_image_le (f := a)).trans charge
    have two := card_le_card sub
    have three := (card_le_card cover).trans (card_union_le xs ys)
    unfold ys at three
    omega
  apply (returns_bound h hi.le eq _).trans (Nat.mul_le_mul_left _ pay)
  intro y hy
  obtain ⟨hy,cp⟩ := mem_filter.mp hy
  obtain ⟨lo,lt⟩ := mem_Ico.mp hy
  have pos := below t (nested bc ht)
  have used := h.least i hi y (by omega) (lt.trans_le le) (eq.symm ▸ cp)
  rw [eq] at used
  exact ⟨lo,used⟩
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
theorem mini_lift (h : Trail a n) (bc : b ≤ c)
    (below : ∀ x ∈ Active a n b, x < b) (ht : t ∈ Active a n c)
    (hy : 0 < y) (lt : y < t)
    (rich : (shared b c t).card + 4*((Active a n b).card+1) <
      2*(shared b c (t*y)).card) : y ∈ Active a n b := by
  by_contra miss
  let s := Active a n b
  let xs := shared b c t ∩ Active a n t
  let ys := shared b c (t*y)
  have cost : (shared b c t).card ≤ 2*(xs.card+s.card+1) :=
    mini_returns h bc below ht
  have sub : xs ∪ ys ⊆ shared b c t := by
    intro z hz
    rcases mem_union.mp hz with hx | hx
    · exact (mem_inter.mp hx).1
    obtain ⟨hz,cp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hz,(Nat.coprime_mul_iff_left.mp cp).1⟩
  have inter : xs ∩ ys ⊆ (charged a n b s).image a := by
    intro z hz
    obtain ⟨hz,hyz⟩ := mem_inter.mp hz
    obtain ⟨_,act⟩ := mem_inter.mp hz
    obtain ⟨hl,cop⟩ := mem_filter.mp hyz
    have lo := (mem_Ico.mp hl).1
    have cp := (Nat.coprime_mul_iff_left.mp cop).2.symm
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    obtain ⟨j,hj,edge⟩ := h.least i hi y hy (lt.trans_le ge) (eq.symm ▸ cp)
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by rw [r]; exact miss⟩,l.trans eq⟩
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : (xs ∩ ys).card ≤ s.card+1 :=
    (card_le_card inter).trans (card_image_le.trans
      (charge_bound h (active_gap below)))
  have total := card_union_add_card_inter xs ys
  have := card_le_card sub
  change (shared b c t).card + 4*(s.card+1) < 2*ys.card at rich
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u p v k d : ℕ}
theorem truncate_trail (h : Trail a n) {k : ℕ} (le : k ≤ n) :
    Trail a k :=
  ⟨h.start,h.pos,fun _ hi => h.cop _ (hi.trans_le le),
    fun _ hi => h.fresh _ (hi.trans_le le),
    fun _ hi => h.least _ (hi.trans_le le)⟩
theorem cross_rows (h : Trail a n) (hu : 0 < u) (up : u < p)
    (pr : p.Prime) (free : ¬ Spent a n p u)
    (low : ∀ i < n, a i < 2*p) (last : p < a n)
    {b : ℕ} (many : ∀ x, p ≤ x → x < 2*p →
      4*(u-1) < ((Ico 1 b).filter x.Coprime).card) :
    (Active a n p).card ≤ 2*(u-1) ∧
    ∀ t ∈ Active a n (p+1), t < b := by
  have cu := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu up)
  have cop (t : ℕ) (ht : t ∈ Active a n p) : t.Coprime p := by
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp ht
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    rintro ⟨k,e⟩
    have k1 : k = 1 := by
      have := low i hi
      have := h.pos i
      by_contra ne
      have : 2 ≤ k := by
        have : k ≠ 0 := by intro z; rw [z,mul_zero] at e; omega
        omega
      have := Nat.mul_le_mul_left p this
      rw [mul_comm p 2] at this
      omega
    rw [k1,mul_one] at e
    exact (ceiling_fresh h hi e hu cu free).not_ge (up.le.trans ge)
  have sub : Active a n p ⊆ (touches a n p).image (other a p) := by
    intro t ht
    have c := cop t ht
    have ne : t ≠ p := by
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp c (dvd_refl _)
    apply touches_of _ ne
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp ht
    rcases ge.eq_or_lt with e|gt
    · exact ⟨i,hi,Or.inr ⟨rfl,e.symm⟩⟩
    obtain ⟨j,hj,e⟩ := h.least i hi p pr.pos gt c
    exact ⟨j,hj.trans hi,reversed e⟩
  have size : (Active a n p).card ≤ 2*(u-1) := by
    have num := degree_count a n p (by
      intro i hi e f
      have := h.cop i hi
      rw [e,f] at this
      exact (pr.coprime_iff_not_dvd.mp this) (dvd_refl p))
    rw [if_neg last.ne'] at num
    have := (card_le_card sub).trans card_image_le
    have := exits_small h hu cu free
    have subcnt : cnt p 1 u ≤ u-1 := by
      unfold cnt
      exact (card_filter_le _ _).trans (by rw [Nat.card_Ico])
    omega
  refine ⟨size,?_⟩
  intro t ht
  by_contra! ge
  have back := active_cost (L := p) (s := {p}) h ht (by
    intro y hy
    rw [mem_singleton.mp hy]
    exact ⟨pr.pos,le_rfl,by omega,cop t (nested (by omega) ht)⟩)
  rw [card_singleton] at back
  obtain ⟨x,hx⟩ := card_pos.mp (show
    0 < ((Active a n t).filter (p ≤ ·)).card by omega)
  obtain ⟨act,px⟩ := mem_filter.mp hx
  have upper : x < 2*p := by
    obtain ⟨i,hi,rfl,_⟩ := mem_active.mp act
    exact low i hi
  have cost := active_cost (L := 1) (s := (Ico 1 b).filter x.Coprime)
      h act (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨l,l,r.trans_le ge,c⟩)
  have := (card_filter_le (Active a n x) (1 ≤ ·)).trans
    ((card_le_card (nested px)).trans size)
  have := many x px upper
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
theorem mini_weighted {w q : ℕ} (r : ℕ → ℕ) (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (ts : Finset ℕ) (sub : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m)
    (one : q+w ≤ cnt (u*1) k m)
    (many : ∀ t ∈ ts, r t+w ≤ cnt (u*t) k m) :
    (∑ t ∈ ts, r t) + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ w := by
    have part : c ⊆ debt a n v k := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,by omega,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge lt
    exact card_image_le.trans ((card_le_card part).trans loss)
  let xs := ((Ico k m).filter u.Coprime) \ bad
  have pay := plain_cost h (uv.trans_le vk) km xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,cop⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    refine ⟨l,g,?_⟩
    intro i hi e
    by_contra! gt
    obtain ⟨j,hj,edge⟩ := h.least i hi u hu gt (e.symm ▸ cop.symm)
    rw [e] at edge
    rcases edge with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact no (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),ex.symm ▸ l,ey⟩,ex⟩)
    have := ceiling_fresh h (hj.trans hi) ex (hu.trans uv) cp fr
    omega) sub
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r t ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t ht)
  have bill := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at pay
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  exact (Nat.add_le_add bill large).trans
    (pay.trans (Nat.add_le_add_right (Nat.add_le_add_right size _) _))
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
export _root_.TinyComplete.RatioBridge (small_density joint)
theorem mini_error {w b : ℕ} (hw : 0 < w) (hb : 0 < b) :
    |((shared b (b+1060) w).card : ℚ) -
      1060*density w.primeFactors| ≤ 2^w.primeFactors.card-1 := by
  have h := discrepancy (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (by omega : b-1 ≤ b+1059)
  rw [coprime_set hw] at h
  have eq : Ioc (b-1) (b+1059) = Ico b (b+1060) := by
    ext; simp; omega
  have dif : ((b+1059 : ℕ) : ℚ) - ((b-1 : ℕ) : ℚ) = 1060 := by
    rw [Nat.cast_sub hb]
    push_cast
    ring
  rw [eq,dif] at h
  exact h
theorem five_lift {a : ℕ → ℕ} {n b t y : ℕ} (h : Trail a n)
    (hb : 630 < b) (below : ∀ x ∈ Active a n b, x < 630)
    (count : (Active a n b).card ≤ 14) (ht : t ∈ Active a n (b+1060))
    (hy : 0 < y) (ys : y < 100) (five : 5 ≤ y) (o : y.Prime) (lt : y < t) :
    y ∈ Active a n b := by
  have ts := below t (nested (by omega) ht)
  have pos : 0 < t := by omega
  have d := small_density ⟨t,ts⟩ pos
  have j := joint pos ts hy ys five o
  have up := (abs_le.mp (mini_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (mini_error (Nat.mul_pos pos hy)
    (by omega : 0 < b))).1
  have one := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) d.2
  have two := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) j.2
  have low : 8/35 ≤ density t.primeFactors := d.1
  apply mini_lift h (by omega) (fun x hx => (below x hx).trans hb) ht hy lt
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right count 1)) _).trans_lt
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  linarith [j.1]
end RatioBridge
namespace RatioPeriod
open Finset
export _root_.ULastSevenFields.Forward.RatioPeriod (count)
variable {x a b d y : ℕ}
export _root_.ULastSevenFields.Forward.RatioPeriod (split per)
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
theorem cycles (b t q : ℕ) :
    (shared b (b+q*t) t).card = q*t.totient := by
  have cnt : count t (b+q*t) = count t b + q*t.totient := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,← add_assoc,per,ih,Nat.succ_mul,add_assoc]
  rw [RatioPeriod.split t (Nat.le_add_right b (q*t))] at cnt
  exact Nat.add_left_cancel cnt
theorem cycle_lift (h : Trail a n)
    (below : ∀ x ∈ Active a n b, x < b)
    (ht : t ∈ Active a n c) (hy : 0 < y) (lt : y < t)
    (span : b+q*(t*y) ≤ c)
    (gain : q*y*t.totient + 4*((Active a n b).card+1) <
      2*(q*(t*y).totient)) : y ∈ Active a n b := by
  apply mini_lift h (Nat.le_add_right b (q*(t*y)))
    below (nested span ht) hy lt
  rw [cycles]
  have e : q*(t*y) = q*y*t := by ring
  rw [e,cycles]
  exact gain
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v u b t : ℕ}
export _root_.TinyComplete.MiniPart.RatioBridge (mini)
def Mini (u : ℕ) := u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 6 ∨ u = 8
export _root_.TinyComplete.MiniPart.RatioBridge (penalty nine_test)
theorem nine_lift (h : Trail a n)
    (hb : 630 < b) (below : ∀ x ∈ Active a n b, x < 630)
    (count : (Active a n b).card ≤ 14) (ht : t ∈ Active a n (b+1060))
    (lt : 9 < t) : 9 ∈ Active a n b := by
  have ts := below t (nested (by omega) ht)
  have pos : 0 < t := by omega
  have test := nine_test ⟨t,ts⟩ pos
  change 1060*density t.primeFactors + penalty t + 60 <
    2*(1060*density (t*3).primeFactors - penalty (t*3)) at test
  unfold penalty at test
  have up := (abs_le.mp (mini_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (mini_error (by omega : 0 < t*3)
    (by omega : 0 < b))).1
  apply mini_lift h (by omega) (fun x hx => (below x hx).trans hb)
    ht (by decide) lt
  have eq : shared b (b+1060) (t*9) = shared b (b+1060) (t*3) := by
    ext
    simp only [shared,mem_filter,Nat.coprime_mul_iff_left]
    rw [show (9:ℕ) = 3*3 by decide,Nat.coprime_mul_iff_left,and_self]
  rw [eq,← Nat.cast_lt (α := ℚ)]
  push_cast
  linarith [show ((Active a n b).card : ℚ) ≤ 14 by exact_mod_cast count]
theorem mini_cap (h : Trail a n) (us : Mini u)
    (hb : 630 < b) (below : ∀ x ∈ Active a n b, x < 630)
    (count : (Active a n b).card ≤ 14)
    (miss : u ∉ Active a n b) (rows : ¬ mini u ⊆ Active a n b) :
    Active a n (b+1420) ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ) := by
  have cap (x : ℕ) (hx : x ∈ Active a n (b+1060)) : x < 11 := by
    by_contra! ge
    apply rows
    intro y hy
    have tri : y = 7 ∨ y = 9 ∨ y = 11 := by
      unfold mini at hy
      split at hy <;> simp at hy <;> tauto
    rcases (show y ≤ x by omega).eq_or_lt with e|lt
    · exact e.symm ▸ nested (by omega) hx
    rcases tri with rfl|rfl|rfl
    · exact five_lift h hb below count hx (by decide) (by decide)
        (by decide) (by decide) lt
    · exact nine_lift h hb below count hx lt
    exact five_lift h hb below count hx (by decide) (by decide)
      (by decide) (by decide) lt
  intro x hx
  have pos : 0 < x := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp hx
    exact h.pos i
  have small := cap x (nested (by omega) hx)
  by_contra no
  simp at no
  have either : x = 8 ∨ x = 10 := by omega
  have ne : x ≠ u := fun e => miss (e ▸ nested (by omega) hx)
  unfold Mini at us
  have lt : u < x := by omega
  have sub : Active a n (b+1060) ⊆ Icc 1 10 := by
    intro t ht
    refine mem_Icc.mpr ⟨?_,by have := cap t ht; omega⟩
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have sz := card_le_card sub
  rw [Nat.card_Icc] at sz
  have test : ∃ q ≤ 12, q*(x*u) ≤ 360 ∧
      q*u*x.totient + 44 < 2*(q*(x*u).totient) := by
    rcases either with rfl|rfl <;> rcases us with rfl|rfl|rfl|rfl|rfl <;>
      first | omega | exact ⟨6,by decide,by decide +kernel⟩ |
        exact ⟨4,by decide,by decide +kernel⟩ |
        exact ⟨12,by decide,by decide +kernel⟩
  obtain ⟨q,_,span,gain⟩ := test
  apply miss
  apply nested (by omega : b ≤ b+1060)
  exact cycle_lift (q := q) h (fun t ht => (cap t ht).trans (by omega))
    hx (by omega) lt (by omega) (by omega)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
theorem window_bill {w b : ℕ} (L : ℕ) (hw : 0 < w) (hb : 0 < b) :
    |((shared b (b+L) w).card : ℚ) -
      L*density w.primeFactors| ≤ 2^w.primeFactors.card-1 := by
  have h := discrepancy (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (by omega : b-1 ≤ b+L-1)
  rw [coprime_set hw] at h
  have eq : Ioc (b-1) (b+L-1) = Ico b (b+L) := by
    ext; simp; omega
  have dif : ((b+L-1 : ℕ) : ℚ) - ((b-1 : ℕ) : ℚ) = L := by
    rw [Nat.cast_sub hb,
      Nat.cast_sub (by omega : 1 ≤ b+L)]
    push_cast
    ring
  rw [eq,dif] at h
  exact h
variable {a : ℕ → ℕ} {n u v k : ℕ}
def miniOK (u r z : ℕ) : Prop :=
  400*density (u*z).primeFactors ≥
    (r:ℚ)+15+(2^(u*z).primeFactors.card-1)
noncomputable instance (u r z : ℕ) : Decidable (miniOK u r z) := by
  unfold miniOK
  infer_instance
def miniRows (u : ℕ) : Finset ℕ :=
  if u = 6 then {7,9,11} else if u ≤ 8 then {9,11}
  else if u = 10 then {11,13} else if u = 12 then {13,15,17}
  else if u = 14 then {17,19} else {19,23,25}
def miniWeight (u z : ℕ) : ℕ :=
  400*(u*z).totient/(u*z) - 15 - (2^(u*z).primeFactors.card-1)
set_option maxRecDepth 8192 in
theorem miniBills : ∀ u ∈ ({2,3,4,6,8} : Finset ℕ),
    (∀ z ∈ miniRows u, u < z) ∧
    400+15 < (∑ z ∈ miniRows u, miniWeight u z)+miniWeight u 1 ∧
    ∀ z ∈ insert 1 (miniRows u), miniOK u (miniWeight u z) z := by
  decide +kernel
theorem mini_bill (h : Trail a n) (ok : u ∈ ({2,3,4,6,8} : Finset ℕ))
    (lo : 4344 ≤ v) (vb : v ≤ b)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (eb : (exits a n b).card ≤ 14) :
    ¬ miniRows u ⊆ Active a n (b+400) := by
  intro sub
  have hu : 0 < u ∧ u ≤ 8 := by simp at ok; omega
  let ts := miniRows u
  let r := miniWeight u
  have cert := miniBills u ok
  have large : 400+15 < (∑ z ∈ ts, r z)+r 1 := cert.2.1
  have test : ∀ z ∈ insert 1 ts, miniOK u (r z) z := cert.2.2
  have rows (z : ℕ) (hz : z ∈ ts) : u < z ∧ z ∈ Active a n (b+400) :=
    ⟨cert.1 z hz,sub hz⟩
  have loss := (debt_limit h vb).trans
    (Nat.add_le_add_right eb 1)
  have many (z : ℕ) (hz : z ∈ insert 1 ts) :
      r z+15 ≤ cnt (u*z) b (b+400) := by
    have pos : 0 < z := by
      rcases mem_insert.mp hz with e|mem
      · omega
      exact Nat.zero_lt_of_lt (rows _ mem).1
    have low := (abs_le.mp (window_bill 400 (Nat.mul_pos hu.1 pos)
      (by omega : 0 < b))).1
    have ok := test _ hz
    unfold miniOK at ok
    change r z+15 ≤ (shared b (b+400) (u*z)).card
    rw [← Nat.cast_le (α := ℚ)]
    push_cast at low ⊢
    linarith
  have := mini_weighted r h hu.1 (by omega)
    vb (by omega : b ≤ b+400) cp fr eb loss ts rows
    (many 1 (mem_insert_self _ _))
    (fun z hz => many z (mem_insert_of_mem hz))
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u p v k d : ℕ}
structure MiniTools : Prop where
  pool : ∀ {k v : ℕ}, 4344 ≤ v → v < 12500 → ∀ w : ℕ,
    (v ≤ 9400 ∧ 100*k ≤ 109*v+199 ∧ w ≤ 83 ∨
      9400 < v ∧ 10000*k ≤ 13456*v+21384 ∧ w ≤ 216) →
    w < ((Ioc k (2*v-2901)).filter Nat.Prime).card
  bill : ∀ {a n u v b}, Trail a n → u ∈ ({2,3,4,6,8} : Finset ℕ) →
    4344 ≤ v → v ≤ b → u.Coprime v → ¬ Spent a n u v →
    (exits a n b).card ≤ 14 → ¬ miniRows u ⊆ Active a n (b+400)
  cap : ∀ {a n u b}, Trail a n → Mini u →
    630 < b → (∀ x ∈ Active a n b, x < 630) →
    (Active a n b).card ≤ 14 → u ∉ Active a n b →
    ¬ mini u ⊆ Active a n b →
    Active a n (b+1420) ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ)
theorem mini_cross (mt : MiniTools) (rates : Rates)
    (bl : Blocked a n d v u) (ok : u ∈ ({2,3,4,6,8} : Finset ℕ))
    (lo : 4344 ≤ v) (hi : v < 12500) (vk : v ≤ k)
    (mode : v ≤ 9400 ∧ 100*k ≤ 109*v+199 ∧
        (debt a n v k).card ≤ 83 ∨
      9400 < v ∧ 10000*k ≤ 13456*v+21384 ∧
        (debt a n v k).card ≤ 216) : False := by
  obtain ⟨h,hd,hv,hu,_,cp,an,fr,_⟩ := bl
  have sm : u ≤ 8 := by simp at ok; omega
  have rev : ¬ Spent a n u v := by
    rintro ⟨i,hj,e⟩
    exact fr ⟨i,hj,reversed e⟩
  have ex : ∃ p, k < p ∧ p+2901 ≤ 2*v ∧ p.Prime ∧ ¬ Spent a n p u := by
    by_contra! no
    have sub : (Ioc k (2*v-2901)).filter Nat.Prime ⊆
        (debt a n v k).image a := by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      obtain ⟨l,r⟩ := mem_Ioc.mp mem
      obtain ⟨i,hi,⟨e,f⟩|⟨e,f⟩⟩ := no p l (by omega) pr
      · apply mem_image.mpr
        refine ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by omega,by omega,?_⟩,e⟩
        rw [f]
        intro act
        obtain ⟨j,hj,eq,ge⟩ := mem_active.mp act
        exact (ceiling_fresh h hj eq hv cp.symm rev).not_ge ge
      have := ceiling_fresh h hi e hv cp.symm rev
      omega
    exact (mt.pool lo hi _ mode).not_ge ((card_le_card sub).trans card_image_le)
  obtain ⟨p,kp,room,pr,free⟩ := ex
  have high := Nat.mul_le_mul_right v hd
  have first : ∃ i, 2*v ≤ a i := ⟨n,by omega⟩
  let j := Nat.find first
  have jn : j ≤ n := Nat.find_min' first (by omega : 2*v ≤ a n)
  have top : 2*v ≤ a j := Nat.find_spec first
  have pos : 1 ≤ j := by
    by_contra! lt
    rw [show j = 0 by omega,h.start] at top
    omega
  have tr := truncate_trail h jn
  have old : ¬ Spent a j u v := by
    rintro ⟨i,hj,e⟩
    exact rev ⟨i,hj.trans_le jn,e⟩
  obtain ⟨size,small⟩ := cross_rows (b := 630) tr hu (by omega) pr (by
    rintro ⟨i,hj,e⟩
    exact free ⟨i,hj.trans_le jn,e⟩) (by
      intro i lt
      have := Nat.find_min first lt
      omega) (by omega) (by
        intro x px upper
        have := rates.all (by omega : 0 < x) (by omega)
          (by decide : 0 < 1) (by decide : 1 ≤ 630)
        unfold cnt at this
        omega)
  have bound : (Active a j p).card ≤ 14 := by omega
  have fee : (exits a j (p+1)).card ≤ 14 :=
    (card_filter_le _ _).trans ((card_le_card (nested (Nat.le_succ p))).trans
      bound)
  have rows := mt.bill tr ok lo (by omega : v ≤ p+1) cp.symm old fee
  let b := p+1+400
  have miss : u ∉ Active a j b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have := ceiling_fresh tr hi e hv cp.symm old
    unfold b at ge
    omega
  have miniU : Mini u := by simpa [Mini] using ok
  have eq : mini u = miniRows u := by
    rcases miniU with rfl|rfl|rfl|rfl|rfl <;> decide
  have cap := mt.cap tr miniU (by unfold b; omega : 630 < b)
    (fun t ht => small t (nested (by unfold b; omega) ht))
    ((card_le_card (nested (by unfold b; omega))).trans bound) miss
    (by rw [eq]; exact rows)
  have roof := tri_height tr (by unfold b; omega : 1 < b+1420)
    (fun t ht => (small t (nested (by unfold b; omega) ht)).trans
      (by unfold b; omega)) 8 ((card_le_card cap).trans (by decide)) cap
    (j-1) (by omega)
  rw [Nat.sub_add_cancel pos] at roof
  unfold b at roof
  omega
def CrossTiny : Prop :=
  ∀ {a n d u v k}, Rates → Blocked a n d v u →
    u ∈ ({2,3,4,6,8} : Finset ℕ) → 4344 ≤ v → v < 12500 → v ≤ k →
    (v ≤ 9400 ∧ 100*k ≤ 109*v+199 ∧
        (debt a n v k).card ≤ 83 ∨
      9400 < v ∧ 10000*k ≤ 13456*v+21384 ∧
        (debt a n v k).card ≤ 216) → False
theorem tinyLink : CrossTiny := by
  intro a n d u v k
  exact mini_cross ⟨RatioBatch.pool,mini_bill,mini_cap⟩
end RatioBridge
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (swap one_order)
theorem unique {x y u v : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : x.Coprime y) (huv : u.Coprime v)
    (he : ratio x y = ratio u v) : Same x y u v := by
  rcases le_total x y with a | a <;> rcases le_total u v with b | b
  · exact .inl (one_order hx hu a b hxy huv he)
  · rw [swap u v] at he
    exact .inr (one_order hx hv a b hxy huv.symm he)
  · rw [swap x y] at he
    exact .inr (one_order hy hu a b hxy.symm huv he).symm
  · rw [swap x y, swap u v] at he
    exact .inl (one_order hy hv a b hxy.symm huv.symm he).symm
theorem used {a : ℕ → ℕ} {i y : ℕ} (hp : ∀ j, 0 < a j)
    (hc : ∀ j < i, (a j).Coprime (a (j+1)))
    (hy : 0 < y) (hcy : (a i).Coprime y)
    (h : ¬ Admissible a (i+1) y) : Spent a i (a i) y := by
  unfold Admissible at h
  push Not at h
  obtain ⟨k,hk,hi,e⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at e
  rw [swap (a (j+1)), swap y] at e
  exact ⟨j, by omega, unique (hp j) (hp _) (hp _) hy
    (hc j (by omega)) hcy e⟩
end RatioBridge
namespace RatioBridge
variable {a b : ℕ → ℕ} {n m : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
variable {b : ℕ → ℕ} {m r k : ℕ}
end RatioBridge
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBridge
open Finset OMA.S_oeis_a067992
def Remaining : Prop :=
  ∀ a n d u v, 1 ≤ u → u ≤ 324 → 4028 ≤ v → v < 12500 →
    4351 < u+v → ¬ (Blocked a n d u v ∨ Blocked a n d v u)
open Finset
def units (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => units w k + if w.gcd k == 1 then 1 else 0
def fee (u : ℕ) : ℕ := if 2 ∣ u ∨ 3 ∣ u then 67 else 141
def misses : List ℕ :=
  [210,225,231,240]
def cap (u : ℕ) := 100*(2*u)*(4*u+2*fee u+15)
def rise (d z : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => rise d z i + (rise d z i + (d-1))/d
def edge (v : ℕ) := (109*v+99)/100
structure Smaller : Prop where
  triple : ∀ a n d u v, 200 ≤ u → u ≤ 324 → 4028 ≤ v → v < 12500 →
    3 ≤ d → ¬ (Blocked a n d u v ∨ Blocked a n d v u)
  twice : ∀ a n u v, 247 ≤ u → u ≤ 324 → 4028 ≤ v → v < 12500 →
    ¬ (Blocked a n 2 u v ∨ Blocked a n 2 v u)
  classif : ∀ a n d u v, Blocked a n d u v → u < v →
    d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6
  late : ∀ a n u v, Trail a n → 0 < u → u ≤ 324 →
    4028 ≤ v → v < 12500 → v.Coprime u → ¬ Spent a n v u →
    ∃ k, v ≤ k ∧ 10000*k ≤ 13456*v+21384 ∧
      (exits a n k).card ≤ 4*u+399 ∧ (debt a n v k).card ≤ 2*u+200
  front : ∀ a n d u v k, Blocked a n d u v → u ≤ 324 →
    4351 < u+v → v ≤ k → 10000*k ≤ 13456*v+21384 →
    (debt a n v k).card ≤ 2*u+200 →
    (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) →
    (d = 2 ∧ 84 ≤ u ∧ 149*v ≤ 4000*u+416000) ∨
    (d = 3 ∧ 276 ≤ u ∧ 377*v ≤ 4000*u+416000)
  slots : ∀ v, 4106 ≤ v → v ≤ 10300 →
    8*v+2000 ≤ 1000*(Pool v (edge v)).card
  late2 : ∀ {a : ℕ → ℕ} {n u v k B d z : ℕ}
    (_h : Trail a n) (_hu : 0 < u) (_uv : u < v)
    (_cp : v.Coprime u) (_fr : ¬ Spent a n v u)
    (_lo : 4106 ≤ v) (_hi : v ≤ 9400) (_vk : v ≤ k) (_kv : k+2 ≤ 2*v)
    (_mode : B = 126 ∧ d = 5 ∨ ((2 ∣ u ∨ 3 ∣ u) ∧ B = 65 ∧ d = 4))
    (_num : 35 ≤ ((Ioo v k).filter Nat.Prime).card)
    (_large : 9401 < rise d z 35),
    (debt a n v k).card < 2*u+B+z
  narrowed : ∀ {a : ℕ → ℕ} {n u v k : ℕ}
    (_bl : Blocked a n 2 u v) (_lo : 84 ≤ u) (_su : u ≤ 246)
    (_big : 4351 < u+v) (_vk : v ≤ k)
    (_kv : 100*k ≤ 109*v+99)
    (_debt0 : (debt a n v k).card ≤ 2*u+fee u),
    u ∈ misses ∧ units (2*u) (2*u)*(91*v-99) ≤ cap u
  four : ∀ a n u v, Blocked a n 2 u v → 4106 ≤ v → 4351 < u+v →
    u ∈ misses → units (2*u) (2*u)*(91*v-99) ≤ cap u → False
  roof : ∀ a n u v, Trail a n → 0 < u → u < v → v.Coprime u →
    ¬ Spent a n v u → 4106 ≤ v → v < 12500 →
    ∀ t ∈ Active a n (2*v), t < 2*v
  high : ∀ a n u v k, 109*v+99 ≤ 100*k → k ≤ 2*v →
    Trail a n → 0 < u → u ≤ 246 → 4106 ≤ v → v ≤ 9400 →
    v.Coprime u → ¬ Spent a n v u →
    8*v+2000 ≤ 1000*(Pool v (edge v)).card →
    (exits a n k).card ≤ 2*(2*u+463)
  odd : ∀ a n u v k, Blocked a n 2 v u →
    51 ≤ u → u ≤ 245 → ¬ 2 ∣ u → 4106 ≤ v → v < 12500 →
    v ≤ k → 3735+k ≤ 2*v → (exits a n k).card ≤ 4*u+926 →
    (debt a n v k).card ≤ 2*u+141+(2*v-k-3735)/40 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → False
  height : ∀ a n m, Trail a n → 1 < m →
    (∀ t ∈ Active a n m, t < m) →
    ∀ size d, (Active a n m).card ≤ size →
      ∑ t ∈ Active a n m, t ≤ d →
      ∀ i < n, a (i+1) < m + size*((size+3)*d)
  deep : ∀ a n d u v k, Blocked a n d v u →
    43 ≤ u → u ≤ 50 → 3 ≤ d → 4302 ≤ v → v < 12500 →
    v ≤ k → 10000*k ≤ 13456*v+21384 →
    (exits a n k).card ≤ 4*u+399 →
    (debt a n v k).card ≤ 2*u+200 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → d*v < 43^11 → False
  bigger : ∀ a n d u v k, Blocked a n d v u →
    51 ≤ u → u ≤ 199 → 3 ≤ d → 4153 ≤ v → v < 12500 →
    v ≤ k → 10000*k ≤ 13456*v+21384 →
    (exits a n k).card ≤ 4*u+399 →
    (debt a n v k).card ≤ 2*u+200 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → d*v < 51^11 → False
  slots5 : ∀ v, 4106 ≤ v → v ≤ 5004 →
    21000 ≤ 1000*((Ioo v ((105*v+99)/100)).filter Nat.Prime).card
  cut5 : ∀ a n u v, Trail a n → 0 < u → u ≤ 246 → v.Coprime u →
    ¬ Spent a n v u → 4106 ≤ v → v ≤ 5004 → ¬ 2 ∣ v → ¬ 3 ∣ v →
    21 ≤ ((Ioo v ((105*v+99)/100)).filter Nat.Prime).card →
    ∃ k, v ≤ k ∧ 100*k ≤ 105*v+99 ∧
      (exits a n k).card ≤ 4*u+572 ∧ (debt a n v k).card ≤ 2*u+28
  plus : ∀ a n u v k, Blocked a n 2 v u → 82 ≤ u → u ≤ 246 → 2 ∣ u →
    4106 ≤ v → v < 12500 → (∀ t ∈ Active a n (2*v), t < 2*v) → v ≤ k →
      (¬ 3 ∣ v ∧ v ≤ 5004 ∧ 100*k ≤ 105*v+99 ∧
        (exits a n k).card ≤ 4*u+572 ∧ (debt a n v k).card ≤ 2*u+28) ∨
      ((3 ∣ v ∨ 5005 ≤ v) ∧ (exits a n k).card ≤ 4*u+926 ∧
        ((100*k ≤ 109*v+199 ∧ (debt a n v k).card ≤ 2*u+67) ∨
          (9401 ≤ v ∧ 10000*k ≤ 13456*v+21384 ∧
            (debt a n v k).card ≤ 2*u+200))) → False
  tiny : ∀ a n u v k, Blocked a n 2 v u → 43 ≤ u → u ≤ 80 →
    4272 ≤ v → v < 12500 → v ≤ k → 3885+k ≤ 2*v →
    10000*k ≤ 13456*v+21384 → (exits a n k).card ≤ 4*u+926 →
    (debt a n v k).card ≤ 242+(2*v-k-3885)/15 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → False
set_option maxRecDepth 4096 in
structure StripLeft : Prop where
  reverse : ∀ a n d u v, 1 ≤ u → u ≤ 42 → 4310 ≤ v → v < 12500 →
    4351 < u+v →
    ¬ Blocked a n d v u
set_option maxRecDepth 4096 in
theorem strip_clear (sm : Smaller) (lt : OddTools)
    (prices : Prices) (f : LastFour) (rest : CrossTiny) :
    StripLeft := by
  constructor
  intro a n d u v hu su lo hi big r
  have low : 2 ≤ u := by
    by_contra! bad
    have eq : u = 1 := by omega
    subst u
    exact lt.unit r
  have cp := r.2.2.2.2.2.1
  have fr := r.2.2.2.2.2.2.2.1
  have roof := sm.roof a n u v r.1 hu (by omega) cp fr (by omega) hi
  have size : (Active a n (2*v)).card ≤ 2*v := by
    have sub : Active a n (2*v) ⊆ range (2*v) :=
      fun t ht => mem_range.mpr (roof t ht)
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ (2*v)*(2*v) := by
    apply (sum_le_sum (fun t ht => (roof t ht).le)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have last := r.2.2.2.2.2.2.1
  have cap : d*v < 43^11 := by
    rw [← last]
    cases n with
    | zero => rw [r.1.start]; decide
    | succ n =>
      apply (sm.height _ _ _ r.1 (by omega) roof _ _ size mass n
        (Nat.lt_succ_self n)).trans_le
      calc
        _ ≤ 25000 + 25000*((25000+3)*(25000*25000)) := by gcongr <;> omega
        _ ≤ 43^11 := by decide
  have rev : ¬ Spent a n u v := by
    rintro ⟨i,h,e⟩
    exact fr ⟨i,h,reversed e⟩
  have existsK : ∃ j, Strip a n u v j 43 ∧
      (2 ∣ u ∨ 3 ∣ u → (debt a n v j).card ≤
        2*u+200 ∧
        (debt a n v j).card ≤ 151+(2*v-j-3885)/15 ∧
        (v ≤ 9400 → j = edge v + 1 ∧ (debt a n v j).card ≤ 2*u+67)) := by
    have bound : u ≤ 246 := by omega
    by_cases small : v ≤ 9400
    · let j := edge v + 1
      have num := sm.slots v (by omega) (by omega)
      have sz := sm.high a n u v j (by unfold j edge; omega)
        (by unfold j edge; omega) r.1 hu bound (by omega) small cp fr num
      have many : 35 ≤ ((Ioo v j).filter Nat.Prime).card := by
        have sub : Pool v (edge v) ⊆ (Ioo v j).filter Nat.Prime :=
          filter_subset_filter _ (Ioo_subset_Ioo le_rfl (Nat.le_succ _))
        have := card_le_card sub
        omega
      have cost := sm.late2 r.1 hu (by omega : u < v) cp fr
        (by omega) small (by unfold j edge; omega : v ≤ j)
        (by unfold j edge; omega) (B := 126) (d := 5) (z := 16)
        (.inl ⟨rfl,rfl⟩) many (by decide +kernel)
      refine ⟨j,⟨r.1,hu,by omega,by omega,by decide,by omega,hi,
        by unfold j edge; omega,by unfold j edge; omega,
        by unfold j edge; omega,cp.symm,rev,by omega,by omega,roof⟩,?_⟩
      intro dv
      have alt := sm.late2 r.1 hu (by omega : u < v) cp fr
        (by omega) small (by unfold j edge; omega : v ≤ j)
        (by unfold j edge; omega) (B := 65) (d := 4) (z := 3)
        (.inr ⟨dv,rfl,rfl⟩) many (by decide +kernel)
      omega
    obtain ⟨j,l,g,sz,cost⟩ :=
      sm.late a n u v r.1 hu (by omega) (by omega) hi cp fr
    exact ⟨j,⟨r.1,hu,by omega,by omega,by decide,by omega,hi,
      l,by omega,g,cp.symm,rev,by omega,by omega,roof⟩,by omega⟩
  obtain ⟨j,s,cut⟩ := existsK
  by_cases good : u ∈ oddDone
  · exact lt.odd lt.rates s r cap (by simp [oddDone] at good; omega) su good
  have dv : 2 ∣ u ∨ 3 ∣ u := by simp [oddDone] at good; omega
  have du := lt.du lt.rates s r cap
  by_cases pick : u ∈ chosen
  · exact prices.batch lt.rates s r du pick
      (prices.price lt.rates s ((cut dv).2.1))
  have left : u ∈ ({2,3,4,6,8,10,12,14,18} : Finset ℕ) := by
    simp [oddDone,chosen] at good pick ⊢
    omega
  by_cases mini : u ∈ ({2,3,4,6,8} : Finset ℕ)
  · have small : u ≤ 8 := by simp at mini; omega
    apply rest lt.rates r mini (by omega) hi s.vk
    by_cases near : v ≤ 9400
    · obtain ⟨e,c⟩ := (cut dv).2.2 near
      exact .inl ⟨near,by unfold edge at e; omega,by omega⟩
    exact .inr ⟨by omega,s.prop,(cut dv).1.trans (by omega)⟩
  have four : u ∈ cases4 := by simp [cases4] at left mini ⊢; omega
  have left : u ∈ ({4,6,8,10,12,14,18} : Finset ℕ) := by
    simp [cases4] at four ⊢; omega
  obtain ⟨rfl,rfl,rfl⟩ := f.small lt.rates s r du four lo
    (f.weights lt.rates s (cut dv).2.1 left)
  obtain ⟨e,fee⟩ := (cut dv).2.2 (by decide)
  have j0 : j = 7146 := e
  subst j
  have few := fun m (l : 8760 ≤ m) (h : m ≤ 13110) =>
    (f.few lt.rates s fee rfl rfl rfl l h).2
  exact f.finish lt.rates s r
    (few 11360 (by decide) (by decide) le_rfl)
    (few 13110 (by decide) le_rfl (by decide)) (f.corner lt.rates s fee)
set_option maxRecDepth 4096 in
theorem strip_done (sm : Smaller) (rest : StripLeft) : Remaining := by
  intro a n d u v hu su lo hi big bl
  have two : u ≤ 199 ∨ d = 2 := by
    by_cases low : u ≤ 199
    · exact Or.inl low
    have small : d < 3 := by
      by_contra! high
      exact sm.triple a n d u v (by omega) su lo hi high bl
    have hd : 1 < d := bl.elim (·.2.1) (·.2.1)
    omega
  have bound : u ≤ 246 := by
    by_contra! high
    obtain rfl : d = 2 := by omega
    exact sm.twice a n u v high su lo hi bl
  rcases bl with f|r
  · have rev : ¬ Spent a n v u := by
      rintro ⟨i,lt,e⟩
      exact f.2.2.2.2.2.2.2.1 ⟨i,lt,reversed e⟩
    obtain ⟨k,l,g,_,pay⟩ := sm.late a n u v f.1 hu su lo hi
      f.2.2.2.2.2.1.symm rev
    have res := sm.front a n d u v k f su big l g pay
      (sm.classif a n d u v f (by omega))
    obtain rfl : d = 2 := by omega
    have upper : v ≤ 9400 := by omega
    have num := sm.slots v (by omega) (by omega)
    have vj : v ≤ edge v := by unfold edge; omega
    have up : 100*edge v ≤ 109*v+99 := by unfold edge; omega
    have many : 35 ≤ (Pool v (edge v)).card := by omega
    have cost : (debt a n v (edge v)).card ≤ 2*u+fee u := by
      have base := sm.late2 f.1 hu (by omega : u < v)
        f.2.2.2.2.2.1.symm rev (by omega) upper vj (by omega)
        (B := 126) (d := 5) (z := 16) (.inl ⟨rfl,rfl⟩) many
        (by decide +kernel)
      unfold fee
      split
      · rename_i dv
        have high := sm.late2 f.1 hu (by omega : u < v)
          f.2.2.2.2.2.1.symm rev (by omega) upper vj (by omega)
          (B := 65) (d := 4) (z := 3) (.inr ⟨dv,rfl,rfl⟩) many
          (by decide +kernel)
        omega
      omega
    obtain ⟨miss,rate⟩ := sm.narrowed f (by omega) bound big vj up cost
    exact sm.four a n u v f (by omega) big miss rate
  by_cases low : u ≤ 42
  · exact rest.reverse a n d u v hu low (by omega) hi big r
  have cp := r.2.2.2.2.2.1
  have fr := r.2.2.2.2.2.2.2.1
  have roof := sm.roof a n u v r.1 hu (by omega) cp fr (by omega) hi
  have eq : d = 2 := by
    have hd := r.2.1
    by_contra! neq
    have size : (Active a n (2*v)).card ≤ 2*v := by
      have sub : Active a n (2*v) ⊆ range (2*v) :=
        fun t ht => mem_range.mpr (roof t ht)
      simpa using card_le_card sub
    have mass : ∑ t ∈ Active a n (2*v), t ≤ (2*v)*(2*v) := by
      apply (sum_le_sum (fun t ht => (roof t ht).le)).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ size
    have last := r.2.2.2.2.2.2.1
    have cap : d*v < 43^11 := by
      rw [← last]
      cases n with
      | zero => rw [r.1.start]; decide
      | succ n =>
        apply (sm.height _ _ _ r.1 (by omega) roof _ _ size mass n
          (Nat.lt_succ_self n)).trans_le
        calc
          _ ≤ 25000 + 25000*((25000+3)*(25000*25000)) := by gcongr <;> omega
          _ ≤ 43^11 := by decide
    obtain ⟨j,l,g,sz,cost⟩ := sm.late a n u v r.1 hu su lo hi cp fr
    by_cases early : u ≤ 50
    · exact sm.deep a n d u v j r (by omega) early (by omega)
        (by omega) hi l g sz cost roof cap
    exact sm.bigger a n d u v j r (by omega) (by omega) (by omega)
      (by omega) hi l g sz cost roof (by omega)
  subst d
  have short : u ≤ 80 ∧ (u ≤ 50 ∨ 2 ∣ u) ∨ 51 ≤ u ∧ ¬ 2 ∣ u := by
    by_contra! fail
    have even : 2 ∣ u := by omega
    by_cases easy : 3 ∣ v ∨ 5005 ≤ v
    · by_cases small : v ≤ 9400
      · let j := edge v + 1
        have num := sm.slots v (by omega) (by omega)
        have sz := sm.high a n u v j (by unfold j edge; omega)
          (by unfold j edge; omega) r.1 hu bound (by omega) small cp fr num
        have many : 35 ≤ ((Ioo v j).filter Nat.Prime).card := by
          have sub : Pool v (edge v) ⊆ (Ioo v j).filter Nat.Prime :=
            filter_subset_filter _ (Ioo_subset_Ioo le_rfl (Nat.le_succ _))
          have := card_le_card sub
          omega
        have vj : v ≤ j := by unfold j edge; omega
        have cost := sm.late2 r.1 hu (by omega : u < v) cp fr
          (by omega) small vj (by unfold j edge; omega)
          (B := 65) (d := 4) (z := 3)
          (.inr ⟨.inl even,rfl,rfl⟩) many (by decide +kernel)
        exact sm.plus a n u v j r (by omega) bound even (by omega) hi
          roof vj (.inr ⟨easy,sz.trans (by omega),
            .inl ⟨by unfold j edge; omega,by omega⟩⟩)
      obtain ⟨j,l,g,sz,cost⟩ := sm.late a n u v r.1 hu su lo hi cp fr
      exact sm.plus a n u v j r (by omega) bound even (by omega) hi
        roof l (.inr ⟨easy,sz.trans (by omega),.inr ⟨by omega,g,cost⟩⟩)
    have num := sm.slots5 v (by omega) (by omega)
    obtain ⟨j,vj,g,sz,cost⟩ := sm.cut5 a n u v r.1 hu bound cp fr
      (by omega) (by omega)
      (Nat.prime_two.coprime_iff_not_dvd.mp (cp.symm.of_dvd_left even))
      (by omega) (by omega)
    exact sm.plus a n u v j r (by omega) bound even (by omega) hi
      roof vj (.inl ⟨by omega,by omega,g,sz,cost⟩)
  by_cases small : v ≤ 9400
  · let j := edge v + 1
    have num := sm.slots v (by omega) (by omega)
    have sz := sm.high a n u v j (by unfold j edge; omega)
      (by unfold j edge; omega) r.1 hu bound (by omega) small cp fr num
    have many : 35 ≤ ((Ioo v j).filter Nat.Prime).card := by
      have sub : Pool v (edge v) ⊆ (Ioo v j).filter Nat.Prime :=
        filter_subset_filter _ (Ioo_subset_Ioo le_rfl (Nat.le_succ _))
      have := card_le_card sub
      omega
    have cost := sm.late2 r.1 hu (by omega : u < v) cp fr
      (by omega) small (by unfold j edge; omega : v ≤ j)
      (by unfold j edge; omega) (B := 126) (d := 5) (z := 16)
      (.inl ⟨rfl,rfl⟩) many (by decide +kernel)
    rcases short with ⟨cap,cond⟩|⟨long,odd⟩
    · apply sm.tiny a n u v j r (by omega) cap (by omega) hi
        (by unfold j edge; omega) (by unfold j edge; omega)
        (by unfold j edge; omega) (sz.trans (by omega)) _ roof
      rcases cond with smallu|dv
      · omega
      have alt := sm.late2 r.1 hu (by omega : u < v) cp fr
        (by omega) small (by unfold j edge; omega : v ≤ j)
        (by unfold j edge; omega) (B := 65) (d := 4) (z := 3)
        (.inr ⟨.inl dv,rfl,rfl⟩) many (by decide +kernel)
      omega
    exact sm.odd a n u v j r long (by omega) odd (by omega) hi
      (by unfold j edge; omega) (by unfold j edge; omega)
      (sz.trans (by omega)) (by omega) roof
  obtain ⟨j,l,g,sz,cost⟩ := sm.late a n u v r.1 hu su lo hi cp fr
  rcases short with ⟨cap,_⟩|⟨long,odd⟩
  · exact sm.tiny a n u v j r (by omega) cap (by omega) hi l
      (by omega) g (by omega) (by omega) roof
  exact sm.odd a n u v j r long (by omega) odd (by omega) hi
    l (by omega) (by omega) (by omega) roof
end RatioBridge
namespace PoolProof
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
end RatioBridge
namespace RatioBridge
export _root_.RatioBridge (slots)
end RatioBridge
namespace RatioBridge
open Finset
theorem long_step {v l h b k r m : ℕ}
    (ok : forkTest m h b k r (11*h+2000) 1000)
    (lo : l ≤ v) (hi : v ≤ h) (hm : 2*m ≤ (114*l+99)/100) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  have sub : Pool v (2*m) ⊆ Pool v ((114*v+99)/100) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have := fork_use ok (le_refl m) hi
  have := card_le_card sub
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer1 {v : ℕ} (lo : 12500 ≤ v) (hi : v ≤ 12840) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 7125 12840 120 5 65 (11*12840+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer2 {v : ℕ} (lo : 12841 ≤ v) (hi : v ≤ 13176) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 7319 13176 121 5 91 (11*13176+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer3 {v : ℕ} (lo : 13177 ≤ v) (hi : v ≤ 13566) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 7511 13566 123 5 88 (11*13566+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer4 {v : ℕ} (lo : 13567 ≤ v) (hi : v ≤ 13996) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 7733 13996 125 5 95 (11*13996+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer5 {v : ℕ} (lo : 13997 ≤ v) (hi : v ≤ 14478) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 7978 14478 127 5 99 (11*14478+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer6 {v : ℕ} (lo : 14479 ≤ v) (hi : v ≤ 14908) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 8253 14908 129 6 31 (11*14908+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer7 {v : ℕ} (lo : 14909 ≤ v) (hi : v ≤ 15318) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 8498 15318 131 6 71 (11*15318+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer8 {v : ℕ} (lo : 15319 ≤ v) (hi : v ≤ 15726) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 8732 15726 133 6 101 (11*15726+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer9 {v : ℕ} (lo : 15727 ≤ v) (hi : v ≤ 16110) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 8964 16110 134 7 13 (11*16110+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer10 {v : ℕ} (lo : 16111 ≤ v) (hi : v ≤ 16572) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 9183 16572 136 7 1 (11*16572+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer11 {v : ℕ} (lo : 16573 ≤ v) (hi : v ≤ 17000) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 9447 17000 138 7 51 (11*17000+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer12 {v : ℕ} (lo : 17001 ≤ v) (hi : v ≤ 17392) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 9691 17392 140 7 99 (11*17392+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer13 {v : ℕ} (lo : 17393 ≤ v) (hi : v ≤ 17836) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 9914 17836 141 7 100 (11*17836+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer14 {v : ℕ} (lo : 17837 ≤ v) (hi : v ≤ 18268) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 10167 18268 143 8 9 (11*18268+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer15 {v : ℕ} (lo : 18269 ≤ v) (hi : v ≤ 18718) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 10413 18718 145 8 30 (11*18718+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer16 {v : ℕ} (lo : 18719 ≤ v) (hi : v ≤ 19236) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 10670 19236 147 8 28 (11*19236+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer17 {v : ℕ} (lo : 19237 ≤ v) (hi : v ≤ 19776) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 10965 19776 149 8 53 (11*19776+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer18 {v : ℕ} (lo : 19777 ≤ v) (hi : v ≤ 20326) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 11273 20326 151 8 86 (11*20326+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer19 {v : ℕ} (lo : 20327 ≤ v) (hi : v ≤ 20920) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 11586 20920 153 8 102 (11*20920+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer20 {v : ℕ} (lo : 20921 ≤ v) (hi : v ≤ 21516) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 11925 21516 155 9 15 (11*21516+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer21 {v : ℕ} (lo : 21517 ≤ v) (hi : v ≤ 22090) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 12265 22090 157 9 68 (11*22090+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer22 {v : ℕ} (lo : 22091 ≤ v) (hi : v ≤ 22638) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 12592 22638 159 9 121 (11*22638+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer23 {v : ℕ} (lo : 22639 ≤ v) (hi : v ≤ 23166) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 12904 23166 161 10 41 (11*23166+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer24 {v : ℕ} (lo : 23167 ≤ v) (hi : v ≤ 23726) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 13205 23726 163 10 62 (11*23726+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer25 {v : ℕ} (lo : 23727 ≤ v) (hi : v ≤ 24238) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 13524 24238 165 10 125 (11*24238+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer26 {v : ℕ} (lo : 24239 ≤ v) (hi : v ≤ 24780) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 13816 24780 167 11 18 (11*24780+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outer27 {v : ℕ} (lo : 24781 ≤ v) (hi : v ≤ 25356) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact long_step (by decide +kernel :
    forkTest 14125 25356 169 11 39 (11*25356+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem outers {v : ℕ} (lo : 12500 ≤ v) (hi : v ≤ 25000) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  by_cases h1 : v ≤ 12840
  · exact outer1 lo h1
  by_cases h2 : v ≤ 13176
  · exact outer2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 13566
  · exact outer3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 13996
  · exact outer4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 14478
  · exact outer5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 14908
  · exact outer6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 15318
  · exact outer7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 15726
  · exact outer8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 16110
  · exact outer9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 16572
  · exact outer10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 17000
  · exact outer11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 17392
  · exact outer12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 17836
  · exact outer13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 18268
  · exact outer14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 18718
  · exact outer15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 19236
  · exact outer16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 19776
  · exact outer17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 20326
  · exact outer18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 20920
  · exact outer19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 21516
  · exact outer20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 22090
  · exact outer21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 22638
  · exact outer22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 23166
  · exact outer23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 23726
  · exact outer24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 24238
  · exact outer25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 24780
  · exact outer26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 25356
  · exact outer27 (Nat.lt_of_not_ge h26) h27
  omega
end RatioBridge
namespace RatioBridge
open Finset
def edge (v : ℕ) := (116*v+99)/100
theorem double_pool {v : ℕ} (lo : 4028 ≤ v) (hi : v < 12500) :
    14*v+2000 ≤ 1000*(Pool v (edge v)).card ∧
    64 ≤ (Pool (edge v) (edge (edge v))).card := by
  refine ⟨slots (by omega) (by omega),?_⟩
  set w := edge v
  have lim : 4672 ≤ w ∧ w ≤ 14500 := by unfold w edge; omega
  by_cases lw : w ≤ 12500
  · have := slots (by omega) lw
    unfold edge
    omega
  have use := outers (by omega : 12500 ≤ w) (by omega)
  have sub : Pool w ((114*w+99)/100) ⊆ Pool w (edge w) := by
    intro p hp
    obtain ⟨win,pr⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioo.mp win
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,by unfold edge; omega⟩,pr⟩
  have := card_le_card sub
  omega
end RatioBridge
end PoolProof
namespace DoubleFee
open RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
export _root_.UTopNine.RatioBridge (exhausted)
end RatioBridge
namespace RatioBalance
open Finset
export _root_.UTopNine.RatioBalance (atV flow incoming)
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
export _root_.UTopNine.RatioBalance (balance nonneg deficit zero_sum cuts_exist)
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {v b w : ℕ} {s : Finset ℕ}
export _root_.UArriveSix.RatioBridge (square)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (returns_bound incoming_active active_cost)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
theorem debt_limit (h : Trail a n) (le : v ≤ m) :
    (debt a n v m).card ≤ (exits a n m).card + 1 := by
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := debt a n v m
  let s := exits a n m
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b := fun _ hh => mem_range.mpr (mem_filter.mp hh).2
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    exact mem_range.mpr ((mem_filter.mp hi).2.2.1.trans_le le)
  have ex := exhausted h (square m)
    (by intros; simp [square,and_comm]) (by
      intro x y z hy hz
      simp [square] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have bound : ∀ x ∈ b, (∑ i ∈ c, atV x (a (i+1))) ≤
      (∑ i ∈ range n, flow a l x i) + (if x ∈ s then 1 else 0) +
        atV x (a n) := by
    intro x hx
    by_cases hxs : x ∈ s
    · have hz : ∑ i ∈ c, atV x (a (i+1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : x ≠ a (i+1) := by
          intro e
          exact (mem_filter.mp hi).2.2.2 (e ▸ nested le (mem_filter.mp hxs).1)
        simp [atV,hn]
      rw [hz,balance (hstop x).1]
      have hp := nonneg a l x (stop x)
      simp only [atV,hxs,↓reduceIte]
      split_ifs <;> omega
    · have he : stop x = n := by
        apply le_antisymm (hstop x).1.bound
        by_contra! ht
        obtain ⟨ha,hf⟩ := (hstop x).2 ht
        have hx' : x < m := mem_range.mp hx
        simp [l,square,← ha,hx'] at hf
        exact hxs (mem_filter.mpr
          ⟨mem_active.mpr ⟨_,ht,ha.symm,hf⟩,hx'⟩)
      have hk := (hstop x).1
      rw [he] at hk
      have hh : (∑ i ∈ c, atV x (a (i+1))) ≤
          ∑ i ∈ range n, incoming a l x i := by
        calc
          _ = ∑ i ∈ c, incoming a l x i := by
            apply sum_congr rfl
            intro i hi
            have hn := (mem_filter.mp hi).2.1
            simp [incoming,l,square,not_lt.mpr hn]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _
            unfold incoming atV
            split_ifs <;> norm_num
      rw [balance hk]
      have hp : 0 ≤ atV x (a 0) := by unfold atV; split <;> norm_num
      simp only [hxs,↓reduceIte]
      omega
  have total := sum_le_sum bound
  rw [sum_comm, sum_add_distrib, sum_add_distrib, zero_sum b hl] at total
  have counts : ∀ i ∈ c, (∑ x ∈ b, atV x (a (i+1))) = 1 := by
    intro i hi
    simp [atV,hc i hi]
  rw [sum_congr rfl counts] at total
  have sf : b.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hs hx)
  have endpt : (∑ x ∈ b, atV x (a n)) ≤ 1 := by
    simp [atV]
    split <;> norm_num
  rw [← sum_filter,sf] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  change c.card ≤ s.card + 1
  omega
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
export _root_.FlipUnited.RatioBridge (at_any_cut)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.FlipUnited.RatioBridge (threshold)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.FlipUnited.RatioBridge (fallen)
theorem debt_fallen (h : Trail a n) (le : v ≤ m) :
    (debt a n v m).card ≤ (fallen a n m).card + 1 := by
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := debt a n v m
  let s := fallen a n m
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b :=
    fun _ hh => mem_range.mpr (mem_filter.mp (mem_filter.mp hh).1).2
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    exact mem_range.mpr ((mem_filter.mp hi).2.2.1.trans_le le)
  have ex := exhausted h (square m)
    (by intros; simp [square,and_comm]) (by
      intro x y z hy hz
      simp [square] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have bound : ∀ x ∈ b, (∑ i ∈ c, atV x (a (i+1))) ≤
      (∑ i ∈ range n, flow a l x i) + (if x ∈ s then 1 else 0) +
        atV x (a n) := by
    intro x hx
    by_cases hxs : x ∈ exits a n m
    · have hz : ∑ i ∈ c, atV x (a (i+1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hn : x ≠ a (i+1) := by
          intro e
          exact (mem_filter.mp hi).2.2.2 (e ▸ nested le (mem_filter.mp hxs).1)
        simp [atV,hn]
      rw [hz]
      by_cases neg : (∑ i ∈ range n, flow a l x i) < 0
      · have eq := (deficit (hstop x).1 neg).1
        have mem : x ∈ s := mem_filter.mpr ⟨hxs,eq⟩
        rw [eq,if_pos mem]
        unfold atV
        split <;> omega
      unfold atV
      split_ifs <;> omega
    · have he : stop x = n := by
        apply le_antisymm (hstop x).1.bound
        by_contra! ht
        obtain ⟨ha,hf⟩ := (hstop x).2 ht
        have hx' : x < m := mem_range.mp hx
        simp [l,square,← ha,hx'] at hf
        exact hxs (mem_filter.mpr
          ⟨mem_active.mpr ⟨_,ht,ha.symm,hf⟩,hx'⟩)
      have hk := (hstop x).1
      rw [he] at hk
      have hh : (∑ i ∈ c, atV x (a (i+1))) ≤
          ∑ i ∈ range n, incoming a l x i := by
        calc
          _ = ∑ i ∈ c, incoming a l x i := by
            apply sum_congr rfl
            intro i hi
            have hn := (mem_filter.mp hi).2.1
            simp [incoming,l,square,not_lt.mpr hn]
          _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro i _ _
            unfold incoming atV
            split_ifs <;> norm_num
      rw [balance hk]
      have hp : 0 ≤ atV x (a 0) := by unfold atV; split <;> norm_num
      split <;> omega
  have total := sum_le_sum bound
  rw [sum_comm, sum_add_distrib, sum_add_distrib, zero_sum b hl] at total
  have counts : ∀ i ∈ c, (∑ x ∈ b, atV x (a (i+1))) = 1 := by
    intro i hi
    simp [atV,hc i hi]
  rw [sum_congr rfl counts] at total
  have sf : b.filter (· ∈ s) = s := by
    ext x
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun hx => hs hx)
  have endpt : (∑ x ∈ b, atV x (a n)) ≤ 1 := by
    simp [atV]
    split <;> norm_num
  rw [← sum_filter,sf] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  change c.card ≤ s.card + 1
  omega
export _root_.FlipUnited.RatioBridge (flip)
theorem half_debt (h : Trail a n) (pr : p.Prime) (le : v ≤ p) :
    2*(debt a n v (p+1)).card ≤ (exits a n p).card+3 := by
  have sub : debt a n v (p+1) ⊆ debt a n v p := by
    intro i hi
    obtain ⟨hi,l,r⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by omega,r⟩
  have inc : fallen a n p ∪ fallen a n (p+1) ⊆ insert p (exits a n p) := by
    intro x hx
    rcases mem_union.mp hx with l|r
    · exact mem_insert_of_mem (mem_filter.mp l).1
    obtain ⟨act,lt⟩ := mem_filter.mp (mem_filter.mp r).1
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with e|l
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨nested (by omega) act,l⟩)
  have dis : Disjoint (fallen a n p) (fallen a n (p+1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact flip h pr hy (mem_filter.mp (mem_filter.mp hx).1).2 hx
  have bound := (card_le_card inc).trans (card_insert_le _ _)
  rw [card_union_of_disjoint dis] at bound
  have := card_le_card sub
  have := debt_fallen h le
  have := debt_fallen h (show v ≤ p+1 by omega)
  omega
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density density_range)
export _root_.FlipUnited.RatioSieve (sharp five error_zero)
export _root_.RatioSieve (parity_error odd_gain)
theorem margin {v u T : ℕ} (hu : 0 < u) (hv : 1 < v) (hi : v ≤ 30029)
    (gap : 2*u+332 ≤ T) :
    44 + 2*((Ico 1 u).filter v.Coprime).card ≤
      ((Ico 1 T).filter v.Coprime).card := by
  have prime : ∀ p ∈ v.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := five (by omega : 0 < v) hi
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := sharp prime size
  have upper := (error_zero prime (u-1)).2
  have lower : 2-2^v.primeFactors.card ≤
      2*((allowed v.primeFactors 0 (T-1)).card-
        ((T-1 : ℕ) : ℚ)*density v.primeFactors) := by
    rcases (error_zero prime (T-1)).1 with h|h
    · exact h
    exact False.elim ((Nat.nonempty_primeFactors.mpr hv).ne_empty h)
  have eq (n : ℕ) : allowed v.primeFactors 0 (n-1) =
      (Ico 1 n).filter v.Coprime := by
    rw [coprime_set (by omega : 0 < v),
      show Ioc 0 (n-1) = Ico 1 n by ext; simp; omega]
  rw [eq] at lower upper
  have extra := mul_le_mul_of_nonneg_right (show
    (2:ℚ)*((u-1 : ℕ) : ℚ)+333 ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+333 ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  by_cases even : 2 ∈ v.primeFactors
  · have u1 := (parity_error prime even (u-1)).2.2
    have t1 := (parity_error prime even (T-1)).2.1
    rw [eq] at u1 t1
    linarith
  have := odd_gain prime even size
  linarith
end RatioSieve
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
variable {a : ℕ → ℕ} {n u v : ℕ}
theorem high_cut {k : ℕ} (low : 116*v+99 ≤ 100*k)
    (top : k ≤ 2*v) (h : Trail a n) (hu : 0 < u) (su : u ≤ 999)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card) :
    (exits a n k).card ≤ 2*(2*u+332) := by
  let P := Pool v ((116*v+99)/100)
  change 14*v+2000 ≤ 1000*P.card at num
  have ne : P.Nonempty := card_pos.mp (by omega)
  let p := P.max' ne
  let l := P.min' ne
  have pm : p ∈ P := max'_mem _ _
  have lm : l ∈ P := min'_mem _ _
  obtain ⟨pm,pr⟩ := mem_filter.mp pm
  obtain ⟨lm,lr⟩ := mem_filter.mp lm
  obtain ⟨vp,up⟩ := mem_Ioo.mp pm
  obtain ⟨vl,ul⟩ := mem_Ioo.mp lm
  have bound : (exits a n k).card ≤ 2*(2*u+332) := by
    by_contra! big
    let Q := (P.erase l).erase p
    have many : P.card ≤ Q.card+2 := by
      have e2 : (P.erase l).card ≤ Q.card+1 := by
        have := card_insert_le p Q
        apply le_trans _ this
        apply card_le_card
        intro x hx
        by_cases e : x = p
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩)
      have e3 := card_erase_add_one (show l ∈ P from min'_mem P ne)
      omega
    have use := threshold (P := Q) h hu (by omega) cp fr
      (by omega : v ≤ l+1) (by omega : 2*u+332 ≤ v) (by omega) (by
        intro x hx
        obtain ⟨xp,hx⟩ := mem_erase.mp hx
        obtain ⟨xl,hx⟩ := mem_erase.mp hx
        have ll : l ≤ x := min'_le P x hx
        have pp : x ≤ p := le_max' P x hx
        exact ⟨(mem_filter.mp hx).2,by omega,by omega,by omega⟩) big
    have half := half_debt h lr vl.le
    have sub : exits a n l ⊆ range l :=
      fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    have le := card_le_card sub
    rw [card_range] at le
    have gain := RatioSieve.margin hu (by omega : 1 < v)
      (by omega) (le_refl (2*u+332))
    unfold cnt at use
    have := Nat.mul_le_mul_left Q.card
      (show 43 ≤ ((Ico 1 (2*u+332)).filter v.Coprime).card -
        (2*((Ico 1 u).filter v.Coprime).card+1) by omega)
    omega
  exact bound
end RatioBridge
namespace RatioSieve
open Finset
theorem reset_margin {v u T : ℕ} (hu : 0 < u) (hv : 1 < v) (hi : v ≤ 30029)
    (gap : 2*u+199 ≤ T) :
    17 + 2*((Ico 1 u).filter v.Coprime).card ≤
      ((Ico 1 T).filter v.Coprime).card := by
  have prime : ∀ p ∈ v.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := five (by omega : 0 < v) hi
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := sharp prime size
  have upper := (error_zero prime (u-1)).2
  have lower : 2-2^v.primeFactors.card ≤
      2*((allowed v.primeFactors 0 (T-1)).card-
        ((T-1 : ℕ) : ℚ)*density v.primeFactors) := by
    rcases (error_zero prime (T-1)).1 with h|h
    · exact h
    exact False.elim ((Nat.nonempty_primeFactors.mpr hv).ne_empty h)
  have eq (n : ℕ) : allowed v.primeFactors 0 (n-1) =
      (Ico 1 n).filter v.Coprime := by
    rw [coprime_set (by omega : 0 < v),
      show Ioc 0 (n-1) = Ico 1 n by ext; simp; omega]
  rw [eq] at lower upper
  have extra := mul_le_mul_of_nonneg_right (show
    (2:ℚ)*((u-1 : ℕ) : ℚ)+200 ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+200 ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  by_cases even : 2 ∈ v.primeFactors
  · have u1 := (parity_error prime even (u-1)).2.2
    have t1 := (parity_error prime even (T-1)).2.1
    rw [eq] at u1 t1
    linarith
  have := odd_gain prime even size
  linarith
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
export _root_.PoolProof.RatioBridge (edge)
theorem reset_cut {k : ℕ} (h : Trail a n)
    (hu : 0 < u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v < 12500)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v (edge v)).card)
    (many : 63 ≤ (Pool (edge v) k).card)
    (top : k ≤ 2*v) :
    (exits a n k).card ≤ 4*u+398 := by
  by_contra! big
  let P := Pool (edge v) k
  change 63 ≤ P.card at many
  have ne : P.Nonempty := card_pos.mp (by omega)
  let l := P.min' ne
  have lm : l ∈ P := min'_mem P ne
  obtain ⟨win,pr⟩ := mem_filter.mp lm
  obtain ⟨vl,lk⟩ := mem_Ioo.mp win
  unfold edge at vl
  have first := high_cut (by omega : 116*v+99 ≤ 100*l) (by omega)
    h hu (by omega) (by omega) (by omega) cp fr num
  have half := half_debt h pr (by omega : v ≤ l)
  have use := threshold (P := P.erase l) h hu (by omega) cp fr
    (by omega : v ≤ l+1) (by omega : 2*u+199 ≤ v) (by omega)
    (k := k) (by
      intro x hx
      obtain ⟨xl,hx⟩ := mem_erase.mp hx
      have ll : l ≤ x := min'_le P x hx
      obtain ⟨mem,px⟩ := mem_filter.mp hx
      have := (mem_Ioo.mp mem).2
      exact ⟨px,by omega,by omega,by omega⟩) (by omega)
  have gain := RatioSieve.reset_margin hu (by omega : 1 < v)
    (by omega) (le_refl (2*u+199))
  have size := card_erase_add_one lm
  have bound := Nat.mul_le_mul_left (P.erase l).card
    (show 16 ≤ cnt v 1 (2*u+199) - (2*cnt v 1 u+1) by unfold cnt; omega)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
theorem double_bill {p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 324) (hu : 0 < u)
    (lo : 4028 ≤ v) (hi : v < 12500)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 172*v ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p)
    (many : 64 ≤ (Pool (edge v) (edge (edge v))).card)
    (act : t ∈ Active a n b ∨
      (a n = t ∧ ∀ w, 0 < w → w < b → t.Coprime w → Spent a n t w))
    (high : ∀ i ≤ n, a i < 200^(7+1))
    (miss : ∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-7) ≤ 4*u+401 := by
  have sub : Pool (edge v) (edge (edge v)) ⊆ Pool (edge v) p := by
    intro i hi
    obtain ⟨win,pi⟩ := mem_filter.mp hi
    obtain ⟨l,g⟩ := mem_Ioo.mp win
    unfold edge at g
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,by omega⟩,pi⟩
  have := card_le_card sub
  have bound := reset_cut (k := p) h hu su lo hi cp fr num (by omega) top
  have debt0 := half_debt h pr mp
  let X := (Active a n t).filter (p+1 ≤ ·)
  have pay : cnt t (p+1) b ≤ 2*X.card := by
    rcases act with act|⟨eq,full⟩
    · apply active_cost h act
      intro y hy
      obtain ⟨mem,co⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp mem
      exact ⟨by omega,l,r,co⟩
    apply (returns_bound (L := p+1) h le_rfl eq _).trans
      (Nat.mul_le_mul_left _ (card_le_card (incoming_active le_rfl)))
    intro y hy
    obtain ⟨mem,co⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ico.mp mem
    exact ⟨l,full y (by omega) r co⟩
  have each (x : ℕ) (hx : x ∈ X) :
      P.card-7 ≤ (P.filter x.Coprime).card := by
    obtain ⟨i,lt,rfl,_⟩ := mem_active.mp (mem_filter.mp hx).1
    have := prime_loss (s := P) (by decide : 1 < 200) (h.pos i)
      (high i lt.le) (fun y hy => ⟨(miss y hy).1,(miss y hy).2.1⟩)
    have := card_filter_add_card_filter_not (s := P) (a i).Coprime
    omega
  have bill := at_any_cut (P := P) (t := t) h
    (by omega : m ≤ p+1) (by
      intro y hy
      obtain ⟨_,py,rest⟩ := miss y hy
      exact ⟨py.pos,rest⟩)
  have total := (sum_le_sum each).trans bill
  rw [sum_const,smul_eq_mul] at total
  apply (Nat.mul_le_mul_right _ pay).trans
  rw [mul_assoc]
  omega
end RatioBridge
end DoubleFee
namespace RatioBridge
open Finset
structure OtherFour : Prop where
  triple : ∀ a n d u v, 200 ≤ u → u ≤ 324 → 4028 ≤ v → v < 12500 →
    3 ≤ d → ¬ (Blocked a n d u v ∨ Blocked a n d v u)
  twice : ∀ a n u v, 247 ≤ u → u ≤ 324 → 4028 ≤ v → v < 12500 →
    ¬ (Blocked a n 2 u v ∨ Blocked a n 2 v u)
  roof : ∀ a n u v, Trail a n → 0 < u → u < v → v.Coprime u →
    ¬ Spent a n v u → 4106 ≤ v → v < 12500 →
    ∀ t ∈ Active a n (2*v), t < 2*v
  height : ∀ a n m, Trail a n → 1 < m →
    (∀ t ∈ Active a n m, t < m) →
    ∀ size d, (Active a n m).card ≤ size →
      ∑ t ∈ Active a n m, t ≤ d →
      ∀ i < n, a (i+1) < m + size*((size+3)*d)
namespace Small
theorem composite_cap {a : ℕ → ℕ} {n u v : ℕ} {q : Finset ℕ}
    (h : Trail a n) (hu : 200 ≤ u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p.Prime ∧ p.Coprime v ∧
      p ∈ Active a n ((43*v+24)/25)) : q.card ≤ 24 := by
  let b := (43*v+24)/25
  let r := (1130*v+9999)/10000
  have bd : b/u ≤ b/200 := Nat.div_le_div_left hu (by decide)
  have bill := image_grid (r := r) h (by omega) (by omega)
    (by unfold b; omega : v < b) cp fr nu nv hq (by
      intro t ht tu
      have small : u*t ≤ 500000 :=
        (Nat.mul_le_mul su (tu.le.trans su)).trans (by decide)
      have est := rates.six (Nat.mul_pos (by omega : 0 < u) ht) small
        (by omega : 0 < v+1) (by unfold b; omega : v+1 ≤ b)
      unfold cnt at est
      rw [show Ioo v b = Ico (v+1) b by ext; simp]
      unfold r b at *
      omega)
  by_contra! big
  have := Nat.mul_le_mul_right r (show 25 ≤ q.card by omega)
  unfold r b at *
  omega
variable {a : ℕ → ℕ} {n u v b : ℕ}
theorem composite_clash {p : ℕ}
    (h : Trail a n) (hu : 200 ≤ u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (3*u) (2*v) ∨ FullTo a n (2*v) (3*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 165*((Pool u (3*u)).card-39))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-7) ≤ 4*u+667) : False := by
  classical
  let m := (43*v+24)/25
  let S := Pool u (3*u)
  let Q := S.filter (· ∈ Active a n m)
  let R := S.filter (· ∉ Active a n m)
  have prime (y : ℕ) (hy : y ∈ S) : u < y ∧ y < 3*u ∧ y.Prime := by
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    exact ⟨(mem_Ioo.mp hy).1,(mem_Ioo.mp hy).2,pr⟩
  have few := composite_cap (q := Q.filter v.Coprime) h (by omega) su
    lo hi cp fr nu nv (by
      intro y hy
      obtain ⟨hy,co⟩ := mem_filter.mp hy
      obtain ⟨hy,act⟩ := mem_filter.mp hy
      exact ⟨(prime y hy).1,(prime y hy).2.2,co.symm,act⟩)
  have div := prime_loss (s := Q) (by decide : 1 < 200) (by omega : 0 < v)
    (by omega : v < 200^(1+1)) (by
      intro y hy
      obtain ⟨l,_,pr⟩ := prime y (mem_filter.mp hy).1
      exact ⟨by omega,pr⟩)
  have tot := card_filter_add_card_filter_not (s := Q) v.Coprime
  have split : Q.card+R.card = S.card :=
    card_filter_add_card_filter_not (s := S) (· ∈ Active a n m)
  change 4*u+667 < 165*(S.card-39) at quota
  have many : 7 < R.card := by omega
  let A := Rows a n u b
  have force (l : ℕ) (ul : u ≤ l) (D : Finset ℕ) (dr : D ⊆ R)
      (gt : ∀ y ∈ D, l < y) (num : 7 < D.card) : ∃ t ∈ A, l < t := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
    have lt := (prime w (mem_filter.mp (dr hw)).1).2.1
    have le := gt w hw
    have stock : Stock D l (l+1) (3*u) (400000000000000000) 7 := by
      refine ⟨?_,by omega,by omega,by omega,
        le_trans (by decide : 400000000000000000 ≤ 200^8)
          (Nat.pow_le_pow_left (by omega) _),?_⟩
      · intro y hy
        exact ⟨gt y hy,(prime y (mem_filter.mp (dr hy)).1).2⟩
      exact num.trans_le (card_le_card (fun y hy =>
        mem_filter.mpr ⟨hy,gt y hy⟩))
    have cost : D.card ≤ 2*(Rows a n l b).card + 7 := by
      rcases full with f|f
      · exact (two_rows h f hp stock high).2
      exact (two_rows h f stock hp high).1
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n l b).card by omega)
    obtain ⟨act,up⟩ := mem_filter.mp ht
    exact ⟨t,mem_filter.mpr ⟨act,by omega⟩,up⟩
  obtain ⟨x,hx,_⟩ := force u le_rfl R (fun _ h => h)
    (fun y hy => (prime y (mem_filter.mp hy).1).1) many
  have ne : A.Nonempty := ⟨x,hx⟩
  let z := A.max' ne
  have za : z ∈ Active a n b := (mem_filter.mp (max'_mem A ne)).1
  let D := R.filter (z < ·)
  have tail : D.card ≤ 7 := by
    by_contra! bad
    obtain ⟨t,ht,gt⟩ := force z
      (Nat.le_of_lt (mem_filter.mp (max'_mem A ne)).2)
      D (filter_subset _ _) (fun y hy => (mem_filter.mp hy).2) bad
    exact gt.not_ge (le_max' A t ht)
  let P := R.filter (fun y => ¬ z < y)
  have part : D.card+P.card = R.card :=
    card_filter_add_card_filter_not (s := R) (z < ·)
  have pay := loss z za P (by
    intro y hy
    obtain ⟨hy,le⟩ := mem_filter.mp hy
    obtain ⟨hy,no⟩ := mem_filter.mp hy
    obtain ⟨uy,lt,pr⟩ := prime y hy
    have ne : y ≠ z := fun e => no (e.symm ▸ nested
      (by unfold m; omega : m ≤ b) za)
    exact ⟨by omega,pr,by omega,by omega,no⟩)
  have top := hp.cap
  have zb := below z za
  have uz : u+1 ≤ z := (mem_filter.mp (max'_mem A ne)).2
  have den := rates.five (by omega : 0 < z) (by omega)
    (by omega : 0 < p+1) (by omega : p+1 ≤ b)
  have bill := Nat.mul_le_mul (by omega : 165 ≤ cnt z (p+1) b)
    (by omega : S.card-39 ≤ P.card-7)
  exact quota.not_ge (bill.trans pay)
structure Parts (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  composite_clash {p b : ℕ}
    (h : Trail a n) (hu : 200 ≤ u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v ≤ 12500)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : Stock (Pool v (2*v)) v b (2*v) (400000000000000000) 4)
    (high : ∀ i ≤ n, a i < 400000000000000000)
    (full : FullTo a n (3*u) (2*v) ∨ FullTo a n (2*v) (3*u))
    (below : ∀ t ∈ Active a n b, t < b)
    (wide : 172*v ≤ 100*p) (cut : 100*p+24*v ≤ 100*b)
    (quota : 4*u+667 < 165*((Pool u (3*u)).card-39))
    (loss : ∀ t ∈ Active a n b, ∀ P : Finset ℕ,
      (∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) b * (P.card-7) ≤ 4*u+667) : False
  missing_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 999) (hu : 0 < u)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 116*v+99 ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p) (act : t ∈ Active a n b)
    (high : ∀ i ≤ n, a i < 200^(7+1))
    (miss : ∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-7) ≤ 4*u+667
theorem composite_end {a : ℕ → ℕ} {n u v d p z : ℕ}
    (hd3 : 3 ≤ d)
    (parts : Parts a n u v)
    (low : 200 ≤ u) (su : u ≤ 324) (lv : 4028 ≤ v) (hi : v ≤ 12500)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (dy : 80*v+43000 ≤ 1000*(Pool v (2*v)).card)
    (quota : 4*u+667 < 165*((Pool u (3*u)).card-39))
    (pr : p.Prime) (wide : 172*v ≤ 100*p)
    (cut : 100*p+24*v ≤ 100*(z+1)) (tail : 5 ≤ (Pool z (2*v)).card)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  have lo : 1000 ≤ v := by omega
  have hu : 0 < u := by omega
  have uv : u < v := by omega
  have pow : 400000000000000000 ≤ v^(4+1) :=
    le_trans (by decide : 400000000000000000 ≤ 4028^(4+1))
      (Nat.pow_le_pow_left lv _)
  obtain ⟨b,zb,hp,bw,sz⟩ := reserve_far (by omega : v ≤ z)
    tail (by omega) le_rfl pow (by omega)
  have many : 80*v+38000 ≤ 1000*(Pool v b).card := by omega
  have h0 : Trail a n ∧ u.Coprime v ∧ ¬ Spent a n u v ∧
      (FullTo a n (3*u) (2*v) ∨ FullTo a n (2*v) (3*u)) := by
    rcases bl with bl|bl
    · obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
      exact ⟨h,cp,fr,.inl ⟨an.symm ▸ Nat.mul_le_mul_right _ hd3,
        fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd))⟩⟩
    obtain ⟨h,hd,_,_,_,cp,an,fr,full⟩ := bl
    refine ⟨h,cp.symm,?_,.inr ⟨an.symm ▸ Nat.mul_le_mul_right _ hd,
      fun w hw lt => full w hw (lt.trans_le (Nat.mul_le_mul_right _ hd3))⟩⟩
    rintro ⟨i,hi,edge⟩
    exact fr ⟨i,hi,reversed edge⟩
  obtain ⟨h,cp,fr,full⟩ := h0
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have below := free_roof h hu uv cp.symm rev hp.width lo hp.cap many
  have base (t : ℕ) (ht : t ∈ Active a n (2*v)) : t < 2*v :=
    (below t (nested hp.cap ht)).trans_le hp.cap
  have size : (Active a n (2*v)).card ≤ 2*v := by
    have sub : Active a n (2*v) ⊆ range (2*v) :=
      fun t ht => mem_range.mpr (base t ht)
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ (2*v)*(2*v) := by
    apply (sum_le_sum (fun t ht => (base t ht).le)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have high : ∀ i ≤ n, a i < Roof (2*v) := by
    intro i hi
    cases i with
    | zero => rw [h.start]; unfold Roof; omega
    | succ i => exact height h (by omega) base _ _ size mass i hi
  have htop : ∀ i ≤ n, a i < 400000000000000000 := by
    intro i lt
    apply (high i lt).trans_le
    calc
      _ ≤ Roof (2*12500) := by unfold Roof; gcongr
      _ ≤ 400000000000000000 := by decide
  have ne : a n ≠ u ∧ a n ≠ v := by
    rcases bl with bl|bl
    · obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
      have := Nat.mul_le_mul_right u hd
      refine ⟨by omega,fun e => ?_⟩
      have dv : u ∣ v := ⟨d,by rw [← e,an,mul_comm]⟩
      have := cp.gcd_eq_one
      rw [Nat.gcd_eq_left dv] at this
      omega
    obtain ⟨_,hd,_,_,_,_,an,_⟩ := bl
    have := Nat.mul_le_mul_right v hd
    omega
  apply parts.composite_clash h low su lv hi cp fr ne.1 ne.2 hp htop
    full below wide (by omega) quota
  intro t ht P miss
  exact parts.missing_bill h (by omega) hu (by omega) (by omega)
    cp.symm rev num pr (by omega) (by omega) (by omega) ht
    (fun i li => (htop i li).trans_le (by decide)) miss
theorem quota_triple {u : ℕ} (lo : 200 ≤ u) (hi : u ≤ 324) :
    4*u+667 < 165*((Pool u (3*u)).card-39) := by
  by_cases low : u ≤ 280
  · have le := fork_use (by decide +kernel : forkTest 300 280 40 1 32 50 1)
      (le_refl 300) low
    have sub : Pool u (2*300) ⊆ Pool u (3*u) :=
      filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
    have := card_le_card sub
    omega
  have le := fork_use (by decide +kernel : forkTest 420 324 40 2 2 80 1)
    (le_refl 420) hi
  have sub : Pool u (2*420) ⊆ Pool u (3*u) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have := card_le_card sub
  omega
def Sends (a : ℕ → ℕ) (n t b : ℕ) :=
  t ∈ Active a n b ∨
    (a n = t ∧ ∀ w, 0 < w → w < b → t.Coprime w → Spent a n t w)
theorem double_clash {p : ℕ}
    (hu : 200 ≤ u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v ≤ 12500)
    (bl : Blocked a n 2 u v ∨ Blocked a n 2 v u)
    (below : ∀ t ∈ Active a n (2*v), t < 2*v)
    (cut : 100*p+24*v ≤ 200*v)
    (quota : 4*u+401 < 165*((Pool u (2*u)).card-32))
    (loss : ∀ t, Sends a n t (2*v) → ∀ P : Finset ℕ,
      (∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) (2*v) * (P.card-7) ≤ 4*u+401) : False := by
  classical
  have core : Trail a n ∧ u.Coprime v ∧ ¬ Spent a n u v ∧
      a n ≠ u ∧ a n ≠ v := by
    rcases bl with h|h
    · obtain ⟨h,_,_,_,_,cp,e,fr,_⟩ := h
      exact ⟨h,cp,fr,by omega,by omega⟩
    obtain ⟨h,_,_,_,_,cp,e,fr,_⟩ := h
    refine ⟨h,cp.symm,?_,by omega,by omega⟩
    rintro ⟨i,lt,g⟩
    exact fr ⟨i,lt,reversed g⟩
  obtain ⟨h,cp,fr,nu,nv⟩ := core
  let m := (43*v+24)/25
  let S := Pool u (2*u)
  let W := S.filter v.Coprime
  let R := W.filter (· ∉ Active a n m)
  have prime (y : ℕ) (hy : y ∈ S) : u < y ∧ y < 2*u ∧ y.Prime := by
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    exact ⟨(mem_Ioo.mp hy).1,(mem_Ioo.mp hy).2,pr⟩
  have few := composite_cap (q := W.filter (· ∈ Active a n m)) h hu su
    lo hi cp fr nu nv (by
      intro y hy
      obtain ⟨hy,act⟩ := mem_filter.mp hy
      obtain ⟨hy,co⟩ := mem_filter.mp hy
      exact ⟨(prime y hy).1,(prime y hy).2.2,co.symm,act⟩)
  have div := prime_loss (s := S) (by decide : 1 < 200) (by omega : 0 < v)
    (by omega : v < 200^(1+1)) (by
      intro y hy
      obtain ⟨l,_,pr⟩ := prime y hy
      exact ⟨by omega,pr⟩)
  have tot := card_filter_add_card_filter_not (s := S) v.Coprime
  change W.card + _ = _ at tot
  have split : (W.filter (· ∈ Active a n m)).card+R.card = W.card :=
    card_filter_add_card_filter_not (s := W) (· ∈ Active a n m)
  change 4*u+401 < 165*(S.card-32) at quota
  have ne := card_pos.mp (show 0 < R.card by omega)
  let z := R.max' ne
  have zr : z ∈ R := max'_mem _ _
  obtain ⟨wz,miss⟩ := mem_filter.mp zr
  obtain ⟨sz,co⟩ := mem_filter.mp wz
  obtain ⟨uz,zu,pr⟩ := prime z sz
  have ex : ∃ t, z < t ∧ t < 2*v ∧ Sends a n t (2*v) := by
    rcases bl with f|f
    · obtain ⟨_,_,_,_,_,_,last,_,full⟩ := f
      rw [last] at full
      exact ⟨_,zu,by omega,.inr ⟨last,full⟩⟩
    obtain ⟨_,_,_,_,_,_,last,_,full⟩ := f
    rw [last] at full
    have cz : (2*v).Coprime z := Nat.coprime_mul_iff_left.mpr
      ⟨(pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < z))).symm,co⟩
    have pay := returns_bound (s := {z}) (L := z) h le_rfl last (by
      intro y hy
      rw [mem_singleton.mp hy]
      exact ⟨le_rfl,full z pr.pos zu cz⟩)
    rw [card_singleton] at pay
    obtain ⟨t,ht⟩ := card_pos.mp
      (show 0 < (comesFrom a n (2*v) z).card by omega)
    obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl ht)
    have lt := lt_of_le_of_ne le (fun e => miss
      (e.symm ▸ nested (by unfold m; omega : m ≤ 2*v) act))
    exact ⟨t,lt,below t act,.inl act⟩
  obtain ⟨t,zt,lt,act⟩ := ex
  have pay := loss t act R (by
    intro y hy
    have yz : y ≤ z := le_max' R y hy
    obtain ⟨hy,no⟩ := mem_filter.mp hy
    obtain ⟨l,r,py⟩ := prime y (mem_filter.mp hy).1
    exact ⟨by omega,py,by omega,by omega,no⟩)
  have den := rates.five (by omega : 0 < t) (by omega)
    (by omega : 0 < p+1) (by omega : p+1 ≤ 2*v)
  have bill := Nat.mul_le_mul (by omega : 165 ≤ cnt t (p+1) (2*v))
    (by omega : S.card-32 ≤ R.card-7)
  exact quota.not_ge (bill.trans pay)
def edge (v : ℕ) := (116*v+99)/100
structure DoubleParts (a : ℕ → ℕ) (n u v : ℕ) : Prop where
  double_clash {p : ℕ}
    (hu : 200 ≤ u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v ≤ 12500)
    (bl : Blocked a n 2 u v ∨ Blocked a n 2 v u)
    (below : ∀ t ∈ Active a n (2*v), t < 2*v)
    (cut : 100*p+24*v ≤ 200*v)
    (quota : 4*u+401 < 165*((Pool u (2*u)).card-32))
    (loss : ∀ t, Sends a n t (2*v) → ∀ P : Finset ℕ,
      (∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < (43*v+24)/25 ∧
        y ∉ Active a n ((43*v+24)/25)) →
      cnt t (p+1) (2*v) * (P.card-7) ≤ 4*u+401) : False
  double_bill {t p b m : ℕ} {P : Finset ℕ}
    (h : Trail a n) (su : u ≤ 324) (hu : 0 < u)
    (lo : 4028 ≤ v) (hi : v < 12500)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card)
    (pr : p.Prime) (low : 172*v ≤ 100*p) (top : p ≤ 2*v)
    (mp : m ≤ p)
    (many : 64 ≤ (Pool (edge v) (edge (edge v))).card)
    (act : t ∈ Active a n b ∨
      (a n = t ∧ ∀ w, 0 < w → w < b → t.Coprime w → Spent a n t w))
    (high : ∀ i ≤ n, a i < 200^(7+1))
    (miss : ∀ y ∈ P, 200 ≤ y ∧ y.Prime ∧ y < t ∧ y < m ∧
      y ∉ Active a n m) :
    cnt t (p+1) b * (P.card-7) ≤ 4*u+401
theorem double_end {p z : ℕ} (parts : DoubleParts a n u v)
    (hu : 247 ≤ u) (su : u ≤ 324) (lo : 4028 ≤ v) (hi : v < 12500)
    (num : 14*v+2000 ≤ 1000*(Pool v (edge v)).card)
    (many : 64 ≤ (Pool (edge v) (edge (edge v))).card)
    (dy : 80*v+43000 ≤ 1000*(Pool v (2*v)).card)
    (quota : 4*u+401 < 165*((Pool u (2*u)).card-32))
    (pr : p.Prime) (wide : 172*v ≤ 100*p)
    (cut : 100*p+24*v ≤ 100*(z+1)) (tail : 5 ≤ (Pool z (2*v)).card)
    (bl : Blocked a n 2 u v ∨ Blocked a n 2 v u) : False := by
  have core : Trail a n ∧ v.Coprime u ∧ ¬ Spent a n v u := by
    rcases bl with f|f
    · obtain ⟨h,_,_,_,_,cp,_,fr,_⟩ := f
      refine ⟨h,cp.symm,?_⟩
      rintro ⟨i,lt,e⟩
      exact fr ⟨i,lt,reversed e⟩
    exact ⟨f.1,f.2.2.2.2.2.1,f.2.2.2.2.2.2.2.1⟩
  obtain ⟨h,cp,fr⟩ := core
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (Pool z (2*v)).card by omega)
  obtain ⟨zw,wt⟩ := mem_Ioo.mp (mem_filter.mp hw).1
  have base := free_roof h (by omega) (by omega) cp fr
    (by omega : v < 2*v) (by omega) le_rfl
    (by change 80*v+38000 ≤ 1000*(Pool v (2*v)).card; omega)
  have size : (Active a n (2*v)).card ≤ 2*v := by
    have sub : Active a n (2*v) ⊆ range (2*v) :=
      fun t ht => mem_range.mpr (base t ht)
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ (2*v)*(2*v) := by
    apply (sum_le_sum (fun t ht => (base t ht).le)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have high : ∀ i ≤ n, a i < Roof (2*v) := by
    intro i hi
    cases i with
    | zero => rw [h.start]; unfold Roof; omega
    | succ i => exact height h (by omega) base _ _ size mass i hi
  have cap : ∀ i ≤ n, a i < 200^(7+1) := by
    intro i lt
    apply (high i lt).trans_le
    calc
      _ ≤ Roof (2*12500) := by unfold Roof; gcongr
      _ ≤ 200^(7+1) := by decide
  apply parts.double_clash (by omega) su lo hi.le bl base
    (by omega : 100*p+24*v ≤ 200*v) quota
  intro t act P miss
  exact parts.double_bill h su (by omega) lo hi cp fr num pr
    wide (by omega) (by omega) many act cap miss
def quotaC (u : ℕ) := 4*u+401 < 165*((Pool u (2*u)).card-32)
theorem qc {u l h k r t : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest l h 40 k r t 1)
    (pay : 4*h+401 < 165*(t-32)) : quotaC u := by
  have := fork_use ok lo hi
  unfold quotaC
  omega
theorem quota_all {u : ℕ} (lo : 247 ≤ u) (hi : u ≤ 324) : quotaC u := by
  by_cases h1 : u ≤ 250
  · exact qc lo h1
      (by decide +kernel : forkTest 247 250 40 0 122 41 1)
      (by decide)
  by_cases h2 : u ≤ 256
  · exact qc (Nat.lt_of_not_ge h1) h2
      (by decide +kernel : forkTest 251 256 40 0 123 41 1)
      (by decide)
  by_cases h3 : u ≤ 268
  · exact qc (Nat.lt_of_not_ge h2) h3
      (by decide +kernel : forkTest 257 268 40 0 123 41 1)
      (by decide)
  by_cases h4 : u ≤ 270
  · exact qc (Nat.lt_of_not_ge h3) h4
      (by decide +kernel : forkTest 269 270 40 1 6 42 1)
      (by decide)
  by_cases h5 : u ≤ 276
  · exact qc (Nat.lt_of_not_ge h4) h5
      (by decide +kernel : forkTest 271 276 40 1 5 42 1)
      (by decide)
  by_cases h6 : u ≤ 280
  · exact qc (Nat.lt_of_not_ge h5) h6
      (by decide +kernel : forkTest 277 280 40 1 9 42 1)
      (by decide)
  by_cases h7 : u ≤ 282
  · exact qc (Nat.lt_of_not_ge h6) h7
      (by decide +kernel : forkTest 281 282 40 1 12 42 1)
      (by decide)
  by_cases h8 : u ≤ 292
  · exact qc (Nat.lt_of_not_ge h7) h8
      (by decide +kernel : forkTest 283 292 40 1 9 42 1)
      (by decide)
  by_cases h9 : u ≤ 312
  · exact qc (Nat.lt_of_not_ge h8) h9
      (by decide +kernel : forkTest 293 312 40 1 9 42 1)
      (by decide)
  by_cases h10 : u ≤ 324
  · exact qc (Nat.lt_of_not_ge h9) h10
      (by decide +kernel : forkTest 313 324 40 1 23 48 1)
      (by decide)
  omega
end Small
theorem otherFour : OtherFour := by
  refine ⟨?_,?_,?_,fun _ _ _ => height⟩
  · intro a n d u v low su lv hi hd bl
    obtain ⟨p,z,pr,wide,cut,tail⟩ :=
      windows (v := v) (by omega) hi.le
    have num := (PoolProof.RatioBridge.double_pool lv hi).1
    have dy := (dyads (v := v) (by omega) hi.le).2
    apply Small.composite_end hd _ low su lv hi.le num dy
      (Small.quota_triple low su) pr wide cut tail bl
    exact ⟨Small.composite_clash,image_bill⟩
  · intro a n u v low su lv hi bl
    obtain ⟨p,z,pr,wide,cut,tail⟩ :=
      windows (v := v) (by omega) hi.le
    obtain ⟨num,many⟩ := PoolProof.RatioBridge.double_pool lv hi
    have dy := (dyads (v := v) (by omega) hi.le).2
    apply Small.double_end _ low su lv hi num many dy
      (Small.quota_all low su) pr wide cut tail bl
    exact ⟨Small.double_clash,DoubleFee.RatioBridge.double_bill⟩
  · intro a n u v h hu uv cp fr lv hi
    apply free_roof h hu uv cp fr (by omega) (by omega) le_rfl
    have dy := (dyads (v := v) (by omega) hi.le).2
    unfold Pool at dy
    omega
end RatioBridge
namespace RatioBridge
open Finset
structure FrontEight : Prop where
  classif : ∀ a n d u v, Blocked a n d u v → u < v →
    d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6
  late : ∀ a n u v, Trail a n → 0 < u → u ≤ 324 →
    4028 ≤ v → v < 12500 → v.Coprime u → ¬ Spent a n v u →
    ∃ k, v ≤ k ∧ 10000*k ≤ 13456*v+21384 ∧
      (exits a n k).card ≤ 4*u+399 ∧ (debt a n v k).card ≤ 2*u+200
  front : ∀ a n d u v k, Blocked a n d u v → u ≤ 324 →
    4351 < u+v → v ≤ k → 10000*k ≤ 13456*v+21384 →
    (debt a n v k).card ≤ 2*u+200 →
    (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) →
    (d = 2 ∧ 84 ≤ u ∧ 149*v ≤ 4000*u+416000) ∨
    (d = 3 ∧ 276 ≤ u ∧ 377*v ≤ 4000*u+416000)
  slots : ∀ v, 4106 ≤ v → v ≤ 10300 →
    8*v+2000 ≤ 1000*(Pool v (edge v)).card
  late2 : ∀ {a : ℕ → ℕ} {n u v k B d z : ℕ}
    (_h : Trail a n) (_hu : 0 < u) (_uv : u < v)
    (_cp : v.Coprime u) (_fr : ¬ Spent a n v u)
    (_lo : 4106 ≤ v) (_hi : v ≤ 9400) (_vk : v ≤ k) (_kv : k+2 ≤ 2*v)
    (_mode : B = 126 ∧ d = 5 ∨ ((2 ∣ u ∨ 3 ∣ u) ∧ B = 65 ∧ d = 4))
    (_num : 35 ≤ ((Ioo v k).filter Nat.Prime).card)
    (_large : 9401 < rise d z 35),
    (debt a n v k).card < 2*u+B+z
  narrowed : ∀ {a : ℕ → ℕ} {n u v k : ℕ}
    (_bl : Blocked a n 2 u v) (_lo : 84 ≤ u) (_su : u ≤ 246)
    (_big : 4351 < u+v) (_vk : v ≤ k)
    (_kv : 100*k ≤ 109*v+99)
    (_debt0 : (debt a n v k).card ≤ 2*u+fee u),
    u ∈ misses ∧ units (2*u) (2*u)*(91*v-99) ≤ cap u
  four : ∀ a n u v, Blocked a n 2 u v → 4106 ≤ v → 4351 < u+v →
    u ∈ misses → units (2*u) (2*u)*(91*v-99) ≤ cap u → False
  high : ∀ a n u v k, 109*v+99 ≤ 100*k → k ≤ 2*v →
    Trail a n → 0 < u → u ≤ 246 → 4106 ≤ v → v ≤ 9400 →
    v.Coprime u → ¬ Spent a n v u →
    8*v+2000 ≤ 1000*(Pool v (edge v)).card →
    (exits a n k).card ≤ 2*(2*u+463)
end RatioBridge
open RatioBridge (Same Spent Trail Blocked)
namespace ResetLate
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.FlipUnited.RatioBridge (threshold)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.FlipUnited.RatioBridge (half_debt)
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.DoubleFee.RatioSieve (margin)
end RatioSieve
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
variable {a : ℕ → ℕ} {n u v : ℕ}
export _root_.FlipUnited.RatioBridge (next_exits)
theorem high_cut {k : ℕ} (low : 116*v+99 ≤ 100*k)
    (top : k ≤ 2*v) (h : Trail a n) (hu : 0 < u) (su : u ≤ 999)
    (lo : 2500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v ((116*v+99)/100)).card) :
    (exits a n k).card ≤ 2*(2*u+332) := by
  let P := Pool v ((116*v+99)/100)
  change 14*v+2000 ≤ 1000*P.card at num
  have ne : P.Nonempty := card_pos.mp (by omega)
  let p := P.max' ne
  let l := P.min' ne
  have pm : p ∈ P := max'_mem _ _
  have lm : l ∈ P := min'_mem _ _
  obtain ⟨pm,pr⟩ := mem_filter.mp pm
  obtain ⟨lm,lr⟩ := mem_filter.mp lm
  obtain ⟨vp,up⟩ := mem_Ioo.mp pm
  obtain ⟨vl,ul⟩ := mem_Ioo.mp lm
  have bound : (exits a n k).card ≤ 2*(2*u+332) := by
    by_contra! big
    let Q := (P.erase l).erase p
    have many : P.card ≤ Q.card+2 := by
      have e2 : (P.erase l).card ≤ Q.card+1 := by
        have := card_insert_le p Q
        apply le_trans _ this
        apply card_le_card
        intro x hx
        by_cases e : x = p
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩)
      have e3 := card_erase_add_one (show l ∈ P from min'_mem P ne)
      omega
    have use := threshold (P := Q) h hu (by omega) cp fr
      (by omega : v ≤ l+1) (by omega : 2*u+332 ≤ v) (by omega) (by
        intro x hx
        obtain ⟨xp,hx⟩ := mem_erase.mp hx
        obtain ⟨xl,hx⟩ := mem_erase.mp hx
        have ll : l ≤ x := min'_le P x hx
        have pp : x ≤ p := le_max' P x hx
        exact ⟨(mem_filter.mp hx).2,by omega,by omega,by omega⟩) big
    have half := half_debt h lr vl.le
    have sub : exits a n l ⊆ range l :=
      fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    have le := card_le_card sub
    rw [card_range] at le
    have gain := RatioSieve.margin hu (by omega : 1 < v)
      (by omega) (le_refl (2*u+332))
    unfold cnt at use
    have := Nat.mul_le_mul_left Q.card
      (show 43 ≤ ((Ico 1 (2*u+332)).filter v.Coprime).card -
        (2*((Ico 1 u).filter v.Coprime).card+1) by omega)
    omega
  exact bound
end RatioBridge
namespace RatioSieve
open Finset
export _root_.DoubleFee.RatioSieve (reset_margin)
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
export _root_.PoolProof.RatioBridge (edge)
theorem reset_cut {k : ℕ} (h : Trail a n)
    (hu : 0 < u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v < 12500)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v (edge v)).card)
    (many : 63 ≤ (Pool (edge v) k).card)
    (top : k ≤ 2*v) :
    (exits a n k).card ≤ 4*u+398 := by
  by_contra! big
  let P := Pool (edge v) k
  change 63 ≤ P.card at many
  have ne : P.Nonempty := card_pos.mp (by omega)
  let l := P.min' ne
  have lm : l ∈ P := min'_mem P ne
  obtain ⟨win,pr⟩ := mem_filter.mp lm
  obtain ⟨vl,lk⟩ := mem_Ioo.mp win
  unfold edge at vl
  have first := high_cut (by omega : 116*v+99 ≤ 100*l) (by omega)
    h hu (by omega) (by omega) (by omega) cp fr num
  have half := half_debt h pr (by omega : v ≤ l)
  have use := threshold (P := P.erase l) h hu (by omega) cp fr
    (by omega : v ≤ l+1) (by omega : 2*u+199 ≤ v) (by omega)
    (k := k) (by
      intro x hx
      obtain ⟨xl,hx⟩ := mem_erase.mp hx
      have ll : l ≤ x := min'_le P x hx
      obtain ⟨mem,px⟩ := mem_filter.mp hx
      have := (mem_Ioo.mp mem).2
      exact ⟨px,by omega,by omega,by omega⟩) (by omega)
  have gain := RatioSieve.reset_margin hu (by omega : 1 < v)
    (by omega) (le_refl (2*u+199))
  have size := card_erase_add_one lm
  have bound := Nat.mul_le_mul_left (P.erase l).card
    (show 16 ≤ cnt v 1 (2*u+199) - (2*cnt v 1 u+1) by unfold cnt; omega)
  omega
theorem late_point (h : Trail a n) (hu : 0 < u) (su : u ≤ 324)
    (lo : 4028 ≤ v) (hi : v < 12500)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 14*v+2000 ≤ 1000*(Pool v (edge v)).card)
    (many : 64 ≤ (Pool (edge v) (edge (edge v))).card) :
    ∃ k, v ≤ k ∧ 10000*k ≤ 13456*v+21384 ∧
      (exits a n k).card ≤ 4*u+399 ∧
      (debt a n v k).card ≤ 2*u+200 := by
  let P := Pool (edge v) (edge (edge v))
  change 64 ≤ P.card at many
  have ne := card_pos.mp (show 0 < P.card by omega)
  let p := P.max' ne
  have pm : p ∈ P := max'_mem _ _
  obtain ⟨win,pr⟩ := mem_filter.mp pm
  obtain ⟨l,r⟩ := mem_Ioo.mp win
  have sub : P.erase p ⊆ Pool (edge v) p := by
    intro i hi
    obtain ⟨ip,mem⟩ := mem_erase.mp hi
    have lt := lt_of_le_of_ne (le_max' P i mem) ip
    obtain ⟨wi,pi⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨(mem_Ioo.mp wi).1,lt⟩,pi⟩
  have := card_erase_add_one pm
  have size := card_le_card sub
  unfold edge at l r
  have bound := reset_cut h hu su lo hi cp fr num
    (by omega : 63 ≤ (Pool (edge v) p).card) (by omega)
  have step : (exits a n (p+1)).card ≤ (exits a n p).card+1 := next_exits
  have := half_debt h pr (by omega : v ≤ p)
  exact ⟨p+1,by omega,by omega,by omega,by omega⟩
end RatioBridge
end ResetLate
namespace ResetPool
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
export _root_.PoolProof.RatioBridge (double_pool)
end RatioBridge
end ResetPool
namespace ResetFront
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
export _root_.FlipUnited.RatioBridge (forward_cut)
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range)
export _root_.FlipUnited.RatioSieve (four)
export _root_.RatioSieve (three)
noncomputable def penalty (p : ℕ) : ℚ :=
  if p ∈ ({2,3,5,7} : Finset ℕ) then
    (10/11) / (1 - 1/(p : ℚ)) else 1
theorem sharp {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 4) (t : Finset ℕ) (miss : ∀ p ∈ t, p ∉ s) :
    (10/11 : ℚ)^4 ≤ density s *
      ∏ p ∈ ({2,3,5,7} : Finset ℕ) \ t, penalty p := by
  let ps : Finset ℕ := {2,3,5,7}
  have per (p : ℕ) (hp : p ∈ s) :
      (10/11 : ℚ) ≤ (1-1/(p : ℚ))*penalty p := by
    have pr := prime p hp
    by_cases ge : 11 ≤ p
    · have big : (11 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 11) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7} : Finset ℕ) at miss
      rw [penalty,if_neg miss]
      linarith
    have low : p < 11 := by omega
    interval_cases p <;> norm_num [penalty] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 10/11)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h <;> subst p <;> norm_num [penalty]
    unfold penalty
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty p ≤ ∏ p ∈ ps \ t, penalty p := by
    have eq : ∏ p ∈ s, penalty p =
        ∏ p ∈ ps \ t, (if p ∈ s then penalty p else 1) := by
      rw [← prod_filter]
      symm
      apply prod_subset (fun p hp => (mem_filter.mp hp).2)
      intro p hp no
      exact if_neg (fun h => no (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨h,fun ht => miss p ht hp⟩,hp⟩))
    rw [eq]
    apply prod_le_prod
    · intro p _
      split <;> linarith [add p]
    intro p _
    split <;> linarith [add p]
  have le := prod.trans (mul_le_mul_of_nonneg_left cost (density_range prime).1)
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 10/11)
    (by norm_num) size
  exact lo.trans le
export _root_.RatioSieve (penalty3 sharp3)
export _root_.FlipUnited.RatioSieve (scaled)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
theorem front_remain {a : ℕ → ℕ} {n d u v k : ℕ}
    (bl : Blocked a n d u v) (su : u ≤ 324)
    (big : 4351 < u+v) (vk : v ≤ k)
    (kv : 10000*k ≤ 13456*v+21384)
    (debt0 : (debt a n v k).card ≤ 2*u+200)
    (cases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) :
    (d = 2 ∧ 84 ≤ u ∧ 149*v ≤ 4000*u+416000) ∨
    (d = 3 ∧ 276 ≤ u ∧ 377*v ≤ 4000*u+416000) := by
  have pay := forward_cut bl vk (by omega)
  have hd := bl.2.1
  have hu := bl.2.2.1
  have pos := Nat.mul_pos (by omega : 0 < d) hu
  have pr : ∀ p ∈ (d*u).primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := four pos (by rcases cases with rfl|rfl|rfl|rfl <;> omega)
  have cnt4 := scaled (r := 2285) pos (by omega : 0 < k)
    (by have := Nat.mul_le_mul_right v hd; omega : k ≤ d*v) size (by
      have := sharp pr size ∅ (by simp)
      norm_num [penalty] at this
      linarith)
  unfold cnt at pay
  by_cases two : d = 2
  · subst d
    refine .inl ⟨rfl,?_,by omega⟩
    by_contra! small
    have sz := three pos (by omega)
    have cnt3 := scaled (r := 2666) pos (by omega : 0 < k)
      (by omega : k ≤ 2*v) sz (by
        have := sharp3 pr sz ∅ (by simp)
        norm_num [penalty3] at this
        linarith)
    omega
  rcases cases with rfl|rfl|rfl|rfl <;> omega
end RatioBridge
end ResetFront
namespace ShortPool
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
theorem short_step {v l h b k r m : ℕ}
    (ok : forkTest m h b k r (8*h+2000) 1000)
    (lo : l ≤ v) (hi : v ≤ h) (hm : 2*m ≤ (109*l+99)/100) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  have sub : Pool v (2*m) ⊆ Pool v ((109*v+99)/100) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have := fork_use ok (le_refl m) hi
  have := card_le_card sub
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot1 {v : ℕ} (lo : 4106 ≤ v) (hi : v ≤ 4156) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2238 4156 160 1 32 (8*4156+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot2 {v : ℕ} (lo : 4157 ≤ v) (hi : v ≤ 4230) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2266 4230 160 1 23 (8*4230+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot3 {v : ℕ} (lo : 4231 ≤ v) (hi : v ≤ 4272) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2306 4272 160 1 42 (8*4272+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot4 {v : ℕ} (lo : 4273 ≤ v) (hi : v ≤ 4348) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2329 4348 160 1 27 (8*4348+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot5 {v : ℕ} (lo : 4349 ≤ v) (hi : v ≤ 4422) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2370 4422 160 1 31 (8*4422+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot6 {v : ℕ} (lo : 4423 ≤ v) (hi : v ≤ 4506) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2411 4506 160 1 30 (8*4506+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot7 {v : ℕ} (lo : 4507 ≤ v) (hi : v ≤ 4560) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2456 4560 160 1 48 (8*4560+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot8 {v : ℕ} (lo : 4561 ≤ v) (hi : v ≤ 4638) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2486 4638 160 1 39 (8*4638+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot9 {v : ℕ} (lo : 4639 ≤ v) (hi : v ≤ 4722) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2528 4722 160 1 39 (8*4722+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot10 {v : ℕ} (lo : 4723 ≤ v) (hi : v ≤ 4798) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2574 4798 160 1 47 (8*4798+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot11 {v : ℕ} (lo : 4799 ≤ v) (hi : v ≤ 4876) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2615 4876 160 1 49 (8*4876+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot12 {v : ℕ} (lo : 4877 ≤ v) (hi : v ≤ 4956) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2658 4956 160 1 52 (8*4956+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot13 {v : ℕ} (lo : 4957 ≤ v) (hi : v ≤ 5002) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2702 5002 160 1 73 (8*5002+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot14 {v : ℕ} (lo : 5003 ≤ v) (hi : v ≤ 5080) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2727 5080 160 1 59 (8*5080+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot15 {v : ℕ} (lo : 5081 ≤ v) (hi : v ≤ 5170) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2769 5170 160 1 56 (8*5170+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot16 {v : ℕ} (lo : 5171 ≤ v) (hi : v ≤ 5232) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2818 5232 160 1 74 (8*5232+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot17 {v : ℕ} (lo : 5233 ≤ v) (hi : v ≤ 5346) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2852 5346 160 1 51 (8*5346+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot18 {v : ℕ} (lo : 5347 ≤ v) (hi : v ≤ 5442) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2914 5442 160 1 65 (8*5442+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot19 {v : ℕ} (lo : 5443 ≤ v) (hi : v ≤ 5556) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2966 5556 160 1 60 (8*5556+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot20 {v : ℕ} (lo : 5557 ≤ v) (hi : v ≤ 5650) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3029 5650 160 1 76 (8*5650+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot21 {v : ℕ} (lo : 5651 ≤ v) (hi : v ≤ 5740) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3080 5740 160 1 82 (8*5740+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot22 {v : ℕ} (lo : 5741 ≤ v) (hi : v ≤ 5826) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3129 5826 160 1 88 (8*5826+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot23 {v : ℕ} (lo : 5827 ≤ v) (hi : v ≤ 5902) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3176 5902 160 1 97 (8*5902+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot24 {v : ℕ} (lo : 5903 ≤ v) (hi : v ≤ 6028) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3217 6028 160 1 75 (8*6028+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot25 {v : ℕ} (lo : 6029 ≤ v) (hi : v ≤ 6130) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3286 6130 160 1 93 (8*6130+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot26 {v : ℕ} (lo : 6131 ≤ v) (hi : v ≤ 6220) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3341 6220 160 1 103 (8*6220+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot27 {v : ℕ} (lo : 6221 ≤ v) (hi : v ≤ 6300) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3390 6300 160 1 112 (8*6300+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot28 {v : ℕ} (lo : 6301 ≤ v) (hi : v ≤ 6372) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3434 6372 160 1 120 (8*6372+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot29 {v : ℕ} (lo : 6373 ≤ v) (hi : v ≤ 6448) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3473 6448 160 1 121 (8*6448+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot30 {v : ℕ} (lo : 6449 ≤ v) (hi : v ≤ 6570) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3515 6570 160 1 102 (8*6570+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot31 {v : ℕ} (lo : 6571 ≤ v) (hi : v ≤ 6678) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3581 6678 160 1 114 (8*6678+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot32 {v : ℕ} (lo : 6679 ≤ v) (hi : v ≤ 6778) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3640 6778 160 1 123 (8*6778+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot33 {v : ℕ} (lo : 6779 ≤ v) (hi : v ≤ 6856) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3695 6856 160 2 11 (8*6856+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot34 {v : ℕ} (lo : 6857 ≤ v) (hi : v ≤ 6906) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3737 6906 160 2 28 (8*6906+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot35 {v : ℕ} (lo : 6907 ≤ v) (hi : v ≤ 6970) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3764 6970 160 2 23 (8*6970+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot36 {v : ℕ} (lo : 6971 ≤ v) (hi : v ≤ 7056) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3799 7056 160 2 15 (8*7056+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot37 {v : ℕ} (lo : 7057 ≤ v) (hi : v ≤ 7176) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3846 7176 160 2 2 (8*7176+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot38 {v : ℕ} (lo : 7177 ≤ v) (hi : v ≤ 7252) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3911 7252 160 2 29 (8*7252+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot39 {v : ℕ} (lo : 7253 ≤ v) (hi : v ≤ 7368) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 3953 7368 160 2 13 (8*7368+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot40 {v : ℕ} (lo : 7369 ≤ v) (hi : v ≤ 7488) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4016 7488 160 2 16 (8*7488+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot41 {v : ℕ} (lo : 7489 ≤ v) (hi : v ≤ 7576) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4082 7576 160 2 38 (8*7576+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot42 {v : ℕ} (lo : 7577 ≤ v) (hi : v ≤ 7668) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4129 7668 160 2 39 (8*7668+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot43 {v : ℕ} (lo : 7669 ≤ v) (hi : v ≤ 7750) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4180 7750 160 2 49 (8*7750+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot44 {v : ℕ} (lo : 7751 ≤ v) (hi : v ≤ 7866) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4224 7866 160 2 35 (8*7866+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot45 {v : ℕ} (lo : 7867 ≤ v) (hi : v ≤ 7936) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4288 7936 160 2 64 (8*7936+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot46 {v : ℕ} (lo : 7937 ≤ v) (hi : v ≤ 8038) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4326 8038 160 2 51 (8*8038+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot47 {v : ℕ} (lo : 8039 ≤ v) (hi : v ≤ 8170) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4381 8170 160 2 40 (8*8170+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot48 {v : ℕ} (lo : 8171 ≤ v) (hi : v ≤ 8290) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4453 8290 160 2 52 (8*8290+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot49 {v : ℕ} (lo : 8291 ≤ v) (hi : v ≤ 8422) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4519 8422 160 2 52 (8*8422+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot50 {v : ℕ} (lo : 8423 ≤ v) (hi : v ≤ 8572) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4591 8572 160 2 49 (8*8572+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot51 {v : ℕ} (lo : 8573 ≤ v) (hi : v ≤ 8712) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4672 8712 160 2 60 (8*8712+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot52 {v : ℕ} (lo : 8713 ≤ v) (hi : v ≤ 8862) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4749 8862 160 2 62 (8*8862+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot53 {v : ℕ} (lo : 8863 ≤ v) (hi : v ≤ 9000) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4830 9000 160 2 74 (8*9000+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot54 {v : ℕ} (lo : 9001 ≤ v) (hi : v ≤ 9156) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4906 9156 160 2 72 (8*9156+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot55 {v : ℕ} (lo : 9157 ≤ v) (hi : v ≤ 9318) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 4991 9318 160 2 76 (8*9318+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot56 {v : ℕ} (lo : 9319 ≤ v) (hi : v ≤ 9436) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5079 9436 160 2 105 (8*9436+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot57 {v : ℕ} (lo : 9437 ≤ v) (hi : v ≤ 9550) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5143 9550 160 2 112 (8*9550+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot58 {v : ℕ} (lo : 9551 ≤ v) (hi : v ≤ 9678) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5205 9678 160 2 110 (8*9678+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot59 {v : ℕ} (lo : 9679 ≤ v) (hi : v ≤ 9790) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5275 9790 160 2 124 (8*9790+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot60 {v : ℕ} (lo : 9791 ≤ v) (hi : v ≤ 9900) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5336 9900 160 3 2 (8*9900+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot61 {v : ℕ} (lo : 9901 ≤ v) (hi : v ≤ 10036) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5396 10036 160 2 122 (8*10036+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot62 {v : ℕ} (lo : 10037 ≤ v) (hi : v ≤ 10150) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5470 10150 160 3 11 (8*10150+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot63 {v : ℕ} (lo : 10151 ≤ v) (hi : v ≤ 10250) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5532 10250 160 3 23 (8*10250+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot64 {v : ℕ} (lo : 10251 ≤ v) (hi : v ≤ 10342) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 5587 10342 160 3 32 (8*10342+2000) 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slots {v : ℕ} (lo : 4106 ≤ v) (hi : v ≤ 10300) :
    8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card := by
  by_cases h1 : v ≤ 4156
  · exact slot1 lo h1
  by_cases h2 : v ≤ 4230
  · exact slot2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 4272
  · exact slot3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 4348
  · exact slot4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 4422
  · exact slot5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 4506
  · exact slot6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 4560
  · exact slot7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 4638
  · exact slot8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 4722
  · exact slot9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 4798
  · exact slot10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 4876
  · exact slot11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 4956
  · exact slot12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 5002
  · exact slot13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 5080
  · exact slot14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 5170
  · exact slot15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 5232
  · exact slot16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 5346
  · exact slot17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 5442
  · exact slot18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 5556
  · exact slot19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 5650
  · exact slot20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 5740
  · exact slot21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 5826
  · exact slot22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 5902
  · exact slot23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 6028
  · exact slot24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 6130
  · exact slot25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 6220
  · exact slot26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 6300
  · exact slot27 (Nat.lt_of_not_ge h26) h27
  by_cases h28 : v ≤ 6372
  · exact slot28 (Nat.lt_of_not_ge h27) h28
  by_cases h29 : v ≤ 6448
  · exact slot29 (Nat.lt_of_not_ge h28) h29
  by_cases h30 : v ≤ 6570
  · exact slot30 (Nat.lt_of_not_ge h29) h30
  by_cases h31 : v ≤ 6678
  · exact slot31 (Nat.lt_of_not_ge h30) h31
  by_cases h32 : v ≤ 6778
  · exact slot32 (Nat.lt_of_not_ge h31) h32
  by_cases h33 : v ≤ 6856
  · exact slot33 (Nat.lt_of_not_ge h32) h33
  by_cases h34 : v ≤ 6906
  · exact slot34 (Nat.lt_of_not_ge h33) h34
  by_cases h35 : v ≤ 6970
  · exact slot35 (Nat.lt_of_not_ge h34) h35
  by_cases h36 : v ≤ 7056
  · exact slot36 (Nat.lt_of_not_ge h35) h36
  by_cases h37 : v ≤ 7176
  · exact slot37 (Nat.lt_of_not_ge h36) h37
  by_cases h38 : v ≤ 7252
  · exact slot38 (Nat.lt_of_not_ge h37) h38
  by_cases h39 : v ≤ 7368
  · exact slot39 (Nat.lt_of_not_ge h38) h39
  by_cases h40 : v ≤ 7488
  · exact slot40 (Nat.lt_of_not_ge h39) h40
  by_cases h41 : v ≤ 7576
  · exact slot41 (Nat.lt_of_not_ge h40) h41
  by_cases h42 : v ≤ 7668
  · exact slot42 (Nat.lt_of_not_ge h41) h42
  by_cases h43 : v ≤ 7750
  · exact slot43 (Nat.lt_of_not_ge h42) h43
  by_cases h44 : v ≤ 7866
  · exact slot44 (Nat.lt_of_not_ge h43) h44
  by_cases h45 : v ≤ 7936
  · exact slot45 (Nat.lt_of_not_ge h44) h45
  by_cases h46 : v ≤ 8038
  · exact slot46 (Nat.lt_of_not_ge h45) h46
  by_cases h47 : v ≤ 8170
  · exact slot47 (Nat.lt_of_not_ge h46) h47
  by_cases h48 : v ≤ 8290
  · exact slot48 (Nat.lt_of_not_ge h47) h48
  by_cases h49 : v ≤ 8422
  · exact slot49 (Nat.lt_of_not_ge h48) h49
  by_cases h50 : v ≤ 8572
  · exact slot50 (Nat.lt_of_not_ge h49) h50
  by_cases h51 : v ≤ 8712
  · exact slot51 (Nat.lt_of_not_ge h50) h51
  by_cases h52 : v ≤ 8862
  · exact slot52 (Nat.lt_of_not_ge h51) h52
  by_cases h53 : v ≤ 9000
  · exact slot53 (Nat.lt_of_not_ge h52) h53
  by_cases h54 : v ≤ 9156
  · exact slot54 (Nat.lt_of_not_ge h53) h54
  by_cases h55 : v ≤ 9318
  · exact slot55 (Nat.lt_of_not_ge h54) h55
  by_cases h56 : v ≤ 9436
  · exact slot56 (Nat.lt_of_not_ge h55) h56
  by_cases h57 : v ≤ 9550
  · exact slot57 (Nat.lt_of_not_ge h56) h57
  by_cases h58 : v ≤ 9678
  · exact slot58 (Nat.lt_of_not_ge h57) h58
  by_cases h59 : v ≤ 9790
  · exact slot59 (Nat.lt_of_not_ge h58) h59
  by_cases h60 : v ≤ 9900
  · exact slot60 (Nat.lt_of_not_ge h59) h60
  by_cases h61 : v ≤ 10036
  · exact slot61 (Nat.lt_of_not_ge h60) h61
  by_cases h62 : v ≤ 10150
  · exact slot62 (Nat.lt_of_not_ge h61) h62
  by_cases h63 : v ≤ 10250
  · exact slot63 (Nat.lt_of_not_ge h62) h63
  by_cases h64 : v ≤ 10342
  · exact slot64 (Nat.lt_of_not_ge h63) h64
  omega
end RatioBridge
end ShortPool
open RatioBridge (rise units fee misses cap)
namespace ReserveBound
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active)
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
export _root_.DoubleFee.RatioBridge (debt_limit)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (touches other no_repeat)
export _root_.UFinishFour.RatioBridge (degree_count)
export _root_.FlipUnited.RatioBridge (exits_small touches_of)
theorem high_prime (h : Trail a n) (pr : p.Prime)
    (pk : p ≤ k) (kp : k ≤ 2*p) (tp : 0 < T)
    (big : 2*T < (exits a n k).card) : p ∈ Active a n T := by
  have sub : exits a n k ⊆ insert p ((touches a n p).image (other a p)) := by
    intro t ht
    by_cases eq : t = p
    · exact mem_insert.mpr (.inl eq)
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp ht
    apply mem_insert_of_mem
    apply touches_of _ eq
    have cp : p.Coprime (a i) := by
      apply pr.coprime_iff_not_dvd.mpr
      intro div
      have pos := h.pos i
      have := Nat.le_of_dvd (show 0 < a i-p by
        have := Nat.le_of_dvd pos div
        omega) (Nat.dvd_sub div (dvd_refl p))
      omega
    rcases (pk.trans ge).eq_or_lt with endp | lt0
    · exact ⟨i,hi,Or.inr ⟨rfl,endp.symm⟩⟩
    obtain ⟨j,hj,edge⟩ := h.least i hi p pr.pos lt0 cp.symm
    exact ⟨j,hj.trans hi,reversed edge⟩
  have le := (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  have num := degree_count a n p (by
    intro i hi e f
    have := h.cop i hi
    rw [e,f] at this
    exact (pr.coprime_iff_not_dvd.mp this) (dvd_refl p))
  by_contra no
  let s := (range n).filter fun i => a i = p
  have up : s.image (fun i => a (i+1)) ⊆ Ico 1 T := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,eq⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨h.pos _,lt_of_not_ge fun ge =>
      no (mem_active.mpr ⟨_,mem_range.mp hi,eq,ge⟩)⟩
  have inj : Set.InjOn (fun i => a (i+1)) s := by
    intro i hi j hj eq
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    apply no_repeat (w := p) h
      (mem_filter.mpr ⟨hi,Or.inl ei⟩) (mem_filter.mpr ⟨hj,Or.inl ej⟩)
    simpa only [other,ei,ej,ite_true] using eq
  have count := card_le_card up
  rw [card_image_of_injOn inj,Nat.card_Ico] at count
  unfold s at count
  split_ifs at num <;> omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.DoubleFee.RatioBridge (half_debt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
theorem at_interval {P : Finset ℕ} (h : Trail a n)
    (le : v ≤ b) (k : ℕ)
    (hp : ∀ p ∈ P, 0 < p ∧ p < t ∧ p < v ∧ p ∉ Active a n v) :
    (∑ x ∈ (Active a n t).filter (fun x => b ≤ x ∧ x < k),
      (P.filter x.Coprime).card)
      ≤ ((debt a n v b) \ (debt a n v k)).card := by
  let xs := (Active a n t).filter (fun x => b ≤ x ∧ x < k)
  let pairs := (xs ×ˢ P).filter fun z => z.1.Coprime z.2
  have use : pairs ⊆ ((debt a n v b) \ (debt a n v k)).image
      (fun i => (a i,a (i+1))) := by
    rintro ⟨z,p⟩ hz
    obtain ⟨mem,cp⟩ := mem_filter.mp hz
    obtain ⟨mem,pp⟩ := mem_product.mp mem
    obtain ⟨pos,lt,pv,miss⟩ := hp p pp
    obtain ⟨act,lo⟩ := mem_filter.mp mem
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cop : (a i).Coprime p := eq.symm ▸ (show z.Coprime p from cp)
    obtain ⟨j,hj,edge⟩ := h.least i hi p (by omega) (lt.trans_le ge) cop
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · refine mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (hj.trans hi),
        by omega,by omega,by rw [r]; exact miss⟩,fun e => ?_⟩,
        Prod.ext (l.trans eq) r⟩
      have := (mem_filter.mp e).2.1
      omega
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : pairs.card ≤ ((debt a n v b) \ (debt a n v k)).card :=
    (card_le_card use).trans card_image_le
  simpa only [pairs,card_filter,sum_product] using bound
theorem reserve {P : Finset ℕ} (h : Trail a n)
    (hu : 0 < u) (uv : u < v) (cp : v.Coprime u)
    (fr : ¬ Spent a n v u) (vb : v ≤ b) (tv : T ≤ v) (tp : 0 < T)
    (pk : ∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p ≤ k ∧ k ≤ 2*p)
    (big : 2*T < (exits a n k).card) :
    P.card * (cnt v 1 T - (2*cnt v 1 u+1)) ≤
      ((debt a n v b) \ (debt a n v (k+1))).card := by
  let W := (Ico 1 T).filter v.Coprime
  let E := (touches a n v).image (other a v)
  let Q := W \ E
  have cap : E.card ≤ 2*cnt v 1 u+1 := by
    have num := degree_count a n v (by
      intro i hi e f
      have := h.cop i hi
      rw [e,f,Nat.coprime_self] at this
      omega)
    have := exits_small h hu cp fr
    apply card_image_le.trans
    split_ifs at num <;> omega
  have info (p : ℕ) (hp : p ∈ Q) :
      0 < p ∧ p < T ∧ p < v ∧ p ∉ Active a n v := by
    obtain ⟨hp,out⟩ := mem_sdiff.mp hp
    obtain ⟨hp,cop⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ico.mp hp
    refine ⟨lo,hi,by omega,?_⟩
    intro act
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp act
    apply out
    apply touches_of _ (by omega)
    rcases ge.eq_or_lt with e|l
    · exact ⟨i,lt,Or.inr ⟨rfl,e.symm⟩⟩
    obtain ⟨j,hj,ed⟩ := h.least i lt v (by omega) l cop.symm
    exact ⟨j,hj.trans lt,reversed ed⟩
  have sub : P ⊆ (Active a n T).filter (fun x => b ≤ x ∧ x < k+1) := by
    intro p hp
    obtain ⟨pr,lo,hi,up⟩ := pk p hp
    exact mem_filter.mpr ⟨high_prime h pr hi up tp big,lo,by omega⟩
  have bill := at_interval h vb (k+1) info
  have each (p : ℕ) (hp : p ∈ P) :
      cnt v 1 T - (2*cnt v 1 u+1) ≤ (Q.filter p.Coprime).card := by
    have eq : Q.filter p.Coprime = Q := by
      apply filter_true_of_mem
      intro y hy
      obtain ⟨pr,lo,_⟩ := pk p hp
      exact pr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (info y hy).1 (by
          have := (info y hy).2.1
          omega))
    rw [eq]
    have := card_le_card (inter_subset_right : W ∩ E ⊆ E)
    have := card_sdiff_add_card_inter W E
    change W.card - _ ≤ (W \ E).card
    omega
  have tot := sum_le_sum each
  rw [sum_const,smul_eq_mul] at tot
  exact tot.trans ((sum_le_sum_of_subset sub).trans bill)
theorem successive (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (f : ℕ → ℕ) (start : f 0 ≤ (debt a n v k).card)
    (gain : ∀ i, 3 ≤ f i → f i ≤ v →
      f (i+1) ≤ f i + (cnt v 1 (f i-2) - (2*cnt v 1 u+1)))
    (init : ∀ i, 3 ≤ f i)
    (P : Finset ℕ) (vb : v ≤ b) (bk : b ≤ k) (kv : k+2 ≤ 2*v)
    (ok : ∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p < k) :
    f P.card ≤ (debt a n v b).card := by
  have sub {i j : ℕ} (ij : i ≤ j) : debt a n v j ⊆ debt a n v i := by
    intro x hx
    obtain ⟨hx,l,r⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,ij.trans l,r⟩
  induction P using Finset.strongInductionOn generalizing b with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|ne
    · rw [card_empty]
      exact start.trans (card_le_card (sub bk))
    let p := P.min' ne
    have pm : p ∈ P := min'_mem _ _
    obtain ⟨pr,bp,pk⟩ := ok p pm
    let i := (P.erase p).card
    have low : f i ≤ (debt a n v (p+1)).card := by
      apply ih (P.erase p) (erase_ssubset pm) (by omega) (by omega)
      intro q hq
      obtain ⟨qp,mem⟩ := mem_erase.mp hq
      have le : p ≤ q := min'_le P q mem
      exact ⟨(ok q mem).1,by omega,(ok q mem).2.2⟩
    have half := half_debt h pr (vb.trans bp)
    have le := card_le_card (show exits a n p ⊆ range p from
      fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
    rw [card_range] at le
    have pos := init i
    have up := gain i pos (by omega)
    have pay := reserve (P := {p}) (k := p) (T := f i-2)
      h hu uv cp fr vb (by omega) (by omega)
      (by simp only [mem_singleton]; rintro q rfl; exact ⟨pr,bp,by omega⟩)
      (by omega)
    rw [card_singleton,one_mul,card_sdiff_of_subset (sub (by omega))] at pay
    rw [← card_erase_add_one pm]
    change f (i+1) ≤ _
    have := card_le_card (sub (show b ≤ p+1 by omega))
    omega
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density density_range)
export _root_.FlipUnited.RatioSieve (sharp five error_zero)
export _root_.RatioSieve (parity_error)
theorem boost {v p : ℕ} (hv : 1 < v) (hi : p*v ≤ 30029)
    (pr : p.Prime) (no : p ∉ v.primeFactors) :
    v.primeFactors.card ≤ 4 ∧
    2030/10000 ≤ (1-1/(p:ℚ))*density v.primeFactors := by
  have size := five (Nat.mul_pos pr.pos (by omega : 0 < v)) hi
  rw [Nat.primeFactors_mul pr.ne_zero (by omega),pr.primeFactors,
    singleton_union] at size
  have den := sharp (s := insert p v.primeFactors) (by
    intro x hx
    rcases mem_insert.mp hx with rfl|mem
    · exact pr
    exact (Nat.mem_primeFactors.mp mem).1) size
  rw [card_insert_of_notMem no] at size
  exact ⟨by omega,by rwa [show density (insert p v.primeFactors) =
    (1-1/(p:ℚ))*density v.primeFactors from prod_insert no] at den⟩
theorem growth_margin {v u T X M : ℕ} (hu : 0 < u) (hv : 1 < v)
    (hi : v ≤ 9400) (cp : v.Coprime u)
    (mode : (5*M+115 ≤ X) ∨
      ((2 ∣ u ∨ 3 ∣ u) ∧ 4*M+56 ≤ X))
    (gap : 2*u+X ≤ T) :
    M + 2*((Ico 1 u).filter v.Coprime).card ≤
      ((Ico 1 T).filter v.Coprime).card := by
  have hi' : v ≤ 30029 := by omega
  have prime : ∀ p ∈ v.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := five (by omega : 0 < v) hi'
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := sharp prime size
  have upper := (error_zero prime (u-1)).2
  have lower : 2-2^v.primeFactors.card ≤
      2*((allowed v.primeFactors 0 (T-1)).card-
        ((T-1 : ℕ) : ℚ)*density v.primeFactors) := by
    rcases (error_zero prime (T-1)).1 with h|h
    · exact h
    exact False.elim ((Nat.nonempty_primeFactors.mpr hv).ne_empty h)
  have eq (n : ℕ) : allowed v.primeFactors 0 (n-1) =
      (Ico 1 n).filter v.Coprime := by
    rw [coprime_set (by omega : 0 < v),
      show Ioc 0 (n-1) = Ico 1 n by ext; simp; omega]
  rw [eq] at lower upper
  have extra := mul_le_mul_of_nonneg_right (show
    (2:ℚ)*((u-1 : ℕ) : ℚ)+((X:ℚ)+1) ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+(X+1) ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  by_cases even : 2 ∈ v.primeFactors
  · have u1 := (parity_error prime even (u-1)).2.2
    have t1 := (parity_error prime even (T-1)).2.1
    rw [eq] at u1 t1
    rcases mode with m|⟨d,m⟩
    · have r : 5*(M:ℚ)+115 ≤ X := by exact_mod_cast m
      have z := mul_le_mul_of_nonneg_left den
        (by positivity : 0 ≤ (X:ℚ)+1)
      linarith
    have three : 3 ∣ u := d.resolve_left
      (Nat.prime_two.coprime_iff_not_dvd.mp
        (cp.of_dvd_left (Nat.mem_primeFactors.mp even).2.1))
    have no : 3 ∉ v.primeFactors := fun e =>
      Nat.prime_three.coprime_iff_not_dvd.mp
        (cp.of_dvd_left (Nat.mem_primeFactors.mp e).2.1) three
    have ⟨sz,better⟩ := boost hv (by omega) Nat.prime_three no
    have cap4 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
    have r : 4*(M:ℚ)+56 ≤ X := by exact_mod_cast m
    norm_num at better
    have z := mul_le_mul_of_nonneg_left better
      (by positivity : 0 ≤ (X:ℚ)+1)
    linarith
  have ⟨sz,better⟩ := boost hv (by omega) Nat.prime_two even
  have cap4 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
  have r : 4*(M:ℚ)+56 ≤ X := by
    exact_mod_cast (show 4*M+56 ≤ X by omega)
  norm_num at better
  have z := mul_le_mul_of_nonneg_left better
    (by positivity : 0 ≤ (X:ℚ)+1)
  linarith
end RatioSieve
namespace RatioBridge
open Finset
theorem reserve_bound {a : ℕ → ℕ} {n u v k B d z : ℕ}
    (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (lo : 4106 ≤ v) (hi : v ≤ 9400) (vk : v ≤ k) (kv : k+2 ≤ 2*v)
    (mode : B = 126 ∧ d = 5 ∨ ((2 ∣ u ∨ 3 ∣ u) ∧ B = 65 ∧ d = 4))
    (num : 35 ≤ ((Ioo v k).filter Nat.Prime).card)
    (large : 9401 < rise d z 35) :
    (debt a n v k).card < 2*u+B+z := by
  by_contra! low
  let f := fun i => 2*u+B+rise d z i
  have gain (i : ℕ) (_ : 3 ≤ f i) (_ : f i ≤ v) :
      f (i+1) ≤ f i + (cnt v 1 (f i-2) - (2*cnt v 1 u+1)) := by
    let r := rise d z i
    let M := (r+(d-1))/d + 1
    have mb : 5*M+115 ≤ B+r-2 ∨
        ((2 ∣ u ∨ 3 ∣ u) ∧ 4*M+56 ≤ B+r-2) := by
      unfold M
      rcases mode with ⟨rfl,rfl⟩|⟨dv,rfl,rfl⟩ <;> omega
    have inc := RatioSieve.growth_margin hu (by omega) hi cp mb
      (T := f i-2) (by unfold f r; omega)
    unfold f cnt
    rw [rise]
    unfold M r f at inc
    omega
  have bill := successive h hu uv cp fr f low gain
    (by intro i; unfold f; omega) le_rfl vk kv
    (P := (Ioo v k).filter Nat.Prime) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      obtain ⟨l,g⟩ := mem_Ioo.mp mem
      exact ⟨pr,l.le,g⟩)
  have mono : Monotone (rise d z) :=
    monotone_nat_of_le_succ
      (fun i => by rw [rise]; exact Nat.le_add_right _ _)
  have := mono num
  have cap := debt_limit h (le_refl v)
  have le := card_le_card (show exits a n v ⊆ range v from
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
  rw [card_range] at le
  unfold f at bill
  omega
end RatioBridge
end ReserveBound
namespace ReserveMiss
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
export _root_.FlipUnited.RatioBridge (forward_cut)
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density discrepancy)
export _root_.FlipUnited.RatioSieve (four)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
theorem units_ok (w k : ℕ) :
    units w k = ((range k).filter (w.Coprime ·)).card := by
  induction k with
  | zero => simp [units]
  | succ k ih =>
    rw [units,ih,range_add_one,filter_insert]
    by_cases co : w.Coprime k
    · rw [if_pos co,card_insert_of_notMem (by simp)]
      simp [co.gcd_eq_one]
    rw [if_neg co]
    simp [show w.gcd k ≠ 1 from co]
theorem actual_rate {w a b : ℕ} (pos : 0 < w) (sm : w ≤ 492)
    (ha : 0 < a) (ab : a ≤ b) :
    units w w*(b-a) ≤ w*(cnt w a b+15) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have bound := four pos (by omega)
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) bound
  have low : a-1 ≤ b-1 := by omega
  have le := (abs_le.mp (discrepancy prime low)).1
  rw [coprime_set pos,show Ioc (a-1) (b-1) = Ico a b by ext; simp; omega]
    at le
  have eq : (units w w : ℚ) = w*density w.primeFactors := by
    rw [units_ok]
    change (w.totient : ℚ) = _
    simpa [density,one_div] using (Nat.totient_eq_mul_prod_factors w :
      (w.totient : ℚ) = _)
  unfold cnt
  rw [show b-a = (b-1)-(a-1) by omega,← Nat.cast_le (α := ℚ)]
  push_cast [Nat.cast_sub low]
  rw [eq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finite_short : (List.range 247).all (fun u =>
    decide (u < 84 ∨ u ∈ misses ∨
      cap u < units (2*u) (2*u)*(91*(4352-u)-99))) = true := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reserve_miss {a : ℕ → ℕ} {n u v k : ℕ}
    (bl : Blocked a n 2 u v) (lo : 84 ≤ u) (su : u ≤ 246)
    (big : 4351 < u+v) (vk : v ≤ k)
    (kv : 100*k ≤ 109*v+99)
    (debt0 : (debt a n v k).card ≤ 2*u+fee u) :
    u ∈ misses ∧ units (2*u) (2*u)*(91*v-99) ≤ cap u := by
  have pay := forward_cut bl vk (by omega)
  have rate := actual_rate (by omega : 0 < 2*u) (by omega)
    (by omega : 0 < k) (by omega : k ≤ 2*v)
  have le : units (2*u) (2*u)*(91*v-99) ≤ cap u := by
    apply le_trans (Nat.mul_le_mul_left _ (show
      91*v-99 ≤ 100*(2*v-k) by omega))
    rw [mul_left_comm]
    apply le_trans (Nat.mul_le_mul_left 100 rate)
    unfold cap
    rw [mul_assoc 100]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  refine ⟨?_,le⟩
  have h := of_decide_eq_true (List.all_eq_true.mp finite_short u
    (List.mem_range.mpr (by omega)))
  have e := (Nat.mul_le_mul_left (units (2*u) (2*u))
    (show 91*(4352-u)-99 ≤ 91*v-99 by omega)).trans le
  exact (h.resolve_left (by omega)).resolve_right (not_lt.mpr e)
end RatioBridge
end ReserveMiss
namespace FourLink
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
theorem short_step {v l h b k r m : ℕ}
    (ok : forkTest m h b k r (21000) 1000)
    (lo : l ≤ v) (hi : v ≤ h) (hm : 2*m ≤ (105*l+99)/100) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  have sub : Pool v (2*m) ⊆ Pool v ((105*v+99)/100) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have := fork_use ok (le_refl m) hi
  have := card_le_card sub
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot1 {v : ℕ} (lo : 4106 ≤ v) (hi : v ≤ 4138) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2156 4138 160 0 87 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot2 {v : ℕ} (lo : 4139 ≤ v) (hi : v ≤ 4158) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2173 4158 160 0 94 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot3 {v : ℕ} (lo : 4159 ≤ v) (hi : v ≤ 4210) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2183 4210 160 0 78 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot4 {v : ℕ} (lo : 4211 ≤ v) (hi : v ≤ 4240) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2211 4240 160 0 91 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot5 {v : ℕ} (lo : 4241 ≤ v) (hi : v ≤ 4260) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2227 4260 160 0 97 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot6 {v : ℕ} (lo : 4261 ≤ v) (hi : v ≤ 4272) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2237 4272 160 0 101 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot7 {v : ℕ} (lo : 4273 ≤ v) (hi : v ≤ 4288) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2243 4288 160 0 99 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot8 {v : ℕ} (lo : 4289 ≤ v) (hi : v ≤ 4296) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2252 4296 160 0 104 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot9 {v : ℕ} (lo : 4297 ≤ v) (hi : v ≤ 4326) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2256 4326 160 0 93 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot10 {v : ℕ} (lo : 4327 ≤ v) (hi : v ≤ 4356) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2272 4356 160 0 94 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot11 {v : ℕ} (lo : 4357 ≤ v) (hi : v ≤ 4396) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2287 4396 160 0 89 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot12 {v : ℕ} (lo : 4397 ≤ v) (hi : v ≤ 4440) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2308 4440 160 0 88 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot13 {v : ℕ} (lo : 4441 ≤ v) (hi : v ≤ 4506) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2332 4506 160 0 79 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot14 {v : ℕ} (lo : 4507 ≤ v) (hi : v ≤ 4560) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2366 4560 160 0 86 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot15 {v : ℕ} (lo : 4561 ≤ v) (hi : v ≤ 4620) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2395 4620 160 0 85 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot16 {v : ℕ} (lo : 4621 ≤ v) (hi : v ≤ 4656) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2426 4656 160 0 98 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot17 {v : ℕ} (lo : 4657 ≤ v) (hi : v ≤ 4690) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2445 4690 160 0 100 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot18 {v : ℕ} (lo : 4691 ≤ v) (hi : v ≤ 4722) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2463 4722 160 0 102 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot19 {v : ℕ} (lo : 4723 ≤ v) (hi : v ≤ 4786) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2480 4786 160 0 87 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slots {v : ℕ} (lo : 4106 ≤ v) (hi : v ≤ 4755) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  by_cases h1 : v ≤ 4138
  · exact slot1 lo h1
  by_cases h2 : v ≤ 4158
  · exact slot2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 4210
  · exact slot3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 4240
  · exact slot4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 4260
  · exact slot5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 4272
  · exact slot6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 4288
  · exact slot7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 4296
  · exact slot8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 4326
  · exact slot9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 4356
  · exact slot10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 4396
  · exact slot11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 4440
  · exact slot12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 4506
  · exact slot13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 4560
  · exact slot14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 4620
  · exact slot15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 4656
  · exact slot16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 4690
  · exact slot17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 4722
  · exact slot18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 4786
  · exact slot19 (Nat.lt_of_not_ge h18) h19
  omega
end RatioBridge
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.FlipUnited.RatioBridge (fallen)
export _root_.DoubleFee.RatioBridge (debt_fallen)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
export _root_.ReserveBound.RatioBridge (successive)
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def denTest (v d c : ℕ) : Bool :=
  let s := v.primeFactors
  decide (s.card ≤ c ∧
    d * (∏ p ∈ s, p) ≤ 100 * (∏ p ∈ s, (p-1)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def grade (v : ℕ) (loose : Bool) : Bool :=
  if 2 ∣ v then
    if loose then denTest v 34 4 else denTest v 36 3
  else denTest v 60 3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem rows210 : ∀ i : Fin 614, let v := i.val+4142
    v.Coprime 210 → denTest v 70 3 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem rows240 : ∀ i : Fin 460, let v := i.val+4112
    v.Coprime 240 → denTest v 70 3 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem rows225 : ∀ i : Fin 197, let v := i.val+4127
    v.Coprime 225 → grade v true = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem rows231 : ∀ i : Fin 420, let v := i.val+4121
    v.Coprime 231 → grade v (decide (4350 ≤ v)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem den_ok {v d c : ℕ} (e : denTest v d c = true) :
    v.primeFactors.card ≤ c ∧ (d:ℚ)/100 ≤ density v.primeFactors := by
  unfold denTest at e
  obtain ⟨sz,le⟩ := of_decide_eq_true e
  refine ⟨sz,?_⟩
  have eq : (∏ p ∈ v.primeFactors, ((p-1:ℕ):ℚ)) =
      density v.primeFactors * ∏ p ∈ v.primeFactors, (p:ℚ) := by
    unfold density
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have pos := (Nat.mem_primeFactors.mp hp).1.pos
    rw [Nat.cast_sub pos,Nat.cast_one]
    have : (p:ℚ) ≠ 0 := by positivity
    field_simp
  have pos : 0 < ∏ p ∈ v.primeFactors, (p:ℚ) :=
    prod_pos fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  have q : (d:ℚ)*(∏ p ∈ v.primeFactors, (p:ℚ)) ≤
      100*(∏ p ∈ v.primeFactors, ((p-1:ℕ):ℚ)) := by
    have t := (Nat.cast_le (α := ℚ)).mpr le
    push_cast [Nat.cast_prod] at t
    exact t
  rw [eq] at q
  apply le_of_mul_le_mul_right _ pos
  linarith
export _root_.UTopNine.RatioSieve (density_range)
export _root_.FlipUnited.RatioSieve (error_zero)
export _root_.RatioSieve (parity_error)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem four_margin {v u T X M : ℕ} (hu : 0 < u) (hv : 1 < v)
    (mode : (denTest v 70 3 = true ∧ 2*M+15 ≤ X) ∨
      (grade v false = true ∧ 3*M+18 ≤ X) ∨
      (grade v true = true ∧ 3*M+34 ≤ X))
    (gap : 2*u+X ≤ T) :
    M + 2*((Ico 1 u).filter v.Coprime).card ≤
      ((Ico 1 T).filter v.Coprime).card := by
  have prime : ∀ p ∈ v.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have upper := (error_zero prime (u-1)).2
  have lower : 2-2^v.primeFactors.card ≤
      2*((allowed v.primeFactors 0 (T-1)).card-
        ((T-1 : ℕ) : ℚ)*density v.primeFactors) := by
    rcases (error_zero prime (T-1)).1 with h|h
    · exact h
    exact False.elim ((Nat.nonempty_primeFactors.mpr hv).ne_empty h)
  have eq (n : ℕ) : allowed v.primeFactors 0 (n-1) =
      (Ico 1 n).filter v.Coprime := by
    rw [coprime_set (by omega : 0 < v),
      show Ioc 0 (n-1) = Ico 1 n by ext; simp; omega]
  rw [eq] at lower upper
  have extra := mul_le_mul_of_nonneg_right (show
    (2:ℚ)*((u-1 : ℕ) : ℚ)+((X:ℚ)+1) ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+(X+1) ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  rcases mode with ⟨e,r⟩|alt
  · have ⟨sz,den⟩ := den_ok e
    have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
    have rr : 2*(M:ℚ)+15 ≤ X := by exact_mod_cast r
    have z := mul_le_mul_of_nonneg_left den
      (by positivity : 0 ≤ (X:ℚ)+1)
    linarith
  by_cases dv : 2 ∣ v
  · have even := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,by omega⟩
    have u1 := (parity_error prime even (u-1)).2.2
    have t1 := (parity_error prime even (T-1)).2.1
    rw [eq] at u1 t1
    rcases alt with ⟨e,r⟩|⟨e,r⟩
    · simp [grade,dv] at e
      have ⟨sz,den⟩ := den_ok e
      have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
      have rr : 3*(M:ℚ)+18 ≤ X := by exact_mod_cast r
      have z := mul_le_mul_of_nonneg_left den
        (by positivity : 0 ≤ (X:ℚ)+1)
      linarith
    simp [grade,dv] at e
    have ⟨sz,den⟩ := den_ok e
    have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
    have rr : 3*(M:ℚ)+34 ≤ X := by exact_mod_cast r
    have z := mul_le_mul_of_nonneg_left den
      (by positivity : 0 ≤ (X:ℚ)+1)
    linarith
  simp [grade,dv] at alt
  have e : denTest v 60 3 = true := by tauto
  have ⟨sz,den⟩ := den_ok e
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
  have rr : 3*(M:ℚ)+18 ≤ X := by
    exact_mod_cast (show 3*M+18 ≤ X by omega)
  have z := mul_le_mul_of_nonneg_left den
    (by positivity : 0 ≤ (X:ℚ)+1)
  linarith
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
theorem four_bound {a : ℕ → ℕ} {n u v k B d z : ℕ}
    (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (lo : 4106 ≤ v) (hi : v ≤ 4755) (vk : v ≤ k) (kv : k+2 ≤ 2*v)
    (mode : (denTest v 70 3 = true ∧ B = 20 ∧ d = 2) ∨
      (grade v false = true ∧ B = 25 ∧ d = 3) ∨
      (grade v true = true ∧ B = 41 ∧ d = 3))
    (num : 21 ≤ ((Ioo v k).filter Nat.Prime).card)
    (large : 4756 < rise d z 21) :
    (debt a n v k).card < 2*u+B+z := by
  by_contra! low
  let f := fun i => 2*u+B+rise d z i
  have gain (i : ℕ) (_ : 3 ≤ f i) (_ : f i ≤ v) :
      f (i+1) ≤ f i + (cnt v 1 (f i-2) - (2*cnt v 1 u+1)) := by
    let r := rise d z i
    let M := (r+(d-1))/d + 1
    have mb : (denTest v 70 3 = true ∧ 2*M+15 ≤ B+r-2) ∨
        (grade v false = true ∧ 3*M+18 ≤ B+r-2) ∨
        (grade v true = true ∧ 3*M+34 ≤ B+r-2) := by
      unfold M
      rcases mode with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
      · exact .inl ⟨e,by omega⟩
      · exact .inr (.inl ⟨e,by omega⟩)
      exact .inr (.inr ⟨e,by omega⟩)
    have inc := four_margin hu (by omega) mb
      (T := f i-2) (by unfold f r; omega)
    unfold f cnt
    rw [rise]
    unfold M r f at inc
    omega
  have bill := successive h hu uv cp fr f low gain
    (by intro i; unfold f; omega) le_rfl vk kv
    (P := (Ioo v k).filter Nat.Prime) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      obtain ⟨l,g⟩ := mem_Ioo.mp mem
      exact ⟨pr,l.le,g⟩)
  have mono : Monotone (rise d z) :=
    monotone_nat_of_le_succ
      (fun i => by rw [rise]; exact Nat.le_add_right _ _)
  have := mono num
  have cap := debt_fallen h (le_refl v)
  have less := card_le_card (show fallen a n v ⊆ exits a n v from
    filter_subset _ _)
  have le := card_le_card (show exits a n v ⊆ range v from
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
  rw [card_range] at le
  unfold f at bill
  omega
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
export _root_.ReserveMiss.RatioBridge (actual_rate)
variable {a : ℕ → ℕ} {n v b : ℕ}
export _root_.FlipUnited.RatioBridge (forward_cut)
theorem four_end {u : ℕ} (bl : Blocked a n 2 u v) (lo : 4106 ≤ v)
    (big : 4351 < u+v) (m : u ∈ misses)
    (bound : units (2*u) (2*u)*(91*v-99) ≤ cap u)
    : False := by
  simp only [misses,List.mem_cons,List.not_mem_nil,or_false] at m
  have hv' : v ≤ 4755 := by
    by_contra! l
    have h := (Nat.mul_le_mul_left (units (2*u) (2*u))
      (show 91*4756-99 ≤ 91*v-99 by omega)).trans bound
    rcases m with rfl|rfl|rfl|rfl <;> revert h <;> decide +kernel
  let k := (105*v+99)/100
  have vk : v ≤ k := by unfold k; omega
  have kv : k+2 ≤ 2*v := by unfold k; omega
  have up : 100*k ≤ 105*v+99 := by unfold k; omega
  have many : 21 ≤ ((Ioo v k).filter Nat.Prime).card := by
    unfold k
    have := slots lo hv'
    unfold Pool at this
    omega
  have h := bl.1
  have hu := bl.2.2.1
  have cp := bl.2.2.2.2.2.1.symm
  have fr : ¬ Spent a n v u := by
    rintro ⟨i,lt,g⟩
    exact bl.2.2.2.2.2.2.2.1 ⟨i,lt,reversed g⟩
  have uv : u < v := by omega
  have pay := forward_cut bl vk uv
  have rate := actual_rate (by omega : 0 < 2*u) (by omega)
    (by omega : 0 < k) (by omega : k ≤ 2*v)
  rcases m with rfl|rfl|rfl|rfl
  · have eq : units (2*210) (2*210) = 96 := by decide +kernel
    rw [eq] at rate bound
    rw [show cap 210 = 100*(2*210)*(4*210+149) by decide] at bound
    have lv : 4142 ≤ v := by omega
    have hv : v ≤ 4755 := by omega
    have e := rows210 ⟨v-4142,by omega⟩
    simp only [Nat.sub_add_cancel lv] at e
    specialize e cp
    have bill := four_bound h hu uv cp fr lo hv' vk kv
      (z := 3) (.inl ⟨e,rfl,rfl⟩) many (by decide +kernel)
    omega
  · have eq : units (2*225) (2*225) = 120 := by decide +kernel
    rw [eq] at rate bound
    rw [show cap 225 = 100*(2*225)*(4*225+149) by decide] at bound
    have lv : 4127 ≤ v := by omega
    have hv : v ≤ 4323 := by omega
    have e := rows225 ⟨v-4127,by omega⟩
    simp only [Nat.sub_add_cancel lv] at e
    specialize e cp
    have bill := four_bound h hu uv cp fr lo hv' vk kv
      (z := 25) (.inr (.inr ⟨e,rfl,rfl⟩)) many (by decide +kernel)
    omega
  · have eq : units (2*231) (2*231) = 120 := by decide +kernel
    rw [eq] at rate bound
    rw [show cap 231 = 100*(2*231)*(4*231+149) by decide] at bound
    have lv : 4121 ≤ v := by omega
    have hv : v ≤ 4540 := by omega
    have e := rows231 ⟨v-4121,by omega⟩
    simp only [Nat.sub_add_cancel lv] at e
    specialize e cp
    have bill := four_bound h hu uv cp fr lo hv' vk kv
      (B := if 4350 ≤ v then 41 else 25) (d := 3) (z := 14)
      (by
        split
        · rename_i l
          simp [l] at e
          exact .inr (.inr ⟨e,rfl,rfl⟩)
        · rename_i l
          simp [l] at e
          exact .inr (.inl ⟨e,rfl,rfl⟩))
      many (by decide +kernel)
    split at bill <;> omega
  · have eq : units (2*240) (2*240) = 128 := by decide +kernel
    rw [eq] at rate bound
    rw [show cap 240 = 100*(2*240)*(4*240+149) by decide] at bound
    have lv : 4112 ≤ v := by omega
    have hv : v ≤ 4571 := by omega
    have e := rows240 ⟨v-4112,by omega⟩
    simp only [Nat.sub_add_cancel lv] at e
    specialize e cp
    have bill := four_bound h hu uv cp fr lo hv' vk kv
      (z := 3) (.inl ⟨e,rfl,rfl⟩) many (by decide +kernel)
    omega
end RatioBridge
end FourLink
namespace ShortCut
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.UArriveSix.RatioBridge (exits)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.FlipUnited.RatioBridge (threshold)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.DoubleFee.RatioBridge (half_debt)
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density density_range)
export _root_.FlipUnited.RatioSieve (sharp five error_zero)
export _root_.RatioSieve (parity_error)
export _root_.ReserveBound.RatioSieve (boost)
theorem short_margin {v u T X M : ℕ} (hu : 0 < u) (hv : 1 < v)
    (hi : v ≤ 9400) (cp : v.Coprime u)
    (mode : (X = 463 ∧ M = 70 ∨ X = 260 ∧ M = 29) ∨
      ((2 ∣ u ∨ 3 ∣ u) ∧ (X = 270 ∧ M = 70 ∨ X = 120 ∧ M = 25)))
    (gap : 2*u+X ≤ T) :
    M + 2*((Ico 1 u).filter v.Coprime).card ≤
      ((Ico 1 T).filter v.Coprime).card := by
  have hi' : v ≤ 30029 := by omega
  have prime : ∀ p ∈ v.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := five (by omega : 0 < v) hi'
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := sharp prime size
  have upper := (error_zero prime (u-1)).2
  have lower : 2-2^v.primeFactors.card ≤
      2*((allowed v.primeFactors 0 (T-1)).card-
        ((T-1 : ℕ) : ℚ)*density v.primeFactors) := by
    rcases (error_zero prime (T-1)).1 with h|h
    · exact h
    exact False.elim ((Nat.nonempty_primeFactors.mpr hv).ne_empty h)
  have eq (n : ℕ) : allowed v.primeFactors 0 (n-1) =
      (Ico 1 n).filter v.Coprime := by
    rw [coprime_set (by omega : 0 < v),
      show Ioc 0 (n-1) = Ico 1 n by ext; simp; omega]
  rw [eq] at lower upper
  have extra := mul_le_mul_of_nonneg_right (show
    (2:ℚ)*((u-1 : ℕ) : ℚ)+((X:ℚ)+1) ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+(X+1) ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  by_cases even : 2 ∈ v.primeFactors
  · have u1 := (parity_error prime even (u-1)).2.2
    have t1 := (parity_error prime even (T-1)).2.1
    rw [eq] at u1 t1
    rcases mode with m|⟨d,m⟩
    · rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num at * <;> linarith
    have three : 3 ∣ u := d.resolve_left
      (Nat.prime_two.coprime_iff_not_dvd.mp
        (cp.of_dvd_left (Nat.mem_primeFactors.mp even).2.1))
    have no : 3 ∉ v.primeFactors := fun e =>
      Nat.prime_three.coprime_iff_not_dvd.mp
        (cp.of_dvd_left (Nat.mem_primeFactors.mp e).2.1) three
    have ⟨sz,better⟩ := boost hv (by omega) Nat.prime_three no
    have cap4 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num at * <;> linarith
  have ⟨sz,better⟩ := boost hv (by omega) Nat.prime_two even
  have cap4 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
  rcases mode with m|⟨_,m⟩ <;>
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num at * <;> linarith
end RatioSieve
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
variable {a : ℕ → ℕ} {n u v : ℕ}
theorem high_cut {k X : ℕ}
    (mode : X = 463 ∨ ((2 ∣ u ∨ 3 ∣ u) ∧ X = 270)) (low : 109*v+99 ≤ 100*k)
    (top : k ≤ 2*v) (h : Trail a n) (hu : 0 < u) (su : u ≤ 246)
    (lo : 4106 ≤ v) (hi : v ≤ 9400)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 8*v+2000 ≤ 1000*(Pool v ((109*v+99)/100)).card) :
    (exits a n k).card ≤ 2*(2*u+X) := by
  have boundX : X ≤ 463 := by omega
  let P := Pool v ((109*v+99)/100)
  change 8*v+2000 ≤ 1000*P.card at num
  have ne : P.Nonempty := card_pos.mp (by omega)
  let p := P.max' ne
  let l := P.min' ne
  have pm : p ∈ P := max'_mem _ _
  have lm : l ∈ P := min'_mem _ _
  obtain ⟨pm,pr⟩ := mem_filter.mp pm
  obtain ⟨lm,lr⟩ := mem_filter.mp lm
  obtain ⟨vp,up⟩ := mem_Ioo.mp pm
  obtain ⟨vl,ul⟩ := mem_Ioo.mp lm
  have bound : (exits a n k).card ≤ 2*(2*u+X) := by
    by_contra! big
    let Q := (P.erase l).erase p
    have many : P.card ≤ Q.card+2 := by
      have e2 : (P.erase l).card ≤ Q.card+1 := by
        have := card_insert_le p Q
        apply le_trans _ this
        apply card_le_card
        intro x hx
        by_cases e : x = p
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_erase.mpr ⟨e,hx⟩)
      have e3 := card_erase_add_one (show l ∈ P from min'_mem P ne)
      omega
    have use := threshold (P := Q) h hu (by omega) cp fr
      (by omega : v ≤ l+1) (by omega : 2*u+X ≤ v) (by omega) (by
        intro x hx
        obtain ⟨xp,hx⟩ := mem_erase.mp hx
        obtain ⟨xl,hx⟩ := mem_erase.mp hx
        have ll : l ≤ x := min'_le P x hx
        have pp : x ≤ p := le_max' P x hx
        exact ⟨(mem_filter.mp hx).2,by omega,by omega,by omega⟩) big
    have half := half_debt h lr vl.le
    have sub : exits a n l ⊆ range l :=
      fun _ hx => mem_range.mpr (mem_filter.mp hx).2
    have le := card_le_card sub
    rw [card_range] at le
    have gain := RatioSieve.short_margin hu (by omega : 1 < v) hi cp
      (M := 70) (by rcases mode with e|⟨d,e⟩ <;> tauto)
      (le_refl (2*u+X))
    unfold cnt at use
    have := Nat.mul_le_mul_left Q.card
      (show 69 ≤ ((Ico 1 (2*u+X)).filter v.Coprime).card -
        (2*((Ico 1 u).filter v.Coprime).card+1) by omega)
    omega
  exact bound
end RatioBridge
end ShortCut
namespace ForwardBand
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n : ℕ}
open RatioPeriod
variable {d x y : ℕ}
export _root_.ULastSevenFields.Forward.RatioBridge (forward_four)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n d x y : ℕ}
open RatioSieve
end RatioBridge
end ForwardBand
namespace RatioBridge
theorem frontEight : FrontEight := by
  refine ⟨fun _ _ _ _ _ => ForwardBand.RatioBridge.forward_four,?_,
    fun _ _ _ _ _ _ => ResetFront.RatioBridge.front_remain,
    fun _ => ShortPool.RatioBridge.slots,
    ReserveBound.RatioBridge.reserve_bound,
    ReserveMiss.RatioBridge.reserve_miss,
    fun _ _ _ _ => FourLink.RatioBridge.four_end,
    fun _ _ _ _ _ => ShortCut.RatioBridge.high_cut (.inl rfl)⟩
  intro a n u v h hu su lo hi cp fr
  obtain ⟨p,q⟩ := ResetPool.RatioBridge.double_pool lo hi
  exact ResetLate.RatioBridge.late_point h hu su lo hi cp fr p q
end RatioBridge
namespace RatioBridge
open Finset
structure BackSeven : Prop where
  odd : ∀ a n u v k, Blocked a n 2 v u →
    51 ≤ u → u ≤ 245 → ¬ 2 ∣ u → 4106 ≤ v → v < 12500 →
    v ≤ k → 3735+k ≤ 2*v → (exits a n k).card ≤ 4*u+926 →
    (debt a n v k).card ≤ 2*u+141+(2*v-k-3735)/40 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → False
  deep : ∀ a n d u v k, Blocked a n d v u →
    43 ≤ u → u ≤ 50 → 3 ≤ d → 4302 ≤ v → v < 12500 →
    v ≤ k → 10000*k ≤ 13456*v+21384 →
    (exits a n k).card ≤ 4*u+399 →
    (debt a n v k).card ≤ 2*u+200 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → d*v < 43^11 → False
  bigger : ∀ a n d u v k, Blocked a n d v u →
    51 ≤ u → u ≤ 199 → 3 ≤ d → 4153 ≤ v → v < 12500 →
    v ≤ k → 10000*k ≤ 13456*v+21384 →
    (exits a n k).card ≤ 4*u+399 →
    (debt a n v k).card ≤ 2*u+200 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → d*v < 51^11 → False
  slots5 : ∀ v, 4106 ≤ v → v ≤ 5004 →
    21000 ≤ 1000*((Ioo v ((105*v+99)/100)).filter Nat.Prime).card
  cut5 : ∀ a n u v, Trail a n → 0 < u → u ≤ 246 → v.Coprime u →
    ¬ Spent a n v u → 4106 ≤ v → v ≤ 5004 → ¬ 2 ∣ v → ¬ 3 ∣ v →
    21 ≤ ((Ioo v ((105*v+99)/100)).filter Nat.Prime).card →
    ∃ k, v ≤ k ∧ 100*k ≤ 105*v+99 ∧
      (exits a n k).card ≤ 4*u+572 ∧ (debt a n v k).card ≤ 2*u+28
  plus : ∀ a n u v k, Blocked a n 2 v u → 82 ≤ u → u ≤ 246 → 2 ∣ u →
    4106 ≤ v → v < 12500 → (∀ t ∈ Active a n (2*v), t < 2*v) → v ≤ k →
      (¬ 3 ∣ v ∧ v ≤ 5004 ∧ 100*k ≤ 105*v+99 ∧
        (exits a n k).card ≤ 4*u+572 ∧ (debt a n v k).card ≤ 2*u+28) ∨
      ((3 ∣ v ∨ 5005 ≤ v) ∧ (exits a n k).card ≤ 4*u+926 ∧
        ((100*k ≤ 109*v+199 ∧ (debt a n v k).card ≤ 2*u+67) ∨
          (9401 ≤ v ∧ 10000*k ≤ 13456*v+21384 ∧
            (debt a n v k).card ≤ 2*u+200))) → False
  tiny : ∀ a n u v k, Blocked a n 2 v u → 43 ≤ u → u ≤ 80 →
    4272 ≤ v → v < 12500 → v ≤ k → 3885+k ≤ 2*v →
    10000*k ≤ 13456*v+21384 → (exits a n k).card ≤ 4*u+926 →
    (debt a n v k).card ≤ 242+(2*v-k-3885)/15 →
    (∀ t ∈ Active a n (2*v), t < 2*v) → False
end RatioBridge
open RatioBridge (Same Spent Trail Blocked)
namespace OddBack
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active)
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (incoming_active)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
export _root_.FlipUnited.RatioBridge (reverse_cut)
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
def need (u : ℕ) :=
  9 ≤ (Pool u (2*u)).card ∧
    2*(4*u+926+3735+1) < (Pool u (2*u)).card*(997-2*u)
theorem qc {u l h k r t : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest l (h+1) 40 k r t 1)
    (pay : 9 ≤ t ∧ 2*(4*h+926+3735+1) < t*(997-2*h)) :
    need u := by
  have x := fork_use ok lo (by omega : u ≤ h+1)
  rw [one_mul] at x
  exact ⟨pay.1.trans x,lt_of_lt_of_le
    (lt_of_le_of_lt (by omega) pay.2) (Nat.mul_le_mul x (by omega))⟩
theorem odd_quota {u : ℕ} (lo : 51 ≤ u) (hi : u ≤ 245)
    (odd : ¬ 2 ∣ u) : need u := by
  by_cases h1 : u ≤ 51
  · exact qc (by omega : 51 ≤ u) h1
      (by decide +kernel : forkTest 51 52 40 0 25 11 1)
      (by decide)
  by_cases h2 : u ≤ 53
  · exact qc (by omega : 53 ≤ u) h2
      (by decide +kernel : forkTest 53 54 40 0 26 11 1)
      (by decide)
  by_cases h3 : u ≤ 55
  · exact qc (by omega : 55 ≤ u) h3
      (by decide +kernel : forkTest 55 56 40 0 27 12 1)
      (by decide)
  by_cases h4 : u ≤ 65
  · exact qc (by omega : 57 ≤ u) h4
      (by decide +kernel : forkTest 57 66 40 0 24 12 1)
      (by decide)
  by_cases h5 : u ≤ 71
  · exact qc (by omega : 67 ≤ u) h5
      (by decide +kernel : forkTest 67 72 40 0 31 12 1)
      (by decide)
  by_cases h6 : u ≤ 81
  · exact qc (by omega : 73 ≤ u) h6
      (by decide +kernel : forkTest 73 82 40 0 32 12 1)
      (by decide)
  by_cases h7 : u ≤ 99
  · exact qc (by omega : 83 ≤ u) h7
      (by decide +kernel : forkTest 83 100 40 0 33 13 1)
      (by decide)
  by_cases h8 : u ≤ 129
  · exact qc (by omega : 101 ≤ u) h8
      (by decide +kernel : forkTest 101 130 40 0 36 15 1)
      (by decide)
  by_cases h9 : u ≤ 165
  · exact qc (by omega : 131 ≤ u) h9
      (by decide +kernel : forkTest 131 166 40 0 48 17 1)
      (by decide)
  by_cases h10 : u ≤ 221
  · exact qc (by omega : 167 ≤ u) h10
      (by decide +kernel : forkTest 167 222 40 0 56 20 1)
      (by decide)
  by_cases h11 : u ≤ 279
  · exact qc (by omega : 223 ≤ u) h11
      (by decide +kernel : forkTest 223 280 40 0 83 27 1)
      (by decide)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
theorem odd_back (bl : Blocked a n 2 v u)
    (lo : 51 ≤ u) (hi : u ≤ 245) (odd : ¬ 2 ∣ u)
    (lv : 4106 ≤ v) (hv : v < 12500)
    (vk : v ≤ k) (len : 3735+k ≤ 2*v)
    (size : (exits a n k).card ≤ 4*u+926)
    (loss : (debt a n v k).card ≤ 2*u+141+(2*v-k-3735)/40)
    (roof : ∀ t ∈ Active a n (2*v), t < 2*v)
    (rate : ∀ {x l r : ℕ}, 0 < x → x ≤ 6150000 → ¬ 2 ∣ x →
      0 < l → l ≤ r → 3390*(r-l) ≤ 10000*(cnt x l r+127)) : False := by
  let P := Pool u (2*u)
  obtain ⟨num,pay⟩ := odd_quota lo hi odd
  change 9 ≤ P.card at num
  change _ < P.card*(997-2*u) at pay
  have few := prime_loss (s := P) (by decide : 1 < 51)
    (by omega : 0 < 2*v) (by omega : 2*v < 51^(2+1)) (by
      intro z hz
      obtain ⟨mem,pr⟩ := mem_filter.mp hz
      have := (mem_Ioo.mp mem).1
      exact ⟨by omega,pr⟩)
  have sub : P.filter (2*v).Coprime ⊆
      (Ico (u+1) (2*u)).filter (2*v).Coprime := by
    intro z hz
    obtain ⟨hz,co⟩ := mem_filter.mp hz
    obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,r⟩,co⟩
  have count : P.card ≤ cnt (2*v) (u+1) (2*u)+2 := by
    unfold cnt
    have := card_le_card sub
    have := card_filter_add_card_filter_not (s := P) (2*v).Coprime
    omega
  let w := 2*u+141+(2*v-k-3735)/40
  let r := 997-2*u+(2*v-k-3735+3)/4
  have each (t : ℕ) (ht : 0 < t) (sm : t ≤ 25000) (ot : ¬ 2 ∣ t) :
      r+w ≤ cnt (u*t) k (2*v) := by
    have q := rate (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul hi sm).trans (by decide))
      (fun dv => (Nat.prime_two.dvd_mul.mp dv).elim odd ot)
      (by omega : 0 < k) (by omega : k ≤ 2*v)
    unfold r w
    omega
  have bill := reverse_cut bl (by omega) vk (by omega : k ≤ 2*v)
    le_rfl size loss (each 1 (by decide) (by decide) (by decide)) (by
      intro t ht
      have act := (mem_filter.mp (incoming_active le_rfl ht)).1
      have cap := roof t act
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨hi,e,_⟩ := mem_filter.mp hi
      have cop := bl.1.cop i (mem_range.mp hi)
      rw [e] at cop
      exact each _ (bl.1.pos _) (by omega)
        (Nat.prime_two.coprime_iff_not_dvd.mp
          (Nat.coprime_mul_iff_right.mp cop).1.symm))
  have charge := Nat.mul_le_mul_right r count
  unfold r at charge bill
  rw [Nat.add_mul,Nat.mul_add P.card] at charge
  have extra := Nat.mul_le_mul_right ((2*v-k-3735+3)/4) num
  omega
end RatioBridge
end OddBack
namespace OddIncome
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density)
export _root_.FlipUnited.RatioSieve (scaled)
export _root_.USmallEighteen.NFixedEarly18.RatioSieve (eight)
export _root_.UNextThirteen.RatioSieve (penalty)
export _root_.RatioSieve (sharp)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
export _root_.BandsTen.RatioBridge (cnt)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem odd_income {x l r : ℕ} (hx : 0 < x) (cap : x ≤ 6150000)
    (odd : ¬ 2 ∣ x) (hl : 0 < l) (hr : l ≤ r) :
    3390*(r-l) ≤ 10000*(cnt x l r+127) := by
  have sz := eight (by omega : 0 < 2*x) (by omega)
  have no : 2 ∉ x.primeFactors :=
    fun h => odd (Nat.mem_primeFactors.mp h).2.1
  have pr : ∀ p ∈ (2*x).primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have z := sharp pr sz
  rw [Nat.primeFactors_mul (by decide) hx.ne',
    Nat.prime_two.primeFactors,singleton_union] at sz z
  rw [card_insert_of_notMem no] at sz
  rw [show density (insert 2 x.primeFactors) =
    (1-1/(2:ℚ))*density x.primeFactors from prod_insert no] at z
  apply scaled (r := 3390) hx hl hr (by omega : x.primeFactors.card ≤ 7)
  norm_num [penalty] at z
  linarith
end RatioBridge
end OddIncome
namespace TinyDeep
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
def deep_need (u : ℕ) :=
  ∃ z, 12 ≤ z ∧ 2*(4*u+400+7100) < z*(1013-2*u) ∧
    z ≤ (Pool u (2*(3*u/2))).card ∧ z+8 ≤ (Pool u (2*(5*u/2))).card
theorem deep_qc {u l h k r i j z : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest (3*l/2) (h+h%2) 40 k r z 1)
    (big : forkTest (5*l/2) (h+h%2) 40 i j (z+8) 1)
    (pay : 12 ≤ z ∧ 2*(4*h+400+7100) < z*(1013-2*h)) :
    deep_need u := by
  have x := fork_use ok (by omega : 3*l/2 ≤ 3*u/2)
    (by omega : u ≤ h+h%2)
  have y := fork_use big (by omega : 5*l/2 ≤ 5*u/2)
    (by omega : u ≤ h+h%2)
  exact ⟨z,pay.1,lt_of_lt_of_le (lt_of_le_of_lt (by omega) pay.2)
    (Nat.mul_le_mul_left z (by omega)),by omega,by omega⟩
theorem deep_quota {u : ℕ} (lo : 43 ≤ u) (hi : u ≤ 50) :
    deep_need u := by
  by_cases h : u ≤ 46
  · exact deep_qc lo h
      (by decide +kernel : forkTest 64 46 40 0 41 17 1)
      (by decide +kernel : forkTest 107 46 40 0 84 25 1)
      (by decide)
  exact deep_qc (by omega : 47 ≤ u) hi
    (by decide +kernel : forkTest 70 50 40 0 45 17 1)
    (by decide +kernel : forkTest 117 50 40 0 92 25 1)
    (by decide)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active nested)
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (incoming_active)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
export _root_.FlipUnited.RatioBridge (reverse_cut)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
theorem deep_back {d : ℕ} (rate : ∀ {x l r : ℕ}, 0 < x → x ≤ 2000000 →
      0 < l → l ≤ r → 1800*(r-l) ≤ 10000*(cnt x l r+64))
    (bl : Blocked a n d v u)
    (lo : 43 ≤ u) (hi : u ≤ 50) (hd : 3 ≤ d)
    (lv : 4302 ≤ v) (hv : v < 12500)
    (vk : v ≤ k) (kv : 10000*k ≤ 13456*v+21384)
    (size : (exits a n k).card ≤ 4*u+399)
    (loss : (debt a n v k).card ≤ 2*u+200)
    (roof : ∀ t ∈ Active a n (2*v), t < 2*v)
    (cap : d*v < 43^11) : False := by
  obtain ⟨z,num,pay,three,five⟩ := deep_quota lo hi
  have count : z ≤ cnt (d*v) (u+1) (d*u)+2 := by
    unfold cnt
    by_cases small : d ≤ 42
    · let P := Pool u (2*(3*u/2))
      have few := prime_loss (s := P) (by decide : 1 < 43)
        (by omega : 0 < v) (by omega : v < 43^(2+1)) (by
          intro q hq
          obtain ⟨mem,pr⟩ := mem_filter.mp hq
          have := (mem_Ioo.mp mem).1
          exact ⟨by omega,pr⟩)
      have sub : P.filter v.Coprime ⊆
          (Ico (u+1) (d*u)).filter (d*v).Coprime := by
        intro q hq
        obtain ⟨hq,co⟩ := mem_filter.mp hq
        obtain ⟨mem,pr⟩ := mem_filter.mp hq
        obtain ⟨l,g⟩ := mem_Ioo.mp mem
        have := Nat.mul_le_mul_right u hd
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
          Nat.coprime_mul_iff_left.mpr
            ⟨(pr.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,co⟩⟩
      have := card_le_card sub
      have := card_filter_add_card_filter_not (s := P) v.Coprime
      change z ≤ P.card at three
      omega
    let P := Pool u (2*(5*u/2))
    have few := prime_loss (s := P) (by decide : 1 < 43)
      (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < v))
      (show d*v < 43^(10+1) from cap) (by
        intro q hq
        obtain ⟨mem,pr⟩ := mem_filter.mp hq
        have := (mem_Ioo.mp mem).1
        exact ⟨by omega,pr⟩)
    have sub : P.filter (d*v).Coprime ⊆
        (Ico (u+1) (d*u)).filter (d*v).Coprime := by
      intro q hq
      obtain ⟨hq,co⟩ := mem_filter.mp hq
      obtain ⟨l,g⟩ := mem_Ioo.mp (mem_filter.mp hq).1
      have := Nat.mul_le_mul_right u (show 5 ≤ d by omega)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,co⟩
    have := card_le_card sub
    have := card_filter_add_card_filter_not (s := P) (d*v).Coprime
    change z+8 ≤ P.card at five
    omega
  have md := Nat.mul_le_mul_right v hd
  let r := 1013-2*u+(3*v-k-7100+5)/6
  have each (t : ℕ) (ht : 0 < t) (sm : t ≤ 25000) :
      r+(2*u+200) ≤ cnt (u*t) k (3*v) := by
    have q := rate (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul hi sm).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ 3*v)
    unfold r
    omega
  have bill := reverse_cut bl (by omega) vk (by omega : k ≤ 3*v)
    md size loss (each 1 (by decide) (by decide)) (by
      intro t ht
      have act := (mem_filter.mp (incoming_active le_rfl ht)).1
      have lim := roof t (nested (by omega) act)
      have := (mem_filter.mp (incoming_active le_rfl ht)).2
      exact each _ (by omega) (by omega))
  have charge := Nat.mul_le_mul_right r count
  unfold r at charge bill
  rw [Nat.add_mul,Nat.mul_add z] at charge
  have extra := Nat.mul_le_mul_right ((3*v-k-7100+5)/6) num
  omega
end RatioBridge
end TinyDeep
namespace DeepBack
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active nested)
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (incoming_active)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
export _root_.FlipUnited.RatioBridge (reverse_cut)
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
def deep_need (u : ℕ) :=
  ∃ z, 12 ≤ z ∧ 2*(4*u+400+6850) < z*(905-2*u) ∧
    z ≤ (Pool u (2*(3*u/2))).card ∧ z+8 ≤ (Pool u (2*(5*u/2))).card
theorem deep_qc {u l h k r i j z : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest (3*l/2) (h+h%2) 40 k r z 1)
    (big : forkTest (5*l/2) (h+h%2) 40 i j (z+8) 1)
    (pay : 12 ≤ z ∧ 2*(4*h+400+6850) < z*(905-2*h)) :
    deep_need u := by
  have x := fork_use ok (by omega : 3*l/2 ≤ 3*u/2)
    (by omega : u ≤ h+h%2)
  have y := fork_use big (by omega : 5*l/2 ≤ 5*u/2)
    (by omega : u ≤ h+h%2)
  exact ⟨z,pay.1,lt_of_lt_of_le (lt_of_le_of_lt (by omega) pay.2)
    (Nat.mul_le_mul_left z (by omega)),by omega,by omega⟩
theorem deep_quota {u : ℕ} (lo : 51 ≤ u) (hi : u ≤ 199) :
    deep_need u := by
  by_cases h1 : u ≤ 58
  · exact deep_qc (by omega : 51 ≤ u) h1
      (by decide +kernel : forkTest 76 58 40 0 47 20 1)
      (by decide +kernel : forkTest 127 58 40 0 98 28 1)
      (by decide)
  by_cases h2 : u ≤ 72
  · exact deep_qc (by omega : 59 ≤ u) h2
      (by decide +kernel : forkTest 88 72 40 0 52 20 1)
      (by decide +kernel : forkTest 147 72 40 0 111 28 1)
      (by decide)
  by_cases h3 : u ≤ 100
  · exact deep_qc (by omega : 73 ≤ u) h3
      (by decide +kernel : forkTest 109 100 40 0 59 22 1)
      (by decide +kernel : forkTest 182 100 40 1 4 30 1)
      (by decide)
  by_cases h4 : u ≤ 150
  · exact deep_qc (by omega : 101 ≤ u) h4
      (by decide +kernel : forkTest 151 150 40 0 76 27 1)
      (by decide +kernel : forkTest 252 150 40 1 49 35 1)
      (by decide)
  by_cases h5 : u ≤ 199
  · exact deep_qc (by omega : 151 ≤ u) h5
      (by decide +kernel : forkTest 226 200 40 0 126 41 1)
      (by decide +kernel : forkTest 377 200 40 2 21 49 1)
      (by decide)
  omega
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
export _root_.FlipUnited.BackPart.RatioBridge (rates)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
theorem deep_back {d : ℕ} (bl : Blocked a n d v u)
    (lo : 51 ≤ u) (hi : u ≤ 199) (hd : 3 ≤ d)
    (lv : 4153 ≤ v) (hv : v < 12500)
    (vk : v ≤ k) (kv : 10000*k ≤ 13456*v+21384)
    (size : (exits a n k).card ≤ 4*u+399)
    (loss : (debt a n v k).card ≤ 2*u+200)
    (roof : ∀ t ∈ Active a n (2*v), t < 2*v)
    (cap : d*v < 51^11) : False := by
  obtain ⟨z,num,pay,three,five⟩ := deep_quota lo hi
  have count : z ≤ cnt (d*v) (u+1) (d*u)+2 := by
    unfold cnt
    by_cases small : d ≤ 50
    · let P := Pool u (2*(3*u/2))
      have few := prime_loss (s := P) (by decide : 1 < 51)
        (by omega : 0 < v) (by omega : v < 51^(2+1)) (by
          intro q hq
          obtain ⟨mem,pr⟩ := mem_filter.mp hq
          have := (mem_Ioo.mp mem).1
          exact ⟨by omega,pr⟩)
      have sub : P.filter v.Coprime ⊆
          (Ico (u+1) (d*u)).filter (d*v).Coprime := by
        intro q hq
        obtain ⟨hq,co⟩ := mem_filter.mp hq
        obtain ⟨mem,pr⟩ := mem_filter.mp hq
        obtain ⟨l,g⟩ := mem_Ioo.mp mem
        have := Nat.mul_le_mul_right u hd
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
          Nat.coprime_mul_iff_left.mpr
            ⟨(pr.coprime_iff_not_dvd.mpr
              (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,co⟩⟩
      have := card_le_card sub
      have := card_filter_add_card_filter_not (s := P) v.Coprime
      change z ≤ P.card at three
      omega
    let P := Pool u (2*(5*u/2))
    have few := prime_loss (s := P) (by decide : 1 < 51)
      (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < v))
      (show d*v < 51^(10+1) from cap) (by
        intro q hq
        obtain ⟨mem,pr⟩ := mem_filter.mp hq
        have := (mem_Ioo.mp mem).1
        exact ⟨by omega,pr⟩)
    have sub : P.filter (d*v).Coprime ⊆
        (Ico (u+1) (d*u)).filter (d*v).Coprime := by
      intro q hq
      obtain ⟨hq,co⟩ := mem_filter.mp hq
      obtain ⟨l,g⟩ := mem_Ioo.mp (mem_filter.mp hq).1
      have := Nat.mul_le_mul_right u (show 5 ≤ d by omega)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,co⟩
    have := card_le_card sub
    have := card_filter_add_card_filter_not (s := P) (d*v).Coprime
    change z+8 ≤ P.card at five
    omega
  have md := Nat.mul_le_mul_right v hd
  let r := 905-2*u+(3*v-k-6850+5)/6
  have each (t : ℕ) (ht : 0 < t) (sm : t ≤ 25000) :
      r+(2*u+200) ≤ cnt (u*t) k (3*v) := by
    have q := rates.seven (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul hi sm).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ 3*v)
    unfold r
    omega
  have bill := reverse_cut bl (by omega) vk (by omega : k ≤ 3*v)
    md size loss (each 1 (by decide) (by decide)) (by
      intro t ht
      have act := (mem_filter.mp (incoming_active le_rfl ht)).1
      have lim := roof t (nested (by omega) act)
      have := (mem_filter.mp (incoming_active le_rfl ht)).2
      exact each _ (by omega) (by omega))
  have charge := Nat.mul_le_mul_right r count
  unfold r at charge bill
  rw [Nat.add_mul,Nat.mul_add z] at charge
  have extra := Nat.mul_le_mul_right ((3*v-k-6850+5)/6) num
  omega
end RatioBridge
end DeepBack
namespace Plus
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.FourLink.RatioBridge (short_step)
end RatioBridge
namespace RatioBridge
export _root_.FourLink.RatioBridge (slot1 slot2 slot3 slot4 slot5 slot6 slot7 slot8 slot9 slot10 slot11 slot12 slot13 slot14 slot15 slot16 slot17 slot18 slot19)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot20 {v : ℕ} (lo : 4787 ≤ v) (hi : v ≤ 4888) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2513 4888 160 0 69 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot21 {v : ℕ} (lo : 4889 ≤ v) (hi : v ≤ 4968) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2567 4968 160 0 83 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot22 {v : ℕ} (lo : 4969 ≤ v) (hi : v ≤ 5020) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  exact short_step (by decide +kernel :
    forkTest 2609 5020 160 0 99 21000 1000)
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slots {v : ℕ} (lo : 4106 ≤ v) (hi : v ≤ 5004) :
    21000 ≤ 1000*(Pool v ((105*v+99)/100)).card := by
  by_cases h1 : v ≤ 4138
  · exact slot1 lo h1
  by_cases h2 : v ≤ 4158
  · exact slot2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 4210
  · exact slot3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 4240
  · exact slot4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 4260
  · exact slot5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 4272
  · exact slot6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 4288
  · exact slot7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 4296
  · exact slot8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 4326
  · exact slot9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 4356
  · exact slot10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 4396
  · exact slot11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 4440
  · exact slot12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 4506
  · exact slot13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 4560
  · exact slot14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 4620
  · exact slot15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 4656
  · exact slot16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 4690
  · exact slot17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 4722
  · exact slot18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 4786
  · exact slot19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 4888
  · exact slot20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 4968
  · exact slot21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 5020
  · exact slot22 (Nat.lt_of_not_ge h21) h22
  omega
end RatioBridge
end Plus
namespace PlusCut
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
export _root_.DoubleFee.RatioBridge (debt_limit)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.DoubleFee.RatioBridge (half_debt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
export _root_.ReserveBound.RatioBridge (reserve successive)
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density)
export _root_.FourLink.RatioSieve (denTest grade den_ok)
export _root_.UTopNine.RatioSieve (density_range)
export _root_.FlipUnited.RatioSieve (error_zero)
export _root_.RatioSieve (parity_error)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem four_margin {v u T X M : ℕ} (hu : 0 < u) (hv : 1 < v)
    (mode : (denTest v 60 3 = true ∧ 2*M+18 ≤ X) ∨
      (grade v false = true ∧ 3*M+18 ≤ X) ∨
      (grade v true = true ∧ 3*M+34 ≤ X))
    (gap : 2*u+X ≤ T) :
    M + 2*((Ico 1 u).filter v.Coprime).card ≤
      ((Ico 1 T).filter v.Coprime).card := by
  have prime : ∀ p ∈ v.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have upper := (error_zero prime (u-1)).2
  have lower : 2-2^v.primeFactors.card ≤
      2*((allowed v.primeFactors 0 (T-1)).card-
        ((T-1 : ℕ) : ℚ)*density v.primeFactors) := by
    rcases (error_zero prime (T-1)).1 with h|h
    · exact h
    exact False.elim ((Nat.nonempty_primeFactors.mpr hv).ne_empty h)
  have eq (n : ℕ) : allowed v.primeFactors 0 (n-1) =
      (Ico 1 n).filter v.Coprime := by
    rw [coprime_set (by omega : 0 < v),
      show Ioc 0 (n-1) = Ico 1 n by ext; simp; omega]
  rw [eq] at lower upper
  have extra := mul_le_mul_of_nonneg_right (show
    (2:ℚ)*((u-1 : ℕ) : ℚ)+((X:ℚ)+1) ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+(X+1) ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  rcases mode with ⟨e,r⟩|alt
  · have ⟨sz,den⟩ := den_ok e
    have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
    have rr : 2*(M:ℚ)+18 ≤ X := by exact_mod_cast r
    have z := mul_le_mul_of_nonneg_left den
      (by positivity : 0 ≤ (X:ℚ)+1)
    linarith
  by_cases dv : 2 ∣ v
  · have even := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dv,by omega⟩
    have u1 := (parity_error prime even (u-1)).2.2
    have t1 := (parity_error prime even (T-1)).2.1
    rw [eq] at u1 t1
    rcases alt with ⟨e,r⟩|⟨e,r⟩
    · simp [grade,dv] at e
      have ⟨sz,den⟩ := den_ok e
      have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
      have rr : 3*(M:ℚ)+18 ≤ X := by exact_mod_cast r
      have z := mul_le_mul_of_nonneg_left den
        (by positivity : 0 ≤ (X:ℚ)+1)
      linarith
    simp [grade,dv] at e
    have ⟨sz,den⟩ := den_ok e
    have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
    have rr : 3*(M:ℚ)+34 ≤ X := by exact_mod_cast r
    have z := mul_le_mul_of_nonneg_left den
      (by positivity : 0 ≤ (X:ℚ)+1)
    linarith
  simp [grade,dv] at alt
  have e : denTest v 60 3 = true := by tauto
  have ⟨sz,den⟩ := den_ok e
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
  have rr : 3*(M:ℚ)+18 ≤ X := by
    exact_mod_cast (show 3*M+18 ≤ X by omega)
  have z := mul_le_mul_of_nonneg_left den
    (by positivity : 0 ≤ (X:ℚ)+1)
  linarith
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
export _root_.RatioBridge (rise)
theorem four_bound {a : ℕ → ℕ} {n u v k B d z : ℕ}
    (h : Trail a n) (hu : 0 < u) (uv : u < v)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (lo : 4106 ≤ v) (hi : v ≤ 5004) (vk : v ≤ k) (kv : k+2 ≤ 2*v)
    (mode : (denTest v 60 3 = true ∧ B = 23 ∧ d = 2) ∨
      (grade v false = true ∧ B = 25 ∧ d = 3) ∨
      (grade v true = true ∧ B = 41 ∧ d = 3))
    (num : 21 ≤ ((Ioo v k).filter Nat.Prime).card)
    (large : 5005 < rise d z 21) :
    (debt a n v k).card < 2*u+B+z := by
  by_contra! low
  let f := fun i => 2*u+B+rise d z i
  have gain (i : ℕ) (_ : 3 ≤ f i) (_ : f i ≤ v) :
      f (i+1) ≤ f i + (cnt v 1 (f i-2) - (2*cnt v 1 u+1)) := by
    let r := rise d z i
    let M := (r+(d-1))/d + 1
    have mb : (denTest v 60 3 = true ∧ 2*M+18 ≤ B+r-2) ∨
        (grade v false = true ∧ 3*M+18 ≤ B+r-2) ∨
        (grade v true = true ∧ 3*M+34 ≤ B+r-2) := by
      unfold M
      rcases mode with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
      · exact .inl ⟨e,by omega⟩
      · exact .inr (.inl ⟨e,by omega⟩)
      exact .inr (.inr ⟨e,by omega⟩)
    have inc := four_margin hu (by omega) mb
      (T := f i-2) (by unfold f r; omega)
    unfold f cnt
    rw [rise]
    unfold M r f at inc
    omega
  have bill := successive h hu uv cp fr f low gain
    (by intro i; unfold f; omega) le_rfl vk kv
    (P := (Ioo v k).filter Nat.Prime) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      obtain ⟨l,g⟩ := mem_Ioo.mp mem
      exact ⟨pr,l.le,g⟩)
  have mono : Monotone (rise d z) :=
    monotone_nat_of_le_succ
      (fun i => by rw [rise]; exact Nat.le_add_right _ _)
  have := mono num
  have cap := debt_limit h (le_refl v)
  have le := card_le_card (show exits a n v ⊆ range v from
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
  rw [card_range] at le
  unfold f at bill
  omega
theorem good : ∀ i : Fin 899, let v := i.val+4106
    ¬ 2 ∣ v → ¬ 3 ∣ v → denTest v 60 3 = true := by decide +kernel
theorem plus_cut {a : ℕ → ℕ} {n u v : ℕ}
    (h : Trail a n) (hu : 0 < u) (su : u ≤ 246)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (lo : 4106 ≤ v) (hi : v ≤ 5004) (odd : ¬ 2 ∣ v) (nd : ¬ 3 ∣ v)
    (num : 21 ≤ ((Ioo v ((105*v+99)/100)).filter Nat.Prime).card) :
    ∃ k, v ≤ k ∧ 100*k ≤ 105*v+99 ∧
      (exits a n k).card ≤ 4*u+572 ∧ (debt a n v k).card ≤ 2*u+28 := by
  let k := (105*v+99)/100
  let P := (Ioo v k).filter Nat.Prime
  have eq := good ⟨v-4106,by omega⟩
  simp only [Nat.sub_add_cancel lo] at eq
  specialize eq odd nd
  have vk : v ≤ k := by unfold k; omega
  have top : k+2 ≤ 2*v := by unfold k; omega
  have cost := four_bound h hu (by omega) cp fr lo hi vk top
    (d := 2) (B := 23) (z := 6) (.inl ⟨eq,rfl,rfl⟩) num (by decide +kernel)
  refine ⟨k,vk,by unfold k; omega,?_,by omega⟩
  by_contra! big
  change 21 ≤ P.card at num
  have ne := card_pos.mp (show 0 < P.card by omega)
  let p := P.min' ne
  have pm : p ∈ P := min'_mem _ _
  obtain ⟨win,pr⟩ := mem_filter.mp pm
  obtain ⟨vp,pk⟩ := mem_Ioo.mp win
  have half := half_debt h pr vp.le
  have le := card_le_card (show exits a n p ⊆ range p from
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
  rw [card_range] at le
  have pay := reserve (P := P.erase p) (k := k) (T := 2*u+286)
    h hu (by omega) cp fr (by omega : v ≤ p+1) (by omega) (by omega) (by
      intro z hz
      obtain ⟨zp,mem⟩ := mem_erase.mp hz
      have low : p ≤ z := min'_le P z mem
      obtain ⟨w,r⟩ := mem_filter.mp mem
      have := (mem_Ioo.mp w).2
      exact ⟨r,by omega,by omega,by omega⟩)
      (by rw [show 2*(2*u+286) = 4*u+572 by ring]; exact big)
  have gain := four_margin hu (by omega : 1 < v) (M := 134)
    (.inl ⟨eq,by decide⟩) (le_refl (2*u+286))
  have size := card_erase_add_one pm
  have charge := Nat.mul_le_mul (show 20 ≤ (P.erase p).card by omega)
    (show 133 ≤ cnt v 1 (2*u+286) - (2*cnt v 1 u+1) by unfold cnt; omega)
  have total := (charge.trans pay).trans (card_le_card sdiff_subset)
  have : 100*k ≤ 105*v+99 := by unfold k; omega
  omega
end RatioBridge
end PlusCut
namespace PlusRates
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density)
export _root_.FlipUnited.RatioSieve (five)
export _root_.UNextThirteen.RatioSieve (six)
theorem seven {w : ℕ} (hw : 0 < w) (small : w ≤ 6150000) :
    w.primeFactors.card ≤ 7 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13}
  have top : ∏ q ∈ p \ s, q ≤ 17^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 17^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    obtain ⟨inS,out⟩ := mem_sdiff.mp hq
    have prime := (Nat.mem_primeFactors.mp inS).1
    by_contra! lt
    interval_cases q <;> norm_num [p] at *
  have eq : (∏ q ∈ p, q)*(∏ q ∈ s \ p, q) =
      (∏ q ∈ s, q)*(∏ q ∈ p \ s, q) := by
    have dis (a b : Finset ℕ) : Disjoint a (b \ a) :=
      disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
    rw [← prod_union (dis p s),
      ← prod_union (dis s p)]
    congr 1
    ext q
    simp only [mem_union,mem_sdiff]
    tauto
  have cost : ∏ q ∈ s, q ≤ 6150000 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 30030 := by decide
  have np : p.card = 6 := by decide
  by_contra! many
  change 7 < s.card at many
  have excess : (p \ s).card+2 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 17) excess).trans bot
  rw [pow_add] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 17) (n := (p \ s).card)
  omega
export _root_.USmallEighteen.NFixedEarly18.RatioSieve (eight)
export _root_.UNextThirteen.RatioSieve (penalty)
export _root_.RatioSieve (sharp)
export _root_.FlipUnited.RatioSieve (four)
export _root_.RatioSieve (improved)
theorem omit_three {w e : ℕ} (hw : 0 < w) (nd : ¬ 3 ∣ w)
    (size : (3*w).primeFactors.card ≤ e+1) :
    w.primeFactors.card ≤ e ∧
    (16/17:ℚ)^(e+1) ≤ (1-1/3)*density w.primeFactors *
      ∏ p ∈ ({2,3,5,7,11,13} : Finset ℕ), penalty p := by
  have no : 3 ∉ w.primeFactors := fun h => nd (Nat.mem_primeFactors.mp h).2.1
  have z := sharp (s := (3*w).primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) size
  rw [Nat.primeFactors_mul (by decide) hw.ne',
    Nat.prime_three.primeFactors,singleton_union] at size z
  rw [card_insert_of_notMem no] at size
  rw [show density (insert 3 w.primeFactors) =
    (1-1/(3:ℚ))*density w.primeFactors from prod_insert no] at z
  exact ⟨by omega,z⟩
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
def cnt (x lo hi : ℕ) := ((Ico lo hi).filter x.Coprime).card
set_option maxHeartbeats 2000000 in
theorem even4 {w a b : ℕ} (hw : 0 < w) (hi : w ≤ 492)
    (even : 2 ∣ w) (ha : 0 < a) (ab : a ≤ b) :
    2140*(b-a) ≤ 10000*(cnt w a b+2^3) := by
  have sz := four hw (by omega)
  have z := sharp (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
  apply improved (r := 2140) hw ha ab even sz
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem even7 {w a b : ℕ} (hw : 0 < w) (hi : w ≤ 6150000)
    (even : 2 ∣ w) (ha : 0 < a) (ab : a ≤ b) :
    1800*(b-a) ≤ 10000*(cnt w a b+2^6) := by
  have sz := seven hw (by omega)
  have z := sharp (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) sz
  apply improved (r := 1800) hw ha ab even sz
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem free7 {w a b : ℕ} (hw : 0 < w) (hi : w ≤ 6150000)
    (even : 2 ∣ w) (nd : ¬ 3 ∣ w) (ha : 0 < a) (ab : a ≤ b) :
    2500*(b-a) ≤ 10000*(cnt w a b+2^6) := by
  have ⟨sz,z⟩ := omit_three (e := 7) hw nd
    (eight (by omega) (by omega))
  apply improved (r := 2500) hw ha ab even sz
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem free5 {w a b : ℕ} (hw : 0 < w) (hi : w ≤ 25000)
    (even : 2 ∣ w) (nd : ¬ 3 ∣ w) (ha : 0 < a) (ab : a ≤ b) :
    2877*(b-a) ≤ 10000*(cnt w a b+2^4) := by
  have ⟨sz,z⟩ := omit_three (e := 5) hw nd
    (six (by omega) (by omega))
  apply improved (r := 2877) hw ha ab even sz
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem free4 {w a b : ℕ} (hw : 0 < w) (hi : w ≤ 10008)
    (even : 2 ∣ w) (nd : ¬ 3 ∣ w) (ha : 0 < a) (ab : a ≤ b) :
    3045*(b-a) ≤ 10000*(cnt w a b+2^3) := by
  have ⟨sz,z⟩ := omit_three (e := 4) hw nd
    (five (by omega) (by omega))
  apply improved (r := 3045) hw ha ab even sz
  norm_num [penalty] at z
  linarith
end RatioBridge
end PlusRates
namespace PlusEnd
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
def okPrice (u z A B F : ℕ) : Prop :=
  12 ≤ z ∧ 8*u+B < (z+1)*(A-2*u)+F
instance (u z A B F : ℕ) : Decidable (okPrice u z A B F) := by
  unfold okPrice
  infer_instance
def charge (u p m : ℕ) :=
  okPrice u (max (m-2) (3045*(2*u-p-1)/10000-8)) 609 5252 180 ∧
  okPrice u (m-2) 801 5790 0 ∧
  okPrice u (max (m-2) (2877*(2*u-p-1)/10000-16)) 687 6654 180
theorem cheaper {u h z z' A B F : ℕ} (le : u ≤ h) (more : z ≤ z')
    (ok : okPrice h z A B F) : okPrice u z' A B F :=
  ⟨ok.1.trans more,lt_of_le_of_lt (by omega : 8*u+B ≤ 8*h+B)
    (lt_of_lt_of_le ok.2 (Nat.add_le_add_right
      (Nat.mul_le_mul (by omega) (by omega)) _))⟩
def planPrice (u : ℕ) :=
  ∃ p m, u ≤ p ∧ p ≤ 251 ∧ p.Prime ∧ m ≤ (Pool p (2*u)).card ∧
    charge u p m
theorem offer {u l h p m k r : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest l (p+1) 40 k r m 1)
    (bounds : h ≤ p ∧ p ≤ 251 ∧ p.Prime)
    (pay : okPrice h (max (m-2) (3045*(2*l-p-1)/10000-8)) 609 5252 180 ∧
      okPrice h (m-2) 801 5790 0 ∧
      okPrice h (max (m-2) (2877*(2*l-p-1)/10000-16)) 687 6654 180) :
    planPrice u := by
  have x := fork_use ok lo (by omega : p ≤ p+1)
  rw [one_mul] at x
  exact ⟨p,m,hi.trans bounds.1,bounds.2.1,bounds.2.2,x,
    cheaper hi (by omega) pay.1,cheaper hi le_rfl pay.2.1,
    cheaper hi (by omega) pay.2.2⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem price_all {u : ℕ} (lo : 82 ≤ u) (hi : u ≤ 246)
    (dv : 2 ∣ u) : planPrice u := by
  by_cases h1 : u ≤ 82
  · exact offer (p := 83) (by omega : 82 ≤ u) h1
      (by decide +kernel : forkTest 82 84 40 0 40 15 1)
      (by decide) (by decide +kernel)
  by_cases h2 : u ≤ 86
  · exact offer (p := 89) (by omega : 84 ≤ u) h2
      (by decide +kernel : forkTest 84 90 40 0 39 15 1)
      (by decide) (by decide +kernel)
  by_cases h3 : u ≤ 88
  · exact offer (p := 89) (by omega : 88 ≤ u) h3
      (by decide +kernel : forkTest 88 90 40 0 43 16 1)
      (by decide) (by decide +kernel)
  by_cases h4 : u ≤ 96
  · exact offer (p := 97) (by omega : 90 ≤ u) h4
      (by decide +kernel : forkTest 90 98 40 0 41 16 1)
      (by decide) (by decide +kernel)
  by_cases h5 : u ≤ 100
  · exact offer (p := 101) (by omega : 98 ≤ u) h5
      (by decide +kernel : forkTest 98 102 40 0 47 18 1)
      (by decide) (by decide +kernel)
  by_cases h6 : u ≤ 102
  · exact offer (p := 103) (by omega : 102 ≤ u) h6
      (by decide +kernel : forkTest 102 104 40 0 50 19 1)
      (by decide) (by decide +kernel)
  by_cases h7 : u ≤ 106
  · exact offer (p := 107) (by omega : 104 ≤ u) h7
      (by decide +kernel : forkTest 104 108 40 0 50 18 1)
      (by decide) (by decide +kernel)
  by_cases h8 : u ≤ 108
  · exact offer (p := 109) (by omega : 108 ≤ u) h8
      (by decide +kernel : forkTest 108 110 40 0 53 18 1)
      (by decide) (by decide +kernel)
  by_cases h9 : u ≤ 112
  · exact offer (p := 113) (by omega : 110 ≤ u) h9
      (by decide +kernel : forkTest 110 114 40 0 53 17 1)
      (by decide) (by decide +kernel)
  by_cases h10 : u ≤ 122
  · exact offer (p := 127) (by omega : 114 ≤ u) h10
      (by decide +kernel : forkTest 114 128 40 0 50 18 1)
      (by decide) (by decide +kernel)
  by_cases h11 : u ≤ 126
  · exact offer (p := 127) (by omega : 124 ≤ u) h11
      (by decide +kernel : forkTest 124 128 40 0 60 22 1)
      (by decide) (by decide +kernel)
  by_cases h12 : u ≤ 130
  · exact offer (p := 131) (by omega : 128 ≤ u) h12
      (by decide +kernel : forkTest 128 132 40 0 62 22 1)
      (by decide) (by decide +kernel)
  by_cases h13 : u ≤ 136
  · exact offer (p := 137) (by omega : 132 ≤ u) h13
      (by decide +kernel : forkTest 132 138 40 0 63 23 1)
      (by decide) (by decide +kernel)
  by_cases h14 : u ≤ 138
  · exact offer (p := 139) (by omega : 138 ≤ u) h14
      (by decide +kernel : forkTest 138 140 40 0 68 24 1)
      (by decide) (by decide +kernel)
  by_cases h15 : u ≤ 148
  · exact offer (p := 149) (by omega : 140 ≤ u) h15
      (by decide +kernel : forkTest 140 150 40 0 65 24 1)
      (by decide) (by decide +kernel)
  by_cases h16 : u ≤ 150
  · exact offer (p := 151) (by omega : 150 ≤ u) h16
      (by decide +kernel : forkTest 150 152 40 0 74 26 1)
      (by decide) (by decide +kernel)
  by_cases h17 : u ≤ 156
  · exact offer (p := 157) (by omega : 152 ≤ u) h17
      (by decide +kernel : forkTest 152 158 40 0 73 25 1)
      (by decide) (by decide +kernel)
  by_cases h18 : u ≤ 162
  · exact offer (p := 163) (by omega : 158 ≤ u) h18
      (by decide +kernel : forkTest 158 164 40 0 76 27 1)
      (by decide) (by decide +kernel)
  by_cases h19 : u ≤ 166
  · exact offer (p := 167) (by omega : 164 ≤ u) h19
      (by decide +kernel : forkTest 164 168 40 0 80 27 1)
      (by decide) (by decide +kernel)
  by_cases h20 : u ≤ 172
  · exact offer (p := 173) (by omega : 168 ≤ u) h20
      (by decide +kernel : forkTest 168 174 40 0 81 27 1)
      (by decide) (by decide +kernel)
  by_cases h21 : u ≤ 178
  · exact offer (p := 179) (by omega : 174 ≤ u) h21
      (by decide +kernel : forkTest 174 180 40 0 84 28 1)
      (by decide) (by decide +kernel)
  by_cases h22 : u ≤ 180
  · exact offer (p := 181) (by omega : 180 ≤ u) h22
      (by decide +kernel : forkTest 180 182 40 0 89 30 1)
      (by decide) (by decide +kernel)
  by_cases h23 : u ≤ 190
  · exact offer (p := 191) (by omega : 182 ≤ u) h23
      (by decide +kernel : forkTest 182 192 40 0 86 29 1)
      (by decide) (by decide +kernel)
  by_cases h24 : u ≤ 192
  · exact offer (p := 193) (by omega : 192 ≤ u) h24
      (by decide +kernel : forkTest 192 194 40 0 95 32 1)
      (by decide) (by decide +kernel)
  by_cases h25 : u ≤ 196
  · exact offer (p := 197) (by omega : 194 ≤ u) h25
      (by decide +kernel : forkTest 194 198 40 0 95 31 1)
      (by decide) (by decide +kernel)
  by_cases h26 : u ≤ 198
  · exact offer (p := 199) (by omega : 198 ≤ u) h26
      (by decide +kernel : forkTest 198 200 40 0 98 31 1)
      (by decide) (by decide +kernel)
  by_cases h27 : u ≤ 210
  · exact offer (p := 211) (by omega : 200 ≤ u) h27
      (by decide +kernel : forkTest 200 212 40 0 94 31 1)
      (by decide) (by decide +kernel)
  by_cases h28 : u ≤ 222
  · exact offer (p := 223) (by omega : 212 ≤ u) h28
      (by decide +kernel : forkTest 212 224 40 0 100 34 1)
      (by decide) (by decide +kernel)
  by_cases h29 : u ≤ 226
  · exact offer (p := 227) (by omega : 224 ≤ u) h29
      (by decide +kernel : forkTest 224 228 40 0 110 37 1)
      (by decide) (by decide +kernel)
  by_cases h30 : u ≤ 228
  · exact offer (p := 229) (by omega : 228 ≤ u) h30
      (by decide +kernel : forkTest 228 230 40 0 113 37 1)
      (by decide) (by decide +kernel)
  by_cases h31 : u ≤ 232
  · exact offer (p := 233) (by omega : 230 ≤ u) h31
      (by decide +kernel : forkTest 230 234 40 0 113 37 1)
      (by decide) (by decide +kernel)
  by_cases h32 : u ≤ 238
  · exact offer (p := 239) (by omega : 234 ≤ u) h32
      (by decide +kernel : forkTest 234 240 40 0 114 39 1)
      (by decide) (by decide +kernel)
  by_cases h33 : u ≤ 240
  · exact offer (p := 241) (by omega : 240 ≤ u) h33
      (by decide +kernel : forkTest 240 242 40 0 119 39 1)
      (by decide) (by decide +kernel)
  by_cases h34 : u ≤ 246
  · exact offer (p := 251) (by omega : 242 ≤ u) h34
      (by decide +kernel : forkTest 242 252 40 0 116 38 1)
      (by decide) (by decide +kernel)
  omega
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active)
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (comesFrom incoming_active)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
export _root_.FlipUnited.BackPart.RatioBridge (reverse_cut)
variable {c t y : ℕ}
variable {s : Finset ℕ} {t : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
theorem pay_end {a : ℕ → ℕ} {u v k n p A B F C w b z : ℕ}
    (bl : Blocked a n 2 v u) (uv : u < v) (vk : v ≤ k)
    (pr : p.Prime) (up : u ≤ p) (big : 43 ≤ p) (pk : p < k)
    (size : (exits a n k).card ≤ b)
    (loss : (debt a n v k).card ≤ w)
    (ok : okPrice u z A B F)
    (stock : z ≤ cnt (2*v) (p+1) (2*u))
    (len : C+k ≤ 2*v)
    (co : 2*(b+1)+C+2*v/43+1 ≤ 8*u+B+(2*v-k-C)/8)
    (one : A-2*u+(2*v-k-C+10)/11+F+w ≤ cnt (u*1) k (2*v))
    (many : ∀ t ∈ comesFrom a n (2*v) (p+1),
      A-2*u+(2*v-k-C+10)/11+w ≤ cnt (u*t) k (2*v)) : False := by
  have bill := reverse_cut bl uv vk (by omega) le_rfl pr up big pk
    size loss one many
  obtain ⟨num,cost⟩ := ok
  have charge := Nat.mul_le_mul_right
    (A-2*u+(2*v-k-C+10)/11) stock
  rw [Nat.mul_add z] at charge
  rw [Nat.add_mul,one_mul] at cost
  have extra := Nat.mul_le_mul_right ((2*v-k-C+10)/11) num
  omega
end RatioBridge
namespace RatioBridge
open Finset
structure PlusRates : Prop where
  even4 : ∀ {w a b : ℕ} (_hw : 0 < w) (_hi : w ≤ 492)
    (_even : 2 ∣ w) (_ha : 0 < a) (_ab : a ≤ b),
    2140*(b-a) ≤ 10000*(cnt w a b+2^3)
  even7 : ∀ {w a b : ℕ} (_hw : 0 < w) (_hi : w ≤ 6150000)
    (_even : 2 ∣ w) (_ha : 0 < a) (_ab : a ≤ b),
    1800*(b-a) ≤ 10000*(cnt w a b+2^6)
  free7 : ∀ {w a b : ℕ} (_hw : 0 < w) (_hi : w ≤ 6150000)
    (_even : 2 ∣ w) (_nd : ¬ 3 ∣ w) (_ha : 0 < a) (_ab : a ≤ b),
    2500*(b-a) ≤ 10000*(cnt w a b+2^6)
  free5 : ∀ {w a b : ℕ} (_hw : 0 < w) (_hi : w ≤ 25000)
    (_even : 2 ∣ w) (_nd : ¬ 3 ∣ w) (_ha : 0 < a) (_ab : a ≤ b),
    2877*(b-a) ≤ 10000*(cnt w a b+2^4)
  free4 : ∀ {w a b : ℕ} (_hw : 0 < w) (_hi : w ≤ 10008)
    (_even : 2 ∣ w) (_nd : ¬ 3 ∣ w) (_ha : 0 < a) (_ab : a ≤ b),
    3045*(b-a) ≤ 10000*(cnt w a b+2^3)
set_option maxHeartbeats 4000000 in
theorem plus_end {a : ℕ → ℕ} {n u v k : ℕ}
    (rates : PlusRates) (bl : Blocked a n 2 v u)
    (lo : 82 ≤ u) (hi : u ≤ 246) (dv : 2 ∣ u)
    (lv : 4106 ≤ v) (hv : v < 12500)
    (roof : ∀ t ∈ Active a n (2*v), t < 2*v)
    (vk : v ≤ k)
    (mode :
      (¬ 3 ∣ v ∧ v ≤ 5004 ∧ 100*k ≤ 105*v+99 ∧
        (exits a n k).card ≤ 4*u+572 ∧ (debt a n v k).card ≤ 2*u+28) ∨
      ((3 ∣ v ∨ 5005 ≤ v) ∧ (exits a n k).card ≤ 4*u+926 ∧
        ((100*k ≤ 109*v+199 ∧ (debt a n v k).card ≤ 2*u+67) ∨
          (9401 ≤ v ∧ 10000*k ≤ 13456*v+21384 ∧
            (debt a n v k).card ≤ 2*u+200)))) : False := by
  obtain ⟨p,m,up,hp,pr,stock,c1,c2,c3⟩ := price_all lo hi dv
  let P := Pool p (2*u)
  change m ≤ P.card at stock
  have few := prime_loss (s := P) (by decide : 1 < 82)
    (by omega : 0 < 2*v) (by omega : 2*v < 82^(2+1)) (by
      intro x hx
      obtain ⟨mem,px⟩ := mem_filter.mp hx
      have := (mem_Ioo.mp mem).1
      exact ⟨by omega,px⟩)
  have sub : P.filter (2*v).Coprime ⊆
      (Ico (p+1) (2*u)).filter (2*v).Coprime := by
    intro x hx
    obtain ⟨hx,co⟩ := mem_filter.mp hx
    obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,r⟩,co⟩
  have count : m-2 ≤ cnt (2*v) (p+1) (2*u) := by
    unfold cnt
    have := card_le_card sub
    have := card_filter_add_card_filter_not (s := P) (2*v).Coprime
    omega
  have pu : p+1 ≤ 2*u := by
    have := c2.1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨l,g⟩ := mem_Ioo.mp (mem_filter.mp hx).1
    omega
  have small : k ≤ 2*v := by omega
  have one := rates.even4 (by omega : 0 < u*1) (by omega)
    (by omega) (by omega : 0 < k) small
  have row (t : ℕ) (ht : t ∈ comesFrom a n (2*v) (p+1)) :
      0 < t ∧ t ≤ 25000 ∧ (2*v).Coprime t := by
    have act := (mem_filter.mp (incoming_active le_rfl ht)).1
    have lim := roof t act
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,e,_⟩ := mem_filter.mp hi
    have cop := bl.1.cop i (mem_range.mp hi)
    rw [e] at cop
    exact ⟨bl.1.pos _,by omega,cop.symm⟩
  have many (t : ℕ) (ht : t ∈ comesFrom a n (2*v) (p+1)) :=
    rates.even7 (Nat.mul_pos (by omega : 0 < u) (row t ht).1)
      ((Nat.mul_le_mul hi (row t ht).2.1).trans (by decide))
      (dvd_mul_of_dvd_left dv _) (by omega : 0 < k) small
  have free (nd : ¬ 3 ∣ v) : ¬ 3 ∣ 2*v :=
    fun h => (Nat.prime_three.dvd_mul.mp h).elim (by decide) nd
  rcases mode with ⟨nd,top,cut,sz,loss⟩|⟨split,sz,cut⟩
  · have den := rates.free4 (by omega : 0 < 2*v) (by omega)
      (by omega) (free nd) (by omega : 0 < p+1) pu
    apply pay_end (C := 3900) bl (by omega) vk pr up (by omega)
      (by omega) sz loss c1 (by omega) (by omega) (by omega) (by omega)
    intro t ht
    have := many t ht
    omega
  by_cases mul : 3 ∣ v
  · apply pay_end (C := 3735) bl (by omega) vk pr up (by omega)
      (by omega) sz (le_refl _) c2 count (by omega) (by omega)
    · have nd := Nat.prime_three.coprime_iff_not_dvd.mp
        (bl.2.2.2.2.2.1.of_dvd_left mul)
      have := rates.free7 (by omega : 0 < u*1) (by omega) (by omega)
        (by simpa using nd) (by omega : 0 < k) small
      omega
    intro t ht
    have nd := Nat.prime_three.coprime_iff_not_dvd.mp
      (bl.2.2.2.2.2.1.of_dvd_left mul)
    have nt := Nat.prime_three.coprime_iff_not_dvd.mp
      ((row t ht).2.2.of_dvd_left (dvd_mul_of_dvd_right mul _))
    have := rates.free7 (Nat.mul_pos (by omega : 0 < u) (row t ht).1)
      ((Nat.mul_le_mul hi (row t ht).2.1).trans (by decide))
      (dvd_mul_of_dvd_left dv _)
      (fun e => (Nat.prime_three.dvd_mul.mp e).elim nd nt)
      (by omega : 0 < k) small
    omega
  have den := rates.free5 (by omega : 0 < 2*v) (by omega)
    (by omega) (free mul) (by omega : 0 < p+1) pu
  apply pay_end (C := 4553) bl (by omega) vk pr up (by omega)
    (by omega) sz (le_refl _) c3 (by omega) (by omega) (by omega) (by omega)
  intro t ht
  have := many t ht
  omega
end RatioBridge
end PlusEnd
namespace TinyRates
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range)
export _root_.FlipUnited.RatioSieve (scaled)
export _root_.UNextThirteen.RatioSieve (six)
export _root_.PlusRates.RatioSieve (seven)
export _root_.UNextThirteen.RatioSieve (penalty)
export _root_.RatioSieve (sharp)
export _root_.RatioSieve (three penalty3 sharp3)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
export _root_.PlusRates.RatioBridge (cnt)
export _root_.PlusRates.RatioBridge (even7)
set_option maxHeartbeats 2000000 in
theorem odd25 {x l r : ℕ} (hx : 0 < x) (cap : x ≤ 25000)
    (odd : ¬ 2 ∣ x) (hl : 0 < l) (hr : l ≤ r) :
    3836*(r-l) ≤ 10000*(cnt x l r+31) := by
  have sz := six (by omega : 0 < 2*x) (by omega)
  have no : 2 ∉ x.primeFactors :=
    fun h => odd (Nat.mem_primeFactors.mp h).2.1
  have pr : ∀ p ∈ (2*x).primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have z := sharp pr sz
  rw [Nat.primeFactors_mul (by decide) hx.ne',
    Nat.prime_two.primeFactors,singleton_union] at sz z
  rw [card_insert_of_notMem no] at sz
  rw [show density (insert 2 x.primeFactors) =
    (1-1/(2:ℚ))*density x.primeFactors from prod_insert no] at z
  apply scaled (r := 3836) hx hl hr (by omega : x.primeFactors.card ≤ 5)
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
theorem prime80 {u t l r : ℕ} (hu : 0 < u) (su : u ≤ 80)
    (ht : t.Prime) (big : 43 ≤ t) (hl : 0 < l) (hr : l ≤ r) :
    2600*(r-l) ≤ 10000*(cnt (u*t) l r+15) := by
  have sz := three hu (by omega)
  have pr : ∀ p ∈ u.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have z := sharp3 pr sz ∅ (by simp)
  norm_num [penalty3] at z
  have eq : (u*t).primeFactors = insert t u.primeFactors := by
    rw [mul_comm,Nat.primeFactors_mul ht.ne_zero hu.ne',
      ht.primeFactors,singleton_union]
  apply scaled (r := 2600) (Nat.mul_pos hu ht.pos) hl hr
    (show (u*t).primeFactors.card ≤ 4 by
      rw [eq]
      exact (card_insert_le _ _).trans (by omega))
  rw [eq]
  by_cases mem : t ∈ u.primeFactors
  · rw [insert_eq_of_mem mem]
    linarith
  rw [show density (insert t u.primeFactors) =
    (1-1/(t:ℚ))*density u.primeFactors from prod_insert mem]
  have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 43)
    (show (43:ℚ) ≤ t by exact_mod_cast big)
  have := mul_le_mul_of_nonneg_right le (density_range pr).1
  linarith
set_option maxHeartbeats 2000000 in
theorem odd2m {x l r : ℕ} (hx : 0 < x) (cap : x ≤ 2000000)
    (odd : ¬ 2 ∣ x) (hl : 0 < l) (hr : l ≤ r) :
    3600*(r-l) ≤ 10000*(cnt x l r+63) := by
  have sz := seven (by omega : 0 < 2*x) (by omega)
  have no : 2 ∉ x.primeFactors :=
    fun h => odd (Nat.mem_primeFactors.mp h).2.1
  have pr : ∀ p ∈ (2*x).primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have z := sharp pr sz
  rw [Nat.primeFactors_mul (by decide) hx.ne',
    Nat.prime_two.primeFactors,singleton_union] at sz z
  rw [card_insert_of_notMem no] at sz
  rw [show density (insert 2 x.primeFactors) =
    (1-1/(2:ℚ))*density x.primeFactors from prod_insert no] at z
  apply scaled (r := 3600) hx hl hr (by omega : x.primeFactors.card ≤ 6)
  norm_num [penalty] at z
  linarith
set_option maxHeartbeats 2000000 in
structure Rates : Prop where
  all : ∀ {x l r : ℕ}, 0 < x → x ≤ 2000000 → 0 < l → l ≤ r →
    1800*(r-l) ≤ 10000*(cnt x l r+64)
  odd : ∀ {x l r : ℕ}, 0 < x → x ≤ 25000 → ¬ 2 ∣ x → 0 < l → l ≤ r →
    3836*(r-l) ≤ 10000*(cnt x l r+31)
  prime : ∀ {u t l r : ℕ}, 0 < u → u ≤ 80 → t.Prime → 43 ≤ t →
    0 < l → l ≤ r → 2600*(r-l) ≤ 10000*(cnt (u*t) l r+15)
set_option maxHeartbeats 2000000 in
theorem tiny_rates : Rates := by
  refine ⟨?_,@odd25,@prime80⟩
  intro x l r hx hi hl hr
  by_cases dv : 2 ∣ x
  · exact even7 hx (by omega) dv hl hr
  have := odd2m hx hi dv hl hr
  omega
end RatioBridge
end TinyRates
namespace TinySlots
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
variable {s : Finset ℕ} {t : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
def slotTiny (u : ℕ) :=
  ∃ p, u ≤ p ∧ p ≤ 83 ∧ p.Prime ∧ 8 ≤ (Pool p (2*u)).card ∧
    (51 ≤ u → 9 ≤ (Pool p (2*u)).card)
theorem tslot {l u h p r m : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : forkTest l (p+1) 40 0 r m 1)
    (pay : h ≤ p ∧ p ≤ 83 ∧ p.Prime ∧ 8 ≤ m ∧ (51 ≤ h → 9 ≤ m)) :
    slotTiny u := by
  have := fork_use ok lo (by omega : p ≤ p+1)
  exact ⟨p,by omega,pay.2.1,pay.2.2.1,by omega,
    fun high => (pay.2.2.2.2 (high.trans hi)).trans (by omega)⟩
theorem supplyTiny {u : ℕ} (lo : 43 ≤ u) (hi : u ≤ 80) :
    slotTiny u := by
  by_cases h1 : u ≤ 43
  · exact tslot (p := 43) (by omega : 43 ≤ u) h1
      (by decide +kernel : forkTest 43 44 40 0 21 8 1) (by decide)
  by_cases h2 : u ≤ 47
  · exact tslot (p := 47) (by omega : 44 ≤ u) h2
      (by decide +kernel : forkTest 44 48 40 0 20 8 1) (by decide)
  by_cases h3 : u ≤ 50
  · exact tslot (p := 53) (by omega : 48 ≤ u) h3
      (by decide +kernel : forkTest 48 54 40 0 21 8 1) (by decide)
  by_cases h4 : u ≤ 53
  · exact tslot (p := 53) (by omega : 51 ≤ u) h4
      (by decide +kernel : forkTest 51 54 40 0 24 9 1) (by decide)
  by_cases h5 : u ≤ 59
  · exact tslot (p := 59) (by omega : 54 ≤ u) h5
      (by decide +kernel : forkTest 54 60 40 0 24 9 1) (by decide)
  by_cases h6 : u ≤ 61
  · exact tslot (p := 61) (by omega : 60 ≤ u) h6
      (by decide +kernel : forkTest 60 62 40 0 29 9 1) (by decide)
  by_cases h7 : u ≤ 67
  · exact tslot (p := 67) (by omega : 62 ≤ u) h7
      (by decide +kernel : forkTest 62 68 40 0 28 9 1) (by decide)
  by_cases h8 : u ≤ 71
  · exact tslot (p := 71) (by omega : 68 ≤ u) h8
      (by decide +kernel : forkTest 68 72 40 0 32 9 1) (by decide)
  by_cases h9 : u ≤ 73
  · exact tslot (p := 73) (by omega : 72 ≤ u) h9
      (by decide +kernel : forkTest 72 74 40 0 35 9 1) (by decide)
  by_cases h10 : u ≤ 79
  · exact tslot (p := 79) (by omega : 74 ≤ u) h10
      (by decide +kernel : forkTest 74 80 40 0 34 9 1) (by decide)
  by_cases h11 : u ≤ 80
  · exact tslot (p := 83) (by omega : 80 ≤ u) h11
      (by decide +kernel : forkTest 80 84 40 0 38 9 1) (by decide)
  omega
end RatioBridge
namespace RatioBridge
export _root_.UTopNine.RatioBridge (reversed)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
export _root_.FlipUnited.RatioBridge (debt_limit)
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
export _root_.FlipUnited.BackPart.RatioBridge (local_rows)
variable {c t y : ℕ}
export _root_.FlipUnited.BackPart.RatioBridge (local_returns)
theorem lift_prime (h : Trail a n) (hb : 0 < b) (bc : b+1400 = c)
    (tc : t < c) (ht : t ∈ Active a n c)
    (pr : y.Prime) (low : 43 ≤ y) (lt : y < t) (yb : y < b)
    (eb : (exits a n b).card ≤ 104) (ec : (exits a n c).card ≤ 104)
    (many : 500 ≤ cnt t b c) : y ∈ Active a n b := by
  by_contra miss
  let xs := (Ico b c).filter t.Coprime ∩ Active a n t
  have cover : xs ⊆ (debt a n b b).image a ∪
      (Icc ((b-1)/y+1) ((c-1)/y)).image (y * ·) := by
    intro z hz
    obtain ⟨hz,act⟩ := mem_inter.mp hz
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hz).1
    by_cases dv : y ∣ z
    · obtain ⟨j,rfl⟩ := dv
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul pr.pos,mul_comm]
        omega
      rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
      omega
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cp := (pr.coprime_iff_not_dvd.mpr dv).symm
    obtain ⟨j,hj,edge⟩ := h.least i hi y pr.pos (lt.trans_le ge)
      (eq.symm ▸ cp)
    rcases edge with ⟨e,f⟩|⟨e,f⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans hi),by omega,by omega,by rwa [f]⟩,e.trans eq⟩)
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,e,by omega⟩))
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (debt_limit h le_rfl)) card_image_le))
  rw [Nat.card_Icc] at bound
  have gap : (c-1)/y < (b-1)/y+34 := by
    rw [Nat.div_lt_iff_lt_mul pr.pos,add_mul]
    have := (Nat.div_lt_iff_lt_mul pr.pos).mp
      (show (b-1)/y < (b-1)/y+1 by omega)
    rw [add_mul,one_mul] at this
    omega
  have pay := local_returns h (by omega) hb tc ht
  change cnt t b c ≤ 2*(xs.card+(exits a n c).card+1) at pay
  omega
export _root_.RatioBridge (Rates)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
structure Strip (a : ℕ → ℕ) (n u v k p : ℕ) : Prop where
  trail : Trail a n
  low : 43 ≤ u
  high : u ≤ 80
  up : u ≤ p
  pr : p.Prime
  lo : 4272 ≤ v
  hi : v < 12500
  vk : v ≤ k
  kv : 3885+k ≤ 2*v
  prop : 10000*k ≤ 13456*v+21384
  cp : u.Coprime v
  fr : ¬ Spent a n u v
  size : (exits a n k).card ≤ 4*u+926
  loss : (debt a n v k).card ≤ 242+(2*v-k-3885)/15
  roof : ∀ t ∈ Active a n (2*v), t < 2*v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem few_rows (rates : Rates) (s : Strip a n u v k p)
    (sm : p ≤ 83) (l : 2*v ≤ m+1400) (r : m ≤ 2*v) :
    (exits a n m).card ≤ 104 := by
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,_⟩ := s
  let ts := (exits a n m).filter (p < ·)
  have sub : exits a n m ⊆ range (p+1) ∪ ts := by
    intro x hx
    by_cases gt : p < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  let w := 1800*(m-k)/10000-64-(242+(2*v-k-3885)/15)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 25000) :
      w+(242+(2*v-k-3885)/15) ≤ cnt (u*t) k m := by
    have := rates.all (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul us small).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ m)
    unfold w
    omega
  have info (t : ℕ) (ht : t ∈ ts) : p < t ∧ t ∈ Active a n m :=
    ⟨(mem_filter.mp ht).2,(mem_filter.mp (mem_filter.mp ht).1).1⟩
  have pay := local_rows h (by omega) (by omega) vk (by omega : k ≤ m)
    cp fr pr up (by omega) (by omega) size loss ts info
    (many 1 (by decide) (by decide)) (by
      intro t ht
      have := (info t ht).1
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      exact many t (by omega) (by omega))
  by_contra! bad
  have := Nat.mul_le_mul_right w (show 20 ≤ ts.card by omega)
  unfold w at *
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_back (rates : Rates) (s : Strip a n u v k p)
    (sm : p ≤ 83) (bl : Blocked a n 2 v u)
    (ts : Finset ℕ) (big : 6 ≤ ts.card)
    (supply : 51 ≤ u → 7 ≤ ts.card)
    (sub : ∀ y ∈ ts, p < y ∧ y < 2*u ∧ y.Prime ∧ (2*v).Coprime y) :
    False := by
  obtain ⟨h,low,us,up,pr,lo,hi,vk,kv,prop,cp,fr,size,loss,roof⟩ := id s
  let j := 2*v-1400
  have eq : j+1400 = 2*v := by unfold j; omega
  have eb := few_rows rates s sm eq.ge (by omega)
  have ec := few_rows rates s sm (by omega) (le_refl (2*v))
  have info (y : ℕ) (hy : y ∈ ts) : p < y ∧ y ∈ Active a n j := by
    obtain ⟨gt,lt,prime,cop⟩ := sub y hy
    refine ⟨gt,?_⟩
    obtain ⟨_,_,_,_,_,_,last,_,full⟩ := bl
    rw [last] at full
    have pay := returns_bound (s := {y}) (L := y) h le_rfl last (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨le_rfl,full y prime.pos lt cop⟩)
    rw [card_singleton] at pay
    obtain ⟨t,ht⟩ := card_pos.mp
      (show 0 < (comesFrom a n (2*v) y).card by omega)
    obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl ht)
    rcases ge.eq_or_lt with e|l
    · exact e.symm ▸ nested (by omega : j ≤ 2*v) act
    have tcap := roof t act
    apply lift_prime h (by omega) eq tcap act prime (by omega) l
      (by omega) eb ec
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hi',e,_⟩ := mem_filter.mp hi
    have co := h.cop i (mem_range.mp hi')
    rw [e] at co
    have := rates.odd (h.pos i) (by omega)
      (Nat.prime_two.coprime_iff_not_dvd.mp
        (Nat.coprime_mul_iff_right.mp co).1.symm)
      (by omega : 0 < j) (by omega : j ≤ 2*v)
    omega
  let w := 2600*(j-k)/10000-15-(242+(2*v-k-3885)/15)
  have non : 0 < ts.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp non
  have many (t : ℕ) (ht : t ∈ ts) :
      w+(242+(2*v-k-3885)/15) ≤ cnt (u*t) k j := by
    obtain ⟨l,r,prime,_⟩ := sub t ht
    have := rates.prime (by omega : 0 < u) us prime (by omega)
      (by omega : 0 < k) (by omega : k ≤ j)
    unfold w
    omega
  have le : cnt (u*x) k j ≤ cnt (u*1) k j := by
    rw [mul_one]
    apply card_le_card
    intro y hy
    obtain ⟨mem,co⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem,(Nat.coprime_mul_iff_left.mp co).1⟩
  have pay := local_rows h (by omega) (by omega) vk (by omega : k ≤ j)
    cp fr pr up (by omega) (by omega) size loss ts info
    ((many x hx).trans le) many
  have := Nat.mul_le_mul_right w big
  by_cases mid : 51 ≤ u
  · have := Nat.mul_le_mul_right w (supply mid)
    unfold w at *
    omega
  unfold w at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
theorem tiny_slots {a : ℕ → ℕ} {n u v k : ℕ}
    (rates : Rates) (bl : Blocked a n 2 v u)
    (lo : 43 ≤ u) (hi : u ≤ 80) (lv : 4272 ≤ v) (hv : v < 12500)
    (vk : v ≤ k) (kv : 3885+k ≤ 2*v) (prop : 10000*k ≤ 13456*v+21384)
    (size : (exits a n k).card ≤ 4*u+926)
    (loss : (debt a n v k).card ≤ 242+(2*v-k-3885)/15)
    (roof : ∀ t ∈ Active a n (2*v), t < 2*v) : False := by
  obtain ⟨p,up,sp,pr,left,right⟩ := supplyTiny lo hi
  have rev : ¬ Spent a n u v := by
    rintro ⟨i,lt,e⟩
    exact bl.2.2.2.2.2.2.2.1 ⟨i,lt,reversed e⟩
  have row : Strip a n u v k p :=
    ⟨bl.1,lo,hi,up,pr,lv,hv,vk,kv,prop,bl.2.2.2.2.2.1.symm,rev,
      size,loss,roof⟩
  let P := Pool p (2*u)
  have few := prime_loss (s := P) (by decide : 1 < 43)
    (by omega : 0 < 2*v) (by omega : 2*v < 43^(2+1)) (by
      intro x hx
      obtain ⟨mem,px⟩ := mem_filter.mp hx
      have := (mem_Ioo.mp mem).1
      exact ⟨by omega,px⟩)
  have tot := card_filter_add_card_filter_not (s := P) (2*v).Coprime
  change 8 ≤ P.card at left
  change 51 ≤ u → 9 ≤ P.card at right
  apply small_back rates row sp bl (P.filter (2*v).Coprime) (by omega)
    (fun h => by have := right h; omega)
  intro y hy
  obtain ⟨hy,co⟩ := mem_filter.mp hy
  obtain ⟨mem,py⟩ := mem_filter.mp hy
  obtain ⟨l,r⟩ := mem_Ioo.mp mem
  exact ⟨l,r,py,co⟩
end RatioBridge
end TinySlots
namespace RatioBridge
theorem backSeven : BackSeven := by
  have rt := TinyRates.RatioBridge.tiny_rates
  have tt : TinySlots.RatioBridge.Rates := ⟨rt.all,rt.odd,rt.prime⟩
  have pp : PlusEnd.RatioBridge.PlusRates :=
    ⟨PlusRates.RatioBridge.even4,PlusRates.RatioBridge.even7,
      PlusRates.RatioBridge.free7,PlusRates.RatioBridge.free5,
      PlusRates.RatioBridge.free4⟩
  refine ⟨?_,fun _ _ _ _ _ _ => TinyDeep.RatioBridge.deep_back rt.all,
    fun _ _ _ _ _ _ => DeepBack.RatioBridge.deep_back,
    fun _ => Plus.RatioBridge.slots,fun _ _ _ _ => PlusCut.RatioBridge.plus_cut,
    fun _ _ _ _ _ => PlusEnd.RatioBridge.plus_end pp,
    fun _ _ _ _ _ => TinySlots.RatioBridge.tiny_slots tt⟩
  intro a n u v k bl lo hi odd lv hv vk len size loss roof
  exact OddBack.RatioBridge.odd_back bl lo hi odd lv hv vk len size loss roof
    OddIncome.RatioBridge.odd_income
end RatioBridge
namespace RatioBridge
theorem smallerLink : Smaller := by
  obtain ⟨cl,la,fr,sl,la2,na,fo,hi⟩ := frontEight
  obtain ⟨od,de,bi,s5,c5,pl,ti⟩ := backSeven
  obtain ⟨tr,tw,ro,ht⟩ := otherFour
  exact ⟨tr,tw,cl,la,fr,sl,la2,na,fo,ro,hi,od,ht,de,bi,s5,c5,pl,ti⟩
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioState
end RatioState
namespace RatioState
variable {s x y z : ℕ}
end RatioState
namespace RatioState
end RatioState
namespace RatioState
open RatioBridge
variable {a b : ℕ → ℕ} {m s x y r : ℕ}
end RatioState
namespace RatioState
open RatioBridge
end RatioState
namespace RatioState
open RatioBridge
end RatioState
namespace RatioState
open RatioBridge
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
end RatioState
namespace RatioState
open RatioBridge
end RatioState
namespace RatioBridge
end RatioBridge

namespace RatioBridge
set_option maxRecDepth 4096 in
theorem middle_part (mid : Middle) (rest : Remaining) {a : ℕ → ℕ} {n d u v : ℕ} (hu : 0 < u) (uv : u < v)
    (low : v < 12500) (big : 4351 < u+v) (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  by_cases s : 1000 ≤ u
  · exact mid.sweep a n d u v s (by omega) (by omega) low.le uv bl
  by_cases t : 701 ≤ u
  · exact mid.upper a n d u v t (by omega) (by omega) low.le uv bl
  by_cases c : 400 ≤ u
  · exact mid.composite a n d u v c (by omega) (by omega) low.le uv bl
  by_cases i : 325 ≤ u
  · exact mid.image a n d u v i (by omega) (by omega) low.le uv bl
  exact rest a n d u v hu (by omega) (by omega) low big bl
end RatioBridge

theorem OMA.solution : OMA.R_oeis_a067992_R6.H4 := by
  intro b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast lo big
  have bl : RatioBridge.Blocked b n d x y := ⟨⟨t0, tp, tc, tf, tl⟩, hd, hx, hy, hne, hc, he, hfree, hleast⟩
  rw [max_lt_iff] at lo
  have rest := RatioBridge.strip_done RatioBridge.smallerLink (RatioBridge.strip_clear RatioBridge.smallerLink
    RatioBridge.oddsLink RatioBridge.pricesLink RatioBridge.fourLink RatioBridge.tinyLink)
  rcases lt_or_gt_of_ne hne with h | h
  · exact RatioBridge.middle_part RatioBridge.middleLink rest hx h (by omega) (by omega) (.inl bl)
  · exact RatioBridge.middle_part RatioBridge.middleLink rest hy h (by omega) (by omega) (.inr bl)
