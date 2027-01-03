import OMAReductions.R_oeis_a067992_R6
import Mathlib

/-!
Step H3 of `oeis-a067992.R6`.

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
def interval (n : ℕ) : Finset ℕ :=
  (Ioc n (2*n)).filter Nat.Prime
theorem factor_bound {n : ℕ} (hn : 2 < n) :
    centralBinom n ≤ (2*n)^(sqrt (2*n)+(interval n).card) *
      4^(2*n/3) := by
  let f := fun p => p^((centralBinom n).factorization p)
  let small := (range (2*n/3+1)).filter Nat.Prime
  let high := interval n
  have sub : small ∪ high ⊆ range (2*n+1) := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · have := mem_range.mp (mem_filter.mp h).1
      exact mem_range.mpr (by omega)
    have := (mem_Ioc.mp (mem_filter.mp h).1).2
    exact mem_range.mpr (by omega)
  have exact_prod : centralBinom n = ∏ p ∈ small ∪ high, f p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply prod_subset sub
    intro p hp miss
    have le := mem_range.mp hp
    unfold f
    by_cases pr : p.Prime
    · have gt : 2*n < 3*p := by
        by_contra! e
        exact miss (mem_union_left _
          (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩))
      have lo : p ≤ n := by
        by_contra! e
        exact miss (mem_union_right _
          (mem_filter.mpr ⟨mem_Ioc.mpr ⟨e,by omega⟩,pr⟩))
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn lo gt,
        pow_zero]
    rw [factorization_eq_zero_of_not_prime _ pr,pow_zero]
  have dis : Disjoint small high := by
    apply disjoint_left.mpr
    intro p hp hq
    have := mem_range.mp (mem_filter.mp hp).1
    have lo := (mem_Ioc.mp (mem_filter.mp hq).1).1
    omega
  have ub (p : ℕ) : f p ≤ 2*n :=
    pow_factorization_choose_le (by omega : 0 < 2*n)
  have bound (s : Finset ℕ) : ∏ p ∈ s, f p ≤ (2*n)^s.card := by
    rw [← prod_const]
    exact prod_le_prod' (fun p _ => ub p)
  have sm : (small.filter (· ≤ sqrt (2*n))).card ≤ sqrt (2*n) := by
    have sub' : small.filter (· ≤ sqrt (2*n)) ⊆ Icc 1 (sqrt (2*n)) := by
      intro p hp
      obtain ⟨hp,le⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_lt.le,le⟩
    simpa using card_le_card sub'
  have mid : (∏ p ∈ small with ¬ p ≤ sqrt (2*n), f p) ≤ 4^(2*n/3) := by
    apply le_trans _ (primorial_le_four_pow (2*n/3))
    calc
      _ ≤ ∏ p ∈ small with ¬ p ≤ sqrt (2*n), p := by
        apply prod_le_prod'
        intro p hp
        obtain ⟨hp,gt⟩ := mem_filter.mp hp
        have e : (centralBinom n).factorization p ≤ 1 :=
          factorization_choose_le_one (sqrt_lt'.mp (lt_of_not_ge gt))
        exact (Nat.pow_le_pow_right (mem_filter.mp hp).2.pos e).trans
          (pow_one p).le
      _ ≤ _ := prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun _ hp _ => (mem_filter.mp hp).2.one_lt.le)
  rw [exact_prod,prod_union dis,← prod_filter_mul_prod_filter_not small
    (· ≤ sqrt (2*n)),pow_add,mul_right_comm _ ((2*n)^_) (4^_)]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    ((bound _).trans (Nat.pow_le_pow_right (by omega) sm)) mid) (bound high)
theorem open_interval {n : ℕ} (hn : 1 < n) (z : ℕ)
    (hz : z ∈ interval n) : n < z ∧ z < 2*n ∧ z.Prime := by
  obtain ⟨hz,pr⟩ := mem_filter.mp hz
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hz
  refine ⟨lo,lt_of_le_of_ne hi ?_,pr⟩
  intro eq
  have div : 2 ∣ z := by rw [eq]; simp
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp div
  omega
end RatioDyadic
namespace RatioDyadic
open Nat Finset
theorem weight {n j : ℕ} (hn : 4 ≤ n) (hj : 2*n ≤ 2^j) :
    2*n < 3*j*(1+sqrt (2*n)+(interval n).card) := by
  have lt := Nat.four_pow_lt_mul_centralBinom n hn
  have upper : 2^(2*n) < 2^(j*(1+sqrt (2*n)+(interval n).card)
      + 2*(2*n/3)) := by
    calc
      _ = 4^n := by rw [pow_mul]; norm_num
      _ < _ := lt
      _ ≤ n*((2*n)^(sqrt (2*n)+(interval n).card)*4^(2*n/3)) :=
        Nat.mul_le_mul_left _ (factor_bound (by omega))
      _ ≤ (2*n)^(1+sqrt (2*n)+(interval n).card)*4^(2*n/3) := by
        rw [add_assoc 1,pow_add (2*n) 1,pow_one,← mul_assoc]
        gcongr
        omega
      _ ≤ (2^j)^(1+sqrt (2*n)+(interval n).card)*4^(2*n/3) := by gcongr
      _ = _ := by
        rw [pow_add 2 (j*_ : ℕ),pow_mul 2 j,pow_mul 2 2]
        norm_num
  have le := lt_of_not_ge (fun h =>
    upper.not_ge (Nat.pow_le_pow_right (by decide) h))
  rw [mul_assoc 3]
  omega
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
variable {u v : ℕ}
theorem split_cost (h : Trail a n) (hv : 0 < v) (hvm : v < m)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, 0 < x ∧ x < m ∧ x.Coprime v ∧ ¬ Spent a n x v)
    (cut : ∀ x ∈ xs, x < k)
    (ht : ∀ t ∈ ts, v < t ∧ t ∈ Active a n k) :
    (∑ x ∈ xs, (ts.filter (fun t => t.Coprime x)).card) ≤ v+1+m := by
  rw [← sum_filter_add_sum_filter_not xs (fun x => x ≤ v)]
  apply Nat.add_le_add
  · apply receiver_cost h hv _ ts _ _ ht
    · intro x hh
      obtain ⟨hh,le⟩ := mem_filter.mp hh
      exact ⟨(hx x hh).1,Nat.lt_succ_of_le le,(hx x hh).2.2⟩
    · intro x hh
      exact ⟨by omega,cut x (mem_filter.mp hh).1,Or.inr rfl⟩
  · apply receiver_cost h hv _ ts _ _ ht
    · exact fun x hh => hx x (mem_filter.mp hh).1
    · intro x hh
      obtain ⟨hh,gt⟩ := mem_filter.mp hh
      exact ⟨hvm,cut x hh,Or.inl (lt_of_not_ge gt)⟩
def highTimes (a : ℕ → ℕ) (n u v : ℕ) : Finset ℕ :=
  (range n).filter fun i => v < a i ∧ a (i+1) = u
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes prime_loss)
def ReachBound (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ m s : ℕ, 1 < m → s < m → (∀ t ∈ Active a n m, t < s) →
    ∀ i ≤ n, a i < m+s*((s+3)*(s*s))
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
theorem sharp {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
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
end RatioSieve
namespace RatioSieve
open Finset
theorem sharp_count {w a b : ℕ} (hw : 0 < w) (low : w ≤ 500000)
    (hab : a ≤ b) :
    1918*(b-a) ≤ 10000*(((Ioc a b).filter fun z => w.Coprime z).card+63) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := six hw low
  have le := (abs_le.mp (discrepancy prime hab)).1
  rw [coprime_set hw] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := mul_le_mul_of_nonneg_left (sharp prime size)
    (show 0 ≤ (b:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast hab))
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_mul,Nat.cast_add]
  push_cast
  linarith
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (interval open_interval)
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
export _root_.UTopNine.RatioBridge (corner ceiling_fresh capped_cost receiver_cost)
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (highTimes prime_loss)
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
export _root_.UTopNine.RatioBridge (reversed exhausted)
end RatioBridge
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (ceiling_fresh capped_cost receiver_cost)
variable {u v : ℕ}
def square (m x y : ℕ) : Bool := decide (x < m ∧ y < m)
theorem exits_small (h : Trail a n) (hv : 0 < v) (hc : u.Coprime v)
    (hf : ¬ Spent a n u v) :
    ((range n).filter fun i => a i = u).card < v := by
  let e := (range n).filter fun i => a i = u
  have contain : e.image (fun i => a (i+1)) ⊆ Ico 1 v := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨h.pos _,ceiling_fresh h (mem_range.mp hi)
      he hv hc hf⟩
  have inj : Set.InjOn (fun i => a (i+1)) e := by
    intro i hi j hj eq
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨hj,ej⟩ := mem_filter.mp hj
    apply no_repeat (w := u) h
      (mem_filter.mpr ⟨hi,Or.inl ei⟩) (mem_filter.mpr ⟨hj,Or.inl ej⟩)
    simpa only [other,ei,ej,ite_true] using eq
  have count := card_le_card contain
  rw [card_image_of_injOn inj,Nat.card_Ico] at count
  change e.card < v
  omega
theorem spent_high (h : Trail a n) (hv : 0 < v) (hc : u.Coprime v)
    (hf : ¬ Spent a n u v) (hs : ∀ x ∈ s, v ≤ x ∧ Spent a n x u) :
    s.card ≤ v := by
  let e := (range n).filter fun i => a i = u
  let f := fun i => a (i-1)
  have sub : s ⊆ insert (a (n-1)) (e.image f) := by
    intro x hx
    obtain ⟨hl,i,hi,he⟩ := hs x hx
    rcases he with ⟨ei,ej⟩ | ⟨ei,ej⟩
    · by_cases lt : i+1 < n
      · exact mem_insert_of_mem (mem_image.mpr
          ⟨i+1,mem_filter.mpr ⟨mem_range.mpr lt,ej⟩,by simpa [f] using ei⟩)
      have eq : n-1 = i := by omega
      exact mem_insert.mpr (Or.inl (by rw [eq,ei]))
    have := ceiling_fresh h hi ei hv hc hf
    omega
  have count := (card_le_card sub).trans (card_insert_le _ _)
  have small : e.card < v := exits_small h hv hc hf
  exact count.trans (Nat.succ_le_succ card_image_le |>.trans small)
export _root_.UTopNine.RatioBridge (prime_loss)
def exits (a : ℕ → ℕ) (n m : ℕ) : Finset ℕ :=
  (Active a n m).filter (· < m)
theorem high_balance (h : Trail a n) (hu : u < m)
    (inactive : u ∉ Active a n m) :
    ((range n).filter fun i => m ≤ a i ∧ a (i+1) = u).card ≤
      (exits a n m).card + 1 := by
  let l := fun i => square m (a i) (a (i+1))
  let b := range m
  let c := (range n).filter fun i => m ≤ a i ∧ a (i+1) = u
  let s := exits a n m
  have hl : ∀ i < n, l i = true → a i ∈ b ∧ a (i+1) ∈ b := by
    simp [l,b,square]
  have hs : s ⊆ b := fun _ hh => mem_range.mpr (mem_filter.mp hh).2
  have hc : ∀ i ∈ c, a (i+1) ∈ b := by
    intro i hi
    rw [(mem_filter.mp hi).2.2]
    exact mem_range.mpr hu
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
          have eq := e.trans (mem_filter.mp hi).2.2
          exact inactive (eq ▸ (mem_filter.mp hxs).1)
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
export _root_.UTopNine.RatioBridge (highTimes)
theorem cut_exists {r : ℕ} (le : r ≤ (highTimes a n u v).card) :
    ∃ k ≤ n, (highTimes a k u v).card = r := by
  induction n with
  | zero =>
    have : r = 0 := by simpa [highTimes] using le
    exact ⟨0,le_rfl,by simp [highTimes,this]⟩
  | succ n ih =>
    by_cases earlier : r ≤ (highTimes a n u v).card
    · obtain ⟨k,hk,e⟩ := ih earlier
      exact ⟨k,by omega,e⟩
    refine ⟨n+1,le_rfl,?_⟩
    have sub : highTimes a (n+1) u v ⊆ insert n (highTimes a n u v) := by
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      rw [range_add_one] at hi
      rcases mem_insert.mp hi with e | lt
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (mem_filter.mpr ⟨lt,hp⟩)
    have := (card_le_card sub).trans (card_insert_le _ _)
    omega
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
export _root_.UTopNine.RatioBridge (ceiling_fresh capped_cost receiver_cost)
variable {u v : ℕ}
export _root_.UArriveSix.RatioBridge (spent_high)
export _root_.UArriveSix.RatioBridge (exits high_balance)
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UTopNine.RatioDyadic (interval factor_bound)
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
def piSeg (a b : ℕ) := ((Ioc a b).filter Nat.Prime).card
theorem block_sound {a b w l : ℕ} (ha : 1 ≤ a) (cap : a+l*w ≤ b^2) :
    chunks b.factorial a w l ≤ piSeg a (a+l*w) := by
  rw [chunks_eq]
  apply card_le_card
  intro p hp
  obtain ⟨hp,cop⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨hp,sound (by omega) (by omega) cop⟩
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
open Finset
namespace RatioBatch
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
theorem window70 {n lo hi b l : ℕ}
    (pos : 1 ≤ hi) (le : hi+l*2 ≤ 2*lo) (cap : hi+l*2 ≤ b^2)
    (check : 70 ≤ chunks b.factorial hi 2 l) (hn : lo ≤ n) (nh : n ≤ hi) :
    70 ≤ (interval n).card := by
  apply check.trans
  apply (block_sound pos cap).trans
  apply card_le_card
  apply filter_subset_filter
  exact Ioc_subset_Ioc nh (by omega)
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
def charged (a : ℕ → ℕ) (n m : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (range n).filter fun i => m ≤ a i ∧ a (i+1) ∉ s
export _root_.UArriveSix.RatioBridge (square)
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
export _root_.UTopNine.RatioBridge (Active mem_active nested)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes prime_loss)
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
export _root_.UFinishFour.RatioBridge (charge_bound)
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
theorem local_returns (h : Trail a n) (bc : b ≤ c)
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
export _root_.UFinishFour.RatioBridge (charge_bound)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active blocked_cost)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap first_high)
theorem local_returns (h : Trail a n) (bc : b ≤ c)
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
theorem lift_row (h : Trail a n) (bc : b ≤ c)
    (below : ∀ x ∈ Active a n b, x < b) (ht : t ∈ Active a n c)
    (hy : 0 < y) (lt : y < t)
    (rich : (shared b c t).card + 4*((Active a n b).card+1) <
      2*(shared b c (t*y)).card) : y ∈ Active a n b := by
  by_contra miss
  let s := Active a n b
  let xs := shared b c t ∩ Active a n t
  let ys := shared b c (t*y)
  have cost : (shared b c t).card ≤ 2*(xs.card+s.card+1) :=
    local_returns h bc below ht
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
export _root_.UFinishFour.RatioBridge (charge_bound)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap local_returns)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
theorem lift_row (h : Trail a n) (bc : b ≤ c)
    (below : ∀ x ∈ Active a n b, x < b) (ht : t ∈ Active a n c)
    (hy : 0 < y) (lt : y < t)
    (rich : (shared b c t).card + 4*((Active a n b).card+1) <
      2*(shared b c (t*y)).card) : y ∈ Active a n b := by
  by_contra miss
  let s := Active a n b
  let xs := shared b c t ∩ Active a n t
  let ys := shared b c (t*y)
  have cost : (shared b c t).card ≤ 2*(xs.card+s.card+1) :=
    local_returns h bc below ht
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
export _root_.UFinishFour.RatioBridge (Gap odd_requires_exit)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UFinishFour.RatioBridge (charge_bound)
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
export _root_.UEndFive.Drop.RatioBridge (lift_row)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UNextThirteen.RatioSieve (six sharp)
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (sharp_count)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UNextThirteen.RatioSieve (six sharp)
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (sharp_count)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes prime_loss)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UEndFive.EndLow.RatioBridge (lift_row)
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
export _root_.UFinishFour.RatioBridge (charge_bound)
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
export _root_.UEndFive.Drop.RatioBridge (lift_row)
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
export _root_.UTopNine.RatioDyadic (interval)
export _root_.UTopNine.RatioDyadic (open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes prime_loss)
export _root_.UTopNine.Top64.RatioBridge (ReachBound)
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
export _root_.UFinishFour.RatioBridge (height)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (active_cost)
open RatioBalance
variable {u v : ℕ}
export _root_.UArriveSix.RatioBridge (spent_high)
export _root_.UTopNine.Top64.RatioBridge (ReachBound)
end RatioBridge
end FarHeightPart
namespace FarSquarePart
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed later exhausted)
end RatioBridge
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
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
export _root_.UTopNine.RatioDyadic (interval)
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
export _root_.UTopNine.RatioDyadic (weight)
end RatioDyadic
namespace RatioDyadic
open Nat
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (open_interval)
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
export _root_.UTopNine.RatioDyadic (interval)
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
export _root_.UFinishFour.RatioBatch (block_sound)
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
export _root_.UFinishFour.RatioBridge (charge_bound gap_limit)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
export _root_.UFinishFour.RatioBridge (height)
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
export _root_.UFinishFour.RatioBridge (Gap odd_requires_exit)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.UFinishFour.RatioBridge (charge_bound gap_limit)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (cnt chunks)
open Finset
end RatioBatch
namespace RatioBatch
open Finset
export _root_.UFinishFour.RatioBatch (piSeg block_sound)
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
export _root_.UFinishFour.RatioBridge (charge_bound)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (gap_limit)
export _root_.UTopNine.RatioBridge (Active mem_active nested)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
theorem tri_height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size d : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : ∑ t ∈ Active a n m, t ≤ d) :
    ∀ i < n, 2*a (i+1) < 2*m + size*(size+7)*d := by
  intro i hi
  induction size generalizing m with
  | zero =>
    by_contra! bad
    have act : a i ∈ Active a n m :=
      mem_active.mpr ⟨i,hi,rfl,by simp at bad; omega⟩
    have := card_pos.mpr ⟨a i,act⟩
    omega
  | succ k ih =>
    let w := (k+1+3)*d
    have eq : (k+1)*(k+1+7)*d = 2*w+k*(k+7)*d := by unfold w; ring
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
      exact (gap_limit h gap hm ne).not_ge (Nat.mul_le_mul (by omega) hs)
    have mass := (sum_le_sum_of_subset_of_nonneg (f := fun x => x)
      sub (by intros; omega)).trans hs
    have lt := ih (m := m+w) (by omega)
      (fun t ht => (below t (sub ht)).trans_le (Nat.le_add_right _ _))
      size mass
    omega
theorem height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size d : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : ∑ t ∈ Active a n m, t ≤ d) :
    ∀ i < n, a (i+1) < m + size*((size+3)*d) := by
  intro i hi
  have le := tri_height h hm below size d hc hs i hi
  have bound : size*(size+7)*d ≤ 2*(size*((size+3)*d)) := by
    rw [← mul_assoc size,← mul_assoc 2]
    apply Nat.mul_le_mul_right
    cases size <;> nlinarith
  omega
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
end RatioDyadic
namespace RatioSieve
open Finset
theorem nineteen {w : ℕ} (hw : 0 < w) :
    19^w.primeFactors.card ≤ w*6720 := by
  let f : ℕ → ℕ := fun p => if p = 2 then 10 else if p = 3 then 7 else
    if p = 5 then 4 else if p = 7 then 3 else
    if p = 11 ∨ p = 13 ∨ p = 17 then 2 else 1
  have per (p : ℕ) (hp : p ∈ w.primeFactors) : 19 ≤ p*f p := by
    have prime := (Nat.mem_primeFactors.mp hp).1
    by_cases ge : 19 ≤ p
    · simp [f,show p ≠ 2 by omega,show p ≠ 3 by omega,
        show p ≠ 5 by omega,show p ≠ 7 by omega,show p ≠ 11 by omega,
        show p ≠ 13 by omega,show p ≠ 17 by omega,ge]
    have lt : p < 19 := by omega
    interval_cases p <;> norm_num [f] at *
  have le := prod_le_prod' per
  rw [prod_const,prod_mul_distrib] at le
  have loss : ∏ p ∈ w.primeFactors, f p ≤ 6720 := by
    apply le_trans (prod_le_prod_of_subset_of_one_le'
      (subset_union_left (s₂ := ({2,3,5,7,11,13,17} : Finset ℕ))) (f := f)
      (by intro p _ _; unfold f; split_ifs <;> omega))
    rw [union_comm]
    have eq : ∏ p ∈ ({2,3,5,7,11,13,17} : Finset ℕ) ∪ w.primeFactors, f p =
        ∏ p ∈ ({2,3,5,7,11,13,17} : Finset ℕ), f p := by
      symm
      apply prod_subset subset_union_left
      intro p _ out
      simp at out
      simp [f,out]
    rw [eq]
    norm_num [f]
  exact le.trans (Nat.mul_le_mul
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)) loss)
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
noncomputable def tax (p : ℕ) : ℚ :=
  if p ∈ ({2,3,5,7,11,13,17,19} : Finset ℕ) then
    (22/23) / (1 - 1/(p : ℚ)) else 1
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
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.UArriveSix.RatioBridge (cut_exists)
def lastSlice (u v D : ℕ) := (Ico (v-D) v).filter (u.Coprime ·)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (piSeg block_sound)
set_option maxRecDepth 8192 in
def kz374 :
    PLift (300 ≤ chunks (Nat.factorial 84) 1250 50 48) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
theorem reserve : 300 ≤ piSeg 1250 3650 := by
  have check : 300 ≤ chunks (Nat.factorial 84) 1250 50 48 := kz374.down
  exact check.trans (block_sound (by decide) (by decide))
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
export _root_.UFinishFour.RatioBatch (window70)
set_option maxRecDepth 4096 in
theorem enough70 {n : ℕ} (lo : 500 ≤ n) (hi : n < 1250) :
    70 ≤ (interval n).card := by
  by_cases q0 : n ≤ 522
  · exact window70 (lo := 500) (b := 32) (l := 239)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (by omega) q0
  by_cases q1 : n ≤ 576
  · exact window70 (lo := 523) (b := 33) (l := 235)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (by omega) q1
  by_cases q2 : n ≤ 672
  · exact window70 (lo := 577) (b := 34) (l := 241)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (by omega) q2
  by_cases q3 : n ≤ 856
  · exact window70 (lo := 673) (b := 37) (l := 245)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (by omega) q3
  by_cases q4 : n ≤ 1212
  · exact window70 (lo := 857) (b := 42) (l := 251)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (by omega) q4
  by_cases q5 : n ≤ 1900
  · exact window70 (lo := 1213) (b := 50) (l := 263)
      (by decide) (by decide) (by decide) (by decide +kernel)
      (by omega) q5
  omega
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.ULastSevenFields.Rpivot.RatioSieve (tax)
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
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.UArriveSix.RatioBridge (cut_exists)
export _root_.ULastSevenFields.Rpivot.RatioBridge (lastSlice)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (piSeg block_sound)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.ULastSevenFields.Rpivot.RatioBridge (lastSlice)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (cnt chunks)
open Finset
export _root_.UFinishFour.RatioBatch (piSeg block_sound)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.ULastSevenFields.Rpivot.RatioBridge (lastSlice)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (block_sound)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.UArriveSix.RatioBridge (cut_exists)
export _root_.ULastSevenFields.Rpivot.RatioBridge (lastSlice)
end RatioBridge
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (cnt chunks)
open Finset
export _root_.UFinishFour.RatioBatch (piSeg block_sound)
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
export _root_.UNextThirteen.RatioSieve (six sharp)
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (sharp_count)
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
export _root_.UTopNine.RatioBridge (corner ceiling_fresh capped_cost receiver_cost)
export _root_.UTopNine.RatioBridge (prime_loss)
export _root_.UArriveSix.RatioBridge (exits high_balance)
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.UArriveSix.RatioBridge (cut_exists)
theorem average_cost (h : Trail a n) (hu : 0 < u) (huv : u < v)
    (ws : Finset ℕ) (ok : ∀ w ∈ ws, u < w ∧ w ≤ v ∧
      u.Coprime w ∧ ¬ Spent a n u w) :
    (∑ w ∈ ws, (comesFrom a n w (u+1)).card) ≤ v+1 := by
  let l := fun i => corner (v+1) u (a i) (a (i+1))
  have ex := exhausted h (corner (v+1) u)
    (by intros; unfold corner; congr 1; apply propext; tauto) (by
      intro x y z hy hz
      simp [corner] at hz ⊢
      omega)
  obtain ⟨stop,hstop⟩ := cuts_exist a l n ex
  have hl : ∀ i < n, l i = true →
      a i ∈ range (v+1) ∧ a (i+1) ∈ range (v+1) := by
    simp only [l,corner,decide_eq_true_eq,mem_range]
    exact fun _ _ e => ⟨e.1,e.2.1⟩
  have total := all_early (range (v+1)) stop hl (fun x _ => (hstop x).1)
  rw [card_range] at total
  have sub : ws ⊆ range (v+1) :=
    fun w hw => mem_range.mpr (Nat.lt_succ_of_le (ok w hw).2.1)
  have bound (w : ℕ) (hw : w ∈ ws) :
      ((comesFrom a n w (u+1)).card : ℤ) ≤
        ∑ i ∈ range (stop w), incoming a l w i := by
    obtain ⟨lo,hi,cp,hf⟩ := ok w hw
    have rev : ¬ Spent a n w u := by
      rintro ⟨j,hj,e⟩
      exact hf ⟨j,hj,reversed e⟩
    have eq : stop w = n := by
      apply le_antisymm (hstop w).1.bound
      by_contra! lt
      obtain ⟨he,hb⟩ := (hstop w).2 lt
      have := ceiling_fresh h lt he.symm hu cp.symm rev
      simp [l,corner,← he,hi,this.le] at hb
      omega
    rw [eq]
    let good := (range n).filter fun i => a (i+1) = w ∧ u+1 ≤ a i
    have count : (comesFrom a n w (u+1)).card ≤ good.card := card_image_le
    calc
      _ ≤ (good.card : ℤ) := by exact_mod_cast count
      _ = ∑ i ∈ good, incoming a l w i := by
        symm
        trans ∑ _i ∈ good, (1 : ℤ)
        · apply sum_congr rfl
          intro i hi
          obtain ⟨_,he,hg⟩ := mem_filter.mp hi
          simp [incoming,l,corner,atV,he,show ¬ a i ≤ u by omega,lo.not_ge]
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
theorem advance {i : ℕ} (h : Trail a n) (ki : k ≤ i) (lt : i+1 < n)
    (he : a (i+1) = u) (past : u < (highTimes a k u v).card) :
    u < a (i+2) := by
  have data (j : ℕ) (hj : j ∈ highTimes a k u v) :
      j < k ∧ a (j+1) = u := by
    obtain ⟨hj,_,eq⟩ := mem_filter.mp hj
    exact ⟨mem_range.mp hj,eq⟩
  apply past.trans_le
  rw [← card_range (a (i+2))]
  apply card_le_card_of_injOn (fun j => a (j+2))
  · intro j hj
    obtain ⟨jk,e⟩ := data j hj
    exact mem_range.mpr (later h (by omega : j+1 < i+1) lt
      u (a (i+2)) e.symm (Or.inl ⟨he,rfl⟩))
  intro j hj l hl eq
  obtain ⟨jk,ej⟩ := data j hj
  obtain ⟨lk,el⟩ := data l hl
  rcases lt_trichotomy j l with jl | same | lj
  · exact ((later h (by omega : j+1 < l+1) (by omega) u (a (l+2))
      ej.symm (Or.inl ⟨el,rfl⟩)).ne eq).elim
  · exact same
  exact ((later h (by omega : l+1 < j+1) (by omega) u (a (j+2))
    el.symm (Or.inl ⟨ej,rfl⟩)).ne eq.symm).elim
export _root_.ULastSevenFields.Rpivot.RatioBridge (lastSlice)
theorem cheap (h : Trail a n) (hu : 0 < u) (huv : u < v)
    (hc : u.Coprime v) (hf : ¬ Spent a n u v) {D : ℕ}
    (hk : k ≤ n) (past : u < (highTimes a k u v).card)
    (laterMany : (highTimes a k u v).card + (lastSlice u v D).card+(v+1)/120+1 <
      (highTimes a n u v).card) :
    ∃ w, u < w ∧ w+D < v ∧ u.Coprime w ∧ ¬ Spent a k u w ∧
      (comesFrom a k w (u+1)).card ≤ 119 := by
  classical
  by_contra! none
  let ws := (Ioc u v).filter fun w =>
    w+D < v ∧ u.Coprime w ∧ ¬ Spent a k u w
  have pref : Trail a k := ⟨h.start,h.pos,
    fun i lt => h.cop i (lt.trans_le hk),
    fun i lt => h.fresh i (lt.trans_le hk),
    fun i lt => h.least i (lt.trans_le hk)⟩
  have pay := average_cost pref hu huv ws (by
    intro w hw
    obtain ⟨band,_,cp,free⟩ := mem_filter.mp hw
    exact ⟨(mem_Ioc.mp band).1,(mem_Ioc.mp band).2,cp,free⟩)
  have each (w : ℕ) (hw : w ∈ ws) :
      120 ≤ (comesFrom a k w (u+1)).card := by
    obtain ⟨band,hi,cp,free⟩ := mem_filter.mp hw
    exact none w (mem_Ioc.mp band).1 hi cp free
  have fee := (sum_le_sum each).trans pay
  rw [sum_const,smul_eq_mul] at fee
  have hv := hu.trans huv
  let l := highTimes a n u v \ insert (n-1) (highTimes a k u v)
  have count : (lastSlice u v D).card+(v+1)/120 < l.card := by
    have bound : (highTimes a n u v).card ≤ l.card +
        (insert (n-1) (highTimes a k u v)).card :=
      card_le_card_sdiff_add_card
    have upper := card_insert_le (n-1) (highTimes a k u v)
    omega
  have data (i : ℕ) (hi : i ∈ l) :
      k ≤ i ∧ i+1 < n ∧ a (i+1) = u := by
    obtain ⟨hi,miss⟩ := mem_sdiff.mp hi
    obtain ⟨hin,gt,he⟩ := mem_filter.mp hi
    have lt := mem_range.mp hin
    have ne : i ≠ n-1 := fun e => miss (mem_insert.mpr (Or.inl e))
    refine ⟨?_,by omega,he⟩
    by_contra! small
    exact miss (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_range.mpr small,gt,he⟩))
  have le : l.card ≤ (lastSlice u v D ∪ ws).card := by
    apply card_le_card_of_injOn (fun i => a (i+2))
    · intro i hi
      obtain ⟨lo,lt,he⟩ := data i hi
      have cap : a (i+2) < v := ceiling_fresh h lt he hv hc hf
      have far := advance h lo lt he past
      by_cases close : v-D ≤ a (i+2)
      · apply mem_union_left
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨close,cap⟩,he ▸ h.cop _ lt⟩
      have cop : u.Coprime (a (i+2)) := he ▸ h.cop _ lt
      change a (i+2) ∈ lastSlice u v D ∪ ws
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,cap.le⟩,by omega,cop,?_⟩
      rintro ⟨j,hj,e⟩
      apply h.fresh _ lt
      rw [he]
      exact ⟨j,by omega,e⟩
    intro i hi j hj eq
    obtain ⟨_,li,ei⟩ := data i hi
    obtain ⟨_,lj,ej⟩ := data j hj
    rcases lt_trichotomy i j with lt | same | gt
    · exact (h.fresh _ lj ⟨i+1,by omega,Or.inl
        ⟨ei.trans ej.symm,eq⟩⟩).elim
    · exact same
    exact (h.fresh _ li ⟨j+1,by omega,Or.inl
      ⟨ej.trans ei.symm,eq.symm⟩⟩).elim
  have aux := card_union_le (lastSlice u v D) ws
  omega
export _root_.UTopNine.RatioBridge (split_cost)
def tailRows (a : ℕ → ℕ) (n r D v : ℕ) : Finset ℕ :=
  (Ioc (v-D) v).filter (· ∈ Active a n (r+1))
theorem tail_small {w D : ℕ} (h : Trail a n) (hu : 0 < u)
    (us : u < 1250) (hv : 65536 ≤ v) (hd : v ≤ 2^18)
    (lo : u < w) (hi : w+D < v) (cp : u.Coprime w)
    (hf : ¬ Spent a n u w) (cheap : (comesFrom a n w (u+1)).card ≤ 119)
    (many : 300 ≤ ((Ioc 1250 3650).filter Nat.Prime).card) :
    179*(tailRows a n 3650 D v).card ≤ v+1 := by
  classical
  let ps := (Ioc 1250 3650).filter Nat.Prime
  let xs := ps.filter fun p => p.Coprime w ∧ ¬ Spent a n p w
  let ts := tailRows a n 3650 D v
  have rows (t : ℕ) (ht : t ∈ ts) : w < t ∧ t ∈ Active a n 3651 := by
    obtain ⟨ht,act⟩ := mem_filter.mp ht
    have := (mem_Ioc.mp ht).1
    exact ⟨by omega,act⟩
  have data (p : ℕ) (hp : p ∈ xs) :
      0 < p ∧ p < 3651 ∧ p.Coprime w ∧ ¬ Spent a n p w := by
    obtain ⟨hp,ok⟩ := mem_filter.mp hp
    have := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨by omega,by omega,ok⟩
  have pay : (∑ p ∈ xs, (ts.filter (fun t => t.Coprime p)).card) ≤ v+1 := by
    by_cases big : 3650 ≤ w
    · apply le_trans _ (by omega : w+1 ≤ v+1)
      apply receiver_cost h (by omega : 0 < w) xs ts _ _ rows
      · intro p hp
        obtain ⟨pos,lt,cs⟩ := data p hp
        exact ⟨pos,by omega,cs⟩
      intro p hp
      exact ⟨by omega,(data p hp).2.1,Or.inr rfl⟩
    apply le_trans _ (by omega : w+1+3651 ≤ v+1)
    exact split_cost h (by omega) (by omega) xs ts data
      (fun p hp => (data p hp).2.1) rows
  have loss (z : ℕ) (hz : 0 < z) (cap : z ≤ v) :
      (ps.filter fun p => ¬ z.Coprime p).card ≤ 1 := by
    apply prime_loss (by decide : 1 < 1250) hz (by omega)
    intro p hp
    obtain ⟨hp,pr⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioc.mp hp).1.le,pr⟩
  have rev : ¬ Spent a n w u := by
    rintro ⟨i,hi,e⟩
    exact hf ⟨i,hi,reversed e⟩
  have each (t : ℕ) (ht : t ∈ ts) :
      179 ≤ (xs.filter fun p => t.Coprime p).card := by
    let bad := ps.filter fun p => ¬ w.Coprime p
    let out := ps.filter fun p => ¬ t.Coprime p
    let ys := xs.filter fun p => t.Coprime p
    have sub : ps ⊆ ys ∪ (bad ∪ out ∪ comesFrom a n w (u+1)) := by
      intro p hp
      by_cases cw : w.Coprime p
      · by_cases ct : t.Coprime p
        · by_cases used : Spent a n p w
          · apply mem_union_right
            apply mem_union_right
            have gt := (mem_Ioc.mp (mem_filter.mp hp).1).1
            obtain ⟨i,hi,e⟩ := used
            rcases e with ⟨a1,a2⟩ | ⟨a1,a2⟩
            · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,
                a2,by omega⟩,a1⟩
            have := ceiling_fresh h hi a1 hu cp.symm rev
            omega
          exact mem_union_left _ (mem_filter.mpr
            ⟨mem_filter.mpr ⟨hp,cw.symm,used⟩,ct⟩)
        exact mem_union_right _ (mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨hp,ct⟩)))
      exact mem_union_right _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hp,cw⟩)))
    have l1 := (card_le_card sub).trans (card_union_le _ _)
    have l2 := card_union_le (bad ∪ out) (comesFrom a n w (u+1))
    have l3 := card_union_le bad out
    have l4 : bad.card ≤ 1 := loss w (by omega) (by omega)
    have l5 : out.card ≤ 1 := loss t (hu.trans (lo.trans (rows t ht).1))
      (mem_Ioc.mp (mem_filter.mp ht).1).2
    change 300 ≤ ps.card at many
    change 179 ≤ ys.card
    omega
  have bound := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bound
  simp only [card_filter] at bound pay
  rw [sum_comm] at pay
  rw [mul_comm]
  exact bound.trans pay
theorem tail_cost {r e D Z : ℕ} (h : Trail a n) (hr : r+D ≤ v)
    (hd : v ≤ 2^18) (few : (tailRows a n r D v).card ≤ e)
    (many : 2*Z ≤ ((exits a n (v+1)).filter (r < ·)).card)
    (f : ℕ) (enough : 10000*(f+e+63) ≤ 1918*D) :
    2*Z*f ≤ v+1 := by
  let ys := (exits a n (v+1)).filter (r < ·)
  let qs := (Ioc (v-D) v).filter (· ∉ Active a n (r+1))
  have cover (z : ℕ) (hz : z ∈ ys) : r < z ∧ z ∈ Active a n (v+1) :=
    ⟨(mem_filter.mp hz).2,(mem_filter.mp (mem_filter.mp hz).1).1⟩
  have pay : (∑ q ∈ qs, (ys.filter (fun z => z.Coprime q)).card) ≤ v+1 := by
    apply capped_cost h qs ys _ _ cover
    · intro q hq
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hq
      refine ⟨by omega,by omega,?_⟩
      intro i lt he
      by_contra! gt
      exact hn (mem_active.mpr ⟨i,lt,he,gt⟩)
    intro q hq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact ⟨by omega,by omega,Or.inl (by omega)⟩
  have each (z : ℕ) (hz : z ∈ ys) :
      f ≤ (qs.filter fun q => z.Coprime q).card := by
    obtain ⟨he,gt⟩ := mem_filter.mp hz
    have le : z < v+1 := (mem_filter.mp he).2
    have get := RatioSieve.sharp_count (by omega : 0 < z)
      (by omega) (by omega : v-D ≤ v)
    have sub : ((Ioc (v-D) v).filter fun q => z.Coprime q) ⊆
        (qs.filter fun q => z.Coprime q) ∪ tailRows a n r D v := by
      intro q hq
      obtain ⟨hq,cop⟩ := mem_filter.mp hq
      by_cases act : q ∈ Active a n (r+1)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq,act⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,act⟩,cop⟩)
    have size := (card_le_card sub).trans (card_union_le _ _)
    omega
  have bound := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bound
  simp only [card_filter] at bound pay
  rw [sum_comm] at pay
  exact (Nat.mul_le_mul_right f many).trans (bound.trans pay)
end RatioBridge
namespace RatioBatch
open Finset
export _root_.ULastSevenFields.Rpivot.RatioBatch (reserve)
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
theorem high_cost (bl : Blocked a n d x y) :
    ((Ioc y (d*y-1)).filter ((d*x).Coprime ·)).card ≤
      2*(highTimes a n x y).card := by
  obtain ⟨h,hd,hx,hy,_,cp,_,fr,_⟩ := id bl
  apply (blocked_cost (L := y+1) bl _).trans
  · apply Nat.mul_le_mul_left
    apply le_trans _ (card_image_le (f := a))
    apply card_le_card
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
    · exact mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans lt),by omega,r⟩,l⟩
    have := ceiling_fresh h (hj.trans lt) l hy cp fr
    omega
  intro z hz
  obtain ⟨hz,c⟩ := mem_filter.mp hz
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hz
  exact ⟨hy.trans lo,lo,by omega,c⟩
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
export _root_.UNextThirteen.RatioSieve (sharp_count)
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (reversed later)
end RatioBridge
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (interval open_interval)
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
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.UTopNine.Top64.RatioBridge (ReachBound)
end RatioBridge
namespace NReserve18
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (piSeg block_sound)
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
theorem sharp {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 7) : 1800/10000 ≤ density s := by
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
export _root_.UTopNine.RatioBridge (ceiling_fresh capped_cost receiver_cost)
variable {u v : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
export _root_.UArriveSix.RatioBridge (exits high_balance)
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.UArriveSix.RatioBridge (cut_exists)
export _root_.ULastSevenFields.Forward.RatioBridge (average_cost)
export _root_.UTopNine.RatioBridge (split_cost)
export _root_.ULastSevenFields.Forward.RatioBridge (tailRows)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
export _root_.UNextThirteen.RatioSieve (sharp_count)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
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
export _root_.UTopNine.RatioBridge (highTimes prime_loss)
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
export _root_.UEndFive.EndLow.RatioBridge (lift_row)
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
export _root_.UFinishFour.RatioBridge (charge_bound)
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
export _root_.UEndFive.Drop.RatioBridge (lift_row)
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
export _root_.UFinishFour.RatioBridge (charge_bound)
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
export _root_.UEndFive.EndLow.RatioBridge (lift_row)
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
export _root_.UNextThirteen.RatioSieve (sharp_count)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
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
export _root_.UTopNine.RatioBridge (highTimes)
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
structure FiniteBands : Prop where
  near : Away 1250 250000 7000 250000
  tiny : Away 1 42 12500 250000
  flip : Away 43 399 12500 25000
  surge : Away 400 550 12500 25000
  glide : Away 550 600 12500 25000
  deep : Away 600 1250 12500 25000
  spread : Away 43 150 25000 250000
  tier : Away 151 200 25000 250000
  tierHigh : Away 201 230 25000 250000
  plain : Away 151 290 35000 250000
  force : Away 291 400 35000 65536
  selectLow : Away 231 300 25000 35000
  many : Away 301 400 25000 65536
  mesh : Away 400 550 25000 65536
  fork : Away 550 730 25000 65536
  slopeLow : Away 731 1250 25000 65536
  broad : Away 151 500 50000 250000
  rise : Away 501 730 65536 250000
  slope : Away 731 1250 65536 100000
  composite : Away 500 1249 100000 250000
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
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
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
def kz1 :
    PLift (forkTest 825 400 41 4 113 180 1) := PLift.up <| by
  decide +kernel
theorem fork_more {u : ℕ} (hu : u ≤ 400) : 180 ≤ (Pool u 1650).card := by
  have := fork_use kz1.down
    (le_refl 825) hu
  simpa using this
def forkQuota (v : ℕ) : Prop :=
  6 ≤ (Pool ((194*v+99)/100) (2*v)).card
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz2 :
    PLift (forkTest 25000 49936 224 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq8 {v : ℕ} (lo : 25000 ≤ v) (hi : v ≤ 25740) :
    forkQuota v := by
  have b := fork_use kz2.down lo
    (by omega : (194*v+99)/100 ≤ 49936)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz3 :
    PLift (forkTest 25741 51438 227 0 22 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq9 {v : ℕ} (lo : 25741 ≤ v) (hi : v ≤ 26514) :
    forkQuota v := by
  have b := fork_use kz3.down lo
    (by omega : (194*v+99)/100 ≤ 51438)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz4 :
    PLift (forkTest 26515 52966 231 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq10 {v : ℕ} (lo : 26515 ≤ v) (hi : v ≤ 27302) :
    forkQuota v := by
  have b := fork_use kz4.down lo
    (by omega : (194*v+99)/100 ≤ 52966)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz5 :
    PLift (forkTest 27303 54558 234 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq11 {v : ℕ} (lo : 27303 ≤ v) (hi : v ≤ 28122) :
    forkQuota v := by
  have b := fork_use kz5.down lo
    (by omega : (194*v+99)/100 ≤ 54558)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz6 :
    PLift (forkTest 28123 56176 238 0 35 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq12 {v : ℕ} (lo : 28123 ≤ v) (hi : v ≤ 28956) :
    forkQuota v := by
  have b := fork_use kz6.down lo
    (by omega : (194*v+99)/100 ≤ 56176)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz7 :
    PLift (forkTest 28957 57844 241 0 35 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq13 {v : ℕ} (lo : 28957 ≤ v) (hi : v ≤ 29816) :
    forkQuota v := by
  have b := fork_use kz7.down lo
    (by omega : (194*v+99)/100 ≤ 57844)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz8 :
    PLift (forkTest 29817 59578 245 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq14 {v : ℕ} (lo : 29817 ≤ v) (hi : v ≤ 30710) :
    forkQuota v := by
  have b := fork_use kz8.down lo
    (by omega : (194*v+99)/100 ≤ 59578)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz9 :
    PLift (forkTest 30711 61360 248 0 31 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq15 {v : ℕ} (lo : 30711 ≤ v) (hi : v ≤ 31628) :
    forkQuota v := by
  have b := fork_use kz9.down lo
    (by omega : (194*v+99)/100 ≤ 61360)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz10 :
    PLift (forkTest 31629 63176 252 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq16 {v : ℕ} (lo : 31629 ≤ v) (hi : v ≤ 32564) :
    forkQuota v := by
  have b := fork_use kz10.down lo
    (by omega : (194*v+99)/100 ≤ 63176)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz11 :
    PLift (forkTest 32565 65096 256 0 17 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq17 {v : ℕ} (lo : 32565 ≤ v) (hi : v ≤ 33554) :
    forkQuota v := by
  have b := fork_use kz11.down lo
    (by omega : (194*v+99)/100 ≤ 65096)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz12 :
    PLift (forkTest 33555 67048 260 0 31 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq18 {v : ℕ} (lo : 33555 ≤ v) (hi : v ≤ 34560) :
    forkQuota v := by
  have b := fork_use kz12.down lo
    (by omega : (194*v+99)/100 ≤ 67048)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz13 :
    PLift (forkTest 34561 69030 263 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq19 {v : ℕ} (lo : 34561 ≤ v) (hi : v ≤ 35582) :
    forkQuota v := by
  have b := fork_use kz13.down lo
    (by omega : (194*v+99)/100 ≤ 69030)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz14 :
    PLift (forkTest 35583 71118 267 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq20 {v : ℕ} (lo : 35583 ≤ v) (hi : v ≤ 36658) :
    forkQuota v := by
  have b := fork_use kz14.down lo
    (by omega : (194*v+99)/100 ≤ 71118)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz15 :
    PLift (forkTest 36659 73240 271 0 39 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq21 {v : ℕ} (lo : 36659 ≤ v) (hi : v ≤ 37752) :
    forkQuota v := by
  have b := fork_use kz15.down lo
    (by omega : (194*v+99)/100 ≤ 73240)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz16 :
    PLift (forkTest 37753 75402 275 0 52 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq22 {v : ℕ} (lo : 37753 ≤ v) (hi : v ≤ 38866) :
    forkQuota v := by
  have b := fork_use kz16.down lo
    (by omega : (194*v+99)/100 ≤ 75402)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz17 :
    PLift (forkTest 38867 77698 279 0 18 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq23 {v : ℕ} (lo : 38867 ≤ v) (hi : v ≤ 40050) :
    forkQuota v := by
  have b := fork_use kz17.down lo
    (by omega : (194*v+99)/100 ≤ 77698)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz18 :
    PLift (forkTest 40051 79998 284 0 52 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq24 {v : ℕ} (lo : 40051 ≤ v) (hi : v ≤ 41236) :
    forkQuota v := by
  have b := fork_use kz18.down lo
    (by omega : (194*v+99)/100 ≤ 79998)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz19 :
    PLift (forkTest 41237 82392 288 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq25 {v : ℕ} (lo : 41237 ≤ v) (hi : v ≤ 42470) :
    forkQuota v := by
  have b := fork_use kz19.down lo
    (by omega : (194*v+99)/100 ≤ 82392)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz20 :
    PLift (forkTest 42471 84856 292 0 43 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq26 {v : ℕ} (lo : 42471 ≤ v) (hi : v ≤ 43740) :
    forkQuota v := by
  have b := fork_use kz20.down lo
    (by omega : (194*v+99)/100 ≤ 84856)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz21 :
    PLift (forkTest 43741 87418 296 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq27 {v : ℕ} (lo : 43741 ≤ v) (hi : v ≤ 45060) :
    forkQuota v := by
  have b := fork_use kz21.down lo
    (by omega : (194*v+99)/100 ≤ 87418)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz22 :
    PLift (forkTest 45061 90064 301 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq28 {v : ℕ} (lo : 45061 ≤ v) (hi : v ≤ 46424) :
    forkQuota v := by
  have b := fork_use kz22.down lo
    (by omega : (194*v+99)/100 ≤ 90064)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz23 :
    PLift (forkTest 46425 92788 305 0 31 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq29 {v : ℕ} (lo : 46425 ≤ v) (hi : v ≤ 47828) :
    forkQuota v := by
  have b := fork_use kz23.down lo
    (by omega : (194*v+99)/100 ≤ 92788)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz24 :
    PLift (forkTest 47829 95600 310 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq30 {v : ℕ} (lo : 47829 ≤ v) (hi : v ≤ 49278) :
    forkQuota v := by
  have b := fork_use kz24.down lo
    (by omega : (194*v+99)/100 ≤ 95600)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz25 :
    PLift (forkTest 49279 98476 314 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq31 {v : ℕ} (lo : 49279 ≤ v) (hi : v ≤ 50760) :
    forkQuota v := by
  have b := fork_use kz25.down lo
    (by omega : (194*v+99)/100 ≤ 98476)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz26 :
    PLift (forkTest 50761 101474 319 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq32 {v : ℕ} (lo : 50761 ≤ v) (hi : v ≤ 52306) :
    forkQuota v := by
  have b := fork_use kz26.down lo
    (by omega : (194*v+99)/100 ≤ 101474)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz27 :
    PLift (forkTest 52307 104548 324 0 33 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq33 {v : ℕ} (lo : 52307 ≤ v) (hi : v ≤ 53890) :
    forkQuota v := by
  have b := fork_use kz27.down lo
    (by omega : (194*v+99)/100 ≤ 104548)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz28 :
    PLift (forkTest 53891 107718 329 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq34 {v : ℕ} (lo : 53891 ≤ v) (hi : v ≤ 55524) :
    forkQuota v := by
  have b := fork_use kz28.down lo
    (by omega : (194*v+99)/100 ≤ 107718)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz29 :
    PLift (forkTest 55525 110976 334 0 37 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq35 {v : ℕ} (lo : 55525 ≤ v) (hi : v ≤ 57204) :
    forkQuota v := by
  have b := fork_use kz29.down lo
    (by omega : (194*v+99)/100 ≤ 110976)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz30 :
    PLift (forkTest 57205 114318 339 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq36 {v : ℕ} (lo : 57205 ≤ v) (hi : v ≤ 58926) :
    forkQuota v := by
  have b := fork_use kz30.down lo
    (by omega : (194*v+99)/100 ≤ 114318)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz31 :
    PLift (forkTest 58927 117806 344 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq37 {v : ℕ} (lo : 58927 ≤ v) (hi : v ≤ 60724) :
    forkQuota v := by
  have b := fork_use kz31.down lo
    (by omega : (194*v+99)/100 ≤ 117806)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz32 :
    PLift (forkTest 60725 121376 349 0 37 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq38 {v : ℕ} (lo : 60725 ≤ v) (hi : v ≤ 62564) :
    forkQuota v := by
  have b := fork_use kz32.down lo
    (by omega : (194*v+99)/100 ≤ 121376)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz33 :
    PLift (forkTest 62565 125092 354 0 19 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq39 {v : ℕ} (lo : 62565 ≤ v) (hi : v ≤ 64480) :
    forkQuota v := by
  have b := fork_use kz33.down lo
    (by omega : (194*v+99)/100 ≤ 125092)
  unfold forkQuota
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz34 :
    PLift (forkTest 64481 127140 360 7 15 6 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem fq40 {v : ℕ} (lo : 64481 ≤ v) (hi : v ≤ 65536) :
    forkQuota v := by
  have b := fork_use kz34.down lo
    (by omega : (194*v+99)/100 ≤ 127140)
  unfold forkQuota
  omega
end RatioBridge
namespace RatioBridge
theorem quota8 {v : ℕ} (lo : 25000 ≤ v)
    (hi : v ≤ 65536) : forkQuota v := by
  by_cases h8 : v ≤ 25740
  · exact fq8 lo h8
  by_cases h9 : v ≤ 26514
  · exact fq9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 27302
  · exact fq10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 28122
  · exact fq11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 28956
  · exact fq12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 29816
  · exact fq13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 30710
  · exact fq14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 31628
  · exact fq15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 32564
  · exact fq16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 33554
  · exact fq17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 34560
  · exact fq18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 35582
  · exact fq19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 36658
  · exact fq20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 37752
  · exact fq21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 38866
  · exact fq22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 40050
  · exact fq23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 41236
  · exact fq24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 42470
  · exact fq25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 43740
  · exact fq26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 45060
  · exact fq27 (Nat.lt_of_not_ge h26) h27
  by_cases h28 : v ≤ 46424
  · exact fq28 (Nat.lt_of_not_ge h27) h28
  by_cases h29 : v ≤ 47828
  · exact fq29 (Nat.lt_of_not_ge h28) h29
  by_cases h30 : v ≤ 49278
  · exact fq30 (Nat.lt_of_not_ge h29) h30
  by_cases h31 : v ≤ 50760
  · exact fq31 (Nat.lt_of_not_ge h30) h31
  by_cases h32 : v ≤ 52306
  · exact fq32 (Nat.lt_of_not_ge h31) h32
  by_cases h33 : v ≤ 53890
  · exact fq33 (Nat.lt_of_not_ge h32) h33
  by_cases h34 : v ≤ 55524
  · exact fq34 (Nat.lt_of_not_ge h33) h34
  by_cases h35 : v ≤ 57204
  · exact fq35 (Nat.lt_of_not_ge h34) h35
  by_cases h36 : v ≤ 58926
  · exact fq36 (Nat.lt_of_not_ge h35) h36
  by_cases h37 : v ≤ 60724
  · exact fq37 (Nat.lt_of_not_ge h36) h37
  by_cases h38 : v ≤ 62564
  · exact fq38 (Nat.lt_of_not_ge h37) h38
  by_cases h39 : v ≤ 64480
  · exact fq39 (Nat.lt_of_not_ge h38) h39
  by_cases h40 : v ≤ 65536
  · exact fq40 (Nat.lt_of_not_ge h39) h40
  exact (h40 hi).elim
def kz35 :
    PLift (forkTest 301 306 25 1 20 48 1) := PLift.up <| by
  decide +kernel
def kz36 :
    PLift (forkTest 307 312 25 1 23 48 1) := PLift.up <| by
  decide +kernel
def kz37 :
    PLift (forkTest 313 330 26 1 20 48 1) := PLift.up <| by
  decide +kernel
def kz38 :
    PLift (forkTest 331 372 26 1 17 48 1) := PLift.up <| by
  decide +kernel
def kz39 :
    PLift (forkTest 373 400 28 1 45 48 1) := PLift.up <| by
  decide +kernel
theorem mesh_prime {v : ℕ} (lo : 301 ≤ v) (hi : v ≤ 400) :
    48 ≤ (Pool v (2*v)).card := by
  by_cases h1 : v ≤ 306
  · have := fork_use kz35.down
      lo h1
    simpa using this
  by_cases h2 : v ≤ 312
  · have := fork_use kz36.down
      (Nat.lt_of_not_ge h1) h2
    simpa using this
  by_cases h3 : v ≤ 330
  · have := fork_use kz37.down
      (Nat.lt_of_not_ge h2) h3
    simpa using this
  by_cases h4 : v ≤ 372
  · have := fork_use kz38.down
      (Nat.lt_of_not_ge h3) h4
    simpa using this
  by_cases h5 : v ≤ 400
  · have := fork_use kz39.down
      (Nat.lt_of_not_ge h4) h5
    simpa using this
  exact (h5 hi).elim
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
set_option maxHeartbeats 900000 in
theorem nine {w : ℕ} (hw : 0 < w) (small : w ≤ 2400000000) :
    w.primeFactors.card ≤ 9 := by
  let s := w.primeFactors
  let p : Finset ℕ := {2,3,5,7,11,13,17,19}
  have top : ∏ q ∈ p \ s, q ≤ 23^(p \ s).card := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    have := (mem_sdiff.mp hq).1
    simp [p] at this
    omega
  have bot : 23^(s \ p).card ≤ ∏ q ∈ s \ p, q := by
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
    by_cases h : q ∈ p <;> simp [h] <;> exact em _
  have cost : ∏ q ∈ s, q ≤ 2400000000 :=
    (Nat.le_of_dvd hw (Nat.prod_primeFactors_dvd w)).trans small
  have first : ∏ q ∈ p, q = 9699690 := by decide
  have np : p.card = 8 := by decide
  by_contra! many
  change 9 < s.card at many
  have excess : (p \ s).card+2 ≤ (s \ p).card := by
    have l := card_sdiff_add_card_inter p s
    have r := card_sdiff_add_card_inter s p
    rw [inter_comm] at r
    omega
  have low := (Nat.pow_le_pow_right (by decide : 0 < 23) excess).trans bot
  rw [pow_add] at low
  rw [first] at eq
  have upper := Nat.mul_le_mul cost top
  rw [← eq] at upper
  have := Nat.pow_pos (by decide : 0 < 23) (n := (p \ s).card)
  omega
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
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
export _root_.UFarFive.FarSquarePart.RatioBridge (earlier_send)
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
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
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
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active active_cost prime_loss)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
def FullTo (a : ℕ → ℕ) (n U V : ℕ) : Prop :=
  U ≤ a n ∧ ∀ y, 0 < y → y < V → (a n).Coprime y → Spent a n (a n) y
def Rows (a : ℕ → ℕ) (n u b : ℕ) : Finset ℕ :=
  (Active a n b).filter (u+1 ≤ ·)
structure Stock (s : Finset ℕ) (v b V H e : ℕ) : Prop where
  window : ∀ p ∈ s, v < p ∧ p < V ∧ p.Prime
  width : v < b
  cap : b ≤ V
  big : 1 < v
  height : H ≤ v^(e+1)
  reserve : e < (s.filter (b ≤ ·)).card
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
export _root_.UArriveSix.RatioBridge (spent_high)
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
set_option maxHeartbeats 900000 in
noncomputable def penalty9 (p : ℕ) : ℚ :=
  if p ∈ ({2,3,5,7,11,13,17,19} : Finset ℕ) then
    (22/23) / (1 - 1/(p : ℚ)) else 1
set_option maxHeartbeats 900000 in
theorem sharp9 {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 9) : 1635/10000 ≤ density s := by
  let ps : Finset ℕ := {2,3,5,7,11,13,17,19}
  have per (p : ℕ) (hp : p ∈ s) :
      (22/23 : ℚ) ≤ (1-1/(p : ℚ))*penalty9 p := by
    have pr := prime p hp
    by_cases ge : 23 ≤ p
    · have big : (23 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 23) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11,13,17,19} : Finset ℕ) at miss
      rw [penalty9,if_neg miss]
      linarith
    have low : p < 23 := by omega
    interval_cases p <;> norm_num [penalty9] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 22/23)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ penalty9 p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h|h|h|h <;> subst p <;> norm_num [penalty9]
    unfold penalty9
    rw [if_neg h]
  have cost : ∏ p ∈ s, penalty9 p ≤ ∏ p ∈ ps, penalty9 p := by
    have eq : ∏ p ∈ s, penalty9 p =
        ∏ p ∈ ps, (if p ∈ s then penalty9 p else 1) := by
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
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 22/23)
    (by norm_num) size
  have fin := lo.trans le
  norm_num [ps,penalty9] at fin
  linarith
end RatioSieve
namespace RatioSieve
open Finset
set_option maxHeartbeats 900000 in
theorem sharp9_count {w a b : ℕ} (hw : 0 < w) (low : w ≤ 2400000000)
    (hab : a ≤ b) :
    1635*(b-a) ≤
      10000*(((Ioc a b).filter fun z => w.Coprime z).card + 511) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := nine hw low
  have le := (abs_le.mp (discrepancy prime hab)).1
  rw [coprime_set hw] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := mul_le_mul_of_nonneg_left (sharp9 prime size)
    (show 0 ≤ (b:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast hab))
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_mul,Nat.cast_add]
  push_cast
  linarith
end RatioSieve
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem mesh_lower {P R Q Y : Finset ℕ} {F W : ℕ → ℕ}
    {u v b : ℕ} (lo : 25000 ≤ v) (us : u ≤ 400)
    (wide : 1675*v ≤ 1000*b) (top : 1000*b ≤ 1675*v+999) (pos : 301 ≤ u)
    (cov : ∀ p ∈ Ioo v b, u.Coprime p → p ∈ P ∪ R)
    (size : P.card ≤ v) (many : 68 ≤ Q.card) (rows : 36 ≤ Y.card)
    (small : ∀ t ∈ Y, 0 < t ∧ t < 7650)
    (exit : ∀ y ∈ Q, 0 < W y ∧ W y < u)
    (pr : ∀ y ∈ Q, u < y ∧ y.Prime)
    (lim : ∀ p ∈ P, 0 < F p ∧ F p < u^2) :
    v+u+b+2 <
      ((P ×ˢ Q).filter fun z =>
        (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2)).card +
      ((Y ×ˢ R).filter fun z => z.1.Coprime z.2).card := by
  classical
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq many
  let freq := fun t : ℕ => (R.filter t.Coprime).card
  obtain ⟨t,ht,best⟩ := exists_min_image Y freq
    (card_pos.mp (by omega))
  obtain ⟨tp,ts⟩ := small t ht
  let hit := fun p y => (F p).Coprime y ∧ p.Coprime (W y)
  let A := (P ×ˢ Q).filter fun z => hit z.1 z.2
  let B := (Y ×ˢ R).filter fun z => z.1.Coprime z.2
  have bill : 36*freq t ≤ B.card := by
    have le := sum_le_sum best
    rw [sum_const,smul_eq_mul] at le
    refine (Nat.mul_le_mul_right _ rows).trans ?_
    simpa only [B,freq,card_filter,sum_product] using le
  let miss := fun p y => ¬ (F p).Coprime y
  have per (y : ℕ) (hy : y ∈ S) :
      898*v/10000 ≤ freq t + (P.filter (fun p => hit p y)).card +
        (P.filter (fun p => miss p y)).card := by
    obtain ⟨wp,ws⟩ := exit y (sub hy)
    let d := u*t*W y
    have low : d ≤ 2400000000 :=
      (Nat.mul_le_mul (Nat.mul_le_mul us ts.le)
        (ws.le.trans us)).trans (by decide)
    have den := RatioSieve.sharp9_count
      (Nat.mul_pos (Nat.mul_pos (by omega) tp) wp : 0 < d) low
      (by omega : v ≤ b-1)
    have cover : (Ioc v (b-1)).filter (fun z => d.Coprime z) ⊆
        R.filter t.Coprime ∪
        P.filter (fun p => hit p y) ∪ P.filter (fun p => miss p y) := by
      intro p hp
      obtain ⟨hp,co⟩ := mem_filter.mp hp
      obtain ⟨l,r⟩ := mem_Ioc.mp hp
      obtain ⟨c,w⟩ := Nat.coprime_mul_iff_left.mp co
      obtain ⟨a,e⟩ := Nat.coprime_mul_iff_left.mp c
      rcases mem_union.mp (cov p (mem_Ioo.mpr ⟨l,by omega⟩) a) with m|m
      · by_cases h : (F p).Coprime y
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨m,h,w.symm⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,e⟩))
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    unfold d at bound
    unfold freq
    omega
  have costs := sum_le_sum per
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,num] at costs
  have lost : (∑ y ∈ S, (P.filter (fun p => miss p y)).card) ≤ v := by
    have per' (p : ℕ) (hp : p ∈ P) : (S.filter (miss p)).card ≤ 1 :=
      prime_loss (by omega : 1 < u) (lim p hp).1 (lim p hp).2
        (fun y hy => ⟨(pr y (sub hy)).1.le,(pr y (sub hy)).2⟩)
    have le := sum_le_sum per'
    rw [sum_const,smul_eq_mul,mul_one] at le
    simp only [card_filter] at le ⊢
    rw [sum_comm]
    exact le.trans size
  have ok : (∑ y ∈ S, (P.filter (fun p => hit p y)).card) ≤ A.card := by
    have le : (S ×ˢ P).filter (fun z => hit z.2 z.1) ⊆
        (Q ×ˢ P).filter (fun z => hit z.2 z.1) :=
      filter_subset_filter _ (product_subset_product sub (Subset.refl _))
    have up := card_le_card le
    simp only [A,card_filter,sum_product] at up ⊢
    conv_rhs => rw [sum_comm]
    exact up
  change v+u+b+2 < A.card+B.card
  omega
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
set_option maxHeartbeats 900000 in
theorem paid_visit (h : Trail a n) (hv : 0 < v) (cp : u.Coprime v)
    (fr : ¬ Spent a n u v) (ne : a n ≠ u) {p : ℕ} (vp : v < p)
    (sp : Spent a n p u) : ∃ i, Visit a n u v i ∧ a i = p := by
  obtain ⟨i,hi,edge⟩ := sp
  rcases edge with ⟨x,y⟩|⟨x,y⟩
  · have lt : i+1 < n := lt_of_le_of_ne hi (fun e => ne (e ▸ y))
    exact ⟨i,⟨lt,y,x.symm ▸ vp,ceiling_fresh h lt y hv cp fr⟩,x⟩
  have := ceiling_fresh h hi x hv cp fr
  omega
set_option maxHeartbeats 900000 in
theorem mesh_grid (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p ≤ v ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (hf : H ≤ u^(7+1))
    (hg : v < u^2) (lo : 25000 ≤ v) (us : u ≤ 400)
    (wide : 1675*v ≤ 1000*b) (top : 1000*b ≤ 1675*v+999) (pos : 301 ≤ u)
    (many : 179 ≤ q.card) (rows : 36 ≤ (Rows a n u b).card)
    (small : ∀ t ∈ Rows a n u b, 0 < t ∧ t < 7650) :
    (Rows a n v c).card*105 ≤ v+u+b+2 := by
  let s := (Ioo v b).filter u.Coprime
  have hp (p : ℕ) (m : p ∈ s) : v < p ∧ p < b ∧ u.Coprime p := by
    obtain ⟨mem,cp⟩ := mem_filter.mp m
    exact ⟨(mem_Ioo.mp mem).1,(mem_Ioo.mp mem).2,cp⟩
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
  let W := fun r => a (y r+2)
  let G := (P ×ˢ Q).filter (fun z =>
    (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2))
  let D := fun z : ℕ × ℕ => (x z.1,y z.2)
  let E := ((Rows a n v c) ×ˢ S).filter (fun z => z.1.Coprime z.2)
  let T := ((Rows a n u b) ×ˢ R).filter (fun z => z.1.Coprime z.2)
  have hxg (z : ℕ × ℕ) (hz : z ∈ G) : (a (D z).1,a (D z).2) = z := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hz).1
    exact Prod.ext (ex _ l) (ey _ r)
  have inj : Set.InjOn D G := by
    intro z hz w hw eq
    rw [← hxg z hz,← hxg w hw,eq]
  have paid := combined_budget h uv (G.image D) (by
    intro z hz
    obtain ⟨z,hgz,rfl⟩ := mem_image.mp hz
    obtain ⟨hz,co⟩ := mem_filter.mp hgz
    obtain ⟨l,r⟩ := mem_product.mp hz
    refine ⟨hx _ l,hy _ r,?_,?_⟩
    · change (a (x z.1)).Coprime (a (y z.2+2))
      rw [ex _ l]
      exact co.2
    change (a (y z.2)).Coprime (F z.1)
    rw [ey _ r]
    exact co.1.symm) vb (by omega) E (by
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
      exact ⟨a2,lo.le,lt,pr.symm,miss,
        co,i,hi,eq,lt.trans_le ge⟩)
  rw [card_image_of_injOn inj] at paid
  have ee : (Rows a n v c).card*(S.card-7) ≤ E.card := by
    apply grid_lower (F := id) hu
    · intro p h
      have z := hq p (mem_filter.mp h).1
      exact ⟨z.1,z.2.2.2.1⟩
    intro i hi
    obtain ⟨j,hj,e,_⟩ := mem_active.mp (mem_filter.mp hi).1
    rw [← e]
    exact ⟨h.pos _,(high j hj.le).trans_le hf⟩
  have qs : Q.card+S.card = q.card :=
    card_filter_add_card_filter_not (fun p => Spent a n p v)
  by_cases big : 68 ≤ Q.card
  · have cost : v+u+b+2 < G.card+T.card := by
      refine mesh_lower lo us wide top pos ?_ ?_ big rows small ?_ ?_ ?_
      · intro p z hp
        have mem : p ∈ s := mem_filter.mpr ⟨z,hp⟩
        by_cases sp : Spent a n p u
        · exact mem_union_left _ (mem_filter.mpr ⟨mem,sp⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem,sp⟩)
      · apply (card_filter_le _ _).trans
        apply (card_filter_le _ _).trans
        rw [Nat.card_Ioo]
        omega
      · exact fun r hr => ⟨h.pos _,(hy _ hr).2.2.2⟩
      · intro r hr
        have z := hq _ (mem_filter.mp hr).1
        exact ⟨z.1,z.2.2.2.1⟩
      exact fun p hp => ⟨h.pos _,(hx _ hp).2.2.2.trans hg⟩
    omega
  have := Nat.mul_le_mul_left (Rows a n v c).card
    (show 105 ≤ S.card-7 by omega)
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
set_option maxHeartbeats 900000 in
theorem step_cost (h : Trail a n) (hu : u < k) (km : k ≤ m)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    (∑ x ∈ xs, ((ts.filter fun t => t.Coprime x).card + 1)) ≤
      (Active a n k).card + (m-k) + 1 := by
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
        (if x ∈ Active a n k then 1 else 0) +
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
        x ∈ Active a n k := by
      intro eq ne no
      have lt := lt_of_le_of_ne (hs x).1.bound (fun e => ne (e ▸ eq))
      have bad := ((hs x).2 lt).2
      simp [l,stair,← eq,xm] at bad
      simp [xm] at no
      exact mem_active.mpr ⟨_,lt,eq.symm,by omega⟩
    unfold atV
    split_ifs <;> first | omega | grind
  have le := sum_le_sum pay
  have sub : xs ⊆ range m :=
    fun x h => mem_range.mpr (hx x h).2.1
  have eq : (range m).filter (· ∈ xs) = xs := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun t => ⟨sub t,t⟩⟩
  have sz : ((range m).filter (· ∈ Active a n k)).card ≤
      (Active a n k).card :=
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
variable {v b w : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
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
set_option maxHeartbeats 900000 in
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
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem base_rows {r d : ℕ} (h : Trail a n) (hu : 0 < u)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (bv : b ≤ v) (uv : u < v)
    (low : ∀ t ∈ Active a n b, v < t → r+u ≤ cnt (v*t) u b)
    (high : ∀ t ∈ Active a n k, b ≤ t → d ≤ cnt t (v+1) k)
    (area : 2*(v+1) < d*r) :
    ∀ t ∈ Active a n k, t < b := by
  classical
  let bad := (Ico u b).filter fun y => Spent a n y v
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have size : bad.card ≤ u := spent_high h hu cp.symm rev (by
    intro y hy
    obtain ⟨mem,e⟩ := mem_filter.mp hy
    exact ⟨(mem_Ico.mp mem).1,e⟩)
  let xs := ((Ico u b).filter v.Coprime) \ bad
  let ts := (Active a n b).filter (v < ·)
  have pay := receiver_cost (m := v+1) (k := b) h (hu.trans uv) xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,c⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    exact ⟨hu.trans_le l,by omega,c.symm,fun e =>
      no (mem_filter.mpr ⟨hx,e⟩)⟩) (by
    intro x hx
    exact ⟨by omega,(mem_Ico.mp (mem_filter.mp
      (mem_sdiff.mp hx).1).1).2,Or.inr rfl⟩)
    (fun _ ht => (mem_filter.mp ht).symm)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad size (low t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  simp only [card_filter] at bill pay
  rw [sum_comm] at pay
  have limit := bill.trans pay
  intro t ht
  by_contra! ge
  have used := active_cost (s := (Ico (v+1) k).filter t.Coprime)
    (L := v+1) h ht (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,g⟩ := mem_Ico.mp hy
      exact ⟨by omega,l,g,c⟩)
  have cover : (Active a n t).filter (v+1 ≤ ·) ⊆ ts := by
    intro y hy
    obtain ⟨mem,gt⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨nested ge mem,gt⟩
  have le := (high t ht ge).trans
    (used.trans (Nat.mul_le_mul_left _ (card_le_card cover)))
  have prod := Nat.mul_le_mul_right r le
  rw [mul_assoc] at prod
  exact area.not_ge (prod.trans (Nat.mul_le_mul_left _ limit))
end RatioBridge
namespace RatioSieve
open Finset
export _root_.USmallEighteen.NBudget18.RatioSieve (sharp)
end RatioSieve
namespace RatioSieve
open Finset
set_option maxHeartbeats 900000 in
theorem sharp_count {w a b : ℕ} (hw : 0 < w) (low : w ≤ 6000000)
    (hab : a ≤ b) :
    1800*(b-a) ≤ 10000*(((Ioc a b).filter fun z => w.Coprime z).card+127) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := seven hw low
  have le := (abs_le.mp (discrepancy prime hab)).1
  rw [coprime_set hw] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := mul_le_mul_of_nonneg_left (sharp prime size)
    (show 0 ≤ (b:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast hab))
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_mul,Nat.cast_add]
  push_cast
  linarith
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra odd_requires_exit)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
set_option maxHeartbeats 900000 in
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
set_option maxHeartbeats 900000 in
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
export _root_.UFinishFour.RatioBridge (force_unit)
set_option maxHeartbeats 900000 in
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
set_option maxHeartbeats 900000 in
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
export _root_.UTopNine.Top64.RatioBridge (ReachBound)
set_option maxHeartbeats 900000 in
theorem reach_bound (h : Trail a n) : ReachBound a n := by
  intro m s hm hsm below
  have sub : Active a n m ⊆ range s :=
    fun t ht => mem_range.mpr (below t ht)
  have size : (Active a n m).card ≤ s := by
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n m, t ≤ s*s := by
    calc
      _ ≤ ∑ _t ∈ Active a n m, s := sum_le_sum (fun t ht => (below t ht).le)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right s size
  intro i hi
  cases i with
  | zero => rw [h.start]; omega
  | succ j =>
    exact height h hm (fun t ht => (below t ht).trans hsm)
      s (s*s) size mass j hi
variable {b u v k : ℕ}
set_option maxHeartbeats 900000 in
theorem local_rows {r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (Active a n k).card ≤ b)
    (below : ∀ t ∈ Active a n k, t < k)
    (one : q+(b+1) ≤ cnt (u*1) k m)
    (many : ∀ t ∈ Active a n m, u < t → r+(b+1) ≤ cnt (u*t) k m) :
    ((Active a n m).filter (u < ·)).card*r + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ b+1 := by
    have gap : Gap a n k 0 (Active a n k) := by
      refine ⟨below,fun i hi le => mem_active.mpr ⟨i,hi,rfl,le⟩,?_⟩
      exact fun _ ht => mem_active.mp ht
    have sub : c ⊆ charged a n k (Active a n k) := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge (vk.trans lt)
    exact card_image_le.trans ((card_le_card sub).trans
      ((charge_bound h gap).trans (Nat.add_le_add_right size _)))
  let xs := ((Ico k m).filter u.Coprime) \ bad
  let ts := (Active a n m).filter (u < ·)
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
    omega) (fun _ ht => (mem_filter.mp ht).symm)
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at pay
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  exact (Nat.add_le_add bill large).trans
    (pay.trans (Nat.add_le_add_right (Nat.add_le_add_right size _) _))
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem narrow_count {lo hi : ℕ} (hp : 0 < t) (ht : t ≤ 6000000)
    (hl : 0 < lo) (hs : lo ≤ hi) :
    1800*(hi-lo) ≤ 10000*(cnt t lo hi+127) := by
  have p := RatioSieve.sharp_count hp ht (by omega : lo-1 ≤ hi-1)
  have eq : Ioc (lo-1) (hi-1) = Ico lo hi := by ext; simp; omega
  rw [eq,show hi-1-(lo-1) = hi-lo by omega] at p
  exact p
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def kz375 :
    PLift (842 ≤ RatioBatch.chunks (Nat.factorial 88) 730 1 6919) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reserve : 842 ≤ ((Ico 731 7650).filter Nat.Prime).card := by
  have count : 842 ≤ RatioBatch.chunks (Nat.factorial 88) 730 1 6919 := kz375.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
set_option maxHeartbeats 900000 in
theorem base7650 (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^52)
    (safe : ∀ t ∈ Active a n (v+36*v/100), t < v+36*v/100) :
    ∀ t ∈ Active a n (v+36*v/100), t < 7650 := by
  apply base_rows (r := 104) (d := 20*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 731 7650).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 731)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^52 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 7650).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 842 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+36*v/100)
    omega
  omega
variable {k : ℕ}
set_option maxHeartbeats 900000 in
def kz376 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem no_double (h : Trail a n) (hk : 7900 < k)
    (all : ∀ t ∈ Active a n k, t < 7650) (top : a n < 2^52)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 7650 7900).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50 := kz376.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 7650)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 7650) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 7650).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
set_option maxHeartbeats 900000 in
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+36*v/100), t < 7650 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+36*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^52 := by
      have := reach_bound tr k 7650 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base7650 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 7900 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap first_high)
set_option maxHeartbeats 900000 in
theorem local_returns (h : Trail a n) (bc : b ≤ c)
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
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
set_option maxHeartbeats 900000 in
theorem multi_row {P : Finset ℕ} (h : Trail a n)
    (bc : b ≤ c) (below : ∀ x ∈ Active a n b, x < b)
    (ht : t ∈ Active a n c)
    (small : c ≤ 131072) (num : 7 ≤ P.card)
    (hp : ∀ p ∈ P, 301 ≤ p ∧ p < t ∧ p.Prime ∧
      p ∉ Active a n b) :
    5*(shared b c t).card ≤ 12*((Active a n b).card+1) := by
  let s := Active a n b
  let xs := shared b c t ∩ Active a n t
  have cost : (shared b c t).card ≤ 2*(xs.card+s.card+1) :=
    local_returns h bc below ht
  let pairs := (xs ×ˢ P).filter fun z => z.1.Coprime z.2
  have use : pairs ⊆ (charged a n b s).image
      (fun i => (a i,a (i+1))) := by
    rintro ⟨z,p⟩ hz
    obtain ⟨mem,cp⟩ := mem_filter.mp hz
    obtain ⟨mem,pp⟩ := mem_product.mp mem
    obtain ⟨pos,lt,_,miss⟩ := hp p pp
    obtain ⟨mem,act⟩ := mem_inter.mp mem
    have lo := (mem_Ico.mp (mem_filter.mp mem).1).1
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cop : (a i).Coprime p := eq.symm ▸ (show z.Coprime p from cp)
    obtain ⟨j,hj,edge⟩ := h.least i hi p (by omega) (lt.trans_le ge) cop
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by rw [r]; exact miss⟩,Prod.ext (l.trans eq) r⟩
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : pairs.card ≤ s.card+1 :=
    (card_le_card use).trans (card_image_le.trans
      (charge_bound h (active_gap below)))
  have bill : xs.card*(P.card-2) ≤ pairs.card := by
    apply grid_lower (F := id) (u := 300) (by decide)
    · exact fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩
    intro z hz
    obtain ⟨mem,act⟩ := mem_inter.mp hz
    have up := (mem_Ico.mp (mem_filter.mp mem).1).2
    obtain ⟨i,_,eq,_⟩ := mem_active.mp act
    exact ⟨eq ▸ h.pos i,by change z < 300^3; omega⟩
  have := Nat.mul_le_mul_left xs.card (show 5 ≤ P.card-2 by omega)
  change 5*(shared b c t).card ≤ 12*(s.card+1)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem mesh_rows (h : Trail a n) (hu : 301 ≤ u) (su : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 194*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 21 ≤ (Rows a n u b).card)
    (few : (Rows a n v 1650).card*105 ≤ v+u+b+2) : False := by
  let k := v+36*v/100
  have init := unrestricted h (by omega) (by omega) (by omega) hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 1650 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 1650 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 1650 := by
    simpa using card_le_card (show Active a n k ⊆ range 1650 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1650) :
      33*v/1000+(1650+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 21 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (33*v/1000) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
set_option maxHeartbeats 900000 in
theorem force_rows {a : ℕ → ℕ} {n u v b H : ℕ}
    (h : Trail a n) (lo : 25000 ≤ v)
    (hu : 301 ≤ u) (su : u ≤ 400)
    (hp : Stock (Pool v (2*v)) v b (2*v) H 4)
    (high : ∀ i ≤ n, a i < H) (hf : H ≤ u^(6+1))
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (wide : 194*v ≤ 100*b)
    (init : ∀ t ∈ Active a n (v+36*v/100), t < 7650)
    (hi : v ≤ 65536) (big : 21 ≤ (Rows a n u b).card)
    (pu : 48 ≤ (Pool u (2*u)).card) :
    36 ≤ (Rows a n u ((1675*v+999)/1000)).card := by
  classical
  let m := (1675*v+999)/1000
  let Y := Rows a n u m
  let S := Active a n m
  by_contra! bad
  change Y.card < 36 at bad
  have cover : S ⊆ Icc 1 u ∪ Y := by
    intro t ht
    rcases le_or_gt t u with le|gt
    · obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact mem_union_left _ (mem_Icc.mpr ⟨h.pos i,le⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
  have few : S.card ≤ u+35 := by
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  have top : ∀ t ∈ S, t < 7650 :=
    fun t ht => init t (nested (by unfold m; omega : v+36*v/100 ≤ m) ht)
  let A := Rows a n u b
  have neA : A.Nonempty := card_pos.mp ((by decide : 0 < 21).trans_le big)
  let z := A.max' neA
  have act := (mem_filter.mp (max'_mem A neA)).1
  change z ∈ Active a n b at act
  let D := (Pool u (2*u)).filter (z < ·)
  have bound : D.card ≤ 6 := by
    by_contra! many
    have ne := card_pos.mp (Nat.zero_le 6 |>.trans_lt many)
    let p := D.min' ne
    have pm : p ∈ D := min'_mem D ne
    obtain ⟨mem,miss⟩ := mem_filter.mp pm
    obtain ⟨mem,pr⟩ := mem_filter.mp mem
    obtain ⟨up,pt⟩ := mem_Ioo.mp mem
    have stock : Stock D (p-1) p (2*u) H 6 := by
      refine ⟨?_,by omega,pt.le,by omega,
        hf.trans (Nat.pow_le_pow_left (by omega) _),?_⟩
      · intro q hq
        have ge : p ≤ q := min'_le _ _ hq
        obtain ⟨win,pq⟩ := mem_filter.mp (mem_filter.mp hq).1
        exact ⟨by omega,(mem_Ioo.mp win).2,pq⟩
      have sub : D ⊆ D.filter (p ≤ ·) := fun q hq =>
        mem_filter.mpr ⟨hq,min'_le _ _ hq⟩
      exact many.trans_le (card_le_card sub)
    have pay : D.card ≤ 2*(Rows a n (p-1) b).card + 6 := by
      rcases full with full|full
      · exact (two_rows h full hp stock high).2
      exact (two_rows h full stock hp high).1
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n (p-1) b).card by omega)
    obtain ⟨act2,le⟩ := mem_filter.mp ht
    have upper : t ≤ z := le_max' A t (mem_filter.mpr ⟨act2,by omega⟩)
    omega
  let P := Pool u (2*u) \ (D ∪ Y)
  have many : 7 ≤ P.card := by
    have := card_le_card (inter_subset_right :
      Pool u (2*u) ∩ (D ∪ Y) ⊆ D ∪ Y)
    have := card_sdiff_add_card_inter (Pool u (2*u)) (D ∪ Y)
    have := card_union_le D Y
    unfold P
    omega
  have bc : m ≤ b := by unfold m; omega
  have sub : ∀ p ∈ P, 301 ≤ p ∧ p < z ∧ p.Prime ∧ p ∉ S := by
    intro p h
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    obtain ⟨win,pr⟩ := mem_filter.mp mem
    have up := (mem_Ioo.mp win).1
    have miss : p ∉ S := fun e =>
      out (mem_union_right _ (mem_filter.mpr ⟨e,up⟩))
    have le : p ≤ z := le_of_not_gt fun gt =>
      out (mem_union_left _ (mem_filter.mpr ⟨mem,gt⟩))
    have lt : p < z := lt_of_le_of_ne le fun e => miss (e.symm ▸ nested bc act)
    exact ⟨by omega,lt,pr,miss⟩
  have cap := hp.cap
  have cost := multi_row h bc (fun x hx =>
    (top x hx).trans (by unfold m; omega)) act (by omega) many sub
  have den : 1800*(b-m) ≤ 10000*((shared m b z).card+127) :=
    narrow_count (by
      have up : u+1 ≤ z := (mem_filter.mp (max'_mem A neA)).2
      omega)
      ((top z (nested bc act)).le.trans (by decide)) (by unfold m; omega) bc
  change (Active a n m).card ≤ u+35 at few
  unfold m at *
  omega
set_option maxHeartbeats 900000 in
theorem force_end (hu : 301 ≤ u) (su : u ≤ 400)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : 48 ≤ (Pool u (2*u)).card)
    (pt : 6 ≤ (Pool ((194*v+99)/100) (2*v)).card)
    (pr : 180 ≤ (Pool u 1650).card) : False := by
  classical
  let H := 2^52
  have he : H ≤ v^(4+1) := le_trans (by decide : H ≤ 25000^5)
    (Nat.pow_le_pow_left lo _)
  have hf : H ≤ u^(7+1) := le_trans (by decide : H ≤ 301^8)
    (Nat.pow_le_pow_left hu _)
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 301^2) (Nat.pow_le_pow_left hu _)
  obtain ⟨b,hp,bv,lp⟩ := reserve_cut (by omega : 1 < v) le_rfl he
    (by
      have sub : Pool ((194*v+99)/100) (2*v) ⊆ Pool v (2*v) :=
        filter_subset_filter _ (Ioo_subset_Ioo (by omega) le_rfl)
      exact lt_of_lt_of_le (by omega) (card_le_card sub))
  obtain ⟨c,hq,cu,lq⟩ := reserve_cut (by omega : 1 < u) le_rfl hf
    (by omega : 7 < (Pool u (2*u)).card)
  have wide : 194*v ≤ 100*b := by
    by_contra! short
    have sub : Pool ((194*v+99)/100) (2*v) ⊆
        Pool v (2*v) \ Pool v b := by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,r⟩,pz⟩,fun h =>
          (mem_Ioo.mp (mem_filter.mp h).1).2.not_ge (by omega)⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (pool_sub bv.le (v := v))
    omega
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
  have init := unrestricted h (by omega) (by omega) (by omega) hi cp fr
  have high (i : ℕ) (ei : i ≤ n) : a i < H := by
    have := reach_bound h (v+36*v/100) 7650 (by omega) (by omega)
      init i ei
    unfold H
    omega
  have nu : a n ≠ u := by
    rcases full with full|full <;> have := full.1 <;> omega
  have nv : a n ≠ v := by
    intro eq
    rcases full with full|full
    · obtain ⟨i,hi,edge⟩ := full.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact fr ⟨i,hi,reversed edge⟩
    have := full.1
    omega
  have sizes : (Pool v (2*v)).card ≤ 2*(Rows a n v c).card + 4 ∧
      (Pool u (2*u)).card ≤ 2*(Rows a n u b).card + 7 := by
    rcases full with full|full
    · exact two_rows h full hp hq high
    exact (two_rows h full hq hp high).symm
  let R := (Pool u 1650).filter v.Coprime
  have loss := prime_loss hq.big (show 0 < v by omega)
    hg (s := Pool u 1650) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1.le,pz⟩)
  have eq : R.card+_ = (Pool u 1650).card :=
    card_filter_add_card_filter_not (s := Pool u 1650) v.Coprime
  have large : 21 ≤ (Rows a n u b).card := by omega
  have hf6 : H ≤ u^(6+1) := le_trans (by decide : H ≤ 301^7)
    (Nat.pow_le_pow_left hu _)
  have count := force_rows h lo hu su hp high hf6 full wide init hi large pu
  let m := (1675*v+999)/1000
  apply mesh_rows h hu (by omega) lo hi cp fr wide bv.le large
  apply le_trans (b := v+u+m+2) _ (by unfold m; omega)
  refine mesh_grid h hq.big (by omega) (by unfold m; omega : v < m)
    cp fr nu nv (q := R) ?_ high hf hg lo su (by unfold m; omega)
    (by unfold m; omega) hu (by omega) count ?_
  swap
  · intro t ht
    have small := init t (nested (by omega) (mem_filter.mp ht).1)
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp (mem_filter.mp ht).1
    exact ⟨h.pos _,small⟩
  intro z hz
  obtain ⟨hz,co⟩ := mem_filter.mp hz
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  obtain ⟨l,r⟩ := mem_Ioo.mp hz
  exact ⟨l,r,by omega,pz,co.symm⟩
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem many_both {a : ℕ → ℕ} {n u v d : ℕ}
    (hu : 301 ≤ u) (su : u ≤ 400)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  force_end hu su lo hi bl (mesh_prime hu su) (quota8 (by omega) hi)
    (fork_more su)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
def kz40 :
    PLift (forkTest 800 400 41 4 88 173 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem ForceMore {u : ℕ} (hu : u ≤ 400) : 173 ≤ (Pool u 1600).card := by
  have := fork_use kz40.down
    (le_refl 800) hu
  simpa using this
set_option maxHeartbeats 900000 in
def kz41 :
    PLift (forkTest 291 306 25 1 10 44 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz42 :
    PLift (forkTest 307 346 25 1 6 44 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz43 :
    PLift (forkTest 347 400 27 1 19 44 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem ForcePrime {v : ℕ} (lo : 291 ≤ v) (hi : v ≤ 400) :
    44 ≤ (Pool v (2*v)).card := by
  by_cases h1 : v ≤ 306
  · have := fork_use kz41.down
      lo h1
    simpa using this
  by_cases h2 : v ≤ 346
  · have := fork_use kz42.down
      (Nat.lt_of_not_ge h1) h2
    simpa using this
  by_cases h3 : v ≤ 400
  · have := fork_use kz43.down
      (Nat.lt_of_not_ge h2) h3
    simpa using this
  exact (h3 hi).elim
end RatioBridge
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem ForceLower {P R Q Y : Finset ℕ} {F W : ℕ → ℕ}
    {u v b : ℕ} (lo : 35000 ≤ v) (us : u ≤ 400)
    (wide : 162*v ≤ 100*b) (top : 100*b ≤ 162*v+99) (pos : 291 ≤ u)
    (cov : ∀ p ∈ Ioo v b, u.Coprime p → p ∈ P ∪ R)
    (size : P.card ≤ v) (many : 60 ≤ Q.card) (rows : 38 ≤ Y.card)
    (small : ∀ t ∈ Y, 0 < t ∧ t < 7650)
    (exit : ∀ y ∈ Q, 0 < W y ∧ W y < u)
    (pr : ∀ y ∈ Q, u < y ∧ y.Prime)
    (lim : ∀ p ∈ P, 0 < F p ∧ F p < u^2) :
    v+u+b+2 <
      ((P ×ˢ Q).filter fun z =>
        (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2)).card +
      ((Y ×ˢ R).filter fun z => z.1.Coprime z.2).card := by
  classical
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq many
  let freq := fun t : ℕ => (R.filter t.Coprime).card
  obtain ⟨t,ht,best⟩ := exists_min_image Y freq
    (card_pos.mp (by omega))
  obtain ⟨tp,ts⟩ := small t ht
  let hit := fun p y => (F p).Coprime y ∧ p.Coprime (W y)
  let A := (P ×ˢ Q).filter fun z => hit z.1 z.2
  let B := (Y ×ˢ R).filter fun z => z.1.Coprime z.2
  have bill : 38*freq t ≤ B.card := by
    have le := sum_le_sum best
    rw [sum_const,smul_eq_mul] at le
    refine (Nat.mul_le_mul_right _ rows).trans ?_
    simpa only [B,freq,card_filter,sum_product] using le
  let miss := fun p y => ¬ (F p).Coprime y
  have per (y : ℕ) (hy : y ∈ S) :
      866*v/10000 ≤ freq t + (P.filter (fun p => hit p y)).card +
        (P.filter (fun p => miss p y)).card := by
    obtain ⟨wp,ws⟩ := exit y (sub hy)
    let d := u*t*W y
    have low : d ≤ 2400000000 :=
      (Nat.mul_le_mul (Nat.mul_le_mul us ts.le)
        (ws.le.trans us)).trans (by decide)
    have den := RatioSieve.sharp9_count
      (Nat.mul_pos (Nat.mul_pos (by omega) tp) wp : 0 < d) low
      (by omega : v ≤ b-1)
    have cover : (Ioc v (b-1)).filter (fun z => d.Coprime z) ⊆
        R.filter t.Coprime ∪
        P.filter (fun p => hit p y) ∪ P.filter (fun p => miss p y) := by
      intro p hp
      obtain ⟨hp,co⟩ := mem_filter.mp hp
      obtain ⟨l,r⟩ := mem_Ioc.mp hp
      obtain ⟨c,w⟩ := Nat.coprime_mul_iff_left.mp co
      obtain ⟨a,e⟩ := Nat.coprime_mul_iff_left.mp c
      rcases mem_union.mp (cov p (mem_Ioo.mpr ⟨l,by omega⟩) a) with m|m
      · by_cases h : (F p).Coprime y
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨m,h,w.symm⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,e⟩))
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    unfold d at bound
    unfold freq
    omega
  have costs := sum_le_sum per
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,num] at costs
  have lost : (∑ y ∈ S, (P.filter (fun p => miss p y)).card) ≤ v := by
    have per' (p : ℕ) (hp : p ∈ P) : (S.filter (miss p)).card ≤ 1 :=
      prime_loss (by omega : 1 < u) (lim p hp).1 (lim p hp).2
        (fun y hy => ⟨(pr y (sub hy)).1.le,(pr y (sub hy)).2⟩)
    have le := sum_le_sum per'
    rw [sum_const,smul_eq_mul,mul_one] at le
    simp only [card_filter] at le ⊢
    rw [sum_comm]
    exact le.trans size
  have ok : (∑ y ∈ S, (P.filter (fun p => hit p y)).card) ≤ A.card := by
    have le : (S ×ˢ P).filter (fun z => hit z.2 z.1) ⊆
        (Q ×ˢ P).filter (fun z => hit z.2 z.1) :=
      filter_subset_filter _ (product_subset_product sub (Subset.refl _))
    have up := card_le_card le
    simp only [A,card_filter,sum_product] at up ⊢
    conv_rhs => rw [sum_comm]
    exact up
  change v+u+b+2 < A.card+B.card
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem ForceGrid (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p ≤ v ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (hf : H ≤ u^(7+1))
    (hg : v < u^2) (lo : 35000 ≤ v) (us : u ≤ 400)
    (wide : 162*v ≤ 100*b) (top : 100*b ≤ 162*v+99) (pos : 291 ≤ u)
    (many : 172 ≤ q.card) (rows : 38 ≤ (Rows a n u b).card)
    (small : ∀ t ∈ Rows a n u b, 0 < t ∧ t < 7650) :
    (Rows a n v c).card*105 ≤ v+u+b+2 := by
  let s := (Ioo v b).filter u.Coprime
  have hp (p : ℕ) (m : p ∈ s) : v < p ∧ p < b ∧ u.Coprime p := by
    obtain ⟨mem,cp⟩ := mem_filter.mp m
    exact ⟨(mem_Ioo.mp mem).1,(mem_Ioo.mp mem).2,cp⟩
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
  let W := fun r => a (y r+2)
  let G := (P ×ˢ Q).filter (fun z =>
    (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2))
  let D := fun z : ℕ × ℕ => (x z.1,y z.2)
  let E := ((Rows a n v c) ×ˢ S).filter (fun z => z.1.Coprime z.2)
  let T := ((Rows a n u b) ×ˢ R).filter (fun z => z.1.Coprime z.2)
  have hxg (z : ℕ × ℕ) (hz : z ∈ G) : (a (D z).1,a (D z).2) = z := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hz).1
    exact Prod.ext (ex _ l) (ey _ r)
  have inj : Set.InjOn D G := by
    intro z hz w hw eq
    rw [← hxg z hz,← hxg w hw,eq]
  have paid := combined_budget h uv (G.image D) (by
    intro z hz
    obtain ⟨z,hgz,rfl⟩ := mem_image.mp hz
    obtain ⟨hz,co⟩ := mem_filter.mp hgz
    obtain ⟨l,r⟩ := mem_product.mp hz
    refine ⟨hx _ l,hy _ r,?_,?_⟩
    · change (a (x z.1)).Coprime (a (y z.2+2))
      rw [ex _ l]
      exact co.2
    change (a (y z.2)).Coprime (F z.1)
    rw [ey _ r]
    exact co.1.symm) vb (by omega) E (by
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
      exact ⟨a2,lo.le,lt,pr.symm,miss,
        co,i,hi,eq,lt.trans_le ge⟩)
  rw [card_image_of_injOn inj] at paid
  have ee : (Rows a n v c).card*(S.card-7) ≤ E.card := by
    apply grid_lower (F := id) hu
    · intro p h
      have z := hq p (mem_filter.mp h).1
      exact ⟨z.1,z.2.2.2.1⟩
    intro i hi
    obtain ⟨j,hj,e,_⟩ := mem_active.mp (mem_filter.mp hi).1
    rw [← e]
    exact ⟨h.pos _,(high j hj.le).trans_le hf⟩
  have qs : Q.card+S.card = q.card :=
    card_filter_add_card_filter_not (fun p => Spent a n p v)
  by_cases big : 60 ≤ Q.card
  · have cost : v+u+b+2 < G.card+T.card := by
      refine ForceLower lo us wide top pos ?_ ?_ big rows small ?_ ?_ ?_
      · intro p z hp
        have mem : p ∈ s := mem_filter.mpr ⟨z,hp⟩
        by_cases sp : Spent a n p u
        · exact mem_union_left _ (mem_filter.mpr ⟨mem,sp⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem,sp⟩)
      · apply (card_filter_le _ _).trans
        apply (card_filter_le _ _).trans
        rw [Nat.card_Ioo]
        omega
      · exact fun r hr => ⟨h.pos _,(hy _ hr).2.2.2⟩
      · intro r hr
        have z := hq _ (mem_filter.mp hr).1
        exact ⟨z.1,z.2.2.2.1⟩
      exact fun p hp => ⟨h.pos _,(hx _ hp).2.2.2.trans hg⟩
    omega
  have := Nat.mul_le_mul_left (Rows a n v c).card
    (show 105 ≤ S.card-7 by omega)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
set_option maxHeartbeats 900000 in
theorem lift_row (h : Trail a n) (bc : b ≤ c)
    (below : ∀ x ∈ Active a n b, x < b) (ht : t ∈ Active a n c)
    (hy : 0 < y) (lt : y < t)
    (rich : (shared b c t).card + 4*((Active a n b).card+1) <
      2*(shared b c (t*y)).card) : y ∈ Active a n b := by
  by_contra miss
  let s := Active a n b
  let xs := shared b c t ∩ Active a n t
  let ys := shared b c (t*y)
  have cost : (shared b c t).card ≤ 2*(xs.card+s.card+1) :=
    local_returns h bc below ht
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
variable {n v u t p d : ℕ} {a : ℕ → ℕ}
set_option maxHeartbeats 900000 in
theorem force_lift (h : Trail a n) (lo : 35000 ≤ v)
    (hu : 291 ≤ u) (us : u ≤ 400) (pr : p.Prime) (up : u < p)
    (top : ∀ x ∈ Active a n ((162*v+99)/100), x < 7650)
    (few : (Active a n ((162*v+99)/100)).card ≤ u+37)
    {M : ℕ} (wide : 194*v ≤ 100*M)
    (ht : t ∈ Active a n (M)) (pt : p ≤ t) :
    p ∈ Active a n ((162*v+99)/100) := by
  let b := (162*v+99)/100
  have bc : b ≤ M := by unfold b; omega
  rcases pt.eq_or_lt with e|lt
  · exact e.symm ▸ nested bc ht
  refine lift_row h bc (fun x hx => (top x hx).trans (by omega))
    ht pr.pos lt ?_
  let s := shared b (M) t
  let r := shared b (M) (t*p)
  let z := s \ r
  have div (x : ℕ) (hx : x ∈ z) : p ∣ x := by
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hx
    obtain ⟨mem,cp⟩ := mem_filter.mp mem
    by_contra no
    exact miss (mem_filter.mpr ⟨mem,Nat.coprime_mul_iff_left.mpr
      ⟨cp,pr.coprime_iff_not_dvd.mpr no⟩⟩)
  have span := Nat.div_le_div_right bc (c := p)
  have size : z.card ≤ (M)/p-b/p+1 := by
    have count : (Icc (b/p) (M/p)).card ≤ (M)/p-b/p+1 := by
      rw [Nat.card_Icc]; omega
    refine le_trans ?_ count
    apply card_le_card_of_injOn (fun x => x/p)
    · intro x hx
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hx).1).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right l,Nat.div_le_div_right r.le⟩
    intro x hx y hy eq
    change x/p = y/p at eq
    rw [← Nat.div_mul_cancel (div x hx),eq,Nat.div_mul_cancel (div y hy)]
  have many : 1800*(M-b) ≤ 10000*(s.card+127) :=
    narrow_count (by omega) ((top t (nested bc ht)).le.trans (by decide))
      (by unfold b; omega) bc
  have width : (M/p-b/p)*p ≤ M-b+p := by
    rw [Nat.sub_mul]
    have := Nat.div_mul_le_self (M) p
    have := (Nat.div_lt_iff_lt_mul pr.pos).mp (Nat.lt_succ_self (b/p))
    rw [Nat.succ_mul] at this
    omega
  have net : s.card ≤ z.card+r.card := by
    have cover : s ⊆ z ∪ r := by
      intro x hx
      by_cases mem : x ∈ r
      · exact mem_union_right _ mem
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,mem⟩)
    exact (card_le_card cover).trans (card_union_le _ _)
  change s.card+4*((Active a n b).card+1) < 2*r.card
  change (Active a n b).card ≤ u+37 at few
  have xp : z.card ≤ (M-b)/291+2 := by
    have := Nat.mul_le_mul_left (M/p-b/p-1) (show 291 ≤ p by omega)
    rw [Nat.sub_mul _ 1 p,one_mul] at this
    omega
  unfold b at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem ForceRows (h : Trail a n) (hu : 291 ≤ u) (su : u ≤ 730)
    (lo : 35000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 194*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 19 ≤ (Rows a n u b).card)
    (few : (Rows a n v 1600).card*105 ≤ v+u+b+2) : False := by
  let k := v+36*v/100
  have init := unrestricted h (by omega) (by omega) (by omega) hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 1600 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 1600 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 1600 := by
    simpa using card_le_card (show Active a n k ⊆ range 1600 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1600) :
      50*v/1000+(1600+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 19 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (50*v/1000) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
set_option maxHeartbeats 900000 in
theorem ForceForce {a : ℕ → ℕ} {n u v b H : ℕ}
    (h : Trail a n) (lo : 35000 ≤ v)
    (hu : 291 ≤ u) (su : u ≤ 400)
    (hp : Stock (Pool v (2*v)) v b (2*v) H 4)
    (high : ∀ i ≤ n, a i < H) (hf : H ≤ u^(6+1))
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (wide : 194*v ≤ 100*b)
    (init : ∀ t ∈ Active a n (v+36*v/100), t < 7650)
    (pu : 44 ≤ (Pool u (2*u)).card) :
    38 ≤ (Rows a n u ((162*v+99)/100)).card := by
  classical
  let m := (162*v+99)/100
  let Y := Rows a n u m
  let S := Active a n m
  by_contra! bad
  change Y.card < 38 at bad
  have cover : S ⊆ Icc 1 u ∪ Y := by
    intro t ht
    rcases le_or_gt t u with le|gt
    · obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact mem_union_left _ (mem_Icc.mpr ⟨h.pos i,le⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
  have few : S.card ≤ u+37 := by
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  have top : ∀ t ∈ S, t < 7650 :=
    fun t ht => init t (nested (by unfold m; omega : v+36*v/100 ≤ m) ht)
  let D := Pool u (2*u) \ Y
  have many : 6 < D.card := by
    have := card_le_card (inter_subset_right : Pool u (2*u) ∩ Y ⊆ Y)
    have := card_sdiff_add_card_inter (Pool u (2*u)) Y
    unfold D
    omega
  have ne := card_pos.mp (Nat.zero_le 6 |>.trans_lt many)
  let p := D.min' ne
  have pm : p ∈ D := min'_mem D ne
  obtain ⟨mem,miss⟩ := mem_sdiff.mp pm
  obtain ⟨mem,pr⟩ := mem_filter.mp mem
  obtain ⟨up,pt⟩ := mem_Ioo.mp mem
  have stock : Stock D (p-1) p (2*u) H 6 := by
    refine ⟨?_,by omega,pt.le,by omega,
      hf.trans (Nat.pow_le_pow_left (by omega) _),?_⟩
    · intro q hq
      have ge : p ≤ q := min'_le _ _ hq
      obtain ⟨win,pq⟩ := mem_filter.mp (mem_sdiff.mp hq).1
      exact ⟨by omega,(mem_Ioo.mp win).2,pq⟩
    have sub : D ⊆ D.filter (p ≤ ·) := fun q hq =>
      mem_filter.mpr ⟨hq,min'_le _ _ hq⟩
    exact many.trans_le (card_le_card sub)
  have pay : D.card ≤ 2*(Rows a n (p-1) b).card + 6 := by
    rcases full with full|full
    · exact (two_rows h full hp stock high).2
    exact (two_rows h full stock hp high).1
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n (p-1) b).card by omega)
  obtain ⟨act,le⟩ := mem_filter.mp ht
  apply miss
  exact mem_filter.mpr
    ⟨force_lift h lo hu su pr up top few wide act (by omega),up⟩
set_option maxHeartbeats 900000 in
theorem ForceEnd (hu : 291 ≤ u) (su : u ≤ 400)
    (lo : 35000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : 44 ≤ (Pool u (2*u)).card)
    (pt : 6 ≤ (Pool ((194*v+99)/100) (2*v)).card)
    (pr : 173 ≤ (Pool u 1600).card) : False := by
  classical
  let H := 2^52
  have he : H ≤ v^(4+1) := le_trans (by decide : H ≤ 35000^5)
    (Nat.pow_le_pow_left lo _)
  have hf : H ≤ u^(7+1) := le_trans (by decide : H ≤ 291^8)
    (Nat.pow_le_pow_left hu _)
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 291^2) (Nat.pow_le_pow_left hu _)
  obtain ⟨b,hp,bv,lp⟩ := reserve_cut (by omega : 1 < v) le_rfl he
    (by
      have sub : Pool ((194*v+99)/100) (2*v) ⊆ Pool v (2*v) :=
        filter_subset_filter _ (Ioo_subset_Ioo (by omega) le_rfl)
      exact lt_of_lt_of_le (by omega) (card_le_card sub))
  obtain ⟨c,hq,cu,lq⟩ := reserve_cut (by omega : 1 < u) le_rfl hf
    (by omega : 7 < (Pool u (2*u)).card)
  have wide : 194*v ≤ 100*b := by
    by_contra! short
    have sub : Pool ((194*v+99)/100) (2*v) ⊆
        Pool v (2*v) \ Pool v b := by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,r⟩,pz⟩,fun h =>
          (mem_Ioo.mp (mem_filter.mp h).1).2.not_ge (by omega)⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (pool_sub bv.le (v := v))
    omega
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
  have init := unrestricted h (by omega) (by omega) (by omega) hi cp fr
  have high (i : ℕ) (ei : i ≤ n) : a i < H := by
    have := reach_bound h (v+36*v/100) 7650 (by omega) (by omega)
      init i ei
    unfold H
    omega
  have nu : a n ≠ u := by
    rcases full with full|full <;> have := full.1 <;> omega
  have nv : a n ≠ v := by
    intro eq
    rcases full with full|full
    · obtain ⟨i,hi,edge⟩ := full.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact fr ⟨i,hi,reversed edge⟩
    have := full.1
    omega
  have sizes : (Pool v (2*v)).card ≤ 2*(Rows a n v c).card + 4 ∧
      (Pool u (2*u)).card ≤ 2*(Rows a n u b).card + 7 := by
    rcases full with full|full
    · exact two_rows h full hp hq high
    exact (two_rows h full hq hp high).symm
  let R := (Pool u 1600).filter v.Coprime
  have loss := prime_loss hq.big (show 0 < v by omega)
    hg (s := Pool u 1600) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1.le,pz⟩)
  have eq : R.card+_ = (Pool u 1600).card :=
    card_filter_add_card_filter_not (s := Pool u 1600) v.Coprime
  have large : 19 ≤ (Rows a n u b).card := by omega
  have hf6 : H ≤ u^(6+1) := le_trans (by decide : H ≤ 291^7)
    (Nat.pow_le_pow_left hu _)
  have count := ForceForce h lo hu su hp high hf6 full wide init pu
  let m := (162*v+99)/100
  apply ForceRows h hu (by omega) lo hi cp fr wide bv.le large
  apply le_trans (b := v+u+m+2) _ (by unfold m; omega)
  refine ForceGrid h hq.big (by omega) (by unfold m; omega : v < m)
    cp fr nu nv (q := R) ?_ high hf hg lo su (by unfold m; omega)
    (by unfold m; omega) hu (by omega) count ?_
  swap
  · intro t ht
    have small := init t (nested (by omega) (mem_filter.mp ht).1)
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp (mem_filter.mp ht).1
    exact ⟨h.pos _,small⟩
  intro z hz
  obtain ⟨hz,co⟩ := mem_filter.mp hz
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  obtain ⟨l,r⟩ := mem_Ioo.mp hz
  exact ⟨l,r,by omega,pz,co.symm⟩
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem force_both {a : ℕ → ℕ} {n u v d : ℕ}
    (hu : 291 ≤ u) (su : u ≤ 400)
    (lo : 35000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  ForceEnd hu su lo hi bl (ForcePrime hu su) (quota8 (by omega) hi)
    (ForceMore su)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
def kz44 :
    PLift (forkTest 900 550 43 4 113 177 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem MeshMore {u : ℕ} (hu : u ≤ 550) : 177 ≤ (Pool u 1800).card := by
  have := fork_use kz44.down
    (le_refl 900) hu
  simpa using this
set_option maxHeartbeats 900000 in
def kz45 :
    PLift (forkTest 400 408 29 1 68 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz46 :
    PLift (forkTest 409 420 29 1 71 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz47 :
    PLift (forkTest 421 448 30 1 69 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz48 :
    PLift (forkTest 449 498 30 1 72 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz49 :
    PLift (forkTest 499 550 32 1 96 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem MeshPrime {v : ℕ} (lo : 400 ≤ v) (hi : v ≤ 550) :
    60 ≤ (Pool v (2*v)).card := by
  by_cases h1 : v ≤ 408
  · have := fork_use kz45.down
      lo h1
    simpa using this
  by_cases h2 : v ≤ 420
  · have := fork_use kz46.down
      (Nat.lt_of_not_ge h1) h2
    simpa using this
  by_cases h3 : v ≤ 448
  · have := fork_use kz47.down
      (Nat.lt_of_not_ge h2) h3
    simpa using this
  by_cases h4 : v ≤ 498
  · have := fork_use kz48.down
      (Nat.lt_of_not_ge h3) h4
    simpa using this
  by_cases h5 : v ≤ 550
  · have := fork_use kz49.down
      (Nat.lt_of_not_ge h4) h5
    simpa using this
  exact (h5 hi).elim
end RatioBridge
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem MeshLower {P R Q Y : Finset ℕ} {F W : ℕ → ℕ}
    {u v b : ℕ} (lo : 25000 ≤ v) (us : u ≤ 550)
    (wide : 194*v ≤ 100*b) (top : b ≤ 2*v) (pos : 400 ≤ u)
    (cov : ∀ p ∈ Ioo v b, u.Coprime p → p ∈ P ∪ R)
    (size : P.card ≤ v) (many : 60 ≤ Q.card) (rows : 27 ≤ Y.card)
    (small : ∀ t ∈ Y, 0 < t ∧ t < 7650)
    (exit : ∀ y ∈ Q, 0 < W y ∧ W y < u)
    (pr : ∀ y ∈ Q, u < y ∧ y.Prime)
    (lim : ∀ p ∈ P, 0 < F p ∧ F p < u^2) :
    v+u+b+2 <
      ((P ×ˢ Q).filter fun z =>
        (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2)).card +
      ((Y ×ˢ R).filter fun z => z.1.Coprime z.2).card := by
  classical
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq many
  let freq := fun t : ℕ => (R.filter t.Coprime).card
  obtain ⟨t,ht,best⟩ := exists_min_image Y freq
    (card_pos.mp (by omega))
  obtain ⟨tp,ts⟩ := small t ht
  let hit := fun p y => (F p).Coprime y ∧ p.Coprime (W y)
  let A := (P ×ˢ Q).filter fun z => hit z.1 z.2
  let B := (Y ×ˢ R).filter fun z => z.1.Coprime z.2
  have bill : 27*freq t ≤ B.card := by
    have le := sum_le_sum best
    rw [sum_const,smul_eq_mul] at le
    refine (Nat.mul_le_mul_right _ rows).trans ?_
    simpa only [B,freq,card_filter,sum_product] using le
  let miss := fun p y => ¬ (F p).Coprime y
  have per (y : ℕ) (hy : y ∈ S) :
      133*v/1000 ≤ freq t + (P.filter (fun p => hit p y)).card +
        (P.filter (fun p => miss p y)).card := by
    obtain ⟨wp,ws⟩ := exit y (sub hy)
    let d := u*t*W y
    have low : d ≤ 2400000000 :=
      (Nat.mul_le_mul (Nat.mul_le_mul us ts.le)
        (ws.le.trans us)).trans (by decide)
    have den := RatioSieve.sharp9_count
      (Nat.mul_pos (Nat.mul_pos (by omega) tp) wp : 0 < d) low
      (by omega : v ≤ b-1)
    have cover : (Ioc v (b-1)).filter (fun z => d.Coprime z) ⊆
        R.filter t.Coprime ∪
        P.filter (fun p => hit p y) ∪ P.filter (fun p => miss p y) := by
      intro p hp
      obtain ⟨hp,co⟩ := mem_filter.mp hp
      obtain ⟨l,r⟩ := mem_Ioc.mp hp
      obtain ⟨c,w⟩ := Nat.coprime_mul_iff_left.mp co
      obtain ⟨a,e⟩ := Nat.coprime_mul_iff_left.mp c
      rcases mem_union.mp (cov p (mem_Ioo.mpr ⟨l,by omega⟩) a) with m|m
      · by_cases h : (F p).Coprime y
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨m,h,w.symm⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,e⟩))
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    unfold d at bound
    unfold freq
    omega
  have costs := sum_le_sum per
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,num] at costs
  have lost : (∑ y ∈ S, (P.filter (fun p => miss p y)).card) ≤ v := by
    have per' (p : ℕ) (hp : p ∈ P) : (S.filter (miss p)).card ≤ 1 :=
      prime_loss (by omega : 1 < u) (lim p hp).1 (lim p hp).2
        (fun y hy => ⟨(pr y (sub hy)).1.le,(pr y (sub hy)).2⟩)
    have le := sum_le_sum per'
    rw [sum_const,smul_eq_mul,mul_one] at le
    simp only [card_filter] at le ⊢
    rw [sum_comm]
    exact le.trans size
  have ok : (∑ y ∈ S, (P.filter (fun p => hit p y)).card) ≤ A.card := by
    have le : (S ×ˢ P).filter (fun z => hit z.2 z.1) ⊆
        (Q ×ˢ P).filter (fun z => hit z.2 z.1) :=
      filter_subset_filter _ (product_subset_product sub (Subset.refl _))
    have up := card_le_card le
    simp only [A,card_filter,sum_product] at up ⊢
    conv_rhs => rw [sum_comm]
    exact up
  change v+u+b+2 < A.card+B.card
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem MeshGrid (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p ≤ v ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (hf : H ≤ u^(7+1))
    (hg : v < u^2) (lo : 25000 ≤ v) (us : u ≤ 550)
    (wide : 194*v ≤ 100*b) (top : b ≤ 2*v) (pos : 400 ≤ u)
    (many : 176 ≤ q.card) (rows : 27 ≤ (Rows a n u b).card)
    (small : ∀ t ∈ Rows a n u b, 0 < t ∧ t < 7650) :
    (Rows a n v c).card*105 ≤ v+u+b+2 := by
  let s := (Ioo v b).filter u.Coprime
  have hp (p : ℕ) (m : p ∈ s) : v < p ∧ p < b ∧ u.Coprime p := by
    obtain ⟨mem,cp⟩ := mem_filter.mp m
    exact ⟨(mem_Ioo.mp mem).1,(mem_Ioo.mp mem).2,cp⟩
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
  let W := fun r => a (y r+2)
  let G := (P ×ˢ Q).filter (fun z =>
    (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2))
  let D := fun z : ℕ × ℕ => (x z.1,y z.2)
  let E := ((Rows a n v c) ×ˢ S).filter (fun z => z.1.Coprime z.2)
  let T := ((Rows a n u b) ×ˢ R).filter (fun z => z.1.Coprime z.2)
  have hxg (z : ℕ × ℕ) (hz : z ∈ G) : (a (D z).1,a (D z).2) = z := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hz).1
    exact Prod.ext (ex _ l) (ey _ r)
  have inj : Set.InjOn D G := by
    intro z hz w hw eq
    rw [← hxg z hz,← hxg w hw,eq]
  have paid := combined_budget h uv (G.image D) (by
    intro z hz
    obtain ⟨z,hgz,rfl⟩ := mem_image.mp hz
    obtain ⟨hz,co⟩ := mem_filter.mp hgz
    obtain ⟨l,r⟩ := mem_product.mp hz
    refine ⟨hx _ l,hy _ r,?_,?_⟩
    · change (a (x z.1)).Coprime (a (y z.2+2))
      rw [ex _ l]
      exact co.2
    change (a (y z.2)).Coprime (F z.1)
    rw [ey _ r]
    exact co.1.symm) vb (by omega) E (by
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
      exact ⟨a2,lo.le,lt,pr.symm,miss,
        co,i,hi,eq,lt.trans_le ge⟩)
  rw [card_image_of_injOn inj] at paid
  have ee : (Rows a n v c).card*(S.card-7) ≤ E.card := by
    apply grid_lower (F := id) hu
    · intro p h
      have z := hq p (mem_filter.mp h).1
      exact ⟨z.1,z.2.2.2.1⟩
    intro i hi
    obtain ⟨j,hj,e,_⟩ := mem_active.mp (mem_filter.mp hi).1
    rw [← e]
    exact ⟨h.pos _,(high j hj.le).trans_le hf⟩
  have qs : Q.card+S.card = q.card :=
    card_filter_add_card_filter_not (fun p => Spent a n p v)
  by_cases big : 60 ≤ Q.card
  · have cost : v+u+b+2 < G.card+T.card := by
      refine MeshLower lo us wide top pos ?_ ?_ big rows small ?_ ?_ ?_
      · intro p z hp
        have mem : p ∈ s := mem_filter.mpr ⟨z,hp⟩
        by_cases sp : Spent a n p u
        · exact mem_union_left _ (mem_filter.mpr ⟨mem,sp⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem,sp⟩)
      · apply (card_filter_le _ _).trans
        apply (card_filter_le _ _).trans
        rw [Nat.card_Ioo]
        omega
      · exact fun r hr => ⟨h.pos _,(hy _ hr).2.2.2⟩
      · intro r hr
        have z := hq _ (mem_filter.mp hr).1
        exact ⟨z.1,z.2.2.2.1⟩
      exact fun p hp => ⟨h.pos _,(hx _ hp).2.2.2.trans hg⟩
    omega
  have := Nat.mul_le_mul_left (Rows a n v c).card
    (show 105 ≤ S.card-7 by omega)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem MeshRows (h : Trail a n) (hu : 400 ≤ u) (su : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 194*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 27 ≤ (Rows a n u b).card)
    (few : (Rows a n v 1800).card*105 ≤ v+u+b+2) : False := by
  let k := v+36*v/100
  have init := unrestricted h (by omega) (by omega) lo hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 1800 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 1800 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 1800 := by
    simpa using card_le_card (show Active a n k ⊆ range 1800 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1800) :
      27*v/1000+(1800+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 27 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (27*v/1000) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
set_option maxHeartbeats 900000 in
theorem mesh_end (hu : 400 ≤ u) (su : u ≤ 550)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : 60 ≤ (Pool u (2*u)).card)
    (pt : 6 ≤ (Pool ((194*v+99)/100) (2*v)).card)
    (pr : 177 ≤ (Pool u 1800).card) : False := by
  classical
  let H := 2^52
  have he : H ≤ v^(4+1) := le_trans (by decide : H ≤ 25000^5)
    (Nat.pow_le_pow_left lo _)
  have hf : H ≤ u^(7+1) := le_trans (by decide : H ≤ 400^8)
    (Nat.pow_le_pow_left hu _)
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 400^2) (Nat.pow_le_pow_left hu _)
  obtain ⟨b,hp,bv,lp⟩ := reserve_cut (by omega : 1 < v) le_rfl he
    (by
      have sub : Pool ((194*v+99)/100) (2*v) ⊆ Pool v (2*v) :=
        filter_subset_filter _ (Ioo_subset_Ioo (by omega) le_rfl)
      exact lt_of_lt_of_le (by omega) (card_le_card sub))
  obtain ⟨c,hq,cu,lq⟩ := reserve_cut (by omega : 1 < u) le_rfl hf
    (by omega : 7 < (Pool u (2*u)).card)
  have wide : 194*v ≤ 100*b := by
    by_contra! short
    have sub : Pool ((194*v+99)/100) (2*v) ⊆
        Pool v (2*v) \ Pool v b := by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,r⟩,pz⟩,fun h =>
          (mem_Ioo.mp (mem_filter.mp h).1).2.not_ge (by omega)⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (pool_sub bv.le (v := v))
    omega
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
  have init := unrestricted h (by omega) (by omega) lo hi cp fr
  have high (i : ℕ) (ei : i ≤ n) : a i < H := by
    have := reach_bound h (v+36*v/100) 7650 (by omega) (by omega)
      init i ei
    unfold H
    omega
  have nu : a n ≠ u := by
    rcases full with full|full <;> have := full.1 <;> omega
  have nv : a n ≠ v := by
    intro eq
    rcases full with full|full
    · obtain ⟨i,hi,edge⟩ := full.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact fr ⟨i,hi,reversed edge⟩
    have := full.1
    omega
  have sizes : (Pool v (2*v)).card ≤ 2*(Rows a n v c).card + 4 ∧
      (Pool u (2*u)).card ≤ 2*(Rows a n u b).card + 7 := by
    rcases full with full|full
    · exact two_rows h full hp hq high
    exact (two_rows h full hq hp high).symm
  let R := (Pool u 1800).filter v.Coprime
  have loss := prime_loss hq.big (show 0 < v by omega)
    hg (s := Pool u 1800) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1.le,pz⟩)
  have eq : R.card+_ = (Pool u 1800).card :=
    card_filter_add_card_filter_not (s := Pool u 1800) v.Coprime
  have large : 27 ≤ (Rows a n u b).card := by omega
  apply MeshRows h hu (by omega) lo hi cp fr wide bv.le large
  refine MeshGrid h hq.big (by omega) hp.width cp fr nu nv
    (q := R) ?_ high hf hg lo su wide bv.le hu (by omega) large ?_
  swap
  · intro t ht
    have small := init t (nested (by omega) (mem_filter.mp ht).1)
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp (mem_filter.mp ht).1
    exact ⟨h.pos _,small⟩
  intro z hz
  obtain ⟨hz,co⟩ := mem_filter.mp hz
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  obtain ⟨l,r⟩ := mem_Ioo.mp hz
  exact ⟨l,r,by omega,pz,co.symm⟩
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem mesh_both {a : ℕ → ℕ} {n u v d : ℕ}
    (hu : 400 ≤ u) (su : u ≤ 550)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  mesh_end hu su lo hi bl (MeshPrime hu su) (quota8 lo hi) (MeshMore su)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
def kz50 :
    PLift (forkTest 775 300 41 4 113 180 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem SelectMore {u : ℕ} (hu : u ≤ 300) : 180 ≤ (Pool u 1550).card := by
  have := fork_use kz50.down
    (le_refl 775) hu
  simpa using this
set_option maxHeartbeats 900000 in
def kz51 :
    PLift (forkTest 231 232 22 0 115 39 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz52 :
    PLift (forkTest 233 238 22 0 114 39 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz53 :
    PLift (forkTest 239 240 22 0 119 39 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz54 :
    PLift (forkTest 241 250 22 0 116 39 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz55 :
    PLift (forkTest 251 268 23 0 117 39 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz56 :
    PLift (forkTest 269 282 24 1 0 39 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz57 :
    PLift (forkTest 283 300 24 1 5 39 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem SelectPrime {v : ℕ} (lo : 231 ≤ v) (hi : v ≤ 300) :
    39 ≤ (Pool v (2*v)).card := by
  by_cases h1 : v ≤ 232
  · have := fork_use kz51.down
      lo h1
    simpa using this
  by_cases h2 : v ≤ 238
  · have := fork_use kz52.down
      (Nat.lt_of_not_ge h1) h2
    simpa using this
  by_cases h3 : v ≤ 240
  · have := fork_use kz53.down
      (Nat.lt_of_not_ge h2) h3
    simpa using this
  by_cases h4 : v ≤ 250
  · have := fork_use kz54.down
      (Nat.lt_of_not_ge h3) h4
    simpa using this
  by_cases h5 : v ≤ 268
  · have := fork_use kz55.down
      (Nat.lt_of_not_ge h4) h5
    simpa using this
  by_cases h6 : v ≤ 282
  · have := fork_use kz56.down
      (Nat.lt_of_not_ge h5) h6
    simpa using this
  by_cases h7 : v ≤ 300
  · have := fork_use kz57.down
      (Nat.lt_of_not_ge h6) h7
    simpa using this
  exact (h7 hi).elim
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
set_option maxHeartbeats 900000 in
theorem count7 {w a b : ℕ} (hw : 0 < w) (size : w.primeFactors.card ≤ 7)
    (hab : a ≤ b) :
    1800*(b-a) ≤ 10000*(((Ioc a b).filter fun z => w.Coprime z).card+127) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have le := (abs_le.mp (discrepancy prime hab)).1
  rw [coprime_set hw] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := mul_le_mul_of_nonneg_left (sharp prime size)
    (show 0 ≤ (b:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast hab))
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_mul,Nat.cast_add]
  push_cast
  linarith
end RatioSieve
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem SelectLower {P R Q Y : Finset ℕ} {F W : ℕ → ℕ}
    {u v b : ℕ} (lo : 25000 ≤ v) (us : u ≤ 300)
    (wide : 1690*v ≤ 1000*b) (top : 1000*b ≤ 1690*v+999) (pos : 231 ≤ u)
    (cov : ∀ p ∈ Ioo v b, u.Coprime p → p ∈ P ∪ R)
    (size : P.card ≤ v) (many : 68 ≤ Q.card) (rows : 36 ≤ Y.card ∨
      27 ≤ (Y.filter Nat.Prime).card)
    (small : ∀ t ∈ Y, 0 < t ∧ t < 7650)
    (exit : ∀ y ∈ Q, 0 < W y ∧ W y < u)
    (pr : ∀ y ∈ Q, u < y ∧ y.Prime)
    (lim : ∀ p ∈ P, 0 < F p ∧ F p < u^2) :
    v+u+b+2 <
      ((P ×ˢ Q).filter fun z =>
        (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2)).card +
      ((Y ×ˢ R).filter fun z => z.1.Coprime z.2).card := by
  classical
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq many
  let freq := fun t : ℕ => (R.filter t.Coprime).card
  let B := (Y ×ˢ R).filter fun z => z.1.Coprime z.2
  have budget (Z : Finset ℕ) (subZ : Z ⊆ Y) (t : ℕ)
      (best : ∀ x ∈ Z, freq t ≤ freq x) : Z.card*freq t ≤ B.card := by
    have le := sum_le_sum best
    rw [sum_const,smul_eq_mul] at le
    have pay : Z.card*freq t ≤
        ((Z ×ˢ R).filter fun z => z.1.Coprime z.2).card := by
      simpa only [freq,card_filter,sum_product] using le
    exact pay.trans (card_le_card (filter_subset_filter _
      (product_subset_product subZ (Subset.refl _))))
  have pick : ∃ t ∈ Y, 36*freq t ≤ B.card ∨
      (27*freq t ≤ B.card ∧ t.Prime) := by
    rcases rows with big|big
    · obtain ⟨t,ht,best⟩ := exists_min_image Y freq (card_pos.mp (by omega))
      exact ⟨t,ht,.inl ((Nat.mul_le_mul_right _ big).trans
        (budget Y (Subset.refl _) t best))⟩
    obtain ⟨t,ht,best⟩ := exists_min_image (Y.filter Nat.Prime) freq
      (card_pos.mp (by omega))
    exact ⟨t,(mem_filter.mp ht).1,.inr ⟨(Nat.mul_le_mul_right _ big).trans
      (budget _ (filter_subset _ _) t best),(mem_filter.mp ht).2⟩⟩
  obtain ⟨t,ht,bill⟩ := pick
  let rate := if t.Prime then 1190 else 920
  obtain ⟨tp,ts⟩ := small t ht
  let hit := fun p y => (F p).Coprime y ∧ p.Coprime (W y)
  let A := (P ×ˢ Q).filter fun z => hit z.1 z.2
  let miss := fun p y => ¬ (F p).Coprime y
  have per (y : ℕ) (hy : y ∈ S) :
      rate*v/10000 ≤ freq t + (P.filter (fun p => hit p y)).card +
        (P.filter (fun p => miss p y)).card := by
    obtain ⟨wp,ws⟩ := exit y (sub hy)
    let d := u*t*W y
    have low : d ≤ 2400000000 :=
      (Nat.mul_le_mul (Nat.mul_le_mul us ts.le)
        (ws.le.trans us)).trans (by decide)
    have den := RatioSieve.sharp9_count
      (Nat.mul_pos (Nat.mul_pos (by omega) tp) wp : 0 < d) low
      (by omega : v ≤ b-1)
    have cover : (Ioc v (b-1)).filter (fun z => d.Coprime z) ⊆
        R.filter t.Coprime ∪
        P.filter (fun p => hit p y) ∪ P.filter (fun p => miss p y) := by
      intro p hp
      obtain ⟨hp,co⟩ := mem_filter.mp hp
      obtain ⟨l,r⟩ := mem_Ioc.mp hp
      obtain ⟨c,w⟩ := Nat.coprime_mul_iff_left.mp co
      obtain ⟨a,e⟩ := Nat.coprime_mul_iff_left.mp c
      rcases mem_union.mp (cov p (mem_Ioo.mpr ⟨l,by omega⟩) a) with m|m
      · by_cases h : (F p).Coprime y
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨m,h,w.symm⟩))
        exact mem_union_right _ (mem_filter.mpr ⟨m,h⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m,e⟩))
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    unfold d at bound
    unfold freq
    have boost (pr : t.Prime) :
        1800*(b-1-v) ≤ 10000*
          (((Ioc v (b-1)).filter fun x => (u*t*W y).Coprime x).card+127) := by
      apply RatioSieve.count7 (Nat.mul_pos (Nat.mul_pos (by omega) tp) wp)
        _ (by omega)
      have uw : 0 < u*W y := Nat.mul_pos (by omega) wp
      have cap := RatioSieve.six uw
        ((Nat.mul_le_mul us (ws.le.trans us)).trans (by decide))
      rw [mul_right_comm u t, Nat.primeFactors_mul uw.ne' pr.ne_zero,
        pr.primeFactors]
      have := card_union_le (u*W y).primeFactors {t}
      rw [card_singleton] at this
      omega
    by_cases pr : t.Prime
    · have := boost pr
      simp only [rate,if_pos pr]
      omega
    simp only [rate,if_neg pr]
    omega
  have costs := sum_le_sum per
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,num] at costs
  have lost : (∑ y ∈ S, (P.filter (fun p => miss p y)).card) ≤ v := by
    have per' (p : ℕ) (hp : p ∈ P) : (S.filter (miss p)).card ≤ 1 :=
      prime_loss (by omega : 1 < u) (lim p hp).1 (lim p hp).2
        (fun y hy => ⟨(pr y (sub hy)).1.le,(pr y (sub hy)).2⟩)
    have le := sum_le_sum per'
    rw [sum_const,smul_eq_mul,mul_one] at le
    simp only [card_filter] at le ⊢
    rw [sum_comm]
    exact le.trans size
  have ok : (∑ y ∈ S, (P.filter (fun p => hit p y)).card) ≤ A.card := by
    have le : (S ×ˢ P).filter (fun z => hit z.2 z.1) ⊆
        (Q ×ˢ P).filter (fun z => hit z.2 z.1) :=
      filter_subset_filter _ (product_subset_product sub (Subset.refl _))
    have up := card_le_card le
    simp only [A,card_filter,sum_product] at up ⊢
    conv_rhs => rw [sum_comm]
    exact up
  change v+u+b+2 < A.card+B.card
  by_cases pr : t.Prime
  · simp only [rate,if_pos pr] at costs; omega
  have nonprime := bill.resolve_right (fun e => pr e.2)
  simp only [rate,if_neg pr] at costs
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem SelectGrid (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p ≤ v ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (hf : H ≤ u^(7+1))
    (hg : v < u^2) (lo : 25000 ≤ v) (us : u ≤ 300)
    (wide : 1690*v ≤ 1000*b) (top : 1000*b ≤ 1690*v+999) (pos : 231 ≤ u)
    (many : 179 ≤ q.card) (rows : 36 ≤ (Rows a n u b).card ∨
      27 ≤ ((Rows a n u b).filter Nat.Prime).card)
    (small : ∀ t ∈ Rows a n u b, 0 < t ∧ t < 7650) :
    (Rows a n v c).card*105 ≤ v+u+b+2 := by
  let s := (Ioo v b).filter u.Coprime
  have hp (p : ℕ) (m : p ∈ s) : v < p ∧ p < b ∧ u.Coprime p := by
    obtain ⟨mem,cp⟩ := mem_filter.mp m
    exact ⟨(mem_Ioo.mp mem).1,(mem_Ioo.mp mem).2,cp⟩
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
  let W := fun r => a (y r+2)
  let G := (P ×ˢ Q).filter (fun z =>
    (F z.1).Coprime z.2 ∧ z.1.Coprime (W z.2))
  let D := fun z : ℕ × ℕ => (x z.1,y z.2)
  let E := ((Rows a n v c) ×ˢ S).filter (fun z => z.1.Coprime z.2)
  let T := ((Rows a n u b) ×ˢ R).filter (fun z => z.1.Coprime z.2)
  have hxg (z : ℕ × ℕ) (hz : z ∈ G) : (a (D z).1,a (D z).2) = z := by
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hz).1
    exact Prod.ext (ex _ l) (ey _ r)
  have inj : Set.InjOn D G := by
    intro z hz w hw eq
    rw [← hxg z hz,← hxg w hw,eq]
  have paid := combined_budget h uv (G.image D) (by
    intro z hz
    obtain ⟨z,hgz,rfl⟩ := mem_image.mp hz
    obtain ⟨hz,co⟩ := mem_filter.mp hgz
    obtain ⟨l,r⟩ := mem_product.mp hz
    refine ⟨hx _ l,hy _ r,?_,?_⟩
    · change (a (x z.1)).Coprime (a (y z.2+2))
      rw [ex _ l]
      exact co.2
    change (a (y z.2)).Coprime (F z.1)
    rw [ey _ r]
    exact co.1.symm) vb (by omega) E (by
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
      exact ⟨a2,lo.le,lt,pr.symm,miss,
        co,i,hi,eq,lt.trans_le ge⟩)
  rw [card_image_of_injOn inj] at paid
  have ee : (Rows a n v c).card*(S.card-7) ≤ E.card := by
    apply grid_lower (F := id) hu
    · intro p h
      have z := hq p (mem_filter.mp h).1
      exact ⟨z.1,z.2.2.2.1⟩
    intro i hi
    obtain ⟨j,hj,e,_⟩ := mem_active.mp (mem_filter.mp hi).1
    rw [← e]
    exact ⟨h.pos _,(high j hj.le).trans_le hf⟩
  have qs : Q.card+S.card = q.card :=
    card_filter_add_card_filter_not (fun p => Spent a n p v)
  by_cases big : 68 ≤ Q.card
  · have cost : v+u+b+2 < G.card+T.card := by
      refine SelectLower lo us wide top pos ?_ ?_ big rows small ?_ ?_ ?_
      · intro p z hp
        have mem : p ∈ s := mem_filter.mpr ⟨z,hp⟩
        by_cases sp : Spent a n p u
        · exact mem_union_left _ (mem_filter.mpr ⟨mem,sp⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem,sp⟩)
      · apply (card_filter_le _ _).trans
        apply (card_filter_le _ _).trans
        rw [Nat.card_Ioo]
        omega
      · exact fun r hr => ⟨h.pos _,(hy _ hr).2.2.2⟩
      · intro r hr
        have z := hq _ (mem_filter.mp hr).1
        exact ⟨z.1,z.2.2.2.1⟩
      exact fun p hp => ⟨h.pos _,(hx _ hp).2.2.2.trans hg⟩
    omega
  have := Nat.mul_le_mul_left (Rows a n v c).card
    (show 105 ≤ S.card-7 by omega)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem selectBase (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 35000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^52)
    (safe : ∀ t ∈ Active a n (v+35*v/100), t < v+35*v/100) :
    ∀ t ∈ Active a n (v+35*v/100), t < 7650 := by
  apply base_rows (r := 104) (d := 20*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 731 7650).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 731)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^52 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 7650).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 842 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+35*v/100)
    omega
  omega
variable {k : ℕ}
set_option maxHeartbeats 900000 in
def kz377 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem selectDouble (h : Trail a n) (hk : 7900 < k)
    (all : ∀ t ∈ Active a n k, t < 7650) (top : a n < 2^52)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 7650 7900).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50 := kz377.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 7650)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 7650) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 7650).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
set_option maxHeartbeats 900000 in
theorem selectFree (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 35000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+35*v/100), t < 7650 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+35*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^52 := by
      have := reach_bound tr k 7650 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply selectBase h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((selectDouble tr (by unfold k; omega : 7900 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
set_option maxHeartbeats 900000 in
theorem selectMulti {P : Finset ℕ} (h : Trail a n)
    (bc : b ≤ c) (below : ∀ x ∈ Active a n b, x < b)
    (ht : t ∈ Active a n c)
    (small : c ≤ 131072) (num : 7 ≤ P.card)
    (hp : ∀ p ∈ P, 231 ≤ p ∧ p < t ∧ p.Prime ∧
      p ∉ Active a n b) :
    5*(shared b c t).card ≤ 12*((Active a n b).card+1) := by
  let s := Active a n b
  let xs := shared b c t ∩ Active a n t
  have cost : (shared b c t).card ≤ 2*(xs.card+s.card+1) :=
    local_returns h bc below ht
  let pairs := (xs ×ˢ P).filter fun z => z.1.Coprime z.2
  have use : pairs ⊆ (charged a n b s).image
      (fun i => (a i,a (i+1))) := by
    rintro ⟨z,p⟩ hz
    obtain ⟨mem,cp⟩ := mem_filter.mp hz
    obtain ⟨mem,pp⟩ := mem_product.mp mem
    obtain ⟨pos,lt,_,miss⟩ := hp p pp
    obtain ⟨mem,act⟩ := mem_inter.mp mem
    have lo := (mem_Ico.mp (mem_filter.mp mem).1).1
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cop : (a i).Coprime p := eq.symm ▸ (show z.Coprime p from cp)
    obtain ⟨j,hj,edge⟩ := h.least i hi p (by omega) (lt.trans_le ge) cop
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by rw [r]; exact miss⟩,Prod.ext (l.trans eq) r⟩
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : pairs.card ≤ s.card+1 :=
    (card_le_card use).trans (card_image_le.trans
      (charge_bound h (active_gap below)))
  have bill : xs.card*(P.card-2) ≤ pairs.card := by
    apply grid_lower (F := id) (u := 230) (by decide)
    · exact fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩
    intro z hz
    obtain ⟨mem,act⟩ := mem_inter.mp hz
    have up := (mem_Ico.mp (mem_filter.mp mem).1).2
    obtain ⟨i,_,eq,_⟩ := mem_active.mp act
    exact ⟨eq ▸ h.pos i,by change z < 230^3; omega⟩
  have := Nat.mul_le_mul_left xs.card (show 5 ≤ P.card-2 by omega)
  change 5*(shared b c t).card ≤ 12*(s.card+1)
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem SelectRows (h : Trail a n) (hu : 231 ≤ u) (su : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 35000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 194*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 16 ≤ (Rows a n u b).card)
    (few : (Rows a n v 1550).card*105 ≤ v+u+b+2) : False := by
  let k := v+35*v/100
  have init := selectFree h (by omega) (by omega) (by omega) hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 1550 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 1550 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 1550 := by
    simpa using card_le_card (show Active a n k ⊆ range 1550 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1550) :
      ((b-k+1552)/17+1)+(1550+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 16 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (((b-k+1552)/17+1)) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
set_option maxHeartbeats 900000 in
theorem SelectForce {a : ℕ → ℕ} {n u v b H : ℕ}
    (h : Trail a n) (lo : 25000 ≤ v)
    (hu : 231 ≤ u) (su : u ≤ 300)
    (hp : Stock (Pool v (2*v)) v b (2*v) H 4)
    (high : ∀ i ≤ n, a i < H) (hf : H ≤ u^(6+1))
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (wide : 194*v ≤ 100*b)
    (init : ∀ t ∈ Active a n (v+35*v/100), t < 7650)
    (hi : v ≤ 35000) (big : 16 ≤ (Rows a n u b).card)
    (pu : 39 ≤ (Pool u (2*u)).card) :
    36 ≤ (Rows a n u ((1690*v+999)/1000)).card ∨
    27 ≤ ((Rows a n u ((1690*v+999)/1000)).filter Nat.Prime).card := by
  classical
  let m := (1690*v+999)/1000
  let Y := Rows a n u m
  let S := Active a n m
  by_contra! bad
  change Y.card < 36 ∧ (Y.filter Nat.Prime).card < 27 at bad
  have cover : S ⊆ Icc 1 u ∪ Y := by
    intro t ht
    rcases le_or_gt t u with le|gt
    · obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact mem_union_left _ (mem_Icc.mpr ⟨h.pos i,le⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
  have few : S.card ≤ u+35 := by
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  have top : ∀ t ∈ S, t < 7650 :=
    fun t ht => init t (nested (by unfold m; omega : v+35*v/100 ≤ m) ht)
  let A := Rows a n u b
  have neA : A.Nonempty := card_pos.mp ((by decide : 0 < 16).trans_le big)
  let z := A.max' neA
  have act := (mem_filter.mp (max'_mem A neA)).1
  change z ∈ Active a n b at act
  let D := (Pool u (2*u)).filter (z < ·)
  have bound : D.card ≤ 6 := by
    by_contra! many
    have ne := card_pos.mp (Nat.zero_le 6 |>.trans_lt many)
    let p := D.min' ne
    have pm : p ∈ D := min'_mem D ne
    obtain ⟨mem,miss⟩ := mem_filter.mp pm
    obtain ⟨mem,pr⟩ := mem_filter.mp mem
    obtain ⟨up,pt⟩ := mem_Ioo.mp mem
    have stock : Stock D (p-1) p (2*u) H 6 := by
      refine ⟨?_,by omega,pt.le,by omega,
        hf.trans (Nat.pow_le_pow_left (by omega) _),?_⟩
      · intro q hq
        have ge : p ≤ q := min'_le _ _ hq
        obtain ⟨win,pq⟩ := mem_filter.mp (mem_filter.mp hq).1
        exact ⟨by omega,(mem_Ioo.mp win).2,pq⟩
      have sub : D ⊆ D.filter (p ≤ ·) := fun q hq =>
        mem_filter.mpr ⟨hq,min'_le _ _ hq⟩
      exact many.trans_le (card_le_card sub)
    have pay : D.card ≤ 2*(Rows a n (p-1) b).card + 6 := by
      rcases full with full|full
      · exact (two_rows h full hp stock high).2
      exact (two_rows h full stock hp high).1
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n (p-1) b).card by omega)
    obtain ⟨act2,le⟩ := mem_filter.mp ht
    have upper : t ≤ z := le_max' A t (mem_filter.mpr ⟨act2,by omega⟩)
    omega
  let Z := Y.filter Nat.Prime
  let P := Pool u (2*u) \ (D ∪ Z)
  have many : 7 ≤ P.card := by
    have := card_le_card (inter_subset_right :
      Pool u (2*u) ∩ (D ∪ Z) ⊆ D ∪ Z)
    have := card_sdiff_add_card_inter (Pool u (2*u)) (D ∪ Z)
    have := card_union_le D Z
    unfold P Z
    unfold Z at *
    omega
  have bc : m ≤ b := by unfold m; omega
  have sub : ∀ p ∈ P, 231 ≤ p ∧ p < z ∧ p.Prime ∧ p ∉ S := by
    intro p h
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    obtain ⟨win,pr⟩ := mem_filter.mp mem
    have up := (mem_Ioo.mp win).1
    have miss : p ∉ S := fun e =>
      out (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨e,up⟩,pr⟩))
    have le : p ≤ z := le_of_not_gt fun gt =>
      out (mem_union_left _ (mem_filter.mpr ⟨mem,gt⟩))
    have lt : p < z := lt_of_le_of_ne le fun e => miss (e.symm ▸ nested bc act)
    exact ⟨by omega,lt,pr,miss⟩
  have cap := hp.cap
  have cost := selectMulti h bc (fun x hx =>
    (top x hx).trans (by unfold m; omega)) act (by omega) many sub
  have den : 1800*(b-m) ≤ 10000*((shared m b z).card+127) :=
    narrow_count (by
      have up : u+1 ≤ z := (mem_filter.mp (max'_mem A neA)).2
      omega)
      ((top z (nested bc act)).le.trans (by decide)) (by unfold m; omega) bc
  change (Active a n m).card ≤ u+35 at few
  unfold m at *
  omega
set_option maxHeartbeats 900000 in
theorem SelectEnd (hu : 231 ≤ u) (su : u ≤ 300)
    (lo : 25000 ≤ v) (hi : v ≤ 35000)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : 39 ≤ (Pool u (2*u)).card)
    (pt : 6 ≤ (Pool ((194*v+99)/100) (2*v)).card)
    (pr : 180 ≤ (Pool u 1550).card) : False := by
  classical
  let H := 2^52
  have he : H ≤ v^(4+1) := le_trans (by decide : H ≤ 25000^5)
    (Nat.pow_le_pow_left lo _)
  have hf : H ≤ u^(7+1) := le_trans (by decide : H ≤ 231^8)
    (Nat.pow_le_pow_left hu _)
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 231^2) (Nat.pow_le_pow_left hu _)
  obtain ⟨b,hp,bv,lp⟩ := reserve_cut (by omega : 1 < v) le_rfl he
    (by
      have sub : Pool ((194*v+99)/100) (2*v) ⊆ Pool v (2*v) :=
        filter_subset_filter _ (Ioo_subset_Ioo (by omega) le_rfl)
      exact lt_of_lt_of_le (by omega) (card_le_card sub))
  obtain ⟨c,hq,cu,lq⟩ := reserve_cut (by omega : 1 < u) le_rfl hf
    (by omega : 7 < (Pool u (2*u)).card)
  have wide : 194*v ≤ 100*b := by
    by_contra! short
    have sub : Pool ((194*v+99)/100) (2*v) ⊆
        Pool v (2*v) \ Pool v b := by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,r⟩,pz⟩,fun h =>
          (mem_Ioo.mp (mem_filter.mp h).1).2.not_ge (by omega)⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (pool_sub bv.le (v := v))
    omega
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
  have init := selectFree h (by omega) (by omega) (by omega) hi cp fr
  have high (i : ℕ) (ei : i ≤ n) : a i < H := by
    have := reach_bound h (v+35*v/100) 7650 (by omega) (by omega)
      init i ei
    unfold H
    omega
  have nu : a n ≠ u := by
    rcases full with full|full <;> have := full.1 <;> omega
  have nv : a n ≠ v := by
    intro eq
    rcases full with full|full
    · obtain ⟨i,hi,edge⟩ := full.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact fr ⟨i,hi,reversed edge⟩
    have := full.1
    omega
  have sizes : (Pool v (2*v)).card ≤ 2*(Rows a n v c).card + 4 ∧
      (Pool u (2*u)).card ≤ 2*(Rows a n u b).card + 7 := by
    rcases full with full|full
    · exact two_rows h full hp hq high
    exact (two_rows h full hq hp high).symm
  let R := (Pool u 1550).filter v.Coprime
  have loss := prime_loss hq.big (show 0 < v by omega)
    hg (s := Pool u 1550) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1.le,pz⟩)
  have eq : R.card+_ = (Pool u 1550).card :=
    card_filter_add_card_filter_not (s := Pool u 1550) v.Coprime
  have large : 16 ≤ (Rows a n u b).card := by omega
  have hf6 : H ≤ u^(6+1) := le_trans (by decide : H ≤ 231^7)
    (Nat.pow_le_pow_left hu _)
  have count := SelectForce h lo hu su hp high hf6 full wide init hi large pu
  let m := (1690*v+999)/1000
  apply SelectRows h hu (by omega) lo hi cp fr wide bv.le large
  apply le_trans (b := v+u+m+2) _ (by unfold m; omega)
  refine SelectGrid h hq.big (by omega) (by unfold m; omega : v < m)
    cp fr nu nv (q := R) ?_ high hf hg lo su (by unfold m; omega)
    (by unfold m; omega) hu (by omega) count ?_
  swap
  · intro t ht
    have small := init t (nested (by omega) (mem_filter.mp ht).1)
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp (mem_filter.mp ht).1
    exact ⟨h.pos _,small⟩
  intro z hz
  obtain ⟨hz,co⟩ := mem_filter.mp hz
  obtain ⟨hz,pz⟩ := mem_filter.mp hz
  obtain ⟨l,r⟩ := mem_Ioo.mp hz
  exact ⟨l,r,by omega,pz,co.symm⟩
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem select_both {a : ℕ → ℕ} {n u v d : ℕ}
    (hu : 231 ≤ u) (su : u ≤ 300)
    (lo : 25000 ≤ v) (hi : v ≤ 35000)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  SelectEnd hu su lo hi bl (SelectPrime hu su) (quota8 lo (by omega))
    (SelectMore su)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
def Away (l r L R : ℕ) : Prop :=
  ∀ a n d u v, l ≤ u → u ≤ r → L ≤ v → v ≤ R → u < v →
    ¬ (Blocked a n d u v ∨ Blocked a n d v u)
set_option maxHeartbeats 900000 in
theorem bandsFour : Away 291 400 35000 65536 ∧
    Away 231 300 25000 35000 ∧ Away 301 400 25000 65536 ∧
    Away 400 550 25000 65536 :=
  ⟨fun _ _ _ _ _ l h a b _ => force_both l h a b,
   fun _ _ _ _ _ l h a b _ => select_both l h a b,
   fun _ _ _ _ _ l h a b _ => many_both l h a b,
   fun _ _ _ _ _ l h a b _ => mesh_both l h a b⟩
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
def kz58 :
    PLift (forkTest 1000 730 45 4 123 174 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem forkMore {u : ℕ} (hu : u ≤ 730) : 174 ≤ (Pool u 2000).card := by
  have := fork_use kz58.down
    (le_refl 1000) hu
  simpa using this
set_option maxHeartbeats 900000 in
def jointQuota (v : ℕ) : Prop :=
  80*v+9000 ≤ 1000*(Pool v (2*v)).card ∧
  6 ≤ (Pool ((194*v+99)/100) (2*v)).card
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz59 :
    PLift (forkTest 550 556 34 2 16 83 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq1 {v : ℕ} (lo : 550 ≤ v) (hi : v ≤ 556) :
    83 ≤ (Pool v (2*v)).card := by
  have a := fork_use kz59.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz60 :
    PLift (forkTest 557 568 34 2 17 83 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq2 {v : ℕ} (lo : 557 ≤ v) (hi : v ≤ 568) :
    83 ≤ (Pool v (2*v)).card := by
  have a := fork_use kz60.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz61 :
    PLift (forkTest 569 586 34 2 20 83 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq3 {v : ℕ} (lo : 569 ≤ v) (hi : v ≤ 586) :
    83 ≤ (Pool v (2*v)).card := by
  have a := fork_use kz61.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz62 :
    PLift (forkTest 587 606 35 2 28 83 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq4 {v : ℕ} (lo : 587 ≤ v) (hi : v ≤ 606) :
    83 ≤ (Pool v (2*v)).card := by
  have a := fork_use kz62.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz63 :
    PLift (forkTest 607 640 35 2 31 83 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq5 {v : ℕ} (lo : 607 ≤ v) (hi : v ≤ 640) :
    83 ≤ (Pool v (2*v)).card := by
  have a := fork_use kz63.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz64 :
    PLift (forkTest 641 690 36 2 40 83 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq6 {v : ℕ} (lo : 641 ≤ v) (hi : v ≤ 690) :
    83 ≤ (Pool v (2*v)).card := by
  have a := fork_use kz64.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz65 :
    PLift (forkTest 691 730 38 2 70 83 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq7 {v : ℕ} (lo : 691 ≤ v) (hi : v ≤ 730) :
    83 ≤ (Pool v (2*v)).card := by
  have a := fork_use kz65.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz66 :
    PLift (forkTest 25000 25740 224 94 98 2068200 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz67 :
    PLift (forkTest 25000 49936 224 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq8 {v : ℕ} (lo : 25000 ≤ v) (hi : v ≤ 25740) :
    jointQuota v := by
  have a := fork_use kz66.down lo hi
  have b := fork_use kz67.down lo
    (by omega : (194*v+99)/100 ≤ 49936)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz68 :
    PLift (forkTest 25741 26514 227 97 68 2130120 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz69 :
    PLift (forkTest 25741 51438 227 0 22 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq9 {v : ℕ} (lo : 25741 ≤ v) (hi : v ≤ 26514) :
    jointQuota v := by
  have a := fork_use kz68.down lo hi
  have b := fork_use kz69.down lo
    (by omega : (194*v+99)/100 ≤ 51438)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz70 :
    PLift (forkTest 26515 27302 231 100 64 2193160 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz71 :
    PLift (forkTest 26515 52966 231 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq10 {v : ℕ} (lo : 26515 ≤ v) (hi : v ≤ 27302) :
    jointQuota v := by
  have a := fork_use kz70.down lo hi
  have b := fork_use kz71.down lo
    (by omega : (194*v+99)/100 ≤ 52966)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz72 :
    PLift (forkTest 27303 28122 234 103 58 2258760 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz73 :
    PLift (forkTest 27303 54558 234 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq11 {v : ℕ} (lo : 27303 ≤ v) (hi : v ≤ 28122) :
    jointQuota v := by
  have a := fork_use kz72.down lo hi
  have b := fork_use kz73.down lo
    (by omega : (194*v+99)/100 ≤ 54558)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz74 :
    PLift (forkTest 28123 28956 238 106 77 2325480 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz75 :
    PLift (forkTest 28123 56176 238 0 35 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq12 {v : ℕ} (lo : 28123 ≤ v) (hi : v ≤ 28956) :
    jointQuota v := by
  have a := fork_use kz74.down lo hi
  have b := fork_use kz75.down lo
    (by omega : (194*v+99)/100 ≤ 56176)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz76 :
    PLift (forkTest 28957 29816 241 109 97 2394280 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz77 :
    PLift (forkTest 28957 57844 241 0 35 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq13 {v : ℕ} (lo : 28957 ≤ v) (hi : v ≤ 29816) :
    jointQuota v := by
  have a := fork_use kz76.down lo hi
  have b := fork_use kz77.down lo
    (by omega : (194*v+99)/100 ≤ 57844)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz78 :
    PLift (forkTest 29817 30710 245 112 126 2465800 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz79 :
    PLift (forkTest 29817 59578 245 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq14 {v : ℕ} (lo : 29817 ≤ v) (hi : v ≤ 30710) :
    jointQuota v := by
  have a := fork_use kz78.down lo hi
  have b := fork_use kz79.down lo
    (by omega : (194*v+99)/100 ≤ 59578)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz80 :
    PLift (forkTest 30711 31628 248 116 49 2539240 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz81 :
    PLift (forkTest 30711 61360 248 0 31 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq15 {v : ℕ} (lo : 30711 ≤ v) (hi : v ≤ 31628) :
    jointQuota v := by
  have a := fork_use kz80.down lo hi
  have b := fork_use kz81.down lo
    (by omega : (194*v+99)/100 ≤ 61360)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz82 :
    PLift (forkTest 31629 32564 252 119 115 2614120 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz83 :
    PLift (forkTest 31629 63176 252 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq16 {v : ℕ} (lo : 31629 ≤ v) (hi : v ≤ 32564) :
    jointQuota v := by
  have a := fork_use kz82.down lo hi
  have b := fork_use kz83.down lo
    (by omega : (194*v+99)/100 ≤ 63176)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz84 :
    PLift (forkTest 32565 33554 256 123 44 2693320 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz85 :
    PLift (forkTest 32565 65096 256 0 17 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq17 {v : ℕ} (lo : 32565 ≤ v) (hi : v ≤ 33554) :
    jointQuota v := by
  have a := fork_use kz84.down lo hi
  have b := fork_use kz85.down lo
    (by omega : (194*v+99)/100 ≤ 65096)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz86 :
    PLift (forkTest 33555 34560 260 127 19 2773800 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz87 :
    PLift (forkTest 33555 67048 260 0 31 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq18 {v : ℕ} (lo : 33555 ≤ v) (hi : v ≤ 34560) :
    jointQuota v := by
  have a := fork_use kz86.down lo hi
  have b := fork_use kz87.down lo
    (by omega : (194*v+99)/100 ≤ 67048)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz88 :
    PLift (forkTest 34561 35582 263 131 2 2855560 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz89 :
    PLift (forkTest 34561 69030 263 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq19 {v : ℕ} (lo : 34561 ≤ v) (hi : v ≤ 35582) :
    jointQuota v := by
  have a := fork_use kz88.down lo hi
  have b := fork_use kz89.down lo
    (by omega : (194*v+99)/100 ≤ 69030)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz90 :
    PLift (forkTest 35583 36658 267 134 102 2941640 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz91 :
    PLift (forkTest 35583 71118 267 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq20 {v : ℕ} (lo : 35583 ≤ v) (hi : v ≤ 36658) :
    jointQuota v := by
  have a := fork_use kz90.down lo hi
  have b := fork_use kz91.down lo
    (by omega : (194*v+99)/100 ≤ 71118)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz92 :
    PLift (forkTest 36659 37752 271 138 119 3029160 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz93 :
    PLift (forkTest 36659 73240 271 0 39 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq21 {v : ℕ} (lo : 36659 ≤ v) (hi : v ≤ 37752) :
    jointQuota v := by
  have a := fork_use kz92.down lo hi
  have b := fork_use kz93.down lo
    (by omega : (194*v+99)/100 ≤ 73240)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz94 :
    PLift (forkTest 37753 38866 275 143 16 3118280 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz95 :
    PLift (forkTest 37753 75402 275 0 52 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq22 {v : ℕ} (lo : 37753 ≤ v) (hi : v ≤ 38866) :
    jointQuota v := by
  have a := fork_use kz94.down lo hi
  have b := fork_use kz95.down lo
    (by omega : (194*v+99)/100 ≤ 75402)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz96 :
    PLift (forkTest 38867 40050 279 147 26 3213000 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz97 :
    PLift (forkTest 38867 77698 279 0 18 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq23 {v : ℕ} (lo : 38867 ≤ v) (hi : v ≤ 40050) :
    jointQuota v := by
  have a := fork_use kz96.down lo hi
  have b := fork_use kz97.down lo
    (by omega : (194*v+99)/100 ≤ 77698)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz98 :
    PLift (forkTest 40051 41236 284 151 105 3307880 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz99 :
    PLift (forkTest 40051 79998 284 0 52 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq24 {v : ℕ} (lo : 40051 ≤ v) (hi : v ≤ 41236) :
    jointQuota v := by
  have a := fork_use kz98.down lo hi
  have b := fork_use kz99.down lo
    (by omega : (194*v+99)/100 ≤ 79998)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz100 :
    PLift (forkTest 41237 42470 288 156 34 3406600 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz101 :
    PLift (forkTest 41237 82392 288 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq25 {v : ℕ} (lo : 41237 ≤ v) (hi : v ≤ 42470) :
    jointQuota v := by
  have a := fork_use kz100.down lo hi
  have b := fork_use kz101.down lo
    (by omega : (194*v+99)/100 ≤ 82392)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz102 :
    PLift (forkTest 42471 43740 292 160 121 3508200 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz103 :
    PLift (forkTest 42471 84856 292 0 43 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq26 {v : ℕ} (lo : 42471 ≤ v) (hi : v ≤ 43740) :
    jointQuota v := by
  have a := fork_use kz102.down lo hi
  have b := fork_use kz103.down lo
    (by omega : (194*v+99)/100 ≤ 84856)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz104 :
    PLift (forkTest 43741 45060 296 165 91 3613800 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz105 :
    PLift (forkTest 43741 87418 296 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq27 {v : ℕ} (lo : 43741 ≤ v) (hi : v ≤ 45060) :
    jointQuota v := by
  have a := fork_use kz104.down lo hi
  have b := fork_use kz105.down lo
    (by omega : (194*v+99)/100 ≤ 87418)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz106 :
    PLift (forkTest 45061 46424 301 170 89 3722920 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz107 :
    PLift (forkTest 45061 90064 301 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq28 {v : ℕ} (lo : 45061 ≤ v) (hi : v ≤ 46424) :
    jointQuota v := by
  have a := fork_use kz106.down lo hi
  have b := fork_use kz107.down lo
    (by omega : (194*v+99)/100 ≤ 90064)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz108 :
    PLift (forkTest 46425 47828 305 175 111 3835240 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz109 :
    PLift (forkTest 46425 92788 305 0 31 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq29 {v : ℕ} (lo : 46425 ≤ v) (hi : v ≤ 47828) :
    jointQuota v := by
  have a := fork_use kz108.down lo hi
  have b := fork_use kz109.down lo
    (by omega : (194*v+99)/100 ≤ 92788)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz110 :
    PLift (forkTest 47829 49278 310 181 22 3951240 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz111 :
    PLift (forkTest 47829 95600 310 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq30 {v : ℕ} (lo : 47829 ≤ v) (hi : v ≤ 49278) :
    jointQuota v := by
  have a := fork_use kz110.down lo hi
  have b := fork_use kz111.down lo
    (by omega : (194*v+99)/100 ≤ 95600)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz112 :
    PLift (forkTest 49279 50760 314 186 91 4069800 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz113 :
    PLift (forkTest 49279 98476 314 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq31 {v : ℕ} (lo : 49279 ≤ v) (hi : v ≤ 50760) :
    jointQuota v := by
  have a := fork_use kz112.down lo hi
  have b := fork_use kz113.down lo
    (by omega : (194*v+99)/100 ≤ 98476)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz114 :
    PLift (forkTest 50761 52306 319 192 32 4193480 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz115 :
    PLift (forkTest 50761 101474 319 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq32 {v : ℕ} (lo : 50761 ≤ v) (hi : v ≤ 52306) :
    jointQuota v := by
  have a := fork_use kz114.down lo hi
  have b := fork_use kz115.down lo
    (by omega : (194*v+99)/100 ≤ 101474)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz116 :
    PLift (forkTest 52307 53890 324 198 18 4320200 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz117 :
    PLift (forkTest 52307 104548 324 0 33 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq33 {v : ℕ} (lo : 52307 ≤ v) (hi : v ≤ 53890) :
    jointQuota v := by
  have a := fork_use kz116.down lo hi
  have b := fork_use kz117.down lo
    (by omega : (194*v+99)/100 ≤ 104548)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz118 :
    PLift (forkTest 53891 55524 329 204 17 4450920 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz119 :
    PLift (forkTest 53891 107718 329 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq34 {v : ℕ} (lo : 53891 ≤ v) (hi : v ≤ 55524) :
    jointQuota v := by
  have a := fork_use kz118.down lo hi
  have b := fork_use kz119.down lo
    (by omega : (194*v+99)/100 ≤ 107718)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz120 :
    PLift (forkTest 55525 57204 334 210 43 4585320 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz121 :
    PLift (forkTest 55525 110976 334 0 37 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq35 {v : ℕ} (lo : 55525 ≤ v) (hi : v ≤ 57204) :
    jointQuota v := by
  have a := fork_use kz120.down lo hi
  have b := fork_use kz121.down lo
    (by omega : (194*v+99)/100 ≤ 110976)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz122 :
    PLift (forkTest 57205 58926 339 216 94 4723080 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz123 :
    PLift (forkTest 57205 114318 339 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq36 {v : ℕ} (lo : 57205 ≤ v) (hi : v ≤ 58926) :
    jointQuota v := by
  have a := fork_use kz122.down lo hi
  have b := fork_use kz123.down lo
    (by omega : (194*v+99)/100 ≤ 114318)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz124 :
    PLift (forkTest 58927 60724 344 223 21 4866920 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz125 :
    PLift (forkTest 58927 117806 344 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq37 {v : ℕ} (lo : 58927 ≤ v) (hi : v ≤ 60724) :
    jointQuota v := by
  have a := fork_use kz124.down lo hi
  have b := fork_use kz125.down lo
    (by omega : (194*v+99)/100 ≤ 117806)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz126 :
    PLift (forkTest 60725 62564 349 230 3 5014120 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz127 :
    PLift (forkTest 60725 121376 349 0 37 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq38 {v : ℕ} (lo : 60725 ≤ v) (hi : v ≤ 62564) :
    jointQuota v := by
  have a := fork_use kz126.down lo hi
  have b := fork_use kz127.down lo
    (by omega : (194*v+99)/100 ≤ 121376)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz128 :
    PLift (forkTest 62565 64480 354 236 117 5167400 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz129 :
    PLift (forkTest 62565 125092 354 0 19 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq39 {v : ℕ} (lo : 62565 ≤ v) (hi : v ≤ 64480) :
    jointQuota v := by
  have a := fork_use kz128.down lo hi
  have b := fork_use kz129.down lo
    (by omega : (194*v+99)/100 ≤ 125092)
  unfold jointQuota
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz130 :
    PLift (forkTest 64481 65536 360 247 97 5251880 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz131 :
    PLift (forkTest 64481 127140 360 7 15 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem jfq40 {v : ℕ} (lo : 64481 ≤ v) (hi : v ≤ 65536) :
    jointQuota v := by
  have a := fork_use kz130.down lo hi
  have b := fork_use kz131.down lo
    (by omega : (194*v+99)/100 ≤ 127140)
  unfold jointQuota
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem grid_cost (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : ∀ p ∈ s, v < p ∧ p < b ∧ p.Prime)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p ≤ v ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (he : H ≤ v^(e+1)) (hf : H ≤ u^(f+1))
    {g : ℕ} (hg : v ≤ u^(g+1)) :
    ∃ i j, i ≤ s.card ∧ j ≤ q.card ∧
      i*(j-g) + (Rows a n v c).card*(q.card-j-f) +
        (Rows a n u b).card*(s.card-i-e) ≤ v+u+b+2 := by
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
  have paid := combined_budget h uv (G.image D) (by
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
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem forkBase (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^52)
    (safe : ∀ t ∈ Active a n (v+27*v/100), t < v+27*v/100) :
    ∀ t ∈ Active a n (v+27*v/100), t < 7650 := by
  apply base_rows (r := 104) (d := 20*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 731 7650).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 731)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^52 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 7650).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 842 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+27*v/100)
    omega
  omega
variable {k : ℕ}
set_option maxHeartbeats 900000 in
def kz378 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem forkDouble (h : Trail a n) (hk : 7900 < k)
    (all : ∀ t ∈ Active a n k, t < 7650) (top : a n < 2^52)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 7650 7900).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50 := kz378.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 7650)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 7650) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 7650).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
set_option maxHeartbeats 900000 in
theorem forkFree (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+27*v/100), t < 7650 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+27*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^52 := by
      have := reach_bound tr k 7650 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply forkBase h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((forkDouble tr (by unfold k; omega : 7900 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
end RatioBridge
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem fork_cost {i j p q X Y B : ℕ}
    (bd : i*(j-1)+X*(q-j-7)+Y*(p-i-4) ≤ B)
    (many : 38 ≤ Y) (big : 174 ≤ q+1)
    (pay : B < 38*(p-4)) : X*165 ≤ B := by
  by_cases h : 38 ≤ j-1
  · have := Nat.mul_le_mul_left i h
    rw [mul_comm i 38] at this
    have h2 := Nat.mul_le_mul_right (p-i-4) many
    omega
  by_cases small : X ≤ p-4
  · have h1 := Nat.mul_le_mul_right (j-1) small
    have h2 : (p-4)*(j-1) ≤ i*(j-1)+Y*(p-i-4) := by
      calc
        _ ≤ (i+(p-i-4))*(j-1) := Nat.mul_le_mul_right _ (by omega)
        _ = i*(j-1)+(p-i-4)*(j-1) := add_mul _ _ _
        _ ≤ _ := Nat.add_le_add_left
          ((mul_comm _ _).le.trans (Nat.mul_le_mul_right _ (by omega))) _
    have h3 := Nat.mul_le_mul_left X
      (show 165 ≤ (j-1)+(q-j-7) by omega)
    rw [mul_add] at h3
    omega
  have := Nat.mul_le_mul (show p-4 ≤ X by omega)
    (show 38 ≤ q-j-7 by omega)
  rw [mul_comm (p-4) 38] at this
  omega
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem fork_rows (h : Trail a n) (hu : 550 ≤ u) (su : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 194*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 38 ≤ (Rows a n u b).card)
    (few : (Rows a n v 2000).card*165 ≤ v+u+b+2) : False := by
  let k := v+27*v/100
  have init := forkFree h (by omega) su lo hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 2000 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 2000 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 2000 := by
    simpa using card_le_card (show Active a n k ⊆ range 2000 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 2000) :
      32*v/1000+(2000+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 38 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (32*v/1000) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
set_option maxHeartbeats 900000 in
theorem fork_end (hu : 550 ≤ u) (su : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : 83 ≤ (Pool u (2*u)).card)
    (pv : 80*v+9000 ≤ 1000*(Pool v (2*v)).card)
    (pt : 6 ≤ (Pool ((194*v+99)/100) (2*v)).card)
    (pr : 174 ≤ (Pool u 2000).card) : False := by
  classical
  let H := 2^52
  have he : H ≤ v^(4+1) := le_trans (by decide : H ≤ 25000^5)
    (Nat.pow_le_pow_left lo _)
  have hf : H ≤ u^(7+1) := le_trans (by decide : H ≤ 550^8)
    (Nat.pow_le_pow_left hu _)
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 550^2) (Nat.pow_le_pow_left hu _)
  obtain ⟨b,hp,bv,lp⟩ := reserve_cut (by omega : 1 < v) le_rfl he
    (by omega : 4 < (Pool v (2*v)).card)
  obtain ⟨c,hq,cu,lq⟩ := reserve_cut (by omega : 1 < u) le_rfl hf
    (by omega : 7 < (Pool u (2*u)).card)
  have wide : 194*v ≤ 100*b := by
    by_contra! short
    have sub : Pool ((194*v+99)/100) (2*v) ⊆
        Pool v (2*v) \ Pool v b := by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,r⟩,pz⟩,fun h =>
          (mem_Ioo.mp (mem_filter.mp h).1).2.not_ge (by omega)⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (pool_sub bv.le (v := v))
    omega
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
  have init := forkFree h (by omega) su lo hi cp fr
  have high (i : ℕ) (ei : i ≤ n) : a i < H := by
    have := reach_bound h (v+27*v/100) 7650 (by omega) (by omega)
      init i ei
    unfold H
    omega
  have nu : a n ≠ u := by
    rcases full with full|full <;> have := full.1 <;> omega
  have nv : a n ≠ v := by
    intro eq
    rcases full with full|full
    · obtain ⟨i,hi,edge⟩ := full.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact fr ⟨i,hi,reversed edge⟩
    have := full.1
    omega
  have sizes : (Pool v (2*v)).card ≤ 2*(Rows a n v c).card + 4 ∧
      (Pool u (2*u)).card ≤ 2*(Rows a n u b).card + 7 := by
    rcases full with full|full
    · exact two_rows h full hp hq high
    exact (two_rows h full hq hp high).symm
  let R := (Pool u 2000).filter v.Coprime
  have loss := prime_loss hq.big (show 0 < v by omega)
    hg (s := Pool u 2000) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1.le,pz⟩)
  have eq : R.card+_ = (Pool u 2000).card :=
    card_filter_add_card_filter_not (s := Pool u 2000) v.Coprime
  obtain ⟨i,l,_,_,cost⟩ := grid_cost h hq.big (by omega) hp.width cp
    fr nu nv (s := Pool v b) (q := R) (c := 2000) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1,(mem_Ioo.mp hz).2,pz⟩) (by
      intro z hz
      obtain ⟨hz,co⟩ := mem_filter.mp hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact ⟨l,r,by omega,pz,co.symm⟩) high he hf hg.le
  have large : 38 ≤ (Rows a n u b).card := by omega
  exact fork_rows h hu su lo hi cp fr wide bv.le large
    (fork_cost cost large (by omega) (by omega))
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem quota1 {v : ℕ} (lo : 550 ≤ v)
    (hi : v ≤ 730) : 83 ≤ (Pool v (2*v)).card := by
  by_cases h1 : v ≤ 556
  · exact jfq1 lo h1
  by_cases h2 : v ≤ 568
  · exact jfq2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 586
  · exact jfq3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 606
  · exact jfq4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 640
  · exact jfq5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 690
  · exact jfq6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 730
  · exact jfq7 (Nat.lt_of_not_ge h6) h7
  exact (h7 hi).elim
set_option maxHeartbeats 900000 in
theorem joint8 {v : ℕ} (lo : 25000 ≤ v)
    (hi : v ≤ 65536) : jointQuota v := by
  by_cases h8 : v ≤ 25740
  · exact jfq8 lo h8
  by_cases h9 : v ≤ 26514
  · exact jfq9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 27302
  · exact jfq10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 28122
  · exact jfq11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 28956
  · exact jfq12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 29816
  · exact jfq13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 30710
  · exact jfq14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 31628
  · exact jfq15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 32564
  · exact jfq16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 33554
  · exact jfq17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 34560
  · exact jfq18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 35582
  · exact jfq19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 36658
  · exact jfq20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 37752
  · exact jfq21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 38866
  · exact jfq22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 40050
  · exact jfq23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 41236
  · exact jfq24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 42470
  · exact jfq25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 43740
  · exact jfq26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 45060
  · exact jfq27 (Nat.lt_of_not_ge h26) h27
  by_cases h28 : v ≤ 46424
  · exact jfq28 (Nat.lt_of_not_ge h27) h28
  by_cases h29 : v ≤ 47828
  · exact jfq29 (Nat.lt_of_not_ge h28) h29
  by_cases h30 : v ≤ 49278
  · exact jfq30 (Nat.lt_of_not_ge h29) h30
  by_cases h31 : v ≤ 50760
  · exact jfq31 (Nat.lt_of_not_ge h30) h31
  by_cases h32 : v ≤ 52306
  · exact jfq32 (Nat.lt_of_not_ge h31) h32
  by_cases h33 : v ≤ 53890
  · exact jfq33 (Nat.lt_of_not_ge h32) h33
  by_cases h34 : v ≤ 55524
  · exact jfq34 (Nat.lt_of_not_ge h33) h34
  by_cases h35 : v ≤ 57204
  · exact jfq35 (Nat.lt_of_not_ge h34) h35
  by_cases h36 : v ≤ 58926
  · exact jfq36 (Nat.lt_of_not_ge h35) h36
  by_cases h37 : v ≤ 60724
  · exact jfq37 (Nat.lt_of_not_ge h36) h37
  by_cases h38 : v ≤ 62564
  · exact jfq38 (Nat.lt_of_not_ge h37) h38
  by_cases h39 : v ≤ 64480
  · exact jfq39 (Nat.lt_of_not_ge h38) h39
  by_cases h40 : v ≤ 65536
  · exact jfq40 (Nat.lt_of_not_ge h39) h40
  exact (h40 hi).elim
set_option maxHeartbeats 900000 in
theorem fork_both {a : ℕ → ℕ} {n u v d : ℕ}
    (hu : 550 ≤ u) (su : u ≤ 730)
    (lo : 25000 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  fork_end hu su lo hi bl (quota1 hu su)
    (joint8 lo hi).1 (joint8 lo hi).2 (forkMore su)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem bandsFive : Away 291 400 35000 65536 ∧
    Away 231 300 25000 35000 ∧ Away 301 400 25000 65536 ∧
    Away 400 550 25000 65536 ∧ Away 550 730 25000 65536 :=
  ⟨bandsFour.1,bandsFour.2.1,bandsFour.2.2.1,bandsFour.2.2.2,
    fun _ _ _ _ _ l h a b _ => fork_both l h a b⟩
end RatioBridge
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem tail_step {l h v b k r w : ℕ} (ok : forkTest l w b k r 6 1)
    (lo : l ≤ v) (hi : v ≤ h) (hw : (198*h+99)/100 ≤ w) :
    6 ≤ (Pool ((198*v+99)/100) (2*v)).card := by
  have := fork_use ok lo (show (198*v+99)/100 ≤ w by omega)
  omega
set_option maxHeartbeats 900000 in
theorem short_step {v l h b k r m : ℕ}
    (ok : forkTest m h b k r (74*h+4000) 1000)
    (lo : l ≤ v) (hi : v ≤ h) (hm : 2*m ≤ (185*l+99)/100) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  have sub : Pool v (2*m) ⊆ Pool v ((185*v+99)/100) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have := fork_use ok (le_refl m) hi
  have := card_le_card sub
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 6000000 in
def kz132 :
    PLift (forkTest 12500 24952 159 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz133 :
    PLift (forkTest 12603 25150 159 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz134 :
    PLift (forkTest 12703 25342 160 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz135 :
    PLift (forkTest 12799 25540 160 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz136 :
    PLift (forkTest 12899 25740 161 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz137 :
    PLift (forkTest 13001 25942 162 0 30 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz138 :
    PLift (forkTest 13103 26160 162 0 23 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz139 :
    PLift (forkTest 13213 26386 163 0 20 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz140 :
    PLift (forkTest 13327 26588 164 0 33 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz141 :
    PLift (forkTest 13429 26798 164 0 30 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz142 :
    PLift (forkTest 13535 27016 165 0 27 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz143 :
    PLift (forkTest 13645 27250 166 0 20 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz144 :
    PLift (forkTest 13763 27448 166 0 39 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz145 :
    PLift (forkTest 13863 27650 167 0 38 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz146 :
    PLift (forkTest 13965 27848 168 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz147 :
    PLift (forkTest 14065 28086 168 0 22 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz148 :
    PLift (forkTest 14185 28296 169 0 37 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
theorem tails3 {v : ℕ} (lo : 12500 ≤ v)
    (hi : v ≤ 14290) :
    6 ≤ (Pool ((198*v+99)/100) (2*v)).card := by
  by_cases h3 : v ≤ 12602
  · exact tail_step kz132.down lo
      h3 (by decide)
  by_cases h4 : v ≤ 12702
  · exact tail_step kz133.down (Nat.lt_of_not_ge h3)
      h4 (by decide)
  by_cases h5 : v ≤ 12798
  · exact tail_step kz134.down (Nat.lt_of_not_ge h4)
      h5 (by decide)
  by_cases h6 : v ≤ 12898
  · exact tail_step kz135.down (Nat.lt_of_not_ge h5)
      h6 (by decide)
  by_cases h7 : v ≤ 13000
  · exact tail_step kz136.down (Nat.lt_of_not_ge h6)
      h7 (by decide)
  by_cases h8 : v ≤ 13102
  · exact tail_step kz137.down (Nat.lt_of_not_ge h7)
      h8 (by decide)
  by_cases h9 : v ≤ 13212
  · exact tail_step kz138.down (Nat.lt_of_not_ge h8)
      h9 (by decide)
  by_cases h10 : v ≤ 13326
  · exact tail_step kz139.down (Nat.lt_of_not_ge h9)
      h10 (by decide)
  by_cases h11 : v ≤ 13428
  · exact tail_step kz140.down (Nat.lt_of_not_ge h10)
      h11 (by decide)
  by_cases h12 : v ≤ 13534
  · exact tail_step kz141.down (Nat.lt_of_not_ge h11)
      h12 (by decide)
  by_cases h13 : v ≤ 13644
  · exact tail_step kz142.down (Nat.lt_of_not_ge h12)
      h13 (by decide)
  by_cases h14 : v ≤ 13762
  · exact tail_step kz143.down (Nat.lt_of_not_ge h13)
      h14 (by decide)
  by_cases h15 : v ≤ 13862
  · exact tail_step kz144.down (Nat.lt_of_not_ge h14)
      h15 (by decide)
  by_cases h16 : v ≤ 13964
  · exact tail_step kz145.down (Nat.lt_of_not_ge h15)
      h16 (by decide)
  by_cases h17 : v ≤ 14064
  · exact tail_step kz146.down (Nat.lt_of_not_ge h16)
      h17 (by decide)
  by_cases h18 : v ≤ 14184
  · exact tail_step kz147.down (Nat.lt_of_not_ge h17)
      h18 (by decide)
  by_cases h19 : v ≤ 14290
  · exact tail_step kz148.down (Nat.lt_of_not_ge h18)
      h19 (by decide)
  exact (h19 hi).elim
set_option maxHeartbeats 6000000 in
def kz149 :
    PLift (forkTest 14291 28544 170 0 19 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz150 :
    PLift (forkTest 14417 28770 170 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz151 :
    PLift (forkTest 14531 29016 171 0 23 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz152 :
    PLift (forkTest 14655 29242 172 0 34 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz153 :
    PLift (forkTest 14769 29472 172 0 33 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz154 :
    PLift (forkTest 14885 29716 173 0 27 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz155 :
    PLift (forkTest 15009 29946 174 0 36 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz156 :
    PLift (forkTest 15125 30184 174 0 33 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz157 :
    PLift (forkTest 15245 30402 175 0 44 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz158 :
    PLift (forkTest 15355 30668 176 0 21 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz159 :
    PLift (forkTest 15489 30928 177 0 25 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz160 :
    PLift (forkTest 15621 31186 177 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz161 :
    PLift (forkTest 15751 31392 178 0 55 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz162 :
    PLift (forkTest 15855 31646 179 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz163 :
    PLift (forkTest 15983 31872 179 0 47 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz164 :
    PLift (forkTest 16097 32140 180 0 27 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz165 :
    PLift (forkTest 16233 32410 181 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
theorem tails20 {v : ℕ} (lo : 14291 ≤ v)
    (hi : v ≤ 16368) :
    6 ≤ (Pool ((198*v+99)/100) (2*v)).card := by
  by_cases h20 : v ≤ 14416
  · exact tail_step kz149.down lo
      h20 (by decide)
  by_cases h21 : v ≤ 14530
  · exact tail_step kz150.down (Nat.lt_of_not_ge h20)
      h21 (by decide)
  by_cases h22 : v ≤ 14654
  · exact tail_step kz151.down (Nat.lt_of_not_ge h21)
      h22 (by decide)
  by_cases h23 : v ≤ 14768
  · exact tail_step kz152.down (Nat.lt_of_not_ge h22)
      h23 (by decide)
  by_cases h24 : v ≤ 14884
  · exact tail_step kz153.down (Nat.lt_of_not_ge h23)
      h24 (by decide)
  by_cases h25 : v ≤ 15008
  · exact tail_step kz154.down (Nat.lt_of_not_ge h24)
      h25 (by decide)
  by_cases h26 : v ≤ 15124
  · exact tail_step kz155.down (Nat.lt_of_not_ge h25)
      h26 (by decide)
  by_cases h27 : v ≤ 15244
  · exact tail_step kz156.down (Nat.lt_of_not_ge h26)
      h27 (by decide)
  by_cases h28 : v ≤ 15354
  · exact tail_step kz157.down (Nat.lt_of_not_ge h27)
      h28 (by decide)
  by_cases h29 : v ≤ 15488
  · exact tail_step kz158.down (Nat.lt_of_not_ge h28)
      h29 (by decide)
  by_cases h30 : v ≤ 15620
  · exact tail_step kz159.down (Nat.lt_of_not_ge h29)
      h30 (by decide)
  by_cases h31 : v ≤ 15750
  · exact tail_step kz160.down (Nat.lt_of_not_ge h30)
      h31 (by decide)
  by_cases h32 : v ≤ 15854
  · exact tail_step kz161.down (Nat.lt_of_not_ge h31)
      h32 (by decide)
  by_cases h33 : v ≤ 15982
  · exact tail_step kz162.down (Nat.lt_of_not_ge h32)
      h33 (by decide)
  by_cases h34 : v ≤ 16096
  · exact tail_step kz163.down (Nat.lt_of_not_ge h33)
      h34 (by decide)
  by_cases h35 : v ≤ 16232
  · exact tail_step kz164.down (Nat.lt_of_not_ge h34)
      h35 (by decide)
  by_cases h36 : v ≤ 16368
  · exact tail_step kz165.down (Nat.lt_of_not_ge h35)
      h36 (by decide)
  exact (h36 hi).elim
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 6000000 in
def kz166 :
    PLift (forkTest 16369 32686 181 0 26 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz167 :
    PLift (forkTest 16509 32968 182 0 25 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz168 :
    PLift (forkTest 16651 33210 183 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz169 :
    PLift (forkTest 16773 33486 184 0 30 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz170 :
    PLift (forkTest 16913 33768 184 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz171 :
    PLift (forkTest 17055 34018 185 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz172 :
    PLift (forkTest 17181 34310 186 0 26 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz173 :
    PLift (forkTest 17329 34600 187 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz174 :
    PLift (forkTest 17475 34880 187 0 35 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz175 :
    PLift (forkTest 17617 35150 188 0 42 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz176 :
    PLift (forkTest 17753 35420 189 0 43 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz177 :
    PLift (forkTest 17889 35728 190 0 25 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz178 :
    PLift (forkTest 18045 36014 190 0 38 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz179 :
    PLift (forkTest 18189 36310 191 0 34 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz180 :
    PLift (forkTest 18339 36628 192 0 25 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz181 :
    PLift (forkTest 18499 36928 193 0 35 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz182 :
    PLift (forkTest 18651 37214 194 0 44 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
theorem tails37 {v : ℕ} (lo : 16369 ≤ v)
    (hi : v ≤ 18794) :
    6 ≤ (Pool ((198*v+99)/100) (2*v)).card := by
  by_cases h37 : v ≤ 16508
  · exact tail_step kz166.down lo
      h37 (by decide)
  by_cases h38 : v ≤ 16650
  · exact tail_step kz167.down (Nat.lt_of_not_ge h37)
      h38 (by decide)
  by_cases h39 : v ≤ 16772
  · exact tail_step kz168.down (Nat.lt_of_not_ge h38)
      h39 (by decide)
  by_cases h40 : v ≤ 16912
  · exact tail_step kz169.down (Nat.lt_of_not_ge h39)
      h40 (by decide)
  by_cases h41 : v ≤ 17054
  · exact tail_step kz170.down (Nat.lt_of_not_ge h40)
      h41 (by decide)
  by_cases h42 : v ≤ 17180
  · exact tail_step kz171.down (Nat.lt_of_not_ge h41)
      h42 (by decide)
  by_cases h43 : v ≤ 17328
  · exact tail_step kz172.down (Nat.lt_of_not_ge h42)
      h43 (by decide)
  by_cases h44 : v ≤ 17474
  · exact tail_step kz173.down (Nat.lt_of_not_ge h43)
      h44 (by decide)
  by_cases h45 : v ≤ 17616
  · exact tail_step kz174.down (Nat.lt_of_not_ge h44)
      h45 (by decide)
  by_cases h46 : v ≤ 17752
  · exact tail_step kz175.down (Nat.lt_of_not_ge h45)
      h46 (by decide)
  by_cases h47 : v ≤ 17888
  · exact tail_step kz176.down (Nat.lt_of_not_ge h46)
      h47 (by decide)
  by_cases h48 : v ≤ 18044
  · exact tail_step kz177.down (Nat.lt_of_not_ge h47)
      h48 (by decide)
  by_cases h49 : v ≤ 18188
  · exact tail_step kz178.down (Nat.lt_of_not_ge h48)
      h49 (by decide)
  by_cases h50 : v ≤ 18338
  · exact tail_step kz179.down (Nat.lt_of_not_ge h49)
      h50 (by decide)
  by_cases h51 : v ≤ 18498
  · exact tail_step kz180.down (Nat.lt_of_not_ge h50)
      h51 (by decide)
  by_cases h52 : v ≤ 18650
  · exact tail_step kz181.down (Nat.lt_of_not_ge h51)
      h52 (by decide)
  by_cases h53 : v ≤ 18794
  · exact tail_step kz182.down (Nat.lt_of_not_ge h52)
      h53 (by decide)
  exact (h53 hi).elim
set_option maxHeartbeats 6000000 in
def kz183 :
    PLift (forkTest 18795 37558 194 0 16 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz184 :
    PLift (forkTest 18969 37858 195 0 40 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz185 :
    PLift (forkTest 19121 38196 196 0 23 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz186 :
    PLift (forkTest 19291 38500 197 0 41 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz187 :
    PLift (forkTest 19445 38832 198 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz188 :
    PLift (forkTest 19613 39162 199 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz189 :
    PLift (forkTest 19779 39502 199 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz190 :
    PLift (forkTest 19951 39862 200 0 20 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz191 :
    PLift (forkTest 20133 40192 201 0 37 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz192 :
    PLift (forkTest 20299 40540 202 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz193 :
    PLift (forkTest 20475 40896 203 0 27 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz194 :
    PLift (forkTest 20655 41240 204 0 35 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz195 :
    PLift (forkTest 20829 41616 205 0 21 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz196 :
    PLift (forkTest 21019 41980 206 0 29 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz197 :
    PLift (forkTest 21203 42358 206 0 24 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz198 :
    PLift (forkTest 21393 42726 207 0 30 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz199 :
    PLift (forkTest 21579 43066 208 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
theorem tails54 {v : ℕ} (lo : 18795 ≤ v)
    (hi : v ≤ 21750) :
    6 ≤ (Pool ((198*v+99)/100) (2*v)).card := by
  by_cases h54 : v ≤ 18968
  · exact tail_step kz183.down lo
      h54 (by decide)
  by_cases h55 : v ≤ 19120
  · exact tail_step kz184.down (Nat.lt_of_not_ge h54)
      h55 (by decide)
  by_cases h56 : v ≤ 19290
  · exact tail_step kz185.down (Nat.lt_of_not_ge h55)
      h56 (by decide)
  by_cases h57 : v ≤ 19444
  · exact tail_step kz186.down (Nat.lt_of_not_ge h56)
      h57 (by decide)
  by_cases h58 : v ≤ 19612
  · exact tail_step kz187.down (Nat.lt_of_not_ge h57)
      h58 (by decide)
  by_cases h59 : v ≤ 19778
  · exact tail_step kz188.down (Nat.lt_of_not_ge h58)
      h59 (by decide)
  by_cases h60 : v ≤ 19950
  · exact tail_step kz189.down (Nat.lt_of_not_ge h59)
      h60 (by decide)
  by_cases h61 : v ≤ 20132
  · exact tail_step kz190.down (Nat.lt_of_not_ge h60)
      h61 (by decide)
  by_cases h62 : v ≤ 20298
  · exact tail_step kz191.down (Nat.lt_of_not_ge h61)
      h62 (by decide)
  by_cases h63 : v ≤ 20474
  · exact tail_step kz192.down (Nat.lt_of_not_ge h62)
      h63 (by decide)
  by_cases h64 : v ≤ 20654
  · exact tail_step kz193.down (Nat.lt_of_not_ge h63)
      h64 (by decide)
  by_cases h65 : v ≤ 20828
  · exact tail_step kz194.down (Nat.lt_of_not_ge h64)
      h65 (by decide)
  by_cases h66 : v ≤ 21018
  · exact tail_step kz195.down (Nat.lt_of_not_ge h65)
      h66 (by decide)
  by_cases h67 : v ≤ 21202
  · exact tail_step kz196.down (Nat.lt_of_not_ge h66)
      h67 (by decide)
  by_cases h68 : v ≤ 21392
  · exact tail_step kz197.down (Nat.lt_of_not_ge h67)
      h68 (by decide)
  by_cases h69 : v ≤ 21578
  · exact tail_step kz198.down (Nat.lt_of_not_ge h68)
      h69 (by decide)
  by_cases h70 : v ≤ 21750
  · exact tail_step kz199.down (Nat.lt_of_not_ge h69)
      h70 (by decide)
  exact (h70 hi).elim
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 6000000 in
def kz200 :
    PLift (forkTest 21751 43438 209 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz201 :
    PLift (forkTest 21939 43786 210 0 46 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz202 :
    PLift (forkTest 22115 44178 211 0 26 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz203 :
    PLift (forkTest 22313 44562 212 0 32 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz204 :
    PLift (forkTest 22507 44962 213 0 26 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz205 :
    PLift (forkTest 22709 45342 214 0 38 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz206 :
    PLift (forkTest 22901 45736 215 0 33 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz207 :
    PLift (forkTest 23099 46146 215 0 26 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz208 :
    PLift (forkTest 23307 46558 216 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz209 :
    PLift (forkTest 23515 46916 217 0 57 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz210 :
    PLift (forkTest 23695 47350 218 0 20 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz211 :
    PLift (forkTest 23915 47778 219 0 26 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz212 :
    PLift (forkTest 24131 48190 220 0 36 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz213 :
    PLift (forkTest 24339 48622 221 0 28 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz214 :
    PLift (forkTest 24557 49042 222 0 36 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz215 :
    PLift (forkTest 24769 49478 223 0 30 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
def kz216 :
    PLift (forkTest 24989 49500 224 1 111 6 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 6000000 in
theorem tails71 {v : ℕ} (lo : 21751 ≤ v)
    (hi : v ≤ 25000) :
    6 ≤ (Pool ((198*v+99)/100) (2*v)).card := by
  by_cases h71 : v ≤ 21938
  · exact tail_step kz200.down lo
      h71 (by decide)
  by_cases h72 : v ≤ 22114
  · exact tail_step kz201.down (Nat.lt_of_not_ge h71)
      h72 (by decide)
  by_cases h73 : v ≤ 22312
  · exact tail_step kz202.down (Nat.lt_of_not_ge h72)
      h73 (by decide)
  by_cases h74 : v ≤ 22506
  · exact tail_step kz203.down (Nat.lt_of_not_ge h73)
      h74 (by decide)
  by_cases h75 : v ≤ 22708
  · exact tail_step kz204.down (Nat.lt_of_not_ge h74)
      h75 (by decide)
  by_cases h76 : v ≤ 22900
  · exact tail_step kz205.down (Nat.lt_of_not_ge h75)
      h76 (by decide)
  by_cases h77 : v ≤ 23098
  · exact tail_step kz206.down (Nat.lt_of_not_ge h76)
      h77 (by decide)
  by_cases h78 : v ≤ 23306
  · exact tail_step kz207.down (Nat.lt_of_not_ge h77)
      h78 (by decide)
  by_cases h79 : v ≤ 23514
  · exact tail_step kz208.down (Nat.lt_of_not_ge h78)
      h79 (by decide)
  by_cases h80 : v ≤ 23694
  · exact tail_step kz209.down (Nat.lt_of_not_ge h79)
      h80 (by decide)
  by_cases h81 : v ≤ 23914
  · exact tail_step kz210.down (Nat.lt_of_not_ge h80)
      h81 (by decide)
  by_cases h82 : v ≤ 24130
  · exact tail_step kz211.down (Nat.lt_of_not_ge h81)
      h82 (by decide)
  by_cases h83 : v ≤ 24338
  · exact tail_step kz212.down (Nat.lt_of_not_ge h82)
      h83 (by decide)
  by_cases h84 : v ≤ 24556
  · exact tail_step kz213.down (Nat.lt_of_not_ge h83)
      h84 (by decide)
  by_cases h85 : v ≤ 24768
  · exact tail_step kz214.down (Nat.lt_of_not_ge h84)
      h85 (by decide)
  by_cases h86 : v ≤ 24988
  · exact tail_step kz215.down (Nat.lt_of_not_ge h85)
      h86 (by decide)
  by_cases h87 : v ≤ 25000
  · exact tail_step kz216.down (Nat.lt_of_not_ge h86)
      h87 (by decide)
  exact (h87 hi).elim
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz217 :
    PLift (forkTest 400 408 29 1 68 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge1 {v : ℕ} (lo : 400 ≤ v) (hi : v ≤ 408) :
    60 ≤ (Pool v (2*v)).card := by
  have := fork_use kz217.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz218 :
    PLift (forkTest 409 420 29 1 71 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge2 {v : ℕ} (lo : 409 ≤ v) (hi : v ≤ 420) :
    60 ≤ (Pool v (2*v)).card := by
  have := fork_use kz218.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz219 :
    PLift (forkTest 421 448 30 1 69 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge3 {v : ℕ} (lo : 421 ≤ v) (hi : v ≤ 448) :
    60 ≤ (Pool v (2*v)).card := by
  have := fork_use kz219.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz220 :
    PLift (forkTest 449 498 30 1 72 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge4 {v : ℕ} (lo : 449 ≤ v) (hi : v ≤ 498) :
    60 ≤ (Pool v (2*v)).card := by
  have := fork_use kz220.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz221 :
    PLift (forkTest 499 500 32 1 121 60 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge5 {v : ℕ} (lo : 499 ≤ v) (hi : v ≤ 500) :
    60 ≤ (Pool v (2*v)).card := by
  have := fork_use kz221.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz222 :
    PLift (forkTest 501 546 32 1 100 68 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge6 {v : ℕ} (lo : 501 ≤ v) (hi : v ≤ 546) :
    68 ≤ (Pool v (2*v)).card := by
  have := fork_use kz222.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz223 :
    PLift (forkTest 547 550 34 2 16 68 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge7 {v : ℕ} (lo : 547 ≤ v) (hi : v ≤ 550) :
    68 ≤ (Pool v (2*v)).card := by
  have := fork_use kz223.down lo hi
  omega
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz224 :
    PLift (forkTest 11562 13380 153 38 8 (74*13380+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge8 {v : ℕ} (lo : 12500 ≤ v) (hi : v ≤ 13380) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz224.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz225 :
    PLift (forkTest 12377 14292 158 40 111 (74*14292+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge9 {v : ℕ} (lo : 13381 ≤ v) (hi : v ≤ 14292) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz225.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz226 :
    PLift (forkTest 13221 15216 163 43 109 (74*15216+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge10 {v : ℕ} (lo : 14293 ≤ v) (hi : v ≤ 15216) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz226.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz227 :
    PLift (forkTest 14076 16102 168 47 9 (74*16102+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge11 {v : ℕ} (lo : 15217 ≤ v) (hi : v ≤ 16102) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz227.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz228 :
    PLift (forkTest 14895 17028 173 49 109 (74*17028+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge12 {v : ℕ} (lo : 16103 ≤ v) (hi : v ≤ 17028) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz228.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz229 :
    PLift (forkTest 15752 17944 178 52 124 (74*17944+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge13 {v : ℕ} (lo : 17029 ≤ v) (hi : v ≤ 17944) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz229.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz230 :
    PLift (forkTest 16599 18918 183 55 100 (74*18918+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge14 {v : ℕ} (lo : 17945 ≤ v) (hi : v ≤ 18918) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz230.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz231 :
    PLift (forkTest 17500 19932 188 58 110 (74*19932+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge15 {v : ℕ} (lo : 18919 ≤ v) (hi : v ≤ 19932) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz231.down
    lo hi (by decide)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz232 :
    PLift (forkTest 18438 20944 193 62 30 (74*20944+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge16 {v : ℕ} (lo : 19933 ≤ v) (hi : v ≤ 20944) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz232.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz233 :
    PLift (forkTest 19374 21928 197 65 90 (74*21928+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge17 {v : ℕ} (lo : 20945 ≤ v) (hi : v ≤ 21928) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz233.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz234 :
    PLift (forkTest 20284 22878 202 69 13 (74*22878+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge18 {v : ℕ} (lo : 21929 ≤ v) (hi : v ≤ 22878) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz234.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz235 :
    PLift (forkTest 21163 23868 206 72 13 (74*23868+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge19 {v : ℕ} (lo : 22879 ≤ v) (hi : v ≤ 23868) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz235.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz236 :
    PLift (forkTest 22079 24878 211 75 40 (74*24878+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge20 {v : ℕ} (lo : 23869 ≤ v) (hi : v ≤ 24878) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz236.down
    lo hi (by decide)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz237 :
    PLift (forkTest 23013 25000 215 82 17 (74*25000+4000) 1000) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem surge21 {v : ℕ} (lo : 24879 ≤ v) (hi : v ≤ 25000) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  exact short_step kz237.down
    lo hi (by decide)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem all1 {v : ℕ} (lo : 400 ≤ v)
    (hi : v ≤ 500) :
    60 ≤ (Pool v (2*v)).card := by
  by_cases h1 : v ≤ 408
  · exact surge1 lo h1
  by_cases h2 : v ≤ 420
  · exact surge2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 448
  · exact surge3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 498
  · exact surge4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 500
  · exact surge5 (Nat.lt_of_not_ge h4) h5
  exact (h5 hi).elim
set_option maxHeartbeats 900000 in
theorem all6 {v : ℕ} (lo : 501 ≤ v)
    (hi : v ≤ 550) :
    68 ≤ (Pool v (2*v)).card := by
  by_cases h6 : v ≤ 546
  · exact surge6 lo h6
  by_cases h7 : v ≤ 550
  · exact surge7 (Nat.lt_of_not_ge h6) h7
  exact (h7 hi).elim
set_option maxHeartbeats 900000 in
theorem all8 {v : ℕ} (lo : 12500 ≤ v)
    (hi : v ≤ 25000) :
    74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card := by
  by_cases h8 : v ≤ 13380
  · exact surge8 lo h8
  by_cases h9 : v ≤ 14292
  · exact surge9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 15216
  · exact surge10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 16102
  · exact surge11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 17028
  · exact surge12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 17944
  · exact surge13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 18918
  · exact surge14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 19932
  · exact surge15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 20944
  · exact surge16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 21928
  · exact surge17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 22878
  · exact surge18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 23868
  · exact surge19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 24878
  · exact surge20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 25000
  · exact surge21 (Nat.lt_of_not_ge h20) h21
  exact (h21 hi).elim
set_option maxHeartbeats 900000 in
theorem tail_all {v : ℕ} (lo : 12500 ≤ v) (hi : v ≤ 25000) :
    6 ≤ (Pool ((198*v+99)/100) (2*v)).card := by
  by_cases h19 : v ≤ 14290
  · exact tails3 (by omega) h19
  by_cases h36 : v ≤ 16368
  · exact tails20 (by omega) h36
  by_cases h53 : v ≤ 18794
  · exact tails37 (by omega) h53
  by_cases h70 : v ≤ 21750
  · exact tails54 (by omega) h70
  by_cases h87 : v ≤ 25000
  · exact tails71 (by omega) h87
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
set_option maxHeartbeats 900000 in
theorem strong_budget (h : Trail a n) (huv : u < v)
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
    extra.card ≤ v+1 ∧ pairs.card + extra.card + other.card ≤ v+u+m+2 := by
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
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem strong_grid (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : ∀ p ∈ s, v < p ∧ p < b ∧ p.Prime)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p ≤ v ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (he : H ≤ v^(e+1)) (hf : H ≤ u^(f+1))
    {g : ℕ} (hg : v ≤ u^(g+1)) :
    ∃ i j, i ≤ s.card ∧ j ≤ q.card ∧
      (Rows a n v c).card*(q.card-j-f) ≤ v+1 ∧
      i*(j-g) + (Rows a n v c).card*(q.card-j-f) +
        (Rows a n u b).card*(s.card-i-e) ≤ v+u+b+2 := by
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
  have paid := strong_budget h uv (G.image D) (by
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
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem surgeBase (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^52)
    (safe : ∀ t ∈ Active a n (v+305*v/1000), t < v+305*v/1000) :
    ∀ t ∈ Active a n (v+305*v/1000), t < 7650 := by
  apply base_rows (r := 104) (d := 20*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 731 7650).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 731)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^52 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 7650).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 842 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+305*v/1000)
    omega
  omega
variable {k : ℕ}
set_option maxHeartbeats 900000 in
def kz379 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem surgeDouble (h : Trail a n) (hk : 7900 < k)
    (all : ∀ t ∈ Active a n k, t < 7650) (top : a n < 2^52)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 7650 7900).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50 := kz379.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 7650)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 7650) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 7650).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
set_option maxHeartbeats 900000 in
theorem surgeFree (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+305*v/1000), t < 7650 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+305*v/1000
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^52 := by
      have := reach_bound tr k 7650 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply surgeBase h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((surgeDouble tr (by unfold k; omega : 7900 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
set_option maxHeartbeats 900000 in
theorem surgeMulti {P : Finset ℕ} (h : Trail a n)
    (bc : b ≤ c) (below : ∀ x ∈ Active a n b, x < b)
    (ht : t ∈ Active a n c)
    (high : ∀ i ≤ n, a i < 2^52) (num : 14 ≤ P.card)
    (hp : ∀ p ∈ P, 301 ≤ p ∧ p < t ∧ p.Prime ∧
      p ∉ Active a n b) :
    8*(shared b c t).card ≤ 2*((Active a n b).card+1) := by
  let s := Active a n b
  let xs := (Active a n t).filter (b ≤ ·)
  have cost : (shared b c t).card ≤ 2*xs.card := by
    apply active_cost h ht
    intro y hy
    obtain ⟨mem,cp⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ico.mp mem
    have := below _ (nested bc ht)
    exact ⟨by omega,l,r,cp⟩
  let pairs := (xs ×ˢ P).filter fun z => z.1.Coprime z.2
  have use : pairs ⊆ (charged a n b s).image
      (fun i => (a i,a (i+1))) := by
    rintro ⟨z,p⟩ hz
    obtain ⟨mem,cp⟩ := mem_filter.mp hz
    obtain ⟨mem,pp⟩ := mem_product.mp mem
    obtain ⟨pos,lt,_,miss⟩ := hp p pp
    obtain ⟨act,lo⟩ := mem_filter.mp mem
    obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
    have cop : (a i).Coprime p := eq.symm ▸ (show z.Coprime p from cp)
    obtain ⟨j,hj,edge⟩ := h.least i hi p (by omega) (lt.trans_le ge) cop
    rcases edge with ⟨l,r⟩ | ⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by rw [r]; exact miss⟩,Prod.ext (l.trans eq) r⟩
    exact False.elim (miss (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩))
  have bound : pairs.card ≤ s.card+1 :=
    (card_le_card use).trans (card_image_le.trans
      (charge_bound h (active_gap below)))
  have bill : xs.card*(P.card-6) ≤ pairs.card := by
    apply grid_lower (F := id) (u := 300) (by decide)
    · exact fun p h => ⟨(hp p h).1,(hp p h).2.2.1⟩
    intro z hz
    obtain ⟨act,lo⟩ := mem_filter.mp hz
    obtain ⟨i,hi,eq,_⟩ := mem_active.mp act
    rw [← eq]
    exact ⟨h.pos i,(high i hi.le).trans_le (by decide)⟩
  have := Nat.mul_le_mul_left xs.card (show 8 ≤ P.card-6 by omega)
  change 8*(shared b c t).card ≤ 2*(s.card+1)
  omega
end RatioBridge
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem surgeCost {i j p q X Y B v : ℕ}
    (bd : i*(j-1)+X*(q-j-7)+Y*(p-i-4) ≤ B)
    (one : X*(q-j-7) ≤ v+1)
    (many : 40 ≤ Y) (big : 79 ≤ q+1)
    (pay : 74*v ≤ 1000*(p-4)) (lo : 12500 ≤ v)
    (size : 100*B ≤ 185*v+100*v+55300) : X*45 ≤ v+1 := by
  by_contra! gt
  have high : 27 ≤ j := by
    by_contra! hj
    have := Nat.mul_le_mul_left X (show 45 ≤ q-j-7 by omega)
    omega
  let r := min 40 (j-1)
  have low : r*(p-4) ≤ i*(j-1)+Y*(p-i-4) := by
    calc
      _ ≤ r*(i+(p-i-4)) := Nat.mul_le_mul_left _ (by omega)
      _ = i*r+r*(p-i-4) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right _ _))
        (Nat.mul_le_mul_right _ ((min_le_left _ _).trans many))
  let z := (v+1)/45+1
  have rz : (r-26)*z ≤ (r-26)*(p-4) :=
    Nat.mul_le_mul_left _ (by unfold z; omega)
  have le : 26 ≤ r := by unfold r; omega
  have eq : r*(p-4) = 26*(p-4)+(r-26)*(p-4) := by
    rw [← add_mul, Nat.add_sub_of_le le]
  by_cases hj : 41 ≤ j
  · rw [show r = 40 by unfold r; omega] at low
    omega
  have mult := Nat.mul_le_mul_left z
    (show 44 ≤ (r-26)+(q-j-7) by unfold r; omega)
  rw [mul_add,mul_comm z (r-26)] at mult
  have bound := Nat.mul_le_mul_right (q-j-7) (show z ≤ X by unfold z; omega)
  unfold z at *
  omega
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem surgeRows (h : Trail a n) (hu : 400 ≤ u) (su : u ≤ 550)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 198*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 27 ≤ (Rows a n u b).card)
    (few : (Rows a n v 1040).card*45 ≤ v+1) : False := by
  let k := v+305*v/1000
  have init := surgeFree h (by omega) (by omega) lo hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 1040 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 1040 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 1040 := by
    simpa using card_le_card (show Active a n k ⊆ range 1040 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1040) :
      279*v/10000+(1040+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 27 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (279*v/10000) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem fork_high (h : Trail a n) (hu : 400 ≤ u) (su : u ≤ 550)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 198*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 31 ≤ (Rows a n u b).card)
    (few : (Rows a n v 1080).card*45 ≤ v+1) : False := by
  let k := v+305*v/1000
  have init := surgeFree h (by omega) (by omega) lo hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 1080 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 1080 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 1080 := by
    simpa using card_le_card (show Active a n k ⊆ range 1080 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1080) :
      246*v/10000+(1080+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 31 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (246*v/10000) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
set_option maxHeartbeats 900000 in
theorem surgeForce {a : ℕ → ℕ} {n u v b : ℕ}
    (h : Trail a n) (lo : 12500 ≤ v)
    (hu : 301 ≤ u) (su : u ≤ 550)
    (hp : Stock (Pool v (2*v)) v b (2*v) (2^52) 4)
    (high : ∀ i ≤ n, a i < 2^52) (hf : (2^52) ≤ u^(6+1))
    (full : FullTo a n (2*u) (2*v) ∨ FullTo a n (2*v) (2*u))
    (wide : 198*v ≤ 100*b)
    (init : ∀ t ∈ Active a n (v+305*v/1000), t < 7650)
    (hi : v ≤ 65536) (big : 21 ≤ (Rows a n u b).card)
    (pu : 60 ≤ (Pool u (2*u)).card) :
    40 ≤ (Rows a n u ((185*v+99)/100)).card := by
  classical
  let m := (185*v+99)/100
  let Y := Rows a n u m
  let S := Active a n m
  by_contra! bad
  change Y.card < 40 at bad
  have cover : S ⊆ Icc 1 u ∪ Y := by
    intro t ht
    rcases le_or_gt t u with le|gt
    · obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact mem_union_left _ (mem_Icc.mpr ⟨h.pos i,le⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
  have few : S.card ≤ u+39 := by
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  have top : ∀ t ∈ S, t < 7650 :=
    fun t ht => init t (nested (by unfold m; omega : v+305*v/1000 ≤ m) ht)
  let A := Rows a n u b
  have neA : A.Nonempty := card_pos.mp ((by decide : 0 < 21).trans_le big)
  let z := A.max' neA
  have act := (mem_filter.mp (max'_mem A neA)).1
  change z ∈ Active a n b at act
  let D := (Pool u (2*u)).filter (z < ·)
  have bound : D.card ≤ 6 := by
    by_contra! many
    have ne := card_pos.mp (Nat.zero_le 6 |>.trans_lt many)
    let p := D.min' ne
    have pm : p ∈ D := min'_mem D ne
    obtain ⟨mem,miss⟩ := mem_filter.mp pm
    obtain ⟨mem,pr⟩ := mem_filter.mp mem
    obtain ⟨up,pt⟩ := mem_Ioo.mp mem
    have stock : Stock D (p-1) p (2*u) (2^52) 6 := by
      refine ⟨?_,by omega,pt.le,by omega,
        hf.trans (Nat.pow_le_pow_left (by omega) _),?_⟩
      · intro q hq
        have ge : p ≤ q := min'_le _ _ hq
        obtain ⟨win,pq⟩ := mem_filter.mp (mem_filter.mp hq).1
        exact ⟨by omega,(mem_Ioo.mp win).2,pq⟩
      have sub : D ⊆ D.filter (p ≤ ·) := fun q hq =>
        mem_filter.mpr ⟨hq,min'_le _ _ hq⟩
      exact many.trans_le (card_le_card sub)
    have pay : D.card ≤ 2*(Rows a n (p-1) b).card + 6 := by
      rcases full with full|full
      · exact (two_rows h full hp stock high).2
      exact (two_rows h full stock hp high).1
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Rows a n (p-1) b).card by omega)
    obtain ⟨act2,le⟩ := mem_filter.mp ht
    have upper : t ≤ z := le_max' A t (mem_filter.mpr ⟨act2,by omega⟩)
    omega
  let P := Pool u (2*u) \ (D ∪ Y)
  have many : 14 ≤ P.card := by
    have := card_le_card (inter_subset_right :
      Pool u (2*u) ∩ (D ∪ Y) ⊆ D ∪ Y)
    have := card_sdiff_add_card_inter (Pool u (2*u)) (D ∪ Y)
    have := card_union_le D Y
    unfold P
    omega
  have bc : m ≤ b := by unfold m; omega
  have sub : ∀ p ∈ P, 301 ≤ p ∧ p < z ∧ p.Prime ∧ p ∉ S := by
    intro p h
    obtain ⟨mem,out⟩ := mem_sdiff.mp h
    obtain ⟨win,pr⟩ := mem_filter.mp mem
    have up := (mem_Ioo.mp win).1
    have miss : p ∉ S := fun e =>
      out (mem_union_right _ (mem_filter.mpr ⟨e,up⟩))
    have le : p ≤ z := le_of_not_gt fun gt =>
      out (mem_union_left _ (mem_filter.mpr ⟨mem,gt⟩))
    have lt : p < z := lt_of_le_of_ne le fun e => miss (e.symm ▸ nested bc act)
    exact ⟨by omega,lt,pr,miss⟩
  have cap := hp.cap
  have cost := surgeMulti h bc (fun x hx =>
    (top x hx).trans (by unfold m; omega)) act high many sub
  have den : 1800*(b-m) ≤ 10000*((shared m b z).card+127) :=
    narrow_count (by
      have up : u+1 ≤ z := (mem_filter.mp (max'_mem A neA)).2
      omega)
      ((top z (nested bc act)).le.trans (by decide)) (by unfold m; omega) bc
  change (Active a n m).card ≤ u+39 at few
  unfold m at *
  omega
set_option maxHeartbeats 900000 in
theorem surgeEnd {C : ℕ} (hu : 400 ≤ u) (su : u ≤ 550)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : 60 ≤ (Pool u (2*u)).card)
    (pv : 74*v+4000 ≤ 1000*(Pool v ((185*v+99)/100)).card)
    (pt : 6 ≤ (Pool ((198*v+99)/100) (2*v)).card)
    (pr : 79 ≤ (Pool u C).card)
    (zone : C = 1040 ∨ C = 1080 ∧ 68 ≤ (Pool u (2*u)).card) :
    False := by
  classical
  let H := 2^52
  have he : H ≤ v^(4+1) := le_trans (by decide : H ≤ 12500^5)
    (Nat.pow_le_pow_left lo _)
  have hf : H ≤ u^(7+1) := le_trans (by decide : H ≤ 400^8)
    (Nat.pow_le_pow_left hu _)
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 400^2) (Nat.pow_le_pow_left hu _)
  obtain ⟨b,hp,bv,lp⟩ := reserve_cut (W := 2*v)
    (by omega : 1 < v) le_rfl he
    (by
      have := card_le_card (pool_sub
        (by omega : (185*v+99)/100 ≤ 2*v) (v := v))
      omega)
  obtain ⟨c,hq,cu,lq⟩ := reserve_cut (by omega : 1 < u) le_rfl hf
    (by omega : 7 < (Pool u (2*u)).card)
  have wide : 198*v ≤ 100*b := by
    by_contra! short
    have sub : Pool ((198*v+99)/100) (2*v) ⊆
        Pool v (2*v) \ Pool v b := by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,r⟩,pz⟩,fun h =>
          (mem_Ioo.mp (mem_filter.mp h).1).2.not_ge (by omega)⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (pool_sub bv.le (v := v))
    omega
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
  have init := surgeFree h (by omega) (by omega) lo hi cp fr
  have high (i : ℕ) (ei : i ≤ n) : a i < H := by
    have := reach_bound h (v+305*v/1000) 7650 (by omega) (by omega)
      init i ei
    unfold H
    omega
  have nu : a n ≠ u := by
    rcases full with full|full <;> have := full.1 <;> omega
  have nv : a n ≠ v := by
    intro eq
    rcases full with full|full
    · obtain ⟨i,hi,edge⟩ := full.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact fr ⟨i,hi,reversed edge⟩
    have := full.1
    omega
  have sizes : (Pool v (2*v)).card ≤ 2*(Rows a n v c).card + 4 ∧
      (Pool u (2*u)).card ≤ 2*(Rows a n u b).card + 7 := by
    rcases full with full|full
    · exact two_rows h full hp hq high
    exact (two_rows h full hq hp high).symm
  have large : 27 ≤ (Rows a n u b).card := by omega
  have hf6 : H ≤ u^(6+1) := le_trans (by decide : H ≤ 400^7)
    (Nat.pow_le_pow_left hu _)
  have many := surgeForce h lo (by omega) su hp high hf6 full wide
    init hi (by omega) pu
  let m := (185*v+99)/100
  have width : v < m := by unfold m; omega
  let R := (Pool u C).filter v.Coprime
  have loss := prime_loss hq.big (show 0 < v by omega)
    hg (s := Pool u C) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1.le,pz⟩)
  have eq : R.card+_ = (Pool u C).card :=
    card_filter_add_card_filter_not (s := Pool u C) v.Coprime
  obtain ⟨i,l,_,_,single,cost⟩ := strong_grid h hq.big (by omega) width cp
    fr nu nv (s := Pool v m) (q := R) (c := C) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1,(mem_Ioo.mp hz).2,pz⟩) (by
      intro z hz
      obtain ⟨hz,co⟩ := mem_filter.mp hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact ⟨l,r,by omega,pz,co.symm⟩) high he hf hg.le
  have few : (Rows a n v C).card*45 ≤ v+1 :=
    surgeCost cost single many (by omega) (by unfold m; omega)
      lo (by unfold m; omega)
  rcases zone with rfl|⟨rfl,up⟩
  · exact surgeRows h hu su lo hi cp fr wide bv.le large few
  exact fork_high h hu su lo hi cp fr wide bv.le (by omega) few
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
def kz238 :
    PLift (forkTest 520 500 33 2 14 79 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz239 :
    PLift (forkTest 540 550 33 2 9 79 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem surge {a : ℕ → ℕ} {n u v d : ℕ}
    (hu : 400 ≤ u) (su : u ≤ 550) (lo : 12500 ≤ v) (hi : v ≤ 25000)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  by_cases low : u ≤ 500
  · have := fork_use kz238.down
      (le_refl 520) low
    rw [one_mul] at this
    exact surgeEnd (C := 1040) hu su lo (by omega) bl (all1 hu low)
      (all8 lo hi) (tail_all lo hi) this (.inl rfl)
  have := fork_use kz239.down
    (le_refl 540) su
  rw [one_mul] at this
  have up := all6 (Nat.lt_of_not_ge low) su
  exact surgeEnd (C := 1080) hu su lo (by omega) bl (by omega)
    (all8 lo hi) (tail_all lo hi) this (.inr ⟨rfl,up⟩)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
set_option maxHeartbeats 900000 in
def quotaDyad (v : ℕ) : Prop :=
  87 ≤ (Pool v (2*v)).card ∧ (v ≤ 1250 ∨
    89*v+9000 ≤ 1000*(Pool v (2*v)).card)
set_option maxHeartbeats 900000 in
def quotaTest (l h b k r : ℕ) : Prop :=
  let n := k*128
  let x := blocks b.factorial h 128 k + odds b.factorial (h+2*n) r
  2 ≤ h ∧ h+2*(n+r) ≤ 2*l ∧ h+2*(n+r) ≤ b^2 ∧
    87 ≤ x ∧ (h ≤ 1250 ∨ 89*h+9000 ≤ 1000*x)
set_option maxHeartbeats 900000 in
instance (l h b k r : ℕ) : Decidable (quotaTest l h b k r) := by
  unfold quotaTest
  dsimp only
  infer_instance
set_option maxHeartbeats 900000 in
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
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz240 :
    PLift (quotaTest 600 600 35 2 44) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy1 {v : ℕ} (lo : 600 ≤ v) (hi : v ≤ 600) :
    quotaDyad v := quota_use kz240.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz241 :
    PLift (quotaTest 601 606 35 2 42) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy2 {v : ℕ} (lo : 601 ≤ v) (hi : v ≤ 606) :
    quotaDyad v := quota_use kz241.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz242 :
    PLift (quotaTest 607 612 35 2 45) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy3 {v : ℕ} (lo : 607 ≤ v) (hi : v ≤ 612) :
    quotaDyad v := quota_use kz242.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz243 :
    PLift (quotaTest 613 618 36 2 48) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy4 {v : ℕ} (lo : 613 ≤ v) (hi : v ≤ 618) :
    quotaDyad v := quota_use kz243.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz244 :
    PLift (quotaTest 619 642 36 2 42) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy5 {v : ℕ} (lo : 619 ≤ v) (hi : v ≤ 642) :
    quotaDyad v := quota_use kz244.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz245 :
    PLift (quotaTest 643 672 36 2 51) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy6 {v : ℕ} (lo : 643 ≤ v) (hi : v ≤ 672) :
    quotaDyad v := quota_use kz245.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz246 :
    PLift (quotaTest 673 738 37 2 48) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy7 {v : ℕ} (lo : 673 ≤ v) (hi : v ≤ 738) :
    quotaDyad v := quota_use kz246.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz247 :
    PLift (quotaTest 739 852 39 2 57) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy8 {v : ℕ} (lo : 739 ≤ v) (hi : v ≤ 852) :
    quotaDyad v := quota_use kz247.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz248 :
    PLift (quotaTest 853 1068 42 2 63) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy9 {v : ℕ} (lo : 853 ≤ v) (hi : v ≤ 1068) :
    quotaDyad v := quota_use kz248.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz249 :
    PLift (quotaTest 1069 1250 47 3 60) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy10 {v : ℕ} (lo : 1069 ≤ v) (hi : v ≤ 1250) :
    quotaDyad v := quota_use kz249.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz250 :
    PLift (quotaTest 12500 13246 159 45 117) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy11 {v : ℕ} (lo : 12500 ≤ v) (hi : v ≤ 13246) :
    quotaDyad v := quota_use kz250.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz251 :
    PLift (quotaTest 13247 14010 163 48 98) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy12 {v : ℕ} (lo : 13247 ≤ v) (hi : v ≤ 14010) :
    quotaDyad v := quota_use kz251.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz252 :
    PLift (quotaTest 14011 14782 168 51 92) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy13 {v : ℕ} (lo : 14011 ≤ v) (hi : v ≤ 14782) :
    quotaDyad v := quota_use kz252.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz253 :
    PLift (quotaTest 14783 15550 172 54 96) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy14 {v : ℕ} (lo : 14783 ≤ v) (hi : v ≤ 15550) :
    quotaDyad v := quota_use kz253.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz254 :
    PLift (quotaTest 15551 16292 177 57 109) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy15 {v : ℕ} (lo : 15551 ≤ v) (hi : v ≤ 16292) :
    quotaDyad v := quota_use kz254.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz255 :
    PLift (quotaTest 16293 17076 181 60 75) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy16 {v : ℕ} (lo : 16293 ≤ v) (hi : v ≤ 17076) :
    quotaDyad v := quota_use kz255.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz256 :
    PLift (quotaTest 17077 17880 185 63 73) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy17 {v : ℕ} (lo : 17077 ≤ v) (hi : v ≤ 17880) :
    quotaDyad v := quota_use kz256.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz257 :
    PLift (quotaTest 17881 18660 190 66 103) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy18 {v : ℕ} (lo : 17881 ≤ v) (hi : v ≤ 18660) :
    quotaDyad v := quota_use kz257.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz258 :
    PLift (quotaTest 18661 19476 194 69 91) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy19 {v : ℕ} (lo : 18661 ≤ v) (hi : v ≤ 19476) :
    quotaDyad v := quota_use kz258.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz259 :
    PLift (quotaTest 19477 20268 198 72 127) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy20 {v : ℕ} (lo : 19477 ≤ v) (hi : v ≤ 20268) :
    quotaDyad v := quota_use kz259.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz260 :
    PLift (quotaTest 20269 21056 202 76 13) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy21 {v : ℕ} (lo : 20269 ≤ v) (hi : v ≤ 21056) :
    quotaDyad v := quota_use kz260.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz261 :
    PLift (quotaTest 21057 21842 206 79 24) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy22 {v : ℕ} (lo : 21057 ≤ v) (hi : v ≤ 21842) :
    quotaDyad v := quota_use kz261.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz262 :
    PLift (quotaTest 21843 22636 210 82 29) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy23 {v : ℕ} (lo : 21843 ≤ v) (hi : v ≤ 22636) :
    quotaDyad v := quota_use kz262.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz263 :
    PLift (quotaTest 22637 23382 213 85 66) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy24 {v : ℕ} (lo : 22637 ≤ v) (hi : v ≤ 23382) :
    quotaDyad v := quota_use kz263.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz264 :
    PLift (quotaTest 23383 24088 217 88 75) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy25 {v : ℕ} (lo : 23383 ≤ v) (hi : v ≤ 24088) :
    quotaDyad v := quota_use kz264.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz265 :
    PLift (quotaTest 24089 24798 220 91 42) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy26 {v : ℕ} (lo : 24089 ≤ v) (hi : v ≤ 24798) :
    quotaDyad v := quota_use kz265.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz266 :
    PLift (quotaTest 24799 25000 223 96 11) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem dy27 {v : ℕ} (lo : 24799 ≤ v) (hi : v ≤ 25000) :
    quotaDyad v := quota_use kz266.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem dyads1 {v : ℕ} (lo : 600 ≤ v)
    (hi : v ≤ 1250) : quotaDyad v := by
  by_cases h1 : v ≤ 600
  · exact dy1 lo h1
  by_cases h2 : v ≤ 606
  · exact dy2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 612
  · exact dy3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 618
  · exact dy4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 642
  · exact dy5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 672
  · exact dy6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 738
  · exact dy7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 852
  · exact dy8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 1068
  · exact dy9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 1250
  · exact dy10 (Nat.lt_of_not_ge h9) h10
  exact (h10 hi).elim
set_option maxHeartbeats 900000 in
theorem dyads11 {v : ℕ} (lo : 12500 ≤ v)
    (hi : v ≤ 25000) : quotaDyad v := by
  by_cases h11 : v ≤ 13246
  · exact dy11 lo h11
  by_cases h12 : v ≤ 14010
  · exact dy12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 14782
  · exact dy13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 15550
  · exact dy14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 16292
  · exact dy15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 17076
  · exact dy16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 17880
  · exact dy17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 18660
  · exact dy18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 19476
  · exact dy19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 20268
  · exact dy20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 21056
  · exact dy21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 21842
  · exact dy22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 22636
  · exact dy23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 23382
  · exact dy24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 24088
  · exact dy25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 24798
  · exact dy26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 25000
  · exact dy27 (Nat.lt_of_not_ge h26) h27
  exact (h27 hi).elim
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
set_option maxHeartbeats 900000 in
def kz267 :
    PLift (forkTest 555 600 34 1 127 77 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem more {u : ℕ} (hu : u ≤ 600) : 77 ≤ (Pool u 1110).card := by
  have := fork_use kz267.down
    (le_refl 555) hu
  simpa using this
set_option maxHeartbeats 900000 in
def kz268 :
    PLift (forkTest 550 576 34 2 6 79 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
def kz269 :
    PLift (forkTest 577 600 34 2 21 79 1) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem dySmall {u : ℕ} (lo : 550 ≤ u) (hi : u ≤ 600) :
    79 ≤ (Pool u (2*u)).card := by
  by_cases h : u ≤ 576
  · have := fork_use kz268.down
      lo h
    omega
  have := fork_use kz269.down
    (Nat.lt_of_not_ge h) hi
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 900000 in
theorem glideBase (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^52)
    (safe : ∀ t ∈ Active a n (v+31*v/100), t < v+31*v/100) :
    ∀ t ∈ Active a n (v+31*v/100), t < 7650 := by
  apply base_rows (r := 104) (d := 20*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 731 7650).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 731)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^52 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 7650).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 842 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+31*v/100)
    omega
  omega
variable {k : ℕ}
set_option maxHeartbeats 900000 in
def kz380 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 900000 in
theorem glideDouble (h : Trail a n) (hk : 7900 < k)
    (all : ∀ t ∈ Active a n k, t < 7650) (top : a n < 2^52)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 7650 7900).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50 := kz380.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 7650)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 7650) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 7650).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
set_option maxHeartbeats 900000 in
theorem glideFree (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+31*v/100), t < 7650 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+31*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^52 := by
      have := reach_bound tr k 7650 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply glideBase h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((glideDouble tr (by unfold k; omega : 7900 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
end RatioBridge
namespace RatioBridge
open Finset
set_option maxHeartbeats 900000 in
theorem glideCost {i j p q X Y B v : ℕ}
    (bd : i*(j-1)+X*(q-j-7)+Y*(p-i-4) ≤ B)
    (one : X*(q-j-7) ≤ v+1)
    (many : 36 ≤ Y) (big : 77 ≤ q+1)
    (pay : 89*v ≤ 1000*(p-4)) (lo : 12500 ≤ v)
    (size : B ≤ 3*v+602) : X*44 ≤ v+1 := by
  by_contra! gt
  have high : 26 ≤ j := by
    by_contra! hj
    have := Nat.mul_le_mul_left X (show 44 ≤ q-j-7 by omega)
    omega
  let r := min 36 (j-1)
  have low : r*(p-4) ≤ i*(j-1)+Y*(p-i-4) := by
    calc
      _ ≤ r*(i+(p-i-4)) := Nat.mul_le_mul_left _ (by omega)
      _ = i*r+r*(p-i-4) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right _ _))
        (Nat.mul_le_mul_right _ ((min_le_left _ _).trans many))
  let z := (v+1)/44+1
  have rz : (r-25)*z ≤ (r-25)*(p-4) :=
    Nat.mul_le_mul_left _ (by unfold z; omega)
  have le : 25 ≤ r := by unfold r; omega
  have eq : r*(p-4) = 25*(p-4)+(r-25)*(p-4) := by
    rw [← add_mul, Nat.add_sub_of_le le]
  by_cases hj : 37 ≤ j
  · rw [show r = 36 by unfold r; omega] at low
    omega
  have mult := Nat.mul_le_mul_left z
    (show 43 ≤ (r-25)+(q-j-7) by unfold r; omega)
  rw [mul_add,mul_comm z (r-25)] at mult
  have bound := Nat.mul_le_mul_right (q-j-7) (show z ≤ X by unfold z; omega)
  unfold z at *
  omega
variable {a : ℕ → ℕ} {n u v b : ℕ}
set_option maxHeartbeats 900000 in
theorem glideRows (h : Trail a n) (hu : 520 ≤ u) (su : u ≤ 600)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (wide : 198*v ≤ 100*b) (top : b ≤ 2*v)
    (large : 36 ≤ (Rows a n u b).card)
    (few : (Rows a n v 1110).card*44 ≤ v+1) : False := by
  let k := v+31*v/100
  have init := glideFree h (by omega) (by omega) lo hi cp fr
  have lower : v ≤ k := by unfold k; omega
  have upper : k ≤ b := by unfold k; omega
  have cut (t : ℕ) (ht : t ∈ Active a n k) : t < 1110 := by
    by_contra! ge
    have sm : t < 7650 := init t ht
    have pay := active_cost (s := (Ico (v+1) k).filter t.Coprime)
      (L := v+1) h ht (by
        intro y hy
        obtain ⟨hy,c⟩ := mem_filter.mp hy
        obtain ⟨l,r⟩ := mem_Ico.mp hy
        exact ⟨by omega,l,r,c⟩)
    have sub : (Active a n t).filter (v+1 ≤ ·) ⊆ Rows a n v 1110 :=
      filter_subset_filter _ (nested ge)
    have bill := pay.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have num := narrow_count (by omega : 0 < t) (by omega)
      (by omega : 0 < v+1) (by unfold k; omega : v+1 ≤ k)
    unfold cnt at num
    unfold k at *
    omega
  have size : (Active a n k).card ≤ 1110 := by
    simpa using card_le_card (show Active a n k ⊆ range 1110 from
      fun t ht => mem_range.mpr (cut t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1110) :
      214*v/10000+(1110+1) ≤ cnt (u*t) k b := by
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul su ts.le).trans (by decide)
    have := narrow_count (Nat.mul_pos (by omega) hp) low (by omega) upper
    unfold k at *
    omega
  have lim := local_rows h (by omega) (by omega) lower upper cp fr size
    (fun t ht => (cut t ht).trans_le (by omega))
    (est 1 (by decide) (by decide)) (by
      intro t ht _
      have small := cut t (nested upper ht)
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact est _ (h.pos i) small)
  change 36 ≤ ((Active a n b).filter (u < ·)).card at large
  have := Nat.mul_le_mul_right (214*v/10000) large
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
set_option maxHeartbeats 900000 in
theorem glideEnd (hu : 520 ≤ u) (su : u ≤ 600)
    (lo : 12500 ≤ v) (hi : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : 79 ≤ (Pool u (2*u)).card)
    (pv : 89*v+9000 ≤ 1000*(Pool v (2*v)).card)
    (pt : 6 ≤ (Pool ((198*v+99)/100) (2*v)).card)
    (pr : 77 ≤ (Pool u 1110).card) : False := by
  classical
  let H := 2^52
  have he : H ≤ v^(4+1) := le_trans (by decide : H ≤ 12500^5)
    (Nat.pow_le_pow_left lo _)
  have hf : H ≤ u^(7+1) := le_trans (by decide : H ≤ 520^8)
    (Nat.pow_le_pow_left hu _)
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 520^2) (Nat.pow_le_pow_left hu _)
  obtain ⟨b,hp,bv,lp⟩ := reserve_cut (by omega : 1 < v) le_rfl he
    (by omega : 4 < (Pool v (2*v)).card)
  obtain ⟨c,hq,cu,lq⟩ := reserve_cut (by omega : 1 < u) le_rfl hf
    (by omega : 7 < (Pool u (2*u)).card)
  have wide : 198*v ≤ 100*b := by
    by_contra! short
    have sub : Pool ((198*v+99)/100) (2*v) ⊆
        Pool v (2*v) \ Pool v b := by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨by omega,r⟩,pz⟩,fun h =>
          (mem_Ioo.mp (mem_filter.mp h).1).2.not_ge (by omega)⟩
    have := card_le_card sub
    have := card_sdiff_add_card_eq_card (pool_sub bv.le (v := v))
    omega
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
  have init := glideFree h (by omega) (by omega) lo hi cp fr
  have high (i : ℕ) (ei : i ≤ n) : a i < H := by
    have := reach_bound h (v+31*v/100) 7650 (by omega) (by omega)
      init i ei
    unfold H
    omega
  have nu : a n ≠ u := by
    rcases full with full|full <;> have := full.1 <;> omega
  have nv : a n ≠ v := by
    intro eq
    rcases full with full|full
    · obtain ⟨i,hi,edge⟩ := full.2 u (by omega) (by omega) (eq ▸ cp.symm)
      rw [eq] at edge
      exact fr ⟨i,hi,reversed edge⟩
    have := full.1
    omega
  have sizes : (Pool v (2*v)).card ≤ 2*(Rows a n v c).card + 4 ∧
      (Pool u (2*u)).card ≤ 2*(Rows a n u b).card + 7 := by
    rcases full with full|full
    · exact two_rows h full hp hq high
    exact (two_rows h full hq hp high).symm
  let R := (Pool u 1110).filter v.Coprime
  have loss := prime_loss hq.big (show 0 < v by omega)
    hg (s := Pool u 1110) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1.le,pz⟩)
  have eq : R.card+_ = (Pool u 1110).card :=
    card_filter_add_card_filter_not (s := Pool u 1110) v.Coprime
  obtain ⟨i,l,_,_,single,cost⟩ := strong_grid h hq.big (by omega) hp.width cp
    fr nu nv (s := Pool v b) (q := R) (c := 1110) (by
      intro z hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      exact ⟨(mem_Ioo.mp hz).1,(mem_Ioo.mp hz).2,pz⟩) (by
      intro z hz
      obtain ⟨hz,co⟩ := mem_filter.mp hz
      obtain ⟨hz,pz⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp hz
      exact ⟨l,r,by omega,pz,co.symm⟩) high he hf hg.le
  have large : 36 ≤ (Rows a n u b).card := by omega
  exact glideRows h hu su lo hi cp fr wide bv.le large
    (glideCost cost single large (by omega) (by omega)
      lo (by omega))
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem glide {a : ℕ → ℕ} {n u v d : ℕ}
    (hu : 550 ≤ u) (su : u ≤ 600) (lo : 12500 ≤ v) (hi : v ≤ 25000)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  have := (dyads11 lo hi).2
  apply glideEnd (by omega) su lo (by omega) bl (dySmall hu su)
    (by omega) _ (more su)
  by_cases h19 : v ≤ 14290
  · exact tails3 (by omega) h19
  by_cases h36 : v ≤ 16368
  · exact tails20 (by omega) h36
  by_cases h53 : v ≤ 18794
  · exact tails37 (by omega) h53
  by_cases h70 : v ≤ 21750
  · exact tails54 (by omega) h70
  by_cases h87 : v ≤ 25000
  · exact tails71 (by omega) h87
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem bandsSeven : Away 400 550 12500 25000 ∧
    Away 550 600 12500 25000 ∧ Away 291 400 35000 65536 ∧
    Away 231 300 25000 35000 ∧ Away 301 400 25000 65536 ∧
    Away 400 550 25000 65536 ∧ Away 550 730 25000 65536 :=
  ⟨fun _ _ _ _ _ l h a b _ => surge l h a b,
   fun _ _ _ _ _ l h a b _ => glide l h a b,bandsFive⟩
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
set_option maxHeartbeats 900000 in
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
set_option maxHeartbeats 900000 in
theorem cross_limit (uv : u < v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (hp : Stock s v b (2*v) (Roof (2*v)) e)
    (hq : Stock q u c (2*u) (Roof (2*v)) f)
    (cv : c ≤ v) (hg : v < u^(g+1))
    (ps : p ⊆ s) (rq : r ⊆ q)
    (pb : ∀ z ∈ p, z < b) (rc : ∀ z ∈ r, z < c) :
    (p.card-e)*(r.card-g-f-g) ≤ 2*(v+u+b+2) := by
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
      exact ⟨w.1,rc z hz,(rc z hz).le.trans cv,w.2.2,co.symm⟩)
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
set_option maxHeartbeats 900000 in
theorem cross_count (hu : 1 < u) (uv : u < v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (w : W ≤ 2*u) (wv : W ≤ v)
    (he : Roof (2*v) ≤ v^(e+1)) (hf : Roof (2*v) ≤ u^(f+1))
    (hg : v < u^(g+1)) :
    ((Pool v (2*v)).card-(2*e+1))*((Pool u W).card-(2*f+2*g+1)) ≤
      2*(3*v+u+1) := by
  by_cases p : e < (Pool v (2*v)).card
  · by_cases q : f < (Pool u W).card
    · obtain ⟨b,hb,bv,lp⟩ := reserve_cut (hu.trans uv) le_rfl he p
      obtain ⟨c,hc,cw,lq⟩ := reserve_cut hu w hf q
      have cost := cross_limit uv bl hb hc (cw.le.trans wv) hg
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
set_option maxHeartbeats 900000 in
theorem dyad_limit (lo : 600 ≤ u) (hi : v ≤ 25000)
    (hu : u ≤ 1250) (lv : 12500 ≤ v) (uv : 2*u ≤ v)
      (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : quotaDyad u) (pv : quotaDyad v) : False := by
  have he : Roof (2*v) ≤ v^(4+1) := by
    have lv : 600 ≤ v := by omega
    have q : v ≤ v^4 := Nat.le_self_pow (by decide) v
    unfold Roof
    calc
      _ ≤ 2*v^4+2*v*((3*v)*(2*v*(2*v))) := by gcongr <;> omega
      _ = v^4*26 := by ring
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hf : Roof (2*v) ≤ u^(7+1) := by
    calc
      _ ≤ Roof (2*25000) := by unfold Roof; gcongr
      _ ≤ 600^(7+1) := by decide
      _ ≤ _ := Nat.pow_le_pow_left lo _
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 600^(1+1)) (Nat.pow_le_pow_left lo _)
  have bound := cross_count (by omega) (by omega) bl le_rfl uv he hf hg
  have x := pv.2
  have y := pu.1
  have := Nat.mul_le_mul_left ((Pool v (2*v)).card - (2*4+1))
    (show 70 ≤ (Pool u (2*u)).card-(2*7+2*1+1) by omega)
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem deep_end {a : ℕ → ℕ} {n u v d : ℕ}
    (lo : 600 ≤ u) (hi : u ≤ 1250) (lv : 12500 ≤ v) (hv : v ≤ 25000)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  dyad_limit lo hv hi lv (by omega) bl (dyads1 lo hi) (dyads11 lv hv)
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
set_option maxHeartbeats 900000 in
def slopeQuota (v : ℕ) : Prop :=
  101 ≤ (Pool v (2*v)).card ∧ (v ≤ 1250 ∨
    72*v+9000 ≤ 1000*(Pool v (2*v)).card)
set_option maxHeartbeats 900000 in
def slopeTest (l h b k r : ℕ) : Prop :=
  let n := k*128
  let x := blocks b.factorial h 128 k + odds b.factorial (h+2*n) r
  2 ≤ h ∧ h+2*(n+r) ≤ 2*l ∧ h+2*(n+r) ≤ b^2 ∧
    101 ≤ x ∧ (h ≤ 1250 ∨ 72*h+9000 ≤ 1000*x)
set_option maxHeartbeats 900000 in
instance (l h b k r : ℕ) : Decidable (slopeTest l h b k r) := by
  unfold slopeTest
  dsimp only
  infer_instance
set_option maxHeartbeats 900000 in
theorem slopeUse {v l h b k r : ℕ} (ok : slopeTest l h b k r)
    (lo : l ≤ v) (hi : v ≤ h) : slopeQuota v := by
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
  unfold slopeQuota
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz270 :
    PLift (slopeTest 731 742 39 2 104) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy1 {v : ℕ} (lo : 731 ≤ v) (hi : v ≤ 742) :
    slopeQuota v := slopeUse kz270.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz271 :
    PLift (slopeTest 743 760 39 2 107) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy2 {v : ℕ} (lo : 743 ≤ v) (hi : v ≤ 760) :
    slopeQuota v := slopeUse kz271.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz272 :
    PLift (slopeTest 761 808 40 2 101) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy3 {v : ℕ} (lo : 761 ≤ v) (hi : v ≤ 808) :
    slopeQuota v := slopeUse kz272.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz273 :
    PLift (slopeTest 809 906 41 2 100) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy4 {v : ℕ} (lo : 809 ≤ v) (hi : v ≤ 906) :
    slopeQuota v := slopeUse kz273.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz274 :
    PLift (slopeTest 907 1068 43 2 117) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy5 {v : ℕ} (lo : 907 ≤ v) (hi : v ≤ 1068) :
    slopeQuota v := slopeUse kz274.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz275 :
    PLift (slopeTest 1069 1250 47 3 60) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy6 {v : ℕ} (lo : 1069 ≤ v) (hi : v ≤ 1250) :
    slopeQuota v := slopeUse kz275.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz276 :
    PLift (slopeTest 65536 71568 363 232 56) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy7 {v : ℕ} (lo : 65536 ≤ v) (hi : v ≤ 71568) :
    slopeQuota v := slopeUse kz276.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz277 :
    PLift (slopeTest 71569 77902 379 254 106) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy8 {v : ℕ} (lo : 71569 ≤ v) (hi : v ≤ 77902) :
    slopeQuota v := slopeUse kz277.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz278 :
    PLift (slopeTest 77903 84610 395 278 14) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy9 {v : ℕ} (lo : 77903 ≤ v) (hi : v ≤ 84610) :
    slopeQuota v := slopeUse kz278.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz279 :
    PLift (slopeTest 84611 91410 412 303 122) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy10 {v : ℕ} (lo : 84611 ≤ v) (hi : v ≤ 91410) :
    slopeQuota v := slopeUse kz279.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz280 :
    PLift (slopeTest 91411 98542 428 329 28) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy11 {v : ℕ} (lo : 91411 ≤ v) (hi : v ≤ 98542) :
    slopeQuota v := slopeUse kz280.down lo hi
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
def kz281 :
    PLift (slopeTest 98543 100000 444 379 31) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem slopeDy12 {v : ℕ} (lo : 98543 ≤ v) (hi : v ≤ 100000) :
    slopeQuota v := slopeUse kz281.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem slopeDyads1 {v : ℕ} (lo : 731 ≤ v)
    (hi : v ≤ 1250) : slopeQuota v := by
  by_cases h1 : v ≤ 742
  · exact slopeDy1 lo h1
  by_cases h2 : v ≤ 760
  · exact slopeDy2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 808
  · exact slopeDy3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 906
  · exact slopeDy4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 1068
  · exact slopeDy5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 1250
  · exact slopeDy6 (Nat.lt_of_not_ge h5) h6
  exact (h6 hi).elim
set_option maxHeartbeats 900000 in
theorem slopeDyads7 {v : ℕ} (lo : 65536 ≤ v)
    (hi : v ≤ 100000) : slopeQuota v := by
  by_cases h7 : v ≤ 71568
  · exact slopeDy7 lo h7
  by_cases h8 : v ≤ 77902
  · exact slopeDy8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 84610
  · exact slopeDy9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 91410
  · exact slopeDy10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 98542
  · exact slopeDy11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 100000
  · exact slopeDy12 (Nat.lt_of_not_ge h11) h12
  exact (h12 hi).elim
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
set_option maxHeartbeats 900000 in
theorem slopeLimit (lo : 731 ≤ u) (hi : v ≤ 100000)
    (hu : u ≤ 1250) (lv : 65536 ≤ v) (uv : 2*u ≤ v)
      (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : slopeQuota u) (pv : slopeQuota v) : False := by
  have he : Roof (2*v) ≤ v^(4+1) := by
    have lv : 731 ≤ v := by omega
    have q : v ≤ v^4 := Nat.le_self_pow (by decide) v
    unfold Roof
    calc
      _ ≤ 2*v^4+2*v*((3*v)*(2*v*(2*v))) := by gcongr <;> omega
      _ = v^4*26 := by ring
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hf : Roof (2*v) ≤ u^(7+1) := by
    calc
      _ ≤ Roof (2*100000) := by unfold Roof; gcongr
      _ ≤ 731^(7+1) := by decide
      _ ≤ _ := Nat.pow_le_pow_left lo _
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 731^(1+1)) (Nat.pow_le_pow_left lo _)
  have bound := cross_count (by omega) (by omega) bl le_rfl uv he hf hg
  have x := pv.2
  have y := pu.1
  have := Nat.mul_le_mul_left ((Pool v (2*v)).card - (2*4+1))
    (show 84 ≤ (Pool u (2*u)).card-(2*7+2*1+1) by omega)
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem slope_end {a : ℕ → ℕ} {n u v d : ℕ}
    (lo : 731 ≤ u) (hi : u ≤ 1250) (lv : 65536 ≤ v) (hv : v ≤ 100000)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  slopeLimit lo hv hi lv (by omega) bl (slopeDyads1 lo hi) (slopeDyads7 lv hv)
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
set_option maxHeartbeats 900000 in
theorem slopeLowLimit (lo : 731 ≤ u) (hi : v ≤ 65536)
    (hu : u ≤ 1250) (lv : 25000 ≤ v) (uv : 2*u ≤ v) 
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : slopeQuota u) (pv : jointQuota v) : False := by
  have he : Roof (2*v) ≤ v^(4+1) := by
    have lv : 731 ≤ v := by omega
    have q : v ≤ v^4 := Nat.le_self_pow (by decide) v
    unfold Roof
    calc
      _ ≤ 2*v^4+2*v*((3*v)*(2*v*(2*v))) := by gcongr <;> omega
      _ = v^4*26 := by ring
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hf : Roof (2*v) ≤ u^(7+1) := by
    calc
      _ ≤ Roof (2*65536) := by unfold Roof; gcongr
      _ ≤ 731^(7+1) := by decide
      _ ≤ _ := Nat.pow_le_pow_left lo _
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 731^(1+1)) (Nat.pow_le_pow_left lo _)
  have bound := cross_count (by omega) (by omega) bl le_rfl uv he hf hg
  have x := pv.1
  have y := pu.1
  have := Nat.mul_le_mul_left ((Pool v (2*v)).card - (2*4+1))
    (show 84 ≤ (Pool u (2*u)).card-(2*7+2*1+1) by omega)
  omega
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem slopeLowEnd {a : ℕ → ℕ} {n u v d : ℕ}
    (lo : 731 ≤ u) (hi : u ≤ 1250) (lv : 25000 ≤ v) (hv : v ≤ 65536)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  slopeLowLimit lo hv hi lv (by omega) bl (slopeDyads1 lo hi) (joint8 lv hv)
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 900000 in
theorem bandsTen : Away 600 1250 12500 25000 ∧
    Away 731 1250 25000 65536 ∧ Away 731 1250 65536 100000 ∧
    Away 400 550 12500 25000 ∧ Away 550 600 12500 25000 ∧
    Away 291 400 35000 65536 ∧ Away 231 300 25000 35000 ∧
    Away 301 400 25000 65536 ∧ Away 400 550 25000 65536 ∧
    Away 550 730 25000 65536 :=
  ⟨fun _ _ _ _ _ l h a b _ => deep_end l h a b,
   fun _ _ _ _ _ l h a b _ => slopeLowEnd l h a b,
   fun _ _ _ _ _ l h a b _ => slope_end l h a b,bandsSeven⟩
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
theorem block26 {u l h : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : 2 ≤ h ∧ h < 2*l ∧ 2*l ≤ 1600 ∧
      26 ≤ RatioBatch.cnt (Nat.factorial 40) h (2*l-1-h)) :
    26 ≤ ((Ioo u (2*u)).filter Nat.Prime).card := by
  obtain ⟨s,t,b,num⟩ := ok
  rw [cnt_eq] at num
  apply num.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
    sound (b := 40) (by omega) (by omega) cp⟩
theorem broad_primes {u : ℕ} (hu : 151 ≤ u) (us : u ≤ 500) :
    26 ≤ ((Ioo u (2*u)).filter Nat.Prime).card := by
  by_cases a : u ≤ 156
  · exact block26 hu a (by decide +kernel)
  by_cases b : u ≤ 172
  · exact block26 (Nat.lt_of_not_ge a) b (by decide +kernel)
  by_cases c : u ≤ 190
  · exact block26 (Nat.lt_of_not_ge b) c (by decide +kernel)
  by_cases d : u ≤ 228
  · exact block26 (Nat.lt_of_not_ge c) d (by decide +kernel)
  by_cases e : u ≤ 306
  · exact block26 (Nat.lt_of_not_ge d) e (by decide +kernel)
  by_cases f : u ≤ 448
  · exact block26 (Nat.lt_of_not_ge e) f (by decide +kernel)
  exact block26 (Nat.lt_of_not_ge f) us (by decide +kernel)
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
theorem block33 {u l h : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : 2 ≤ h ∧ h < 2*l ∧ 2*l ≤ 1600 ∧
      33 ≤ RatioBatch.cnt (Nat.factorial 40) h (2*l-1-h)) :
    33 ≤ ((Ioo u (2*u)).filter Nat.Prime).card := by
  obtain ⟨s,t,b,num⟩ := ok
  rw [cnt_eq] at num
  apply num.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
    sound (b := 40) (by omega) (by omega) cp⟩
theorem broad_primes {u : ℕ} (hu : 201 ≤ u) (us : u ≤ 230) :
    33 ≤ ((Ioo u (2*u)).filter Nat.Prime).card := by
  by_cases a : u ≤ 210
  · exact block33 hu a (by decide +kernel)
  by_cases b : u ≤ 228
  · exact block33 (Nat.lt_of_not_ge a) b (by decide +kernel)
  exact block33 (Nat.lt_of_not_ge b) us (by decide +kernel)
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
export _root_.BandsTen.RatioBridge (cnt base_rows)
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
export _root_.BandsTen.RatioBridge (charge_bound)
export _root_.BandsTen.RatioBridge (reach_bound)
variable {b u v k : ℕ}
export _root_.BandsTen.RatioBridge (local_rows)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
export _root_.BandsTen.RatioBridge (narrow_count)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def kz381 :
    PLift (273 ≤ RatioBatch.chunks (Nat.factorial 47) 200 1 1919) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reserve : 273 ≤ ((Ico 201 2120).filter Nat.Prime).card := by
  have count : 273 ≤ RatioBatch.chunks (Nat.factorial 47) 200 1 1919 := kz381.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
theorem base2120 (h : Trail a n) (hu : 0 < u) (small : u ≤ 200)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^45)
    (safe : ∀ t ∈ Active a n (v+21*v/100), t < v+21*v/100) :
    ∀ t ∈ Active a n (v+21*v/100), t < 2120 := by
  apply base_rows (r := 65) (d := 31*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 201 2120).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 201)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^45 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 2120).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 273 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+21*v/100)
    omega
  omega
variable {k : ℕ}
def kz382 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 49) 2119 5 40) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 2320 < k)
    (all : ∀ t ∈ Active a n k, t < 2120) (top : a n < 2^45)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 2120 2320).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 49) 2119 5 40 := kz382.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 2120)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 2120) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 2120).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 200)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+21*v/100), t < 2120 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+21*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^45 := by
      have := reach_bound tr k 2120 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base2120 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 2320 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
theorem broad_upper (h : Trail a n) (hu : 0 < u) (small : u ≤ 200)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (2*v)).filter (u < ·)).card ≤ 9 ∧
    (Active a n (v+79*v/100)).card ≤ 250 := by
  let k := v+21*v/100
  let l := v+79*v/100
  let m := 2*v
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  have bound := unrestricted h hu small lo hi cp fr
  have size : (Active a n k).card ≤ 2120 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 2120 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 2120) :
      14*v/1000+(2120+1) ≤ cnt (u*t) k l ∧
      22*v/1000+(250+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 250 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 50 := by
      by_contra! many
      have := Nat.mul_le_mul_right (14*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  refine ⟨?_,next⟩
  have last := local_rows h hu (by omega) (by unfold l; omega) lm cp fr next
    (fun t ht => (bound t (nested kl ht)).trans_le (by unfold l; omega))
    (est 1 (by decide) (by decide)).2
    (fun t ht _ => (est t (pos ht)
      (bound t (nested (kl.trans lm) ht))).2)
  by_contra! many
  have := Nat.mul_le_mul_right (22*v/1000) many
  unfold l m at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
theorem broad_reverse (bl : Blocked a n d v u)
    (hu : 151 ≤ u) (us : u ≤ 200) (lo : 25000 ≤ v)
    (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,pos,_,cp,last,fr,full⟩ := bl
  have miss : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have bound := unrestricted h pos us lo hi cp.symm miss
  have few := (broad_upper h pos us lo hi cp.symm miss).1
  have top : d*v < 2^45 := by
    have := reach_bound h (v+21*v/100) 2120 (by omega) (by omega)
      bound n le_rfl
    rw [last] at this
    omega
  let ps := (Ioo u (2*u)).filter Nat.Prime
  have loss := prime_loss (l := 6) (s := ps) (by decide : 1 < 151)
    (Nat.mul_pos (by omega : 0 < d) hv) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨hu.trans (mem_Ioo.mp mem).1.le,pr⟩)
  have costs := returns_bound (s := ps.filter (d*v).Coprime)
    (L := u+1) h le_rfl last (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp mem).1
      rw [last] at full
      exact ⟨l,full z (by omega) (r.trans_le (Nat.mul_le_mul_right u hd)) c⟩)
  have sub : comesFrom a n (d*v) (u+1) ⊆
      (Active a n (2*v)).filter (u < ·) :=
    (incoming_active le_rfl).trans
      (filter_subset_filter _ (nested (Nat.mul_le_mul_right v hd)))
  have num : 26 ≤ ps.card := broad_primes hu (by omega)
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s := ps) (d*v).Coprime
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
variable {k : ℕ}
def kz383 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 49) 2119 5 40) := PLift.up <| by
  decide +kernel
theorem no_full (h : Trail a n) (hk : 2320 < k)
    (all : ∀ t ∈ Active a n k, t < 2120) (top : a n < 2^45)
    (big : k ≤ a n) :
    (∀ y, 0 < y → y < k →
      (a n).Coprime y → Spent a n (a n) y) → False := by
  intro full
  let ps := (Ico 2120 2320).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 49) 2119 5 40 := kz383.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 2120)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 2120) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,full y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 2120).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
variable {u v d : ℕ}
theorem broad_forward (bl : Blocked a n d u v)
    (us : u ≤ 200) (lo : 25000 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,pos,hv,_,cp,last,fr,full⟩ := bl
  let k := v+21*v/100
  let l := v+79*v/100
  let S := Active a n l
  have bound := unrestricted h pos us lo hi cp fr
  have size : S.card ≤ 250 := (broad_upper h pos us lo hi cp fr).2
  have lk : k ≤ l := by unfold k l; omega
  have below : ∀ x ∈ S, x < l := fun x hx =>
    (bound x (nested lk hx)).trans (by unfold l; omega)
  have two := Nat.mul_le_mul_right v hd
  have top : a n < 2^45 := by
    have := reach_bound h k 2120 (by unfold k; omega) (by unfold k; omega)
      bound n le_rfl
    unfold k at *
    omega
  have cap : a n < k := by
    by_contra! big
    exact no_full h (by omega) bound top big
      (fun y hy lt => full y hy (lt.trans_le (by omega)))
  have pay := returns_bound (s := (Ico l (2*v)).filter (a n).Coprime)
    (L := l) h le_rfl rfl (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨le,lt⟩ := mem_Ico.mp mem
      exact ⟨le,full z (by unfold l at le; omega) (lt.trans_le two) c⟩)
  have sub : comesFrom a n (a n) l ⊆ (charged a n l S).image a := by
    intro z hz
    obtain ⟨i,im,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,e,ge⟩ := mem_filter.mp im
    have lt := mem_range.mp hi
    have c := h.cop i lt
    rw [e,last] at c
    have big := Nat.mul_le_mul_right u hd
    obtain ⟨j,hj,edge⟩ := h.least i lt u pos (by omega)
      (Nat.coprime_mul_iff_right.mp c).2
    rcases edge with ⟨x,y⟩|⟨x,y⟩
    · refine mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans lt),x.symm ▸ ge,?_⟩,x⟩
      rw [y]
      intro act
      obtain ⟨r,hr,eq,up⟩ := mem_active.mp act
      exact (ceiling_fresh h hr eq hv cp fr).not_ge
        ((show v ≤ l by unfold l; omega).trans up)
    have := ceiling_fresh h (hj.trans lt) x hv cp fr
    unfold l at ge
    omega
  have cost := (card_le_card sub).trans (card_image_le.trans
    (charge_bound h (active_gap below)))
  have num := narrow_count (h.pos n) (by unfold k at cap; omega)
    (by unfold l; omega : 0 < l) (by unfold l; omega : l ≤ 2*v)
  unfold cnt at num
  unfold l at *
  omega
end RatioBridge
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def kz384 :
    PLift (313 ≤ RatioBatch.chunks (Nat.factorial 50) 230 1 2219) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reserve : 313 ≤ ((Ico 231 2450).filter Nat.Prime).card := by
  have count : 313 ≤ RatioBatch.chunks (Nat.factorial 50) 230 1 2219 := kz384.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
theorem base2450 (h : Trail a n) (hu : 0 < u) (small : u ≤ 230)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^46)
    (safe : ∀ t ∈ Active a n (v+185*v/1000), t < v+185*v/1000) :
    ∀ t ∈ Active a n (v+185*v/1000), t < 2450 := by
  apply base_rows (r := 75) (d := 27*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 231 2450).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 231)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^46 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 2450).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 313 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+185*v/1000)
    omega
  omega
variable {k : ℕ}
def kz385 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 52) 2449 5 40) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 2650 < k)
    (all : ∀ t ∈ Active a n k, t < 2450) (top : a n < 2^46)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 2450 2650).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 52) 2449 5 40 := kz385.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 2450)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 2450) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 2450).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 230)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+185*v/1000), t < 2450 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+185*v/1000
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^46 := by
      have := reach_bound tr k 2450 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base2450 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 2650 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
theorem broad_upper (h : Trail a n) (hu : 0 < u) (small : u ≤ 230)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (2*v)).filter (u < ·)).card ≤ 13 ∧
    (Active a n (v+835*v/1000)).card ≤ 289 := by
  let k := v+185*v/1000
  let l := v+835*v/1000
  let m := 2*v
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  have bound := unrestricted h hu small lo hi cp fr
  have size : (Active a n k).card ≤ 2450 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 2450 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 2450) :
      13*v/1000+(2450+1) ≤ cnt (u*t) k l ∧
      12*v/1000+(289+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 289 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 59 := by
      by_contra! many
      have := Nat.mul_le_mul_right (13*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  refine ⟨?_,next⟩
  have last := local_rows h hu (by omega) (by unfold l; omega) lm cp fr next
    (fun t ht => (bound t (nested kl ht)).trans_le (by unfold l; omega))
    (est 1 (by decide) (by decide)).2
    (fun t ht _ => (est t (pos ht)
      (bound t (nested (kl.trans lm) ht))).2)
  by_contra! many
  have := Nat.mul_le_mul_right (12*v/1000) many
  unfold l m at *
  omega
end RatioBridge.High
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
theorem broad_reverse (bl : Blocked a n d v u)
    (hu : 201 ≤ u) (us : u ≤ 230) (lo : 25000 ≤ v)
    (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,pos,_,cp,last,fr,full⟩ := bl
  have miss : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have bound := unrestricted h pos us lo hi cp.symm miss
  have few := (broad_upper h pos us lo hi cp.symm miss).1
  have top : d*v < 2^46 := by
    have := reach_bound h (v+185*v/1000) 2450 (by omega) (by omega)
      bound n le_rfl
    rw [last] at this
    omega
  let ps := (Ioo u (2*u)).filter Nat.Prime
  have loss := prime_loss (l := 6) (s := ps) (by decide : 1 < 201)
    (Nat.mul_pos (by omega : 0 < d) hv) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨hu.trans (mem_Ioo.mp mem).1.le,pr⟩)
  have costs := returns_bound (s := ps.filter (d*v).Coprime)
    (L := u+1) h le_rfl last (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp mem).1
      rw [last] at full
      exact ⟨l,full z (by omega) (r.trans_le (Nat.mul_le_mul_right u hd)) c⟩)
  have sub : comesFrom a n (d*v) (u+1) ⊆
      (Active a n (2*v)).filter (u < ·) :=
    (incoming_active le_rfl).trans
      (filter_subset_filter _ (nested (Nat.mul_le_mul_right v hd)))
  have num : 33 ≤ ps.card := broad_primes hu (by omega)
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s := ps) (d*v).Coprime
  omega
end RatioBridge.High
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
theorem active_gap (below : ∀ x ∈ Active a n b, x < b) :
    Gap a n b 0 (Active a n b) :=
  ⟨below,fun i hi ge => mem_active.mpr ⟨i,hi,rfl,ge⟩,
    fun _ hx => mem_active.mp hx⟩
variable {k : ℕ}
def kz386 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 52) 2449 5 40) := PLift.up <| by
  decide +kernel
theorem no_full (h : Trail a n) (hk : 2650 < k)
    (all : ∀ t ∈ Active a n k, t < 2450) (top : a n < 2^46)
    (big : k ≤ a n) :
    (∀ y, 0 < y → y < k →
      (a n).Coprime y → Spent a n (a n) y) → False := by
  intro full
  let ps := (Ico 2450 2650).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 52) 2449 5 40 := kz386.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 2450)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 2450) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,full y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 2450).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
variable {u v d : ℕ}
theorem broad_forward (bl : Blocked a n d u v)
    (us : u ≤ 230) (lo : 25000 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,pos,hv,_,cp,last,fr,full⟩ := bl
  let k := v+185*v/1000
  let l := v+835*v/1000
  let S := Active a n l
  have bound := unrestricted h pos us lo hi cp fr
  have size : S.card ≤ 289 := (broad_upper h pos us lo hi cp fr).2
  have lk : k ≤ l := by unfold k l; omega
  have below : ∀ x ∈ S, x < l := fun x hx =>
    (bound x (nested lk hx)).trans (by unfold l; omega)
  have two := Nat.mul_le_mul_right v hd
  have top : a n < 2^46 := by
    have := reach_bound h k 2450 (by unfold k; omega) (by unfold k; omega)
      bound n le_rfl
    unfold k at *
    omega
  have cap : a n < k := by
    by_contra! big
    exact no_full h (by omega) bound top big
      (fun y hy lt => full y hy (lt.trans_le (by omega)))
  have pay := returns_bound (s := (Ico l (2*v)).filter (a n).Coprime)
    (L := l) h le_rfl rfl (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨le,lt⟩ := mem_Ico.mp mem
      exact ⟨le,full z (by unfold l at le; omega) (lt.trans_le two) c⟩)
  have sub : comesFrom a n (a n) l ⊆ (charged a n l S).image a := by
    intro z hz
    obtain ⟨i,im,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,e,ge⟩ := mem_filter.mp im
    have lt := mem_range.mp hi
    have c := h.cop i lt
    rw [e,last] at c
    have big := Nat.mul_le_mul_right u hd
    obtain ⟨j,hj,edge⟩ := h.least i lt u pos (by omega)
      (Nat.coprime_mul_iff_right.mp c).2
    rcases edge with ⟨x,y⟩|⟨x,y⟩
    · refine mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans lt),x.symm ▸ ge,?_⟩,x⟩
      rw [y]
      intro act
      obtain ⟨r,hr,eq,up⟩ := mem_active.mp act
      exact (ceiling_fresh h hr eq hv cp fr).not_ge
        ((show v ≤ l by unfold l; omega).trans up)
    have := ceiling_fresh h (hj.trans lt) x hv cp fr
    unfold l at ge
    omega
  have cost := (card_le_card sub).trans (card_image_le.trans
    (charge_bound h (active_gap below)))
  have num := narrow_count (h.pos n) (by unfold k at cap; omega)
    (by unfold l; omega : 0 < l) (by unfold l; omega : l ≤ 2*v)
  unfold cnt at num
  unfold l at *
  omega
end RatioBridge.High
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (six)
end RatioSieve
namespace RatioSieve
open Finset
theorem sharpSix {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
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
end RatioSieve
namespace RatioSieve
open Finset
theorem sharpSix_count {w a b : ℕ} (hw : 0 < w) (low : w ≤ 500000)
    (hab : a ≤ b) :
    1918*(b-a) ≤ 10000*(((Ioc a b).filter fun z => w.Coprime z).card+63) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := six hw low
  have le := (abs_le.mp (discrepancy prime hab)).1
  rw [coprime_set hw] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := mul_le_mul_of_nonneg_left (sharpSix prime size)
    (show 0 ≤ (b:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast hab))
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_mul,Nat.cast_add]
  push_cast
  linarith
end RatioSieve
namespace RatioBridge
open Finset RatioBatch
theorem from_quota {u k r : ℕ} (lo : 43 ≤ u)
    (top : u+k ≤ 625) (enough : r ≤ RatioBatch.cnt (Nat.factorial 25) u k) :
    r ≤ ((Ioo u (u+k+1)).filter Nat.Prime).card := by
  rw [cnt_eq] at enough
  apply enough.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨l,by omega⟩,
    sound (b := 25) (by omega) (by omega) cp⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz404 : PLift (∀ x : Fin 151, 43 ≤ x.val →
    9 ≤ ((Ioo x.val (2*x.val)).filter Nat.Prime).card ∧
    13 ≤ ((Ioo x.val (4*x.val)).filter Nat.Prime).card) := PLift.up <| by
  have quota : ∀ x : Fin 151, 43 ≤ x.val →
      9 ≤ RatioBatch.cnt (Nat.factorial 25) x.val (x.val-1) ∧
      13 ≤ RatioBatch.cnt (Nat.factorial 25) x.val (3*x.val-1) := by
    decide +kernel
  intro x hx
  obtain ⟨l,r⟩ := quota x hx
  have a := from_quota hx (by omega) l
  have b := from_quota hx (by omega) r
  rw [show x.val+(x.val-1)+1 = 2*x.val by omega] at a
  rw [show x.val+(3*x.val-1)+1 = 4*x.val by omega] at b
  exact ⟨a,b⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem spread_primes : ∀ x : Fin 151, 43 ≤ x.val →
    9 ≤ ((Ioo x.val (2*x.val)).filter Nat.Prime).card ∧
    13 ≤ ((Ioo x.val (4*x.val)).filter Nat.Prime).card := kz404.down
end RatioBridge
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def kz387 :
    PLift (378 ≤ RatioBatch.chunks (Nat.factorial 56) 290 1 2809) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reserve : 378 ≤ ((Ico 291 3100).filter Nat.Prime).card := by
  have count : 378 ≤ RatioBatch.chunks (Nat.factorial 56) 290 1 2809 := kz387.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
theorem base3100 (h : Trail a n) (hu : 0 < u) (small : u ≤ 290)
    (lo : 35000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^47)
    (safe : ∀ t ∈ Active a n (v+17*v/100), t < v+17*v/100) :
    ∀ t ∈ Active a n (v+17*v/100), t < 3100 := by
  apply base_rows (r := 80) (d := 26*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 291 3100).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 291)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^47 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 3100).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 378 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+17*v/100)
    omega
  omega
variable {k : ℕ}
def kz388 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 58) 3099 5 40) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 3300 < k)
    (all : ∀ t ∈ Active a n k, t < 3100) (top : a n < 2^47)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 3100 3300).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 58) 3099 5 40 := kz388.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 3100)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 3100) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 3100).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 290)
    (lo : 35000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+17*v/100), t < 3100 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+17*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^47 := by
      have := reach_bound tr k 3100 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base3100 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 3300 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
theorem broad_upper (h : Trail a n) (hu : 0 < u) (small : u ≤ 290)
    (lo : 35000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (2*v)).filter (u < ·)).card ≤ 9 ∧
    (Active a n (v+81*v/100)).card ≤ 328 := by
  let k := v+17*v/100
  let l := v+81*v/100
  let m := 2*v
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  have bound := unrestricted h hu small lo hi cp fr
  have size : (Active a n k).card ≤ 3100 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 3100 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 3100) :
      22*v/1000+(3100+1) ≤ cnt (u*t) k l ∧
      20*v/1000+(328+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 328 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 38 := by
      by_contra! many
      have := Nat.mul_le_mul_right (22*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  refine ⟨?_,next⟩
  have last := local_rows h hu (by omega) (by unfold l; omega) lm cp fr next
    (fun t ht => (bound t (nested kl ht)).trans_le (by unfold l; omega))
    (est 1 (by decide) (by decide)).2
    (fun t ht _ => (est t (pos ht)
      (bound t (nested (kl.trans lm) ht))).2)
  by_contra! many
  have := Nat.mul_le_mul_right (20*v/1000) many
  unfold l m at *
  omega
end RatioBridge.Plain
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
theorem broad_reverse (bl : Blocked a n d v u)
    (hu : 151 ≤ u) (us : u ≤ 290) (lo : 35000 ≤ v)
    (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,pos,_,cp,last,fr,full⟩ := bl
  have miss : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have bound := unrestricted h pos us lo hi cp.symm miss
  have few := (broad_upper h pos us lo hi cp.symm miss).1
  have top : d*v < 2^47 := by
    have := reach_bound h (v+17*v/100) 3100 (by omega) (by omega)
      bound n le_rfl
    rw [last] at this
    omega
  let ps := (Ioo u (2*u)).filter Nat.Prime
  have loss := prime_loss (l := 6) (s := ps) (by decide : 1 < 151)
    (Nat.mul_pos (by omega : 0 < d) hv) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨hu.trans (mem_Ioo.mp mem).1.le,pr⟩)
  have costs := returns_bound (s := ps.filter (d*v).Coprime)
    (L := u+1) h le_rfl last (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp mem).1
      rw [last] at full
      exact ⟨l,full z (by omega) (r.trans_le (Nat.mul_le_mul_right u hd)) c⟩)
  have sub : comesFrom a n (d*v) (u+1) ⊆
      (Active a n (2*v)).filter (u < ·) :=
    (incoming_active le_rfl).trans
      (filter_subset_filter _ (nested (Nat.mul_le_mul_right v hd)))
  have num : 26 ≤ ps.card := broad_primes hu (by omega)
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s := ps) (d*v).Coprime
  omega
end RatioBridge.Plain
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
theorem active_gap (below : ∀ x ∈ Active a n b, x < b) :
    Gap a n b 0 (Active a n b) :=
  ⟨below,fun i hi ge => mem_active.mpr ⟨i,hi,rfl,ge⟩,
    fun _ hx => mem_active.mp hx⟩
variable {k : ℕ}
def kz389 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 58) 3099 5 40) := PLift.up <| by
  decide +kernel
theorem no_full (h : Trail a n) (hk : 3300 < k)
    (all : ∀ t ∈ Active a n k, t < 3100) (top : a n < 2^47)
    (big : k ≤ a n) :
    (∀ y, 0 < y → y < k →
      (a n).Coprime y → Spent a n (a n) y) → False := by
  intro full
  let ps := (Ico 3100 3300).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 58) 3099 5 40 := kz389.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 3100)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 3100) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,full y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 3100).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
variable {u v d : ℕ}
theorem broad_forward (bl : Blocked a n d u v)
    (us : u ≤ 290) (lo : 35000 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,pos,hv,_,cp,last,fr,full⟩ := bl
  let k := v+17*v/100
  let l := v+81*v/100
  let S := Active a n l
  have bound := unrestricted h pos us lo hi cp fr
  have size : S.card ≤ 328 := (broad_upper h pos us lo hi cp fr).2
  have lk : k ≤ l := by unfold k l; omega
  have below : ∀ x ∈ S, x < l := fun x hx =>
    (bound x (nested lk hx)).trans (by unfold l; omega)
  have two := Nat.mul_le_mul_right v hd
  have top : a n < 2^47 := by
    have := reach_bound h k 3100 (by unfold k; omega) (by unfold k; omega)
      bound n le_rfl
    unfold k at *
    omega
  have cap : a n < k := by
    by_contra! big
    exact no_full h (by omega) bound top big
      (fun y hy lt => full y hy (lt.trans_le (by omega)))
  have pay := returns_bound (s := (Ico l (2*v)).filter (a n).Coprime)
    (L := l) h le_rfl rfl (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨le,lt⟩ := mem_Ico.mp mem
      exact ⟨le,full z (by unfold l at le; omega) (lt.trans_le two) c⟩)
  have sub : comesFrom a n (a n) l ⊆ (charged a n l S).image a := by
    intro z hz
    obtain ⟨i,im,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,e,ge⟩ := mem_filter.mp im
    have lt := mem_range.mp hi
    have c := h.cop i lt
    rw [e,last] at c
    have big := Nat.mul_le_mul_right u hd
    obtain ⟨j,hj,edge⟩ := h.least i lt u pos (by omega)
      (Nat.coprime_mul_iff_right.mp c).2
    rcases edge with ⟨x,y⟩|⟨x,y⟩
    · refine mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans lt),x.symm ▸ ge,?_⟩,x⟩
      rw [y]
      intro act
      obtain ⟨r,hr,eq,up⟩ := mem_active.mp act
      exact (ceiling_fresh h hr eq hv cp fr).not_ge
        ((show v ≤ l by unfold l; omega).trans up)
    have := ceiling_fresh h (hj.trans lt) x hv cp fr
    unfold l at ge
    omega
  have cost := (card_le_card sub).trans (card_image_le.trans
    (charge_bound h (active_gap below)))
  have num := narrow_count (h.pos n) (by unfold k at cap; omega)
    (by unfold l; omega : 0 < l) (by unfold l; omega : l ≤ 2*v)
  unfold cnt at num
  unfold l at *
  omega
end RatioBridge.Plain
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def kz390 :
    PLift (586 ≤ RatioBatch.chunks (Nat.factorial 72) 500 1 4599) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reserve : 586 ≤ ((Ico 501 5100).filter Nat.Prime).card := by
  have count : 586 ≤ RatioBatch.chunks (Nat.factorial 72) 500 1 4599 := kz390.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
theorem base5100 (h : Trail a n) (hu : 0 < u) (small : u ≤ 500)
    (lo : 50000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^50)
    (safe : ∀ t ∈ Active a n (v+17*v/100), t < v+17*v/100) :
    ∀ t ∈ Active a n (v+17*v/100), t < 5100 := by
  apply base_rows (r := 75) (d := 27*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 501 5100).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 501)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^50 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 5100).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 586 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+17*v/100)
    omega
  omega
variable {k : ℕ}
def kz391 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 73) 5099 5 40) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 5300 < k)
    (all : ∀ t ∈ Active a n k, t < 5100) (top : a n < 2^50)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 5100 5300).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 73) 5099 5 40 := kz391.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 5100)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 5100) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 5100).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 500)
    (lo : 50000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+17*v/100), t < 5100 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+17*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^50 := by
      have := reach_bound tr k 5100 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base5100 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 5300 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
theorem broad_upper (h : Trail a n) (hu : 0 < u) (small : u ≤ 500)
    (lo : 50000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (2*v)).filter (u < ·)).card ≤ 9 ∧
    (Active a n (v+81*v/100)).card ≤ 575 := by
  let k := v+17*v/100
  let l := v+81*v/100
  let m := 2*v
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  have bound := unrestricted h hu small lo hi cp fr
  have size : (Active a n k).card ≤ 5100 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 5100 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 5100) :
      10*v/1000+(5100+1) ≤ cnt (u*t) k l ∧
      20*v/1000+(575+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 575 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 75 := by
      by_contra! many
      have := Nat.mul_le_mul_right (10*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  refine ⟨?_,next⟩
  have last := local_rows h hu (by omega) (by unfold l; omega) lm cp fr next
    (fun t ht => (bound t (nested kl ht)).trans_le (by unfold l; omega))
    (est 1 (by decide) (by decide)).2
    (fun t ht _ => (est t (pos ht)
      (bound t (nested (kl.trans lm) ht))).2)
  by_contra! many
  have := Nat.mul_le_mul_right (20*v/1000) many
  unfold l m at *
  omega
end RatioBridge.Broad
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
theorem broad_reverse (bl : Blocked a n d v u)
    (hu : 151 ≤ u) (us : u ≤ 500) (lo : 50000 ≤ v)
    (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,pos,_,cp,last,fr,full⟩ := bl
  have miss : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have bound := unrestricted h pos us lo hi cp.symm miss
  have few := (broad_upper h pos us lo hi cp.symm miss).1
  have top : d*v < 2^50 := by
    have := reach_bound h (v+17*v/100) 5100 (by omega) (by omega)
      bound n le_rfl
    rw [last] at this
    omega
  let ps := (Ioo u (2*u)).filter Nat.Prime
  have loss := prime_loss (l := 6) (s := ps) (by decide : 1 < 151)
    (Nat.mul_pos (by omega : 0 < d) hv) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨hu.trans (mem_Ioo.mp mem).1.le,pr⟩)
  have costs := returns_bound (s := ps.filter (d*v).Coprime)
    (L := u+1) h le_rfl last (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp mem).1
      rw [last] at full
      exact ⟨l,full z (by omega) (r.trans_le (Nat.mul_le_mul_right u hd)) c⟩)
  have sub : comesFrom a n (d*v) (u+1) ⊆
      (Active a n (2*v)).filter (u < ·) :=
    (incoming_active le_rfl).trans
      (filter_subset_filter _ (nested (Nat.mul_le_mul_right v hd)))
  have num : 26 ≤ ps.card := broad_primes hu us
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s := ps) (d*v).Coprime
  omega
end RatioBridge.Broad
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
theorem active_gap (below : ∀ x ∈ Active a n b, x < b) :
    Gap a n b 0 (Active a n b) :=
  ⟨below,fun i hi ge => mem_active.mpr ⟨i,hi,rfl,ge⟩,
    fun _ hx => mem_active.mp hx⟩
variable {k : ℕ}
def kz392 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 73) 5099 5 40) := PLift.up <| by
  decide +kernel
theorem no_full (h : Trail a n) (hk : 5300 < k)
    (all : ∀ t ∈ Active a n k, t < 5100) (top : a n < 2^50)
    (big : k ≤ a n) :
    (∀ y, 0 < y → y < k →
      (a n).Coprime y → Spent a n (a n) y) → False := by
  intro full
  let ps := (Ico 5100 5300).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 73) 5099 5 40 := kz392.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 5100)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 5100) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,full y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 5100).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
variable {u v d : ℕ}
theorem broad_forward (bl : Blocked a n d u v)
    (us : u ≤ 500) (lo : 50000 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,pos,hv,_,cp,last,fr,full⟩ := bl
  let k := v+17*v/100
  let l := v+81*v/100
  let S := Active a n l
  have bound := unrestricted h pos us lo hi cp fr
  have size : S.card ≤ 575 := (broad_upper h pos us lo hi cp fr).2
  have lk : k ≤ l := by unfold k l; omega
  have below : ∀ x ∈ S, x < l := fun x hx =>
    (bound x (nested lk hx)).trans (by unfold l; omega)
  have two := Nat.mul_le_mul_right v hd
  have top : a n < 2^50 := by
    have := reach_bound h k 5100 (by unfold k; omega) (by unfold k; omega)
      bound n le_rfl
    unfold k at *
    omega
  have cap : a n < k := by
    by_contra! big
    exact no_full h (by omega) bound top big
      (fun y hy lt => full y hy (lt.trans_le (by omega)))
  have pay := returns_bound (s := (Ico l (2*v)).filter (a n).Coprime)
    (L := l) h le_rfl rfl (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨le,lt⟩ := mem_Ico.mp mem
      exact ⟨le,full z (by unfold l at le; omega) (lt.trans_le two) c⟩)
  have sub : comesFrom a n (a n) l ⊆ (charged a n l S).image a := by
    intro z hz
    obtain ⟨i,im,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,e,ge⟩ := mem_filter.mp im
    have lt := mem_range.mp hi
    have c := h.cop i lt
    rw [e,last] at c
    have big := Nat.mul_le_mul_right u hd
    obtain ⟨j,hj,edge⟩ := h.least i lt u pos (by omega)
      (Nat.coprime_mul_iff_right.mp c).2
    rcases edge with ⟨x,y⟩|⟨x,y⟩
    · refine mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans lt),x.symm ▸ ge,?_⟩,x⟩
      rw [y]
      intro act
      obtain ⟨r,hr,eq,up⟩ := mem_active.mp act
      exact (ceiling_fresh h hr eq hv cp fr).not_ge
        ((show v ≤ l by unfold l; omega).trans up)
    have := ceiling_fresh h (hj.trans lt) x hv cp fr
    unfold l at ge
    omega
  have cost := (card_le_card sub).trans (card_image_le.trans
    (charge_bound h (active_gap below)))
  have num := narrow_count (h.pos n) (by unfold k at cap; omega)
    (by unfold l; omega : 0 < l) (by unfold l; omega : l ≤ 2*v)
  unfold cnt at num
  unfold l at *
  omega
end RatioBridge.Broad
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
open Finset RatioBatch
theorem block33 {u l h : ℕ} (lo : l ≤ u) (hi : u ≤ h)
    (ok : 2 ≤ h ∧ h < 2*l ∧ 2*l ≤ 1600 ∧
      33 ≤ RatioBatch.cnt (Nat.factorial 40) h (2*l-1-h)) :
    33 ≤ ((Ioo u (2*u)).filter Nat.Prime).card := by
  obtain ⟨s,t,b,num⟩ := ok
  rw [cnt_eq] at num
  apply num.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,
    sound (b := 40) (by omega) (by omega) cp⟩
theorem broad_primes {u : ℕ} (hu : 501 ≤ u) (us : u ≤ 730) :
    33 ≤ ((Ioo u (2*u)).filter Nat.Prime).card := by
  by_cases a : u ≤ 610
  · exact block33 hu a (by decide +kernel)
  exact block33 (Nat.lt_of_not_ge a) us (by decide +kernel)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def kz393 :
    PLift (842 ≤ RatioBatch.chunks (Nat.factorial 88) 730 1 6919) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reserve : 842 ≤ ((Ico 731 7650).filter Nat.Prime).card := by
  have count : 842 ≤ RatioBatch.chunks (Nat.factorial 88) 730 1 6919 := kz393.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
theorem base7650 (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 65536 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^52)
    (safe : ∀ t ∈ Active a n (v+13*v/100), t < v+13*v/100) :
    ∀ t ∈ Active a n (v+13*v/100), t < 7650 := by
  apply base_rows (r := 104) (d := 20*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 731 7650).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 731)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^52 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 7650).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 842 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+13*v/100)
    omega
  omega
variable {k : ℕ}
def kz394 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 7900 < k)
    (all : ∀ t ∈ Active a n k, t < 7650) (top : a n < 2^52)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 7650 7900).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50 := kz394.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 7650)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 7650) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 7650).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 65536 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+13*v/100), t < 7650 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+13*v/100
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^52 := by
      have := reach_bound tr k 7650 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base7650 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 7900 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
theorem broad_upper (h : Trail a n) (hu : 0 < u) (small : u ≤ 730)
    (lo : 65536 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (2*v)).filter (u < ·)).card ≤ 13 ∧
    (Active a n (v+84*v/100)).card ≤ 840 := by
  let k := v+13*v/100
  let l := v+84*v/100
  let m := 2*v
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  have bound := unrestricted h hu small lo hi cp fr
  have size : (Active a n k).card ≤ 7650 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 7650 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 7650) :
      9*v/1000+(7650+1) ≤ cnt (u*t) k l ∧
      13*v/1000+(840+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 6000000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 840 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 110 := by
      by_contra! many
      have := Nat.mul_le_mul_right (9*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  refine ⟨?_,next⟩
  have last := local_rows h hu (by omega) (by unfold l; omega) lm cp fr next
    (fun t ht => (bound t (nested kl ht)).trans_le (by unfold l; omega))
    (est 1 (by decide) (by decide)).2
    (fun t ht _ => (est t (pos ht)
      (bound t (nested (kl.trans lm) ht))).2)
  by_contra! many
  have := Nat.mul_le_mul_right (13*v/1000) many
  unfold l m at *
  omega
end RatioBridge.Rise
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
theorem broad_reverse (bl : Blocked a n d v u)
    (hu : 501 ≤ u) (us : u ≤ 730) (lo : 65536 ≤ v)
    (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,pos,_,cp,last,fr,full⟩ := bl
  have miss : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have bound := unrestricted h pos us lo hi cp.symm miss
  have few := (broad_upper h pos us lo hi cp.symm miss).1
  have top : d*v < 2^52 := by
    have := reach_bound h (v+13*v/100) 7650 (by omega) (by omega)
      bound n le_rfl
    rw [last] at this
    omega
  let ps := (Ioo u (2*u)).filter Nat.Prime
  have loss := prime_loss (l := 6) (s := ps) (by decide : 1 < 501)
    (Nat.mul_pos (by omega : 0 < d) hv) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨hu.trans (mem_Ioo.mp mem).1.le,pr⟩)
  have costs := returns_bound (s := ps.filter (d*v).Coprime)
    (L := u+1) h le_rfl last (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp mem).1
      rw [last] at full
      exact ⟨l,full z (by omega) (r.trans_le (Nat.mul_le_mul_right u hd)) c⟩)
  have sub : comesFrom a n (d*v) (u+1) ⊆
      (Active a n (2*v)).filter (u < ·) :=
    (incoming_active le_rfl).trans
      (filter_subset_filter _ (nested (Nat.mul_le_mul_right v hd)))
  have num : 33 ≤ ps.card := broad_primes hu us
  have := card_le_card sub
  have := card_filter_add_card_filter_not (s := ps) (d*v).Coprime
  omega
end RatioBridge.Rise
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
theorem active_gap (below : ∀ x ∈ Active a n b, x < b) :
    Gap a n b 0 (Active a n b) :=
  ⟨below,fun i hi ge => mem_active.mpr ⟨i,hi,rfl,ge⟩,
    fun _ hx => mem_active.mp hx⟩
variable {k : ℕ}
def kz395 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50) := PLift.up <| by
  decide +kernel
theorem no_full (h : Trail a n) (hk : 7900 < k)
    (all : ∀ t ∈ Active a n k, t < 7650) (top : a n < 2^52)
    (big : k ≤ a n) :
    (∀ y, 0 < y → y < k →
      (a n).Coprime y → Spent a n (a n) y) → False := by
  intro full
  let ps := (Ico 7650 7900).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 90) 7649 5 50 := kz395.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 7650)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 7650) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,full y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 7650).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
variable {u v d : ℕ}
theorem broad_forward (bl : Blocked a n d u v)
    (us : u ≤ 730) (lo : 65536 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,pos,hv,_,cp,last,fr,full⟩ := bl
  let k := v+13*v/100
  let l := v+84*v/100
  let S := Active a n l
  have bound := unrestricted h pos us lo hi cp fr
  have size : S.card ≤ 840 := (broad_upper h pos us lo hi cp fr).2
  have lk : k ≤ l := by unfold k l; omega
  have below : ∀ x ∈ S, x < l := fun x hx =>
    (bound x (nested lk hx)).trans (by unfold l; omega)
  have two := Nat.mul_le_mul_right v hd
  have top : a n < 2^52 := by
    have := reach_bound h k 7650 (by unfold k; omega) (by unfold k; omega)
      bound n le_rfl
    unfold k at *
    omega
  have cap : a n < k := by
    by_contra! big
    exact no_full h (by omega) bound top big
      (fun y hy lt => full y hy (lt.trans_le (by omega)))
  have pay := returns_bound (s := (Ico l (2*v)).filter (a n).Coprime)
    (L := l) h le_rfl rfl (by
      intro z hz
      obtain ⟨mem,c⟩ := mem_filter.mp hz
      obtain ⟨le,lt⟩ := mem_Ico.mp mem
      exact ⟨le,full z (by unfold l at le; omega) (lt.trans_le two) c⟩)
  have sub : comesFrom a n (a n) l ⊆ (charged a n l S).image a := by
    intro z hz
    obtain ⟨i,im,rfl⟩ := mem_image.mp hz
    obtain ⟨hi,e,ge⟩ := mem_filter.mp im
    have lt := mem_range.mp hi
    have c := h.cop i lt
    rw [e,last] at c
    have big := Nat.mul_le_mul_right u hd
    obtain ⟨j,hj,edge⟩ := h.least i lt u pos (by omega)
      (Nat.coprime_mul_iff_right.mp c).2
    rcases edge with ⟨x,y⟩|⟨x,y⟩
    · refine mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans lt),x.symm ▸ ge,?_⟩,x⟩
      rw [y]
      intro act
      obtain ⟨r,hr,eq,up⟩ := mem_active.mp act
      exact (ceiling_fresh h hr eq hv cp fr).not_ge
        ((show v ≤ l by unfold l; omega).trans up)
    have := ceiling_fresh h (hj.trans lt) x hv cp fr
    unfold l at ge
    omega
  have cost := (card_le_card sub).trans (card_image_le.trans
    (charge_bound h (active_gap below)))
  have num := narrow_count (h.pos n) (by unfold k at cap; omega)
    (by unfold l; omega : 0 < l) (by unfold l; omega : l ≤ 2*v)
  unfold cnt at num
  unfold l at *
  omega
end RatioBridge.Rise
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
theorem narrow_count {lo hi : ℕ} (hp : 0 < t) (ht : t ≤ 500000)
    (hl : 0 < lo) (hs : lo ≤ hi) :
    1918*(hi-lo) ≤ 10000*(cnt t lo hi+63) := by
  have p := RatioSieve.sharpSix_count hp ht (by omega : lo-1 ≤ hi-1)
  have eq : Ioc (lo-1) (hi-1) = Ico lo hi := by ext; simp; omega
  rw [eq,show hi-1-(lo-1) = hi-lo by omega] at p
  exact p
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
def kz396 :
    PLift (204 ≤ RatioBatch.chunks (Nat.factorial 39) 150 1 1349) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reserve : 204 ≤ ((Ico 151 1500).filter Nat.Prime).card := by
  have count : 204 ≤ RatioBatch.chunks (Nat.factorial 39) 150 1 1349 := kz396.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
theorem base1500 (h : Trail a n) (hu : 0 < u) (small : u ≤ 150)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^43)
    (safe : ∀ t ∈ Active a n (v+v/4), t < v+v/4) :
    ∀ t ∈ Active a n (v+v/4), t < 1500 := by
  apply base_rows (r := 46) (d := 44*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 151 1500).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 8) (by decide : 1 < 151)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^43 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 1500).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 204 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+v/4)
    omega
  omega
variable {k : ℕ}
def kz397 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 42) 1499 5 40) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 1700 < k)
    (all : ∀ t ∈ Active a n k, t < 1500) (top : a n < 2^43)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 1500 1700).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 42) 1499 5 40 := kz397.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 1500)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 1500) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 1500).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 150)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+v/4), t < 1500 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+v/4
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^43 := by
      have := reach_bound tr k 1500 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base1500 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 1700 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
open RatioSieve
set_option maxRecDepth 8192 in
def kz405 : PLift (∀ x : Fin 151, 0 < x.val →
    4/15 ≤ density x.val.primeFactors ∧ x.val.primeFactors.card ≤ 3) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
theorem small_rate : ∀ x : Fin 151, 0 < x.val →
    4/15 ≤ density x.val.primeFactors ∧ x.val.primeFactors.card ≤ 3 := kz405.down
theorem small_window (hu : 0 < u) (us : u ≤ 150)
    (lo : 25000 ≤ v) :
    42*v/1000+(185+1) ≤ cnt (u*1) (v+13*v/20) (v+21*v/25) := by
  let l := v+13*v/20
  let m := v+21*v/25
  have pr : ∀ p ∈ u.primeFactors, p.Prime :=
    fun p h => (Nat.mem_primeFactors.mp h).1
  obtain ⟨den,sz⟩ := small_rate ⟨u,by omega⟩ hu
  change 4/15 ≤ density u.primeFactors at den
  change u.primeFactors.card ≤ 3 at sz
  have inc := (abs_le.mp (discrepancy pr
    (show l-1 ≤ m-1 by unfold l m; omega))).1
  have eq : Ioc (l-1) (m-1) = Ico l m := by
    ext; simp only [mem_Ioc,mem_Ico]; unfold l m; omega
  rw [coprime_set hu,eq] at inc
  have fac := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) sz
  have len : (0:ℚ) ≤ (↑(m-1 : ℕ) : ℚ)-(↑(l-1 : ℕ) : ℚ) :=
    sub_nonneg.mpr (by exact_mod_cast (show l-1 ≤ m-1 by unfold l m; omega))
  have cnt0 : 4*(m-1) ≤ 4*(l-1)+15*(((Ico l m).filter u.Coprime).card+7) := by
    rw [← Nat.cast_le (α := ℚ)]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left den len]
  rw [mul_one]
  change _ ≤ ((Ico l m).filter u.Coprime).card
  unfold l m at *
  omega
theorem five_upper (h : Trail a n) (hu : 0 < u) (small : u ≤ 150)
    (lo : 25000 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (v+21*v/25)).filter (u < ·)).card ≤ 5 := by
  let k := v+v/4
  let l := v+13*v/20
  let m := v+21*v/25
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  have bound := unrestricted h hu small lo hi cp fr
  have size : (Active a n k).card ≤ 1500 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 1500 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 1500) :
      14*v/1000+(1500+1) ≤ cnt (u*t) k l ∧
      264*v/10000+(185+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 500000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 185 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 35 := by
      by_contra! many
      have := Nat.mul_le_mul_right (14*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  have last := local_rows h hu (by omega) (by unfold l; omega) lm cp fr next
    (fun t ht => (bound t (nested kl ht)).trans_le (by unfold l; omega))
    (small_window hu small lo)
    (fun t ht _ => (est t (pos ht)
      (bound t (nested (kl.trans lm) ht))).2)
  by_contra! many
  have := Nat.mul_le_mul_right (264*v/10000) many
  unfold l m at *
  omega
end RatioBridge.Spread
namespace RatioBridge.Spread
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
theorem local_returns (h : Trail a n) (bc : b ≤ c)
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
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
def shared (b c t : ℕ) := (Ico b c).filter (t.Coprime ·)
theorem lift_row (h : Trail a n) (bc : b ≤ c)
    (below : ∀ x ∈ Active a n b, x < b) (ht : t ∈ Active a n c)
    (hy : 0 < y) (lt : y < t)
    (rich : (shared b c t).card + 4*((Active a n b).card+1) <
      2*(shared b c (t*y)).card) : y ∈ Active a n b := by
  by_contra miss
  let s := Active a n b
  let xs := shared b c t ∩ Active a n t
  let ys := shared b c (t*y)
  have cost : (shared b c t).card ≤ 2*(xs.card+s.card+1) :=
    local_returns h bc below ht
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
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {n v u t p d : ℕ} {a : ℕ → ℕ}
theorem spread_lift (h : Trail a n) (lo : 25000 ≤ v)
    (hu : 43 ≤ u) (us : u ≤ 150) (pr : p.Prime) (up : u < p)
    (top : ∀ x ∈ Active a n (v+21*v/25), x < 1500)
    (few : (Active a n (v+21*v/25)).card ≤ u+5)
    (ht : t ∈ Active a n (2*v)) (pt : p ≤ t) :
    p ∈ Active a n (v+21*v/25) := by
  let b := v+21*v/25
  have bc : b ≤ 2*v := by unfold b; omega
  rcases pt.eq_or_lt with e|lt
  · exact e.symm ▸ nested bc ht
  refine lift_row h bc (fun x hx => (top x hx).trans (by omega))
    ht pr.pos lt ?_
  let s := shared b (2*v) t
  let r := shared b (2*v) (t*p)
  let z := s \ r
  have div (x : ℕ) (hx : x ∈ z) : p ∣ x := by
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hx
    obtain ⟨mem,cp⟩ := mem_filter.mp mem
    by_contra no
    exact miss (mem_filter.mpr ⟨mem,Nat.coprime_mul_iff_left.mpr
      ⟨cp,pr.coprime_iff_not_dvd.mpr no⟩⟩)
  have span := Nat.div_le_div_right bc (c := p)
  have size : z.card ≤ (2*v)/p-b/p+1 := by
    have count : (Icc (b/p) (2*v/p)).card ≤ (2*v)/p-b/p+1 := by
      rw [Nat.card_Icc]; omega
    refine le_trans ?_ count
    apply card_le_card_of_injOn (fun x => x/p)
    · intro x hx
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hx).1).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right l,Nat.div_le_div_right r.le⟩
    intro x hx y hy eq
    change x/p = y/p at eq
    rw [← Nat.div_mul_cancel (div x hx),eq,Nat.div_mul_cancel (div y hy)]
  have many : 1918*(2*v-b) ≤ 10000*(s.card+63) :=
    narrow_count (by omega) ((top t (nested bc ht)).le.trans (by decide))
      (by unfold b; omega) bc
  have width : (2*v/p-b/p)*p ≤ 2*v-b+p := by
    rw [Nat.sub_mul]
    have := Nat.div_mul_le_self (2*v) p
    have := (Nat.div_lt_iff_lt_mul pr.pos).mp (Nat.lt_succ_self (b/p))
    rw [Nat.succ_mul] at this
    omega
  have net : s.card ≤ z.card+r.card := by
    have cover : s ⊆ z ∪ r := by
      intro x hx
      by_cases mem : x ∈ r
      · exact mem_union_right _ mem
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,mem⟩)
    exact (card_le_card cover).trans (card_union_le _ _)
  change s.card+4*((Active a n b).card+1) < 2*r.card
  change (Active a n b).card ≤ u+5 at few
  by_cases sm : u ≤ 110
  · have := (Nat.mul_le_mul_left (2*v/p-b/p)
      (show 44 ≤ p by omega)).trans width
    have xp : z.card ≤ (2*v-b)/44+2 := by
      by_cases big : 2*v/p-b/p = 0
      · omega
      have := Nat.mul_le_mul_left (2*v/p-b/p-1) (show 44 ≤ p by omega)
      rw [Nat.sub_mul _ 1 p,one_mul] at this
      omega
    unfold b at *
    omega
  have xp : z.card ≤ (2*v-b)/111+2 := by
    have := Nat.mul_le_mul_left (2*v/p-b/p-1) (show 111 ≤ p by omega)
    rw [Nat.sub_mul _ 1 p,one_mul] at this
    omega
  unfold b at *
  omega
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {n v u d : ℕ} {a : ℕ → ℕ}
theorem spread_reverse (bl : Blocked a n d v u)
    (hu : 43 ≤ u) (us : u ≤ 150) (lo : 25000 ≤ v)
    (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,pos,_,cp,last,fr,full⟩ := bl
  have miss : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  let b := v+21*v/25
  let S := Active a n b
  let T := S.filter (u < ·)
  have bound := unrestricted h pos us lo hi cp.symm miss
  have small : ∀ x ∈ S, x < 1500 :=
    fun x hx => bound x (nested (by unfold b; omega : v+v/4 ≤ b) hx)
  have five : T.card ≤ 5 := five_upper h pos us lo hi cp.symm miss
  have few : S.card ≤ u+5 := by
    have sub : S ⊆ Icc 1 u ∪ T := by
      intro x hx
      rcases le_or_gt x u with le | gt
      · obtain ⟨i,hi,rfl,_⟩ := mem_active.mp hx
        exact mem_union_left _ (mem_Icc.mpr ⟨h.pos i,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  let ps := (Ioo u (d*u)).filter Nat.Prime
  let good := ps.filter (d*v).Coprime
  have use : good ⊆ T := by
    intro p hp
    obtain ⟨hp,co⟩ := mem_filter.mp hp
    obtain ⟨mem,pr⟩ := mem_filter.mp hp
    obtain ⟨up,lt⟩ := mem_Ioo.mp mem
    have inc := returns_bound (s := {p}) (L := p) h le_rfl last (by
      intro z hz
      rw [mem_singleton.mp hz]
      rw [last] at full
      exact ⟨le_rfl,full _ pr.pos lt co⟩)
    rw [card_singleton] at inc
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (comesFrom a n (d*v) p).card
      by omega)
    obtain ⟨act,pt⟩ := mem_filter.mp (incoming_active le_rfl ht)
    exact mem_filter.mpr ⟨spread_lift h lo hu us pr up small few
      (nested (Nat.mul_le_mul_right v hd) act) pt,up⟩
  have top : d*v < 2^43 := by
    have := reach_bound h (v+v/4) 1500 (by omega) (by omega)
      bound n le_rfl
    rw [last] at this
    omega
  have lim := (card_le_card use).trans five
  have eq : good.card+_ = ps.card :=
    card_filter_add_card_filter_not (s := ps) (d*v).Coprime
  have enough (k : ℕ) (hk : k ≤ d) :
      ((Ioo u (k*u)).filter Nat.Prime).card ≤ ps.card := by
    apply card_le_card
    exact filter_subset_filter _ (Ioo_subset_Ioo le_rfl
      (Nat.mul_le_mul_right u hk))
  have prime (p : ℕ) (hp : p ∈ ps) : 43 ≤ p ∧ p.Prime :=
    ⟨hu.trans (mem_Ioo.mp (mem_filter.mp hp).1).1.le,(mem_filter.mp hp).2⟩
  obtain ⟨low,high⟩ := spread_primes ⟨u,by omega⟩ hu
  have vp := Nat.mul_pos (by omega : 0 < d) hv
  by_cases large : 4 ≤ d
  · have := high.trans (enough 4 large)
    have := prime_loss (l := 7) (by decide : 1 < 43) vp
      (top.trans_le (by decide)) prime
    omega
  have := low.trans (enough 2 hd)
  have := prime_loss (l := 3) (by decide : 1 < 43) vp
    ((Nat.mul_le_mul (by omega : d ≤ 3) hi).trans_lt (by decide)) prime
  omega
end RatioBridge.Spread
namespace RatioBridge
export _root_.BandsTen.RatioBridge (Away)
theorem bandsSix : Away 43 150 25000 250000 ∧
    Away 151 200 25000 250000 ∧ Away 201 230 25000 250000 ∧
    Away 151 290 35000 250000 ∧ Away 151 500 50000 250000 ∧
    Away 501 730 65536 250000 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro a n d u v l h b c _ bl
  · exact bl.elim (fun w => broad_forward w (by omega) b c)
      (fun w => Spread.spread_reverse w l h b c)
  · exact bl.elim (fun w => broad_forward w h b c)
      (fun w => broad_reverse w l h b c)
  · exact bl.elim (fun w => High.broad_forward w h b c)
      (fun w => High.broad_reverse w l h b c)
  · exact bl.elim (fun w => Plain.broad_forward w h b c)
      (fun w => Plain.broad_reverse w l h b c)
  · exact bl.elim (fun w => Broad.broad_forward w h b c)
      (fun w => Broad.broad_reverse w l h b c)
  · exact bl.elim (fun w => Rise.broad_forward w h b c)
      (fun w => Rise.broad_reverse w l h b c)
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
def quotaDyad (v : ℕ) : Prop :=
  159 ≤ (Pool v (2*v)).card ∧ v+180 ≤ 20*(Pool v (2*v)).card
def quotaTest (l h b k r : ℕ) : Prop :=
  let n := k*128
  let x := blocks b.factorial h 128 k + odds b.factorial (h+2*n) r
  2 ≤ h ∧ h+2*(n+r) ≤ 2*l ∧ h+2*(n+r) ≤ b^2 ∧
    159 ≤ x ∧ h+180 ≤ 20*x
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
set_option maxHeartbeats 8000000 in
def kz282 :
    PLift (quotaTest 1250 1288 51 4 94) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy1 {v : ℕ} (lo : 1250 ≤ v) (hi : v ≤ 1288) :
    quotaDyad v := quota_use kz282.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz283 :
    PLift (quotaTest 1289 1326 51 4 114) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy2 {v : ℕ} (lo : 1289 ≤ v) (hi : v ≤ 1326) :
    quotaDyad v := quota_use kz283.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz284 :
    PLift (quotaTest 1327 1426 52 4 102) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy3 {v : ℕ} (lo : 1327 ≤ v) (hi : v ≤ 1426) :
    quotaDyad v := quota_use kz284.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz285 :
    PLift (quotaTest 1427 1618 54 4 106) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy4 {v : ℕ} (lo : 1427 ≤ v) (hi : v ≤ 1618) :
    quotaDyad v := quota_use kz285.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz286 :
    PLift (quotaTest 1619 1978 57 4 118) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy5 {v : ℕ} (lo : 1619 ≤ v) (hi : v ≤ 1978) :
    quotaDyad v := quota_use kz286.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz287 :
    PLift (quotaTest 1979 2686 63 4 124) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy6 {v : ℕ} (lo : 1979 ≤ v) (hi : v ≤ 2686) :
    quotaDyad v := quota_use kz287.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz288 :
    PLift (quotaTest 2687 3690 74 6 74) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy7 {v : ℕ} (lo : 2687 ≤ v) (hi : v ≤ 3690) :
    quotaDyad v := quota_use kz288.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz289 :
    PLift (quotaTest 3691 5058 86 9 10) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy8 {v : ℕ} (lo : 3691 ≤ v) (hi : v ≤ 5058) :
    quotaDyad v := quota_use kz289.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz290 :
    PLift (quotaTest 5059 6906 101 12 70) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy9 {v : ℕ} (lo : 5059 ≤ v) (hi : v ≤ 6906) :
    quotaDyad v := quota_use kz290.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz291 :
    PLift (quotaTest 6907 9342 118 17 60) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy10 {v : ℕ} (lo : 6907 ≤ v) (hi : v ≤ 9342) :
    quotaDyad v := quota_use kz291.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz292 :
    PLift (quotaTest 9343 12540 137 24 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy11 {v : ℕ} (lo : 9343 ≤ v) (hi : v ≤ 12540) :
    quotaDyad v := quota_use kz292.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz293 :
    PLift (quotaTest 12541 16656 159 32 117) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy12 {v : ℕ} (lo : 12541 ≤ v) (hi : v ≤ 16656) :
    quotaDyad v := quota_use kz293.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz294 :
    PLift (quotaTest 16657 21942 183 44 54) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy13 {v : ℕ} (lo : 16657 ≤ v) (hi : v ≤ 21942) :
    quotaDyad v := quota_use kz294.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz295 :
    PLift (quotaTest 21943 28668 210 59 57) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy14 {v : ℕ} (lo : 21943 ≤ v) (hi : v ≤ 28668) :
    quotaDyad v := quota_use kz295.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz296 :
    PLift (quotaTest 28669 37222 240 78 74) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy15 {v : ℕ} (lo : 28669 ≤ v) (hi : v ≤ 37222) :
    quotaDyad v := quota_use kz296.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz297 :
    PLift (quotaTest 37223 47920 273 103 79) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy16 {v : ℕ} (lo : 37223 ≤ v) (hi : v ≤ 47920) :
    quotaDyad v := quota_use kz297.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz298 :
    PLift (quotaTest 47921 61260 310 135 11) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy17 {v : ℕ} (lo : 47921 ≤ v) (hi : v ≤ 61260) :
    quotaDyad v := quota_use kz298.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz299 :
    PLift (quotaTest 61261 77680 351 175 21) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy18 {v : ℕ} (lo : 61261 ≤ v) (hi : v ≤ 77680) :
    quotaDyad v := quota_use kz299.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz300 :
    PLift (quotaTest 77681 97828 395 224 95) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy19 {v : ℕ} (lo : 77681 ≤ v) (hi : v ≤ 97828) :
    quotaDyad v := quota_use kz300.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz301 :
    PLift (quotaTest 97829 122272 443 286 85) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy20 {v : ℕ} (lo : 97829 ≤ v) (hi : v ≤ 122272) :
    quotaDyad v := quota_use kz301.down lo hi
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz302 :
    PLift (quotaTest 122273 151700 495 362 87) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy21 {v : ℕ} (lo : 122273 ≤ v) (hi : v ≤ 151700) :
    quotaDyad v := quota_use kz302.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz303 :
    PLift (quotaTest 151701 186960 551 454 109) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy22 {v : ℕ} (lo : 151701 ≤ v) (hi : v ≤ 186960) :
    quotaDyad v := quota_use kz303.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz304 :
    PLift (quotaTest 186961 229060 612 565 111) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy23 {v : ℕ} (lo : 186961 ≤ v) (hi : v ≤ 229060) :
    quotaDyad v := quota_use kz304.down lo hi
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz305 :
    PLift (quotaTest 229061 250000 677 812 125) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem dy24 {v : ℕ} (lo : 229061 ≤ v) (hi : v ≤ 250000) :
    quotaDyad v := quota_use kz305.down lo hi
end RatioBridge
namespace RatioBridge
theorem dyads {v : ℕ} (lo : 1250 ≤ v) (hi : v ≤ 250000) :
    quotaDyad v := by
  by_cases h1 : v ≤ 1288
  · exact dy1 lo h1
  by_cases h2 : v ≤ 1326
  · exact dy2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 1426
  · exact dy3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 1618
  · exact dy4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 1978
  · exact dy5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 2686
  · exact dy6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 3690
  · exact dy7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 5058
  · exact dy8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 6906
  · exact dy9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 9342
  · exact dy10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 12540
  · exact dy11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 16656
  · exact dy12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 21942
  · exact dy13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 28668
  · exact dy14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 37222
  · exact dy15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 47920
  · exact dy16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 61260
  · exact dy17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 77680
  · exact dy18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 97828
  · exact dy19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 122272
  · exact dy20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 151700
  · exact dy21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 186960
  · exact dy22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 229060
  · exact dy23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 250000
  · exact dy24 (Nat.lt_of_not_ge h23) h24
  exact (h24 hi).elim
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
export _root_.UFarFive.FarSquarePart.RatioBridge (Visit)
export _root_.BandsTen.RatioBridge (pair_charges)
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
export _root_.UTopNine.RatioBridge (Active mem_active prime_loss)
export _root_.BandsTen.RatioBridge (FullTo Rows Stock)
variable {b c U V H e f : ℕ} {q : Finset ℕ}
export _root_.BandsTen.RatioBridge (two_rows)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
export _root_.BandsTen.RatioBridge (grid_lower paid_visit)
theorem grid_cost (h : Trail a n) (hu : 1 < u) (uv : u < v)
    (vb : v < b) (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (nu : a n ≠ u) (nv : a n ≠ v)
    (hp : ∀ p ∈ s, v < p ∧ p < b ∧ p.Prime)
    (hq : ∀ p ∈ q, u < p ∧ p < c ∧ p ≤ v ∧ p.Prime ∧ p.Coprime v)
    (high : ∀ i ≤ n, a i < H) (he : H ≤ v^(e+1)) (hf : H ≤ u^(f+1))
    {g : ℕ} (hg : v ≤ u^(g+1)) :
    ∃ i j, i ≤ s.card ∧ j ≤ q.card ∧
      i*(j-g) + (Rows a n v c).card*(q.card-j-f) +
        (Rows a n u b).card*(s.card-i-e) ≤ v+u+b+2 := by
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
  have paid := combined_budget h uv (G.image D) (by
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
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (other)
open RatioBalance
export _root_.UFinishFour.RatioBridge (height)
export _root_.BandsTen.RatioBridge (clip_grid Roof)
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
    (cv : c ≤ v) (hg : v < u^(g+1))
    (ps : p ⊆ s) (rq : r ⊆ q)
    (pb : ∀ z ∈ p, z < b) (rc : ∀ z ∈ r, z < c) :
    (p.card-e)*(r.card-g-f-g) ≤ 2*(v+u+b+2) := by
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
      exact ⟨w.1,rc z hz,(rc z hz).le.trans cv,w.2.2,co.symm⟩)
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
export _root_.BandsTen.RatioBridge (reserve_cut pool_sub)
theorem cross_count (hu : 1 < u) (uv : u < v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (w : W ≤ 2*u) (wv : W ≤ v)
    (he : Roof (2*v) ≤ v^(e+1)) (hf : Roof (2*v) ≤ u^(f+1))
    (hg : v < u^(g+1)) :
    ((Pool v (2*v)).card-(2*e+1))*((Pool u W).card-(2*f+2*g+1)) ≤
      2*(3*v+u+1) := by
  by_cases p : e < (Pool v (2*v)).card
  · by_cases q : f < (Pool u W).card
    · obtain ⟨b,hb,bv,lp⟩ := reserve_cut (hu.trans uv) le_rfl he p
      obtain ⟨c,hc,cw,lq⟩ := reserve_cut hu w hf q
      have cost := cross_limit uv bl hb hc (cw.le.trans wv) hg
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
theorem dyad_limit (lo : 1250 ≤ u) (hi : v ≤ 250000)
    (uv : 2*u ≤ v) (bl : Blocked a n d u v ∨ Blocked a n d v u)
    (pu : quotaDyad u) (pv : quotaDyad v) : False := by
  have he : Roof (2*v) ≤ v^(4+1) := by
    have lv : 1250 ≤ v := by omega
    have q : v ≤ v^4 := Nat.le_self_pow (by decide) v
    unfold Roof
    calc
      _ ≤ 2*v^4+2*v*((3*v)*(2*v*(2*v))) := by gcongr <;> omega
      _ = v^4*26 := by ring
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hf : Roof (2*v) ≤ u^(7+1) := by
    calc
      _ ≤ Roof (2*250000) := by unfold Roof; gcongr
      _ ≤ 1250^(7+1) := by decide
      _ ≤ _ := Nat.pow_le_pow_left lo _
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 1250^(1+1)) (Nat.pow_le_pow_left lo _)
  have bound := cross_count (by omega) (by omega) bl le_rfl uv he hf hg
  have x := pv.2
  have y := pu.1
  have := Nat.mul_le_mul_left ((Pool v (2*v)).card - (2*4+1))
    (show 142 ≤ (Pool u (2*u)).card-(2*7+2*1+1) by omega)
  omega
end RatioBridge
namespace RatioBridge
theorem dyad_end {a : ℕ → ℕ} {n u v d : ℕ}
    (lo : 1250 ≤ u) (hi : v ≤ 250000) (uv : 2*u ≤ v)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  dyad_limit lo hi uv bl (dyads lo (by omega)) (dyads (by omega) hi)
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
theorem sweep_cost (h : Trail a n) (hu : 1 < u) (uv : u < v)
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
variable {q p r : Finset ℕ} {b c e f : ℕ}
theorem sweep_limit (uv : u < v)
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
  obtain ⟨i,l,_,_,cost⟩ := sweep_cost hj hu uv hp.width cp miss nu nv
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
theorem sweep_count (hu : 1 < u) (uv : u < v)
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
      have cost := sweep_limit uv bl hb hc (cw.le.trans w) hg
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
open Finset RatioBatch
export _root_.BandsTen.RatioBridge (forkTest)
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use Away)
def kz306 :
    PLift (forkTest 3500 4160 84 11 0 217 1) := PLift.up <| by
  decide +kernel
theorem near_all : Away 1250 250000 7000 250000 := by
  intro a n d u v lo hu lv hi uv bl
  by_cases far : 2*u ≤ v
  · exact dyad_end lo hi far bl
  obtain ⟨_,pu⟩ := dyads lo hu
  obtain ⟨_,pv⟩ := dyads (by omega) hi
  have he : Roof (2*v) ≤ v^(4+1) := by
    have lv : 1250 ≤ v := by omega
    have q : v ≤ v^4 := Nat.le_self_pow (by decide) v
    unfold Roof
    calc
      _ ≤ 2*v^4+2*v*((3*v)*(2*v*(2*v))) := by gcongr <;> omega
      _ = v^4*26 := by ring
      _ ≤ v^4*v := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hf : Roof (2*v) ≤ u^(7+1) := by
    calc
      _ ≤ Roof (2*250000) := by unfold Roof; gcongr
      _ ≤ 1250^(7+1) := by decide
      _ ≤ _ := Nat.pow_le_pow_left lo _
  have hg : v < u^(1+1) :=
    lt_of_lt_of_le (by omega : v < 1250^(1+1)) (Nat.pow_le_pow_left lo _)
  have bound := sweep_count (by omega) uv bl le_rfl he hf hg
  let x := (Pool v (2*v)).card-9
  let y := (Pool u (2*u)).card-17
  change x*y ≤ 2*(3*v+3*u+1) at bound
  have large : 200 ≤ y := by
    unfold y
    by_cases small : u ≤ 4160
    · have := fork_use kz306.down
        (by omega : 3500 ≤ u) small
      omega
    omega
  have xv : v ≤ 20*x := by unfold x; omega
  have yu : u ≤ 20*y+160 := by unfold y; omega
  have hx : 120 ≤ x := by omega
  have prod := Nat.mul_le_mul_right (y-200) hx
  have eq : x*y = x*(y-200)+x*200 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel large]
  omega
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
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
theorem short_step {v l h b k r m : ℕ}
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
def kz307 :
    PLift (forkTest 7125 12840 120 5 65 (11*12840+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot1 {v : ℕ} (lo : 12500 ≤ v) (hi : v ≤ 12840) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz307.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz308 :
    PLift (forkTest 7319 13176 121 5 91 (11*13176+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot2 {v : ℕ} (lo : 12841 ≤ v) (hi : v ≤ 13176) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz308.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz309 :
    PLift (forkTest 7511 13566 123 5 88 (11*13566+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot3 {v : ℕ} (lo : 13177 ≤ v) (hi : v ≤ 13566) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz309.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz310 :
    PLift (forkTest 7733 13996 125 5 95 (11*13996+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot4 {v : ℕ} (lo : 13567 ≤ v) (hi : v ≤ 13996) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz310.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz311 :
    PLift (forkTest 7978 14478 127 5 99 (11*14478+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot5 {v : ℕ} (lo : 13997 ≤ v) (hi : v ≤ 14478) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz311.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz312 :
    PLift (forkTest 8253 14908 129 6 31 (11*14908+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot6 {v : ℕ} (lo : 14479 ≤ v) (hi : v ≤ 14908) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz312.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz313 :
    PLift (forkTest 8498 15318 131 6 71 (11*15318+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot7 {v : ℕ} (lo : 14909 ≤ v) (hi : v ≤ 15318) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz313.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz314 :
    PLift (forkTest 8732 15726 133 6 101 (11*15726+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot8 {v : ℕ} (lo : 15319 ≤ v) (hi : v ≤ 15726) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz314.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz315 :
    PLift (forkTest 8964 16110 134 7 13 (11*16110+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot9 {v : ℕ} (lo : 15727 ≤ v) (hi : v ≤ 16110) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz315.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz316 :
    PLift (forkTest 9183 16572 136 7 1 (11*16572+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot10 {v : ℕ} (lo : 16111 ≤ v) (hi : v ≤ 16572) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz316.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz317 :
    PLift (forkTest 9447 17000 138 7 51 (11*17000+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot11 {v : ℕ} (lo : 16573 ≤ v) (hi : v ≤ 17000) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz317.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz318 :
    PLift (forkTest 9691 17392 140 7 99 (11*17392+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot12 {v : ℕ} (lo : 17001 ≤ v) (hi : v ≤ 17392) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz318.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz319 :
    PLift (forkTest 9914 17836 141 7 100 (11*17836+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot13 {v : ℕ} (lo : 17393 ≤ v) (hi : v ≤ 17836) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz319.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz320 :
    PLift (forkTest 10167 18268 143 8 9 (11*18268+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot14 {v : ℕ} (lo : 17837 ≤ v) (hi : v ≤ 18268) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz320.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz321 :
    PLift (forkTest 10413 18718 145 8 30 (11*18718+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot15 {v : ℕ} (lo : 18269 ≤ v) (hi : v ≤ 18718) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz321.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz322 :
    PLift (forkTest 10670 19236 147 8 28 (11*19236+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot16 {v : ℕ} (lo : 18719 ≤ v) (hi : v ≤ 19236) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz322.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz323 :
    PLift (forkTest 10965 19776 149 8 53 (11*19776+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot17 {v : ℕ} (lo : 19237 ≤ v) (hi : v ≤ 19776) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz323.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz324 :
    PLift (forkTest 11273 20326 151 8 86 (11*20326+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot18 {v : ℕ} (lo : 19777 ≤ v) (hi : v ≤ 20326) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz324.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz325 :
    PLift (forkTest 11586 20920 153 8 102 (11*20920+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot19 {v : ℕ} (lo : 20327 ≤ v) (hi : v ≤ 20920) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz325.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz326 :
    PLift (forkTest 11925 21516 155 9 15 (11*21516+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot20 {v : ℕ} (lo : 20921 ≤ v) (hi : v ≤ 21516) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz326.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz327 :
    PLift (forkTest 12265 22090 157 9 68 (11*22090+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot21 {v : ℕ} (lo : 21517 ≤ v) (hi : v ≤ 22090) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz327.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz328 :
    PLift (forkTest 12592 22638 159 9 121 (11*22638+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot22 {v : ℕ} (lo : 22091 ≤ v) (hi : v ≤ 22638) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz328.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz329 :
    PLift (forkTest 12904 23166 161 10 41 (11*23166+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot23 {v : ℕ} (lo : 22639 ≤ v) (hi : v ≤ 23166) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz329.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz330 :
    PLift (forkTest 13205 23726 163 10 62 (11*23726+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot24 {v : ℕ} (lo : 23167 ≤ v) (hi : v ≤ 23726) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz330.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz331 :
    PLift (forkTest 13524 24238 165 10 125 (11*24238+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot25 {v : ℕ} (lo : 23727 ≤ v) (hi : v ≤ 24238) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz331.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz332 :
    PLift (forkTest 13816 24780 167 11 18 (11*24780+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot26 {v : ℕ} (lo : 24239 ≤ v) (hi : v ≤ 24780) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz332.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
def kz333 :
    PLift (forkTest 14125 25356 169 11 39 (11*25356+2000) 1000) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slot27 {v : ℕ} (lo : 24781 ≤ v) (hi : v ≤ 25356) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  exact short_step kz333.down
    lo hi (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem slots {v : ℕ} (lo : 12500 ≤ v) (hi : v ≤ 25000) :
    11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card := by
  by_cases h1 : v ≤ 12840
  · exact slot1 lo h1
  by_cases h2 : v ≤ 13176
  · exact slot2 (Nat.lt_of_not_ge h1) h2
  by_cases h3 : v ≤ 13566
  · exact slot3 (Nat.lt_of_not_ge h2) h3
  by_cases h4 : v ≤ 13996
  · exact slot4 (Nat.lt_of_not_ge h3) h4
  by_cases h5 : v ≤ 14478
  · exact slot5 (Nat.lt_of_not_ge h4) h5
  by_cases h6 : v ≤ 14908
  · exact slot6 (Nat.lt_of_not_ge h5) h6
  by_cases h7 : v ≤ 15318
  · exact slot7 (Nat.lt_of_not_ge h6) h7
  by_cases h8 : v ≤ 15726
  · exact slot8 (Nat.lt_of_not_ge h7) h8
  by_cases h9 : v ≤ 16110
  · exact slot9 (Nat.lt_of_not_ge h8) h9
  by_cases h10 : v ≤ 16572
  · exact slot10 (Nat.lt_of_not_ge h9) h10
  by_cases h11 : v ≤ 17000
  · exact slot11 (Nat.lt_of_not_ge h10) h11
  by_cases h12 : v ≤ 17392
  · exact slot12 (Nat.lt_of_not_ge h11) h12
  by_cases h13 : v ≤ 17836
  · exact slot13 (Nat.lt_of_not_ge h12) h13
  by_cases h14 : v ≤ 18268
  · exact slot14 (Nat.lt_of_not_ge h13) h14
  by_cases h15 : v ≤ 18718
  · exact slot15 (Nat.lt_of_not_ge h14) h15
  by_cases h16 : v ≤ 19236
  · exact slot16 (Nat.lt_of_not_ge h15) h16
  by_cases h17 : v ≤ 19776
  · exact slot17 (Nat.lt_of_not_ge h16) h17
  by_cases h18 : v ≤ 20326
  · exact slot18 (Nat.lt_of_not_ge h17) h18
  by_cases h19 : v ≤ 20920
  · exact slot19 (Nat.lt_of_not_ge h18) h19
  by_cases h20 : v ≤ 21516
  · exact slot20 (Nat.lt_of_not_ge h19) h20
  by_cases h21 : v ≤ 22090
  · exact slot21 (Nat.lt_of_not_ge h20) h21
  by_cases h22 : v ≤ 22638
  · exact slot22 (Nat.lt_of_not_ge h21) h22
  by_cases h23 : v ≤ 23166
  · exact slot23 (Nat.lt_of_not_ge h22) h23
  by_cases h24 : v ≤ 23726
  · exact slot24 (Nat.lt_of_not_ge h23) h24
  by_cases h25 : v ≤ 24238
  · exact slot25 (Nat.lt_of_not_ge h24) h25
  by_cases h26 : v ≤ 24780
  · exact slot26 (Nat.lt_of_not_ge h25) h26
  by_cases h27 : v ≤ 25356
  · exact slot27 (Nat.lt_of_not_ge h26) h27
  omega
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
noncomputable def fee (p : ℕ) : ℚ :=
  if p ∈ ({2,3,5,7,11} : Finset ℕ) then
    (12/13) / (1 - 1/(p : ℚ)) else 1
theorem compact {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 4) (t : Finset ℕ) (miss : ∀ p ∈ t, p ∉ s) :
    (12/13 : ℚ)^4 ≤ density s *
      ∏ p ∈ ({2,3,5,7,11} : Finset ℕ) \ t, fee p := by
  let ps : Finset ℕ := {2,3,5,7,11}
  have per (p : ℕ) (hp : p ∈ s) :
      (12/13 : ℚ) ≤ (1-1/(p : ℚ))*fee p := by
    have pr := prime p hp
    by_cases ge : 13 ≤ p
    · have big : (13 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 13) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11} : Finset ℕ) at miss
      rw [fee,if_neg miss]
      linarith
    have low : p < 13 := by omega
    interval_cases p <;> norm_num [fee] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 12/13)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ fee p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h <;> subst p <;> norm_num [fee]
    unfold fee
    rw [if_neg h]
  have cost : ∏ p ∈ s, fee p ≤ ∏ p ∈ ps \ t, fee p := by
    have eq : ∏ p ∈ s, fee p =
        ∏ p ∈ ps \ t, (if p ∈ s then fee p else 1) := by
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
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 12/13)
    (by norm_num) size
  exact lo.trans le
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
variable {v b : ℕ}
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
theorem margin {v u T : ℕ} (hu : 0 < u) (hv : 1 < v) (hi : v ≤ 30029)
    (gap : 2*u+499 ≤ T) :
    54 + 2*((Ico 1 u).filter v.Coprime).card ≤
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
    (2:ℚ)*((u-1 : ℕ) : ℚ)+500 ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+500 ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  linarith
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
theorem small_cut (h : Trail a n) (hu : 0 < u) (su : u ≤ 399)
    (lo : 12500 ≤ v) (hi : v ≤ 25000)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u)
    (num : 11*v+2000 ≤ 1000*(Pool v ((114*v+99)/100)).card) :
    ∃ k, v ≤ k ∧ 100*k ≤ 114*v+99 ∧
      (exits a n k).card ≤ 4*u+999 ∧
      (debt a n v k).card ≤ 2*u+500 := by
  let P := Pool v ((114*v+99)/100)
  change 11*v+2000 ≤ 1000*P.card at num
  have ne : P.Nonempty := card_pos.mp (by omega)
  let p := P.max' ne
  let l := P.min' ne
  have pm : p ∈ P := max'_mem _ _
  have lm : l ∈ P := min'_mem _ _
  obtain ⟨pm,pr⟩ := mem_filter.mp pm
  obtain ⟨lm,lr⟩ := mem_filter.mp lm
  obtain ⟨vp,up⟩ := mem_Ioo.mp pm
  obtain ⟨vl,ul⟩ := mem_Ioo.mp lm
  have bound : (exits a n p).card ≤ 2*(2*u+499) := by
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
      (by omega : v ≤ l+1) (by omega : 2*u+499 ≤ v) (by omega) (by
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
      (by omega) (le_refl (2*u+499))
    unfold cnt at use
    have := Nat.mul_le_mul_left Q.card
      (show 53 ≤ ((Ico 1 (2*u+499)).filter v.Coprime).card -
        (2*((Ico 1 u).filter v.Coprime).card+1) by omega)
    omega
  have step : (exits a n (p+1)).card ≤ (exits a n p).card+1 := next_exits
  have := half_debt h pr vp.le
  exact ⟨p+1,by omega,by omega,by omega,by omega⟩
end RatioBridge
namespace RatioSieve
open Finset
theorem rate {w : ℕ} (hw : 0 < w) (even : 2 ∣ w)
    (sm : w ≤ 798) :
    2250/10000 ≤ density w.primeFactors ∧
    (660 < w → 2460/10000 ≤ density w.primeFactors) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have pay := compact prime (four hw (by omega))
  constructor
  · have z := pay ∅ (by simp)
    norm_num [fee] at z
    linarith
  intro high
  have miss (q : ℕ) (h : ¬ q ∣ w) : q ∉ w.primeFactors :=
    fun e => h (Nat.mem_primeFactors.mp e).2.1
  by_cases a : 3 ∣ w
  · by_cases b : 5 ∣ w
    · have z := pay {7,11} (by
        intro p hp
        simp at hp
        apply miss
        rcases hp with rfl|rfl <;> omega)
      rw [show ({2,3,5,7,11} : Finset ℕ) \ {7,11} =
        {2,3,5} by decide] at z
      norm_num [fee] at z
      linarith
    have z := pay {5} (by simpa using miss 5 b)
    rw [show ({2,3,5,7,11} : Finset ℕ) \ {5} =
      {2,3,7,11} by decide] at z
    norm_num [fee] at z
    linarith
  have z := pay {3} (by simpa using miss 3 a)
  rw [show ({2,3,5,7,11} : Finset ℕ) \ {3} =
    {2,5,7,11} by decide] at z
  norm_num [fee] at z
  linarith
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
theorem forward_strip {a : ℕ → ℕ} {n d u v : ℕ}
    (su : u ≤ 399) (lo : 12500 ≤ v) (hi : v ≤ 25000)
    (bl : Blocked a n d u v) : False := by
  obtain ⟨h,hd,hu,hv,_,cp,_,fr,_⟩ := id bl
  have fresh : ¬ Spent a n v u := by
    rintro ⟨i,lt,e⟩
    exact fr ⟨i,lt,reversed e⟩
  obtain ⟨k,vk,kv,_,loss⟩ := small_cut h hu su lo hi cp.symm fresh
    (slots lo hi)
  have cut := forward_cut bl vk (by omega)
  unfold cnt at cut
  have pos : 0 < d*u := by positivity
  have cases := forward_four bl (by omega)
  by_cases two : d = 2
  · subst d
    have size := RatioSieve.four pos (by omega)
    have rate := RatioSieve.rate pos (dvd_mul_right _ _) (by omega)
    have le (r : ℕ) := RatioSieve.scaled (r := r) pos (by omega : 0 < k)
      (by omega : k ≤ 2*v) size
    have low := le (r := 2250) rate.1
    have high := le (r := 2460) (rate.2 (by omega))
    omega
  have bound : d*u ≤ 30029 := by
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  have big := Nat.mul_le_mul_right v (show 3 ≤ d by omega)
  have size := RatioSieve.five pos bound
  have rate := RatioSieve.sharp (s := (d*u).primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) size
  have := RatioSieve.scaled pos (by omega : 0 < k)
    (by omega : k ≤ d*v) size (r := 2030) rate
  omega
end RatioBridge
namespace RoofPart
namespace InnerBatch
open Finset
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
end InnerBatch
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
export _root_.BandsTen.RatioBridge (quotaTest)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
export _root_.BandsTen.RatioBridge (dyads11)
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
export _root_.BandsTen.RatioBridge (tail_all)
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
theorem compress {base s : Finset ℕ} {k : ℕ}
    (prime : ∀ p ∈ base, p.Prime) (small : ∀ p ∈ base, p < k)
    (ps : ∀ p ∈ s, p.Prime)
    (outside : ∀ p ∈ s, p ∉ base → k ≤ p)
    (size : (∏ p ∈ s, p) < k * ∏ p ∈ base, p) (y : ℕ) :
    (allowed base 0 y).card ≤ (allowed s 0 y).card := by
  induction s using WellFounded.induction
    (measure (fun r : Finset ℕ => ∏ p ∈ r, p)).wf with
  | h s ih =>
    by_cases sub : s ⊆ base
    · apply card_le_card
      intro z hz
      obtain ⟨h,ok⟩ := mem_allowed.mp hz
      exact mem_allowed.mpr ⟨h,fun p hp => ok p (sub hp)⟩
    obtain ⟨p,hp,no⟩ := not_subset.mp sub
    let r := s.erase p
    have sm : base ⊆ r → False := by
      intro inc
      have le : (∏ z ∈ base, z) ≤ ∏ z ∈ r, z := by
        rw [← prod_sdiff inc]
        exact Nat.le_mul_of_pos_left _ (prod_pos (by
          intro z hz
          exact (ps z (mem_of_mem_erase (mem_sdiff.mp hz).1)).pos))
      exact size.not_ge ((Nat.mul_le_mul (outside p hp no) le).trans
        (le_of_eq (mul_prod_erase s (fun z => z) hp)))
    obtain ⟨q,hq,nq⟩ := not_subset.mp sm
    have lt := (small q hq).trans_le (outside p hp no)
    have rp : ∀ z ∈ r, z.Prime :=
      fun z hz => ps z (mem_of_mem_erase hz)
    have decrease : (∏ z ∈ insert q r, z) < ∏ z ∈ s, z := by
      rw [prod_insert nq,← mul_prod_erase s _ hp]
      exact Nat.mul_lt_mul_of_pos_right lt
        (prod_pos fun z hz => (rp z hz).pos)
    apply (ih (insert q r) decrease (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact prime _ hq
      exact rp _ hz) (by
        intro z hz miss
        rcases mem_insert.mp hz with rfl|hz
        · exact (miss hq).elim
        exact outside _ (mem_of_mem_erase hz) miss)
      (decrease.trans size)).trans
    have left := sieving rp (prime q hq) nq 0 y
    have right := sieving rp (ps p hp) (show p ∉ r by simp [r]) 0 y
    rw [show insert p r = s from insert_erase hp,Nat.zero_div] at right
    rw [Nat.zero_div] at left
    have le : allowed r 0 (y/p) ⊆ allowed r 0 (y/q) := by
      intro z hz
      obtain ⟨⟨a,b⟩,c⟩ := mem_allowed.mp hz
      have d := (Nat.le_div_iff_mul_le (ps p hp).pos).mp b
      exact mem_allowed.mpr ⟨⟨a,(Nat.le_div_iff_mul_le (prime q hq).pos).mpr
        ((Nat.mul_le_mul_left z lt.le).trans d)⟩,c⟩
    have := card_le_card le
    omega
end InnerSieve
namespace InnerBatch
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
end InnerBatch
namespace InnerSieve
open Finset InnerBatch
variable {v y : ℕ}
theorem from_base {base : Finset ℕ} {k : ℕ}
    (prime : ∀ p ∈ base, p.Prime) (small : ∀ p ∈ base, p < k)
    (pos : 0 < v) (outside : ∀ p ∈ v.primeFactors, p ∉ base → k ≤ p)
    (size : v < k * ∏ p ∈ base, p) {z : ℕ} (div : ∀ p ∈ base, p ∣ z)
    {m : ℕ} (le : m ≤ y) :
    cnt z 0 m ≤ ((Icc 1 y).filter v.Coprime).card := by
  have lim := compress prime small
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) outside
    ((Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd _)).trans_lt size) y
  rw [coprime_set pos,show Ioc 0 y = Icc 1 y by ext; simp; omega] at lim
  rw [cnt_eq]
  apply le_trans _ lim
  apply card_le_card
  intro x hx
  obtain ⟨hx,c⟩ := mem_filter.mp hx
  obtain ⟨l,r⟩ := mem_Ioc.mp hx
  refine mem_allowed.mpr ⟨⟨l,by omega⟩,?_⟩
  intro p hp dvd
  exact (prime p hp).ne_one (Nat.eq_one_of_dvd_coprimes
    (show z.Coprime x from c) (div p hp) dvd)
def rough (j : ℕ) := chunks 304250263527210 0 64 j
def good : ℕ → Bool
  | 0 => true
  | j+1 => good j && decide (64*(j+376) < 7*rough (j+375))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def kz406 : PLift (good 407 = true) := PLift.up <| by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem table : good 407 = true := kz406.down
theorem read_table {n i : ℕ} (ok : good n = true) (hi : i < n) :
    64*(i+376) < 7*rough (i+375) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [good,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · exact ok.2
    exact ih ok.1 lt
set_option maxRecDepth 4096 in
theorem initial_count {k x : ℕ} (lo : 24001 ≤ k) (hi : k ≤ 50000)
    (pos : 0 < x) (top : x < 13082761331670030) :
    k < 7*((Ico 1 k).filter x.Coprime).card := by
  let i := (k-1)/64-375
  have low := read_table table (show i < 407 by unfold i; omega)
  have many := from_base (base := {2,3,5,7,11,13,17,19,23,29,31,37,41})
    (k := 43) (by decide) (by decide) pos (by
      intro p hp out
      by_contra! lt
      have primes : ∀ z ∈ range 43, Nat.Prime z →
          z ∈ ({2,3,5,7,11,13,17,19,23,29,31,37,41} : Finset ℕ) := by
        decide
      exact out (primes p (mem_range.mpr lt) (Nat.mem_primeFactors.mp hp).1))
    (top.trans_le (by decide)) (z := 304250263527210) (by decide)
    (show (i+375)*64 ≤ k-1 by unfold i; omega)
  unfold rough at low
  rw [chunks_eq] at low
  rw [cnt_eq,show Icc 1 (k-1) = Ico 1 k by ext; simp; omega] at many
  unfold i at *
  omega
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
theorem margin {v u T : ℕ} (hu : 0 < u) (hv : 1 < v) (hi : v ≤ 30029)
    (gap : 2*u+299 ≤ T) :
    13 + 2*((Ico 1 u).filter v.Coprime).card ≤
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
    (2:ℚ)*((u-1 : ℕ) : ℚ)+300 ≤ ((T-1 : ℕ) : ℚ) by
      exact_mod_cast (show 2*(u-1)+300 ≤ T-1 by omega))
    (density_range prime).1
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  linarith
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
theorem at_any_cut {P : Finset ℕ} (h : Trail a n)
    (le : v ≤ b)
    (hp : ∀ p ∈ P, 0 < p ∧ p < t ∧ p < v ∧ p ∉ Active a n v) :
    (∑ x ∈ (Active a n t).filter (b ≤ ·), (P.filter x.Coprime).card)
      ≤ (exits a n b).card+1 := by
  let s := exits a n b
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
  have bound : pairs.card ≤ s.card+1 :=
    (card_le_card use).trans (card_image_le.trans
      (debt_limit h le))
  simpa only [pairs,card_filter,sum_product] using bound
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
theorem threshold {P : Finset ℕ} (h : Trail a n)
    (hu : 0 < u) (uv : u < v) (cp : v.Coprime u)
    (fr : ¬ Spent a n v u) (vb : v ≤ b) (tv : T ≤ v) (tp : 0 < T)
    (pk : ∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p < k ∧ k ≤ 2*p)
    (big : 2*T < (exits a n k).card) :
    P.card * (cnt v 1 T - (2*cnt v 1 u+1)) ≤ (exits a n b).card+1 := by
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
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
export _root_.FlipUnited.RatioBridge (half_debt)
end RatioBridge
namespace InnerParity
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
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra odd_requires_exit)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.BandsTen.RatioBridge (charge_bound)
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
  refine lt_of_lt_of_le (InnerParity.gap_bound s e hp one m g ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro w hw hw' ho
  rcases odd_requires_exit h gap hm hw hw' ho with ⟨i,hi,hx,ht⟩ | hf
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega,ht⟩,hx⟩
  · exact hf ▸ mem_insert_self _ _
export _root_.UFinishFour.RatioBridge (force_unit)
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
def limit (k e : ℕ) := k+e*((e+3)*(e*k))
theorem cross_if {k e : ℕ} (h : Trail a n)
    (hk : 1 < k) (size : (exits a n k).card ≤ e)
    (den : ∀ x, k ≤ x → x < limit k e → x ∈ Active a n k → False) :
    ∀ x ∈ Active a n k, x < k := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨i,hi,_⟩ := mem_active.mp hx
    omega
  | succ j ih =>
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i hi => h.cop i (by omega),
      fun i hi => h.fresh i (by omega),
      fun i hi => h.least i (by omega)⟩
    have sub : Active a j k ⊆ Active a (j+1) k := by
      intro t ht
      obtain ⟨i,hi,eq,ge⟩ := mem_active.mp ht
      exact mem_active.mpr ⟨i,by omega,eq,ge⟩
    have low := ih tr ((card_le_card (filter_subset_filter _ sub)).trans size)
      (fun x l g h => den x l g (sub h))
    have small : (Active a j k).card ≤ e :=
      (card_le_card (show Active a j k ⊆ exits a (j+1) k from
        fun x hx => mem_filter.mpr ⟨sub hx,low x hx⟩)).trans size
    intro t ht
    obtain ⟨i,hi,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      have top : a i < limit k e := by
        have mass : ∑ t ∈ Active a i k, t ≤ e*k := by
          calc
            _ ≤ ∑ _t ∈ Active a i k, k :=
              sum_le_sum (fun t ht => (low t ht).le)
            _ ≤ _ := by simpa using Nat.mul_le_mul_right k small
        have reach := height tr hk low e _ small mass
        unfold limit
        cases i with
        | zero => rw [tr.start]; omega
        | succ z => exact reach z (by omega)
      exact den _ big top (mem_active.mpr ⟨i,hi,rfl,ge⟩)
    exact low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
export _root_.FlipUnited.RatioBridge (next_exits)
theorem high_bill {p x : ℕ} (h : Trail a n) (pr : p.Prime)
    (big : p+1 ≤ x) (act : x ∈ Active a n (p+1)) :
    2*cnt x 1 p ≤ 3*(exits a n p).card+3 := by
  let A := exits a n p
  let Q := (Ico 1 p).filter x.Coprime
  let D := debt a n p (p+1)
  obtain ⟨i,hi,eq,ge⟩ := mem_active.mp act
  have sub : Q ⊆ A ∪ D.image (fun i => a (i+1)) := by
    intro y hy
    obtain ⟨hy,cp⟩ := mem_filter.mp hy
    obtain ⟨lo,lt⟩ := mem_Ico.mp hy
    by_cases act : y ∈ Active a n p
    · exact mem_union_left _ (mem_filter.mpr ⟨act,lt⟩)
    obtain ⟨j,hj,edge⟩ := h.least i hi y lo (by omega)
      (show (a i).Coprime y by rwa [eq])
    rw [eq] at edge
    apply mem_union_right
    rcases edge with ⟨l,r⟩|⟨l,r⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (hj.trans hi),
        by omega,by omega,by rwa [r]⟩,r⟩
    exact (act (mem_active.mpr ⟨j,hj.trans hi,l,by omega⟩)).elim
  have price : 2*D.card ≤ (exits a n p).card+3 :=
    half_debt h pr le_rfl
  have le := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (le_refl A.card) card_image_le))
  change 2*Q.card ≤ _
  unfold A at le
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
set_option maxRecDepth 4096 in
theorem flip_wide (h : Trail a n) (hu : 0 < u)
    (lo : 12500 ≤ v) (hi : v ≤ 25000) (su : u ≤ 399)
    (cp : v.Coprime u) (fr : ¬ Spent a n v u) :
    ∀ x ∈ Active a n (2*v), x < 2*v := by
  have many := (dyads11 lo hi).2
  have tail := tail_all lo hi
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 6) tail)
  obtain ⟨hz,zp⟩ := mem_filter.mp hz
  obtain ⟨low,up⟩ := mem_Ioo.mp hz
  have mem : z ∈ Pool v (2*v) :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,up⟩,zp⟩
  let p := (Pool v (2*v)).max' ⟨z,mem⟩
  have maxp (x : ℕ) (hx : x ∈ Pool v (2*v)) : x ≤ p := le_max' _ _ hx
  have zm := maxp z mem
  have pm : p ∈ Pool v (2*v) := max'_mem _ _
  obtain ⟨pm,pr⟩ := mem_filter.mp pm
  obtain ⟨vp,pv⟩ := mem_Ioo.mp pm
  have inc : Pool v (2*v) ⊆ insert p (Pool v p) := by
    intro x hx
    rcases (maxp x hx).eq_or_lt with e|l
    · exact mem_insert.mpr (.inl e)
    obtain ⟨hx,xp⟩ := mem_filter.mp hx
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_Ioo.mpr ⟨(mem_Ioo.mp hx).1,l⟩,xp⟩)
  have count := (card_le_card inc).trans (card_insert_le _ _)
  have bound : (exits a n p).card ≤ 2194 := by
    by_contra! big
    have gain := InnerSieve.margin hu (by omega : 1 < v)
      (by omega) (by omega : 2*u+299 ≤ 1097)
    have cap := threshold (k := p) (P := Pool v p) h hu (by omega) cp fr
      le_rfl (by omega : 1097 ≤ v) (by decide) (by
        intro q hq
        obtain ⟨hq,pq⟩ := mem_filter.mp hq
        obtain ⟨l,r⟩ := mem_Ioo.mp hq
        exact ⟨pq,l.le,r,by omega⟩) big
    have sub : exits a n v ⊆ range v :=
      fun _ ht => mem_range.mpr (mem_filter.mp ht).2
    have le := card_le_card sub
    rw [card_range] at le
    unfold cnt at cap
    have := Nat.mul_le_mul_left (Pool v p).card
      (show 12 ≤ ((Ico 1 1097).filter v.Coprime).card -
        (2*((Ico 1 u).filter v.Coprime).card+1) by omega)
    omega
  have size : (exits a n (p+1)).card ≤ 2195 :=
    next_exits.trans (Nat.add_le_add_right bound _)
  have top : ∀ x ∈ Active a n (p+1), x < p+1 := by
    apply cross_if h (by omega) size
    intro x hx lt act
    have pay := high_bill h pr hx act
    have ht : limit (p+1) 2195 ≤ limit 50000 2195 := by
      unfold limit
      gcongr <;> omega
    have := InnerSieve.initial_count (by omega : 24001 ≤ p) (by omega)
      (by omega : 0 < x) ((lt.trans_le ht).trans_le (by decide))
    unfold cnt at pay
    omega
  intro x hx
  exact lt_of_lt_of_le (top x (nested pv hx)) pv
theorem flip_roof {d : ℕ} (bl : Blocked a n d v u)
    (lo : 12500 ≤ v) (hi : v ≤ 25000) (su : u ≤ 399) :
    (∀ t ∈ Active a n (2*v), t < 2*v) ∧ d*v < 43^12 := by
  obtain ⟨h,hd,hv,hu,_,cp,last,fr,_⟩ := bl
  have below := flip_wide h hu lo hi su cp fr
  have size : (Active a n (2*v)).card ≤ 50000 := by
    have sub : Active a n (2*v) ⊆ range 50000 :=
      fun t ht => mem_range.mpr ((below t ht).trans_le (by omega))
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ 50000*50000 := by
    apply (sum_le_sum (fun t ht => (below t ht).le.trans
      (by omega : 2*v ≤ 50000))).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have nn : 1 ≤ n := by
    by_contra! bad
    rw [show n = 0 by omega,h.start] at last
    have := Nat.mul_le_mul_right v hd
    omega
  have := height h (by omega : 1 < 2*v) below _ _ size mass
    (n-1) (by omega)
  rw [Nat.sub_add_cancel nn,last] at this
  exact ⟨below,by norm_num at *; omega⟩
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
instance (l h b k r t w : ℕ) : Decidable (forkTest l h b k r t w) := by
  unfold forkTest
  dsimp only
  infer_instance
export _root_.BandsTen.RatioBridge (fork_use)
variable {s : Finset ℕ} {t : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
def Fits (b z D E : ℕ) : Prop :=
  20000 ≤ z*D+2030 ∧
  10000*(4*(2*b+500)+10750+582+(31+2*b+500)+z*(E+2*b+500)) <
    (z*D+2030)*10750
instance (b z D E : ℕ) : Decidable (Fits b z D E) := by
  unfold Fits
  infer_instance
structure Slot (u p z : ℕ) : Prop where
  up : u ≤ p
  sp : p ≤ 401
  pr : p.Prime
  close : z+2 ≤ (Pool p (2*u)).card ∨
    (224 ≤ u ∧ z+1 ≤ (Pool p (2*u)).card)
  far : z+11 ≤ (Pool p (2*(2*u))).card
  test : (u ≤ 79 ∧ p ≤ 83 ∧ 6 ≤ z) ∨
    ∃ B D E, u ≤ B ∧ B ≤ 399 ∧
      (D = 1695 ∧ E = 255 ∨ D = 1800 ∧ E = 127 ∧ B ≤ 120) ∧ Fits B z D E
theorem slot_supply {u p z d v : ℕ} (s : Slot u p z)
    (lo : 43 ≤ u) (hi : v ≤ 25000) (hd : 2 ≤ d)
    (pos : 0 < d*v) (cap : d*v < 43^12) :
    ∃ ts : Finset ℕ, z ≤ ts.card ∧
      ∀ y ∈ ts, p < y ∧ y < d*u ∧ y < 4*u ∧ y.Prime ∧ (d*v).Coprime y := by
  have up := s.up
  have take (m w e : ℕ) (pw : w ≤ p) (big : 1 < w) (h : d*v < w^(e+1))
      (md : m ≤ d*u) (mu : m ≤ 4*u)
      (num : z+e ≤ (Pool p m).card) : ∃ ts : Finset ℕ, z ≤ ts.card ∧
      ∀ y ∈ ts, p < y ∧ y < d*u ∧ y < 4*u ∧ y.Prime ∧ (d*v).Coprime y := by
    have cost := prime_loss big pos h (s := Pool p m) (by
      intro y hy
      obtain ⟨hy,pr⟩ := mem_filter.mp hy
      exact ⟨pw.trans (mem_Ioo.mp hy).1.le,pr⟩)
    have := card_filter_add_card_filter_not (s := Pool p m) (d*v).Coprime
    refine ⟨(Pool p m).filter (d*v).Coprime,by omega,?_⟩
    intro y hy
    obtain ⟨hy,cop⟩ := mem_filter.mp hy
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ioo.mp hy
    exact ⟨l,by omega,by omega,pr,cop⟩
  by_cases large : 4 ≤ d
  · have := Nat.mul_le_mul_right u large
    exact take (2*(2*u)) 43 11 (by omega) (by decide) cap
      (by omega) (by omega) s.far
  have := Nat.mul_le_mul_right u hd
  have small := Nat.mul_le_mul_right v (show d ≤ 3 by omega)
  rcases s.close with c|⟨l,c⟩
  · exact take (2*u) 43 2 (by omega) (by decide) (by norm_num; omega)
      (by omega) (by omega) c
  by_cases two : d = 2
  · subst d
    exact take (2*u) 224 1 (by omega) (by decide) (by norm_num; omega)
      (by omega) (by omega) c
  have three : d = 3 := by omega
  subst d
  have cap3 : 0 < v := by omega
  let ts := (Pool p (2*u)).filter v.Coprime
  have cost := prime_loss (by decide : 1 < 224) cap3
    (by norm_num; omega : v < 224^(1+1)) (s := Pool p (2*u)) (by
      intro y hy
      obtain ⟨hy,pr⟩ := mem_filter.mp hy
      exact ⟨by have := (mem_Ioo.mp hy).1; omega,pr⟩)
  have := card_filter_add_card_filter_not (s := Pool p (2*u)) v.Coprime
  refine ⟨ts,by unfold ts; omega,?_⟩
  intro y hy
  obtain ⟨hy,cop⟩ := mem_filter.mp hy
  obtain ⟨hy,pr⟩ := mem_filter.mp hy
  obtain ⟨l,r⟩ := mem_Ioo.mp hy
  exact ⟨l,by omega,by omega,pr,Nat.coprime_mul_iff_left.mpr
    ⟨(pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide) (by omega))).symm,cop⟩⟩
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz334 :
    PLift (forkTest 43 48 41 0 19 8 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz335 :
    PLift (forkTest 86 48 41 0 62 17 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick1 {u : ℕ} (l : 43 ≤ u) (r : u ≤ 47) :
    Slot u 47 6 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 47 ≤ 48 := by decide
    have := fork_use kz334.down
      l h
    exact .inl (by omega)
  · have h : 47 ≤ 48 := by decide
    have := fork_use kz335.down
      (by omega : 86 ≤ 2*u) h
    omega
  · exact .inl ⟨r.trans (by decide),by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz336 :
    PLift (forkTest 48 54 41 0 21 8 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz337 :
    PLift (forkTest 96 54 41 0 69 17 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick2 {u : ℕ} (l : 48 ≤ u) (r : u ≤ 53) :
    Slot u 53 6 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 53 ≤ 54 := by decide
    have := fork_use kz336.down
      l h
    exact .inl (by omega)
  · have h : 53 ≤ 54 := by decide
    have := fork_use kz337.down
      (by omega : 96 ≤ 2*u) h
    omega
  · exact .inl ⟨r.trans (by decide),by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz338 :
    PLift (forkTest 54 72 41 0 18 8 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz339 :
    PLift (forkTest 108 72 41 0 72 17 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick3 {u : ℕ} (l : 54 ≤ u) (r : u ≤ 71) :
    Slot u 71 6 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 71 ≤ 72 := by decide
    have := fork_use kz338.down
      l h
    exact .inl (by omega)
  · have h : 71 ≤ 72 := by decide
    have := fork_use kz339.down
      (by omega : 108 ≤ 2*u) h
    omega
  · exact .inl ⟨r.trans (by decide),by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz340 :
    PLift (forkTest 72 80 41 0 32 12 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz341 :
    PLift (forkTest 144 80 41 0 104 21 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick4 {u : ℕ} (l : 72 ≤ u) (r : u ≤ 79) :
    Slot u 79 10 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 79 ≤ 80 := by decide
    have := fork_use kz340.down
      l h
    exact .inl (by omega)
  · have h : 79 ≤ 80 := by decide
    have := fork_use kz341.down
      (by omega : 144 ≤ 2*u) h
    omega
  · exact .inl ⟨r.trans (by decide),by decide,by decide⟩
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz342 :
    PLift (forkTest 80 90 41 0 35 13 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz343 :
    PLift (forkTest 160 90 41 0 115 22 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick5 {u : ℕ} (l : 80 ≤ u) (r : u ≤ 84) :
    Slot u 89 11 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 89 ≤ 90 := by decide
    have := fork_use kz342.down
      l h
    exact .inl (by omega)
  · have h : 89 ≤ 90 := by decide
    have := fork_use kz343.down
      (by omega : 160 ≤ 2*u) h
    omega
  · exact .inr ⟨84,1800,127,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz344 :
    PLift (forkTest 85 98 41 0 36 14 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz345 :
    PLift (forkTest 170 98 41 0 121 23 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick6 {u : ℕ} (l : 85 ≤ u) (r : u ≤ 97) :
    Slot u 97 12 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 97 ≤ 98 := by decide
    have := fork_use kz344.down
      l h
    exact .inl (by omega)
  · have h : 97 ≤ 98 := by decide
    have := fork_use kz345.down
      (by omega : 170 ≤ 2*u) h
    omega
  · exact .inr ⟨97,1800,127,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz346 :
    PLift (forkTest 98 114 41 0 41 14 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz347 :
    PLift (forkTest 196 114 41 1 11 23 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick7 {u : ℕ} (l : 98 ≤ u) (r : u ≤ 113) :
    Slot u 113 12 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 113 ≤ 114 := by decide
    have := fork_use kz346.down
      l h
    exact .inl (by omega)
  · have h : 113 ≤ 114 := by decide
    have := fork_use kz347.down
      (by omega : 196 ≤ 2*u) h
    omega
  · exact .inr ⟨113,1800,127,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz348 :
    PLift (forkTest 114 128 41 0 50 18 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz349 :
    PLift (forkTest 228 128 41 1 36 27 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick8 {u : ℕ} (l : 114 ≤ u) (r : u ≤ 120) :
    Slot u 127 16 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 127 ≤ 128 := by decide
    have := fork_use kz348.down
      l h
    exact .inl (by omega)
  · have h : 127 ≤ 128 := by decide
    have := fork_use kz349.down
      (by omega : 228 ≤ 2*u) h
    omega
  · exact .inr ⟨120,1800,127,r,
      by decide,by decide,by decide⟩
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz350 :
    PLift (forkTest 121 140 41 0 51 19 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz351 :
    PLift (forkTest 242 140 41 1 44 28 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick9 {u : ℕ} (l : 121 ≤ u) (r : u ≤ 139) :
    Slot u 139 17 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 139 ≤ 140 := by decide
    have := fork_use kz350.down
      l h
    exact .inl (by omega)
  · have h : 139 ≤ 140 := by decide
    have := fork_use kz351.down
      (by omega : 242 ≤ 2*u) h
    omega
  · exact .inr ⟨139,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz352 :
    PLift (forkTest 140 164 41 0 58 21 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz353 :
    PLift (forkTest 280 164 41 1 70 30 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick10 {u : ℕ} (l : 140 ≤ u) (r : u ≤ 163) :
    Slot u 163 19 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 163 ≤ 164 := by decide
    have := fork_use kz352.down
      l h
    exact .inl (by omega)
  · have h : 163 ≤ 164 := by decide
    have := fork_use kz353.down
      (by omega : 280 ≤ 2*u) h
    omega
  · exact .inr ⟨163,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz354 :
    PLift (forkTest 164 194 41 0 67 22 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz355 :
    PLift (forkTest 328 194 41 1 103 31 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick11 {u : ℕ} (l : 164 ≤ u) (r : u ≤ 193) :
    Slot u 193 20 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 193 ≤ 194 := by decide
    have := fork_use kz354.down
      l h
    exact .inl (by omega)
  · have h : 193 ≤ 194 := by decide
    have := fork_use kz355.down
      (by omega : 328 ≤ 2*u) h
    omega
  · exact .inr ⟨193,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz356 :
    PLift (forkTest 194 224 41 0 82 28 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz357 :
    PLift (forkTest 388 224 41 2 20 37 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick12 {u : ℕ} (l : 194 ≤ u) (r : u ≤ 223) :
    Slot u 223 26 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 223 ≤ 224 := by decide
    have := fork_use kz356.down
      l h
    exact .inl (by omega)
  · have h : 223 ≤ 224 := by decide
    have := fork_use kz357.down
      (by omega : 388 ≤ 2*u) h
    omega
  · exact .inr ⟨223,1695,255,r,
      by decide,by decide,by decide⟩
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz358 :
    PLift (forkTest 224 270 41 0 89 29 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz359 :
    PLift (forkTest 448 270 41 2 57 39 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick13 {u : ℕ} (l : 224 ≤ u) (r : u ≤ 269) :
    Slot u 269 28 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 269 ≤ 270 := by decide
    have := fork_use kz358.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 269 ≤ 270 := by decide
    have := fork_use kz359.down
      (by omega : 448 ≤ 2*u) h
    omega
  · exact .inr ⟨269,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz360 :
    PLift (forkTest 270 312 41 0 114 35 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz361 :
    PLift (forkTest 540 312 41 3 0 45 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick14 {u : ℕ} (l : 270 ≤ u) (r : u ≤ 311) :
    Slot u 311 34 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 311 ≤ 312 := by decide
    have := fork_use kz360.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 311 ≤ 312 := by decide
    have := fork_use kz361.down
      (by omega : 540 ≤ 2*u) h
    omega
  · exact .inr ⟨311,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz362 :
    PLift (forkTest 312 354 41 1 7 43 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz363 :
    PLift (forkTest 624 354 41 3 63 53 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick15 {u : ℕ} (l : 312 ≤ u) (r : u ≤ 352) :
    Slot u 353 42 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 353 ≤ 354 := by decide
    have := fork_use kz362.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 353 ≤ 354 := by decide
    have := fork_use kz363.down
      (by omega : 624 ≤ 2*u) h
    omega
  · exact .inr ⟨352,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz364 :
    PLift (forkTest 353 380 41 1 35 51 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz365 :
    PLift (forkTest 706 380 41 4 4 61 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick16 {u : ℕ} (l : 353 ≤ u) (r : u ≤ 378) :
    Slot u 379 50 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 379 ≤ 380 := by decide
    have := fork_use kz364.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 379 ≤ 380 := by decide
    have := fork_use kz365.down
      (by omega : 706 ≤ 2*u) h
    omega
  · exact .inr ⟨378,1695,255,r,
      by decide,by decide,by decide⟩
end RatioBridge
namespace RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz366 :
    PLift (forkTest 379 398 41 1 52 56 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz367 :
    PLift (forkTest 758 398 41 4 47 66 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick17 {u : ℕ} (l : 379 ≤ u) (r : u ≤ 391) :
    Slot u 397 55 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 397 ≤ 398 := by decide
    have := fork_use kz366.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 397 ≤ 398 := by decide
    have := fork_use kz367.down
      (by omega : 758 ≤ 2*u) h
    omega
  · exact .inr ⟨391,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz368 :
    PLift (forkTest 392 398 41 1 65 59 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz369 :
    PLift (forkTest 784 398 41 4 73 69 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick18 {u : ℕ} (l : 392 ≤ u) (r : u ≤ 397) :
    Slot u 397 58 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 397 ≤ 398 := by decide
    have := fork_use kz368.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 397 ≤ 398 := by decide
    have := fork_use kz369.down
      (by omega : 784 ≤ 2*u) h
    omega
  · exact .inr ⟨397,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz370 :
    PLift (forkTest 398 402 41 1 69 59 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz371 :
    PLift (forkTest 796 402 41 4 83 69 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick19 {u : ℕ} (l : 398 ≤ u) (r : u ≤ 398) :
    Slot u 401 58 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 401 ≤ 402 := by decide
    have := fork_use kz370.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 401 ≤ 402 := by decide
    have := fork_use kz371.down
      (by omega : 796 ≤ 2*u) h
    omega
  · exact .inr ⟨398,1695,255,r,
      by decide,by decide,by decide⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz372 :
    PLift (forkTest 399 402 41 1 70 60 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kz373 :
    PLift (forkTest 798 402 41 4 85 70 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem pick20 {u : ℕ} (l : 399 ≤ u) (r : u ≤ 399) :
    Slot u 401 59 := by
  refine ⟨by omega,by decide,by decide,?_,?_,?_⟩
  · have h : 401 ≤ 402 := by decide
    have := fork_use kz372.down
      l h
    exact .inr ⟨by omega,by omega⟩
  · have h : 401 ≤ 402 := by decide
    have := fork_use kz373.down
      (by omega : 798 ≤ 2*u) h
    omega
  · exact .inr ⟨399,1695,255,r,
      by decide,by decide,by decide⟩
end RatioBridge
namespace RatioBridge
set_option maxHeartbeats 1000000 in
theorem pick {u : ℕ} (lo : 43 ≤ u) (hi : u ≤ 399) :
    ∃ p z, Slot u p z := by
  by_cases h1 : u ≤ 47
  · exact ⟨_,_,pick1 (by omega) h1⟩
  by_cases h2 : u ≤ 53
  · exact ⟨_,_,pick2 (by omega) h2⟩
  by_cases h3 : u ≤ 71
  · exact ⟨_,_,pick3 (by omega) h3⟩
  by_cases h4 : u ≤ 79
  · exact ⟨_,_,pick4 (by omega) h4⟩
  by_cases h5 : u ≤ 84
  · exact ⟨_,_,pick5 (by omega) h5⟩
  by_cases h6 : u ≤ 97
  · exact ⟨_,_,pick6 (by omega) h6⟩
  by_cases h7 : u ≤ 113
  · exact ⟨_,_,pick7 (by omega) h7⟩
  by_cases h8 : u ≤ 120
  · exact ⟨_,_,pick8 (by omega) h8⟩
  by_cases h9 : u ≤ 139
  · exact ⟨_,_,pick9 (by omega) h9⟩
  by_cases h10 : u ≤ 163
  · exact ⟨_,_,pick10 (by omega) h10⟩
  by_cases h11 : u ≤ 193
  · exact ⟨_,_,pick11 (by omega) h11⟩
  by_cases h12 : u ≤ 223
  · exact ⟨_,_,pick12 (by omega) h12⟩
  by_cases h13 : u ≤ 269
  · exact ⟨_,_,pick13 (by omega) h13⟩
  by_cases h14 : u ≤ 311
  · exact ⟨_,_,pick14 (by omega) h14⟩
  by_cases h15 : u ≤ 352
  · exact ⟨_,_,pick15 (by omega) h15⟩
  by_cases h16 : u ≤ 378
  · exact ⟨_,_,pick16 (by omega) h16⟩
  by_cases h17 : u ≤ 391
  · exact ⟨_,_,pick17 (by omega) h17⟩
  by_cases h18 : u ≤ 397
  · exact ⟨_,_,pick18 (by omega) h18⟩
  by_cases h19 : u ≤ 398
  · exact ⟨_,_,pick19 (by omega) h19⟩
  by_cases h20 : u ≤ 399
  · exact ⟨_,_,pick20 (by omega) h20⟩
  omega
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
theorem lift_prime (h : Trail a n) (hb : 0 < b) (bc : b+3200 = c)
    (tc : t < c) (ht : t ∈ Active a n c)
    (pr : y.Prime) (low : 43 ≤ y) (lt : y < t) (yb : y < b)
    (eb : (exits a n b).card ≤ 98) (ec : (exits a n c).card ≤ 98)
    (many : 550 ≤ cnt t b c) : y ∈ Active a n b := by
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
  have gap : (c-1)/y < (b-1)/y+76 := by
    rw [Nat.div_lt_iff_lt_mul pr.pos,add_mul]
    have := (Nat.div_lt_iff_lt_mul pr.pos).mp
      (show (b-1)/y < (b-1)/y+1 by omega)
    rw [add_mul,one_mul] at this
    omega
  have pay := local_returns h (by omega) hb tc ht
  change cnt t b c ≤ 2*(xs.card+(exits a n c).card+1) at pay
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
structure Strip (a : ℕ → ℕ) (n u v k p : ℕ) : Prop where
  trail : Trail a n
  low : 43 ≤ u
  up : u ≤ p
  pr : p.Prime
  lo : 12500 ≤ v
  hi : v ≤ 25000
  vk : v ≤ k
  kv : 100*k ≤ 114*v+99
  cp : u.Coprime v
  fr : ¬ Spent a n u v
  size : (exits a n k).card ≤ 4*u+999
  loss : (debt a n v k).card ≤ 2*u+500
  roof : ∀ t ∈ Active a n (2*v), t < 2*v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem few_rows (rates : Rates) (s : Strip a n u v k p)
    (sm : p ≤ 83) (l : 2*v ≤ m+3200) (r : m ≤ 2*v) :
    (exits a n m).card ≤ 98 := by
  obtain ⟨h,low,up,pr,lo,hi,vk,kv,cp,fr,size,loss,_⟩ := s
  let ts := (exits a n m).filter (p < ·)
  have sub : exits a n m ⊆ range (p+1) ∪ ts := by
    intro x hx
    by_cases gt : p < x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,gt⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at le
  let w := 1695*(m-k)/10000-255-(2*u+500)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 50000) :
      w+(2*u+500) ≤ cnt (u*t) k m := by
    have := rates.eight (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul (up.trans sm) small).trans (by decide))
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
  have := Nat.mul_le_mul_right w (show 15 ≤ ts.card by omega)
  unfold w at *
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_back {d : ℕ} (rates : Rates) (s : Strip a n u v k p)
    (sm : p ≤ 83) (su : u ≤ 79) (bl : Blocked a n d v u)
    (ts : Finset ℕ) (big : 6 ≤ ts.card)
    (sub : ∀ y ∈ ts, p < y ∧ y < d*u ∧ y ≤ 316 ∧
      y.Prime ∧ (d*v).Coprime y) :
    False := by
  obtain ⟨h,low,up,pr,lo,hi,vk,kv,cp,fr,size,loss,roof⟩ := id s
  let j := 2*v-3200
  have eq : j+3200 = 2*v := by unfold j; omega
  have eb := few_rows rates s sm eq.ge (by omega)
  have ec := few_rows rates s sm (by omega) (le_refl (2*v))
  have info (y : ℕ) (hy : y ∈ ts) : p < y ∧ y ∈ Active a n j := by
    obtain ⟨gt,lt,ys,prime,cop⟩ := sub y hy
    refine ⟨gt,?_⟩
    obtain ⟨_,hd,_,_,_,_,last,_,full⟩ := bl
    rw [last] at full
    have pay := returns_bound (s := {y}) (L := y) h le_rfl last (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨le_rfl,full y prime.pos lt cop⟩)
    rw [card_singleton] at pay
    obtain ⟨t,ht⟩ := card_pos.mp
      (show 0 < (comesFrom a n (d*v) y).card by omega)
    obtain ⟨act0,ge⟩ := mem_filter.mp (incoming_active le_rfl ht)
    have act := nested (Nat.mul_le_mul_right v hd) act0
    rcases ge.eq_or_lt with e|l
    · exact e.symm ▸ nested (by omega : j ≤ 2*v) act
    have tcap := roof t act
    apply lift_prime h (by omega) eq tcap act prime (by omega) l
      (by omega) eb ec
    have := rates.six (by omega : 0 < t) (by omega)
      (by omega : 0 < j) (by omega : j ≤ 2*v)
    omega
  let w := 2030*(j-k)/10000-31-(2*u+500)
  have many (t : ℕ) (ht : 0 < t) (small : t ≤ 316) :
      w+(2*u+500) ≤ cnt (u*t) k j := by
    have := rates.five (Nat.mul_pos (by omega : 0 < u) ht)
      ((Nat.mul_le_mul su small).trans (by decide))
      (by omega : 0 < k) (by omega : k ≤ j)
    unfold w
    omega
  have pay := local_rows h (by omega) (by omega) vk (by omega : k ≤ j)
    cp fr pr up (by omega) (by omega) size loss ts info
    (many 1 (by decide) (by decide)) (by
      intro t ht
      obtain ⟨l,r,ys,_⟩ := sub t ht
      exact many t (by omega) (by omega))
  have := Nat.mul_le_mul_right w big
  unfold w at *
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem wide_back {d z D E B : ℕ} (rates : Rates)
    (s : Strip a n u v k p) (su : u ≤ B) (sm : B ≤ 399) (sp : p ≤ 401)
    (bl : Blocked a n d v u) (big : z ≤ cnt (d*v) (p+1) (d*u))
    (mode : D = 1695 ∧ E = 255 ∨ D = 1800 ∧ E = 127 ∧ B ≤ 120)
    (ok : Fits B z D E) : False := by
  obtain ⟨h,low,up,pr,lo,hi,vk,kv,cp,fr,size,loss,roof⟩ := s
  have md : 2*v ≤ d*v := Nat.mul_le_mul_right v bl.2.1
  let L := 2*v-k
  let w := 2*B+500
  have len : 10750 ≤ L := by unfold L; omega
  have cost : 2*v/43 ≤ 581+(L-10750) := by unfold L; omega
  have one := rates.five (by omega : 0 < u*1) (by omega)
    (by omega : 0 < k) (by omega : k ≤ 2*v)
  let q := cnt (u*1) k (2*v)-w
  let r := (D*L+9999)/10000-(E+w)
  have dr : 10000*(E+w) ≤ D*L := by
    unfold w
    rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl,_⟩ <;> omega
  have cover (t : ℕ) (ht : t ∈ comesFrom a n (d*v) (p+1)) :
      r+(2*u+500) ≤ cnt (u*t) k (2*v) := by
    obtain ⟨act,gt⟩ := mem_filter.mp (incoming_active le_rfl ht)
    have := roof t (nested md act)
    have pos := Nat.mul_pos (by omega : 0 < u) (by omega : 0 < t)
    have est : D*L ≤ 10000*(cnt (u*t) k (2*v)+E) := by
      rcases mode with ⟨rfl,rfl⟩|⟨rfl,rfl,small⟩
      · exact rates.eight pos ((Nat.mul_le_mul (su.trans sm)
          (by omega : t ≤ 50000)).trans (by decide)) (by omega) (by omega)
      exact rates.seven pos ((Nat.mul_le_mul (su.trans small)
        (by omega : t ≤ 50000)).trans (by decide)) (by omega) (by omega)
    unfold r w
    unfold w at dr
    omega
  have pay := reverse_cut (q := q) bl (by omega) vk (by omega) md
    pr up (by omega) (by omega) size loss (by unfold q w; omega) cover
  have use := (Nat.add_le_add_left (Nat.mul_le_mul_right r big) q)
  have cap : z*r+q ≤ 4*w+L+(581+(L-10750))+1 := by
    unfold w L at *
    omega
  have charge : D*L ≤ 10000*(r+(E+w)) := by unfold r; omega
  have row : 2030*L ≤ 10000*(q+(31+w)) := by unfold L q; omega
  have bill := Nat.mul_le_mul_left z charge
  obtain ⟨slope,start⟩ := ok
  have extra := Nat.mul_le_mul_right (L-10750) slope
  have base := Nat.add_lt_add_of_lt_of_le start extra
  rw [← Nat.mul_add,Nat.add_sub_of_le len] at base
  have c : z*r+q+21500 ≤ 4*w+L+582+L+10750 := by
    omega
  rw [Nat.mul_sub] at base
  have adj : 20000*10750 ≤ 20000*L := by omega
  replace base := Nat.add_lt_add_right base (20000*10750)
  rw [Nat.add_assoc,Nat.sub_add_cancel adj] at base
  unfold w at *
  linarith only [base,bill,row,c,adj,len]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reverse_strip {d : ℕ} (rates : Rates) (bl : Blocked a n d v u)
    (low : 43 ≤ u) (su : u ≤ 399) (lo : 12500 ≤ v) (hi : v ≤ 25000)
    (cut : ∃ k, v ≤ k ∧ 100*k ≤ 114*v+99 ∧
      (exits a n k).card ≤ 4*u+999 ∧ (debt a n v k).card ≤ 2*u+500)
    (roof : ∀ t ∈ Active a n (2*v), t < 2*v)
    (cap : d*v < 43^12) : False := by
  obtain ⟨k,vk,kv,size,loss⟩ := cut
  obtain ⟨p,z,slot⟩ := pick low su
  obtain ⟨h,hd,hv,hu,_,cp,_,fr,_⟩ := id bl
  have fresh : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have s : Strip a n u v k p := ⟨h,low,slot.up,slot.pr,lo,hi,vk,kv,
    cp.symm,fresh,size,loss,roof⟩
  obtain ⟨ts,num,sub⟩ := slot_supply slot low hi hd (by positivity) cap
  rcases slot.test with ⟨small,sp,big⟩|⟨B,D,E,ub,bs,mode,fee⟩
  · apply small_back rates s sp small bl ts (big.trans num)
    intro y hy
    obtain ⟨l,r,e,f,g⟩ := sub y hy
    exact ⟨l,r,by omega,f,g⟩
  apply wide_back rates s ub bs slot.sp bl _ mode fee
  apply num.trans
  apply card_le_card
  intro y hy
  obtain ⟨l,r,_,_,cp⟩ := sub y hy
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,r⟩,cp⟩
end RatioBridge
end BackPart
namespace RatioBridge
export _root_.BandsTen.RatioBridge (Away)
theorem flip_all : Away 43 399 12500 25000 := by
  intro a n d u v low su lo hi _ bl
  rcases bl with f|r
  · exact forward_strip su lo hi f
  obtain ⟨roof,cap⟩ := RoofPart.RatioBridge.flip_roof r lo hi su
  obtain ⟨h,_,_,hu,_,cp,_,fr,_⟩ := id r
  exact BackPart.RatioBridge.reverse_strip BackPart.RatioBridge.rates
    r low su lo hi (small_cut h hu su lo hi cp fr (slots lo hi)) roof cap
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
export _root_.ULastSevenFields.RatioBridge (height)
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
export _root_.UTopNine.RatioDyadic (interval open_interval)
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
export _root_.UTopNine.RatioDyadic (weight)
end RatioDyadic
namespace RatioSieve
open Finset
export _root_.ULastSevenFields.Rpivot.RatioSieve (nineteen)
theorem nine {w : ℕ} (hw : 0 < w) (small : w ≤ 625000000) :
    w.primeFactors.card ≤ 9 := by
  have bound := nineteen hw
  by_contra! bad
  have := Nat.pow_le_pow_right (by decide : 0 < 19) bad
  omega
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
export _root_.ULastSevenFields.Rpivot.RatioSieve (tax)
theorem wide {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
    (size : s.card ≤ 9) : 1635/10000 ≤ density s := by
  let ps : Finset ℕ := {2,3,5,7,11,13,17,19}
  have per (p : ℕ) (hp : p ∈ s) :
      (22/23 : ℚ) ≤ (1-1/(p : ℚ))*tax p := by
    have pr := prime p hp
    by_cases ge : 23 ≤ p
    · have big : (23 : ℚ) ≤ p := by exact_mod_cast ge
      have le := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 23) big
      have miss : p ∉ ps := by simp [ps]; omega
      change p ∉ ({2,3,5,7,11,13,17,19} : Finset ℕ) at miss
      rw [tax,if_neg miss]
      linarith
    have low : p < 23 := by omega
    interval_cases p <;> norm_num [tax] at *
  have prod := prod_le_prod (fun _ _ => by norm_num : ∀ p ∈ s, (0:ℚ) ≤ 22/23)
    per
  rw [prod_const,prod_mul_distrib,← density] at prod
  have add (p : ℕ) : 1 ≤ tax p := by
    by_cases h : p ∈ ps
    · simp [ps] at h
      rcases h with h|h|h|h|h|h|h|h <;> subst p <;> norm_num [tax]
    unfold tax
    rw [if_neg h]
  have cost : ∏ p ∈ s, tax p ≤ ∏ p ∈ ps, tax p := by
    have eq : ∏ p ∈ s, tax p =
        ∏ p ∈ ps, (if p ∈ s then tax p else 1) := by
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
  have lo := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 22/23)
    (by norm_num) size
  have fin := lo.trans le
  norm_num [ps,tax] at fin
  linarith
end RatioSieve
namespace RatioSieve
open Finset
theorem wide_count {w a b : ℕ} (hw : 0 < w) (low : w ≤ 625000000)
    (hab : a ≤ b) :
    1635*(b-a) ≤
      10000*(((Ioc a b).filter fun z => w.Coprime z).card + 511) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := nine hw low
  have le := (abs_le.mp (discrepancy prime hab)).1
  rw [coprime_set hw] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := mul_le_mul_of_nonneg_left (wide prime size)
    (show 0 ≤ (b:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast hab))
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_mul,Nat.cast_add]
  push_cast
  linarith
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active blocked_cost)
open RatioBalance
export _root_.UTopNine.RatioBridge (ceiling_fresh receiver_cost prime_loss)
export _root_.UArriveSix.RatioBridge (exits high_balance)
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.UArriveSix.RatioBridge (cut_exists)
export _root_.ULastSevenFields.Rpivot.RatioBridge (lastSlice)
export _root_.ULastSevenFields.Forward.RatioBridge (cheap)
export _root_.UTopNine.RatioBridge (split_cost)
export _root_.ULastSevenFields.Forward.RatioBridge (tailRows)
theorem tail_small {w D : ℕ} (h : Trail a n) (hu : 0 < u)
    (us : u < 1250) (hv : 65536 ≤ v) (hd : v ≤ 2^18)
    (lo : u < w) (hi : w+D < v) (cp : u.Coprime w)
    (hf : ¬ Spent a n u w) (cheap : (comesFrom a n w (u+1)).card ≤ 119)
    (many : 300 ≤ ((Ioc 1250 3650).filter Nat.Prime).card) :
    179*(tailRows a n 3650 D v).card ≤ v+1 := by
  classical
  let ps := (Ioc 1250 3650).filter Nat.Prime
  let xs := ps.filter fun p => p.Coprime w ∧ ¬ Spent a n p w
  let ts := tailRows a n 3650 D v
  have rows (t : ℕ) (ht : t ∈ ts) : w < t ∧ t ∈ Active a n 3651 := by
    obtain ⟨ht,act⟩ := mem_filter.mp ht
    have := (mem_Ioc.mp ht).1
    exact ⟨by omega,act⟩
  have data (p : ℕ) (hp : p ∈ xs) :
      0 < p ∧ p < 3651 ∧ p.Coprime w ∧ ¬ Spent a n p w := by
    obtain ⟨hp,ok⟩ := mem_filter.mp hp
    have := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨by omega,by omega,ok⟩
  have pay : (∑ p ∈ xs, (ts.filter (fun t => t.Coprime p)).card) ≤ v+1 := by
    by_cases big : 3650 ≤ w
    · apply le_trans _ (by omega : w+1 ≤ v+1)
      apply receiver_cost h (by omega : 0 < w) xs ts _ _ rows
      · intro p hp
        obtain ⟨pos,lt,cs⟩ := data p hp
        exact ⟨pos,by omega,cs⟩
      intro p hp
      exact ⟨by omega,(data p hp).2.1,Or.inr rfl⟩
    apply le_trans _ (by omega : w+1+3651 ≤ v+1)
    exact split_cost h (by omega) (by omega) xs ts data
      (fun p hp => (data p hp).2.1) rows
  have loss (z : ℕ) (hz : 0 < z) (cap : z ≤ v) :
      (ps.filter fun p => ¬ z.Coprime p).card ≤ 1 := by
    apply prime_loss (by decide : 1 < 1250) hz (by omega)
    intro p hp
    obtain ⟨hp,pr⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioc.mp hp).1.le,pr⟩
  have rev : ¬ Spent a n w u := by
    rintro ⟨i,hi,e⟩
    exact hf ⟨i,hi,reversed e⟩
  have each (t : ℕ) (ht : t ∈ ts) :
      179 ≤ (xs.filter fun p => t.Coprime p).card := by
    let bad := ps.filter fun p => ¬ w.Coprime p
    let out := ps.filter fun p => ¬ t.Coprime p
    let ys := xs.filter fun p => t.Coprime p
    have sub : ps ⊆ ys ∪ (bad ∪ out ∪ comesFrom a n w (u+1)) := by
      intro p hp
      by_cases cw : w.Coprime p
      · by_cases ct : t.Coprime p
        · by_cases used : Spent a n p w
          · apply mem_union_right
            apply mem_union_right
            have gt := (mem_Ioc.mp (mem_filter.mp hp).1).1
            obtain ⟨i,hi,e⟩ := used
            rcases e with ⟨a1,a2⟩ | ⟨a1,a2⟩
            · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,
                a2,by omega⟩,a1⟩
            have := ceiling_fresh h hi a1 hu cp.symm rev
            omega
          exact mem_union_left _ (mem_filter.mpr
            ⟨mem_filter.mpr ⟨hp,cw.symm,used⟩,ct⟩)
        exact mem_union_right _ (mem_union_left _
          (mem_union_right _ (mem_filter.mpr ⟨hp,ct⟩)))
      exact mem_union_right _ (mem_union_left _
        (mem_union_left _ (mem_filter.mpr ⟨hp,cw⟩)))
    have l1 := (card_le_card sub).trans (card_union_le _ _)
    have l2 := card_union_le (bad ∪ out) (comesFrom a n w (u+1))
    have l3 := card_union_le bad out
    have l4 : bad.card ≤ 1 := loss w (by omega) (by omega)
    have l5 : out.card ≤ 1 := loss t (hu.trans (lo.trans (rows t ht).1))
      (mem_Ioc.mp (mem_filter.mp ht).1).2
    change 300 ≤ ps.card at many
    change 179 ≤ ys.card
    omega
  have bound := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bound
  simp only [card_filter] at bound pay
  rw [sum_comm] at pay
  rw [mul_comm]
  exact bound.trans pay
export _root_.ULastSevenFields.Forward.RatioBridge (tail_cost)
theorem time_cut (h : Trail a n) (hu : 0 < u) (huv : u < v)
    (hc : u.Coprime v) (hf : ¬ Spent a n u v) (us : u < 1250)
    (many : 4452+(lastSlice u v (v/24)).card+(v+1)/120 <
      (highTimes a n u v).card) :
    ∃ k ≤ n, ∃ w, u < w ∧ w+v/24 < v ∧ u.Coprime w ∧ ¬ Spent a k u w ∧
      (comesFrom a k w (u+1)).card ≤ 119 ∧
      800 ≤ ((exits a k (v+1)).filter (3650 < ·)).card := by
  obtain ⟨k,hk,eq⟩ := cut_exists (r := 4451) (by omega :
    4451 ≤ (highTimes a n u v).card)
  obtain ⟨w,lo,hi,cop,fresh,cost⟩ :=
    cheap h hu huv hc hf (D := v/24) hk (by omega) (by omega)
  refine ⟨k,hk,w,lo,hi,cop,fresh,cost,?_⟩
  have pref : Trail a k := ⟨h.start,h.pos,
    fun i lt => h.cop i (lt.trans_le hk),
    fun i lt => h.fresh i (lt.trans_le hk),
    fun i lt => h.least i (lt.trans_le hk)⟩
  have miss : u ∉ Active a k (v+1) := by
    intro hu
    obtain ⟨i,lt,he,le⟩ := mem_active.mp hu
    have := ceiling_fresh h (lt.trans_le hk) he (Nat.zero_lt_of_lt huv) hc hf
    omega
  have pay : (highTimes a k u v).card ≤ (exits a k (v+1)).card+1 :=
    high_balance pref (by omega) miss
  have sub : ((exits a k (v+1)).filter fun z => ¬ 3650 < z) ⊆ Icc 1 3650 := by
    intro z hz
    obtain ⟨hz,le⟩ := mem_filter.mp hz
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp (mem_filter.mp hz).1
    exact mem_Icc.mpr ⟨h.pos _,by omega⟩
  have le := card_le_card sub
  rw [Nat.card_Icc] at le
  have := card_filter_add_card_filter_not (s := exits a k (v+1)) (3650 < ·)
  omega
theorem arrivals17 (h : Trail a n) (hu : 0 < u) (huv : u < v)
    (hc : u.Coprime v) (hf : ¬ Spent a n u v)
    (hv : 65536 ≤ v) (hd : v ≤ 2^18) (us : u < 1250)
    (many : 300 ≤ ((Ioc 1250 3650).filter Nat.Prime).card) :
    (highTimes a n u v).card ≤ 4452+(lastSlice u v (v/24)).card+(v+1)/120 := by
  by_contra! gt
  obtain ⟨k,hk,w,lo,hi,cp,fw,cost,num⟩ := time_cut h hu huv hc hf us gt
  have pref : Trail a k := ⟨h.start,h.pos,
    fun i lt => h.cop i (lt.trans_le hk),
    fun i lt => h.fresh i (lt.trans_le hk),
    fun i lt => h.least i (lt.trans_le hk)⟩
  have few := tail_small pref hu us hv hd lo hi cp fw cost many
  have le := tail_cost (Z := 400) (D := v/24) (r := 3650) pref
    (by omega) hd le_rfl num ((v+1)/800+1) (by omega)
  omega
end RatioBridge
namespace RatioBatch
open Finset
export _root_.ULastSevenFields.Rpivot.RatioBatch (reserve)
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
export _root_.ULastSevenFields.Rpivot.RatioBatch (enough70)
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
def tall (a : ℕ → ℕ) (n u v : ℕ) :=
  (Active a n (2*v)).filter (u < ·)
theorem composite_rows (h : Trail a n) (hu : 0 < u) (us : u < 1250)
    (low : 100000 ≤ v) (high : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (rows : ∀ z ∈ Active a n (2*v), z < 2*v) :
    (tall a n u v).card ≤ 32 := by
  classical
  let xs := (Ioc v (2*v-1)).filter fun z => u.Coprime z ∧ ¬ Spent a n z u
  let ts := tall a n u v
  have pay := receiver_cost (m := 2*v) (k := 2*v) h hu xs ts (by
    intro z hz
    obtain ⟨hz,c,f⟩ := mem_filter.mp hz
    obtain ⟨l,r⟩ := mem_Ioc.mp hz
    exact ⟨by omega,by omega,c.symm,f⟩) (by
    intro z hz
    obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp hz).1
    exact ⟨by omega,by omega,Or.inl (by omega)⟩)
    (fun _ hz => (mem_filter.mp hz).symm)
  have arr := arrivals17 h hu (by omega) cp fr (by omega) (by omega) us
    RatioBatch.reserve
  have slice : (lastSlice u v (v/24)).card ≤ v/24 := by
    apply le_trans (card_le_card (filter_subset _ _))
    rw [Nat.card_Ico]
    omega
  let hits := (highTimes a n u v).image a
  have num : hits.card ≤ (highTimes a n u v).card := card_image_le
  have count (z : ℕ) (hz : z ∈ ts) :
      v/16 ≤ (xs.filter (z.Coprime ·)).card := by
    obtain ⟨ha,gt⟩ := mem_filter.mp hz
    have sm := rows z ha
    have den := RatioSieve.wide_count (Nat.mul_pos hu (hu.trans gt))
      (Nat.mul_le_mul us.le (show z ≤ 500000 by omega))
      (by omega : v ≤ 2*v-1)
    have sub : ((Ioc v (2*v-1)).filter ((u*z).Coprime ·)) ⊆
        xs.filter (z.Coprime ·) ∪ hits := by
      intro x hx
      obtain ⟨hx,c⟩ := mem_filter.mp hx
      obtain ⟨l,r⟩ := Nat.coprime_mul_iff_left.mp c
      by_cases sp : Spent a n x u
      · obtain ⟨i,hi,edge⟩ := sp
        have := (mem_Ioc.mp hx).1
        rcases edge with ⟨e,f⟩|⟨e,f⟩
        · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr
            ⟨mem_range.mpr hi,by omega,f⟩,e⟩)
        have := ceiling_fresh h hi e (by omega) cp fr
        omega
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,l,sp⟩,r⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have bound := sum_le_sum count
  rw [sum_const,smul_eq_mul] at bound
  simp only [card_filter] at bound pay
  rw [sum_comm] at pay
  have le := bound.trans pay
  by_contra! gt
  have := (Nat.mul_le_mul_right (v/16) gt).trans le
  omega
theorem composite_roof (h : Trail a n) (hu : 0 < u) (us : u < 1250)
    (low : 100000 ≤ v) (high : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (rows : ∀ z ∈ Active a n (2*v), z < 2*v) :
    (Active a n (2*v)).card ≤ 1282 ∧ a n < 2^50 := by
  have few := composite_rows h hu us low high cp fr rows
  have sub : Active a n (2*v) ⊆ range 1250 ∪ tall a n u v := by
    intro z hz
    by_cases gt : u < z
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,gt⟩)
    exact mem_union_left _ (mem_range.mpr (by omega))
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at cnt
  have sz : (Active a n (2*v)).card ≤ 1282 := by omega
  refine ⟨sz,?_⟩
  have mass : ∑ z ∈ Active a n (2*v), z ≤ 1282*500000 := by
    calc
      _ ≤ ∑ _z ∈ Active a n (2*v), 500000 := sum_le_sum (by
        intro z hz
        have := rows z hz
        omega)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right 500000 sz
  have lim := height h (by omega : 1 < 2*v) rows 1282 _ sz mass
  cases n with
  | zero => rw [h.start]; omega
  | succ i =>
    have := lim i (Nat.lt_succ_self i)
    omega
theorem composite_early (h : Trail a n) (hu : 0 < u) (us : u < 1250)
    (low : 100000 ≤ v) (high : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (rows : ∀ z ∈ Active a n (2*v), z < 2*v)
    (full : ∀ z, 0 < z → z < 2*v → (a n).Coprime z →
      Spent a n (a n) z) : a n < 2*v := by
  by_contra! bad
  obtain ⟨cnt,ht⟩ := composite_roof h hu us low high cp fr rows
  have many := weight (by omega : 4 ≤ v) (by omega : 2*v ≤ 2^19)
  have small : Nat.sqrt (2*v) < 708 := Nat.sqrt_lt.mpr (by omega)
  have loss := prime_loss (s := interval v) (l := 3)
    (by decide : 1 < 100000) (h.pos n) (ht.trans_le (by decide)) (by
      intro z hz
      obtain ⟨l,_,p⟩ := open_interval (by omega) z hz
      exact ⟨by omega,p⟩)
  have eq := card_filter_add_card_filter_not (s := interval v)
    ((a n).Coprime ·)
  have ret := returns_bound (L := 1)
    (s := (interval v).filter ((a n).Coprime ·)) h le_rfl rfl (by
      intro z hz
      obtain ⟨hz,c⟩ := mem_filter.mp hz
      obtain ⟨l,r,_⟩ := open_interval (by omega) z hz
      exact ⟨by omega,full z (by omega) r c⟩)
  have sub : comesFrom a n (a n) 1 ⊆ Active a n (2*v) :=
    fun _ hz => nested bad (mem_filter.mp (incoming_active le_rfl hz)).1
  have := card_le_card sub
  omega
theorem composite_band (h : Trail a n) (hu : 0 < u)
    (us : u < 1250) (low : 100000 ≤ v)
    (high : v ≤ 250000) (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ z ∈ Active a n (2*v), z < 2*v := by
  have bound (i : ℕ) (hi : i < n) (hit : 2*v ≤ a (i+1)) : a i < 2*v := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have pref : Trail a i := ⟨h.start,h.pos,
        fun j hj => h.cop j (hj.trans hi),
        fun j hj => h.fresh j (hj.trans hi),
        fun j hj => h.least j (hj.trans hi)⟩
      apply composite_early pref hu us low high cp
      · rintro ⟨j,hj,e⟩
        exact fr ⟨j,hj.trans hi,e⟩
      · intro t ht
        obtain ⟨j,hj,rfl,ge⟩ := mem_active.mp ht
        exact ih j hj (hj.trans hi) ge
      exact fun z hz lt => h.least i hi z hz (lt.trans_le hit)
  intro z hz
  obtain ⟨i,hi,rfl,hit⟩ := mem_active.mp hz
  exact bound i hi hit
theorem composite_window {w : ℕ} (bl : Blocked a n d v u)
    (le : u ≤ w) (room : 2*w ≤ d*u)
    (lo : 500 ≤ w) (us : w < 1250) (low : 100000 ≤ v)
    (high : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,hu,_,cp,last,fr,_⟩ := id bl
  have no : ¬ Spent a n u v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have sm := le.trans_lt us
  have rows := composite_band h (by omega) sm low high cp.symm no
  have ht := (composite_roof h (by omega) sm low high cp.symm no rows).2
  rw [last] at ht
  have few := composite_rows h (by omega) sm low high cp.symm no rows
  have many := RatioBatch.enough70 lo us
  have loss := prime_loss (s := interval w) (l := 5)
    (by decide : 1 < 500) (Nat.mul_pos (by omega : 0 < d) hv)
    (ht.trans_le (by decide)) (by
      intro z hz
      obtain ⟨l,_,p⟩ := open_interval (by omega) z hz
      exact ⟨by omega,p⟩)
  have eq := card_filter_add_card_filter_not (s := interval w)
    ((d*v).Coprime ·)
  have ret := blocked_cost (L := u+1)
    (s := (interval w).filter ((d*v).Coprime ·)) bl (by
      intro z hz
      obtain ⟨hz,c⟩ := mem_filter.mp hz
      obtain ⟨l,r,p⟩ := open_interval (by omega) z hz
      exact ⟨p.pos,by omega,r.trans_le room,c⟩)
  have sub : comesFrom a n (d*v) (u+1) ⊆ tall a n u v :=
    (incoming_active le_rfl).trans
      (filter_subset_filter _ (nested (Nat.mul_le_mul_right v hd)))
  have := card_le_card sub
  omega
theorem composite_reverse (bl : Blocked a n d v u)
    (lo : 500 ≤ u) (us : u < 1250) (low : 100000 ≤ v)
    (high : v ≤ 250000) : False :=
  composite_window bl le_rfl (Nat.mul_le_mul_right u bl.2.1) lo us low high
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
theorem sharp {s : Finset ℕ} (prime : ∀ p ∈ s, p.Prime)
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
end InnerSieve
namespace InnerSieve
open Finset
theorem sharp_count {w a b : ℕ} (hw : 0 < w) (low : w ≤ 500000)
    (hab : a ≤ b) :
    1918*(b-a) ≤ 10000*(((Ioc a b).filter fun z => w.Coprime z).card+63) := by
  have prime : ∀ p ∈ w.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have size := six hw low
  have le := (abs_le.mp (discrepancy prime hab)).1
  rw [coprime_set hw] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have den := mul_le_mul_of_nonneg_left (sharp prime size)
    (show 0 ≤ (b:ℚ)-a from sub_nonneg.mpr (by exact_mod_cast hab))
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_mul,Nat.cast_add]
  push_cast
  linarith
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
export _root_.UTopNine.RatioBridge (capped_cost)
export _root_.UArriveSix.RatioBridge (exits)
export _root_.UTopNine.RatioBridge (highTimes)
export _root_.ULastSevenFields.Rpivot.RatioBridge (lastSlice)
export _root_.ULastSevenFields.Forward.RatioBridge (tailRows tail_small)
theorem tail_cost {r e D Z : ℕ} (h : Trail a n) (hr : r+D ≤ v)
    (hd : v ≤ 2^18) (few : (tailRows a n r D v).card ≤ e)
    (many : 2*Z ≤ ((exits a n (v+1)).filter (r < ·)).card)
    (f : ℕ) (enough : 10000*(f+e+63) ≤ 1918*D) :
    2*Z*f ≤ v+1 := by
  let ys := (exits a n (v+1)).filter (r < ·)
  let qs := (Ioc (v-D) v).filter (· ∉ Active a n (r+1))
  have cover (z : ℕ) (hz : z ∈ ys) : r < z ∧ z ∈ Active a n (v+1) :=
    ⟨(mem_filter.mp hz).2,(mem_filter.mp (mem_filter.mp hz).1).1⟩
  have pay : (∑ q ∈ qs, (ys.filter (fun z => z.Coprime q)).card) ≤ v+1 := by
    apply capped_cost h qs ys _ _ cover
    · intro q hq
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hq
      refine ⟨by omega,by omega,?_⟩
      intro i lt he
      by_contra! gt
      exact hn (mem_active.mpr ⟨i,lt,he,gt⟩)
    intro q hq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
    exact ⟨by omega,by omega,Or.inl (by omega)⟩
  have each (z : ℕ) (hz : z ∈ ys) :
      f ≤ (qs.filter fun q => z.Coprime q).card := by
    obtain ⟨he,gt⟩ := mem_filter.mp hz
    have le : z < v+1 := (mem_filter.mp he).2
    have get := InnerSieve.sharp_count (by omega : 0 < z)
      (by omega) (by omega : v-D ≤ v)
    have sub : ((Ioc (v-D) v).filter fun q => z.Coprime q) ⊆
        (qs.filter fun q => z.Coprime q) ∪ tailRows a n r D v := by
      intro q hq
      obtain ⟨hq,cop⟩ := mem_filter.mp hq
      by_cases act : q ∈ Active a n (r+1)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq,act⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,act⟩,cop⟩)
    have size := (card_le_card sub).trans (card_union_le _ _)
    omega
  have bound := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bound
  simp only [card_filter] at bound pay
  rw [sum_comm] at pay
  exact (Nat.mul_le_mul_right f many).trans (bound.trans pay)
export _root_.CompositeUnited.RatioBridge (time_cut)
theorem arrivals17 (h : Trail a n) (hu : 0 < u) (huv : u < v)
    (hc : u.Coprime v) (hf : ¬ Spent a n u v)
    (hv : 65536 ≤ v) (hd : v ≤ 2^18) (us : u < 1250)
    (many : 300 ≤ ((Ioc 1250 3650).filter Nat.Prime).card) :
    (highTimes a n u v).card ≤ 4452+(lastSlice u v (v/24)).card+(v+1)/120 := by
  by_contra! gt
  obtain ⟨k,hk,w,lo,hi,cp,fw,cost,num⟩ := time_cut h hu huv hc hf us gt
  have pref : Trail a k := ⟨h.start,h.pos,
    fun i lt => h.cop i (lt.trans_le hk),
    fun i lt => h.fresh i (lt.trans_le hk),
    fun i lt => h.least i (lt.trans_le hk)⟩
  have few := tail_small pref hu us hv hd lo hi cp fw cost many
  have le := tail_cost (Z := 400) (D := v/24) (r := 3650) pref
    (by omega) hd le_rfl num ((v+1)/800+1) (by omega)
  omega
end RatioBridge
namespace InnerBatch
export _root_.FlipUnited.RoofPart.InnerBatch (chunks)
open Finset
export _root_.FlipUnited.RoofPart.InnerBatch (chunks_eq sound)
def piSeg (a b : ℕ) := ((Ioc a b).filter Nat.Prime).card
theorem block_sound {a b w l : ℕ} (ha : 1 ≤ a) (cap : a+l*w ≤ b^2) :
    chunks b.factorial a w l ≤ piSeg a (a+l*w) := by
  rw [chunks_eq]
  apply card_le_card
  intro p hp
  obtain ⟨hp,cop⟩ := mem_filter.mp hp
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨hp,sound (by omega) (by omega) cop⟩
set_option maxRecDepth 8192 in
def kz398 :
    PLift (300 ≤ chunks (Nat.factorial 84) 1250 50 48) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
theorem reserve : 300 ≤ piSeg 1250 3650 := by
  have check : 300 ≤ chunks (Nat.factorial 84) 1250 50 48 := kz398.down
  exact check.trans (block_sound (by decide) (by decide))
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
export _root_.ULastSevenFields.Forward.RatioBridge (high_cost)
open InnerSieve
theorem forward65 (bl : Blocked a n d x y) (sm : x < 1250)
    (low : 65536 ≤ y) (high : y ≤ 2^18) : False := by
  obtain ⟨h,hd,hx,hy,_,cp,_,fr,_⟩ := id bl
  have up := arrivals17 h hx (by omega) cp fr low high sm InnerBatch.reserve
  have cap := (high_cost bl).trans (Nat.mul_le_mul_left _ up)
  have bound : d ≤ 6 := by
    have := forward_four bl (by omega)
    omega
  have big := Nat.mul_le_mul_right y hd
  have pos := Nat.mul_pos (by omega : 0 < d) hx
  have small : d*x ≤ 500000 := (Nat.mul_le_mul bound sm.le).trans (by decide)
  by_cases other : 3 ≤ d
  · have den := sharp_count pos small (by omega : y ≤ d*y-1)
    have := Nat.mul_le_mul_right y other
    have slice : (lastSlice x y (y/24)).card ≤ y/24 := by
      apply le_trans (card_le_card (filter_subset _ _))
      rw [Nat.card_Ico]
      omega
    omega
  have e : d = 2 := by omega
  subst d
  have prime (w : ℕ) (p : ℕ) (hp : p ∈ w.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hp).1
  have s := six pos small
  have p := sharp (prime (2*x)) s
  have q : density x.primeFactors ≤ 2*density (2*x).primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hx.ne',Nat.prime_two.primeFactors,
      singleton_union]
    by_cases hit : 2 ∈ x.primeFactors
    · rw [insert_eq_of_mem hit]
      linarith [(density_range (prime x)).1]
    unfold density
    rw [prod_insert hit]
    norm_num
    linarith
  let D := y/24
  have lo := (abs_le.mp (discrepancy (prime (2*x))
    (show y ≤ 2*y-1 by omega))).1
  rw [coprime_set pos,Nat.cast_sub (by omega : 1 ≤ 2*y)] at lo
  have hi := (abs_le.mp (discrepancy (prime x)
    (show y-D-1 ≤ y-1 by omega))).2
  have eq : Ioc (y-D-1) (y-1) = Ico (y-D) y := by
    ext; simp; unfold D; omega
  rw [coprime_set hx,eq,Nat.cast_sub (by omega : 1 ≤ y),
    Nat.cast_sub (by unfold D; omega : 1 ≤ y-D),
    Nat.cast_sub (by unfold D; omega : D ≤ y)] at hi
  have p1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) s
  have p2 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
    (six hx (by omega))
  have dy : (24:ℚ)*D ≤ y := by exact_mod_cast (show 24*D ≤ y by
    unfold D; omega)
  have yl : (65536:ℚ) ≤ y := by exact_mod_cast low
  have pay : (((Ioc y (2*y-1)).filter ((2*x).Coprime ·)).card : ℚ) ≤
      2*(4452+((Ico (y-D) y).filter (x.Coprime ·)).card+((y+1)/120 : ℕ)) := by
    exact_mod_cast cap
  have last : (120:ℚ)*((y+1)/120 : ℕ) ≤ y+1 :=
    by exact_mod_cast (show 120*((y+1)/120) ≤ y+1 by omega)
  push_cast at lo hi
  linarith only [lo,hi,pay,p1,p2,last,yl,dy,
    mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℚ) D),
    mul_le_mul_of_nonneg_left p (show (0:ℚ) ≤ y-1-4*D by linarith)]
end RatioBridge
end Forward
namespace RatioBridge
export _root_.BandsTen.RatioBridge (Away)
theorem composite_all : Away 500 1249 100000 250000 := by
  intro a n d u v lo hu lv hi _ bl
  rcases bl with f|r
  · exact Forward.RatioBridge.forward65 f (by omega) (by omega) (by omega)
  exact composite_reverse r lo (by omega) lv hi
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
theorem step_cost (h : Trail a n) (hu : u < k) (km : k ≤ m)
    (xs ts : Finset ℕ)
    (hx : ∀ x ∈ xs, k ≤ x ∧ x < m ∧
      ∀ i < n, a i = x → a (i+1) ≤ u)
    (ht : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m) :
    (∑ x ∈ xs, ((ts.filter fun t => t.Coprime x).card + 1)) ≤
      (Active a n k).card + (m-k) + 1 := by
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
        (if x ∈ Active a n k then 1 else 0) +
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
        x ∈ Active a n k := by
      intro eq ne no
      have lt := lt_of_le_of_ne (hs x).1.bound (fun e => ne (e ▸ eq))
      have bad := ((hs x).2 lt).2
      simp [l,stair,← eq,xm] at bad
      simp [xm] at no
      exact mem_active.mpr ⟨_,lt,eq.symm,by omega⟩
    unfold atV
    clear * - key z; grind
  have le := sum_le_sum pay
  have sub : xs ⊆ range m :=
    fun x h => mem_range.mpr (hx x h).2.1
  have eq : (range m).filter (· ∈ xs) = xs := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun t => ⟨sub t,t⟩⟩
  have sz : ((range m).filter (· ∈ Active a n k)).card ≤
      (Active a n k).card :=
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
export _root_.BandsTen.RatioBridge (base_rows)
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
export _root_.BandsTen.RatioBridge (charge_bound)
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
export _root_.BandsTen.RatioBridge (gap_limit)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
export _root_.BandsTen.RatioBridge (reach_bound)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
theorem local_rows {r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (Active a n k).card ≤ b)
    (below : ∀ t ∈ Active a n k, t < k)
    (one : q+(b+1) ≤ cnt (u*1) k m)
    (many : ∀ t ∈ Active a n m, u < t → r+(b+1) ≤ cnt (u*t) k m) :
    ((Active a n m).filter (u < ·)).card*r + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ b+1 := by
    have gap : Gap a n k 0 (Active a n k) := by
      refine ⟨below,fun i hi le => mem_active.mpr ⟨i,hi,rfl,le⟩,?_⟩
      exact fun _ ht => mem_active.mp ht
    have sub : c ⊆ charged a n k (Active a n k) := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge (vk.trans lt)
    exact card_image_le.trans ((card_le_card sub).trans
      ((charge_bound h gap).trans (Nat.add_le_add_right size _)))
  let xs := ((Ico k m).filter u.Coprime) \ bad
  let ts := (Active a n m).filter (u < ·)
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
    omega) (fun _ ht => (mem_filter.mp ht).symm)
  have large : q ≤ xs.card := (clean_band bad cost one).trans
    (card_filter_le _ _)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad cost (many t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at pay
  simp only [card_filter] at bill pay
  rw [sum_comm] at bill
  exact (Nat.add_le_add bill large).trans
    (pay.trans (Nat.add_le_add_right (Nat.add_le_add_right size _) _))
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m : ℕ}
theorem tri_height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size d : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : ∑ t ∈ Active a n m, t ≤ d) :
    ∀ i < n, 2*a (i+1) < 2*m + size*(size+7)*d := by
  intro i hi
  induction size generalizing m with
  | zero =>
    by_contra! bad
    have act : a i ∈ Active a n m :=
      mem_active.mpr ⟨i,hi,rfl,by simp at bad; omega⟩
    have := card_pos.mpr ⟨a i,act⟩
    omega
  | succ k ih =>
    let w := (k+1+3)*d
    have eq : (k+1)*(k+1+7)*d = 2*w+k*(k+7)*d := by unfold w; ring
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
      exact (gap_limit h gap hm ne).not_ge (Nat.mul_le_mul (by omega) hs)
    have mass := (sum_le_sum_of_subset_of_nonneg (f := fun x => x)
      sub (by intros; omega)).trans hs
    have lt := ih (m := m+w) (by omega)
      (fun t ht => (below t (sub ht)).trans_le (Nat.le_add_right _ _))
      size mass
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
export _root_.BandsTen.RatioBridge (lift_row)
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
export _root_.UNextThirteen.RatioSieve (sharp_count)
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
theorem narrow_count {lo hi : ℕ} (hp : 0 < t) (ht : t ≤ 500000)
    (hl : 0 < lo) (hs : lo ≤ hi) :
    1918*(hi-lo) ≤ 10000*(cnt t lo hi+63) := by
  have p := RatioSieve.sharp_count hp ht (by omega : lo-1 ≤ hi-1)
  have eq : Ioc (lo-1) (hi-1) = Ico lo hi := by ext; simp; omega
  rw [eq,show hi-1-(lo-1) = hi-lo by omega] at p
  exact p
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def kz399 :
    PLift (101 ≤ RatioBatch.chunks (Nat.factorial 26) 42 1 587) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem reserve : 101 ≤ ((Ico 43 630).filter Nat.Prime).card := by
  have count : 101 ≤ RatioBatch.chunks (Nat.factorial 26) 42 1 587 := kz399.down
  rw [RatioBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    RatioBatch.sound (by omega) (by omega) cp⟩
theorem base630 (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^38)
    (safe : ∀ t ∈ Active a n (v+v/4), t < v+v/4) :
    ∀ t ∈ Active a n (v+v/4), t < 630 := by
  apply base_rows (r := 48) (d := 42*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 43 630).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 10) (by decide : 1 < 43)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^38 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 630).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 101 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+v/4)
    omega
  omega
variable {k : ℕ}
def kz400 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 30) 629 5 34) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 800 < k)
    (all : ∀ t ∈ Active a n k, t < 630) (top : a n < 2^38)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 630 800).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 30) 629 5 34 := kz400.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 630)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 630) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 630).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+v/4), t < 630 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+v/4
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^38 := by
      have := reach_bound tr k 630 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base630 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 800 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
theorem six_upper (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6 := by
  let k := v+v/4
  let l := v+5*v/8
  let m := v+4*v/5
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  have bound := unrestricted h hu small lo hi cp fr
  have size : (Active a n k).card ≤ 630 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 630 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 630) :
      16*v/1000+(630+1) ≤ cnt (u*t) k l ∧
      23*v/1000+(67+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 500000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 67 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 25 := by
      by_contra! many
      have := Nat.mul_le_mul_right (16*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  have last := local_rows h hu (by omega) (by unfold l; omega) lm cp fr next
    (fun t ht => (bound t (nested kl ht)).trans_le (by unfold l; omega))
    (est 1 (by decide) (by decide)).2
    (fun t ht _ => (est t (pos ht)
      (bound t (nested (kl.trans lm) ht))).2)
  by_contra! many
  have := Nat.mul_le_mul_right (23*v/1000) many
  unfold l m at *
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n k u v : ℕ}
def kz401 :
    PLift (5 ≤ RatioBatch.chunks (Nat.factorial 30) 629 5 34) := PLift.up <| by
  decide +kernel
theorem no_large_full (h : Trail a n) (hk : 800 < k)
    (all : ∀ t ∈ Active a n k, t < 630) (top : a n < 2^38)
    (full : ∀ y, 0 < y → y < k → (a n).Coprime y → Spent a n (a n) y) :
    a n < k := by
  by_contra! big
  let ps := (Ico 630 800).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ RatioBatch.chunks (Nat.factorial 30) 629 5 34 := kz401.down
    rw [RatioBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      RatioBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 630)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 630) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,full y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 630).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem forward_fast {d : ℕ} (bl : Blocked a n d u v)
    (small : u ≤ 42) (lo : 12500 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hu,hv,_,cp,last,fr,full⟩ := bl
  let k := v+v/4
  have vk : v ≤ k := by unfold k; omega
  have kl : 800 < k := by omega
  have km : k ≤ 2*v := by unfold k; omega
  have reach := Nat.mul_le_mul_right v hd
  have low := unrestricted h hu small lo hi cp fr
  have top : a n < 2^38 := by
    have := reach_bound h k 630 (by omega) (by omega) low n le_rfl
    unfold k at *
    omega
  have lt := no_large_full h kl low top
    (fun y hp hy => full y hp (hy.trans_le (km.trans reach)))
  let ys := (Ico k (2*v)).filter (a n).Coprime
  have cost := returns_bound (s := ys) (L := k) h le_rfl rfl (by
    intro y hy
    obtain ⟨hy,c⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ico.mp hy
    exact ⟨l,full y (by omega) (r.trans_le reach) c⟩)
  let s := Active a n k
  have gap : Gap a n k 0 s :=
    ⟨fun t ht => (low t ht).trans_le (by omega),
      fun i hi le => mem_active.mpr ⟨i,hi,rfl,le⟩,
      fun _ ht => mem_active.mp ht⟩
  have size : s.card ≤ 630 := by
    simpa using card_le_card
      (show s ⊆ range 630 from fun t ht => mem_range.mpr (low t ht))
  have miss : u ∉ s := by
    intro act
    obtain ⟨i,hi,e,g⟩ := mem_active.mp act
    exact (ceiling_fresh h hi e hv cp fr).not_ge (vk.trans g)
  have sub : comesFrom a n (a n) k ⊆ (charged a n k s).image a := by
    intro x hx
    obtain ⟨i,hit,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e,l⟩ := mem_filter.mp hit
    have ix := mem_range.mp hi
    have cop := h.cop i ix
    rw [e,last] at cop
    have := Nat.mul_le_mul_right u hd
    obtain ⟨j,hj,edge⟩ := h.least i ix u hu (by omega)
      (Nat.coprime_mul_iff_right.mp cop).2
    rcases edge with ⟨p,q⟩|⟨p,q⟩
    · exact mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (hj.trans ix),by omega,q.symm ▸ miss⟩,p⟩
    have := ceiling_fresh h (hj.trans ix) p hv cp fr
    omega
  have le := (card_le_card sub).trans
    (card_image_le.trans (charge_bound h gap))
  have many := narrow_count (h.pos n) (by omega) (by omega) km
  change 1918*(2*v-k) ≤ 10000*(ys.card+63) at many
  unfold k at *
  omega
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
set_option maxRecDepth 32768 in
def kz407 : PLift (∀ t : Fin 630, 0 < t.val →
    8/35 ≤ density t.val.primeFactors ∧ t.val.primeFactors.card ≤ 4) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 32768 in
theorem small_density : ∀ t : Fin 630, 0 < t.val →
    8/35 ≤ density t.val.primeFactors ∧ t.val.primeFactors.card ≤ 4 := kz407.down
set_option maxRecDepth 32768 in
def kz408 : PLift (∀ y : Fin 100, 5 ≤ y.val → y.val.Prime →
    4/5 ≤ density y.val.primeFactors ∧ y.val.primeFactors.card ≤ 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 32768 in
theorem odd_density : ∀ y : Fin 100, 5 ≤ y.val → y.val.Prime →
    4/5 ≤ density y.val.primeFactors ∧ y.val.primeFactors.card ≤ 1 := kz408.down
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
theorem window_error {w b : ℕ} (hw : 0 < w) (hb : 0 < b) :
    |((shared b (b+2000) w).card : ℚ) -
      2000*density w.primeFactors| ≤ 2^w.primeFactors.card-1 := by
  have h := discrepancy (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (by omega : b-1 ≤ b+1999)
  rw [coprime_set hw] at h
  have eq : Ioc (b-1) (b+1999) = Ico b (b+2000) := by
    ext; simp; omega
  have dif : ((b+1999 : ℕ) : ℚ) - ((b-1 : ℕ) : ℚ) = 2000 := by
    rw [Nat.cast_sub hb]
    push_cast
    ring
  rw [eq,dif] at h
  exact h
theorem five_lift {a : ℕ → ℕ} {n b t y : ℕ} (h : Trail a n)
    (hb : 630 < b) (below : ∀ x ∈ Active a n b, x < 630)
    (count : (Active a n b).card ≤ 48) (ht : t ∈ Active a n (b+2000))
    (hy : 0 < y) (ys : y < 100) (five : 5 ≤ y) (o : y.Prime) (lt : y < t) :
    y ∈ Active a n b := by
  have ts := below t (nested (by omega) ht)
  have pos : 0 < t := by omega
  have d := small_density ⟨t,ts⟩ pos
  have j := joint pos ts hy ys five o
  have up := (abs_le.mp (window_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (window_error (Nat.mul_pos pos hy)
    (by omega : 0 < b))).1
  have one := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) d.2
  have two := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) j.2
  have low : 8/35 ≤ density t.primeFactors := d.1
  apply lift_row h (by omega) (fun x hx => (below x hx).trans hb) ht hy lt
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right count 1)) _).trans_lt
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  linarith [j.1]
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (blocked_cost)
theorem five_cap (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (five : 5 ≤ u) (small : u ≤ 42) (pr : u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    ∀ t ∈ Active a n (2*v), t < u := by
  obtain ⟨h,_,hv,_,_,cp,_,fr,_⟩ := bl
  let b := v+4*v/5
  have miss : u ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have rev : ¬ Spent a n u v := by
      rintro ⟨j,hj,edge⟩
      exact fr ⟨j,hj,reversed edge⟩
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have size : (Active a n b).card ≤ 48 := by
    have sub : Active a n b ⊆
        range u ∪ (Active a n b).filter (u < ·) := by
      intro t ht
      rcases lt_or_ge t u with l|r
      · exact mem_union_left _ (mem_range.mpr l)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,
        lt_of_le_of_ne r (fun e => miss (e.symm ▸ ht))⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    unfold b at *
    omega
  intro t ht
  by_contra! big
  apply miss
  rcases big.eq_or_lt with eq|gt
  · exact eq.symm ▸ nested (by unfold b; omega : b ≤ 2*v) ht
  exact five_lift h (by unfold b; omega : 630 < b)
    (fun x hx => bound x (nested (by unfold b; omega) hx)) size
    (nested (by unfold b; omega) ht) pr.pos (by omega) five pr gt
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
theorem five_reverse (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (five : 5 ≤ u) (small : u ≤ 42) (pr : u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) : False := by
  have cap := five_cap bl lo five small pr few bound
  obtain ⟨h,hd,hv,hu,_,cp,an,_,_⟩ := id bl
  have bad (y : ℕ) (l : u ≤ y) (r : y < d*u) :
      ¬ (d*v).Coprime y := by
    intro cop
    have pay := blocked_cost (s := {y}) (L := u) bl (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨by omega,l,r,cop⟩)
    rw [card_singleton] at pay
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (comesFrom a n (d*v) u).card by omega)
    obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl hx)
    exact ge.not_gt (cap x (nested (Nat.mul_le_mul_right v hd) act))
  have du := Nat.mul_le_mul_right u hd
  have ge : 5 ≤ d := by
    by_contra! lt
    exact bad u le_rfl (by omega) (Nat.coprime_mul_iff_left.mpr
      ⟨(pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (by omega : 0 < d) (by omega))).symm,cp⟩)
  obtain ⟨ps,exp,band⟩ := five_product five small
  have cost : (∏ p ∈ ps, p) ≤ d*v := by
    apply Nat.le_of_dvd (by positivity)
    apply prod_primes_dvd
    · intro z hz
      exact (band z hz).1.prime
    intro z hz
    obtain ⟨prime,l,r⟩ := band z hz
    by_contra no
    exact bad z l (r.trans_le (Nat.mul_le_mul_right u ge))
      (prime.coprime_iff_not_dvd.mpr no).symm
  have large : 4000000 < d*v := exp.trans_le cost
  have sub : Active a n (2*v) ⊆ range 42 :=
    fun t ht => mem_range.mpr ((cap t ht).trans_le small)
  have sz : (Active a n (2*v)).card ≤ 42 := by simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ 861 :=
    (sum_le_sum_of_subset_of_nonneg (f := id) sub (by intros; omega)).trans
      (by change ∑ t ∈ range 42, t ≤ 861; rw [sum_range_id])
  have pos : 1 ≤ n := by
    by_contra! z
    rw [show n = 0 by omega,h.start] at an
    omega
  have roof := tri_height h (by omega : 1 < 2*v)
    (fun t ht => (cap t ht).trans (by omega)) 42 861 sz mass (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,an] at roof
  omega
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
set_option maxRecDepth 32768 in
def kz409 : PLift (∀ t : Fin 630, Nat.Coprime 2 t.val →
    16/35 ≤ density t.val.primeFactors ∧ t.val.primeFactors.card ≤ 3) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 32768 in
theorem odd_source : ∀ t : Fin 630, Nat.Coprime 2 t.val →
    16/35 ≤ density t.val.primeFactors ∧ t.val.primeFactors.card ≤ 3 := kz409.down
set_option maxRecDepth 32768 in
def kz410 : PLift (∀ y : Fin 100, Nat.Coprime 6 y.val →
    2/3 ≤ density y.val.primeFactors ∧ y.val.primeFactors.card ≤ 2) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 32768 in
theorem rough_density : ∀ y : Fin 100, Nat.Coprime 6 y.val →
    2/3 ≤ density y.val.primeFactors ∧ y.val.primeFactors.card ≤ 2 := kz410.down
theorem rough_joint {t y : ℕ} (ht : 0 < t) (ts : t < 630)
    (hy : 0 < y) (ys : y < 100) (odd : Nat.Coprime 2 t) (o : Nat.Coprime 6 y) :
    density t.primeFactors * (2/3) ≤ density (t*y).primeFactors ∧
      (t*y).primeFactors.card ≤ 5 := by
  have lt := odd_source ⟨t,ts⟩ odd
  have ly := rough_density ⟨y,ys⟩ o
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
theorem rough_lift {a : ℕ → ℕ} {n b t y : ℕ} (h : Trail a n)
    (hb : 630 < b) (below : ∀ x ∈ Active a n b, x < 630)
    (count : (Active a n b).card ≤ 48) (ht : t ∈ Active a n (b+2000))
    (hy : 0 < y) (ys : y < 100) (odd : Nat.Coprime 2 t)
      (o : Nat.Coprime 6 y) (lt : y < t) :
    y ∈ Active a n b := by
  have ts := below t (nested (by omega) ht)
  have pos : 0 < t := by omega
  have d := odd_source ⟨t,ts⟩ odd
  have j := rough_joint pos ts hy ys odd o
  have up := (abs_le.mp (window_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (window_error (Nat.mul_pos pos hy)
    (by omega : 0 < b))).1
  have one := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) d.2
  have two := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) j.2
  have low : 16/35 ≤ density t.primeFactors := d.1
  apply lift_row h (by omega) (fun x hx => (below x hx).trans hb) ht hy lt
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right count 1)) _).trans_lt
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  linarith [j.1]
variable {a : ℕ → ℕ} {n v u d : ℕ}
theorem middle_cap (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (five : 5 ≤ u) (small : u ≤ 42)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    ∀ t ∈ Active a n (2*v), t < 71 ∧ (Nat.Coprime 2 t → t < 61) := by
  obtain ⟨h,_,hv,_,_,cp,_,fr,_⟩ := bl
  let b := v+4*v/5
  have miss : u ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have rev : ¬ Spent a n u v := by
      rintro ⟨j,hj,edge⟩
      exact fr ⟨j,hj,reversed edge⟩
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have size : (Active a n b).card ≤ 48 := by
    have sub : Active a n b ⊆
        range u ∪ (Active a n b).filter (u < ·) := by
      intro t ht
      rcases lt_or_ge t u with l|r
      · exact mem_union_left _ (mem_range.mpr l)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,
        lt_of_le_of_ne r (fun e => miss (e.symm ▸ ht))⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    unfold b at *
    omega
  intro t ht
  have fit (s : Finset ℕ)
      (all : ∀ y ∈ s, 42 < y ∧ y ∈ Active a n b) :
      s.card ≤ 6 := by
    apply le_trans (card_le_card _) few
    intro y hy
    obtain ⟨gt,act⟩ := all y hy
    exact mem_filter.mpr ⟨act,by omega⟩
  constructor
  · by_contra! gt
    let s : Finset ℕ := {43,47,53,59,61,67,71}
    have shape : ∀ y ∈ s, 42 < y ∧ y ≤ 71 ∧ y.Prime := by decide
    apply (show ¬ s.card ≤ 6 by decide)
    apply fit
    intro y hy
    obtain ⟨l,r,pr⟩ := shape y hy
    refine ⟨l,?_⟩
    rcases (r.trans gt).eq_or_lt with eq|lt
    · exact eq.symm ▸ nested (by unfold b; omega : b ≤ 2*v) ht
    exact five_lift h (by unfold b; omega : 630 < b)
      (fun x hx => bound x (nested (by unfold b; omega) hx)) size
      (nested (by unfold b; omega) ht) pr.pos (by omega) (by omega) pr lt
  intro odd
  by_contra! gt
  let s : Finset ℕ := {43,47,49,53,55,59,61}
  have shape : ∀ y ∈ s, 42 < y ∧ y ≤ 61 ∧ Nat.Coprime 6 y := by decide
  apply (show ¬ s.card ≤ 6 by decide)
  apply fit
  intro y hy
  obtain ⟨l,r,cp⟩ := shape y hy
  refine ⟨l,?_⟩
  rcases (r.trans gt).eq_or_lt with eq|lt
  · exact eq.symm ▸ nested (by unfold b; omega : b ≤ 2*v) ht
  exact rough_lift h (by unfold b; omega : 630 < b)
    (fun x hx => bound x (nested (by unfold b; omega) hx)) size
    (nested (by unfold b; omega) ht) (by omega) (by omega) odd cp lt
theorem middle_reverse (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 36 ≤ u) (small : u ≤ 42)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) : False := by
  have cap := middle_cap bl lo (by omega) small few bound
  obtain ⟨h,hd,hv,hu,_,cp,an,_,_⟩ := id bl
  have bad (y : ℕ) (pr : y.Prime) (l : 61 ≤ y) (r : y < d*u)
      (test : d = 2 ∨ 71 ≤ y) : y ∣ d*v := by
    by_contra no
    have pay := blocked_cost (s := {y}) (L := y) bl (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨pr.pos,le_rfl,r,(pr.coprime_iff_not_dvd.mpr no).symm⟩)
    rw [card_singleton] at pay
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (comesFrom a n (d*v) y).card by omega)
    obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl hx)
    obtain ⟨lt,odd⟩ := cap x (nested (Nat.mul_le_mul_right v hd) act)
    have two := test.resolve_right (by omega)
    obtain ⟨i,hit,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e,_⟩ := mem_filter.mp hit
    have c := h.cop i (mem_range.mp hi)
    rw [e,two] at c
    exact (odd (Nat.coprime_mul_iff_left.mp c.symm).1).not_ge (l.trans ge)
  by_cases two : d = 2
  · let ps : Finset ℕ := {61,67,71}
    have every : ∀ y ∈ ps, y.Prime ∧ 61 ≤ y ∧ y ≤ 71 := by decide
    have cost : (∏ y ∈ ps, y) ≤ v := by
      apply Nat.le_of_dvd hv
      apply prod_primes_dvd
      · exact fun y hy => (every y hy).1.prime
      intro y hy
      obtain ⟨pr,l,r⟩ := every y hy
      exact (pr.dvd_mul.mp (bad y pr l (by rw [two]; omega)
        (.inl two))).resolve_left (Nat.not_dvd_of_pos_of_lt
          (by omega) (by omega))
    exact (show ¬ (∏ y ∈ ps, y) ≤ 250000 by decide) (cost.trans hi)
  let ps : Finset ℕ := {71,73,79,83,89}
  have every : ∀ y ∈ ps, y.Prime ∧ 71 ≤ y ∧ y ≤ 89 := by decide
  have cost : (∏ y ∈ ps, y) ≤ d*v := by
    apply Nat.le_of_dvd (by positivity)
    apply prod_primes_dvd
    · exact fun y hy => (every y hy).1.prime
    intro y hy
    obtain ⟨pr,l,r⟩ := every y hy
    have := Nat.mul_le_mul_right u (by omega : 3 ≤ d)
    exact bad y pr (by omega) (by omega) (.inr l)
  have sub : Active a n (2*v) ⊆ range 71 :=
    fun t ht => mem_range.mpr (cap t ht).1
  have sz : (Active a n (2*v)).card ≤ 71 := by simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ 2485 :=
    (sum_le_sum_of_subset_of_nonneg (f := id) sub (by intros; omega)).trans
      (by change ∑ t ∈ range 71, t ≤ 2485; rw [sum_range_id])
  have ge := Nat.mul_le_mul_right v hd
  have pos : 1 ≤ n := by
    by_contra! z
    rw [show n = 0 by omega,h.start] at an
    omega
  have roof := tri_height h (by omega : 1 < 2*v)
    (fun t ht => (cap t ht).1.trans (by omega)) 71 2485 sz mass
    (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,an] at roof
  have huge : 1000000000 < ∏ y ∈ ps, y := by decide
  omega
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
export _root_.FlipUnited.RoofPart.InnerParity (gap_bound)
end InnerParity
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra odd_requires_exit)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged charge_bound)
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
  refine lt_of_lt_of_le (InnerParity.gap_bound s e hp one m g ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro w hw hw' ho
  rcases odd_requires_exit h gap hm hw hw' ho with ⟨i,hi,hx,ht⟩ | hf
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega,ht⟩,hx⟩
  · exact hf ▸ mem_insert_self _ _
export _root_.UFinishFour.RatioBridge (force_unit)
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
theorem tri_height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size d : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : ∑ t ∈ Active a n m, t ≤ d) :
    ∀ i < n, 2*a (i+1) < 2*m + size*(size+7)*d := by
  intro i hi
  induction size generalizing m with
  | zero =>
    by_contra! bad
    have act : a i ∈ Active a n m :=
      mem_active.mpr ⟨i,hi,rfl,by simp at bad; omega⟩
    have := card_pos.mpr ⟨a i,act⟩
    omega
  | succ k ih =>
    let w := (k+1+3)*d
    have eq : (k+1)*(k+1+7)*d = 2*w+k*(k+7)*d := by unfold w; ring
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
      exact (gap_limit h gap hm ne).not_ge (Nat.mul_le_mul (by omega) hs)
    have mass := (sum_le_sum_of_subset_of_nonneg (f := fun x => x)
      sub (by intros; omega)).trans hs
    have lt := ih (m := m+w) (by omega)
      (fun t ht => (below t (sub ht)).trans_le (Nat.le_add_right _ _))
      size mass
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
export _root_.UEndFive.EndLow.RatioBridge (lift_row)
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density)
end InnerSieve
namespace RatioBridge
open InnerSieve Finset
export _root_.TinyComplete.RatioBridge (small_density joint window_error)
theorem five_lift {a : ℕ → ℕ} {n b t y : ℕ} (h : Trail a n)
    (hb : 630 < b) (below : ∀ x ∈ Active a n b, x < 630)
    (count : (Active a n b).card ≤ 48) (ht : t ∈ Active a n (b+2000))
    (hy : 0 < y) (ys : y < 100) (five : 5 ≤ y) (o : y.Prime) (lt : y < t) :
    y ∈ Active a n b := by
  have ts := below t (nested (by omega) ht)
  have pos : 0 < t := by omega
  have d := small_density ⟨t,ts⟩ pos
  have j := joint pos ts hy ys five o
  have up := (abs_le.mp (window_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (window_error (Nat.mul_pos pos hy)
    (by omega : 0 < b))).1
  have one := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) d.2
  have two := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) j.2
  have low : 8/35 ≤ density t.primeFactors := d.1
  apply lift_row h (by omega) (fun x hx => (below x hx).trans hb) ht hy lt
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right count 1)) _).trans_lt
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  linarith [j.1]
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
  apply lift_row h (Nat.le_add_right b (q*(t*y)))
    below (nested span ht) hy lt
  rw [cycles]
  have e : q*(t*y) = q*y*t := by ring
  rw [e,cycles]
  exact gain
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b t : ℕ}
def RefinedRows (a : ℕ → ℕ) (n u v : ℕ) : Prop :=
  ∀ ts : Finset ℕ,
    (∀ t ∈ ts, u < t ∧ t ∈ Active a n (v+4*v/5)) →
    (∀ t ∈ ts, 11 ≤ t ∧ t < 100 ∧ t.Prime) →
    ts.card ≤ if u = 30 then 3 else 2
def limit (u : ℕ) : ℕ :=
  if u ≤ 10 then 17 else if u ≤ 12 then 19 else if u ≤ 16 then 23 else 31
def floorRow (u : ℕ) := if u = 9 then 9 else limit u
def bill (u : ℕ) :=
  if u ≤ 16 then insert 5 ((Ico (floorRow u) (3*u)).filter Nat.Prime)
  else (Ico (floorRow u) (3*u)).filter Nat.Prime
set_option maxRecDepth 8192 in
def kz411 : PLift (∀ z : Fin 22, 9 ≤ z.val → ¬ z.val.Prime →
    2 < ((Ioc z.val (limit z.val)).filter Nat.Prime).card ∧
    (∀ y ∈ (Ioc z.val (limit z.val)).filter Nat.Prime, 11 ≤ y) ∧
    800000 < ∏ p ∈ bill z.val, p) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
theorem limits : ∀ z : Fin 22, 9 ≤ z.val → ¬ z.val.Prime →
    2 < ((Ioc z.val (limit z.val)).filter Nat.Prime).card ∧
    (∀ y ∈ (Ioc z.val (limit z.val)).filter Nat.Prime, 11 ≤ y) ∧
    800000 < ∏ p ∈ bill z.val, p := kz411.down
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def kz412 : PLift (∀ z : Fin 22, z.val = 9 ∨ z.val = 15 ∨ z.val = 21 →
    ∀ x : Fin 31, z.val < x.val → x.val < limit z.val →
    z.val = 9 ∨ Nat.Coprime 2 x.val →
    let q := 2500/(x.val*z.val)
    q*z.val*x.val.totient + 4*(z.val+7) <
      2*(q*(x.val*z.val).totient)) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem cycle_limits : ∀ z : Fin 22, z.val = 9 ∨ z.val = 15 ∨ z.val = 21 →
    ∀ x : Fin 31, z.val < x.val → x.val < limit z.val →
    z.val = 9 ∨ Nat.Coprime 2 x.val →
    let q := 2500/(x.val*z.val)
    q*z.val*x.val.totient + 4*(z.val+7) <
      2*(q*(x.val*z.val).totient) := kz412.down
theorem trio (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 9 ≤ u) (small : u < 22) (np : ¬ u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : RefinedRows a n u v) :
    d = 2 ∧ ¬ (u = 9 ∨ u = 15 ∨ u = 21) := by
  obtain ⟨h,hd,hv,hu,_,cp,an,fr,_⟩ := id bl
  let b := v+4*v/5
  have miss : u ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have rev : ¬ Spent a n u v := by
      rintro ⟨j,hj,edge⟩
      exact fr ⟨j,hj,reversed edge⟩
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have size : (Active a n b).card ≤ u+6 := by
    have sub : Active a n b ⊆
        range u ∪ (Active a n b).filter (u < ·) := by
      intro t ht
      rcases lt_or_ge t u with l|r
      · exact mem_union_left _ (mem_range.mpr l)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,
        lt_of_le_of_ne r (fun e => miss (e.symm ▸ ht))⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    unfold b at *
    omega
  have top : limit u ≤ 31 := by unfold limit; split_ifs <;> omega
  obtain ⟨num,eleven,prod⟩ := limits ⟨u,small⟩ low np
  have cap (t : ℕ) (ht : t ∈ Active a n (2*v)) : t < limit u := by
    by_contra! ge
    apply num.not_ge
    have row := rows ((Ioc u (limit u)).filter Nat.Prime)
    rw [if_neg (by omega : u ≠ 30)] at row
    apply row
    · intro y hy
      obtain ⟨hy,pr⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ioc.mp hy
      refine ⟨l,?_⟩
      rcases (r.trans ge).eq_or_lt with e|lt
      · exact e.symm ▸ nested (by omega : v+4*v/5 ≤ 2*v) ht
      exact five_lift (b := b) h (by unfold b; omega : 630 < b)
        (fun x hx => bound x (nested (by unfold b; omega) hx))
        (by omega) (nested (by unfold b; omega) ht) pr.pos
        (by omega) (by omega) pr lt
    intro y hy
    have l := eleven y hy
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    obtain ⟨_,r⟩ := mem_Ioc.mp hy
    exact ⟨l,by omega,pr⟩
  have strict (t : ℕ) (ht : t ∈ Active a n (2*v))
      (odd : u = 9 ∨ u = 15 ∨ u = 21)
      (ok : u = 9 ∨ Nat.Coprime 2 t) : t < u := by
    by_contra! ge
    apply miss
    rcases ge.eq_or_lt with e|lt
    · exact e.symm ▸ nested (by unfold b; omega : b ≤ 2*v) ht
    have cut := cap t ht
    let q := 2500/(t*u)
    have gain : q*u*t.totient + 4*(u+7) < 2*(q*(t*u).totient) :=
      cycle_limits ⟨u,small⟩ odd ⟨t,by omega⟩ lt cut ok
    have span : q*(t*u) ≤ 2500 := Nat.div_mul_le_self _ _
    exact cycle_lift (q := q) h
      (fun x hx => (bound x (nested (by unfold b; omega) hx)).trans
        (by unfold b; omega)) ht hu lt (by unfold b; omega) (by omega)
  have reach (y : ℕ) (pos : 0 < y) (lt : y < d*u) (cop : (d*v).Coprime y) :
      ∃ x ∈ Active a n (2*v), y ≤ x ∧ (d*v).Coprime x := by
    have pay := blocked_cost (s := {y}) (L := y) bl (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨pos,le_rfl,lt,cop⟩)
    rw [card_singleton] at pay
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (comesFrom a n (d*v) y).card by omega)
    obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl hx)
    refine ⟨x,nested (Nat.mul_le_mul_right v hd) act,ge,?_⟩
    obtain ⟨i,hit,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e,_⟩ := mem_filter.mp hit
    have c := h.cop i (mem_range.mp hi)
    rwa [e,Nat.coprime_comm] at c
  have two : d = 2 := by
    by_contra ne
    have du := Nat.mul_le_mul_right u (show 3 ≤ d by omega)
    have bad (y : ℕ) (l : floorRow u ≤ y) (r : y < 3*u) :
        ¬ (d*v).Coprime y := by
      intro c
      have p : 0 < floorRow u := by
        unfold floorRow limit
        split_ifs <;> omega
      obtain ⟨x,hx,ge,_⟩ := reach y (p.trans_le l) (r.trans_le du) c
      unfold floorRow at l
      split at l
      · rename_i eq
        have := strict x hx (.inl eq) (.inl eq)
        omega
      exact (cap x hx).not_ge (l.trans ge)
    have large : 800000 < d*v := by
      apply lt_of_lt_of_le prod
      apply Nat.le_of_dvd (by positivity)
      change (∏ p ∈ bill u, p) ∣ d*v
      have subset : bill u ⊆ insert 5
          ((Ico (floorRow u) (3*u)).filter Nat.Prime) := by
        unfold bill; split; exact Subset.refl _; exact subset_insert _ _
      apply prod_primes_dvd
      · intro z hz
        rcases mem_insert.mp (subset hz) with e|h
        · exact e.symm ▸ (by decide : Nat.Prime 5).prime
        exact (mem_filter.mp h).2.prime
      intro z hz
      rcases mem_insert.mp (subset hz) with e|h
      · rw [e]
        have sm : u ≤ 16 := by
          by_contra! gt
          unfold bill at hz
          rw [if_neg (by omega : ¬ u ≤ 16),e] at hz
          have le := (mem_Ico.mp (mem_filter.mp hz).1).1
          unfold floorRow limit at le
          split_ifs at le <;> omega
        by_contra no
        have c := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr no).symm
        exact bad 25 (by unfold floorRow limit; split_ifs <;> omega)
          (by omega) (show (d*v).Coprime (5*5) from
            Nat.coprime_mul_iff_right.mpr ⟨c,c⟩)
      obtain ⟨hz,pr⟩ := mem_filter.mp h
      obtain ⟨l,r⟩ := mem_Ico.mp hz
      by_contra no
      exact bad z l r (pr.coprime_iff_not_dvd.mpr no).symm
    have sub : Active a n (2*v) ⊆ range 31 :=
      fun t ht => mem_range.mpr ((cap t ht).trans_le top)
    have sz : (Active a n (2*v)).card ≤ 31 := by simpa using card_le_card sub
    have mass : ∑ t ∈ Active a n (2*v), t ≤ 465 :=
      (sum_le_sum_of_subset_of_nonneg (f := id) sub (by intros; omega)).trans
        (by change ∑ t ∈ range 31, t ≤ 465; rw [sum_range_id])
    have pos : 1 ≤ n := by
      by_contra! z
      rw [show n = 0 by omega,h.start] at an
      omega
    have roof := tri_height h (by omega : 1 < 2*v)
      (fun t ht => ((cap t ht).trans_le top).trans (by omega))
      31 465 sz mass (n-1) (by omega)
    rw [Nat.sub_add_cancel pos,an] at roof
    omega
  refine ⟨two,?_⟩
  intro odd
  have cop : Nat.Coprime 2 u := by rcases odd with rfl|rfl|rfl <;> decide
  subst d
  obtain ⟨x,hx,ge,c⟩ := reach u hu (by omega)
    (Nat.coprime_mul_iff_left.mpr ⟨cop,cp⟩)
  exact (strict x hx odd (.inr (Nat.coprime_mul_iff_left.mp c).1)).not_ge ge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b t : ℕ}
def endpoints : Finset ℕ := {10,12,14,16,18,20}
def picks (u : ℕ) : Finset ℕ :=
  if u = 10 then {11,13} else if u = 12 then {13,15,17}
  else if u = 14 then {15,17} else if u = 16 then {17,19}
  else if u = 18 then {19,21,23} else {21,23,25}
def base (u v : ℕ) :=
  if u = 10 then v+74*v/100 else if u = 14 then v+7*v/8 else v+4*v/5
def finalSet : Finset ℕ := {12,14,16,18,20}
def lastOdd (u : ℕ) :=
  if u ≤ 14 then 17 else if u = 16 then 19 else if u = 18 then 23 else 25
def lengthAt (u : ℕ) := if u = 14 then 1560 else 2000
def mark (u v : ℕ) := base u v + lengthAt u
def forces (u t y : ℕ) : Prop :=
  0 < y ∧ y ≤ t ∧ (y < t →
    let q := lengthAt u / (t*y)
    q*y*t.totient + 4*(u+7) < 2*(q*(t*y).totient))
instance (u t y : ℕ) : Decidable (forces u t y) := by
  unfold forces
  infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def kz413 : PLift (∀ u ∈ finalSet, ∀ z : Fin 31, z.val < limit u →
    (Nat.Coprime 2 z.val → lastOdd u ≤ z.val →
      ∀ y ∈ picks u, forces u z.val y) ∧
    (¬ Nat.Coprime 2 z.val → u ≤ 14 → u ≤ z.val → forces u z.val u)) := PLift.up <| by
  decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem table : ∀ u ∈ finalSet, ∀ z : Fin 31, z.val < limit u →
    (Nat.Coprime 2 z.val → lastOdd u ≤ z.val →
      ∀ y ∈ picks u, forces u z.val y) ∧
    (¬ Nat.Coprime 2 z.val → u ≤ 14 → u ≤ z.val → forces u z.val u) := kz413.down
theorem even_cap (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 9 ≤ u) (small : u < 22) (np : ¬ u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : RefinedRows a n u v)
    (us : u ∈ finalSet)
    (cost : ¬ picks u ⊆ Active a n (base u v)) :
    ∀ t ∈ Active a n (mark u v),
      (Nat.Coprime 2 t → t < lastOdd u) ∧
      (¬ Nat.Coprime 2 t → u ≤ 14 → t < u) := by
  let b := v+4*v/5
  have hb : b ≤ base u v ∧ b+2000 ≤ mark u v ∧ mark u v ≤ 2*v := by
    simp [finalSet] at us
    unfold mark lengthAt base b
    split_ifs <;> omega
  obtain ⟨h,hd,hv,hu,_,cp,an,fr,_⟩ := id bl
  have miss : u ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have rev : ¬ Spent a n u v := by
      rintro ⟨j,hj,edge⟩
      exact fr ⟨j,hj,reversed edge⟩
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have size : (Active a n b).card ≤ u+6 := by
    have sub : Active a n b ⊆
        range u ∪ (Active a n b).filter (u < ·) := by
      intro t ht
      rcases lt_or_ge t u with l|r
      · exact mem_union_left _ (mem_range.mpr l)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,
        lt_of_le_of_ne r (fun e => miss (e.symm ▸ ht))⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    unfold b at *
    omega
  have top : limit u ≤ 31 := by unfold limit; split_ifs <;> omega
  obtain ⟨num,eleven,prod⟩ := limits ⟨u,small⟩ low np
  have cap (t : ℕ) (ht : t ∈ Active a n (b+2000)) : t < limit u := by
    by_contra! ge
    apply num.not_ge
    have row := rows ((Ioc u (limit u)).filter Nat.Prime)
    rw [if_neg (by omega : u ≠ 30)] at row
    apply row
    · intro y hy
      obtain ⟨hy,pr⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ioc.mp hy
      refine ⟨l,?_⟩
      rcases (r.trans ge).eq_or_lt with e|lt
      · exact e.symm ▸ nested (by unfold b; omega : v+4*v/5 ≤ b+2000) ht
      exact five_lift (b := b) h (by unfold b; omega : 630 < b)
        (fun x hx => bound x (nested (by unfold b; omega) hx))
        (by omega) (nested (by unfold b; omega) ht) pr.pos
        (by omega) (by omega) pr lt
    intro y hy
    have l := eleven y hy
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    obtain ⟨_,r⟩ := mem_Ioc.mp hy
    exact ⟨l,by omega,pr⟩
  intro t ht
  have tlim := cap t (nested hb.2.1 ht)
  obtain ⟨odd,even⟩ := table u us ⟨t,tlim.trans_le top⟩ tlim
  have push (y : ℕ) (hy : forces u t y) : y ∈ Active a n (base u v) := by
    obtain ⟨pos,le,gain⟩ := hy
    rcases le.eq_or_lt with eq|lt
    · exact eq.symm ▸ nested (Nat.le_add_right _ (lengthAt u)) ht
    have num := (card_le_card (nested (a := a) (n := n) hb.1)).trans size
    have inequality := gain lt
    dsimp only at inequality
    apply cycle_lift (q := lengthAt u / (t*y)) h _ ht pos lt
    · exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
    · omega
    exact fun x hx => (bound x (nested (by unfold b at hb; omega) hx)).trans
      (by unfold b at hb; omega)
  constructor
  · intro o
    by_contra! ge
    exact cost (fun y hy => push y (odd o ge y hy))
  intro e l
  by_contra! ge
  exact miss (nested hb.1 (push u (even e l ge)))
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
theorem five_cap (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (five : 5 ≤ u) (small : u ≤ 42) (pr : u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    ∀ t ∈ Active a n (2*v), t < u := by
  obtain ⟨h,_,hv,_,_,cp,_,fr,_⟩ := bl
  let b := v+4*v/5
  have miss : u ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have rev : ¬ Spent a n u v := by
      rintro ⟨j,hj,edge⟩
      exact fr ⟨j,hj,reversed edge⟩
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have size : (Active a n b).card ≤ 48 := by
    have sub : Active a n b ⊆
        range u ∪ (Active a n b).filter (u < ·) := by
      intro t ht
      rcases lt_or_ge t u with l|r
      · exact mem_union_left _ (mem_range.mpr l)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,
        lt_of_le_of_ne r (fun e => miss (e.symm ▸ ht))⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    unfold b at *
    omega
  intro t ht
  by_contra! big
  apply miss
  rcases big.eq_or_lt with eq|gt
  · exact eq.symm ▸ nested (by unfold b; omega : b ≤ 2*v) ht
  exact five_lift h (by unfold b; omega : 630 < b)
    (fun x hx => bound x (nested (by unfold b; omega) hx)) size
    (nested (by unfold b; omega) ht) pr.pos (by omega) five pr gt
export _root_.TinyComplete.RatioBridge (five_product)
theorem five_reverse (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (five : 5 ≤ u) (small : u ≤ 42) (pr : u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) : False := by
  have cap := five_cap bl lo five small pr few bound
  obtain ⟨h,hd,hv,hu,_,cp,an,_,_⟩ := id bl
  have bad (y : ℕ) (l : u ≤ y) (r : y < d*u) :
      ¬ (d*v).Coprime y := by
    intro cop
    have pay := blocked_cost (s := {y}) (L := u) bl (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨by omega,l,r,cop⟩)
    rw [card_singleton] at pay
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (comesFrom a n (d*v) u).card by omega)
    obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl hx)
    exact ge.not_gt (cap x (nested (Nat.mul_le_mul_right v hd) act))
  have du := Nat.mul_le_mul_right u hd
  have ge : 5 ≤ d := by
    by_contra! lt
    exact bad u le_rfl (by omega) (Nat.coprime_mul_iff_left.mpr
      ⟨(pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (by omega : 0 < d) (by omega))).symm,cp⟩)
  obtain ⟨ps,exp,band⟩ := five_product five small
  have cost : (∏ p ∈ ps, p) ≤ d*v := by
    apply Nat.le_of_dvd (by positivity)
    apply prod_primes_dvd
    · intro z hz
      exact (band z hz).1.prime
    intro z hz
    obtain ⟨prime,l,r⟩ := band z hz
    by_contra no
    exact bad z l (r.trans_le (Nat.mul_le_mul_right u ge))
      (prime.coprime_iff_not_dvd.mpr no).symm
  have large : 4000000 < d*v := exp.trans_le cost
  have sub : Active a n (2*v) ⊆ range 42 :=
    fun t ht => mem_range.mpr ((cap t ht).trans_le small)
  have sz : (Active a n (2*v)).card ≤ 42 := by simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ 861 :=
    (sum_le_sum_of_subset_of_nonneg (f := id) sub (by intros; omega)).trans
      (by change ∑ t ∈ range 42, t ≤ 861; rw [sum_range_id])
  have pos : 1 ≤ n := by
    by_contra! z
    rw [show n = 0 by omega,h.start] at an
    omega
  have roof := tri_height h (by omega : 1 < 2*v)
    (fun t ht => (cap t ht).trans (by omega)) 42 861 sz mass (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,an] at roof
  omega
def tier (u : ℕ) := if u = 22 then 31 else if u < 29 then 37 else
  if u = 29 then 41 else 43
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def kz414 : PLift (∀ i : Fin 36, 22 ≤ i.val → i.val ≠ 23 →
    (if i.val = 30 then 3 else 2) <
      ((Ioc i.val (tier i.val)).filter Nat.Prime).card ∧
    1500000 < ∏ p ∈ (Ico (tier i.val) (2*i.val)).filter Nat.Prime, p) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tier_check : ∀ i : Fin 36, 22 ≤ i.val → i.val ≠ 23 →
    (if i.val = 30 then 3 else 2) <
      ((Ioc i.val (tier i.val)).filter Nat.Prime).card ∧
    1500000 < ∏ p ∈ (Ico (tier i.val) (2*i.val)).filter Nat.Prime, p := kz414.down
theorem refined_reverse (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 22 ≤ u) (small : u < 36)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : RefinedRows a n u v) : False := by
  by_cases eq : u = 23
  · exact five_reverse bl lo hi (by omega) (by omega) (by rw [eq]; decide)
      few bound
  obtain ⟨num,prod⟩ := tier_check ⟨u,small⟩ low eq
  change (if u = 30 then 3 else 2) <
    ((Ioc u (tier u)).filter Nat.Prime).card at num
  have top : tier u ≤ 43 := by unfold tier; split_ifs <;> omega
  obtain ⟨h,hd,hv,hu,_,cp,an,fr,_⟩ := id bl
  let b := v+4*v/5
  have size : (Active a n b).card ≤ 48 := by
    have sub : Active a n b ⊆
        Icc 1 u ∪ (Active a n b).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with l|r
      · apply mem_union_left
        apply mem_Icc.mpr
        obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
        exact ⟨h.pos _,l⟩
      exact mem_union_right _ (mem_filter.mpr ⟨ht,r⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    unfold b at *
    omega
  have cap (t : ℕ) (ht : t ∈ Active a n (2*v)) : t < tier u := by
    by_contra! ge
    apply num.not_ge
    apply rows
    · intro y hy
      obtain ⟨hy,pr⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ioc.mp hy
      refine ⟨l,?_⟩
      rcases (r.trans ge).eq_or_lt with e|lt
      · exact e.symm ▸ nested (by omega : v+4*v/5 ≤ 2*v) ht
      exact five_lift h (by unfold b; omega : 630 < b)
        (fun x hx => bound x (nested (by omega) hx)) size
        (nested (by omega) ht) pr.pos (by omega) (by omega) pr lt
    intro y hy
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ioc.mp hy
    exact ⟨by omega,by omega,pr⟩
  have large : 1500000 < d*v := by
    apply lt_of_lt_of_le prod
    apply Nat.le_of_dvd (by positivity)
    apply prod_primes_dvd
    · exact fun _ hz => (mem_filter.mp hz).2.prime
    intro y hy
    obtain ⟨hy,pr⟩ := mem_filter.mp hy
    obtain ⟨l,r⟩ := mem_Ico.mp hy
    change tier u ≤ y at l
    change y < 2*u at r
    by_contra no
    have pay := blocked_cost (s := {y}) (L := y) bl (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨pr.pos,le_rfl,r.trans_le (Nat.mul_le_mul_right u hd),
        (pr.coprime_iff_not_dvd.mpr no).symm⟩)
    rw [card_singleton] at pay
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (comesFrom a n (d*v) y).card by omega)
    obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl hx)
    exact (cap x (nested (Nat.mul_le_mul_right v hd) act)).not_ge (l.trans ge)
  have sub : Active a n (2*v) ⊆ range 43 :=
    fun t ht => mem_range.mpr ((cap t ht).trans_le top)
  have sz : (Active a n (2*v)).card ≤ 43 := by simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n (2*v), t ≤ 903 :=
    (sum_le_sum_of_subset_of_nonneg (f := id) sub (by intros; omega)).trans
      (by change ∑ t ∈ range 43, t ≤ 903; rw [sum_range_id])
  have pos : 1 ≤ n := by
    by_contra! z
    rw [show n = 0 by omega,h.start] at an
    omega
  have roof := tri_height h (by omega : 1 < 2*v)
    (fun t ht => (cap t ht).trans (by omega)) 43 903 sz mass (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,an] at roof
  omega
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
export _root_.FlipUnited.RoofPart.InnerParity (periodic_sum)
theorem odd_site (s : Finset ℕ) (_hp : ∀ t ∈ s, 0 < t)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,11} : Finset ℕ))
    (one : 1 ∈ s) (m : ℕ) :
    ∃ i < 29, Odd ((s.filter fun t =>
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
  let r := fun t : ℕ => if t = 11 then 11
    else if t = 5 then 5 else if t = 7 then 7 else 6
  let p : Finset ℕ := {5,6,7,11}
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
    rcases h with h|h|h|h|h|h|h|h|h|h <;> subst t <;>
      simp only [r,f,show (8:ℕ) = 2*(2*2) by decide,
        show (4:ℕ) = 2*2 by decide,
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
    have sz : ∑ d ∈ p, d = 29 := by decide +kernel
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
theorem gap_bound (s e : Finset ℕ) (hp : ∀ t ∈ s, 0 < t)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,11} : Finset ℕ))
    (one : 1 ∈ s) (m L : ℕ)
    (he : ∀ n, m ≤ n → n < m+L →
      Odd ((s.filter fun t => Nat.Coprime n t).card) → n ∈ e) :
    L < (e.card+1) * 29 := by
  classical
  by_contra! h
  let d := 29
  choose j hj using fun i : ℕ => odd_site s hp cap one (m+i*d)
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
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra odd_requires_exit)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged charge_bound)
theorem long_gap (h : Trail a n) (gap : Gap a n m g s)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,11} : Finset ℕ))
    (hm : 1 < m) (one : 1 ∈ s) :
    g < (s.card+3) * 29 := by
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
  refine lt_of_lt_of_le (InnerParity.gap_bound s e hp cap one m g ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro w hw hw' ho
  rcases odd_requires_exit h gap hm hw hw' ho with ⟨i,hi,hx,ht⟩ | hf
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega,ht⟩,hx⟩
  · exact hf ▸ mem_insert_self _ _
export _root_.UFinishFour.RatioBridge (force_unit)
theorem gap_limit (h : Trail a n) (gap : Gap a n m g s)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,11} : Finset ℕ))
    (hm : 1 < m) (hs : s.Nonempty) :
    g < (s.card+3) * 29 := by
  by_contra! hlong
  apply (long_gap h gap cap hm _).not_ge hlong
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
    (Nat.mul_le_mul_left _ (show t ≤ 29 from by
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
    exact (long_gap h gap cap hm one).not_ge hlong
  have hh := card_le_card_of_injOn f hmapping mono.injective.injOn
  rw [card_range] at hh
  omega
theorem tri_height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : Active a n m ⊆ ({1,2,3,4,5,6,7,8,9,11} : Finset ℕ)) :
    ∀ i < n, 2*a (i+1) < 2*m + size*(size+7)*29 := by
  intro i hi
  induction size generalizing m with
  | zero =>
    by_contra! bad
    have act : a i ∈ Active a n m :=
      mem_active.mpr ⟨i,hi,rfl,by simp at bad; omega⟩
    have := card_pos.mpr ⟨a i,act⟩
    omega
  | succ k ih =>
    let w := (k+1+3)*29
    have eq : (k+1)*(k+1+7)*29 = 2*w+k*(k+7)*29 := by unfold w; ring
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
      exact (gap_limit h gap hs hm ne).not_ge (Nat.mul_le_mul_right _
        (by omega))
    have lt := ih (m := m+w) (by omega)
      (fun t ht => (below t (sub ht)).trans_le (Nat.le_add_right _ _))
      size (sub.trans hs)
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
export _root_.UEndFive.EndLow.RatioBridge (lift_row)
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
set_option maxRecDepth 32768 in
def kz415 : PLift (∀ y : Fin 100, 11 ≤ y.val → y.val.Prime →
    10/11 ≤ density y.val.primeFactors ∧ y.val.primeFactors.card ≤ 1) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 32768 in
theorem odd_density : ∀ y : Fin 100, 11 ≤ y.val → y.val.Prime →
    10/11 ≤ density y.val.primeFactors ∧ y.val.primeFactors.card ≤ 1 := kz415.down
theorem joint {t y : ℕ} (ht : 0 < t) (ts : t < 630)
    (hy : 0 < y) (ys : y < 100) (five : 11 ≤ y) (o : y.Prime) :
    density t.primeFactors * (10/11) ≤ density (t*y).primeFactors ∧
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
theorem window_error {w b : ℕ} (hw : 0 < w) (hb : 0 < b) :
    |((shared b (b+785) w).card : ℚ) -
      785*density w.primeFactors| ≤ 2^w.primeFactors.card-1 := by
  have h := discrepancy (s := w.primeFactors)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (by omega : b-1 ≤ b+784)
  rw [coprime_set hw] at h
  have eq : Ioc (b-1) (b+784) = Ico b (b+785) := by
    ext; simp; omega
  have dif : ((b+784 : ℕ) : ℚ) - ((b-1 : ℕ) : ℚ) = 785 := by
    rw [Nat.cast_sub hb]
    push_cast
    ring
  rw [eq,dif] at h
  exact h
theorem five_lift {a : ℕ → ℕ} {n b t y : ℕ} (h : Trail a n)
    (hb : 630 < b) (below : ∀ x ∈ Active a n b, x < 630)
    (count : (Active a n b).card ≤ 16) (ht : t ∈ Active a n (b+785))
    (hy : 0 < y) (ys : y < 100) (five : 11 ≤ y) (o : y.Prime) (lt : y < t) :
    y ∈ Active a n b := by
  have ts := below t (nested (by omega) ht)
  have pos : 0 < t := by omega
  have d := small_density ⟨t,ts⟩ pos
  have j := joint pos ts hy ys five o
  have up := (abs_le.mp (window_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (window_error (Nat.mul_pos pos hy)
    (by omega : 0 < b))).1
  have one := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) d.2
  have two := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) j.2
  have low : 8/35 ≤ density t.primeFactors := d.1
  apply lift_row h (by omega) (fun x hx => (below x hx).trans hb) ht hy lt
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right count 1)) _).trans_lt
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  linarith [j.1]
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
export _root_.TinyComplete.Tri.RatioBridge (cycle_lift)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v : ℕ}
theorem ten_end (bl : Blocked a n 2 v 10) (lo : 12500 ≤ v)
    (size : (Active a n (v+74*v/100)).card ≤ 16)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : ¬ ({11,13} : Finset ℕ) ⊆ Active a n (v+74*v/100)) :
    False := by
  obtain ⟨h,_,hv,_,_,cp,an,fr,_⟩ := bl
  let b := v+74*v/100
  have miss : 10 ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    have rev : ¬ Spent a n 10 v := by
      rintro ⟨j,hj,edge⟩
      exact fr ⟨j,hj,reversed edge⟩
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have cap : Active a n (b+785) ⊆
      ({1,2,3,4,5,6,7,8,9,11} : Finset ℕ) := by
    intro x hx
    have small : x < 13 := by
      by_contra! ge
      apply rows
      intro y hy
      have cases : y = 11 ∨ y = 13 := by simpa using hy
      rcases (show y ≤ x by omega).eq_or_lt with e|lt
      · exact e.symm ▸ nested (by unfold b; omega) hx
      exact five_lift h (by omega)
        (fun t ht => bound t (nested (by omega) ht)) size hx
        (by omega) (by omega) (by omega)
        (by rcases cases with rfl|rfl <;> decide) lt
    have pos : 0 < x := by
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp hx
      exact h.pos i
    by_contra no
    simp at no
    have ne : x ≠ 10 := fun e => miss (e ▸ nested (by omega) hx)
    have eq : x = 12 := by omega
    subst x
    apply miss
    apply cycle_lift (q := 4) h _ hx (by decide) (by decide) (by omega)
    · have cost : 4*10*Nat.totient 12 + 4*(16+1) <
          2*(4*Nat.totient (12*10)) := by decide +kernel
      change (Active a n b).card ≤ 16 at size
      omega
    exact fun t ht => (bound t (nested (by unfold b; omega) ht)).trans
      (by unfold b; omega)
  have pos : 1 ≤ n := by
    by_contra! z
    rw [show n = 0 by omega,h.start] at an
    omega
  have roof := tri_height h (by unfold b; omega : 1 < b+785)
    (fun t ht => (bound t (nested (by unfold b; omega) ht)).trans
      (by unfold b; omega)) 10 ((card_le_card cap).trans (by decide)) cap
    (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,an] at roof
  unfold b at roof
  omega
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
export _root_.FlipUnited.RoofPart.InnerParity (periodic_sum)
theorem odd_site (s : Finset ℕ) (_hp : ∀ t ∈ s, 0 < t)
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
theorem gap_bound (s e : Finset ℕ) (hp : ∀ t ∈ s, 0 < t)
    (cap : s ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ))
    (one : 1 ∈ s) (m L : ℕ)
    (he : ∀ n, m ≤ n → n < m+L →
      Odd ((s.filter fun t => Nat.Coprime n t).card) → n ∈ e) :
    L < (e.card+1) * 18 := by
  classical
  by_contra! h
  let d := 18
  choose j hj using fun i : ℕ => odd_site s hp cap one (m+i*d)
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
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra odd_requires_exit)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged charge_bound)
theorem long_gap (h : Trail a n) (gap : Gap a n m g s)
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
  refine lt_of_lt_of_le (InnerParity.gap_bound s e hp cap one m g ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro w hw hw' ho
  rcases odd_requires_exit h gap hm hw hw' ho with ⟨i,hi,hx,ht⟩ | hf
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega,ht⟩,hx⟩
  · exact hf ▸ mem_insert_self _ _
export _root_.UFinishFour.RatioBridge (force_unit)
theorem gap_limit (h : Trail a n) (gap : Gap a n m g s)
    (cap : s ⊆ ({1,2,3,4,5,6,7,9} : Finset ℕ))
    (hm : 1 < m) (hs : s.Nonempty) :
    g < (s.card+3) * 18 := by
  by_contra! hlong
  apply (long_gap h gap cap hm _).not_ge hlong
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
    exact (long_gap h gap cap hm one).not_ge hlong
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
      exact (gap_limit h gap hs hm ne).not_ge (Nat.mul_le_mul_right _
        (by omega))
    have lt := ih (m := m+w) (by omega)
      (fun t ht => (below t (sub ht)).trans_le (Nat.le_add_right _ _))
      size (sub.trans hs)
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
export _root_.UEndFive.EndLow.RatioBridge (lift_row)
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
theorem window_error {w b : ℕ} (hw : 0 < w) (hb : 0 < b) :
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
  have j : density t.primeFactors * (4/5) ≤
      density (t*y).primeFactors ∧
      (t*y).primeFactors.card ≤ 5 :=
    joint pos ts hy ys five o
  have up := (abs_le.mp (window_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (window_error (Nat.mul_pos pos hy)
    (by omega : 0 < b))).1
  have one := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) d.2
  have two := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) j.2
  have low : 8/35 ≤ density t.primeFactors := d.1
  apply lift_row h (by omega) (fun x hx => (below x hx).trans hb) ht hy lt
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_right count 1)) _).trans_lt
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  linarith [j.1]
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
export _root_.TinyComplete.Tri.RatioBridge (cycle_lift)
end RatioBridge
namespace RatioBridge
open Finset InnerSieve
variable {a : ℕ → ℕ} {n v u b t : ℕ}
def mini (u : ℕ) : Finset ℕ := if u = 6 then {7,9,11} else {9,11}
def Mini (u : ℕ) := u = 4 ∨ u = 6 ∨ u = 8
def penalty (t : ℕ) : ℚ := 2^t.primeFactors.card-1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
def kz416 : PLift (∀ z : Fin 630, 0 < z.val →
    1060*density z.val.primeFactors + penalty z.val + 60 <
    2*(1060*density (z.val*3).primeFactors - penalty (z.val*3))) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem nine_test : ∀ z : Fin 630, 0 < z.val →
    1060*density z.val.primeFactors + penalty z.val + 60 <
    2*(1060*density (z.val*3).primeFactors - penalty (z.val*3)) := kz416.down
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
  have up := (abs_le.mp (window_error pos (by omega : 0 < b))).2
  have lo := (abs_le.mp (window_error (by omega : 0 < t*3)
    (by omega : 0 < b))).1
  apply lift_row h (by omega) (fun x hx => (below x hx).trans hb)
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
    rcases either with rfl|rfl <;> rcases us with rfl|rfl|rfl <;>
      first | omega | exact ⟨6,by decide,by decide +kernel⟩ |
        exact ⟨4,by decide,by decide +kernel⟩
  obtain ⟨q,_,span,gain⟩ := test
  apply miss
  apply nested (by omega : b ≤ b+1060)
  exact cycle_lift (q := q) h (fun t ht => (cap t ht).trans (by omega))
    hx (by omega) lt (by omega) (by omega)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.BandsTen.RatioBridge (step_cost cnt clean_band)
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
theorem selected_rows {r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (Active a n k).card ≤ b)
    (below : ∀ t ∈ Active a n k, t < k)
    (one : q+(b+1) ≤ cnt (u*1) k m)
    (ts : Finset ℕ) (sel : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m)
    (many : ∀ t ∈ ts, r+(b+1) ≤ cnt (u*t) k m) :
    ts.card*r + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ b+1 := by
    have gap : Gap a n k 0 (Active a n k) := by
      refine ⟨below,fun i hi le => mem_active.mpr ⟨i,hi,rfl,le⟩,?_⟩
      exact fun _ ht => mem_active.mp ht
    have sub : c ⊆ charged a n k (Active a n k) := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge (vk.trans lt)
    exact card_image_le.trans ((card_le_card sub).trans
      ((charge_bound h gap).trans (Nat.add_le_add_right size _)))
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
    omega) sel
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
theorem refined_count (ht : 0 < t) (hk : 0 < k) (km : k ≤ m)
    {l r : ℕ} (size : t.primeFactors.card ≤ l)
    (low : (r:ℚ)/100 ≤ density t.primeFactors) :
    r*(m-k) ≤ 100*(cnt t k m+(2^l-1)) := by
  have prime : ∀ p ∈ t.primeFactors, p.Prime :=
    fun _ hp => (Nat.mem_primeFactors.mp hp).1
  have le := (abs_le.mp (discrepancy prime
    (show k-1 ≤ m-1 by omega))).1
  rw [coprime_set ht,show Ioc (k-1) (m-1) = Ico k m by
    ext; simp; omega] at le
  have up := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) size
  have denom := mul_le_mul_of_nonneg_left low
    (show 0 ≤ (m:ℚ)-k from sub_nonneg.mpr (by exact_mod_cast km))
  rw [Nat.cast_sub hk,Nat.cast_sub (by omega : 1 ≤ m)] at le
  unfold cnt
  rw [← Nat.cast_le (α := ℚ),Nat.cast_mul,Nat.cast_sub km,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sub (Nat.one_le_pow l 2 (by decide))]
  push_cast at *
  linarith
theorem mini_rows (h : Trail a n) (us : Mini u)
    (sz : (Active a n (v+5*v/8)).card ≤ 67)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    ¬ mini u ⊆ Active a n (v+4*v/5) := by
  intro sub
  have hu : 0 < u := by unfold Mini at us; omega
  have sm : u < 42 := by unfold Mini at us; omega
  let k := v+5*v/8
  let m := v+4*v/5
  let q := if u = 6 then 33 else 50
  let r := if u = 6 then 28 else 33
  have km : k ≤ m := by unfold k m; omega
  have pk : 0 < k := by unfold k; omega
  have len : 2187 ≤ m-k := by unfold k m; omega
  have one : q*(m-k)/100-71+(67+1) ≤ cnt (u*1) k m := by
    rw [mul_one]
    have z := refined_count (r := q) (l := 2) hu pk km
      (by rcases us with rfl|rfl|rfl <;> decide +kernel)
      (by unfold q; rcases us with rfl|rfl|rfl <;> decide +kernel)
    unfold q at *
    split_ifs at * <;> omega
  have test (t : ℕ) (ht : t ∈ mini u) :
      u < t ∧ (u*t).primeFactors.card ≤ 3 ∧
      (r:ℚ)/100 ≤ density (u*t).primeFactors := by
    revert t
    unfold r
    rcases us with rfl|rfl|rfl <;> decide +kernel
  have many (t : ℕ) (ht : t ∈ mini u) :
      r*(m-k)/100-75+(67+1) ≤ cnt (u*t) k m := by
    obtain ⟨lt,sz,den⟩ := test t ht
    have z := refined_count (r := r) (Nat.mul_pos hu (hu.trans lt))
      pk km sz den
    unfold r at *
    split_ifs at * <;> omega
  have pay := selected_rows h hu (by omega) (by unfold k; omega) km cp fr
    sz (fun t ht => (bound t (nested (by unfold k; omega) ht)).trans
      (by unfold k; omega)) one (mini u)
    (fun t ht => ⟨(test t ht).1,sub ht⟩) many
  have card : (mini u).card = if u = 6 then 3 else 2 := by
    rcases us with rfl|rfl|rfl <;> decide
  rw [card] at pay
  unfold r q at *
  split_ifs at * <;> omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d : ℕ}
theorem mini_end (bl : Blocked a n d v u) (us : Mini u)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (sz : (Active a n (v+5*v/8)).card ≤ 67) : False := by
  obtain ⟨h,hd,hv,hu,_,cp,an,fr,_⟩ := bl
  let b := v+4*v/5
  have rev : ¬ Spent a n u v := by
    rintro ⟨j,hj,edge⟩
    exact fr ⟨j,hj,reversed edge⟩
  have miss : u ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have size : (Active a n b).card ≤ 14 := by
    have sub : Active a n b ⊆
        range u ∪ (Active a n b).filter (u < ·) := by
      intro t ht
      rcases lt_or_ge t u with l|r
      · exact mem_union_left _ (mem_range.mpr l)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,
        lt_of_le_of_ne r (fun e => miss (e.symm ▸ ht))⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [card_range] at this
    unfold Mini at us
    unfold b at *
    omega
  have rows := mini_rows h us sz lo hi cp.symm rev bound
  have cap := mini_cap h us (by unfold b; omega : 630 < b)
    (fun x hx => bound x (nested (by unfold b; omega) hx)) size miss rows
  have lower := Nat.mul_le_mul_right v hd
  have pos : 1 ≤ n := by
    by_contra! z
    rw [show n = 0 by omega,h.start] at an
    unfold Mini at us
    omega
  have roof := tri_height h (by unfold b; omega : 1 < b+1420)
    (fun x hx => (bound x (nested (by unfold b; omega) hx)).trans
      (by unfold b; omega)) 8 ((card_le_card cap).trans (by decide)) cap
    (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,an] at roof
  have := Nat.mul_le_mul_right v hd
  unfold b at roof
  omega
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
export _root_.FlipUnited.RoofPart.InnerParity (periodic_sum)
theorem odd_site (s : Finset ℕ) (_hp : ∀ t ∈ s, 0 < t)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,15} : Finset ℕ))
    (one : 1 ∈ s) (m : ℕ) :
    ∃ i < 62, Odd ((s.filter fun t =>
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
  let r := fun t : ℕ => if t = 5 then 10 else
    if t ∈ ({7,10,11,13,15} : Finset ℕ) then t else 6
  let p : Finset ℕ := {6,7,10,11,13,15}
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
    have five : Nat.Coprime (n+10) 5 ↔ Nat.Coprime n 5 := by
      rw [show n+10 = n+5+5 by omega]
      simp [Nat.coprime_iff_gcd_eq_one]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst t <;>
      simp only [r,f,show (8:ℕ) = 2*(2*2) by decide,
        show (4:ℕ) = 2*2 by decide,
        show (12:ℕ) = 2*(2*3) by decide,
        show (9:ℕ) = 3*3 by decide,Nat.coprime_mul_iff_right,and_self] <;>
      norm_num [two,three,five]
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
    have mem : r t ∈ p := by unfold r; split_ifs <;> simp_all [p]
    simp [mem]
  have z : ∀ i < ∑ d ∈ p, d, ∑ d ∈ p, g d (m+i) = 0 := by
    intro i hi
    have sz : ∑ d ∈ p, d = 62 := by decide +kernel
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
theorem gap_bound (s e : Finset ℕ) (hp : ∀ t ∈ s, 0 < t)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,15} : Finset ℕ))
    (one : 1 ∈ s) (m L : ℕ)
    (he : ∀ n, m ≤ n → n < m+L →
      Odd ((s.filter fun t => Nat.Coprime n t).card) → n ∈ e) :
    L < (e.card+1) * 62 := by
  classical
  by_contra! h
  let d := 62
  choose j hj using fun i : ℕ => odd_site s hp cap one (m+i*d)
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
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap Extra odd_requires_exit)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged charge_bound)
theorem long_gap (h : Trail a n) (gap : Gap a n m g s)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,15} : Finset ℕ))
    (hm : 1 < m) (one : 1 ∈ s) :
    g < (s.card+3) * 62 := by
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
  refine lt_of_lt_of_le (InnerParity.gap_bound s e hp cap one m g ?_)
    (Nat.mul_le_mul_right _ (by omega))
  intro w hw hw' ho
  rcases odd_requires_exit h gap hm hw hw' ho with ⟨i,hi,hx,ht⟩ | hf
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr hi,by omega,ht⟩,hx⟩
  · exact hf ▸ mem_insert_self _ _
export _root_.UFinishFour.RatioBridge (force_unit)
theorem gap_limit (h : Trail a n) (gap : Gap a n m g s)
    (cap : s ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,15} : Finset ℕ))
    (hm : 1 < m) (hs : s.Nonempty) :
    g < (s.card+3) * 62 := by
  by_contra! hlong
  apply (long_gap h gap cap hm _).not_ge hlong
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
    (Nat.mul_le_mul_left _ (show t ≤ 62 from by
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
    exact (long_gap h gap cap hm one).not_ge hlong
  have hh := card_le_card_of_injOn f hmapping mono.injective.injOn
  rw [card_range] at hh
  omega
theorem tri_height (h : Trail a n) (hm : 1 < m)
    (below : ∀ t ∈ Active a n m, t < m)
    (size : ℕ) (hc : (Active a n m).card ≤ size)
    (hs : Active a n m ⊆ ({1,2,3,4,5,6,7,8,9,10,11,12,13,15} : Finset ℕ)) :
    ∀ i < n, 2*a (i+1) < 2*m + size*(size+7)*62 := by
  intro i hi
  induction size generalizing m with
  | zero =>
    by_contra! bad
    have act : a i ∈ Active a n m :=
      mem_active.mpr ⟨i,hi,rfl,by simp at bad; omega⟩
    have := card_pos.mpr ⟨a i,act⟩
    omega
  | succ k ih =>
    let w := (k+1+3)*62
    have eq : (k+1)*(k+1+7)*62 = 2*w+k*(k+7)*62 := by unfold w; ring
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
      exact (gap_limit h gap hs hm ne).not_ge (Nat.mul_le_mul_right _
        (by omega))
    have lt := ih (m := m+w) (by omega)
      (fun t ht => (below t (sub ht)).trans_le (Nat.le_add_right _ _))
      size (sub.trans hs)
    omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u L : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (blocked_cost)
export _root_.TinyComplete.Tri.RatioBridge (base finalSet lastOdd lengthAt mark)
theorem even_end (bl : Blocked a n 2 v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (us : u ∈ finalSet)
    (cap : ∀ t ∈ Active a n (mark u v),
      (Nat.Coprime 2 t → t < lastOdd u) ∧
      (¬ Nat.Coprime 2 t → u ≤ 14 → t < u)) : False := by
  obtain ⟨h,_,hv,_,_,cp,an,_,_⟩ := id bl
  simp [finalSet] at us
  have room : mark u v ≤ 2*v := by
    unfold mark base lengthAt; split_ifs <;> omega
  have bad (y : ℕ) (oy : Nat.Coprime 2 y) (l : lastOdd u ≤ y)
      (r : y < 2*u) : ¬ v.Coprime y := by
    intro cy
    have pay := blocked_cost (s := {y}) (L := y) bl (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨by unfold lastOdd at l; split_ifs at l <;> omega,
        le_rfl,r,Nat.coprime_mul_iff_left.mpr ⟨oy,cy⟩⟩)
    rw [card_singleton] at pay
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < (comesFrom a n (2*v) y).card by omega)
    obtain ⟨act,ge⟩ := mem_filter.mp (incoming_active le_rfl hx)
    have odd := (cap x (nested room act)).1
    obtain ⟨i,hit,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e,_⟩ := mem_filter.mp hit
    have c := h.cop i (mem_range.mp hi)
    rw [e] at c
    exact (odd (Nat.coprime_mul_iff_left.mp c.symm).1).not_ge (l.trans ge)
  have prime (p : ℕ) (pr : p.Prime) (l : lastOdd u ≤ p)
      (r : p < 2*u) : p ∣ v := by
    by_contra no
    have big : 2 < p := by unfold lastOdd at l; split_ifs at l <;> omega
    exact bad p (pr.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) big)).symm l r
      (pr.coprime_iff_not_dvd.mpr no).symm
  have prod (s : Finset ℕ) (ps : ∀ p ∈ s, p.Prime)
      (ds : ∀ p ∈ s, p ∣ v) : (∏ p ∈ s, p) ≤ v :=
    Nat.le_of_dvd hv (prod_primes_dvd v (fun p hp => (ps p hp).prime) ds)
  have cases : u = 12 ∧ 52003 ≤ v ∨ u = 14 ∧ 111435 ≤ v := by
    rcases us with rfl|rfl|rfl|rfl|rfl
    · left
      have three : v.Coprime 3 := cp.of_dvd_right (by decide)
      have seven : 7 ∣ v := by
        by_contra no
        have c := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr no).symm
        exact bad 21 (by decide) (by decide) (by decide)
          (show v.Coprime (3*7) from Nat.coprime_mul_iff_right.mpr ⟨three,c⟩)
      refine ⟨rfl,le_trans ?_ (prod {7,17,19,23} (by decide) ?_)⟩
      · decide
      intro p hp
      simp at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact seven
      all_goals exact prime _ (by decide) (by decide) (by decide)
    · right
      have seven : v.Coprime 7 := cp.of_dvd_right (by decide)
      have three : 3 ∣ v := by
        by_contra no
        have c := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr no).symm
        exact bad 21 (by decide) (by decide) (by decide)
          (show v.Coprime (3*7) from Nat.coprime_mul_iff_right.mpr ⟨c,seven⟩)
      have five : 5 ∣ v := by
        by_contra no
        have c := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr no).symm
        exact bad 25 (by decide) (by decide) (by decide)
          (show v.Coprime (5*5) from Nat.coprime_mul_iff_right.mpr ⟨c,c⟩)
      refine ⟨rfl,le_trans ?_ (prod {3,5,17,19,23} (by decide) ?_)⟩
      · decide
      intro p hp
      simp at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · exact three
      · exact five
      all_goals exact prime _ (by decide) (by decide) (by decide)
    · exfalso
      apply (show ¬ (∏ p ∈ ({19,23,29,31} : Finset ℕ), p) ≤ 250000 by decide)
      apply le_trans _ hi
      apply prod _ (by decide)
      intro p hp
      simp at hp
      rcases hp with rfl|rfl|rfl|rfl <;>
        exact prime _ (by decide) (by decide) (by decide)
    · exact False.elim (bad 27 (by decide) (by decide) (by decide)
        (show v.Coprime (3*(3*3)) from by
          have c : v.Coprime 3 := cp.of_dvd_right (by decide)
          exact Nat.coprime_mul_iff_right.mpr
            ⟨c,Nat.coprime_mul_iff_right.mpr ⟨c,c⟩⟩))
    exact False.elim (bad 25 (by decide) (by decide) (by decide)
      (show v.Coprime (5*5) from by
        have c : v.Coprime 5 := cp.of_dvd_right (by decide)
        exact Nat.coprime_mul_iff_right.mpr ⟨c,c⟩))
  let s : Finset ℕ := {1,2,3,4,5,6,7,8,9,10,11,12,13,15}
  let m := mark u v
  have big : 17 < m := by
    unfold m mark base lengthAt
    split_ifs <;> omega
  have sub : Active a n m ⊆ s ∧ (u = 12 → 12 ∉ Active a n m) := by
    have every (t : ℕ) (ht : t ∈ Active a n m) :
        t ∈ s ∧ (u = 12 → t ≠ 12) := by
      have pos : 0 < t := by
        obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
        exact h.pos i
      obtain ⟨o,e⟩ := cap t ht
      unfold lastOdd at o
      rw [if_pos (by omega : u ≤ 14)] at o
      simp [s]
      rw [Nat.coprime_comm,Nat.coprime_two_right,Nat.odd_iff] at o e
      omega
    exact ⟨fun t ht => (every t ht).1,fun eq ht => (every 12 ht).2 eq rfl⟩
  have pos : 1 ≤ n := by
    by_contra! z
    rw [show n = 0 by omega,h.start] at an
    omega
  have below : ∀ t ∈ Active a n m, t < m := by
    intro t ht
    have := sub.1 ht
    simp [s] at this
    omega
  have roof := tri_height h (by omega : 1 < m) below
  rcases cases with ⟨rfl,low⟩|⟨rfl,low⟩
  · have sz : (Active a n m).card ≤ 13 := by
      have le : Active a n m ⊆ s.erase 12 :=
        fun t ht => mem_erase.mpr ⟨fun e => sub.2 rfl (e ▸ ht),sub.1 ht⟩
      exact (card_le_card le).trans (by decide)
    have lim := roof 13 sz sub.1 (n-1) (by omega)
    rw [Nat.sub_add_cancel pos,an] at lim
    simp [m,mark,base,lengthAt] at lim
    omega
  have lim := roof 14 ((card_le_card sub.1).trans (by decide))
    sub.1 (n-1) (by omega)
  rw [Nat.sub_add_cancel pos,an] at lim
  simp [m,mark,base,lengthAt] at lim
  omega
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
export _root_.BandsTen.RatioBridge (step_cost)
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
export _root_.CompositeUnited.Forward.InnerSieve (sharp_count)
end InnerSieve
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
export _root_.UFinishFour.RatioBridge (Gap)
open InnerBalance
export _root_.UFinishFour.RatioBridge (charged)
export _root_.BandsTen.RatioBridge (charge_bound)
variable {b u v k : ℕ}
export _root_.BandsTen.RatioBridge (local_rows)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
theorem narrow_count {lo hi : ℕ} (hp : 0 < t) (ht : t ≤ 500000)
    (hl : 0 < lo) (hs : lo ≤ hi) :
    1918*(hi-lo) ≤ 10000*(cnt t lo hi+63) := by
  have p := InnerSieve.sharp_count hp ht (by omega : lo-1 ≤ hi-1)
  have eq : Ioc (lo-1) (hi-1) = Ico lo hi := by ext; simp; omega
  rw [eq,show hi-1-(lo-1) = hi-lo by omega] at p
  exact p
theorem intermediate (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    (∀ t ∈ Active a n (v+v/4), t < 630) →
    (Active a n (v+5*v/8)).card ≤ 67 := by
  let k := v+v/4
  let l := v+5*v/8
  let m := v+4*v/5
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  intro bound
  have size : (Active a n k).card ≤ 630 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 630 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 630) :
      16*v/1000+(630+1) ≤ cnt (u*t) k l ∧
      23*v/1000+(67+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 500000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ 67 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 25 := by
      by_contra! many
      have := Nat.mul_le_mul_right (16*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  exact next
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
theorem selected_rows {r q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (Active a n k).card ≤ b)
    (below : ∀ t ∈ Active a n k, t < k)
    (one : q+(b+1) ≤ cnt (u*1) k m)
    (ts : Finset ℕ) (sel : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m)
    (many : ∀ t ∈ ts, r+(b+1) ≤ cnt (u*t) k m) :
    ts.card*r + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ b+1 := by
    have gap : Gap a n k 0 (Active a n k) := by
      refine ⟨below,fun i hi le => mem_active.mpr ⟨i,hi,rfl,le⟩,?_⟩
      exact fun _ ht => mem_active.mp ht
    have sub : c ⊆ charged a n k (Active a n k) := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge (vk.trans lt)
    exact card_image_le.trans ((card_le_card sub).trans
      ((charge_bound h gap).trans (Nat.add_le_add_right size _)))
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
    omega) sel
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
set_option maxRecDepth 4096 in
def kz417 : PLift (∀ z : Fin 42, 0 < z.val →
    (if z.val = 30 then (4:ℚ)/15 else 1/3) ≤ density z.val.primeFactors ∧
    z.val.primeFactors.card ≤ 3) := PLift.up <| by decide +kernel
set_option maxRecDepth 4096 in
theorem base_density : ∀ z : Fin 42, 0 < z.val →
    (if z.val = 30 then (4:ℚ)/15 else 1/3) ≤ density z.val.primeFactors ∧
    z.val.primeFactors.card ≤ 3 := kz417.down
set_option maxRecDepth 4096 in
def kz418 : PLift (∀ z : Fin 100, 11 ≤ z.val → z.val.Prime →
    9/10 ≤ density z.val.primeFactors ∧
    z.val.primeFactors.card ≤ 1) := PLift.up <| by decide +kernel
set_option maxRecDepth 4096 in
theorem prime_density : ∀ z : Fin 100, 11 ≤ z.val → z.val.Prime →
    9/10 ≤ density z.val.primeFactors ∧
    z.val.primeFactors.card ≤ 1 := kz418.down
export _root_.TinyComplete.MiniPart.RatioBridge (refined_count)
theorem density_pair (hu : 0 < u) (ht : 0 < t) :
    density u.primeFactors*density t.primeFactors ≤
      density (u*t).primeFactors := by
  rw [Nat.primeFactors_mul hu.ne' ht.ne']
  have prime {m p : ℕ} (hp : p ∈ m.primeFactors) :=
    (Nat.mem_primeFactors.mp hp).1
  have hi := (density_range (s := u.primeFactors ∩ t.primeFactors)
    (fun _ h => prime (mem_inter.mp h).1)).2
  have nn := (density_range (s := u.primeFactors ∪ t.primeFactors) (by
    intro p hp
    rcases mem_union.mp hp with h|h <;> exact prime h)).1
  refine le_trans ?_ (mul_le_of_le_one_right nn hi)
  unfold density
  rw [prod_union_inter]
theorem refined_prime_rows (h : Trail a n) (hu : 0 < u) (us : u < 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (ts : Finset ℕ)
    (sel : ∀ t ∈ ts, u < t ∧ t ∈ Active a n (v+4*v/5))
    (p : ∀ t ∈ ts, 11 ≤ t ∧ t < 100 ∧ t.Prime) :
    ts.card ≤ if u = 30 then 3 else 2 := by
  let k := v+5*v/8
  let m := v+4*v/5
  let q := if u = 30 then 26 else 33
  let r := if u = 30 then 24 else 30
  have km : k ≤ m := by unfold k m; omega
  have pk : 0 < k := by unfold k; omega
  have len : 2187 ≤ m-k := by unfold k m; omega
  have sz := intermediate h hu us.le lo hi cp fr bound
  have den := base_density ⟨u,us⟩ hu
  change (if u = 30 then (4:ℚ)/15 else 1/3) ≤ density u.primeFactors ∧
    u.primeFactors.card ≤ 3 at den
  have one : q*(m-k)/100-75+(67+1) ≤ cnt (u*1) k m := by
    rw [mul_one]
    have z := refined_count (r := q) hu pk km den.2 (by
      apply le_trans _ den.1
      unfold q
      split <;> norm_num)
    unfold q at *
    split_ifs at * <;> omega
  have many (t : ℕ) (ht : t ∈ ts) :
      r*(m-k)/100-83+(67+1) ≤ cnt (u*t) k m := by
    obtain ⟨l,g,pr⟩ := p t ht
    have de := prime_density ⟨t,g⟩ l pr
    change 9/10 ≤ density t.primeFactors ∧ t.primeFactors.card ≤ 1 at de
    have size : (u*t).primeFactors.card ≤ 4 := by
      rw [Nat.primeFactors_mul hu.ne' pr.ne_zero]
      exact (card_union_le _ _).trans (Nat.add_le_add den.2 de.2)
    have z := refined_count (r := r) (Nat.mul_pos hu pr.pos) pk km size (by
      apply le_trans _ (density_pair hu pr.pos)
      apply le_trans _ (mul_le_mul den.1 de.1 (by norm_num)
        (density_range (fun p hp => (Nat.mem_primeFactors.mp hp).1)).1)
      unfold r
      split <;> norm_num)
    unfold r at *
    split_ifs at * <;> omega
  have pay := selected_rows h hu (by omega) (by unfold k; omega) km cp fr
    sz (fun t ht => (bound t (nested (by unfold k; omega) ht)).trans
      (by unfold k; omega)) one ts sel many
  by_contra! bad
  have mul := Nat.mul_le_mul_right (r*(m-k)/100-83) bad
  unfold r q at *
  split_ifs at * <;> omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
theorem even_mid (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    (∀ t ∈ Active a n (v+v/4), t < 630) →
    (Active a n (v+5*v/8)).card ≤ u+25 := by
  let k := v+v/4
  let l := v+5*v/8
  let m := v+4*v/5
  have kl : k ≤ l := by unfold k l; omega
  have lm : l ≤ m := by unfold l m; omega
  intro bound
  have size : (Active a n k).card ≤ 630 := by
    simpa using card_le_card
      (show Active a n k ⊆ range 630 from fun t ht =>
        mem_range.mpr (bound t ht))
  have est (t : ℕ) (hp : 0 < t) (ts : t < 630) :
      16*v/1000+(630+1) ≤ cnt (u*t) k l ∧
      23*v/1000+(67+1) ≤ cnt (u*t) l m := by
    have prod := Nat.mul_pos hu hp
    have low : u*t ≤ 500000 :=
      (Nat.mul_le_mul small ts.le).trans (by decide)
    have a1 := narrow_count prod low (by unfold k; omega) kl
    have a2 := narrow_count prod low (by unfold l; omega) lm
    unfold k l m at *
    omega
  have pos {j t : ℕ} (ht : t ∈ Active a n j) : 0 < t := by
    obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
    exact h.pos i
  have lim := local_rows h hu (by omega) (by unfold k; omega) kl cp fr size
    (fun t ht => (bound t ht).trans_le (by unfold k; omega))
    (est 1 (by decide) (by decide)).1
    (fun t ht _ => (est t (pos ht) (bound t (nested kl ht))).1)
  have next : (Active a n l).card ≤ u+25 := by
    have cut : ((Active a n l).filter (u < ·)).card ≤ 25 := by
      by_contra! many
      have := Nat.mul_le_mul_right (16*v/1000) many
      unfold k l at *
      omega
    have cover : Active a n l ⊆
        Icc 1 u ∪ (Active a n l).filter (u < ·) := by
      intro t ht
      rcases le_or_gt t u with le|gt
      · exact mem_union_left _ (mem_Icc.mpr ⟨pos ht,le⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [Nat.card_Icc] at this
    omega
  exact next
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
theorem even_select {r : ℕ → ℕ} {q : ℕ} (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (Active a n k).card ≤ b)
    (below : ∀ t ∈ Active a n k, t < k)
    (one : q+(b+1) ≤ cnt (u*1) k m)
    (ts : Finset ℕ) (sel : ∀ t ∈ ts, u < t ∧ t ∈ Active a n m)
    (many : ∀ t ∈ ts, r t+(b+1) ≤ cnt (u*t) k m) :
    (∑ t ∈ ts, r t) + q ≤ b+(m-k)+1 := by
  let c := (range n).filter fun i => k ≤ a i ∧ a (i+1) = u
  let bad := c.image a
  have cost : bad.card ≤ b+1 := by
    have gap : Gap a n k 0 (Active a n k) := by
      refine ⟨below,fun i hi le => mem_active.mpr ⟨i,hi,rfl,le⟩,?_⟩
      exact fun _ ht => mem_active.mp ht
    have sub : c ⊆ charged a n k (Active a n k) := by
      intro i hi
      obtain ⟨hi,l,e⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,l,?_⟩
      rw [e]
      intro hit
      obtain ⟨j,hj,eq,lt⟩ := mem_active.mp hit
      exact (ceiling_fresh h hj eq (hu.trans uv) cp fr).not_ge (vk.trans lt)
    exact card_image_le.trans ((card_le_card sub).trans
      ((charge_bound h gap).trans (Nat.add_le_add_right size _)))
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
    omega) sel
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
export _root_.TinyComplete.Tri.RatioBridge (endpoints picks base)
def len (u : ℕ) := if u = 10 then 1437 else if u = 14 then 3125 else 2187
noncomputable def rate (u : ℕ) : ℚ :=
  ∑ t ∈ insert 1 (picks u), density (u*t).primeFactors
def fees (u : ℕ) : ℚ :=
  (u+26:ℚ) + ∑ t ∈ insert 1 (picks u),
    ((2:ℚ)^(u*t).primeFactors.card - 1 + (u+26:ℚ))
set_option maxRecDepth 8192 in
def kz419 : PLift (∀ u ∈ endpoints,
    1 ≤ rate u ∧ fees u < len u * (rate u - 1) ∧
    ∀ t ∈ picks u, u < t) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
theorem price : ∀ u ∈ endpoints,
    1 ≤ rate u ∧ fees u < len u * (rate u - 1) ∧
    ∀ t ∈ picks u, u < t := kz419.down
theorem fee_bound (h : Trail a n) (hu : 0 < u)
    (uv : u < v) (vk : v ≤ k) (km : k ≤ m)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (size : (Active a n k).card ≤ u+25)
    (below : ∀ t ∈ Active a n k, t < k)
    (one : u+25+1 ≤ cnt (u*1) k m)
    (sel : ∀ t ∈ picks u, u < t ∧ t ∈ Active a n m) :
    ((m-k:ℕ):ℚ) * (rate u - 1) ≤ fees u := by
  let r := fun t => cnt (u*t) k m - (u+25+1)
  have pay : (∑ t ∈ insert 1 (picks u), r t) ≤ u+25+(m-k)+1 := by
    rw [sum_insert (by
      intro ht
      have := (sel _ ht).1
      omega),add_comm]
    have raw : (∑ t ∈ picks u, r t) + r 1 ≤ u+25+(m-k)+1 := by
      let ts := (picks u).filter fun t => u+25+1 ≤ cnt (u*t) k m
      have eq : ∑ t ∈ picks u, r t = ∑ t ∈ ts, r t := by
        symm
        apply sum_subset (filter_subset _ _)
        intro t ht no
        simp [ht] at no
        exact Nat.sub_eq_zero_of_le (by omega)
      rw [eq]
      exact even_select h hu uv vk km cp fr size below
        (by unfold r; omega) ts (fun t ht => sel t (mem_filter.mp ht).1)
        (fun t ht => by have := (mem_filter.mp ht).2; unfold r; omega)
    exact raw
  let z := ((m-k:ℕ):ℚ)
  have each (t : ℕ) (ht : t ∈ insert 1 (picks u)) :
      z*density (u*t).primeFactors ≤
      (r t:ℚ) + ((2:ℚ)^(u*t).primeFactors.card - 1 + (u+26:ℚ)) := by
    have pos : 0 < u*t := by
      apply Nat.mul_pos hu
      rcases mem_insert.mp ht with e|p
      · omega
      exact hu.trans (sel t p).1
    have pk := hu.trans (uv.trans_le vk)
    have le := (abs_le.mp (discrepancy (s := (u*t).primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      (show k-1 ≤ m-1 by omega))).1
    rw [coprime_set pos,show Ioc (k-1) (m-1) = Ico k m by
      ext; simp; omega] at le
    have count : (cnt (u*t) k m:ℚ) ≤ (r t:ℚ) + u+26 := by
      exact_mod_cast (show cnt (u*t) k m ≤ r t + u+26 by unfold r; omega)
    unfold cnt at count
    unfold z
    rw [Nat.cast_sub pk,Nat.cast_sub (by omega : 1 ≤ m)] at le
    rw [Nat.cast_sub km]
    push_cast at *
    linarith
  have all := sum_le_sum each
  rw [← mul_sum,sum_add_distrib,← Nat.cast_sum] at all
  have cost := Nat.cast_le (α := ℚ) |>.mpr pay
  unfold fees rate
  unfold z at all
  push_cast at *
  linarith
theorem even_rows (h : Trail a n) (us : u ∈ endpoints)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    ¬ picks u ⊆ Active a n (base u v) := by
  intro sub
  obtain ⟨high,bill,above⟩ := price u us
  simp [endpoints] at us
  have hu : 0 < u := by omega
  let k := v+5*v/8
  have km : k ≤ base u v := by unfold k base; split_ifs <;> omega
  have span : len u ≤ base u v - k := by
    unfold k base len; split_ifs <;> omega
  have min : 1437 ≤ len u := by unfold len; split_ifs <;> omega
  have sz := even_mid h hu (by omega) lo hi cp fr bound
  have one : u+25+1 ≤ cnt (u*1) k (base u v) := by
    rw [mul_one]
    have := narrow_count hu (by omega) (by unfold k; omega) km
    omega
  have pay := fee_bound h hu (by omega) (by unfold k; omega) km cp fr sz
    (fun t ht => (bound t (nested (by unfold k; omega) ht)).trans
      (by unfold k; omega)) one (fun t ht => ⟨above t ht,sub ht⟩)
  exact bill.not_ge ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr span) (sub_nonneg.mpr high)).trans pay)
theorem ten_size (h : Trail a n)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : Nat.Coprime 10 v) (fr : ¬ Spent a n 10 v)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    (Active a n (v+74*v/100)).card ≤ 16 := by
  let k := v+5*v/8
  let m := v+74*v/100
  have km : k ≤ m := by unfold k m; omega
  have span : 1437 ≤ m-k := by unfold k m; omega
  have sz := even_mid h (by decide) (by decide) lo hi cp fr bound
  let r := 19*(m-k)/100-99
  have lower (t : ℕ) (ht : 0 < t) (sm : t < 630) :
      r+(10+25+1) ≤ cnt (10*t) k m := by
    have := narrow_count (show 0 < 10*t by omega)
      (by omega) (by unfold k; omega) km
    unfold r
    omega
  have pay := local_rows h (by decide) (by omega) (by unfold k; omega)
    km cp fr sz (fun t ht => (bound t (nested (by unfold k; omega) ht)).trans
      (by unfold k; omega)) (lower 1 (by decide) (by decide))
    (fun t ht gt => lower t (by omega)
      (bound t (nested (by unfold m; omega) ht)))
  have few : ((Active a n m).filter (10 < ·)).card ≤ 7 := by
    by_contra! many
    have := Nat.mul_le_mul_right r many
    unfold r at *
    omega
  have sub : Active a n m ⊆ Icc 1 9 ∪ (Active a n m).filter (10 < ·) := by
    intro t ht
    by_cases gt : 10 < t
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,gt⟩)
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp ht
    have pos := h.pos i
    apply mem_union_left
    apply mem_Icc.mpr
    have ne : t ≠ 10 := by
      rintro rfl
      have := ceiling_fresh h hi e (by omega) cp fr
      unfold m at ge
      omega
    omega
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at this
  change (Active a n m).card ≤ 16
  omega
end RatioBridge
end RowPart
namespace RatioBridge
open Finset
export _root_.TinyComplete.Tri.RatioBridge (RefinedRows endpoints picks base finalSet lastOdd mark)
export _root_.TinyComplete.MiniPart.RatioBridge (Mini)
structure Band (a : ℕ → ℕ) (n v : ℕ) : Prop where
  unrestricted {u : ℕ}
    (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+v/4), t < 630
  six_upper {u : ℕ}
    (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6
  intermediate {u : ℕ}
    (h : Trail a n) (hu : 0 < u) (small : u ≤ 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    (∀ t ∈ Active a n (v+v/4), t < 630) →
    (Active a n (v+5*v/8)).card ≤ 67
  refined_prime_rows {u : ℕ}
    (h : Trail a n) (hu : 0 < u) (us : u < 42)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (ts : Finset ℕ)
    (sel : ∀ t ∈ ts, u < t ∧ t ∈ Active a n (v+4*v/5))
    (p : ∀ t ∈ ts, 11 ≤ t ∧ t < 100 ∧ t.Prime) :
    ts.card ≤ if u = 30 then 3 else 2
  middle_reverse {u d : ℕ}
    (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 36 ≤ u) (small : u ≤ 42)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) : False
  refined_reverse {u d : ℕ}
    (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 22 ≤ u) (small : u < 36)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : RefinedRows a n u v) : False
  five_reverse {u d : ℕ}
    (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (five : 5 ≤ u) (small : u ≤ 42) (pr : u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) : False
  mini_end {u d : ℕ}
    (bl : Blocked a n d v u) (us : Mini u)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (sz : (Active a n (v+5*v/8)).card ≤ 67) : False
  trio {u d : ℕ}
    (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 9 ≤ u) (small : u < 22) (np : ¬ u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : RefinedRows a n u v) :
    d = 2 ∧ ¬ (u = 9 ∨ u = 15 ∨ u = 21)
  even_rows {u : ℕ}
    (h : Trail a n) (us : u ∈ endpoints)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    ¬ picks u ⊆ Active a n (base u v)
  ten_size
    (h : Trail a n)
    (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (cp : Nat.Coprime 10 v) (fr : ¬ Spent a n 10 v)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630) :
    (Active a n (v+74*v/100)).card ≤ 16
  ten_end
    (bl : Blocked a n 2 v 10) (lo : 12500 ≤ v)
    (size : (Active a n (v+74*v/100)).card ≤ 16)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : ¬ ({11,13} : Finset ℕ) ⊆ Active a n (v+74*v/100)) :
    False
  even_cap {u d : ℕ}
    (bl : Blocked a n d v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (low : 9 ≤ u) (small : u < 22) (np : ¬ u.Prime)
    (few : ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (bound : ∀ t ∈ Active a n (v+v/4), t < 630)
    (rows : RefinedRows a n u v)
    (us : u ∈ finalSet)
    (cost : ¬ picks u ⊆ Active a n (base u v)) :
    ∀ t ∈ Active a n (mark u v),
      (Nat.Coprime 2 t → t < lastOdd u) ∧
      (¬ Nat.Coprime 2 t → u ≤ 14 → t < u)
  even_end {u : ℕ}
    (bl : Blocked a n 2 v u) (lo : 12500 ≤ v)
    (hi : v ≤ 250000) (us : u ∈ finalSet)
    (cap : ∀ t ∈ Active a n (mark u v),
      (Nat.Coprime 2 t → t < lastOdd u) ∧
      (¬ Nat.Coprime 2 t → u ≤ 14 → t < u)) : False
theorem band42 {a : ℕ → ℕ} {n u v d : ℕ} (p : Band a n v)
    (bl : Blocked a n d v u) (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (low : 4 ≤ u) (small : u ≤ 42) : False := by
  obtain ⟨h,_,_,hu,_,cp,_,fr,_⟩ := id bl
  have rev : ¬ Spent a n u v := by
    rintro ⟨j,hj,edge⟩
    exact fr ⟨j,hj,reversed edge⟩
  have bound := p.unrestricted h hu small lo hi cp.symm rev
  have few := p.six_upper h hu small lo hi cp.symm rev
  by_cases big : 36 ≤ u
  · exact p.middle_reverse bl lo hi big small few bound
  have rows : RefinedRows a n u v :=
    p.refined_prime_rows h hu (by omega) lo hi cp.symm rev bound
  by_cases mid : 22 ≤ u
  · exact p.refined_reverse bl lo hi mid (by omega) few bound rows
  by_cases mini : Mini u
  · exact p.mini_end bl mini lo hi few bound
      (p.intermediate h hu small lo hi cp.symm rev bound)
  unfold Mini at mini
  by_cases pr : u.Prime
  · exact p.five_reverse bl lo hi (by omega) small pr few bound
  have tiny : 9 ≤ u := by
    by_contra! lt
    interval_cases u <;> first | omega | exact pr (by decide)
  obtain ⟨rfl,ex⟩ := p.trio bl lo hi tiny (by omega) pr few bound rows
  have ne (t : ℕ) (hp : t.Prime) : u ≠ t := by rintro rfl; contradiction
  have us : u ∈ endpoints := by
    have := ne 11 (by decide)
    have := ne 13 (by decide)
    have := ne 17 (by decide)
    have := ne 19 (by decide)
    simp [endpoints]
    omega
  have cost := p.even_rows h us lo hi cp.symm rev bound
  by_cases e : u = 10
  · subst u
    exact p.ten_end bl lo (p.ten_size h lo hi cp.symm rev bound) bound cost
  have last : u ∈ finalSet := by simp [endpoints,finalSet] at *; omega
  exact p.even_end bl lo hi last
    (p.even_cap bl lo hi tiny (by omega) pr few bound rows last cost)
theorem allBand (a : ℕ → ℕ) (n v : ℕ) : Band a n v :=
  ⟨unrestricted,six_upper,RowPart.RatioBridge.intermediate,
   RowPart.RatioBridge.refined_prime_rows,middle_reverse,
   Tri.RatioBridge.refined_reverse,five_reverse,MiniPart.RatioBridge.mini_end,
   Tri.RatioBridge.trio,RowPart.RatioBridge.even_rows,
   RowPart.RatioBridge.ten_size,Ten.RatioBridge.ten_end,
   Tri.RatioBridge.even_cap,EndPart.RatioBridge.even_end⟩
theorem tiny_four {a : ℕ → ℕ} {n d u v : ℕ}
    (l : 4 ≤ u) (h : u ≤ 42) (lo : 12500 ≤ v) (hi : v ≤ 250000)
    (bl : Blocked a n d u v ∨ Blocked a n d v u) : False :=
  bl.elim (fun f => forward_fast f h lo hi)
    (fun r => band42 (allBand a n v) r lo hi l h)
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
export _root_.UTopNine.RatioBridge (ceiling_fresh receiver_cost touches other)
variable {k t L : ℕ}
export _root_.UTopNine.RatioBridge (comesFrom returns_bound incoming_active active_cost)
export _root_.UArriveSix.RatioBridge (exits_small spent_high)
export _root_.BandsTen.RatioBridge (cnt clean_band)
theorem base_rows {r d : ℕ} (h : Trail a n) (hu : 0 < u)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (bv : b ≤ v) (uv : u < v)
    (low : ∀ t ∈ Active a n b, v < t → r+u ≤ cnt (v*t) u b)
    (high : ∀ t ∈ Active a n k, b ≤ t → d ≤ cnt t (v+1) k)
    (area : 2*(v+1) < d*r) :
    ∀ t ∈ Active a n k, t < b := by
  classical
  let bad := (Ico u b).filter fun y => Spent a n y v
  have rev : ¬ Spent a n v u := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  have size : bad.card ≤ u := spent_high h hu cp.symm rev (by
    intro y hy
    obtain ⟨mem,e⟩ := mem_filter.mp hy
    exact ⟨(mem_Ico.mp mem).1,e⟩)
  let xs := ((Ico u b).filter v.Coprime) \ bad
  let ts := (Active a n b).filter (v < ·)
  have pay := receiver_cost (m := v+1) (k := b) h (hu.trans uv) xs ts (by
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    obtain ⟨hx,c⟩ := mem_filter.mp hx
    obtain ⟨l,g⟩ := mem_Ico.mp hx
    exact ⟨hu.trans_le l,by omega,c.symm,fun e =>
      no (mem_filter.mpr ⟨hx,e⟩)⟩) (by
    intro x hx
    exact ⟨by omega,(mem_Ico.mp (mem_filter.mp
      (mem_sdiff.mp hx).1).1).2,Or.inr rfl⟩)
    (fun _ ht => (mem_filter.mp ht).symm)
  have each (t : ℕ) (ht : t ∈ ts) :
      r ≤ (xs.filter t.Coprime).card :=
    clean_band bad size (low t (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  have bill := sum_le_sum each
  rw [sum_const,smul_eq_mul] at bill
  simp only [card_filter] at bill pay
  rw [sum_comm] at pay
  have limit := bill.trans pay
  intro t ht
  by_contra! ge
  have used := active_cost (s := (Ico (v+1) k).filter t.Coprime)
    (L := v+1) h ht (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,g⟩ := mem_Ico.mp hy
      exact ⟨by omega,l,g,c⟩)
  have cover : (Active a n t).filter (v+1 ≤ ·) ⊆ ts := by
    intro y hy
    obtain ⟨mem,gt⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨nested ge mem,gt⟩
  have le := (high t ht ge).trans
    (used.trans (Nat.mul_le_mul_left _ (card_le_card cover)))
  have prod := Nat.mul_le_mul_right r le
  rw [mul_assoc] at prod
  exact area.not_ge (prod.trans (Nat.mul_le_mul_left _ limit))
end RatioBridge
namespace InnerBatch
export _root_.FlipUnited.RoofPart.InnerBatch (chunks)
open Finset
export _root_.FlipUnited.RoofPart.InnerBatch (chunks_eq sound)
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
export _root_.UFinishFour.RatioBridge (charged charge_bound)
export _root_.TinyComplete.Tri.RatioBridge (gap_limit)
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
export _root_.UTopNine.Top64.RatioBridge (ReachBound)
theorem reach_bound (h : Trail a n) : ReachBound a n := by
  intro m s hm hsm below
  have sub : Active a n m ⊆ range s :=
    fun t ht => mem_range.mpr (below t ht)
  have size : (Active a n m).card ≤ s := by
    simpa using card_le_card sub
  have mass : ∑ t ∈ Active a n m, t ≤ s*s := by
    calc
      _ ≤ ∑ _t ∈ Active a n m, s := sum_le_sum (fun t ht => (below t ht).le)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right s size
  intro i hi
  cases i with
  | zero => rw [h.start]; omega
  | succ j =>
    exact height h hm (fun t ht => (below t ht).trans hsm)
      s (s*s) size mass j hi
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
export _root_.TinyComplete.RowPart.RatioBridge (narrow_count)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
def kz402 :
    PLift (55 ≤ InnerBatch.chunks (Nat.factorial 18) 18 1 281) := PLift.up <| by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem reserve : 55 ≤ ((Ico 19 300).filter Nat.Prime).card := by
  have count : 55 ≤ InnerBatch.chunks (Nat.factorial 18) 18 1 281 := kz402.down
  rw [InnerBatch.chunks_eq] at count
  apply count.trans
  apply card_le_card
  intro p hp
  obtain ⟨hp,cp⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
    InnerBatch.sound (by omega) (by omega) cp⟩
theorem base300 (h : Trail a n) (hu : 0 < u) (small : u ≤ 2)
    (lo : 5400 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v)
    (roof : ∀ i < n, a i < 2^38)
    (safe : ∀ t ∈ Active a n (v+v/3), t < v+v/3) :
    ∀ t ∈ Active a n (v+v/3), t < 300 := by
  apply base_rows (r := 40) (d := 51*v/1000) h hu cp fr (by omega)
    (by omega)
  · intro t ht _
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    let ps := (Ico 19 300).filter Nat.Prime
    have loss := prime_loss (s := ps) (l := 13) (by decide : 1 < 19)
      (Nat.mul_pos (by omega : 0 < v) (h.pos i))
      ((Nat.mul_le_mul hi (show a i ≤ 2^38 by
        have := roof i ei; omega)).trans_lt (by decide)) (by
        intro p hp
        obtain ⟨mem,pr⟩ := mem_filter.mp hp
        exact ⟨(mem_Ico.mp mem).1,pr⟩)
    have sub : ps.filter (v*a i).Coprime ⊆
        (Ico u 300).filter (v*a i).Coprime := by
      apply filter_subset_filter
      exact (filter_subset _ _).trans (Ico_subset_Ico (by omega) le_rfl)
    have le := card_le_card sub
    have := card_filter_add_card_filter_not (s := ps) (v*a i).Coprime
    have cnt0 : 55 ≤ ps.card := reserve
    unfold cnt
    omega
  · intro t ht _
    have := safe t ht
    obtain ⟨i,ei,rfl,_⟩ := mem_active.mp ht
    have := narrow_count (h.pos i) (by omega) (by omega : 0 < v+1)
      (by omega : v+1 ≤ v+v/3)
    omega
  omega
variable {k : ℕ}
def kz403 :
    PLift (5 ≤ InnerBatch.chunks (Nat.factorial 30) 299 5 34) := PLift.up <| by
  decide +kernel
theorem no_double (h : Trail a n) (hk : 800 < k)
    (all : ∀ t ∈ Active a n k, t < 300) (top : a n < 2^38)
    (big : k ≤ a n) : a (n+1) < k ∨
    ¬ Trail a (n+1) := by
  by_contra! bad
  obtain ⟨ge,h1⟩ := bad
  let ps := (Ico 300 800).filter Nat.Prime
  have size : 5 ≤ ps.card := by
    have count : 5 ≤ InnerBatch.chunks (Nat.factorial 30) 299 5 34 := kz403.down
    rw [InnerBatch.chunks_eq] at count
    apply count.trans
    apply card_le_card
    intro p hp
    obtain ⟨hp,cp⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_Ioc.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,
      InnerBatch.sound (by omega) (by omega) cp⟩
  have loss := prime_loss (s := ps) (l := 4) (by decide : 1 < 300)
    (h.pos n) (top.trans_le (by decide)) (by
      intro p hp
      obtain ⟨mem,pr⟩ := mem_filter.mp hp
      exact ⟨(mem_Ico.mp mem).1,pr⟩)
  have num := card_filter_add_card_filter_not (s := ps) (a n).Coprime
  have bill := returns_bound (s := ps.filter (a n).Coprime)
    (L := 300) h le_rfl rfl (by
      intro y hy
      obtain ⟨hy,c⟩ := mem_filter.mp hy
      obtain ⟨l,r⟩ := mem_Ico.mp (mem_filter.mp hy).1
      exact ⟨l,h1.least n (by omega) y (by omega) (by omega) c⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (comesFrom a n (a n) 300).card
    by omega)
  obtain ⟨act,le⟩ := mem_filter.mp (incoming_active le_rfl hx)
  exact le.not_gt (all x (nested big act))
theorem unrestricted (h : Trail a n) (hu : 0 < u) (small : u ≤ 2)
    (lo : 5400 ≤ v) (hi : v ≤ 250000)
    (cp : u.Coprime v) (fr : ¬ Spent a n u v) :
    ∀ t ∈ Active a n (v+v/3), t < 300 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨i,hi,_⟩ := mem_active.mp ht
    omega
  | succ j ih =>
    let k := v+v/3
    have tr : Trail a j := ⟨h.start,h.pos,
      fun i lt => h.cop i (by omega),
      fun i lt => h.fresh i (by omega),
      fun i lt => h.least i (by omega)⟩
    have low := ih tr (fun ⟨i,lt,e⟩ => fr ⟨i,by omega,e⟩)
    have top (i : ℕ) (lt : i < j+1) : a i < 2^38 := by
      have := reach_bound tr k 300 (by unfold k; omega) (by unfold k; omega)
        low i (by omega)
      unfold k at *
      omega
    apply base300 h hu small lo hi cp fr top
    intro t ht
    obtain ⟨i,lt,rfl,ge⟩ := mem_active.mp ht
    rcases (show i ≤ j by omega).eq_or_lt with rfl|lt
    · by_contra! big
      exact ge.not_gt ((no_double tr (by unfold k; omega : 800 < k)
        low (top _ (by omega)) big).resolve_right (not_not.mpr h))
    have := low _ (mem_active.mpr ⟨i,lt,rfl,ge⟩)
    omega
variable {d : ℕ}
theorem two_reverse (bl : Blocked a n d v 2) :
    ∃ i < n, a i = 1 ∧ a (i+1) = d*v := by
  obtain ⟨h,hd,hv,_,ne,cp,an,fr,spent⟩ := bl
  have big : v < d*v := by nlinarith
  have dv : 1 < d*v := by omega
  have leave (i : ℕ) (hi : i < n) (e : a i = v) : a (i+1) = 1 := by
    have p := h.pos (i+1)
    by_contra b
    apply fr
    rcases eq_or_lt_of_le (show 2 ≤ a (i+1) by omega) with eq|lt
    · exact ⟨i,hi,Or.inl ⟨e,eq.symm⟩⟩
    obtain ⟨j,hj,he⟩ := h.least i hi 2 (by decide) lt (by rwa [e])
    rw [e] at he
    exact ⟨j,hj.trans hi,he⟩
  have atMost (i j : ℕ) (hi : i < n) (hj : j < n)
      (e : a i = v) (f : a j = v) : i = j := by
    have step (k l : ℕ) (hk : k < n) (hl : l < n)
        (ek : a k = v) (el : a l = v) (lt : k < l) : False := by
      apply h.fresh l hl
      exact ⟨k,lt,Or.inl
        ⟨ek.trans el.symm,(leave k hk ek).trans (leave l hl el).symm⟩⟩
    exact le_antisymm (le_of_not_gt (step j i hj hi f e))
      (le_of_not_gt (step i j hi hj e f))
  by_contra! no
  have source (i : ℕ) (hi : i < n) (e : a (i+1) = d*v) :
      ∃ j < i, a j = a i ∧ a (j+1) = v := by
    have prime := h.cop i hi
    rw [e] at prime
    have pv := (Nat.coprime_mul_iff_right.mp prime).2
    obtain ⟨j,hj,he⟩ := h.least i hi v hv (by omega) pv
    rcases he with he|⟨r,s⟩
    · exact ⟨j,hj,he⟩
    have := leave j (hj.trans hi) r
    exact (no i hi (by omega) e).elim
  obtain ⟨i,hi,he⟩ := spent 1 (by decide) (by omega) (by simp)
  rw [an] at he
  rcases he with ⟨ei,_⟩|⟨r,s⟩
  · have pos : 0 < i := by
      by_contra! z
      rw [show i = 0 by omega,h.start] at ei
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show n ≠ 0 by omega)
    obtain ⟨p,hp,ep,fp⟩ := source k (by omega) ei
    obtain ⟨q,hq,eq,fq⟩ := source l (by omega) an
    have pq := atMost (p+1) (q+1) (by omega) (by omega) fp fq
    have same : p = q := by omega
    subst q
    exact h.fresh l (by omega)
      ⟨k,by omega,Or.inl ⟨ep.symm.trans eq,ei.trans an.symm⟩⟩
  exact no i hi r s
theorem two_composite (bl : Blocked a n d v 2)
    (lo : 5400 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨ix,ixn,one,out⟩ := two_reverse bl
  obtain ⟨h,hd,hv,_,_,cp,last,fr,_⟩ := bl
  have rev : ¬ Spent a n 2 v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  let k := v+v/3
  let m := k+1950
  have vk : v ≤ k := by unfold k; omega
  have km : k ≤ m := by unfold m; omega
  have big := Nat.mul_le_mul_right v hd
  have room : m+1200 ≤ d*v := by unfold m k; omega
  let S := fun j => Active a n j
  let err := fun j => (charged a n j (S j)).image a
  have bound := unrestricted h (by decide) le_rfl lo hi cp.symm rev
  have charge (j : ℕ) (lt : k ≤ j) : (err j).card ≤ (S j).card+1 := by
    have gap : Gap a n j 0 (S j) :=
      ⟨fun t ht => (bound t (nested lt ht)).trans_le (by omega),
        fun i hi ge => mem_active.mpr ⟨i,hi,rfl,ge⟩,
        fun _ ht => mem_active.mp ht⟩
    exact card_image_le.trans (charge_bound h gap)
  have size : (S k).card ≤ 300 := by
    simpa using card_le_card
      (show S k ⊆ range 300 from fun t ht => mem_range.mpr (bound t ht))
  have miss : 2 ∉ S k := by
    intro hit
    obtain ⟨i,hi,e,g⟩ := mem_active.mp hit
    exact (ceiling_fresh h hi e hv cp.symm rev).not_ge (vk.trans g)
  have unit : 1 ∈ S m := mem_active.mpr ⟨ix,ixn,one,by omega⟩
  have high {t} (ht : t ∈ S m) (ne : t ≠ 1) : 2 < t := by
    have nz : 0 < t := by
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact h.pos i
    have : t ≠ 2 := by rintro rfl; exact miss (nested km ht)
    omega
  have adj {w t : ℕ} (kw : k ≤ w) (wm : w < m)
      (ht : t ∈ S m) (c : t.Coprime w) :
      t ∈ (touches a n w).image (other a w) := by
    obtain ⟨i,hi,rfl,g⟩ := mem_active.mp ht
    obtain ⟨j,hj,e⟩ := h.least i hi w (by omega) (by omega) c
    have ne : a i ≠ w := by
      have := bound _ (mem_active.mpr ⟨i,hi,rfl,km.trans g⟩)
      omega
    refine mem_image.mpr ⟨j,mem_filter.mpr
      ⟨mem_range.mpr (hj.trans hi),?_⟩,?_⟩
    · unfold Same at e; omega
    rcases e with ⟨e,f⟩|⟨e,f⟩ <;> simp [other,e,f,ne]
  have uniq (x y : ℕ) (hx : x ∈ S m) (hy : y ∈ S m)
      (lx : 2 < x) (ly : 2 < y) : x = y := by
    by_contra ne
    have xs := bound x (nested km hx)
    have ys := bound y (nested km hy)
    have prod : 2*x*y ≤ 500000 :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 xs.le) ys.le).trans (by decide)
    have many := narrow_count (by positivity : 0 < 2*x*y) prod (by omega) km
    have cap := charge k le_rfl
    have ex : ¬ (Ico k m).filter (2*x*y).Coprime ⊆ err k := by
      intro sub
      have := card_le_card sub
      unfold cnt m at *
      omega
    obtain ⟨w,hw,no⟩ := not_subset.mp ex
    obtain ⟨hw,c⟩ := mem_filter.mp hw
    obtain ⟨kw,wm⟩ := mem_Ico.mp hw
    obtain ⟨c,cy⟩ := Nat.coprime_mul_iff_left.mp c
    obtain ⟨c2,cx⟩ := Nat.coprime_mul_iff_left.mp c
    have fresh : ¬ Spent a n w 2 := by
      rintro ⟨i,hi,⟨e,f⟩|⟨e,f⟩⟩
      · exact no (mem_image.mpr ⟨i,mem_filter.mpr
          ⟨mem_range.mpr hi,by omega,by rwa [f]⟩,e⟩)
      exact miss (mem_active.mpr ⟨i,hi,e,by omega⟩)
    have few := exits_small h (by decide) c2.symm fresh
    have total := degree_count a n w (by
      intro i hi e
      have := ceiling_fresh h hi e (by decide) c2.symm fresh
      omega)
    have sub : ({1,x,y} : Finset ℕ) ⊆
        (touches a n w).image (other a w) := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨adj kw wm unit (by simp),adj kw wm hx cx,adj kw wm hy cy⟩
    have le := (card_le_card sub).trans card_image_le
    rw [card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp [ne]),card_singleton] at le
    rw [if_neg (by omega : a n ≠ w)] at total
    omega
  obtain ⟨t,lt,ts,cover⟩ : ∃ t, 2 < t ∧ t < 300 ∧ S m ⊆ {1,t} := by
    by_cases hit : ∃ x ∈ S m, x ≠ 1
    · obtain ⟨x,hx,ne⟩ := hit
      refine ⟨x,high hx ne,bound _ (nested km hx),?_⟩
      intro y hy
      by_cases eq : y = 1
      · simp [eq]
      simp [uniq y x hy hx (high hy eq) (high hx ne)]
    push Not at hit
    exact ⟨3,by decide,by decide,fun y hy => by simp [hit y hy]⟩
  have few := (charge m km).trans (Nat.add_le_add_right (card_le_card cover) 1)
  rw [card_insert_of_notMem (by simp; omega),card_singleton] at few
  let f := fun i => (m/t+1+i)*t
  have inj : Function.Injective f := by
    intro i j e
    unfold f at e
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < t) e
    omega
  have pay : (range 4).image f ⊆ err m := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    have lower : m ≤ f i := by
      have := Nat.mod_add_div m t
      have := Nat.mod_lt m (by omega : 0 < t)
      unfold f
      rw [Nat.add_mul,Nat.add_mul,one_mul,Nat.mul_comm (m/t)]
      omega
    have upper : f i < d*v := by
      have := Nat.div_mul_le_self m t
      have le := Nat.mul_le_mul_right t (show i ≤ 3 from
        Nat.le_of_lt_succ (mem_range.mp hi))
      unfold f
      rw [Nat.add_mul,Nat.add_mul,one_mul]
      omega
    have bad : ¬ t.Coprime (f i) := by
      intro c
      have := Nat.eq_one_of_dvd_coprimes c (dvd_refl t)
        (show t ∣ f i from dvd_mul_left _ _)
      omega
    have used := h.least ix ixn (f i) (by omega) (by omega) (by simp [one])
    rw [one] at used
    have enter (j : ℕ) (hj : j < n) (e : a (j+1) = f i) : a j = 1 := by
      have mem := cover (mem_active.mpr ⟨j,hj,rfl,by omega⟩)
      simp at mem
      exact mem.resolve_right (fun eq => bad (by simpa [eq,e] using h.cop j hj))
    obtain ⟨j,hj,⟨e,g⟩|⟨e,g⟩⟩ := used
    · refine mem_image.mpr ⟨j+1,mem_filter.mpr
        ⟨mem_range.mpr (by omega),by omega,?_⟩,g⟩
      intro hit
      have mem := cover hit
      simp at mem
      rcases mem with eq|eq
      · exact h.fresh _ (by omega : j+1 < n)
          ⟨j,by omega,Or.inr ⟨e.trans eq.symm,rfl⟩⟩
      exact bad (by simpa [g,eq] using (h.cop (j+1) (by omega)).symm)
    have pos : 0 < j := by
      by_contra! z
      rw [show j = 0 by omega,h.start] at e
      omega
    have eq := enter (j-1) (by omega) (by rwa [Nat.sub_add_cancel pos])
    exact (h.fresh j (by omega) ⟨j-1,by omega,Or.inr
      ⟨eq.trans g.symm,by rw [Nat.sub_add_cancel pos]⟩⟩).elim
  have := (card_le_card pay).trans few
  rw [card_image_of_injective _ inj,card_range] at this
  omega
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
export _root_.TinyComplete.Tri.RatioBridge (tri_height)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
export _root_.UEndFive.Drop.RatioBridge (lift_row)
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
export _root_.ULastSevenFields.Forward.RatioPeriod (prime_step)
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
export _root_.TinyComplete.Tri.RatioBridge (cycles)
theorem cycle_lift (h : Trail a n)
    (below : ∀ x ∈ Active a n b, x < b)
    (ht : t ∈ Active a n c) (hy : 0 < y) (lt : y < t)
    (span : b+q*(t*y) ≤ c)
    (gain : q*y*t.totient + 4*((Active a n b).card+1) <
      2*(q*(t*y).totient)) : y ∈ Active a n b := by
  apply lift_row h (Nat.le_add_right b (q*(t*y)))
    below (nested span ht) hy lt
  rw [cycles]
  have e : q*(t*y) = q*y*t := by ring
  rw [e,cycles]
  exact gain
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RoofPart.InnerSieve (density density_range)
theorem density_min (hs : ∀ q ∈ s, q.Prime) :
    1 ≤ (s.card+1 : ℚ)*density s := by
  induction s using Finset.strongInductionOn
  · rename_i s ih
    rcases s.eq_empty_or_nonempty with e | ne
    · simp [e,density]
    let p := s.max' ne
    have hp : p ∈ s := max'_mem _ _
    have size : s.card ≤ p-1 := by
      have sub : s ⊆ Ioc 1 p := fun q hq => mem_Ioc.mpr
        ⟨(hs q hq).one_lt,le_max' _ _ hq⟩
      simpa using card_le_card sub
    have step := ih (s.erase p) (erase_ssubset hp)
      (fun q hq => hs q (mem_of_mem_erase hq))
    have count : ((s.erase p).card : ℚ)+1 = s.card := by
      exact_mod_cast card_erase_add_one hp
    rw [count] at step
    have den : density s = (1-1/(p : ℚ))*density (s.erase p) :=
      (mul_prod_erase _ _ hp).symm
    rw [den,← mul_assoc]
    have pos := (hs p hp).pos
    have le : (s.card : ℚ)+1 ≤ p := by exact_mod_cast (by omega :
      s.card+1 ≤ p)
    apply step.trans
    apply mul_le_mul_of_nonneg_right _
      (density_range (s := s.erase p)
        (fun q hq => hs q (mem_of_mem_erase hq))).1
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    have : (s.card+1 : ℚ)/p ≤ 1 :=
      (div_le_one (by positivity : (0 : ℚ) < p)).mpr le
    linarith
theorem den_phi (x : ℕ) : (x.totient : ℚ) = x*density x.primeFactors := by
  simpa [density,one_div] using (Nat.totient_eq_mul_prod_factors x :
    (x.totient : ℚ) = _)
end InnerSieve
namespace RatioBridge
open Finset RatioPeriod InnerSieve
variable {a : ℕ → ℕ} {n b c t y q v d : ℕ}
theorem cycle_density (pos : 0 < t) (low : t < 630) :
    40 < (820/t)*t.totient := by
  have primes : ∀ p ∈ t.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primeFactors.mp hp).1
  have card : t.primeFactors.card ≤ 9 := by
    have le : 2^t.primeFactors.card ≤ t := by
      rw [← prod_const]
      exact (prod_le_prod' (fun p hp => (primes p hp).two_le)).trans
        (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd t))
    by_contra! no
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 10 ≤ t.primeFactors.card by omega)
    omega
  have phi : t ≤ 10*t.totient := by
    have main := (density_min primes).trans
      (mul_le_mul_of_nonneg_right
        (show (t.primeFactors.card : ℚ)+1 ≤ 10 by exact_mod_cast (by
          omega : t.primeFactors.card+1 ≤ 10)) (density_range primes).1)
    have prod := mul_le_mul_of_nonneg_left main
      (by positivity : (0:ℚ) ≤ t)
    have le : (t : ℚ) ≤ 10*t.totient := by rw [den_phi]; linarith
    exact_mod_cast le
  have div := Nat.mod_add_div 820 t
  have rem := Nat.mod_lt 820 pos
  have one : 1 ≤ 820/t := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have := Nat.mul_le_mul_right t one
  have mul := Nat.mul_le_mul_left (820/t) phi
  nlinarith
theorem cycle_three (h : Trail a n)
    (few : (Active a n b).card ≤ 9)
    (small : ∀ t ∈ Active a n b, t < 630)
    (big : 630 ≤ b) (miss : 3 ∉ Active a n b) :
    ∀ i < n, a (i+1) < b+2490 := by
  have low (t : ℕ) (ht : t ∈ Active a n (b+2460)) : t ∈ Icc 1 2 := by
    have hb := nested (Nat.le_add_right b 2460) ht
    have sm := small t hb
    have pos : 0 < t := by
      obtain ⟨i,_,rfl,_⟩ := mem_active.mp ht
      exact h.pos i
    have ne : t ≠ 3 := fun eq => miss (eq ▸ hb)
    apply mem_Icc.mpr
    by_contra! bad
    have gt : 3 < t := by omega
    apply miss
    apply cycle_lift (q := 820/t) h
      (fun x hx => (small x hx).trans_le big) ht (by decide) gt
    · rw [← mul_assoc]
      have := Nat.div_mul_le_self 820 t
      omega
    have z := cycle_density pos sm
    change 40 < (820/t)*t.totient at z
    have more := Nat.mul_le_mul_left (820/t) (prime_step (z := t)
      Nat.prime_three)
    rw [mul_comm 3 t] at more
    nlinarith
  have sub : Active a n (b+2460) ⊆ Icc 1 2 := fun t ht => low t ht
  have mass : ∑ t ∈ Active a n (b+2460), t ≤ 3 :=
    (sum_le_sum_of_subset_of_nonneg (f := id) sub (by intros; omega)).trans
      (show ∑ t ∈ Icc 1 2, id t ≤ 3 by decide)
  have size : (Active a n (b+2460)).card ≤ 2 :=
    (card_le_card sub).trans (by decide)
  intro i hi
  have := tri_height h (by omega : 1 < b+2460)
    (fun t ht => (small t (nested (by omega) ht)).trans_le (by omega))
    2 3 size mass i hi
  omega
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v d : ℕ}
theorem cycle_mid (bl : Blocked a n d v 3)
    (six_upper : ∀ {u : ℕ} (_h : Trail a n) (_hu : 0 < u) (_small : u ≤ 42)
    (_lo : 12500 ≤ v) (_hi : v ≤ 250000)
    (_cp : u.Coprime v) (_fr : ¬ Spent a n u v),
    ((Active a n (v+4*v/5)).filter (u < ·)).card ≤ 6)
    (unrestricted : ∀ {u : ℕ} (_h : Trail a n) (_hu : 0 < u) (_small : u ≤ 42)
    (_lo : 12500 ≤ v) (_hi : v ≤ 250000)
    (_cp : u.Coprime v) (_fr : ¬ Spent a n u v),
    ∀ t ∈ Active a n (v+v/4), t < 630)
    (lo : 12500 ≤ v) (hi : v ≤ 250000) : False := by
  obtain ⟨h,hd,hv,hu,_,cp,last,fr,_⟩ := bl
  have fresh : ¬ Spent a n 3 v := by
    rintro ⟨i,hi,e⟩
    exact fr ⟨i,hi,reversed e⟩
  let b := v+4*v/5
  have miss : 3 ∉ Active a n b := by
    intro hit
    obtain ⟨i,hi,e,ge⟩ := mem_active.mp hit
    exact (ceiling_fresh h hi e hv cp.symm fresh).not_ge
      ((Nat.le_add_right _ _).trans ge)
  have few := six_upper h hu (by decide) lo hi cp.symm fresh
  have bound := unrestricted h hu (by decide) lo hi cp.symm fresh
  have cover : Active a n b ⊆
      range 3 ∪ (Active a n b).filter (3 < ·) := by
    intro t ht
    rcases lt_or_ge t 3 with l|r
    · exact mem_union_left _ (mem_range.mpr l)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,
      lt_of_le_of_ne r (fun e => miss (e.symm ▸ ht))⟩)
  have size := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at size
  have cap := cycle_three h (by unfold b at *; omega :
    (Active a n b).card ≤ 9)
    (fun t ht => bound t (nested (by unfold b; omega) ht))
    (by unfold b; omega) miss
  have ge := Nat.mul_le_mul_right v hd
  have pos : 1 ≤ n := by
    by_contra! bad
    rw [show n = 0 by omega,h.start] at last
    omega
  have le := cap (n-1) (by omega)
  rw [Nat.sub_add_cancel pos] at le
  unfold b at le
  omega
end RatioBridge
end ThreePart
namespace RatioBridge
variable {a : ℕ → ℕ} {n v d : ℕ}
theorem seen_one (h : Trail a n) {i : ℕ} (hi : i < n) :
    Spent a n (a i) 1 := by
  rcases eq_or_lt_of_le (show 1 ≤ a (i+1) from h.pos _) with e|e
  · exact ⟨i,hi,Or.inl ⟨rfl,e.symm⟩⟩
  obtain ⟨j,hj,he⟩ := h.least i hi 1 (by decide) e (by simp)
  exact ⟨j,hj.trans hi,he⟩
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
export _root_.BandsTen.RatioBridge (Away)
theorem tiny_all : Away 1 42 12500 250000 := by
  intro a n d u v l h lo hi _ bl
  by_cases big : 4 ≤ u
  · exact tiny_four big h lo hi bl
  rcases bl with f|r
  · exact forward_fast f h lo hi
  have : u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases this with rfl|rfl|rfl
  · exact unit_reverse r
  · exact TwoPart.RatioBridge.two_composite r (by omega) hi
  exact ThreePart.RatioBridge.cycle_mid r six_upper unrestricted lo hi
end RatioBridge
end TinyComplete
namespace RatioBridge
theorem bandsLink : FiniteBands := by
  obtain ⟨deep,low,slope,surge,glide,force,selectLow,many,mesh,fork⟩ :=
    BandsTen.RatioBridge.bandsTen
  obtain ⟨spread,tier,tierHigh,plain,broad,rise⟩ :=
    BandsSix.RatioBridge.bandsSix
  exact ⟨NearUnified.RatioBridge.near_all,TinyComplete.RatioBridge.tiny_all,
    FlipUnited.RatioBridge.flip_all,surge,glide,deep,spread,tier,tierHigh,
    plain,force,selectLow,many,mesh,fork,low,broad,rise,slope,
    CompositeUnited.RatioBridge.composite_all⟩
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
export _root_.BandsTen.RatioBridge (forkTest)
export _root_.BandsTen.RatioBridge (fork_use)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
namespace Early
end Early
namespace Image
end Image
namespace Composite
end Composite
namespace Upper
end Upper
end RatioBridge
namespace RatioBridge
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
export _root_.BandsTen.RatioBridge (Paid receipts)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n v m k u t L : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (Active mem_active)
export _root_.UTopNine.RatioBridge (comesFrom NextBack back_exists back_unique incoming_active prime_loss)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v m d : ℕ}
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
export _root_.UFinishFour.RatioBridge (Gap Extra)
export _root_.UFinishFour.RatioBridge (degree_count)
open RatioBalance
export _root_.UFinishFour.RatioBridge (charged)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k d : ℕ} {s : Finset ℕ}
export _root_.BandsTen.RatioBridge (Rows)
export _root_.BandsTen.RatioBridge (Roof)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
export _root_.BandsTen.RatioBridge (cnt)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
export _root_.UFarFive.FarSquarePart.RatioBridge (Visit)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
variable {b c U V H e f : ℕ} {q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
export _root_.BandsTen.RatioBridge (grid_lower)
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (free allowed mem_allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (sieving coprime_set density density_range rounding discrepancy)
export _root_.FlipUnited.RatioSieve (scaled five)
export _root_.UNextThirteen.RatioSieve (six)
export _root_.BandsTen.RatioSieve (seven)
export _root_.UNextThirteen.RatioSieve (penalty)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge.Image
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge.Image
namespace RatioBridge.Composite
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge.Composite
namespace RatioBridge.Upper
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge.Upper
namespace RatioBridge
namespace Image
open Finset
end Image
namespace Composite
open Finset
end Composite
namespace Upper
open Finset
end Upper
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
export _root_.FlipUnited.RatioBridge (debt)
export _root_.UArriveSix.RatioBridge (exits)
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
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.FlipUnited.RatioSieve (error_zero)
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
export _root_.FlipUnited.RatioBridge (next_exits)
variable {s : Finset ℕ} {t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
variable {s : Finset ℕ} {t : ℕ}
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
export _root_.BandsTen.RatioBridge (clip_grid)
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
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.BandsTen.RatioBridge (stair total)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
export _root_.BandsTen.RatioBridge (clean_band)
export _root_.UEndFive.EndHigh.E23.RatioBridge (shared)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
export _root_.FlipUnited.BackPart.RatioBridge (dip)
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (first_high)
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
variable {p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v d : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
variable {a : ℕ → ℕ} {n b t y L E : ℕ}
variable {u v k d : ℕ}
variable {m p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b t y L E u v k d : ℕ}
export _root_.TinyComplete.RatioBridge (five_product)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioParity
open Finset
end RatioParity
namespace RatioBatch
export _root_.UFinishFour.RatioBatch (chunks)
open Finset
export _root_.UFinishFour.RatioBatch (chunks_eq)
variable {k v : ℕ}
end RatioBatch
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
export _root_.UEndFive.EndHigh.RatioBridge (active_gap)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u p v k d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
export _root_.TinyComplete.RatioBridge (small_density joint)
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
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v u b t : ℕ}
export _root_.TinyComplete.MiniPart.RatioBridge (mini)
export _root_.TinyComplete.MiniPart.RatioBridge (penalty nine_test)
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
variable {a : ℕ → ℕ} {n u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u p v k d : ℕ}
end RatioBridge
namespace RatioBridge
open OMA.S_oeis_a067992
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
export _root_.UTopNine.RatioBridge (highTimes)
open Finset
def rise (d z : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => rise d z i + (rise d z i + (d-1))/d
def edge (v : ℕ) := (109*v+99)/100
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
export _root_.BandsTen.RatioBridge (fork_use)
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
export _root_.FlipUnited.RatioBridge (flip)
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density density_range)
export _root_.FlipUnited.RatioSieve (sharp five error_zero)
end RatioSieve
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
end DoubleFee
namespace RatioBridge
open Finset
namespace Small
variable {a : ℕ → ℕ} {n u v b : ℕ}
end Small
end RatioBridge
namespace RatioBridge
open Finset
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
end RatioSieve
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
variable {a : ℕ → ℕ} {n u v : ℕ}
export _root_.FlipUnited.RatioBridge (next_exits)
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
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
export _root_.FlipUnited.RatioSieve (scaled)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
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
export _root_.BandsTen.RatioBridge (fork_use)
end RatioBridge
namespace RatioBridge
end RatioBridge
end ShortPool
open RatioBridge (rise)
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
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density density_range)
export _root_.FlipUnited.RatioSieve (sharp five error_zero)
end RatioSieve
namespace RatioBridge
open Finset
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
export _root_.BandsTen.RatioBridge (fork_use)
end RatioBridge
namespace RatioBridge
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
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density)
export _root_.UTopNine.RatioSieve (density_range)
export _root_.FlipUnited.RatioSieve (error_zero)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v b : ℕ}
export _root_.FlipUnited.RatioBridge (forward_cut)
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
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density density_range)
export _root_.FlipUnited.RatioSieve (sharp five error_zero)
end RatioSieve
namespace RatioBridge
open Finset
export _root_.BandsTen.RatioBridge (Pool)
variable {a : ℕ → ℕ} {n u v : ℕ}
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
end RatioBridge
namespace RatioBridge
open Finset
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
export _root_.BandsTen.RatioBridge (fork_use)
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
end RatioBridge
end OddBack
namespace OddIncome
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density)
export _root_.FlipUnited.RatioSieve (scaled)
export _root_.UNextThirteen.RatioSieve (penalty)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
export _root_.BandsTen.RatioBridge (cnt)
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
export _root_.BandsTen.RatioBridge (fork_use)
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
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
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
export _root_.BandsTen.RatioBridge (fork_use)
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
end RatioBridge
namespace RatioBridge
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
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
export _root_.UTopNine.RatioSieve (allowed)
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (coprime_set density)
export _root_.UTopNine.RatioSieve (density_range)
export _root_.FlipUnited.RatioSieve (error_zero)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
export _root_.RatioBridge (rise)
end RatioBridge
end PlusCut
namespace PlusRates
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density)
export _root_.FlipUnited.RatioSieve (five)
export _root_.UNextThirteen.RatioSieve (six)
export _root_.UNextThirteen.RatioSieve (penalty)
export _root_.FlipUnited.RatioSieve (four)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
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
export _root_.BandsTen.RatioBridge (fork_use)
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
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end PlusEnd
namespace TinyRates
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
export _root_.UTopNine.RatioSieve (density density_range)
export _root_.FlipUnited.RatioSieve (scaled)
export _root_.UNextThirteen.RatioSieve (six)
export _root_.UNextThirteen.RatioSieve (penalty)
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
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
export _root_.BandsTen.RatioBridge (fork_use)
variable {s : Finset ℕ} {t : ℕ}
export _root_.UTopNine.RatioBridge (prime_loss)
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
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end TinySlots
namespace RatioBridge
end RatioBridge
namespace RatioBridge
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
theorem bands_part (bands : FiniteBands) {a : ℕ → ℕ} {n d u v : ℕ} (hu : 0 < u) (uv : u < v)
    (lo : 12500 ≤ v) (hi : v < 131072) (bl : Blocked a n d u v ∨ Blocked a n d v u) : False := by
  have big : 4351 < u+v := by omega
  have vl : 7000 ≤ v := by omega
  have top : ¬ 131072 ≤ v := by omega
  have vh : v ≤ 250000 := by omega
  by_cases near : 1250 ≤ u
  · exact bands.near a n d u v near (by omega) vl vh uv bl
  by_cases localBand : v < 25000
  · have lv : 12500 ≤ v := by omega
    by_cases tiny : u ≤ 42
    · exact bands.tiny a n d u v hu tiny lv vh uv bl
    by_cases flip : u ≤ 399
    · exact bands.flip a n d u v (by omega) flip lv localBand.le uv bl
    by_cases surge : u ≤ 550
    · exact bands.surge a n d u v (by omega) surge lv localBand.le uv bl
    by_cases glide : u ≤ 600
    · exact bands.glide a n d u v (by omega) glide lv localBand.le uv bl
    exact bands.deep a n d u v (by omega) (by omega) lv localBand.le uv bl
  have low : 25000 ≤ v := by omega
  by_cases tiny : u ≤ 42
  · exact bands.tiny a n d u v hu tiny (by omega) vh uv bl
  by_cases small : u ≤ 150
  · exact bands.spread a n d u v (by omega) small low vh uv bl
  by_cases above : 65536 ≤ v
  · by_cases mid : u ≤ 500
    · exact bands.broad a n d u v (by omega) mid (by omega) vh uv bl
    by_cases rise : u ≤ 730
    · exact bands.rise a n d u v (by omega) rise above vh uv bl
    by_cases large : 100000 ≤ v
    · exact bands.composite a n d u v (by omega) (by omega) large vh uv bl
    exact bands.slope a n d u v (by omega) (by omega) above (by omega) uv bl
  have up : v ≤ 65536 := by omega
  by_cases hi : 731 ≤ u
  · exact bands.slopeLow a n d u v hi (by omega) low up uv bl
  by_cases fork : 550 ≤ u
  · exact bands.fork a n d u v fork (by omega) low up uv bl
  by_cases mesh : 400 ≤ u
  · exact bands.mesh a n d u v mesh (by omega) low up uv bl
  by_cases many : 301 ≤ u
  · exact bands.many a n d u v many (by omega) low up uv bl
  by_cases wide : 35000 ≤ v
  · by_cases cut : 291 ≤ u
    · exact bands.force a n d u v cut (by omega) wide up uv bl
    exact bands.plain a n d u v (by omega) (by omega) wide vh uv bl
  by_cases last : 231 ≤ u
  · exact bands.selectLow a n d u v last (by omega) low (by omega) uv bl
  by_cases mid : 201 ≤ u
  · exact bands.tierHigh a n d u v mid (by omega) low vh uv bl
  exact bands.tier a n d u v (by omega) (by omega) low vh uv bl
end RatioBridge

theorem OMA.solution : OMA.R_oeis_a067992_R6.H3 := by
  intro b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast lo hi
  have bl : RatioBridge.Blocked b n d x y := ⟨⟨t0, tp, tc, tf, tl⟩, hd, hx, hy, hne, hc, he, hfree, hleast⟩
  rw [le_max_iff] at lo
  rw [max_lt_iff] at hi
  rcases lt_or_gt_of_ne hne with h | h
  · exact RatioBridge.bands_part RatioBridge.bandsLink hx h (by omega) (by omega) (.inl bl)
  · exact RatioBridge.bands_part RatioBridge.bandsLink hy h (by omega) (by omega) (.inr bl)
