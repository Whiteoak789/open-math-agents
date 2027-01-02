import OMAReductions.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://oeis.org/A374068 (Spezia, statement formalized by @jarrettbranch)

namespace BandExchange
open Finset OMA.S_oeis_a374068
variable {n : ℕ}
noncomputable def offProd (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∏ i, ∏ j ∈ univ.erase i, toeplitz n σ j i
end BandExchange
namespace BandExchange.Interior
open Finset
variable {n : ℕ}
lemma earlier (σ : Equiv.Perm (Fin n)) (b : Fin n) (h : (σ b).val < b.val) :
    ∃ a : Fin n, a.val ≤ (σ b).val ∧ σ b < σ a := by
  by_contra no
  let f := fun i : Fin ((σ b).val+1) => (⟨i.val,by omega⟩ : Fin n)
  have fine (i : Fin ((σ b).val+1)) : (σ (f i)).val < (σ b).val := by
    have le : (f i).val ≤ (σ b).val := Nat.le_of_lt_succ i.isLt
    have hi : σ (f i) ≤ σ b := le_of_not_gt fun gt => no ⟨f i,le,gt⟩
    change σ (f i) < σ b
    exact lt_of_le_of_ne hi (σ.injective.ne (by omega : f i ≠ b))
  let g := fun i => (⟨(σ (f i)).val,fine i⟩ : Fin (σ b).val)
  have one : Function.Injective g := by
    intro i j e
    have he : σ (f i) = σ (f j) := Fin.ext (congrArg (fun x : Fin (σ b).val => x.val) e)
    exact Fin.ext (congrArg (fun x : Fin n => x.val) (σ.injective he))
  have impossible := Fintype.card_le_of_injective g one
  rw [Fintype.card_fin,Fintype.card_fin] at impossible
  omega

end BandExchange.Interior
namespace BandExchange.Interior.Adjacent
open Finset OMA.S_oeis_a374068
variable {n : ℕ}
noncomputable def der (n : ℕ) := (derangements (Fin (n+1))).toFinset

lemma der_mem (π : Equiv.Perm (Fin (n+1))) : π ∈ der n ↔ ∀ i, π i ≠ i := by
  rw [der,Set.mem_toFinset]
  rfl

lemma der_card (n : ℕ) : (der n).card = Nat.card (derangements (Fin (n+1))) := by
  rw [der,Set.toFinset_card,Nat.card_eq_fintype_card]

def fiber (i j : Fin (n+1)) (s : Finset (Equiv.Perm (Fin (n+1)))) :=
  s.filter (fun π => j = π i)

lemma same_count (i j k : Fin (n+1)) (ij : i ≠ j) (ik : i ≠ k) :
    (fiber i j (der n)).card = (fiber i k (der n)).card := by
  let t := Equiv.swap j k
  let swap := fun π : Equiv.Perm (Fin (n+1)) => t * π * t
  have twice : Function.Involutive swap := by
    intro π
    simp [swap,t,mul_assoc]
  have ti : t i = i := Equiv.swap_apply_of_ne_of_ne ij ik
  have transfer (π : Equiv.Perm (Fin (n+1))) (h : π ∈ der n) : swap π ∈ der n := by
    rw [der_mem]
    intro x e
    have ex : t (π (t x)) = t (t x) := by
      simpa only [swap,t,Equiv.Perm.mul_apply,Equiv.swap_apply_self] using e
    exact der_mem π |>.mp h (t x) (t.injective ex)
  apply card_bij (fun π _ => swap π)
  · intro π h
    obtain ⟨hm,e⟩ := mem_filter.mp h
    apply mem_filter.mpr
    refine ⟨transfer _ hm,?_⟩
    change k = t (π (t i))
    rw [ti,← e]
    exact (Equiv.swap_apply_left j k).symm
  · intro π _ τ _ eq
    exact twice.injective eq
  · intro π h
    obtain ⟨hm,e⟩ := mem_filter.mp h
    refine ⟨swap π,mem_filter.mpr ⟨transfer _ hm,?_⟩,twice π⟩
    change j = t (π (t i))
    rw [ti,← e]
    exact (Equiv.swap_apply_right j k).symm

lemma multiplicity (i j : Fin (n+1)) (ij : i ≠ j) :
    (fiber i j (der n)).card * n = (der n).card := by
  have count : (univ.erase i).card = n := by simp
  calc
    _ = ∑ _k ∈ univ.erase i, (fiber i j (der n)).card := by
      rw [sum_const,count,smul_eq_mul,mul_comm]
    _ = ∑ k ∈ univ.erase i, (fiber i k (der n)).card := by
      exact sum_congr rfl fun k hk => same_count i j k ij (mem_erase.mp hk).1.symm
    _ = ∑ k ∈ univ.erase i, ∑ π ∈ der n, if k = π i then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro k _
      simp [sum_boole,fiber]
    _ = _ := by
      rw [sum_comm]
      have one (π : Equiv.Perm (Fin (n+1))) (h : π ∈ der n) :
          (∑ k ∈ univ.erase i, if k = π i then (1:ℕ) else 0) = 1 := by
        simp [(der_mem π).mp h i]
      rw [sum_congr rfl one]
      simp

end BandExchange.Interior.Adjacent
/-!
Prime Toeplitz permanents as sums of counts with prescribed lower ranks.
Each label gets a different row and a different column. A label with
threshold t must be placed on a band carrying a prime of rank at least t.
The quantities "ways" and "cell" make no reference to primes.
-/
namespace ToeplitzLevels
open Finset OMA.S_oeis_a374068 BandExchange BandExchange.Interior
open BandExchange.Interior.Adjacent

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)
abbrev Rows (n : ℕ) := Equiv.Perm (Fin (n+1))
abbrev Labels (n : ℕ) := Fin (n+1) → Fin n
variable {n : ℕ}

def dist (i j : Fin (n+1)) := i.val-j.val + (j.val-i.val)

def rank (σ : Order n) (i j : Fin (n+1)) : ℕ :=
  if i = j then 0 else
    if e : dist i j - 1 < n then (σ ⟨dist i j - 1,e⟩).val+1 else 0

def cell (σ : Order n) (t : Fin n) (i j : Fin (n+1)) : ℕ :=
  if t.val < rank σ i j then 1 else 0

lemma rank_ne (σ : Order n) {i j : Fin (n+1)} (h : i ≠ j) :
    rank σ i j = (σ ⟨dist i j-1, by unfold dist; omega⟩).val+1 := by
  rw [rank,if_neg h,dif_pos (by unfold dist; omega)]

lemma rank_id (i j : Fin (n+1)) : rank (Equiv.refl _) i j = dist i j := by
  by_cases e : i = j
  · subst j
    simp [rank,dist]
  rw [rank_ne _ e]
  simp only [Equiv.refl_apply,dist]
  omega

lemma cell_symm (σ : Order n) (t : Fin n) (i j : Fin (n+1)) :
    cell σ t i j = cell σ t j i := by
  have d : dist i j = dist j i := Nat.add_comm _ _
  simp only [cell,rank,eq_comm (a:=i) (b:=j),d]; rfl

@[simp] lemma cell_self (σ : Order n) (t : Fin n) (i : Fin (n+1)) :
    cell σ t i i = 0 := by simp [cell,rank]

lemma zero_cell (σ : Order n) (t : Fin n) (e : t.val = 0)
    {i j : Fin (n+1)} (h : i ≠ j) : cell σ t i j = 1 := by
  simp [cell, rank_ne σ h,e]

/-- Written with y=π ∘ x, so π has no fixed points. -/
noncomputable def ways (σ : Order n) (f : Labels n) :=
  ∑ π ∈ der n, ∑ x : Rows n, ∏ i : Fin (n+1), cell σ (f i) (x i) (π (x i))

end ToeplitzLevels
namespace ToeplitzLevels
open Finset BandExchange.Interior.Adjacent
variable {n : ℕ}

def total (σ : Order n) (t : Fin n) :=
  ∑ i : Fin (n+1), ∑ j : Fin (n+1), cell σ t i j

def precount (σ : Order n) (t : Fin n) (i : Fin (n+1)) :=
  ∑ k : Fin n with k.val < i.val, if t ≤ σ k then 1 else 0

lemma lower_triangle (σ : Order n) (t : Fin n) (i : Fin (n+1)) :
    (∑ j : Fin (n+1) with j < i, cell σ t j i) = precount σ t i := by
  let S := (univ : Finset (Fin (n+1))).filter fun j => j < i
  have sm (j : Fin (n+1)) (h : j ∈ S) : j.val < i.val := (mem_filter.mp h).2
  let p := fun (j : Fin (n+1)) (h : j ∈ S) =>
    (⟨i.val-j.val-1, by have := sm j h; omega⟩ : Fin n)
  unfold precount
  apply sum_bij p
  · intro j h
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simp only [p]; have := sm j h; omega⟩
  · intro j hj k hk e
    have := sm j hj
    have := sm k hk
    have ep := congrArg Fin.val e
    simp only [p] at ep
    omega
  · intro k hk
    have := (mem_filter.mp hk).2
    let j : Fin (n+1) := ⟨i.val-k.val-1, by omega⟩
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, by simp only [j,Fin.lt_def]; omega⟩, ?_⟩
    apply Fin.ext
    simp only [p,j]
    omega
  · intro j hj
    have := sm j hj
    have e : (⟨dist j i - 1, by unfold dist; omega⟩ : Fin n) = p j hj := by
      apply Fin.ext
      simp only [p,dist]
      omega
    rw [cell,rank_ne _ (by omega : j ≠ i),e]
    split_ifs <;> omega

lemma precount_le (σ : Order n) (t : Fin n) (i : Fin (n+1)) :
    precount (Equiv.refl _) t i ≤ precount σ t i := by
  let S := (univ : Finset (Fin n)).filter fun k => k.val < i.val
  let T := S.filter fun k => k < t
  let U := S.filter fun k => σ k < t
  by_cases short : i.val ≤ t.val
  · have eq : precount (Equiv.refl _) t i = 0 := by
      apply sum_eq_zero
      intro k hk
      have := (mem_filter.mp hk).2
      exact if_neg (by simp only [Equiv.refl_apply]; omega)
    rw [eq]
    exact Nat.zero_le _
  have sub : U.image σ ⊆ T := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have lt := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,lt⟩
  have cnt := card_le_card sub
  rw [card_image_of_injective _ σ.injective] at cnt
  have cut (τ : Order n) :
      precount τ t i + (S.filter fun k => τ k < t).card = S.card := by
    have h := card_filter_add_card_filter_not (s:=S) (fun k => t ≤ τ k)
    simpa [precount,sum_boole,S,not_le] using h
  have a : precount (Equiv.refl _) t i + T.card = S.card := cut (Equiv.refl _)
  have b : precount σ t i + U.card = S.card := cut σ
  omega

lemma total_eq (σ : Order n) (t : Fin n) :
    total σ t = (∑ i, precount σ t i) + ∑ i, precount σ t i := by
  let a := fun i j : Fin (n+1) => if j < i then cell σ t j i else 0
  have half : (∑ i, ∑ j, a i j) = ∑ i, precount σ t i :=
    sum_congr rfl fun i _ => by rw [← lower_triangle, sum_filter]
  rw [← half]
  conv => rhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [a,h,h.not_gt]
  · subst j; simp [a]
  · simp [a,h,h.not_gt,cell_symm σ t i j]

lemma total_le (σ : Order n) (t : Fin n) :
    total (Equiv.refl _) t ≤ total σ t := by
  rw [total_eq,total_eq]
  have h := sum_le_sum (s:=univ) (fun i _ => precount_le σ t i)
  exact Nat.add_le_add h h

lemma perm_eval (a : Fin (n+1)) (v : Fin (n+1) → ℕ) :
    (n+1) * (∑ x : Rows n, v (x a)) = Fintype.card (Rows n) * ∑ i, v i := by
  calc
    _ = ∑ _i : Fin (n+1), ∑ x : Rows n, v (x a) := by simp
    _ = ∑ i : Fin (n+1), ∑ x : Rows n, v (x i) := by
      apply sum_congr rfl
      intro i _
      have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap a i)) (fun x : Rows n => v (x i))
      simpa only [Equiv.coe_mulRight,Equiv.Perm.mul_apply,Equiv.swap_apply_right] using h
    _ = _ := by
      rw [sum_comm]
      simp only [Equiv.sum_comp _ v,sum_const,card_univ,smul_eq_mul]

lemma der_eval (σ : Order n) (t : Fin n) (i : Fin (n+1)) :
    n * (∑ π ∈ der n, cell σ t i (π i)) =
      (der n).card * ∑ j, cell σ t i j := by
  rw [← sum_fiberwise (der n) (fun π : Rows n => π i),mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j
    rw [cell_self, mul_zero, sum_eq_zero, mul_zero]
    intro π h
    rw [(mem_filter.mp h).2,cell_self]
  have sub :
      (∑ π ∈ (der n).filter (fun π => π i = j), cell σ t i (π i)) =
        ∑ _π ∈ fiber i j (der n), cell σ t i j := by
    apply sum_congr
    · simp [fiber,eq_comm (a:=j)]
    · intro π h
      rw [(mem_filter.mp h).2]
  rw [sub,sum_const,smul_eq_mul,← mul_assoc,mul_comm n,multiplicity i j e]

lemma singleton (σ : Order n) (f : Labels n) (a : Fin (n+1))
    (h : ∀ i, i ≠ a → (f i).val = 0) :
    n * ((n+1) * ways σ f) = Fintype.card (Rows n) * ((der n).card * total σ (f a)) := by
  have one (π : Rows n) (hπ : π ∈ der n) (x : Rows n) :
      (∏ i, cell σ (f i) (x i) (π (x i))) = cell σ (f a) (x a) (π (x a)) := by
    rw [prod_eq_single a]
    · intro i _ ne
      exact zero_cell σ (f i) (h i ne) ((der_mem π).mp hπ (x i)).symm
    · simp
  have fixed (π : Rows n) (hπ : π ∈ der n) :
      (n+1) * (∑ x : Rows n, ∏ i, cell σ (f i) (x i) (π (x i))) =
        Fintype.card (Rows n) * (∑ i, cell σ (f a) i (π i)) := by
    rw [sum_congr rfl (fun x _ => one π hπ x)]
    exact perm_eval a (fun i => cell σ (f a) i (π i))
  rw [ways,mul_sum,sum_congr rfl fixed,← mul_sum, mul_left_comm, sum_comm]
  rw [mul_sum]
  simp only [der_eval, ← mul_sum,total]

def marked (f : Labels n) := univ.filter (fun i => 0 < (f i).val)

theorem at_most_one (σ : Order n) (f : Labels n) (h : (marked f).card ≤ 1) :
    ways (Equiv.refl _) f ≤ ways σ f := by
  obtain ⟨a,ha⟩ : ∃ a : Fin (n+1), ∀ i, i ≠ a → (f i).val = 0 := by
    by_cases ex : (marked f).Nonempty
    · obtain ⟨a,e⟩ := ex
      refine ⟨a,fun i hi => ?_⟩
      by_contra! p
      exact hi (card_le_one.mp h i (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero p⟩) a e)
    · refine ⟨0,fun i _ => ?_⟩
      by_contra! p
      exact ex ⟨i,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero p⟩⟩
  have hn := (f a).isLt
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+1)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  rw [singleton _ _ a ha,singleton _ _ a ha]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (total_le σ (f a)))

end ToeplitzLevels
/-! Counting two unordered pairs on a line by their common endpoints.
N is the number of vertices. L and K are the lengths of the two bands,
so the corresponding distances are N-L and N-K. -/
namespace ToeplitzLevels.Pair
open Finset

def hits (N L K : ℕ) := 2*min L K + 2*(L+K-N)
def both (L K : ℕ) := if L = K then L else 0
def far (N L K : ℕ) := L*K + both L K - hits N L K
def touch (N L K : ℕ) := hits N L K - 2*both L K
def score (N A B C L K : ℕ) :=
  A * far N L K + B * touch N L K + C * both L K

lemma both_comm (L K : ℕ) : both L K = both K L := by
  unfold both; split_ifs <;> omega
lemma hits_comm (N L K : ℕ) : hits N L K = hits N K L := by unfold hits; omega
lemma score_comm (N A B C L K : ℕ) : score N A B C L K = score N A B C K L := by
  unfold score far touch
  rw [both_comm L K,hits_comm N L K,mul_comm L K]

lemma ok (N L K : ℕ) (ln : L < N) (kn : K < N) :
    2*both L K ≤ hits N L K ∧ hits N L K ≤ L*K + both L K := by
  unfold both hits
  constructor
  · split_ifs <;> omega
  by_cases kl : 4 ≤ K
  · have := Nat.mul_le_mul_left L kl
    omega
  by_cases ll : 4 ≤ L
  · have := Nat.mul_le_mul_right K ll
    omega
  interval_cases L <;> interval_cases K <;> split_ifs <;> omega

/-- Enlarging the first band weakly increases each of the three counts,
provided that neither the old nor the new band equals the second one. -/
lemma offdiag {N L M K : ℕ} (size : 5 ≤ N) (l : 0 < L) (lm : L < M) (mn : M < N)
    (k : 0 < K) (kn : K < N) (lk : L ≠ K) (mk : M ≠ K) (A B C : ℕ) :
    score N A B C L K ≤ score N A B C M K := by
  have cmp : L*K + hits N M K ≤ M*K + hits N L K := by
    unfold hits
    by_cases large : 4 ≤ K
    · have h := Nat.mul_le_mul_right (M-L) large
      rw [Nat.mul_sub,Nat.mul_sub, mul_comm K M,mul_comm K L] at h
      omega
    interval_cases K <;> omega
  have f : far N L K ≤ far N M K := by
    unfold far both
    rw [if_neg lk,if_neg mk]
    omega
  have t : touch N L K ≤ touch N M K := by
    unfold touch hits both
    rw [if_neg lk,if_neg mk]
    omega
  unfold score
  have b : both L K = both M K := by simp [both,lk,mk]
  rw [b]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ f)
    (Nat.mul_le_mul_left _ t)) _

lemma diag {N L M : ℕ} (size : 5 ≤ N) (l : 0 < L) (lm : L < M) (mn : M < N)
    (A B C : ℕ) : score N A B C L L ≤ score N A B C M M := by
  have f : far N L L ≤ far N M M := by
    unfold far both hits
    rw [if_pos rfl,if_pos rfl]
    by_cases big : 5 ≤ L+M
    · have aux : L*L + 5*M ≤ M*M + 5*L := by
        have h := Nat.mul_le_mul_left (M-L) big
        have eq : M = L+(M-L) := by omega
        nlinarith only [h,congrArg (fun x : ℕ => x*(M+L)) eq,eq,
          Nat.sub_add_cancel lm.le, congrArg (fun x : ℕ => x*5) eq]
      omega
    have le : M ≤ 3 := by omega
    have ll : L ≤ 2 := by omega
    interval_cases L <;> interval_cases M <;> omega
  have t : touch N L L ≤ touch N M M := by
    simp only [touch,hits,both,if_true]; omega
  have b : both L L ≤ both M M := by simp [both,lm.le]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ f)
    (Nat.mul_le_mul_left _ t)) (Nat.mul_le_mul_left _ b)

def flag (i j : ℕ) : ℕ := if i = j then 1 else 0
def meet (a b c d : ℕ) := flag a c + flag a d + flag b c + flag b d
def duplicate (a b c d : ℕ) := if a = c ∧ b = d then 1 else 0

lemma shift (L K a b : ℕ) (ab : a ≤ b) :
    (∑ i ∈ range L, ∑ j ∈ range K, flag (i+a) (j+b)) = min K (L-(b-a)) := by
  rw [sum_comm]
  have term (j : ℕ) : (∑ i ∈ range L, flag (i+a) (j+b)) =
      if j < L-(b-a) then 1 else 0 := by
    have eq (i : ℕ) : i+a = j+b ↔ i = j+(b-a) := by omega
    simp only [flag,eq,sum_ite_eq',mem_range]
    split_ifs <;> omega
  simp only [term,sum_boole]
  have eq : (range K).filter (fun j => j < L-(b-a)) = range (min K (L-(b-a))) := by
    ext; simp
  rw [eq,card_range,Nat.cast_id]

lemma flip_shift (L K a b : ℕ) (ab : b ≤ a) :
    (∑ i ∈ range L, ∑ j ∈ range K, flag (i+a) (j+b)) = min L (K-(a-b)) := by
  have flip (x y) : flag (x+a) (y+b) = flag (y+b) (x+a) := by
    unfold flag; split_ifs <;> omega
  rw [sum_comm]
  simp only [flip]
  exact shift _ _ _ _ ab

lemma overlap_total {N L K : ℕ} (ln : L < N) (kn : K < N) :
    (∑ i ∈ range L, ∑ j ∈ range K, meet i (i+(N-L)) j (j+(N-K))) = hits N L K := by
  simp only [meet,sum_add_distrib]
  have hh : (∑ i ∈ range L, ∑ j ∈ range K, flag (i+(N-L)) (j+(N-K))) = min L K := by
    rcases le_total (N-L) (N-K) with h|h
    · rw [shift _ _ _ _ h]; omega
    · rw [flip_shift _ _ _ _ h]; omega
  rw [hh]
  have a := shift L K 0 0 le_rfl
  have b := shift L K 0 (N-K) (Nat.zero_le _)
  have c := flip_shift L K (N-L) 0 (Nat.zero_le _)
  simp only [add_zero] at a b c
  rw [a,b,c]
  unfold hits
  omega

lemma duplicate_total {N L K : ℕ} (ln : L < N) (kn : K < N) :
    (∑ i ∈ range L, ∑ j ∈ range K, duplicate i (i+(N-L)) j (j+(N-K))) = both L K := by
  by_cases e : L = K
  · subst K
    simp [duplicate,both,sum_ite_eq]
    rw [filter_true_of_mem (by intro i h; exact mem_range.mp h),card_range]
  rw [both,if_neg e]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg (by omega)
end ToeplitzLevels.Pair
namespace ToeplitzLevels.Pair
open Finset
abbrev Quad := ℕ → ℕ → ℕ → ℕ → ℕ

def classes (N : ℕ) (Q : Quad) (A B C : ℕ) : Prop :=
  ∀ i j k l, i < j → j < N → k < l → l < N →
    Q i j k l + A * meet i j k l + (2*B) * duplicate i j k l =
      A + B * meet i j k l + (A+C) * duplicate i j k l

def combine (F : Quad) : Quad := fun a b c d =>
  F a b c d + F a b d c + (F b a c d + F b a d c)

lemma combine_left (F : Quad) (a b c d : ℕ) : combine F a b c d = combine F b a c d := by
  unfold combine; ac_rfl

lemma combine_right (F : Quad) (a b c d : ℕ) : combine F a b c d = combine F a b d c := by
  unfold combine; ac_rfl

/-- Only three numbers are needed for all pairs of bands in a given order. -/
theorem sum_pairs {N L K A B C : ℕ} {Q : Quad} (cl : classes N Q A B C)
    (ln : L < N) (kn : K < N) :
    (∑ i ∈ range L, ∑ j ∈ range K, Q i (i+(N-L)) j (j+(N-K))) = score N A B C L K := by
  let P := fun i j => Q i (i+(N-L)) j (j+(N-K))
  let M := fun i j => meet i (i+(N-L)) j (j+(N-K))
  let D := fun i j => duplicate i (i+(N-L)) j (j+(N-K))
  have eq :
      (∑ i ∈ range L, ∑ j ∈ range K, (P i j + A * M i j + (2*B) * D i j)) =
      (∑ i ∈ range L, ∑ j ∈ range K, (A + B * M i j + (A+C) * D i j)) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have il := mem_range.mp hi
    have jk := mem_range.mp hj
    exact cl i (i+(N-L)) j (j+(N-K)) (by omega) (by omega) (by omega) (by omega)
  simp only [sum_add_distrib,← mul_sum] at eq
  have mh : (∑ i ∈ range L, ∑ j ∈ range K, M i j) = hits N L K :=
    overlap_total ln kn
  have dh : (∑ i ∈ range L, ∑ j ∈ range K, D i j) = both L K :=
    duplicate_total ln kn
  rw [mh,dh] at eq
  simp only [sum_const,card_range,Nat.nsmul_eq_mul] at eq
  have h := ok N L K ln kn
  have e1 : far N L K + hits N L K = L*K + both L K := Nat.sub_add_cancel h.2
  have e2 : touch N L K + 2*both L K = hits N L K := Nat.sub_add_cancel h.1
  change (∑ i ∈ range L, ∑ j ∈ range K, P i j) = _
  unfold score
  nlinarith only [eq,congrArg (fun x => A*x) e1,congrArg (fun x => B*x) e2]

end ToeplitzLevels.Pair
namespace ToeplitzLevels.Pair
open Finset BandExchange.Interior.Adjacent
variable {n : ℕ}

def Invariant (N : ℕ) (Q : Quad) : Prop :=
  ∀ (g : Equiv.Perm (Fin N)) (i j k l : Fin N),
    Q (g i) (g j) (g k) (g l) = Q i j k l

/-- Move a specified vertex without moving any of the already matched ones. -/
lemma move {α : Type} [DecidableEq α] (g : Equiv.Perm α) (a b : α) :
    ∃ h : Equiv.Perm α, h a = b ∧ ∀ x, x ≠ a → g x ≠ b → h x = g x := by
  refine ⟨Equiv.swap (g a) b * g,by simp,?_⟩
  intro x xa xb
  exact Equiv.swap_apply_of_ne_of_ne (g.injective.ne xa) xb

lemma map2 (hn : 4 ≤ n) (i j : Fin n) (ij : i ≠ j) :
    ∃ g : Equiv.Perm (Fin n), g ⟨0,by omega⟩ = i ∧ g ⟨1,by omega⟩ = j := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let p := Equiv.swap a i
  have pi : p a = i := Equiv.swap_apply_left _ _
  obtain ⟨g,bj,keep⟩ := move p b j
  exact ⟨g,(keep a (by simp [a,b]) (by rw [pi]; exact ij)).trans pi,bj⟩

lemma map3 (hn : 4 ≤ n) (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ g : Equiv.Perm (Fin n), g ⟨0,by omega⟩ = i ∧ g ⟨1,by omega⟩ = j ∧ g ⟨2,by omega⟩ = k := by
  obtain ⟨p,pi,pj⟩ := map2 hn i j ij
  obtain ⟨g,eq,keep⟩ := move p ⟨2,by omega⟩ k
  refine ⟨g,?_,?_,eq⟩
  · exact (keep _ (by simp) (by rw [pi]; exact ik)).trans pi
  · exact (keep _ (by simp) (by rw [pj]; exact jk)).trans pj

lemma map4 (hn : 4 ≤ n) (i j k l : Fin n) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l) :
    ∃ g : Equiv.Perm (Fin n), g ⟨0,by omega⟩ = i ∧ g ⟨1,by omega⟩ = j ∧
      g ⟨2,by omega⟩ = k ∧ g ⟨3,by omega⟩ = l := by
  obtain ⟨p,pi,pj,pk⟩ := map3 hn i j k ij ik jk
  obtain ⟨g,eq,keep⟩ := move p ⟨3,by omega⟩ l
  refine ⟨g,?_,?_,?_,eq⟩
  · exact (keep _ (by simp) (by rw [pi]; exact il)).trans pi
  · exact (keep _ (by simp) (by rw [pj]; exact jl)).trans pj
  · exact (keep _ (by simp) (by rw [pk]; exact kl)).trans pk

theorem classify (F : Quad) (hn : 4 ≤ n) (inv : Invariant n F) :
    let Q := combine F
    classes n Q (Q 0 1 2 3) (Q 0 1 0 2) (Q 0 1 0 1) := by
  intro Q
  have same : Invariant n Q := by
    intro g i j k l
    simp only [Q,combine,inv g]
  have one (i j k : ℕ) (hi : i < n) (hj : j < n) (hk : k < n)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      Q i j i k = Q 0 1 0 2 := by
    obtain ⟨g,u,v,w⟩ := map3 hn ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ (by simp only [ne_eq,Fin.ext_iff];omega) (by simp only [ne_eq,Fin.ext_iff];omega) (by simp only [ne_eq,Fin.ext_iff];omega)
    have h := same g ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨0,by omega⟩ ⟨2,by omega⟩
    rw [u,v,w] at h
    exact h
  intro i j k l ij jn kl ln
  have sep (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
      Q i j k l = Q 0 1 2 3 := by
    obtain ⟨g,x,y,z,w⟩ := map4 hn ⟨i,by omega⟩ ⟨j,jn⟩ ⟨k,by omega⟩ ⟨l,ln⟩
      (by simp only [ne_eq,Fin.ext_iff];omega) (by simp only [ne_eq,Fin.ext_iff];omega) (by simp only [ne_eq,Fin.ext_iff];omega) (by simp only [ne_eq,Fin.ext_iff];omega) (by simp only [ne_eq,Fin.ext_iff];omega) (by simp only [ne_eq,Fin.ext_iff];omega)
    have h := same g ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩ ⟨3,by omega⟩
    rw [x,y,z,w] at h
    exact h
  by_cases ik : i = k
  · subst k
    by_cases jl : j = l
    · subst l
      obtain ⟨g,x,y⟩ := map2 hn ⟨i,by omega⟩ ⟨j,jn⟩ (by simp only [ne_eq,Fin.ext_iff];omega)
      have h := same g ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨0,by omega⟩ ⟨1,by omega⟩
      rw [x,y] at h
      have eq : Q i j i j = Q 0 1 0 1 := h
      simp only [eq,meet,duplicate,flag,if_true,if_neg ij.ne,if_neg ij.ne.symm,and_self]
      ring
    · rw [one i j l (by omega) jn ln ij.ne kl.ne jl]
      simp [meet,duplicate,flag,add_comm,ij.ne.symm,kl.ne,jl]
  by_cases il : i = l
  · subst l
    have eq : Q i j k i = Q 0 1 0 2 := (combine_right F _ _ _ _).trans
      (one i j k ln jn (by omega) ij.ne ik (by omega))
    rw [eq]
    simp [meet,duplicate,flag,add_comm,ij.ne.symm,ik,show j ≠ k by omega]
  by_cases jk : j = k
  · subst k
    have eq : Q i j j l = Q 0 1 0 2 := (combine_left F _ _ _ _).trans
      (one j i l jn (by omega) ln ij.ne.symm kl.ne il)
    rw [eq]
    simp [meet,duplicate,flag,add_comm,ij.ne,il,kl.ne]
  by_cases jl : j = l
  · subst l
    have eq : Q i j k j = Q 0 1 0 2 := (combine_left F _ _ _ _).trans
      ((combine_right F _ _ _ _).trans (one j i k jn (by omega) (by omega) ij.ne.symm jk ik))
    rw [eq]
    simp [meet,duplicate,flag,add_comm,ik,ij.ne,jk]
  rw [sep ik il jk jl]
  simp [meet,duplicate,flag,ik,il,jk,jl]

/-- Number of completions after specifying both labelled directed edges. -/
noncomputable def fill (a b : Fin (n+1)) : Quad := fun i j k l =>
  ∑ π ∈ der n, ∑ x : Rows n,
    if (x a).val = i ∧ (π (x a)).val = j ∧ (x b).val = k ∧ (π (x b)).val = l then 1 else 0

lemma conjugate (g π : Rows n) (h : π ∈ der n) : g * π * g⁻¹ ∈ der n := by
  rw [der_mem]
  intro i e
  apply (der_mem π).mp h (g.symm i)
  apply g.injective
  simpa only [Equiv.Perm.mul_apply, show ∀ z, g⁻¹ z = g.symm z from fun _ => rfl, Equiv.apply_symm_apply] using e

lemma fill_invariant (a b : Fin (n+1)) : Invariant (n+1) (fill a b) := by
  intro g i j k l
  symm
  unfold fill
  apply sum_bij' (fun π _ => g * π * g⁻¹) (fun π _ => g⁻¹ * π * g)
  · exact fun π h => conjugate g π h
  · exact fun π h => by simpa using conjugate g⁻¹ π h
  · intro π _; group
  · intro π _; group
  intro π _
  rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun x : Rows n =>
    if (x a).val = (g i).val ∧ ((g*π*g⁻¹) (x a)).val = (g j).val ∧
       (x b).val = (g k).val ∧ ((g*π*g⁻¹) (x b)).val = (g l).val then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_mulLeft,Equiv.Perm.mul_apply,show ∀ z, g⁻¹ z = g.symm z from fun _ => rfl,
    Equiv.symm_apply_apply,Fin.val_inj,g.injective.eq_iff]

end ToeplitzLevels.Pair
namespace ToeplitzLevels.Pair
open Finset BandExchange
variable {n : ℕ}

def gate (t x : Fin n) : ℕ := if t ≤ x then 1 else 0
def term (F : Fin n → Fin n → ℕ) (t u : Fin n) (σ : Order n) (i j : Fin n) :=
  gate t (σ i) * gate u (σ j) * F i j
def value (F : Fin n → Fin n → ℕ) (t u : Fin n) (σ : Order n) :=
  ∑ i, ∑ j, term F t u σ i j

lemma two (t x y : Fin n) (h : x < y) {A B : ℕ} (le : B ≤ A) :
    gate t x * A + gate t y * B ≤ gate t y * A + gate t x * B := by
  unfold gate
  split_ifs <;> simp only [one_mul,zero_mul,zero_add,add_zero] <;> omega

lemma two_by_two (F : Fin n → Fin n → ℕ) (t u : Fin n) (σ : Order n)
    (a b : Fin n) (inv : σ b < σ a) (le : F b b ≤ F a a) (sym : F a b = F b a) :
    let τ := σ * Equiv.swap a b
    term F t u τ a a + term F t u τ b b + (term F t u τ a b + term F t u τ b a) ≤
    term F t u σ a a + term F t u σ b b + (term F t u σ a b + term F t u σ b a) := by
  intro τ
  have pair (x : Fin n) : gate t x * gate u x = gate (max t u) x := by
    by_cases h : t ≤ x <;> by_cases k : u ≤ x <;> simp [gate,h,k]
  simp only [term,τ,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,pair,sym]
  exact Nat.add_le_add (two _ _ _ inv le) (le_of_eq (add_comm _ _))

def others (a b : Fin n) := (univ.erase a).erase b

lemma split_sum (g : Fin n → ℕ) {a b : Fin n} (ab : a < b) :
    ∑ i, g i = g a + g b + ∑ i ∈ others a b, g i := by
  rw [← add_sum_erase univ g (mem_univ a),
    ← add_sum_erase (univ.erase a) g (show b ∈ univ.erase a by simp [ab.ne']),others,add_assoc]

lemma square (g : Fin n → Fin n → ℕ) {a b : Fin n} (ab : a < b) :
    (∑ i, ∑ j, g i j) =
      (g a a + g b b + (g a b + g b a)) +
      ∑ i ∈ others a b, (g a i + g b i + (g i a + g i b) + ∑ j ∈ others a b, g i j) := by
  rw [split_sum _ ab,split_sum (g a) ab,split_sum (g b) ab]
  have h : (∑ i ∈ others a b, ∑ j, g i j) =
      ∑ i ∈ others a b, (g i a + g i b + ∑ j ∈ others a b, g i j) :=
    sum_congr rfl fun i _ => split_sum (g i) ab
  rw [h]
  simp only [sum_add_distrib]
  ac_rfl

structure Ordered (F : Fin n → Fin n → ℕ) : Prop where
  sym : ∀ i j, F i j = F j i
  diag : ∀ a b, a < b → F b b ≤ F a a
  side : ∀ a b i, a < b → i ≠ a → i ≠ b → F b i ≤ F a i

lemma improve {F : Fin n → Fin n → ℕ} (h : Ordered F) (t u : Fin n) (σ : Order n)
    {a b : Fin n} (ab : a < b) (inv : σ b < σ a) :
    value F t u (σ * Equiv.swap a b) ≤ value F t u σ := by
  let τ := σ * Equiv.swap a b
  have other (i : Fin n) (hi : i ∈ others a b) : τ i = σ i := by
    obtain ⟨hb,r⟩ := mem_erase.mp hi
    exact congrArg σ (Equiv.swap_apply_of_ne_of_ne (mem_erase.mp r).1 hb)
  unfold value
  rw [square _ ab,square (term F t u σ) ab]
  refine Nat.add_le_add (two_by_two _ _ _ _ _ _ inv (h.diag _ _ ab) (h.sym _ _)) ?_
  apply sum_le_sum
  intro i hi
  have le := h.side a b i ab (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · change term F t u τ a i + term F t u τ b i ≤ _
    have r := two t _ _ inv (Nat.mul_le_mul_left (gate u (σ i)) le)
    simp only [term,other i hi,show τ a = σ b by simp [τ],show τ b = σ a by simp [τ],mul_assoc]
    exact r
  · change term F t u τ i a + term F t u τ i b ≤ _
    have r := two u _ _ inv (Nat.mul_le_mul_left (gate t (σ i)) le)
    simp only [term,other i hi,show τ a = σ b by simp [τ],show τ b = σ a by simp [τ],
      h.sym i a,h.sym i b,mul_assoc]
    simpa only [mul_left_comm (gate u _) (gate t _)] using r
  · exact sum_le_sum fun j hj => le_of_eq (by
      change term F t u τ i j = _
      rw [term,term,other i hi,other j hj])

theorem sorted {F : Fin n → Fin n → ℕ} (h : Ordered F) (t u : Fin n) (σ : Order n) :
    value F t u (Equiv.refl _) ≤ value F t u σ := by
  let S := univ.filter (fun τ => value F t u τ ≤ value F t u σ)
  obtain ⟨τ,hτ,least⟩ := exists_min_image S offProd
    ⟨σ,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have ht := (mem_filter.mp hτ).2
  have mono : Monotone τ := by
    intro a b hab
    by_contra! hi
    have ab := lt_of_le_of_ne hab (by intro e; subst b; exact hi.false)
    have mem : τ * Equiv.swap a b ∈ S :=
      mem_filter.mpr ⟨mem_univ _,(improve h t u τ ab hi).trans ht⟩
    exact (least _ mem).not_gt (OMA.R_oeis_a374068_R1_H2_R1_H2_R1.inversion_cost τ ab hi)
  have eq : τ = Equiv.refl _ := Equiv.ext (fun i => congrFun
    (Tuple.unique_monotone (f:=id) (σ:=τ) (τ:=Equiv.refl _) mono monotone_id) i)
  rwa [eq] at ht

def matrix (n A B C : ℕ) (i j : Fin n) := score (n+1) A B C (n-i.val) (n-j.val)

lemma ordered_score (hn : 4 ≤ n) (A B C : ℕ) : Ordered (matrix n A B C) := by
  constructor
  · exact fun _ _ => score_comm _ _ _ _ _ _
  · intro a b ab
    apply diag <;> omega
  · intro a b i ab ia ib
    apply offdiag <;> omega

end ToeplitzLevels.Pair
namespace ToeplitzLevels.Pair
open Finset
variable {n : ℕ}

abbrev Edge := ℕ → ℕ → ℕ
def right (d : Fin n) (i : ℕ) := i + (n+1-(n-d.val))

def eval (σ : Order n) (t : Fin n) (G : Edge) :=
  ∑ i : Fin (n+1), ∑ j : Fin (n+1), cell σ t i j * G i j

lemma row_upper (σ : Order n) (t : Fin n) (G : Edge) (i : Fin (n+1)) :
    (∑ j : Fin (n+1) with i < j, cell σ t i j * G i j) =
    ∑ d : Fin n with i.val < n-d.val, gate t (σ d) * G i (right d i) := by
  symm
  let S := (univ : Finset (Fin n)).filter fun d => i.val < n-d.val
  have sm (d) (hd : d ∈ S) : i.val < n-d.val := (mem_filter.mp hd).2
  let p := fun d (hd : d ∈ S) =>
    (⟨right d i, by have := sm d hd; unfold right; omega⟩ : Fin (n+1))
  apply sum_bij p
  · intro d hd
    exact mem_filter.mpr ⟨mem_univ _,by simp only [p,right,Fin.lt_def];omega⟩
  · intro d hd e he eq
    have := congrArg Fin.val eq
    simp only [p,right] at this
    omega
  · intro j hj
    have := (mem_filter.mp hj).2
    let d : Fin n := ⟨j.val-i.val-1,by omega⟩
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,by unfold d; simp only; omega⟩,by
      apply Fin.ext; simp only [p,d,right];omega⟩
  · intro d hd
    have lt : i ≠ p d hd := by simp only [p,right,ne_eq,Fin.ext_iff];omega
    have eq : (⟨dist i (p d hd)-1, by unfold dist;omega⟩ : Fin n) = d := by
      apply Fin.ext; simp only [p,right,dist];omega
    rw [cell,rank_ne _ lt,eq]
    have g : gate t (σ d) = if t.val < (σ d).val+1 then 1 else 0 := by
      unfold gate;split_ifs <;> omega
    rw [g]

lemma sum_upper (σ : Order n) (t : Fin n) (G : Edge) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1) with i < j, cell σ t i j * G i j) =
    ∑ d : Fin n, gate t (σ d) * ∑ i ∈ range (n-d.val), G i (right d i) := by
  simp only [row_upper]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [Fin.sum_univ_eq_sum_range
    (fun m => if m < n-d.val then gate t (σ d) * G m (right d m) else 0)]
  have cut : (range (n+1)).filter (fun i => i < n-d.val) = range (n-d.val) := by
    ext x; simp only [mem_filter,mem_range]; omega
  rw [← sum_filter,cut,mul_sum]

lemma edge_fold (σ : Order n) (t : Fin n) (G : Edge) :
    eval σ t G =
    ∑ d : Fin n, gate t (σ d) *
      ∑ i ∈ range (n-d.val), (G i (right d i) + G (right d i) i) := by
  simp only [sum_add_distrib,mul_add]
  rw [← sum_upper σ t G,← sum_upper σ t (fun i j => G j i)]
  simp only [sum_filter]
  conv => rhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  unfold eval
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.not_gt]
  · subst j; simp
  · simp [h,h.not_gt,cell_symm σ t i j]

def paired (σ : Order n) (t u : Fin n) (F : Quad) :=
  eval σ t (fun i j => eval σ u (F i j))

lemma edge_two (σ : Order n) (u : Fin n) (F : Quad) (i j : ℕ) :
    eval σ u (F i j) + eval σ u (F j i) =
    ∑ d : Fin n, gate u (σ d) *
      ∑ k ∈ range (n-d.val), combine F i j k (right d k) := by
  rw [edge_fold,edge_fold,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← mul_add,← sum_add_distrib]
  rfl

lemma paired_eq (σ : Order n) (t u : Fin n) (F : Quad)
    {A B C : ℕ} (h : classes (n+1) (combine F) A B C) :
    paired σ t u F = value (matrix n A B C) t u σ := by
  unfold paired value
  rw [edge_fold]
  simp only [edge_two]
  apply sum_congr rfl
  intro d _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← mul_sum,← mul_assoc]
  unfold term matrix
  congr 1
  exact sum_pairs h (by omega) (by omega)

end ToeplitzLevels.Pair
namespace ToeplitzLevels.Pair
open Finset BandExchange.Interior.Adjacent
variable {n : ℕ}

lemma eval_sum {α : Type} (σ : Order n) (t : Fin n) (S : Finset α) (F : α → Edge) :
    eval σ t (fun i j => ∑ s ∈ S, F s i j) = ∑ s ∈ S, eval σ t (F s) := by
  simp only [eval,mul_sum]
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma paired_sum {α : Type} (σ : Order n) (t u : Fin n) (S : Finset α) (F : α → Quad) :
    paired σ t u (fun i j k l => ∑ s ∈ S, F s i j k l) =
      ∑ s ∈ S, paired σ t u (F s) := by
  unfold paired
  simp only [eval_sum σ u S (fun s => F s _ _)]
  exact eval_sum σ t S (fun s i j => eval σ u (F s i j))

def point (i j k l : ℕ) : Quad := fun x y z w =>
  if i = x ∧ j = y ∧ k = z ∧ l = w then 1 else 0

lemma point_eval (σ : Order n) (t u : Fin n) (i j k l : Fin (n+1)) :
    paired σ t u (point i j k l) = cell σ t i j * cell σ u k l := by
  simp [paired,eval,point,Fin.val_inj,ite_and,mul_ite,sum_ite_eq]

lemma pair_of_two (σ : Order n) (f : Labels n) (a b : Fin (n+1))
    (ab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → (f i).val = 0) :
    ways σ f = paired σ (f a) (f b) (fill a b) := by
  have eq : fill a b = fun i j k l => ∑ π ∈ der n, ∑ x : Rows n,
      point (x a) (π (x a)) (x b) (π (x b)) i j k l := rfl
  rw [eq,paired_sum σ (f a) (f b) (der n) (fun π i j k l =>
    ∑ x : Rows n, point (x a) (π (x a)) (x b) (π (x b)) i j k l)]
  apply sum_congr rfl
  intro π hπ
  rw [paired_sum σ (f a) (f b) univ
    (fun x : Rows n => point (x a) (π (x a)) (x b) (π (x b)))]
  apply sum_congr rfl
  intro x _
  rw [point_eval,← mul_prod_erase _ _ (mem_univ a)]
  congr 1
  rw [prod_eq_single b]
  · intro i hi ib
    exact zero_cell σ (f i) (h i (mem_erase.mp hi).1 ib) ((der_mem π).mp hπ (x i)).symm
  · simp [ab.symm]

theorem two_thresholds (hn : 4 ≤ n) (σ : Order n) (f : Labels n) (a b : Fin (n+1))
    (ab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → (f i).val = 0) :
    ways (Equiv.refl _) f ≤ ways σ f := by
  have cl := classify (fill a b) (by omega : 4 ≤ n+1) (fill_invariant a b)
  rw [pair_of_two _ _ a b ab h, pair_of_two σ _ a b ab h,
    paired_eq _ _ _ _ cl,paired_eq σ _ _ _ cl]
  exact sorted (ordered_score hn _ _ _) _ _ _

theorem at_most_two (hn : 4 ≤ n) (σ : Order n) (f : Labels n) (h : (marked f).card ≤ 2) :
    ways (Equiv.refl _) f ≤ ways σ f := by
  by_cases sm : (marked f).card ≤ 1
  · exact at_most_one σ f sm
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp (show (marked f).card = 2 by omega)
  apply two_thresholds hn σ f a b ab
  intro i ia ib
  by_contra! p
  have mem : i ∈ marked f := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero p⟩
  simp [eq,ia,ib] at mem

end ToeplitzLevels.Pair
namespace ToeplitzLevels
open Finset BandExchange.Interior BandExchange.Interior.Adjacent
variable {n : ℕ}

lemma precount_strict (σ : Order n) (t a : Fin n) (ha : a < t) (ht : t ≤ σ a) :
    precount (Equiv.refl _) t t.castSucc < precount σ t t.castSucc := by
  have zero : precount (Equiv.refl _) t t.castSucc = 0 := by
    apply sum_eq_zero
    intro k hk
    have : k.val < t.val := (mem_filter.mp hk).2
    exact if_neg (by simp only [Equiv.refl_apply]; omega)
  rw [zero]
  apply sum_pos'
  · exact fun _ _ => Nat.zero_le _
  · exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,by simp [ht]⟩

lemma improving_level (σ : Order n) (ne : σ ≠ Equiv.refl _) :
    ∃ t : Fin n, total (Equiv.refl _) t < total σ t := by
  obtain ⟨b,hb⟩ : ∃ b : Fin n, (σ b).val < b.val := by
    by_contra! h
    apply ne
    ext x
    by_contra bad
    have all := Equiv.sum_comp σ Fin.val
    have lt : (∑ k : Fin n, k.val) < ∑ k : Fin n, (σ k).val :=
      sum_lt_sum (fun k _ => h k) ⟨x,mem_univ _,by simp only [Equiv.refl_apply] at bad; have := h x; omega⟩
    exact lt.ne all.symm
  obtain ⟨a,ha,hab⟩ := earlier σ b hb
  let t : Fin n := ⟨(σ b).val+1,by omega⟩
  have strict := precount_strict σ t a (by change a.val < (σ b).val+1; omega) (by change (σ b).val+1 ≤ (σ a).val; omega)
  have cmp := sum_lt_sum (s:=univ) (fun i _ => precount_le σ t i) ⟨_,mem_univ _,strict⟩
  refine ⟨t,?_⟩
  rw [total_eq,total_eq]
  omega

lemma der_positive (hn : 1 ≤ n) : 0 < (der n).card := by
  have : Fact (1 < n+1) := ⟨by omega⟩
  refine card_pos.mpr ⟨Equiv.addRight (1 : Fin (n+1)), (der_mem _).mpr ?_⟩
  intro i
  simp; omega

/-- There is a strictly positive contribution from a single nonzero threshold. -/
theorem strict_word (σ : Order n) (ne : σ ≠ Equiv.refl _) :
    ∃ f : Labels n, (marked f).card ≤ 1 ∧ ways (Equiv.refl _) f < ways σ f := by
  obtain ⟨t,lt⟩ := improving_level σ ne
  have hn : 1 ≤ n := by have := t.isLt; omega
  let f : Labels n := fun i => if i = 0 then t else ⟨0,hn⟩
  have h (i : Fin (n+1)) (hi : i ≠ 0) : (f i).val = 0 := by simp [f, hi]
  refine ⟨f,?_,?_⟩
  · have sub : marked f ⊆ {0} := by
      intro i hi
      have pos := (mem_filter.mp hi).2
      exact mem_singleton.mpr (by by_contra ne'; rw [h i ne'] at pos; omega)
    simpa using card_le_card sub
  · have cmp := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left lt (der_positive hn))
      (show 0 < Fintype.card (Rows n) from Fintype.card_pos)
    have eq : f 0 = t := by simp [f]
    rw [← eq,← singleton _ _ 0 h,← singleton _ _ 0 h] at cmp
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left cmp)

end ToeplitzLevels

open ToeplitzLevels

namespace ToeplitzLevels
open Finset BandExchange.Interior.Adjacent
variable {n : ℕ}

def placements (σ : Order n) (f : Labels n) :=
  (univ : Finset (Rows n × Rows n)).filter fun p =>
    ∀ i, (f i).val < rank σ (p.1 i) (p.2 i)

lemma ways_card (σ : Order n) (f : Labels n) :
    ways σ f = (placements σ f).card := by
  let v (x y : Rows n) := ∏ i, cell σ (f i) (x i) (y i)
  have fixed (x : Rows n) : (∑ π ∈ der n, v x (π*x)) = ∑ y, v x y := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight x) (v x))
    apply sum_subset (subset_univ _)
    intro π _ h
    rw [der_mem,not_forall] at h
    obtain ⟨i,hi⟩ := h
    have e : π i = i := by simpa using hi
    exact prod_eq_zero (mem_univ (x.symm i)) (by simp [e])
  have q : ways σ f = ∑ x, ∑ y, v x y := by
    rw [ways,sum_comm]
    exact sum_congr rfl fun x _ => fixed x
  have b (p : Rows n × Rows n) : v p.1 p.2 =
      if ∀ i, (f i).val < rank σ (p.1 i) (p.2 i) then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun i _ => if_pos (h i)
    · rename_i h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  rw [q,← Fintype.sum_prod_type (fun p : Rows n × Rows n => v p.1 p.2)]
  simp only [b,sum_boole,placements,Nat.cast_id]
end ToeplitzLevels

namespace ToeplitzLevels.Wide
open Finset
variable {N : ℕ}
abbrev V (N : ℕ) := Fin N
abbrev Point (N : ℕ) := V N × V N
abbrev Word (N : ℕ) := V N → Point N
abbrev Pack (N : ℕ) := Equiv.Perm (V N) × Equiv.Perm (V N)

def full (T : Finset (V N)) (p : Word N) : Finset (Pack N) :=
  univ.filter fun q => (∀ j, q.1 j ≠ q.2 j) ∧ ∀ j ∈ T, (q.1 j,q.2 j) = p j

variable {T : Finset (V N)} {p : Word N} {i x y v : V N}

lemma mem_full (q : Pack N) : q ∈ full T p ↔
    (∀ j, q.1 j ≠ q.2 j) ∧ ∀ j ∈ T, (q.1 j,q.2 j) = p j := by simp [full]

def row (p : Word N) (j : V N) := (p j).1
def col (p : Word N) (j : V N) := (p j).2
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Wide
open Finset Function
variable {N D k C : ℕ} {T : Finset (V N)} {i s : V N} {p : Word N} {z : Point N}

abbrev Masks (N : ℕ) := V N → Finset (Point N)
def base (T : Finset (V N)) (B : Masks N) (d : Point N) :=
  univ.filter fun p : Word N => (∀ j ∈ T, p j ∈ B j) ∧ ∀ j ∉ T, p j = d

variable {B : Masks N} {d : Point N}

lemma mem_base (p : Word N) : p ∈ base T B d ↔
    (∀ j ∈ T, p j ∈ B j) ∧ ∀ j ∉ T, p j = d := by simp [base]
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Wide
open Finset
variable {N L M : ℕ}

def band (N L : ℕ) := (univ : Finset (Point N)).filter fun z =>
  z.1.val + (N-L) = z.2.val ∨ z.2.val + (N-L) = z.1.val

lemma apart (h : L < N) {z : Point N} (hz : z ∈ band N L) : z.1 ≠ z.2 := by
  have := (mem_filter.mp hz).2
  intro e
  rw [e] at this
  omega

lemma unique_length {z : Point N} (l : L < N) (m : M < N)
    (a : z ∈ band N L) (b : z ∈ band N M) : L = M := by
  have := (mem_filter.mp a).2
  have := (mem_filter.mp b).2
  omega
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Wide
open Finset
variable {N L : ℕ} {U : Finset ℕ}
def family (N : ℕ) (U : Finset ℕ) := U.biUnion (band N)

lemma family_mem (z : Point N) : z ∈ family N U ↔ ∃ l ∈ U, z ∈ band N l := mem_biUnion
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Wide
open Finset
variable {N L M : ℕ} {S T : Finset (V N)} {i : V N} {B C : Masks N}

def arrange (S : Finset (V N)) (B : Masks N) :=
  univ.filter fun q : Pack N => (∀ j, q.1 j ≠ q.2 j) ∧ ∀ j ∈ S, (q.1 j,q.2 j) ∈ B j

def record (T : Finset (V N)) (d : Point N) (q : Pack N) (j : V N) :=
  if j ∈ T then (q.1 j,q.2 j) else d

lemma mem_arrange (q : Pack N) : q ∈ arrange S B ↔
    (∀ j, q.1 j ≠ q.2 j) ∧ ∀ j ∈ S, (q.1 j,q.2 j) ∈ B j := by simp [arrange]
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Wide
open Finset
variable {n : ℕ} {a b : Fin n} {σ : Equiv.Perm (Fin n)}

def lengths (σ : Equiv.Perm (Fin n)) (t : Fin n) :=
  (Ici t).image fun j => n - (σ.symm j).val

def palette (σ : Equiv.Perm (Fin n)) (t : Fin n) := family (n+1) (lengths σ t)

lemma length_ok (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    ∀ l ∈ lengths σ t, 0 < l ∧ l < n+1 := by
  intro l hl
  obtain ⟨j,_,rfl⟩ := mem_image.mp hl
  omega

lemma length_mem (σ : Equiv.Perm (Fin n)) (t b : Fin n) :
    n-b.val ∈ lengths σ t ↔ t ≤ σ b := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    have q : σ.symm j = b := by omega
    rwa [← q,Equiv.apply_symm_apply,← mem_Ici]
  intro h
  exact mem_image.mpr ⟨σ b,mem_Ici.mpr h,by simp⟩
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Wide
open Finset
variable {n : ℕ} {S : Finset (V (n+1))} {f : V (n+1) → Fin n}

def colors (σ : Equiv.Perm (Fin n)) (f : V (n+1) → Fin n) : Masks (n+1) :=
  fun i => palette σ (f i)
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Wide
open Finset
variable {n : ℕ}

lemma palette_iff (σ : Order n) (t : Fin n) (u v : Fin (n+1)) :
    (u,v) ∈ palette σ t ↔ t.val < rank σ u v := by
  by_cases e : u = v
  · have h : (u,v) ∉ palette σ t := by
      intro hl
      obtain ⟨l,m,r⟩ := (family_mem _).mp hl
      exact apart (length_ok σ t _ m).2 r e
    exact iff_of_false h (by simp [rank,e])
  let b : Fin n := ⟨dist u v-1,by unfold dist;omega⟩
  have sm : n-b.val < n+1 := by omega
  have here : (u,v) ∈ band (n+1) (n-b.val) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change u.val+(n+1-(n-b.val))=v.val ∨ v.val+(n+1-(n-b.val))=u.val
    have hb : b.val = u.val-v.val+(v.val-u.val)-1 := rfl
    omega
  rw [rank_ne σ e]
  change _ ↔ t.val < (σ b).val+1
  constructor
  · intro h
    obtain ⟨l,m,r⟩ := (family_mem _).mp h
    have eq := unique_length (length_ok σ t _ m).2 sm r here
    rw [eq,length_mem] at m
    omega
  intro h
  exact (family_mem _).mpr ⟨_,(length_mem σ t b).mpr (by omega),here⟩

lemma literal (σ : Order n) (f : Labels n) :
    placements σ f = arrange (marked f) (colors σ f) := by
  ext q
  rw [mem_arrange,placements,mem_filter]
  constructor
  · rintro ⟨_,h⟩
    refine ⟨fun j e => ?_,fun j _ => (palette_iff _ _ _ _).mpr (h j)⟩
    have u := h j
    simp [rank,e] at u
  rintro ⟨de,sel⟩
  refine ⟨mem_univ _,fun j => ?_⟩
  by_cases pos : 0 < (f j).val
  · exact (palette_iff _ _ _ _).mp (sel j (mem_filter.mpr ⟨mem_univ _,pos⟩))
  rw [rank_ne σ (de j)]
  omega
end ToeplitzLevels.Wide

namespace ToeplitzLevels.Triple
open Finset
variable {n : ℕ} {a b : Fin n} {σ : Equiv.Perm (Fin n)}

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → ℕ
def allowed (σ : Equiv.Perm (Fin n)) (t : Fin n) := univ.filter fun i => t ≤ σ i

def box (F : Tensor n) (σ : Equiv.Perm (Fin n)) (t u v : Fin n) :=
  ∑ i ∈ allowed σ t, ∑ j ∈ allowed σ u, ∑ k ∈ allowed σ v, F i j k

structure Symmetric (F : Tensor n) : Prop where
  xy : ∀ i j k, F i j k = F j i k
  yz : ∀ i j k, F i j k = F i k j

structure Up (F : Tensor n) (a b : Fin n) : Prop where
  one : ∀ j k, j ≠ a → j ≠ b → k ≠ a → k ≠ b → F b j k ≤ F a j k
  two : ∀ k, k ≠ a → k ≠ b → F b b k ≤ F a a k
  three : F b b b ≤ F a a a
  mixed : F b b a ≤ F a a b

lemma lift (t : Fin n) (ab : a < b) (inv : σ b < σ a) {P Q : Fin n → ℕ}
    (outside : ∀ j, j ≠ a → j ≠ b → P j ≤ Q j)
    (single : P b ≤ Q a) (both : P a + P b ≤ Q a + Q b) :
    ∑ i ∈ allowed (σ * Equiv.swap a b) t, P i ≤ ∑ i ∈ allowed σ t, Q i := by
  let R := (univ.erase a).erase b
  have split (σ : Equiv.Perm (Fin n)) (G : Fin n → ℕ) :
      ∑ i ∈ allowed σ t, G i =
      ((if t ≤ σ a then G a else 0) + (if t ≤ σ b then G b else 0)) +
      ∑ i ∈ R, if t ≤ σ i then G i else 0 := by
    rw [allowed,sum_filter,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _
      (show b ∈ univ.erase a by simp [ab.ne']),add_assoc]
  rw [split,split]
  apply Nat.add_le_add
  · simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    split_ifs <;> omega
  apply sum_le_sum
  intro i hi
  obtain ⟨hb,r⟩ := mem_erase.mp hi
  have ha := (mem_erase.mp r).1
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne ha hb]
  split
  · exact outside i ha hb
  · exact le_rfl

variable {F : Tensor n}

lemma slice (ab : a < b) (inv : σ b < σ a) (u v : Fin n)
    {G H : Fin n → Fin n → ℕ}
    (oo : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → G i j ≤ H i j)
    (ox : ∀ i, i ≠ a → i ≠ b → G i b ≤ H i a)
    (ob : ∀ i, i ≠ a → i ≠ b → G i a + G i b ≤ H i a + H i b)
    (xo : ∀ i, i ≠ a → i ≠ b → G b i ≤ H a i)
    (xx : G b b ≤ H a a)
    (xb : G b a + G b b ≤ H a a + H a b)
    (bo : ∀ i, i ≠ a → i ≠ b → G a i + G b i ≤ H a i + H b i)
    (bx : G a b + G b b ≤ H a a + H b a)
    (bb : G a a + G b a + (G a b + G b b) ≤ H a a + H b a + (H a b + H b b)) :
    ∑ i ∈ allowed (σ * Equiv.swap a b) u, ∑ j ∈ allowed (σ * Equiv.swap a b) v, G i j ≤
    ∑ i ∈ allowed σ u, ∑ j ∈ allowed σ v, H i j := by
  apply lift u ab inv
  · intro i ia ib
    exact lift v ab inv (fun j => oo i j ia ib) (ox i ia ib) (ob i ia ib)
  · exact lift v ab inv xo xx xb
  · rw [← sum_add_distrib,← sum_add_distrib]
    exact lift v ab inv bo bx bb

lemma all_at_once (ab : a < b) (inv : σ b < σ a) (s : Symmetric F) (h : Up F a b)
    (t u v : Fin n) : box F (σ * Equiv.swap a b) t u v ≤ box F σ t u v := by
  have second (x j : Fin n) (xa : x ≠ a) (xb : x ≠ b) (ja : j ≠ a) (jb : j ≠ b) :
      F x b j ≤ F x a j := by
    rw [s.xy x b,s.xy x a];exact h.one x j xa xb ja jb
  have third (x j : Fin n) (xa : x ≠ a) (xb : x ≠ b) (ja : j ≠ a) (jb : j ≠ b) :
      F x j b ≤ F x j a := by
    rw [s.yz x j b,s.yz x j a];exact second x j xa xb ja jb
  unfold box
  apply lift t ab inv
  · intro x xa xb
    apply slice ab inv u v
    · exact fun _ _ _ _ _ _ => le_rfl
    · exact fun j => third x j xa xb
    · exact fun _ _ _ => le_rfl
    · exact fun j => second x j xa xb
    · rw [s.xy x b b,s.yz b x b,s.xy x a a,s.yz a x a]
      exact h.two x xa xb
    · have e := h.two x xa xb
      rw [s.yz x b a,s.xy x b b,s.yz b x b,s.xy x a a,s.yz a x a]
      omega
    · exact fun _ _ _ => le_rfl
    · have e := h.two x xa xb
      rw [s.yz x b a,s.xy x b b,s.yz b x b,s.xy x a a,s.yz a x a]
      omega
    · exact le_rfl
  · apply slice ab inv u v
    · exact h.one
    · intro j ja jb;rw [s.yz b j b,s.yz a j a];exact h.two j ja jb
    · intro j ja jb
      have e := h.two j ja jb
      rw [s.yz b j a,s.yz b j b,s.yz a j a,s.yz a j b,s.xy b a j]
      omega
    · exact h.two
    · exact h.three
    · exact (Nat.add_le_add h.mixed h.three).trans (le_of_eq (add_comm _ _))
    · intro j ja jb;have e := h.two j ja jb;rw [s.xy b a j];omega
    · rw [s.yz b a b,s.yz a b a]
      exact (Nat.add_le_add h.mixed h.three).trans (le_of_eq (add_comm _ _))
    · have e := h.three
      have q := h.mixed
      rw [s.xy b a a,s.yz a b a,s.yz b a b,s.xy a b b,s.yz b a b]
      omega
  · simp only [← sum_add_distrib]
    apply slice ab inv u v
    · exact fun _ _ _ _ _ _ => le_rfl
    · intro i ia ib
      have e := h.two i ia ib
      rw [s.yz a i b,s.yz b i b,s.yz a i a,s.yz b i a,s.xy b a i]
      omega
    · exact fun _ _ _ => le_rfl
    · intro i ia ib;have e := h.two i ia ib;rw [s.xy b a i];omega
    · have e := h.three
      have q := h.mixed
      rw [s.xy a b b,s.yz b a b,s.xy b a a,s.yz a b a]
      omega
    · have e := h.three
      have q := h.mixed
      rw [s.xy a b b,s.yz b a b,s.xy b a a,s.yz a b a]
      omega
    · exact fun _ _ _ => le_rfl
    · have e := h.three
      have q := h.mixed
      rw [s.xy a b b,s.yz b a b,s.xy b a a,s.yz a b a]
      omega
    · exact le_rfl
end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple
open Finset Wide
variable {n : ℕ} [NeZero n] {a b c : V (n+1)}

def index (q : Pack (n+1)) (j : V (n+1)) : Fin n :=
  ⟨(q.1 j).val-(q.2 j).val+((q.2 j).val-(q.1 j).val)-1,by
    have := NeZero.pos n;omega⟩

def valid (q : Pack (n+1)) := ∀ j, q.1 j ≠ q.2 j
instance (q : Pack (n+1)) : Decidable (valid q) := by unfold valid; infer_instance

def layer (a b c : V (n+1)) (x y z : Fin n) :=
  univ.filter fun q : Pack (n+1) =>
    valid q ∧ index q a = x ∧ index q b = y ∧ index q c = z

def tensor (a b c : V (n+1)) : Tensor n := fun x y z => (layer a b c x y z).card

def permute (g : Equiv.Perm (V (n+1))) (q : Pack (n+1)) : Pack (n+1) := (q.1*g,q.2*g)

lemma transport (g : Equiv.Perm (V (n+1))) (a b c : V (n+1)) (x y z : Fin n) :
    tensor a b c x y z = tensor (g a) (g b) (g c) x y z := by
  unfold tensor
  refine card_bij' (fun q _ => permute g⁻¹ q) (fun q _ => permute g q) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨_,ok,ea,eb,ec⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun j => ok (g.symm j),?_⟩
    simpa only [index,permute,Equiv.Perm.mul_apply,show ∀ j, g⁻¹ (g j) = j from g.symm_apply_apply] using And.intro ea (And.intro eb ec)
  · intro q hq
    obtain ⟨_,ok,ea,eb,ec⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _,fun j => ok (g j),ea,eb,ec⟩
  · intro q _;simp [permute,mul_assoc]
  · intro q _;simp [permute,mul_assoc]

lemma symmetry (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Symmetric (tensor a b c) := by
  constructor
  · intro x y z
    rw [transport (Equiv.swap a b) a b c,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne ac.symm bc.symm]
    unfold tensor
    congr 1
    ext q
    simp only [layer,mem_filter];tauto
  intro x y z
  rw [transport (Equiv.swap b c) a b c,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne ab ac]
  unfold tensor
  congr 1
  ext q
  simp only [layer,mem_filter];tauto

def pick (a b c : V (n+1)) (σ : Equiv.Perm (Fin n)) (t u v : Fin n) :=
  univ.filter fun q : Pack (n+1) => valid q ∧ t ≤ σ (index q a) ∧
    u ≤ σ (index q b) ∧ v ≤ σ (index q c)

theorem pick_card (a b c : V (n+1)) (σ : Equiv.Perm (Fin n)) (t u v : Fin n) :
    (pick a b c σ t u v).card = box (tensor a b c) σ t u v := by
  let f (q : Pack (n+1)) := (index q a,index q b,index q c)
  let U := allowed σ t ×ˢ (allowed σ u ×ˢ allowed σ v)
  have ok : Set.MapsTo f (pick a b c σ t u v) U := by
    intro q hq
    obtain ⟨_,_,p,r,s⟩ := mem_filter.mp hq
    change f q ∈ U
    simp only [f,U,mem_product,allowed,mem_filter,mem_univ,true_and]
    exact ⟨p,r,s⟩
  rw [card_eq_sum_card_fiberwise ok,box]
  unfold U
  rw [sum_product]
  apply sum_congr rfl
  intro x hx
  rw [sum_product]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  have p := (mem_filter.mp hx).2
  have r := (mem_filter.mp hy).2
  have s := (mem_filter.mp hz).2
  unfold tensor
  congr 1
  ext q
  simp only [f,pick,layer,mem_filter,Prod.mk.injEq,mem_univ,true_and]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨de,ea,eb,ec⟩
  rw [ea,eb,ec]
  exact ⟨⟨de,p,r,s⟩,rfl,rfl,rfl⟩
end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple
open Finset Wide
variable {n : ℕ} [NeZero n] {a b c : V (n+1)}

lemma exact_three (f : Labels n) (mk : marked f = {a,b,c}) (σ : Order n) :
    ways σ f = (pick a b c σ (f a) (f b) (f c)).card := by
  rw [ways_card,Wide.literal,mk]
  apply congrArg Finset.card
  ext q
  rw [mem_arrange,pick,mem_filter]
  have atj (de : valid q) (j : V (n+1)) :
      (q.1 j,q.2 j) ∈ colors σ f j ↔ f j ≤ σ (index q j) := by
    rw [colors,palette_iff,rank_ne σ (de j)]
    change (f j).val < (σ (index q j)).val+1 ↔ _
    omega
  constructor
  · rintro ⟨de,sel⟩
    exact ⟨mem_univ _,de,(atj de _).mp (sel a (by simp)),(atj de _).mp (sel b (by simp)),
      (atj de _).mp (sel c (by simp))⟩
  rintro ⟨_,de,hx,hy,hz⟩
  refine ⟨de,fun j hj => (atj de _).mpr ?_⟩
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl
  · exact hx
  · exact hy
  · exact hz
end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple

/-- m free positions, with p diagonal prohibitions removed. -/
def q : ℕ → ℕ → ℕ
  | m, 0 => numDerangements m
  | m, p+1 => q m p + q (m-1) p
termination_by structural _ p => p

lemma q_mono (m i : ℕ) : q m i ≤ q m (i+1) := by
  rw [q]; exact Nat.le_add_right _ _

lemma rate (m : ℕ) (hm : 4 ≤ m) : q m 3 ≤ 2*q m 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases sm : m < 6
    · have h : m = 3 ∨ m = 4 ∨ m = 5 := by omega
      rcases h with rfl|rfl|rfl <;> decide
    have low : 6*q m 0 ≤ q (m+1) 0 := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [q,q,numDerangements_add_two]
      exact Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)
    have b : q m 1 ≤ q m 2 := q_mono m 1
    have c : q m 2 ≤ q m 3 := q_mono m 2
    have aux := ih (by omega)
    have e0 : q (m+1) 1 = q (m+1) 0 + q m 0 := rfl
    have e1 : q (m+1) 2 = q (m+1) 1 + q m 1 := rfl
    have e2 : q (m+1) 3 = q (m+1) 2 + q m 2 := rfl
    linarith only [low,b,c,aux,e0,e1,e2,Nat.zero_le (q m 0)]

/-- Four counts indexed by the number of open directed paths. -/
structure Counts where
  z : ℕ
  p : ℕ
  t : ℕ
  d : ℕ
  deriving DecidableEq, Repr

namespace Counts
def total (x : Counts) := x.z+x.p+x.t+x.d
def ge1 (x : Counts) := x.p+x.t+x.d
def ge2 (x : Counts) := x.t+x.d
def above (x y : Counts) : Prop :=
  x.total ≤ y.total ∧ x.total+x.ge1 ≤ y.total+y.ge1 ∧
  x.total+x.ge2 ≤ y.total+y.ge2 ∧ x.total+x.d ≤ y.total+y.d

def score (m : ℕ) (x : Counts) := q m 0*x.z+q m 1*x.p+q m 2*x.t+q m 3*x.d

lemma split (m : ℕ) (hm : 4 ≤ m) (x : Counts) :
    score m x = (2*q m 0-q m 3)*x.total +
    (q m 1-q m 0)*(x.total+x.ge1) + (q m 2-q m 1)*(x.total+x.ge2) +
    (q m 3-q m 2)*(x.total+x.d) := by
  have a := Nat.sub_add_cancel (rate m hm)
  have b := Nat.sub_add_cancel (q_mono m 0)
  have c := Nat.sub_add_cancel (q_mono m 1)
  have d := Nat.sub_add_cancel (q_mono m 2)
  have A := congrArg (· * x.total) a
  have B := congrArg (· * (x.total+x.ge1)) b
  have C := congrArg (· * (x.total+x.ge2)) c
  have D := congrArg (· * (x.total+x.d)) d
  unfold score total ge1 ge2 at *
  linarith only [A,B,C,D]

theorem sufficient {x y : Counts} (m : ℕ) (hm : 4 ≤ m) (h : above x y) :
    score m x ≤ score m y := by
  rw [split m hm x,split m hm y]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h.1)
    (Nat.mul_le_mul_left _ h.2.1)) (Nat.mul_le_mul_left _ h.2.2.1)) (Nat.mul_le_mul_left _ h.2.2.2)

end Counts
end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple
open Finset
variable {α : Type} [DecidableEq α] [Fintype α]

def fixed (p : Equiv.Perm α) := univ.filter (fun x => p x = x)
def holes (U : Finset α) :=
  univ.filter (fun p : Equiv.Perm α => fixed p ⊆ U)

lemma exact_fixed (S : Finset α) :
    (univ.filter (fun p : Equiv.Perm α => fixed p = S)).card =
    numDerangements (Fintype.card α-S.card) := by
  let g := derangements.subtypeEquiv (fun x => x ∉ S)
  have size : Fintype.card {x : α // x ∉ S} = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl,Fintype.card_coe]
  rw [← size,← card_derangements_eq_numDerangements,Fintype.card_congr g,
    ← Fintype.card_coe (univ.filter _)]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  simp only [mem_filter,mem_univ,true_and,Finset.ext_iff,fixed,not_not,
    Function.mem_fixedPoints_iff]
  exact forall_congr' fun j => Iff.comm

omit [Fintype α] in
lemma total_fixed (m : ℕ) (U : Finset α) :
    ∑ S ∈ U.powerset, numDerangements (m-S.card) = q m U.card := by
  induction U using Finset.induction_on generalizing m with
  | empty => simp [q]
  | @insert x U hx ih =>
    rw [card_insert_of_notMem hx,sum_powerset_insert hx,ih,q]
    congr 1
    rw [← ih]
    exact sum_congr rfl fun S hS => by
      have ne : x ∉ S := fun h => hx (mem_powerset.mp hS h)
      rw [card_insert_of_notMem ne,Nat.sub_sub,add_comm 1]

theorem holes_card (U : Finset α) : (holes U).card = q (Fintype.card α) U.card := by
  have maps : Set.MapsTo (fixed (α:=α)) (holes U) (↑U.powerset : Set (Finset α)) := by
    intro p h
    change fixed p ∈ U.powerset
    exact mem_powerset.mpr (mem_filter.mp h).2
  rw [card_eq_sum_card_fiberwise maps,← total_fixed]
  apply sum_congr rfl
  intro S hS
  rw [← exact_fixed S]
  apply congrArg Finset.card
  ext p
  simp only [holes,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨by rw [e];exact mem_powerset.mp hS,e⟩⟩

end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple
open Finset Equiv Equiv.Perm
variable {α : Type} [DecidableEq α] [Fintype α] {S : Finset α} {b : α → α}

omit [Fintype α] in
lemma pad (hi : Set.InjOn b S) :
    ∃ π : Perm α, (∀ i ∈ S, π i = b i) ∧ (∀ i ∉ S, i ∉ S.image b → π i = i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨π,fit,free⟩ := ih (hi.mono (by intro i h; exact mem_insert_of_mem h))
    refine ⟨Equiv.swap (π x) (b x) * π,?_,?_⟩
    · intro i h
      rw [Perm.mul_apply]
      rcases mem_insert.mp h with e|e
      · rw [e,Equiv.swap_apply_left]
      have ix : i ≠ x := fun f => hx (f ▸ e)
      have ne : π i ≠ b x := by
        rw [fit i e]
        exact fun f => ix (hi h (mem_insert_self _ _) f)
      rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne ix) ne,fit i e]
    intro i hn hm
    simp only [image_insert,mem_insert,not_or] at hn hm
    have e := free i hn.2 hm.2
    rw [Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne (π.injective.ne hn.1)
      (show π i ≠ b x by rw [e];exact hm.1),e]

abbrev Free (S : Finset α) := {i : α // i ∉ S}

def extend (S : Finset α) (π : Perm α) (σ : Perm (Free S)) := π * ofSubtype σ

def extensions (S : Finset α) (b : α → α) := univ.filter (fun π : Perm α => ∀ i ∈ S, π i = b i)
def derExt (S : Finset α) (b : α → α) := (extensions S b).filter (fun π => ∀ x, π x ≠ x)

omit [Fintype α] in
lemma extend_inj (S : Finset α) (π : Perm α) : Function.Injective (extend S π) := by
  intro u v e
  apply ofSubtype_injective
  exact mul_left_cancel e

lemma extend_mem {π : Perm α} (fit : ∀ i ∈ S, π i = b i) (σ : Perm (Free S)) :
    extend S π σ ∈ extensions S b := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun j hj => ?_⟩
  rw [extend,Perm.mul_apply,ofSubtype_apply_of_not_mem (p:=fun x => x ∉ S) σ (a:=j) (not_not.mpr hj),fit j hj]

lemma onto {π ρ : Perm α} (fit : ∀ i ∈ S, π i = b i) (h : ρ ∈ extensions S b) :
    ∃ σ, extend S π σ = ρ := by
  have ran : π⁻¹ * ρ ∈ (ofSubtype : Perm (Free S) →* Perm α).range := by
    apply mem_range_ofSubtype_iff.mpr
    intro x hx
    change x ∉ S
    intro mem
    apply (mem_support.mp hx)
    rw [Perm.mul_apply,(mem_filter.mp h).2 x mem,← fit x mem]
    exact π.symm_apply_apply _
  obtain ⟨σ,e⟩ := ran
  exact ⟨σ,by rw [extend,e,mul_inv_cancel_left]⟩

lemma free_size (S : Finset α) : Fintype.card (Free S) = Fintype.card α-S.card := by
  unfold Free
  rw [Fintype.card_subtype_compl,Fintype.card_coe]

theorem extensions_card (hi : Set.InjOn b S) :
    (extensions S b).card = Nat.factorial (Fintype.card α-S.card) := by
  obtain ⟨π,fit,_⟩ := pad hi
  have eq : univ.image (extend S π) = extensions S b := by
    ext ρ
    simp only [mem_image,mem_univ,true_and]
    exact ⟨by rintro ⟨σ,rfl⟩;exact extend_mem fit _,onto fit⟩
  rw [← eq,card_image_of_injective _ (extend_inj _ _),card_univ,
    Fintype.card_perm,free_size]

end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple
open Finset Equiv Equiv.Perm
variable {α : Type} [DecidableEq α] [Fintype α] {S : Finset α} {b : α → α}

def endpoints (S : Finset α) (b : α → α) : Finset (Free S) :=
  univ.filter (fun i : Free S => i.val ∈ S.image b)

lemma endpoints_card (S : Finset α) (b : α → α) :
    (endpoints S b).card = (S.image b \ S).card := by
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hi).2,i.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨h,g⟩ := mem_sdiff.mp hx
    exact ⟨⟨x,g⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

omit [Fintype α] in
lemma free_fixed {π : Perm α} (fit : ∀ i ∈ S, π i = b i)
    (free : ∀ i ∉ S, i ∉ S.image b → π i = i) (σ : Perm (Free S)) (x : Free S) :
    extend S π σ x = x.val ↔ σ x = x ∧ x.val ∉ S.image b := by
  rw [extend,Perm.mul_apply,ofSubtype_apply_coe]
  constructor
  · intro h
    have ne : x.val ∉ S.image b := by
      intro hx
      obtain ⟨j,hj,e⟩ := mem_image.mp hx
      have eq := π.injective (h.trans (e.symm.trans (fit j hj).symm))
      exact (σ x).property (eq.symm ▸ hj)
    exact ⟨Subtype.ext (π.injective (h.trans (free x x.property ne).symm)),ne⟩
  rintro ⟨e,ne⟩
  rw [e,free _ x.property ne]

lemma good_iff {π : Perm α} (fit : ∀ i ∈ S, π i = b i)
    (free : ∀ i ∉ S, i ∉ S.image b → π i = i)
    (ok : ∀ i ∈ S, b i ≠ i) (σ : Perm (Free S)) :
    extend S π σ ∈ derExt S b ↔ σ ∈ holes (endpoints S b) := by
  rw [derExt,mem_filter,holes,mem_filter]
  constructor
  · rintro ⟨_,de⟩
    refine ⟨mem_univ _,?_⟩
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra h
    exact de x ((free_fixed fit free σ x).mpr ⟨(mem_filter.mp hx).2,h⟩)
  rintro ⟨_,can⟩
  have sel := extend_mem fit σ
  refine ⟨sel,?_⟩
  intro i e
  by_cases h : i ∈ S
  · exact ok i h (((mem_filter.mp sel).2 i h).symm.trans e)
  let x : Free S := ⟨i,h⟩
  obtain ⟨eq,ne⟩ := (free_fixed fit free σ x).mp e
  exact ne (mem_filter.mp (can (mem_filter.mpr ⟨mem_univ _,eq⟩ : x ∈ fixed σ))).2

theorem der_card (hi : Set.InjOn b S) (ok : ∀ i ∈ S, b i ≠ i) :
    (derExt S b).card = q (Fintype.card α-S.card) (S.image b \ S).card := by
  obtain ⟨π,fit,free⟩ := pad hi
  have e : (holes (endpoints S b)).image (extend S π) = derExt S b := by
    ext ρ
    rw [mem_image]
    constructor
    · rintro ⟨σ,h,rfl⟩
      exact (good_iff fit free ok σ).mpr h
    intro hρ
    obtain ⟨σ,rfl⟩ := onto fit (mem_filter.mp hρ).1
    exact ⟨σ,(good_iff fit free ok σ).mp hρ,rfl⟩
  rw [← e,card_image_of_injective _ (extend_inj _ _),holes_card,free_size,endpoints_card]

end ToeplitzLevels.Triple

/-! Exact completion count for prescribed labelled entries, independently
of how the intervening chains are arranged. -/
namespace ToeplitzLevels.Triple
open Finset Wide Equiv
variable {N : ℕ} {S : Finset (V N)} {p : Word N}

structure Legal (S : Finset (V N)) (p : Word N) : Prop where
  rows : Set.InjOn (row p) S
  cols : Set.InjOn (col p) S
  noLoop : ∀ i ∈ S, row p i ≠ col p i

lemma legal_of_full (h : (full S p).Nonempty) : Legal S p := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨de,fix⟩ := (mem_full _).mp hr
  constructor
  · intro j hj i hi e
    rw [row,row,← fix _ hj,← fix _ hi] at e
    exact r.1.injective e
  · intro j hj i hi e
    rw [col,col,← fix _ hj,← fix _ hi] at e
    exact r.2.injective e
  intro j hj
  rw [row,col,← fix _ hj]
  exact de j

lemma extensions_iff {α : Type} [DecidableEq α] [Fintype α] {S : Finset α} {b : α → α}
    {π : Perm α} : π ∈ extensions S b ↔ ∀ i ∈ S, π i = b i := by simp [extensions]
lemma derExt_iff {α : Type} [DecidableEq α] [Fintype α] {S : Finset α} {b : α → α}
    {π : Perm α} : π ∈ derExt S b ↔ (∀ i ∈ S, π i = b i) ∧ ∀ x, π x ≠ x := by
  simp [derExt,extensions_iff]

lemma convert_card (b : V N → V N) (e : ∀ j ∈ S, b (row p j) = col p j) :
    (full S p).card = (extensions S (row p)).card * (derExt (S.image (row p)) b).card := by
  rw [← card_product]
  let g (r : Pack N) := (r.1,r.2*r.1⁻¹)
  let f (r : Pack N) := (r.1,r.2*r.1)
  refine card_bij' (fun r _ => g r) (fun r _ => f r) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨de,fix⟩ := (mem_full _).mp hr
    apply mem_product.mpr
    refine ⟨extensions_iff.mpr (fun j hj => congrArg Prod.fst (fix _ hj)),
      derExt_iff.mpr ⟨?_,?_⟩⟩
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      change r.2 (r.1.symm (row p j)) = _
      rw [e j hj,row,col,← fix _ hj]
      simp
    · intro u
      change r.2 (r.1.symm u) ≠ u
      exact fun he => de (r.1.symm u) ((r.1.apply_symm_apply _).trans he.symm)
  · intro r hr
    obtain ⟨hx,hy⟩ := mem_product.mp hr
    obtain ⟨he,de⟩ := derExt_iff.mp hy
    apply (mem_full _).mpr
    refine ⟨fun j => (de (r.1 j)).symm,?_⟩
    intro j hj
    change (r.1 j,r.2 (r.1 j)) = p j
    rw [(extensions_iff.mp hx) j hj,
      he _ (mem_image_of_mem _ hj),e j hj]
    rfl
  · intro r _;simp [g,f,mul_assoc]
  · intro r _;simp [g,f,mul_assoc]

theorem complete_count (h : Legal S p) :
    (full S p).card = Nat.factorial (N-S.card) *
      q (N-S.card) (S.image (col p) \ S.image (row p)).card := by
  obtain ⟨ρ,fit,_⟩ := pad h.rows
  let b := fun u => col p (ρ.symm u)
  have e (j) (hj : j ∈ S) : b (row p j) = col p j := by
    rw [← fit j hj];simp [b]
  have bi : Set.InjOn b (S.image (row p)) := by
    intro i hi j hj eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [e x hx,e y hy] at eq
    exact congrArg (row p) (h.cols hx hy eq)
  have ok : ∀ i ∈ S.image (row p), b i ≠ i := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [e x hx]
    exact (h.noLoop x hx).symm
  have eq : (S.image (row p)).image b = S.image (col p) := by
    rw [image_image]
    exact image_congr (fun j hj => e j hj)
  rw [convert_card b e,extensions_card h.rows,der_card bi ok,eq,
    card_image_of_injOn h.rows,Fintype.card_fin]

end ToeplitzLevels.Triple

/-! Partial placements grouped by the number of open paths. -/
namespace ToeplitzLevels.Triple
open Finset Wide
open scoped Classical
variable {N : ℕ}

def paths (S : Finset (V N)) (p : Word N) :=
  (S.image (col p) \ S.image (row p)).card

lemma paths_bound (S : Finset (V N)) (p : Word N) : paths S p ≤ S.card :=
  (card_le_card sdiff_subset).trans card_image_le

noncomputable def rooks (S : Finset (V N)) (B : Masks N) (d : Point N) :=
  (base S B d).filter (Legal S)

noncomputable def profile (S : Finset (V N)) (B : Masks N) (d : Point N) (k : ℕ) :=
  ((rooks S B d).filter (fun p => paths S p = k)).card

lemma restricted (S : Finset (V N)) (B : Masks N) (d : Point N) :
    (arrange S B).card = ∑ p ∈ rooks S B d, (full S p).card := by
  have maps : Set.MapsTo (record S d) (arrange S B) (rooks S B d) := by
    intro r hr
    obtain ⟨de,sel⟩ := (mem_arrange _).mp hr
    change record S d r ∈ rooks S B d
    rw [rooks,mem_filter,mem_base]
    refine ⟨⟨fun j hj => ?_,fun j hj => if_neg hj⟩,legal_of_full ⟨r,?_⟩⟩
    · rw [record,if_pos hj]; exact sel j hj
    exact (mem_full _).mpr ⟨de,fun j hj => (if_pos hj).symm⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro p hp
  obtain ⟨sel,out⟩ := (mem_base p).mp (mem_filter.mp hp).1
  apply congrArg Finset.card
  ext r
  rw [mem_filter,mem_arrange,mem_full]
  constructor
  · rintro ⟨⟨de,_⟩,e⟩
    exact ⟨de,fun j hj => by rw [← e,record,if_pos hj]⟩
  rintro ⟨de,h⟩
  refine ⟨⟨de,fun j hj => by rw [h _ hj];exact sel _ hj⟩,?_⟩
  funext j
  by_cases hj : j ∈ S
  · rw [record,if_pos hj,h _ hj]
  rw [record,if_neg hj,out _ hj]

theorem profile_sum (S : Finset (V N)) (B : Masks N) (d : Point N) :
    (arrange S B).card = Nat.factorial (N-S.card) *
      ∑ k ∈ range (S.card+1), q (N-S.card) k * profile S B d k := by
  have maps : Set.MapsTo (paths S) (rooks S B d) (↑(range (S.card+1)) : Set ℕ) := by
    intro p _
    change paths S p ∈ range _
    exact mem_range.mpr (Nat.lt_succ_of_le (paths_bound _ _))
  rw [restricted S B d,← sum_fiberwise_of_maps_to maps,mul_sum]
  apply sum_congr rfl
  intro k _
  unfold profile
  let U := (rooks S B d).filter (fun p => paths S p = k)
  have f (p : Word N) (hp : p ∈ U) :
      (full S p).card = Nat.factorial (N-S.card) * q (N-S.card) k := by
    obtain ⟨hr,he⟩ := mem_filter.mp hp
    rw [complete_count (mem_filter.mp hr).2,← he];rfl
  rw [sum_const_nat f]
  ac_rfl

noncomputable def atThree (S : Finset (V N)) (B : Masks N) (d : Point N) : Counts :=
  ⟨profile S B d 0,profile S B d 1,profile S B d 2,profile S B d 3⟩

theorem three_count (S : Finset (V N)) (B : Masks N) (d : Point N) (h : S.card = 3) :
    (arrange S B).card = Nat.factorial (N-3) * Counts.score (N-3) (atThree S B d) := by
  rw [profile_sum S B d,h]
  simp only [sum_range_succ,sum_range_zero,zero_add,Counts.score,atThree]

end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple
open Finset Wide
variable {n : ℕ} [NeZero n] {a b c : V (n+1)}

def tripleMask (a b : V (n+1)) (x y z : Fin n) : Masks (n+1) :=
  fun i => band (n+1) (n-(if i = a then x else if i = b then y else z).val)

noncomputable def vector (a b c : V (n+1)) (x y z : Fin n) :=
  atThree {a,b,c} (tripleMask a b x y z) (a,a)

lemma index_band (r : Pack (n+1)) (de : valid r) (j : V (n+1)) (x : Fin n) :
    (r.1 j,r.2 j) ∈ band (n+1) (n-x.val) ↔ index r j = x := by
  have ne := Fin.val_injective.ne (de j)
  rw [band,mem_filter,Fin.ext_iff]
  simp only [mem_univ,true_and,index]
  omega

lemma to_arrange (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (x y z : Fin n) :
    layer a b c x y z = arrange {a,b,c} (tripleMask a b x y z) := by
  ext r
  rw [layer,mem_filter,mem_arrange]
  by_cases de : valid r
  · have e := index_band r de
    change _ ↔ valid r ∧ _
    simp [tripleMask,ab.symm,ac.symm,bc.symm,e]
  change _ ↔ valid r ∧ _
  simp [de]

theorem tensor_exact (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (x y z : Fin n) :
    tensor a b c x y z = Nat.factorial (n+1-3) *
      Counts.score (n+1-3) (vector a b c x y z) := by
  rw [tensor,to_arrange ab ac bc]
  exact three_count _ _ _ (by simp [ab,ac,bc])

structure ProfileOrder (a b c : V (n+1)) (i j : Fin n) : Prop where
  one : ∀ x y, x ≠ i → x ≠ j → y ≠ i → y ≠ j →
    Counts.above (vector a b c j x y) (vector a b c i x y)
  two : ∀ y, y ≠ i → y ≠ j → Counts.above (vector a b c j j y) (vector a b c i i y)
  three : Counts.above (vector a b c j j j) (vector a b c i i i)
  mixed : Counts.above (vector a b c j j i) (vector a b c i i j)

theorem from_profile (hn : 6 ≤ n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {i j : Fin n} (h : ProfileOrder a b c i j) : Up (tensor a b c) i j := by
  have step {x y z r s t : Fin n} (le : Counts.above (vector a b c x y z) (vector a b c r s t)) :
      tensor a b c x y z ≤ tensor a b c r s t := by
    rw [tensor_exact ab ac bc,tensor_exact ab ac bc]
    exact Nat.mul_le_mul_left _ (Counts.sufficient _ (by omega) le)
  exact ⟨fun x y p q r s => step (h.one _ _ p q r s),fun y p q => step (h.two _ p q),
    step h.three,step h.mixed⟩

end ToeplitzLevels.Triple

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

/-- Endpoints, in increasing order for the unoriented edges. -/
abbrev Edge := ℕ × ℕ

def dot (i j : ℕ) : ℤ := if i=j then 1 else 0
def meets (e : Edge) (i : ℕ) : ℤ := dot e.1 i + dot e.2 i
def share (e f : Edge) : ℤ := meets f e.1 + meets f e.2
def same (e f : Edge) : ℤ := dot e.1 f.1 * dot e.2 f.2
def star (e f g : Edge) : ℤ :=
  meets f e.1 * meets g e.1 + meets f e.2 * meets g e.2
def bridge (e f g : Edge) : ℤ :=
  meets f e.1 * meets g e.2 + meets f e.2 * meets g e.1
def triangle (e f g : Edge) : ℤ :=
  dot e.1 f.1 * dot f.2 g.1 * dot g.2 e.2 +
  dot e.1 g.1 * dot g.2 f.1 * dot f.2 e.2

def cyc (h : Edge → Edge → Edge → ℤ) (e f g : Edge) :=
  h e f g + h f g e + h g e f

def pieces (k : ℕ) (u H E L S G V K : ℤ) : ℤ :=
  if k=0 then 2*G
  else if k=1 then 2*(2*E + L - 3*G - 4*V + 12*K)
  else if k=2 then 4*(H - 2*E - 2*L - 3*S + 3*G + 5*V - 12*K)
  else 8*(u - H + E + L + 2*S - G - 2*V + 4*K)

def features (k : ℕ) (e f g : Edge) : ℤ :=
  pieces k 1 (cyc (fun _ x y => share x y) e f g)
    (cyc (fun _ x y => same x y) e f g)
    (cyc bridge e f g) (star e f g) (cyc triangle e f g)
    (cyc (fun x y z => same y z * share x y) e f g)
    (same e f * same e g)

def missing (i : ℕ) (e f g : Edge) : ℕ :=
  if i = e.1 ∨ i = f.1 ∨ i = g.1 then 0 else 1
def paths3 (e f g : Edge) : ℕ :=
  missing e.2 e f g + missing f.2 e f g + missing g.2 e f g
def ok3 (e f g : Edge) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ g.1 ∧ f.1 ≠ g.1 ∧ e.2 ≠ f.2 ∧ e.2 ≠ g.2 ∧ f.2 ≠ g.2
instance (e f g : Edge) : Decidable (ok3 e f g) := by unfold ok3; infer_instance

def valid3 (k : ℕ) (e f g : Edge) : ℤ :=
  if ok3 e f g ∧ paths3 e f g = k then 1 else 0

def eight (k : ℕ) (e f g : Edge) : ℤ :=
  valid3 k e f g + valid3 k e f g.swap +
  (valid3 k e f.swap g + valid3 k e f.swap g.swap) +
  (valid3 k e.swap f g + valid3 k e.swap f g.swap +
    (valid3 k e.swap f.swap g + valid3 k e.swap f.swap g.swap))

def segment (N a i : ℕ) : Edge := (i,i+(N-a))

lemma proper (ha : a < N) (i : ℕ) : (segment N a i).1 < (segment N a i).2 := by
  simp only [segment]; omega

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

variable {α : Type} {p q : α → ℕ}

lemma rename (hp : Function.Injective p) (hq : Function.Injective q)
    (i j r s u v : α) (k : ℕ) :
    (eight k (p i,p j) (p r,p s) (p u,p v) = features k (p i,p j) (p r,p s) (p u,p v)) ↔
    (eight k (q i,q j) (q r,q s) (q u,q v) = features k (q i,q j) (q r,q s) (q u,q v)) := by
  classical
  simp only [eight,valid3,ok3,Prod.swap,paths3,missing,features,cyc,share,same,triangle,bridge,
    meets,star,dot,ne_eq,hp.eq_iff,hq.eq_iff]

def TestSix : Prop :=
  ∀ i j r s u v : Fin 6, i.val < j.val → r.val < s.val → u.val < v.val → ∀ k : Fin 4,
    eight k (i.val,j.val) (r.val,s.val) (u.val,v.val) =
      features k (i.val,j.val) (r.val,s.val) (u.val,v.val)

theorem reduce (h : TestSix) {e f g : Edge}
    (he : e.1 < e.2) (hf : f.1 < f.2) (hg : g.1 < g.2) (hk : k < 4) :
    eight k e f g = features k e f g := by
  let A : Finset ℕ := {e.1,e.2,f.1,f.2,g.1,g.2}
  have sz : A.card ≤ 6 := by
    unfold A
    repeat (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp
  let f₀ := (A.orderIsoOfFin rfl).symm
  let p : A → Fin 6 := fun i => Fin.castLE sz (f₀ i)
  have st : StrictMono (fun i => (p i).val) :=
    fun _ _ lt => f₀.strictMono lt
  let i : A := ⟨e.1,by simp [A]⟩
  let j : A := ⟨e.2,by simp [A]⟩
  let r : A := ⟨f.1,by simp [A]⟩
  let s : A := ⟨f.2,by simp [A]⟩
  let u : A := ⟨g.1,by simp [A]⟩
  let v : A := ⟨g.2,by simp [A]⟩
  exact (rename st.injective (q:=fun x : A => x.val) Subtype.val_injective i j r s u v k).mp
    (h (p i) (p j) (p r) (p s) (p u) (p v)
      (st (show i < j from he)) (st (show r < s from hf)) (st (show u < v from hg)) ⟨k,hk⟩)

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 24000000 in
theorem testSix : TestSix := by
  suffices short : ∀ i j : Fin 6, i.val < j.val → ∀ r s : Fin 6, r.val < s.val →
      ∀ u v : Fin 6, u.val < v.val → ∀ k : Fin 4,
      eight k (i.val,j.val) (r.val,s.val) (u.val,v.val) =
        features k (i.val,j.val) (r.val,s.val) (u.val,v.val) from
    fun i j r s u v ij rs uv => short i j ij r s rs u v uv
  decide +kernel

theorem pointwise {e f g : Edge} (he : e.1 < e.2) (hf : f.1 < f.2)
    (hg : g.1 < g.2) (hk : k < 4) :
    eight k e f g = features k e f g := reduce testSix he hf hg hk

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def box (l h x : ℕ) : ℤ := if l ≤ x ∧ x < h then 1 else 0

lemma interval (a l h : ℕ) :
    (∑ i ∈ range a, box l h i) = ((min a h - l : ℕ) : ℤ) := by
  have eq : (range a).filter (fun x => l ≤ x ∧ x < h) = Ico l (min a h) := by
    ext x; simp only [mem_filter,mem_range,mem_Ico]; omega
  unfold box
  rw [sum_boole,eq,Nat.card_Ico]

lemma overlap (a l h u v : ℕ) :
    (∑ i ∈ range a, box l h i * box u v i) = ((min a (min h v) - max l u : ℕ) : ℤ) := by
  rw [← interval]
  apply sum_congr rfl
  intro i _
  unfold box
  split_ifs <;> norm_num <;> omega

def powerAt (N b x : ℕ) : ℤ := box 0 b x + box (N-b) N x

lemma at_vertex (hb : b < N) (x : ℕ) :
    (∑ j ∈ range b, meets (segment N b j) x) = powerAt N b x := by
  simp only [meets,segment,sum_add_distrib,powerAt,dot]
  congr 1
  · by_cases h : x < b
    · rw [sum_eq_single_of_mem x (mem_range.mpr h)]
      · simp [box,h]
      intro i _ ne
      exact if_neg ne
    rw [show box 0 b x = 0 by simp [box,h]]
    exact sum_eq_zero fun i hi => if_neg (show i ≠ x by have := mem_range.mp hi; omega)
  have sub : ∀ i, i ∈ range b → i+(N-b)=x → N-b ≤ x ∧ x < N := by
    intro i hi _
    have := mem_range.mp hi
    omega
  by_cases h : N-b ≤ x ∧ x < N
  · rw [sum_eq_single_of_mem (x-(N-b)) (mem_range.mpr (by omega))]
    · simp [box,h,Nat.sub_add_cancel h.1]
    intro i _ ne
    exact if_neg (by omega)
  rw [show box (N-b) N x = 0 from if_neg h]
  exact sum_eq_zero fun i hi => if_neg (fun eq => h (sub i hi eq))

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def sum3 (N a b c : ℕ) (H : Edge → Edge → Edge → ℤ) :=
  ∑ i ∈ range a, ∑ j ∈ range b, ∑ l ∈ range c,
    H (segment N a i) (segment N b j) (segment N c l)

lemma rotate (N a b c : ℕ) (H : Edge → Edge → Edge → ℤ) :
    sum3 N a b c (fun e f g => H f g e) = sum3 N b c a H := by
  unfold sum3
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma cycle (N a b c : ℕ) (H : Edge → Edge → Edge → ℤ) :
    sum3 N a b c (cyc H) = sum3 N a b c H + sum3 N b c a H + sum3 N c a b H := by
  have e := rotate N a b c H
  have f := (rotate N a b c (fun x y z => H y z x)).trans (rotate N b c a H)
  rw [← e,← f]
  simp only [sum3,cyc,sum_add_distrib]

lemma sum_fixed (N a b c : ℕ) (H : Edge → Edge → ℤ) :
    sum3 N a b c (fun _ f g => H f g) =
      (a:ℤ) * ∑ j ∈ range b, ∑ l ∈ range c, H (segment N b j) (segment N c l) := by
  simp only [sum3,sum_const,card_range,nsmul_eq_mul]

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def h2 (N a b : ℕ) : ℤ := 2*((min a b:ℕ):ℤ)+2*((a+b-N:ℕ):ℤ)

def s3 (N a b c : ℕ) : ℤ :=
  2*((min a (min b c):ℕ):ℤ) + 2*((a + min b c-N:ℕ):ℤ) +
    2*((b + min c a-N:ℕ):ℤ) + 2*((c + min a b-N:ℕ):ℤ)

def l3 (N a b c : ℕ) : ℤ :=
  2*(((min b (c+a-N):ℕ):ℤ) + ((min c (b+a-N):ℕ):ℤ) +
    ((min a (min b (min c (b+c-a))):ℕ):ℤ) + ((a+b+c-2*N:ℕ):ℤ))

lemma reflect (hb : b < N) (ha : a < N) {i : ℕ} (hi : i < a) :
    powerAt N b (i+(N-a)) = powerAt N b (a-1-i) := by
  unfold powerAt box
  rw [add_comm]
  congr 1 <;> split_ifs <;> first | rfl | omega

lemma reflected (F : ℕ → ℤ) (a : ℕ) :
    (∑ i ∈ range a, F (a-1-i)) = ∑ i ∈ range a, F i := by
  apply sum_bij' (fun i _ => a-1-i) (fun i _ => a-1-i)
  · intro i hi;have := mem_range.mp hi;exact mem_range.mpr (by omega)
  · intro i hi;have := mem_range.mp hi;exact mem_range.mpr (by omega)
  · intro i hi;have := mem_range.mp hi;omega
  · intro i hi;have := mem_range.mp hi;omega
  · intros; rfl

lemma sum_power (ha : a < N) (hb : b < N) :
    2 * ∑ i ∈ range a, powerAt N b i = h2 N a b := by
  unfold powerAt h2
  rw [sum_add_distrib,interval,interval]
  omega

lemma sum_square (ha : a < N) (hb : b < N) (hc : c < N) :
    2 * ∑ i ∈ range a, powerAt N b i * powerAt N c i = s3 N a b c := by
  simp only [powerAt,add_mul,mul_add,sum_add_distrib,overlap]
  unfold s3
  have v : min a (min b N) - max 0 (N-c) = c + min a b - N := by omega
  have w : min a (min N c) - max (N-b) 0 = b + min c a - N := by omega
  have z : min a (min N N) - max (N-b) (N-c) = a + min b c - N := by omega
  rw [v,w,z]
  simp only [max_self,Nat.sub_zero]
  ring

lemma sum_cross (ha : a < N) (hb : b < N) (hc : c < N) :
    2 * ∑ i ∈ range a, powerAt N b i * powerAt N c (a-1-i) = l3 N a b c := by
  have aux : ∀ i ∈ range a, powerAt N c (a-1-i) = box (a-c) a i + box 0 (c+a-N) i := by
    intro i hi
    have := mem_range.mp hi
    unfold powerAt box
    congr 1 <;> split_ifs <;> first | rfl | omega
  rw [sum_congr rfl (fun i hi => congrArg (powerAt N b i * ·) (aux i hi))]
  simp only [powerAt,add_mul,mul_add,sum_add_distrib,overlap]
  have u : min a (min b a) - max 0 (a-c) = min a (min b (min c (b+c-a))) := by omega
  have v : min a (min b (c+a-N)) - max 0 0 = min b (c+a-N) := by omega
  have w : min a (min N a) - max (N-b) (a-c) = min c (b+a-N) := by omega
  have z : min a (min N (c+a-N)) - max (N-b) 0 = a+b+c-2*N := by omega
  rw [u,v,w,z,l3]
  ring

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

lemma share_total (ha : a < N) (hb : b < N) :
    (∑ i ∈ range a, ∑ j ∈ range b, share (segment N a i) (segment N b j)) = h2 N a b := by
  simp only [share,sum_add_distrib,at_vertex hb]
  simp only [segment]
  rw [sum_congr rfl (fun i hi => reflect hb ha (mem_range.mp hi)),
    reflected (powerAt N b),← two_mul,sum_power ha hb]

lemma neighbors (hb : b < N) (hc : c < N) (x y : ℕ) :
    (∑ j ∈ range b, ∑ l ∈ range c,
      meets (segment N b j) x * meets (segment N c l) y) = powerAt N b x * powerAt N c y := by
  rw [← at_vertex hb,← at_vertex hc,sum_mul]
  simp only [mul_sum]

lemma star_total (ha : a < N) (hb : b < N) (hc : c < N) :
    sum3 N a b c star = s3 N a b c := by
  have eq (i : ℕ) (hi : i ∈ range a) :
      powerAt N b (i+(N-a))*powerAt N c (i+(N-a)) =
      powerAt N b (a-1-i)*powerAt N c (a-1-i) := by
    rw [reflect hb ha (mem_range.mp hi),reflect hc ha (mem_range.mp hi)]
  simp only [sum3,star,sum_add_distrib,neighbors hb hc]
  simp only [segment]
  rw [sum_congr rfl eq,reflected (fun x => powerAt N b x * powerAt N c x),
    ← two_mul,sum_square ha hb hc]

lemma bridge_total (ha : a < N) (hb : b < N) (hc : c < N) :
    sum3 N a b c bridge = l3 N a b c := by
  let F (i : ℕ) := powerAt N b i * powerAt N c (a-1-i)
  have x (i : ℕ) (hi : i ∈ range a) :
      powerAt N b i*powerAt N c (i+(N-a)) = F i := by
    unfold F;rw [reflect hc ha (mem_range.mp hi)]
  have y (i : ℕ) (hi : i ∈ range a) :
      powerAt N b (i+(N-a))*powerAt N c i = F (a-1-i) := by
    have := mem_range.mp hi
    unfold F;rw [reflect hb ha this,show a-1-(a-1-i)=i by omega]
  simp only [sum3,bridge,sum_add_distrib,neighbors hb hc]
  simp only [segment]
  rw [sum_congr rfl x,sum_congr rfl y,reflected F,← two_mul]
  exact sum_cross ha hb hc

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

lemma same_at (ha : a < N) (hb : b < N) (i j : ℕ) :
    same (segment N a i) (segment N b j) = if a=b ∧ i=j then 1 else 0 := by
  change (if i=j then (1:ℤ) else 0) * (if i+(N-a)=j+(N-b) then 1 else 0) = _
  split_ifs <;> norm_num <;> omega

lemma sum_same (ha : a < N) (hb : b < N) {i : ℕ} (hi : i < a) :
    (∑ j ∈ range b, same (segment N a i) (segment N b j)) =
      if a=b then 1 else 0 := by
  by_cases eq : a=b
  · subst b
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [same_at ha ha]
    intro j _ ne
    simp [same_at ha ha,ne.symm]
  simp [same_at ha hb,eq]

theorem equal_pairs (a : ℕ) (hb : b < N) (hc : c < N) :
    sum3 N a b c (fun _ f g => same f g) = if b=c then (a:ℤ)*b else 0 := by
  rw [sum_fixed,sum_congr rfl fun _ hi => sum_same hb hc (mem_range.mp hi)]
  split <;> simp_all

theorem touching_pairs (ha : a < N) (hb : b < N) (hc : c < N) :
    sum3 N a b c (fun e f g => same f g * share e f) =
    if b=c then h2 N a b else 0 := by
  rw [← share_total ha hb]
  have at_i (i : ℕ) (j : ℕ) (hj : j ∈ range b) :
      ∑ l ∈ range c, same (segment N b j) (segment N c l) * share (segment N a i) (segment N b j) =
      (if b=c then 1 else 0) * share (segment N a i) (segment N b j) := by
    rw [← sum_mul,sum_same hb hc (mem_range.mp hj)]
  unfold sum3
  by_cases eq : b=c
  · rw [if_pos eq]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j hj
    rw [at_i i j hj,if_pos eq,one_mul]
  rw [if_neg eq]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j hj
  rw [at_i i j hj,if_neg eq,zero_mul]

theorem equal_all (ha : a < N) (hb : b < N) (hc : c < N) :
    sum3 N a b c (fun e f g => same e f * same e g) =
      if a=b ∧ a=c then (a:ℤ) else 0 := by
  unfold sum3
  have eq (i : ℕ) (hi : i ∈ range a) :
      (∑ j ∈ range b, ∑ l ∈ range c,
        same (segment N a i) (segment N b j) * same (segment N a i) (segment N c l)) =
        if a=b ∧ a=c then (1:ℤ) else 0 := by
    simp only [← mul_sum,← sum_mul,sum_same ha hb (mem_range.mp hi),sum_same ha hc (mem_range.mp hi)]
    split_ifs <;> norm_num <;> omega
  rw [sum_congr rfl eq,sum_const,card_range,nsmul_eq_mul]
  split <;> simp

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def join (e f g : Edge) : ℤ := dot e.1 f.1 * dot f.2 g.1 * dot g.2 e.2

lemma join_at (ha : a < N) (hb : b < N) (hc : c < N) (i j k : ℕ) :
    join (segment N a i) (segment N b j) (segment N c k) =
      if N+a=b+c ∧ i=j ∧ k=i+(N-b) then 1 else 0 := by
  change (if i=j then (1:ℤ) else 0) * (if j+(N-b)=k then 1 else 0) *
    (if k+(N-c)=i+(N-a) then 1 else 0) = _
  split_ifs <;> norm_num <;> omega

lemma join_sum (ha : a < N) (hb : b < N) (hc : c < N) (i : ℕ) (hi : i < a) :
    (∑ j ∈ range b, ∑ k ∈ range c,
      join (segment N a i) (segment N b j) (segment N c k)) =
    if N+a=b+c then 1 else 0 := by
  by_cases eq : N+a=b+c
  · rw [if_pos eq,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
    · rw [sum_eq_single_of_mem (i+(N-b)) (mem_range.mpr (by omega))]
      · simp [join_at ha hb hc,eq]
      intro k _ ne
      simp [join_at ha hb hc,ne]
    intro j _ ne
    simp [join_at ha hb hc,ne.symm]
  simp [join_at ha hb hc,eq]

theorem triangle_total (ha : a < N) (hb : b < N) (hc : c < N) :
    sum3 N a b c triangle = if N+a=b+c then 2*(a:ℤ) else 0 := by
  have eq (i : ℕ) (hi : i ∈ range a) :
      (∑ j ∈ range b, ∑ k ∈ range c,
        triangle (segment N a i) (segment N b j) (segment N c k)) =
        if N+a=b+c then 2 else 0 := by
    have e (x y z : Edge) : triangle x y z = join x y z + join x z y := rfl
    simp only [e,sum_add_distrib]
    rw [join_sum ha hb hc i (mem_range.mp hi),sum_comm,
      join_sum ha hc hb i (mem_range.mp hi),Nat.add_comm c b]
    split <;> norm_num
  rw [sum3,sum_congr rfl eq,sum_const,card_range,nsmul_eq_mul]
  split <;> ring

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def count3 (N a b c k : ℕ) :=
  pieces k ((a:ℤ)*b*c)
    (a*h2 N b c + b*h2 N c a + c*h2 N a b)
    ((if b=c then (a:ℤ)*b else 0) + (if c=a then (b:ℤ)*c else 0) +
      (if a=b then (c:ℤ)*a else 0))
    (l3 N a b c + l3 N b c a + l3 N c a b)
    (s3 N a b c)
    ((if N+a=b+c then 2*(a:ℤ) else 0) + (if N+b=c+a then 2*(b:ℤ) else 0) +
      (if N+c=a+b then 2*(c:ℤ) else 0))
    ((if b=c then h2 N a b else 0) + (if c=a then h2 N b c else 0) +
      (if a=b then h2 N c a else 0))
    (if a=b ∧ a=c then (a:ℤ) else 0)

def sumMetric (N a b c k : ℕ) :=
  pieces k ((a:ℤ)*b*c)
    (sum3 N a b c (cyc (fun _ x y => share x y)))
    (sum3 N a b c (cyc (fun _ x y => same x y)))
    (sum3 N a b c (cyc bridge))
    (sum3 N a b c star)
    (sum3 N a b c (cyc triangle))
    (sum3 N a b c (cyc (fun x y z => same y z * share x y)))
    (sum3 N a b c (fun e f g => same e f * same e g))

lemma linearity (N a b c k : ℕ) : sum3 N a b c (features k) = sumMetric N a b c k := by
  by_cases z : k=0
  · simp only [sumMetric,sum3,features,pieces,z,if_true,← mul_sum]
  by_cases p : k=1
  · simp only [sumMetric,sum3,features,pieces,if_neg z,if_pos p,← mul_sum,
      sum_add_distrib,sum_sub_distrib]
  by_cases t : k=2
  · simp only [sumMetric,sum3,features,pieces,if_neg z,if_neg p,if_pos t,← mul_sum,
      sum_add_distrib,sum_sub_distrib]
  simp only [sumMetric,sum3,features,pieces,if_neg z,if_neg p,if_neg t,← mul_sum,
    sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

lemma count_exact (ha : a < N) (hb : b < N) (hc : c < N) (k : ℕ) :
    sum3 N a b c (features k) = count3 N a b c k := by
  rw [linearity,sumMetric,count3]
  simp only [cycle]
  rw [equal_all ha hb hc,star_total ha hb hc,
    equal_pairs a hb hc,equal_pairs b hc ha,equal_pairs c ha hb,
    touching_pairs ha hb hc,touching_pairs hb hc ha,touching_pairs hc ha hb,
    triangle_total ha hb hc,triangle_total hb hc ha,triangle_total hc ha hb,
    bridge_total ha hb hc,bridge_total hb hc ha,bridge_total hc ha hb,
    sum_fixed,share_total hb hc,sum_fixed,share_total hc ha,sum_fixed,share_total ha hb]

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset Wide
open scoped Classical
variable {N a b c k n : ℕ} {u v w : V N} {p : Word N} {B : Masks N} {D : Point N}

def coords (z : Point N) : Edge := (z.1.val,z.2.val)

lemma three_inj (f : V N → V N) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    Set.InjOn f (↑({u,v,w} : Finset (V N))) ↔
      f u ≠ f v ∧ f u ≠ f w ∧ f v ≠ f w := by
  constructor
  · intro h
    exact ⟨fun e => uv (h (by simp) (by simp) e),fun e => uw (h (by simp) (by simp) e),
      fun e => vw (h (by simp) (by simp) e)⟩
  rintro ⟨x,y,z⟩ i hi j hj eq
  simp only [mem_coe,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | rfl | (exfalso; solve_by_elim [Ne.symm,Eq.symm])

lemma legal_iff (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (nl : ∀ i ∈ ({u,v,w} : Finset (V N)), row p i ≠ col p i) :
    Legal {u,v,w} p ↔ ok3 (coords (p u)) (coords (p v)) (coords (p w)) := by
  have eq : Legal {u,v,w} p ↔ Set.InjOn (row p) (↑({u,v,w} : Finset (V N))) ∧
      Set.InjOn (col p) (↑({u,v,w} : Finset (V N))) :=
    ⟨fun h => ⟨h.rows,h.cols⟩,fun h => ⟨h.1,h.2,nl⟩⟩
  rw [eq,three_inj _ uv uw vw,three_inj _ uv uw vw]
  simp only [row,col,ok3,coords,ne_eq,Fin.val_inj,and_assoc]

lemma path_eq (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (h : Legal {u,v,w} p) :
    paths {u,v,w} p = paths3 (coords (p u)) (coords (p v)) (coords (p w)) := by
  let S : Finset (V N) := {u,v,w}
  let T := S.image (row p)
  have ex : paths S p = ∑ i ∈ S, if col p i ∈ T then 0 else (1:ℕ) := by
    have q : (S.image (col p) \ T) = (S.image (col p)).filter (fun j => j ∉ T) := by
      ext z;simp
    change (S.image (col p) \ T).card = _
    rw [q,card_filter,sum_image h.cols]
    simp [S]
  rw [show ({u,v,w} : Finset (V N)) = S from rfl,ex]
  simp [S,T,uv,uw,vw,paths3,missing,coords,row,col,add_assoc,Fin.val_inj]

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset Wide
open scoped Classical
variable {N a b c k n : ℕ} {u v w : V N} {p : Word N} {B : Masks N} {D : Point N}

lemma band_split (ha : a < N) (F : Edge → ℤ) :
    ∑ z ∈ band N a, F (coords z) =
    ∑ i ∈ range a, (F (segment N a i) + F (segment N a i).swap) := by
  let A := univ.filter (fun z : Point N => z.1.val+(N-a) = z.2.val)
  let B := univ.filter (fun z : Point N => z.2.val+(N-a) = z.1.val)
  have ex : band N a = A ∪ B := by ext z;simp [A,B,band]
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro z h g
    have := (mem_filter.mp h).2
    have gg := (mem_filter.mp g).2
    omega
  rw [ex,sum_union dis,sum_add_distrib]
  congr 1
  · apply sum_bij (fun z _ => z.1.val)
    · intro z hz
      have := (mem_filter.mp hz).2
      exact mem_range.mpr (by omega)
    · intro z hz y hy e
      have r := (mem_filter.mp hz).2
      have s := (mem_filter.mp hy).2
      exact Prod.ext (Fin.ext e) (Fin.ext (by omega))
    · intro i hi
      have := mem_range.mp hi
      exact ⟨(⟨i,by omega⟩,⟨i+(N-a),by omega⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    · intro z hz
      simp only [coords,segment,(mem_filter.mp hz).2]
  apply sum_bij (fun z _ => z.2.val)
  · intro z hz
    have := (mem_filter.mp hz).2
    exact mem_range.mpr (by omega)
  · intro z hz y hy e
    have r := (mem_filter.mp hz).2
    have s := (mem_filter.mp hy).2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext e)
  · intro i hi
    have := mem_range.mp hi
    exact ⟨(⟨i+(N-a),by omega⟩,⟨i,by omega⟩),mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro z hz
    simp only [coords,segment,Prod.swap,(mem_filter.mp hz).2]

theorem split3 (ha : a < N) (hb : b < N) (hc : c < N) (k : ℕ) :
    (∑ e ∈ band N a, ∑ f ∈ band N b, ∑ g ∈ band N c,
      valid3 k (coords e) (coords f) (coords g)) =
    sum3 N a b c (eight k) := by
  rw [band_split ha (fun e => ∑ f ∈ band N b, ∑ g ∈ band N c, valid3 k e (coords f) (coords g))]
  unfold sum3
  apply sum_congr rfl
  intro i _
  have sub (e : Edge) : (∑ f ∈ band N b, ∑ g ∈ band N c, valid3 k e (coords f) (coords g)) =
      ∑ j ∈ range b, ∑ l ∈ range c,
        (valid3 k e (segment N b j) (segment N c l) +
          valid3 k e (segment N b j) (segment N c l).swap +
         (valid3 k e (segment N b j).swap (segment N c l) +
          valid3 k e (segment N b j).swap (segment N c l).swap)) := by
    rw [band_split hb (fun f => ∑ g ∈ band N c, valid3 k e f (coords g))]
    simp only [band_split hc (valid3 k e _),sum_add_distrib]
  rw [sub,sub]
  simp only [eight,sum_add_distrib]

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset Wide
open scoped Classical
variable {N a b c k n : ℕ} {u v w : V N} {p : Word N} {B : Masks N} {D : Point N}

lemma cartesian (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (B : Masks N) (D : Point N)
    (F : Edge → Edge → Edge → ℤ) :
    ∑ p ∈ base {u,v,w} B D, F (coords (p u)) (coords (p v)) (coords (p w)) =
      ∑ e ∈ B u, ∑ f ∈ B v, ∑ g ∈ B w, F (coords e) (coords f) (coords g) := by
  let G := fun z : Point N × Point N × Point N =>
    F (coords z.1) (coords z.2.1) (coords z.2.2)
  have ex : ∑ z ∈ (B u ×ˢ (B v ×ˢ B w)), G z =
      ∑ e ∈ B u, ∑ f ∈ B v, ∑ g ∈ B w, F (coords e) (coords f) (coords g) := by
    simp only [G,sum_product]
  rw [← ex]
  apply sum_bij (fun p _ => (p u,p v,p w))
  · intro p hp
    have h := (mem_base _).mp hp
    exact mem_product.mpr ⟨h.1 u (by simp),mem_product.mpr ⟨h.1 v (by simp),h.1 w (by simp)⟩⟩
  · intro p hp q hq he
    simp only [Prod.mk.injEq] at he
    funext j
    by_cases hj : j ∈ ({u,v,w} : Finset (V N))
    · simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact he.1
      · exact he.2.1
      exact he.2.2
    exact ((mem_base _).mp hp).2 j hj |>.trans (((mem_base _).mp hq).2 j hj).symm
  · rintro ⟨e,f,g⟩ h
    simp only [mem_product] at h
    let p : Word N := fun i => if i=u then e else if i=v then f else if i=w then g else D
    refine ⟨p,(mem_base _).mpr ⟨?_,?_⟩,?_⟩
    · intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · simpa only [p,if_true] using h.1
      · simpa [p,uv.symm] using h.2.1
      · simpa [p,uw.symm,vw.symm] using h.2.2
    · intro j hj
      simp only [mem_insert,mem_singleton,not_or] at hj
      simp [p,hj]
    simp [p,uv.symm,uw.symm,vw.symm]
  · intros; rfl

lemma exact_count (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (B : Masks N) (D : Point N)
    (nl : ∀ i ∈ ({u,v,w} : Finset (V N)), ∀ z ∈ B i, z.1 ≠ z.2) (k : ℕ) :
    (profile {u,v,w} B D k : ℤ) =
      ∑ e ∈ B u, ∑ f ∈ B v, ∑ g ∈ B w, valid3 k (coords e) (coords f) (coords g) := by
  rw [← cartesian uv uw vw B D,profile,rooks,filter_filter,← sum_boole]
  apply sum_congr rfl
  intro p hp
  have good := legal_iff (p:=p) uv uw vw (fun j hj => nl _ hj _ (((mem_base _).mp hp).1 _ hj))
  by_cases yes : Legal {u,v,w} p
  · simp only [valid3,yes,good.mp yes,true_and,path_eq uv uw vw yes]
  simp only [valid3,yes,mt good.mpr yes,false_and,if_false]

theorem formula (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ha : a < N) (hb : b < N) (hc : c < N)
    (x : B u = band N a) (y : B v = band N b) (z : B w = band N c)
    (D : Point N) (hk : k < 4) :
    (profile {u,v,w} B D k : ℤ) = sum3 N a b c (features k) := by
  have aux {a : ℕ} (h : a < N) (e : Point N) (he : e ∈ band N a) : e.1 ≠ e.2 := by
    have := (mem_filter.mp he).2
    intro eq
    rw [eq] at this
    omega
  have nl : ∀ i ∈ ({u,v,w} : Finset (V N)), ∀ z ∈ B i, z.1 ≠ z.2 := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rw [x];exact aux ha
    · rw [y];exact aux hb
    · rw [z];exact aux hc
  rw [exact_count uv uw vw B D nl,x,y,z,split3 ha hb hc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    pointwise (proper ha i) (proper hb j) (proper hc l) hk

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset Wide
open scoped Classical
variable {N a b c k n : ℕ} {u v w : V N} {p : Word N} {B : Masks N} {D : Point N}

def tally (z p t d : ℤ) (k : ℕ) :=
  z+p+t+d + (if k=0 then 0 else if k=1 then p+t+d else if k=2 then t+d else d)

def value (N a b c : ℕ) :=
  tally (count3 N a b c 0) (count3 N a b c 1) (count3 N a b c 2) (count3 N a b c 3)

def improves (N a b c x y z : ℕ) :=
  ∀ k : ℕ, k < 4 → value N a b c k ≤ value N x y z k

structure Signs (N : ℕ) : Prop where
  one : ∀ a b c, 0 < a → a+1 < N → 0 < b → b < N → 0 < c → c < N →
    b ≠ a → b ≠ a+1 → c ≠ a → c ≠ a+1 →
    improves N a b c (a+1) b c
  two : ∀ a c, 0 < a → a+1 < N → 0 < c → c < N → c ≠ a → c ≠ a+1 →
    improves N a a c (a+1) (a+1) c
  three : ∀ a, 0 < a → a+1 < N → improves N a a a (a+1) (a+1) (a+1)
  mixed : ∀ a, 0 < a → a+1 < N → improves N a a (a+1) (a+1) (a+1) a

variable {u v w : V (n+1)} {x y z i j l : Fin n}

lemma correct (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (x y z : Fin n) (k : ℕ) (hk : k < 4) :
    (profile {u,v,w} (tripleMask u v x y z) (u,u) k : ℤ) =
      count3 (n+1) (n-x.val) (n-y.val) (n-z.val) k := by
  have ha : n-x.val < n+1 := by omega
  have hb : n-y.val < n+1 := by omega
  have hc : n-z.val < n+1 := by omega
  rw [← count_exact ha hb hc]
  exact formula uv uw vw ha hb hc (by simp [tripleMask])
    (by simp [tripleMask,uv.symm]) (by simp [tripleMask,uw.symm,vw.symm]) _ hk

lemma correct_all (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (x y z : Fin n) :
    let C := vector u v w x y z
    value (n+1) (n-x.val) (n-y.val) (n-z.val) = tally C.z C.p C.t C.d := by
  unfold value
  rw [← correct uv uw vw x y z 0 (by decide),← correct uv uw vw x y z 1 (by decide),
    ← correct uv uw vw x y z 2 (by decide),← correct uv uw vw x y z 3 (by decide)]
  rfl

lemma to_above (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (h : improves (n+1) (n-x.val) (n-y.val) (n-z.val) (n-i.val) (n-j.val) (n-l.val)) :
    Counts.above (vector u v w x y z) (vector u v w i j l) := by
  unfold improves at h
  rw [correct_all uv uw vw,correct_all uv uw vw] at h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  norm_num [tally] at h0 h1 h2 h3
  unfold Counts.above Counts.total Counts.ge1 Counts.ge2
  omega

theorem to_order (S : Signs (n+1)) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (adj : i.val+1=j.val) : ProfileOrder u v w i j := by
  have eq : n-i.val = n-j.val+1 := by omega
  constructor
  · intro x y xi xj yi yj
    apply to_above uv uw vw
    rw [eq]
    apply S.one <;> omega
  · intro x xi xj
    apply to_above uv uw vw
    rw [eq]
    apply S.two <;> omega
  · apply to_above uv uw vw
    rw [eq]
    apply S.three <;> omega
  · apply to_above uv uw vw
    rw [eq]
    apply S.mixed <;> omega

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset Wide
open scoped Classical
variable {N a b c k n : ℕ} {u v w : V N} {p : Word N} {B : Masks N} {D : Point N}

open BandExchange

lemma adjacent_sort {F : Tensor n} (s : Symmetric F)
    (test : ∀ i j : Fin n, i.val+1=j.val → Up F i j)
    (σ : Order n) (x y z : Fin n) :
    Triple.box F (Equiv.refl _) x y z ≤ Triple.box F σ x y z := by
  let S := univ.filter (fun τ : Order n => Triple.box F τ x y z ≤ Triple.box F σ x y z)
  obtain ⟨τ,hτ,least⟩ := exists_min_image S offProd
    ⟨σ,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have ht := (mem_filter.mp hτ).2
  have eq : τ = Equiv.refl _ := by
    have check : (∀ i j : Fin n, i.val+1 = j.val → τ i ≤ τ j) → τ = Equiv.refl _ := by
      intro inc
      have mono : Monotone τ := by
        cases n with
        | zero => intro i;exact Fin.elim0 i
        | succ k => exact Fin.monotone_iff_le_succ.mpr (fun i => inc i.castSucc i.succ rfl)
      exact Equiv.ext (fun i => congrFun
        (Tuple.unique_monotone (f:=id) (σ:=τ) (τ:=Equiv.refl _) mono monotone_id) i)
    apply check
    intro i j adj
    by_contra! hi
    have ij : i < j := by omega
    have le := all_at_once ij hi s (test i j adj) x y z
    have mem : τ * Equiv.swap i j ∈ S := mem_filter.mpr ⟨mem_univ _,le.trans ht⟩
    exact (least _ mem).not_gt (OMA.R_oeis_a374068_R1_H2_R1_H2_R1.inversion_cost τ ij hi)
  rwa [eq] at ht

theorem three_labels (hn : 6 ≤ n) (S : Signs (n+1)) (σ : Order n) (f : Labels n)
    (le : (marked f).card ≤ 3) : ways (Equiv.refl _) f ≤ ways σ f := by
  by_cases sm : (marked f).card ≤ 2
  · exact Pair.at_most_two (by omega) σ f sm
  let : NeZero n := ⟨by omega⟩
  obtain ⟨i,j,l,ij,il,jl,mk⟩ := card_eq_three.mp (show (marked f).card = 3 by omega)
  rw [exact_three f mk,exact_three f mk,pick_card,pick_card]
  exact adjacent_sort (symmetry ij il jl)
    (fun _ _ adj => from_profile hn ij il jl (to_order S ij il jl adj)) _ _ _ _

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

structure Data where
  x : ℤ
  h : ℤ
  e : ℤ
  l : ℤ
  s : ℤ
  g : ℤ
  v : ℤ
  k : ℤ

def Data.count (w : Data) (k : ℕ) := pieces k w.x w.h w.e w.l w.s w.g w.v w.k

def data (N a b c : ℕ) : Data :=
  ⟨((a:ℤ)*b*c),
    (a*h2 N b c + b*h2 N c a + c*h2 N a b),
    ((if b=c then (a:ℤ)*b else 0) + (if c=a then (b:ℤ)*c else 0) +
      (if a=b then (c:ℤ)*a else 0)),
    (l3 N a b c + l3 N b c a + l3 N c a b),
    (s3 N a b c),
    ((if N+a=b+c then 2*(a:ℤ) else 0) + (if N+b=c+a then 2*(b:ℤ) else 0) +
      (if N+c=a+b then 2*(c:ℤ) else 0)),
    ((if b=c then h2 N a b else 0) + (if c=a then h2 N b c else 0) +
      (if a=b then h2 N c a else 0)),
    (if a=b ∧ a=c then (a:ℤ) else 0)⟩

lemma to_data (N a b c k : ℕ) : count3 N a b c k = (data N a b c).count k := rfl

lemma cyc_data (N a b c : ℕ) : data N a b c = data N b c a := by
  have sm : s3 N a b c = s3 N b c a := by unfold s3;omega
  have eq : (if a=b ∧ a=c then (a:ℤ) else 0) = (if b=c ∧ b=a then (b:ℤ) else 0) := by
    split_ifs <;> omega
  unfold data
  rw [sm,eq]
  congr 1 <;> ring

lemma swap_data (N a b c : ℕ) : data N a b c = data N a c b := by
  have sm : s3 N a b c = s3 N a c b := by unfold s3;omega
  have he (x y : ℕ) : h2 N x y = h2 N y x := by unfold h2;omega
  have le (x y z : ℕ) : l3 N x y z = l3 N x z y := by unfold l3;omega
  have eq (x y z : ℕ) :
      (if y=z then (x:ℤ)*y else 0) = (if z=y then (x:ℤ)*z else 0) := by
    by_cases h : y=z
    · simp [h]
    simp [h,Ne.symm h]
  have vt (x y z : ℕ) :
      (if y=z then h2 N x y else 0) = (if z=y then h2 N x z else 0) := by
    by_cases h : y=z
    · simp [h]
    simp [h,Ne.symm h]
  unfold data
  rw [sm,le a b c,le b c a,le c a b,eq a b c,eq b c a,eq c a b,vt a b c,vt b c a,vt c a b,
    he b c,he c a,he a b,Nat.add_comm b c,Nat.add_comm c a,Nat.add_comm a b]
  simp only [and_comm (a:=a=b) (b:=a=c)]
  congr 1 <;> ring

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

/-- Counts for sorted band lengths. P,Q,R track the overlaps at opposite ends. -/
def compact (N a b c : ℕ) (E V K : ℤ) : Data :=
  let P : ℤ := ↑(a+b-N)
  let Q : ℤ := ↑(a+c-N)
  let R : ℤ := ↑(b+c-N)
  let D : ℤ := ↑(b+c-a-N)
  let U : ℤ := ↑(a+b-c)
  let T : ℤ := ↑(a+b+c-2*N)
  ⟨(a:ℤ)*b*c,2*(2*(a:ℤ)*b+a*c+a*R+b*Q+c*P),E,
   2*(2*(P+Q+R) - 2*D + 2*a + U + 3*T),2*(a + 2*P + Q),
   (if N+a=b+c then 2*(a:ℤ) else 0),V,K⟩

set_option maxHeartbeats 600000 in
lemma sorted_data (ab : a ≤ b) (bc : b ≤ c) (cn : c < N) (E V K : ℤ)
    (e : (data N a b c).e = E) (v : (data N a b c).v = V) (k : (data N a b c).k = K) :
    data N a b c = compact N a b c E V K := by
  rw [← e,← v,← k]
  unfold data compact
  dsimp only
  congr 1
  · have e : h2 N c a = 2*(a:ℤ) + 2*↑(a+c-N) := by unfold h2;omega
    rw [e]
    simp only [h2,min_eq_left ab,min_eq_left bc]
    ring
  · have w : a+c+b = a+b+c := by omega
    unfold l3
    rw [Nat.add_comm c a,Nat.add_comm b a,Nat.add_comm c b]
    have m : min a (min b (min c (b+c-a))) = a := by omega
    have q : min b (min c (min a (a+c-b))) = a := by omega
    have t : min c (min a (min b (a+b-c))) = a+b-c := by omega
    have u : (↑(min a (b+c-N)) : ℤ) = ↑(b+c-N) - (↑(b+c-a-N):ℤ) := by omega
    have z : b+c+a = a+b+c := by omega
    simp only [m,q,t,u,z,w,min_eq_right (show a+c-N ≤ b by omega),
      min_eq_right (show a+b-N ≤ c by omega)]
    ring
  · simp only [s3,min_eq_left bc,min_eq_left ab,min_eq_right (ab.trans bc),
      Nat.add_comm b a,Nat.add_comm c a]
    ring
  · rw [if_neg (show N+b ≠ c+a by omega),if_neg (show N+c ≠ a+b by omega)]
    ring

lemma distinct (ab : a < b) (bc : b < c) (cn : c < N) :
    data N a b c = compact N a b c 0 0 0 := by
  apply sorted_data ab.le bc.le cn <;> simp [data,ab.ne,bc.ne,(ab.trans bc).ne']

lemma left (ac : a < c) (cn : c < N) :
    data N a a c = compact N a a c (a*c) (2*(a:ℤ)+2*↑(a+c-N)) 0 := by
  apply sorted_data le_rfl ac.le cn
  · simp [data,ac.ne,ac.ne',mul_comm]
  · simp only [data,if_neg ac.ne,if_neg ac.ne',if_true,h2];omega
  · simp [data,ac.ne]

lemma right (ab : a < b) (bn : b < N) :
    data N a b b = compact N a b b (a*b) (2*(a:ℤ)+2*↑(a+b-N)) 0 := by
  apply sorted_data ab.le le_rfl bn
  · simp [data,ab.ne,ab.ne']
  · simp [data,ab.ne,ab.ne',h2,min_eq_left ab.le]
  · simp [data,ab.ne]

lemma all (an : a < N) :
    data N a a a = compact N a a a (3*a*a) (6*(a:ℤ)+6*↑(a+a-N)) a := by
  apply sorted_data le_rfl le_rfl an <;> simp [data,h2] <;> ring

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def Good (x h e l s g v k : ℤ) : Prop :=
  0 ≤ 4*x - 2*h + 2*e + l + 2*s - 2*v + 4*k ∧
  0 ≤ 8*x - 4*h + 4*e + 2*l + 4*s - g - 4*v + 8*k ∧
  0 ≤ 8*x - 4*h + 2*e + l + 4*s + 2*g - 4*k ∧
  0 ≤ 8*x - 6*h + 6*e + 5*l + 10*s - 4*g - 10*v + 20*k

def wins (A B : Data) :=
  Good (B.x-A.x) (B.h-A.h) (B.e-A.e) (B.l-A.l) (B.s-A.s) (B.g-A.g) (B.v-A.v) (B.k-A.k)

def rankValue (A : Data) (k : ℕ) :=
  A.count 0 + A.count 1 + A.count 2 + A.count 3 +
    (if k=0 then 0 else if k=1 then A.count 1 + A.count 2 + A.count 3
      else if k=2 then A.count 2 + A.count 3 else A.count 3)

theorem wins_iff (A B : Data) :
    wins A B ↔ ∀ k : ℕ, k < 4 → rankValue A k ≤ rankValue B k := by
  constructor
  · intro win k hk
    unfold wins Good at win
    have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> norm_num [rankValue,Data.count,pieces] <;> omega
  intro h
  have a := h 0 (by decide)
  have b := h 1 (by decide)
  have c := h 2 (by decide)
  have d := h 3 (by decide)
  norm_num [rankValue,Data.count,pieces] at a b c d
  unfold wins Good
  omega

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def pos (a : ℤ) := max a 0
def inc (u d : ℤ) := pos (u+d) - pos u
def cross (u a : ℤ) := if u=0 then 2*a else 0

def Rise (u d r p y z : ℤ) :=
  (u+d ≤ 0 ∧ p=0 ∧ y=0 ∧ z=0) ∨ (0 ≤ u ∧ p=u ∧ y=d ∧ z=d*r) ∨
    (d=2 ∧ u= -1 ∧ p=0 ∧ y=1 ∧ z=r)

lemma rise (u d r : ℤ) (lo : 0 ≤ d) (hi : d ≤ 2) :
    Rise u d r (pos u) (inc u d) (inc u d * r) := by
  unfold Rise
  by_cases h : u+d ≤ 0
  · have m : inc u d = 0 := by unfold inc pos; omega
    left; rw [m,zero_mul];unfold pos;omega
  by_cases h' : 0 ≤ u
  · have m : inc u d = d := by unfold inc pos; omega
    right;left;rw [m];unfold pos;omega
  have m : inc u d = 1 := by unfold inc pos;omega
  right;right;rw [m,one_mul];unfold pos;omega

lemma nonneg (u d : ℤ) (h : 0 ≤ d) : 0 ≤ inc u d := by unfold inc pos;omega

def Lower (a b x : ℤ) :=
  (a=1 ∧ x=b) ∨ (a=2 ∧ x=2*b) ∨ (a=3 ∧ x=3*b) ∨ (a=4 ∧ x=4*b) ∨
  (a=5 ∧ x=5*b) ∨ (a=6 ∧ x=6*b) ∨ (a=7 ∧ x=7*b) ∨
  (8 ≤ a ∧ 8*b ≤ x ∧ 8*(a+b)-64 ≤ x)

lemma lower (a b : ℤ) (ha : 0 < a) (ab : a ≤ b) : Lower a b (a*b) := by
  by_cases lo : a < 8
  · have t : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
    unfold Lower
    rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  have r := Int.mul_nonneg (show 0 ≤ a-8 by omega) (show 0 ≤ b-8 by omega)
  have f : (a-8)*(b-8) = a*b-8*(a+b)+64 := by ring
  rw [f] at r
  unfold Lower
  omega

def smooth (n a b c e v k : ℤ) : Data :=
  let p := pos (a+b-n)
  let q := pos (a+c-n)
  let r := pos (b+c-n)
  ⟨a*b*c,2*(2*a*b+a*c+a*r+b*q+c*p),e,
    2*(2*(p+q+r)-2*pos (b+c-a-n)+2*a+pos (a+b-c)+3*pos (a+b+c-2*n)),
    2*(a+2*p+q),cross (b+c-a-n) a,v,k⟩

lemma overlaps (N a b : ℕ) : (↑(a+b-N):ℤ) = pos (↑a+↑b-↑N) := by unfold pos;omega

lemma smooth_eq (N a b c : ℕ) (e v k : ℤ) :
    compact N a b c e v k = smooth N a b c e v k := by
  have d : (↑(b+c-a-N):ℤ) = pos (↑b+↑c-↑a-↑N) := by unfold pos;omega
  have u : (↑(a+b-c):ℤ) = pos (↑a+↑b-↑c) := by unfold pos;omega
  have t : (↑(a+b+c-2*N):ℤ) = pos (↑a+↑b+↑c-2*↑N) := by unfold pos;omega
  have g : (if N+a=b+c then 2*(a:ℤ) else 0) = cross (↑b+↑c-↑a-↑N) ↑a := by
    unfold cross;split_ifs <;> omega
  unfold compact smooth
  simp only [d,u,t,g,overlaps N a b,overlaps N a c,overlaps N b c]

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

def Coarse (a b x : ℤ) := (a=1 ∧ x=b) ∨ (a=2 ∧ x=2*b) ∨ (a=3 ∧ x=3*b) ∨
  (a=4 ∧ x=4*b) ∨ (a=5 ∧ x=5*b) ∨ (6 ≤ a ∧ 6*(a+b)-36 ≤ x)

lemma coarse (a b : ℤ) (ha : 0 < a) (ab : a ≤ b) : Coarse a b (a*b) := by
  have h := lower a b ha ab
  unfold Lower at h
  unfold Coarse
  omega

def Boundary (z i d a y g : ℤ) :=
  (z<0 ∧ z+d<0 ∧ y=0 ∧ g=0) ∨
  (z>0 ∧ z+d>0 ∧ y=d ∧ g=0) ∨
  (z=0 ∧ y=max 0 d ∧ g= -2*a) ∨
  (z+d=0 ∧ y=min 0 d ∧ g=2*(a+i)) ∨
  (z= -1 ∧ d=2 ∧ y=1 ∧ g=0)

lemma boundary (z i d a : ℤ) (lo : -1 ≤ d) (hi : d ≤ 2) (ne : d ≠ 0) :
    Boundary z i d a (inc z d) (cross (z+d) (a+i) - cross z a) := by
  unfold Boundary inc pos cross
  split_ifs <;> omega

def gain (n a b c i j k e v m : ℤ) :=
  let p := a+b-n
  let q := a+c-n
  let r := b+c-n
  let dp := inc p (i+j)
  let dq := inc q (i+k)
  let dr := inc r (j+k)
  let z := b+c-a-n
  let d := j+k-i
  Good (i*b*c+j*a*c+k*a*b+i*j*c+i*k*b+j*k*a+i*j*k)
    (2*(2*(i*b+j*a+i*j)+i*c+k*a+i*k+i*pos r+j*pos q+k*pos p+
      dr*(a+i)+dq*(b+j)+dp*(c+k))) e
    (2*(2*(dp+dq+dr)-2*inc z d+2*i+inc (a+b-c) (i+j-k)+3*inc (a+b+c-2*n) (i+j+k)))
    (2*(i+2*dp+dq)) (cross (z+d) (a+i) - cross z a) v m

set_option maxHeartbeats 600000 in
lemma delta (n a b c i j k e v m E V K : ℤ) :
    wins (smooth n a b c e v m) (smooth n (a+i) (b+j) (c+k) E V K) =
      gain n a b c i j k (E-e) (V-v) (K-m) := by
  have hp : a+i+(b+j)-n = a+b-n+(i+j) := by ring
  have hq : a+i+(c+k)-n = a+c-n+(i+k) := by ring
  have hr : b+j+(c+k)-n = b+c-n+(j+k) := by ring
  have hd : b+j+(c+k)-(a+i)-n = b+c-a-n+(j+k-i) := by ring
  have hu : a+i+(b+j)-(c+k) = a+b-c+(i+j-k) := by ring
  have ht : a+i+(b+j)+(c+k)-2*n = a+b+c-2*n+(i+j+k) := by ring
  simp only [wins,smooth,gain,inc,hp,hq,hr,hd,hu,ht]
  congr 1 <;> ring

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem smallStep_bound (n a b c x p q r dp wp dq wq d g u t : ℤ)
    (hn : 7 ≤ n) (ha : 0 < a) (ab : a+1 < b) (bc : b < c) (cn : c < n)
    (hp : Rise (a+b-n) 1 c p dp wp)
    (hq : Rise (a+c-n) 1 b q dq wq)
    (hr : r = pos (b+c-n))
    (hd : Boundary (b+c-a-n) 1 (-1) a d g)
    (hu : u = inc (a+b-c) 1) (ht : 0 ≤ t) (hx : Coarse b c x) :
    Good x (2*(2*(b)+c+r+wp+wq)) 0
      (2*(2*(dp+dq+0)-2*d+2+u+3*t))
      (2*(1+2*dp+dq)) g 0 0 := by
  unfold inc pos at hu
  unfold pos at hr
  unfold Coarse at hx
  unfold Rise at hp hq
  unfold Boundary at hd
  unfold Good
  simp only [max_def,min_def,one_mul,add_zero] at *
  rcases hx with hx|hx|hx|hx|hx|hx <;> grind (splits := 28) only

set_option maxHeartbeats 800000 in
theorem smallStep (hn : 7 ≤ N) (ha : 0 < a) (ab : a+1 < b) (bc : b < c) (cn : c < N) :
    wins (data N a b c) (data N (a+1) b c) := by
  rw [distinct (by omega) (by omega) (by omega),distinct (by omega) (by omega) (by omega),smooth_eq,smooth_eq]
  have bd := smallStep_bound N a b c ((b:ℤ)*c) _ _ _ _ _ _ _ _ _
    (inc (↑a+↑b-↑c) 1) (inc (↑a+↑b+↑c-2*↑N) 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide)) rfl
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl (nonneg _ _ (by decide)) (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem smallEqStep_bound (n a b x p q r dp wp dq wq d g u t : ℤ)
    (hn : 7 ≤ n) (ha : 0 < a) (ab : a+1 < b) (cn : b < n)
    (hp : Rise (a+b-n) 1 b p dp wp)
    (hq : Rise (a+b-n) 1 b q dq wq)
    (hr : r = pos (b+b-n))
    (hd : Boundary (b+b-a-n) 1 (-1) a d g)
    (hu : u = inc (a+b-b) 1) (ht : t = inc (a+b+b-2*n) 1) (hx : Coarse b b x) :
    Good x (2*(2*(b)+b+r+wp+wq)) b
      (2*(2*(dp+dq+0)-2*d+2+u+3*t))
      (2*(1+2*dp+dq)) g (2+2*dq) 0 := by
  unfold inc pos at hu ht
  unfold pos at hr
  unfold Coarse at hx
  unfold Rise at hp hq
  unfold Boundary at hd
  unfold Good
  simp only [max_def,min_def,one_mul,add_zero] at *
  rcases hx with hx|hx|hx|hx|hx|hx <;> grind (splits := 28) only

set_option maxHeartbeats 800000 in
theorem smallEqStep (hn : 7 ≤ N) (ha : 0 < a) (ab : a+1 < b) (cn : b < N) :
    wins (data N a b b) (data N (a+1) b b) := by
  rw [right (by omega) (by omega),right (by omega) (by omega),smooth_eq,smooth_eq]
  have bd := smallEqStep_bound N a b ((b:ℤ)*b) _ _ _ _ _ _ _ _ _
    (inc (↑a+↑b-↑b) 1) (inc (↑a+↑b+↑b-2*↑N) 1)
    (by omega) (by omega) (by omega) (by omega)
    (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide)) rfl
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl rfl (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one,overlaps]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem middleStep_bound (n a b c x p q r dp wp dr wr d g u t : ℤ)
    (hn : 7 ≤ n) (ha : 0 < a) (ab : a < b) (bc : b+1 < c) (cn : c < n)
    (hp : Rise (a+b-n) 1 c p dp wp)
    (hq : q = pos (a+c-n))
    (hr : Rise (b+c-n) 1 a r dr wr)
    (hd : Boundary (b+c-a-n) 0 1 a d g)
    (hu : u = inc (a+b-c) 1) (ht : 0 ≤ t) (hx : Coarse a c x) :
    Good x (2*(2*(a)+q+wp+wr)) 0
      (2*(2*(dp+0+dr)-2*d+0+u+3*t))
      (2*(0+2*dp+0)) g 0 0 := by
  unfold inc pos at hu
  unfold pos at hq
  unfold Coarse at hx
  unfold Rise at hp hr
  unfold Boundary at hd
  unfold Good
  simp only [max_def,min_def,one_mul,add_zero] at *
  rcases hx with hx|hx|hx|hx|hx|hx <;> grind (splits := 28) only

set_option maxHeartbeats 800000 in
theorem middleStep (hn : 7 ≤ N) (ha : 0 < a) (ab : a < b) (bc : b+1 < c) (cn : c < N) :
    wins (data N a b c) (data N a (b+1) c) := by
  rw [distinct (by omega) (by omega) (by omega),distinct (by omega) (by omega) (by omega),smooth_eq,smooth_eq]
  have bd := middleStep_bound N a b c ((a:ℤ)*c) _ _ _ _ _ _ _ _ _
    (inc (↑a+↑b-↑c) 1) (inc (↑a+↑b+↑c-2*↑N) 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (rise _ _ _ (by decide) (by decide)) rfl (rise _ _ _ (by decide) (by decide))
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl (nonneg _ _ (by decide)) (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1400000 in
theorem large_bound (n a b c x p q r dq dr y z d g u t : ℤ)
    (hn : 7 ≤ n) (_ha : 0 < a) (ab : a < b) (bc : b < c) (cn : c+1 < n)
    (hp : p = pos (a+b-n))
    (hq : Rise (a+c-n) 1 b q dq y)
    (hr : Rise (b+c-n) 1 a r dr z)
    (hd : Boundary (b+c-a-n) 0 1 a d g)
    (hu : u = inc (a+b-c) (-1)) (ht : 0 ≤ t) (hx : Coarse a b x) :
    Good x (2*(a+p+y+z)) 0 (2*(2*(dq+dr)-2*d+u+3*t)) (2*dq) g 0 0 := by
  unfold inc pos at hu
  unfold pos at hp
  unfold Coarse at hx
  unfold Rise at hq hr
  unfold Boundary at hd
  unfold Good
  omega

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 600000 in
theorem large (hn : 7 ≤ N) (ha : 0 < a) (ab : a < b) (bc : b < c) (cn : c+1 < N) :
    wins (data N a b c) (data N a b (c+1)) := by
  rw [distinct ab bc (by omega),distinct ab (by omega) cn,smooth_eq,smooth_eq]
  have bd := large_bound N a b c ((a:ℤ)*b) _ _ _ _ _ _ _ _ _
    (inc (↑a+↑b-↑c) (-1)) (inc (↑a+↑b+↑c-2*↑N) 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    rfl (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide))
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl (nonneg _ _ (by decide)) (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem largeEqStep_bound (n a c x p q r dq wq dr wr d g u t : ℤ)
    (hn : 7 ≤ n) (_ha : 0 < a) (bc : a < c) (cn : (c+1) < n)
    (hp : p = pos (a+a-n))
    (hq : Rise (a+c-n) 1 a q dq wq)
    (hr : Rise (a+c-n) 1 a r dr wr)
    (hd : Boundary (a+c-a-n) 0 1 a d g)
    (hu : u = inc (a+a-c) (-1)) (ht : 0 ≤ t) (hx : Coarse a a x) :
    Good x (2*(a+p+wq+wr)) a
      (2*(2*(0+dq+dr)-2*d+0+u+3*t))
      (2*(0+2*0+dq)) g (2*dq) 0 := by
  unfold inc pos at hu
  unfold pos at hp
  unfold Coarse at hx
  unfold Rise at hq hr
  unfold Boundary at hd
  unfold Good
  simp only [max_def,min_def,one_mul,add_zero] at *
  grind (splits := 35) only

set_option maxHeartbeats 800000 in
theorem largeEqStep (hn : 7 ≤ N) (ha : 0 < a) (bc : a < c) (cn : (c+1) < N) :
    wins (data N a a c) (data N a a (c+1)) := by
  rw [left (by omega) (by omega),left (by omega) (by omega),smooth_eq,smooth_eq]
  have bd := largeEqStep_bound N a c ((a:ℤ)*a) _ _ _ _ _ _ _ _ _
    (inc (↑a+↑a-↑c) (-1)) (inc (↑a+↑a+↑c-2*↑N) 1)
    (by omega) (by omega) (by omega) (by omega)
    rfl (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide))
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl (nonneg _ _ (by decide)) (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one,overlaps]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem twoFirstStep_bound (n a c x p q r dp wp dq wq dr wr u t : ℤ)
    (hn : 7 ≤ n) (ha : 0 < a) (bc : a+1 < c) (cn : c < n)
    (hp : Rise (a+a-n) 2 c p dp wp)
    (hq : Rise (a+c-n) 1 (a+1) q dq wq)
    (hr : Rise (a+c-n) 1 (a+1) r dr wr)
    (hu : u = inc (a+a-c) 2) (ht : 0 ≤ t) (hx : Coarse a c x) :
    Good (2*x+c) (2*(2*(a+a+1)+c+r+q+wp+wq+wr)) c
      (2*(2*(dp+dq+dr)+2+u+3*t))
      (2*(1+2*dp+dq)) 0 (2+2*dq) 0 := by
  unfold inc pos at hu
  unfold Coarse at hx
  unfold Rise at hp hq hr
  unfold Good
  simp only [max_def,one_mul] at *
  grind (splits := 35) only

set_option maxHeartbeats 800000 in
theorem twoFirstStep (hn : 7 ≤ N) (ha : 0 < a) (bc : a+1 < c) (cn : c < N) :
    wins (data N a a c) (data N (a+1) (a+1) c) := by
  rw [left (by omega) (by omega),left (by omega) (by omega),smooth_eq,smooth_eq]
  have bd := twoFirstStep_bound N a c ((a:ℤ)*c) _ _ _ _ _ _ _ _ _
    (inc (↑a+↑a-↑c) 2) (inc (↑a+↑a+↑c-2*↑N) 2)
    (by omega) (by omega) (by omega) (by omega)
    (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide))
    rfl (nonneg _ _ (by decide)) (coarse _ _ (by omega) (by omega))
  have gx : cross ((↑a:ℤ)+↑c-↑a-↑N) ↑a = 0 := by unfold cross;split_ifs <;> omega
  have gy : cross ((↑a:ℤ)+1+↑c-(↑a+1)-↑N) (↑a+1) = 0 := by unfold cross;split_ifs <;> omega
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one,overlaps,gx,gy]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem twoLastStep_bound (n a b x p q r dp wp dq wq dr wr d g u t : ℤ)
    (hn : 7 ≤ n) (ha : 0 < a) (ab : a < b) (cn : (b+1) < n)
    (hp : Rise (a+b-n) 1 (b+1) p dp wp)
    (hq : Rise (a+b-n) 1 (b+1) q dq wq)
    (hr : Rise (b+b-n) 2 a r dr wr)
    (hd : Boundary (b+b-a-n) 0 2 a d g)
    (hu : u = inc (a+b-b) 0) (ht : 0 ≤ t) (hx : Coarse a b x) :
    Good (2*x+a) (2*(2*(a)+a+q+p+wp+wq+wr)) a
      (2*(2*(dp+dq+dr)-2*d+0+u+3*t))
      (2*(0+2*dp+dq)) g (2*dq) 0 := by
  unfold inc pos at hu
  unfold Coarse at hx
  unfold Rise at hp hq hr
  unfold Boundary at hd
  unfold Good
  simp only [max_def,min_def,one_mul,add_zero] at *
  grind (splits := 35) only

set_option maxHeartbeats 800000 in
theorem twoLastStep (hn : 7 ≤ N) (ha : 0 < a) (ab : a < b) (cn : (b+1) < N) :
    wins (data N a b b) (data N a (b+1) (b+1)) := by
  rw [right (by omega) (by omega),right (by omega) (by omega),smooth_eq,smooth_eq]
  have bd := twoLastStep_bound N a b ((a:ℤ)*b) _ _ _ _ _ _ _ _ _ _ _
    (inc (↑a+↑b-↑b) 0) (inc (↑a+↑b+↑b-2*↑N) 2)
    (by omega) (by omega) (by omega) (by omega)
    (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide))
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl (nonneg _ _ (by decide)) (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one,overlaps]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem allStep_bound (n a x p q r dp wp dq wq dr wr d g u t : ℤ)
    (hn : 7 ≤ n) (ha : 0 < a) (cn : (a+1) < n)
    (hp : Rise (a+a-n) 2 (a+1) p dp wp)
    (hq : Rise (a+a-n) 2 (a+1) q dq wq)
    (hr : Rise (a+a-n) 2 (a+1) r dr wr)
    (hd : Boundary (a+a-a-n) 1 1 a d g)
    (hu : u = inc (a+a-a) 1) (ht : 0 ≤ t) (hx : Coarse a a x) :
    Good (3*x+3*a+1) (2*(2*(a+a+1)+a+a+1+r+q+p+wp+wq+wr)) (6*a+3)
      (2*(2*(dp+dq+dr)-2*d+2+u+3*t))
      (2*(1+2*dp+dq)) g (6+6*dq) 1 := by
  unfold inc pos at hu
  unfold Coarse at hx
  unfold Rise at hp hq hr
  unfold Boundary at hd
  unfold Good
  simp only [max_def,min_def] at *
  grind (splits := 35) only

set_option maxHeartbeats 800000 in
theorem allStep (hn : 7 ≤ N) (ha : 0 < a) (cn : (a+1) < N) :
    wins (data N a a a) (data N (a+1) (a+1) (a+1)) := by
  rw [all (by omega),all (by omega),smooth_eq,smooth_eq]
  have bd := allStep_bound N a ((a:ℤ)*a) _ _ _ _ _ _ _ _ _ _ _
    (inc (↑a+↑a-↑a) 1) (inc (↑a+↑a+↑a-2*↑N) 3)
    (by omega) (by omega) (by omega)
    (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide)) (rise _ _ _ (by decide) (by decide))
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl (nonneg _ _ (by decide)) (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one,overlaps]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

set_option maxHeartbeats 1800000 in
theorem mixStep_bound (n a x p q r dp wp dr wr d g u t : ℤ)
    (hn : 7 ≤ n) (ha : 0 < a) (cn : (a+1) < n)
    (hp : Rise (a+a-n) 1 (a+1) p dp wp)
    (hq : q = pos (a+(a+1)-n))
    (hr : Rise (a+(a+1)-n) 1 a r dr wr)
    (hd : Boundary (a+(a+1)-a-n) 0 1 a d g)
    (hu : u = inc (a+a-(a+1)) 1) (ht : t = inc (a+a+(a+1)-2*n) 1) (hx : Coarse a a x) :
    Good (x+a) (2*(2*(a)+q+wp+wr)) 0
      (2*(2*(dp+0+dr)-2*d+0+u+3*t))
      (2*(0+2*dp+0)) g 0 0 := by
  unfold inc pos at hu ht
  unfold pos at hq
  unfold Coarse at hx
  unfold Rise at hp hr
  unfold Boundary at hd
  unfold Good
  simp only [max_def,min_def,one_mul,add_zero] at *
  rcases hx with hx|hx|hx|hx|hx|hx <;> grind (splits := 28) only

set_option maxHeartbeats 800000 in
theorem mixStep (hn : 7 ≤ N) (ha : 0 < a) (cn : (a+1) < N) :
    wins (data N a a (a+1)) (data N a (a+1) (a+1)) := by
  rw [left (by omega) (by omega),right (by omega) (by omega),smooth_eq,smooth_eq]
  have bd := mixStep_bound N a ((a:ℤ)*a) _ _ _ _ _ _ _ _ _
    (inc (↑a+↑a-(↑a+1)) 1) (inc (↑a+↑a+(↑a+1)-2*↑N) 1)
    (by omega) (by omega) (by omega)
    (rise _ _ _ (by decide) (by decide)) rfl (rise _ _ _ (by decide) (by decide))
    (boundary _ _ _ _ (by decide) (by decide) (by decide))
    rfl rfl (coarse _ _ (by omega) (by omega))
  refine Eq.mpr ?_ bd
  simp only [wins,smooth,inc,Nat.cast_add,Nat.cast_one,overlaps]
  congr 1 <;> ring_nf

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset
variable {N a b c k : ℕ}

lemma flip_data (N a b c : ℕ) : data N a b c = data N b a c := by
  rw [cyc_data N a b c, swap_data N b c a]

theorem one_asc (hn : 7 ≤ N) (ha : 0 < a) (an : a+1 < N) (hb : 0 < b) (bc : b ≤ c)
    (cn : c < N) (v : b ≠ a) (w : b ≠ a+1) (t : c ≠ a) (z : c ≠ a+1) :
    wins (data N a b c) (data N (a+1) b c) := by
  by_cases ab : a < b
  · rcases bc.eq_or_lt with rfl|lt
    · exact smallEqStep hn ha (by omega) cn
    exact smallStep hn ha (by omega) lt cn
  by_cases ac : a < c
  · rw [flip_data N a b c,flip_data N (a+1) b c]
    exact middleStep hn hb (by omega) (by omega) cn
  rw [cyc_data N a b c,cyc_data N (a+1) b c]
  rcases bc.eq_or_lt with rfl|lt
  · exact largeEqStep hn hb (by omega) an
  exact large hn hb lt (by omega) an

theorem any_one (hn : 7 ≤ N) (ha : 0 < a) (an : a+1 < N) (hb : 0 < b) (bn : b < N)
    (hc : 0 < c) (cn : c < N) (v : b ≠ a) (w : b ≠ a+1) (t : c ≠ a) (z : c ≠ a+1) :
    wins (data N a b c) (data N (a+1) b c) := by
  rcases le_total b c with bc|cb
  · exact one_asc hn ha an hb bc cn v w t z
  rw [swap_data N a b c,swap_data N (a+1) b c]
  exact one_asc hn ha an hc cb bn t z v w

lemma any_two (hn : 7 ≤ N) (ha : 0 < a) (an : a+1 < N)
    (hc : 0 < c) (cn : c < N) (t : c ≠ a) (z : c ≠ a+1) :
    wins (data N a a c) (data N (a+1) (a+1) c) := by
  by_cases ac : a < c
  · exact twoFirstStep hn ha (by omega) cn
  rw [← cyc_data N c a a,← cyc_data N c (a+1) (a+1)]
  exact twoLastStep hn hc (by omega) an

end ToeplitzLevels.Triple.Arc

namespace ToeplitzLevels.Triple.Arc
open Finset Wide
open scoped Classical
variable {N a b c k n : ℕ} {u v w : V N} {p : Word N} {B : Masks N} {D : Point N}

lemma as_inequalities {i j l : ℕ} (h : wins (data N a b c) (data N i j l)) :
    improves N a b c i j l := by
  have p := (wins_iff _ _).mp h
  simp only [improves,value,to_data,tally]
  unfold rankValue at p
  exact p

theorem signs (hn : 7 ≤ N) : Signs N where
  one _ _ _ a b c d e f g h i j := as_inequalities (any_one hn a b c d e f g h i j)
  two _ _ a b c d e f := as_inequalities (any_two hn a b c d e f)
  three _ a b := as_inequalities (allStep hn a b)
  mixed a x y := by
    apply as_inequalities
    rw [← cyc_data N a (a+1) (a+1)]
    exact mixStep hn x y

theorem through_three (hn : 6 ≤ n) (σ : Order n) (f : Labels n)
    (le : (marked f).card ≤ 3) : ways (Equiv.refl _) f ≤ ways σ f :=
  three_labels hn (signs (by omega)) σ f le

theorem four_required (hn : 6 ≤ n) {σ : Order n} {f : Labels n}
    (loss : ways σ f < ways (Equiv.refl _) f) : 4 ≤ (marked f).card := by
  by_contra! h
  exact loss.not_ge (through_three hn σ f (by omega))

end ToeplitzLevels.Triple.Arc

open ToeplitzLevels

theorem OMA.solution : OMA.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro n σ hn
  refine ⟨Triple.Arc.through_three hn σ,fun ne => ?_⟩
  obtain ⟨f,sz,up⟩ := strict_word σ ne
  exact ⟨f,sz.trans (by decide : 1 ≤ 3),up⟩
