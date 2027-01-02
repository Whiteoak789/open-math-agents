import OMAReductions.R_OeisA234246_conjecture_3_R2
import Mathlib

namespace OMA.P_OeisA234246_conjecture_3_R2_H1

def Has (n : ℕ) : Prop :=
  ∃ m s : ℕ, 0 < m ∧ m < n ∧ n + m.totient = s*s + m

lemma pair_hit {n s p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (he : n + 1 = s*s + (p+q)) (hl : p*q < n) : Has n := by
  refine ⟨p*q, s, Nat.mul_pos hp.pos hq.pos, hl, ?_⟩
  have ht : (p*q).totient + p + q = p*q + 1 := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime hp,
      Nat.totient_prime hq]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  omega

lemma shift {n : ℕ} (hn : 60 ≤ n) (hu : n < 16^6) :
    ∃ s i : ℕ, i < 8192 ∧ n+1 = s*s + (8+2*i) ∧ 8+2*i ≤ 4*s+10 := by
  let a := Nat.sqrt (n-7)
  have ha : a*a ≤ n-7 := Nat.sqrt_le _
  have hb : n-7 < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have alo : 1 ≤ a := by
    by_contra! h
    have : a = 0 := by omega
    rw [this] at hb
    omega
  have ahi : a ≤ 4095 := by
    by_contra! h
    have := Nat.mul_le_mul (show 4096 ≤ a by omega) (show 4096 ≤ a by omega)
    omega
  let s := a - ((a+n+1)%2)
  have hs : s ≤ a := Nat.sub_le _ _
  have hs' : a+1 ≤ s+2 := by unfold s; omega
  have hlo := (Nat.mul_le_mul hs hs).trans ha
  have hhi := hb.trans_le (Nat.mul_le_mul hs' hs')
  have hp : s*s % 2 = s % 2 := by
    rw [Nat.mul_mod]
    rcases (show s%2 = 0 ∨ s%2 = 1 by omega) with h|h <;> rw [h] <;> decide
  have par : (n+1-s*s)%2 = 0 := by unfold s at *; omega
  have he : n+1-s*s < 4*s+12 := by
    rw [show (s+2)*(s+2) = s*s+4*s+4 by ring] at hhi
    omega
  exact ⟨s, (n+1-s*s-8)/2, by omega, by omega, by omega⟩

def Cover (i : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p+q = 8+2*i ∧
    ∀ s : ℕ, 8+2*i ≤ 4*s+10 → 60 ≤ s*s+7+2*i →
      s*s+7+2*i ≤ p*q → Has (s*s+7+2*i)

def primeB (q : ℕ) : Bool :=
  if q ≤ 128 then decide q.Prime
  else (q ≤ 16392) && (Nat.gcd q (Nat.factorial 128) == 1)

lemma primeB_sound {q : ℕ} (h : primeB q = true) : q.Prime := by
  unfold primeB at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_contra hc
    have hs := Nat.minFac_sq_le_self (show 0 < q by omega) hc
    have hd : q.minFac ≤ 128 := by nlinarith [h.1]
    have hp := Nat.minFac_prime (show q ≠ 1 by omega)
    have hg := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hp.pos hd)
    rw [h.2] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)

def candidates : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173]

lemma candidates_prime : ∀ p ∈ candidates, Nat.Prime p := by
  have h : (candidates.all fun p => decide p.Prime) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

def findPair (e : ℕ) (test : ℕ → Bool) : Bool :=
  candidates.any fun p => 2*p < e && primeB (e-p) && test (p*(e-p))

lemma findPair_sound {e : ℕ} {test : ℕ → Bool} (h : findPair e test = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p+q = e ∧ test (p*q) = true := by
  simp only [findPair, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p,hp,⟨hl,hq⟩,ht⟩ := h
  exact ⟨p,e-p,candidates_prime p hp,primeB_sound hq,by omega,by omega,ht⟩

def otherPair (n s : ℕ) : Bool :=
  (List.range 4).any fun j =>
    let r := s-2*j
    findPair (n+1-r*r) fun m => decide (m < n)

lemma otherPair_sound {n s : ℕ} (h : otherPair n s = true) : Has n := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  obtain ⟨p,q,hp,hq,hne,he,hl⟩ := findPair_sound hj
  have := hp.pos
  exact pair_hit (s := s-2*j) hp hq hne (by omega) (of_decide_eq_true hl)

def walk (extra : ℕ → ℕ → Bool) (i m : ℕ) : ℕ → ℕ → Bool
  | 0, s => decide (m < s*s+7+2*i)
  | k+1, s =>
    let n := s*s+7+2*i
    decide (m < n) || ((decide (n < 60) || otherPair n s || extra n s) && walk extra i m k (s+1))

lemma walk_sound {extra : ℕ → ℕ → Bool}
    (good : ∀ n s, extra n s = true → Has n) {i m k a : ℕ}
    (h : walk extra i m k a = true) (s : ℕ) (ha : a ≤ s)
    (hn : 60 ≤ s*s+7+2*i) (hm : s*s+7+2*i ≤ m) : Has (s*s+7+2*i) := by
  induction k generalizing a with
  | zero =>
    simp only [walk, decide_eq_true_eq] at h
    have := Nat.mul_le_mul ha ha
    omega
  | succ k ih =>
    simp only [walk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h|⟨h,ht⟩
    · have := Nat.mul_le_mul ha ha
      omega
    by_cases he : a = s
    · subst a
      rcases h with (h|h)|h
      · omega
      · exact otherPair_sound h
      · exact good _ _ h
    · exact ih ht (by omega)

def checkCover (extra : ℕ → ℕ → Bool) (i : ℕ) : Bool :=
  findPair (8+2*i) fun m => walk extra i m 32 (i/2)

lemma checkCover_sound {extra : ℕ → ℕ → Bool}
    (good : ∀ n s, extra n s = true → Has n) {i : ℕ}
    (h : checkCover extra i = true) : Cover i := by
  obtain ⟨p,q,hp,hq,hne,he,ht⟩ := findPair_sound h
  refine ⟨p,q,hp,hq,hne,he,?_⟩
  intro s hs hn hm
  exact walk_sound good ht s (by omega) hn hm

def block (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k+1, a => block f k a && block f k (a+2^k)

lemma block_sound {f : ℕ → Bool} {k a : ℕ} (h : block f k a = true)
    {i : ℕ} (lo : a ≤ i) (hi : i < a+2^k) : f i = true := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at hi
    have : i = a := by omega
    subst i
    exact h
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases e : i < a+2^k
    · exact ih h.1 lo e
    · exact ih h.2 (by omega) (by omega)

def extraB (n s : ℕ) : Bool :=
  (List.range (s+4)).any fun j =>
    let r := s+3-j
    (List.range 32).any fun k =>
      let d := k+1
      let t := d.totient
      (decide (d < n) && decide (n+t = r*r+d)) ||
        (let p := (n-r*r-t)/(d-t)
         decide (d*p < n) && primeB p && decide (Nat.Coprime d p) &&
           decide (n+t*(p-1) = r*r+d*p))

lemma extraB_sound (n s : ℕ) (h : extraB n s = true) : Has n := by
  unfold extraB at h
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hj
  let r := s+3-j
  let d := k+1
  let p := (n-r*r-d.totient)/(d-d.totient)
  have hd : 0 < d := Nat.succ_pos _
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨hl,he⟩|⟨⟨⟨hl,hp⟩,hc⟩,he⟩
  · exact ⟨d,r,hd,hl,he⟩
  · have hprime : p.Prime := primeB_sound hp
    have hcop : Nat.Coprime d p := hc
    refine ⟨d*p,r,Nat.mul_pos hd hprime.pos,hl,?_⟩
    rw [Nat.totient_mul hcop, Nat.totient_prime hprime]
    exact he

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma checked : block (checkCover extraB) 13 0 = true := by decide +kernel

lemma cover_all : ∀ i : ℕ, i < 8192 → Cover i := by
  intro i hi
  exact checkCover_sound extraB_sound (block_sound checked (Nat.zero_le i) hi)

end OMA.P_OeisA234246_conjecture_3_R2_H1

open OMA.P_OeisA234246_conjecture_3_R2_H1 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R2.H1 := by
  unfold OMA.R_OeisA234246_conjecture_3_R2.H1
  intro n hn hu
  obtain ⟨s,i,hi,he,hb⟩ := shift hn hu
  obtain ⟨p,q,hp,hq,hne,hs,hsmall⟩ := cover_all i hi
  by_cases hl : p*q < n
  · exact pair_hit (s := s) hp hq hne (by omega) hl
  · have en : n = s*s+7+2*i := by omega
    rw [en]
    exact hsmall s hb (by omega) (by omega)