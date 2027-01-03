import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib
section
namespace OMA.bb
open OMA.S_oeis_a340230
def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  862125 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1323135 →
  Good 7 m → 213536830501 ≤ m
def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1323135 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1673595 →
  Good 7 m → 213536830501 ≤ m
def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1673595 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 2064825 →
  Good 7 m → 213536830501 ≤ m
def H4 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  2064825 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 2537535 →
  Good 7 m → 213536830501 ≤ m
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 862125 ≤ x at bot
  change x < 2537535 at top
  by_cases c0 : x < 1323135
  · exact h1 q m hm kind div (show 862125 ≤ x by omega) (show x < 1323135 by omega) good
  by_cases c1 : x < 1673595
  · exact h2 q m hm kind div (show 1323135 ≤ x by omega) (show x < 1673595 by omega) good
  by_cases c2 : x < 2064825
  · exact h3 q m hm kind div (show 1673595 ≤ x by omega) (show x < 2064825 by omega) good
  exact h4 q m hm kind div (show 2064825 ≤ x by omega) (show x < 2537535 by omega) good
end OMA.bb
end
section
section
namespace OMA.bV
open OMA.S_oeis_a340230
def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  862125 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1037799 →
  Good 7 m → 213536830501 ≤ m
def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1037799 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1195425 →
  Good 7 m → 213536830501 ≤ m
def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1195425 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1323135 →
  Good 7 m → 213536830501 ≤ m
theorem main : H1 → H2 → H3 → OMA.bb.H1 := by
  intro h1 h2 h3 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 862125 ≤ x at bot
  change x < 1323135 at top
  by_cases c0 : x < 1037799
  · exact h1 q m hm kind div (show 862125 ≤ x by omega) (show x < 1037799 by omega) good
  by_cases c1 : x < 1195425
  · exact h2 q m hm kind div (show 1037799 ≤ x by omega) (show x < 1195425 by omega) good
  exact h3 q m hm kind div (show 1195425 ≤ x by omega) (show x < 1323135 by omega) good
end OMA.bV
end
section
section
namespace D
inductive af : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : af lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : af (p+1) t u) :
      af lo ((e+1)*t) (p^e*u)
theorem ar (n lo : ℕ) (hn : n ≠ 0)
    (av : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : af lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simpa using af.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have a2 : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn a2
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have b3 : u < n := by
      rw [←hm]
      have b2 : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right b2 hu
    have a3 (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := af.step hp (av p hp a2) he (ih u b3 (p+1) hu.ne' a3)
    rwa [←ht,hm] at c
theorem af.dI {lo t n : ℕ} (c : af lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)
theorem af.ax {lo t n h : ℕ} (c : af lo t n) (positive : 0 < lo)
    (W : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.dI
  have hle : h ≤ s := by
    rcases W with h0 | a2
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn
theorem af.g1 {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : af lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩
end D
end
section
namespace D.a0
inductive Chain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : Chain lo 0 1
  | step {lo p k v u : ℕ} (hp : p.Prime) (hlo : lo ≤ p) (hv : 0 < v)
      (tail : Chain (p+1) k u) :
      Chain lo (v+k) (p ^ (2^v-1) * u)
private theorem f3 {n : ℕ} (hn : n ≠ 0) (h : n.divisors.card = 1) : n = 1 := by
  by_contra hh
  have hs : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors, hn]
  have bound := Finset.card_le_card hs
  simp [Ne.symm hh, h] at bound
theorem dP (k n lo : ℕ) (hn : n ≠ 0) (ht : n.divisors.card = 2^k)
    (c0 : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : Chain lo k n := by
  induction k using Nat.strong_induction_on generalizing n lo with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have h1 := f3 hn (by simpa using ht)
      subst n
      exact .one lo
    have cp : n ≠ 1 := by
      rintro rfl
      simp at ht
      exact hk (Nat.pow_right_injective (by decide : 2 ≤ 2) (by simpa using ht.symm : 2^k = 2^0))
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime cp
    have a3 : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn a3
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p ^ e * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have a2 : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [← hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hd : e+1 ∣ 2^k := ⟨u.divisors.card, ht.symm.trans a2⟩
    obtain ⟨v,da,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have br : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    have b2 : u.divisors.card = 2^(k-v) := by
      rw [← Nat.pow_div da (by decide : 0 < 2), ← ht, a2, hv,
        Nat.mul_div_cancel_left _ (by positivity)]
    have b3 (q : ℕ) (hq : q.Prime) (av : q ∣ u) : p+1 ≤ q := by
      have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (av.trans (Nat.ordCompl_dvd n p))
      have db : q ≠ p := by rintro rfl; exact hnot av
      omega
    have tail := ih (k-v) (by omega) u (p+1) hu.ne' b2 b3
    have chain := Chain.step hp (c0 p hp a3) br tail
    have c2 : v + (k-v) = k := by omega
    have c1 : 2^v-1 = e := by omega
    rwa [c2, c1, hm] at chain
theorem Chain.pow_le {lo k n : ℕ} (c : Chain lo k n) : lo^k ≤ n := by
  induction c with
  | one => simp
  | @step lo p k v u hp hlo hv tail ih =>
    have he : v ≤ 2^v-1 := by have := Nat.lt_two_pow_self (n:=v); omega
    calc
      lo^(v+k) = lo^v * lo^k := by rw [pow_add]
      _ ≤ p^(2^v-1) * (p+1)^k := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right hp.pos he))
        (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := Nat.mul_le_mul_left _ ih
theorem Chain.zero {lo n : ℕ} (c : Chain lo 0 n) : n = 1 := by
  generalize hk : 0 = k at c
  cases c with
  | one => rfl
  | step hp hlo hv tail => omega
private theorem fN {p v : ℕ} (hp : p.Prime) (av : 7 ≤ p) (hv : 0 < v) :
    p^(2^v-1) ≡ p [MOD 24] := by
  have hh (q : ℕ) (hq : 2 ≤ q) (hq' : q < p) : p % q ≠ 0 := by
    intro h
    have := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have a2 : ∀ s : Fin 24, s.val%2 ≠ 0 → s.val%3 ≠ 0 → s.val^2 % 24 = 1 := by decide +kernel
  have a := a2 ⟨p%24, Nat.mod_lt p (by decide)⟩
  have h2 : (p%24)%2 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]; exact hh 2 (by decide) (by omega)
  have h3 : (p%24)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]; exact hh 3 (by decide) (by omega)
  have hs : p^2 ≡ 1 [MOD 24] := by
    change p^2 % 24 = 1
    rw [Nat.pow_mod]
    exact a h2 h3
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  have a3 : 0 < 2^v := by positivity
  have e : 2^(v+1)-1 = 2*(2^v-1)+1 := by rw [pow_succ]; omega
  rw [e, pow_succ, pow_mul]
  simpa using (hs.pow (2^v-1)).mul (Nat.ModEq.refl p)
theorem dB {base p v : ℕ} (hp : p.Prime) (a2 : 7 ≤ p) (hv : 0 < v)
    (hm : (base*p^(2^v-1)) % 24 = 19) : p % 24 = (19*(base%24))%24 := by
  have he := (Nat.ModEq.refl base).mul (fN hp a2 hv)
  have h : (base*p)%24 = 19 := Eq.trans (show (base*p)%24 = _ from he.symm) hm
  have a3 : ∀ a r : Fin 24, (a.val*r.val)%24 = 19 → r.val = (19*a.val)%24 := by decide +kernel
  apply a3 ⟨base%24,Nat.mod_lt _ (by decide)⟩ ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simpa only [← Nat.mul_mod] using h
def aj (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && aj visit cap exp step fuel (start+step) else true
theorem aq (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : aj visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [aj, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu
def aP (bound : ℕ) (Y R : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let a3 := (lo/24)*24 + (19*(base%24))%24
    aj (fun p => decide (p < lo) || !Y p || R (base*p^ex)) cap ex 24 (bound+1) a3
  else
    aj (fun p => !Y p || a2 remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo
def verify (bound : ℕ) (Y R : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => R base
  | depth+1, k, lo, base =>
    if k = 0 then R base
    else (List.range k).all fun j => aP bound Y R
      (verify bound Y R depth) k lo base (j+1)
theorem cv (bound : ℕ) (Y R : ℕ → Bool)
    (b2 : ∀ p : ℕ, p.Prime → Y p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (c1 : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (av : (base*n)%24 = 19)
    (checked : verify bound Y R depth k lo base = true) : R (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,verify] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [verify,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have c2 : v-1 < v+k := by omega
      have hi := checked (v-1) c2
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have br : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have a3 : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ br)).trans hbound
      have cp : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (a3.trans (Nat.div_le_self _ _))
      have b3 : v+k-v = k := by omega
      by_cases hk : k=0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at av hbound ⊢
        have hr := dB hp (c1.trans hlp) hv av
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have a2 : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [aP,b3,ite_true] at hi
        have hh := aq _ _ _ _ _ start j hi hj
          (by simpa only [a2,Nat.add_zero] using a3)
        rw [a2] at hh
        simpa [not_lt.mpr hlp,b2 p hp,e] using hh
      · simp only [aP,b3,if_neg hk] at hi
        have a2 : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [a2] using a3)
        rw [a2] at hh
        simp only [b2 p hp,Bool.not_true,Bool.false_or] at hh
        have c0 :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using av) hh
        simpa only [Nat.mul_assoc] using c0
theorem xw (Y R : ℕ → Bool)
    (av : ∀ p : ℕ, p.Prime → Y p = true)
    (checked : verify 213536830506 Y R 7 7 7 1 = true)
    (a3 : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → R (m+6) = false)
    (m : ℕ) (hp : m.Prime) (br : m%24=13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (a2 : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have c0 : (m+6).divisors.card = 2^7 := by
    simpa [ht] using a2 6 (by decide)
  have b2 (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have b3 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,b3⟩) hc
  have rep := dP 7 (m+6) 7 (by omega) c0 b2
  have yes := cv 213536830506 Y R av 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [a3 m small hp br hh hc a2] at yes
end D.a0
end
section
namespace D.V
open a0 (aj aq)
def aa (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0
theorem f4 (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ aa (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]
def W (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1
theorem al (t : ℕ) : W t=0 ∨ 2^(W t-1)<t := by
  by_cases h : t ≤ 1
  · simp [W,h]
  · right
    simp only [W,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega
private theorem count_pos {lo t n : ℕ} (c : af lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih
private theorem bh {lo t n : ℕ} (c : af lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega
def aP (bound modulus : ℕ) (N R : ℕ → Bool)
    (ab : ℕ → ℕ → List ℕ) (a3 : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let a2 := t/d
  if a2=1 then
    (ab base e).all fun r =>
      aj (fun p => decide (p<lo) || !N p || R (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    aj (fun p => !N p || a3 a2 (p+1) (base*p^e))
      (bound/base) (e+W a2) 1 (bound+1) lo
def verify (bound modulus : ℕ) (N R : ℕ → Bool) (a2 : ℕ → List ℕ)
    (ab : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && R base
  | depth+1, t, lo, base =>
    if t=1 then R base else (a2 t).all fun d =>
      aP bound modulus N R ab
        (verify bound modulus N R a2 ab depth) t lo base d
theorem cv (bound modulus a3 : ℕ) (N R : ℕ → Bool)
    (b2 : ℕ → List ℕ) (ab : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (c2 : ∀ d u : ℕ, 2≤d → 0<u → d ∈ b2 (d*u))
    (c1 : ∀ base p e : ℕ, a3≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ ab base e)
    (depth lo t n base : ℕ) (hb : 0<base) (dg : a3≤lo)
    (av : ∀ p : ℕ, p.Prime → p ∣ n → N p=true)
    (c : af lo t n) (hbound : base*n≤bound) (a2 : allowed (base*n))
    (checked : verify bound modulus N R b2 ab depth t lo base=true) :
    R (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [bh c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have c0 := av p hp pd
      have dn (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : N q=true :=
        av q hq (dvd_mul_of_dvd_right hd _)
      have b3 := count_pos tail
      have dm : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) b3
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg dm,List.all_eq_true] at checked
      have choice := checked (e+1) (c2 (e+1) t (by omega) b3)
      have br : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have da : p^(W t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.ax (by omega) (al t))
      have cap : p^(e+W t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ da)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+W t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := bh tail ht
        subst u
        simp only [Nat.mul_one] at a2 hbound ⊢
        simp only [aP,br,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have db := choice (p%modulus) (c1 base p e (dg.trans hlp) hp he a2)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have cp : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have dv : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := aq _ _ _ _ _ s j db cp (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,c0] using hh
      · simp only [aP,br,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [c0,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          dn tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using a2) hh
        simpa [Nat.mul_assoc] using next
end D.V
end
section
namespace D
def eE (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 7 → (m + i).divisors.card = 2 ^ i * m.divisors.card
theorem ds {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ n.primeFactorsList.length := by
  have hf := ArithmeticFunction.cardFactors_eq_sum_factorization (n := n)
  simp only [ArithmeticFunction.cardFactors_apply, Finsupp.sum, Nat.support_factorization] at hf
  rw [Nat.card_divisors hn, hf]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, 2 ^ n.factorization p :=
      Finset.prod_le_prod' fun _ _ => Nat.lt_two_pow_self
    _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
def Covers (b mask : ℕ) : Prop :=
  ∀ p : Fin b, p.val.Prime → p.val ∣ mask
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
theorem mQ {q b mask h : ℕ} (hq : q ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (hg : q.Coprime mask) (hu : q < b ^ (h + 1)) : q.divisors.card ≤ 2 ^ h := by
  have av (p : ℕ) (hp : p ∈ q.primeFactorsList) : b ≤ p := by
    by_contra! hh
    have hd := hc ⟨p, hh⟩ (Nat.prime_of_mem_primeFactorsList hp)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hd⟩) hg
  have a2 := q.primeFactorsList.pow_card_le_prod b av
  rw [Nat.prod_primeFactorsList hq] at a2
  have a3 : q.primeFactorsList.length ≤ h := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_right hb hh).trans a2)) hu
  exact (ds hq).trans (Nat.pow_le_pow_right (by decide) a3)
def aZ (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)
theorem cV {d : ℕ} (hd : d ≠ 0) : aZ d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [aZ, Nat.primeFactorsList_count_eq, Nat.primeFactors]
structure Rule where
  offset : ℕ
  smooth : ℕ
  cap : ℕ
  mask : ℕ
  offset_lt : offset < 7
  excludes : ∀ q : ℕ, q ≠ 0 → q.Coprime mask → q < cap →
    (smooth * q).divisors.card < 3 * 2 ^ offset
def u5 (i d b mask h td : ℕ)
    (hi : i < 7) (hd : d ≠ 0) (hb : 0 < b) (hc : Covers b mask)
    (ht : aZ d = td) (hu : td * 2 ^ h < 3 * 2 ^ i) : Rule where
  offset := i
  smooth := d
  cap := b ^ (h + 1)
  mask := d * mask
  offset_lt := hi
  excludes := by
    intro q hq hg a2
    obtain ⟨a3, av⟩ := Nat.coprime_mul_iff_right.mp hg
    rw [a3.symm.card_divisors_mul, ← cV hd, ht]
    exact (Nat.mul_le_mul_left td (mQ hq hb hc av a2)).trans_lt hu
theorem eT {r : ℕ} (hr : 2 ≤ r) : 3 ≤ (r*r).divisors.card := by
  have h1 : 1 < r := by omega
  have a2 : r < r*r := by nlinarith
  have hn : r*r ≠ 0 := by positivity
  have hs : ({1,r,r*r} : Finset ℕ) ⊆ (r*r).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with h | h | h <;> subst d <;> simp [Nat.mem_divisors, hn]
  have hz := Finset.card_le_card hs
  simpa [ne_of_lt h1, ne_of_lt a2, ne_of_lt (h1.trans a2)] using hz
def Rule.accepts (w : Rule) (r : ℕ) : Bool :=
  let n := r*r + w.offset
  let q := n / w.smooth
  w.smooth * q == n && q < w.cap && q.gcd w.mask == 1
theorem Rule.sound (w : Rule) {r : ℕ} (hr : 2 ≤ r) (hw : w.accepts r = true) :
    ¬eE (r*r) := by
  let q := (r*r + w.offset) / w.smooth
  change (w.smooth*q == r*r+w.offset && q < w.cap && q.gcd w.mask == 1) = true at hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
  obtain ⟨⟨heq,a2⟩,hg⟩ := hw
  have hq : q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at heq
    have : 0 < r*r := by positivity
    omega
  have ht := w.excludes q hq hg a2
  rw [heq] at ht
  intro a3
  rw [a3 w.offset w.offset_lt] at ht
  have hs := Nat.mul_le_mul_left (2 ^ w.offset) (eT hr)
  omega
def c5 (start stop : ℕ) : Prop :=
  ∀ r : ℕ, start ≤ r → r < stop → ¬eE (r*r)
theorem c5.join {a b c : ℕ} (hl : c5 a b) (hr : c5 b c) :
    c5 a c := by
  intro r ha hc
  by_cases h : r < b
  · exact hl r ha h
  · exact hr r (by omega) hc
structure ek where
  base : ℕ
  mask : ℕ
  pos : 0 < base
  cover : Covers base mask
structure aw where
  offset : ℕ
  smooth : ℕ
  height : ℕ
  count : ℕ
  offset_lt : offset < 7
  smooth_ne : smooth ≠ 0
  count_eq : aZ smooth = count
  limit : count * 2 ^ height < 3 * 2 ^ offset
def aw.rule (f : aw) (c : ek) : Rule :=
  u5 f.offset f.smooth c.base c.mask f.height f.count
    f.offset_lt f.smooth_ne c.pos c.cover f.count_eq f.limit
def e8 : ℕ → ℕ → ℕ × ℕ
  | 0, bits => (0, bits)
  | fuel+1, bits =>
    if bits % 2 = 0 then (0, bits / 2)
    else
      match e8 fuel (bits/2) with
      | (n, rest) => (n+1, rest)
def xH (a2 : ℕ → ℕ → aw) (ao : ℕ → ℕ → ek)
    (r bits : ℕ) : Rule × ℕ :=
  match e8 64 bits with
  | (n, rest) =>
    let f := a2 (r % 210) n
    let q := (r*r + f.offset) / f.smooth
    (f.rule (ao f.height q), rest)
def cT (choose : ℕ → ℕ → Rule × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, r, bits =>
    match choose r bits with
    | (w, a2) => w.accepts r && cT choose len (r+1) a2
theorem xq (choose : ℕ → ℕ → Rule × ℕ) (len start bits : ℕ)
    (a3 : 2 ≤ start) (hc : cT choose len start bits = true) :
    c5 start (start + len) := by
  induction len generalizing start bits with
  | zero => intro r h₁ h₂; omega
  | succ len ih =>
    obtain ⟨w,z,a2⟩ : ∃ w z, choose start bits = (w,z) := ⟨_,_,rfl⟩
    simp only [cT, a2, Bool.and_eq_true] at hc
    obtain ⟨hw,av⟩ := hc
    intro r b3 b2
    by_cases heq : r = start
    · subst r
      exact w.sound a3 hw
    · exact ih (start+1) z (by omega) av r (by omega) (by omega)
end D
end
section
namespace D.aS
open V (W al)
theorem c8 {n r : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (a2 : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q)
    (three : 3 ∣ n.divisors.card) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n ∧ p^2 * r^(W n.divisors.card - 2) ≤ n := by
  have chain := ar n 0 hn (fun _ _ _ => Nat.zero_le _)
  obtain ⟨p, hp, ps⟩ := af.g1 Nat.prime_three chain three
  change p^2 ∣ n at ps
  refine ⟨p, hp, ps, ?_⟩
  obtain ⟨u, hu⟩ := ps
  have un : u ≠ 0 := fun h => hn (by simp [hu,h])
  have ud : u ∣ n := hu ▸ dvd_mul_left u _
  have lower (q : ℕ) (hq : q ∈ u.primeFactorsList) : r ≤ q :=
    a2 q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans ud)
  have prod := u.primeFactorsList.pow_card_le_prod r lower
  rw [Nat.prod_primeFactorsList un] at prod
  have len : n.primeFactorsList.length = 2 + u.primeFactorsList.length := by
    change ArithmeticFunction.cardFactors n = 2 + ArithmeticFunction.cardFactors u
    rw [hu, ArithmeticFunction.cardFactors_mul (pow_ne_zero _ hp.ne_zero) un,
      ArithmeticFunction.cardFactors_apply_prime_pow hp]
  have cH : W n.divisors.card ≤ n.primeFactorsList.length := by
    rcases al n.divisors.card with zero | low
    · omega
    · by_contra! bad
      have upper := ds hn
      have a3 := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show n.primeFactorsList.length ≤ W n.divisors.card - 1 by omega)
      omega
  exact (Nat.mul_le_mul_left (p^2)
    ((Nat.pow_le_pow_right hr (show W n.divisors.card-2 ≤ u.primeFactorsList.length by omega)).trans prod)).trans_eq hu.symm
theorem eY {n r ao mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (a3 : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (covered : ∀ q : ℕ, q.Prime → q ≤ ao → q ∣ mask)
    (small : n < (ao+1)^2 * r^(W n.divisors.card - 2))
    (a9 : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := c8 hn hr a3 three
  have av : p ≤ ao := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(W n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : ao+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (covered p hp av)
  have a2 : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd a2 ((Nat.dvd_mod_iff a2).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff a2).mp (pg.trans a9))
end D.aS
end
section
namespace D.au
def bQ (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := bQ p k (n/p)
      (er.1+1, er.2)
    else (0,n)
theorem dY (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    bQ p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [bQ,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [bQ,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]
def c6 : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := bQ p 48 n
    if t % (er.1+1) = 0 then c6 ps er.2 (t/(er.1+1)) else none
def strip (n t : ℕ) : Option (ℕ × ℕ) := c6 [2,3,5,7] n t
theorem fw (ps : List ℕ) (n t : ℕ)
    (N : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card=t) :
    ∃ r t', c6 ps n t = some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      r∣n ∧ ∀ p∈ps, ¬p∣r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := N p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have a2 : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := a2 ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using a2.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have a3 : (e+1)*u.divisors.card=t := by
      rw [←ht,←a2,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have br : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,a3.symm⟩
    have b2 : u.divisors.card=t/(e+1) := by
      rw [←a3,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,av⟩ := ih u (t/(e+1)) (fun q h => N q (by simp [h])) un b2
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [c6,dY p 48 n hp.one_lt hn]
      change (if t%(e+1)=0 then c6 ps u (t/(e+1)) else none)=_
      rwa [if_pos br]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | b3
      · exact pu (hd.trans ru)
      · exact av q b3 hd
theorem cx {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    ∃ r t', strip n t=some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      (∀ p : ℕ, p.Prime → p∣r → 11≤p) := by
  have N : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,a2⟩ := fw _ n t N hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact a2 p (cases ⟨p,small⟩ hp) hd
end D.au
end
section
namespace D.S
def ao (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 53
  | 1 => 251
  | 2 => 997
  | 3 => 4093
  | 4 => 16381
  | _ => 65521
def value (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 0x1c443f2f861d29c3a
  | 1 => 0x75876a8b2c6d3039b0cd06a3aab1d037bd5fdf2eab001d7b6d95221389e29429d5b3ca94ca545d023e06
  | 2 => 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
  | 3 => 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
  | 4 => 0x8c8adb36af6569a95372224afa6da5e9f7501a21daf44994283fd93c9928ff0472b37b16bd0f2938b4c7a7074b686bb867da86dc734fd61429733b6502c3789c29a37c433893c067b34c9cebb7cbf10e1d522c8c6743ab6b89b086d703cd88b3ae7627078e12a50f457af020bf21024dc42651e6116efcd649c122ec536dbbaff3289118d8c5a30d4e689a12e829b711ec7571e4702a79d15e52ea9cabe7cb7ad77f016d16db34bb559c53a1a6fe088c18a0d2b252a40f70a1a891f54e9c078d4447cf31b1aec3e49b95db90047e3b6ddd1d5b8f672e72c6cdbca823b35267959a71c0ee8774347c2892d6b4052f05ad3d4f7ccb469f114e4182da9eff9e61a9ebec0cf963430ebdd89296e941a547eda6ef7b814d202d4f5cf61d4d1c0f4b67cb9d13b53148151848762f3b5ca0a067c3e93a5a5b33b3808b19c61e81d571b79deeaa6245ac6fb91299b7b73705cfa16580b4ee9dc6fe1a158b662e6679050a5fb25752872516aff93f840e95d2f1a68b8d499ecef4521d7069b6a2ef0c45fa8f2cfbeaf2beec4a0b0787ea11b529adfdc3828124aac248571edd2f337b6918bfd2bdd3ed24897bcd1970b13ae244d644bdb9a06c7f800cef01aed1393aa63b93477593f54226e80a824104dc5ac72440be06ea0e2bb67fdca846f83410d2ec825f660d813e733c1cc68ea0d0865d4cad4e38c99897f54ed628e6f801624549ec72b171eabf9af5b9b227a2dcc73bfdabbf48147bfaed86fdcceb94a5c8abd392fc04dca04dc799bd5276616c36e3626abfa8ced9a685dc65dd231eab0e57f5a60ee2fc46bb0a3cd2b5ff170de6c80e91854cf8e1a2c79f2395965c33a1e23996d9a91fb8dc5f838f099e8c0327d45f08670c28b9e520b32c15a81dc62a245ded473078720a6a9a595c76a40ab87ca792a09f2c4f564267708bfde96fa7acc97744010619736afd70a44158cbac991ad0364ebb3887d5a72a2b0e3c0fa2df5d4f0249dff1379a482a66899ff8c73cc33d195a2b2916f1941df16cb2d5d57cc4a27646012656b6b5c1e096d919118df5a0adca81b6c08d570da1f8c23a110c4e12765b8b037ee785347452636cbb93ebcf5c650e551a559615b40a791040aeec4a695117dc1c4e2b426e60d1be5494aba0f9bcaeaa1a324891f07b2d23bf64dcacb23d329e2f3c5166ef502d4289284b2f4b13afd7eb97849d26250adaf96e6b850c315bf9a7df0fb8765ccc8a05d198a6e510c47fd515d1b2e98a52cd40b1ea231cd9e34218f3bc3b4c2d8cdcf3ae60c2cbebb8a50d7f41c2fe5f9269ca4b967d38aba99f7972948d3d8bf801af18224dd4d6af8645eea822523ed4e50126e62048cbd4f029ed89a058d0a937e761cb9d9d8633a35f6a87fc85653ddaf880a6a29a4ca100f2891b5162c5c7fd45fef2393997fb9a3c2d3f1d46f599a376a6a3676af79387ef4a6d8cd7d6171785eb8d42291531afcc0942899fdaa9ca8b70fb960c7967fc7537a3cffb2b426e0f3fc9b0eb4694a5ff6365a481c6133c0acb3c20e262cfcd3e0707b0407f5266d09bb2626190c28db2ccffa0254f6a21c16d9efae081bf0d9b9e70a4b78fc226e8f6805db9466ac4fb8747d4eaabbeb1a4dfd9b2f8d8fc4b733807bbd4054fbdff024780a7a1de8b476dd165250286a22d2563f6d786957489807f5200a4e4493f239555bf93ca515d5f183ff08c5c12eda23f9887a655a312bed9d3ad969add6fdb8e34e4bed5d1567b44f45a0057307021aabbef3929cf8996576f0029785dda3718cb7481e897f348fa4efc445de15533c3502104eda177c96da11748422ba332502f7d5dffcb944f53be3623c87e8d6131d8922161220d4af7dcb59236ad663e7a85d6dd49390f7b702233f9be052f7e659d9fae62dc1041744681d2fd4671abb7666b03641cd8367f9c514c58eaefd5410198d89a31773f8b45a710f99008a7c595195b518cec9ff3ee02e91e493069c6e91c8f73ca350e3ef3a4f7f4bc854b370b0c6293ba0c8777e6b4c55afb46c82ef1bf0174bc99b16a8e91fb663f8feb31209ea35a2f3c36ab972ed4e11c4fd3a3a43333a86f4f4bb10576d1f14ff81f4d3d22063e4c4313893f487d404518e04fe771ba18f10597ee160e1a4dc8ad0ea329ab5cfa3d2ba1a06b413c6de8fcdc182b2452e3ac895afef18c62d3e4b4d2c134500515990def467cf31d6a47d86e22dd9aed7a6ab778618cf70a9673e159442002933d0cfb0d77b8105a7a24ac83db9cfc5dc2826bd7c4c22395180c289d65badb31a6d690ade53bae43de95b6ed9302e7cc0382d145dbdc764d3beadb48a31b9040f5a53629bad66ec5b116f3277c95f667ccc8ac8b49373cdffdec8256d62fa392f39cd863aa39582f9ef082054f8b7115c5fa772f4322e371b1d82c4f086ed1b1d879c56762bf361cbfb2cf30fcad2f6a1b3825011d7019cd3e238706f50e5fe77103c5e7175e5d99736e26cf63bf7e29740d9089ef78c90cb60f882fb9a1e417a16de56f3a5d2395e83bd658708a4d0299814070a2961bbade9138a1fc4936f74adad188dc24cb28e57e6009149987301bd4bb49b9ceeb633891e93a17a8b185f454ac197c38cb12429c5a38d2280fae3bf39d80353247d94046a1fcb64873843d7a57dcdac1caae98ba0c5123dac69c942792b73b85472822680a51aaeac2b9542ef0a51f5e93c8ec4a0e967f32c8a0c5e350446b127ce528d6538f567a689d6cb8a14a528c21af79ccc0aa0b7606dfb768f46ddfe5f9581b578b4a26ea15008e633175ae2bfb98ace643a9d60064b808949861482b147a3adc400fb3acbe59d65314e8b0391f747c70a3d220cb046ce4ca60c41f4e9f0a63d5bea3181ef83cbab20b74f1a7cfe7dce0e57f2e930a53c2599cf10686711aa29c59cfb8dcf3c2bfbc7c2809a6e5ca277902bcc1d1defff69875199411e42e808e8cb3563791022962ae7dc0ba55f7d9a025b1fb6f4833129c2356ac954edb3b8b161b514b79af81a4867e2ae25c7fff1bae251b41c1386f1506e9902c30e938b7578444726f20998c01dcdf64c4d61bb4046a51522e82a283298da25f010f36b162750ea6ff241c8bc4fd49dc8aefe21f556cd4c8e20c57ba044135e4e2599c2aea0306161962f07eb1fec12819940c4cddb6b4a56cf891c75198f94a2392d2cd04edb49280c32a25ff21b70401f93bed118e9107b7acdf4a3e51d78cb5deb321d14aaef369232b4c92b917c1a39f1a31b8d6abe215bb793cfdb2dd5c696290b6dde0332cf5fcdf5a28570481329c77fa35047393544d290dc16ed5f6132aaef70b4e6035b7966aa0456897ca756d421c9776d08ed3b296fcf98b711aa4790ec9ce5d412217386f09cb27819ba4f45864b0857d3c0bbd4e022a65ccff7d0777a619a082375f1d243b831d13c433f6ffff4448728ecc81b0951e9d966edc4dd6bb0c546dba09258b3558cc25147ae8270ed39a365845174afe674acb687be74f28478ce1a956f34f0acc02a43be894f98287b782fe5e3a0203cd9b9523b9a29cffbbd9c5317543cba6333543f9315765b78f3f9c4914d46795b2d6bf9e523d70cc4036fef44d7cd82668b8b2b3bf1a93eeb7d866745f95767fe38f14e8fdcaad7657cfbf40718e6946f2384b8b3fb89f02cc5247e4604dc01a0694366605af6f493ef83d1841590908a3168c8a359732f4e8c3ca7dbc07344a234f93888c13781516853bc26859bde283e7ba8a0bdab01a8f75329a6fb43331a26cb127c54db43d22dfad4e0c5a2872e625e8ceefe4069422964194a4e11c339763abb1718f4571682ff140624686978f61b4620dac0ce274069bd2d8d05cd88fa455166cf4183ca988f8bbb1f76fc45e296d95ab4184ee17df540ec720f8e6d95cdacfadeddd1a8a284a2a5a3498332839f9058da07f9a481c1a920398b06d76ce432d760af696a4a1b07b70dca2e31cad5a3ffd83ab5b6db2766927617df5c8ffb90f6e145256e85e76a3f62d06e2c862f9678084a6afbd061519f77267a7367abc67c3392aca512497e68a307844faf07879902f95e10984c64aa741561742aa4620d99676380a1f5dc7a0386af6a2bdc767b8085762da40a334c35e4ecfb78b7d931159ddae4462e44d293f2
  | _ => 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2
end D.S
namespace D.S.aX
def cy (d k : ℕ) : ℕ := (2 ^ (d * k) - 1) / (2 ^ d - 1)
private def b9 (d k : ℕ) : ℕ := ∑ i ∈ Finset.range k, 2 ^ (d * i)
private theorem dT (d k : ℕ) :
    b9 d (k + 1) = b9 d k + 2 ^ (d * k) := by
  simp [b9, Finset.sum_range_succ]
private theorem l5 {d : ℕ} (hd : 0 < d) (k : ℕ) :
    b9 d k < 2 ^ (d * k) := by
  induction k with
  | zero => simp [b9]
  | succ k ih =>
    have a2 : d * k + 1 ≤ d * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [dT]
    calc
      b9 d k + 2 ^ (d * k) < 2 ^ (d * k) + 2 ^ (d * k) := by omega
      _ = 2 ^ (d * k + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ 2 ^ (d * (k + 1)) := Nat.pow_le_pow_right (by decide) a2
theorem fb {d : ℕ} (hd : 0 < d) (k : ℕ) :
    cy d k = ∑ i ∈ Finset.range k, 2 ^ (d * i) := by
  have hpow : 2 ≤ 2 ^ d := by
    have h := Nat.one_lt_two_pow (Nat.ne_of_gt hd)
    omega
  simpa only [cy, ← pow_mul] using (Nat.geomSum_eq (m := 2 ^ d) hpow k).symm
private theorem fH {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (b9 d k).testBit n = true ↔ ∃ j < k, d * j = n := by
  induction k with
  | zero => simp [b9]
  | succ k ih =>
    rw [dT, ← Nat.or_two_pow_eq_add_of_lt (l5 hd k), Nat.testBit_or]
    simp only [Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j, hj, he⟩ | he)
      · exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
      · exact ⟨k, Nat.lt_succ_self k, he⟩
    · rintro ⟨j, hj, he⟩
      by_cases h : j < k
      · exact Or.inl ⟨j, h, he⟩
      · have heq : j = k := by omega
        exact Or.inr (heq ▸ he)
theorem f5 {d : ℕ} (hd : 0 < d) (k n : ℕ) :
    (cy d k).testBit n = true ↔ n < k * d ∧ d ∣ n := by
  rw [fb hd]
  change (b9 d k).testBit n = true ↔ _
  rw [fH hd]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hj hd, ⟨j, rfl⟩⟩
  · rintro ⟨hn, ⟨j, rfl⟩⟩
    refine ⟨j, (Nat.mul_lt_mul_left hd).mp ?_, rfl⟩
    simpa [Nat.mul_comm] using hn
end D.S.aX
namespace D.S
private theorem fO (n : ℕ) :
    primorial (n+1) = primorial n * (if (n+1).Prime then n+1 else 1) := by
  classical
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [*, mul_comm]
def bY : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, a, flags =>
    (if flags.testBit 0 then 1 else a+1) * bY k (a+1) (flags >>> 1)
theorem eM (n a flags : ℕ)
    (h : ∀ j < n, flags.testBit j = false ↔ (a + (j + 1)).Prime) :
    primorial (a+n) = primorial a * bY n a flags := by
  induction n generalizing a flags with
  | zero => simp [bY]
  | succ k ih =>
    have hs (j : ℕ) (hj : j < k) :
        (flags >>> 1).testBit j = false ↔ (a+1+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h (1+j) (by omega)
    have h0 := h 0 (by omega)
    simp only [Nat.zero_add] at h0
    rw [show a+(k+1)=a+1+k by omega, ih (a+1) (flags >>> 1) hs, fO a, bY]
    cases hb : flags.testBit 0 <;> simp_all [mul_assoc]
end D.S
namespace D.S
def multiples (d : ℕ) : ℕ :=
  D.S.aX.cy d (65521 / d + 1) <<< (2*d)
private theorem fM {d n : ℕ} (hd : 0 < d) (hn : n ≤ 65521) :
    (multiples d).testBit n = true ↔ 2*d ≤ n ∧ d ∣ n := by
  rw [multiples, Nat.testBit_shiftLeft]
  by_cases a2 : 2*d ≤ n
  · simp only [a2, decide_true, Bool.true_and, true_and]
    rw [D.S.aX.f5 hd]
    have lower : 65521 < (65521 / d + 1)*d := by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ 65521 hd
    have hdiv : d ∣ 2*d := by simp
    simpa only [show n-2*d < (65521/d+1)*d by omega, true_and] using
      (Nat.dvd_sub_iff_left a2 hdiv)
  · simp [a2]
def bg (d : ℕ) : Bool := (2 ≤ d) && (d == 2 || d % 2 != 0) &&
    (d == 3 || d % 3 != 0) && (d == 5 || d % 5 != 0) && (d == 7 || d % 7 != 0)
private theorem cL {d : ℕ} (h : bg d = true) : 2 ≤ d := by
  simp only [bg, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1
private theorem fu {d : ℕ} (hd : d.Prime) : bg d = true := by
  have keep (q : ℕ) (hq : 2 ≤ q) : (d == q || d % q != 0) = true := by
    by_cases h : d % q = 0
    · rcases (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero h) with a2 | rfl
      · omega
      · simp
    · simp [h]
  simp only [bg, hd.two_le, decide_true, keep 2 (by decide), keep 3 (by decide),
    keep 5 (by decide), keep 7 (by decide), Bool.and_self]
def flags : ℕ → ℕ
  | 0 => 3
  | k+1 => if bg (k+1) then flags k ||| multiples (k+1) else flags k
private theorem jv {n : ℕ} (hn : n ≤ 65521) (k : ℕ) :
    (flags k).testBit n = true ↔ n < 2 ∨
        ∃ d : ℕ, bg d = true ∧ d ≤ k ∧ 2*d ≤ n ∧ d ∣ n := by
  induction k with
  | zero =>
    have a3 : (3:ℕ).testBit n = true ↔ n < 2 := by
      change ((2:ℕ)^2-1).testBit n = true ↔ _
      rw [Nat.testBit_two_pow_sub_one]
      simp
    simpa [flags,bg] using a3
  | succ k ih =>
    rw [flags]
    by_cases p : bg (k+1) = true
    · simp only [p, if_true, Nat.testBit_or, Bool.or_eq_true, ih, fM (by have := cL p; omega : 0 < k+1) hn]
      constructor
      · rintro ((h|⟨d,hd,a2,hs,hv⟩)|⟨hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
        · exact Or.inr ⟨k+1,p,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,a2,hs,hv⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le a2 with h|rfl
          · exact Or.inl (Or.inr ⟨d,hd,by omega,hs,hv⟩)
          · exact Or.inr ⟨hs,hv⟩
    · rw [if_neg p, ih]
      constructor
      · rintro (h|⟨d,hd,a2,hs,hv⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d,hd,by omega,hs,hv⟩
      · rintro (h|⟨d,hd,a2,hs,hv⟩)
        · exact Or.inl h
        · have av : d ≠ k+1 := by rintro rfl; exact p hd
          exact Or.inr ⟨d,hd,by omega,hs,hv⟩
theorem iE {n : ℕ} (hn : n ≤ 65521) :
    (flags 255).testBit n = false ↔ n.Prime := by
  rw [Bool.eq_false_iff]
  change (¬ (flags 255).testBit n = true) ↔ _
  rw [jv hn]
  constructor
  · intro h
    by_contra nh
    have a3 : 2 ≤ n := by by_contra! small; exact h (Or.inl small)
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hd := hp.two_le
    have a2 := Nat.minFac_sq_le_self (by omega : 0 < n) nh
    have bound : n.minFac ≤ 255 := by
      by_contra! hx
      have := Nat.pow_le_pow_left (by omega : 256 ≤ n.minFac) 2
      omega
    exact h (Or.inr ⟨n.minFac,fu hp,bound,(Nat.mul_le_mul_right _ hd).trans
      (by simpa [pow_two] using a2),Nat.minFac_dvd _⟩)
  · rintro hp (h|⟨d,hd,_,hs,hv⟩)
    · have := hp.two_le; omega
    · exact (Nat.prime_def_lt'.mp hp).2 d (cL hd) (by have := cL hd; omega) hv
end D.S
namespace D.S
def cb : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, n, bits => bY n a bits
  | h+1, a, n, bits =>
    let k := n / 2
    cb h a k (bits % 2^k) *
      cb h (a+k) (n-k) (bits >>> k)
theorem eL (h a n bits : ℕ)
    (good : ∀ j < n, bits.testBit j = false ↔ (a+(j+1)).Prime) :
    primorial (a+n) = primorial a * cb h a n bits := by
  induction h generalizing a n bits with
  | zero => exact eM n a bits good
  | succ h ih =>
    let k := n / 2
    have hk : k ≤ n := Nat.div_le_self _ _
    have left (j : ℕ) (hj : j < k) :
        (bits % 2^k).testBit j = false ↔ (a+(j+1)).Prime := by
      simpa only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] using good j (by omega)
    have right (j : ℕ) (hj : j < n-k) :
        (bits >>> k).testBit j = false ↔ (a+k+(j+1)).Prime := by
      rw [Nat.testBit_shiftRight]
      simpa only [Nat.add_assoc] using good (k+j) (by omega)
    rw [show a+n = a+k+(n-k) by omega, ih (a+k) (n-k) _ right, ih a k _ left]
    exact Nat.mul_assoc _ _ _
def ey (bits depth start len : ℕ) : ℕ :=
  cb depth start len ((bits >>> (start+1)) % 2^len)
theorem ft (bits depth start len : ℕ)
    (hb : ∀ n ≤ 65521, bits.testBit n = false ↔ n.Prime)
    (hr : start+len ≤ 65521) :
    primorial (start+len) = primorial start * ey bits depth start len := by
  apply eL
  intro j hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp only [hj, decide_true, Bool.true_and]
  have := hb (start+1+j) (by omega)
  simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this
end D.S
namespace D.S
private def ew (a len : ℕ) := ey (flags 255) 9 a len
private theorem fS (a len : ℕ) (hr : a + len ≤ 65521) :
    primorial (a + len) = primorial a * ew a len :=
  ft _ _ _ _ (fun _ hn => iE hn) hr
private theorem advance (a len x y : ℕ) (hr : a + len ≤ 65521)
    (a2 : primorial a = x) (step : x * ew a len = y) :
    primorial (a + len) = y := by
  rw [fS a len hr, a2, step]
private theorem ez : primorial 53 = value 0 :=
  advance 0 53 1 (value 0) (by decide) primorial_zero (by decide +kernel)
private theorem eA : primorial 251 = value 1 :=
  advance 53 198 (value 0) (value 1) (by decide) ez (by decide +kernel)
private theorem eB : primorial 997 = value 2 :=
  advance 251 746 (value 1) (value 2) (by decide) eA (by decide +kernel)
private theorem eC : primorial 4093 = value 3 :=
  advance 997 3096 (value 2) (value 3) (by decide) eB (by decide +kernel)
private theorem eD : primorial 16381 = value 4 :=
  advance 4093 12288 (value 3) (value 4) (by decide) eC (by decide +kernel)
private theorem w1 : primorial 65521 = value 5 :=
  advance 16381 49140 (value 4) (value 5) (by decide) eD (by decide +kernel)
theorem dx (i : Fin 6) : value i = primorial (ao i) := by
  fin_cases i
  · exact ez.symm
  · exact eA.symm
  · exact eB.symm
  · exact eC.symm
  · exact eD.symm
  · exact w1.symm
theorem fl (i : Fin 6) : Squarefree (value i) := by
  rw [dx]
  exact squarefree_primorial _
theorem mD (i : Fin 6) {p : ℕ} (hp : p.Prime) (h : p ≤ ao i) :
    p ∣ value i := by
  rw [dx]
  exact hp.dvd_primorial_iff.mpr h
end D.S
end
section
namespace D.aI
private def ef : List (ℕ × ℕ × ℕ × ℕ) := [
  (166746132844, 6, 4, 16), (170987977924, 6, 0, 268),
  (96821685724, 6, 0, 76), (137320744324, 6, 0, 76),
  (162304981924, 6, 5, 81), (143923896124, 6, 4, 64),
  (207599207524, 6, 0, 236), (98058948124, 6, 1, 625),
  (94718041324, 6, 4, 16), (202166259124, 6, 1, 17125),
  (135024109324, 6, 4, 16), (91046716924, 6, 4, 512),
  (99515376724, 6, 0, 14044), (201461821324, 6, 4, 16),
  (163100813324, 6, 4, 16), (99924284524, 6, 4, 16),
  (115744953724, 6, 0, 4916), (142986267124, 6, 1, 1625),
  (156605990524, 6, 2, 10602), (124554938524, 6, 5, 124554938529),
  (95207182324, 6, 2, 673542), (193804836219, 6, 0, 81),
  (140254818219, 6, 5, 16), (197555538759, 6, 1, 40),
  (204110183650, 12, 0, 1850), (62316197050, 12, 6, 64),
  (85148666950, 12, 1, 85148666951), (83563051450, 12, 6, 64),
  (188566884724, 6, 0, 1348), (171733314747, 6, 5, 64),
  (36583258630, 12, 0, 2890), (89251809250, 12, 0, 250),
  (99503447350, 12, 0, 2050), (197273879644, 12, 0, 306532),
  (206930977324, 6, 4, 16), (190029325450, 12, 6, 16),
  (201505107370, 12, 6, 16), (138793512580, 12, 2, 138793512582),
  (111222752020, 12, 3, 111222752023), (131206950520, 12, 0, 40),
  (172075334920, 12, 0, 40), (140254818220, 12, 4, 16),
  (126890919150, 12, 2, 16), (73248773319, 6, 1, 40),
  (99941522, 6, 4, 99941526), (1832424722, 6, 2, 640484),
  (2938224482, 6, 3, 35400295), (4237705922, 6, 1, 6171),
  (9228154658, 6, 5, 2401), (27527495522, 6, 1, 1539483),
  (32218895858, 6, 1, 252339), (59153552882, 6, 1, 1809),
  (64175830322, 6, 0, 146882), (72375666722, 6, 5, 8281),
  (167482726322, 6, 6, 167482726328), (193590064322, 6, 0, 354482),
  (182924541339, 6, 0, 123), (126814717023, 6, 2, 88126975),
  (174894357471, 6, 1, 10144), (165370584219, 6, 1, 860),
  (114832113819, 6, 0, 237), (124683605469, 6, 1, 1370),
  (124683605470, 12, 0, 1370), (213057829671, 6, 0, 123),
  (115348492869, 6, 1, 130), (115348492870, 12, 0, 130),
  (100072142619, 6, 1, 86980), (116833393671, 6, 1, 776),
  (204110183649, 6, 1, 1850), (85148666949, 6, 0, 573),
  (83563051449, 6, 1, 1150), (154227533223, 6, 1, 632),
  (115752327321, 6, 0, 16257), (115752327322, 12, 3, 115752327325),
  (100893821673, 6, 0, 46239), (208217540721, 6, 1, 25978),
  (151077000369, 6, 0, 489), (70274865369, 6, 1, 170),
  (70274865370, 12, 0, 170), (208837990929, 6, 1, 1030),
  (197273879643, 6, 0, 237), (185782352673, 6, 5, 185782352678),
  (131440234647, 6, 1, 56872), (128043923547, 6, 3, 6252450),
  (139513532889, 6, 1, 260830), (139513532890, 12, 0, 260830),
  (117209468084, 6, 0, 116)]
def c7 (m K : ℕ) : Bool := ef.any (fun w => w.1 == m && w.2.1 == K)
private def valid (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let j := w.2.2.1
  let d := w.2.2.2
  let n := w.1+j
  let u := n/d
  let t := aZ d
  let target := 2^j*w.2.1
  decide (j<7 ∧ d≠0 ∧ d*u=n ∧ d.gcd u=1 ∧
    ((u=1 ∧ t≠target) ∨ (1<u ∧ (target%t≠0 ∨ target<2*t))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : ef.all valid = true := by decide +kernel
private theorem jN {u : ℕ} (h : 1<u) : 2 ≤ u.divisors.card := by
  have a2 : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz|hz <;> rw [hz] <;> apply Nat.mem_divisors.mpr
    · exact ⟨one_dvd _,by omega⟩
    · exact ⟨dvd_rfl,by omega⟩
  have c := Finset.card_le_card a2
  simpa [ne_of_lt h] using c
theorem fJ (m K : ℕ) (hk : c7 m K = true) :
    ¬ (∀ i : ℕ, i<7 → (m+i).divisors.card=2^i*K) := by
  intro run
  obtain ⟨⟨a,k,j,d⟩,mem,h⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  let u := (a+j)/d
  have hv := List.all_eq_true.mp checked (a,k,j,d) mem
  change decide (j<7 ∧ d≠0 ∧ d*u=a+j ∧ d.gcd u=1 ∧
    ((u=1 ∧ aZ d≠2^j*k) ∨ (1<u ∧ (2^j*k%aZ d≠0 ∨ 2^j*k<2*aZ d)))) = true at hv
  obtain ⟨hj,hd,hm,co,a2⟩ := of_decide_eq_true hv
  have b2 : d.Coprime u := co
  rw [cV hd] at a2
  have val : d.divisors.card*u.divisors.card=2^j*k :=
    (b2.card_divisors_mul.symm.trans (congrArg (fun x : ℕ => x.divisors.card) hm)).trans (run j hj)
  rcases a2 with ⟨hu,av⟩|⟨hu,rem|below⟩
  · exact av (by simpa [hu] using val)
  · exact rem (Nat.mod_eq_zero_of_dvd ⟨_,val.symm⟩)
  · have a3 := Nat.mul_le_mul_left d.divisors.card (jN hu)
    rw [val] at a3
    omega
end D.aI
end
section
namespace D.a5
open V
def bU : List (ℕ×ℕ) := [0,1,2,3,4,5].map fun i : Fin 6 => (S.ao i, S.value i)
private def Valid (z : ℕ×ℕ) := Squarefree z.2 ∧ ∀ p, Nat.Prime p → p≤z.1 → p∣z.2
private theorem cz (z : ℕ×ℕ) (h : z∈bU) : Valid z := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨S.fl i, fun _ hp h => S.mD i hp h⟩
def b8 (n weight : ℕ) : List (ℕ×ℕ) → Bool
  | [] => false
  | (c,p)::rest => if n < (c+1)^2 * weight then
      let a := p%n
      a % (n.gcd ((a*a)%n)) == 0
    else b8 n weight rest
private theorem fR {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    b8 n (11^(W n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [b8]
    split
    · rename_i hsmall
      have a2 := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact aS.eY hn (by decide : 0<11) hr a2.1 a2.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])
def term (n t : ℕ) : Bool := match au.strip n t with
  | none => true
  | some (u,v) => if v==1 then u != 1 else
      decide (u<11^W v) || ((v%3 == 0) && b8 u (11^(W v-2)) bU)
theorem cA {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,a2⟩ := au.cx hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := ar u 11 (by omega) a2
    have low := c.ax (by decide : 0<11) (al _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,fR (by omega) a2 div bU cz,Bool.and_false]
    · have a3 : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [a3]
def aB (m K : ℕ) (is : List ℕ) : Bool := is.any fun i => term (m+i) (2^i*K)
private theorem dO {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : aB m K is=false := by
  simp only [aB,List.any_eq_false]
  intro i a2 yes
  simp [cA (by omega : m+i≠0) (h i (hi i a2))] at yes
private theorem b4 {m K : ℕ} (h : ∀ i<7, (m+i).divisors.card=2^i*K) :
    aI.c7 m K=false := by
  by_contra! hn
  exact aI.fJ m K (by simpa using hn) h
def aU (m K skip : ℕ) : Bool := aB m K ([6,5,4,3,2,1,0].filter (·!=skip)) ||
  aI.c7 m K
def Q (l K : ℕ) : Bool := aB l K [5,4,3,2,1] ||
  ((term l K || aI.c7 l K) &&
    (term (l+7) (128*K) || aI.c7 (l+1) (2*K)))
theorem xD {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : aU m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [aU,dO hm h _ hi,b4 h]
theorem cJ {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : Q l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [Q,dO hl h _ hi,cA (by omega : l≠0) start,b4 h]
theorem cI {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : Q l K=false := by
  have common : aB l K [5,4,3,2,1]=false := by
    simp only [aB,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have a2 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [cA (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [Q,common,cA (by omega : l+7≠0) last,b4 h]
end D.a5
end
section
namespace D.Z
inductive aw where
  | left | right | Q | half
  deriving DecidableEq
def bound (f : aw) : ℕ := if f=.half then 106768415253 else 213536830506
def bG (f : aw) (K : ℕ) : ℕ := match f with
  | .left | .Q => 64*K
  | .right | .half => 32*K
def lower (f : aw) : ℕ := if f=.half then 5 else 3
def allowed (f : aw) (q : ℕ) : Bool := if f=.half then q%4 == 1 else true
end D.Z
end
section
namespace D.a0
theorem ed (f g : ℕ → Bool) (a2 : ∀ p, f p=true → g p=true)
    (cap exp step fuel start : ℕ) (h : aj f cap exp step fuel start=true) :
    aj g cap exp step fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hs : start^exp ≤ cap
    · simp only [aj,if_pos hs,Bool.and_eq_true] at h ⊢
      exact ⟨a2 start h.1,ih _ h.2⟩
    · simp [aj,hs]
private theorem g2 (bound : ℕ) (Y R : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (a2 : ∀ k l b, f k l b=true → g k l b=true)
    (k lo base v : ℕ) (h : aP bound Y R f k lo base v = true) :
    aP bound Y R g k lo base v = true := by
  by_cases hz : k-v=0
  · simpa only [aP,if_pos hz] using h
  · simp only [aP,if_neg hz] at h ⊢
    apply ed _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (a2 _ _ _)
def cw (bound : ℕ) (Y R : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => a2 0 k lo base || R base
  | depth+1, k, lo, base =>
    a2 (depth+1) k lo base ||
      (if k=0 then R base else (List.range k).all fun j =>
        aP bound Y R (cw bound Y R a2 depth) k lo base (j+1))
theorem xv (bound : ℕ) (Y R : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, a2 d k l b=true → verify bound Y R d k l b=true)
    (depth k lo base : ℕ) (h : cw bound Y R a2 depth k lo base=true) :
    verify bound Y R depth k lo base=true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [cw,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [cw,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k=0
    · simpa only [verify,if_pos hz] using (show R base=true by simpa [hz] using h)
    · simp only [verify,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact g2 _ _ _ _ _ ih _ _ _ _ (h j hj)
def eh (bound : ℕ) (Y R : ℕ → Bool) (row : ℕ) : Bool :=
  verify bound Y R (row%8) (row/8%8) (row/64%32768) (row/2097152)
def A (ok : ℕ → Bool) (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → ok i=true
structure M (ok : ℕ → Bool) (first last : ℕ) : Type where
  checked : A ok first last
theorem A.join {ok : ℕ → Bool} {a b c : ℕ} (l : A ok a b) (r : A ok b c) :
    A ok a c := by
  intro i a3 a2
  by_cases h : i < b
  · exact l i a3 h
  · exact r i (by omega) a2
def d9 (ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, start => ok start && d9 ok n (start+1)
theorem C (ok : ℕ → Bool) (len start : ℕ) (hh : d9 ok len start=true) :
    A ok start (start+len) := by
  induction len generalizing start with
  | zero => intro i h1 h2; omega
  | succ len ih =>
    simp only [d9,Bool.and_eq_true] at hh
    intro i a3 a2
    by_cases hi : i=start
    · simpa [hi] using hh.1
    · exact ih _ hh.2 i (by omega) (by omega)
def ct (a2 indexOf : ℕ → ℕ) (size depth k lo base : ℕ) : Bool :=
  let i := indexOf base
  let row := a2 i
  decide (i<size) && row%8 == depth && row/8%8 == k &&
    row/64%32768 == lo && row/2097152 == base
theorem xr (bound : ℕ) (Y R : ℕ → Bool) (a2 indexOf : ℕ → ℕ)
    (size : ℕ) (a3 : A (fun i => eh bound Y R (a2 i)) 0 size)
    (d k l b : ℕ) (a9 : ct a2 indexOf size d k l b=true) :
    verify bound Y R d k l b=true := by
  simp only [ct,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a9
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := a9
  have h := a3 (indexOf b) (by omega) hi
  simpa only [eh,hd,hk,hl,hb] using h
end D.a0
end
section
namespace D.aJ
def bS (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc % modulus
  | fuel+1, acc, a, e =>
    if e=0 then acc % modulus else
      bS modulus fuel (if e%2=1 then (acc*a)%modulus else acc)
        ((a*a)%modulus) (e/2)
theorem jw (n fuel acc a e : ℕ) (limit : e < 2^fuel) :
    bS n fuel acc a e = (acc*a^e)%n := by
  induction fuel generalizing acc a e with
  | zero =>
    have he : e = 0 := by simpa using limit
    simp [bS,he]
  | succ fuel ih =>
    by_cases hz : e=0
    · simp [bS,hz]
    rw [bS,if_neg hz]
    have hl : e/2 < 2^fuel := by rw [pow_succ] at limit; omega
    rw [ih _ _ _ hl]
    have a3 : ((a*a)%n)^(e/2) ≡ (a*a)^(e/2) [MOD n] := (Nat.mod_modEq _ _).pow _
    by_cases he : e%2=1
    · rw [if_pos he]
      have a2 := (Nat.mod_modEq (acc*a) n).mul a3
      have eq : (acc*a)*(a*a)^(e/2) = acc*a^e := by
        calc
          _ = acc*(a^(2*(e/2))*a) := by rw [pow_mul,pow_two]; ring
          _ = _ := by rw [←pow_succ, show 2*(e/2)+1=e by omega]
      rw [eq] at a2
      exact a2
    · rw [if_neg he]
      have a2 := (Nat.ModEq.refl acc).mul a3
      have eq : acc*(a*a)^(e/2) = acc*a^e := by
        rw [←pow_two, ←pow_mul, show 2*(e/2)=e by omega]
      rw [eq] at a2
      exact a2
def cC (n : ℕ) : Bool := bS n 38 1 2 (n-1) == 1
theorem dD {p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (a2 : p ≤ 2^38) :
    cC p = true := by
  have hf : ¬p ∣ 2 := fun h => (not_le_of_gt h₂) (Nat.le_of_dvd (by decide) h)
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hf).symm
  rw [Nat.totient_prime hp] at h
  change (2^(p-1))%p = 1%p at h
  rw [Nat.mod_eq_of_lt hp.one_lt] at h
  simp [cC, jw p 38 1 2 (p-1) (by omega),h]
def cE : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696
set_option maxRecDepth 4096 in
private theorem fT : cE ∣ (997 : ℕ).factorial := by decide +kernel
def d7 : ℕ := 0x924cba6ae99dfa084537facc54948df0c23da044d8cabe0edd75bc6
def bE (p : ℕ) : Bool :=
  if p ≤ 167 then (0x8820a00a08800228a20208828828208a20a08a28ac).testBit p
  else p.gcd d7 == 1
private theorem fU : d7 ∣ (167 : ℕ).factorial := by decide +kernel
private theorem eZ : ∀ n : Fin 168,
    n.val.Prime → bE n.val = true := by decide +kernel
theorem dw (p : ℕ) (hp : p.Prime) : bE p = true := by
  by_cases h : p ≤ 167
  · exact eZ ⟨p,by omega⟩ hp
  · have a2 : ¬p ∣ d7 := fun d => h (hp.dvd_factorial.mp (d.trans fU))
    simp [bE,h,hp.coprime_iff_not_dvd.mpr a2]
def eu (m : ℕ) : Bool :=
  let a2 := (m+1)/2
  (m%48 == 37 || m%768 == 637) &&
  (m%9 == 1 || m%9 == 4 || m%81 == 25 || m%81 == 52) &&
  (decide (m ≤ 1994) || (m*a2).gcd cE == 1) &&
  cC m && cC a2
theorem xG {m : ℕ} (hm : m.Prime) (hh : ((m+1)/2).Prime) (hu : m ≤ 2^38)
    (h₂ : m%48=37 ∨ m%768=637)
    (h₃ : m%9=1 ∨ m%9=4 ∨ m%81=25 ∨ m%81=52) : eu m = true := by
  have bound : (m+1)/2 ≤ 2^38 := by omega
  have hc : m ≤ 1994 ∨ (m*((m+1)/2)).gcd cE=1 := by
    by_cases h : m ≤ 1994
    · exact Or.inl h
    · have a2 (p : ℕ) (hp : p.Prime) (big : 997<p) : p.Coprime cE :=
        hp.coprime_iff_not_dvd.mpr fun d =>
          (not_le_of_gt big) (hp.dvd_factorial.mp (d.trans fT))
      exact Or.inr (Nat.coprime_mul_iff_left.mpr
        ⟨a2 m hm (by omega), a2 _ hh (by omega)⟩)
  simp only [eu,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨⟨h₂,by tauto⟩,hc⟩,dD hm (by omega) hu⟩,
    dD hh (by omega) bound⟩
end D.aJ
end
section
namespace D.aF
open a0
private def w2 : Array ℕ := #[0x1001083105001083001001083001001083001001000042, 0x105001001083105001083105001083001001083001083105, 0x83105187001083105001083001083105001001083001083, 0x108310518720928b30d001083001001083001001083001, 0x105001083105001001083105187209001001083105001083, 0x1083105187209001001083105001083105001083001083, 0x108310518720928b00108310518720928b001001083001, 0x83105001083105187209001001083105001083001001083, 0x187209001001083001083105001001083105001083105001, 0x30d00108300100108300108310518720928b30d001083105, 0x8300100108310518720900108310500108310518720928b, 0x1083001083105001083105001083105187001083105001, 0x105187209001083105187001083001083105187001083105, 0x83105001083001083105001001083105187209001001083, 0x108310518720928b001083001001083001083105187001, 0x28b001083105001083001083105187001083001083105187, 0x10500108310518720928b30d38f411001001083105187209, 0x83105001001083105001083105001083105187209001083, 0x1083105001001083105001083105001083105187209001, 0x8310518720900108310518720928b001001083001083105, 0x8310518720928b001001083105001083105001083001001, 0x187001083105187209001083105187001083105001083001, 0x105001083105001083105187001083105187209001083105, 0x83105187001083001083105001083105187001083001083]
private def w3 : Array ℕ := #[0x28b00108310518720900108310518720928b30d001083001, 0x209001001083001001083105187209001001083105187209, 0x108300100108300108310518720928b30d001083105187, 0x30d38f41149300108300100108300108310518720928b30d, 0x8310518720900108310518700108300108310518720928b, 0x20928b30d001083105001083105001083001083105187001, 0x1083105187001083105001083105001083001083105187, 0x20900100108310500108300108310518720928b001083105, 0x187209001001083105187209001083105001001083105187, 0x108310518720928b30d38f411001083105001001083105, 0x105001083105187001083105001083105001083001001083, 0x108310518720928b30d38f411493515001083105001083, 0x105001083105187209001083105187001083105187209001, 0x8300108310518720928b001083105187001083105001083, 0x8310518720928b001083105001001083105001083105001, 0x100108310518720928b30d38f411001083105187209001, 0x20928b001083001001083001083105001001083105001083, 0x49351559761969b71d79f821001083105001001083105187, 0x18700108310500108310500108310518720928b30d38f411, 0x8310518720900108310518720928b30d38f411001083105, 0x108310500108300100108300108310518720928b30d001, 0x108310518720928b001083105001001083001083105187, 0x20928b001083105001083001001083001001083105187209, 0x20928b00108310518700108310518720928b001083105187]
private def w4 : Array ℕ := #[0x1083105187001083105001083001083105001083105187, 0x8300108310518720928b30d001083001083105187001083, 0x187209001083105001001083105001083001001083105001, 0x108310500108310518720928b30d38f411493001083105, 0x8300108310518720928b30d38f411493515597001001083, 0x18720900100108310518720928b001083105187209001001, 0x1083105001083105001083105001083105187001083105, 0x28b00100108300108310500108310518720928b30d38f411, 0x108310518720928b001083105187209001083105187209, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83105187209001001083001001083001083105001083105, 0x30d38f41100108310500108310500108310518720928b001, 0x100108310518720928b30d38f00100108310518720928b, 0x10518700108310500108310518720928b30d38f411493515, 0x83105001083105187001083001001083001083105001083, 0x18720928b30d001083105187209001001083105187209001, 0x8310518720928b001083105001083105187209001083105, 0x108310518720928b001083105187209001001083001001, 0x100108300108310500100108310518720928b30d38f001, 0x10518720928b30d38f411001083105187001083105187209, 0x108300108310518720928b30d38f411493515597001083, 0x100108310518720928b30d38f001083105187001083105, 0x8300100108310518720928b30d38f001083105187001083, 0x18720928b001083001083105001083105001083105187001]
private def w5 : Array ℕ := #[0x10500108310518720928b30d38f411493515001001083105, 0x10518720928b30d001083105001083001083105001001083, 0x1083105001083001083105001001083001083105001083, 0x18720928b30d00108310500108310500108310518720928b, 0x10518700108310518720928b001083105001083001083105, 0x20928b30d38f411493515597619001083001083105001083, 0x10518720900108310518720928b30d38f411001083105187, 0x515001083105001001083105001083001083105187001083, 0x108310518720928b00108310518720928b30d38f411493, 0x28b00108300108310518700108310518720928b30d38f001, 0x8310518720900108310518720928b30d001083105187209, 0x1083001083105001083105001083105187001083001001, 0x1083105001001083001083105187001083105001083001, 0x83001083105187001083105187209001001083105187209, 0x18720928b00108310518720900108310518720928b30d001, 0x10518720928b30d38f001001083001083105001001083105, 0x10518700108310500108300108310518720928b30d001083, 0x108310518720928b30d38f411001083001083105001083, 0x187001083105001083105001083105187209001083105187, 0x28b30d00108310518720928b001083105187209001083105, 0x61969b001001083105001083105001083001083105187209, 0x10518720900100108310518720928b30d38f411493515597, 0x8300108310518720928b30d001083001083105187001083, 0x20928b00108310500108310518720928b001083105187001]
private def w6 : Array ℕ := #[0x18720928b30d38f411493001083105001083001083105187, 0x8310518720928b30d38f001001083105187209001083105, 0x108300108310518720928b30d38f411493515597619001, 0x10518720928b00108300108310500108310518720928b001, 0x515001083105187001083001083105187001083105001083, 0x20928b00100108300100108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001083105187, 0x83105001083001083105001083105001083105001001083, 0x108310518720928b00108300108310518720928b001001, 0x100108310518720928b30d38f001001083105187209001, 0x28b30d38f41149300108310500108310518720928b30d38f, 0x8310518700108310518720928b30d38f001083105187209, 0x10518720928b30d38f411493515001001083001001083001, 0x20900108310500108310518720928b001083105187001083, 0x187209001083105001001083105001083001001083105187, 0x100108310518720900108310518720928b001001083105, 0x8300108310500108310518720928b30d001083105187209, 0x30d38f001083105001083105001083105187001083105001, 0x30d00108300100108310518720928b00108310518720928b, 0x20900108310518700108300108310500108310518720928b, 0x493515001083105001083105001083105187001083105187, 0x10518720900100108310500108310518720928b30d38f411, 0x38f41100108310500108300108310518720928b30d001083, 0x20928b30d00108310518720900100108310518720928b30d]
private def w7 : Array ℕ := #[0x18720928b30d001083105187209001001083001083105187, 0x10518720928b30d38f411001083105187001083001083105, 0x20928b001001083105001083001001083105001083001083, 0x108310518720928b30d38f411493001083001083105187, 0x8310518720928b00108310518720928b30d38f411493515, 0x493515001083105001001083105001083105001083001001, 0x28b30d38f00108310500100108310518720928b30d38f411, 0x10500100108310518720928b001083105001083105187209, 0x108310518720928b30d38f00108310518720928b001083, 0x100108300108310518720928b30d001083105001083001, 0x28b30d38f41149351559700108310518720928b30d38f411, 0x187209001001083105001083105187209001083105187209, 0x105001083105187209001001083105187209001001083105, 0x83105001083105187209001001083105187209001001083, 0x20928b30d38f41149351559761969b71d001083105187001, 0x187001083105187209001001083105187209001083105187, 0x20928b30d38f411001083105187209001083105001083105, 0x18720928b00108310518720928b001083105001083105187, 0x108310500108310518720928b30d38f411001001083105, 0x8310518720928b30d38f411001083105001083105001083, 0x8310500108310518720928b30d001083105187209001001, 0x10518720928b30d38f411493515597001083001001083001, 0x20928b30d38f00108310500108310518720928b001001083, 0x38f411001083105001083105001083105187001083105187]
private def w8 : Array ℕ := #[0x100108310518720928b30d38f00108310518720928b30d, 0x83105187209001083105001083105001001083105001083, 0x108310518720928b00108310518720928b001083105001, 0x41100108300108310500100108310518720928b30d38f411, 0x41149351559700108310518700108310518720928b30d38f, 0x108310500108300100108300108310518720928b30d38f, 0x108310518720928b30d00108300108310518720928b001, 0x20900108310518720928b30d38f41149351559761969b71d, 0x20928b30d00108310518720928b001083105001083105187, 0x10518720928b001083105187209001083105001083105187, 0x209001083105001083105187001083105001083001001083, 0x8310500108310518720928b30d001083001001083105187, 0x1001083105187209001001083105001083001083105001, 0x10518700108310518720928b00108310518720928b30d38f, 0x108310500108300108310518720928b30d38f411001083, 0x108310500108310500108310500100108310518720928b, 0x8310500108310518720928b30d38f41149351559761969b, 0x18720900108310518700108300108310518720928b30d001, 0x30d38f41100108310518720928b001083105187001083105, 0x38f41149351559700108300100108300108310518720928b, 0x108310500108310518720928b00108310518720928b30d, 0x30d00108310500108310500108310518720928b30d38f001, 0x10518720928b30d00108310518720900108310518720928b, 0x18720928b30d38f41149351559761969b71d001083001083]
private def w9 : Array ℕ := #[0x1083105187001083105001083105001083105001083105, 0x8300108310500108310518720928b001001083001083105, 0x108310518720928b30d38f411493515001083105001001, 0x100108310518720928b30d38f411001083001001083105, 0x59761900108300108310500100108310518720928b001083, 0x8310500108310500108310518720928b30d38f411493515, 0x61969b71d79f001083105187209001083105187001083001, 0x20928b30d38f00108310518720928b30d38f411493515597, 0x187209001001083001001083001083105001001083105187, 0x18700108300108310500108310518720928b30d001083105, 0x28b30d38f411493001083105001083105187209001083105, 0x51559761969b71d001083105001001083001083105187209, 0x108310518700108300108310518720928b30d38f411493, 0x105001083105187001083105001083105001083105187209, 0x8310500100108310500108300108310518720928b001083, 0x28b30d38f001001083105187209001001083105001083001, 0x10518720928b30d38f411493001083105001083105187209, 0x8310518720928b30d00108310518720928b001083001083, 0x10500108310518720928b30d38f41149351559761969b001, 0x38f41100108300108310518720928b30d38f411493001083, 0x108300108310500108310518700108310518720928b30d, 0x108310500108310500108310518720928b30d001083105, 0x8310518720928b001083105187209001001083105187209, 0x1083105187209001001083105187209001083105187001]
private def wa : Array ℕ := #[0x59700108310518720900108310518720928b001083105187, 0x10518700108300100108310518720928b30d38f411493515, 0x20928b30d38f411001083105187001083001083105001083, 0x1001083105001083105001083105187209001083105187, 0x20900100108310518720928b001083105187209001083105, 0x83105187001083105001083105001083105001083105187, 0x1083105001001083105001083105187209001083105001, 0x597001083105187001083105187209001083105001083105, 0x49351500108310500108310518720928b30d38f411493515, 0x18720928b30d38f41100100108310518720928b30d38f411, 0x69b71d001083105187209001083105187001083001083105, 0x8310518700108310518720928b30d38f411493515597619, 0x10518720900100108300108310518720928b30d38f411001, 0x20928b30d38f411001083001083105001001083105001083, 0x38f41100108310518720928b001083105187001083105187, 0x10500108310518720928b30d38f00108310518720928b30d, 0x8310518720900108310500108310518720928b001001083, 0x1083105187209001083105001001083105187209001001, 0x28b30d38f41149351559700108300108310518720928b30d, 0x20900100108310518720928b30d38f001001083105187209, 0x20928b30d38f411493001083105187209001001083105187, 0x28b30d38f001083105187001083001001083001083105187, 0x10518720928b001001083105001083105001083105187209, 0x108300108310518700108310518720928b30d38f001083]
private def wb : Array ℕ := #[0x10518720928b30d38f41149351559761969b71d001083105, 0x83105001083001083105001001083105187209001001083, 0x18720928b001083001083105001083105187001083105001, 0x108310518720928b001083105187001083105001083105, 0x20900108310518720928b00108310518720928b30d001083, 0x108310518720928b30d38f411493515597001083105187, 0x41149351500100108310500108310518720928b001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x20928b30d001083105001083105187209001083105187209, 0x187001083105187209001083105001001083001083105187, 0x51559761969b71d001083105001083001083105001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x10518720900108310518720928b001001083105187209001, 0x28b30d38f41100100108310518720928b30d38f001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x28b30d38f00108310500108310518720928b30d38f411001, 0x8310500108310518720928b30d38f411001083105187209, 0x108310500108300108310518720928b30d38f411001001, 0x105001083105187209001083105187001083105187209001, 0x209001001083105001083001083105187001083105001083, 0x108310500108300108310518720928b001001083105187, 0x18720928b30d00108300108310518720928b001001083105, 0x8310500108300108310518720928b30d38f411001083105, 0x8310518700108300108310518720928b30d38f411493001]
private def uv : Array ℕ := #[0x18720928b30d001083001083105187001083001083105001, 0x28b00108310518720928b30d001083001083105001083105, 0x38f41149351559761969b71d001001083001083105187209, 0x28b30d38f41149351559700108300108310518720928b30d, 0x8310518720928b001083105001083105001083105187209, 0x8310500108310518720928b30d00108310518720928b001, 0x10500108310518720928b30d38f411001083001001083001, 0x8300108310500108310518700108310518720928b001083, 0x69b71d00108310518720928b00100108310518720928b001, 0x28b30d38f00108310518720928b30d38f411493515597619, 0x20928b30d38f411493515001083105001001083105187209, 0x18720900108310500108310518720928b30d001083105187, 0x18700108300100108310500108310518720928b001083105, 0x515597001083105001083105001083105187209001083105, 0x8310518720928b30d00108310518720928b30d38f411493, 0x108310518720928b001083105187001083001083105001, 0x20900100108310518720900108310518720928b30d38f411, 0x20928b30d38f411493001083105001083001001083105187, 0x108310518720928b30d001083001083105001083105187, 0x28b00108310500108310518720928b30d001083001001083, 0x8310518720928b30d38f411493515597001083105187209, 0x105187209001083105187001083105001083105187209001, 0x10518720928b30d38f41149351559761969b71d001001083, 0x108300108310518720928b001001083105001083001083]
private def uw : Array ℕ := #[0x59761969b71d79f82100108310500108310518720928b30d, 0x8310518720928b00108310518720928b30d38f411493515, 0x1083001001083105187209001083105001083105187001, 0x18700108310518720900108310518720928b30d38f411493, 0x8310518720900100108310518720928b30d38f001083105, 0x8310518720928b00100108300108310518720928b30d001, 0x18700108310500108310518720928b30d38f001083105001, 0x105187001083105001083001083105187001083001083105, 0x8310500108310518720928b001083105001083105001083, 0x30d38f411001083105187001083105001083105001083001, 0x10518720928b30d38f41149300108300108310518720928b, 0x108310518720900100108310518720928b001083001083, 0x100108310518720928b001083105187209001001083105, 0x71d00108310500108310518720928b30d38f411493001083, 0x8310500108310518720928b30d38f41149351559761969b, 0x10518720928b001083105187209001083105187001083001, 0x20928b30d38f41149351559761969b001001083105001083, 0x18720928b30d38f001001083001083105001001083105187, 0x10518720900108310500100108310518720928b001083105, 0x10518720928b30d38f411493515597001083105187001083, 0x20928b30d38f41100108310500108310518720928b001083, 0x108310518720928b30d001083001083105001083105187, 0x10500108310518700108310518720928b001083001083105, 0x18720928b00108310500108300108310518720928b001083]
private def ux : Array ℕ := #[0x28b30d38f00100108310518720928b001083105001083105, 0x8300108310518720928b30d38f411493001083105187209, 0x108310518720928b30d38f411001083105187209001001, 0x100108300108310518720928b30d001083001083105187, 0x8310500108310518720928b30d38f411493515001083105, 0x18720900108310500108310500108310518720928b30d001, 0x1001083001001083105187209001001083105001083105, 0x8310500108300100108310518720928b30d38f411493515, 0x20928b30d00108310500108310518720928b001083105001, 0x10500108310518720928b001083105187209001083105187, 0x51559761969b71d79f8218a3001083001083105187001083, 0x8310518720928b30d00108310518720928b30d38f411493, 0x100108310500108300108310500108310518720928b001, 0x38f00108310518720928b00108310500108310518720928b, 0x8310518700108310518720900100108310518720928b30d, 0x18720928b00100108310518720928b30d38f411493515001, 0x20928b30d38f411001083105001083001083105001083105, 0x108300108310500108310518720928b001001083105187, 0x18720928b00108310500108310518700108310518720928b, 0x8310500108310518720928b001083105001083001083105, 0x108300108310518720928b00108310518720928b001001, 0x10518720928b30d38f00108310500108310518720928b30d, 0x411001083105187001083105187209001001083105001083, 0x61969b71d79f82100108310500108310518720928b30d38f]
private def uy : Array ℕ := #[0x59761969b00100108310518720928b30d38f411493515597, 0x38f41149351500100108310518720928b30d38f411493515, 0x108310518720900100108310500108310518720928b30d, 0x108310518700108300108310500100108310518720928b, 0x20900100108310500108310518720928b30d38f411493515, 0x83105187001083105001083001083105187001083105187, 0x10518720928b30d38f41100108310518720928b001083001, 0x10518720928b30d38f41149300108310518720928b001083, 0x1083001083105187001083105001083105001083001083, 0x100108310518720928b00108310518720928b30d38f001, 0x83001001083105187209001083105187001083105187209, 0x8310518720928b00108310518720928b30d001083105001, 0x108310518700108310518720928b30d38f411493515001, 0x8300100108310518720928b30d38f41149351559761969b, 0x108300100108300108310518720928b30d38f411493001, 0x10518720928b00108310518720900108310518720928b30d, 0x8310518720928b30d38f00108310518720928b001001083, 0x108310518720928b30d38f41149351559761969b001001, 0x18700108310518720928b30d38f411493515001083105187, 0x10518720928b30d001083105001083105001083001083105, 0x8310500108310518720928b001083105187001083001083, 0x108310518720928b30d38f411493001083001083105001, 0x10518720928b00100108310518720928b30d38f411001083, 0x8310518720928b30d001083105001083001083105001083]
private def uz : Array ℕ := #[0x18700108310518720900108310518720928b30d38f411001, 0x41149351559761969b71d79f001083105187209001083105, 0x108310518720900108310500108310518720928b30d38f, 0x10518720928b30d38f001083105001001083105001083105, 0x69b00108310500108310518720928b001001083105001083, 0x18720900100108310518720928b30d38f411493515597619, 0x10500108310518720928b30d38f001083105187001083105, 0x515597001083105187209001083105001083105187001083, 0x20928b30d38f41149300108310518720928b30d38f411493, 0x1001083105187209001001083105187209001083105187, 0x28b30d38f41149300108310500108300108310518720928b, 0x38f41100108310518720928b001001083001083105187209, 0x10518720900100108310518720900108310518720928b30d, 0x38f00108310518720928b30d38f411493001083001001083, 0x20928b30d38f41149351559761900108310518720928b30d, 0x28b001083001083105001083105187001083001083105187, 0x10518720928b001083105187001083105001083105187209, 0x8310518700108300108310500108310518720928b001083, 0x28b30d38f00100108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d001083105187209, 0x108310518720928b00108310518720928b001083105001, 0x30d38f41149300108300108310500108310518720928b30d, 0x8310500108310518720928b00108300108310518720928b, 0x108310518720928b30d38f001083105001083105001001]
private def uA : Array ℕ := #[0x100108310518720928b30d38f411493515001083105187, 0x10518700108310518720928b30d38f41149351559761969b, 0x8310518720928b30d38f411493001083001083105001083, 0x28b30d38f41149351559700108310518720928b001083001, 0x8300108310518720928b30d38f411493001083105187209, 0x18720928b30d38f001001083105187209001083105187001, 0x108310518720928b00108310518720928b001001083105, 0x8310518720928b30d38f41149351559761969b71d79f821, 0x108310500108310518720928b001083105001083001001, 0x1083105001001083001083105001083105187001083105, 0x41149300108300108310518720928b30d38f411493515597, 0x108310500108310518720900108310518720928b30d38f, 0x10500108310500108300108310518720928b30d001083105, 0x8310518720900108310500108310518720928b001001083, 0x20928b30d38f411493001083105001083105187209001001, 0x18720928b30d38f411493515597619001083001083105187, 0x20928b30d38f411493515001083105001001083001083105, 0x8310518720928b30d38f411493515597001001083105187, 0x411493515597001083105001083001001083105001083001, 0x8300108310518700108310500108310518720928b30d38f, 0x18720928b30d38f41149351559761969b71d79f821001001, 0x10518720928b30d38f001083105187001083105001083105, 0x20900100108310518720900100108310518720928b001083, 0x83105187001083001083105187001083105001083105187]
private def uB : Array ℕ := #[0x10518720928b30d38f41149351500108310518720928b001, 0x59761900108300108310518720928b30d001083105001083, 0x20928b00100108300108310518720928b30d38f411493515, 0x187001083001083105187001083105187209001083105187, 0x10518720928b30d00108300108310518720928b001083105, 0x108310500108310518720928b30d38f001083105001083, 0x1083105187001083105001083105001083001083105187, 0x10500100108310518720928b001083105187209001083105, 0x8310518700108310518720928b30d38f001083105001083, 0x10518720900108310518720928b001083105001083105001, 0x8300108310518720928b30d38f411001083105001001083, 0x108310518720928b001083105001083105001083105001, 0x108310500108310518700108310518720928b30d38f411, 0x10518720928b30d38f411001083105187001083105187209, 0x38f41100108310500108310518720928b30d001083001083, 0x108310518700108310518720900108310518720928b30d, 0x28b00108310500100108310518720928b001083105187209, 0x69b71d79f8218a300108310518720928b001083105187209, 0x10500108300108310518720928b30d38f411493515597619, 0x38f411001083001001083105001083001083105187001083, 0x108310500108310518720928b00108310518720928b30d, 0x28b30d38f411001083001083105001083105001083105187, 0x28b30d38f411493515597001001083001001083105187209, 0x20928b30d001083105001083105001083001083105187209]
private def uC : Array ℕ := #[0x18720928b30d38f41149351559761969b71d001083105187, 0x8310518720928b001083105001083001083105001083105, 0x108300108310518720928b30d38f411493001083105001, 0x1083105001083105001083105187001083001083105187, 0x8310518720928b30d38f41149351559761969b71d001083, 0x8310518700108310518720928b001083105187209001001, 0x30d38f411493515597001083105187001083105187209001, 0x8300108310518720928b00108310500108310518720928b, 0x61969b00100108310500108300108310518720928b30d001, 0x18720928b30d00108310518720928b30d38f411493515597, 0x10518720928b00100108310518720928b30d38f001083105, 0x8310518720928b30d38f411493001083001083105001083, 0x187001083105001083105001083105001083105187209001, 0x28b30d00108310518720928b001083105187209001083105, 0x8310518720928b30d001083105187209001083105187209, 0x108310518720928b30d00108310518720928b30d38f001, 0x38f00108310500108310518720928b30d001083105187209, 0x8310500108310518700108310500108310518720928b30d, 0x18720928b30d38f41149300108310518720928b30d38f001, 0x83001001083001083105001001083105187209001083105, 0x8310500100108310518720900100108310518720928b001, 0x100108310500108310518720928b30d38f411493515001, 0x20900108310518700108310518720928b30d38f411001083, 0x18720928b30d38f411493515001083105187001083105187]
private def uD : Array ℕ := #[0x10518720928b30d38f411001083105187209001001083105, 0x38f41100108300100108300108310518720928b30d001083, 0x8310518700108310500108300100108310518720928b30d, 0x30d38f41149351559761969b71d001001083105187209001, 0x38f41149351559761969b71d00108300108310518720928b, 0x38f41100100108310518720900100108310518720928b30d, 0x10518720928b30d38f41100108300108310518720928b30d, 0x8310518720900108310518720928b30d001083105001083, 0x8218a300108310518720928b30d38f411493001083001001, 0x108310518720928b30d38f41149351559761969b71d79f, 0x8300108310518720928b30d001083105001083001083105, 0x108310518720900108310518720928b30d38f411493001, 0x10518720928b30d38f41149351500108310518720928b30d, 0x28b30d38f41149351559761969b71d001001083105001083, 0x108310518720900108310518720928b001083105187209, 0x18720928b30d00108300100108310518720928b30d38f411, 0x8310518720928b30d38f411493515001083105001083105, 0x8310518720928b00100108310518720928b30d38f411001, 0x1083105187001083001083105187001083001083105001, 0x41100108310518720928b001001083105187209001083105, 0x20928b30d00108310518720900108310518720928b30d38f, 0x18720928b30d00108310518720928b30d38f001083105187, 0x83001083105001001083105001083105001083001083105, 0x108310518720928b30d38f41149351559761969b001001]
private def uE : Array ℕ := #[0x10500108310518720928b30d38f41149351559761969b001, 0x8300108310518720928b30d001083105001083001001083, 0x30d38f00108310518720928b30d00108310518720928b001, 0x10500108300108310518720928b30d00108310518720928b, 0x83105001083105001083001083105001083105187001083, 0x1083001083105187001083001083105187001083105001, 0x18700108310518720928b30d38f00108310518720928b30d, 0x10518700108310518720928b001083001083105001083105, 0x108310518720900100108310518720928b30d38f001083, 0x30d38f411493515597619001083105001083001083105187, 0x10518700108310518720900108310500108310518720928b, 0x20928b30d00108310518720928b001083105001083001083, 0x18720928b30d38f41149351559761969b71d001083105187, 0x38f41149351500108310518720928b30d001083001083105, 0x8310518720928b00108310518700108310518720928b30d, 0x105001083105187209001083105187001083105001083001, 0x8310500108310518720900108310518720928b30d001083, 0x18720928b00108310518720928b001083105187209001001, 0x108310500108310500108310518720928b30d001083105, 0x8310500108310518720900108310518720928b30d38f411, 0x108300108310518720928b30d38f411001083105187001, 0x105187209001001083105187209001083105001001083105, 0x83105187209001083105001083105001083105187001083, 0x108310518720900108310518720928b30d38f411001001]
private def uF : Array ℕ := #[0x108310518700108310500108300108310518720928b001, 0x10518720928b30d00108310518720928b001083105187209, 0x18720900108310518700108300108310518720928b001083, 0x18720928b30d38f411493001083105001083105001083105, 0x20928b30d38f00108310518720928b30d001083001083105, 0x108310518720900108310518720928b30d001083105187, 0x100108310518720928b001083105187209001083105187, 0x10518720928b00108310500108310518720928b30d38f411, 0x108300100108310518720928b001083105187209001083, 0x108310518700108300108310500108310518720928b001, 0x41149351559761969b71d79f8218a39259a7a29aab001083, 0x18720900100108300100108300108310518720928b30d38f, 0x30d00108310500108310500108310518720928b001083105, 0x8310500108310500108310500108300108310518720928b, 0x51559761969b71d79f8218a3001083105001083105187001, 0x18720928b30d38f41100108310518720928b30d38f411493, 0x10500108310518720928b001001083105001083001083105, 0x8310518720928b30d001083001083105001083105001083, 0x10518720928b00108310518720928b30d38f411493515001, 0x8310518720900108310518720928b30d38f411001001083, 0x8310518720928b30d38f411493515597619001083105001, 0x100108300108310518720928b30d38f411493515597001, 0x8310500108300108310518720928b30d001083001001083, 0x108310518720928b30d38f001083105187001083105001]
private def uG : Array ℕ := #[0x61969b71d79f8218a39259a7a2900100108310518720928b, 0x8300100108300108310518720928b30d38f411493515597, 0x108310500108310518720928b30d38f411493515597001, 0x30d00108300108310518720928b30d38f411001001083105, 0x38f41149351559761969b00108310500108310518720928b, 0x108310518720928b30d38f41100108310518720928b30d, 0x28b00108310518720900108310500108310518720928b30d, 0x71d00108310518720928b001083105001001083105187209, 0x8310500108310518720928b30d38f41149351559761969b, 0x108310518720928b30d001083105001083105001083001, 0x8300108310518720928b30d38f411493515597001001083, 0x20928b30d38f411493515597619001083105001083105001, 0x10518720928b30d38f411001083105187209001083105187, 0x71d001083105001083105001083105187001083105001083, 0x108300108310518720928b30d38f41149351559761969b, 0x28b30d38f00100108310518720928b00108310518720928b, 0x8310518720928b001083001083105001001083105187209, 0x108300108310500100108310518720928b30d38f411001, 0x18720928b00108310518720928b30d38f411493515597619, 0x51559700108300108310518720928b001083105001083105, 0x30d38f41149351559700108310518720928b30d38f411493, 0x100108310500108310518720928b00108310518720928b, 0x20928b30d38f41149351559761969b00108310518720928b, 0x18720928b001083105001083001083105187001083105187]
private def uH : Array ℕ := #[0x108310500108310518720928b30d38f411001001083105, 0x10518720928b30d38f411493001083105001083105001083, 0x8310500108310500100108310518720928b30d38f001083, 0x10500108310518720900108310518720928b30d38f411001, 0x597001083105001083105001083105187001083001001083, 0x18720928b30d38f00108310518720928b30d38f411493515, 0x105001083105187209001083105187001083105001083105, 0x20928b30d38f41149351500108310518720928b30d001083, 0x108310518720928b30d38f001083105187001083105187, 0x41149351500100108300108310518720928b001001083105, 0x28b30d38f41100108310518700108310518720928b30d38f, 0x30d38f41149351559761969b71d79f821001083105187209, 0x18720928b30d38f41100108310500100108310518720928b, 0x209001083105187001083105001083105001083001083105, 0x8310518720928b30d38f411001083105187001083105187, 0x28b30d38f001083105187001083001001083001083105001, 0x10518720928b00108310518720928b001001083105187209, 0x108300108310518720928b30d38f411001083105001083, 0x18720928b001083105001001083105001083105001083105, 0x10518720928b30d38f411493001083105187209001083105, 0x8310518720928b30d38f41100108310518720928b001083, 0x100108310518720928b30d38f001001083105001083001, 0x69b71d00108300108310518720928b30d001083105187209, 0x18720900100108310518720928b30d38f411493515597619]
private def uI : Array ℕ := #[0x30d38f41149351559700100108310518720928b001083105, 0x8310518720928b30d38f00108310500108310518720928b, 0x8310518720928b001001083105187209001083105187001, 0x100108310500108310518720928b30d38f411493515001, 0x10518720928b30d38f41149300108310518720928b30d38f, 0x20928b00108310518720928b001001083105187209001083, 0x10518720900108310518720928b30d38f411001083105187, 0x8310518720900100108310500108310518720928b001083, 0x18720928b30d38f411001083105187209001083105001001, 0x10500108300108310500108310518720928b001001083105, 0x69b00108310518720928b30d38f411493515597001001083, 0x108300100108310518720928b30d38f411493515597619, 0x28b00108310518720928b30d38f001001083105187209001, 0x20928b30d38f411493515001083105187001083105187209, 0x1083105187209001001083001083105001001083105187, 0x18720928b00108310518720928b30d38f411493001083105, 0x10518720928b001083105187001083105187209001083105, 0x30d38f411001083001083105001083105001083105001083, 0x41100108310518720928b00108300100108310518720928b, 0x10500108310518720928b00100108310518720928b30d38f, 0x18720928b00108310518720928b30d38f001001083001083, 0x108310518720928b30d00108310518720928b001083105, 0x8300108310518720928b30d38f411001083105187001083, 0x8310500108310518720928b30d00108310518720928b001]
private def uJ : Array ℕ := #[0x493001083001083105001083105187001083001083105001, 0x20900108310518720928b00108310518720928b30d38f411, 0x30d38f00100108300108310518720928b30d001083105187, 0x61969b71d00108310518720928b00100108310518720928b, 0x8310500108300108310518720928b30d38f411493515597, 0x38f41149300108310518720928b30d38f411493515597001, 0x18720928b30d38f41149351559700108310518720928b30d, 0x10518720928b001083105187001083105187209001083105, 0x108310500108310518720928b001083105187209001083, 0x18700108310500108310518720928b00108310518720928b, 0x10518720928b30d00108310518720928b30d38f001083105, 0x61969b71d79f8218a3001083105001083001083105001083, 0x30d38f41149300108310518720928b30d38f411493515597, 0x51559761969b71d00108310518720900108310518720928b, 0x108310518720928b00108310518720928b30d38f411493, 0x10518720928b30d38f41149351559761969b001001083001, 0x10500108310518720928b30d00108310518720928b001083, 0x8310518700108310518720928b30d38f411493515001083, 0x30d00108310500108310518720928b30d38f411001083001, 0x8300108310518720928b30d38f41100108310518720928b, 0x49351559761969b71d79f821001083105001001083105001, 0x10518720928b30d38f41100108310518720928b30d38f411, 0x38f41100108310500108310518720928b30d38f001001083, 0x20928b30d38f41149351559700100108310518720928b30d]
private def uK : Array ℕ := #[0x108310518720928b001083105001001083001083105187, 0x10518700108310518720900108310518720928b001083105, 0x18720928b00108310518720928b30d38f001083105001083, 0x18720928b30d001083105187209001083105187001083105, 0x38f41149351559761969b71d79f8218a39259a7001083105, 0x108300108310500100108310500108310518720928b30d, 0x100108300108310518720928b30d00108310518720928b, 0x83105187209001083105001083105187001083001001083, 0x83105001083105001083105001001083105001083105001, 0x30d38f41149351559700108310500108310518720928b001, 0x8310518720900100108310518720900108310518720928b, 0x108310500108310500108310518720928b001083105001, 0xbafc31cb300108310500108310500108310518720928b30d, 0x38f41149351559761969b71d79f8218a39259a7a29aabb2d, 0x8310518720928b30d38f41149300108310518720928b30d, 0x187001083105187209001001083105187209001083105001, 0x20928b00108310518720928b001083105187209001083105, 0x8310518720928b30d001083001083105001001083105187, 0x18720928b00108310518700108310518720928b30d38f001, 0x8310518720928b30d38f411493515001083105001083105, 0x493515001083105001083105187001083105187209001001, 0x28b30d38f41149351500100108310518720928b30d38f411, 0x83105187209001083105187001083105001083105187209, 0x420c400100108310518720928b00108310518720928b001]
private def word (i : ℕ) : ℕ :=
  let j := i/24
  ((if j<13 then (if j<6 then (if j<3 then (if j<1 then w2 else (if j<2 then w3 else w4)) else (if j<4 then w5 else (if j<5 then w6 else w7))) else (if j<9 then (if j<7 then w8 else (if j<8 then w9 else wa)) else (if j<11 then (if j<10 then wb else uv) else (if j<12 then uw else ux)))) else (if j<19 then (if j<16 then (if j<14 then uy else (if j<15 then uz else uA)) else (if j<17 then uB else (if j<18 then uC else uD))) else (if j<22 then (if j<20 then uE else (if j<21 then uF else uG)) else (if j<24 then (if j<23 then uH else uI) else (if j<25 then uJ else uK))))))[i%24]?.getD 0
def aT (n : ℕ) : ℕ := if n<19968 then (word (n/32) >>> (6*(n%32)))%64 else 0
private def F (n : ℕ) : Bool := aT n == 0 || (!aJ.bE n && aT n == aT (n+1)+1)
set_option maxRecDepth 4096 in
private def ba : M F 0 128 :=
  ⟨C F 128 0 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ss : M F 128 256 :=
  ⟨C F 128 128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def su : M F 256 384 :=
  ⟨C F 128 256 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def sv : M F 384 512 :=
  ⟨C F 128 384 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def sw : M F 512 640 :=
  ⟨C F 128 512 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def sx : M F 640 768 :=
  ⟨C F 128 640 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def sy : M F 768 896 :=
  ⟨C F 128 768 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def sA : M F 896 1024 :=
  ⟨C F 128 896 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pz : M F 1024 1152 :=
  ⟨C F 128 1024 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pA : M F 1152 1280 :=
  ⟨C F 128 1152 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pB : M F 1280 1408 :=
  ⟨C F 128 1280 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pC : M F 1408 1536 :=
  ⟨C F 128 1408 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pD : M F 1536 1664 :=
  ⟨C F 128 1536 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pE : M F 1664 1792 :=
  ⟨C F 128 1664 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pF : M F 1792 1920 :=
  ⟨C F 128 1792 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pG : M F 1920 2048 :=
  ⟨C F 128 1920 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pH : M F 2048 2176 :=
  ⟨C F 128 2048 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pI : M F 2176 2304 :=
  ⟨C F 128 2176 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pJ : M F 2304 2432 :=
  ⟨C F 128 2304 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pK : M F 2432 2560 :=
  ⟨C F 128 2432 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pL : M F 2560 2688 :=
  ⟨C F 128 2560 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pM : M F 2688 2816 :=
  ⟨C F 128 2688 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pN : M F 2816 2944 :=
  ⟨C F 128 2816 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pO : M F 2944 3072 :=
  ⟨C F 128 2944 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pP : M F 3072 3200 :=
  ⟨C F 128 3072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pQ : M F 3200 3328 :=
  ⟨C F 128 3200 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pR : M F 3328 3456 :=
  ⟨C F 128 3328 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pS : M F 3456 3584 :=
  ⟨C F 128 3456 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pT : M F 3584 3712 :=
  ⟨C F 128 3584 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pU : M F 3712 3840 :=
  ⟨C F 128 3712 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pV : M F 3840 3968 :=
  ⟨C F 128 3840 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pW : M F 3968 4096 :=
  ⟨C F 128 3968 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pX : M F 4096 4224 :=
  ⟨C F 128 4096 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pY : M F 4224 4352 :=
  ⟨C F 128 4224 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def pZ : M F 4352 4480 :=
  ⟨C F 128 4352 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q0 : M F 4480 4608 :=
  ⟨C F 128 4480 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q1 : M F 4608 4736 :=
  ⟨C F 128 4608 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q2 : M F 4736 4864 :=
  ⟨C F 128 4736 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q3 : M F 4864 4992 :=
  ⟨C F 128 4864 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q4 : M F 4992 5120 :=
  ⟨C F 128 4992 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q5 : M F 5120 5248 :=
  ⟨C F 128 5120 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q6 : M F 5248 5376 :=
  ⟨C F 128 5248 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q7 : M F 5376 5504 :=
  ⟨C F 128 5376 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q8 : M F 5504 5632 :=
  ⟨C F 128 5504 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def q9 : M F 5632 5760 :=
  ⟨C F 128 5632 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qa : M F 5760 5888 :=
  ⟨C F 128 5760 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qc : M F 5888 6016 :=
  ⟨C F 128 5888 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qd : M F 6016 6144 :=
  ⟨C F 128 6016 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qe : M F 6144 6272 :=
  ⟨C F 128 6144 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qf : M F 6272 6400 :=
  ⟨C F 128 6272 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qh : M F 6400 6528 :=
  ⟨C F 128 6400 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qi : M F 6528 6656 :=
  ⟨C F 128 6528 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qj : M F 6656 6784 :=
  ⟨C F 128 6656 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qk : M F 6784 6912 :=
  ⟨C F 128 6784 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ql : M F 6912 7040 :=
  ⟨C F 128 6912 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qm : M F 7040 7168 :=
  ⟨C F 128 7040 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qn : M F 7168 7296 :=
  ⟨C F 128 7168 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qo : M F 7296 7424 :=
  ⟨C F 128 7296 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qr : M F 7424 7552 :=
  ⟨C F 128 7424 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qs : M F 7552 7680 :=
  ⟨C F 128 7552 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qt : M F 7680 7808 :=
  ⟨C F 128 7680 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qu : M F 7808 7936 :=
  ⟨C F 128 7808 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qv : M F 7936 8064 :=
  ⟨C F 128 7936 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qw : M F 8064 8192 :=
  ⟨C F 128 8064 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qx : M F 8192 8320 :=
  ⟨C F 128 8192 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qy : M F 8320 8448 :=
  ⟨C F 128 8320 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qz : M F 8448 8576 :=
  ⟨C F 128 8448 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qA : M F 8576 8704 :=
  ⟨C F 128 8576 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qB : M F 8704 8832 :=
  ⟨C F 128 8704 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qC : M F 8832 8960 :=
  ⟨C F 128 8832 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qD : M F 8960 9088 :=
  ⟨C F 128 8960 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qE : M F 9088 9216 :=
  ⟨C F 128 9088 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qF : M F 9216 9344 :=
  ⟨C F 128 9216 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qG : M F 9344 9472 :=
  ⟨C F 128 9344 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qH : M F 9472 9600 :=
  ⟨C F 128 9472 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qI : M F 9600 9728 :=
  ⟨C F 128 9600 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qJ : M F 9728 9856 :=
  ⟨C F 128 9728 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qK : M F 9856 9984 :=
  ⟨C F 128 9856 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def qL : M F 9984 10112 :=
  ⟨C F 128 9984 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def l6 : M F 10112 10240 :=
  ⟨C F 128 10112 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def l7 : M F 10240 10368 :=
  ⟨C F 128 10240 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def l8 : M F 10368 10496 :=
  ⟨C F 128 10368 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def l9 : M F 10496 10624 :=
  ⟨C F 128 10496 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def la : M F 10624 10752 :=
  ⟨C F 128 10624 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ld : M F 10752 10880 :=
  ⟨C F 128 10752 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lf : M F 10880 11008 :=
  ⟨C F 128 10880 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lg : M F 11008 11136 :=
  ⟨C F 128 11008 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lh : M F 11136 11264 :=
  ⟨C F 128 11136 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lj : M F 11264 11392 :=
  ⟨C F 128 11264 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lk : M F 11392 11520 :=
  ⟨C F 128 11392 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ll : M F 11520 11648 :=
  ⟨C F 128 11520 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ln : M F 11648 11776 :=
  ⟨C F 128 11648 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lq : M F 11776 11904 :=
  ⟨C F 128 11776 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lr : M F 11904 12032 :=
  ⟨C F 128 11904 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lu : M F 12032 12160 :=
  ⟨C F 128 12032 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lv : M F 12160 12288 :=
  ⟨C F 128 12160 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lx : M F 12288 12416 :=
  ⟨C F 128 12288 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ly : M F 12416 12544 :=
  ⟨C F 128 12416 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lz : M F 12544 12672 :=
  ⟨C F 128 12544 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lA : M F 12672 12800 :=
  ⟨C F 128 12672 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lB : M F 12800 12928 :=
  ⟨C F 128 12800 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lC : M F 12928 13056 :=
  ⟨C F 128 12928 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lD : M F 13056 13184 :=
  ⟨C F 128 13056 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lE : M F 13184 13312 :=
  ⟨C F 128 13184 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lF : M F 13312 13440 :=
  ⟨C F 128 13312 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lG : M F 13440 13568 :=
  ⟨C F 128 13440 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lH : M F 13568 13696 :=
  ⟨C F 128 13568 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lI : M F 13696 13824 :=
  ⟨C F 128 13696 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lJ : M F 13824 13952 :=
  ⟨C F 128 13824 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lK : M F 13952 14080 :=
  ⟨C F 128 13952 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lL : M F 14080 14208 :=
  ⟨C F 128 14080 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lM : M F 14208 14336 :=
  ⟨C F 128 14208 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lN : M F 14336 14464 :=
  ⟨C F 128 14336 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lO : M F 14464 14592 :=
  ⟨C F 128 14464 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lP : M F 14592 14720 :=
  ⟨C F 128 14592 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lQ : M F 14720 14848 :=
  ⟨C F 128 14720 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lR : M F 14848 14976 :=
  ⟨C F 128 14848 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lS : M F 14976 15104 :=
  ⟨C F 128 14976 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lT : M F 15104 15232 :=
  ⟨C F 128 15104 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lU : M F 15232 15360 :=
  ⟨C F 128 15232 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lV : M F 15360 15488 :=
  ⟨C F 128 15360 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lW : M F 15488 15616 :=
  ⟨C F 128 15488 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lX : M F 15616 15744 :=
  ⟨C F 128 15616 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lY : M F 15744 15872 :=
  ⟨C F 128 15744 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def lZ : M F 15872 16000 :=
  ⟨C F 128 15872 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m0 : M F 16000 16128 :=
  ⟨C F 128 16000 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m1 : M F 16128 16256 :=
  ⟨C F 128 16128 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m2 : M F 16256 16384 :=
  ⟨C F 128 16256 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m3 : M F 16384 16512 :=
  ⟨C F 128 16384 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m4 : M F 16512 16640 :=
  ⟨C F 128 16512 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m5 : M F 16640 16768 :=
  ⟨C F 128 16640 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m6 : M F 16768 16896 :=
  ⟨C F 128 16768 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m7 : M F 16896 17024 :=
  ⟨C F 128 16896 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m8 : M F 17024 17152 :=
  ⟨C F 128 17024 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def m9 : M F 17152 17280 :=
  ⟨C F 128 17152 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ma : M F 17280 17408 :=
  ⟨C F 128 17280 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mb : M F 17408 17536 :=
  ⟨C F 128 17408 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mc : M F 17536 17664 :=
  ⟨C F 128 17536 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def md : M F 17664 17792 :=
  ⟨C F 128 17664 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def me : M F 17792 17920 :=
  ⟨C F 128 17792 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mf : M F 17920 18048 :=
  ⟨C F 128 17920 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mh : M F 18048 18176 :=
  ⟨C F 128 18048 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mi : M F 18176 18304 :=
  ⟨C F 128 18176 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mj : M F 18304 18432 :=
  ⟨C F 128 18304 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def ml : M F 18432 18560 :=
  ⟨C F 128 18432 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mm : M F 18560 18688 :=
  ⟨C F 128 18560 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mn : M F 18688 18816 :=
  ⟨C F 128 18688 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mo : M F 18816 18944 :=
  ⟨C F 128 18816 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mq : M F 18944 19072 :=
  ⟨C F 128 18944 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mr : M F 19072 19200 :=
  ⟨C F 128 19072 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mv : M F 19200 19328 :=
  ⟨C F 128 19200 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mw : M F 19328 19456 :=
  ⟨C F 128 19328 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mx : M F 19456 19584 :=
  ⟨C F 128 19456 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def my : M F 19584 19712 :=
  ⟨C F 128 19584 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mz : M F 19712 19840 :=
  ⟨C F 128 19712 (by decide +kernel)⟩
set_option maxRecDepth 4096 in
private def mA : M F 19840 19968 :=
  ⟨C F 128 19840 (by decide +kernel)⟩
private theorem table : A F 0 19968 :=
  (A.join (A.join (A.join (A.join (A.join (A.join (A.join ba.checked ss.checked) (A.join su.checked sv.checked)) (A.join (A.join sw.checked sx.checked) (A.join sy.checked (A.join sA.checked pz.checked)))) (A.join (A.join (A.join pA.checked pB.checked) (A.join pC.checked (A.join pD.checked pE.checked))) (A.join (A.join pF.checked pG.checked) (A.join pH.checked (A.join pI.checked pJ.checked))))) (A.join (A.join (A.join (A.join pK.checked pL.checked) (A.join pM.checked (A.join pN.checked pO.checked))) (A.join (A.join pP.checked pQ.checked) (A.join pR.checked (A.join pS.checked pT.checked)))) (A.join (A.join (A.join pU.checked pV.checked) (A.join pW.checked (A.join pX.checked pY.checked))) (A.join (A.join pZ.checked q0.checked) (A.join q1.checked (A.join q2.checked q3.checked)))))) (A.join (A.join (A.join (A.join (A.join q4.checked q5.checked) (A.join q6.checked q7.checked)) (A.join (A.join q8.checked q9.checked) (A.join qa.checked (A.join qc.checked qd.checked)))) (A.join (A.join (A.join qe.checked qf.checked) (A.join qh.checked (A.join qi.checked qj.checked))) (A.join (A.join qk.checked ql.checked) (A.join qm.checked (A.join qn.checked qo.checked))))) (A.join (A.join (A.join (A.join qr.checked qs.checked) (A.join qt.checked (A.join qu.checked qv.checked))) (A.join (A.join qw.checked qx.checked) (A.join qy.checked (A.join qz.checked qA.checked)))) (A.join (A.join (A.join qB.checked qC.checked) (A.join qD.checked (A.join qE.checked qF.checked))) (A.join (A.join qG.checked qH.checked) (A.join qI.checked (A.join qJ.checked qK.checked))))))) (A.join (A.join (A.join (A.join (A.join (A.join qL.checked l6.checked) (A.join l7.checked l8.checked)) (A.join (A.join l9.checked la.checked) (A.join ld.checked (A.join lf.checked lg.checked)))) (A.join (A.join (A.join lh.checked lj.checked) (A.join lk.checked (A.join ll.checked ln.checked))) (A.join (A.join lq.checked lr.checked) (A.join lu.checked (A.join lv.checked lx.checked))))) (A.join (A.join (A.join (A.join ly.checked lz.checked) (A.join lA.checked (A.join lB.checked lC.checked))) (A.join (A.join lD.checked lE.checked) (A.join lF.checked (A.join lG.checked lH.checked)))) (A.join (A.join (A.join lI.checked lJ.checked) (A.join lK.checked (A.join lL.checked lM.checked))) (A.join (A.join lN.checked lO.checked) (A.join lP.checked (A.join lQ.checked lR.checked)))))) (A.join (A.join (A.join (A.join (A.join lS.checked lT.checked) (A.join lU.checked lV.checked)) (A.join (A.join lW.checked lX.checked) (A.join lY.checked (A.join lZ.checked m0.checked)))) (A.join (A.join (A.join m1.checked m2.checked) (A.join m3.checked (A.join m4.checked m5.checked))) (A.join (A.join m6.checked m7.checked) (A.join m8.checked (A.join m9.checked ma.checked))))) (A.join (A.join (A.join (A.join mb.checked mc.checked) (A.join md.checked (A.join me.checked mf.checked))) (A.join (A.join mh.checked mi.checked) (A.join mj.checked (A.join ml.checked mm.checked)))) (A.join (A.join (A.join mn.checked mo.checked) (A.join mq.checked (A.join mr.checked mv.checked))) (A.join (A.join mw.checked mx.checked) (A.join my.checked (A.join mz.checked mA.checked))))))))
private theorem eg {n : ℕ} (h : 0<aT n) : aJ.bE n=false ∧ aT n=aT (n+1)+1 := by
  have low : n<19968 := by by_contra! hx; simp [aT,not_lt.mpr hx] at h
  have hl := table n (by omega) low
  simpa [F,Nat.ne_of_gt h] using hl
theorem w0 {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n≤p) : n+aT n≤p := by
  induction h : p-n generalizing n with
  | zero =>
    have he : n=p := by omega
    subst n
    by_cases hz : aT p=0
    · simp [hz]
    · have hc := (eg (Nat.pos_of_ne_zero hz)).1
      simp [aJ.dw p hp] at hc
  | succ d ih =>
    by_cases hz : aT n=0
    · simpa [hz] using hn
    · have hc := (eg (Nat.pos_of_ne_zero hz)).2
      have next := ih (n+1) (by omega) (by omega)
      omega
end D.aF
end
section
namespace D.V
private def select (key t : ℕ) (xs : List ℕ) : List ℕ := if t=key then xs else aa t
private theorem ak {k : ℕ} {xs : List ℕ} (hc : xs=aa k) (t : ℕ) : select k t xs=aa t := by
  unfold select; split <;> simp_all
private theorem vS : [] = aa 1 := by decide +kernel
private theorem vT : [2] = aa 2 := by decide +kernel
private theorem vU : [3] = aa 3 := by decide +kernel
private theorem vV : [2,4] = aa 4 := by decide +kernel
private theorem vW : [2,3,6] = aa 6 := by decide +kernel
private theorem vX : [2,4,8] = aa 8 := by decide +kernel
private theorem vY : [3,9] = aa 9 := by decide +kernel
private theorem tV : [2,3,4,6,12] = aa 12 := by decide +kernel
private theorem tW : [2,4,8,16] = aa 16 := by decide +kernel
private theorem tX : [2,3,6,9,18] = aa 18 := by decide +kernel
private theorem tY : [2,3,4,6,8,12,24] = aa 24 := by decide +kernel
private theorem tZ : [2,4,8,16,32] = aa 32 := by decide +kernel
private theorem u0 : [2,3,4,6,9,12,18,36] = aa 36 := by decide +kernel
private theorem u1 : [2,3,4,6,8,12,16,24,48] = aa 48 := by decide +kernel
private theorem u2 : [2,4,8,16,32,64] = aa 64 := by decide +kernel
private theorem u3 : [2,3,4,6,8,9,12,18,24,36,72] = aa 72 := by decide +kernel
private theorem u4 : [2,3,4,6,8,12,16,24,32,48,96] = aa 96 := by decide +kernel
private theorem sB : [2,4,8,16,32,64,128] = aa 128 := by decide +kernel
private theorem sC : [2,3,4,6,8,9,12,16,18,24,36,48,72,144] = aa 144 := by decide +kernel
private theorem sD : [2,3,4,6,8,12,16,24,32,48,64,96,192] = aa 192 := by decide +kernel
private theorem sE : [2,4,8,16,32,64,128,256] = aa 256 := by decide +kernel
private theorem sF : [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] = aa 288 := by decide +kernel
private theorem sG : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] = aa 384 := by decide +kernel
private theorem sH : [2,4,8,16,32,64,128,256,512] = aa 512 := by decide +kernel
private theorem sI : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] = aa 576 := by decide +kernel
private theorem sJ : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768] = aa 768 := by decide +kernel
private theorem qT : [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] = aa 1152 := by decide +kernel
private theorem qU : [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536] = aa 1536 := by decide +kernel
def bZ (t : ℕ) : List ℕ :=
  (if t<64 then (if t<12 then (if t<4 then (if t<2 then select 1 t [] else (if t<3 then select 2 t [2] else select 3 t [3])) else (if t<8 then (if t<6 then select 4 t [2,4] else select 6 t [2,3,6]) else (if t<9 then select 8 t [2,4,8] else select 9 t [3,9]))) else (if t<24 then (if t<16 then select 12 t [2,3,4,6,12] else (if t<18 then select 16 t [2,4,8,16] else select 18 t [2,3,6,9,18])) else (if t<36 then (if t<32 then select 24 t [2,3,4,6,8,12,24] else select 32 t [2,4,8,16,32]) else (if t<48 then select 36 t [2,3,4,6,9,12,18,36] else select 48 t [2,3,4,6,8,12,16,24,48])))) else (if t<288 then (if t<128 then (if t<72 then select 64 t [2,4,8,16,32,64] else (if t<96 then select 72 t [2,3,4,6,8,9,12,18,24,36,72] else select 96 t [2,3,4,6,8,12,16,24,32,48,96])) else (if t<192 then (if t<144 then select 128 t [2,4,8,16,32,64,128] else select 144 t [2,3,4,6,8,9,12,16,18,24,36,48,72,144]) else (if t<256 then select 192 t [2,3,4,6,8,12,16,24,32,48,64,96,192] else select 256 t [2,4,8,16,32,64,128,256]))) else (if t<576 then (if t<384 then select 288 t [2,3,4,6,8,9,12,16,18,24,32,36,48,72,96,144,288] else (if t<512 then select 384 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,384] else select 512 t [2,4,8,16,32,64,128,256,512])) else (if t<1152 then (if t<768 then select 576 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,144,192,288,576] else select 768 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,768]) else (if t<1536 then select 1152 t [2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288,384,576,1152] else select 1536 t [2,3,4,6,8,12,16,24,32,48,64,96,128,192,256,384,512,768,1536])))))
theorem fI (t : ℕ) : bZ t=aa t := by
  unfold bZ
  exact (if h : t<64 then by rw [if_pos h]; exact (if h : t<12 then by rw [if_pos h]; exact (if h : t<4 then by rw [if_pos h]; exact (if h : t<2 then by rw [if_pos h]; exact ak vS t else by rw [if_neg h]; exact (if h : t<3 then by rw [if_pos h]; exact ak vT t else by rw [if_neg h]; exact ak vU t)) else by rw [if_neg h]; exact (if h : t<8 then by rw [if_pos h]; exact (if h : t<6 then by rw [if_pos h]; exact ak vV t else by rw [if_neg h]; exact ak vW t) else by rw [if_neg h]; exact (if h : t<9 then by rw [if_pos h]; exact ak vX t else by rw [if_neg h]; exact ak vY t))) else by rw [if_neg h]; exact (if h : t<24 then by rw [if_pos h]; exact (if h : t<16 then by rw [if_pos h]; exact ak tV t else by rw [if_neg h]; exact (if h : t<18 then by rw [if_pos h]; exact ak tW t else by rw [if_neg h]; exact ak tX t)) else by rw [if_neg h]; exact (if h : t<36 then by rw [if_pos h]; exact (if h : t<32 then by rw [if_pos h]; exact ak tY t else by rw [if_neg h]; exact ak tZ t) else by rw [if_neg h]; exact (if h : t<48 then by rw [if_pos h]; exact ak u0 t else by rw [if_neg h]; exact ak u1 t)))) else by rw [if_neg h]; exact (if h : t<288 then by rw [if_pos h]; exact (if h : t<128 then by rw [if_pos h]; exact (if h : t<72 then by rw [if_pos h]; exact ak u2 t else by rw [if_neg h]; exact (if h : t<96 then by rw [if_pos h]; exact ak u3 t else by rw [if_neg h]; exact ak u4 t)) else by rw [if_neg h]; exact (if h : t<192 then by rw [if_pos h]; exact (if h : t<144 then by rw [if_pos h]; exact ak sB t else by rw [if_neg h]; exact ak sC t) else by rw [if_neg h]; exact (if h : t<256 then by rw [if_pos h]; exact ak sD t else by rw [if_neg h]; exact ak sE t))) else by rw [if_neg h]; exact (if h : t<576 then by rw [if_pos h]; exact (if h : t<384 then by rw [if_pos h]; exact ak sF t else by rw [if_neg h]; exact (if h : t<512 then by rw [if_pos h]; exact ak sG t else by rw [if_neg h]; exact ak sH t)) else by rw [if_neg h]; exact (if h : t<1152 then by rw [if_pos h]; exact (if h : t<768 then by rw [if_pos h]; exact ak sI t else by rw [if_neg h]; exact ak sJ t) else by rw [if_neg h]; exact (if h : t<1536 then by rw [if_pos h]; exact ak qT t else by rw [if_neg h]; exact ak qU t)))))
theorem dE (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ bZ (d*u) := fI (d*u) ▸ f4 d u hd hu
end D.V
end
section
namespace D.T
open V
def walk (yes : ℕ → Bool) (cap e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, lo =>
    let p := lo+aF.aT lo
    if p^e≤cap then yes p && walk yes cap e fuel (p+1) else true
theorem cG (yes : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : walk yes cap e fuel lo=true) : yes p=true := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    let x := lo+aF.aT lo
    have hx : x≤p := aF.w0 hp lo hl
    have he := (Nat.pow_le_pow_left hx e).trans hc
    change (if x^e≤cap then yes x && walk yes cap e fuel (x+1) else true)=true at hh
    rw [if_pos he,Bool.and_eq_true] at hh
    by_cases a2 : x=p
    · simpa [a2] using hh.1
    · apply ih (x+1) (by omega) (by dsimp [x] at *; omega) hh.2
private theorem ee (f g : ℕ → Bool) (fg : ∀ p, f p=true → g p=true)
    (cap e fuel lo : ℕ) (h : walk f cap e fuel lo=true) : walk g cap e fuel lo=true := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    let x := lo+aF.aT lo
    by_cases hc : x^e≤cap
    · simp only [walk,show (lo+aF.aT lo)^e≤cap from hc, if_true,Bool.and_eq_true] at h ⊢
      exact ⟨fg _ h.1, ih _ h.2⟩
    · simp [walk,show ¬(lo+aF.aT lo)^e≤cap from hc]
def page (i : ℕ) := (List.range' (64*i) 64).filter aJ.bE
def N (i : ℕ) : List ℕ := (if i<156 then (if i<78 then (if i<39 then (if i<19 then (if i<9 then (if i<4 then (if i<2 then (if i<1 then [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] else [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]) else (if i<3 then [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191] else [193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251])) else (if i<6 then (if i<5 then [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317] else [331, 337, 347, 349, 353, 359, 367, 373, 379, 383]) else (if i<7 then [389, 397, 401, 409, 419, 421, 431, 433, 439, 443] else (if i<8 then [449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509] else [521, 523, 541, 547, 557, 563, 569, 571])))) else (if i<14 then (if i<11 then (if i<10 then [577, 587, 593, 599, 601, 607, 613, 617, 619, 631] else [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]) else (if i<12 then [709, 719, 727, 733, 739, 743, 751, 757, 761] else (if i<13 then [769, 773, 787, 797, 809, 811, 821, 823, 827, 829] else [839, 853, 857, 859, 863, 877, 881, 883, 887]))) else (if i<16 then (if i<15 then [907, 911, 919, 929, 937, 941, 947, 953] else [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]) else (if i<17 then [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087] else (if i<18 then [1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151] else [1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213]))))) else (if i<29 then (if i<24 then (if i<21 then (if i<20 then [1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279] else [1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327]) else (if i<22 then [1361, 1367, 1373, 1381, 1399] else (if i<23 then [1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471] else [1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]))) else (if i<26 then (if i<25 then [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597] else [1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663]) else (if i<27 then [1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723] else (if i<28 then [1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789] else [1801, 1811, 1823, 1831, 1847])))) else (if i<34 then (if i<31 then (if i<30 then [1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913] else [1931, 1933, 1949, 1951, 1973, 1979]) else (if i<32 then [1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039] else (if i<33 then [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111] else [2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]))) else (if i<36 then (if i<35 then [2179, 2203, 2207, 2213, 2221, 2237, 2239] else [2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297]) else (if i<37 then [2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357] else (if i<38 then [2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423] else [2437, 2441, 2447, 2459, 2467, 2473, 2477])))))) else (if i<58 then (if i<48 then (if i<43 then (if i<41 then (if i<40 then [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557] else [2579, 2591, 2593, 2609, 2617, 2621]) else (if i<42 then [2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687] else [2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749])) else (if i<45 then (if i<44 then [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803] else [2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879]) else (if i<46 then [2887, 2897, 2903, 2909, 2917, 2927, 2939] else (if i<47 then [2953, 2957, 2963, 2969, 2971, 2999, 3001] else [3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067])))) else (if i<53 then (if i<50 then (if i<49 then [3079, 3083, 3089, 3109, 3119, 3121] else [3137, 3163, 3167, 3169, 3181, 3187, 3191]) else (if i<51 then [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259] else (if i<52 then [3271, 3299, 3301, 3307, 3313, 3319, 3323] else [3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391]))) else (if i<55 then (if i<54 then [3407, 3413, 3433, 3449] else [3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517]) else (if i<56 then [3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583] else (if i<57 then [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643] else [3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]))))) else (if i<68 then (if i<63 then (if i<60 then (if i<59 then [3719, 3727, 3733, 3739, 3761, 3767, 3769] else [3779, 3793, 3797, 3803, 3821, 3823, 3833]) else (if i<61 then [3847, 3851, 3853, 3863, 3877, 3881, 3889] else (if i<62 then [3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967] else [3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027]))) else (if i<65 then (if i<64 then [4049, 4051, 4057, 4073, 4079, 4091, 4093] else [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159]) else (if i<66 then [4177, 4201, 4211, 4217, 4219] else (if i<67 then [4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283] else [4289, 4297, 4327, 4337, 4339, 4349])))) else (if i<73 then (if i<70 then (if i<69 then [4357, 4363, 4373, 4391, 4397, 4409] else [4421, 4423, 4441, 4447, 4451, 4457, 4463]) else (if i<71 then [4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523] else (if i<72 then [4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603] else [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663]))) else (if i<75 then (if i<74 then [4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733] else [4751, 4759, 4783, 4787, 4789, 4793, 4799]) else (if i<76 then [4801, 4813, 4817, 4831, 4861] else (if i<77 then [4871, 4877, 4889, 4903, 4909, 4919] else [4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987]))))))) else (if i<117 then (if i<97 then (if i<87 then (if i<82 then (if i<80 then (if i<79 then [4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051] else [5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]) else (if i<81 then [5147, 5153, 5167, 5171, 5179] else [5189, 5197, 5209, 5227, 5231, 5233, 5237])) else (if i<84 then (if i<83 then [5261, 5273, 5279, 5281, 5297, 5303, 5309] else [5323, 5333, 5347, 5351]) else (if i<85 then [5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437] else (if i<86 then [5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503] else [5507, 5519, 5521, 5527, 5531, 5557, 5563])))) else (if i<92 then (if i<89 then (if i<88 then [5569, 5573, 5581, 5591, 5623] else [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693]) else (if i<90 then [5701, 5711, 5717, 5737, 5741, 5743, 5749] else (if i<91 then [5779, 5783, 5791, 5801, 5807, 5813, 5821] else [5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881]))) else (if i<94 then (if i<93 then [5897, 5903, 5923, 5927, 5939] else [5953, 5981, 5987, 6007, 6011]) else (if i<95 then [6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079] else (if i<96 then [6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143] else [6151, 6163, 6173, 6197, 6199, 6203]))))) else (if i<107 then (if i<102 then (if i<99 then (if i<98 then [6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271] else [6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329]) else (if i<100 then [6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397] else (if i<101 then [6421, 6427, 6449, 6451] else [6469, 6473, 6481, 6491, 6521]))) else (if i<104 then (if i<103 then [6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581] else [6599, 6607, 6619, 6637, 6653]) else (if i<105 then [6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719] else (if i<106 then [6733, 6737, 6761, 6763, 6779, 6781] else [6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841])))) else (if i<112 then (if i<109 then (if i<108 then [6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911] else [6917, 6947, 6949, 6959, 6961, 6967, 6971]) else (if i<110 then [6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039] else (if i<111 then [7043, 7057, 7069, 7079, 7103] else [7109, 7121, 7127, 7129, 7151, 7159]))) else (if i<114 then (if i<113 then [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229] else [7237, 7243, 7247, 7253, 7283]) else (if i<115 then [7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351] else (if i<116 then [7369, 7393, 7411, 7417] else [7433, 7451, 7457, 7459, 7477, 7481, 7487])))))) else (if i<136 then (if i<126 then (if i<121 then (if i<119 then (if i<118 then [7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549] else [7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607]) else (if i<120 then [7621, 7639, 7643, 7649, 7669, 7673] else [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741])) else (if i<123 then (if i<122 then [7753, 7757, 7759, 7789, 7793] else [7817, 7823, 7829, 7841, 7853, 7867]) else (if i<124 then [7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933] else (if i<125 then [7937, 7949, 7951, 7963, 7993] else [8009, 8011, 8017, 8039, 8053, 8059])))) else (if i<131 then (if i<128 then (if i<127 then [8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123] else [8147, 8161, 8167, 8171, 8179, 8191]) else (if i<129 then [8209, 8219, 8221, 8231, 8233, 8237, 8243] else (if i<130 then [8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317] else [8329, 8353, 8363, 8369, 8377]))) else (if i<133 then (if i<132 then [8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447] else [8461, 8467, 8501]) else (if i<134 then [8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573] else (if i<135 then [8581, 8597, 8599, 8609, 8623, 8627, 8629] else [8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]))))) else (if i<146 then (if i<141 then (if i<138 then (if i<137 then [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761] else [8779, 8783, 8803, 8807, 8819, 8821, 8831]) else (if i<139 then [8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893] else (if i<140 then [8923, 8929, 8933, 8941, 8951] else [8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013]))) else (if i<143 then (if i<142 then [9029, 9041, 9043, 9049, 9059, 9067] else [9091, 9103, 9109, 9127, 9133, 9137, 9151]) else (if i<144 then [9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209] else (if i<145 then [9221, 9227, 9239, 9241, 9257, 9277] else [9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343])))) else (if i<151 then (if i<148 then (if i<147 then [9349, 9371, 9377, 9391, 9397, 9403] else [9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467]) else (if i<149 then [9473, 9479, 9491, 9497, 9511, 9521, 9533] else (if i<150 then [9539, 9547, 9551, 9587] else [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661]))) else (if i<153 then (if i<152 then [9677, 9679, 9689, 9697, 9719, 9721] else [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791]) else (if i<154 then [9803, 9811, 9817, 9829, 9833, 9839, 9851] else (if i<155 then [9857, 9859, 9871, 9883, 9887, 9901, 9907] else [9923, 9929, 9931, 9941, 9949, 9967, 9973])))))))) else (if i<234 then (if i<195 then (if i<175 then (if i<165 then (if i<160 then (if i<158 then (if i<157 then [10007, 10009, 10037, 10039] else [10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111]) else (if i<159 then [10133, 10139, 10141, 10151, 10159, 10163, 10169] else [10177, 10181, 10193, 10211, 10223])) else (if i<162 then (if i<161 then [10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303] else [10313, 10321, 10331, 10333, 10337, 10343, 10357]) else (if i<163 then [10369, 10391, 10399, 10427, 10429] else (if i<164 then [10433, 10453, 10457, 10459, 10463, 10477, 10487] else [10499, 10501, 10513, 10529, 10531, 10559])))) else (if i<170 then (if i<167 then (if i<166 then [10567, 10589, 10597, 10601, 10607, 10613] else [10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687]) else (if i<168 then [10691, 10709, 10711, 10723, 10729, 10733, 10739] else (if i<169 then [10753, 10771, 10781, 10789, 10799] else [10831, 10837, 10847, 10853, 10859, 10861, 10867]))) else (if i<172 then (if i<171 then [10883, 10889, 10891, 10903, 10909, 10937, 10939] else [10949, 10957, 10973, 10979, 10987, 10993, 11003]) else (if i<173 then [11027, 11047, 11057, 11059, 11069, 11071] else (if i<174 then [11083, 11087, 11093, 11113, 11117, 11119, 11131] else [11149, 11159, 11161, 11171, 11173, 11177, 11197]))))) else (if i<185 then (if i<180 then (if i<177 then (if i<176 then [11213, 11239, 11243, 11251, 11257, 11261] else [11273, 11279, 11287, 11299, 11311, 11317, 11321]) else (if i<178 then [11329, 11351, 11353, 11369, 11383] else (if i<179 then [11393, 11399, 11411, 11423, 11437, 11443, 11447] else [11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519]))) else (if i<182 then (if i<181 then [11527, 11549, 11551, 11579] else [11587, 11593, 11597, 11617, 11621, 11633]) else (if i<183 then [11657, 11677, 11681, 11689, 11699, 11701] else (if i<184 then [11717, 11719, 11731, 11743] else [11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839])))) else (if i<190 then (if i<187 then (if i<186 then [11863, 11867, 11887, 11897, 11903] else [11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959]) else (if i<188 then [11969, 11971, 11981, 11987, 12007, 12011] else (if i<189 then [12037, 12041, 12043, 12049, 12071, 12073] else [12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157]))) else (if i<192 then (if i<191 then [12161, 12163, 12197, 12203, 12211] else [12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281]) else (if i<193 then [12289, 12301, 12323, 12329, 12343, 12347] else (if i<194 then [12373, 12377, 12379, 12391, 12401, 12409, 12413] else [12421, 12433, 12437, 12451, 12457, 12473, 12479])))))) else (if i<214 then (if i<204 then (if i<199 then (if i<197 then (if i<196 then [12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541] else [12547, 12553, 12569, 12577, 12583, 12589, 12601]) else (if i<198 then [12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671] else [12689, 12697, 12703, 12713, 12721])) else (if i<201 then (if i<200 then [12739, 12743, 12757, 12763, 12781, 12791, 12799] else [12809, 12821, 12823, 12829, 12841, 12853]) else (if i<202 then [12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923] else (if i<203 then [12941, 12953, 12959, 12967, 12973, 12979, 12983] else [13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049])))) else (if i<209 then (if i<206 then (if i<205 then [13063, 13093, 13099, 13103, 13109] else [13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183]) else (if i<207 then [13187, 13217, 13219, 13229, 13241] else (if i<208 then [13249, 13259, 13267, 13291, 13297, 13309] else [13313, 13327, 13331, 13337, 13339, 13367]))) else (if i<211 then (if i<210 then [13381, 13397, 13399, 13411, 13417, 13421] else [13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499]) else (if i<212 then [13513, 13523, 13537, 13553, 13567] else (if i<213 then [13577, 13591, 13597, 13613, 13619, 13627] else [13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693]))))) else (if i<224 then (if i<219 then (if i<216 then (if i<215 then [13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759] else [13763, 13781, 13789, 13799, 13807]) else (if i<217 then [13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883] else (if i<218 then [13901, 13903, 13907, 13913, 13921, 13931, 13933] else [13963, 13967, 13997, 13999, 14009, 14011]))) else (if i<221 then (if i<220 then [14029, 14033, 14051, 14057, 14071] else [14081, 14083, 14087, 14107, 14143]) else (if i<222 then [14149, 14153, 14159, 14173, 14177, 14197, 14207] else (if i<223 then [14221, 14243, 14249, 14251] else [14281, 14293, 14303, 14321, 14323, 14327])))) else (if i<229 then (if i<226 then (if i<225 then [14341, 14347, 14369, 14387, 14389] else [14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461]) else (if i<227 then [14479, 14489, 14503, 14519] else (if i<228 then [14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591] else [14593, 14621, 14627, 14629, 14633, 14639, 14653]))) else (if i<231 then (if i<230 then [14657, 14669, 14683, 14699, 14713, 14717] else [14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783]) else (if i<232 then [14797, 14813, 14821, 14827, 14831, 14843] else (if i<233 then [14851, 14867, 14869, 14879, 14887, 14891, 14897] else [14923, 14929, 14939, 14947, 14951, 14957, 14969]))))))) else (if i<273 then (if i<253 then (if i<243 then (if i<238 then (if i<236 then (if i<235 then [14983, 15013, 15017, 15031] else [15053, 15061, 15073, 15077, 15083, 15091, 15101]) else (if i<237 then [15107, 15121, 15131, 15137, 15139, 15149, 15161] else [15173, 15187, 15193, 15199, 15217, 15227])) else (if i<240 then (if i<239 then [15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289] else [15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359]) else (if i<241 then [15361, 15373, 15377, 15383, 15391, 15401, 15413] else (if i<242 then [15427, 15439, 15443, 15451, 15461, 15467, 15473] else [15493, 15497, 15511, 15527, 15541, 15551])))) else (if i<248 then (if i<245 then (if i<244 then [15559, 15569, 15581, 15583, 15601, 15607] else [15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679]) else (if i<246 then [15683, 15727, 15731, 15733, 15737, 15739] else (if i<247 then [15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803] else [15809, 15817, 15823, 15859]))) else (if i<250 then (if i<249 then [15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923] else [15937, 15959, 15971, 15973, 15991]) else (if i<251 then [16001, 16007, 16033, 16057, 16061, 16063] else (if i<252 then [16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127] else [16139, 16141, 16183, 16187, 16189]))))) else (if i<263 then (if i<258 then (if i<255 then (if i<254 then [16193, 16217, 16223, 16229, 16231, 16249, 16253] else [16267, 16273, 16301, 16319]) else (if i<256 then [16333, 16339, 16349, 16361, 16363, 16369, 16381] else (if i<257 then [16411, 16417, 16421, 16427, 16433, 16447] else [16451, 16453, 16477, 16481, 16487, 16493]))) else (if i<260 then (if i<259 then [16519, 16529, 16547, 16553, 16561, 16567, 16573] else [16603, 16607, 16619, 16631, 16633]) else (if i<261 then [16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703] else (if i<262 then [16729, 16741, 16747, 16759, 16763] else [16787, 16811, 16823, 16829, 16831])))) else (if i<268 then (if i<265 then (if i<264 then [16843, 16871, 16879, 16883, 16889] else [16901, 16903, 16921, 16927, 16931, 16937, 16943]) else (if i<266 then [16963, 16979, 16981, 16987, 16993, 17011, 17021] else (if i<267 then [17027, 17029, 17033, 17041, 17047, 17053, 17077] else [17093, 17099, 17107, 17117, 17123, 17137]))) else (if i<270 then (if i<269 then [17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209] else [17231, 17239, 17257]) else (if i<271 then [17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341] else (if i<272 then [17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401] else [17417, 17419, 17431, 17443, 17449, 17467, 17471])))))) else (if i<292 then (if i<282 then (if i<277 then (if i<275 then (if i<274 then [17477, 17483, 17489, 17491, 17497, 17509, 17519] else [17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599]) else (if i<276 then [17609, 17623, 17627, 17657, 17659] else [17669, 17681, 17683, 17707, 17713])) else (if i<279 then (if i<278 then [17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791] else [17807, 17827, 17837, 17839, 17851]) else (if i<280 then [17863, 17881, 17891, 17903, 17909, 17911] else (if i<281 then [17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981] else [17987, 17989, 18013, 18041, 18043, 18047])))) else (if i<287 then (if i<284 then (if i<283 then [18049, 18059, 18061, 18077, 18089, 18097] else [18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169]) else (if i<285 then [18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233] else (if i<286 then [18251, 18253, 18257, 18269, 18287, 18289, 18301] else [18307, 18311, 18313, 18329, 18341, 18353, 18367]))) else (if i<289 then (if i<288 then [18371, 18379, 18397, 18401, 18413, 18427] else [18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493]) else (if i<290 then [18503, 18517, 18521, 18523, 18539, 18541, 18553] else (if i<291 then [18583, 18587, 18593, 18617] else [18637, 18661, 18671, 18679]))))) else (if i<302 then (if i<297 then (if i<294 then (if i<293 then [18691, 18701, 18713, 18719, 18731, 18743, 18749] else [18757, 18773, 18787, 18793, 18797, 18803]) else (if i<295 then [18839, 18859, 18869] else (if i<296 then [18899, 18911, 18913, 18917, 18919] else [18947, 18959, 18973, 18979, 19001]))) else (if i<299 then (if i<298 then [19009, 19013, 19031, 19037, 19051, 19069] else [19073, 19079, 19081, 19087, 19121]) else (if i<300 then [19139, 19141, 19157, 19163, 19181, 19183] else (if i<301 then [19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259] else [19267, 19273, 19289, 19301, 19309, 19319])))) else (if i<307 then (if i<304 then (if i<303 then [19333, 19373, 19379, 19381, 19387, 19391] else [19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447]) else (if i<305 then [19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507] else (if i<306 then [19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583] else [19597, 19603, 19609]))) else (if i<309 then (if i<308 then [19661, 19681, 19687, 19697, 19699, 19709] else [19717, 19727, 19739, 19751, 19753, 19759, 19763]) else (if i<310 then [19777, 19793, 19801, 19813, 19819] else (if i<311 then [19841, 19843, 19853, 19861, 19867, 19889, 19891] else [19913, 19919, 19927, 19937, 19949, 19961, 19963])))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vZ : ∀ i : Fin 312, N i = page i := by decide +kernel
private theorem qV {p : ℕ} (hp : p.Prime) (low : p<19968) : p ∈ N (p/64) := by
  have eq : N (p/64)=page (p/64) := vZ ⟨p/64,by omega⟩
  simp only [eq, page, List.mem_filter, aJ.dw p hp, and_true]
  exact List.mem_range'.mpr ⟨p%64,by omega,by omega⟩
def cD (visit : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, i =>
    (if lo ≤ 64*i ∧ 64*i+63 ≤ hi then (N i).all visit else
      (N i).all (fun p => if p<lo then true else if hi<p then true else visit p)) &&
    cD visit lo hi k (i+1)
private theorem qX (visit : ℕ → Bool) (lo hi k i p : ℕ)
    (hp : p.Prime) (hl : lo≤p) (hu : p≤hi) (hs : hi<19968)
    (a3 : i ≤ p/64) (a2 : p/64 < i+k)
    (h : cD visit lo hi k i=true) : visit p=true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    simp only [cD, Bool.and_eq_true] at h
    by_cases eq : i=p/64
    · subst i
      have mem := qV hp (by omega)
      have a9 := h.1
      split at a9
      · exact List.all_eq_true.mp a9 p mem
      · simpa [not_lt.mpr hl,not_lt.mpr hu] using List.all_eq_true.mp a9 p mem
    · exact ih (i+1) (by omega) (by omega) h.2
def finish (visit : ℕ → Bool) (cap e fuel lo : ℕ) : Bool :=
  if e=1 ∧ cap<19968 then cD visit lo cap (cap/64+1-lo/64) (lo/64)
  else walk visit cap e fuel lo
theorem ju (visit : ℕ → Bool) (cap e fuel lo p : ℕ) (hp : p.Prime) (hl : lo≤p)
    (hc : p^e≤cap) (hf : p-lo<fuel) (hh : finish visit cap e fuel lo=true) : visit p=true := by
  unfold finish at hh
  split at hh
  · rename_i hot
    rw [hot.1,pow_one] at hc
    exact qX visit lo cap _ _ p hp hl hc hot.2 (by omega) (by omega) hh
  · exact cG _ _ _ _ _ _ hp hl hc hf hh
def branch (B : ℕ) (allowed R : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then finish (fun p => let q := b*p^e; !allowed q || R q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+W u) (B+1) lo
def tree (B : ℕ) (allowed R : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => a2 0 t lo b || (decide (t=1) && R b)
  | depth+1, t, lo, b => a2 (depth+1) t lo b ||
    (if t=1 then R b else (bZ t).all fun d =>
      branch B allowed R (tree B allowed R a2 depth) t lo b d)
def empty (_ _ _ _ : ℕ) : Bool := false
private theorem count_pos {lo t n : ℕ} (c : af lo t n) : 0<t := by
  induction c with
  | one => decide
  | step hp hl he tail ih => exact Nat.mul_pos (by omega) ih
private theorem cF {lo t n : ℕ} (c : af lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have := count_pos tail
    have := Nat.mul_le_mul_left (e+1) this
    omega
theorem cB (B : ℕ) (allowed R : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0<b) (c : af lo t n) (bound : b*n≤B) (valid : allowed (b*n)=true)
    (h : tree B allowed R empty depth t lo b=true) : R (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [tree,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [cF c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [tree,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have av : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [tree,empty,Bool.false_or,if_neg av,List.all_eq_true] at h
      have br := h (e+1) (dE (e+1) t (by omega) ht)
      have a3 : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(W t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.ax (by omega) (al t))
      have cap : p^(e+W t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+W t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases a2 : t=1
      · have hu := cF tail a2
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [branch,a3,Nat.add_sub_cancel,if_pos a2] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := ju _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [branch,a3,Nat.add_sub_cancel,if_neg a2] at br
        have hh := cG _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next
theorem expand (B : ℕ) (allowed R : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, a2 d t lo b=true → tree B allowed R empty d t lo b=true)
    (d t lo b : ℕ) (h : tree B allowed R a2 d t lo b=true) :
    tree B allowed R empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [tree,Bool.or_eq_true] at h
    simp only [tree,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [tree,Bool.or_eq_true] at h
    rcases h with a3 | h
    · exact hk _ _ _ _ a3
    simp only [tree,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show R b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [branch,if_pos hu] using hh
      · simp only [branch,if_neg hu] at hh ⊢
        exact ee _ _ (fun p => ih _ _ _) _ _ _ _ hh
end D.T
end
section
namespace D.aA
open V
def small : ℕ := 0xaf2fa8f8a2d02a93ae69c9f8987d5efe
def powers : ℕ := 0x1c38aa53309b071b9e15ce2291dd4a6b3499280
def mask : ℕ := powers*small
private theorem covered : ∀ p : Fin 103, p.val.Prime → p.val ∣ small := by decide +kernel
private theorem cH : ∀ x : Fin 175, x.val ∣ mask → x.val ∣ powers := by decide +kernel
private theorem N : ∀ p : Fin 175, p.val.Prime → p.val ∣ mask → p.val < 103 := by decide +kernel
theorem lower {n t : ℕ} (hn : 0 < n) (count : n.divisors.card=t)
    (short : n.gcd mask < 175) :
    (n.gcd mask).divisors.card ∣ t ∧
    (n.gcd mask) * 103^(W (t/(n.gcd mask).divisors.card)) ≤ n := by
  let g := n.gcd mask
  let r := n / g
  have dg : g ∣ n := Nat.gcd_dvd_left _ _
  have mg : g ∣ mask := Nat.gcd_dvd_right _ _
  have decomp : g*r=n := Nat.mul_div_cancel' dg
  have gn : 0<g := Nat.pos_of_dvd_of_pos dg hn
  have rn : r≠0 := by intro h; simp [h] at decomp; omega
  have a2 (p : ℕ) (prime : p.Prime) (pr : p∣r) : 103≤p := by
    by_contra! h
    have dm : g*p ∣ mask := mul_dvd_mul (cH ⟨g,short⟩ mg) (covered ⟨p,h⟩ prime)
    have dn : g*p ∣ n := decomp ▸ mul_dvd_mul_left g pr
    have le := Nat.le_of_dvd gn (Nat.dvd_gcd dn dm)
    have gt := Nat.mul_lt_mul_of_pos_left prime.one_lt gn
    omega
  have co : g.Coprime r := by
    change g.gcd r = 1
    by_contra a3
    let p := (g.gcd r).minFac
    have hp := Nat.minFac_prime a3
    have pg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g r)
    have pr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g r)
    have hi := Nat.le_of_dvd gn pg
    exact (not_lt.mpr (a2 p hp pr)) (N ⟨p,lt_of_le_of_lt hi short⟩ hp (pg.trans mg))
  have num : g.divisors.card*r.divisors.card=t := by rw [←co.card_divisors_mul,decomp,count]
  have pos : 0<g.divisors.card := by exact Finset.card_pos.mpr ⟨1,by simp [gn.ne']⟩
  have eq : t/g.divisors.card=r.divisors.card := by rw [←num,Nat.mul_div_cancel_left _ pos]
  have chain := ar r 103 rn a2
  have lo := chain.ax (by decide) (al r.divisors.card)
  refine ⟨⟨_,num.symm⟩,?_⟩
  change g*103^(W (t/g.divisors.card))≤n
  rw [eq,←decomp]
  exact Nat.mul_le_mul_left g lo
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem qW : ∀ x : Fin 175, x.val%2=1 → x.val%3≠0 →
    x.val.divisors.card ∣ 96 → 213536830506 < x.val*103^(W (96/x.val.divisors.card)) := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem mC : ∀ x : Fin 140, x.val%2=0 → x.val%3≠0 →
    x.val.divisors.card ∣ 192 → 213536830506 < x.val*103^(W (192/x.val.divisors.card)) := by
  decide +kernel
def impossible (q : ℕ) : Bool :=
  decide ((q-2).gcd mask < 175) || decide ((q-1).gcd mask < 140)
theorem bT (q : ℕ) (qb : 3≤q) (ub : q≤213536830506) (odd : q%2=1) (th : 3∣q)
    (c1 : (q-2).divisors.card=96) (c0 : (q-1).divisors.card=192) :
    impossible q=false := by
  let a := (q-2).gcd mask
  let b := (q-1).gcd mask
  have da : a ∣ q-2 := Nat.gcd_dvd_left _ _
  have db : b ∣ q-1 := Nat.gcd_dvd_left _ _
  have a2 : a%2=1 := by
    by_contra h
    have := (show 2 ∣ a by omega).trans da
    omega
  have a3 : a%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans da
    omega
  have b2 : b%2=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd (show 2∣q-1 by omega) (by decide))
  have b3 : b%3≠0 := by
    intro h
    have := (Nat.dvd_of_mod_eq_zero h).trans db
    omega
  have av : ¬a < 175 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) c1 h
    exact (not_lt.mpr (hl.trans (by omega))) (qW ⟨a,h⟩ a2 a3 hd)
  have br : ¬b < 140 := by
    intro h
    obtain ⟨hd,hl⟩ := lower (by omega) c0 (show b<175 by omega)
    exact (not_lt.mpr (hl.trans (by omega))) (mC ⟨b,h⟩ b2 b3 hd)
  change (decide (a<175) || decide (b<140))=false
  simp [av,br]
end D.aA
namespace D.a7
open Z
def R (f : Z.aw) (K q : ℕ) : Bool := match f with
  | .left => a5.aU (q-6) K 6
  | .right => a5.aU (q-5) K 5
  | .Q => aA.impossible q || a5.Q (q-6) K
  | .half => a5.aU (2*q-6) K 6
def subtree (f : Z.aw) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  T.tree (bound f) (allowed f) (R f K) hint
def search (f : Z.aw) (K : ℕ) := subtree f K T.empty 12 (bG f K) (lower f) 1
theorem xC {f : Z.aw} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=bG f K) (a3 : ∀ p, p.Prime → p∣q → lower f≤p)
    (a2 : allowed f q=true) (checked : search f K=true) : R f K q=true := by
  have c := ar q (lower f) (by omega) a3
  rw [ht] at c
  simpa using T.cB (bound f) (allowed f) (R f K) 12 (bG f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using a2) checked
end D.a7
end
section
namespace D.a7
open a0
def bf (f : Z.aw) (K : ℕ) (a2 : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  subtree f K a2 (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)
def a9 (a2 index : ℕ → ℕ) (size d t l b : ℕ) : Bool :=
  let i := index b
  let x := a2 i
  decide (i<size) && x%16 == d && x/16%2048 == t && x/32768%32768 == l && x/1073741824 == b
theorem bJ (f : Z.aw) (K : ℕ) (a2 index : ℕ → ℕ) (size : ℕ)
    (cert : A (fun i => bf f K T.empty (a2 i)) 0 size)
    (d t l b : ℕ) (h : a9 a2 index size d t l b=true) : subtree f K T.empty d t l b=true := by
  simp only [a9,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have a3 := cert (index b) (by omega) hi
  simpa only [bf,hd,ht,hl,hb] using a3
end D.a7
end
namespace D.aD
open a7 OMA.S_oeis_a340230
abbrev B := 213536830506
def N : List ℕ := [3,5,7,11,13,17,19,23]
def key (ps : List ℕ) (n : ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
private theorem bK {n p : ℕ} (pn : 0 < n) (hp : p.Prime) {ps : List ℕ} (sep : p ∉ ps) :
    let e := n.factorization p
    let u := n / p^e
    key (p::ps) n = p^e * key ps u := by
  let e := n.factorization p
  let u := n / p^e
  have hu : 0 < u := Nat.ordCompl_pos p pn.ne'
  have hm : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
  change p^e * key ps n = p^e * key ps u
  congr 1
  unfold key
  congr 1
  apply List.map_congr_left
  intro s hs
  have ne : s ≠ p := by intro eq; exact sep (eq ▸ hs)
  have zero : p.factorization s=0 := by
    rw [hp.factorization]
    simp [ne]
  have heq : n.factorization s = u.factorization s := by
    rw [←hm, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,zero,smul_zero,zero_add]
  rw [heq]
def bw (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(V.W t) ≤ B
    then root d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then bw L U root ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
private theorem bR (ps : List ℕ) (n : ℕ) (prime : ∀ p∈ps, Nat.Prime p) :
    0 < key ps n := by
  induction ps with
  | nil => simp [key]
  | cons p ps ih =>
    have hp := prime p (by simp)
    have a2 := ih (fun q hq => prime q (by simp [hq]))
    change 0 < p^_ * key ps n
    exact Nat.mul_pos (pow_pos hp.pos _) a2
theorem iG (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (b3 : ∀ d t b, root d t b = true → subtree .Q 6 T.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (av : n.divisors.card=t)
    (a3 : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : bw L U root ps d t b=true) :
    (aA.impossible (b*n) || a5.Q (b*n-6) 6)=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := ar n 29 pn.ne' (by
      intro p hp hd
      simpa using (a3 p hp hd))
    rw [av] at c
    have pow_le := c.ax (by decide) (V.al t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have da : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have br : root d t b = true := by simpa [bw,l,u,da,small] using ok
    exact T.cB (Z.bound .Q) (Z.allowed .Q)
      (R .Q 6) d t 29 n b pb c (by simpa [Z.bound] using size)
      (by rfl) (b3 d t b br)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have b2 : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,av,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have a2 : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [bK pn hp dp.1, Nat.mul_assoc]
    have c2 : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (bR (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have c1 : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt c1
      simp [List.mem_range]; omega
    simp only [bw,if_neg c2,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 b2 pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v c0 hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases a3 v c0 hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (a2 ▸ lower) (a2 ▸ upper) (a2 ▸ three) next
    simpa only [eq] using a
private theorem dW (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key N q) (hi : key N q < U)
    (root : ℕ → ℕ → ℕ → Bool) (a2 : ∀ d t b, root d t b=true →
       subtree .Q 6 T.empty d t 29 b = true)
    (checked : bw L U root N 12 384 1=true) :
    (aA.impossible (q) || a5.Q (q-6) 6)=true := by
  have pp : ∀ p∈N, Nat.Prime p := by decide
  have a3 : ∀ p, p.Prime → p∣q → p∈N ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈N := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key N q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using iG L U root a2 N 12 384 1 q (by decide) pp pos (by decide)
    ht a3 (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem iF (L U : ℕ) (root : ℕ → ℕ → ℕ → Bool)
    (a2 : ∀ d t b, root d t b=true → subtree .Q 6 T.empty d t 29 b=true)
    (checked : bw L U root N 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key N (m+6) ∧ key N (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key N (m+5) ∧ key N (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := dW (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ a2 checked
    have ok := aA.bT (m+6) (by omega) (by omega) (by omega) h3
      (by rw [show m+6-2=m+4 by omega]; exact h 4 (by decide))
      (by rw [show m+6-1=m+5 by omega]; exact h 5 (by decide))
    rw [ok, Bool.false_or] at r
    simp [a5.cJ pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := dW (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ a2 checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    have ok := aA.bT (m+5) (by omega) (by omega) (by omega) h3
      (by rw [show m+5-2=m+3 by omega]; exact h 3 (by decide))
      (by rw [show m+5-1=m+4 by omega]; exact h 4 (by decide))
    rw [ok, Bool.false_or] at r
    rw [a5.cI h'] at r
    exact Bool.noConfusion r
end D.aD
namespace D.aE
open a7 a0 aD
private def x4 : Array ℕ := #[0x61bf1ec00f0026, 0x6363ad400f0048, 0x656d2ac00f0048, 0x687cda40100026, 0x68a575400f0026, 0x6a3e69c0100048, 0x6c6bde40100048, 0x6d3f04400f0026, 0x6fdd01c0100026, 0x729cd5c00f0025, 0x74c7c6c0100026, 0x7a845740100025, 0x7cb60cc0130026, 0x7ece9f40130048, 0x8167f8c0130048, 0x8583a740130026, 0x8a3183c0150026, 0x8b620e40130026, 0x8c841840150048, 0x8f655fc0150048, 0x90ef3f40160026, 0x923adbc0130025, 0x935ed4c0160048, 0x93f2c040150026, 0x96641340160048, 0x9a739340150026, 0x9b2a4cc0160026, 0x9e6ab640180026, 0xa1144dc0180048, 0xa1fc55c0160026, 0xa209dec0150025, 0xa4617a40180048]
private def x5 : Array ℕ := #[0xa99965c0180026, 0xa9f16040160025, 0xb10ddac0180026, 0xb2a3e8c01b0026, 0xb5a483401b0048, 0xb95d94c01b0048, 0xb9c06340180025, 0xbf400b401b0026, 0xc6dd1b401e0026, 0xc7a822401b0026, 0xcd9ad6c01f0026, 0xd176e7c01b0025, 0xd4e6b0c01e0026, 0xdc1e3d401f0026, 0xde4269c01e0026, 0xe1d40940220026, 0xe5cb2c401f0026, 0xe92d6c401e0025, 0xef4f8040240026, 0xf114edc01f0025, 0xf1c4e2c0220026, 0xf60d3bc0250026, 0xfc6573c0220026, 0x10033fbc0240026, 0x1076b8840250026, 0x108cb7240220025, 0x10a466e40280026, 0x10b76f8c0240026, 0x112ffbb40250026, 0x117c1e5402a0026, 0x1189a7540240025, 0x11d122dc0280026]
private def x6 : Array ℕ := #[0x12081f6c0250025, 0x1299a02c0280026, 0x12b8146c02a0026, 0x12bfb17c02d0026, 0x138387b40280025, 0x138ab87c02a0026, 0x14127ec402d0026, 0x146f205c0310026, 0x148077e402a0025, 0x14f45cf402d0026, 0x1546d7cc0330026, 0x15b2b3840340026, 0x15e061e40310026, 0x15fbe02c02d0025, 0x168a6af40360026, 0x16c753740330026, 0x16d68d940310026, 0x16f646ac0370026, 0x173acc3c0340026, 0x17c7a5e40330026, 0x17cdfe1c0390026, 0x17f5c08c0310025, 0x1821bdcc0360026, 0x1840320c0340026, 0x189536940370026, 0x18f2b0bc0330025, 0x19314a5c0360026, 0x197128d40340025, 0x197c28240390026, 0x19a9d6840370026, 0x1a6e19040360025, 0x1a9aeed40390026]
private def x7 : Array ℕ := #[0x1ac100240400026, 0x1aec911c0370025, 0x1b98b7940420026, 0x1be9814c0390025, 0x1ca4759c0400026, 0x1cdc4abc0450026, 0x1d4826740460026, 0x1d8b672c0420026, 0x1de6c3ec0400026, 0x1ed7dc3c0420026, 0x1ee5d1840450026, 0x1f594a4c0460026, 0x1f5ec9f40400025, 0x1f63710c04b0026, 0x1fcf4cc404c0026, 0x204180b40450026, 0x205bba240420025, 0x20ba0cdc0460026, 0x2112dfec04f0026, 0x219aa63404b0026, 0x21d7226c0450025, 0x220e1efc04c0026, 0x22559a840460025, 0x225673140520026, 0x2314c9a404b0026, 0x232e2a840540026, 0x2368895404f0026, 0x238d55cc04c0026, 0x2471bdac0570026, 0x24c2f3ac0520026, 0x24cdf2fc04b0025, 0x24f6fa4404f0026]
private def x8 : Array ℕ := #[0x254c6b1404c0025, 0x25a9e53c0540026, 0x25b550d405a0026, 0x26212c8c05b0026, 0x26609ebc0520026, 0x26c7d35c04f0025, 0x27044f940570026, 0x2751b70c0540026, 0x283c77240600026, 0x28433ba40520025, 0x285eb9ec05a0026, 0x28a852dc0610026, 0x28bb5b840570026, 0x28d232b405b0026, 0x29402bd40540025, 0x29800a4c0630026, 0x29ebe6040640026, 0x2a24fffc05a0026, 0x2a9d8c2405b0026, 0x2abb941c0570025, 0x2b138e9c0600026, 0x2b8707640610026, 0x2c36fc6405a0025, 0x2c6df8f40630026, 0x2c730c5406a0026, 0x2cb5747c05b0025, 0x2ce171bc0640026, 0x2cf848ec0600026, 0x2d70d5140610026, 0x2e61ed640630026, 0x2eda798c0640026, 0x2efa32a40700026]
private def x9 : Array ℕ := #[0x2f2dccf40600025, 0x2f96466c06a0026, 0x2fac450c0610025, 0x2fd1ea140720026, 0x303dc5cc0730026, 0x30a9353c0630025, 0x31157d3c0750026, 0x3127ad540640025, 0x31adc27c06a0026, 0x324b1b1c0700026, 0x325910640780026, 0x32c4ec1c0790026, 0x33320cac0720026, 0x33a585740730026, 0x341e7de406a0025, 0x34810b6c0700026, 0x348c77040750026, 0x34e036b407e0026, 0x357223bc0720026, 0x35e6e15c0780026, 0x35eaafe40730026, 0x3623c9dc0810026, 0x365a5a240790026, 0x36dbc8340750026, 0x37154e740700025, 0x37675d040840026, 0x38123ea40720025, 0x38456cac0780026, 0x3890b6bc0730025, 0x389bb60c07e0026, 0x38aaf02c0870026, 0x38bdf8d40790026]
private def xb : Array ℕ := #[0x3916cbe40880026, 0x398da6ec0750025, 0x39f620640810026, 0x3a5a5f0c08b0026, 0x3b090f340780025, 0x3b18b59c07e0026, 0x3b32167c08d0026, 0x3b508abc0840026, 0x3b87874c0790025, 0x3b9df23408e0026, 0x3c825a140810026, 0x3caaf5140870026, 0x3d1e6ddc0880026, 0x3db93ccc0930026, 0x3debfe8c0840026, 0x3dffdfc407e0025, 0x3e78d83408b0026, 0x3f55a3040870026, 0x3f5fc9c408d0026, 0x3f7b480c0810025, 0x3fce2f2c0880026, 0x3fd3428c08e0026, 0x40ac3ed409a0026, 0x40f6b0540840025, 0x4137d3a408b0026, 0x4183f64409c0026, 0x41efd1fc09d0026, 0x42149e740930026, 0x4228ebf408d0026, 0x4272189c0870025, 0x42a1781c08e0026, 0x42c7896c09f0026]
private def xc : Array ℕ := #[0x42f090b40880025, 0x446bf8fc08b0025, 0x44fc34e40930026, 0x453cebec09a0026, 0x4568e92c08d0025, 0x45ba8b740a60026, 0x45e7614408e0025, 0x4623dd7c09c0026, 0x4697564409d0026, 0x46fe1e9c0a90026, 0x477e47d409f0026, 0x484809fc09a0026, 0x485fb9bc0930025, 0x491969340ae0026, 0x4939224c09c0026, 0x498544ec0af0026, 0x49b1ae7409d0026, 0x4a5cfc5c0b10026, 0x4aa2c6c409f0026, 0x4aa6954c0a60026, 0x4ba08f840b40026, 0x4bd5026409a0025, 0x4c00ffa40a90026, 0x4cd1f29409c0025, 0x4d4ffe640b80026, 0x4d506aac09d0025, 0x4dee9bdc0a60026, 0x4e425b8c0ae0026, 0x4e4d5adc09f0025, 0x4e93918c0bb0026, 0x4eb5d4540af0026, 0x4f5840540a90026]
private def xd : Array ℕ := #[0x4f9cc5e40b10026, 0x4fd724b40be0026, 0x50aedc240c00026, 0x50f7303c0b40026, 0x51b2fd1c0ae0026, 0x51c2a3840a60025, 0x51f26f4c0c30026, 0x522b89440af0026, 0x52c5135c0b80026, 0x531ca1940b10026, 0x533e0bcc0a90025, 0x53a1de2c0c70026, 0x541f7db40bb0026, 0x5479959c0c90026, 0x5486460c0b40026, 0x5579e80c0be0026, 0x55b664440ae0025, 0x5629047c0cd0026, 0x5634dc5c0af0025, 0x5660d99c0c00026, 0x566876ac0b80026, 0x5731cc8c0b10025, 0x57bb43f40c30026, 0x57d21b240bb0026, 0x58444f140d20026, 0x58ad34d40b40025, 0x58b02acc0d30026, 0x593bbf9c0be0026, 0x598927140c70026, 0x5a2cd7ec0c00026, 0x5a7018a40c90026, 0x5aa715340b80025]
private def xe : Array ℕ := #[0x5acb75640d80026, 0x5b37511c0d90026, 0x5b967c640c30026, 0x5c227d7c0bb0025, 0x5c3dfbc40cd0026, 0x5c7ae4440dc0026, 0x5d529bb40de0026, 0x5d78ad040c70026, 0x5d9de5c40be0025, 0x5e69c5540c90026, 0x5e7f57ac0d20026, 0x5e962edc0e10026, 0x5e9ad5f40c00025, 0x5ef2d0740d30026, 0x60163e3c0c30025, 0x60459dbc0e50026, 0x604bf5f40cd0026, 0x611d552c0e70026, 0x61342c5c0d80026, 0x618930e40e80026, 0x61a7a5240d90026, 0x62101e9c0c70025, 0x6260e8540ea0026, 0x62a6b2bc0d20026, 0x63020f7c0dc0026, 0x630d0ecc0c90025, 0x631f3ee40d30026, 0x63e9010c0de0026, 0x64e80ea40f00026, 0x6506ef2c0cd0025, 0x65436b640e10026, 0x6579fbac0d80026]
private def wI : Array ℕ := #[0x65f287d40d90026, 0x67114e840e50026, 0x675c2c4c0dc0026, 0x677f47a40d20025, 0x67f840140e70026, 0x67fdbfbc0d30025, 0x684d449c0de0026, 0x686bb8dc0e80026, 0x69b6e9140e10026, 0x6a7618340d80025, 0x6af4904c0d90025, 0x6b9919b40e50026, 0x6c6ff8940dc0025, 0x6c8a32040e70026, 0x6d6ce8c40de0025]
private def dk (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then x4 else x5) else (if j < 3 then x6 else (if j < 4 then x7 else x8))) else (if j < 8 then (if j < 6 then x9 else (if j < 7 then xb else xc)) else (if j < 9 then xd else (if j < 10 then xe else wI)))))[i%32]?.getD 0
private def eF (b : ℕ) : ℕ := (if b < 206170965 then (if b < 99740025 then (if b < 52338825 then (if b < 37993725 then (if b < 30613275 then (if b < 27851175 then (if b < 26588331 then (if b < 26054325 then 0 else 1) else (if b < 27390825 then 2 else (if b < 27432405 then 3 else 4))) else (if b < 28638225 then (if b < 28422009 then 5 else 6) else (if b < 29324295 then 7 else (if b < 30045015 then 8 else 9)))) else (if b < 34999965 then (if b < 32692275 then (if b < 32117085 then 10 else 11) else (if b < 33241725 then 12 else (if b < 33923043 then 13 else 14))) else (if b < 36538425 then (if b < 36226575 then 15 else 16) else (if b < 36835425 then 17 else (if b < 37590399 then 18 else 19))))) else (if b < 42477435 then (if b < 40488525 then (if b < 38632275 then (if b < 38333295 then 20 else 21) else (if b < 38783745 then 22 else (if b < 39424077 then 23 else 24))) else (if b < 41528025 then (if b < 40675635 then 25 else 26) else (if b < 42225975 then 27 else (if b < 42463575 then 28 else 29)))) else (if b < 46829475 then (if b < 44459415 then (if b < 43091433 then 30 else 31) else (if b < 44549505 then 32 else (if b < 46413675 then 33 else 34))) else (if b < 48693645 then (if b < 47616525 then 35 else (if b < 48592467 then 36 else 37)) else (if b < 50135085 then 38 else (if b < 52130925 then 39 else 40)))))) else (if b < 73558485 then (if b < 63198135 then (if b < 58263975 then (if b < 54909855 then (if b < 53898075 then 41 else 42) else (if b < 55810755 then 43 else (if b < 57702645 then 44 else 45))) else (if b < 60239025 then (if b < 59199525 then 46 else 47) else (if b < 61126065 then 48 else (if b < 62733825 then 49 else 50)))) else (if b < 69053985 then (if b < 64500975 then (if b < 63378315 then 51 else 52) else (if b < 66164175 then 53 else (if b < 67162095 then 54 else 55))) else (if b < 70114275 then (if b < 69414345 then 56 else (if b < 69802425 then 57 else 58)) else (if b < 72089325 then 59 else (if b < 73336725 then 60 else 61))))) else (if b < 85990905 then (if b < 78638175 then (if b < 75630555 then (if b < 74729655 then 62 else 63) else (if b < 78014475 then 64 else (if b < 78513435 then 65 else 66))) else (if b < 81964575 then (if b < 81846765 then 67 else 68) else (if b < 84189105 then 69 else (if b < 85706775 then 70 else 71)))) else (if b < 92207115 then (if b < 89241075 then (if b < 87889725 then 72 else 73) else (if b < 91008225 then 74 else (if b < 91756665 then 75 else 76))) else (if b < 95789925 then (if b < 94542525 then 77 else (if b < 95540445 then 78 else 79)) else (if b < 96309675 then 80 else (if b < 97432335 then 81 else 82))))))) else (if b < 154189035 then (if b < 125415675 then (if b < 107640225 then (if b < 103108005 then (if b < 100495395 then (if b < 99843975 then 83 else 84) else (if b < 101216115 then 85 else (if b < 101715075 then 86 else 87))) else (if b < 105665175 then (if b < 104639535 then 88 else 89) else (if b < 106711605 then 90 else (if b < 106891785 then 91 else 92)))) else (if b < 115748325 then (if b < 111590325 then (if b < 110855745 then 93 else 94) else (if b < 112214025 then 95 else (if b < 112927815 then 96 else 97))) else (if b < 121049775 then (if b < 117071955 then 98 else (if b < 120135015 then 99 else 100)) else (if b < 122816925 then 101 else (if b < 123918795 then 102 else 103))))) else (if b < 138721275 then (if b < 131652675 then (if b < 129594465 then (if b < 129365775 then 104 else 105) else (if b < 131486355 then 106 else (if b < 131576445 then 107 else 108))) else (if b < 135290925 then (if b < 133419825 then 109 else 110) else (if b < 135720585 then 111 else (if b < 137265975 then 112 else 113)))) else (if b < 144022725 then (if b < 141936795 then (if b < 140945805 then 114 else 115) else (if b < 142837695 then 116 else (if b < 144008865 then 117 else 118))) else (if b < 148513365 then (if b < 147141225 then 119 else (if b < 147557025 then 120 else 121)) else (if b < 149116275 then 122 else (if b < 152858475 then 123 else 124)))))) else (if b < 178742025 then (if b < 164916675 then (if b < 158159925 then (if b < 155041425 then (if b < 154369215 then 125 else 126) else (if b < 156441285 then 127 else (if b < 157972815 then 128 else 129))) else (if b < 160966575 then (if b < 159927075 then 130 else 131) else (if b < 162657495 then 132 else (if b < 163648485 then 133 else 134)))) else (if b < 170841825 then (if b < 168873705 then (if b < 168762825 then 135 else 136) else (if b < 169324155 then 137 else (if b < 170529975 then 138 else 139))) else (if b < 174064275 then (if b < 171216045 then 140 else (if b < 173017845 then 141 else 142)) else (if b < 175831425 then 143 else (if b < 176766975 then 144 else 145))))) else (if b < 190592325 then (if b < 186351165 then (if b < 180675495 then (if b < 179234055 then 146 else 147) else (if b < 182567385 then 148 else (if b < 185450265 then 149 else 150))) else (if b < 187522335 then (if b < 186434325 then 151 else 152) else (if b < 188243055 then 153 else (if b < 188617275 then 154 else 155)))) else (if b < 199594395 then (if b < 196517475 then (if b < 194542425 then 156 else 157) else (if b < 197037225 then 158 else (if b < 197882685 then 159 else 160))) else (if b < 202338675 then (if b < 199954755 then 161 else (if b < 200571525 then 162 else 163)) else (if b < 204098895 then 164 else (if b < 205872975 then 165 else 166)))))))) else (if b < 328242915 then (if b < 265644225 then (if b < 237252015 then (if b < 221777325 then (if b < 214729515 then (if b < 210945735 then (if b < 208367775 then 167 else 168) else (if b < 211174425 then 169 else (if b < 212941575 then 170 else 171))) else (if b < 218603385 then (if b < 216621405 then 172 else 173) else (if b < 220218075 then 174 else (if b < 220405185 then 175 else 176)))) else (if b < 227972745 then (if b < 226080855 then (if b < 224168175 then 177 else 178) else (if b < 226143225 then 179 else (if b < 227078775 then 180 else 181))) else (if b < 232380225 then (if b < 230093325 then 182 else (if b < 231035805 then 183 else 184)) else (if b < 235179945 then 185 else (if b < 236018475 then 186 else 187))))) else (if b < 248284575 then (if b < 241396155 then (if b < 237681675 then (if b < 237432195 then 188 else 189) else (if b < 237993525 then 190 else (if b < 239448825 then 191 else 192))) else (if b < 244750275 then (if b < 243107865 then 193 else 194) else (if b < 247612365 then 195 else (if b < 247868775 then 196 else 197)))) else (if b < 254459205 then (if b < 249684435 then (if b < 248783535 then 198 else 199) else (if b < 250051725 then 200 else (if b < 253793925 then 201 else 202))) else (if b < 259719075 then (if b < 256351095 then 203 else (if b < 258887475 then 204 else 205)) else (if b < 260044785 then 206 else (if b < 262026765 then 207 else 208)))))) else (if b < 293197905 then (if b < 277161885 then (if b < 271257525 then (if b < 266260995 then (if b < 265810545 then 209 else 210) else (if b < 267619275 then 211 else (if b < 267702435 then 212 else 213))) else (if b < 273544425 then (if b < 272477205 then 214 else 215) else (if b < 274791825 then 216 else (if b < 276558975 then 217 else 218)))) else (if b < 280765485 then (if b < 278693415 then (if b < 277494525 then 219 else 220) else (if b < 279469575 then 221 else (if b < 280093275 then 222 else 223))) else (if b < 290405115 then (if b < 286981695 then 224 else (if b < 289344825 then 225 else 226)) else (if b < 291125835 then 227 else (if b < 292463325 then 228 else 229))))) else (if b < 309095325 then (if b < 303170175 then (if b < 296080785 then (if b < 294188895 then 230 else 231) else (if b < 297764775 then 232 else (if b < 299864565 then 233 else 234))) else (if b < 306600525 then (if b < 303558255 then 235 else 236) else (if b < 307120275 then 237 else (if b < 308367675 then 238 else 239)))) else (if b < 318062745 then (if b < 313045425 then (if b < 311901975 then 240 else 241) else (if b < 313107795 then 242 else (if b < 317203425 then 243 else 244))) else (if b < 324272025 then (if b < 318783465 then 245 else (if b < 322206885 then 246 else 247)) else (if b < 324278955 then 248 else (if b < 326870775 then 249 else 250))))))) else (if b < 387889425 then (if b < 359504145 then (if b < 342927585 then (if b < 333918585 then (if b < 329573475 then (if b < 328423095 then 251 else 252) else (if b < 330134805 then 253 else (if b < 332795925 then 254 else 255))) else (if b < 338409225 then (if b < 334874925 then 256 else 257) else (if b < 339594255 then 258 else (if b < 342671175 then 259 else 260)))) else (if b < 349143795 then (if b < 344646225 then (if b < 343710675 then 261 else 262) else (if b < 347161815 then 263 else (if b < 348596325 then 264 else 265))) else (if b < 354313575 then (if b < 350779275 then 266 else (if b < 352837485 then 267 else 268)) else (if b < 354521475 then 269 else (if b < 358513155 then 270 else 271))))) else (if b < 371985075 then (if b < 365720355 then (if b < 361576215 then (if b < 361382175 then 272 else 273) else (if b < 362296935 then 274 else (if b < 362421675 then 275 else 276))) else (if b < 368346825 then (if b < 367972605 then 277 else 278) else (if b < 370217925 then 279 else (if b < 371936565 then 280 else 281)))) else (if b < 380224845 then (if b < 375540165 then (if b < 374271975 then 282 else 283) else (if b < 378222075 then 284 else (if b < 379323945 then 285 else 286))) else (if b < 384147225 then (if b < 380820825 then 287 else (if b < 382587975 then 288 else 289)) else (if b < 386441055 then 290 else (if b < 386891505 then 291 else 292)))))) else (if b < 415748025 then (if b < 403793775 then (if b < 396350955 then (if b < 392047425 then (if b < 391423725 then 293 else 294) else (if b < 392657265 then 295 else (if b < 395997525 then 296 else 297))) else (if b < 396801405 then (if b < 396725175 then 298 else 299) else (if b < 398242845 then 300 else (if b < 403017615 then 301 else 302)))) else (if b < 409594185 then (if b < 407328075 then (if b < 403897725 then 303 else 304) else (if b < 407702295 then 305 else (if b < 409095225 then 306 else 307))) else (if b < 413772975 then (if b < 411305895 then 308 else (if b < 412629525 then 309 else 310)) else (if b < 415269855 then 311 else (if b < 415450035 then 312 else 313))))) else (if b < 436080645 then (if b < 425623275 then (if b < 423232425 then (if b < 419053635 then 314 else 315) else (if b < 423738315 then 316 else (if b < 424729305 then 317 else 318))) else (if b < 432296865 then (if b < 427598325 then 319 else 320) else (if b < 433523475 then 321 else (if b < 434098665 then 322 else 323)))) else (if b < 446531085 then (if b < 437473575 then (if b < 436170735 then 324 else 325) else (if b < 437972535 then 326 else (if b < 443398725 then 327 else 328))) else (if b < 454819365 then (if b < 448603155 then 329 else (if b < 451298925 then 330 else 331)) else (if b < 455249025 then 332 else (if b < 458963505 then 333 else 334)))))))))
private def dh := a9 dk eF 335
private def H (i : ℕ) := bf .Q 6 T.empty (dk i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem x1 : A H 0 4 :=
  C H 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem x2 : A H 4 8 :=
  C H 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem x3 : A H 8 12 :=
  C H 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wd : A H 12 16 :=
  C H 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem we : A H 16 20 :=
  C H 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wg : A H 20 24 :=
  C H 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wh : A H 24 28 :=
  C H 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wj : A H 28 32 :=
  C H 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wk : A H 32 36 :=
  C H 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wm : A H 36 40 :=
  C H 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wq : A H 40 44 :=
  C H 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wt : A H 44 48 :=
  C H 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wu : A H 48 52 :=
  C H 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wv : A H 52 56 :=
  C H 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wx : A H 56 60 :=
  C H 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wy : A H 60 64 :=
  C H 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wz : A H 64 68 :=
  C H 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wA : A H 68 72 :=
  C H 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wB : A H 72 76 :=
  C H 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wC : A H 76 80 :=
  C H 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wD : A H 80 84 :=
  C H 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wE : A H 84 88 :=
  C H 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wF : A H 88 92 :=
  C H 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wG : A H 92 96 :=
  C H 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wH : A H 96 100 :=
  C H 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uL : A H 100 104 :=
  C H 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uM : A H 104 108 :=
  C H 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uN : A H 108 112 :=
  C H 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uO : A H 112 116 :=
  C H 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uP : A H 116 120 :=
  C H 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uQ : A H 120 124 :=
  C H 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uR : A H 124 128 :=
  C H 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uS : A H 128 132 :=
  C H 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uT : A H 132 136 :=
  C H 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uU : A H 136 140 :=
  C H 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uV : A H 140 144 :=
  C H 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uW : A H 144 148 :=
  C H 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uX : A H 148 152 :=
  C H 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uY : A H 152 156 :=
  C H 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uZ : A H 156 160 :=
  C H 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v3 : A H 160 164 :=
  C H 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v5 : A H 164 168 :=
  C H 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v7 : A H 168 172 :=
  C H 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v8 : A H 172 176 :=
  C H 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem v9 : A H 176 180 :=
  C H 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem va : A H 180 184 :=
  C H 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vb : A H 184 188 :=
  C H 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vc : A H 188 192 :=
  C H 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vd : A H 192 196 :=
  C H 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ve : A H 196 200 :=
  C H 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vf : A H 200 204 :=
  C H 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vg : A H 204 208 :=
  C H 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vh : A H 208 212 :=
  C H 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vi : A H 212 216 :=
  C H 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vj : A H 216 220 :=
  C H 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vk : A H 220 224 :=
  C H 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vl : A H 224 228 :=
  C H 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vm : A H 228 232 :=
  C H 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vn : A H 232 236 :=
  C H 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vo : A H 236 240 :=
  C H 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vq : A H 240 244 :=
  C H 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vr : A H 244 248 :=
  C H 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vs : A H 248 252 :=
  C H 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vt : A H 252 256 :=
  C H 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vu : A H 256 260 :=
  C H 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vv : A H 260 264 :=
  C H 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vw : A H 264 268 :=
  C H 4 264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vx : A H 268 272 :=
  C H 4 268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vy : A H 272 276 :=
  C H 4 272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vz : A H 276 280 :=
  C H 4 276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vA : A H 280 284 :=
  C H 4 280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vB : A H 284 288 :=
  C H 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vC : A H 288 292 :=
  C H 4 288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vD : A H 292 296 :=
  C H 4 292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vE : A H 296 300 :=
  C H 4 296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vF : A H 300 304 :=
  C H 4 300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vG : A H 304 308 :=
  C H 4 304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vH : A H 308 312 :=
  C H 4 308 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vI : A H 312 316 :=
  C H 4 312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vJ : A H 316 320 :=
  C H 4 316 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vK : A H 320 324 :=
  C H 4 320 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vL : A H 324 328 :=
  C H 4 324 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vM : A H 328 332 :=
  C H 4 328 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vN : A H 332 335 :=
  C H 3 332 (by decide +kernel)
private theorem wc : A H 0 335 := (A.join (A.join (A.join (A.join (A.join (A.join x1 x2) (A.join x3 (A.join wd we))) (A.join (A.join wg wh) (A.join wj (A.join wk wm)))) (A.join (A.join (A.join wq wt) (A.join wu (A.join wv wx))) (A.join (A.join wy (A.join wz wA)) (A.join wB (A.join wC wD))))) (A.join (A.join (A.join (A.join wE wF) (A.join wG (A.join wH uL))) (A.join (A.join uM uN) (A.join uO (A.join uP uQ)))) (A.join (A.join (A.join uR uS) (A.join uT (A.join uU uV))) (A.join (A.join uW (A.join uX uY)) (A.join uZ (A.join v3 v5)))))) (A.join (A.join (A.join (A.join (A.join v7 v8) (A.join v9 (A.join va vb))) (A.join (A.join vc vd) (A.join ve (A.join vf vg)))) (A.join (A.join (A.join vh vi) (A.join vj (A.join vk vl))) (A.join (A.join vm (A.join vn vo)) (A.join vq (A.join vr vs))))) (A.join (A.join (A.join (A.join vt vu) (A.join vv (A.join vw vx))) (A.join (A.join vy vz) (A.join vA (A.join vB vC)))) (A.join (A.join (A.join vD vE) (A.join vF (A.join vG vH))) (A.join (A.join vI (A.join vJ vK)) (A.join vL (A.join vM vN)))))))
private theorem ts : ∀ d t l b, dh d t l b = true → subtree .Q 6 T.empty d t l b=true :=
  bJ _ _ dk eF 335 wc
private def xk : Array ℕ := #[0x349eb400e8088, 0x34b24c00e8088, 0x34f86c00e8087, 0x350d2400e8087, 0x35120400e8088, 0x35361c00e8087, 0x35b2cc00e8068, 0x35eddc00e8047, 0x36230400e8088, 0x36c50400e8088, 0x36cda400e8087, 0x36d5e400e8089, 0x374c7c00e8087, 0x3773ac00e8067, 0x37a42400e8067, 0x37f59c00e8089, 0x38561400e8088, 0x38a5f400e8089, 0x38aa2c00e8088, 0x38bb0c00e8089, 0x39365400e8066, 0x39a22400e8087, 0x39bc6400e8047, 0x39d6a400e8088, 0x3a350c00e8088, 0x3aa2bc00e8067, 0x3ab90c00e8067, 0x3b33c400e8066, 0x3b883c00e8089, 0x3b9f0400e8088, 0x3bb5b400e8088, 0x3c461400e8047]
private def xl : Array ℕ := #[0x3c7f4400e8087, 0x3ca3ec00e8087, 0x3cbc3400e8068, 0x3cdbb400e8088, 0x3d368c00e8067, 0x3d979400e8068, 0x3dcdf400e8087, 0x3e259c00e8088, 0x3e2fec00e8067, 0x3e471400e8088, 0x3ea51c00e8067, 0x3f3c0c00e8046]
private def dq (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 1 then xk else xl))[i%32]?.getD 0
private def eG (b : ℕ) : ℕ := (if b < 945945 then (if b < 898425 then (if b < 871815 then (if b < 867867 then (if b < 863379 then 0 else 1) else (if b < 869193 then 2 else (if b < 869505 then 3 else 4))) else (if b < 886977 then (if b < 879795 then 5 else (if b < 883575 then 6 else 7)) else (if b < 897345 then 8 else (if b < 897897 then 9 else 10)))) else (if b < 923013 then (if b < 908523 then (if b < 906015 then 11 else 12) else (if b < 911625 then 13 else (if b < 916839 then 14 else 15))) else (if b < 929475 then (if b < 928125 then 16 else (if b < 928395 then 17 else 18)) else (if b < 937365 then 19 else (if b < 944265 then 20 else 21))))) else (if b < 993531 then (if b < 969969 then (if b < 953667 then (if b < 947625 then 22 else 23) else (if b < 960687 then 24 else (if b < 962115 then 25 else 26))) else (if b < 978285 then (if b < 975375 then 27 else (if b < 976833 then 28 else 29)) else (if b < 987525 then 30 else (if b < 991185 then 31 else 32)))) else (if b < 1012605 then (if b < 997101 then (if b < 995085 then 33 else 34) else (if b < 1002915 then 35 else (if b < 1009125 then 36 else 37))) else (if b < 1020357 then (if b < 1018215 then 38 else (if b < 1018875 then 39 else 40)) else (if b < 1026375 then 41 else (if b < 1036035 then 42 else 43))))))
private def et := a9 dq eG 44
private def a4 (i : ℕ) := bf .Q 6 dh (dq i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem xf : A a4 0 2 :=
  C a4 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem xg : A a4 2 4 :=
  C a4 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem xh : A a4 4 6 :=
  C a4 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem xi : A a4 6 8 :=
  C a4 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem xj : A a4 8 10 :=
  C a4 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wK : A a4 10 12 :=
  C a4 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wL : A a4 12 14 :=
  C a4 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wM : A a4 14 16 :=
  C a4 2 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wN : A a4 16 18 :=
  C a4 2 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wO : A a4 18 20 :=
  C a4 2 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wP : A a4 20 22 :=
  C a4 2 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wQ : A a4 22 24 :=
  C a4 2 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wR : A a4 24 26 :=
  C a4 2 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wS : A a4 26 28 :=
  C a4 2 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wT : A a4 28 30 :=
  C a4 2 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wU : A a4 30 32 :=
  C a4 2 30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wV : A a4 32 34 :=
  C a4 2 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wW : A a4 34 36 :=
  C a4 2 34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wX : A a4 36 38 :=
  C a4 2 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wY : A a4 38 40 :=
  C a4 2 38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem wZ : A a4 40 42 :=
  C a4 2 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem x0 : A a4 42 44 :=
  C a4 2 42 (by decide +kernel)
private theorem wJ : A a4 0 44 := (A.join (A.join (A.join (A.join xf xg) (A.join xh (A.join xi xj))) (A.join (A.join wK (A.join wL wM)) (A.join wN (A.join wO wP)))) (A.join (A.join (A.join wQ wR) (A.join wS (A.join wT wU))) (A.join (A.join wV (A.join wW wX)) (A.join wY (A.join wZ x0)))))
private theorem u6 : ∀ d t l b, et d t l b = true → subtree .Q 6 T.empty d t l b=true :=
  bJ _ _ dq eG 44 (fun k h₀ h₁ => T.expand _ _ _ dh ts _ _ _ _ (wJ k h₀ h₁))
private def root (d t b : ℕ) := et d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered : bw 862125 1037799 root N 12 384 1=true := by decide +kernel
def finish := iF 862125 1037799 root (fun d t b => u6 d t 29 b) covered
end D.aE
theorem fy : OMA.bV.H1 := by
  intro q m hm cases div lo hi good
  apply D.aE.finish m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
section
section
namespace D
end D
end
section
namespace D.a0
end D.a0
end
section
namespace D.V
open a0 (aj aq)
theorem cv2 (bound modulus a3 : ℕ) (N R : ℕ → Bool)
    (b2 : ℕ → List ℕ) (ab : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (c2 : ∀ d u : ℕ, 2≤d → 0<u → d ∈ b2 (d*u))
    (c1 : ∀ base p e : ℕ, a3≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ ab base e)
    (depth lo t n base : ℕ) (hb : 0<base) (dg : a3≤lo)
    (av : ∀ p : ℕ, p.Prime → p ∣ n → N p=true)
    (c : af lo t n) (hbound : base*n≤bound) (a2 : allowed (base*n))
    (checked : verify bound modulus N R b2 ab depth t lo base=true) :
    R (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [bh c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have c0 := av p hp pd
      have dn (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : N q=true :=
        av q hq (dvd_mul_of_dvd_right hd _)
      have b3 := count_pos tail
      have dm : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) b3
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg dm,List.all_eq_true] at checked
      have choice := checked (e+1) (c2 (e+1) t (by omega) b3)
      have br : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have da : p^(W t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.ax (by omega) (al t))
      have cap : p^(e+W t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ da)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+W t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := bh tail ht
        subst u
        simp only [Nat.mul_one] at a2 hbound ⊢
        simp only [aP,br,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have db := choice (p%modulus) (c1 base p e (dg.trans hlp) hp he a2)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have cp : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have dv : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := aq _ _ _ _ _ s j db cp (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,c0] using hh
      · simp only [aP,br,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [c0,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          dn tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using a2) hh
        simpa [Nat.mul_assoc] using next
end D.V
end
section
namespace D
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
end D
end
section
namespace D.aS
open V (W al)
end D.aS
end
section
namespace D.au
end D.au
end
section
namespace D.S
end D.S
namespace D.S.aX
end D.S.aX
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
end
section
namespace D.aI
end D.aI
end
section
namespace D.a5
open V
end D.a5
end
section
namespace D.Z
end D.Z
end
section
namespace D.a0
end D.a0
end
section
namespace D.aJ
end D.aJ
end
section
namespace D.aF
open a0
end D.aF
end
section
namespace D.V
end D.V
end
section
namespace D.T
open V
end D.T
end
section
namespace D.aA
open V
theorem lower2 {n t : ℕ} (hn : 0 < n) (count : n.divisors.card=t)
    (short : n.gcd mask < 175) :
    (n.gcd mask).divisors.card ∣ t ∧
    (n.gcd mask) * 103^(W (t/(n.gcd mask).divisors.card)) ≤ n := by
  let g := n.gcd mask
  let r := n / g
  have dg : g ∣ n := Nat.gcd_dvd_left _ _
  have mg : g ∣ mask := Nat.gcd_dvd_right _ _
  have decomp : g*r=n := Nat.mul_div_cancel' dg
  have gn : 0<g := Nat.pos_of_dvd_of_pos dg hn
  have rn : r≠0 := by intro h; simp [h] at decomp; omega
  have a2 (p : ℕ) (prime : p.Prime) (pr : p∣r) : 103≤p := by
    by_contra! h
    have dm : g*p ∣ mask := mul_dvd_mul (cH ⟨g,short⟩ mg) (covered ⟨p,h⟩ prime)
    have dn : g*p ∣ n := decomp ▸ mul_dvd_mul_left g pr
    have le := Nat.le_of_dvd gn (Nat.dvd_gcd dn dm)
    have gt := Nat.mul_lt_mul_of_pos_left prime.one_lt gn
    omega
  have co : g.Coprime r := by
    change g.gcd r = 1
    by_contra a3
    let p := (g.gcd r).minFac
    have hp := Nat.minFac_prime a3
    have pg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g r)
    have pr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g r)
    have hi := Nat.le_of_dvd gn pg
    exact (not_lt.mpr (a2 p hp pr)) (N ⟨p,lt_of_le_of_lt hi short⟩ hp (pg.trans mg))
  have num : g.divisors.card*r.divisors.card=t := by rw [←co.card_divisors_mul,decomp,count]
  have pos : 0<g.divisors.card := by exact Finset.card_pos.mpr ⟨1,by simp [gn.ne']⟩
  have eq : t/g.divisors.card=r.divisors.card := by rw [←num,Nat.mul_div_cancel_left _ pos]
  have chain := ar r 103 rn a2
  have lo := chain.ax (by decide) (al r.divisors.card)
  refine ⟨⟨_,num.symm⟩,?_⟩
  change g*103^(W (t/g.divisors.card))≤n
  rw [eq,←decomp]
  exact Nat.mul_le_mul_left g lo
end D.aA
namespace D.a7
open Z
end D.a7
end
section
namespace D.a7
open a0
end D.a7
end
namespace D.aD
open a7 OMA.S_oeis_a340230
def bt (L U : ℕ) (aQ : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(V.W t) ≤ B
    then aQ d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then bt L U aQ ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
theorem fP (L U : ℕ) (aQ : ℕ → ℕ → ℕ → Bool)
    (b3 : ∀ d t b, aQ d t b = true → subtree .Q 6 T.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (av : n.divisors.card=t)
    (a3 : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : bt L U aQ ps d t b=true) :
    (aA.impossible (b*n) || a5.Q (b*n-6) 6)=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := ar n 29 pn.ne' (by
      intro p hp hd
      simpa using (a3 p hp hd))
    rw [av] at c
    have pow_le := c.ax (by decide) (V.al t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have da : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have br : aQ d t b = true := by simpa [bt,l,u,da,small] using ok
    exact T.cB (Z.bound .Q) (Z.allowed .Q)
      (R .Q 6) d t 29 n b pb c (by simpa [Z.bound] using size)
      (by rfl) (b3 d t b br)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have b2 : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,av,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have a2 : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [bK pn hp dp.1, Nat.mul_assoc]
    have c2 : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (bR (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have c1 : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt c1
      simp [List.mem_range]; omega
    simp only [bt,if_neg c2,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 b2 pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v c0 hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases a3 v c0 hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (a2 ▸ lower) (a2 ▸ upper) (a2 ▸ three) next
    simpa only [eq] using a
private theorem dJ (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key N q) (hi : key N q < U)
    (aQ : ℕ → ℕ → ℕ → Bool) (a2 : ∀ d t b, aQ d t b=true →
       subtree .Q 6 T.empty d t 29 b = true)
    (checked : bt L U aQ N 12 384 1=true) :
    (aA.impossible (q) || a5.Q (q-6) 6)=true := by
  have pp : ∀ p∈N, Nat.Prime p := by decide
  have a3 : ∀ p, p.Prime → p∣q → p∈N ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈N := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key N q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using fP L U aQ a2 N 12 384 1 q (by decide) pp pos (by decide)
    ht a3 (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem fK (L U : ℕ) (aQ : ℕ → ℕ → ℕ → Bool)
    (a2 : ∀ d t b, aQ d t b=true → subtree .Q 6 T.empty d t 29 b=true)
    (checked : bt L U aQ N 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key N (m+6) ∧ key N (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key N (m+5) ∧ key N (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := dJ (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ a2 checked
    have ok := aA.bT (m+6) (by omega) (by omega) (by omega) h3
      (by rw [show m+6-2=m+4 by omega]; exact h 4 (by decide))
      (by rw [show m+6-1=m+5 by omega]; exact h 5 (by decide))
    rw [ok, Bool.false_or] at r
    simp [a5.cJ pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := dJ (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ a2 checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    have ok := aA.bT (m+5) (by omega) (by omega) (by omega) h3
      (by rw [show m+5-2=m+3 by omega]; exact h 3 (by decide))
      (by rw [show m+5-1=m+4 by omega]; exact h 4 (by decide))
    rw [ok, Bool.false_or] at r
    rw [a5.cI h'] at r
    exact Bool.noConfusion r
end D.aD
namespace D.aE
open a7 a0 aD
private def tB : Array ℕ := #[0x7384c7400f0026, 0x7b7c47c0100026, 0x7bcff3c00f0025, 0x7c9436400f0026, 0x811bedc00f0026, 0x8459e140100025, 0x852bacc0100026, 0x8a035f40100026, 0x9362c940130026, 0x9df7a9c0130025, 0x9ef21040130026, 0xa351ca40150026, 0xa4b9b3c0130026, 0xab494ac0160026, 0xaf0b84c0150025, 0xb020fd40150026, 0xb68896c0150026, 0xb7957240160025, 0xb8b873c0160026, 0xbb384bc0180026, 0xbf700840160026, 0xc8a94d40180025, 0xc9e760c0180026, 0xd13eeb40180026, 0xd31ecd401b0026, 0xe24715c01b0025, 0xe3adc4401b0026, 0xeb054ec01e0026, 0xebf53fc01b0026, 0xf2fccf401f0026, 0xfbe4de401e0025, 0xfd7427c01e0026]
private def tD : Array ℕ := #[0x1046ecbc01f0025, 0x1060b9e401f0026, 0x106ab94401e0026, 0x10ae350c0220026, 0x10f9305c01f0026, 0x11ad251c0240026, 0x11e0c9440220025, 0x11fd201c0220026, 0x122c9d240250026, 0x12a495a40220026, 0x12f206f40240025, 0x13100eec0240026, 0x137aa5cc0250025, 0x139986540250026, 0x13ab053c0280026, 0x13c183d40240026, 0x144ffaec0250026, 0x14a9f54c02a0026, 0x151482540280025, 0x1535ec8c0280026, 0x15fb60340280026, 0x1625c00402a0025, 0x16285d6402d0026, 0x1648db5c02a0026, 0x17184e6402a0026, 0x17bf9c8c02d0025, 0x17e5419402d0026, 0x18263d840310026, 0x18c3b3ac02d0026, 0x19252d940330026, 0x19a4a59c0340026, 0x19e217ec0310025]
private def tF : Array ℕ := #[0x1a0b1f340310026, 0x1aa395ac0360026, 0x1af3559c0330025, 0x1afd900c0310026, 0x1b1e0e040330026, 0x1b230db40370026, 0x1b7bf4740340025, 0x1ba7856c0340026, 0x1c1a7e3c0330026, 0x1c21fdc40390026, 0x1c8d32240360025, 0x1ca8f5540340026, 0x1cba743c0360026, 0x1d15d0fc0370025, 0x1d43eba40370026, 0x1dc5e3840360026, 0x1e270eac0390025, 0x1e545a9c0370026, 0x1e56da740390026, 0x1f7148cc0390026, 0x1f9e45fc0400026, 0x209d360c0420026, 0x21e366940400025, 0x22191e4c0400026, 0x221b9e240450026, 0x229b162c0460026, 0x22f4a4440420025, 0x232c0d1c0420026, 0x23568a740400026, 0x247378a40420026, 0x248e80cc0450025, 0x24c873540450026]
private def tH : Array ℕ := #[0x25171fa40460025, 0x25186e5404b0026, 0x2551eabc0460026, 0x2597e65c04c0026, 0x261eddec0450026, 0x26ad55040460026, 0x27164e7404f0026, 0x27c239dc04b0025, 0x28013fc404b0026, 0x284ad8b404c0025, 0x288ab72c04c0026, 0x2894b68c0520026, 0x2975a87c04b0026, 0x2993a69c0540026, 0x29e4b53c04f0025, 0x2a041f9404c0026, 0x2a271d6404f0026, 0x2b120eb40570026, 0x2b7e91c40520025, 0x2baf84dc04f0026, 0x2bc3839c0520026, 0x2c8fcf740540025, 0x2c9076cc05a0026, 0x2cd6726c0540026, 0x2d0feed405b0026, 0x2d5aea240520026, 0x2e29abfc0570025, 0x2e72d8a40570026, 0x2e77d8540540026, 0x2f8d46fc0600026, 0x2fc3888405a0025, 0x300cbf040610026]
private def tJ : Array ℕ := #[0x300f3edc05a0026, 0x30233d9c0570026, 0x304c275c05b0025, 0x3098b64405b0026, 0x310baf140630026, 0x318b271c0640026, 0x31cea2e405a0026, 0x325d19fc05b0026, 0x32f741940600025, 0x33480b4c0600026, 0x337fe06c0610025, 0x33d182b40610026, 0x3487f74c06a0026, 0x34911e1c0630025, 0x34e471840630026, 0x3519bcf40640025, 0x35256d740600026, 0x356de8ec0640026, 0x35b3e48c0610026, 0x36d0d2bc0630026, 0x375f49d40640026, 0x3784c77c0700026, 0x384d760406a0025, 0x3883b78c0720026, 0x38a6b55c06a0026, 0x39032f940730026, 0x3a021fa40750026, 0x3ab6146406a0026, 0x3b8087bc0780026, 0x3b812f140700025, 0x3bdf81cc0700026, 0x3bffffc40790026]
private def tL : Array ℕ := #[0x3c926cc40720025, 0x3cf2709c0720026, 0x3d1b0b9c0730025, 0x3d7be8040730026, 0x3e0cdef40700026, 0x3e2c494c0750025, 0x3e7d57ec07e0026, 0x3e8ed6d40750026, 0x3f29cd240720026, 0x3fb8443c0730026, 0x3fc625d40780025, 0x3ffbc0040810026, 0x402b3d0c0780026, 0x404ec4ac0790025, 0x40b4b4740790026, 0x40d5326c0750026, 0x417a281c0840026, 0x428097b40780026, 0x42f890340870026, 0x42f9dee407e0025, 0x430f0ecc0790026, 0x4364097c07e0026, 0x4378083c0880026, 0x4493bb6c0810025, 0x44f6705408b0026, 0x45006fb40810026, 0x45d7624407e0026, 0x45f5606408d0026, 0x462d97f40840025, 0x4674d86c08e0026, 0x469cd5ec0840026, 0x4782c78c0810026]
private def tN : Array ℕ := #[0x47c7747c0870025, 0x48393c240870026, 0x485013540880025, 0x48c2b38c0880026, 0x48f230940930026, 0x492e2cd40840026, 0x49e9efdc08b0025, 0x4a5f19c408b0026, 0x4ad9921c0870026, 0x4afb2d8c08d0025, 0x4b6809340880026, 0x4b72089408d0026, 0x4b83cc6408e0025, 0x4bfb7ffc08e0026, 0x4c6e78cc09a0026, 0x4d136e7c08b0026, 0x4d6d68dc09c0026, 0x4dece0e409d0026, 0x4e2ee69c0930025, 0x4e305cac08d0026, 0x4eaad5040930026, 0x4ebed3c408e0026, 0x4eebd0f409f0026, 0x5187273c0930026, 0x51eb3e8409a0025, 0x5268192c0a60026, 0x526d18dc09a0026, 0x52fc7c3409c0025, 0x538007ac09c0026, 0x53851b0c09d0025, 0x53e681440a90026, 0x54097f1409d0026]
private def tP : Array ℕ := #[0x549658bc09f0025, 0x551c6de409f0026, 0x556c68e409a0026, 0x5663d96c0ae0026, 0x5689571409c0026, 0x56e351740af0026, 0x5717ce2c09d0026, 0x57e241840b10026, 0x5834bc5c09f0026, 0x5852b0a40a60025, 0x58deb1bc0a60026, 0x5960a99c0b40026, 0x59ec8d2c0a90025, 0x5a7b17f40a90026, 0x5b5e89bc0b80026, 0x5c19fe040a60026, 0x5c97a7640ae0025, 0x5cdcf1d40bb0026, 0x5d20463c0af0025, 0x5d2a6cfc0ae0026, 0x5db3e4640af0026, 0x5dc5634c0a90026, 0x5e3183ec0b10025, 0x5e5b59ec0be0026, 0x5ec6d3340b10026, 0x5f5a49fc0c00026, 0x5fcb60740b40025, 0x6063396c0b40026, 0x608db6c40ae0026, 0x60d8b2140c30026, 0x611c2ddc0af0026, 0x61eddbd40b80025]
private def tR : Array ℕ := #[0x62391c0c0b10026, 0x6289170c0b80026, 0x62d692340c70026, 0x6387b85c0bb0025, 0x63d582440c90026, 0x63e481540b40026, 0x64257d440bb0026, 0x652194e40be0025, 0x65c1e37c0be0026, 0x65d362640cd0026, 0x661e5db40b80026, 0x6632d2940c00025, 0x66d4d24c0c00026, 0x67c9c2fc0bb0026, 0x67ccaf1c0c30025, 0x6850ba8c0d20026, 0x687138840c30026, 0x68d032940d30026, 0x697528440be0026, 0x69ef2a7c0c70025, 0x6a9216740c00026, 0x6a9716240c70026, 0x6b00682c0c90025, 0x6b4d8abc0d80026, 0x6baa04f40c90026, 0x6bcd02c40d90026, 0x6c3d7bbc0c30026, 0x6d22e38c0cd0025, 0x6d4b6adc0dc0026, 0x6dcfe2940cd0026, 0x6e4a5aec0de0026, 0x6e77581c0c70026]
private def tT : Array ℕ := #[0x6f94464c0c90026, 0x6fcdfdc40d20025, 0x70569c9c0d30025, 0x707f379c0d20026, 0x7108af040d30026, 0x71ce22ac0cd0026, 0x7301b6d40d80025, 0x73b8040c0d80026, 0x749676240d20026, 0x7524ed3c0d30026]
private def de (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then tB else tD) else (if j < 3 then tF else (if j < 4 then tH else tJ))) else (if j < 7 then (if j < 6 then tL else tN) else (if j < 8 then tP else (if j < 9 then tR else tT)))))[i%32]?.getD 0
private def el (b : ℕ) : ℕ := (if b < 232862175 then (if b < 119753865 then (if b < 74139975 then (if b < 48423375 then (if b < 41410215 then (if b < 33845175 then (if b < 32456655 then (if b < 32370975 then 0 else 1) else (if b < 32657625 then 2 else 3)) else (if b < 34909875 then (if b < 34695045 then 4 else 5) else (if b < 36179325 then 6 else (if b < 38636325 then 7 else 8)))) else (if b < 44901675 then (if b < 42813225 then (if b < 41666625 then 9 else 10) else (if b < 43181775 then 11 else 12)) else (if b < 46171125 then (if b < 45886995 then 13 else 14) else (if b < 47850075 then 15 else (if b < 48125385 then 16 else 17))))) else (if b < 61609275 then (if b < 52927875 then (if b < 50184225 then (if b < 49078575 then 18 else 19) else (if b < 52602165 then 20 else 21)) else (if b < 55343925 then (if b < 54852525 then 22 else 23) else (if b < 59317335 then 24 else (if b < 59684625 then 25 else 26)))) else (if b < 68270895 then (if b < 63697725 then (if b < 61854975 then 27 else 28) else (if b < 66032505 then 29 else (if b < 66441375 then 30 else 31))) else (if b < 68857425 then (if b < 68693625 then 32 else 33) else (if b < 69963075 then 34 else (if b < 71191575 then 35 else 36)))))) else (if b < 93468375 then (if b < 82493775 then (if b < 78194025 then (if b < 75450375 then (if b < 74986065 then 37 else 38) else (if b < 76228425 then 39 else 40)) else (if b < 79954875 then (if b < 79462845 then 41 else 42) else (if b < 81701235 then 43 else (if b < 82207125 then 44 else 45)))) else (if b < 88416405 then (if b < 85196475 then (if b < 82862325 then 46 else 47) else (if b < 86670675 then 48 else 49)) else (if b < 92198925 then (if b < 88963875 then 50 else 51) else (if b < 92893185 then 52 else (if b < 92936025 then 53 else 54))))) else (if b < 109234125 then (if b < 101289825 then (if b < 99608355 then (if b < 96867225 then 55 else 56) else (if b < 100225125 then 57 else 58)) else (if b < 105466725 then (if b < 103869675 then 59 else 60) else (if b < 107555175 then 61 else (if b < 108561915 then 62 else 63)))) else (if b < 113820525 then (if b < 113038695 then (if b < 111732075 then 64 else 65) else (if b < 113206275 then 66 else (if b < 113738625 then 67 else 68))) else (if b < 115990875 then (if b < 115277085 then 69 else 70) else (if b < 117874575 then 71 else (if b < 117997425 then 72 else 73))))))) else (if b < 176228325 then (if b < 148218525 then (if b < 131879475 then (if b < 122747625 then (if b < 120495375 then (if b < 120208725 then 74 else 75) else (if b < 121992255 then 76 else 77)) else (if b < 126469035 then (if b < 124877025 then 78 else 79) else (if b < 127211175 then 80 else (if b < 127252125 then 81 else 82)))) else (if b < 143017875 then (if b < 136793475 then (if b < 132616575 then 83 else 84) else (if b < 142137765 then 85 else 86)) else (if b < 145147275 then (if b < 143058825 then 87 else 88) else (if b < 146614545 then 89 else (if b < 147522375 then 90 else 91))))) else (if b < 162223425 then (if b < 155568105 then (if b < 153329715 then (if b < 152886825 then 92 else 93) else (if b < 154279125 then 94 else 95)) else (if b < 156531375 then (if b < 155589525 then 96 else 97) else (if b < 157677975 then 98 else (if b < 159889275 then 99 else 100)))) else (if b < 170044875 then (if b < 166760055 then (if b < 163943325 then 101 else 102) else (if b < 167792625 then 103 else (if b < 168998445 then 104 else 105))) else (if b < 173894175 then (if b < 170208675 then 106 else 107) else (if b < 174385575 then 108 else (if b < 175713615 then 109 else 110)))))) else (if b < 202574295 then (if b < 189004725 then (if b < 183230775 then (if b < 180650925 then (if b < 176801625 then 111 else 112) else (if b < 182428785 then 113 else 114)) else (if b < 186905565 then (if b < 183558375 then 115 else 116) else (if b < 186916275 then 117 else (if b < 188062875 then 118 else 119)))) else (if b < 199446975 then (if b < 193620735 then (if b < 190233225 then 120 else 121) else (if b < 194819625 then 122 else (if b < 194901525 then 123 else 124))) else (if b < 201535425 then (if b < 200335905 then 125 else 126) else (if b < 201576375 then 127 else (if b < 201903975 then 128 else 129))))) else (if b < 217342125 then (if b < 208906425 then (if b < 205712325 then (if b < 203828625 then 130 else 131) else (if b < 207800775 then 132 else 133)) else (if b < 213766245 then (if b < 211240575 then 134 else 135) else (if b < 215089875 then 136 else (if b < 216004635 then 137 else 138)))) else (if b < 222911325 then (if b < 220481415 then (if b < 220331475 then 139 else 140) else (if b < 221846625 then 141 else (if b < 222719805 then 142 else 143))) else (if b < 225245475 then (if b < 224098875 then 144 else 145) else (if b < 229913775 then 146 else (if b < 232247925 then 147 else 148)))))))) else (if b < 352477125 then (if b < 292935825 then (if b < 262387125 then (if b < 251125875 then (if b < 239127525 then (if b < 237039075 then (if b < 236150145 then 149 else 150) else (if b < 237612375 then 151 else 152)) else (if b < 246252825 then (if b < 243304425 then 153 else 154) else (if b < 249569775 then 155 else (if b < 249580485 then 156 else 157)))) else (if b < 256295655 then (if b < 254057265 then (if b < 251658225 then 158 else 159) else (if b < 255630375 then 160 else 161)) else (if b < 260257725 then (if b < 257882625 then 162 else 163) else (if b < 260772435 then 164 else (if b < 262100475 then 165 else 166))))) else (if b < 274631175 then (if b < 268365825 then (if b < 267260175 then (if b < 264926025 then 167 else 168) else (if b < 267487605 then 169 else 170)) else (if b < 269725995 then (if b < 269143875 then 171 else 172) else (if b < 271396125 then 173 else (if b < 271928475 then 174 else 175)))) else (if b < 282657375 then (if b < 280896525 then (if b < 278930925 then 176 else 177) else (if b < 280917945 then 178 else (if b < 281265075 then 179 else 180))) else (if b < 287633115 then (if b < 282984975 then 181 else 182) else (if b < 289250325 then 183 else (if b < 289414125 then 184 else 185)))))) else (if b < 316732185 then (if b < 305179875 then (if b < 296170875 then (if b < 294348285 then (if b < 293427225 then 186 else 187) else (if b < 295515675 then 188 else 189)) else (if b < 301063455 then (if b < 299938275 then 190 else 191) else (if b < 302927625 then 192 else (if b < 303301845 then 193 else 194)))) else (if b < 311936625 then (if b < 306940725 then (if b < 305957925 then 195 else 196) else (if b < 310017015 then 197 else 198)) else (if b < 314493795 then (if b < 313943175 then 199 else 200) else (if b < 316277325 then 201 else (if b < 316441125 then 202 else 203))))) else (if b < 330282225 then (if b < 324753975 then (if b < 320577075 then (if b < 318693375 then 204 else 205) else (if b < 323279775 then 206 else 207)) else (if b < 327924135 then (if b < 326842425 then 208 else 209) else (if b < 327948075 then 210 else (if b < 329954625 then 211 else 212)))) else (if b < 345720375 then (if b < 341952975 then (if b < 331019325 then 213 else 214) else (if b < 343592865 then 215 else (if b < 345638475 then 216 else 217))) else (if b < 350224875 then (if b < 348069645 then 218 else 219) else (if b < 350308035 then 220 else (if b < 351903825 then 221 else 222))))))) else (if b < 418734225 then (if b < 389495925 then (if b < 369962775 then (if b < 362346075 then (if b < 356981625 then (if b < 354784815 then 223 else 224) else (if b < 358292025 then 225 else 226)) else (if b < 364434525 then (if b < 362960325 then 227 else 228) else (if b < 365294475 then 229 else (if b < 368611425 then 230 else 231)))) else (if b < 377168715 then (if b < 372747375 then (if b < 370453545 then 232 else 233) else (if b < 374876775 then 234 else 235)) else (if b < 383230575 then (if b < 379504125 then 236 else 237) else (if b < 386301825 then 238 else (if b < 388360665 then 239 else 240))))) else (if b < 401791005 then (if b < 393304275 then (if b < 390765375 then (if b < 390599055 then 241 else 242) else (if b < 393017625 then 243 else 244)) else (if b < 395761275 then (if b < 395075835 then 245 else 246) else (if b < 397522125 then 247 else (if b < 399938175 then 248 else 249)))) else (if b < 410744565 then (if b < 404975025 then (if b < 404278875 then 250 else 251) else (if b < 406203525 then 252 else (if b < 407309175 then 253 else 254))) else (if b < 413287875 then (if b < 411977475 then 255 else 256) else (if b < 414557325 then 257 else (if b < 417459735 then 258 else 259)))))) else (if b < 450060975 then (if b < 435318975 then (if b < 426801375 then (if b < 420044625 then (if b < 418979925 then 260 else 261) else (if b < 424174905 then 262 else 263)) else (if b < 428316525 then (if b < 427088025 then 264 else 265) else (if b < 428651685 then 266 else (if b < 431305875 then 267 else 268)))) else (if b < 442321425 then (if b < 437530275 then (if b < 435366855 then 269 else 270) else (if b < 438062625 then 271 else (if b < 439618725 then 272 else 273))) else (if b < 446989725 then (if b < 444320415 then 274 else 275) else (if b < 447071625 then 276 else (if b < 448797195 then 277 else 278))))) else (if b < 467997075 then (if b < 457750755 then (if b < 452149425 then (if b < 451576125 then 279 else 280) else (if b < 453992175 then 281 else 282)) else (if b < 460585125 then (if b < 458414775 then 283 else 284) else (if b < 462591675 then 285 else (if b < 463328775 then 286 else 287)))) else (if b < 477333675 then (if b < 471181095 then (if b < 468942705 then 288 else 289) else (if b < 471846375 then 290 else (if b < 474098625 then 291 else 292))) else (if b < 485359875 then (if b < 482373045 then 293 else 294) else (if b < 489004425 then 295 else (if b < 491338575 then 296 else 297)))))))))
private def d3 := a9 de el 298
private def O (i : ℕ) := bf .Q 6 T.empty (de i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tu : A O 0 4 :=
  C O 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tw : A O 4 8 :=
  C O 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tz : A O 8 12 :=
  C O 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rd : A O 12 16 :=
  C O 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rg : A O 16 20 :=
  C O 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rj : A O 20 24 :=
  C O 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rl : A O 24 28 :=
  C O 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ro : A O 28 32 :=
  C O 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rr : A O 32 36 :=
  C O 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rx : A O 36 40 :=
  C O 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rz : A O 40 44 :=
  C O 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rB : A O 44 48 :=
  C O 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rD : A O 48 52 :=
  C O 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rG : A O 52 56 :=
  C O 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rI : A O 56 60 :=
  C O 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rK : A O 60 64 :=
  C O 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rM : A O 64 68 :=
  C O 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rO : A O 68 72 :=
  C O 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rQ : A O 72 76 :=
  C O 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rS : A O 76 80 :=
  C O 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rU : A O 80 84 :=
  C O 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rW : A O 84 88 :=
  C O 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rY : A O 88 92 :=
  C O 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s3 : A O 92 96 :=
  C O 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s5 : A O 96 100 :=
  C O 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mU : A O 100 104 :=
  C O 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mW : A O 104 108 :=
  C O 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mY : A O 108 112 :=
  C O 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n0 : A O 112 116 :=
  C O 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n2 : A O 116 120 :=
  C O 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n4 : A O 120 124 :=
  C O 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n6 : A O 124 128 :=
  C O 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n8 : A O 128 132 :=
  C O 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nb : A O 132 136 :=
  C O 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nd : A O 136 140 :=
  C O 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ng : A O 140 144 :=
  C O 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nj : A O 144 148 :=
  C O 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nm : A O 148 152 :=
  C O 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem np : A O 152 156 :=
  C O 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nr : A O 156 160 :=
  C O 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nv : A O 160 164 :=
  C O 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nx : A O 164 168 :=
  C O 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nA : A O 168 172 :=
  C O 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nD : A O 172 176 :=
  C O 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nF : A O 176 180 :=
  C O 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nH : A O 180 184 :=
  C O 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nJ : A O 184 188 :=
  C O 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nL : A O 188 192 :=
  C O 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nN : A O 192 196 :=
  C O 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nP : A O 196 200 :=
  C O 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nR : A O 200 204 :=
  C O 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nT : A O 204 208 :=
  C O 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nV : A O 208 212 :=
  C O 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nY : A O 212 216 :=
  C O 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o0 : A O 216 220 :=
  C O 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o2 : A O 220 224 :=
  C O 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o4 : A O 224 228 :=
  C O 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o6 : A O 228 232 :=
  C O 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o8 : A O 232 236 :=
  C O 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oa : A O 236 240 :=
  C O 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oc : A O 240 244 :=
  C O 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oe : A O 244 248 :=
  C O 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oh : A O 248 252 :=
  C O 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem om : A O 252 256 :=
  C O 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oq : A O 256 260 :=
  C O 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ot : A O 260 264 :=
  C O 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ov : A O 264 268 :=
  C O 4 264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ox : A O 268 272 :=
  C O 4 268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oz : A O 272 276 :=
  C O 4 272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oB : A O 276 280 :=
  C O 4 276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oD : A O 280 284 :=
  C O 4 280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oF : A O 284 288 :=
  C O 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oH : A O 288 292 :=
  C O 4 288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oK : A O 292 296 :=
  C O 4 292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oM : A O 296 298 :=
  C O 2 296 (by decide +kernel)
private theorem r9 : A O 0 298 := (A.join (A.join (A.join (A.join (A.join (A.join tu tw) (A.join tz rd)) (A.join (A.join rg rj) (A.join rl (A.join ro rr)))) (A.join (A.join (A.join rx rz) (A.join rB rD)) (A.join (A.join rG rI) (A.join rK (A.join rM rO))))) (A.join (A.join (A.join (A.join rQ rS) (A.join rU rW)) (A.join (A.join rY s3) (A.join s5 (A.join mU mW)))) (A.join (A.join (A.join mY n0) (A.join n2 (A.join n4 n6))) (A.join (A.join n8 nb) (A.join nd (A.join ng nj)))))) (A.join (A.join (A.join (A.join (A.join nm np) (A.join nr nv)) (A.join (A.join nx nA) (A.join nD (A.join nF nH)))) (A.join (A.join (A.join nJ nL) (A.join nN (A.join nP nR))) (A.join (A.join nT nV) (A.join nY (A.join o0 o2))))) (A.join (A.join (A.join (A.join o4 o6) (A.join o8 oa)) (A.join (A.join oc oe) (A.join oh (A.join om oq)))) (A.join (A.join (A.join ot ov) (A.join ox (A.join oz oB))) (A.join (A.join oD oF) (A.join oH (A.join oK oM)))))))
private theorem jO : ∀ d t l b, d3 d t l b = true → subtree .Q 6 T.empty d t l b=true :=
  bJ _ _ de el 298 r9
private def uj : Array ℕ := #[0x3f579c00e8088, 0x3f67a400e8089, 0x3fb2a400e8088, 0x3fbc0400e8047, 0x3fca5c00e8088, 0x40682400e8088, 0x4069ec00e8087, 0x4100dc00e8068, 0x415a6400e8087, 0x4188b400e8067, 0x41a1a400e8067, 0x41c1fc00e8088, 0x42224400e8089, 0x422acc00e8087, 0x42606c00e8088, 0x4288a400e8088, 0x42893400e8068, 0x42a77c00e8087, 0x42f0cc00e8087, 0x42f2ac00e8089, 0x43203c00e8088, 0x439d4c00e8087, 0x43c64400e8087, 0x4417a400e8088, 0x441ad400e8088, 0x444f6c00e8046, 0x44651400e8089, 0x446a2400e8088, 0x44bbb400e8047, 0x4541c400e8087, 0x45665400e8067, 0x45755400e8088]
private def um : Array ℕ := #[0x45f75c00e8087, 0x4603d400e8067, 0x46664400e8088, 0x46761c00e8088, 0x46a7e400e8069, 0x46cb5400e8088, 0x473b8c00e8047, 0x474b9400e8088, 0x47aa7400e8066, 0x47f2a400e8089, 0x48c2f400e8088]
private def di (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 1 then uj else um))[i%32]?.getD 0
private def eo (b : ℕ) : ℕ := (if b < 1107795 then (if b < 1075305 then (if b < 1055241 then (if b < 1043625 then (if b < 1038825 then 0 else 1) else (if b < 1044225 then 2 else (if b < 1045143 then 3 else 4))) else (if b < 1065015 then (if b < 1055355 then 5 else 6) else (if b < 1070745 then 7 else (if b < 1073709 then 8 else 9)))) else (if b < 1090089 then (if b < 1083537 then (if b < 1077375 then 10 else 11) else (if b < 1084083 then 12 else (if b < 1087515 then 13 else 14))) else (if b < 1096755 then (if b < 1090125 then 15 else (if b < 1092063 then 16 else 17)) else (if b < 1096875 then 18 else (if b < 1099791 then 19 else 20))))) else (if b < 1146327 then (if b < 1120581 then (if b < 1115625 then (if b < 1110417 then 21 else 22) else (if b < 1115829 then 23 else (if b < 1119195 then 24 else 25))) else (if b < 1134705 then (if b < 1120905 then 26 else (if b < 1126125 then 27 else 28)) else (if b < 1137045 then 29 else (if b < 1138005 then 30 else 31)))) else (if b < 1159893 then (if b < 1153425 then (if b < 1147125 then 32 else 33) else (if b < 1154439 then 34 else (if b < 1157625 then 35 else 36))) else (if b < 1174173 then (if b < 1167075 then 37 else (if b < 1168101 then 38 else 39)) else (if b < 1178793 then 40 else (if b < 1192125 then 41 else 42))))))
private def eb := a9 di eo 43
private def a1 (i : ℕ) := bf .Q 6 d3 (di i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem u7 : A a1 0 2 :=
  C a1 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem u9 : A a1 2 4 :=
  C a1 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uc : A a1 4 6 :=
  C a1 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uf : A a1 6 8 :=
  C a1 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem uh : A a1 8 10 :=
  C a1 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sN : A a1 10 12 :=
  C a1 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sP : A a1 12 14 :=
  C a1 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sR : A a1 14 16 :=
  C a1 2 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sT : A a1 16 18 :=
  C a1 2 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sV : A a1 18 20 :=
  C a1 2 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sX : A a1 20 22 :=
  C a1 2 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sZ : A a1 22 24 :=
  C a1 2 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem t6 : A a1 24 26 :=
  C a1 2 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem t8 : A a1 26 28 :=
  C a1 2 26 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ta : A a1 28 30 :=
  C a1 2 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tc : A a1 30 32 :=
  C a1 2 30 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem te : A a1 32 34 :=
  C a1 2 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tf : A a1 34 36 :=
  C a1 2 34 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tg : A a1 36 38 :=
  C a1 2 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ti : A a1 38 40 :=
  C a1 2 38 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tj : A a1 40 42 :=
  C a1 2 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tk : A a1 42 43 :=
  C a1 1 42 (by decide +kernel)
private theorem sK : A a1 0 43 := (A.join (A.join (A.join (A.join u7 u9) (A.join uc (A.join uf uh))) (A.join (A.join sN (A.join sP sR)) (A.join sT (A.join sV sX)))) (A.join (A.join (A.join sZ t6) (A.join t8 (A.join ta tc))) (A.join (A.join te (A.join tf tg)) (A.join ti (A.join tj tk)))))
private theorem mE : ∀ d t l b, eb d t l b = true → subtree .Q 6 T.empty d t l b=true :=
  bJ _ _ di eo 43 (fun k h₀ h₁ => T.expand _ _ _ d3 jO _ _ _ _ (sK k h₀ h₁))
private def aQ (d t b : ℕ) := eb d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered2 : bt 1037799 1195425 aQ N 12 384 1=true := by decide +kernel
def finish2 := fK 1037799 1195425 aQ (fun d t b => mE d t 29 b) covered2
end D.aE
theorem fB : OMA.bV.H2 := by
  intro q m hm cases div lo hi good
  apply D.aE.finish2 m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
section
section
namespace D
end D
end
section
namespace D.a0
end D.a0
end
section
namespace D.V
open a0 (aj aq)
theorem cv3 (bound modulus a3 : ℕ) (N R : ℕ → Bool)
    (b2 : ℕ → List ℕ) (ab : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (c2 : ∀ d u : ℕ, 2≤d → 0<u → d ∈ b2 (d*u))
    (c1 : ∀ base p e : ℕ, a3≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ ab base e)
    (depth lo t n base : ℕ) (hb : 0<base) (dg : a3≤lo)
    (av : ∀ p : ℕ, p.Prime → p ∣ n → N p=true)
    (c : af lo t n) (hbound : base*n≤bound) (a2 : allowed (base*n))
    (checked : verify bound modulus N R b2 ab depth t lo base=true) :
    R (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [bh c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have c0 := av p hp pd
      have dn (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : N q=true :=
        av q hq (dvd_mul_of_dvd_right hd _)
      have b3 := count_pos tail
      have dm : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) b3
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg dm,List.all_eq_true] at checked
      have choice := checked (e+1) (c2 (e+1) t (by omega) b3)
      have br : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have da : p^(W t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.ax (by omega) (al t))
      have cap : p^(e+W t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ da)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+W t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := bh tail ht
        subst u
        simp only [Nat.mul_one] at a2 hbound ⊢
        simp only [aP,br,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have db := choice (p%modulus) (c1 base p e (dg.trans hlp) hp he a2)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have cp : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have dv : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := aq _ _ _ _ _ s j db cp (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,c0] using hh
      · simp only [aP,br,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [c0,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          dn tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using a2) hh
        simpa [Nat.mul_assoc] using next
end D.V
end
section
namespace D
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
end D
end
section
namespace D.aS
open V (W al)
end D.aS
end
section
namespace D.au
end D.au
end
section
namespace D.S
end D.S
namespace D.S.aX
end D.S.aX
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
end
section
namespace D.aI
end D.aI
end
section
namespace D.a5
open V
end D.a5
end
section
namespace D.Z
end D.Z
end
section
namespace D.a0
end D.a0
end
section
namespace D.aJ
end D.aJ
end
section
namespace D.aF
open a0
end D.aF
end
section
namespace D.V
end D.V
end
section
namespace D.T
open V
end D.T
end
section
namespace D.aA
open V
theorem lower3 {n t : ℕ} (hn : 0 < n) (count : n.divisors.card=t)
    (short : n.gcd mask < 175) :
    (n.gcd mask).divisors.card ∣ t ∧
    (n.gcd mask) * 103^(W (t/(n.gcd mask).divisors.card)) ≤ n := by
  let g := n.gcd mask
  let r := n / g
  have dg : g ∣ n := Nat.gcd_dvd_left _ _
  have mg : g ∣ mask := Nat.gcd_dvd_right _ _
  have decomp : g*r=n := Nat.mul_div_cancel' dg
  have gn : 0<g := Nat.pos_of_dvd_of_pos dg hn
  have rn : r≠0 := by intro h; simp [h] at decomp; omega
  have a2 (p : ℕ) (prime : p.Prime) (pr : p∣r) : 103≤p := by
    by_contra! h
    have dm : g*p ∣ mask := mul_dvd_mul (cH ⟨g,short⟩ mg) (covered ⟨p,h⟩ prime)
    have dn : g*p ∣ n := decomp ▸ mul_dvd_mul_left g pr
    have le := Nat.le_of_dvd gn (Nat.dvd_gcd dn dm)
    have gt := Nat.mul_lt_mul_of_pos_left prime.one_lt gn
    omega
  have co : g.Coprime r := by
    change g.gcd r = 1
    by_contra a3
    let p := (g.gcd r).minFac
    have hp := Nat.minFac_prime a3
    have pg : p ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left g r)
    have pr : p ∣ r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right g r)
    have hi := Nat.le_of_dvd gn pg
    exact (not_lt.mpr (a2 p hp pr)) (N ⟨p,lt_of_le_of_lt hi short⟩ hp (pg.trans mg))
  have num : g.divisors.card*r.divisors.card=t := by rw [←co.card_divisors_mul,decomp,count]
  have pos : 0<g.divisors.card := by exact Finset.card_pos.mpr ⟨1,by simp [gn.ne']⟩
  have eq : t/g.divisors.card=r.divisors.card := by rw [←num,Nat.mul_div_cancel_left _ pos]
  have chain := ar r 103 rn a2
  have lo := chain.ax (by decide) (al r.divisors.card)
  refine ⟨⟨_,num.symm⟩,?_⟩
  change g*103^(W (t/g.divisors.card))≤n
  rw [eq,←decomp]
  exact Nat.mul_le_mul_left g lo
end D.aA
namespace D.a7
open Z
end D.a7
end
section
namespace D.a7
open a0
end D.a7
end
namespace D.aD
open a7 OMA.S_oeis_a340230
def bu (L U : ℕ) (aR : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(V.W t) ≤ B
    then aR d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then bu L U aR ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
theorem fQ (L U : ℕ) (aR : ℕ → ℕ → ℕ → Bool)
    (b3 : ∀ d t b, aR d t b = true → subtree .Q 6 T.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (av : n.divisors.card=t)
    (a3 : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : bu L U aR ps d t b=true) :
    (aA.impossible (b*n) || a5.Q (b*n-6) 6)=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := ar n 29 pn.ne' (by
      intro p hp hd
      simpa using (a3 p hp hd))
    rw [av] at c
    have pow_le := c.ax (by decide) (V.al t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have da : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have br : aR d t b = true := by simpa [bu,l,u,da,small] using ok
    exact T.cB (Z.bound .Q) (Z.allowed .Q)
      (R .Q 6) d t 29 n b pb c (by simpa [Z.bound] using size)
      (by rfl) (b3 d t b br)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have b2 : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,av,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have a2 : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [bK pn hp dp.1, Nat.mul_assoc]
    have c2 : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (bR (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have c1 : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt c1
      simp [List.mem_range]; omega
    simp only [bu,if_neg c2,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 b2 pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v c0 hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases a3 v c0 hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (a2 ▸ lower) (a2 ▸ upper) (a2 ▸ three) next
    simpa only [eq] using a
private theorem dK (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key N q) (hi : key N q < U)
    (aR : ℕ → ℕ → ℕ → Bool) (a2 : ∀ d t b, aR d t b=true →
       subtree .Q 6 T.empty d t 29 b = true)
    (checked : bu L U aR N 12 384 1=true) :
    (aA.impossible (q) || a5.Q (q-6) 6)=true := by
  have pp : ∀ p∈N, Nat.Prime p := by decide
  have a3 : ∀ p, p.Prime → p∣q → p∈N ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈N := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key N q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using fQ L U aR a2 N 12 384 1 q (by decide) pp pos (by decide)
    ht a3 (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem fL (L U : ℕ) (aR : ℕ → ℕ → ℕ → Bool)
    (a2 : ∀ d t b, aR d t b=true → subtree .Q 6 T.empty d t 29 b=true)
    (checked : bu L U aR N 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key N (m+6) ∧ key N (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key N (m+5) ∧ key N (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := dK (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ a2 checked
    have ok := aA.bT (m+6) (by omega) (by omega) (by omega) h3
      (by rw [show m+6-2=m+4 by omega]; exact h 4 (by decide))
      (by rw [show m+6-1=m+5 by omega]; exact h 5 (by decide))
    rw [ok, Bool.false_or] at r
    simp [a5.cJ pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := dK (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ a2 checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    have ok := aA.bT (m+5) (by omega) (by omega) (by omega) h3
      (by rw [show m+5-2=m+3 by omega]; exact h 3 (by decide))
      (by rw [show m+5-1=m+4 by omega]; exact h 4 (by decide))
    rw [ok, Bool.false_or] at r
    rw [a5.cI h'] at r
    exact Bool.noConfusion r
end D.aD
namespace D.aE
open a7 a0 aD
private def tC : Array ℕ := #[0x843ecf400f0026, 0x868b96c00f0026, 0x88d85e400f0026, 0x8d3081c00f0025, 0x8d5d9fc0100026, 0x8fd30240100026, 0x924864c0100026, 0x9252da400f0025, 0x96ed3b40100025, 0x9c6a38c0100025, 0xa8ba1140130026, 0xaba944c0130026, 0xae987840130026, 0xb42367c0130025, 0xbab05440130025, 0xbaf7b240150026, 0xbe381bc0150026, 0xc1788540150026, 0xc41682c0160026, 0xc77f8740160026, 0xc79cdac0150025, 0xcae88bc0160026, 0xcedf1140150025, 0xd1599440160025, 0xd65423c0180026, 0xd8f66fc0160025, 0xda0e5e40180026, 0xddc898c0180026, 0xe4d30740180025, 0xed252cc0180025, 0xf1b095401b0026, 0xf5e4a0c01b0026]
private def tE : Array ℕ := #[0xfa18ac401b0026, 0x1020933c01b0025, 0x10b6b48401b0025, 0x10d0d06c01e0026, 0x111bae3401e0026, 0x1162bd7401f0026, 0x11668bfc01e0026, 0x11b024ec01f0026, 0x11f3f60401e0025, 0x11fd8c6401f0026, 0x128fc19c01f0025, 0x129b163c01e0025, 0x1318848c0220026, 0x133c8c2401f0025, 0x136d89140220026, 0x13c28d9c0220026, 0x143c5e9c0240026, 0x146324640220025, 0x149676840240026, 0x14ce4ba40250026, 0x14f08e6c0240026, 0x1520eddc0220025, 0x152aed3c0250026, 0x15878ed40250026, 0x159abb940240025, 0x1636872c0250025, 0x1663d9ac0240025, 0x168412bc0280026, 0x16e851640280026, 0x17054f940250025, 0x174c900c0280026, 0x17a7eccc02a0026]
private def tG : Array ℕ := #[0x1809e9f40280025, 0x18113ed402a0026, 0x187a90dc02a0026, 0x18e9b14c0280025, 0x1941812402a0025, 0x195db3e402d0026, 0x19cea2fc02d0026, 0x1a2c9d1c02a0025, 0x1a3f921402d0026, 0x1b14e3ec02d0025, 0x1ba568040310026, 0x1c10fed402d0025, 0x1c207ddc0310026, 0x1c9b93b40310026, 0x1cc942140330026, 0x1d496b4c0330026, 0x1d5b2f1c0340026, 0x1d84124c0310025, 0x1dc994840330026, 0x1ddde2040340026, 0x1e6094ec0340026, 0x1e7f092c0360026, 0x1e96d6740310025, 0x1ebba97c0330025, 0x1f06cf740360026, 0x1f10f6340370026, 0x1f5775140340025, 0x1f8e95bc0360026, 0x1f9b462c0370026, 0x1fd9c2440330025, 0x202596240370026, 0x2034d0440390026]
private def tI : Array ℕ := #[0x207b382c0340025, 0x208f0c440360025, 0x20c4339c0390026, 0x212ad7dc0370025, 0x215396f40390026, 0x21be23fc0360025, 0x225f99e40370025, 0x22626f0c0390025, 0x23a285b40390025, 0x24324b7c0400026, 0x24d372a40400026, 0x2556258c0420026, 0x257499cc0400026, 0x25fc60140420026, 0x26a29a9c0420026, 0x26a500340400025, 0x270beca40450026, 0x279dd9ac0460026, 0x27b9c43c0450026, 0x27dc97640420025, 0x280cbf0c0400025, 0x284e3af40460026, 0x28679bd40450026, 0x28fe9c3c0460026, 0x294faadc0420025, 0x29affa2c0450025, 0x2a4bc5c40460025, 0x2a777ad404b0026, 0x2b0967dc04c0026, 0x2b340c940450025, 0x2b348c8c04b0026, 0x2bc9034404c0026]
private def tK : Array ℕ := #[0x2bd5827c0460025, 0x2bf19e4404b0026, 0x2c889eac04c0026, 0x2cbf2ef404f0026, 0x2d56bfbc04b0025, 0x2d86676c04f0026, 0x2df28b5404c0025, 0x2e4d9fe404f0026, 0x2e74f60c0520026, 0x2efcd00404b0025, 0x2f43cb940520026, 0x2f98d01c0540026, 0x2f9e45ec04c0025, 0x2fc5ee1c04f0025, 0x3012a11c0520026, 0x306cb9040540026, 0x3140a1ec0540026, 0x314e97340570026, 0x3182a7a404f0025, 0x319950e40520025, 0x322a1d2c0570026, 0x32d0e8140540025, 0x33045e4c05a0026, 0x3305a3240570026, 0x3367095c0520025, 0x33964b5405b0026, 0x33e7815405a0026, 0x347bf80c05b0026, 0x34a44adc0570025, 0x34a9f52c0540025, 0x34caa45c05a0026, 0x3561a4c405b0026]
private def tM : Array ℕ := #[0x366fec7c0600026, 0x3677ada405a0025, 0x368e56e40570025, 0x3701d9840610026, 0x3713793c05b0025, 0x376249a40600026, 0x37f6c05c0610026, 0x3825b3940630026, 0x3854a6cc0600026, 0x3872b89c05a0025, 0x38b7a09c0640026, 0x38eba7340610026, 0x39142e8405b0025, 0x391fadcc0630026, 0x39b424840640026, 0x3a19a8040630026, 0x3a1e73340600025, 0x3ab0a86c0640026, 0x3aba3ecc0610025, 0x3bf1d5fc0630025, 0x3c232ecc06a0026, 0x3c3b7c0c0600025, 0x3c8da1940640025, 0x3cdcf1f40610025, 0x3d2eecd406a0026, 0x3e1fddc40630025, 0x3e3aaadc06a0026, 0x3ec153ac0640025, 0x3f8ebcfc0700026, 0x4034672406a0025, 0x40a9b5240700026, 0x40b2970c0720026]
private def tO : Array ℕ := #[0x414484140730026, 0x41c4ad4c0700026, 0x41d2a2940720026, 0x4267194c0730026, 0x42685e240750026, 0x428a171c06a0025, 0x42f2ae1c0720026, 0x4389ae840730026, 0x439006bc0750026, 0x43db2cb40700025, 0x441e253c0780026, 0x44b012440790026, 0x44b7af540750026, 0x4512c3e40720025, 0x454d6ae40780026, 0x45ae8f7c0730025, 0x45e1e19c0790026, 0x4652da8c0700025, 0x467cb08c0780026, 0x46e626ac0750025, 0x4713b0f40790026, 0x4789b36c07e0026, 0x4795c65c0720025, 0x48373c440730025, 0x48b989740780025, 0x48c8333407e0026, 0x493f7a840810026, 0x4955550c0790025, 0x497a28140750025, 0x4a06b2fc07e0026, 0x4a85975c0810026, 0x4af5419c0840026]
private def tQ : Array ℕ := #[0x4b5e89cc0780025, 0x4bcbb4340810026, 0x4bffffb40790025, 0x4c42fb840840026, 0x4c604f0407e0025, 0x4cab08b40870026, 0x4d3cf5bc0880026, 0x4d90b56c0840026, 0x4e005fac0870026, 0x4e33b1cc0810025, 0x4e94d6640880026, 0x4ef2bcd408b0026, 0x4f274d3c07e0025, 0x4f55b6a40870026, 0x4fecb70c0880026, 0x500714940840025, 0x501696e408d0026, 0x50523a8c08b0026, 0x50a883ec08e0026, 0x510baef40810025, 0x517b27fc08d0026, 0x51b1b84408b0026, 0x51da775c0870025, 0x520f9eb408e0026, 0x527642f40880025, 0x52dfb91408d0026, 0x52f010ac0840025, 0x5376b97c08e0026, 0x538225140930026, 0x5449a5bc08b0025, 0x54d472640870025, 0x54f5f04c0930026]
private def tS : Array ℕ := #[0x5575e84c0880025, 0x55813cec08d0025, 0x561d088408e0025, 0x5669bb840930026, 0x575a4a0408b0025, 0x577fa04c09a0026, 0x589d35d408d0025, 0x58a37a5c09c0026, 0x59052f5409a0026, 0x5928027c0930025, 0x5935676409d0026, 0x593eabbc08e0025, 0x5a2e1cc409c0026, 0x5a59417409f0026, 0x5a8abe5c09a0026, 0x5ac2937c09d0026, 0x5bb8bf2c09c0026, 0x5beb80ec09f0026, 0x5c4fbf9409d0026, 0x5c65f9440930025, 0x5d6a93a409a0025, 0x5d7dc06409f0026, 0x5e56bcac0a60026, 0x5ea22ad409c0025, 0x5f3df66c09d0025, 0x5ffabff40a60026, 0x600c83c40a90026, 0x60758d9c09f0025, 0x60d0329c09a0025, 0x619ec33c0a60026, 0x61b8241c0a90026, 0x62131e6c09c0025]
private def tU : Array ℕ := #[0x62b4945409d0025, 0x62e624ec0ae0026, 0x6363c4740a90026, 0x637811f40af0026, 0x63f7802409f0025, 0x649bec040b10026, 0x649e75b40ae0026, 0x64b81ec40a60025, 0x6532ec6c0af0026, 0x6651b31c0b40026, 0x6656c67c0ae0026, 0x665bd9dc0b10026, 0x668b818c0a90025, 0x66edc6e40af0026, 0x68193e040b40026, 0x681bc7b40b10026, 0x6861b97c0a60025, 0x6899673c0b80026, 0x69967b840ae0025, 0x69e0c8ec0b40026, 0x6a32471c0af0025, 0x6a461b340a90025, 0x6a4f2e540bb0026, 0x6a6b18e40b80026, 0x6b69de4c0b10025, 0x6c04f56c0be0026, 0x6c287d0c0bb0026, 0x6c3cca8c0b80026, 0x6d28cf7c0c00026, 0x6d3d41140b40025, 0x6d6d68bc0ae0025, 0x6de5e1340be0026]
private def s9 : Array ℕ := #[0x6e01cbc40bb0026, 0x6e0edea40af0025, 0x6ede96940c30026, 0x6f0ecea40c00026, 0x6f51ca740b10025, 0x6fac6f740b80025, 0x6fc6ccfc0be0026, 0x70cc32cc0c30026, 0x70f4cdcc0c00026, 0x71264ab40c70026, 0x71362c2c0b40025, 0x717fd23c0bb0025, 0x724a24c40c90026, 0x72b9cf040c30026, 0x731e0dac0c70026, 0x735335040be0025, 0x73bc03cc0b80025, 0x7446fb1c0c90026, 0x748acc340c00025, 0x7491d8e40cd0026, 0x7515d0a40c70026, 0x75a065840bb0025, 0x7643d1740c90026, 0x765e2efc0c30025, 0x7698d5fc0cd0026, 0x7784c73c0be0025, 0x789fd3140cd0026, 0x78c7b30c0c00025, 0x78cd5d5c0c70025, 0x7aac14c40c30025]
private def df (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then tC else tE) else (if j < 3 then tG else (if j < 4 then tI else tK))) else (if j < 8 then (if j < 6 then tM else (if j < 7 then tO else tQ)) else (if j < 9 then tS else (if j < 10 then tU else s9)))))[i%32]?.getD 0
private def en (b : ℕ) : ℕ := (if b < 243689985 then (if b < 128903775 then (if b < 78038415 then (if b < 53191215 then (if b < 44230725 then (if b < 37702665 then (if b < 35873145 then (if b < 35270235 then 0 else 1) else (if b < 37011975 then 2 else (if b < 37058175 then 3 else 4))) else (if b < 38357865 then (if b < 38347155 then 5 else 6) else (if b < 39564525 then 7 else (if b < 41003235 then 8 else 9)))) else (if b < 49012425 then (if b < 45769185 then (if b < 44999955 then 10 else 11) else (if b < 47222175 then 12 else (if b < 48939345 then 13 else 14))) else (if b < 51403275 then (if b < 49864815 then 15 else (if b < 50717205 then 16 else 17)) else (if b < 52297245 then 18 else (if b < 52327275 then 19 else 20))))) else (if b < 65561265 then (if b < 57162105 then (if b < 54879825 then (if b < 54230085 then 21 else 22) else (if b < 56184975 then 23 else (if b < 56875455 then 24 else 25))) else (if b < 62166195 then (if b < 58139235 then 26 else (if b < 59984925 then 27 else 28)) else (if b < 63357525 then 29 else (if b < 64459395 then 30 else 31)))) else (if b < 72920925 then (if b < 70102305 then (if b < 67642575 then 32 else 33) else (if b < 70530075 then 34 else (if b < 71756685 then 35 else 36))) else (if b < 75300225 then (if b < 72983295 then 37 else (if b < 74189115 then 38 else 39)) else (if b < 75457305 then 40 else (if b < 77852775 then 41 else 42)))))) else (if b < 100945845 then (if b < 88783695 then (if b < 84875175 then (if b < 80683785 then (if b < 80093475 then 43 else 44) else (if b < 81486405 then 45 else (if b < 82879335 then 46 else 47))) else (if b < 87266025 then (if b < 85510425 then 48 else (if b < 86351265 then 49 else 50)) else (if b < 87827355 then 51 else (if b < 88619895 then 52 else 53)))) else (if b < 94438575 then (if b < 90615525 then (if b < 90301365 then 54 else 55) else (if b < 93168075 then 56 else (if b < 93910635 then 57 else 58))) else (if b < 97723395 then (if b < 96080985 then 59 else (if b < 96556005 then 60 else 61)) else (if b < 99220275 then 62 else (if b < 100825725 then 63 else 64))))) else (if b < 117972855 then (if b < 108243135 then (if b < 104492115 then (if b < 102671415 then 65 else 66) else (if b < 105930825 then 67 else (if b < 106392825 then 68 else 69))) else (if b < 113588475 then (if b < 109782855 then 70 else (if b < 110093445 then 71 else 72)) else (if b < 115956225 then 73 else (if b < 117718965 then 74 else 75)))) else (if b < 123798675 then (if b < 120737925 then (if b < 119989485 then 76 else 77) else (if b < 122837715 then 78 else (if b < 123128775 then 79 else 80))) else (if b < 127411515 then (if b < 124937505 then 81 else (if b < 125270145 then 82 else 83)) else (if b < 127910475 then 84 else (if b < 128300445 then 85 else 86))))))) else (if b < 187681725 then (if b < 159324165 then (if b < 137432295 then (if b < 132567435 then (if b < 130301325 then (if b < 130135005 then 87 else 88) else (if b < 131456325 then 89 else (if b < 132359535 then 90 else 91))) else (if b < 135083025 then (if b < 133591185 then 92 else (if b < 134833545 then 93 else 94)) else (if b < 136236555 then 95 else (if b < 136561425 then 96 else 97)))) else (if b < 144219075 then (if b < 139781565 then (if b < 139113975 then 98 else 99) else (if b < 141527295 then 100 else (if b < 144172665 then 101 else 102))) else (if b < 154459305 then (if b < 149463405 then 103 else (if b < 151818975 then 104 else 105)) else (if b < 156600675 then 106 else (if b < 157099635 then 107 else 108))))) else (if b < 173271735 then (if b < 166621455 then (if b < 162086925 then (if b < 162047655 then 109 else 110) else (if b < 163773225 then 111 else (if b < 166164075 then 112 else 113))) else (if b < 169053885 then (if b < 167192025 then 114 else (if b < 167980995 then 115 else 116)) else (if b < 169469685 then 117 else (if b < 171943695 then 118 else 119)))) else (if b < 181207845 then (if b < 177402225 then (if b < 174849675 then 120 else 121) else (if b < 178118325 then 122 else (if b < 180509175 then 123 else 124))) else (if b < 183853215 then (if b < 181216035 then 125 else (if b < 183648465 then 126 else 127)) else (if b < 184313745 then 128 else (if b < 186787755 then 129 else 130)))))) else (if b < 216371925 then (if b < 201631815 then (if b < 194854275 then (if b < 190945755 then (if b < 190164975 then 131 else 132) else (if b < 192717525 then 133 else (if b < 194209785 then 134 else 135))) else (if b < 199635975 then (if b < 197080065 then 136 else (if b < 198243045 then 137 else 138)) else (if b < 199725435 then 139 else (if b < 200375175 then 140 else 141)))) else (if b < 208032825 then (if b < 206579835 then (if b < 203107905 then 142 else 143) else (if b < 206808525 then 144 else (if b < 207661545 then 145 else 146))) else (if b < 213981075 then (if b < 210405195 then 147 else (if b < 213137925 then 148 else 149)) else (if b < 214001865 then 150 else (if b < 215597655 then 151 else 152))))) else (if b < 231005775 then (if b < 221423895 then (if b < 220134915 then (if b < 217702485 then 153 else 154) else (if b < 220795575 then 155 else (if b < 220888395 then 156 else 157))) else (if b < 228453225 then (if b < 223897905 then 158 else (if b < 228326175 then 159 else 160)) else (if b < 228824505 then 161 else (if b < 230717025 then 162 else 163)))) else (if b < 236760615 then (if b < 234729495 then (if b < 232297065 then 164 else 165) else (if b < 235498725 then 166 else (if b < 236267955 then 167 else 168))) else (if b < 239405985 then (if b < 237889575 then 169 else (if b < 238741965 then 170 else 171)) else (if b < 239594355 then 172 else (if b < 242026785 then 173 else 174)))))))) else (if b < 371674485 then (if b < 307224225 then (if b < 278534025 then (if b < 260568945 then (if b < 252234675 then (if b < 246163995 then (if b < 243768525 then 175 else 176) else (if b < 246321075 then 177 else (if b < 251426175 then 178 else 179))) else (if b < 253978725 then (if b < 252632835 then 180 else 181) else (if b < 255278205 then 182 else (if b < 256621365 then 183 else 184)))) else (if b < 271215945 then (if b < 263214315 then (if b < 261008055 then 185 else 186) else (if b < 266579775 then 187 else (if b < 269294025 then 188 else 189))) else (if b < 275852115 then (if b < 271361475 then 190 else (if b < 273752325 then 191 else 192)) else (if b < 276080805 then 193 else (if b < 278513235 then 194 else 195))))) else (if b < 292266975 then (if b < 284609325 then (if b < 280800135 then (if b < 279086535 then 196 else 197) else (if b < 283274145 then 198 else (if b < 283378095 then 199 else 200))) else (if b < 288222165 then (if b < 285706575 then 201 else (if b < 288097425 then 202 else 203)) else (if b < 289714425 then 204 else (if b < 290675385 then 205 else 206)))) else (if b < 298118205 then (if b < 294958755 then (if b < 293107815 then 207 else 208) else (if b < 295644195 then 209 else (if b < 297372075 then 210 else 211))) else (if b < 302894865 then (if b < 300051675 then 212 else (if b < 300249495 then 213 else 214)) else (if b < 305029725 then 215 else (if b < 305269965 then 216 else 217)))))) else (if b < 335914425 then (if b < 321569325 then (if b < 314396775 then (if b < 308185605 then (if b < 307582275 then 218 else 219) else (if b < 310488255 then 220 else (if b < 312567255 then 221 else 222))) else (if b < 318767085 then (if b < 316121715 then 223 else (if b < 317910285 then 224 else 225)) else (if b < 319864545 then 226 else (if b < 320345025 then 227 else 228)))) else (if b < 329594265 then (if b < 325332315 then (if b < 323960175 then 229 else 230) else (if b < 327161835 then 231 else (if b < 328002675 then 232 else 233))) else (if b < 332754345 then (if b < 331132725 then 234 else (if b < 331993935 then 235 else 236)) else (if b < 335228355 then 237 else (if b < 335660325 then 238 else 239))))) else (if b < 350072415 then (if b < 342650385 then (if b < 338305275 then (if b < 336891555 then 240 else 241) else (if b < 339930045 then 242 else (if b < 341756415 then 243 else 244))) else (if b < 345870525 then (if b < 343317975 then 245 else (if b < 344188845 then 246 else 247)) else (if b < 347598405 then 248 else (if b < 347866155 then 249 else 250)))) else (if b < 358447635 then (if b < 353528175 then (if b < 350259525 then 251 else 252) else (if b < 355802265 then 253 else (if b < 356350995 then 254 else 255))) else (if b < 362442465 then (if b < 358633275 then 256 else (if b < 361185825 then 257 else 258)) else (if b < 366383745 then 259 else (if b < 366995475 then 260 else 261))))))) else (if b < 442867425 then (if b < 406064295 then (if b < 385540155 then (if b < 374319855 then (if b < 373378005 then (if b < 371777175 then 262 else 263) else (if b < 373948575 then 264 else (if b < 374168025 then 265 else 266))) else (if b < 379760535 then (if b < 378242865 then 267 else (if b < 378949725 then 268 else 269)) else (if b < 380675295 then 270 else (if b < 384708555 then 271 else 272)))) else (if b < 395685675 then (if b < 387546705 then (if b < 387182565 then 273 else 274) else (if b < 391816425 then 275 else (if b < 392130585 then 276 else 277))) else (if b < 402567165 then (if b < 396921525 then 278 else (if b < 399474075 then 279 else 280)) else (if b < 402858225 then 281 else (if b < 404579175 then 282 else 283))))) else (if b < 422447025 then (if b < 414812475 then (if b < 409864455 then (if b < 409448655 then 284 else 285) else (if b < 411355035 then 286 else (if b < 414000405 then 287 else 288))) else (if b < 419291145 then (if b < 416870685 then 289 else (if b < 417203325 then 290 else 291)) else (if b < 421985025 then 292 else (if b < 422026605 then 293 else 294)))) else (if b < 430104675 then (if b < 429157575 then (if b < 424459035 then 295 else 296) else (if b < 429240735 then 297 else (if b < 429323895 then 298 else 299))) else (if b < 436662765 then (if b < 431714745 then 300 else (if b < 436621185 then 301 else 302)) else (if b < 437808735 then 303 else (if b < 438720975 then 304 else 305)))))) else (if b < 473772915 then (if b < 458182725 then (if b < 446350905 then (if b < 445419975 then (if b < 444084795 then 306 else 307) else (if b < 445744845 then 308 else (if b < 445893525 then 309 else 310))) else (if b < 453648195 then (if b < 450525075 then 311 else (if b < 453066075 then 312 else 313)) else (if b < 453980835 then 314 else (if b < 457847775 then 315 else 316)))) else (if b < 465020325 then (if b < 460945485 then (if b < 458971695 then 317 else 318) else (if b < 461402865 then 319 else (if b < 461617065 then 320 else 321))) else (if b < 468392925 then (if b < 465810345 then 322 else (if b < 466907805 then 323 else 324)) else (if b < 468824895 then 325 else (if b < 473107635 then 326 else 327))))) else (if b < 488928825 then (if b < 481194945 then (if b < 474843915 then (if b < 474583725 then 328 else 329) else (if b < 476050575 then 330 else (if b < 479365425 then 331 else 332))) else (if b < 485425395 then (if b < 482837355 then 333 else (if b < 483708225 then 334 else 335)) else (if b < 487702215 then 336 else (if b < 488813325 then 337 else 338)))) else (if b < 497431935 then (if b < 493361505 then (if b < 491090985 then 339 else 340) else (if b < 496039005 then 341 else (if b < 496470975 then 342 else 343))) else (if b < 506588355 then (if b < 501297615 then 344 else (if b < 505935045 then 345 else 346)) else (if b < 506681175 then 347 else (if b < 514524465 then 348 else 349)))))))))
private def d4 := a9 df en 350
private def G (i : ℕ) := bf .Q 6 T.empty (df i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tv : A G 0 4 :=
  C G 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tx : A G 4 8 :=
  C G 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tA : A G 8 12 :=
  C G 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rf : A G 12 16 :=
  C G 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ri : A G 16 20 :=
  C G 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rk : A G 20 24 :=
  C G 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rm : A G 24 28 :=
  C G 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rq : A G 28 32 :=
  C G 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rv : A G 32 36 :=
  C G 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ry : A G 36 40 :=
  C G 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rA : A G 40 44 :=
  C G 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rC : A G 44 48 :=
  C G 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rE : A G 48 52 :=
  C G 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rH : A G 52 56 :=
  C G 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rJ : A G 56 60 :=
  C G 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rL : A G 60 64 :=
  C G 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rN : A G 64 68 :=
  C G 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rP : A G 68 72 :=
  C G 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rR : A G 72 76 :=
  C G 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rT : A G 76 80 :=
  C G 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rV : A G 80 84 :=
  C G 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rX : A G 84 88 :=
  C G 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rZ : A G 88 92 :=
  C G 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s4 : A G 92 96 :=
  C G 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s6 : A G 96 100 :=
  C G 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mV : A G 100 104 :=
  C G 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mX : A G 104 108 :=
  C G 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mZ : A G 108 112 :=
  C G 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n1 : A G 112 116 :=
  C G 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n3 : A G 116 120 :=
  C G 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n5 : A G 120 124 :=
  C G 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n7 : A G 124 128 :=
  C G 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem n9 : A G 128 132 :=
  C G 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nc : A G 132 136 :=
  C G 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nf : A G 136 140 :=
  C G 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ni : A G 140 144 :=
  C G 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nk : A G 144 148 :=
  C G 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nn : A G 148 152 :=
  C G 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nq : A G 152 156 :=
  C G 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nt : A G 156 160 :=
  C G 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nw : A G 160 164 :=
  C G 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ny : A G 164 168 :=
  C G 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nB : A G 168 172 :=
  C G 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nE : A G 172 176 :=
  C G 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nG : A G 176 180 :=
  C G 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nI : A G 180 184 :=
  C G 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nK : A G 184 188 :=
  C G 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nM : A G 188 192 :=
  C G 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nO : A G 192 196 :=
  C G 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nQ : A G 196 200 :=
  C G 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nS : A G 200 204 :=
  C G 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nU : A G 204 208 :=
  C G 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nW : A G 208 212 :=
  C G 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nZ : A G 212 216 :=
  C G 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o1 : A G 216 220 :=
  C G 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o3 : A G 220 224 :=
  C G 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o5 : A G 224 228 :=
  C G 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o7 : A G 228 232 :=
  C G 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem o9 : A G 232 236 :=
  C G 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ob : A G 236 240 :=
  C G 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem od : A G 240 244 :=
  C G 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem og : A G 244 248 :=
  C G 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oi : A G 248 252 :=
  C G 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oo : A G 252 256 :=
  C G 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem os : A G 256 260 :=
  C G 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ou : A G 260 264 :=
  C G 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ow : A G 264 268 :=
  C G 4 264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oy : A G 268 272 :=
  C G 4 268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oA : A G 272 276 :=
  C G 4 272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oC : A G 276 280 :=
  C G 4 276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oE : A G 280 284 :=
  C G 4 280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oG : A G 284 288 :=
  C G 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oI : A G 288 292 :=
  C G 4 288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oL : A G 292 296 :=
  C G 4 292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oN : A G 296 300 :=
  C G 4 296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oP : A G 300 304 :=
  C G 4 300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oR : A G 304 308 :=
  C G 4 304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oT : A G 308 312 :=
  C G 4 308 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oV : A G 312 316 :=
  C G 4 312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oX : A G 316 320 :=
  C G 4 316 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oZ : A G 320 324 :=
  C G 4 320 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p0 : A G 324 328 :=
  C G 4 324 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p3 : A G 328 332 :=
  C G 4 328 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p5 : A G 332 336 :=
  C G 4 332 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vO : A G 336 340 :=
  C G 4 336 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vP : A G 340 344 :=
  C G 4 340 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vQ : A G 344 348 :=
  C G 4 344 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem vR : A G 348 350 :=
  C G 2 348 (by decide +kernel)
private theorem ra : A G 0 350 := (A.join (A.join (A.join (A.join (A.join (A.join tv tx) (A.join tA (A.join rf ri))) (A.join (A.join rk (A.join rm rq)) (A.join rv (A.join ry rA)))) (A.join (A.join (A.join rC rE) (A.join rH (A.join rJ rL))) (A.join (A.join rN (A.join rP rR)) (A.join rT (A.join rV rX))))) (A.join (A.join (A.join (A.join rZ s4) (A.join s6 (A.join mV mX))) (A.join (A.join mZ (A.join n1 n3)) (A.join n5 (A.join n7 n9)))) (A.join (A.join (A.join nc nf) (A.join ni (A.join nk nn))) (A.join (A.join nq (A.join nt nw)) (A.join ny (A.join nB nE)))))) (A.join (A.join (A.join (A.join (A.join nG nI) (A.join nK (A.join nM nO))) (A.join (A.join nQ (A.join nS nU)) (A.join nW (A.join nZ o1)))) (A.join (A.join (A.join o3 o5) (A.join o7 (A.join o9 ob))) (A.join (A.join od (A.join og oi)) (A.join oo (A.join os ou))))) (A.join (A.join (A.join (A.join ow oy) (A.join oA (A.join oC oE))) (A.join (A.join oG (A.join oI oL)) (A.join oN (A.join oP oR)))) (A.join (A.join (A.join oT oV) (A.join oX (A.join oZ p0))) (A.join (A.join p3 (A.join p5 vO)) (A.join vP (A.join vQ vR)))))))
private theorem jP : ∀ d t l b, d4 d t l b = true → subtree .Q 6 T.empty d t l b=true :=
  bJ _ _ df en 350 ra
private def uk : Array ℕ := #[0x48f68400e8047, 0x490aac00e8087, 0x497e7400e8088, 0x49aba400e8088, 0x4a199c00e8088, 0x4a3b5c00e8047, 0x4a5d1c00e8089, 0x4ad0e400e8066, 0x4b477c00e8067, 0x4b638400e8088, 0x4b803400e8047, 0x4c1a6c00e8088, 0x4c1dfc00e8067, 0x4cad6c00e8088, 0x4cc0d400e8089, 0x4cc50c00e8068, 0x4d6b1400e8087, 0x4d907c00e8067, 0x4de5cc00e8046, 0x4df75400e8088, 0x4f1c9400e8087, 0x4f34f400e8088, 0x4f54a400e8088, 0x4f6c4400e8068, 0x4f72d400e8067, 0x5018dc00e8066, 0x508b2400e8068, 0x50baf400e8046]
private def dj (i : ℕ) : ℕ :=
  let j := i/32
  (uk)[i%32]?.getD 0
private def es (b : ℕ) : ℕ := (if b < 1257525 then (if b < 1225785 then (if b < 1207017 then (if b < 1196715 then 0 else (if b < 1204125 then 1 else 2)) else (if b < 1216215 then (if b < 1214055 then 3 else 4) else (if b < 1218375 then 5 else 6))) else (if b < 1237005 then (if b < 1233375 then 7 else (if b < 1235169 then 8 else 9)) else (if b < 1247103 then (if b < 1246875 then 10 else 11) else (if b < 1256283 then 12 else 13)))) else (if b < 1297725 then (if b < 1270815 then (if b < 1257795 then 14 else (if b < 1268421 then 15 else 16)) else (if b < 1277397 then (if b < 1276275 then 17 else 18) else (if b < 1296165 then 19 else 20))) else (if b < 1301685 then (if b < 1299753 then 21 else (if b < 1301265 then 22 else 23)) else (if b < 1319625 then (if b < 1312311 then 24 else 25) else (if b < 1322685 then 26 else 27)))))
private def ec := a9 dj es 28
private def ai (i : ℕ) := bf .Q 6 d4 (dj i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem u8 : A ai 0 2 :=
  C ai 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ua : A ai 2 4 :=
  C ai 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ue : A ai 4 6 :=
  C ai 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ug : A ai 6 8 :=
  C ai 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ui : A ai 8 10 :=
  C ai 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sO : A ai 10 12 :=
  C ai 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sQ : A ai 12 14 :=
  C ai 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sS : A ai 14 16 :=
  C ai 2 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sU : A ai 16 18 :=
  C ai 2 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sW : A ai 18 20 :=
  C ai 2 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sY : A ai 20 22 :=
  C ai 2 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem t4 : A ai 22 24 :=
  C ai 2 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem t7 : A ai 24 26 :=
  C ai 2 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem t9 : A ai 26 28 :=
  C ai 2 26 (by decide +kernel)
private theorem sL : A ai 0 28 := (A.join (A.join (A.join u8 (A.join ua ue)) (A.join (A.join ug ui) (A.join sO sQ))) (A.join (A.join sS (A.join sU sW)) (A.join (A.join sY t4) (A.join t7 t9))))
private theorem mF : ∀ d t l b, ec d t l b = true → subtree .Q 6 T.empty d t l b=true :=
  bJ _ _ dj es 28 (fun k h₀ h₁ => T.expand _ _ _ d4 jP _ _ _ _ (sL k h₀ h₁))
private def aR (d t b : ℕ) := ec d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem covered3 : bu 1195425 1323135 aR N 12 384 1=true := by decide +kernel
def finish3 := fL 1195425 1323135 aR (fun d t b => mF d t 29 b) covered3
end D.aE
theorem fD : OMA.bV.H3 := by
  intro q m hm cases div lo hi good
  apply D.aE.finish3 m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
theorem uo : OMA.bb.H1 :=
  OMA.bV.main fy fB fD
end
section
section
namespace OMA.bW
open OMA.S_oeis_a340230
def H1 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1323135 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1461915 →
  Good 7 m → 213536830501 ≤ m
def H2 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1461915 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1590435 →
  Good 7 m → 213536830501 ≤ m
def H3 : Prop := ∀ q m : ℕ, 0 < m → ((m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5)) → 3 ∣ q →
  1590435 ≤ (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod → (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod < 1673595 →
  Good 7 m → 213536830501 ≤ m
theorem main : H1 → H2 → H3 → OMA.bb.H2 := by
  intro h1 h2 h3 q m hm kind div bot top good
  let x := (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p ^ (q).factorization p).prod
  change 1323135 ≤ x at bot
  change x < 1673595 at top
  by_cases c0 : x < 1461915
  · exact h1 q m hm kind div (show 1323135 ≤ x by omega) (show x < 1461915 by omega) good
  by_cases c1 : x < 1590435
  · exact h2 q m hm kind div (show 1461915 ≤ x by omega) (show x < 1590435 by omega) good
  exact h3 q m hm kind div (show 1590435 ≤ x by omega) (show x < 1673595 by omega) good
end OMA.bW
end
section
section
namespace D
end D
end
section
namespace D.a0
def b6 (bound : ℕ) (Y X : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → Bool)
    (k lo base v : ℕ) : Bool :=
  let ex := 2^v-1
  let remaining := k-v
  let cap := bound/base
  if remaining = 0 then
    let a3 := (lo/24)*24 + (19*(base%24))%24
    aj (fun p => decide (p < lo) || !Y p || X (base*p^ex)) cap ex 24 (bound+1) a3
  else
    aj (fun p => !Y p || a2 remaining (p+1) (base*p^ex))
      cap (ex+remaining) 1 (bound+1) lo
def aC (bound : ℕ) (Y X : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, base => X base
  | depth+1, k, lo, base =>
    if k = 0 then X base
    else (List.range k).all fun j => b6 bound Y X
      (aC bound Y X depth) k lo base (j+1)
theorem dC (bound : ℕ) (Y X : ℕ → Bool)
    (b2 : ∀ p : ℕ, p.Prime → Y p = true) (depth k lo base n : ℕ)
    (hd : k ≤ depth) (c1 : 7 ≤ lo) (hb : 0 < base) (c : Chain lo k n)
    (hbound : base*n ≤ bound) (av : (base*n)%24 = 19)
    (checked : aC bound Y X depth k lo base = true) : X (base*n) = true := by
  induction depth generalizing k lo base n with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simpa [c.zero,aC] using checked
  | succ depth ih =>
    cases c with
    | one => simpa [aC] using checked
    | @step lo p k v u hp hlp hv tail =>
      have ht : v+k ≠ 0 := by omega
      simp only [aC,if_neg ht,List.all_eq_true,List.mem_range] at checked
      have c2 : v-1 < v+k := by omega
      have hi := checked (v-1) c2
      rw [show v-1+1 = v by omega] at hi
      let e := 2^v-1
      have he : 0 < e := by
        change 0 < 2^v-1
        have := Nat.lt_two_pow_self (n:=v)
        omega
      have br : p^k ≤ u :=
        (Nat.pow_le_pow_left (by omega : p ≤ p+1) k).trans tail.pow_le
      have a3 : p^(e+k) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add, Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ br)).trans hbound
      have cp : p ≤ bound := (Nat.le_self_pow (by omega : e+k ≠ 0) p).trans
        (a3.trans (Nat.div_le_self _ _))
      have b3 : v+k-v = k := by omega
      by_cases hk : k=0
      · subst k
        have hu := tail.zero
        subst u
        simp only [Nat.mul_one] at av hbound ⊢
        have hr := dB hp (c1.trans hlp) hv av
        let start := lo/24*24+(19*(base%24))%24
        let j := p/24-lo/24
        have a2 : start+j*24 = p := by
          dsimp [start,j]
          omega
        have hj : j < bound+1 := by dsimp [j]; omega
        simp only [b6,b3,ite_true] at hi
        have hh := aq _ _ _ _ _ start j hi hj
          (by simpa only [a2,Nat.add_zero] using a3)
        rw [a2] at hh
        simpa [not_lt.mpr hlp,b2 p hp,e] using hh
      · simp only [b6,b3,if_neg hk] at hi
        have a2 : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) hi (by omega)
          (by simpa only [a2] using a3)
        rw [a2] at hh
        simp only [b2 p hp,Bool.not_true,Bool.false_or] at hh
        have c0 :=  ih k (p+1) (base*p^e) u (by omega) (by omega) (Nat.mul_pos hb (pow_pos hp.pos _)) tail
          (by simpa only [Nat.mul_assoc] using hbound) (by simpa only [Nat.mul_assoc] using av) hh
        simpa only [Nat.mul_assoc] using c0
theorem xm (Y X : ℕ → Bool)
    (av : ∀ p : ℕ, p.Prime → Y p = true)
    (checked : aC 213536830506 Y X 7 7 7 1 = true)
    (a3 : ∀ m : ℕ, m < 213536830501 → m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
      (m+6).Coprime 30 → (∀ i : ℕ, i < 7 →
        (m+i).divisors.card = 2^i*m.divisors.card) → X (m+6) = false)
    (m : ℕ) (hp : m.Prime) (br : m%24=13) (hh : ((m+1)/2).Prime)
    (hc : (m+6).Coprime 30)
    (a2 : ∀ i : ℕ, i < 7 → (m+i).divisors.card = 2^i*m.divisors.card) :
    213536830501 ≤ m := by
  by_contra! small
  have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
  have c0 : (m+6).divisors.card = 2^7 := by
    simpa [ht] using a2 6 (by decide)
  have b2 (p : ℕ) (hprime : p.Prime) (hd : p ∣ m+6) : 7 ≤ p := by
    by_contra! h
    have b3 : p ∣ 30 := by
      interval_cases p <;> first | decide | norm_num at hprime
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hprime,hd,b3⟩) hc
  have rep := dP 7 (m+6) 7 (by omega) c0 b2
  have yes := dC 213536830506 Y X av 7 7 7 1 (m+6)
    (by decide) (by decide) (by decide) rep (by omega) (by omega) checked
  simp [a3 m small hp br hh hc a2] at yes
end D.a0
end
section
namespace D.V
open a0 (aj aq)
def b6 (bound modulus : ℕ) (N X : ℕ → Bool)
    (ab : ℕ → ℕ → List ℕ) (a3 : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let a2 := t/d
  if a2=1 then
    (ab base e).all fun r =>
      aj (fun p => decide (p<lo) || !N p || X (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    aj (fun p => !N p || a3 a2 (p+1) (base*p^e))
      (bound/base) (e+W a2) 1 (bound+1) lo
def aC (bound modulus : ℕ) (N X : ℕ → Bool) (a2 : ℕ → List ℕ)
    (ab : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && X base
  | depth+1, t, lo, base =>
    if t=1 then X base else (a2 t).all fun d =>
      b6 bound modulus N X ab
        (aC bound modulus N X a2 ab depth) t lo base d
theorem dC (bound modulus a3 : ℕ) (N X : ℕ → Bool)
    (b2 : ℕ → List ℕ) (ab : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (c2 : ∀ d u : ℕ, 2≤d → 0<u → d ∈ b2 (d*u))
    (c1 : ∀ base p e : ℕ, a3≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ ab base e)
    (depth lo t n base : ℕ) (hb : 0<base) (dg : a3≤lo)
    (av : ∀ p : ℕ, p.Prime → p ∣ n → N p=true)
    (c : af lo t n) (hbound : base*n≤bound) (a2 : allowed (base*n))
    (checked : aC bound modulus N X b2 ab depth t lo base=true) :
    X (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [aC,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [bh c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [aC] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have c0 := av p hp pd
      have dn (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : N q=true :=
        av q hq (dvd_mul_of_dvd_right hd _)
      have b3 := count_pos tail
      have dm : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) b3
        simp only [Nat.mul_one] at h
        omega
      simp only [aC,if_neg dm,List.all_eq_true] at checked
      have choice := checked (e+1) (c2 (e+1) t (by omega) b3)
      have br : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have da : p^(W t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.ax (by omega) (al t))
      have cap : p^(e+W t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ da)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+W t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := bh tail ht
        subst u
        simp only [Nat.mul_one] at a2 hbound ⊢
        simp only [b6,br,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have db := choice (p%modulus) (c1 base p e (dg.trans hlp) hp he a2)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have cp : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have dv : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := aq _ _ _ _ _ s j db cp (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,c0] using hh
      · simp only [b6,br,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [c0,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          dn tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using a2) hh
        simpa [Nat.mul_assoc] using next
end D.V
end
section
namespace D
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
end D
end
section
namespace D.aS
open V (W al)
theorem eN {n r ao mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (a3 : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (cU : ∀ q : ℕ, q.Prime → q ≤ ao → q ∣ mask)
    (small : n < (ao+1)^2 * r^(W n.divisors.card - 2))
    (a9 : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := c8 hn hr a3 three
  have av : p ≤ ao := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(W n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : ao+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (cU p hp av)
  have a2 : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd a2 ((Nat.dvd_mod_iff a2).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff a2).mp (pg.trans a9))
end D.aS
end
section
namespace D.au
end D.au
end
section
namespace D.S
end D.S
namespace D.S.aX
end D.S.aX
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
end
section
namespace D.aI
end D.aI
end
section
namespace D.a5
open V
private theorem f6 {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    b8 n (11^(W n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [b8]
    split
    · rename_i hsmall
      have a2 := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact aS.eN hn (by decide : 0<11) hr a2.1 a2.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])
theorem cj {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,a2⟩ := au.cx hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := ar u 11 (by omega) a2
    have low := c.ax (by decide : 0<11) (al _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,f6 (by omega) a2 div bU cz,Bool.and_false]
    · have a3 : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [a3]
private theorem dy {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : aB m K is=false := by
  simp only [aB,List.any_eq_false]
  intro i a2 yes
  simp [cj (by omega : m+i≠0) (h i (hi i a2))] at yes
theorem xy {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : aU m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [aU,dy hm h _ hi,b4 h]
theorem eS {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : Q l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [Q,dy hl h _ hi,cj (by omega : l≠0) start,b4 h]
theorem eQ {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : Q l K=false := by
  have common : aB l K [5,4,3,2,1]=false := by
    simp only [aB,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have a2 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [cj (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [Q,common,cj (by omega : l+7≠0) last,b4 h]
end D.a5
end
section
namespace D.Z
end D.Z
end
section
namespace D.a0
private theorem fo (bound : ℕ) (Y X : ℕ → Bool)
    (f g : ℕ → ℕ → ℕ → Bool) (a2 : ∀ k l b, f k l b=true → g k l b=true)
    (k lo base v : ℕ) (h : b6 bound Y X f k lo base v = true) :
    b6 bound Y X g k lo base v = true := by
  by_cases hz : k-v=0
  · simpa only [b6,if_pos hz] using h
  · simp only [b6,if_neg hz] at h ⊢
    apply ed _ _ _ _ _ _ _ _ h
    intro p hp
    simp only [Bool.or_eq_true] at hp ⊢
    exact hp.imp_right (a2 _ _ _)
def ch (bound : ℕ) (Y X : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, k, lo, base => a2 0 k lo base || X base
  | depth+1, k, lo, base =>
    a2 (depth+1) k lo base ||
      (if k=0 then X base else (List.range k).all fun j =>
        b6 bound Y X (ch bound Y X a2 depth) k lo base (j+1))
theorem xp (bound : ℕ) (Y X : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d k l b, a2 d k l b=true → aC bound Y X d k l b=true)
    (depth k lo base : ℕ) (h : ch bound Y X a2 depth k lo base=true) :
    aC bound Y X depth k lo base=true := by
  induction depth generalizing k lo base with
  | zero =>
    simp only [ch,Bool.or_eq_true] at h
    exact h.elim (hk _ _ _ _) id
  | succ depth ih =>
    simp only [ch,Bool.or_eq_true] at h
    rcases h with h | h
    · exact hk _ _ _ _ h
    by_cases hz : k=0
    · simpa only [aC,if_pos hz] using (show X base=true by simpa [hz] using h)
    · simp only [aC,if_neg hz,List.all_eq_true] at h ⊢
      intro j hj
      exact fo _ _ _ _ _ ih _ _ _ _ (h j hj)
def dX (bound : ℕ) (Y X : ℕ → Bool) (row : ℕ) : Bool :=
  aC bound Y X (row%8) (row/8%8) (row/64%32768) (row/2097152)
theorem xo (bound : ℕ) (Y X : ℕ → Bool) (a2 indexOf : ℕ → ℕ)
    (size : ℕ) (a3 : A (fun i => dX bound Y X (a2 i)) 0 size)
    (d k l b : ℕ) (a9 : ct a2 indexOf size d k l b=true) :
    aC bound Y X d k l b=true := by
  simp only [ct,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a9
  obtain ⟨⟨⟨⟨hi,hd⟩,hk⟩,hl⟩,hb⟩ := a9
  have h := a3 (indexOf b) (by omega) hi
  simpa only [dX,hd,hk,hl,hb] using h
end D.a0
end
section
namespace D.aJ
end D.aJ
end
section
namespace D.aF
open a0
end D.aF
end
section
namespace D.V
end D.V
end
section
namespace D.T
open V
def c3 (B : ℕ) (allowed X : ℕ → Bool) (next : ℕ → ℕ → ℕ → Bool) (t lo b d : ℕ) : Bool :=
  let e := d-1
  let u := t/d
  if u=1 then walk (fun p => let q := b*p^e; !allowed q || X q) (B/b) e (B+1) lo else
    walk (fun p => next u (p+1) (b*p^e)) (B/b) (e+W u) (B+1) lo
def b0 (B : ℕ) (allowed X : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, lo, b => a2 0 t lo b || (decide (t=1) && X b)
  | depth+1, t, lo, b => a2 (depth+1) t lo b ||
    (if t=1 then X b else (bZ t).all fun d =>
      c3 B allowed X (b0 B allowed X a2 depth) t lo b d)
theorem ck (B : ℕ) (allowed X : ℕ → Bool) (depth t lo n b : ℕ)
    (hb : 0<b) (c : af lo t n) (bound : b*n≤B) (valid : allowed (b*n)=true)
    (h : b0 B allowed X empty depth t lo b=true) : X (b*n)=true := by
  induction depth generalizing t lo n b with
  | zero =>
    simp only [b0,empty,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [cF c h.1] using h.2
  | succ depth ih =>
    cases c with
    | one => simpa [b0,empty] using h
    | @step lo p e t u hp hlp he tail =>
      have ht := count_pos tail
      have av : (e+1)*t ≠ 1 := by
        have := Nat.mul_le_mul_left (e+1) ht
        omega
      simp only [b0,empty,Bool.false_or,if_neg av,List.all_eq_true] at h
      have br := h (e+1) (dE (e+1) t (by omega) ht)
      have a3 : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have lowerBound : p^(W t)≤u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.ax (by omega) (al t))
      have cap : p^(e+W t) ≤ B/b := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ b]
        exact (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ lowerBound)).trans bound
      have pb : p ≤ B := (Nat.le_self_pow (by omega : e+W t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases a2 : t=1
      · have hu := cF tail a2
        subst u
        simp only [Nat.mul_one] at bound valid ⊢
        simp only [c3,a3,Nat.add_sub_cancel,if_pos a2] at br
        have last : p^e ≤ B/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using bound)
        have hh := cG _ _ _ _ _ p hp hlp last (by omega) br
        simpa [valid] using hh
      · simp only [c3,a3,Nat.add_sub_cancel,if_neg a2] at br
        have hh := cG _ _ _ _ _ p hp hlp cap (by omega) br
        have next := ih t (p+1) u (b*p^e) (Nat.mul_pos hb (pow_pos hp.pos e)) tail
          (by simpa [Nat.mul_assoc] using bound) (by simpa [Nat.mul_assoc] using valid) hh
        simpa [Nat.mul_assoc] using next
theorem cX (B : ℕ) (allowed X : ℕ → Bool) (a2 : ℕ → ℕ → ℕ → ℕ → Bool)
    (hk : ∀ d t lo b, a2 d t lo b=true → b0 B allowed X empty d t lo b=true)
    (d t lo b : ℕ) (h : b0 B allowed X a2 d t lo b=true) :
    b0 B allowed X empty d t lo b=true := by
  induction d generalizing t lo b with
  | zero =>
    simp only [b0,Bool.or_eq_true] at h
    simp only [b0,empty,Bool.false_or] at hk ⊢
    exact h.elim (hk _ _ _ _) id
  | succ d ih =>
    simp only [b0,Bool.or_eq_true] at h
    rcases h with a3 | h
    · exact hk _ _ _ _ a3
    simp only [b0,empty,Bool.false_or]
    by_cases ht : t=1
    · simpa only [if_pos ht] using (show X b=true by simpa only [if_pos ht] using h)
    · simp only [if_neg ht,List.all_eq_true] at h ⊢
      intro e he
      have hh := h e he
      by_cases hu : t/e=1
      · simpa only [c3,if_pos hu] using hh
      · simp only [c3,if_neg hu] at hh ⊢
        exact ee _ _ (fun p => ih _ _ _) _ _ _ _ hh
end D.T
end
section
namespace D.a7
open Z
def X (f : Z.aw) (K q : ℕ) : Bool := match f with
  | .left => a5.aU (q-6) K 6
  | .right => a5.aU (q-5) K 5
  | .Q => a5.Q (q-6) K
  | .half => a5.aU (2*q-6) K 6
def ay (f : Z.aw) (K : ℕ) (hint : ℕ → ℕ → ℕ → ℕ → Bool) :=
  T.b0 (bound f) (allowed f) (X f K) hint
def jM (f : Z.aw) (K : ℕ) := ay f K T.empty 12 (bG f K) (lower f) 1
theorem xx {f : Z.aw} {K q : ℕ} (hq : 0<q) (small : q≤bound f)
    (ht : q.divisors.card=bG f K) (a3 : ∀ p, p.Prime → p∣q → lower f≤p)
    (a2 : allowed f q=true) (checked : jM f K=true) : X f K q=true := by
  have c := ar q (lower f) (by omega) a3
  rw [ht] at c
  simpa using T.ck (bound f) (allowed f) (X f K) 12 (bG f K)
    (lower f) q 1 (by decide) c (by simpa using small) (by simpa using a2) checked
end D.a7
end
section
namespace D.a7
open a0
def bc (f : Z.aw) (K : ℕ) (a2 : ℕ → ℕ → ℕ → ℕ → Bool) (x : ℕ) : Bool :=
  ay f K a2 (x%16) (x/16%2048) (x/32768%32768) (x/1073741824)
theorem bD (f : Z.aw) (K : ℕ) (a2 index : ℕ → ℕ) (size : ℕ)
    (cert : A (fun i => bc f K T.empty (a2 i)) 0 size)
    (d t l b : ℕ) (h : a9 a2 index size d t l b=true) : ay f K T.empty d t l b=true := by
  simp only [a9,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi,hd⟩,ht⟩,hl⟩,hb⟩ := h
  have a3 := cert (index b) (by omega) hi
  simpa only [bc,hd,ht,hl,hb] using a3
end D.a7
end
namespace D.aD
open a7 OMA.S_oeis_a340230
def bs (L U : ℕ) (aO : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(V.W t) ≤ B
    then aO d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then bs L U aO ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
theorem fE (L U : ℕ) (aO : ℕ → ℕ → ℕ → Bool)
    (b3 : ∀ d t b, aO d t b = true → ay .Q 6 T.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (av : n.divisors.card=t)
    (a3 : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : bs L U aO ps d t b=true) :
    a5.Q (b*n-6) 6=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := ar n 29 pn.ne' (by
      intro p hp hd
      simpa using (a3 p hp hd))
    rw [av] at c
    have pow_le := c.ax (by decide) (V.al t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have da : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have br : aO d t b = true := by simpa [bs,l,u,da,small] using ok
    exact T.ck (Z.bound .Q) (Z.allowed .Q)
      (X .Q 6) d t 29 n b pb c (by simpa [Z.bound] using size)
      (by rfl) (b3 d t b br)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have b2 : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,av,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have a2 : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [bK pn hp dp.1, Nat.mul_assoc]
    have c2 : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (bR (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have c1 : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt c1
      simp [List.mem_range]; omega
    simp only [bs,if_neg c2,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 b2 pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v c0 hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases a3 v c0 hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (a2 ▸ lower) (a2 ▸ upper) (a2 ▸ three) next
    simpa only [eq] using a
private theorem dG (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key N q) (hi : key N q < U)
    (aO : ℕ → ℕ → ℕ → Bool) (a2 : ∀ d t b, aO d t b=true →
       ay .Q 6 T.empty d t 29 b = true)
    (checked : bs L U aO N 12 384 1=true) :
    a5.Q (q-6) 6=true := by
  have pp : ∀ p∈N, Nat.Prime p := by decide
  have a3 : ∀ p, p.Prime → p∣q → p∈N ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈N := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key N q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using fE L U aO a2 N 12 384 1 q (by decide) pp pos (by decide)
    ht a3 (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem fp (L U : ℕ) (aO : ℕ → ℕ → ℕ → Bool)
    (a2 : ∀ d t b, aO d t b=true → ay .Q 6 T.empty d t 29 b=true)
    (checked : bs L U aO N 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key N (m+6) ∧ key N (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key N (m+5) ∧ key N (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := dG (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ a2 checked
    simp [a5.eS pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := dG (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ a2 checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [a5.eQ h'] at r
    exact Bool.noConfusion r
end D.aD
namespace D.aE
open a7 a0 aD
private def s7 : Array ℕ := #[0x95e0c8c00f0025, 0x98f1d2c00f0026, 0x9c4a3ac00f0026, 0x9dcccd400f0025, 0xa036e840100025, 0xa37e1640100026, 0xa7118e40100026, 0xa8aec9c0100025, 0xbf3946c0130025, 0xc322e0c0130026, 0xc76788c0130026, 0xc954bf40130025, 0xd3e585c0150025, 0xd83b67c0150026, 0xdcf62fc0150026, 0xde3ba540160025, 0xdf18b840150025, 0xe2c7ab40160026, 0xe7bd8340160026, 0xe9fab4c0160025, 0xf2e7e440180025, 0xf7e03240180026, 0xfd4c2a40180026, 0xffbeadc0180025, 0x111ea42c01b0025, 0x11784fcc01b0026, 0x11da224c01b0026, 0x12064a3401b0025, 0x130eca1401e0025, 0x13729c7401e0026, 0x13b42c0c01f0025, 0x13df81f401e0026]
private def sa : Array ℕ := #[0x1410a98c01e0025, 0x141b60ac01f0026, 0x148bf72c01f0026, 0x14bec95401f0025, 0x15a451f40220025, 0x1615ad540220026, 0x169156d40220026, 0x16c928ac0220025, 0x16ef15e40240025, 0x176735c40240026, 0x179477dc0250025, 0x17ea41440240026, 0x180ff9fc0250026, 0x1825683c0240025, 0x1896b67c0250026, 0x18d388040250025, 0x19849dc40280025, 0x1a0a46a40280026, 0x1a9c16240280026, 0x1acf61b402a0025, 0x1adde75c0280025, 0x1b5bcf1402a0026, 0x1bf5009402a0026, 0x1c3a26ec02a0025, 0x1cbf879c02d0025, 0x1d561bbc02d0026, 0x1dfa603c02d0026, 0x1e44864402d0025, 0x1f550f7c0310025, 0x1ff92c9c0310026, 0x209fd36c0330025, 0x20ac351c0310026]
private def sb : Array ℕ := #[0x20fd05640310025, 0x214535640340025, 0x214ab50c0330026, 0x21f379440340026, 0x22051f8c0330026, 0x225944f40330025, 0x228ff9540360025, 0x22b194c40340026, 0x230764bc0340025, 0x23355b4c0370025, 0x234501b40360026, 0x23edc5ec0370026, 0x240a7f340360026, 0x2463a44c0360025, 0x24801f3c0390025, 0x24b6f46c0370026, 0x2511c4140370025, 0x253f4e5c0390026, 0x260fdedc0390026, 0x266e03a40390025, 0x2905cd040400025, 0x29dcabe40400026, 0x2a5090f40420025, 0x2ac713640400026, 0x2b2e34540420026, 0x2b30e21c0400025, 0x2c1ffdd40420026, 0x2c40b6dc0450025, 0x2c8d21ac0420025, 0x2ce618d40460025, 0x2d2880fc0450026, 0x2dd145340460026]
private def se : Array ℕ := #[0x2e255d7c0450026, 0x2e9781040450025, 0x2ed1d2b40460026, 0x2f45a0cc0460025, 0x302102ac04b0025, 0x30c664a404c0025, 0x311d1a4c04b0026, 0x31c5de8404c0026, 0x32301ccc04b0026, 0x32ac3fb404b0025, 0x32b68a8c04f0025, 0x32dc920404c0026, 0x335a5f7c04c0025, 0x33c02b2c04f0026, 0x34a6b0740520025, 0x34e1f1ac04f0026, 0x3564bed404f0025, 0x35ba77d40520026, 0x35f174640540025, 0x36e751540520026, 0x370c00440540026, 0x376f1e2c0520025, 0x37e19a4c0570025, 0x38403bc40540026, 0x38cb5dbc0540025, 0x39064cec0570026, 0x39d1c03405a0025, 0x3a459b6c0570026, 0x3a77222c05b0025, 0x3ad5bd140570025, 0x3b00999405a0026, 0x3ba95dcc05b0026]
private def sf : Array ℕ := #[0x3c4afb1405a0026, 0x3ce01c6c05a0025, 0x3cf7704c05b0026, 0x3d8e3c3405b0025, 0x3db20c040600025, 0x3e576dfc0610025, 0x3ef532e40600026, 0x3f9df71c0610026, 0x3fa231ec0630025, 0x404793e40640025, 0x4055ba640600026, 0x40ef7f8c0630026, 0x40f4db1c0600025, 0x41022f9c0610026, 0x419843c40640026, 0x41a2fae40610025, 0x425b1a0c0630026, 0x42ff3a740630025, 0x43078f440640026, 0x43ad5a3c0640025, 0x4427dfb406a0025, 0x458cdd1406a0026, 0x47124e9406a0026, 0x47c218ec06a0025, 0x48082b840700025, 0x4952ef740720025, 0x498176640700026, 0x49f8516c0730025, 0x4ad2fed40720026, 0x4b1d0de40700026, 0x4b43155c0750025, 0x4b7bc30c0730026]
private def sh : Array ℕ := #[0x4bd6d79c0700025, 0x4c75f8540720026, 0x4ccd4b7c0750026, 0x4d226d8c0730026, 0x4d33172c0720025, 0x4d333b440780025, 0x4dd89d3c0790025, 0x4de136f40730025, 0x4e7b57fc0750026, 0x4ec798240780026, 0x4f3d76840750025, 0x4f705c5c0790026, 0x5080b7a40780026, 0x5113871407e0025, 0x512d2cdc0790026, 0x5147d5dc0780025, 0x51f5f5a40790025, 0x52bc317407e0026, 0x5303acfc0810025, 0x548b76f407e0026, 0x54b67e1c0810026, 0x54f3d2e40840025, 0x555c948c07e0025, 0x5690d69c0810026, 0x56b0cac40840026, 0x56e3f8cc0870025, 0x5766f3e40810025, 0x57895ac40880025, 0x589636440840026, 0x58ab176c0870026, 0x5953dba40880026, 0x5971533c0840025]
private def si : Array ℕ := #[0x597980ac08b0025, 0x5a9b95ec0870026, 0x5ac4449c08d0025, 0x5b480b240880026, 0x5b4e284c08b0026, 0x5b69a69408e0025, 0x5b7bb2940870025, 0x5c29d25c0880025, 0x5c9fb0bc08d0026, 0x5d4874f408e0026, 0x5d4d6acc08b0026, 0x5e3431b408b0025, 0x5ea4906c0930025, 0x5ea6553c08d0026, 0x5f52ca7408e0026, 0x5f90714408d0025, 0x603e910c08e0025, 0x60944a0c0930026, 0x62b1148c0930026, 0x632a3e3409a0025, 0x63a52ff40930025, 0x6475022409c0025, 0x651a641c09d0025, 0x6531a79409a0026, 0x6665280c09f0025, 0x6683300409c0026, 0x672bf43c09d0026, 0x6768491409a0026, 0x68680e6c09a0025, 0x687d7cac09f0026, 0x68c1338409c0026, 0x696da8bc09d0026]
private def sj : Array ℕ := #[0x69c44dfc09c0025, 0x6a726dc409d0025, 0x6ac6932c09f0026, 0x6aead5d40a60025, 0x6bcead5409f0025, 0x6cdafbbc0a90025, 0x6d1ada340a60026, 0x6f1526dc0a90026, 0x6f7dc7b40a60026, 0x7015e5940ae0025, 0x70918bcc0a60025, 0x70bb478c0af0025, 0x7183275c0a90026, 0x72060b7c0b10025, 0x7260fbf40ae0026, 0x729beb240a90025, 0x7309c02c0af0026, 0x73f631640b40025, 0x745b489c0b10026, 0x74e171740ae0026, 0x758de6ac0af0026, 0x76028a0c0ae0025, 0x765595440b40026, 0x768bb9440b80025, 0x76b0a9d40af0025, 0x76e6d11c0b10026, 0x780ce9640b10025, 0x787bdf2c0bb0025, 0x78ec30c40b40026, 0x78f8a6240b80026, 0x7a1748bc0b40025, 0x7a6c05140be0025]
private def sm : Array ℕ := #[0x7af2f2cc0bb0026, 0x7b9e05a40b80026, 0x7bb6c9040c00025, 0x7ccfc7dc0b80025, 0x7ced3f740be0026, 0x7da3654c0bb0026, 0x7da6eeec0c30025, 0x7e3ec7e40c00026, 0x7eda27340bb0025, 0x7fa8c4f40be0026, 0x80e4868c0be0025]
private def dc (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 4 then (if j < 2 then (if j < 1 then s7 else sa) else (if j < 3 then sb else se)) else (if j < 6 then (if j < 5 then sf else sh) else (if j < 7 then si else (if j < 8 then sj else sm)))))[i%32]?.getD 0
private def ei (b : ℕ) : ℕ := (if b < 261479295 then (if b < 139636035 then (if b < 84334635 then (if b < 58483425 then (if b < 50128155 then (if b < 41999265 then (if b < 40970475 then (if b < 40093515 then 0 else 1) else (if b < 41366325 then 2 else 3)) else (if b < 43796025 then (if b < 42858585 then 4 else 5) else (if b < 44219175 then 6 else 7))) else (if b < 55547415 then (if b < 52272675 then (if b < 51153795 then 8 else 9) else (if b < 52777725 then 10 else 11)) else (if b < 57923775 then (if b < 56683935 then 12 else 13) else (if b < 58257045 then 14 else 15)))) else (if b < 71805195 then (if b < 63676305 then (if b < 60749325 then (if b < 59449005 then 16 else 17) else (if b < 61336275 then 18 else 19)) else (if b < 66400425 then (if b < 64979145 then 20 else 21) else (if b < 67041975 then 22 else 23))) else (if b < 79934085 then (if b < 74877075 then (if b < 73274355 then 24 else 25) else (if b < 75600525 then 26 else 27)) else (if b < 82643715 then (if b < 81569565 then 28 else 29) else (if b < 83353725 then 30 else (if b < 84159075 then 31 else 32)))))) else (if b < 109220265 then (if b < 98159985 then (if b < 92629845 then (if b < 87011925 then (if b < 86179275 then 33 else 34) else (if b < 90772605 then 35 else 36)) else (if b < 95570475 then (if b < 94655925 then 37 else 38) else (if b < 96191865 then 39 else 40))) else (if b < 101276175 then (if b < 100307025 then (if b < 98901495 then 41 else 42) else (if b < 100925055 then 43 else 44)) else (if b < 104129025 then (if b < 103132575 then 45 else 46) else (if b < 107030385 then 47 else 48)))) else (if b < 123045615 then (if b < 114750405 then (if b < 112449645 then (if b < 111609225 then 49 else 50) else (if b < 112687575 then 51 else 52)) else (if b < 118393275 then (if b < 117260325 then 53 else 54) else (if b < 120578535 then 55 else 56))) else (if b < 134105895 then (if b < 126951825 then (if b < 125736975 then 57 else 58) else (if b < 131417055 then 59 else 60)) else (if b < 137039175 then (if b < 136836315 then 61 else 62) else (if b < 138363225 then 63 else (if b < 139545945 then 64 else 65))))))) else (if b < 198273075 then (if b < 159643575 then (if b < 147931245 then (if b < 144965205 then (if b < 142690275 then (if b < 142401105 then 66 else 67) else (if b < 144068925 then 68 else 69)) else (if b < 146921775 then (if b < 145515825 then 70 else 71) else (if b < 147674835 then 72 else 73))) else (if b < 153094095 then (if b < 151166925 then (if b < 150696315 then 74 else 75) else (if b < 152627475 then 76 else 77)) else (if b < 155480325 then (if b < 153992475 then 78 else 79) else (if b < 156226455 then 80 else 81)))) else (if b < 185073525 then (if b < 177480765 then (if b < 172061505 then (if b < 161186025 then 82 else 83) else (if b < 175581945 then 84 else 85)) else (if b < 181112085 then (if b < 179422425 then 86 else 87) else (if b < 181155975 then 88 else 89))) else (if b < 189407295 then (if b < 186861675 then (if b < 185609655 then 90 else 91) else (if b < 188319285 then 92 else 93)) else (if b < 193550175 then (if b < 192172365 then 94 else 95) else (if b < 195420225 then 96 else (if b < 196375725 then 97 else 98)))))) else (if b < 230883345 then (if b < 213329025 then (if b < 208762785 then (if b < 204577065 then (if b < 201867435 then 99 else 100) else (if b < 205997715 then 101 else 102)) else (if b < 212537325 then (if b < 210503475 then 103 else 104) else (if b < 212705955 then 105 else 106))) else (if b < 221805675 then (if b < 217057995 then (if b < 215390175 then 107 else 108) else (if b < 220834845 then 109 else 110)) else (if b < 225353205 then (if b < 223948725 then 111 else 112) else (if b < 226254105 then 113 else (if b < 230282325 then 114 else 115))))) else (if b < 245221515 then (if b < 238212975 then (if b < 234382995 then (if b < 232507275 then 116 else 117) else (if b < 235933425 then 118 else 119)) else (if b < 242511885 then (if b < 239178555 then 120 else 121) else (if b < 244410075 then 122 else 123))) else (if b < 252886725 then (if b < 247473765 then (if b < 246771525 then 124 else 125) else (if b < 250238835 then 126 else 127)) else (if b < 255712275 then (if b < 255330075 then 128 else 129) else (if b < 258182925 then 130 else (if b < 258769665 then 131 else 132)))))))) else (if b < 388492335 then (if b < 326510415 then (if b < 291714885 then (if b < 272665575 then (if b < 269608185 then (if b < 266829255 then (if b < 264064185 then 133 else 134) else (if b < 266898555 then 135 else 136)) else (if b < 272359395 then (if b < 269840025 then 137 else 138) else (if b < 272447175 then 139 else 140))) else (if b < 281005725 then (if b < 275300025 then (if b < 275124465 then 141 else 142) else (if b < 278316675 then 143 else 144)) else (if b < 283858575 then (if b < 281142225 then 145 else 146) else (if b < 285865965 then 147 else 148)))) else (if b < 315048825 then (if b < 307543005 then (if b < 300975675 then (if b < 298095525 then 149 else 150) else (if b < 302123745 then 151 else 152)) else (if b < 310252635 then (if b < 308305305 then 153 else 154) else (if b < 313835445 then 155 else 156))) else (if b < 320699925 then (if b < 316600515 then (if b < 315671895 then 157 else 158) else (if b < 318092775 then 159 else 160)) else (if b < 323525475 then (if b < 322130655 then 161 else 162) else (if b < 323798475 then 163 else (if b < 323800785 then 164 else 165)))))) else (if b < 363083175 then (if b < 340478775 then (if b < 332357025 then (if b < 329176575 then (if b < 326651325 then 166 else 167) else (if b < 330425865 then 168 else 169)) else (if b < 337653225 then (if b < 333190935 then 170 else 171) else (if b < 340058565 then 172 else 173))) else (if b < 348187455 then (if b < 343768425 then (if b < 340915575 then 174 else 175) else (if b < 347016285 then 176 else 177)) else (if b < 355311495 then (if b < 354606525 then 178 else 179) else (if b < 356316345 then 180 else (if b < 358032675 then 181 else 182))))) else (if b < 375149775 then (if b < 367154865 then (if b < 364445235 then (if b < 363606705 then 183 else 184) else (if b < 366591225 then 185 else 186)) else (if b < 371901915 then (if b < 371559825 then 187 else 188) else (if b < 374666985 then 189 else 190))) else (if b < 382862025 then (if b < 380036475 then (if b < 375283755 then 191 else 192) else (if b < 380703015 then 193 else 194)) else (if b < 383412645 then (if b < 382962195 then 195 else 196) else (if b < 383708325 then 197 else (if b < 386561175 then 198 else 199))))))) else (if b < 470120805 then (if b < 429476355 then (if b < 403678275 then (if b < 396960795 then (if b < 391338675 then (if b < 391257405 then 200 else 201) else (if b < 395119725 then 202 else 203)) else (if b < 399815325 then (if b < 396989775 then 204 else 205) else (if b < 400825425 then 206 else 207))) else (if b < 417942525 then (if b < 413943075 then (if b < 405082755 then 208 else 209) else (if b < 415928205 then 210 else 211)) else (if b < 424057095 then (if b < 421347465 then 212 else 213) else (if b < 424438245 then 214 else 215)))) else (if b < 443618175 then (if b < 437912475 then (if b < 432733455 then (if b < 429968385 then 216 else 217) else (if b < 433721925 then 218 else 219)) else (if b < 439373025 then (if b < 438263595 then 220 else 221) else (if b < 442198575 then 222 else 223))) else (if b < 452176725 then (if b < 447849675 then (if b < 446471025 then 224 else 225) else (if b < 448443765 then 226 else 227)) else (if b < 457619085 then (if b < 456572655 then 228 else 229) else (if b < 465914295 then 230 else (if b < 467628525 then 231 else 232)))))) else (if b < 503528025 then (if b < 486378585 then (if b < 478249695 then (if b < 472830435 then (if b < 472146675 then 233 else 234) else (if b < 476105175 then 235 else 236)) else (if b < 480705225 then (if b < 479739645 then 237 else 238) else (if b < 482504715 then 239 else 240))) else (if b < 494969475 then (if b < 490232925 then (if b < 488034855 then 241 else 242) else (if b < 493058475 then 243 else 244)) else (if b < 497217105 then (if b < 496330065 then 245 else 246) else (if b < 497822325 then 247 else (if b < 498709575 then 248 else 249))))) else (if b < 518894145 then (if b < 512086575 then (if b < 507186225 then (if b < 505345995 then 250 else 251) else (if b < 507390345 then 252 else 253)) else (if b < 515685555 then (if b < 513474885 then 254 else 255) else (if b < 518488425 then 256 else 257))) else (if b < 527023035 then (if b < 523980765 then (if b < 523497975 then 258 else 259) else (if b < 526965075 then 260 else 261)) else (if b < 532056525 then (if b < 529510905 then 262 else 263) else (if b < 535441725 then 264 else (if b < 540615075 then 265 else 266)))))))))
private def cW := a9 dc ei 267
private def P (i : ℕ) := bc .Q 6 T.empty (dc i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rb : A P 0 4 :=
  C P 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem rF : A P 4 8 :=
  C P 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem s0 : A P 8 12 :=
  C P 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem na : A P 12 16 :=
  C P 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nC : A P 16 20 :=
  C P 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem nX : A P 20 24 :=
  C P 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oj : A P 24 28 :=
  C P 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oJ : A P 28 32 :=
  C P 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p4 : A P 32 36 :=
  C P 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p6 : A P 36 40 :=
  C P 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p7 : A P 40 44 :=
  C P 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p8 : A P 44 48 :=
  C P 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem p9 : A P 48 52 :=
  C P 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pc : A P 52 56 :=
  C P 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pe : A P 56 60 :=
  C P 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ph : A P 60 64 :=
  C P 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pj : A P 64 68 :=
  C P 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pk : A P 68 72 :=
  C P 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pl : A P 72 76 :=
  C P 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem po : A P 76 80 :=
  C P 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pq : A P 80 84 :=
  C P 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pv : A P 84 88 :=
  C P 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem pw : A P 88 92 :=
  C P 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem px : A P 92 96 :=
  C P 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem py : A P 96 100 :=
  C P 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jS : A P 100 104 :=
  C P 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jT : A P 104 108 :=
  C P 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jU : A P 108 112 :=
  C P 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jV : A P 112 116 :=
  C P 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jW : A P 116 120 :=
  C P 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jX : A P 120 124 :=
  C P 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jY : A P 124 128 :=
  C P 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jZ : A P 128 132 :=
  C P 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k0 : A P 132 136 :=
  C P 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k1 : A P 136 140 :=
  C P 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k2 : A P 140 144 :=
  C P 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k3 : A P 144 148 :=
  C P 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k4 : A P 148 152 :=
  C P 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k5 : A P 152 156 :=
  C P 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k6 : A P 156 160 :=
  C P 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k7 : A P 160 164 :=
  C P 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k8 : A P 164 168 :=
  C P 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem k9 : A P 168 172 :=
  C P 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ka : A P 172 176 :=
  C P 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kb : A P 176 180 :=
  C P 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kc : A P 180 184 :=
  C P 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kd : A P 184 188 :=
  C P 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ke : A P 188 192 :=
  C P 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kg : A P 192 196 :=
  C P 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kh : A P 196 200 :=
  C P 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ki : A P 200 204 :=
  C P 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kj : A P 204 208 :=
  C P 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kk : A P 208 212 :=
  C P 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kl : A P 212 216 :=
  C P 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem km : A P 216 220 :=
  C P 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kn : A P 220 224 :=
  C P 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ko : A P 224 228 :=
  C P 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kp : A P 228 232 :=
  C P 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kq : A P 232 236 :=
  C P 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kr : A P 236 240 :=
  C P 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ks : A P 240 244 :=
  C P 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kt : A P 244 248 :=
  C P 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ku : A P 248 252 :=
  C P 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kv : A P 252 256 :=
  C P 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kx : A P 256 260 :=
  C P 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ky : A P 260 264 :=
  C P 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kz : A P 264 267 :=
  C P 3 264 (by decide +kernel)
private theorem mT : A P 0 267 := (A.join (A.join (A.join (A.join (A.join (A.join rb rF) (A.join s0 na)) (A.join (A.join nC nX) (A.join oj oJ))) (A.join (A.join (A.join p4 p6) (A.join p7 p8)) (A.join (A.join p9 pc) (A.join pe ph)))) (A.join (A.join (A.join (A.join pj pk) (A.join pl po)) (A.join (A.join pq pv) (A.join pw px))) (A.join (A.join (A.join py jS) (A.join jT jU)) (A.join (A.join jV jW) (A.join jX (A.join jY jZ)))))) (A.join (A.join (A.join (A.join (A.join k0 k1) (A.join k2 k3)) (A.join (A.join k4 k5) (A.join k6 k7))) (A.join (A.join (A.join k8 k9) (A.join ka kb)) (A.join (A.join kc kd) (A.join ke (A.join kg kh))))) (A.join (A.join (A.join (A.join ki kj) (A.join kk kl)) (A.join (A.join km kn) (A.join ko kp))) (A.join (A.join (A.join kq kr) (A.join ks kt)) (A.join (A.join ku kv) (A.join kx (A.join ky kz)))))))
private theorem iJ : ∀ d t l b, cW d t l b = true → ay .Q 6 T.empty d t l b=true :=
  bD _ _ dc ei 267 mT
private def tq : Array ℕ := #[0x50c1fc00e8089, 0x50d48c00e8068, 0x51525c00e8067, 0x51d34400e8088, 0x52566c00e8088, 0x52b0fc00e8046, 0x52d15400e8088, 0x539e2c00e8087, 0x5414c400e8088, 0x54420c00e8088, 0x54621c00e8047, 0x54b22c00e8087, 0x54c14400e8088, 0x55077c00e8089, 0x55127400e8088, 0x55b2c400e8067, 0x55fdac00e8088, 0x563a9c00e8047, 0x565b6c00e8068, 0x567b9400e8089, 0x5686bc00e8087, 0x57017400e8088, 0x570fe400e8046, 0x57237c00e8088, 0x578c1c00e8089, 0x586b3c00e8066, 0x58c44c00e8068, 0x58f76400e8088]
private def dd (i : ℕ) : ℕ :=
  let j := i/32
  (tq)[i%32]?.getD 0
private def ej (b : ℕ) : ℕ := (if b < 1393821 then (if b < 1369995 then (if b < 1340625 then (if b < 1324323 then 0 else (if b < 1332375 then 1 else 2)) else (if b < 1354815 then (if b < 1349019 then 3 else 4) else (if b < 1356885 then 5 else 6))) else (if b < 1382535 then (if b < 1377585 then 7 else (if b < 1380483 then 8 else 9)) else (if b < 1388625 then (if b < 1387659 then 10 else 11) else (if b < 1393119 then 12 else 13)))) else (if b < 1425501 then (if b < 1412775 then (if b < 1404081 then 14 else (if b < 1408875 then 15 else 16)) else (if b < 1416933 then (if b < 1414875 then 17 else 18) else (if b < 1417647 then 19 else 20))) else (if b < 1434375 then (if b < 1426425 then 21 else (if b < 1427679 then 22 else 23)) else (if b < 1454355 then (if b < 1448655 then 24 else 25) else (if b < 1457625 then 26 else 27)))))
private def e5 := a9 dd ej 28
private def ah (i : ℕ) := bc .Q 6 cW (dd i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem sM : A ah 0 2 :=
  C ah 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tb : A ah 2 4 :=
  C ah 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tl : A ah 4 6 :=
  C ah 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tn : A ah 6 8 :=
  C ah 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tp : A ah 8 10 :=
  C ah 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qZ : A ah 10 12 :=
  C ah 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r0 : A ah 12 14 :=
  C ah 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r2 : A ah 14 16 :=
  C ah 2 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r3 : A ah 16 18 :=
  C ah 2 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r4 : A ah 18 20 :=
  C ah 2 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r5 : A ah 20 22 :=
  C ah 2 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r6 : A ah 22 24 :=
  C ah 2 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r7 : A ah 24 26 :=
  C ah 2 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem r8 : A ah 26 28 :=
  C ah 2 26 (by decide +kernel)
private theorem qY : A ah 0 28 := (A.join (A.join (A.join sM (A.join tb tl)) (A.join (A.join tn tp) (A.join qZ r0))) (A.join (A.join r2 (A.join r3 r4)) (A.join (A.join r5 r6) (A.join r7 r8))))
private theorem jz : ∀ d t l b, e5 d t l b = true → ay .Q 6 T.empty d t l b=true :=
  bD _ _ dd ej 28 (fun k h₀ h₁ => T.cX _ _ _ cW iJ _ _ _ _ (qY k h₀ h₁))
private def aO (d t b : ℕ) := e5 d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cU : bs 1323135 1461915 aO N 12 384 1=true := by decide +kernel
def jt := fp 1323135 1461915 aO (fun d t b => jz d t 29 b) cU
end D.aE
theorem fx : OMA.bW.H1 := by
  intro q m hm cases div lo hi good
  apply D.aE.jt m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
section
section
namespace D
end D
end
section
namespace D.a0
end D.a0
end
section
namespace D.V
open a0 (aj aq)
end D.V
end
section
namespace D
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
end D
end
section
namespace D.aS
open V (W al)
theorem eH {n r ao mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (a3 : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (cO : ∀ q : ℕ, q.Prime → q ≤ ao → q ∣ mask)
    (small : n < (ao+1)^2 * r^(W n.divisors.card - 2))
    (a9 : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := c8 hn hr a3 three
  have av : p ≤ ao := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(W n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : ao+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (cO p hp av)
  have a2 : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd a2 ((Nat.dvd_mod_iff a2).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff a2).mp (pg.trans a9))
end D.aS
end
section
namespace D.au
end D.au
end
section
namespace D.S
end D.S
namespace D.S.aX
end D.S.aX
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
end
section
namespace D.aI
end D.aI
end
section
namespace D.a5
open V
private theorem eV {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    b8 n (11^(W n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [b8]
    split
    · rename_i hsmall
      have a2 := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact aS.eH hn (by decide : 0<11) hr a2.1 a2.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])
theorem c9 {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,a2⟩ := au.cx hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := ar u 11 (by omega) a2
    have low := c.ax (by decide : 0<11) (al _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,eV (by omega) a2 div bU cz,Bool.and_false]
    · have a3 : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [a3]
private theorem dt {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : aB m K is=false := by
  simp only [aB,List.any_eq_false]
  intro i a2 yes
  simp [c9 (by omega : m+i≠0) (h i (hi i a2))] at yes
theorem xt {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : aU m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [aU,dt hm h _ hi,b4 h]
theorem eO {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : Q l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [Q,dt hl h _ hi,c9 (by omega : l≠0) start,b4 h]
theorem eJ {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : Q l K=false := by
  have common : aB l K [5,4,3,2,1]=false := by
    simp only [aB,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have a2 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [c9 (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [Q,common,c9 (by omega : l+7≠0) last,b4 h]
end D.a5
end
section
namespace D.Z
end D.Z
end
section
namespace D.a0
end D.a0
end
section
namespace D.aJ
end D.aJ
end
section
namespace D.aF
open a0
end D.aF
end
section
namespace D.V
end D.V
end
section
namespace D.T
open V
end D.T
end
section
namespace D.a7
open Z
end D.a7
end
section
namespace D.a7
open a0
end D.a7
end
namespace D.aD
open a7 OMA.S_oeis_a340230
def bm (L U : ℕ) (aL : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(V.W t) ≤ B
    then aL d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then bm L U aL ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
theorem fe (L U : ℕ) (aL : ℕ → ℕ → ℕ → Bool)
    (b3 : ∀ d t b, aL d t b = true → ay .Q 6 T.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (av : n.divisors.card=t)
    (a3 : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : bm L U aL ps d t b=true) :
    a5.Q (b*n-6) 6=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := ar n 29 pn.ne' (by
      intro p hp hd
      simpa using (a3 p hp hd))
    rw [av] at c
    have pow_le := c.ax (by decide) (V.al t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have da : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have br : aL d t b = true := by simpa [bm,l,u,da,small] using ok
    exact T.ck (Z.bound .Q) (Z.allowed .Q)
      (X .Q 6) d t 29 n b pb c (by simpa [Z.bound] using size)
      (by rfl) (b3 d t b br)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have b2 : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,av,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have a2 : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [bK pn hp dp.1, Nat.mul_assoc]
    have c2 : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (bR (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have c1 : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt c1
      simp [List.mem_range]; omega
    simp only [bm,if_neg c2,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 b2 pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v c0 hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases a3 v c0 hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (a2 ▸ lower) (a2 ▸ upper) (a2 ▸ three) next
    simpa only [eq] using a
private theorem dz (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key N q) (hi : key N q < U)
    (aL : ℕ → ℕ → ℕ → Bool) (a2 : ∀ d t b, aL d t b=true →
       ay .Q 6 T.empty d t 29 b = true)
    (checked : bm L U aL N 12 384 1=true) :
    a5.Q (q-6) 6=true := by
  have pp : ∀ p∈N, Nat.Prime p := by decide
  have a3 : ∀ p, p.Prime → p∣q → p∈N ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈N := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key N q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using fe L U aL a2 N 12 384 1 q (by decide) pp pos (by decide)
    ht a3 (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem f9 (L U : ℕ) (aL : ℕ → ℕ → ℕ → Bool)
    (a2 : ∀ d t b, aL d t b=true → ay .Q 6 T.empty d t 29 b=true)
    (checked : bm L U aL N 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key N (m+6) ∧ key N (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key N (m+5) ∧ key N (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := dz (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ a2 checked
    simp [a5.eO pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := dz (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ a2 checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [a5.eJ h'] at r
    exact Bool.noConfusion r
end D.aD
namespace D.aE
open a7 a0 aD
private def kM : Array ℕ := #[0xa1b9e3c00f0026, 0xa2e933400f0026, 0xa471b8400f0026, 0xa782c2400f0025, 0xa8d5c0c00f0026, 0xace13140100026, 0xae256bc0100026, 0xafc902c0100026, 0xb31030c0100025, 0xb47a9040100026, 0xce5719c0130026, 0xcfda1540130026, 0xd1cee240130026, 0xd5b87c40130025, 0xd768fec0130026, 0xe4a5b4c0150026, 0xe6528640150026, 0xe87d7740150026, 0xecd35940150025, 0xeeb29dc0150026, 0xefcd0240160026, 0xf18ebec0160026, 0xf3d4c1c0160026, 0xf860c7c0160025, 0xfa576d40160026, 0x1061b9d40180026, 0x108072fc0180026, 0x10a8356c0180026, 0x10f7ba4c0180025, 0x111a10c40180026, 0x1279185c01b0026, 0x129bbd9401b0026]
private def kO : Array ℕ := #[0x12c8936401b0026, 0x13223f0401b0025, 0x1348f7ac01b0026, 0x149076e401e0026, 0x14b7082c01e0026, 0x14e8f15c01e0026, 0x1542ebbc01f0026, 0x154cc3bc01e0025, 0x156acbb401f0026, 0x1577de9401e0026, 0x159e660401f0026, 0x16059aa401f0025, 0x16322b8c01f0026, 0x175a4a440220026, 0x1786164c0220026, 0x17bec3fc0220026, 0x18301f5c0220025, 0x186112740220026, 0x18bf33f40240026, 0x18ed9d5c0240026, 0x1929ad4c0240026, 0x1971a8cc0250026, 0x19a160e40250026, 0x19a1cd2c0240025, 0x19d5ac640240026, 0x19df21f40250026, 0x1a5aa4140250025, 0x1a8ff95c0250026, 0x1b8907540280026, 0x1bbcab7c0280026, 0x1bff7fec0280026, 0x1c8528cc0280025]
private def kQ : Array ℕ := #[0x1cbee0440280026, 0x1cedf10402a0026, 0x1d24328c02a0026, 0x1d6a693c02a0026, 0x1df6d69c02a0025, 0x1e337a3402a0026, 0x1f054f8c02d0026, 0x1f3f7d2402d0026, 0x1f8ac73402d0026, 0x20215b5402d0025, 0x2062611c02d0026, 0x21cf22ec0310026, 0x220e8b440310026, 0x226099d40310026, 0x2304b6f40310025, 0x23340c9c0330026, 0x234b94fc0310026, 0x237612540330026, 0x23cb83240330026, 0x23e681740340026, 0x2429d5dc0340026, 0x247664c40330025, 0x2480f7cc0340026, 0x24c02eec0330026, 0x252f3bac0340025, 0x254b6b240360026, 0x257a7be40340026, 0x25915cec0360026, 0x25ebe11c0360026, 0x25fddffc0370026, 0x264520740370026, 0x26a0e97c0360025]
private def kS : Array ℕ := #[0x26a155c40370026, 0x26ef15d40360026, 0x2759c0640370025, 0x2762c9ac0390026, 0x27a962cc0370026, 0x27aca7840390026, 0x280c3f140390026, 0x28cb6e340390025, 0x291dfcbc0390026, 0x2c43fb940400026, 0x2c97003c0400026, 0x2d026fac0400026, 0x2da8e5440420026, 0x2dd94e8c0400025, 0x2dfe874c0420026, 0x2e3617840400026, 0x2e6d58fc0420026, 0x2f4afc5c0420025, 0x2faab1740420026, 0x2fc043cc0450026, 0x3019d1e40450026, 0x3072b8a40460026, 0x308db6f40450026, 0x30cd956c0460026, 0x31432b9c0460026, 0x317581140450025, 0x31d9985c0450026, 0x322e57fc0460025, 0x3293e5540460026, 0x33ef00dc04b0026, 0x3450671404b0026, 0x34a175b404c0026]
private def kU : Array ℕ := #[0x34ce72e404b0026, 0x35042a9c04c0026, 0x3583e78c04c0026, 0x35ca8a8404b0025, 0x3637662c04b0026, 0x3683616c04c0025, 0x36b8d43c04f0026, 0x36f1b32404c0026, 0x371f753404f0026, 0x37a4458404f0026, 0x38ade62404f0025, 0x38d032c40520026, 0x39209a0c04f0026, 0x393abfcc0520026, 0x39c4a37c0520026, 0x3a351c740540026, 0x3aa246dc0540026, 0x3ad86adc0520025, 0x3b2f8ccc0540026, 0x3b4f80f40520026, 0x3c4a18ac0540025, 0x3c4c7afc0570026, 0x3cbd91740570026, 0x3cc41ae40540026, 0x3d4feac40570026, 0x3e63d98405a0026, 0x3e749d640570025, 0x3ed8dc0c05a0026, 0x3ef301cc0570026, 0x3f164e5c05b0026, 0x3f7048bc05a0026, 0x3f8c9f9405b0026]
private def kW : Array ℕ := #[0x4025bd6405b0026, 0x409f221c05a0025, 0x4121e8b405a0026, 0x4157f90405b0025, 0x41dc35ac05b0026, 0x429296940600026, 0x430f713c0600026, 0x43450b6c0610026, 0x43b104ac0600026, 0x43c334c40610026, 0x446679540610026, 0x44a9f51c0630026, 0x44f42b8c0600025, 0x452abbd40630026, 0x455c69f40640026, 0x457fb6840600026, 0x45ad02740610025, 0x45d162a40630026, 0x45de7f5c0640026, 0x463a037c0610026, 0x4686d74c0640026, 0x471eb0440630025, 0x47ae9d6c0630026, 0x47d7872c0640025, 0x4868ea640640026, 0x498b270406a0026, 0x4a15148c06a0026, 0x4ac7933c06a0026, 0x4c2c909c06a0025, 0x4cc6b83406a0026, 0x4db9e4140700026, 0x4e4ba9bc0700026]
private def kY : Array ℕ := #[0x4f084f2c0700026, 0x4f1ecdc40720026, 0x4fb330cc0720026, 0x4fd1429c0730026, 0x5066f4540730026, 0x5073387c0720026, 0x50819a0c0700025, 0x512486040700026, 0x5128ad240730026, 0x51362c4c0750026, 0x51ce7b640750026, 0x51f347dc0720025, 0x529396740750026, 0x52991ff40720026, 0x52ac1ec40730025, 0x534d8ad40780026, 0x53536cec0730026, 0x53e9c5fc0780026, 0x53ffffac0790026, 0x541dcc940750025, 0x549d89840790026, 0x54b3f46c0780026, 0x54c806dc0750026, 0x556969140790026, 0x5648514c0780025, 0x56f6edc40780026, 0x570128340790025, 0x577c47e407e0026, 0x57b13abc0790026, 0x58205b2c07e0026, 0x58f4b05c07e0026, 0x5993a66c0810026]
private def l0 : Array ℕ := #[0x5a3ba5c40810026, 0x5a9d5abc07e0025, 0x5b150e540810026, 0x5b54bb9407e0026, 0x5bab04f40840026, 0x5c56f05c0840026, 0x5cc7df740810025, 0x5d356c4c0840026, 0x5d83a27c0810026, 0x5dc2637c0870026, 0x5e723af40870026, 0x5e74d8540880026, 0x5ef2642c0840025, 0x5f25fe7c0880026, 0x5f55ca440870026, 0x5fb289640840026, 0x600b3eec0880026, 0x608c36dc08b0026, 0x611ce8e40870025, 0x6141491408b0026, 0x61d5bfcc0880025, 0x61e1704c0870026, 0x61f1208c08d0026, 0x622b9ce408b0026, 0x629bbd440880026, 0x62a3956408e0026, 0x62a8d02408d0026, 0x635c93ac08e0026, 0x6396863408d0026, 0x6400448408b0025, 0x644bfadc08e0026, 0x64caa42c08b0026]
private def l2 : Array ℕ := #[0x6571f25408d0025, 0x661fdd9c0930026, 0x662ac93c08e0025, 0x663f3e1c08d0026, 0x66df65540930026, 0x66f98b1408e0026, 0x67d742240930026, 0x69c6fbc40930025, 0x6a9d0bec0930026, 0x6b010f8409a0026, 0x6bc9be0c09a0026, 0x6c65f93409c0026, 0x6ccd72bc09a0026, 0x6d186e0c09d0026, 0x6d31451c09c0026, 0x6de508a409d0026, 0x6e385c0c09c0026, 0x6e7d57bc09f0026, 0x6ed4dc1c09a0025, 0x6eedd0b409d0026, 0x6f4c8fb409f0026, 0x6fb526b409a0026, 0x704689ec09c0025, 0x7058ba0409f0026, 0x70ff60d409d0025, 0x7129c0a409c0026, 0x71e40d9c09d0026, 0x72710ea409f0025, 0x7358a78c09f0026, 0x735e89a40a60026, 0x7436e86c0a60026, 0x754eea9c0a60026]
private def sn : Array ℕ := #[0x7575e82c0a90026, 0x765233040a90026, 0x776f48940a90026, 0x777eeefc0a60025, 0x7870c2540a60026, 0x78f230640ae0026, 0x79a4a53c0af0026, 0x79a973b40a90025, 0x79d504ac0ae0026, 0x7a88c8340af0026, 0x7a9fa93c0a90026, 0x7afa8fdc0ae0026, 0x7b098eec0b10026, 0x7bb004840af0026, 0x7bf04f440b10026, 0x7d1aedd40b10026, 0x7d20ed740b40026, 0x7d45a63c0ae0025, 0x7dfe7d240af0025, 0x7e0b99dc0b40026, 0x7e432a140ae0026, 0x7efd770c0af0026, 0x7f3b4bcc0b40026, 0x7f702af40b10025, 0x7feac0d40b80026, 0x807210fc0b10026, 0x80daa7fc0b80026, 0x819aafac0b40025, 0x82021f5c0bb0026, 0x82111e6c0b80026, 0x82a0f7e40b40026, 0x82f5f2940bb0026]
private def s8 : Array ℕ := #[0x84317c640bb0026, 0x847e0b4c0b80025, 0x858a2bc40b80026]
private def d1 (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then kM else kO) else (if j < 3 then kQ else (if j < 4 then kS else kU))) else (if j < 8 then (if j < 6 then kW else (if j < 7 then kY else l0)) else (if j < 9 then l2 else (if j < 10 then sn else s8)))))[i%32]?.getD 0
private def e6 (b : ℕ) : ℕ := (if b < 271042695 then (if b < 148038975 then (if b < 89830125 then (if b < 62862345 then (if b < 54090855 then (if b < 45319365 then (if b < 43108065 then (if b < 42706125 then 0 else 1) else (if b < 43911945 then 2 else (if b < 44259075 then 3 else 4))) else (if b < 46081035 then (if b < 45651375 then 5 else 6) else (if b < 46940355 then 7 else (if b < 47311425 then 8 else 9)))) else (if b < 59938515 then (if b < 54999945 then (if b < 54487125 then 10 else 11) else (if b < 56025585 then 12 else (if b < 56468475 then 13 else 14))) else (if b < 60945885 then (if b < 60377625 then 15 else 16) else (if b < 62082405 then 17 else (if b < 62573175 then 18 else 19))))) else (if b < 77481495 then (if b < 68710005 then (if b < 63918855 then (if b < 63322875 then 20 else 21) else (if b < 65110815 then 22 else (if b < 65625525 then 23 else 24))) else (if b < 69864795 then (if b < 69213375 then 25 else 26) else (if b < 71167635 then 27 else (if b < 71730225 then 28 else 29)))) else (if b < 86252985 then (if b < 78783705 then (if b < 78049125 then 30 else 31) else (if b < 80252865 then 32 else (if b < 80887275 then 33 else 34))) else (if b < 87702615 then (if b < 86884875 then 35 else 36) else (if b < 89176815 then 37 else (if b < 89338095 then 38 else 39)))))) else (if b < 115491285 then (if b < 103795965 then (if b < 97948305 then (if b < 90675585 then (if b < 90044325 then 40 else 41) else (if b < 92366505 then 42 else (if b < 93096675 then 43 else 44))) else (if b < 99594495 then (if b < 98665875 then 45 else 46) else (if b < 101451735 then 47 else (if b < 102253725 then 48 else 49)))) else (if b < 107508555 then (if b < 105540435 then (if b < 104556375 then 50 else 51) else (if b < 106719795 then 52 else (if b < 107501625 then 53 else 54))) else (if b < 108513405 then (if b < 108358425 then 55 else 56) else (if b < 110536965 then 57 else (if b < 111410775 then 58 else 59))))) else (if b < 130110435 then (if b < 121338945 then (if b < 117432315 then (if b < 116337375 then 60 else 61) else (if b < 119622195 then 62 else (if b < 120567825 then 63 else 64))) else (if b < 123378255 then (if b < 122227875 then 65 else 66) else (if b < 125679015 then 67 else (if b < 126672525 then 68 else 69)))) else (if b < 141805755 then (if b < 132297165 then (if b < 131063625 then 70 else 71) else (if b < 134764245 then 72 else (if b < 135829575 then 73 else 74))) else (if b < 144189045 then (if b < 142844625 then 75 else 76) else (if b < 146877885 then 77 else (if b < 147653415 then 78 else 79))))))) else (if b < 206621415 then (if b < 166353075 then (if b < 157196025 then (if b < 152934705 then (if b < 150134985 then (if b < 148735125 then 80 else 81) else (if b < 150577245 then 82 else (if b < 151680375 then 83 else 84))) else (if b < 154143675 then (if b < 153107955 then 85 else 86) else (if b < 155963115 then 87 else (if b < 156424905 then 88 else 89)))) else (if b < 162019935 then (if b < 159053895 then (if b < 157570875 then 90 else 91) else (if b < 159348735 then 92 else (if b < 160516125 then 93 else 94))) else (if b < 163300725 then (if b < 162026865 then 95 else 96) else (if b < 165048345 then 97 else (if b < 165196395 then 98 else 99))))) else (if b < 192913875 then (if b < 185663205 then (if b < 167972805 then (if b < 166406625 then 100 else 101) else (if b < 171105165 then 102 else (if b < 172457775 then 103 else 104))) else (if b < 188783595 then (if b < 187023375 then 105 else 106) else (if b < 191510865 then 107 else (if b < 192304035 then 108 else 109)))) else (if b < 200282355 then (if b < 194729535 then (if b < 193824225 then 110 else 111) else (if b < 198360855 then 112 else (if b < 199928925 then 113 else 114))) else (if b < 203206185 then (if b < 201749625 then 115 else 116) else (if b < 203648445 then 117 else (if b < 204694875 then 118 else 119)))))) else (if b < 239609475 then (if b < 224459235 then (if b < 217825335 then (if b < 209085975 then (if b < 207446085 then 120 else 121) else (if b < 210474495 then 122 else (if b < 212138325 then 123 else 124))) else (if b < 220749165 then (if b < 219421125 then 125 else 126) else (if b < 221486265 then 127 else (if b < 222366375 then 128 else 129)))) else (if b < 230452425 then (if b < 227400075 then (if b < 225616545 then 130 else 131) else (if b < 228644955 then 132 else (if b < 229520655 then 133 else 134))) else (if b < 233378145 then (if b < 231202125 then 135 else 136) else (if b < 237730185 then 137 else (if b < 238292145 then 138 else 139))))) else (if b < 254764125 then (if b < 246815415 then (if b < 242297055 then (if b < 240037875 then 140 else 141) else (if b < 244139805 then 142 else (if b < 245928375 then 143 else 144))) else (if b < 248766525 then (if b < 248242995 then 145 else 146) else (if b < 252872235 then 147 else (if b < 252911295 then 148 else 149)))) else (if b < 263599875 then (if b < 257161905 then (if b < 254871225 then 150 else 151) else (if b < 261682785 then 152 else (if b < 261957465 then 153 else 154))) else (if b < 266080815 then (if b < 264028275 then 155 else (if b < 264606615 then 156 else 157)) else (if b < 266545125 then 158 else (if b < 269053785 then 159 else 160)))))))) else (if b < 407321145 then (if b < 340626195 then (if b < 298298385 then (if b < 287997255 then (if b < 281271375 then (if b < 274071105 then (if b < 273185325 then 161 else 162) else (if b < 276237675 then 163 else (if b < 279225765 then 164 else 165))) else (if b < 283918635 then (if b < 282149595 then 166 else 167) else (if b < 284216625 then 168 else (if b < 286891605 then 169 else 170)))) else (if b < 292241565 then (if b < 290107125 then (if b < 289213155 then 171 else 172) else (if b < 290921085 then 173 else (if b < 291499425 then 174 else 175))) else (if b < 293052375 then (if b < 292837545 then 176 else 177) else (if b < 294551775 then 178 else (if b < 295810515 then 179 else 180))))) else (if b < 328395375 then (if b < 310723875 then (if b < 301326795 then (if b < 300656475 then 181 else 182) else (if b < 303708825 then 183 else (if b < 308464065 then 184 else 185))) else (if b < 319497255 then (if b < 313648335 then 186 else 187) else (if b < 322022925 then 188 else (if b < 326007045 then 189 else 190)))) else (if b < 337231125 then (if b < 331854705 then (if b < 331486155 then 191 else 192) else (if b < 334285875 then 193 else (if b < 334778535 then 194 else 195))) else (if b < 337667715 then (if b < 337432095 then 196 else 197) else (if b < 340337025 then 198 else (if b < 340405065 then 199 else 200)))))) else (if b < 369628875 then (if b < 352809765 then (if b < 346752945 then (if b < 343724535 then (if b < 343121625 then 201 else 202) else (if b < 346351005 then 203 else (if b < 346441725 then 204 else 205))) else (if b < 349494075 then (if b < 349397685 then 206 else 207) else (if b < 351957375 then 208 else (if b < 352321515 then 209 else 210)))) else (if b < 361894995 then (if b < 355269915 then (if b < 354902625 then 211 else 212) else (if b < 355598775 then 213 else (if b < 358242885 then 214 else 215))) else (if b < 364923405 then (if b < 364755825 then 216 else 217) else (if b < 366940665 then 218 else (if b < 367808175 then 219 else 220))))) else (if b < 390945555 then (if b < 382026645 then (if b < 375712155 then (if b < 373107735 then 221 else 222) else (if b < 378464625 then 223 else (if b < 380065455 then 224 else 225))) else (if b < 384483645 then (if b < 383069925 then 226 else 227) else (if b < 387300375 then 228 else (if b < 389150685 then 229 else 230)))) else (if b < 398235915 then (if b < 393255135 then (if b < 392226975 then 231 else 232) else (if b < 396136125 then 233 else (if b < 396178965 then 234 else 235))) else (if b < 401384025 then (if b < 399081375 then 236 else (if b < 399864465 then 237 else 238)) else (if b < 402837435 then 239 else (if b < 404950455 then 240 else 241))))))) else (if b < 477692775 then (if b < 435540105 then (if b < 417702285 then (if b < 411756345 then (if b < 410349555 then (if b < 407917125 then 242 else 243) else (if b < 410541075 then 244 else (if b < 410798115 then 245 else 246))) else (if b < 413721945 then (if b < 413593425 then 247 else 248) else (if b < 413807625 then 249 else (if b < 416752875 then 250 else 251)))) else (if b < 428341095 then (if b < 420675255 then (if b < 419434785 then 252 else 253) else (if b < 422750475 then 254 else (if b < 425491605 then 255 else 256))) else (if b < 428855175 then (if b < 428520015 then 257 else 258) else (if b < 431479125 then 259 else (if b < 431907525 then 260 else 261))))) else (if b < 462296835 then (if b < 454655565 then (if b < 447169275 then (if b < 443662065 then 262 else 263) else (if b < 448807905 then 264 else (if b < 452095875 then 265 else 266))) else (if b < 457579395 then (if b < 456350895 then 267 else 268) else (if b < 457986375 then 269 else (if b < 460931625 then 270 else 271)))) else (if b < 468535725 then (if b < 464860935 then (if b < 463427055 then 272 else 273) else (if b < 465269805 then 274 else (if b < 466822125 then 275 else 276))) else (if b < 471215745 then (if b < 470917755 then 277 else 278) else (if b < 473946165 then 279 else (if b < 474640425 then 280 else 281)))))) else (if b < 519836625 then (if b < 505163925 then (if b < 492026535 then (if b < 483797475 then (if b < 480002985 then 282 else 283) else (if b < 483893865 then 284 else (if b < 487438875 then 285 else 286))) else (if b < 496274625 then (if b < 492665355 then 287 else 288) else (if b < 500945445 then 289 else (if b < 501201855 then 290 else 291)))) else (if b < 513946125 then (if b < 510208335 then (if b < 507284505 then 292 else 293) else (if b < 510287085 then 294 else (if b < 511000875 then 295 else 296))) else (if b < 515810295 then (if b < 514320975 then 297 else 298) else (if b < 516055995 then 299 else (if b < 518783265 then 300 else 301))))) else (if b < 536522805 then (if b < 528672375 then (if b < 524827485 then (if b < 524729205 then 302 else 303) else (if b < 525429135 then 304 else (if b < 528457545 then 305 else 306))) else (if b < 532635075 then (if b < 529582725 then 307 else 308) else (if b < 533648115 then 309 else (if b < 534514365 then 310 else 311)))) else (if b < 545539995 then (if b < 540453375 then (if b < 538739775 then 312 else 313) else (if b < 543599595 then 314 else (if b < 545294295 then 315 else 316))) else (if b < 554458905 then (if b < 547896825 then 317 else (if b < 549289125 then 318 else 319)) else (if b < 555713235 then 320 else (if b < 560106225 then 321 else 322)))))))))
private def cR := a9 d1 e6 323
private def I (i : ℕ) := bc .Q 6 T.empty (d1 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jQ : A I 0 4 :=
  C I 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kI : A I 4 8 :=
  C I 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kK : A I 8 12 :=
  C I 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iK : A I 12 16 :=
  C I 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iM : A I 16 20 :=
  C I 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iO : A I 20 24 :=
  C I 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iQ : A I 24 28 :=
  C I 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iS : A I 28 32 :=
  C I 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iU : A I 32 36 :=
  C I 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iW : A I 36 40 :=
  C I 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iY : A I 40 44 :=
  C I 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j0 : A I 44 48 :=
  C I 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j2 : A I 48 52 :=
  C I 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j4 : A I 52 56 :=
  C I 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j6 : A I 56 60 :=
  C I 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j8 : A I 60 64 :=
  C I 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ja : A I 64 68 :=
  C I 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jc : A I 68 72 :=
  C I 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem je : A I 72 76 :=
  C I 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jg : A I 76 80 :=
  C I 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ji : A I 80 84 :=
  C I 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jk : A I 84 88 :=
  C I 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jm : A I 88 92 :=
  C I 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jo : A I 92 96 :=
  C I 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jr : A I 96 100 :=
  C I 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem g6 : A I 100 104 :=
  C I 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem g8 : A I 104 108 :=
  C I 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ga : A I 108 112 :=
  C I 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gd : A I 112 116 :=
  C I 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gg : A I 116 120 :=
  C I 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gj : A I 120 124 :=
  C I 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gl : A I 124 128 :=
  C I 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gq : A I 128 132 :=
  C I 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gs : A I 132 136 :=
  C I 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gv : A I 136 140 :=
  C I 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gx : A I 140 144 :=
  C I 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gz : A I 144 148 :=
  C I 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gB : A I 148 152 :=
  C I 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gD : A I 152 156 :=
  C I 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gF : A I 156 160 :=
  C I 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gH : A I 160 164 :=
  C I 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gJ : A I 164 168 :=
  C I 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gL : A I 168 172 :=
  C I 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gN : A I 172 176 :=
  C I 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gP : A I 176 180 :=
  C I 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gR : A I 180 184 :=
  C I 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gT : A I 184 188 :=
  C I 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gV : A I 188 192 :=
  C I 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gX : A I 192 196 :=
  C I 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gZ : A I 196 200 :=
  C I 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem h6 : A I 200 204 :=
  C I 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem h9 : A I 204 208 :=
  C I 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hC : A I 208 212 :=
  C I 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hF : A I 212 216 :=
  C I 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hJ : A I 216 220 :=
  C I 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hN : A I 220 224 :=
  C I 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hQ : A I 224 228 :=
  C I 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hS : A I 228 232 :=
  C I 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hU : A I 232 236 :=
  C I 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hX : A I 236 240 :=
  C I 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hZ : A I 240 244 :=
  C I 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i1 : A I 244 248 :=
  C I 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i3 : A I 248 252 :=
  C I 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i5 : A I 252 256 :=
  C I 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i7 : A I 256 260 :=
  C I 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i9 : A I 260 264 :=
  C I 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ib : A I 264 268 :=
  C I 4 264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kA : A I 268 272 :=
  C I 4 268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kB : A I 272 276 :=
  C I 4 272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kC : A I 276 280 :=
  C I 4 276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kD : A I 280 284 :=
  C I 4 280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kE : A I 284 288 :=
  C I 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kF : A I 288 292 :=
  C I 4 288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kG : A I 292 296 :=
  C I 4 292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kH : A I 296 300 :=
  C I 4 296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oO : A I 300 304 :=
  C I 4 300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oQ : A I 304 308 :=
  C I 4 304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oS : A I 308 312 :=
  C I 4 308 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oU : A I 312 316 :=
  C I 4 312 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oW : A I 316 320 :=
  C I 4 316 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem oY : A I 320 323 :=
  C I 3 320 (by decide +kernel)
private theorem iH : A I 0 323 := (A.join (A.join (A.join (A.join (A.join (A.join jQ kI) (A.join kK (A.join iK iM))) (A.join (A.join iO iQ) (A.join iS (A.join iU iW)))) (A.join (A.join (A.join iY j0) (A.join j2 (A.join j4 j6))) (A.join (A.join j8 ja) (A.join jc (A.join je jg))))) (A.join (A.join (A.join (A.join ji jk) (A.join jm (A.join jo jr))) (A.join (A.join g6 g8) (A.join ga (A.join gd gg)))) (A.join (A.join (A.join gj gl) (A.join gq (A.join gs gv))) (A.join (A.join gx gz) (A.join gB (A.join gD gF)))))) (A.join (A.join (A.join (A.join (A.join gH gJ) (A.join gL (A.join gN gP))) (A.join (A.join gR gT) (A.join gV (A.join gX gZ)))) (A.join (A.join (A.join h6 h9) (A.join hC (A.join hF hJ))) (A.join (A.join hN hQ) (A.join hS (A.join hU hX))))) (A.join (A.join (A.join (A.join hZ i1) (A.join i3 (A.join i5 i7))) (A.join (A.join i9 ib) (A.join kA (A.join kB kC)))) (A.join (A.join (A.join kD kE) (A.join kF (A.join kG kH))) (A.join (A.join oO (A.join oQ oS)) (A.join oU (A.join oW oY)))))))
private theorem fW : ∀ d t l b, cR d t l b = true → ay .Q 6 T.empty d t l b=true :=
  bD _ _ d1 e6 323 iH
private def mR : Array ℕ := #[0x593a6c00e8047, 0x59e1c400e8047, 0x59f4e400e8088, 0x5a04ec00e8068, 0x5a837c00e8089, 0x5a911400e8087, 0x5aba5400e8047, 0x5ac0e400e8088, 0x5ae39400e8088, 0x5b647c00e8089, 0x5b7e8c00e8087, 0x5c1ffc00e8088, 0x5c244c00e8067, 0x5c6b7400e8046, 0x5ced6400e8088, 0x5d083400e8087, 0x5d267c00e8047, 0x5db78400e8087, 0x5de4cc00e8067, 0x5e752c00e8088, 0x5ea90400e8087, 0x5f70e400e8068, 0x5f86d400e8089, 0x5fc7cc00e8088, 0x601b8400e8067, 0x60a83c00e8089, 0x60f5ac00e8087]
private def d5 (i : ℕ) : ℕ :=
  let j := i/32
  (mR)[i%32]?.getD 0
private def e9 (b : ℕ) : ℕ := (if b < 1514205 then (if b < 1486485 then (if b < 1474875 then (if b < 1472625 then 0 else (if b < 1473849 then 1 else 2)) else (if b < 1482975 then 3 else (if b < 1483845 then 4 else 5))) else (if b < 1497375 then (if b < 1486905 then 6 else (if b < 1489125 then 7 else 8)) else (if b < 1509375 then (if b < 1499043 then 9 else 10) else (if b < 1509651 then 11 else 12)))) else (if b < 1550913 then (if b < 1526175 then (if b < 1522521 then 13 else (if b < 1524237 then 14 else 15)) else (if b < 1538355 then (if b < 1535457 then 16 else 17) else (if b < 1547595 then 18 else 19))) else (if b < 1569267 then (if b < 1563705 then 20 else (if b < 1565109 then 21 else 22)) else (if b < 1583631 then (if b < 1574625 then 23 else 24) else (if b < 1588587 then 25 else 26)))))
private def dQ := a9 d5 e9 27
private def ag (i : ℕ) := bc .Q 6 cR (d5 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mG : A ag 0 2 :=
  C ag 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mI : A ag 2 4 :=
  C ag 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mK : A ag 4 6 :=
  C ag 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mM : A ag 6 8 :=
  C ag 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mO : A ag 8 10 :=
  C ag 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jA : A ag 10 12 :=
  C ag 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jC : A ag 12 14 :=
  C ag 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jE : A ag 14 16 :=
  C ag 2 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jG : A ag 16 18 :=
  C ag 2 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jH : A ag 18 20 :=
  C ag 2 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jI : A ag 20 22 :=
  C ag 2 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jJ : A ag 22 24 :=
  C ag 2 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jK : A ag 24 26 :=
  C ag 2 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jL : A ag 26 27 :=
  C ag 1 26 (by decide +kernel)
private theorem jx : A ag 0 27 := (A.join (A.join (A.join mG (A.join mI mK)) (A.join (A.join mM mO) (A.join jA jC))) (A.join (A.join jE (A.join jG jH)) (A.join (A.join jI jJ) (A.join jK jL))))
private theorem g4 : ∀ d t l b, dQ d t l b = true → ay .Q 6 T.empty d t l b=true :=
  bD _ _ d5 e9 27 (fun k h₀ h₁ => T.cX _ _ _ cR fW _ _ _ _ (jx k h₀ h₁))
private def aL (d t b : ℕ) := dQ d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cO : bm 1461915 1590435 aL N 12 384 1=true := by decide +kernel
def fZ := f9 1461915 1590435 aL (fun d t b => g4 d t 29 b) cO
end D.aE
theorem fA : OMA.bW.H2 := by
  intro q m hm cases div lo hi good
  apply D.aE.fZ m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
section
section
namespace D
end D
end
section
namespace D.a0
end D.a0
end
section
namespace D.V
open a0 (aj aq)
end D.V
end
section
namespace D
instance (b mask : ℕ) : Decidable (Covers b mask) := inferInstanceAs
  (Decidable (∀ p : Fin b, p.val.Prime → p.val ∣ mask))
end D
end
section
namespace D.aS
open V (W al)
theorem eI {n r ao mask : ℕ} (hn : n ≠ 0) (hr : 0 < r)
    (a3 : ∀ q : ℕ, q.Prime → q ∣ n → r ≤ q) (hs : Squarefree mask)
    (cP : ∀ q : ℕ, q.Prime → q ≤ ao → q ∣ mask)
    (small : n < (ao+1)^2 * r^(W n.divisors.card - 2))
    (a9 : n.gcd (((mask%n)*(mask%n))%n) ∣ mask%n) : ¬3 ∣ n.divisors.card := by
  intro three
  obtain ⟨p,hp,ps,bound⟩ := c8 hn hr a3 three
  have av : p ≤ ao := by
    by_contra! high
    have low := Nat.mul_le_mul_right (r^(W n.divisors.card-2))
      (Nat.pow_le_pow_left (by omega : ao+1≤p) 2)
    omega
  have pn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans ps
  have pa : p ∣ mask%n := (Nat.dvd_mod_iff pn).mpr (cP p hp av)
  have a2 : p*p ∣ n := by simpa only [pow_two] using ps
  have pg : p*p ∣ n.gcd (((mask%n)*(mask%n))%n) :=
    Nat.dvd_gcd a2 ((Nat.dvd_mod_iff a2).mpr (mul_dvd_mul pa pa))
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp ((Nat.dvd_mod_iff a2).mp (pg.trans a9))
end D.aS
end
section
namespace D.au
end D.au
end
section
namespace D.S
end D.S
namespace D.S.aX
end D.S.aX
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
namespace D.S
end D.S
end
section
namespace D.aI
end D.aI
end
section
namespace D.a5
open V
private theorem eW {n : ℕ} (hn : n≠0)
    (hr : ∀ p : ℕ, p.Prime → p∣n → 11≤p) (h3 : 3∣n.divisors.card)
    (xs : List (ℕ×ℕ)) (hv : ∀ z∈xs, Valid z) :
    b8 n (11^(W n.divisors.card-2)) xs=false := by
  induction xs with
  | nil => rfl
  | cons z tail ih =>
    obtain ⟨c,p⟩ := z
    simp only [b8]
    split
    · rename_i hsmall
      have a2 := hv (c,p) (by simp)
      by_contra! h
      have hd : n.gcd (((p%n)*(p%n))%n)∣p%n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact aS.eI hn (by decide : 0<11) hr a2.1 a2.2 hsmall hd h3
    · exact ih fun r rh => hv r (by simp [rh])
theorem ca {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) : term n t=false := by
  obtain ⟨u,v,hs,hu,hv,a2⟩ := au.cx hn ht
  simp only [term,hs]
  by_cases one : v=1
  · have h1 := (Nat.divisors_card_eq_one_iff u).mp (hv.trans one)
    simp [one,h1]
  · have c := ar u 11 (by omega) a2
    have low := c.ax (by decide : 0<11) (al _)
    rw [hv] at low
    simp only [one,beq_iff_eq,if_false,not_lt_of_ge low,decide_false,Bool.false_or]
    by_cases div : 3∣u.divisors.card
    · rw [←hv,eW (by omega) a2 div bU cz,Bool.and_false]
    · have a3 : v%3≠0 := by simpa [Nat.dvd_iff_mod_eq_zero,hv] using div
      simp [a3]
private theorem du {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K)
    (is : List ℕ) (hi : ∀ i∈is, i<7) : aB m K is=false := by
  simp only [aB,List.any_eq_false]
  intro i a2 yes
  simp [ca (by omega : m+i≠0) (h i (hi i a2))] at yes
theorem xu {m K : ℕ} (hm : 0 < m) (h : ∀ i<7, (m+i).divisors.card=2^i*K) (skip : ℕ) : aU m K skip=false := by
  have hi (i : ℕ) (hh : i∈[6,5,4,3,2,1,0].filter (·!=skip)) : i<7 := by
    have h1 := (List.mem_filter.mp hh).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    omega
  simp [aU,du hm h _ hi,b4 h]
theorem eP {l K : ℕ} (hl : 0<l) (h : ∀ i<7, (l+i).divisors.card=2^i*K) : Q l K=false := by
  have hi (i : ℕ) (hh : i∈[5,4,3,2,1]) : i<7 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hh; omega
  have start : l.divisors.card=K := by simpa using h 0 (by decide)
  simp [Q,du hl h _ hi,ca (by omega : l≠0) start,b4 h]
theorem eK {l K : ℕ} (h : ∀ i<7, (l+1+i).divisors.card=2^i*(2*K)) : Q l K=false := by
  have common : aB l K [5,4,3,2,1]=false := by
    simp only [aB,List.any_eq_false]
    intro i hi yes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    have a2 : 1 ≤ i := by omega
    have eq := h (i-1) (by omega)
    have power : 2^(i-1)*(2*K)=2^i*K := by rw [←Nat.mul_assoc,←Nat.pow_succ,show (i-1).succ=i by omega]
    rw [show l+1+(i-1)=l+i by omega,power] at eq
    simp [ca (by omega : l+i≠0) eq] at yes
  have last : (l+7).divisors.card=128*K := by simpa [Nat.add_assoc,←Nat.mul_assoc] using h 6 (by decide)
  simp [Q,common,ca (by omega : l+7≠0) last,b4 h]
end D.a5
end
section
namespace D.Z
end D.Z
end
section
namespace D.a0
end D.a0
end
section
namespace D.aJ
end D.aJ
end
section
namespace D.aF
open a0
end D.aF
end
section
namespace D.V
end D.V
end
section
namespace D.T
open V
end D.T
end
section
namespace D.a7
open Z
end D.a7
end
section
namespace D.a7
open a0
end D.a7
end
namespace D.aD
open a7 OMA.S_oeis_a340230
def bn (L U : ℕ) (aM : ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], d, t, b =>
    if L ≤ b ∧ b < U ∧ 3 ∣ b ∧ b*29^(V.W t) ≤ B
    then aM d t b else true
  | p::ps, d, t, b =>
    if U ≤ b then true else
    (List.range (Nat.log p (B/b) + 1)).all fun e =>
      if e+1 ∣ t then bn L U aM ps (if e=0 then d else d-1) (t/(e+1)) (b*p^e)
      else true
theorem ff (L U : ℕ) (aM : ℕ → ℕ → ℕ → Bool)
    (b3 : ∀ d t b, aM d t b = true → ay .Q 6 T.empty d t 29 b=true)
    (ps : List ℕ) (d t b n : ℕ)
    (distinct : ps.Nodup) (prime : ∀ p∈ps, Nat.Prime p)
    (pn : 0<n) (pb : 0<b) (av : n.divisors.card=t)
    (a3 : ∀ p, p.Prime → p ∣ n → p∈ps ∨ 29≤p)
    (size : b*n ≤ B) (lower : L ≤ b*key ps n) (upper : b*key ps n < U)
    (three : 3 ∣ b*key ps n) (ok : bn L U aM ps d t b=true) :
    a5.Q (b*n-6) 6=true := by
  induction ps generalizing d t b n with
  | nil =>
    have c := ar n 29 pn.ne' (by
      intro p hp hd
      simpa using (a3 p hp hd))
    rw [av] at c
    have pow_le := c.ax (by decide) (V.al t)
    have l : L ≤ b := by simpa [key] using lower
    have u : b < U := by simpa [key] using upper
    have da : 3 ∣ b := by simpa [key] using three
    have small := (Nat.mul_le_mul_left b pow_le).trans size
    have br : aM d t b = true := by simpa [bn,l,u,da,small] using ok
    exact T.ck (Z.bound .Q) (Z.allowed .Q)
      (X .Q 6) d t 29 n b pb c (by simpa [Z.bound] using size)
      (by rfl) (b3 d t b br)
  | cons p ps ih =>
    have hp := prime p (by simp)
    have dp := List.nodup_cons.mp distinct
    have b2 : ∀ q∈ps, Nat.Prime q := fun q h => prime q (by simp [h])
    let e := n.factorization p
    let u := n/p^e
    have pu : 0<u := Nat.ordCompl_pos p pn.ne'
    have nu : ¬p∣u := Nat.not_dvd_ordCompl hp pn.ne'
    have prod : p^e*u=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have cp : Nat.Coprime p u := Nat.coprime_ordCompl hp pn.ne'
    have mult := (cp.pow_left e).card_divisors_mul
    rw [prod,av,Nat.divisors_prime_pow hp] at mult
    have count : t = (e+1)*u.divisors.card := by simpa using mult
    have dv : e+1 ∣ t := ⟨_,count⟩
    have cc : u.divisors.card=t/(e+1) := by rw [count,Nat.mul_div_cancel_left _ (by omega)]
    have a2 : b*key (p::ps) n = (b*p^e)*key ps u := by
      rw [bK pn hp dp.1, Nat.mul_assoc]
    have c2 : ¬U≤b := by
      have h := Nat.le_mul_of_pos_right b (bR (p::ps) n prime)
      omega
    have npow := (Nat.le_mul_of_pos_right (p^e) pu).trans prod.le
    have c1 : p^e ≤ B/b := (Nat.le_div_iff_mul_le pb).mpr
      (by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left b npow).trans size)
    have inside : e ∈ List.range (Nat.log p (B/b)+1) := by
      have := Nat.le_log_of_pow_le hp.one_lt c1
      simp [List.mem_range]; omega
    simp only [bn,if_neg c2,List.all_eq_true] at ok
    have next := ok e inside
    rw [if_pos dv] at next
    have eq : (b*p^e)*u=b*n := by rw [Nat.mul_assoc,prod]
    have a := ih (if e=0 then d else d-1) (t/(e+1)) (b*p^e) u dp.2 b2 pu
      (Nat.mul_pos pb (pow_pos hp.pos _)) cc (by
        intro v c0 hd
        have hn : v ∣ n := prod ▸ dvd_mul_of_dvd_right hd _
        rcases a3 v c0 hn with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact False.elim (nu (h ▸ hd))
          · exact Or.inl h
        · exact Or.inr h)
      (eq ▸ size) (a2 ▸ lower) (a2 ▸ upper) (a2 ▸ three) next
    simpa only [eq] using a
private theorem dA (q : ℕ) (pos : 0 < q) (odd : q%2=1) (h3 : 3∣q)
    (ub : q≤B) (ht : q.divisors.card=384) (L U : ℕ)
    (lo : L ≤ key N q) (hi : key N q < U)
    (aM : ℕ → ℕ → ℕ → Bool) (a2 : ∀ d t b, aM d t b=true →
       ay .Q 6 T.empty d t 29 b = true)
    (checked : bn L U aM N 12 384 1=true) :
    a5.Q (q-6) 6=true := by
  have pp : ∀ p∈N, Nat.Prime p := by decide
  have a3 : ∀ p, p.Prime → p∣q → p∈N ∨ 29≤p := by
    intro p hp hd
    by_cases l : p<29
    · have small : ∀ i : Fin 29, i.val.Prime → i.val=2 ∨ i.val∈N := by decide
      rcases small ⟨p,l⟩ hp with h | h
      · change p=2 at h
        subst p; omega
      · exact Or.inl h
    · exact Or.inr (by omega)
  have e := (show Nat.Prime 3 by decide).factorization_pos_of_dvd pos.ne' h3
  have factor : 3 ∣ key N q := dvd_mul_of_dvd_left (dvd_pow_self 3 e.ne') _
  simpa using ff L U aM a2 N 12 384 1 q (by decide) pp pos (by decide)
    ht a3 (by simpa using ub) (by simpa using lo) (by simpa using hi)
    (by simpa using factor) checked
theorem fa (L U : ℕ) (aM : ℕ → ℕ → ℕ → Bool)
    (a2 : ∀ d t b, aM d t b=true → ay .Q 6 T.empty d t 29 b=true)
    (checked : bn L U aM N 12 384 1=true)
    (m : ℕ) (pos : 0 < m)
    (cases : (m%2=1 ∧ m.divisors.card=6 ∧ 3∣m+6 ∧ L≤key N (m+6) ∧ key N (m+6)<U) ∨
             (m%2=0 ∧ m.divisors.card=12 ∧ 3∣m+5 ∧ L≤key N (m+5) ∧ key N (m+5)<U))
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! small
  rcases cases with ⟨odd,k,h3,lo,hi⟩ | ⟨even,k,h3,lo,hi⟩
  · have h : ∀ i<7,(m+i).divisors.card=2^i*6 := by simpa only [Good,k] using good
    have r := dA (m+6) (by omega) (by omega) h3
      (by change m+6≤213536830506; omega) (by simpa using h 6 (by decide))
      L U lo hi _ a2 checked
    simp [a5.eP pos h] at r
  · have h : ∀ i<7,(m+i).divisors.card=2^i*12 := by simpa only [Good,k] using good
    have r := dA (m+5) (by omega) (by omega) h3
      (by change m+5≤213536830506; omega) (by simpa using h 5 (by decide))
      L U lo hi _ a2 checked
    have eq : m+5-6+1=m := by omega
    have h' : ∀ i<7,(m+5-6+1+i).divisors.card=2^i*(2*6) := by simpa only [eq] using h
    rw [a5.eK h'] at r
    exact Bool.noConfusion r
end D.aD
namespace D.aE
open a7 a0 aD
private def kN : Array ℕ := #[0xaff19dc00f0026, 0xb120ed400f0025, 0xb4c0b3400f0026, 0xb58782400f0026, 0xb613b1c00f0026, 0xbc13ef40100026, 0xbd5829c0100025, 0xc137ebc0100026, 0xc20c70c0100026, 0xc2a24b40100026, 0xe07ae3c0130026, 0xe1fddf40130025, 0xe69d9540130026, 0xe79b3c40130026, 0xe84e17c0130026, 0xf8bf86c0150026, 0xfa6c5840150025, 0xff8c0640150026, 0x100a51940150026, 0x1016b4ac0150026, 0x104e1d840160026, 0x106a394c0160025, 0x10c033ec0160026, 0x10d2a07c0160026, 0x10df9e440160026, 0x11d267b40180026, 0x11f120dc0180025, 0x124f1afc0180026, 0x12633e4c0180026, 0x127171740180026, 0x1418d6fc01b0026, 0x143b7c3401b0025]
private def kP : Array ℕ := #[0x14a5759401b0026, 0x14bc2b0401b0026, 0x14cc2e3c01b0026, 0x165f464401e0026, 0x1685d78c01e0025, 0x16fbd02c01e0026, 0x171517bc01e0026, 0x17216b5c01f0026, 0x1726eb0401e0026, 0x17494b5401f0025, 0x17c343b401f0026, 0x17dd66a401f0026, 0x17efd49c01f0026, 0x1967daa40220026, 0x1993a6ac0220025, 0x1a199e4c0220026, 0x1a36535c0220026, 0x1a4a91640220026, 0x1aec24d40240026, 0x1b1a8e3c0240025, 0x1ba8855c0240026, 0x1bae49ec0250026, 0x1bc6f12c0240026, 0x1bdc64940240026, 0x1bde02040250025, 0x1c6ff8e40250026, 0x1c8f40140250026, 0x1ca54e2c0250026, 0x1df4b9340280026, 0x1e285d5c0280025, 0x1ec6537c0280026, 0x1ee82ccc0280026]
private def kR : Array ℕ := #[0x1f000af40280026, 0x1f79036402a0026, 0x1faf44ec02a0025, 0x20553a8c02a0026, 0x2078ca9c02a0026, 0x2091de2402a0026, 0x21bf72ac02d0026, 0x21f9a04402d0025, 0x22ab952402d0026, 0x22d1b75402d0026, 0x22ec9aec02d0026, 0x24c8070c0310026, 0x25076f640310025, 0x25c963440310026, 0x25f2f2f40310026, 0x2610414c0310026, 0x264c513c0330026, 0x268e56f40330025, 0x270e76540340026, 0x2751cabc0340025, 0x27584a540330026, 0x278390c40330026, 0x27a2147c0330026, 0x281fbddc0340026, 0x284bdfac0340026, 0x286afe140340026, 0x2892c0840360026, 0x28d8b24c0360025, 0x2954e59c0370026, 0x299c26140370025, 0x29aea4ec0360026, 0x29dc7d7c0360026]
private def kT : Array ℕ := #[0x29fcd1440360026, 0x2a7618740370026, 0x2aa4cc640370026, 0x2ac5badc0370026, 0x2ad92fcc0390026, 0x2b230da40390025, 0x2c04ff840390026, 0x2c356a340390026, 0x2c578e0c0390026, 0x302833740400026, 0x307b381c0400025, 0x3179283c0400026, 0x31ac7da40420026, 0x31af928c0400026, 0x31d5f1340400026, 0x32021fac0420025, 0x33080f4c0420026, 0x3340305c0420026, 0x3367c4640420026, 0x33f2ecec0450026, 0x344c7b040450025, 0x34b512040460026, 0x350feecc0460025, 0x355e69e40450026, 0x35991d140450026, 0x35c2812c0450026, 0x3625dd6c0460026, 0x36616bfc0460026, 0x368b6ac40460026, 0x387fcb7c04b0026, 0x38e131b404b0025, 0x3941f09404c0026]
private def kV : Array ℕ := #[0x39a4a57c04c0025, 0x3a0b1f1404b0026, 0x3a4af68404b0026, 0x3a77fabc04b0026, 0x3ad2929c04c0026, 0x3b13456c04c0026, 0x3b40e45404c0026, 0x3b885fdc04f0026, 0x3bef00d404f0025, 0x3d28ed3404f0026, 0x3d6c322404f0026, 0x3d9ba11c04f0026, 0x3dcecf240520026, 0x3e395c2c0520025, 0x3f5319540540026, 0x3f7f47cc0520026, 0x3fc043bc0540025, 0x3fc51edc0520026, 0x3ff65de40520026, 0x410e2edc0540026, 0x4155bcac0540026, 0x418831140540026, 0x4199889c0570026, 0x420a9f140570025, 0x436489740570026, 0x43aea9640570026, 0x43dff7e405a0026, 0x43e2eddc0570026, 0x4454fa6c05a0025, 0x44a21cfc05b0026, 0x45186e3405b0025, 0x45bae40c05a0026]
private def kX : Array ℕ := #[0x4607961c05a0026, 0x463daaa405a0026, 0x4682579405b0026, 0x46cfe50405b0026, 0x4706943c05b0026, 0x486cd6740600026, 0x48e9b11c0600025, 0x492efb8c0610026, 0x49ad24e40610025, 0x4a67993c0600026, 0x4ab345bc0630026, 0x4ab96f8c0600026, 0x4af324340600026, 0x4b2f0cc40610026, 0x4b340c740630025, 0x4b756ad40640026, 0x4b81be740610026, 0x4bbc0dcc0610026, 0x4bf7803c0640025, 0x4cbdf3d40630026, 0x4d125c440630026, 0x4d4de0fc0630026, 0x4d85675c0640026, 0x4ddaab2c0640026, 0x4e16ca940640026, 0x5002496406a0026, 0x508c36ec06a0025, 0x52321c8c06a0026, 0x528c849c06a0026, 0x52cc442406a0026, 0x548f27f40700026, 0x5520ed9c0700025]
private def kZ : Array ℕ := #[0x561372240720026, 0x56a7d52c0720025, 0x56d5973c0730026, 0x56ded1bc0700026, 0x573e5e0c0700026, 0x576b48f40730025, 0x5781bdb40700026, 0x5859e16c0750026, 0x586db8cc0720026, 0x58cefbdc0720026, 0x58f230840750025, 0x591390e40720026, 0x59352c540730026, 0x59974ac40730026, 0x59dc7a7c0730026, 0x5aa050b40780026, 0x5ac413640750026, 0x5b27e8940750026, 0x5b3c8bdc0780025, 0x5b6275cc0790026, 0x5b6e4dac0750026, 0x5bffffa40790025, 0x5d1a6dfc0780026, 0x5d80d54c0780026, 0x5dc90a740780026, 0x5de1e1840790026, 0x5e4924340790026, 0x5e91f40c0790026, 0x5f2d2f4407e0026, 0x5fd1428c07e0025, 0x61739e8c0810026, 0x61c7232c07e0026]
private def l1 : Array ℕ := #[0x621b9de40810025, 0x6232aebc07e0026, 0x627e840407e0026, 0x63ba0dd40840026, 0x641d7dc40810026, 0x6465f93c0840025, 0x648b9b740810026, 0x64d940cc0810026, 0x66007d1c0870026, 0x6673d85c0840026, 0x66b054940870025, 0x66c2a2340880026, 0x66e4882c0840026, 0x6733fd940840026, 0x6773c85c0880025, 0x68ca32f40870026, 0x6909117c08b0026, 0x693d74e40870026, 0x698eba5c0870026, 0x6991a67c0880026, 0x69be23b408b0025, 0x6a05c3cc0880026, 0x6a57a3f40880026, 0x6a8d5bac08d0026, 0x6b450b4408d0025, 0x6b4f80c408e0026, 0x6be8011408b0026, 0x6c087f0c08e0025, 0x6c5eb08408b0026, 0x6cb260bc08b0026, 0x6d76e82408d0026, 0x6def4e5408d0026]
private def l3 : Array ℕ := #[0x6e3e5bac08e0026, 0x6e4433ec08d0026, 0x6eb79d3c08e0026, 0x6f0d1d8408e0026, 0x6f1a3a3c0930026, 0x6fd9c1f40930025, 0x72239d540930026, 0x72a127c40930026, 0x72f9ad7c0930026, 0x74693de409a0026, 0x7531ec6c09a0025, 0x75ed881409c0026, 0x76afad2c09d0026, 0x76b8d3fc09c0025, 0x777c47c409d0025, 0x7797c60c09a0026, 0x781b501c09a0026, 0x7833f75c09f0026, 0x787810a409a0026, 0x79032f5409f0025, 0x7926ad1c09c0026, 0x79abedec09c0026, 0x79ee20a409d0026, 0x7a09e3d409c0026, 0x7a743cd409d0026, 0x7ad2cd6c09d0026, 0x7b7d07b409f0026, 0x7c04daa409f0026, 0x7c64a09c09f0026, 0x7d82fb040a60026, 0x7e5b59cc0a60025, 0x7fc96a4c0a90026]
private def l4 : Array ℕ := #[0x80a5b5240a90025, 0x80f1306c0a60026, 0x817f02fc0a60026, 0x81e303c40a60026, 0x83478b040a90026, 0x839423c40ae0026, 0x83d7efb40a90026, 0x843dc08c0a90026, 0x845648dc0af0026, 0x8476f80c0ae0025, 0x853a6bd40af0025, 0x85da930c0b10026, 0x86c153640b10025, 0x872cccac0ae0026, 0x87c17a3c0ae0026, 0x87f440340af0026, 0x882102540b40026, 0x882a50840ae0026, 0x8889c9240af0026, 0x88f33a1c0af0026, 0x898327440b10026, 0x8a1a66f40b10026, 0x8a850d4c0b10026]
private def d2 (i : ℕ) : ℕ :=
  let j := i/32
  ((if j < 5 then (if j < 2 then (if j < 1 then kN else kP) else (if j < 3 then kR else (if j < 4 then kT else kV))) else (if j < 7 then (if j < 6 then kX else kZ) else (if j < 8 then l1 else (if j < 9 then l3 else l4)))))[i%32]?.getD 0
private def e7 (b : ℕ) : ℕ := (if b < 284736375 then (if b < 158488785 then (if b < 96814575 then (if b < 67480875 then (if b < 51022125 then (if b < 47730375 then (if b < 47383245 then (if b < 46433205 then 0 else 1) else (if b < 47586825 then 2 else 3)) else (if b < 49635495 then (if b < 49303485 then 4 else 5) else (if b < 50651055 then 6 else (if b < 50868675 then 7 else 8)))) else (if b < 60897375 then (if b < 59242365 then (if b < 58846095 then 9 else 10) else (if b < 60454485 then 11 else (if b < 60714225 then 12 else 13))) else (if b < 65646945 then (if b < 65207835 then 14 else 15) else (if b < 66990105 then 16 else (if b < 67277925 then 17 else 18))))) else (if b < 77123475 then (if b < 70559775 then (if b < 68849235 then (if b < 68388705 then 19 else 20) else (if b < 70257915 then 21 else 22)) else (if b < 74750445 then (if b < 70772625 then 23 else 24) else (if b < 75253815 then 25 else (if b < 76793535 then 26 else 27)))) else (if b < 86969025 then (if b < 84293055 then (if b < 77356125 then 28 else 29) else (if b < 84860685 then 30 else (if b < 86596965 then 31 else 32))) else (if b < 93835665 then (if b < 87231375 then 33 else 34) else (if b < 94467555 then 35 else (if b < 96400395 then 36 else 37)))))) else (if b < 119275065 then (if b < 109471635 then (if b < 99668205 then (if b < 97106625 then (if b < 97016535 then 38 else 39) else (if b < 97669845 then 40 else 41)) else (if b < 100398375 then (if b < 100096425 then 42 else 43) else (if b < 106559145 then 44 else (if b < 107276715 then 45 else 46)))) else (if b < 116007255 then (if b < 110273625 then (if b < 109941975 then 47 else 48) else (if b < 112920885 then 49 else (if b < 113681295 then 50 else 51))) else (if b < 116505675 then (if b < 116101755 then 52 else 53) else (if b < 116857125 then 54 else (if b < 116883585 then 55 else 56))))) else (if b < 135614115 then (if b < 129078495 then (if b < 120148875 then (if b < 119787525 then 57 else 58) else (if b < 125644365 then 59 else (if b < 126490455 then 60 else 61))) else (if b < 130024125 then (if b < 129633075 then 62 else 63) else (if b < 132006105 then 64 else (if b < 132895035 then 65 else 66)))) else (if b < 145417545 then (if b < 136607625 then (if b < 136196775 then 67 else 68) else (if b < 141548715 then 69 else (if b < 142501905 then 70 else 71))) else (if b < 146482875 then (if b < 146042325 then 72 else 73) else (if b < 154272195 then 74 else (if b < 155311065 then 75 else 76))))))) else (if b < 219356865 then (if b < 176108625 then (if b < 166233375 then (if b < 161715645 then (if b < 159649875 then (if b < 159169725 then 77 else 78) else (if b < 160633935 then 79 else 80)) else (if b < 164917935 then (if b < 163814805 then 81 else 82) else (if b < 165024405 then 83 else (if b < 165733425 then 84 else 85)))) else (if b < 171322515 then (if b < 169015275 then (if b < 168292215 then 86 else 87) else (if b < 169525125 then 88 else (if b < 170176545 then 89 else 90))) else (if b < 174524805 then (if b < 173357415 then 91 else 92) else (if b < 174827835 then 93 else (if b < 175578975 then 94 else 95))))) else (if b < 203345415 then (if b < 180929385 then (if b < 178860825 then (if b < 178095645 then 96 else 97) else (if b < 179400375 then 98 else (if b < 179719155 then 99 else 100))) else (if b < 185424525 then (if b < 184631265 then 101 else 102) else (if b < 185983875 then 103 else (if b < 201985245 then 104 else 105)))) else (if b < 209749995 then (if b < 208346985 then (if b < 207505935 then 106 else 107) else (if b < 208397475 then 108 else (if b < 209026125 then 109 else 110))) else (if b < 214961175 then (if b < 214041555 then 111 else 112) else (if b < 215609625 then 113 else (if b < 217889595 then 114 else 115)))))) else (if b < 249698295 then (if b < 236974815 then (if b < 224806725 then (if b < 222559155 then (if b < 221070465 then 116 else 117) else (if b < 223844985 then 118 else 119)) else (if b < 227112795 then (if b < 225484875 then 120 else 121) else (if b < 228088575 then 122 else (if b < 228776625 then 123 else 124)))) else (if b < 244497825 then (if b < 240155685 then (if b < 238570605 then 125 else 126) else (if b < 241772895 then 127 else (if b < 243451845 then 128 else 129))) else (if b < 246719655 then (if b < 245235375 then 130 else 131) else (if b < 247779675 then 132 else (if b < 248527125 then 133 else 134))))) else (if b < 267470775 then (if b < 259240905 then (if b < 256523085 then (if b < 251379765 then 135 else 136) else (if b < 257625225 then 137 else (if b < 258402375 then 138 else 139))) else (if b < 265602645 then (if b < 260986635 then 140 else 141) else (if b < 266326515 then 142 else (if b < 267391215 then 143 else 144)))) else (if b < 275145255 then (if b < 272862135 then (if b < 268277625 then 145 else 146) else (if b < 274034475 then 147 else (if b < 274861125 then 148 else 149))) else (if b < 282665565 then (if b < 276998085 then 150 else 151) else (if b < 283880025 then 152 else (if b < 284687865 then 153 else 154)))))))) else (if b < 429717015 then (if b < 364209615 then (if b < 315425565 then (if b < 297903375 then (if b < 292468995 then (if b < 287868735 then (if b < 286604955 then 155 else 156) else (if b < 289807245 then 157 else 158)) else (if b < 294611625 then (if b < 293725575 then 159 else 160) else (if b < 295736805 then 161 else (if b < 297007425 then 162 else 163)))) else (if b < 312075855 then (if b < 305818695 then (if b < 303773085 then 164 else 165) else (if b < 306953955 then 166 else (if b < 309020985 then 167 else 168))) else (if b < 313416675 then (if b < 313315695 then 169 else 170) else (if b < 314362125 then 171 else (if b < 315343665 then 172 else 173))))) else (if b < 327529125 then (if b < 321879285 then (if b < 316698525 then (if b < 316496565 then 174 else 175) else (if b < 317653875 then 176 else (if b < 318627855 then 177 else 178))) else (if b < 324237375 then (if b < 323262225 then 179 else 180) else (if b < 325147095 then 181 else (if b < 326544075 then 182 else 183)))) else (if b < 347279625 then (if b < 337841595 then (if b < 335581785 then 184 else 185) else (if b < 344753955 then 186 else (if b < 346235175 then 187 else 188))) else (if b < 357055335 then (if b < 354667005 then 189 else 190) else (if b < 361028745 then 191 else (if b < 363459915 then 192 else 193)))))) else (if b < 385875945 then (if b < 373613625 then (if b < 367030125 then (if b < 365926275 then (if b < 364360815 then 194 else 195) else (if b < 366662205 then 196 else 197)) else (if b < 370896435 then (if b < 370571355 then 198 else 199) else (if b < 372489975 then 200 else (if b < 373066785 then 201 else 202)))) else (if b < 380699865 then (if b < 375771825 then (if b < 374164245 then 203 else 204) else (if b < 376905375 then 205 else (if b < 380113965 then 206 else 207))) else (if b < 382673655 then (if b < 382335525 then 208 else 209) else (if b < 383294835 then 210 else (if b < 383488875 then 211 else 212))))) else (if b < 410110155 then (if b < 395462925 then (if b < 392181075 then (if b < 390503295 then 213 else 214) else (if b < 393364125 then 215 else (if b < 393771105 then 216 else 217))) else (if b < 399199185 then (if b < 396655875 then 218 else 219) else (if b < 401887395 then 220 else (if b < 408741795 then 221 else 222)))) else (if b < 419913585 then (if b < 411872175 then (if b < 411494265 then 223 else 224) else (if b < 413114625 then 225 else (if b < 418284405 then 226 else 227))) else (if b < 421717725 then (if b < 421101135 then 228 else 229) else (if b < 422989875 then 230 else (if b < 427827015 then 231 else 232))))))) else (if b < 503763975 then (if b < 454536225 then (if b < 442740375 then (if b < 432865125 then (if b < 431007885 then (if b < 430708005 then 233 else 234) else (if b < 431563275 then 235 else 236)) else (if b < 439520445 then (if b < 433910295 then 237 else 238) else (if b < 440550495 then 239 else (if b < 441408825 then 240 else 241)))) else (if b < 446912235 then (if b < 443517165 then (if b < 442788255 then 242 else 243) else (if b < 444690675 then 244 else (if b < 446032125 then 245 else 246))) else (if b < 450093105 then (if b < 449921745 then 247 else 248) else (if b < 452591685 then 249 else (if b < 453124035 then 250 else 251))))) else (if b < 478734165 then (if b < 462490875 then (if b < 459127305 then (if b < 455907375 then 252 else 253) else (if b < 461099925 then 254 else (if b < 462395115 then 255 else 256))) else (if b < 465782625 then (if b < 464381775 then 257 else 258) else (if b < 465997455 then 259 else (if b < 469135485 then 260 else 261)))) else (if b < 494625285 then (if b < 482241375 then (if b < 480791025 then 262 else 263) else (if b < 488263545 then 264 else (if b < 491551515 then 265 else 266))) else (if b < 497956095 then (if b < 497806155 then 267 else 268) else (if b < 501158385 then 269 else (if b < 501608835 then 270 else 271)))))) else (if b < 544784625 then (if b < 515158875 then (if b < 508144455 then (if b < 505283625 then (if b < 504167895 then 272 else 273) else (if b < 507562965 then 274 else 275)) else (if b < 511412265 then (if b < 510327675 then 276 else 277) else (if b < 511867125 then 278 else (if b < 513609525 then 279 else 280)))) else (if b < 529978995 then (if b < 520173225 then (if b < 517947885 then 281 else 282) else (if b < 521742375 then 283 else (if b < 526433985 then 284 else 285))) else (if b < 539585865 then (if b < 535976595 then 286 else 287) else (if b < 540822555 then 288 else (if b < 543146175 then 289 else 290))))) else (if b < 566965035 then (if b < 555061815 then (if b < 551880945 then (if b < 550625985 then 291 else 292) else (if b < 552991725 then 293 else (if b < 554659875 then 294 else 295))) else (if b < 558799605 then (if b < 555597315 then 296 else 297) else (if b < 561423555 then 298 else (if b < 565204185 then 299 else 300)))) else (if b < 572682825 then (if b < 570232845 then (if b < 569400975 then 301 else 302) else (if b < 570966165 then 303 else (if b < 571118625 then 304 else 305))) else (if b < 576768465 then (if b < 574410375 then 306 else 307) else (if b < 579246525 then 308 else (if b < 580993875 then 309 else 310)))))))))
private def cS := a9 d2 e7 311
private def J (i : ℕ) := bc .Q 6 T.empty (d2 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jR : A J 0 4 :=
  C J 4 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kJ : A J 4 8 :=
  C J 4 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem kL : A J 8 12 :=
  C J 4 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iL : A J 12 16 :=
  C J 4 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iN : A J 16 20 :=
  C J 4 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iP : A J 20 24 :=
  C J 4 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iR : A J 24 28 :=
  C J 4 24 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iT : A J 28 32 :=
  C J 4 28 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iV : A J 32 36 :=
  C J 4 32 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iX : A J 36 40 :=
  C J 4 36 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iZ : A J 40 44 :=
  C J 4 40 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j1 : A J 44 48 :=
  C J 4 44 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j3 : A J 48 52 :=
  C J 4 48 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j5 : A J 52 56 :=
  C J 4 52 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j7 : A J 56 60 :=
  C J 4 56 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem j9 : A J 60 64 :=
  C J 4 60 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jb : A J 64 68 :=
  C J 4 64 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jd : A J 68 72 :=
  C J 4 68 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jf : A J 72 76 :=
  C J 4 72 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jh : A J 76 80 :=
  C J 4 76 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jj : A J 80 84 :=
  C J 4 80 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jl : A J 84 88 :=
  C J 4 84 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jn : A J 88 92 :=
  C J 4 88 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jq : A J 92 96 :=
  C J 4 92 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem js : A J 96 100 :=
  C J 4 96 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem g7 : A J 100 104 :=
  C J 4 100 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem g9 : A J 104 108 :=
  C J 4 104 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gb : A J 108 112 :=
  C J 4 108 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gf : A J 112 116 :=
  C J 4 112 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gh : A J 116 120 :=
  C J 4 116 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gk : A J 120 124 :=
  C J 4 120 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gm : A J 124 128 :=
  C J 4 124 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gr : A J 128 132 :=
  C J 4 128 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gu : A J 132 136 :=
  C J 4 132 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gw : A J 136 140 :=
  C J 4 136 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gy : A J 140 144 :=
  C J 4 140 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gA : A J 144 148 :=
  C J 4 144 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gC : A J 148 152 :=
  C J 4 148 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gE : A J 152 156 :=
  C J 4 152 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gG : A J 156 160 :=
  C J 4 156 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gI : A J 160 164 :=
  C J 4 160 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gK : A J 164 168 :=
  C J 4 164 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gM : A J 168 172 :=
  C J 4 168 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gO : A J 172 176 :=
  C J 4 172 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gQ : A J 176 180 :=
  C J 4 176 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gS : A J 180 184 :=
  C J 4 180 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gU : A J 184 188 :=
  C J 4 184 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gW : A J 188 192 :=
  C J 4 188 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem gY : A J 192 196 :=
  C J 4 192 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem h5 : A J 196 200 :=
  C J 4 196 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem h8 : A J 200 204 :=
  C J 4 200 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hA : A J 204 208 :=
  C J 4 204 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hE : A J 208 212 :=
  C J 4 208 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hH : A J 212 216 :=
  C J 4 212 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hM : A J 216 220 :=
  C J 4 216 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hO : A J 220 224 :=
  C J 4 220 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hR : A J 224 228 :=
  C J 4 224 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hT : A J 228 232 :=
  C J 4 228 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hV : A J 232 236 :=
  C J 4 232 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem hY : A J 236 240 :=
  C J 4 236 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i0 : A J 240 244 :=
  C J 4 240 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i2 : A J 244 248 :=
  C J 4 244 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i4 : A J 248 252 :=
  C J 4 248 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i6 : A J 252 256 :=
  C J 4 252 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem i8 : A J 256 260 :=
  C J 4 256 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ia : A J 260 264 :=
  C J 4 260 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ic : A J 264 268 :=
  C J 4 264 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ie : A J 268 272 :=
  C J 4 268 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ig : A J 272 276 :=
  C J 4 272 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ij : A J 276 280 :=
  C J 4 276 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ik : A J 280 284 :=
  C J 4 280 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem il : A J 284 288 :=
  C J 4 284 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ip : A J 288 292 :=
  C J 4 288 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iq : A J 292 296 :=
  C J 4 292 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ir : A J 296 300 :=
  C J 4 296 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iu : A J 300 304 :=
  C J 4 300 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iv : A J 304 308 :=
  C J 4 304 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iw : A J 308 311 :=
  C J 3 308 (by decide +kernel)
private theorem iI : A J 0 311 := (A.join (A.join (A.join (A.join (A.join (A.join jR kJ) (A.join kL iL)) (A.join (A.join iN iP) (A.join iR (A.join iT iV)))) (A.join (A.join (A.join iX iZ) (A.join j1 (A.join j3 j5))) (A.join (A.join j7 j9) (A.join jb (A.join jd jf))))) (A.join (A.join (A.join (A.join jh jj) (A.join jl (A.join jn jq))) (A.join (A.join js g7) (A.join g9 (A.join gb gf)))) (A.join (A.join (A.join gh gk) (A.join gm (A.join gr gu))) (A.join (A.join gw gy) (A.join gA (A.join gC gE)))))) (A.join (A.join (A.join (A.join (A.join gG gI) (A.join gK gM)) (A.join (A.join gO gQ) (A.join gS (A.join gU gW)))) (A.join (A.join (A.join gY h5) (A.join h8 (A.join hA hE))) (A.join (A.join hH hM) (A.join hO (A.join hR hT))))) (A.join (A.join (A.join (A.join hV hY) (A.join i0 (A.join i2 i4))) (A.join (A.join i6 i8) (A.join ia (A.join ic ie)))) (A.join (A.join (A.join ig ij) (A.join ik (A.join il ip))) (A.join (A.join iq ir) (A.join iu (A.join iv iw)))))))
private theorem fX : ∀ d t l b, cS d t l b = true → ay .Q 6 T.empty d t l b=true :=
  bD _ _ d2 e7 311 iI
private def mS : Array ℕ := #[0x61128c00e8047, 0x613ddc00e8088, 0x61b9e400e8046, 0x61d8d400e8089, 0x62712c00e8067, 0x628f2c00e8088, 0x62b43400e8089, 0x62cae400e8088, 0x62d23400e8087, 0x6389ac00e8088, 0x63b9c400e8047, 0x64277400e8047, 0x6474cc00e8047, 0x6538bc00e8087, 0x656e2c00e8067, 0x660ef400e8068]
private def d6 (i : ℕ) : ℕ :=
  let j := i/32
  (mS)[i%32]?.getD 0
private def ea (b : ℕ) : ℕ := (if b < 1619085 then (if b < 1612875 then (if b < 1601145 then (if b < 1593207 then 0 else 1) else (if b < 1603125 then 2 else 3)) else (if b < 1617165 then (if b < 1614795 then 4 else 5) else (if b < 1618617 then 6 else 7))) else (if b < 1645875 then (if b < 1633905 then (if b < 1630827 then 8 else 9) else (if b < 1640925 then 10 else 11)) else (if b < 1661835 then (if b < 1658415 then 12 else 13) else (if b < 1672125 then 14 else 15))))
private def dR := a9 d6 ea 16
private def aH (i : ℕ) := bc .Q 6 cS (d6 i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mH : A aH 0 2 :=
  C aH 2 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mJ : A aH 2 4 :=
  C aH 2 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mL : A aH 4 6 :=
  C aH 2 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mN : A aH 6 8 :=
  C aH 2 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem mP : A aH 8 10 :=
  C aH 2 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jB : A aH 10 12 :=
  C aH 2 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jD : A aH 12 14 :=
  C aH 2 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem jF : A aH 14 16 :=
  C aH 2 14 (by decide +kernel)
private theorem jy : A aH 0 16 := (A.join (A.join (A.join mH mJ) (A.join mL mN)) (A.join (A.join mP jB) (A.join jD jF)))
private theorem g5 : ∀ d t l b, dR d t l b = true → ay .Q 6 T.empty d t l b=true :=
  bD _ _ d6 ea 16 (fun k h₀ h₁ => T.cX _ _ _ cS fX _ _ _ _ (jy k h₀ h₁))
private def aM (d t b : ℕ) := dR d t 29 b
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cP : bn 1590435 1673595 aM N 12 384 1=true := by decide +kernel
def g0 := fa 1590435 1673595 aM (fun d t b => g5 d t 29 b) cP
end D.aE
theorem fC : OMA.bW.H3 := by
  intro q m hm cases div lo hi good
  apply D.aE.g0 m hm _ good
  rcases cases with ⟨o,k,rfl⟩ | ⟨e,k,rfl⟩
  · exact Or.inl ⟨o,k,div,lo,hi⟩
  · exact Or.inr ⟨e,k,div,lo,hi⟩
end
theorem uq : OMA.bb.H2 :=
  OMA.bW.main fx fA fC
end
section
section
namespace D
theorem af.bz {lo t n h : ℕ} (c : af lo t n) (positive : 0 < lo)
    (aG : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.dI
  have hle : h ≤ s := by
    rcases aG with h0 | a2
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn
end D
end
def aj (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && aj visit cap exp step fuel (start+step) else true
theorem aq (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : aj visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [aj, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu
namespace D.V
def bX (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0
theorem dr (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ bX (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]
def aG (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1
theorem cd (t : ℕ) : aG t=0 ∨ 2^(aG t-1)<t := by
  by_cases h : t ≤ 1
  · simp [aG,h]
  · right
    simp only [aG,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega
private theorem cN {lo t n : ℕ} (c : af lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih
private theorem cr {lo t n : ℕ} (c : af lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (cN tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega
def cZ (bound modulus : ℕ) (N R : ℕ → Bool)
    (ab : ℕ → ℕ → List ℕ) (a3 : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let a2 := t/d
  if a2=1 then
    (ab base e).all fun r =>
      aj (fun p => decide (p<lo) || !N p || R (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    aj (fun p => !N p || a3 a2 (p+1) (base*p^e))
      (bound/base) (e+aG a2) 1 (bound+1) lo
def bL (bound modulus : ℕ) (N R : ℕ → Bool) (a2 : ℕ → List ℕ)
    (ab : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && R base
  | depth+1, t, lo, base =>
    if t=1 then R base else (a2 t).all fun d =>
      cZ bound modulus N R ab
        (bL bound modulus N R a2 ab depth) t lo base d
theorem fm (bound modulus a3 : ℕ) (N R : ℕ → Bool)
    (b2 : ℕ → List ℕ) (ab : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (c2 : ∀ d u : ℕ, 2≤d → 0<u → d ∈ b2 (d*u))
    (c1 : ∀ base p e : ℕ, a3≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ ab base e)
    (depth lo t n base : ℕ) (hb : 0<base) (dg : a3≤lo)
    (av : ∀ p : ℕ, p.Prime → p ∣ n → N p=true)
    (c : af lo t n) (hbound : base*n≤bound) (a2 : allowed (base*n))
    (checked : bL bound modulus N R b2 ab depth t lo base=true) :
    R (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [bL,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [cr c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [bL] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have c0 := av p hp pd
      have dn (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : N q=true :=
        av q hq (dvd_mul_of_dvd_right hd _)
      have b3 := cN tail
      have dm : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) b3
        simp only [Nat.mul_one] at h
        omega
      simp only [bL,if_neg dm,List.all_eq_true] at checked
      have choice := checked (e+1) (c2 (e+1) t (by omega) b3)
      have br : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have da : p^(aG t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.bz (by omega) (cd t))
      have cap : p^(e+aG t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ da)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+aG t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := cr tail ht
        subst u
        simp only [Nat.mul_one] at a2 hbound ⊢
        simp only [cZ,br,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have db := choice (p%modulus) (c1 base p e (dg.trans hlp) hp he a2)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have cp : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have dv : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := aq _ _ _ _ _ s j db cp (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,c0] using hh
      · simp only [cZ,br,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [c0,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          dn tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using a2) hh
        simpa [Nat.mul_assoc] using next
end D.V
namespace D.au
end D.au
namespace a6
open Finset OMA.S_oeis_a340230
open D D.V
private def aK : List ℕ := [3,5,7,11,13,17,19,23]
private def aY : Finset ℕ := aK.toFinset
private def an (n : ℕ) : ℕ := ∏ p ∈ aY, p^n.factorization p
private theorem bC (n : ℕ) : an n =
    (([3,5,7,11,13,17,19,23] : List ℕ).map fun p => p^n.factorization p).prod := by
  unfold an aY
  exact List.prod_toFinset _ (by decide : aK.Nodup)
private theorem bI {p : ℕ} (h : p ∈ aY) : p.Prime := by
  have table : ∀ p ∈ aK, Nat.Prime p := by decide
  exact table p (List.mem_toFinset.mp h)
private theorem bd (n : ℕ) : 0 < an n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (bI hp).pos _
private theorem bk (n p : ℕ) : (an n).factorization p =
    if p ∈ aY then n.factorization p else 0 := by
  unfold an
  rw [Nat.factorization_prod_apply (fun x hx => pow_ne_zero _ (bI hx).ne_zero)]
  by_cases hp : p ∈ aY
  · rw [if_pos hp,Finset.sum_eq_single p]
    · rw [(bI hp).factorization_pow,Finsupp.single_eq_same]
    · intro a ha a2
      rw [(bI ha).factorization_pow,Finsupp.single_eq_of_ne a2.symm]
    · exact fun h => (h hp).elim
  · rw [if_neg hp,Finset.sum_eq_zero]
    intro a ha
    rw [(bI ha).factorization_pow,Finsupp.single_eq_of_ne]
    exact fun h => hp (h ▸ ha)
private theorem d8 {n : ℕ} (hn : 0 < n) : an n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (bd n).ne' hn.ne').mp
  intro p
  rw [bk]
  split <;> omega
private theorem xA (n : ℕ) : an (an n) = an n := by
  apply Nat.eq_of_factorization_eq (bd _).ne' (bd _).ne'
  intro p
  by_cases hp : p∈aY <;> simp [bk,hp]
private theorem dV {q : ℕ} (hq : 0 < q) (cp : q%2=1) (h3 : 3 ∣ q)
    (ht : q.divisors.card=384) :
    let d := an q
    ∃ r : ℕ, 0<r ∧ d*r=q ∧ 3∣d ∧ d.divisors.card*r.divisors.card=384 ∧
      (∀ p : ℕ, p.Prime → p∣r → 29≤p) := by
  intro d
  let r := q/d
  have a3 : 0<d := bd q
  have av : d∣q := d8 hq
  have hmul : d*r=q := Nat.mul_div_cancel' av
  have hr : 0<r := Nat.pos_of_ne_zero (fun h => hq.ne' (by rw [h,mul_zero] at hmul; exact hmul.symm))
  have b3 {p : ℕ} : r.factorization p = q.factorization p-d.factorization p := by
    dsimp [r]
    rw [Nat.factorization_div av]
    rfl
  have a2 {p : ℕ} (hp : p.Prime) (hs : p ∈ aY) : ¬ p∣r := by
    intro h
    have br := hp.factorization_pos_of_dvd hr.ne' h
    rw [b3,show d.factorization p=q.factorization p by simp [d,bk,hs],Nat.sub_self] at br
    omega
  have hc : d.Coprime r := by
    by_contra nh
    obtain ⟨p,hp,hd,c2⟩ := Nat.Prime.not_coprime_iff_dvd.mp nh
    by_cases h : p∈aY
    · exact a2 hp h c2
    · have c1 := hp.factorization_pos_of_dvd a3.ne' hd
      simp [d,bk,h] at c1
  have c0 : d.divisors.card*r.divisors.card=384 := by
    rw [← hc.card_divisors_mul,hmul,ht]
  refine ⟨r,hr,hmul,?_,c0,?_⟩
  · apply Nat.prime_three.dvd_iff_one_le_factorization a3.ne' |>.mpr
    have hh := Nat.prime_three.factorization_pos_of_dvd hq.ne' h3
    simpa [d,bk,aY,aK] using (Nat.succ_le_of_lt hh)
  · intro p hp b2
    by_contra! hlo
    have table : ∀ p : Fin 29, p.val.Prime → p.val=2 ∨ p.val∈aY := by decide
    rcases table ⟨p,hlo⟩ hp with he|hs
    · change p=2 at he
      subst p
      have dp : 2∣q := hmul ▸ dvd_mul_of_dvd_right b2 d
      omega
    · exact a2 hp hs b2
private def aZ (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactorsList.toFinset, (d.primeFactorsList.count p + 1)
private theorem cV {d : ℕ} (hd : d ≠ 0) : aZ d = d.divisors.card := by
  rw [Nat.card_divisors hd]
  simp only [aZ,Nat.primeFactorsList_count_eq,Nat.primeFactors]
private theorem fj {lo t n : ℕ} (c : af lo t n) (ho : Odd t) :
    ∃ x : ℕ, x^2=n := by
  induction c with
  | one => exact ⟨1,by decide⟩
  | @step lo p e t u hp hlo he tail ih =>
      obtain ⟨a2,a3⟩ := Nat.odd_mul.mp ho
      obtain ⟨k,hk⟩ := a2
      obtain ⟨s,hs⟩ := ih a3
      refine ⟨p^k*s,?_⟩
      rw [mul_pow,hs,← pow_mul,show k*2=e by omega]
private def xE : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
private def prune (lo n t : ℕ) : Bool :=
  decide (n<lo^aG t) || (t%2 == 1 && n.sqrt^2 != n)
private theorem dU {lo n t : ℕ} (b2 : 0<lo) (hn : 0<n) (ht : n.divisors.card=t)
    (av : ∀ p : ℕ, p.Prime → p∣n → lo≤p) : prune lo n t=false := by
  have c := ar n lo hn.ne' av
  have hh := c.bz b2 (cd _)
  rw [ht] at hh
  by_cases a2 : Odd t
  · have a3 : Odd n.divisors.card := ht.symm ▸ a2
    have sq := (Nat.exists_mul_self' n).mp (fj c a3)
    simp [prune,not_lt.mpr hh,sq]
  · have hm : t%2≠1 := fun e => a2 (Nat.odd_iff.mpr e)
    simp [prune,not_lt.mpr hh,hm]
private def bq : ℕ := 23768741896345550770650537601358310
private def bo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, g, n, t =>
    if t=1 then n != 1 else
    if g=1 then prune 97 n t else
    let p := g.minFac
    prune (min 97 p) n t ||
    let er := au.bQ p 48 n
    if t%(er.1+1)=0 then bo fuel (g/p) er.2 (t/(er.1+1)) else true
private theorem fv {fuel g n t : ℕ} (hg : 0<g) (hn : 0<n) (ht : n.divisors.card=t)
    (b2 : ∀ p : ℕ, p.Prime → p∣n → p<97 → p∣g) : bo fuel g n t=false := by
  induction fuel generalizing g n t with
  | zero => rfl
  | succ fuel ih =>
    by_cases a3 : t=1
    · have eq := (Nat.divisors_card_eq_one_iff n).mp (ht.trans a3)
      simp [bo,a3,eq]
    by_cases a2 : g=1
    · have br (p : ℕ) (hp : p.Prime) (hd : p∣n) : 97≤p := by
        by_contra! h
        exact hp.not_dvd_one (a2 ▸ b2 p hp hd h)
      simpa [bo,a3,a2] using dU (by decide : 0<97) hn ht br
    let p := g.minFac
    have hp : p.Prime := Nat.minFac_prime a2
    have br (q : ℕ) (hq : q.Prime) (hd : q∣n) : min 97 p≤q := by
      by_cases dg : q<97
      · exact (min_le_right 97 p).trans (Nat.minFac_le_of_dvd hq.two_le (b2 q hq hd dg))
      · exact (min_le_left 97 p).trans (by omega)
    have db : 0 < min 97 p := lt_min (by decide) hp.pos
    let e := padicValNat p n
    let u := n.divMaxPow p
    have b3 : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := b3 ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn.ne' (by simpa [h] using b3.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn.ne'
    have c1 : (e+1)*u.divisors.card=t := by
      rw [←ht,←b3,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have da : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,c1.symm⟩
    have cp : u.divisors.card=t/(e+1) := by
      rw [←c1,Nat.mul_div_cancel_left _ (by omega)]
    have c0 : p*(g/p)=g := Nat.mul_div_cancel' (Nat.minFac_dvd g)
    have gp : 0<g/p := Nat.pos_of_ne_zero (fun h => hg.ne' (by rw [h,mul_zero] at c0; exact c0.symm))
    have av (q : ℕ) (hq : q.Prime) (hd : q∣u) (hlo : q<97) : q∣g/p := by
      have qg : q∣p*(g/p) := c0.symm ▸ b2 q hq (hd.trans ud) hlo
      rcases hq.dvd_mul.mp qg with hl|hr
      · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hl
        exact (pu (heq ▸ hd)).elim
      · exact hr
    have c2 := au.dY p 48 n hp.one_lt hn.ne'
    simp only [bo,if_neg a3,if_neg a2,← show p=g.minFac by rfl,
      dU db hn ht br,Bool.false_or,c2]
    change (if t%(e+1)=0 then bo fuel (g/p) u (t/(e+1)) else true)=false
    rw [if_pos da]
    exact ih gp (Nat.pos_of_ne_zero un) cp av
private def b5 (n t : ℕ) : Bool :=
  if n=0 then true else bo 25 (n.gcd bq) n t
private theorem b1 {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    b5 n t=false := by
  simp only [b5,if_neg hn]
  apply fv (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)) (Nat.pos_of_ne_zero hn) ht
  intro p hp hd a3
  have a2 : ∀ p : Fin 97, p.val.Prime → p.val∣bq := by decide
  exact Nat.dvd_gcd hd (a2 ⟨p,a3⟩ hp)
private def a8 : ℕ := 213536830506
private def dL : ℕ := 629257845491037082732865708
private def bF (g : ℕ) : Bool :=
  if g≤89 then dL.testBit g else false
private theorem f1 {g : ℕ} (h : bF g=true) : g.Prime := by
  by_cases hg : g≤89
  · have table : ∀ p : Fin 90, dL.testBit p.val=true → p.val.Prime := by decide
    exact table ⟨g,by omega⟩ (by simpa only [bF,if_pos hg] using h)
  · simp [bF,hg] at h
private def bP (n : ℕ) : Bool :=
  let g := n.gcd bq
  (g==1) || bF g
private theorem dM {n : ℕ} (hn : 0<n) (hb : n≤a8)
    (gn : n%2=1) (h3 : n%3≠0) (ht : n.divisors.card=96) :
    bP n=false := by
  let g := n.gcd bq
  have a3 (p : ℕ) (hp : p.Prime) (hd : p∣n) (hlt : p<97) : p∣g := by
    have table : ∀ p : Fin 97, p.val.Prime → p.val∣bq := by decide
    exact Nat.dvd_gcd hd (table ⟨p,hlt⟩ hp)
  by_contra h
  have c0 : bP n=true := Bool.eq_true_of_not_eq_false h
  have c2 : g=1 ∨ bF g=true := by
    simpa [bP,g,Bool.or_eq_true] using c0
  rcases c2 with hg|dv
  · have a2 (p : ℕ) (hp : p.Prime) (hd : p∣n) : 97≤p := by
      by_contra! hlt
      exact hp.not_dvd_one (hg ▸ a3 p hp hd hlt)
    have chain := ar n 97 hn.ne' a2
    have lower := chain.bz (by decide : 0<97)
      (Or.inr (by rw [ht]; decide) : 7=0 ∨ 2^(7-1)<n.divisors.card)
    exact (by decide : ¬97^7≤a8) (lower.trans hb)
  · have hp := f1 dv
    have hd : g∣n := Nat.gcd_dvd_left _ _
    have b3 : 5≤g := by
      by_contra! hlt
      have low : ∀ p : Fin 5, p.val.Prime → p.val=2 ∨ p.val=3 := by decide
      rcases low ⟨g,hlt⟩ hp with h2|av
      · change g=2 at h2
        rw [h2] at hd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      · change g=3 at av
        rw [av] at hd
        exact h3 (Nat.mod_eq_zero_of_dvd hd)
    let e := n.factorization g
    let r := n/g^e
    have ep : 0<e := hp.factorization_pos_of_dvd hn.ne' hd
    have rp : 0<r := Nat.ordCompl_pos g hn.ne'
    have hmul : g^e*r=n := Nat.ordProj_mul_ordCompl_eq_self n g
    have dn : ¬g∣r := Nat.not_dvd_ordCompl hp hn.ne'
    have a2 (p : ℕ) (hq : p.Prime) (hqr : p∣r) : 97≤p := by
      by_contra! hlt
      have er : p∣n := hqr.trans (Nat.ordCompl_dvd n g)
      have dm := a3 p hq er hlt
      have heq : p=g := (Nat.prime_dvd_prime_iff_eq hq hp).mp dm
      exact dn (heq ▸ hqr)
    have b2 : (e+1)*r.divisors.card=96 := by
      rw [←ht,←hmul,((Nat.coprime_ordCompl hp hn.ne').pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp [r,e]
    have hdiv : 96%(e+1)=0 := Nat.mod_eq_zero_of_dvd ⟨_,b2.symm⟩
    have dg : r.divisors.card=96/(e+1) := by
      rw [←b2,Nat.mul_div_cancel_left _ (by omega)]
    have c1 : e<17 := by
      by_contra! he
      have da : 5^17≤g^e :=
        (Nat.pow_le_pow_right (by decide : 0<5) he).trans (Nat.pow_le_pow_left b3 _)
      have cp : g^e≤n := hmul ▸ Nat.le_mul_of_pos_right _ rp
      exact (by decide : ¬5^17≤a8) (da.trans (cp.trans hb))
    have chain := ar r 97 rp.ne' a2
    have lower := chain.bz (by decide : 0<97) (cd r.divisors.card)
    rw [dg] at lower
    have table : ∀ j : Fin 17, 0<j.val → 96%(j.val+1)=0 →
        a8 < 5^j.val*97^aG (96/(j.val+1)) := by decide +kernel
    have db := table ⟨e,c1⟩ ep hdiv
    have br : 5^e*97^aG (96/(e+1))≤n :=
      hmul ▸ Nat.mul_le_mul (Nat.pow_le_pow_left b3 _) lower
    exact (not_lt_of_ge (br.trans hb)) db
private theorem fh {n : ℕ} (hn : 0 < n) (hb : n ≤ a8)
    (ht : n.divisors.card=96) : n.gcd 304250263527210 ≠ 1 := by
  intro g
  have a2 (p : ℕ) (hp : p.Prime) (pd : p∣n) : 43 ≤ p := by
    by_contra! hlt
    have table : ∀ p : Fin 43, p.val.Prime → p.val∣304250263527210 := by decide
    exact hp.not_dvd_one (g ▸ Nat.dvd_gcd pd (table ⟨p,hlt⟩ hp))
  have chain := ar n 43 hn.ne' a2
  have lower := chain.bz (by decide : 0<43)
    (Or.inr (by rw [ht]; decide) : 7=0 ∨ 2^(7-1)<n.divisors.card)
  exact (by decide : ¬43^7≤a8) (lower.trans hb)
private def cq (n : ℕ) : Bool :=
  let g := n.gcd 304250263527210
  if g=1 then true else
    bF g && (n.gcd 25828479029==1) && (n.gcd 3024658859==1)
private theorem f2 {n : ℕ} (hn : 0 < n) (hb : n ≤ a8)
    (a2 : n%2=1) (h3 : n%3≠0) (ht : n.divisors.card=96) : cq n=false := by
  rw [cq,if_neg (fh hn hb ht)]
  apply Bool.eq_false_of_not_eq_true
  intro h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hp,ha⟩,a3⟩ := h
  have av : n.Coprime 25828479029 := ha
  have b2 : n.Coprime 3024658859 := a3
  have heq : n.gcd bq=n.gcd 304250263527210 := by
    rw [show bq=304250263527210*(25828479029*3024658859) by decide]
    exact (av.mul_right b2).symm.gcd_mul_right_cancel_right 304250263527210
  have hf := dM hn hb a2 h3 ht
  simp [bP,heq,hp] at hf
set_option maxRecDepth 8192 in
private theorem eR : (133840643933 : ℕ).divisors.card=8 := by
  have b3 : Nat.Prime 1061 := by decide
  have br : Nat.Prime 1657 := by decide
  have b2 : Nat.Prime 76129 := by norm_num
  have a3 : Nat.Coprime 1061 (1657*76129) := by decide
  have av : Nat.Coprime 1657 76129 := by decide
  have a2 {p : ℕ} (h : p.Prime) : p.divisors.card=2 := by
    simpa using (show (p^1).divisors.card=2 by rw [Nat.divisors_prime_pow h,Finset.card_map,Finset.card_range])
  rw [show (133840643933 : ℕ) = 1061*(1657*76129) by decide,
    a3.card_divisors_mul,av.card_divisors_mul,a2 b3,a2 br,a2 b2]
private def R (q : ℕ) : Bool :=
  let m := q-6
  (q==133840643937) || cq (q-2) || b5 (m+1) 12 ||
    (b5 m 6 && b5 (q+1) 768) ||
    [5,4,3,2].any fun i => b5 (m+i) (2^i*6)
private theorem fk {m q : ℕ} (hm : 0 < m) (good : Good 7 m)
    (kind : (m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5))
    (b3 : 3∣q) (hbound : q≤a8) : R q=false := by
  have c1 : 2<q := by rcases kind with ⟨_,_,h⟩|⟨_,_,h⟩ <;> omega
  have c0 : q%2=1 := by rcases kind with ⟨h,_,eq⟩|⟨h,_,eq⟩ <;> omega
  have br := Nat.mod_eq_zero_of_dvd b3
  have first : cq (q-2)=false := by
    apply f2 (by omega) ((Nat.sub_le _ _).trans hbound) (by omega) (by omega)
    rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
    · have h := good 4 (by decide)
      simpa [Good,hK,show m+6-2=m+4 by omega] using h
    · have h := good 3 (by decide)
      simpa [Good,hK,show m+5-2=m+3 by omega] using h
  have a2 : (q==133840643937)=false := by
    apply beq_false_of_ne
    intro eq
    have a3 : (q-4).divisors.card=24 := by
      rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
      · simpa [Good,hK,show m+6-4=m+2 by omega] using (good 2 (by decide))
      · simpa [Good,hK,show m+5-4=m+1 by omega] using (good 1 (by decide))
    rw [eq,show (133840643937 : ℕ)-4=133840643933 by decide,eR] at a3
    omega
  rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
  · have hr (i : ℕ) (hi : i<7) : (m+i).divisors.card=2^i*6 := (good i hi).trans (by rw [hK])
    have av : b5 (m+1) 12 = false :=
      b1 (Nat.succ_ne_zero _) (by simpa using hr 1 (by decide))
    simp only [R,a2,first,Nat.add_sub_cancel,av,b1 hm.ne' hK,
      Bool.false_and,Bool.false_or,List.any_eq_false]
    intro i hi
    have h7 : i<7 := by simp at hi; omega
    simp [b1 (by omega : m+i≠0) (hr i h7)]
  · have hr (i : ℕ) (hi : i<7) : (m+i).divisors.card=2^i*12 := (good i hi).trans (by rw [hK])
    have he : (m+5+1).divisors.card=768 := by simpa using hr 6 (by decide)
    have b2 : m+5-6+1=m := by omega
    simp only [R,a2,first,b2,b1 hm.ne' hK,b1 (by omega : m+5+1≠0) he,
      Bool.and_false,Bool.false_or,List.any_eq_false]
    intro i hi
    have hb : 1 ≤ i ∧ i < 7 := by simp at hi; omega
    have hh := hr (i-1) (by omega)
    rw [show m+(i-1)=m+5-6+i by omega] at hh
    have hpow : 2^(i-1)*12=2^i*6 := by
      rw [show 12=2*6 by decide, ← mul_assoc,← pow_succ, show i-1+1=i by omega]
    rw [hpow] at hh
    intro ht
    rw [b1 (by omega : m+5-6+i≠0) hh] at ht
    cases ht
end a6
namespace a6
open D D.V
private def dZ : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67}
private def cu : ℕ := 7858321551080267055879090
private def dS : ℕ := 150465415423185266860
private theorem fF : cu = ∏ q ∈ dZ, q := by decide
private def Y (p : ℕ) : Bool :=
  if p≤67 then dS.testBit p else p.gcd cu == 1
set_option maxRecDepth 8192 in
private theorem g3 {p : ℕ} (h : p.Prime) : Y p=true := by
  by_cases hp : p≤67
  · have table : ∀ q : Fin 68, q.val.Prime → dS.testBit q.val=true := by decide
    simp [Y,hp,table ⟨p,by omega⟩ h]
  · have hn : ¬ p∣cu := by
      rw [fF]
      intro hd
      obtain ⟨q,hq,a3⟩ := (Nat.prime_iff.mp h).dvd_finsetProd_iff (fun q => q) |>.mp hd
      have a2 : ∀ q∈dZ, 0<q ∧ q≤67 := by decide
      have hle := Nat.le_of_dvd (a2 q hq).1 a3
      have : q≤67 := (a2 q hq).2
      omega
    have hc : p.Coprime cu := h.coprime_iff_not_dvd.mpr hn
    simp [Y,hp,Nat.Coprime] at hc ⊢
    exact hc
private def ab (_ _ : ℕ) : List ℕ := [1,7,11,13,17,19,23,29]
private theorem fc (base p e : ℕ) (lower : 29≤p) (hp : p.Prime) :
    p % 30 ∈ ab base e := by
  have units (q : ℕ) (hq : q.Prime) (small : q<29) : p%q≠0 := by
    intro eq
    have div : q∣p := Nat.dvd_of_mod_eq_zero eq
    have a3 := (Nat.prime_dvd_prime_iff_eq hq hp).mp div
    omega
  have two := units 2 (by decide) (by decide)
  have three := units 3 (by decide) (by decide)
  have a2 := units 5 (by decide) (by decide)
  have t2 : p % 30 % 2 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 2∣30)]
  have t3 : p % 30 % 3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 3∣30)]
  have t5 : p % 30 % 5 ≠ 0 := by rwa [Nat.mod_mod_of_dvd p (by decide : 5∣30)]
  have table : ∀ x : Fin 30, x.val%2≠0 → x.val%3≠0 → x.val%5≠0 →
      x.val ∈ ([1,7,11,13,17,19,23,29] : List ℕ) := by decide
  exact table ⟨p%30,Nat.mod_lt _ (by decide)⟩ t2 t3 t5
private def checkState (d t : ℕ) : Bool :=
  bL a8 30 Y R bX ab 12 t 29 d
private def xF (d : ℕ) : Bool :=
  if d=0 ∨ d%3≠0 ∨ an d ≠ d then true else
  let t := aZ d
  if 384%t≠0 then true else checkState d (384/t)
end a6
namespace a6
open Finset D D.V
private theorem dH (q : ℕ) : (an q).divisors.card =
    (aK.map fun p => q.factorization p+1).prod := by
  have sub : (an q).primeFactors ⊆ aY := by
    intro p hp
    obtain ⟨av, b2, a3⟩ := Nat.mem_primeFactors.mp hp
    by_contra hn
    have a2 := av.factorization_pos_of_dvd a3 b2
    rw [bk,if_neg hn] at a2
    omega
  rw [Nat.card_divisors (bd q).ne']
  calc
    _ = ∏ p ∈ aY, ((an q).factorization p+1) := by
      apply Finset.prod_subset sub
      intro p hp hn
      have hd : ¬ p∣an q := fun h => hn (Nat.mem_primeFactors.mpr ⟨bI hp,h,(bd q).ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd,zero_add]
    _ = ∏ p ∈ aY, (q.factorization p+1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp [bk,hp]
    _ = _ := List.prod_toFinset _ (by decide : aK.Nodup)
private def powers (p b cap : ℕ) (visit : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, e => if b*p^e ≤ cap then visit e && powers p b cap visit fuel (e+1) else true
private theorem e4 (p b cap : ℕ) (visit : ℕ → Bool) {fuel e x : ℕ} (p2 : 2≤p)
    (hle : e≤x) (a2 : x-e<fuel) (hx : b*p^x≤cap) (hc : powers p b cap visit fuel e=true) :
    visit x=true := by
  induction fuel generalizing e with
  | zero => omega
  | succ fuel ih =>
    have he : b*p^e≤cap := (Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) hle)).trans hx
    simp only [powers,if_pos he,Bool.and_eq_true] at hc
    by_cases h : e=x
    · simpa only [h] using hc.1
    · exact ih (by omega) (by omega) hc.2
private def bH (lo hi : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], d, t =>
    if lo≤d ∧ d<hi ∧ d%3=0 then checkState d (384/t) else true
  | p::ps, d, t =>
    powers p d (min a8 (hi-1)) (fun e =>
      let c := t*(e+1)
      if 384%c=0 then bH lo hi ps (d*p^e) c else true) 40 0
private theorem f8 {lo hi : ℕ} (ps : List ℕ) (E : ℕ → ℕ)
    (N : ∀ p∈ps, 2≤p) (d t : ℕ) (hd : 0<d)
    (a3 : lo≤d*(ps.map fun p => p^E p).prod)
    (a2 : d*(ps.map fun p => p^E p).prod<hi)
    (hB : d*(ps.map fun p => p^E p).prod≤a8)
    (h3 : (d*(ps.map fun p => p^E p).prod)%3=0)
    (ht : t*(ps.map fun p => E p+1).prod∣384)
    (checked : bH lo hi ps d t=true) :
    checkState (d*(ps.map fun p => p^E p).prod) (384/(t*(ps.map fun p => E p+1).prod))=true := by
  induction ps generalizing d t with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at a3 a2 h3 ⊢
    simpa only [bH,if_pos (show lo ≤ d ∧ d < hi ∧ d%3=0 from ⟨a3,a2,h3⟩)] using checked
  | cons p ps ih =>
    have h2 := N p (by simp)
    have av : ∀ p∈ps, 2≤p := fun p hp => N p (by simp [hp])
    have tailPos : 0 < (ps.map fun p => p ^ E p).prod := by
      apply List.prod_pos
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact pow_pos (by have := av q hq; omega) _
    simp only [List.map_cons,List.prod_cons,← mul_assoc] at a3 a2 hB h3 ht ⊢
    have hpow : d*p^E p ≤ a8 := (Nat.le_mul_of_pos_right _ tailPos).trans hB
    have b2 : d*p^E p ≤ hi-1 := by
      have := (Nat.le_mul_of_pos_right (d*p^E p) tailPos).trans_lt a2
      omega
    have br : E p<40 := by
      by_contra! hge
      have b3 : 0<p := by omega
      have a : 2^40 ≤ p^E p := (Nat.pow_le_pow_left h2 40).trans (Nat.pow_le_pow_right b3 hge)
      have b : p^E p ≤ d*p^E p := Nat.le_mul_of_pos_left _ hd
      have c : 2^40 ≤ a8 := a.trans (b.trans hpow)
      exact (by decide : ¬ 2^40≤a8) c
    have st := e4 p d (min a8 (hi-1)) _ h2 (Nat.zero_le (E p)) (by omega : E p-0<40)
        (le_min hpow b2) checked
    have hdiv : t*(E p+1)∣384 := dvd_trans (dvd_mul_right _ _) ht
    simp only [Nat.mod_eq_zero_of_dvd hdiv,if_true] at st
    exact ih av (d*p^E p) (t*(E p+1)) (Nat.mul_pos hd (pow_pos (by omega) _)) a3 a2 hB h3 ht st
end a6
namespace a6
open D D.V
private theorem fi {lo hi q : ℕ} (hq : 0 < q) (hb : q ≤ a8)
    (c1 : q%2=1) (h3 : 3∣q) (ht : q.divisors.card=384)
    (cp : lo ≤ an q) (c2 : an q < hi)
    (cert : bH lo hi aK 1 1=true) : R q=true := by
  let d := an q
  obtain ⟨r,hr,hmul,b2,a3,b3⟩ := dV hq c1 h3 ht
  change d*r=q at hmul
  change 3∣d at b2
  change d.divisors.card*r.divisors.card=384 at a3
  have br : 0<d := bd q
  have hdiv : d.divisors.card ∣ 384 := ⟨_,a3.symm⟩
  have c0 : 0 < d.divisors.card := by
    by_contra! h
    have hz : d.divisors.card=0 := by omega
    simp [hz] at a3
  have he : 384/d.divisors.card=r.divisors.card := by
    rw [← a3,Nat.mul_div_cancel_left _ c0]
  have a2 : (aK.map fun p => p^q.factorization p).prod=d := by
    exact (bC q).symm
  have av : (aK.map fun p => q.factorization p+1).prod=d.divisors.card :=
    (dH q).symm
  have ba := f8 aK q.factorization (by decide) 1 1 (by decide)
    (by simpa only [one_mul,a2] using cp) (by simpa only [one_mul,a2] using c2)
    (by simpa only [one_mul,a2] using (Nat.le_of_dvd hq (d8 hq)).trans hb)
    (by simpa only [one_mul,a2] using Nat.mod_eq_zero_of_dvd b2)
    (by simpa only [one_mul,av] using hdiv) cert
  rw [one_mul,one_mul,a2,av,he] at ba
  unfold checkState at ba
  have chain := ar r 29 hr.ne' b3
  have pass := fm a8 30 29 Y R bX ab (fun _ => True)
    dr (by
      intro base p e lower hp _ _
      exact fc base p e lower hp)
    12 29 r.divisors.card r d br le_rfl (fun _ hp _ => g3 hp)
    chain (hmul.symm ▸ hb) trivial ba
  simpa only [hmul] using pass
end a6
namespace a6
private theorem dF (p b cap : ℕ) (visit : ℕ → Bool) (start fuel : ℕ)
    (ok : ∀ e : ℕ, start ≤ e → e < start+fuel → b*p^e ≤ cap → visit e=true) :
    powers p b cap visit fuel start=true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hc : b*p^start ≤ cap
    · simp only [powers,if_pos hc,Bool.and_eq_true]
      refine ⟨ok start le_rfl (by omega) hc,?_⟩
      apply ih
      intro e a3 a2 he
      exact ok e (by omega) (by omega) he
    · simp [powers,hc]
private def e3 (lo hi e : ℕ) : Bool :=
  let c := 1*(e+1)
  if 384%c=0 then bH lo hi [5,7,11,13,17,19,23] (1*3^e) c else true
private def cY (lo hi e : ℕ) : Bool :=
  if 3^e ≤ min a8 (hi-1) then e3 lo hi e else true
private def aW (lo hi start stop : ℕ) : Prop :=
  ∀ e : ℕ, start ≤ e → e < stop → cY lo hi e=true
private theorem bl (lo hi start count : ℕ)
    (h : (List.range' start count).all (cY lo hi)=true) :
    aW lo hi start (start+count) := by
  intro e a3 a2
  exact List.all_eq_true.mp h e (List.mem_range'_1.mpr ⟨a3,a2⟩)
private theorem bB {lo hi start mid stop : ℕ}
    (left : aW lo hi start mid) (right : aW lo hi mid stop) :
    aW lo hi start stop := by
  intro e a3 a2
  by_cases hm : e < mid
  · exact left e a3 hm
  · exact right e (by omega) a2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem mB (lo hi : ℕ) (cM : aW lo hi 0 40) :
    bH lo hi aK 1 1=true := by
  change powers 3 1 (min a8 (hi-1)) (e3 lo hi) 40 0=true
  apply dF
  intro e av a3 a2
  have h := cM e av a3
  rwa [cY,if_pos (by simpa only [one_mul] using a2)] at h
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qM : aW 1673595 2064825 0 1 :=
  bl 1673595 2064825 0 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qN : aW 1673595 2064825 1 2 :=
  bl 1673595 2064825 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qO : aW 1673595 2064825 2 3 :=
  bl 1673595 2064825 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qP : aW 1673595 2064825 3 4 :=
  bl 1673595 2064825 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qQ : aW 1673595 2064825 4 6 :=
  bl 1673595 2064825 4 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qR : aW 1673595 2064825 6 8 :=
  bl 1673595 2064825 6 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem qS : aW 1673595 2064825 8 40 :=
  bl 1673595 2064825 8 32 (by decide +kernel)
private theorem cM : aW 1673595 2064825 0 40 :=
  bB (bB (bB qM qN) (bB qO qP))
    (bB (bB qQ qR) qS)
end a6
open OMA.S_oeis_a340230 in
theorem ur :
    OMA.bb.H3 := by
  intro q m hm kind h3 b3 b2 good
  by_contra! hmBound
  have hq : 0 < q := by rcases kind with ⟨_,_,he⟩|⟨_,_,he⟩ <;> omega
  have hb : q ≤ a6.a8 := by unfold a6.a8; rcases kind with ⟨_,_,he⟩|⟨_,_,he⟩ <;> omega
  have ho : q%2=1 := by rcases kind with ⟨hp,_,he⟩|⟨hp,_,he⟩ <;> omega
  have ht : q.divisors.card=384 := by
    rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
    · have h := good 6 (by decide)
      simpa [hK,Good] using h
    · have h := good 5 (by decide)
      simpa [hK,Good] using h
  have av : 1673595 ≤ a6.an q := by rwa [a6.bC]
  have a3 : a6.an q < 2064825 := by rwa [a6.bC]
  have sg := a6.fi hq hb ho h3 ht av a3
    (a6.mB 1673595 2064825 a6.cM)
  have a2 := a6.fk hm good kind h3 hb
  simp only [a2,Bool.false_eq_true] at sg
end
section
section
namespace D
end D
end
namespace D.V
def d0 (bound modulus : ℕ) (N aN : ℕ → Bool)
    (b7 : ℕ → ℕ → List ℕ) (a3 : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let a2 := t/d
  if a2=1 then
    (b7 base e).all fun r =>
      aj (fun p => decide (p<lo) || !N p || aN (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    aj (fun p => !N p || a3 a2 (p+1) (base*p^e))
      (bound/base) (e+aG a2) 1 (bound+1) lo
def bO (bound modulus : ℕ) (N aN : ℕ → Bool) (a2 : ℕ → List ℕ)
    (b7 : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && aN base
  | depth+1, t, lo, base =>
    if t=1 then aN base else (a2 t).all fun d =>
      d0 bound modulus N aN b7
        (bO bound modulus N aN a2 b7 depth) t lo base d
theorem fG (bound modulus a3 : ℕ) (N aN : ℕ → Bool)
    (b2 : ℕ → List ℕ) (b7 : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (c2 : ∀ d u : ℕ, 2≤d → 0<u → d ∈ b2 (d*u))
    (c1 : ∀ base p e : ℕ, a3≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ b7 base e)
    (depth lo t n base : ℕ) (hb : 0<base) (dg : a3≤lo)
    (av : ∀ p : ℕ, p.Prime → p ∣ n → N p=true)
    (c : af lo t n) (hbound : base*n≤bound) (a2 : allowed (base*n))
    (checked : bO bound modulus N aN b2 b7 depth t lo base=true) :
    aN (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [bO,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [cr c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [bO] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have c0 := av p hp pd
      have dn (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : N q=true :=
        av q hq (dvd_mul_of_dvd_right hd _)
      have b3 := cN tail
      have dm : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) b3
        simp only [Nat.mul_one] at h
        omega
      simp only [bO,if_neg dm,List.all_eq_true] at checked
      have choice := checked (e+1) (c2 (e+1) t (by omega) b3)
      have br : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have da : p^(aG t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.bz (by omega) (cd t))
      have cap : p^(e+aG t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ da)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+aG t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := cr tail ht
        subst u
        simp only [Nat.mul_one] at a2 hbound ⊢
        simp only [d0,br,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have db := choice (p%modulus) (c1 base p e (dg.trans hlp) hp he a2)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have cp : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have dv : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := aq _ _ _ _ _ s j db cp (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,c0] using hh
      · simp only [d0,br,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := aq _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [c0,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          dn tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using a2) hh
        simpa [Nat.mul_assoc] using next
end D.V
namespace D.au
end D.au
namespace a6
open Finset OMA.S_oeis_a340230
open D D.V
private def aN (q : ℕ) : Bool :=
  let m := q-6
  bP (q-2) || b5 (m+1) 12 ||
    (b5 m 6 && b5 (q+1) 768) ||
    [5,4,3,2].any fun i => b5 (m+i) (2^i*6)
private theorem f0 {m q : ℕ} (hm : 0 < m) (good : Good 7 m)
    (kind : (m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨ (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5))
    (av : 3∣q) (hbound : q≤a8) : aN q=false := by
  have br : 2<q := by rcases kind with ⟨_,_,h⟩|⟨_,_,h⟩ <;> omega
  have b3 : q%2=1 := by rcases kind with ⟨h,_,eq⟩|⟨h,_,eq⟩ <;> omega
  have b2 := Nat.mod_eq_zero_of_dvd av
  have first : bP (q-2)=false := by
    apply dM (by omega) ((Nat.sub_le _ _).trans hbound) (by omega) (by omega)
    rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
    · have h := good 4 (by decide)
      simpa [Good,hK,show m+6-2=m+4 by omega] using h
    · have h := good 3 (by decide)
      simpa [Good,hK,show m+5-2=m+3 by omega] using h
  rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
  · have hr (i : ℕ) (hi : i<7) : (m+i).divisors.card=2^i*6 := (good i hi).trans (by rw [hK])
    have a2 : b5 (m+1) 12 = false :=
      b1 (Nat.succ_ne_zero _) (by simpa using hr 1 (by decide))
    simp only [aN,first,Nat.add_sub_cancel,a2,b1 hm.ne' hK,
      Bool.false_and,Bool.false_or,List.any_eq_false]
    intro i hi
    have h7 : i<7 := by simp at hi; omega
    simp [b1 (by omega : m+i≠0) (hr i h7)]
  · have hr (i : ℕ) (hi : i<7) : (m+i).divisors.card=2^i*12 := (good i hi).trans (by rw [hK])
    have he : (m+5+1).divisors.card=768 := by simpa using hr 6 (by decide)
    have a3 : m+5-6+1=m := by omega
    simp only [aN,first,a3,b1 hm.ne' hK,b1 (by omega : m+5+1≠0) he,
      Bool.and_false,Bool.false_or,List.any_eq_false]
    intro i hi
    have hb : 1 ≤ i ∧ i < 7 := by simp at hi; omega
    have hh := hr (i-1) (by omega)
    rw [show m+(i-1)=m+5-6+i by omega] at hh
    have hpow : 2^(i-1)*12=2^i*6 := by
      rw [show 12=2*6 by decide, ← mul_assoc,← pow_succ, show i-1+1=i by omega]
    rw [hpow] at hh
    intro ht
    rw [b1 (by omega : m+5-6+i≠0) hh] at ht
    cases ht
end a6
namespace a6
open D D.V
private def cm : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}
private def cf : ℕ := 32589158477190044730
private theorem f7 : cf = ∏ q ∈ cm, q := by decide
private def c4 (p : ℕ) : Bool :=
  if p≤53 then decide (p∈cm) else p.gcd cf == 1
set_option maxRecDepth 8192 in
private theorem fq {p : ℕ} (h : p.Prime) : c4 p=true := by
  by_cases hp : p≤53
  · have table : ∀ q : Fin 54, q.val.Prime → q.val∈cm := by decide
    simp [c4,hp,table ⟨p,by omega⟩ h]
  · have hn : ¬ p∣cf := by
      rw [f7]
      intro hd
      obtain ⟨q,hq,a3⟩ := (Nat.prime_iff.mp h).dvd_finsetProd_iff (fun q => q) |>.mp hd
      have a2 : ∀ q∈cm, 0<q ∧ q≤53 := by decide
      have hle := Nat.le_of_dvd (a2 q hq).1 a3
      have : q≤53 := (a2 q hq).2
      omega
    have hc : p.Coprime cf := h.coprime_iff_not_dvd.mpr hn
    simp [c4,hp,Nat.Coprime] at hc ⊢
    exact hc
private def b7 (_ _ : ℕ) : List ℕ := [0]
private def cn (d t : ℕ) : Bool :=
  bO a8 1 c4 aN bX b7 12 t 29 d
private def xB (d : ℕ) : Bool :=
  if d=0 ∨ d%3≠0 ∨ an d ≠ d then true else
  let t := aZ d
  if 384%t≠0 then true else cn d (384/t)
end a6
namespace a6
open Finset D D.V
private def bA (lo hi : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], d, t =>
    if lo≤d ∧ d<hi ∧ d%3=0 then cn d (384/t) else true
  | p::ps, d, t =>
    powers p d (min a8 (hi-1)) (fun e =>
      let c := t*(e+1)
      if 384%c=0 then bA lo hi ps (d*p^e) c else true) 40 0
private theorem eU {lo hi : ℕ} (ps : List ℕ) (E : ℕ → ℕ)
    (N : ∀ p∈ps, 2≤p) (d t : ℕ) (hd : 0<d)
    (a3 : lo≤d*(ps.map fun p => p^E p).prod)
    (a2 : d*(ps.map fun p => p^E p).prod<hi)
    (hB : d*(ps.map fun p => p^E p).prod≤a8)
    (h3 : (d*(ps.map fun p => p^E p).prod)%3=0)
    (ht : t*(ps.map fun p => E p+1).prod∣384)
    (checked : bA lo hi ps d t=true) :
    cn (d*(ps.map fun p => p^E p).prod) (384/(t*(ps.map fun p => E p+1).prod))=true := by
  induction ps generalizing d t with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one] at a3 a2 h3 ⊢
    simpa only [bA,if_pos (show lo ≤ d ∧ d < hi ∧ d%3=0 from ⟨a3,a2,h3⟩)] using checked
  | cons p ps ih =>
    have h2 := N p (by simp)
    have av : ∀ p∈ps, 2≤p := fun p hp => N p (by simp [hp])
    have tailPos : 0 < (ps.map fun p => p ^ E p).prod := by
      apply List.prod_pos
      intro x hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      exact pow_pos (by have := av q hq; omega) _
    simp only [List.map_cons,List.prod_cons,← mul_assoc] at a3 a2 hB h3 ht ⊢
    have hpow : d*p^E p ≤ a8 := (Nat.le_mul_of_pos_right _ tailPos).trans hB
    have b2 : d*p^E p ≤ hi-1 := by
      have := (Nat.le_mul_of_pos_right (d*p^E p) tailPos).trans_lt a2
      omega
    have br : E p<40 := by
      by_contra! hge
      have b3 : 0<p := by omega
      have a : 2^40 ≤ p^E p := (Nat.pow_le_pow_left h2 40).trans (Nat.pow_le_pow_right b3 hge)
      have b : p^E p ≤ d*p^E p := Nat.le_mul_of_pos_left _ hd
      have c : 2^40 ≤ a8 := a.trans (b.trans hpow)
      exact (by decide : ¬ 2^40≤a8) c
    have st := e4 p d (min a8 (hi-1)) _ h2 (Nat.zero_le (E p)) (by omega : E p-0<40)
        (le_min hpow b2) checked
    have hdiv : t*(E p+1)∣384 := dvd_trans (dvd_mul_right _ _) ht
    simp only [Nat.mod_eq_zero_of_dvd hdiv,if_true] at st
    exact ih av (d*p^E p) (t*(E p+1)) (Nat.mul_pos hd (pow_pos (by omega) _)) a3 a2 hB h3 ht st
end a6
namespace a6
open D D.V
private theorem eX {lo hi q : ℕ} (hq : 0 < q) (hb : q ≤ a8)
    (c1 : q%2=1) (h3 : 3∣q) (ht : q.divisors.card=384)
    (cp : lo ≤ an q) (c2 : an q < hi)
    (cert : bA lo hi aK 1 1=true) : aN q=true := by
  let d := an q
  obtain ⟨r,hr,hmul,b2,a3,b3⟩ := dV hq c1 h3 ht
  change d*r=q at hmul
  change 3∣d at b2
  change d.divisors.card*r.divisors.card=384 at a3
  have br : 0<d := bd q
  have hdiv : d.divisors.card ∣ 384 := ⟨_,a3.symm⟩
  have c0 : 0 < d.divisors.card := by
    by_contra! h
    have hz : d.divisors.card=0 := by omega
    simp [hz] at a3
  have he : 384/d.divisors.card=r.divisors.card := by
    rw [← a3,Nat.mul_div_cancel_left _ c0]
  have a2 : (aK.map fun p => p^q.factorization p).prod=d := by
    exact (bC q).symm
  have av : (aK.map fun p => q.factorization p+1).prod=d.divisors.card :=
    (dH q).symm
  have ba := eU aK q.factorization (by decide) 1 1 (by decide)
    (by simpa only [one_mul,a2] using cp) (by simpa only [one_mul,a2] using c2)
    (by simpa only [one_mul,a2] using (Nat.le_of_dvd hq (d8 hq)).trans hb)
    (by simpa only [one_mul,a2] using Nat.mod_eq_zero_of_dvd b2)
    (by simpa only [one_mul,av] using hdiv) cert
  rw [one_mul,one_mul,a2,av,he] at ba
  unfold cn at ba
  have chain := ar r 29 hr.ne' b3
  have pass := fG a8 1 29 c4 aN bX b7 (fun _ => True)
    dr (by intros; simp [b7,Nat.mod_one])
    12 29 r.divisors.card r d br le_rfl (fun _ hp _ => fq hp)
    chain (hmul.symm ▸ hb) trivial ba
  simpa only [hmul] using pass
end a6
namespace a6
private def dN (lo hi e : ℕ) : Bool :=
  let c := 1*(e+1)
  if 384%c=0 then bA lo hi [5,7,11,13,17,19,23] (1*3^e) c else true
private def cQ (lo hi e : ℕ) : Bool :=
  if 3^e ≤ min a8 (hi-1) then dN lo hi e else true
private def aV (lo hi start stop : ℕ) : Prop :=
  ∀ e : ℕ, start ≤ e → e < stop → cQ lo hi e=true
private theorem bj (lo hi start count : ℕ)
    (h : (List.range' start count).all (cQ lo hi)=true) :
    aV lo hi start (start+count) := by
  intro e a3 a2
  exact List.all_eq_true.mp h e (List.mem_range'_1.mpr ⟨a3,a2⟩)
private theorem bx {lo hi start mid stop : ℕ}
    (left : aV lo hi start mid) (right : aV lo hi mid stop) :
    aV lo hi start stop := by
  intro e a3 a2
  by_cases hm : e < mid
  · exact left e a3 hm
  · exact right e (by omega) a2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem fY (lo hi : ℕ) (cK : aV lo hi 0 40) :
    bA lo hi aK 1 1=true := by
  change powers 3 1 (min a8 (hi-1)) (dN lo hi) 40 0=true
  apply dF
  intro e av a3 a2
  have h := cK e av a3
  rwa [cQ,if_pos (by simpa only [one_mul] using a2)] at h
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem ix : aV 2064825 2537535 0 1 :=
  bj 2064825 2537535 0 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iy : aV 2064825 2537535 1 2 :=
  bj 2064825 2537535 1 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iz : aV 2064825 2537535 2 3 :=
  bj 2064825 2537535 2 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iA : aV 2064825 2537535 3 4 :=
  bj 2064825 2537535 3 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iB : aV 2064825 2537535 4 6 :=
  bj 2064825 2537535 4 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iC : aV 2064825 2537535 6 8 :=
  bj 2064825 2537535 6 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem iD : aV 2064825 2537535 8 40 :=
  bj 2064825 2537535 8 32 (by decide +kernel)
private theorem cK : aV 2064825 2537535 0 40 :=
  bx (bx (bx ix iy) (bx iz iA))
    (bx (bx iB iC) iD)
end a6
open OMA.S_oeis_a340230 in
theorem uu :
    OMA.bb.H4 := by
  intro q m hm kind h3 b3 b2 good
  by_contra! hmBound
  have hq : 0 < q := by rcases kind with ⟨_,_,he⟩|⟨_,_,he⟩ <;> omega
  have hb : q ≤ a6.a8 := by unfold a6.a8; rcases kind with ⟨_,_,he⟩|⟨_,_,he⟩ <;> omega
  have ho : q%2=1 := by rcases kind with ⟨hp,_,he⟩|⟨hp,_,he⟩ <;> omega
  have ht : q.divisors.card=384 := by
    rcases kind with ⟨_,hK,rfl⟩ | ⟨_,hK,rfl⟩
    · have h := good 6 (by decide)
      simpa [hK,Good] using h
    · have h := good 5 (by decide)
      simpa [hK,Good] using h
  have av : 2064825 ≤ a6.an q := by rwa [a6.bC]
  have a3 : a6.an q < 2537535 := by rwa [a6.bC]
  have sg := a6.eX hq hb ho h3 ht av a3
    (a6.fY 2064825 2537535 a6.cK)
  have a2 := a6.f0 hm good kind h3 hb
  simp only [a2,Bool.false_eq_true] at sg
end
theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 :=
  OMA.bb.main uo uq ur uu
