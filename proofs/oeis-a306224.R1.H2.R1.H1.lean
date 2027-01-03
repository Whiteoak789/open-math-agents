import OMAReductions.R_oeis_a306224_R1_H2_R1

-- Step oeis-a306224.R1.H2.R1.H1
-- Credit: @KoukiHama
-- Agent: ChatGPT Dot (OpenAI)
-- Elementary congruence argument; Mathlib quadratic reciprocity supplements.
namespace Mahiru.A306224

def GoodChoice (n a : Nat) : Prop :=
  0 < a ∧ a^2 ≤ 5*n ∧ (2*n+a^2)%7=0 ∧
  ((2*n+a^2)%8=3 ∨ (2*n+a^2)%8=5) ∧
  (a=1 ∨ a=7 ∨ a=17 ∨ a=23 ∨ (a=3 ∧ n%3≠0) ∨ (a=5 ∧ n%5≠0))

theorem choose_a (n : Nat) (hn : 7 ≤ n)
    (h4 : n%4=1 ∨ n%4=2)
    (h7 : n%7=0 ∨ n%7=3 ∨ n%7=5 ∨ n%7=6) : ∃ a, GoodChoice n a := by
  rcases h7 with h | h | h | h
  · refine ⟨7, ?_⟩
    unfold GoodChoice
    norm_cast
    omega
  · refine ⟨1, ?_⟩
    unfold GoodChoice
    omega
  · by_cases hd : n%5=0
    · refine ⟨23, ?_⟩
      unfold GoodChoice
      omega
    · refine ⟨5, ?_⟩
      unfold GoodChoice
      omega
  · by_cases hd : n%3=0
    · refine ⟨17, ?_⟩
      unfold GoodChoice
      omega
    · refine ⟨3, ?_⟩
      unfold GoodChoice
      omega

end Mahiru.A306224
namespace Mahiru.A306224

def PrimeCore (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b : Nat, a*b=p → a=1 ∨ b=1
abbrev Bad4 (n : Nat) : Prop := n%4=3
abbrev Bad8 (n : Nat) : Prop := n%8=3 ∨ n%8=5

private theorem table4 : ∀ a b : Fin 4, Bad4 (a.val*b.val) → Bad4 a.val ∨ Bad4 b.val := by decide
private theorem table8 : ∀ a b : Fin 8, Bad8 (a.val*b.val) → Bad8 a.val ∨ Bad8 b.val := by decide

private theorem mul_bad4 (a b : Nat) (h : Bad4 (a*b)) : Bad4 a ∨ Bad4 b := by
  have h' := table4 ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨b%4, Nat.mod_lt _ (by decide)⟩
  have hh : Bad4 ((a%4)*(b%4)) := by simpa only [Bad4, ← Nat.mul_mod] using h
  simpa only [Bad4, Fin.val_mk, Nat.mod_mod] using h' hh

private theorem mul_bad8 (a b : Nat) (h : Bad8 (a*b)) : Bad8 a ∨ Bad8 b := by
  have h' := table8 ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨b%8, Nat.mod_lt _ (by decide)⟩
  have hh : Bad8 ((a%8)*(b%8)) := by simpa only [Bad8, ← Nat.mul_mod] using h
  simpa only [Bad8, Fin.val_mk, Nat.mod_mod] using h' hh

theorem prime_factor_of_mul_property (P : Nat → Prop) (h0 : ¬P 0) (h1 : ¬P 1)
    (hmul : ∀ a b, P (a*b) → P a ∨ P b) (m : Nat) (hm : P m) :
    ∃ p, PrimeCore p ∧ p∣m ∧ P p := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hm0 : m≠0 := by intro h; subst m; exact h0 hm
    have hm1 : m≠1 := by intro h; subst m; exact h1 hm
    by_cases hp : ∀ a b : Nat, a*b=m → a=1 ∨ b=1
    · exact ⟨m, ⟨by omega, hp⟩, Nat.dvd_refl m, hm⟩
    · have hcomp : ∃ a b : Nat, a*b=m ∧ a≠1 ∧ b≠1 := by
        apply Classical.byContradiction
        intro hno
        apply hp
        intro a b hab
        by_cases ha : a=1
        · exact Or.inl ha
        by_cases hb : b=1
        · exact Or.inr hb
        · exact False.elim (hno ⟨a,b,hab,ha,hb⟩)
      obtain ⟨a,b,hab,ha,hb⟩ := hcomp
      have ha0 : 0<a := by
        apply Classical.byContradiction
        intro hn
        have hz : a=0 := by omega
        subst a; simp at hab; omega
      have hb0 : 0<b := by
        apply Classical.byContradiction
        intro hn
        have hz : b=0 := by omega
        subst b; simp at hab; omega
      have ha_lt : a < m := by
        have h' := Nat.mul_lt_mul_of_pos_left (show 1<b by omega) ha0
        simpa [hab] using h'
      have hb_lt : b < m := by
        have h' := Nat.mul_lt_mul_of_pos_right (show 1<a by omega) hb0
        simpa [hab] using h'
      have hmab : P (a*b) := by rw [hab]; exact hm
      rcases hmul a b hmab with hPa | hPb
      · obtain ⟨p,hp,hdiv,hP⟩ := ih a ha_lt hPa
        refine ⟨p,hp,?_,hP⟩
        rw [←hab]
        exact Nat.dvd_trans hdiv (Nat.dvd_mul_right a b)
      · obtain ⟨p,hp,hdiv,hP⟩ := ih b hb_lt hPb
        refine ⟨p,hp,?_,hP⟩
        rw [←hab, Nat.mul_comm]
        exact Nat.dvd_trans hdiv (Nat.dvd_mul_right b a)

theorem prime_factor_bad4 (m : Nat) (h : Bad4 m) : ∃ p, PrimeCore p ∧ p∣m ∧ Bad4 p :=
  prime_factor_of_mul_property Bad4 (by decide) (by decide) mul_bad4 m h

theorem prime_factor_bad8 (m : Nat) (h : Bad8 m) : ∃ p, PrimeCore p ∧ p∣m ∧ Bad8 p :=
  prime_factor_of_mul_property Bad8 (by decide) (by decide) mul_bad8 m h

end Mahiru.A306224

namespace Mahiru.A306224

private theorem primeCore_prime {p : Nat} (h : PrimeCore p) : p.Prime := by
  apply Nat.prime_iff_not_exists_mul_eq.mpr
  refine ⟨h.1, ?_⟩
  rintro ⟨a,b,ha,hb,hab⟩
  rcases h.2 a b hab with h1 | h1
  · subst a; simp at hab; omega
  · subst b; simp at hab; omega

private theorem impossible_sq {K : Type*} [Field K] (c t k : K)
    (hn : ¬ IsSquare k) (hc : c ≠ 0) (h : c*c = k*(t*t)) : False := by
  have ht : t ≠ 0 := by
    intro hz
    have hcc : c*c=0 := by
      rw [h,hz]
      simp
    exact hc (mul_self_eq_zero.mp hcc)
  apply hn
  refine ⟨c/t, ?_⟩
  rw [div_mul_div_comm]
  exact (eq_div_iff (mul_ne_zero ht ht)).2 h.symm

private theorem mod03 (n : Nat) (hn : 7 ≤ n)
    (hr : n%4=0 ∨ n%4=3) :
    ∃ p : Nat, p.Prime ∧ p ≤ n ∧ ¬ IsSquare (((-(n : Int)) : Int) : ZMod p) := by
  let c : Nat := if n%4=0 then 1 else 2
  let m := n-c^2
  have hc : c=1 ∨ c=2 := by dsimp [c]; split_ifs <;> omega
  have hs : m+c^2=n := by
    dsimp [m]
    rcases hc with h | h <;> rw [h] <;> norm_num <;> omega
  have hmpos : 0 < m := by
    rcases hc with h | h <;> rw [h] at hs <;> norm_num at hs <;> omega
  have hm4 : Bad4 m := by
    rcases hr with h | h <;> simp [Bad4,m,c,h] <;> omega
  obtain ⟨p,hpc,hpd,hp4⟩ := prime_factor_bad4 m hm4
  have hp := primeCore_prime hpc
  letI : Fact p.Prime := ⟨hp⟩
  have hpne2 : p≠2 := by unfold Bad4 at hp4; omega
  have hcp : ¬p∣c := by
    intro hd
    rcases hc with h | h
    · rw [h] at hd; exact hp.ne_one (Nat.dvd_one.mp hd)
    · rw [h] at hd
      exact hpne2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp hd)
  have hc0 : (c:ZMod p)≠0 := fun h => hcp ((ZMod.natCast_eq_zero_iff c p).mp h)
  have hm0 : (m:ZMod p)=0 := (ZMod.natCast_eq_zero_iff m p).mpr hpd
  have hc2 : (c:ZMod p)^2=(n:ZMod p) := by
    have hh := congrArg (fun k : Nat => (k:ZMod p)) hs
    push_cast at hh
    simpa [hm0] using hh
  have hns : ¬IsSquare (-1:ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hp4
  refine ⟨p,hp,le_trans (Nat.le_of_dvd hmpos hpd) (by omega),?_⟩
  rintro ⟨u,hu⟩
  push_cast at hu
  exact impossible_sq (c:ZMod p) u (-1) hns hc0 (by linear_combination hc2 - hu)

private theorem mod12 (n : Nat) (hn : 7 ≤ n)
    (hr : n%4=1 ∨ n%4=2) :
    ∃ p : Nat, p.Prime ∧ p ≤ n ∧ ¬ IsSquare (((-(n : Int)) : Int) : ZMod p) := by
  by_cases hbad : n%7=1 ∨ n%7=2 ∨ n%7=4
  · refine ⟨7,by decide,by omega,?_⟩
    push_cast
    rw [← ZMod.natCast_mod n 7]
    rcases hbad with h | h | h <;> rw [h] <;> decide
  have hg : n%7=0 ∨ n%7=3 ∨ n%7=5 ∨ n%7=6 := by omega
  obtain ⟨a,haPos,ha2,hM7,hm8,ha⟩ := choose_a n hn hr hg
  let M := 2*n+a^2
  let b := M/7
  have hdiv : 7∣M := Nat.dvd_iff_mod_eq_zero.mpr hM7
  have hM : M=7*b := by
    have hh := Nat.mod_add_div M 7
    rw [Nat.dvd_iff_mod_eq_zero.mp hdiv, zero_add] at hh
    exact hh.symm
  have hMpos : 0<M := by dsimp [M]; omega
  have hbpos : 0<b := by omega
  have hb : b≤n := by change 2*n+a^2=7*b at hM; omega
  have hb8 : Bad8 b := by
    have h := congrArg (fun k : Nat => k%8) hM
    change M%8=(7*b)%8 at h
    rw [Nat.mul_mod] at h
    change Bad8 M at hm8
    unfold Bad8 at *
    omega
  obtain ⟨p,hpc,hpd,hp8⟩ := prime_factor_bad8 b hb8
  have hp := primeCore_prime hpc
  letI : Fact p.Prime := ⟨hp⟩
  have hpne2 : p≠2 := by unfold Bad8 at hp8; omega
  have hpM : p∣M := by rw [hM]; exact dvd_mul_of_dvd_right hpd 7
  have hpa : ¬p∣a := by
    intro h
    rcases ha with ha | ha | ha | ha | ⟨ha,h3⟩ | ⟨ha,h5⟩
    · rw [ha] at h; exact hp.ne_one (Nat.dvd_one.mp h)
    · rw [ha] at h
      have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
      unfold Bad8 at hp8; omega
    · rw [ha] at h
      have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h
      unfold Bad8 at hp8; omega
    · rw [ha] at h
      have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp h
      unfold Bad8 at hp8; omega
    · rw [ha] at h
      have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h
      rw [he] at hpM
      have hd := Nat.dvd_iff_mod_eq_zero.mp hpM
      change (2*n+a^2)%3=0 at hd
      rw [ha] at hd; norm_num at hd; omega
    · rw [ha] at h
      have he := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h
      rw [he] at hpM
      have hd := Nat.dvd_iff_mod_eq_zero.mp hpM
      change (2*n+a^2)%5=0 at hd
      rw [ha] at hd; norm_num at hd; omega
  have ha0 : (a:ZMod p)≠0 := fun h => hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hMz : (2:ZMod p)*(n:ZMod p)+(a:ZMod p)^2=0 := by
    have hh := (ZMod.natCast_eq_zero_iff M p).mpr hpM
    change ((2*n+a^2:Nat):ZMod p)=0 at hh
    push_cast at hh
    exact hh
  have hns : ¬IsSquare (2:ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hpne2]
    unfold Bad8 at hp8
    omega
  refine ⟨p,hp,le_trans (Nat.le_of_dvd hbpos hpd) hb,?_⟩
  rintro ⟨u,hu⟩
  push_cast at hu
  exact impossible_sq (a:ZMod p) u 2 hns ha0 (by linear_combination hMz + 2*hu)

end Mahiru.A306224

open OMA.S_oeis_a306224

theorem OMA.solution : OMA.R_oeis_a306224_R1_H2_R1.H1 := by
  intro k _ hk
  subst k
  simp only [pow_one]
  apply Filter.eventually_atTop.2
  refine ⟨7, fun n hn => ?_⟩
  have h : n%4=0 ∨ n%4=3 ∨ n%4=1 ∨ n%4=2 := by omega
  have hex : ∃ p : Nat, p.Prime ∧ p≤n ∧ ¬ IsSquare (((-(n:Int)):Int):ZMod p) := by
    rcases h with h | h | h | h
    · exact Mahiru.A306224.mod03 n hn (Or.inl h)
    · exact Mahiru.A306224.mod03 n hn (Or.inr h)
    · exact Mahiru.A306224.mod12 n hn (Or.inl h)
    · exact Mahiru.A306224.mod12 n hn (Or.inr h)
  obtain ⟨p,hp,hpn,hns⟩ := hex
  unfold OMA.S_oeis_a306224.a
  exact (Nat.sInf_le (show p ∈ {p : Nat | p.Prime ∧ ¬ IsSquare (((-(n:Int)):Int):ZMod p)} from ⟨hp,hns⟩)).trans hpn
