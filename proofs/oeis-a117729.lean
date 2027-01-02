import OMAStatements.S_oeis_a117729

/-! Equality of the two iteration counts rules out every proper drop of the unit group exponent below its order: proper multiples of positive even numbers have strictly greater totient height. -/

namespace OMA.A117729
open OMA.S_oeis_a117729

theorem height_succ {f : ℕ → ℕ} (pos : ∀ k, 0 < k → 0 < f k)
    (lt : ∀ k, 1 < k → f k < k) {k : ℕ} (hk : 1 < k) :
    sInf {i | f^[i] k = 1} = sInf {i | f^[i] (f k) = 1} + 1 := by
  have reaches (k) : 0 < k → ∃ j, f^[j] k = 1 :=
    Nat.strongRecOn k fun k ih hk =>
      if e : k = 1 then ⟨0, e⟩ else
        let ⟨j, e'⟩ := ih (f k) (lt k (by omega)) (pos k hk)
        ⟨j+1, e'⟩
  exact (Nat.sInf_add (p := fun i => f^[i] k = 1) (n := 1) <| Nat.pos_of_ne_zero fun h =>
    hk.ne' (h ▸ Nat.sInf_mem (reaches k (by omega)) :)).symm

theorem phiSteps_succ {k : ℕ} (hk : 1 < k) : phiSteps k = phiSteps k.totient + 1 :=
  height_succ (fun _ => Nat.totient_pos.2) Nat.totient_lt hk

theorem phiSteps_lt (a b : ℕ) (ha : Even a) (ha0 : 0 < a) (hb : a ∣ b) (hlt : a < b) :
    phiSteps a < phiSteps b := by
  have ha1 : 1 < a := by obtain ⟨t, ht⟩ := ha; omega
  have hb1 := ha1.trans hlt
  have := Nat.totient_lt b hb1
  have div := Nat.totient_dvd_of_dvd hb
  have grow : a.totient < b.totient :=
    (Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) div).lt_of_ne
      fun he => hlt.ne (ha.eq_of_totient_eq_totient hb he)
  rw [phiSteps_succ ha1, phiSteps_succ hb1]
  apply Nat.succ_lt_succ
  obtain rfl | h2 : 2 = a ∨ 2 < a := by omega
  · rw [phiSteps_succ grow]
    exact lt_of_le_of_lt (Nat.sInf_le (m := 0) rfl) (Nat.succ_pos _)
  exact phiSteps_lt _ _ (Nat.totient_even h2) (Nat.totient_pos.2 ha0) div grow

theorem key (k : ℕ) (hk : 0 < k) :
    lambdaSteps k ≤ phiSteps k ∧ (phiSteps k ≤ lambdaSteps k → InSeq k) := by
  obtain rfl | hk1 : 1 = k ∨ 1 < k := by omega
  · refine ⟨le_trans (Nat.sInf_le (m := 0) rfl) (Nat.zero_le _), fun _ i => ?_⟩
    rw [Function.iterate_fixed Nat.totient_one]
    infer_instance
  have d (j) : carmichael j ∣ j.totient := Monoid.exponent_dvd_of_forall_pow_eq_one ZMod.pow_totient
  have p (j) (h : 0 < j) := Nat.pos_of_dvd_of_pos (d j) (Nat.totient_pos.2 h)
  have pos := Nat.totient_pos.2 hk
  have le := Nat.le_of_dvd pos (d k)
  have lt := Nat.totient_lt k hk1
  have hc := (key _ (p k hk)).1
  have h1 := phiSteps_succ hk1
  have h2 : lambdaSteps k = lambdaSteps (carmichael k) + 1 := height_succ p (fun j h =>
    (Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) (d j)).trans_lt (Nat.totient_lt j h)) hk1
  obtain e | e := le.eq_or_lt
  · have ih := (key _ pos).2
    rw [e] at hc h2
    have : NeZero k := ⟨hk.ne'⟩
    have c : IsCyclic (ZMod k)ˣ := IsCyclic.of_exponent_eq_card (e.trans (by simp))
    exact ⟨by omega, fun _ i => i.casesOn c (ih (by omega))⟩
  · have : Fact (2 < k) := ⟨by have := p k hk; omega⟩
    have ev : Even (carmichael k) := (neg_one_pow_eq_one_iff_even (R := (ZMod k)ˣ)
      (by simp [Units.ext_iff, ZMod.neg_one_ne_one])).1 (Monoid.pow_exponent_eq_one _)
    have := phiSteps_lt _ _ ev (p k hk) (d k) e
    exact ⟨by omega, fun _ => by omega⟩

theorem finish {k : ℕ} (hk : 1 ≤ k) (h : phiSteps k = lambdaSteps k) : InSeq k :=
  (key k hk).2 h.le

end OMA.A117729

theorem OMA.solution : type_of% @OMA.S_oeis_a117729.main := fun _ => OMA.A117729.finish
