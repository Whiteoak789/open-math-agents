import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient

open Nat

-- q = 3, r = 2, e = 1 is a real instance: 2 + 1 = 3, and both valuations equal 1.
set_option maxHeartbeats 400000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro r e q he hq hq2 hdiv
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hqodd : Odd q := by
    have h3 : 3 ≤ q := by
      have := hq.two_le
      omega
    exact (Prime.odd_iff hq).2 h3
  set k : ℕ := e.factorization q with hk
  set e' : ℕ := e / q ^ k with he'
  have hself : q ^ k * e' = e := by
    have h := ordProj_mul_ordCompl_eq_self e q
    rwa [← hk, ← he'] at h
  have hnot_r : ¬ q ∣ r := by
    intro hqr
    have hr0 : ((r : ZMod q) ^ e) = 0 := by
      rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff (r ^ e) q).2 (dvd_pow hqr he.ne')
    have h0 : ((r ^ e + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (r ^ e + 1) q).2 hdiv
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hr0] at h0
    exact hq.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).1 (by simpa using h0))
  have hx : ¬ q ∣ r ^ e' := fun h => hnot_r (hq.dvd_of_dvd_pow h)
  have hcop : Coprime (r ^ e') q := ((hq.coprime_iff_not_dvd).2 hx).symm
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime (r ^ e') hcop
  have hrpow : ((r : ZMod q) ^ e) = -1 := by
    have h0 : ((r ^ e + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (r ^ e + 1) q).2 hdiv
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hu : u ^ (q ^ k) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime]
    rw [← Nat.cast_pow, ← pow_mul, mul_comm, hself]
    simpa [Nat.cast_pow] using hrpow
  have hupow : u ^ (q ^ k * 2) = 1 := by
    rw [pow_mul, hu]
    simp
  have hord2 : orderOf u ∣ 2 := by
    have hordmul : orderOf u ∣ q ^ k * 2 := orderOf_dvd_of_pow_eq_one hupow
    have hcard : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    have hcard' : Fintype.card (ZMod q)ˣ = q - 1 := (prime_iff_card_units q).1 hq
    rw [hcard'] at hcard
    have hcq : Coprime (q - 1) q :=
      (coprime_self_sub_left (n := q) (m := 1) hq.one_le).2 (coprime_one_left q)
    have hcopo : Coprime (orderOf u) q := hcq.of_dvd_left hcard
    exact (hcopo.pow_right k).dvd_of_dvd_mul_left hordmul
  have hz2 : ((u : ZMod q) ^ 2) = 1 := by
    have hpow : u ^ 2 = 1 := (orderOf_dvd_iff_pow_eq_one).1 hord2
    simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val (α := ZMod q)) hpow
  have hz : (u : ZMod q) = 1 ∨ (u : ZMod q) = -1 := by
    have hdiff : (u : ZMod q) ^ 2 - 1 = 0 := by
      rw [hz2, sub_self]
    have hfac : ((u : ZMod q) + 1) * ((u : ZMod q) - 1) = 0 := by
      rw [← _root_.sq_sub_sq, one_pow, hdiff]
    rcases _root_.mul_eq_zero.mp hfac with h | h
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · exact Or.inl (sub_eq_zero.mp h)
  have hneg : (u : ZMod q) = -1 := by
    rcases hz with h1 | hneg
    · have : ((u : ZMod q) ^ (q ^ k)) = 1 := by simp [h1]
      have hcast : ((u : ZMod q) ^ (q ^ k)) = -1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg (Units.val (α := ZMod q)) hu
      rw [this] at hcast
      have h21 : (2 : ZMod q) = 0 := by
        have h := congrArg (fun z : ZMod q => z + 1) hcast
        convert h <;> ring
      have hdv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h21)
      have : q ≤ 2 := Nat.le_of_dvd (by decide) hdv
      have : q = 2 := le_antisymm this hq.two_le
      exact absurd this hq2
    · exact hneg
  have hxy : q ∣ r ^ e' + 1 := by
    have h0 : ((r ^ e' + 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, Nat.cast_one, ← ZMod.coe_unitOfCoprime (r ^ e') hcop, hneg, neg_add_cancel]
    exact (ZMod.natCast_eq_zero_iff (r ^ e' + 1) q).1 h0
  have hbase : (r ^ e') ^ (q ^ k) = r ^ e := by
    rw [← pow_mul, mul_comm, hself]
  have hsum : (r ^ e') ^ (q ^ k) + 1 ^ (q ^ k) = r ^ e + 1 := by
    rw [hbase, one_pow]
  have hoddn : Odd (q ^ k) := hqodd.pow
  have hlte :=
    padicValNat.pow_add_pow (x := r ^ e') (y := 1) (n := q ^ k) hqodd hxy hx hoddn
  have hval : padicValNat q (q ^ k) = k := padicValNat.prime_pow k
  calc
    (r ^ e + 1).factorization q = padicValNat q (r ^ e + 1) := factorization_def _ hq
    _ = padicValNat q (r ^ e' + 1) + k := by
      rw [← hsum, hlte, hval]
    _ = (r ^ e' + 1).factorization q + e.factorization q := by
      rw [factorization_def _ hq, hk]
    _ = (r ^ (e / q ^ e.factorization q) + 1).factorization q + e.factorization q := by
      rw [he', hk]
