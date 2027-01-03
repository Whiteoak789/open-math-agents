import OMAReductions.R_oeis_a104148_R1_H1_R1
import Mathlib

/-
With no prime in (a, x], every increase in the lcm comes from a higher
prime power. The interval contains at most one power of each exponent,
and each such power is at most x, so the lcm grows by at most x to the
power of the base-two logarithm.
-/

open Nat Finset

theorem OMA.solution : OMA.R_oeis_a104148_R1_H1_R1.H2 := by
  intro a x hx hax hunique hnoprime
  have hx0 : x ≠ 0 := hx.ne'
  let L := Nat.log 2 x
  have hprimes : primesLE x = primesLE a := by
    ext p
    constructor
    · intro hp
      have hpp := prime_of_mem_primesLE hp
      have hple := le_of_mem_primesLE hp
      have hnot : ¬ a < p := by
        intro hlt
        exact hnoprime p hlt hple hpp
      exact mem_primesLE.mpr ⟨by omega, hpp⟩
    · intro hp
      exact mem_primesLE.mpr ⟨(le_of_mem_primesLE hp).trans hax, prime_of_mem_primesLE hp⟩
  have hmono : ∀ p ∈ primesLE x, p.log a ≤ p.log x := by
    intro p hp
    exact log_mono_right hax
  have hsplit :
      lcmUpto x = lcmUpto a * ∏ p ∈ primesLE x, p ^ (p.log x - p.log a) := by
    rw [lcmUpto_eq_prod_pow_log, lcmUpto_eq_prod_pow_log, hprimes]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.add_sub_of_le (hmono p (hprimes ▸ hp))]
  have hfac :
      ∏ p ∈ primesLE x, p ^ (p.log x - p.log a) ≤ x ^ L := by
    let S := (primesLE x).filter fun p => p.log a < p.log x
    have hprod :
        ∏ p ∈ primesLE x, p ^ (p.log x - p.log a) =
          ∏ p ∈ S, p ^ (p.log x - p.log a) := by
      refine (Finset.prod_filter_of_ne fun p hp hne => ?_).symm
      by_contra hlt
      have hle := hmono p hp
      have heq : p.log x = p.log a := by omega
      apply hne
      rw [heq, Nat.sub_self, pow_zero]
    rw [hprod]
    have hle_x : ∀ p ∈ S, p ^ (p.log x - p.log a) ≤ x := by
      intro p hp
      have hmem := (mem_filter.mp hp).1
      have hlt := (mem_filter.mp hp).2
      have hpp := prime_of_mem_primesLE hmem
      have e : p.log x - p.log a ≤ p.log x := Nat.sub_le _ _
      have hpow : p ^ (p.log x - p.log a) ≤ p ^ p.log x :=
        Nat.pow_le_pow_right hpp.one_le e
      exact hpow.trans (pow_log_le_self p hx0)
    have hcard : S.card ≤ L := by
      have himg : ∀ p ∈ S, p.log x ∈ Icc 2 L := by
        intro p hp
        have hmem := (mem_filter.mp hp).1
        have hlt := (mem_filter.mp hp).2
        have hpp := prime_of_mem_primesLE hmem
        have hpos : 0 < Nat.log p x := by
          have : p.log a < Nat.log p x := hlt
          omega
        have hone : Nat.log p x ≠ 1 := by
          intro h1
          have hpwr : a < p ^ Nat.log p x := by
            have hltpow := lt_pow_succ_log_self hpp.one_lt a
            have hle : (p.log a).succ ≤ Nat.log p x := by omega
            exact lt_of_lt_of_le hltpow (Nat.pow_le_pow_right hpp.one_le hle)
          rw [h1, pow_one] at hpwr
          exact hnoprime p hpwr (le_of_mem_primesLE hmem) hpp
        have htwo : 2 ≤ Nat.log p x := by omega
        have hup : Nat.log p x ≤ L := by
          have h2 : 2 ^ Nat.log p x ≤ p ^ Nat.log p x :=
            Nat.pow_le_pow_left hpp.two_le _
          exact le_log_of_pow_le (by decide : 1 < 2)
            (h2.trans (pow_log_le_self p hx0))
        exact mem_Icc.mpr ⟨htwo, hup⟩
      have hinj : Set.InjOn (fun p => Nat.log p x) (S : Set ℕ) := by
        intro p hp q hq heq
        have hpp := prime_of_mem_primesLE (mem_filter.mp hp).1
        have hpq := prime_of_mem_primesLE (mem_filter.mp hq).1
        have hpe : a < p ^ (Nat.log p x) ∧ p ^ (Nat.log p x) ≤ x := by
          refine ⟨?_, pow_log_le_self p hx0⟩
          have hltpow := lt_pow_succ_log_self hpp.one_lt a
          have hle : (p.log a).succ ≤ Nat.log p x := by
            have := (mem_filter.mp hp).2
            omega
          exact lt_of_lt_of_le hltpow (Nat.pow_le_pow_right hpp.one_le hle)
        have hqe : a < q ^ (Nat.log p x) ∧ q ^ (Nat.log p x) ≤ x := by
          refine ⟨?_, ?_⟩
          · have hltpow := lt_pow_succ_log_self hpq.one_lt a
            have hlogs : Nat.log p x = Nat.log q x := heq
            have hle : (q.log a).succ ≤ Nat.log p x := by
              rw [hlogs]
              have := (mem_filter.mp hq).2
              omega
            exact lt_of_lt_of_le hltpow (Nat.pow_le_pow_right hpq.one_le hle)
          · have hlogs : Nat.log p x = Nat.log q x := heq
            rw [hlogs]
            exact pow_log_le_self q hx0
        have he2 : 2 ≤ Nat.log p x := (mem_Icc.mp (himg p hp)).1
        exact hunique p q (Nat.log p x) he2 hpe.1 hpe.2 hqe.1 hqe.2
      have himage : S.image (fun p => Nat.log p x) ⊆ Icc 2 L := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
        exact himg p hp
      have hI : (Icc 2 L).card ≤ L := by
        by_cases h2 : 2 ≤ L
        · rw [Nat.card_Icc]
          omega
        · have hemp : Icc (2 : ℕ) L = ∅ := by
            ext n
            simp only [mem_Icc, Finset.notMem_empty, iff_false, not_and]
            intro h2n
            omega
          rw [hemp]
          simp
      calc
        S.card = (S.image (fun p => Nat.log p x)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Icc 2 L).card := card_le_card himage
        _ ≤ L := hI
    calc
      ∏ p ∈ S, p ^ (p.log x - p.log a) ≤ ∏ p ∈ S, x :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hle_x
      _ = x ^ S.card := by
        simp
      _ ≤ x ^ L := Nat.pow_le_pow_right hx hcard
  rw [hsplit]
  exact Nat.mul_le_mul_left _ hfac
