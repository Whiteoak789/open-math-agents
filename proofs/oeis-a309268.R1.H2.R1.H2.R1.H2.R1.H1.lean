import OMAReductions.R_oeis_a309268_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem odd_le (k : ℕ) : ∀ S : Finset ℕ, S.card = k → (∀ p ∈ S, 3 ≤ p ∧ p % 2 = 1) →
    ∏ i ∈ Finset.range k, (2 * i + 3) ≤ ∏ p ∈ S, p := by
  induction k with
  | zero => intro S h _; rw [Finset.card_eq_zero.mp h]; simp
  | succ k ih =>
    intro S h h2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hM := Finset.max'_mem S hne
    have h4 : S.card ≤ (Finset.Icc 1 (S.max' hne / 2)).card := by
      refine Finset.card_le_card_of_injOn (fun p => p / 2) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
      · have h5 := h2 p hp
        have h6 := Finset.le_max' S p hp
        simp only [Finset.coe_Icc, Set.mem_Icc]
        omega
      · have h5 := h2 p hp
        have h6 := h2 q hq
        simp only at hpq
        omega
    rw [Nat.card_Icc, h] at h4
    have h7 := h2 _ hM
    rw [← Finset.mul_prod_erase S (fun p => p) hM, Finset.prod_range_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) (ih (S.erase (S.max' hne))
      (by rw [Finset.card_erase_of_mem hM, h]; rfl) (fun p hp => h2 p (Finset.mem_of_mem_erase hp)))

theorem carm_odd (m : ℕ) (h1 : 2 < m) (h : ∀ b : ℕ, Nat.Coprime b m → b ^ (m - 1) ≡ 1 [MOD m]) :
    m % 2 = 1 := by
  by_contra h2
  have h3 := h (m - 1) ((Nat.coprime_self_sub_left (by omega : 1 ≤ m)).mpr (Nat.coprime_one_left m))
  have h4 : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
  rw [← ZMod.natCast_eq_natCast_iff] at h3
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h3
  rw [ZMod.natCast_self, zero_sub, h4.neg_one_pow] at h3
  have h5 : ((2 : ℕ) : ZMod m) = 0 := by
    push_cast
    linear_combination -h3
  rw [ZMod.natCast_eq_zero_iff] at h5
  have := Nat.le_of_dvd (by norm_num) h5
  omega

theorem OMA.solution : OMA.R_oeis_a309268_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a309268_R1_H2_R1_H2_R1_H2_R1.H1
  intro m h1 h2 hc h4
  exfalso
  have ho := carm_odd m (by omega) hc.2.2
  have h5 := odd_le _ m.primeFactors rfl (fun p hp => by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h6 : p % 2 = 1 := by
      rcases hp'.eq_two_or_odd with h | h
      · rw [h] at hd; omega
      · exact h
    have := hp'.two_le
    omega)
  have h6 : ∏ i ∈ Finset.range 4, (2 * i + 3) ≤
      ∏ i ∈ Finset.range m.primeFactors.card, (2 * i + 3) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono h4) (fun i _ _ => by omega)
  have h7 : ∏ i ∈ Finset.range 4, (2 * i + 3) = 945 := by decide +kernel
  have h8 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  omega
