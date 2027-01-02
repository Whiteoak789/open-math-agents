import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p e hp he S hS
  haveI := Fact.mk hp
  rcases S.eq_empty_or_nonempty with rfl | ⟨q0, h0⟩
  · simp
  have key : ∀ q ∈ S, (q : ZMod p) ^ e = -1 := by
    intro q hq
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr (hS q hq)
    push_cast at h
    linear_combination h
  have nz : ∀ q ∈ S, (q : ZMod p) ≠ 0 := by
    intro q hq h
    have h1 := key q hq
    rw [h, zero_pow he.ne'] at h1
    have h2 : (1 : ZMod p) = 0 := by linear_combination h1
    exact one_ne_zero h2
  have hd : 0 < Nat.gcd e (p - 1) := Nat.gcd_pos_of_pos_left _ he
  calc (S.image (fun q => q % p)).card
      ≤ (Polynomial.nthRoots (Nat.gcd e (p - 1)) (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun r => (r : ZMod p) * (q0 : ZMod p)⁻¹) ?_ ?_
        · intro r hr
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd]
          show ((q % p : ℕ) * (q0 : ZMod p)⁻¹ : ZMod p) ^ _ = 1
          rw [ZMod.natCast_mod]
          refine pow_gcd_eq_one.mpr ⟨?_, ?_⟩
          · rw [mul_pow, inv_pow, key q hq, key q0 h0]
            exact mul_inv_cancel₀ (neg_ne_zero.mpr one_ne_zero)
          · exact ZMod.pow_card_sub_one_eq_one (mul_ne_zero (nz q hq) (inv_ne_zero (nz q0 h0)))
        · intro a ha b hb hab
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          have h1 := mul_right_cancel₀ (inv_ne_zero (nz q0 h0)) hab
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at h1
          exact h1
    _ ≤ Multiset.card (Polynomial.nthRoots (Nat.gcd e (p - 1)) (1 : ZMod p)) :=
        Multiset.toFinset_card_le _
    _ ≤ Nat.gcd e (p - 1) := Polynomial.card_nthRoots _ _
