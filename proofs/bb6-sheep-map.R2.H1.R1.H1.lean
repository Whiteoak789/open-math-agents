import OMAReductions.R_bb6_sheep_map_R2_H1_R1
import Mathlib

-- Proof of bb6-sheep-map.R2.H1.R1.H1:
-- Whenever the odd part y != 1 (and x >= 5, so y >= 3 is odd), rmap x >= x + 1.
-- By induction, if no iterate has y = 1, then (rmap^[i]) 5 >= 5 + i for all i, so the orbit is unbounded.

namespace OMA.P_bb6_sheep_map_R2_H1_R1_H1

noncomputable def rmap (x : ℕ) : ℕ :=
  let a := x.factorization 2
  let y := x / 2 ^ a
  if y = 1 then x else if y = 3 then x + a + 3 else x + (y - 1) / 2 + a

lemma rmap_gt {x : ℕ} (hx : 5 ≤ x) (hy : x / 2 ^ x.factorization 2 ≠ 1) :
    x + 1 ≤ rmap x := by
  dsimp only [rmap]
  have hdv : 2 ^ x.factorization 2 ∣ x := Nat.ordProj_dvd x 2
  have hpos : 0 < x / 2 ^ x.factorization 2 :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdv) (by positivity)
  have hne2 : x / 2 ^ x.factorization 2 ≠ 2 := by
    intro h2
    have hmul : 2 ^ x.factorization 2 * 2 = x := by
      have h := Nat.mul_div_cancel' hdv
      rwa [h2] at h
    have hpow : 2 ^ (x.factorization 2 + 1) ∣ x :=
      ⟨1, by rw [pow_succ, mul_one, hmul]⟩
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
    omega
  rw [if_neg hy]
  split_ifs <;> omega

end OMA.P_bb6_sheep_map_R2_H1_R1_H1

theorem OMA.solution : OMA.R_bb6_sheep_map_R2_H1_R1.H1 := by
  intro hno B
  have hgrow : ∀ i : ℕ, 5 + i ≤ (OMA.P_bb6_sheep_map_R2_H1_R1_H1.rmap^[i]) 5 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h5 : 5 ≤ (OMA.P_bb6_sheep_map_R2_H1_R1_H1.rmap^[i]) 5 := by omega
      have hstep := OMA.P_bb6_sheep_map_R2_H1_R1_H1.rmap_gt h5 (hno i)
      omega
  refine ⟨B, ?_⟩
  change B < (OMA.P_bb6_sheep_map_R2_H1_R1_H1.rmap^[B]) 5
  have := hgrow B
  omega
