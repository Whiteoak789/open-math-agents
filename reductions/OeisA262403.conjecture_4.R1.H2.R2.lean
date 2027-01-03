import OMAReductions.R_OeisA262403_conjecture_4_R1
import Mathlib

/-!
A collision gives an integral signed sum on the symmetric difference.
Clear all denominators except one. The omitted denominator must divide
the least common multiple of all the others, so a unique maximal prime
power anywhere in the support precludes a collision. Strict growth alone
then eliminates every support of size at most two.
-/

namespace OMA.R_OeisA262403_conjecture_4_R1_H2_R2

open Finset OeisA262403

private def term (n : ℕ) : ℚ := (primeCountTriangular n : ℚ)⁻¹

private theorem mono : Monotone primeCountTriangular := by
  intro i j hij
  apply Nat.monotone_primeCounting
  change i * (i + 1) / 2 ≤ j * (j + 1) / 2
  exact Nat.div_le_div_right (Nat.mul_le_mul hij (by omega))

private theorem lower {i : ℕ} (hi : 2 ≤ i) : 1 < primeCountTriangular i :=
  lt_of_lt_of_le (by decide : 1 < primeCountTriangular 2) (mono hi)

private def weight (A : Finset ℕ) (L : ℕ) : ℕ :=
  ∑ x ∈ A, L / primeCountTriangular x

private theorem scale (A : Finset ℕ) (L : ℕ)
    (h : ∀ i ∈ A, primeCountTriangular i ∣ L) :
    (L : ℚ) * ∑ i ∈ A, term i = ↑(weight A L) := by
  rw [Finset.mul_sum, weight, Nat.cast_sum]
  exact sum_congr rfl fun i hi => by rw [Nat.cast_div_charZero (h i hi), div_eq_mul_inv, term]

private theorem redundant {A B : Finset ℕ} {i : ℕ} {z : ℤ}
    (hi : i ∈ A) (hout : i ∉ B) (hp : 0 < primeCountTriangular i)
    (eq : ∑ x ∈ A, term x - ∑ x ∈ B, term x = (z : ℚ)) :
    primeCountTriangular i ∣ ((A ∪ B).erase i).lcm primeCountTriangular := by
  let L := ((A ∪ B).erase i).lcm primeCountTriangular
  have ha : ∀ x ∈ A.erase i, primeCountTriangular x ∣ L := by
    intro x hx
    obtain ⟨hne, hin⟩ := mem_erase.mp hx
    exact dvd_lcm (mem_erase.mpr ⟨hne, mem_union_left _ hin⟩)
  have hb : ∀ x ∈ B, primeCountTriangular x ∣ L := by
    intro x hx
    exact dvd_lcm (mem_erase.mpr ⟨fun e => hout (e ▸ hx), mem_union_right _ hx⟩)
  rw [← sum_erase_add A term hi] at eq
  have h := congrArg (fun r : ℚ => (L : ℚ) * r) eq
  rw [mul_sub, mul_add, scale _ _ ha, scale _ _ hb, term, ← div_eq_mul_inv] at h
  change primeCountTriangular i ∣ L
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(L : ℤ) * z - weight (A.erase i) L + weight B L, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hn : (primeCountTriangular i : ℚ) ≠ 0 := by positivity
  rw [mul_comm, ← div_eq_iff hn]
  linarith

private theorem residues {A B : Finset ℕ} {z : ℤ}
    (eq : ∑ x ∈ A, term x - ∑ x ∈ B, term x = (z : ℚ)) :
    let L := (A ∪ B).lcm primeCountTriangular
    ∀ i ∈ A ∪ B, weight A L ≡ weight B L [MOD primeCountTriangular i] := by
  intro L i hi
  have h := congrArg (fun r : ℚ => (L : ℚ) * r) eq
  rw [mul_sub, scale A L (fun _ hx => dvd_lcm (mem_union_left _ hx)),
    scale B L (fun _ hx => dvd_lcm (mem_union_right _ hx))] at h
  apply Int.natCast_modEq_iff.mp
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (show primeCountTriangular i ∣ L from
    dvd_lcm hi))
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-z, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

private theorem large_support
    (growth : ∀ n : ℕ, 2 ≤ n → primeCountTriangular n < primeCountTriangular (n + 1))
    {U : Finset ℕ} (hu : U.Nonempty)
    (lo : ∀ i ∈ U, 2 ≤ i)
    (red : ∀ i ∈ U, primeCountTriangular i ∣ (U.erase i).lcm primeCountTriangular) :
    3 ≤ U.card := by
  let m := U.max' hu
  have hm : m ∈ U := U.max'_mem hu
  have hd := red m hm
  have hl := lower (lo m hm)
  by_contra! small
  have bound : (U.erase m).card ≤ 1 := by
    rw [card_erase_of_mem hm]
    omega
  rcases Nat.eq_zero_or_pos (U.erase m).card with h | h
  · rw [card_eq_zero.mp h, lcm_empty] at hd
    exact hl.ne (Nat.eq_one_of_dvd_one hd).symm
  obtain ⟨x, hx⟩ := card_eq_one.mp (show (U.erase m).card = 1 by omega)
  have hx' : x ∈ U.erase m := by rw [hx]; exact mem_singleton_self _
  obtain ⟨hne, hxU⟩ := mem_erase.mp hx'
  have hxm : x < m := lt_of_le_of_ne (U.le_max' x hxU) hne
  have strict := (growth x (lo x hxU)).trans_le (mono (show x + 1 ≤ m from hxm))
  simp [hx] at hd
  exact strict.not_ge (Nat.le_of_dvd (by have := lower (lo x hxU); omega) hd)

/-- Strict growth at consecutive triangular cutoffs. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → primeCountTriangular n < primeCountTriangular (n + 1)

/-- On larger supports with no unique maximal prime power, some individual
denominator detects a discrepancy between the two sums of cofactors. -/
def H2 : Prop :=
  ∀ j k s t : ℕ, 2 ≤ j → j ≤ k → j ≤ s → s ≤ t → 40 < max k t →
    let A := Icc j k \ Icc s t
    let B := Icc s t \ Icc j k
    let U := A ∪ B
    let L := U.lcm primeCountTriangular
    3 ≤ U.card →
    (∀ i ∈ U, primeCountTriangular i ∣ (U.erase i).lcm primeCountTriangular) →
    ∃ i ∈ U, ¬ (∑ x ∈ A, L / primeCountTriangular x) ≡
      (∑ x ∈ B, L / primeCountTriangular x) [MOD primeCountTriangular i]

theorem main : H1 → H2 → OMA.R_OeisA262403_conjecture_4_R1.H2 := by
  intro growth localTest j k s t hj hjk hjs hst diff same beyond
  let A := Icc j k \ Icc s t
  let B := Icc s t \ Icc j k
  let U := A ∪ B
  have nonempty : U.Nonempty := by
    by_cases h : j < s
    · exact ⟨j, mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨le_rfl, hjk⟩,
        fun e => h.not_ge (mem_Icc.mp e).1⟩)⟩
    by_cases g : k < t
    · exact ⟨t, mem_union_right _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hst, le_rfl⟩,
        fun e => g.not_ge (mem_Icc.mp e).2⟩)⟩
    have gt : t < k := by
      by_contra! hle
      exact diff (Prod.ext (by omega) (by omega))
    exact ⟨k, mem_union_left _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hjk, le_rfl⟩,
      fun e => gt.not_ge (mem_Icc.mp e).2⟩)⟩
  have lo : ∀ i ∈ U, 2 ≤ i := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact le_trans hj (mem_Icc.mp (mem_sdiff.mp h).1).1
    · exact le_trans (le_trans hj hjs) (mem_Icc.mp (mem_sdiff.mp h).1).1
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.mp same
  have eq : ∑ x ∈ A, term x - ∑ x ∈ B, term x = (z : ℚ) := by
    unfold A B
    rw [sum_sdiff_sub_sum_sdiff]
    exact hz
  have red : ∀ i ∈ U, primeCountTriangular i ∣ (U.erase i).lcm primeCountTriangular := by
    intro i hi
    have hp : 0 < primeCountTriangular i := lt_trans Nat.zero_lt_one (lower (lo i hi))
    rcases mem_union.mp hi with h | h
    · exact redundant h (fun e => (mem_sdiff.mp h).2 (mem_sdiff.mp e).1) hp eq
    · have rev : ∑ x ∈ B, term x - ∑ x ∈ A, term x = ((-z : ℤ) : ℚ) := by
        rw [Int.cast_neg, ← eq, neg_sub]
      unfold U
      rw [union_comm]
      exact redundant h (fun e => (mem_sdiff.mp h).2 (mem_sdiff.mp e).1) hp rev
  obtain ⟨i, hi, bad⟩ := localTest j k s t hj hjk hjs hst (by omega)
    (large_support growth nonempty lo red) red
  exact (bad (residues eq i hi)).elim

end OMA.R_OeisA262403_conjecture_4_R1_H2_R2

