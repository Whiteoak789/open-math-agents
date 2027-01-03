import OMAReductions.R_oeis_a242976_R2

-- Credit: @djinyus
-- Source: https://oeis.org/A242976 (Zhi-Wei Sun)
/-
The first estimate concerns only sums of two admissible indices.
The second compares their global density to their density on the
reflected set of admissible indices. The gap 5/8 − 4/7 = 3/56
pays for the at most three choices of distinguished summand per
sorted triple. This gives the quantitative conclusion |A| ≤ 56 a(n).
-/

namespace OMA.R_oeis_a242976_R2_H2_R2

open OMA.S_oeis_a242976 Finset
open scoped Classical

private theorem capacity (S : Finset (ℕ × ℕ × ℕ)) :
    (S.biUnion fun t => ({t.1,t.2.1,t.2.2} : Finset ℕ)).card ≤ 3*S.card := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _t ∈ S, 3 := by
      apply sum_le_sum
      intro t _
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
    _ = _ := by simp [Nat.mul_comm]

private theorem incidence (n : ℕ) :
    let A := (Icc 1 (n-2)).filter T
    let P := (Icc 2 (n-1)).filter fun s =>
      ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i+j = s ∧ T i ∧ T j
    (A.filter fun k => n-k ∈ P).card ≤ 3*a n := by
  intro A P
  let S := ((range (n+1)) ×ˢ ((range (n+1)) ×ˢ (range (n+1)))).filter fun x =>
    0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ x.1 + x.2.1 + x.2.2 = n ∧
    T x.1 ∧ T x.2.1 ∧ T x.2.2
  have count : a n = S.card := by
    unfold a
    rw [← Set.ncard_coe_finset S]
    apply congrArg Set.ncard
    ext x
    simp only [S, Set.mem_setOf_eq, mem_coe, mem_filter, mem_product, mem_range]
    exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩
  have triple (x y z : ℕ) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
      (hs : x+y+z=n) (tx : T x) (ty : T y) (tz : T z) : (x,y,z) ∈ S := by
    exact mem_filter.mpr ⟨by simp only [mem_product,mem_range]; omega,hx,hxy,hyz,hs,tx,ty,tz⟩
  rw [count]
  refine le_trans (card_le_card ?_) (capacity S)
  intro k hk
  obtain ⟨ha,hp⟩ := mem_filter.mp hk
  obtain ⟨hb,tk⟩ := mem_filter.mp ha
  obtain ⟨pos,le⟩ := mem_Icc.mp hb
  obtain ⟨hr,i,j,hi,hij,eq,ti,tj⟩ := mem_filter.mp hp
  have := (mem_Icc.mp hr).1
  apply mem_biUnion.mpr
  rcases le_total k i with h|h
  · exact ⟨(k,i,j),triple k i j pos h hij (by omega) tk ti tj,by simp⟩
  rcases le_total k j with l|l
  · exact ⟨(i,k,j),triple i k j hi h l (by omega) ti tk tj,by simp⟩
  · exact ⟨(i,j,k),triple i j k hi hij l (by omega) ti tj tk,by simp⟩

/-- Pair sums cover at least five eighths of the available interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n →
    let P := (Icc 2 (n-1)).filter fun s =>
      ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i+j = s ∧ T i ∧ T j
    5*(n-2) ≤ 8*P.card

/-- Two-sided discrepancy on a reflected sample, with denominators cleared. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n →
    let A := (Icc 1 (n-2)).filter T
    let P := (Icc 2 (n-1)).filter fun s =>
      ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i+j = s ∧ T i ∧ T j
    let H := A.filter fun k => n-k ∈ P
    7 * Nat.dist ((n-2)*H.card) (P.card*A.card) ≤ 4*((n-2)*A.card)

theorem representation_bound (cover : H1) (sample : H2) (n : ℕ) (hn : 2 < n) (ho : Odd n) :
    ((Icc 1 (n-2)).filter T).card ≤ 56 * a n := by
  let A := (Icc 1 (n-2)).filter T
  let P := (Icc 2 (n-1)).filter fun s =>
      ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ i+j = s ∧ T i ∧ T j
  let H := A.filter fun k => n-k ∈ P
  have hc : 5*(n-2) ≤ 8*P.card := cover n hn ho
  have hs : 7 * Nat.dist ((n-2)*H.card) (P.card*A.card) ≤ 4*((n-2)*A.card) :=
    sample n hn ho
  have hi : H.card ≤ 3*a n := incidence n
  unfold Nat.dist at hs
  have lower : 7*(P.card*A.card) ≤ 4*((n-2)*A.card) + 7*((n-2)*H.card) := by omega
  change A.card ≤ 56 * a n
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n-2 by omega)
  nlinarith only [Nat.mul_le_mul_right A.card hc,lower,Nat.mul_le_mul_left (n-2) hi]

theorem main : H1 → H2 → OMA.R_oeis_a242976_R2.H2 := by
  intro cover sample n hn ho
  have one : T 1 := ⟨0,by simp⟩
  have pos : 0 < ((Icc 1 (n-2)).filter T).card :=
    card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,one⟩⟩
  have := representation_bound cover sample n hn ho
  omega

end OMA.R_oeis_a242976_R2_H2_R2
