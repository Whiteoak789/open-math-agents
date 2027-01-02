import OMAReductions.R_oeis_a007366_R1_H2_R1_H1_R1
-- Step oeis-a007366.R1.H2.R1.H1.R1.H1: combines the child proofs already on main through reduction oeis-a007366.R1.H2.R1.H1.R1.H1.R1.
-- Sources: proofs/oeis-a007366.R1.H2.R1.H1.R1.H1.R1.H1.lean, proofs/oeis-a007366.R1.H2.R1.H1.R1.H1.R1.H2.lean

namespace OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1

private def H1 : Prop :=
  ∀ k x : ℕ, k ≤ 150 → 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

private def H2 : Prop :=
  ∀ k x : ℕ, 150 < k → k ≤ 300 → 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}
end OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1

-- From proofs/oeis-a007366.R1.H2.R1.H1.R1.H1.R1.H1.lean
section RollupPart1
/-!
Contradiction from 2209 | x implying 2162 <= x.totient = k <= 150.
-/

private theorem rollup_child_1 : OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro k x hk hx _ _ _ _ _ _ h2209 heq
  have hxk : x.totient = k := by
    have hmem : x ∈ {m : ℕ | m.totient = k} := by
      rw [heq]
      simp
    exact hmem
  have h47p : Nat.Prime 47 := by norm_num
  have h47 : (47 ^ 2).totient = 2162 := by
    rw [Nat.totient_prime_pow h47p (by decide : 0 < 2)]
    norm_num
  rw [show (2209 : ℕ) = 47 ^ 2 by norm_num] at h2209
  have hdvd : (47 ^ 2).totient ∣ x.totient := Nat.totient_dvd_of_dvd h2209
  have hle : (47 ^ 2).totient ≤ x.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hx) hdvd
  rw [h47, hxk] at hle
  exact absurd (hle.trans hk) (by decide)
end RollupPart1

-- From proofs/oeis-a007366.R1.H2.R1.H1.R1.H1.R1.H2.lean
section RollupPart2
/-!
Contradiction from 2209 | x implying 2162 <= x.totient = k <= 300.
-/

private theorem rollup_child_2 : OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro k x _ hk hx _ _ _ _ _ _ h2209 heq
  have hxk : x.totient = k := by
    have hmem : x ∈ {m : ℕ | m.totient = k} := by
      rw [heq]
      simp
    exact hmem
  have h47p : Nat.Prime 47 := by norm_num
  have h47 : (47 ^ 2).totient = 2162 := by
    rw [Nat.totient_prime_pow h47p (by decide : 0 < 2)]
    norm_num
  rw [show (2209 : ℕ) = 47 ^ 2 by norm_num] at h2209
  have hdvd : (47 ^ 2).totient ∣ x.totient := Nat.totient_dvd_of_dvd h2209
  have hle : (47 ^ 2).totient ≤ x.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hx) hdvd
  rw [h47, hxk] at hle
  exact absurd (hle.trans hk) (by decide)
end RollupPart2

section RollupReduction

private theorem rollup_reduce : OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1.H1 → OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H1_R1.H2 → OMA.R_oeis_a007366_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k x hhi
  by_cases h : k ≤ 150
  · exact h1 k x h
  · exact h2 k x (Nat.lt_of_not_ge h) hhi
end RollupReduction

theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H1_R1.H1 := rollup_reduce rollup_child_1 rollup_child_2
