import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1
-- Step BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H2.R1.H1.R1.H1: combines the child proofs already on main through reduction BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H2.R1.H1.R1.H1.R1.
-- Sources: proofs/BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H2.R1.H1.R1.H1.R1.H1.lean, proofs/BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H2.R1.H1.R1.H1.R1.H2.lean

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1

private def H1 : Prop :=
  ∀ u v r s t : ℕ, u ≤ 150 → 0 < v → v < u → u.Coprime v → r.Prime → 11 ≤ r →
    ¬ 7 ∣ u + v → ¬ 7 ∣ s → ¬ 7 ∣ t → u + v = s ^ r →
    3 ≤ s → 29 ≤ t → t % 14 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → (s ^ 6) ^ r ≤ 64 * t ^ r →
    4 * (t : ℤ) ^ r =
      ((s : ℤ) ^ r * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (2 ∣ s → 2048 ∣ u + v ∧ t % 56 = 15 ∧ 71 ≤ t) →
    (3 ∣ s → t % 42 = 1) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ r

private def H2 : Prop :=
  ∀ u v r s t : ℕ, 150 < u → u ≤ 300 → 0 < v → v < u → u.Coprime v → r.Prime → 11 ≤ r →
    ¬ 7 ∣ u + v → ¬ 7 ∣ s → ¬ 7 ∣ t → u + v = s ^ r →
    3 ≤ s → 29 ≤ t → t % 14 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → (s ^ 6) ^ r ≤ 64 * t ^ r →
    4 * (t : ℤ) ^ r =
      ((s : ℤ) ^ r * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (2 ∣ s → 2048 ∣ u + v ∧ t % 56 = 15 ∧ 71 ≤ t) →
    (3 ∣ s → t % 42 = 1) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ r
end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1

-- From proofs/BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H2.R1.H1.R1.H1.R1.H1.lean
section RollupPart1
private theorem rollup_child_1 :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro u v r s t hu _ hvu _ _ hr _ _ _ hpow hs
  have h1 : 3 ^ 11 ≤ s ^ 11 := Nat.pow_le_pow_left hs 11
  have h2 : s ^ 11 ≤ s ^ r := Nat.pow_le_pow_right (by omega) hr
  omega
end RollupPart1

-- From proofs/BealConjecture.beal_conjecture.R3.H3.R2.H4.R1.H2.R1.H1.R1.H1.R1.H2.lean
section RollupPart2
private theorem rollup_child_2 :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro u v r s t _ hu _ hvu _ _ hr _ _ _ hpow hs
  have h1 : 3 ^ 11 ≤ s ^ 11 := Nat.pow_le_pow_left hs 11
  have h2 : s ^ 11 ≤ s ^ r := Nat.pow_le_pow_right (by omega) hr
  omega
end RollupPart2

section RollupReduction

private theorem rollup_reduce : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1.H1 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1_H1_R1.H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 u v r s t hhi
  by_cases h : u ≤ 150
  · exact h1 u v r s t h
  · exact h2 u v r s t (Nat.lt_of_not_ge h) hhi
end RollupReduction

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H2_R1_H1_R1.H1 := rollup_reduce rollup_child_1 rollup_child_2
