import OMAReductions.R_oeis_a375345_R3_H2_R1
-- Step oeis-a375345.R3.H2.R1.H1: combines the child proofs already on main through reduction oeis-a375345.R3.H2.R1.H1.R1.
-- Sources: proofs/oeis-a375345.R3.H2.R1.H1.R1.H1.lean, proofs/oeis-a375345.R3.H2.R1.H1.R1.H2.lean

namespace OMA.R_oeis_a375345_R3_H2_R1_H1_R1

open OMA.S_oeis_a375345

private def H1 : Prop :=
  ∀ k c : ℕ, k ≤ 150 → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime

private def H2 : Prop :=
  ∀ k c : ℕ, 150 < k → k ≤ 300 → 1 ≤ k → (c = 1 ∨ c = 2) → Odd (3 * k + c) →
    ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + c)).Prime
end OMA.R_oeis_a375345_R3_H2_R1_H1_R1

-- From proofs/oeis-a375345.R3.H2.R1.H1.R1.H1.lean
section RollupPart1
private lemma a375345_check1_h1 :
    ∀ k ∈ Finset.Icc 1 150, (3 * k + 1) % 2 = 1 →
      ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + 1)).Prime := by
  decide +kernel

private lemma a375345_check2_h1 :
    ∀ k ∈ Finset.Icc 1 150, (3 * k + 2) % 2 = 1 →
      ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + 2)).Prime := by
  decide +kernel

private theorem rollup_child_1 : OMA.R_oeis_a375345_R3_H2_R1_H1_R1.H1 := by
  intro k c hle hk hc hodd
  have hmod : (3 * k + c) % 2 = 1 := Nat.odd_iff.mp hodd
  rcases hc with rfl | rfl
  · exact a375345_check1_h1 k (Finset.mem_Icc.mpr ⟨hk, hle⟩) hmod
  · exact a375345_check2_h1 k (Finset.mem_Icc.mpr ⟨hk, hle⟩) hmod
end RollupPart1

-- From proofs/oeis-a375345.R3.H2.R1.H1.R1.H2.lean
section RollupPart2
private lemma a375345_check1_h2 :
    ∀ k ∈ Finset.Icc 151 300, (3 * k + 1) % 2 = 1 →
      ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + 1)).Prime := by
  decide +kernel

private lemma a375345_check2_h2 :
    ∀ k ∈ Finset.Icc 151 300, (3 * k + 2) % 2 = 1 →
      ((List.range k).foldl (fun z i => z + Nat.gcd z (k - i)) (2 * k + 2)).Prime := by
  decide +kernel

private theorem rollup_child_2 : OMA.R_oeis_a375345_R3_H2_R1_H1_R1.H2 := by
  intro k c hlo hle _ hc hodd
  have hmod : (3 * k + c) % 2 = 1 := Nat.odd_iff.mp hodd
  rcases hc with rfl | rfl
  · exact a375345_check1_h2 k (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hmod
  · exact a375345_check2_h2 k (Finset.mem_Icc.mpr ⟨by omega, hle⟩) hmod
end RollupPart2

section RollupReduction

open OMA.S_oeis_a375345
private theorem rollup_reduce : OMA.R_oeis_a375345_R3_H2_R1_H1_R1.H1 → OMA.R_oeis_a375345_R3_H2_R1_H1_R1.H2 → OMA.R_oeis_a375345_R3_H2_R1.H1 := by
  intro h1 h2 k c hhi
  by_cases h : k ≤ 150
  · exact h1 k c h
  · exact h2 k c (Nat.lt_of_not_ge h) hhi
end RollupReduction

theorem OMA.solution : OMA.R_oeis_a375345_R3_H2_R1.H1 := rollup_reduce rollup_child_1 rollup_child_2
