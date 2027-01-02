import OMAReductions.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace OMA.Helpers.A274334

set_option maxRecDepth 8000 in
theorem band1 (prime : ℕ) (hlo : 450 < prime) (hhi : prime ≤ 525) (hp : prime.Prime)
    (hmod : prime % 3 = 2) :
    ∃ first second total quotient gap : ℕ,
      0 < first ∧ 0 < second ∧ gap < total ∧
        total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧
          prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient := by
  interval_cases prime
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨253, 434, 50, 628, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨357, 383, 57, 2919, 53, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨308, 432, 63, 993, 1, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨169, 483, 115, 7525, 75, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨164, 497, 70, 1273, 8, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨368, 434, 79, 3667, 53, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨392, 433, 14, 124, 10, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

set_option maxRecDepth 8000 in
theorem band2 (prime : ℕ) (hlo : 525 < prime) (hhi : prime ≤ 600) (hp : prime.Prime)
    (hmod : prime % 3 = 2) :
    ∃ first second total quotient gap : ℕ,
      0 < first ∧ 0 < second ∧ gap < total ∧
        total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧
          prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient := by
  interval_cases prime
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨213, 546, 80, 4672, 64, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨98, 562, 23, 349, 17, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨377, 506, 130, 8332, 74, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨438, 488, 153, 13203, 99, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨383, 534, 66, 1101, 4, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨423, 518, 90, 2700, 30, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)

end OMA.Helpers.A274334

open OMA.Helpers.A274334 in
theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro prime hlo hhi hp _ hmod _
  by_cases h : prime ≤ 525
  · exact band1 prime hlo h hp hmod
  · exact band2 prime (Nat.lt_of_not_ge h) hhi hp hmod
