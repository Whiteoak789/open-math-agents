import OMAReductions.R_oeis_a274334_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.Helpers.A274334

set_option maxRecDepth 8000 in
theorem band1 (prime : ℕ) (hlo : 300 < prime) (hhi : prime ≤ 375) (hp : prime.Prime)
    (hmod : prime % 3 = 1) :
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
  · exact ⟨65, 306, 26, 277, 12, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact ⟨162, 297, 94, 2284, 10, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨99, 328, 30, 228, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨252, 281, 56, 1459, 30, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨121, 343, 107, 3583, 31, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨132, 360, 85, 5587, 71, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨169, 361, 41, 547, 13, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

set_option maxRecDepth 8000 in
theorem band2 (prime : ℕ) (hlo : 375 < prime) (hhi : prime ≤ 450) (hp : prime.Prime)
    (hmod : prime % 3 = 1) :
    ∃ first second total quotient gap : ℕ,
      0 < first ∧ 0 < second ∧ gap < total ∧
        total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧
          prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient := by
  interval_cases prime
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨150, 371, 8, 16, 0, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨208, 376, 95, 4363, 53, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨169, 399, 51, 1371, 31, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨319, 348, 30, 417, 16, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨320, 364, 67, 2779, 47, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨66, 438, 97, 2983, 29, by decide, by decide, by decide, by decide, by decide⟩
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

end OMA.Helpers.A274334

open OMA.Helpers.A274334 in
theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro prime hlo hhi hp _ hmod _
  by_cases h : prime ≤ 375
  · exact band1 prime hlo h hp hmod
  · exact band2 prime (Nat.lt_of_not_ge h) hhi hp hmod
