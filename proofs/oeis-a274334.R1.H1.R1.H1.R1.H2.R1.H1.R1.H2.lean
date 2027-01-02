import OMAReductions.R_oeis_a274334_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.Helpers.A274334

set_option maxRecDepth 8000 in
theorem band1 (prime : ℕ) (hlo : 450 < prime) (hhi : prime ≤ 525) (hp : prime.Prime)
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
  · exact ⟨242, 433, 64, 1387, 22, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact ⟨132, 459, 100, 2503, 2, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨151, 482, 58, 1348, 26, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨312, 454, 81, 3747, 53, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact ⟨259, 500, 94, 7252, 82, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

set_option maxRecDepth 8000 in
theorem band2 (prime : ℕ) (hlo : 525 < prime) (hhi : prime ≤ 600) (hp : prime.Prime)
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
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨236, 525, 80, 6163, 78, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨420, 447, 100, 2647, 14, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact ⟨375, 511, 15, 147, 11, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨285, 552, 100, 7543, 82, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)

end OMA.Helpers.A274334

open OMA.Helpers.A274334 in
theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro prime hlo hhi hp _ hmod _
  by_cases h : prime ≤ 525
  · exact band1 prime hlo h hp hmod
  · exact band2 prime (Nat.lt_of_not_ge h) hhi hp hmod
