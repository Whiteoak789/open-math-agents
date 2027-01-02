import OMAReductions.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1_H1_R1

namespace OMA.Helpers.A274334

set_option maxRecDepth 8000 in
theorem band1 (prime : ℕ) (hlo : 300 < prime) (hhi : prime ≤ 375) (hp : prime.Prime)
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
  · exact ⟨238, 255, 28, 628, 24, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨178, 294, 121, 6637, 63, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨156, 336, 59, 889, 5, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨203, 329, 31, 331, 11, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨193, 338, 110, 4225, 40, by decide, by decide, by decide, by decide, by decide⟩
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

set_option maxRecDepth 8000 in
theorem band2 (prime : ℕ) (hlo : 375 < prime) (hhi : prime ≤ 450) (hp : prime.Prime)
    (hmod : prime % 3 = 2) :
    ∃ first second total quotient gap : ℕ,
      0 < first ∧ 0 < second ∧ gap < total ∧
        total ^ 2 + 3 * gap ^ 2 = 4 * quotient ∧
          prime ^ 3 = first ^ 3 + second ^ 3 + total * quotient := by
  interval_cases prime
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hmod (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨182, 368, 97, 3271, 35, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨198, 371, 42, 873, 24, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨161, 391, 83, 6403, 79, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨146, 413, 22, 133, 4, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨168, 422, 87, 1953, 9, by decide, by decide, by decide, by decide, by decide⟩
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
  · exact ⟨80, 442, 53, 1423, 31, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨179, 439, 71, 2521, 41, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd hp (by decide)

end OMA.Helpers.A274334

open OMA.Helpers.A274334 in
theorem OMA.solution : OMA.R_oeis_a274334_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro prime hlo hhi hp _ hmod _
  by_cases h : prime ≤ 375
  · exact band1 prime hlo h hp hmod
  · exact band2 prime (Nat.lt_of_not_ge h) hhi hp hmod
