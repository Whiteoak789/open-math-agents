import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

/-! Bisect the bounded odd runner range 11 <= k <= 300 at k = 155. -/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

/-- Lower range 11 <= k <= 155. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 11 ≤ k → k ≤ 155 → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

/-- Upper range 155 < k <= 300. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 155 < k → k ≤ 300 → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hodd _ hhi h11
  by_cases hle : k ≤ 155
  · exact h1 k hodd h11 hle
  · exact h2 k hodd (by omega) hhi

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
