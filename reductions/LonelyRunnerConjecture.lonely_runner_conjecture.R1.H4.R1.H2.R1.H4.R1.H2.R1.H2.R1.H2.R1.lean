import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-! Split odd runner counts k > 300 by residue modulo 4. -/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-- Odd runner counts k ≡ 1 (mod 4), k > 300. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 4 = 1 → 300 < k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

/-- Odd runner counts k ≡ 3 (mod 4), k > 300. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 4 = 3 → 300 < k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hodd _ hgt _
  by_cases hm : k % 4 = 1
  · exact h1 k hm hgt
  · exact h2 k (by omega) hgt

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
