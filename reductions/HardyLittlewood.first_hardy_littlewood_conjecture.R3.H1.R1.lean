import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R1

open HardyLittlewood Asymptotics Filter

def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ),
    m 0 = 0 → (∀ i ≠ 0, 2 ≤ m i ∧ Even (m i)) → Function.Injective m →
    let C : ℝ :=
      2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
    let π_P : ℕ → ℝ := fun n => (Nat.primeTupleCounting m n : ℝ)
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      |π_P n - C * ∫ t in (2)..n, 1 / t.log ^ k.succ| ≤
        ε * |C * ∫ t in (2)..n, 1 / t.log ^ k.succ|

def H2 : Prop :=
  ∀ P : ℕ → Prop, (∃ N : ℕ, ∀ n ≥ N, P n) → ∀ᶠ n : ℕ in Filter.atTop, P n

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3.H1 := by
  intro h1 h2 k m hm0 hmev hminj
  dsimp only
  intro ε hε
  exact h2 _ (h1 m hm0 hmev hminj ε hε)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R1
