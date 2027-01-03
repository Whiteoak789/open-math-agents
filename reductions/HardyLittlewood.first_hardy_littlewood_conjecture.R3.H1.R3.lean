import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R3

open HardyLittlewood Asymptotics Filter

def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin k.succ → ℕ),
    m 0 = 0 → (∀ i ≠ 0, 2 ≤ m i ∧ Even (m i)) → Function.Injective m →
    let C : ℝ :=
      2 ^ k * ∏' (q : { q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ k.succ
    let π_P : ℕ → ℝ := fun n => (Nat.primeTupleCounting m n : ℝ)
    ∀ j : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      |π_P n - C * ∫ t in (2)..n, 1 / t.log ^ k.succ| ≤
        (1 / (2 : ℝ) ^ j) * |C * ∫ t in (2)..n, 1 / t.log ^ k.succ|

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, (1 : ℝ) / (2 : ℝ) ^ j ≤ ε

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3.H1 := by
  intro h1 h2 k m hm0 hmev hminj
  dsimp only
  intro ε hε
  obtain ⟨j, hj⟩ := h2 ε hε
  obtain ⟨N, hN⟩ := h1 m hm0 hmev hminj j
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  exact le_trans (hN n hn) (mul_le_mul_of_nonneg_right hj (abs_nonneg _))

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R3_H1_R3
