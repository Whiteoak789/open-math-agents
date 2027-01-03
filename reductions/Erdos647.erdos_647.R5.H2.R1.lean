import OMAReductions.R_Erdos647_erdos_647_R5
import Mathlib

/-!
Splits the `120 * t` fourth-power divisor window in `OMA.R_Erdos647_erdos_647_R5.H2` into:
- `H1`: the near-boundary shift range `1 ≤ k ≤ 6` under the six forced primality conditions
  on `120 * t - 1, 60 * t - 1, 40 * t - 1, 30 * t - 1, 24 * t - 1, 20 * t - 1`.
- `H2`: existence of `t ≥ 2` satisfying those six primality conditions and the remaining
  fourth-power window `7 ≤ k < 120 * t`.
-/

open ArithmeticFunction.sigma

namespace OMA.R_Erdos647_erdos_647_R5_H2_R1

/-- Near-boundary divisor budget `1 ≤ k ≤ 6` under the six forced primality conditions. -/
def H1 : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    (Nat.Prime (120 * t - 1) ∧ Nat.Prime (60 * t - 1) ∧ Nat.Prime (40 * t - 1) ∧
      Nat.Prime (30 * t - 1) ∧ Nat.Prime (24 * t - 1) ∧ Nat.Prime (20 * t - 1)) →
    ∀ k : ℕ, 1 ≤ k → k ≤ 6 → σ 0 (120 * t - k) ≤ k + 2

/-- Remaining fourth-power window `7 ≤ k < 120 * t` with the six forced primes included. -/
def H2 : Prop :=
  ∃ t : ℕ, 2 ≤ t ∧
    Nat.Prime (120 * t - 1) ∧ Nat.Prime (60 * t - 1) ∧ Nat.Prime (40 * t - 1) ∧
    Nat.Prime (30 * t - 1) ∧ Nat.Prime (24 * t - 1) ∧ Nat.Prime (20 * t - 1) ∧
    ∀ k : ℕ, 7 ≤ k → k < 120 * t →
      (k + 3) ^ 4 ≤ 9 ^ 4 * (120 * t - k) →
      σ 0 (120 * t - k) ≤ k + 2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R5.H2 := by
  rintro hnear ⟨t, ht, p1, p2, p3, p4, p5, p6, hbulk⟩
  refine ⟨t, ht, fun k hk hlt hcut => ?_⟩
  by_cases hk6 : k ≤ 6
  · exact hnear t ht ⟨p1, p2, p3, p4, p5, p6⟩ k hk hk6
  · exact hbulk k (by omega) hlt hcut

end OMA.R_Erdos647_erdos_647_R5_H2_R1
