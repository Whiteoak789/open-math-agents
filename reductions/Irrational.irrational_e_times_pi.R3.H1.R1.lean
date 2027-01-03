import OMAReductions.R_Irrational_irrational_e_times_pi_R3

namespace OMA.R_Irrational_irrational_e_times_pi_R3_H1_R1

def H1 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → (q : ℝ) * (Real.exp 1 * Real.pi) ≠ (p : ℝ)

def H2 : Prop :=
  ∀ (p : ℤ) (q : ℕ), 0 < q → p ≤ 0 → (q : ℝ) * (Real.exp 1 * Real.pi) ≠ (p : ℝ)

theorem main : H1 → H2 → OMA.R_Irrational_irrational_e_times_pi_R3.H1 := by
  intro h1 h2 p q hq
  by_cases hp : 0 < p
  · have hEq : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [← hEq]
    exact h1 p.toNat q (by omega) hq
  · exact h2 p q hq (by omega)

end OMA.R_Irrational_irrational_e_times_pi_R3_H1_R1
