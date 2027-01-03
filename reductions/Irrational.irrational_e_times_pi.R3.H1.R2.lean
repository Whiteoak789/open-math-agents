import OMAReductions.R_Irrational_irrational_e_times_pi_R3

namespace OMA.R_Irrational_irrational_e_times_pi_R3_H1_R2

def H1 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → p.Coprime q → (q : ℝ) * (Real.exp 1 * Real.pi) ≠ (p : ℝ)

def H2 : Prop :=
  (∀ (p : ℤ) (q : ℕ), 0 < q → p ≤ 0 → (q : ℝ) * (Real.exp 1 * Real.pi) ≠ (p : ℝ)) ∧
  (∀ (p q : ℕ) (x : ℝ), 0 < p → 0 < q → (q : ℝ) * x = (p : ℝ) →
    ∃ p' q' : ℕ, 0 < p' ∧ 0 < q' ∧ p'.Coprime q' ∧ (q' : ℝ) * x = (p' : ℝ))

theorem main : H1 → H2 → OMA.R_Irrational_irrational_e_times_pi_R3.H1 := by
  rintro h1 ⟨hnonpos, hred⟩ p q hq
  by_cases hp : 0 < p
  · intro heq
    have hEq : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [← hEq] at heq
    obtain ⟨p', q', hp', hq', hcop, heq'⟩ := hred p.toNat q _ (by omega) hq heq
    exact h1 p' q' hp' hq' hcop heq'
  · exact hnonpos p q hq (by omega)

end OMA.R_Irrational_irrational_e_times_pi_R3_H1_R2
