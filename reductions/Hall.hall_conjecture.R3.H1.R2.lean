import OMAReductions.R_Hall_hall_conjecture_R3

namespace OMA.R_Hall_hall_conjecture_R3_H1_R2

def H1 : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧ ∀ x y : ℕ, 1 ≤ x → y ^ 2 ≠ x ^ 3 →
    (M : ℤ) ^ 2 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 3) ^ 2 > (x : ℤ)

def H2 : Prop :=
  (∀ (M : ℕ) (x y : ℤ), 2 ≤ M → x ≤ 0 → y ^ 2 ≠ x ^ 3 →
    (M : ℤ) ^ 2 * (y ^ 2 - x ^ 3) ^ 2 > |x|) ∧
  (∀ (x y : ℤ), 1 ≤ x → ∃ (a b : ℕ), 1 ≤ a ∧ (a : ℤ) = x ∧ (b : ℤ) ^ 2 = y ^ 2)

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R3.H1 := by
  rintro ⟨M, hM2, hnat⟩ ⟨hneg, hcast⟩
  refine ⟨M, by omega, fun x y hne => ?_⟩
  by_cases hx : 1 ≤ x
  · obtain ⟨a, b, ha1, rfl, hby⟩ := hcast x y hx
    rw [abs_of_nonneg (by omega), ← hby]
    rw [← hby] at hne
    have hneN : b ^ 2 ≠ a ^ 3 := by
      intro h
      exact hne (by exact_mod_cast h)
    exact hnat a b ha1 hneN
  · exact hneg M x y hM2 (by omega) hne

end OMA.R_Hall_hall_conjecture_R3_H1_R2
