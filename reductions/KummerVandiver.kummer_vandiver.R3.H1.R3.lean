import OMAReductions.R_KummerVandiver_kummer_vandiver_R3

namespace OMA.R_KummerVandiver_kummer_vandiver_R3_H1_R3

open NumberField CyclotomicField IsCyclotomicExtension

def H1 : Prop :=
  (¬ 2 ∣ classNumber (maximalRealSubfield (CyclotomicField 2 ℚ))) ∧
  (∀ k : ℕ, Nat.Prime (2 * k + 3) →
    ¬ (2 * k + 3) ∣ classNumber (maximalRealSubfield (CyclotomicField (2 * k + 3) ℚ)))

def H2 : Prop :=
  ∀ p : ℕ, Nat.Prime p → p = 2 ∨ ∃ k : ℕ, 2 * k + 3 = p

theorem main : H1 → H2 → OMA.R_KummerVandiver_kummer_vandiver_R3.H1 := by
  rintro ⟨h2case, hodd⟩ h2 p hp
  rcases h2 p hp with rfl | ⟨k, rfl⟩
  · exact h2case
  · exact hodd k hp

end OMA.R_KummerVandiver_kummer_vandiver_R3_H1_R3
