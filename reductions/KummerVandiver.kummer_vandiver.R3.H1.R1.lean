import OMAReductions.R_KummerVandiver_kummer_vandiver_R3

namespace OMA.R_KummerVandiver_kummer_vandiver_R3_H1_R1

open NumberField CyclotomicField IsCyclotomicExtension

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    Nat.Coprime p (classNumber (maximalRealSubfield (CyclotomicField p ℚ)))

def H2 : Prop :=
  ∀ p n : ℕ, Nat.Prime p → Nat.Coprime p n → ¬ p ∣ n

theorem main : H1 → H2 → OMA.R_KummerVandiver_kummer_vandiver_R3.H1 := by
  intro h1 h2 p hp
  exact h2 p _ hp (h1 p hp)

end OMA.R_KummerVandiver_kummer_vandiver_R3_H1_R1
