import FormalConjectures.Wikipedia.KummerVandiver

namespace OMA.R_KummerVandiver_kummer_vandiver_R3

open NumberField CyclotomicField IsCyclotomicExtension

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p →
    ¬ p ∣ (classNumber (maximalRealSubfield (CyclotomicField p ℚ)))

def H2 : Prop :=
  ∀ p : ℕ+, p.Prime → Nat.Prime (p : ℕ)

theorem main : H1 → H2 → type_of% @KummerVandiver.kummer_vandiver := by
  intro h1 h2 p hp
  exact h1 (p : ℕ) (h2 p hp)

end OMA.R_KummerVandiver_kummer_vandiver_R3
