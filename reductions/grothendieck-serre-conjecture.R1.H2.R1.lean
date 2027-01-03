import OMAReductions.R_grothendieck_serre_conjecture_R1

/-! Split the DVR lifting step into characteristic zero and positive/mixed characteristic. -/

namespace OMA.R_grothendieck_serre_conjecture_R1_H2_R1

open scoped TensorProduct
open OMA.S_grothendieck_serre_conjecture

/-- Characteristic zero base DVR case. -/
def H1 : Prop := ∀ (R : Type) [CommRing R] (H : Type) [CommRing H] [HopfAlgebra R H],
  IsReductiveGroupScheme R H →
  ∀ (A : Type) [CommRing A] [Algebra R A] (ρ : A →ₐ[R] A ⊗[R] H), IsTorsor ρ →
  ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V],
    CharZero V →
    Nonempty (A →ₐ[R] FractionRing V) → Nonempty (A →ₐ[R] IsLocalRing.ResidueField V)

/-- Non-characteristic-zero DVR case. -/
def H2 : Prop := ∀ (R : Type) [CommRing R] (H : Type) [CommRing H] [HopfAlgebra R H],
  IsReductiveGroupScheme R H →
  ∀ (A : Type) [CommRing A] [Algebra R A] (ρ : A →ₐ[R] A ⊗[R] H), IsTorsor ρ →
  ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Algebra R V],
    ¬ CharZero V →
    Nonempty (A →ₐ[R] FractionRing V) → Nonempty (A →ₐ[R] IsLocalRing.ResidueField V)

theorem main : H1 → H2 → OMA.R_grothendieck_serre_conjecture_R1.H2 := by
  intro h1 h2 R _ H _ _ hred A _ _ ρ htor V _ _ _ _ hfrac
  by_cases hc : CharZero V
  · exact h1 R H hred A ρ htor V hc hfrac
  · exact h2 R H hred A ρ htor V hc hfrac

end OMA.R_grothendieck_serre_conjecture_R1_H2_R1
