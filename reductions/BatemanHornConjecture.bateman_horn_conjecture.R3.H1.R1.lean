import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R3

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3_H1_R1

open BatemanHornConjecture Polynomial Asymptotics Filter Topology

def H1 : Prop :=
  ∀ (polys : Finset ℤ[X]),
    polys.Nonempty →
    (∀ f ∈ polys, BunyakovskyCondition f) →
    SchinzelCondition polys →
    ∃ C : ℝ, 0 < C ∧ Tendsto (BatemanHornPartialProduct polys) atTop (𝓝 C) ∧
      ∀ ε > (0 : ℝ), ∃ X : ℝ, ∀ x ≥ X,
        |(CountSimultaneousPrimes polys x : ℝ) -
          C / DegreesProduct polys * x / (Real.log x) ^ polys.card| ≤
          ε * |C / DegreesProduct polys * x / (Real.log x) ^ polys.card|

def H2 : Prop :=
  ∀ P : ℝ → Prop, (∃ X : ℝ, ∀ x ≥ X, P x) → ∀ᶠ x : ℝ in Filter.atTop, P x

theorem main : H1 → H2 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3.H1 := by
  intro h1 h2 polys hne hbun hsch
  obtain ⟨C, hCpos, hCtend, hbound⟩ := h1 polys hne hbun hsch
  exact ⟨C, hCpos, hCtend, fun ε hε => h2 _ (hbound ε hε)⟩

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3_H1_R1
