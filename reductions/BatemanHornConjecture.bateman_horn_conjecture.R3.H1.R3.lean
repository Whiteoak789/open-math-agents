import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R3

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3_H1_R3

open BatemanHornConjecture Polynomial Asymptotics Filter Topology

def H1 : Prop :=
  ∀ (polys : Finset ℤ[X]),
    polys.Nonempty →
    (∀ f ∈ polys, BunyakovskyCondition f) →
    SchinzelCondition polys →
    ∃ C : ℝ, 0 < C ∧ Tendsto (BatemanHornPartialProduct polys) atTop (𝓝 C) ∧
      ∀ j : ℕ, ∃ X : ℝ, ∀ x ≥ X,
        |(CountSimultaneousPrimes polys x : ℝ) -
          C / DegreesProduct polys * x / (Real.log x) ^ polys.card| ≤
          (1 / (2 : ℝ) ^ j) * |C / DegreesProduct polys * x / (Real.log x) ^ polys.card|

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, (1 : ℝ) / (2 : ℝ) ^ j ≤ ε

theorem main : H1 → H2 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3.H1 := by
  intro h1 h2 polys hne hbun hsch
  obtain ⟨C, hCpos, hCtend, hbound⟩ := h1 polys hne hbun hsch
  refine ⟨C, hCpos, hCtend, fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := h2 ε hε
  obtain ⟨X, hX⟩ := hbound j
  refine Filter.eventually_atTop.mpr ⟨X, fun x hx => ?_⟩
  exact le_trans (hX x hx) (mul_le_mul_of_nonneg_right hj (abs_nonneg _))

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R3_H1_R3
