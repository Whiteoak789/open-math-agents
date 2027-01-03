import FormalConjectures.GreensOpenProblems.«100»

namespace OMA.R_Green100_green_100_variants_higman_isHyperlinear_R4

/-- Hyperlinearity of the Higman group reduces to finite subsets containing the identity and
reciprocal tolerances `1 / (m + 1)`. -/
def H1 : Prop :=
  (∀ (F : Finset Green100.HigmanGroup) (m : ℕ), 1 ∈ F →
    ∃ (n : ℕ) (θ : Green100.HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F →
        Green100.hsDist (θ g * θ h) (θ (g * h)) < 1 / ((m : ℝ) + 1)) ∧
      Green100.hsDist (θ 1) 1 < 1 / ((m : ℝ) + 1) ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (1 / 4 : ℝ) ≤ Green100.hsDist (θ x) (θ y)) →
  Green100.IsHyperlinear Green100.HigmanGroup

/-- For every finite subset `F` of the Higman group containing `1` and every `m : ℕ`, there exists
a unitary `(F, 1/(m+1))`-almost-homomorphism separating distinct elements of `F` by at least
`1/4` in normalised Hilbert-Schmidt distance. -/
def H2 : Prop :=
  ∀ (F : Finset Green100.HigmanGroup) (m : ℕ), 1 ∈ F →
    ∃ (n : ℕ) (θ : Green100.HigmanGroup → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F →
        Green100.hsDist (θ g * θ h) (θ (g * h)) < 1 / ((m : ℝ) + 1)) ∧
      Green100.hsDist (θ 1) 1 < 1 / ((m : ℝ) + 1) ∧
      ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (1 / 4 : ℝ) ≤ Green100.hsDist (θ x) (θ y)

theorem main : H1 → H2 → type_of% @Green100.green_100.variants.higman_isHyperlinear := by
  intro h1 h2
  exact h1 h2

end OMA.R_Green100_green_100_variants_higman_isHyperlinear_R4
