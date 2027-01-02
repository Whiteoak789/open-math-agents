import OMAReductions.R_opg_cube_simplex_conjecture_R3

/-! Separate the base edge case m = 1 from higher face dimensions m >= 2. -/

namespace OMA.R_opg_cube_simplex_conjecture_R3_H2_R1

open OMA.S_opg_cube_simplex_conjecture

/-- Base case m = 1. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ d : ℕ,
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
    d ≤ dim P →
    (∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsExposed ℝ P A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3) →
    (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ M : Set (EuclideanSpace ℝ (Fin n)), M.Nonempty ∧ IsExposed ℝ R M ∧ dim M = 1 ∧
        (Set.extremePoints ℝ M).ncard ≤ 2) →
    ∃ (G : Set (EuclideanSpace ℝ (Fin n))) (p : ℕ), G.Nonempty ∧ IsExposed ℝ P G ∧
      p + 2 ≤ dim G ∧ (Set.extremePoints ℝ G).ncard < 2 ^ p * 5

/-- Higher cases m >= 2. -/
def H2 : Prop :=
  ∀ m r : ℕ, 2 ≤ m → m ≤ r → ∃ d : ℕ,
    ∀ (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin n))),
    let P := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
    d ≤ dim P →
    (∀ A : Set (EuclideanSpace ℝ (Fin n)), A.Nonempty → IsExposed ℝ P A → dim A = 2 →
      (Set.extremePoints ℝ A).ncard ≠ 3) →
    (∀ R : Set (EuclideanSpace ℝ (Fin n)), R.Nonempty → IsExposed ℝ P R → dim R = r →
      ∃ M : Set (EuclideanSpace ℝ (Fin n)), M.Nonempty ∧ IsExposed ℝ R M ∧ dim M = m ∧
        (Set.extremePoints ℝ M).ncard ≤ 2 ^ m) →
    ∃ (G : Set (EuclideanSpace ℝ (Fin n))) (p : ℕ), G.Nonempty ∧ IsExposed ℝ P G ∧
      p + (m + 1) ≤ dim G ∧ (Set.extremePoints ℝ G).ncard < 2 ^ p * (2 ^ (m + 1) + 1)

theorem main : H1 → H2 → OMA.R_opg_cube_simplex_conjecture_R3.H2 := by
  intro h1 h2 m r hm hmr
  by_cases hm1 : m = 1
  · subst hm1; exact h1 r hmr
  · exact h2 m r (by omega) hmr

end OMA.R_opg_cube_simplex_conjecture_R3_H2_R1
