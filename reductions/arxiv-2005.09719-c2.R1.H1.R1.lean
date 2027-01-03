import OMAReductions.R_arxiv_2005_09719_c2_R1

/-! Separate two-element left-convex sets (C.card = 2) from larger sets (C.card >= 3). -/

namespace OMA.R_arxiv_2005_09719_c2_R1_H1_R1

open OMA.S_arxiv_2005_09719_c2

/-- Base case C.card = 2. -/
def H1 : Prop :=
  ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), Nonempty B →
    (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) →
    ∀ C : Finset W, C.card = 2 → IsLeftConvex cs C →
      ∃ t : W, cs.IsReflection t ∧
        2 ≤ 3 * (withInversion cs C t).card ∧
        3 * (withInversion cs C t).card ≤ 4

/-- Larger left-convex sets C.card >= 3. -/
def H2 : Prop :=
  ∀ (B W : Type) [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), Nonempty B →
    (∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) →
    ∀ C : Finset W, 3 ≤ C.card → IsLeftConvex cs C →
      ∃ t : W, cs.IsReflection t ∧
        C.card ≤ 3 * (withInversion cs C t).card ∧
        3 * (withInversion cs C t).card ≤ 2 * C.card

theorem main : H1 → H2 → OMA.R_arxiv_2005_09719_c2_R1.H1 := by
  intro h1 h2 B W _ _ M cs hne hM C hcard hconv
  by_cases hc2 : C.card = 2
  · have := h1 B W M cs hne hM C hc2 hconv
    simpa [hc2] using this
  · exact h2 B W M cs hne hM C (by omega) hconv

end OMA.R_arxiv_2005_09719_c2_R1_H1_R1
