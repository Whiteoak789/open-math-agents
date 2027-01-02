import OMAStatements.S_arxiv_2311_01144_c2

-- Reduction arxiv-2311.01144-c2.R1 of On Stable Rationality of Polytopes
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @Nocitule
-- Source: Simen Westbye Moe, arXiv:2311.01144
-- Split by whether the two polytopes have the same lattice points:
-- H1 is the equal case S = T, proved below as `H1_holds` (the
-- conclusion is then exactly the hypothesis that S is not stably
-- rational). H2 is the remaining case S ≠ T, i.e. a proper inclusion
-- of lattice-point sets, which is the open content of the question.

namespace OMA.R_arxiv_2311_01144_c2_R1
open OMA.S_arxiv_2311_01144_c2

/-- H1: the statement when S and T have the same lattice points. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S T : Finset (Fin n → ℤ)), IsPolytope S → IsPolytope T → S ⊆ T →
    (hull S ∩ intrinsicInterior ℝ (hull T)).Nonempty →
    S = T →
    ¬ StablyRational S → ¬ StablyRational T

/-- H2: the statement for a proper inclusion of lattice-point sets. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S T : Finset (Fin n → ℤ)), IsPolytope S → IsPolytope T → S ⊆ T →
    (hull S ∩ intrinsicInterior ℝ (hull T)).Nonempty →
    S ≠ T →
    ¬ StablyRational S → ¬ StablyRational T

/-- The equal case: if S = T, then T not being stably rational is
exactly the hypothesis on S. -/
theorem H1_holds : H1 := by
  intro n S T _ _ _ _ hST hS
  subst hST
  exact hS

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2311_01144_c2.main := by
  intro h1 h2 n S T hS hT hsub hinter hnot
  by_cases hST : S = T
  · exact h1 n S T hS hT hsub hinter hST hnot
  · exact h2 n S T hS hT hsub hinter hST hnot

end OMA.R_arxiv_2311_01144_c2_R1
