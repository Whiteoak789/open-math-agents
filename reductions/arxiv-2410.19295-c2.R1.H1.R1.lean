import OMAReductions.R_arxiv_2410_19295_c2_R1

/-! Separate graph classes of bounded Hadwiger number from unbounded classes. -/

namespace OMA.R_arxiv_2410_19295_c2_R1_H1_R1

open OMA.S_arxiv_2410_19295_c2

/-- Bounded Hadwiger number case. -/
def H1 : Prop :=
  ∀ (C : GraphClass), Nonempty (GraphClass) → IsHereditary C →
    (∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → hadwiger G ≤ K) →
    (∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ f (hadwiger G)) →
    ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ c * hadwiger G

/-- Unbounded Hadwiger number case. -/
def H2 : Prop :=
  ∀ (C : GraphClass), Nonempty (GraphClass) → IsHereditary C →
    (¬ ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → hadwiger G ≤ K) →
    (∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ f (hadwiger G)) →
    ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → treewidth G ≤ c * hadwiger G

theorem main : H1 → H2 → OMA.R_arxiv_2410_19295_c2_R1.H1 := by
  intro h1 h2 C hne hher hf
  by_cases hbd : ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), C n G → hadwiger G ≤ K
  · exact h1 C hne hher hbd hf
  · exact h2 C hne hher hbd hf

end OMA.R_arxiv_2410_19295_c2_R1_H1_R1
