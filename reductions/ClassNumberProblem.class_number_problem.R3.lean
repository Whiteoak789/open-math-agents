import FormalConjectures.Wikipedia.ClassNumberProblem

namespace OMA.R_ClassNumberProblem_class_number_problem_R3

def H1 : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ,
    2 ≤ f k ∧ Squarefree (f k : ℤ) ∧ ClassNumberProblem.IsClassNumberOne (f k : ℤ)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, StrictMono f → (Set.range (fun k : ℕ => (f k : ℤ))).Infinite

theorem main : H1 → H2 → type_of% @ClassNumberProblem.class_number_problem := by
  intro ⟨f, hf, hprop⟩ h2
  apply (h2 f hf).mono
  rintro _ ⟨k, rfl⟩
  obtain ⟨h2k, hsq, hcl⟩ := hprop k
  refine ⟨hsq, ?_, hcl⟩
  dsimp only
  exact_mod_cast (by omega : 1 < f k)

end OMA.R_ClassNumberProblem_class_number_problem_R3
