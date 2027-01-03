import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3
import Mathlib

/-
The recorded known dimensions are 1, 2, 3, 5, 6, 12, 56 and 61.
Any larger natural number outside that list is at least 7 and is none of 12, 56 or 61.
-/

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R3.H2 := by
  intro n hn hex
  simp only [PoincareConjecture.SmoothTrueValues, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at hex
  rcases hex with ⟨_, _, _, h5, h6, h12, h56, h61⟩
  refine ⟨?_, h12, h56, h61⟩
  omega
