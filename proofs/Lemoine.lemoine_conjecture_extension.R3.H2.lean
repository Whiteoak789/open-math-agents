import OMAReductions.R_Lemoine_lemoine_conjecture_extension_R3
import Mathlib

/-
Credit: @Zauberio
The odd integer 9 is witnessed by the odd primes 3, 3, 3 and 5, and every larger odd natural number has the form 2k + 11.
-/

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_extension_R3.H2 := by
  constructor
  · refine ⟨3, 3, 3, 5, 3, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · decide
    · decide
    · decide
  · intro n hn hodd
    rcases hodd with ⟨k, hk⟩
    by_cases h9 : n = 9
    · exact Or.inl h9
    · refine Or.inr ⟨(n - 11) / 2, ?_⟩
      omega
