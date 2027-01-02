import OMAReductions.R_Mersenne_infinitely_many_mersenne_primes_R3
import Mathlib

/-
Credit: @Zauberio
A strictly increasing sequence of exponents whose Mersenne numbers are prime injects into the set of such exponents, so that set is infinite.
-/

theorem OMA.solution : OMA.R_Mersenne_infinitely_many_mersenne_primes_R3.H2 := by
  intro ⟨f, hmono, hprime⟩
  have hsub : Set.range f ⊆ {p : ℕ | (mersenne p).Prime} := by
    rintro _ ⟨k, rfl⟩
    simpa [mersenne] using hprime k
  exact (Set.infinite_range_of_injective hmono.injective).mono hsub
