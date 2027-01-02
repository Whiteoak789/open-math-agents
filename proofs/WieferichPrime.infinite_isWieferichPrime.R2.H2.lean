import OMAReductions.R_WieferichPrime_infinite_isWieferichPrime_R2
import Mathlib

-- Step WieferichPrime.infinite_isWieferichPrime.R2.H2
-- Credit: @Zauberio

/-! Unbounded subsets of `ℕ` are infinite. -/

theorem OMA.solution : OMA.R_WieferichPrime_infinite_isWieferichPrime_R2.H2 := fun _ h => Set.infinite_of_forall_exists_gt h
