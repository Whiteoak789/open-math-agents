import OMAReductions.R_Fermat_infinite_fermat_composite_R3
import Mathlib

-- Step Fermat.infinite_fermat_composite.R3.H2
-- Credit: @Zauberio

/-! Strictly monotone sequence of composite Fermat indices yields `Infinite`. -/

theorem OMA.solution : OMA.R_Fermat_infinite_fermat_composite_R3.H2 := by
  rintro ⟨f, hf, hcomp⟩
  refine ((Set.infinite_range_of_injective hf.injective).mono ?_).to_subtype
  rintro _ ⟨k, rfl⟩
  exact fun hp => hcomp k (Nat.prime_iff.mpr hp)
