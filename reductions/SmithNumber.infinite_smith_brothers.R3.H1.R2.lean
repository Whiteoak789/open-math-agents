import OMAReductions.R_SmithNumber_infinite_smith_brothers_R3

namespace OMA.R_SmithNumber_infinite_smith_brothers_R3_H1_R2

open SmithNumber

def H1 : Prop :=
  Set.Infinite {n : ℕ | IsSmithNumber 10 n ∧ IsSmithNumber 10 (n + 1)}

def H2 : Prop :=
  ∀ S : Set ℕ, S.Infinite → ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k : ℕ, f k ∈ S

theorem main : H1 → H2 → OMA.R_SmithNumber_infinite_smith_brothers_R3.H1 :=
  fun h1 h2 => h2 _ h1

end OMA.R_SmithNumber_infinite_smith_brothers_R3_H1_R2
