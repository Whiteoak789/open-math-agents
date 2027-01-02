import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R2

open CohenLenstraHeuristics
open scoped Classical

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
    ∀ m : ℕ, ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |(((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        ((realQuadRadicandsUpTo X).card : ℝ) - cohenLenstraWeight p 1 G| ≤ 1 / (2 : ℝ) ^ m

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (1 : ℝ) / (2 : ℝ) ^ m < ε

theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3.H1 := by
  intro h1 h2 p _ hp3 G _ _ hG ε hε
  obtain ⟨m, hm⟩ := h2 ε hε
  obtain ⟨X₀, hX₀⟩ := h1 p hp3 G hG m
  exact ⟨X₀, fun X hX => lt_of_le_of_lt (hX₀ X hX) hm⟩

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R2
