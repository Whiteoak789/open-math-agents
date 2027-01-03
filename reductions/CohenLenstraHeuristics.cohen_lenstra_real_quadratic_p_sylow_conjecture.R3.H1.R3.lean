import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R3

open CohenLenstraHeuristics
open scoped Classical

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
    ∀ ε > (0 : ℝ), ∃ X₀ : ℕ, ∀ X ≥ X₀,
      |(((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).card : ℝ) /
        ((realQuadRadicandsUpTo X).card : ℝ) - cohenLenstraWeight p 1 G| ≤ ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε

theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3.H1 := by
  intro h1 h2 p _ hp3 G _ _ hG ε hε
  obtain ⟨δ, hδ0, hδlt⟩ := h2 ε hε
  obtain ⟨X₀, hX₀⟩ := h1 p hp3 G hG δ hδ0
  exact ⟨X₀, fun X hX => lt_of_le_of_lt (hX₀ X hX) hδlt⟩

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3_H1_R3
