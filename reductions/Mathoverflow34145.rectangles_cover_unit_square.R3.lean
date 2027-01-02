import FormalConjectures.Mathoverflow.«34145»

namespace OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R3

def H1 : Prop :=
  ∃ r : ℕ → Mathoverflow34145.Rectangle,
    (∀ n : ℕ, (r n).width = 1 / ((n : ℝ) + 1) ∧ (r n).height = 1 / ((n : ℝ) + 2)) ∧
    ∀ p ∈ Mathoverflow34145.unitSquare, ∃ n : ℕ, p ∈ (r n).toSet

def H2 : Prop :=
  ∀ r : ℕ → Mathoverflow34145.Rectangle,
    (∀ n : ℕ, (r n).width = 1 / ((n : ℝ) + 1) ∧ (r n).height = 1 / ((n : ℝ) + 2)) →
    ∃ c : Mathoverflow34145.Configuration, ∀ n : ℕ, c.rect n = r n

theorem main : H1 → H2 → type_of% @Mathoverflow34145.rectangles_cover_unit_square := by
  intro ⟨r, hdim, hcov⟩ h2
  obtain ⟨c, hc⟩ := h2 r hdim
  refine ⟨c, fun p hp => ?_⟩
  obtain ⟨n, hn⟩ := hcov p hp
  exact ⟨n, by rwa [hc n]⟩

end OMA.R_Mathoverflow34145_rectangles_cover_unit_square_R3
