import OMAReductions.R_arxiv_2410_18269_c2_R1

/-! Bisect the exponent interval (1, 4/3) at alpha = 7/6. -/

namespace OMA.R_arxiv_2410_18269_c2_R1_H2_R1

open OMA.S_arxiv_2410_18269_c2
open MeasureTheory Filter Topology

/-- Lower subinterval 1 < alpha <= 7/6. -/
def H1 : Prop :=
  ∀ (α : ℝ), 1 < α → α ≤ 7 / 6 →
    ∃ a : ℝ, 1 / 3 < a ∧ a < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ =>
          diamProb n ((n : ℝ) ^ α) ((n : ℝ) ^ (a - ε)) ((n : ℝ) ^ (a + ε))) atTop (𝓝 1)

/-- Upper subinterval 7/6 < alpha < 4/3. -/
def H2 : Prop :=
  ∀ (α : ℝ), 7 / 6 < α → α < 4 / 3 →
    ∃ a : ℝ, 1 / 3 < a ∧ a < 1 / 2 ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ =>
          diamProb n ((n : ℝ) ^ α) ((n : ℝ) ^ (a - ε)) ((n : ℝ) ^ (a + ε))) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_arxiv_2410_18269_c2_R1.H2 := by
  intro h1 h2 α _ hlt1 hlt2
  by_cases hle : α ≤ 7 / 6
  · exact h1 α hlt1 hle
  · exact h2 α (lt_of_not_ge hle) hlt2

end OMA.R_arxiv_2410_18269_c2_R1_H2_R1
