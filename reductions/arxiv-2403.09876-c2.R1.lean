import OMAStatements.S_arxiv_2403_09876_c2

-- Reduction arxiv-2403.09876-c2.R1 of Which shapes can appear in a Curve Shortening Flow Singularity?
-- Credit: @adavidzh

namespace OMA.R_arxiv_2403_09876_c2_R1
open OMA.S_arxiv_2403_09876_c2
open Filter Topology
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 3 ≤ n → ∀ T : ℝ, 0 < T →
    ∀ (X Y f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ), IsFlow T X Y →
    (∀ t ∈ Set.Ioo 0 T, IsLoopProfile n (a t) (f t) ∧
      Set.range (fun u => (X t u, Y t u)) =
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (-(a t)) (a t) ∧ (p.2 = f t p.1 ∨ p.2 = -(f t p.1))} ∧
      IsGreatest {x : ℝ | x ∈ Set.Ioo (-(a t)) (a t) ∧ deriv (f t) x = 0} (b t)) →
    Tendsto a (𝓝[<] T) (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x ∈ Set.Icc (-(a t)) (a t), |f t x| < ε) →
    ∀ ξ ∈ Set.Ioo (-1 : ℝ) 1,
      Tendsto (fun t => f t (ξ * a t) / f t (b t)) (𝓝[<] T) (𝓝 (ξ ^ (n - 1)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 3 ≤ n → ∀ T : ℝ, 0 < T →
    ∀ (X Y f : ℝ → ℝ → ℝ) (a b : ℝ → ℝ), IsFlow T X Y →
    (∀ t ∈ Set.Ioo 0 T, IsLoopProfile n (a t) (f t) ∧
      Set.range (fun u => (X t u, Y t u)) =
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (-(a t)) (a t) ∧ (p.2 = f t p.1 ∨ p.2 = -(f t p.1))} ∧
      IsGreatest {x : ℝ | x ∈ Set.Ioo (-(a t)) (a t) ∧ deriv (f t) x = 0} (b t)) →
    Tendsto a (𝓝[<] T) (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x ∈ Set.Icc (-(a t)) (a t), |f t x| < ε) →
    ∀ ξ ∈ Set.Ioo (-1 : ℝ) 1,
      Tendsto (fun t => f t (ξ * a t) / f t (b t)) (𝓝[<] T) (𝓝 (ξ ^ (n - 1)))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2403_09876_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2403_09876_c2_R1
