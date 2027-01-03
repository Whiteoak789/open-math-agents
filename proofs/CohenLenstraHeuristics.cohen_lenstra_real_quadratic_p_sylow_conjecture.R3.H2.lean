import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3
import Mathlib

-- Step CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.R3.H2
-- Credit: @Zauberio

/-! Odd-prime lower bound `3 ≤ p` and metric `ε-X₀` convergence bridge. -/

theorem OMA.solution : OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R3.H2 := by
  refine ⟨?_, ?_⟩
  · intro p hp hne
    have h2 := hp.two_le
    omega
  · intro f L h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X₀, hX₀⟩ := h ε hε
    exact ⟨X₀, fun X hX => by simpa only [Real.dist_eq] using hX₀ X hX⟩
