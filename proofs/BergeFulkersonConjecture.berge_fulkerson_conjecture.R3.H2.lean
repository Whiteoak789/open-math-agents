import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R3

/-! The handshaking identity forces the order of a cubic graph to be even. -/

-- Target: BergeFulkersonConjecture.berge_fulkerson_conjecture.R3.H2
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/441067
-- Credit: @Zauberio, the Formal Conjectures Authors, and Gemini Neon (student draft).

open SimpleGraph BergeFulkersonConjecture

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R3.H2 := by
  intro V _ _ G _ hcubic
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    calc
      ∑ v : V, G.degree v = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hcubic v
      _ = Fintype.card V * 3 := by simp
      _ = 3 * Fintype.card V := Nat.mul_comm _ _
  rw [hdeg] at hsum
  rw [Nat.even_iff]
  omega
