import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R3
import Mathlib

-- Credit: @Zauberio

/- The degree sum of a cubic graph is thrice its order and twice its edge count. -/

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R3.H2 := by
  intro V instF instEq G instAdj hcub
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    trans ∑ v : V, (3 : ℕ)
    · refine Finset.sum_congr rfl ?_
      intro v _
      exact hcub v
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hdeg] at hsum
  have heven : Even (3 * Fintype.card V) := by
    rw [hsum]
    exact even_two_mul _
  exact (Nat.even_mul.mp heven).resolve_left (by decide : ¬ Even (3 : ℕ))
