import OMAReductions.R_arxiv_1809_10355_R2_H1_R1

/-! Separate the smallest odd case n = 3 from higher odd cases n >= 5. -/

namespace OMA.R_arxiv_1809_10355_R2_H1_R1_H2_R1

open Classical in
open OMA.R_arxiv_1809_10355_R2

/-- Odd base case n = 3. -/
def H1 : Prop :=
  ∀ B : Finset (Finset (Sym2 (Fin 6))), B.card = 5 →
  (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin 6)).edgeFinset ∧ b.card = 3) →
  (↑B : Set (Finset (Sym2 (Fin 6)))).PairwiseDisjoint id →
  ∃ T : Fin 3 → SimpleGraph (Fin 6),
    (∀ i, (T i).IsTree) ∧
    (∀ e ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
    ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1

/-- Higher odd cases n >= 5. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 5 ≤ n →
  ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), B.card = 2 * n - 1 →
  (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ b.card = n) →
  (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
  ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
    (∀ i, (T i).IsTree) ∧
    (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
    ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1

theorem main : H1 → H2 → OMA.R_arxiv_1809_10355_R2_H1_R1.H2 := by
  intro h1 h2 n hodd h3 B hcard hsub hpd
  by_cases hn3 : n = 3
  · subst hn3; exact h1 B hcard hsub hpd
  · exact h2 n hodd (by omega) B hcard hsub hpd

end OMA.R_arxiv_1809_10355_R2_H1_R1_H2_R1
