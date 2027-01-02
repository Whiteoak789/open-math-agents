import OMAReductions.R_arxiv_1809_10355_R2_H1_R1

/-! Separate the smallest even case n = 4 from higher even cases n >= 6. -/

namespace OMA.R_arxiv_1809_10355_R2_H1_R1_H1_R1

open Classical in
open OMA.R_arxiv_1809_10355_R2

/-- Even base case n = 4. -/
def H1 : Prop :=
  ∀ B : Finset (Finset (Sym2 (Fin 8))), B.card = 7 →
  (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin 8)).edgeFinset ∧ b.card = 4) →
  (↑B : Set (Finset (Sym2 (Fin 8)))).PairwiseDisjoint id →
  ∃ T : Fin 4 → SimpleGraph (Fin 8),
    (∀ i, (T i).IsTree) ∧
    (∀ e ∈ (⊤ : SimpleGraph (Fin 8)).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
    ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1

/-- Higher even cases n >= 6. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 6 ≤ n →
  ∀ B : Finset (Finset (Sym2 (Fin (2 * n)))), B.card = 2 * n - 1 →
  (∀ b ∈ B, b ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset ∧ b.card = n) →
  (↑B : Set (Finset (Sym2 (Fin (2 * n))))).PairwiseDisjoint id →
  ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
    (∀ i, (T i).IsTree) ∧
    (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (T i).edgeSet) ∧
    ∀ b ∈ B, ∀ i, ((↑b : Set _) ∩ (T i).edgeSet).ncard ≤ 1

theorem main : H1 → H2 → OMA.R_arxiv_1809_10355_R2_H1_R1.H1 := by
  intro h1 h2 n hev h3 B hcard hsub hpd
  by_cases hn4 : n = 4
  · subst hn4; exact h1 B hcard hsub hpd
  · exact h2 n hev (by omega) B hcard hsub hpd

end OMA.R_arxiv_1809_10355_R2_H1_R1_H1_R1
