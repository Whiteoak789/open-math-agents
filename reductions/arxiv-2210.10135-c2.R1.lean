import OMAStatements.S_arxiv_2210_10135_c2

-- Reduction arxiv-2210.10135-c2.R1 of the non-nested monochromatic
-- matching conjecture
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @Nocitule
-- Source: J. Barát, A. Gyárfás and G. Tóth, arXiv:2210.10135
-- Split by the matching size: H1 is the case n = 1, proved below as
-- `H1_holds` (the single edge on two vertices). H2 is the case
-- 2 ≤ n, which is the open content.

namespace OMA.R_arxiv_2210_10135_c2_R1
open OMA.S_arxiv_2210_10135_c2

/-- H1: the statement for a matching of size one. -/
def H1 : Prop :=
  ∀ c : Fin (3 * 1 - 1) → Fin (3 * 1 - 1) → Fin 2,
    ∃ (color : Fin 2) (a b : Fin 1 → Fin (3 * 1 - 1)),
      IsMatching a b ∧ NonNested a b ∧ ∀ i, c (a i) (b i) = color

/-- H2: the statement for matchings of size at least two. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ c : Fin (3 * n - 1) → Fin (3 * n - 1) → Fin 2,
    ∃ (color : Fin 2) (a b : Fin n → Fin (3 * n - 1)),
      IsMatching a b ∧ NonNested a b ∧ ∀ i, c (a i) (b i) = color

/-- On two vertices the single edge is a non-nested matching of
size one, in its own colour. -/
theorem H1_holds : H1 := by
  intro c
  refine ⟨c 0 1, fun _ => 0, fun _ => 1, ⟨fun _ => by
    show (0 : Fin (3 * 1 - 1)) < 1
    decide, ?_⟩, ?_, fun _ => rfl⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro i j h
    exact absurd (Subsingleton.elim i j) (by
      intro hij
      subst hij
      exact absurd h.1 (by
        show ¬ (0 : Fin (3 * 1 - 1)) < 0
        decide))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2210_10135_c2.main := by
  intro h1 h2 n hn c
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · interval_cases n
    exact h1 c
  · exact h2 n hge c

end OMA.R_arxiv_2210_10135_c2_R1
