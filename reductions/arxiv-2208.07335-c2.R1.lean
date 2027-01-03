import OMAStatements.S_arxiv_2208_07335_c2

-- Reduction arxiv-2208.07335-c2.R1 of the K_7-minor 7-colorability
-- question
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @Nocitule
-- Source: M. Rolek, Z.-X. Song and R. Thomas, arXiv:2208.07335
-- Split by the number of vertices: H1 is the case of at most seven
-- vertices, proved below as `H1_holds` (an injective assignment of
-- the seven colors is a proper coloring). H2 is the case of more
-- than seven vertices, which is the open content.

namespace OMA.R_arxiv_2208_07335_c2_R1
open OMA.S_arxiv_2208_07335_c2

/-- H1: the statement for graphs on at most seven vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 7 →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G → G.Colorable 7

/-- H2: the statement for graphs on more than seven vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 7 < Fintype.card V →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G → G.Colorable 7

/-- At most seven vertices can all receive distinct colors from
`Fin 7`, and distinct colors are a proper coloring. -/
theorem H1_holds : H1 := by
  intro V _ G hcard _
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → Fin 7 := fun v => Fin.castLE hcard (e v)
  have hf : Function.Injective f := by
    intro a b hab
    apply e.injective
    apply Fin.ext
    have h := congrArg Fin.val hab
    simpa [f] using h
  exact ⟨⟨f, fun {a b} hab hfab => (G.ne_of_adj hab) (hf hfab)⟩⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2208_07335_c2.main := by
  intro h1 h2 V _ G hminor
  by_cases hcard : Fintype.card V ≤ 7
  · exact h1 V G hcard hminor
  · exact h2 V G (Nat.lt_of_not_le hcard) hminor

end OMA.R_arxiv_2208_07335_c2_R1
