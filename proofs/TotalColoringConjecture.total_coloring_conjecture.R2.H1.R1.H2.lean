import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.R2.H1.R1.H2: hypothesis H2 of reduction TotalColoringConjecture.total_coloring_conjecture.R2.H1.R1
-- Credit: @Shas3011
-- H2 := ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), ¬ Nonempty V → Even d → G.IsRegularOfDegree d → G.TotalColorable (d + 2)

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R2_H1_R1.H2 := by
  intro V _ _ G _ d hV _ _
  haveI : IsEmpty V := not_nonempty_iff.mp hV
  haveI : IsEmpty G.edgeSet := ⟨fun ⟨e, _⟩ => Sym2.ind (fun v _ => isEmptyElim v) e⟩
  refine ⟨fun x => match x with
    | Sum.inl v => isEmptyElim v
    | Sum.inr e => isEmptyElim e, ?_, ?_, ?_⟩
  · exact fun v => isEmptyElim v
  · exact fun e => isEmptyElim e
  · exact fun v => isEmptyElim v
