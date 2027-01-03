import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R3

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R2_H2_R2_H1_R3.H2 := by
  intro L hNP
  refine ⟨?_, fun x => by cases L x <;> simp⟩
  change (fun x => !(!L x)) ∈ ComplexityTheory.NP
  have heq : (fun x => !(!L x)) = L := funext fun x => Bool.not_not (L x)
  rwa [heq]
