import OMAStatements.S_arxiv_1906_10332

-- Label edges p+1..p+q, and vertices 1..p in increasing order of their incident edge sums
-- (Tuple.sort), so the weight is strictly monotone in the vertex label, hence injective.
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_10332.main := fun V _ _ G _ => by
  let e := Fintype.equivFin V
  let E := Fintype.equivFin G.edgeSet
  let t i := ∑ x with e.symm i ∈ x.1, (Fintype.card V + E x + 1)
  let σ := e.trans (Tuple.sort t)⁻¹
  exact ⟨(σ.sumCongr E).trans finSumFinEquiv, fun u v h w => h.ne (σ.injective (((Tuple.monotone_sort t).add_strictMono fun _ _ => id).injective (by simp [OMA.S_arxiv_1906_10332.weight, σ, t] at w ⊢; omega)))⟩
