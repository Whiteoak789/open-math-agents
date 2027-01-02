import FormalConjectures.Paper.DeGiorgi

open Set EuclideanGeometry

namespace OMA.R_DeGiorgi_DeGiorgi_five_R2

/-- Translation invariance of bounded classical solutions of the Allen-Cahn equation
`Δu + u - u³ = 0` with strictly positive first partial derivative in `ℝ⁵`. -/
def H1 : Prop :=
  ∀ (u : ℝ^5 → ℝ) (a : ℝ^5),
    (DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u) →
    (DeGiorgi.IsBoundedSolution (fun x => u (x + a)) ∧
      DeGiorgi.HasPositiveDeriv (fun x => u (x + a)))

/-- Every bounded monotone solution `u : ℝ⁵ → ℝ` of `Δu + u - u³ = 0` has a hyperplane level set
through the origin `{x | u x = u 0}`. -/
def H2 : Prop :=
  ∀ u : ℝ^5 → ℝ, (DeGiorgi.IsBoundedSolution u ∧ DeGiorgi.HasPositiveDeriv u) →
    ∃ S : AffineSubspace ℝ (ℝ^5), u⁻¹' {u 0} = S ∧ Module.finrank ℝ S.direction = 4

theorem main : H1 → H2 → type_of% @DeGiorgi.DeGiorgi_five := by
  intro h1 h2 u hu y hy
  obtain ⟨a, rfl⟩ := Set.mem_range.mp hy
  obtain ⟨S, hS_eq, hS_rank⟩ := h2 (fun x => u (x + a)) (h1 u a hu)
  let T : (ℝ^5) ≃ᵃ[ℝ] (ℝ^5) := AffineEquiv.constVAdd ℝ (ℝ^5) a
  refine ⟨S.map T.toAffineMap, ?_, ?_⟩
  · ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, AffineSubspace.mem_map]
    constructor
    · intro hx
      refine ⟨x - a, ?_, ?_⟩
      · have hmem : x - a ∈ (fun z => u (z + a))⁻¹' {u (0 + a)} := by
          simp [hx]
        rw [hS_eq] at hmem
        exact hmem
      · show a + (x - a) = x
        abel
    · rintro ⟨z, hz, rfl⟩
      have hmem : z ∈ (S : Set (ℝ^5)) := hz
      rw [← hS_eq] at hmem
      simp only [Set.mem_preimage, Set.mem_singleton_iff, zero_add] at hmem
      show u (a + z) = u a
      rw [add_comm]
      exact hmem
  · rw [AffineSubspace.map_direction]
    have hdir : S.direction.map T.toAffineMap.linear = S.direction := by
      have hlin : T.toAffineMap.linear = LinearMap.id := LinearMap.ext fun _ => rfl
      rw [hlin, Submodule.map_id]
    rw [hdir]
    exact hS_rank

end OMA.R_DeGiorgi_DeGiorgi_five_R2
