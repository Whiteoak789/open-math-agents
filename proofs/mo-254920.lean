import OMAStatements.S_mo_254920
open OMA.S_mo_254920 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_254920.main := by
  intro K _ _ _ c d _ _
  have de (g : G K) i j : entry (dual g) i j = entry g⁻¹ ((Equiv.swap 0 1) j) ((Equiv.swap 0 1) i) := rfl
  have bor (g : G K) (h : entry g 1 0 = 0) : entry (dual g) 0 0 = (entry g 1 1)⁻¹ ∧ entry (dual g) 1 0 = 0 := by
    have z (j : Fin 2) := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 1 j) g.mul_inv
    have zz := z 1; have zo := z 0
    unfold entry at h; simp [mul_apply, Fin.sum_univ_two, h] at zz zo
    rw [de g 0 0, de g 1 0]
    simpa [entry] using And.intro (inv_eq_of_mul_eq_one_right zz).symm (zo.resolve_left (left_ne_zero_of_mul_eq_one zz))
  let e : U K ≃* G K := ⟨⟨(·.1.1), fun g => ⟨(g, dual g), rfl⟩, fun g => Subtype.ext (Prod.ext rfl g.2), fun _ => rfl⟩, fun _ _ => rfl⟩
  have h₁ : Continuous e := continuous_fst.comp continuous_subtype_val
  have hd : Continuous (dual (K := K)) := Units.continuous_iff.2
    ⟨continuous_pi fun i => continuous_pi fun j => by
        change Continuous (fun g : G K => entry (dual g) i j); simp_rw [de]; exact (Units.continuous_val.comp continuous_inv).matrix_elem _ _,
     continuous_pi fun i => continuous_pi fun j => by
        change Continuous (fun g : G K => entry (dual g)⁻¹ i j); simp_rw [← map_inv, de, inv_inv]; exact Units.continuous_val.matrix_elem _ _⟩
  have h₂ : Continuous e.symm := (continuous_id.prodMk hd).subtype_mk _
  refine ⟨e, fun _ => rfl, h₁, h₂, fun f => ⟨fun ⟨lc, h⟩ => ⟨lc.comp_continuous h₁, fun b hb _ x => ?_⟩,
    fun ⟨lc, h⟩ => ⟨by simpa [Function.comp_assoc] using lc.comp_continuous h₂, fun b hb x => ?_⟩⟩, fun f g x => congrArg f (map_mul e x g)⟩
  · have hd := (bor b.1.1 hb).1; rw [show dual b.1.1 = b.1.2 from b.2] at hd
    simpa [e, Function.comp_def, hd, div_eq_mul_inv] using h b.1.1 hb x.1.1
  · simpa [Function.comp_def, e, (bor b hb).1, div_eq_mul_inv] using h (e.symm b) hb (bor b hb).2 (e.symm x)
