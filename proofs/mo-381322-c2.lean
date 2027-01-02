import OMAStatements.S_mo_381322_c2

open Matrix OMA.S_mo_381322_c2

namespace OMA.P_mo_381322_c2

abbrev Idx := Fin 2 ⊕ Fin 2

def sympMatrix {F : Type} [Field F] : Matrix Idx Idx F := fromBlocks 0 1 (-1) 0

def b {F : Type} [Field F] : LinearMap.BilinForm F (Idx → F) := (sympMatrix : Matrix Idx Idx F).toBilin'

theorem b_eval {F : Type} [Field F] (x y : Idx → F) :
    b x y = x ⬝ᵥ (sympMatrix *ᵥ y) := Matrix.toBilin'_apply' _ _ _

theorem j_sq {F : Type} [Field F] : (sympMatrix : Matrix Idx Idx F) * sympMatrix = -1 := by
  calc
    _ = fromBlocks (-1) 0 0 (-1) := by simp [sympMatrix, fromBlocks_multiply]
    _ = -fromBlocks (1 : Matrix (Fin 2) (Fin 2) F) 0 0 1 := by rw [fromBlocks_neg]; simp
    _ = -1 := by rw [fromBlocks_one]

theorem j_unit {F : Type} [Field F] : IsUnit (sympMatrix : Matrix Idx Idx F) :=
  isUnit_of_mul_isUnit_left (show IsUnit ((sympMatrix : Matrix Idx Idx F) * sympMatrix) by
    rw [j_sq]
    exact isUnit_neg_one)

theorem b_alt {F : Type} [Field F] (x : Idx → F) : b x x = 0 := by
  rw [b_eval, sympMatrix, fromBlocks_mulVec]
  simp only [zero_mulVec, one_mulVec, neg_mulVec, zero_add, add_zero]
  conv_lhs => lhs; rw [← Sum.elim_comp_inl_inr x]
  rw [sumElim_dotProduct_sumElim, dotProduct_neg, dotProduct_comm (x ∘ Sum.inr)]
  exact add_neg_cancel _

theorem b_swap {F : Type} [Field F] (x y : Idx → F) : b y x = -b x y := by
  have h := b_alt (x + y)
  simp only [map_add, LinearMap.add_apply, b_alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem partner {F : Type} [Field F] {x : Idx → F} (hx : x ≠ 0) :
    ∃ y, b x y = 1 := by
  by_contra! h
  have hz : ∀ y, b x y = 0 := by
    intro y
    by_contra hy
    exact h ((b x y)⁻¹ • y) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy])
  apply hx
  apply vecMul_injective_iff_isUnit.mpr j_unit
  change x ᵥ* sympMatrix = (0 : Idx → F) ᵥ* sympMatrix
  rw [zero_vecMul]
  funext i
  have hi := hz (Pi.single i 1)
  rwa [b_eval, dotProduct_mulVec, dotProduct_single_one] at hi

theorem entry {F : Type} [Field F] (P M : Matrix Idx Idx F) (i j : Idx) :
    (Pᵀ * (sympMatrix * (M * P)) : Matrix Idx Idx F) i j = b (fun k => P k i) (M *ᵥ fun k => P k j) := by
  rw [b_eval, Matrix.mul_apply']
  rfl

end OMA.P_mo_381322_c2

open OMA.P_mo_381322_c2

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_381322_c2.main := by
  intro F _ _ A B C hB hC
  classical
  let M : Matrix Idx Idx F := fromBlocks A B C (-Aᵀ)
  let f := M.mulVecLin
  have hs : (sympMatrix * M)ᵀ = sympMatrix * M := by
    simp [M, sympMatrix, fromBlocks_multiply, fromBlocks_transpose, hB, hC]
  have hskew (x y : Idx → F) : b x (f y) = -b (f x) y := by
    change b x (M *ᵥ y) = -b (M *ᵥ x) y
    rw [← b_swap (M *ᵥ x) y]
    rw [b_eval, b_eval, mulVec_mulVec, mulVec_mulVec]
    have h := dotProduct_transpose_mulVec (sympMatrix * M) x y
    rw [hs] at h
    exact h
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hev : f v = a • v := hv.apply_eq_smul
  obtain ⟨u, hu⟩ := partner hv.2
  let L := (b v).prod (b u)
  let W := LinearMap.ker L
  have hdim := L.finrank_range_add_finrank_ker
  have hbound := (LinearMap.range L).finrank_le
  have h4 : Module.finrank F (Idx → F) = 4 := by simp [Idx, Module.finrank_fintype_fun_eq_card]
  have h2 : Module.finrank F (F × F) = 2 := by simp [Module.finrank_prod]
  letI : Nontrivial W := Module.nontrivial_of_finrank_pos (by
    change 0 < Module.finrank F (LinearMap.ker L)
    rw [h4] at hdim
    rw [h2] at hbound
    omega)
  have hu' := b_swap v u
  rw [hu] at hu'
  let p : (Idx → F) →ₗ[F] (Idx → F) :=
    LinearMap.id + (b u).smulRight v - (b v).smulRight u
  have hp (x : Idx → F) : p x = x + b u x • v - b v x • u := rfl
  have hmem (x : Idx → F) : p x ∈ W := by
    change (b v (p x), b u (p x)) = (0, 0)
    rw [hp]
    simp [map_smul, b_alt, hu, hu']
  let g := (p.comp (f.comp W.subtype)).codRestrict W (fun x => hmem (f x))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue g
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hew : p (f w) = c • (w : Idx → F) := congrArg Subtype.val hw.apply_eq_smul
  have hwv : b v w = 0 := congrArg Prod.fst w.property
  have hwu : b u w = 0 := congrArg Prod.snd w.property
  have hwne : (w : Idx → F) ≠ 0 := fun h => hw.2 (Subtype.ext h)
  obtain ⟨z, hz⟩ := partner hwne
  have hwv' : b w v = 0 := by simp [b_swap v, hwv]
  have hwu' : b w u = 0 := by simp [b_swap u, hwu]
  have ht : b w (p z) = 1 := by simp [hp, hwv', hwu', hz]
  have htv : b v (p z) = 0 := congrArg Prod.fst (hmem z)
  have htu : b u (p z) = 0 := congrArg Prod.snd (hmem z)
  have hww : b w (f w) = 0 := by
    have h := congrArg (b w) hew
    simpa [hp, hwv', hwu', b_alt] using h
  have hvw : b v (f w) = 0 := by
    simp [hskew v, hev, LinearMap.smul_apply, hwv]
  let cols : Idx → Idx → F := Sum.elim (Fin.cases v (fun _ => w))
    (Fin.cases u (fun _ => p z))
  let P : Matrix Idx Idx F := Matrix.of fun i j => cols j i
  have ht' : b (p z) w = -1 := by rw [b_swap, ht]
  have htv' : b (p z) v = 0 := by rw [b_swap, htv, neg_zero]
  have htu' : b (p z) u = 0 := by rw [b_swap, htu, neg_zero]
  have hP : Pᵀ * sympMatrix * P = sympMatrix := by
    rw [Matrix.mul_assoc]
    have h (i j : Idx) : (Pᵀ * (sympMatrix * P) : Matrix Idx Idx F) i j = b (cols i) (cols j) := by
      simpa only [one_mul, one_mulVec, P, of_apply] using entry P 1 i j
    ext (i | i) (j | j) <;> rw [h] <;> fin_cases i <;> fin_cases j <;>
      simp [cols, sympMatrix, one_apply, b_alt] <;> assumption
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det (A := P)).mp
    (isUnit_of_mul_isUnit_right (hP.symm ▸ j_unit))
  have hpq := P.mul_nonsing_inv hdet
  have hQ : P⁻¹ᵀ * sympMatrix * P⁻¹ = sympMatrix := calc
    _ = P⁻¹ᵀ * (Pᵀ * sympMatrix * P) * P⁻¹ := by rw [hP]
    _ = (P * P⁻¹)ᵀ * sympMatrix * (P * P⁻¹) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = sympMatrix := by simp [hpq]
  let N := P⁻¹ * M * P
  have hPJ : Pᵀ * sympMatrix = sympMatrix * P⁻¹ := by
    nth_rw 2 [← hP]
    rw [mul_nonsing_inv_cancel_right _ _ hdet]
  have hN : sympMatrix * N = Pᵀ * (sympMatrix * (M * P)) := by
    rw [← Matrix.mul_assoc Pᵀ, hPJ]
    simp only [N, Matrix.mul_assoc]
  have hsym : (sympMatrix * N)ᵀ = sympMatrix * N := by
    have hS : sympMatrix * N = Pᵀ * (sympMatrix * M) * P :=
      hN.trans (by simp only [Matrix.mul_assoc])
    rw [hS, transpose_mul, transpose_mul, transpose_transpose, hs]
    simp only [Matrix.mul_assoc]
  have hblocks : sympMatrix * N = fromBlocks N.toBlocks₂₁ N.toBlocks₂₂
      (-N.toBlocks₁₁) (-N.toBlocks₁₂) := by
    conv_lhs => rhs; rw [← fromBlocks_toBlocks N]
    simp [sympMatrix, fromBlocks_multiply]
  have hpair (i j : Fin 2) : b (cols (Sum.inl i)) (f (cols (Sum.inl j))) = 0 := by
    have hvv : b v (f v) = 0 := by simp [hev, b_alt]
    have hwvM : b w (f v) = 0 := by simp [hev, hwv']
    fin_cases i <;> fin_cases j <;> simp [cols] <;> assumption
  have hzero : N.toBlocks₂₁ = 0 := by
    ext i j
    have h := congrArg (fun X : Matrix Idx Idx F => X (Sum.inl i) (Sum.inl j))
      (hblocks.symm.trans hN)
    change N.toBlocks₂₁ i j = _ at h
    rw [entry] at h
    exact h.trans (hpair i j)
  have hD : N.toBlocks₂₂ = -N.toBlocks₁₁ᵀ := by
    rw [hblocks, fromBlocks_transpose] at hsym
    exact ((fromBlocks_inj.mp hsym).2.1).symm.trans (transpose_neg _)
  refine ⟨P⁻¹, hQ, N.toBlocks₁₁, N.toBlocks₁₂, ?_⟩
  change P⁻¹ * M * P⁻¹⁻¹ = _
  rw [P.nonsing_inv_nonsing_inv hdet]
  change N = _
  conv_lhs => rw [← fromBlocks_toBlocks N, hzero, hD]
