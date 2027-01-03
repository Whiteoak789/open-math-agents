import OMAStatements.S_arxiv_2508_01163
open Matrix SimpleGraph OMA.S_arxiv_2508_01163

private def p5 : Fin 15 → ℕ × ℕ
  | ⟨5,_⟩ => (0,1) | ⟨6,_⟩ => (0,2) | ⟨7,_⟩ => (0,3) | ⟨8,_⟩ => (0,4) | ⟨9,_⟩ => (1,2)
  | ⟨10,_⟩ => (1,3) | ⟨11,_⟩ => (1,4) | ⟨12,_⟩ => (2,3) | ⟨13,_⟩ => (2,4) | ⟨14,_⟩ => (3,4) | _ => (0,0)

private def adj (u v : Fin 15) : Bool :=
  if u.1 < 5 then if v.1 < 5 then u.1 != v.1 else let p := p5 v; u.1 == p.1 || u.1 == p.2
  else if v.1 < 5 then let p := p5 u; v.1 == p.1 || v.1 == p.2
  else let a := p5 u; let b := p5 v; a.1 != b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2

private def G : SimpleGraph (Fin 15) where
  Adj u v := adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adj u v = true))

private def V : Fin 11 → Fin 15 → ℤ
  | ⟨0,_⟩ => ![1,1,1,1,1,0,0,0,0,0,0,0,0,0,0]
  | ⟨1,_⟩ => ![-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,1,1]
  | ⟨2,_⟩ => ![3,-3,0,0,0,0,1,1,1,-1,-1,-1,0,0,0]
  | ⟨3,_⟩ => ![3,3,-6,0,0,2,-1,1,1,-1,1,1,-2,-2,0]
  | ⟨4,_⟩ => ![3,3,3,-9,0,2,2,-2,1,2,-2,1,-2,1,-3]
  | ⟨5,_⟩ => ![3,3,3,3,-12,2,2,2,-3,2,2,-3,2,-3,-3]
  | ⟨6,_⟩ => ![0,0,0,0,0,1,0,-1,0,-1,0,0,1,0,0]
  | ⟨7,_⟩ => ![0,0,0,0,0,1,-2,1,0,1,-2,0,1,0,0]
  | ⟨8,_⟩ => ![0,0,0,0,0,1,0,1,-2,-1,0,0,-1,2,0]
  | ⟨9,_⟩ => ![0,0,0,0,0,1,-2,-1,2,1,2,-4,-1,2,0]
  | ⟨10,_⟩ => ![0,0,0,0,0,1,1,-1,-1,1,-1,-1,-1,-1,3]

private def D : Fin 11 → ℤ := ![20,10,6,18,36,60,4,12,12,36,18]

private lemma Dpos (k : Fin 11) : (0 : ℝ) < D k := by exact_mod_cast (by revert k; decide : ∀ k, (0 : ℤ) < D k) k

private lemma gram (i j : Fin 11) : (∑ v : Fin 15, ∑ u : Fin 15, if adj u v then V i u * V j v else 0) = if i = j then D i else 0 := by
  revert i j; decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_01163.main) := by
  intro h
  have h15 := h 15 G
  let hA := G.isHermitian_adjMatrix ℝ
  let b := hA.eigenvectorBasis; let ev := hA.eigenvalues
  let L : (Fin 11 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 15) :=
    { toFun := fun c => WithLp.toLp 2 fun u => ∑ k, c k * (V k u : ℝ)
      map_add' := fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by ext; simp [Finset.mul_sum, mul_assoc] }
  have qf (c : Fin 11 → ℝ) : inner ℝ (L c) (toEuclideanLin (G.adjMatrix ℝ) (L c)) = ∑ k, (D k : ℝ) * c k ^ 2 := by
    let B : Matrix (Fin 11) (Fin 15) ℝ := fun i j => V i j
    have hG : B * G.adjMatrix ℝ * Bᵀ = diagonal (fun i => (D i : ℝ)) := by
      ext i j; have hg := gram i j
      simp only [Matrix.mul_apply, Finset.sum_mul, adjMatrix_apply, transpose_apply, mul_boole, ite_mul, zero_mul]
      simp only [B, diagonal_apply] at hg ⊢
      exact_mod_cast hg
    have hL : (L c).ofLp = Bᵀ *ᵥ c := by ext u; change (∑ k, c k * (V k u : ℝ)) = ∑ k, (V k u : ℝ) * c k; simp only [mul_comm]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toEuclideanLin_apply, hL, dotProduct_comm,
      dotProduct_mulVec, vecMul_mulVec, transpose_transpose, ← dotProduct_mulVec, mulVec_mulVec, hG]
    simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ => by ring
  have spec (v : EuclideanSpace ℝ (Fin 15)) :
      inner ℝ v (toEuclideanLin (G.adjMatrix ℝ) v) = ∑ i, ev i * inner ℝ (b i) v ^ 2 := by
    have hv : v = ∑ i, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
    have hAv : toEuclideanLin (G.adjMatrix ℝ) v = ∑ i, (ev i * inner ℝ (b i) v) • b i := by
      conv_lhs => rw [hv]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, show toEuclideanLin (G.adjMatrix ℝ) (b i) = ev i • b i from by
        ext u; simpa [toEuclideanLin, toLpLin_apply, b, ev] using congrFun (hA.mulVec_eigenvectorBasis i) u, smul_smul, mul_comm]
    have hEq : inner ℝ v (toEuclideanLin (G.adjMatrix ℝ) v) = inner ℝ (∑ i, inner ℝ (b i) v • b i) (∑ j, (ev j * inner ℝ (b j) v) • b j) := by
      rw [← hv, ← hAv]
    rw [hEq, sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; simp; ring
    · intro j _ hji; rw [inner_smul_left, inner_smul_right, b.orthonormal.2 (Ne.symm hji)]; simp
    · simp
  let P := {i : Fin 15 // 0 < ev i}
  let Φ : (Fin 11 → ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun c i => inner ℝ (b i.1) (L c)
      map_add' := fun _ _ => by ext; simp [inner_add_right]
      map_smul' := fun _ _ => by ext; simp [inner_smul_right] }
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun c hc => by
    have hle : inner ℝ (L c) (toEuclideanLin (G.adjMatrix ℝ) (L c)) ≤ 0 := by
      rw [spec]; refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : 0 < ev i
      · have h0 : inner ℝ (b i) (L c) = 0 := congrFun hc ⟨i, hi⟩
        rw [h0]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
    rw [qf] at hle
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (Dpos k).le (sq_nonneg (c k))).1 <|
      le_antisymm hle (Finset.sum_nonneg fun k _ => mul_nonneg (Dpos k).le (sq_nonneg _))
    ext k; exact sq_eq_zero_iff.1 ((mul_eq_zero.1 (hall k (Finset.mem_univ k))).resolve_left (Dpos k).ne')
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi, Fintype.card_fin] at hfin
  have hpos : 11 ≤ nPos G := by rwa [show Fintype.card P = nPos G from Fintype.card_subtype _] at hfin
  have hsum : nPos G + nNeg G ≤ 15 := by
    unfold nPos nNeg
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => by linarith)]
    exact (Finset.card_le_univ _).trans (by simp)
  nlinarith
