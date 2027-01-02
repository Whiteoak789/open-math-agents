import OMAStatements.S_mo_380103

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/33569
-- Credit: @connoranderson for the original proof.

namespace OMA.S_mo_380103
open Matrix Finset Unitary
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private lemma trace_rank (M : Matrix ι ι ℝ) (h : M.IsHermitian) :
    M.trace^2 ≤ (M.rank : ℝ)*(M*M).trace := by
  have hsq : (M*M).trace=∑ i,h.eigenvalues i^2 := by
    conv_lhs => rw [h.spectral_theorem,← map_mul,conjStarAlgAut_apply,trace_mul_cycle,
      coe_star_mul_self,one_mul]
    simp [sq]
  have := sq_sum_le_card_mul_sum_sq (s := univ.filter (h.eigenvalues · ≠ 0)) (f := h.eigenvalues)
  rw [sum_filter_ne_zero,sum_filter_of_ne (by simp)] at this
  rw [h.rank_eq_card_non_zero_eigs,hsq,Fintype.card_subtype]
  simpa [h.trace_eq_sum_eigenvalues] using this

lemma real_bound (G : SimpleGraph ι) [DecidableRel G.Adj] (K : ι → ℕ) (k : ℕ)
    (hk : 0<k) (hl : ∀ i,k≤K i) (hd : degrees G K) :
    Fintype.card ι*k ≤ (mat ℝ G K).rank*(k+2) := by
  let m := mat ℝ G K
  let s (i : ι) : ℝ := (Real.sqrt (K i))⁻¹
  let T := diagonal s*m*diagonal s
  have ki (i : ι) : 0<(K i : ℝ) := by exact_mod_cast hk.trans_le (hl i)
  have k0 : 0<(k:ℝ) := by exact_mod_cast hk
  have hs (i : ι) : s i*s i=(K i : ℝ)⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt (ki i).le]
  have entry (i j : ι) : T i j=s i*m i j*s j := by simp only [T,mul_diagonal,diagonal_mul]
  have hT : T.IsHermitian := by
    simpa [T,m,mat] using isHermitian_mul_mul_conjTranspose (diagonal s)
      ((isHermitian_diagonal fun i => (K i : ℝ)).add (G.isHermitian_adjMatrix ℝ))
  have htr : T.trace=Fintype.card ι := by
    have h1 (i : ι) : T i i=1 := by
      rw [entry,mul_right_comm,hs]; simp [m,mat,(ki i).ne']
    simp [trace,h1]
  have hsq : (T*T).trace ≤ Fintype.card ι*(1+2/(k:ℝ)) := by
    have hrow (i : ι) : (T*T) i i ≤ 1+2/(k:ℝ) := by
      have := (ki i).ne'
      have h (j : ι) : T i j*T j i ≤
          (if i=j then 1 else 0)+if G.Adj i j then (K i : ℝ)⁻¹*(k:ℝ)⁻¹ else 0 := by
        rw [show T j i=T i j from hT.apply i j,
          show T i j*T i j=(K i : ℝ)⁻¹*(K j : ℝ)⁻¹*m i j^2 by rw [entry,← hs,← hs]; ring]
        rcases eq_or_ne i j with rfl | hij
        · simp [m,mat]
          field_simp
          rfl
        · by_cases ha : G.Adj i j <;> simp [m,mat,hij,ha]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ k0 (by exact_mod_cast hl j)) (by positivity)
      refine (sum_le_sum fun j _ => h j).trans_eq ?_
      simp [sum_add_distrib,← sum_filter,hd i]
      field_simp
    exact (sum_le_sum fun i _ => hrow i).trans_eq (by simp [mul_add])
  have h := trace_rank T hT
  rw [htr] at h
  have h2 := (h.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 <|
      (rank_mul_le_left _ _).trans (rank_mul_le_right _ m)) (by positivity))
  rcases (Fintype.card ι).eq_zero_or_pos with he | he
  · simp [he]
  have hn : (0:ℝ)<Fintype.card ι := by exact_mod_cast he
  have h3 : (Fintype.card ι : ℝ) ≤ m.rank*(1+2/k) := le_of_mul_le_mul_left (by linarith) hn
  field_simp at h3
  exact_mod_cast h3

/-- Include the diagonal in the support budget only when it survives modulo p. -/
lemma mod_bound (G : SimpleGraph ι) [DecidableRel G.Adj] (K : ι → ℕ)
    (d p : ℕ) [Fact p.Prime] (hp : ∀ i,0<K i) (hd : degrees G K)
    (budget : ∀ i, 2*K i + (if (K i : ZMod p) = 0 then 0 else 1) ≤ d) :
    Fintype.card ι ≤ (mat (ZMod p) G K).rank*d := by
  classical
  let M := mat (ZMod p) G K
  obtain ⟨b,hb,hspan,hli⟩ := exists_linearIndependent (ZMod p) (Set.range M.row)
  have hcover : univ ⊆ b.toFinset.biUnion fun v => univ.filter (v · ≠ 0) := by
    intro j _
    suffices ∃ v ∈ b, v j ≠ 0 by simpa
    by_contra! h
    obtain ⟨i,hi⟩ : (univ.filter (G.Adj j)).Nonempty :=
      card_pos.1 (by have := hd j; have := hp j; omega)
    have ha : G.Adj i j := (mem_filter.1 hi).2.symm
    have : Submodule.span (ZMod p) b ≤
        LinearMap.ker (LinearMap.proj j : (ι → ZMod p) →ₗ[ZMod p] ZMod p) := Submodule.span_le.2 h
    replace this := this (hspan.ge (Submodule.subset_span ⟨i,rfl⟩))
    simp [M,mat,ha.ne,ha] at this
  refine (card_le_card hcover).trans ((card_biUnion_le_card_mul _ _ d fun v hv => ?_).trans_eq ?_)
  · obtain ⟨i,rfl⟩ := hb (Set.mem_toFinset.1 hv)
    have h : univ.filter (M.row i · ≠ 0) ⊆
        univ.filter (G.Adj i) ∪ if (K i : ZMod p)=0 then ∅ else {i} := by
      intro j
      rcases eq_or_ne i j with rfl | e
      · split <;> simp_all [M,mat]
      · simp [M,mat,e]
        exact .inl
    refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
    simpa [hd i,apply_ite card] using budget i
  · rw [M.rank_eq_finrank_span_row,← hspan,finrank_span_set_eq_card hli]

private lemma part_nbr {h s k : ℕ} (i : Fin h × Fin s × Fin k) :
    univ.filter ((partGraph h s k).Adj i) = {i.1} ×ˢ univ.erase i.2.1 ×ˢ univ := by
  ext; rw [mem_filter]; simp [partGraph,eq_comm,-singleton_product]

lemma bip_blocks (h p : ℕ) [Fact p.Prime] :
    degrees (partGraph h 2 (2*p)) (fun _=>p) ∧
      (mat (ZMod p) (partGraph h 2 (2*p)) (fun _=>p)).rank ≤ 2*h := by
  refine ⟨fun _ => by simp [part_nbr],?_⟩
  let f (i : Fin h × Fin 2 × Fin (2*p)) : Fin h × Fin 2 × Fin 1 := (i.1,i.2.1,0)
  have he : mat (ZMod p) (partGraph h 2 (2*p)) (fun _=>p) =
      ((partGraph h 2 1).adjMatrix _).submatrix f f := by
    ext; simp [mat]; rfl
  rw [he]
  exact (rank_submatrix_le ..).trans ((rank_le_card_width _).trans (by simp [mul_comm]))

lemma trip_blocks (h k : ℕ) (hk : 0<k) :
    degrees (partGraph h 3 k) (fun _=>k) ∧
      (mat ℝ (partGraph h 3 k) (fun _=>k)).rank+2*h ≤ 3*h*k := by
  refine ⟨fun _ => by simp [part_nbr],?_⟩
  let B : Matrix (Fin 3) (Fin 2) ℝ := !![1,0;0,1;-1,-1]
  let N : Matrix (Fin h × Fin 3 × Fin k) (Fin h × Fin 2) ℝ :=
    of fun i j => if i.1=j.1 then B i.2.1 j.2 else 0
  let M := mat ℝ (partGraph h 3 k) (fun _=>k)
  have hN : 2*h ≤ N.rank := by
    let J (j : Fin h × Fin 2) : Fin h × Fin 3 × Fin k := (j.1,j.2.castSucc,⟨0,hk⟩)
    have e : N.submatrix J id=1 := by
      ext ⟨a,u⟩ ⟨b,v⟩
      fin_cases u <;> fin_cases v <;> simp [J,N,B,one_apply]
    have hh := N.rank_submatrix_le J id
    rw [e,rank_one] at hh
    simpa [mul_comm] using hh
  have hMN : M*N=0 := by
    ext ⟨x,i,z⟩ ⟨d,l⟩
    have hB : ∑ j,B j l=0 := by
      fin_cases l <;> simp [B,Fin.sum_univ_three]
    simp only [M,mat,Matrix.add_mul,Matrix.add_apply,diagonal_mul]
    rw [mul_apply',SimpleGraph.adjMatrix_dotProduct,SimpleGraph.neighborFinset_eq_filter,part_nbr]
    simp only [N,of_apply,sum_product,sum_singleton,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    split_ifs <;> simp [← mul_sum,hB]
  have hh := rank_add_rank_le_card_of_mul_eq_zero hMN
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  linarith
end OMA.S_mo_380103

open OMA.S_mo_380103 in
theorem OMA.solution : type_of% @OMA.S_mo_380103.main := by
  refine ⟨fun _ _ _ => real_bound,?_,trip_blocks,?_⟩
  · intro V _ _ G _ K u p _ hp hu hd
    apply mod_bound G K (2*u+1) p hp hd
    intro i
    have := hu i
    split <;> omega
  · intro h p hp
    obtain ⟨hd,hr⟩ := bip_blocks h p
    have pos := hp.out.pos
    refine ⟨hd,le_antisymm hr (Nat.le_of_mul_le_mul_right (c:=2*p) ?_ (by omega))⟩
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc,Nat.mul_left_comm,
      Nat.mul_comm] using mod_bound _ _ (2*p) p (fun _ => pos) hd (by simp)
