import OMAStatements.S_mo_277278

open OMA.S_mo_277278 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_277278.main := by
  classical
  intro m n A b t
  have solve (s : Finset (Rows m n)) (x : Fin n → ℝ)
      (hd : ((subRows A s).transpose * subRows A s).det ≠ 0)
      (hx : (subRows A s).mulVec x = fun i : s => rhs b t i.1) : candidate A b s t = x := by
    let M := subRows A s
    change (M.transpose * M)⁻¹.mulVec (M.transpose.mulVec _) = x
    rw [← hx, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mulVec]
  constructor
  · intro h s hd x hx ht
    refine h _ ⟨hx, fun y hy z hz ⟨a, c, ha, hc, hs, heq⟩ => ?_⟩
    have ty : (subRows A s).mulVec y = fun i : s => rhs b t i.1 := funext fun i => by
      have H := congrFun (congrArg (subRows A s).mulVecLin heq) i
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply] at H
      rw [ht] at H
      change a * (rows A).mulVec y i.1 + c * (rows A).mulVec z i.1 = rhs b t i.1 at H
      change (rows A).mulVec y i.1 = rhs b t i.1
      by_contra hn
      nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne (hy i.1) hn) ha,
        mul_le_mul_of_nonneg_left (hz i.1) hc.le, congrArg (· * rhs b t i.1) hs]
    exact (solve s y hd ty).symm.trans (solve s x hd ht)
  · intro h x hx
    let s : Finset (Rows m n) := Finset.univ.filter fun i => (rows A).mulVec x i = rhs b t i
    have ht : (subRows A s).mulVec x = fun i : s => rhs b t i.1 := funext fun i => (Finset.mem_filter.1 i.2).2
    have hd : ((subRows A s).transpose * subRows A s).det ≠ 0 := by
      let M := subRows A s
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      change Function.Injective (M.transpose * M).mulVecLin
      rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, Submodule.eq_bot_iff]
      intro d hd
      let u := (rows A).mulVec x; let v := (rows A).mulVec d; let c := rhs (n := n) b t
      have small (i : Rows m n) : ∀ᶠ e : ℝ in 𝓝 0, u i + e * v i ≤ c i ∧ u i - e * v i ≤ c i := by
        by_cases hi : u i = c i
        · have hv : v i = 0 := congrFun hd ⟨i, by simpa [s] using hi⟩
          exact Eventually.of_forall fun _ => by simp [hv, hi]
        · have near : ContinuousAt (fun e : ℝ => u i + |e * v i|) 0 := by fun_prop
          filter_upwards [near.eventually_lt_const (by simpa using lt_of_le_of_ne (hx.1 i) hi)] with e bound
          exact ⟨by linarith [le_abs_self (e * v i)], by linarith [neg_le_abs (e * v i)]⟩
      obtain ⟨e, H, he⟩ := (((eventually_all.2 small).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
      have hp : x + e • d ∈ poly A b t := by change (rows A).mulVecLin _ ≤ c; rw [map_add, map_smul]; exact fun i => (H i).1
      have hm : x - e • d ∈ poly A b t := by change (rows A).mulVecLin _ ≤ c; rw [map_sub, map_smul]; exact fun i => (H i).2
      have hseg : x ∈ openSegment ℝ (x + e • d) (x - e • d) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, funext fun j => by simp; ring⟩
      exact (smul_eq_zero.1 (add_eq_left.1 (hx.2 hp hm hseg))).resolve_left (Set.mem_Ioi.1 he).ne'
    have hcand := h s hd; rw [solve s x hd ht] at hcand; exact hcand hx.1 ht
