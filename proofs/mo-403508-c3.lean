import OMAStatements.S_mo_403508_c3

namespace OMA.P_mo_403508_c3

open OMA.S_mo_403508_c3
open Matrix

/-! The mixed-input trace lemma comes from mo-403508-c2. The ambient identity
also treats tuples with zero or several subalgebra inputs, and identifies
the complete alternating form with a wedge. -/

theorem key {R : Type} [AddCommGroup R] [Module ℝ R] [FiniteDimensional ℝ R] {n : ℕ}
    (hn : Module.finrank ℝ R = n) (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (T : R →ₗ[ℝ] R) (x : Fin n → R) :
    ∑ j, v (Function.update x j (T (x j))) = LinearMap.trace ℝ R T * v x := by
  classical
  let bR := Module.finBasisOfFinrankEq ℝ R hn
  let M := bR.toMatrix x
  let A := LinearMap.toMatrix bR bR T
  have hv : ∀ y, v y = v bR * (bR.toMatrix y).det := by
    intro y
    conv_lhs => rw [v.eq_smul_basis_det bR]
    rw [AlternatingMap.smul_apply, Module.Basis.det_apply, smul_eq_mul]
  have hcol : ∀ j, bR.repr (x j) = fun i => M i j := by
    intro j
    funext i
    rfl
  have hterm : ∀ j, (bR.toMatrix (Function.update x j (T (x j)))).det = (M.adjugate * A * M) j j := by
    intro j
    rw [Module.Basis.toMatrix_update, ← LinearMap.toMatrix_mulVec_repr bR bR T, ← cramer_apply,
      cramer_eq_adjugate_mulVec, mulVec_mulVec, hcol j]
    simp only [mulVec, dotProduct, mul_apply]
    rfl
  have hsum : ∑ j, v (Function.update x j (T (x j))) = ∑ j, v bR * (M.adjugate * A * M) j j :=
    Finset.sum_congr rfl fun j _ => by rw [hv (Function.update x j (T (x j))), hterm]
  have htr : ∑ j, (M.adjugate * A * M) j j = A.trace * M.det := by
    change Matrix.trace (M.adjugate * A * M) = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, smul_eq_mul, mul_comm]
  rw [hsum, hv x, ← Finset.mul_sum, htr, LinearMap.trace_eq_matrix_trace ℝ bR T]
  ring


variable {G K R : Type} [LieRing G] [LieAlgebra ℝ G]
  [LieRing K] [LieAlgebra ℝ K] [AddCommGroup R] [Module ℝ R]

private theorem alt_zero {V I : Type} [AddCommGroup V] [Module ℝ V]
    (v : V [⋀^I]→ₗ[ℝ] ℝ) (x : I → V) (i : I) (hi : x i = 0) : v x = 0 := by
  classical
  rw [← Function.update_eq_self i x, hi, v.map_update_zero]

private theorem top_zero [FiniteDimensional ℝ R] {n : ℕ} (hn : Module.finrank ℝ R = n)
    (w : R [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) (x : Fin (n + 1) → R) : w x = 0 := by
  apply w.map_linearDependent
  intro h
  have hc := h.fintype_card_le_finrank
  rw [Fintype.card_fin, hn] at hc
  omega

private noncomputable def bracketSum {m : ℕ} (p : G →ₗ[ℝ] R)
    (v : R [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (y : G) (x : Fin (m + 1) → G) : ℝ :=
  ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) *
    v (vecCons (p ⁅y, x j⁆) (p ∘ j.removeNth x))

private theorem koszul_eval {m : ℕ} (p : G →ₗ[ℝ] R)
    (v : R [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (x : Fin (m + 2) → G) :
    koszul (v.compLinearMap p) x =
      -(2 : ℝ)⁻¹ * ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) * bracketSum p v (x i) (i.removeNth x) := by
  simp only [koszul, AlternatingMap.smul_apply, AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.comp_apply, AlternatingMap.alternatizeUncurryFinLM_apply, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul,
    bracketSum, bracketInsert, LinearMap.coe_mk, AddHom.coe_mk,
    AlternatingMap.curryLeft_apply_apply, LieAlgebra.ad_apply, AlternatingMap.compLinearMap_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  funext l
  exact Fin.cases rfl (fun _ => rfl) l

private theorem wedge_eval {n : ℕ} (t : G →ₗ[ℝ] ℝ) (p : G →ₗ[ℝ] R)
    (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (x : Fin (n + 1) → G) :
    wedgeCovector t (v.compLinearMap p) x =
      ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * (t (x i) * v (p ∘ i.removeNth x)) := by
  simp [wedgeCovector, AlternatingMap.alternatizeUncurryFin_apply, smul_eq_mul, Function.comp_def]

private theorem projected_tail {m : ℕ} (p : G →ₗ[ℝ] R) (b : R →ₗ[ℝ] G)
    (hp : ∀ r, p (b r) = r) (x : Fin (m + 1) → R) (j : Fin (m + 1)) :
    p ∘ j.removeNth (b ∘ x) = j.removeNth x := by
  funext l
  exact hp (x (j.succAbove l))

private theorem first_brackets [FiniteDimensional ℝ R] {m : ℕ}
    (p : G →ₗ[ℝ] R) (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ[ℝ] G)
    (hp : ∀ r, p (b r) = r)
    (hn : Module.finrank ℝ R = m + 1)
    (v : R [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (k : K) (x : Fin (m + 1) → R) :
    bracketSum p v (a k) (b ∘ x) = LinearMap.trace ℝ R (quotientAction a b p k) * v x := by
  rw [← key hn v (quotientAction a b p k) x]
  unfold bracketSum
  apply Finset.sum_congr rfl
  intro j _
  rw [projected_tail p b hp, ← Fin.insertNth_removeNth j (quotientAction a b p k (x j)) x,
    AlternatingMap.map_insertNth]
  simp [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, quotientAction]

private theorem other_brackets {m : ℕ} (p : G →ₗ[ℝ] R) (a : K →ₗ⁅ℝ⁆ G)
    (b : R →ₗ[ℝ] G) (ha : ∀ k, p (a k) = 0) (hb : ∀ r, p (b r) = r)
    (v : R [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (k : K) (r : R) (y : Fin m → R) :
    bracketSum p v (b r) (vecCons (a k) (b ∘ y)) =
      -v (vecCons (quotientAction a b p k r) y) := by
  rw [bracketSum, Fin.sum_univ_succ]
  have hy : p ∘ Fin.removeNth (α := fun _ => G) (0 : Fin (m + 1)) (vecCons (a k) (b ∘ y)) = y := by
    funext l
    simpa using hb (y l)
  have hneg : p ⁅b r, a k⁆ = -quotientAction a b p k r := by
    rw [← lie_skew (b r) (a k), map_neg]
    rfl
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, hy, hneg]
  have hz : ∑ j : Fin m, (-1 : ℝ) ^ (j.succ : ℕ) *
      v (vecCons (p ⁅b r, vecCons (a k) (b ∘ y) j.succ⁆)
        (p ∘ j.succ.removeNth (vecCons (a k) (b ∘ y)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have : NeZero m := ⟨Nat.ne_of_gt j.pos⟩
    rw [alt_zero v _ (0 : Fin m).succ, mul_zero]
    change p (vecCons (a k) (b ∘ y) (j.succ.succAbove 0)) = 0
    rw [Fin.succ_succAbove_zero, Matrix.cons_val_zero]
    exact ha k
  rw [hz, add_zero]
  change v (vecCons (-quotientAction a b p k r) y) = _
  rw [← AlternatingMap.curryLeft_apply_apply, map_neg, AlternatingMap.neg_apply]
  rfl

private theorem mixed_koszul [FiniteDimensional ℝ R] {m : ℕ}
    (p : G →ₗ[ℝ] R) (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ[ℝ] G)
    (ha : ∀ k, p (a k) = 0) (hb : ∀ r, p (b r) = r)
    (hn : Module.finrank ℝ R = m + 1)
    (v : R [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ) (k : K) (x : Fin (m + 1) → R) :
    koszul (v.compLinearMap p) (vecCons (a k) (b ∘ x)) =
      -(LinearMap.trace ℝ R (quotientAction a b p k) * v x) := by
  rw [koszul_eval, Fin.sum_univ_succ]
  have h0 : Fin.removeNth (α := fun _ => G) (0 : Fin (m + 2)) (vecCons (a k) (b ∘ x)) = b ∘ x := by simp
  simp only [Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_mul, h0,
    first_brackets p a b hb hn v k x]
  have ht : ∀ i : Fin (m + 1), Fin.removeNth (α := fun _ => G) i.succ (vecCons (a k) (b ∘ x)) =
      vecCons (a k) (b ∘ i.removeNth x) := by
    intro i
    change Fin.cons (a k) (b ∘ x) ∘ i.succ.succAbove = _
    rw [Fin.cons_comp_succ_succAbove]
    rfl
  have hs :
      ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i.succ : ℕ) *
        bracketSum p v (vecCons (a k) (b ∘ x) i.succ)
          (Fin.removeNth (α := fun _ => G) i.succ (vecCons (a k) (b ∘ x))) =
      ∑ i, v (Function.update x i (quotientAction a b p k (x i))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [ht, Matrix.cons_val_succ, Function.comp_apply, other_brackets p a b ha hb, Fin.val_succ, pow_succ]
    rw [← Fin.insertNth_removeNth i (quotientAction a b p k (x i)) x,
      AlternatingMap.map_insertNth]
    simp [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  rw [hs, key hn]
  ring


private theorem wedge_two {n : ℕ} (t : G →ₗ[ℝ] ℝ) (p : G →ₗ[ℝ] R)
    (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (x : Fin (n + 1) → G)
    {s u : Fin (n + 1)} (hsu : s ≠ u) (hs : p (x s) = 0) (hu : p (x u) = 0) :
    wedgeCovector t (v.compLinearMap p) x = 0 := by
  rw [wedge_eval]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨l, hl⟩ : ∃ l, p (x (i.succAbove l)) = 0 := by
    by_cases h : s = i
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (show u ≠ i from h ▸ hsu.symm)
      exact ⟨l, by rw [hl, hu]⟩
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h
      exact ⟨l, by rw [hl, hs]⟩
  rw [alt_zero v _ l hl, mul_zero, mul_zero]

private theorem koszul_two {m : ℕ} (p : G →ₗ[ℝ] R) (v : R [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)
    (x : Fin (m + 2) → G) {s u : Fin (m + 2)} (hsu : s ≠ u)
    (hs : p (x s) = 0) (hu : p (x u) = 0) (hsu' : p ⁅x s, x u⁆ = 0) :
    koszul (v.compLinearMap p) x = 0 := by
  rw [koszul_eval]
  suffices h : ∀ i, bracketSum p v (x i) (i.removeNth x) = 0 by simp [h]
  intro i
  apply Finset.sum_eq_zero
  intro j _
  let k := i.succAbove j
  suffices h : v (vecCons (p ⁅x i, x k⁆) (p ∘ j.removeNth (i.removeNth x))) = 0 by
    exact mul_eq_zero_of_right _ h
  have hres (d : Fin (m + 2)) (hdi : d ≠ i) (hdk : d ≠ k) (hd : p (x d) = 0) :
      v (vecCons (p ⁅x i, x k⁆) (p ∘ j.removeNth (i.removeNth x))) = 0 := by
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hdi
    have hlj : l ≠ j := fun h => hdk (by simpa [h, k] using hl.symm)
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hlj
    apply alt_zero v _ q.succ
    change p (x (i.succAbove (j.succAbove q))) = 0
    rw [hq, hl, hd]
  by_cases hS : s = i ∨ s = k
  · by_cases hU : u = i ∨ u = k
    · apply alt_zero v _ 0
      change p ⁅x i, x k⁆ = 0
      rcases hS with h | h <;> rcases hU with h' | h'
      · exact (hsu (h.trans h'.symm)).elim
      · rw [← h, ← h', hsu']
      · rw [← h', ← h, ← lie_skew (x u) (x s), map_neg, hsu', neg_zero]
      · exact (hsu (h.trans h'.symm)).elim
    · exact hres u (fun h => hU (Or.inl h)) (fun h => hU (Or.inr h)) hu
  · exact hres s (fun h => hS (Or.inl h)) (fun h => hS (Or.inr h)) hs

private theorem wedge_mixed {n : ℕ} (t : G →ₗ[ℝ] ℝ) (p : G →ₗ[ℝ] R)
    (b : R →ₗ[ℝ] G) (hb : ∀ r, p (b r) = r) (ht : ∀ r, t (b r) = 0)
    (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (k : G) (x : Fin n → R) :
    wedgeCovector t (v.compLinearMap p) (vecCons k (b ∘ x)) = t k * v x := by
  rw [wedge_eval, Fin.sum_univ_succ]
  have htail : p ∘ Fin.removeNth (α := fun _ => G) (0 : Fin (n + 1)) (vecCons k (b ∘ x)) = x := by
    funext i
    simpa using hb (x i)
  have hcomp : p ∘ b ∘ x = x := funext fun i => hb (x i)
  simp [ht, hcomp]

private theorem trace_on_k {ι : Type} [Fintype ι] (B : Module.Basis ι ℝ K)
    (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ[ℝ] G) (e : G ≃ₗ[ℝ] K × R)
    (ha : ∀ k, e (a k) = (k, 0)) (k : K) :
    traceCovector B a b e (a k) =
      LinearMap.trace ℝ R (quotientAction a b (LinearMap.snd ℝ K R ∘ₗ e.toLinearMap) k) := by
  let p := LinearMap.snd ℝ K R ∘ₗ e.toLinearMap
  let T : K →ₗ[ℝ] (R →ₗ[ℝ] R) :=
    { toFun := quotientAction a b p
      map_add' := by intro k₁ k₂; ext r; simp [quotientAction, p]
      map_smul' := by intro c k₁; ext r; simp [quotientAction, p] }
  let f := LinearMap.trace ℝ R ∘ₗ T
  change _ = f k
  calc
    _ = ∑ i, f (B.repr k i • B i) := by
      simp [traceCovector, ha, f, T, p, mul_comm]
    _ = f k := by rw [← map_sum, B.sum_repr]

end OMA.P_mo_403508_c3

open Matrix OMA.S_mo_403508_c3 OMA.P_mo_403508_c3

theorem OMA.solution : type_of% @OMA.S_mo_403508_c3.main := by
  classical
  intro G K R _ _ _ _ _ _ _ ι _ a b e ha hb B n hn v
  let p := LinearMap.snd ℝ K R ∘ₗ e.toLinearMap
  let t := traceCovector B a b e
  change koszul (v.compLinearMap p) = -wedgeCovector t (v.compLinearMap p)
  have hpA (k : K) : p (a k) = 0 := by simp [p, ha]
  have hpB (r : R) : p (b r) = r := by simp [p, hb]
  have htB (r : R) : t (b r) = 0 := by simp [t, traceCovector, hb]
  cases n with
  | zero =>
      have : Subsingleton R := Module.finrank_zero_iff.mp hn
      have hq (k : K) : quotientAction a b p k = 0 := Subsingleton.elim _ _
      have ht : t = 0 := by
        change (∑ i, LinearMap.trace ℝ R (quotientAction a b p (B i)) •
          (B.coord i ∘ₗ LinearMap.fst ℝ K R ∘ₗ e.toLinearMap)) = 0
        simp [hq]
      ext x
      simp [koszul, ht, wedge_eval]
  | succ m =>
      let F := koszul (v.compLinearMap p)
      let H := -wedgeCovector t (v.compLinearMap p)
      change F = H
      ext x
      let u : Fin (m + 2) → G := fun i => a (e (x i)).1
      let w : Fin (m + 2) → G := fun i => b (e (x i)).2
      have hsplit : x = u + w := by
        funext i
        apply e.injective
        simp [u, w, ha, hb]
      rw [hsplit, F.map_add_univ, H.map_add_univ]
      apply Finset.sum_congr rfl
      intro s _
      let y := s.piecewise u w
      change F y = H y
      by_cases hempty : s = ∅
      · subst s
        exact (top_zero hn (F.compLinearMap b) (fun i => (e (x i)).2)).trans
          (top_zero hn (H.compLinearMap b) (fun i => (e (x i)).2)).symm
      · rcases (Finset.nonempty_iff_ne_empty.mpr hempty).exists_eq_singleton_or_nontrivial with
          ⟨i, hi⟩ | ⟨i, hi, j, hj, hij⟩
        · let z : Fin (m + 1) → R := fun j => (e (x (i.succAbove j))).2
          have hy : y = Fin.insertNth (α := fun _ => G) i (a (e (x i)).1) (b ∘ z) := by
            symm
            apply Fin.insertNth_eq_iff.mpr
            constructor
            · simp [y, hi, u]
            · funext j
              change b (z j) = y (i.succAbove j)
              have hj : i.succAbove j ∉ s := by simp [hi, Fin.succAbove_ne]
              simp [y, hj, z, w]
          rw [hy, F.map_insertNth, H.map_insertNth]
          congr 1
          change koszul (v.compLinearMap p) (vecCons (a (e (x i)).1) (b ∘ z)) =
            -wedgeCovector t (v.compLinearMap p) (vecCons (a (e (x i)).1) (b ∘ z))
          rw [mixed_koszul p a b hpA hpB hn, wedge_mixed t p b hpB htB, trace_on_k B a b e ha]
        · have hyi : y i = a (e (x i)).1 := by simp [y, (show i ∈ s from hi), u]
          have hyj : y j = a (e (x j)).1 := by simp [y, (show j ∈ s from hj), u]
          have hpi : p (y i) = 0 := hyi ▸ hpA _
          have hpj : p (y j) = 0 := hyj ▸ hpA _
          have hpij : p ⁅y i, y j⁆ = 0 := by rw [hyi, hyj, ← a.map_lie, hpA]
          change koszul (v.compLinearMap p) y = -wedgeCovector t (v.compLinearMap p) y
          rw [koszul_two p v y hij hpi hpj hpij, wedge_two t p v y hij hpi hpj, neg_zero]
