import OMAReductions.R_arxiv_2003_09162_R2_H2_R1

namespace OMA.P_arxiv_2003_09162_R2_H2_R1_H1

open Finset Matrix Filter Topology Set
open scoped BigOperators

noncomputable section

/-! ### Section 1: Positive-definite rank-1 determinant lemma and Gram lower bound -/

private def rankOne {d : ℕ} (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec u u

private def gram {m d : ℕ} (a : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin m, w i • rankOne (a i)

private lemma rankOne_mulVec {d : ℕ} (u x : Fin d → ℝ) :
    rankOne u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext r
  simp only [rankOne, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma dot_rankOne_mulVec {d : ℕ} (u x : Fin d → ℝ) :
    x ⬝ᵥ (rankOne u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
  rw [rankOne_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]

private lemma gram_mulVec {m d : ℕ} (a : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (x : Fin d → ℝ) :
    gram a w *ᵥ x = ∑ i : Fin m, (w i * (a i ⬝ᵥ x)) • a i := by
  unfold gram
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, rankOne_mulVec, smul_smul]

private lemma dot_gram_mulVec {m d : ℕ} (a : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ (gram a w *ᵥ x) = ∑ i : Fin m, w i * (a i ⬝ᵥ x) ^ 2 := by
  rw [gram_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x (a i), sq, mul_assoc]

private lemma rankOne_isHermitian {d : ℕ} (u : Fin d → ℝ) : (rankOne u).IsHermitian := by
  ext r c
  simp [rankOne, Matrix.vecMulVec_apply, mul_comm]

private lemma gram_isHermitian {m d : ℕ} (a : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    (gram a w).IsHermitian := by
  ext r c
  simp only [gram, rankOne, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma posDef_gram {m d : ℕ} {a : Fin m → Fin d → ℝ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i)
    (hfull : ∀ x : Fin d → ℝ, (∀ i, a i ⬝ᵥ x = 0) → x = 0) :
    (gram a w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gram_isHermitian a w) fun x hx => ?_
  simp only [star_trivial, dot_gram_mulVec]
  have hex : ∃ i : Fin m, a i ⬝ᵥ x ≠ 0 := by
    by_contra! h
    exact hx (hfull x h)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma det_add_smul_rankOne {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsUnit M.det) (α : ℝ) (u : Fin d → ℝ) :
    (M + α • rankOne u).det = M.det * (1 + α * (u ⬝ᵥ (M⁻¹ *ᵥ u))) := by
  have h1 : α • rankOne u = Matrix.replicateCol Unit (α • u) * Matrix.replicateRow Unit u := by
    ext r c
    simp [rankOne, Matrix.vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  rw [h1, Matrix.det_add_replicateCol_mul_replicateRow hM (α • u) u]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.smul_apply,
    smul_eq_mul]
  have hdot : ∑ j : Fin d, (∑ k : Fin d, u k * M⁻¹ k j) * (α * u j) =
      α * (u ⬝ᵥ (M⁻¹ *ᵥ u)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdot]

private lemma posDef_add_smul_rankOne {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (hN : N.PosDef) {α : ℝ} (hα : 0 ≤ α) (u : Fin d → ℝ) :
    (N + α • rankOne u).PosDef := by
  have hh : (N + α • rankOne u).IsHermitian := by
    ext r c
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
      rankOne, Matrix.vecMulVec_apply, smul_eq_mul]
    have hNc : N c r = N r c := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hN.isHermitian r) c
    rw [hNc]
    ring
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hh fun x hx => ?_
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dot_rankOne_mulVec, smul_eq_mul]
  have h1 : 0 < x ⬝ᵥ (N *ᵥ x) := by
    simpa [star_trivial] using hN.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ α * (u ⬝ᵥ x) ^ 2 := mul_nonneg hα (sq_nonneg _)
  linarith

private lemma det_le_add_smul_rankOne {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    (hN : N.PosDef) (hNdet : 0 < N.det) {α : ℝ} (hα : 0 ≤ α) (u : Fin d → ℝ) :
    N.det ≤ (N + α • rankOne u).det := by
  have hunit : IsUnit N.det := isUnit_iff_ne_zero.mpr hNdet.ne'
  rw [det_add_smul_rankOne hunit α u]
  have hinv_psd : 0 ≤ u ⬝ᵥ (N⁻¹ *ᵥ u) := by
    by_cases hu : u = 0
    · simp [hu]
    · have hpos : (0 : ℝ) < u ⬝ᵥ (N⁻¹ *ᵥ u) := by
        simpa [star_trivial] using hN.inv.dotProduct_mulVec_pos hu
      exact hpos.le
  have hfac : 1 ≤ 1 + α * (u ⬝ᵥ (N⁻¹ *ᵥ u)) := by nlinarith
  nlinarith

private lemma det_pos_and_le_add_sum_rankOne {m d : ℕ} (a : Fin m → Fin d → ℝ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (S : Finset (Fin m)) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (hPdet : 0 < P.det) :
    (P + ∑ i ∈ S, w i • rankOne (a i)).PosDef ∧
      P.det ≤ (P + ∑ i ∈ S, w i • rankOne (a i)).det := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hP]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc, add_right_comm P]
    have h1 := ih.1
    have h1det : 0 < (P + ∑ j ∈ S, w j • rankOne (a j)).det := lt_of_lt_of_le hPdet ih.2
    refine ⟨posDef_add_smul_rankOne h1 (hw i) (a i),
      ih.2.trans (det_le_add_smul_rankOne h1 h1det (hw i) (a i))⟩

private lemma det_gram_ge_basis {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℤ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) (J : Fin d ↪ Fin m)
    (hJ : (Matrix.of fun k c : Fin d => A (J k) c).det ≠ 0) :
    (∏ k : Fin d, w (J k)) ≤ (gram (fun i j => (A i j : ℝ)) w).det := by
  classical
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  let AJ_Z : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k c => A (J k) c
  let AJ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k c => a (J k) c
  have hAJ_det_cast : AJ.det = (AJ_Z.det : ℝ) := by
    have hmap : AJ = (Int.castRingHom ℝ).mapMatrix AJ_Z := by
      ext k c; rfl
    rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ)]
    rfl
  have hAJ_det_ne : AJ.det ≠ 0 := by
    rw [hAJ_det_cast]
    exact Int.cast_ne_zero.mpr hJ
  have hAJ_det_sq : (1 : ℝ) ≤ AJ.det ^ 2 := by
    rw [hAJ_det_cast]
    have habs : (1 : ℤ) ≤ |AJ_Z.det| := Int.one_le_abs hJ
    have habsR : (1 : ℝ) ≤ |(AJ_Z.det : ℝ)| := by exact_mod_cast habs
    have hsq : (1 : ℝ) ^ 2 ≤ |(AJ_Z.det : ℝ)| ^ 2 := by nlinarith
    simpa [sq_abs] using hsq
  let P : Matrix (Fin d) (Fin d) ℝ := ∑ k : Fin d, w (J k) • rankOne (a (J k))
  have hP_eq : P = AJᵀ * Matrix.diagonal (fun k => w (J k)) * AJ := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [P, rankOne, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Matrix.mul_diagonal, Matrix.transpose_apply, AJ, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hP_det : P.det = AJ.det ^ 2 * ∏ k : Fin d, w (J k) := by
    rw [hP_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    ring
  have hprod_pos : 0 < ∏ k : Fin d, w (J k) := Finset.prod_pos fun k _ => hw (J k)
  have hP_det_ge : ∏ k : Fin d, w (J k) ≤ P.det := by
    rw [hP_det]
    nlinarith
  have hP_posDef : P.PosDef := by
    have hP_herm : P.IsHermitian := by
      ext r c
      simp only [P, rankOne, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_herm fun x hx => ?_
    have hmul : P *ᵥ x = ∑ k : Fin d, (w (J k) * (a (J k) ⬝ᵥ x)) • a (J k) := by
      simp only [P, Matrix.sum_mulVec, Matrix.smul_mulVec, rankOne_mulVec, smul_smul]
    have hdot : x ⬝ᵥ (P *ᵥ x) = ∑ k : Fin d, w (J k) * (a (J k) ⬝ᵥ x) ^ 2 := by
      rw [hmul, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm x (a (J k)), sq, mul_assoc]
    simp only [star_trivial, hdot]
    have hne : AJ *ᵥ x ≠ 0 := by
      intro h0
      have hu : IsUnit AJ := (Matrix.isUnit_iff_isUnit_det AJ).mpr (isUnit_iff_ne_zero.mpr hAJ_det_ne)
      obtain ⟨U, hU⟩ := hu
      have h1 : (↑U⁻¹ : Matrix (Fin d) (Fin d) ℝ) * AJ = 1 := by
        rw [← hU]; exact_mod_cast U.inv_mul
      have h2 := congrArg (Matrix.mulVec (↑U⁻¹ : Matrix (Fin d) (Fin d) ℝ)) h0
      rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact hx h2
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin d, (AJ *ᵥ x) k ≠ 0 := Function.ne_iff.mp hne
    have hk₀' : a (J k₀) ⬝ᵥ x ≠ 0 := by simpa [AJ, Matrix.mulVec, dotProduct] using hk₀
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hw (J k)).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hw (J k₀)) (sq_pos_of_ne_zero hk₀')⟩
  have hgram_split : gram a w = P + ∑ i ∈ Finset.univ \ Finset.univ.image J, w i • rankOne (a i) := by
    unfold gram
    have hsub : Finset.univ.image J ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub, add_comm]
    congr 1
    rw [Finset.sum_image (fun x _ y _ hxy => J.injective hxy)]
  rw [hgram_split]
  exact hP_det_ge.trans (det_pos_and_le_add_sum_rankOne a w (fun i => (hw i).le) _ hP_posDef
    (lt_of_lt_of_le hprod_pos hP_det_ge)).2

/-! ### Section 2: Greedy basis + Abel summation + Log-Det leverage weights -/

private lemma abel_sum_identity (m : ℕ) (t : ℕ → ℝ) (r : ℕ → ℝ) (hr0 : r 0 = 0) (htm : t m = 0) :
    ∑ j ∈ Finset.range m, t j * (r (j + 1) - r j) =
      ∑ j ∈ Finset.range m, (t j - t (j + 1)) * r (j + 1) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, htm, sub_zero]
    let t' : ℕ → ℝ := fun j => if j = m then 0 else t j
    have ht'_m : t' m = 0 := by simp [t']
    have hlhs : ∑ j ∈ Finset.range m, t j * (r (j + 1) - r j) =
        ∑ j ∈ Finset.range m, t' j * (r (j + 1) - r j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ m := ne_of_lt (Finset.mem_range.mp hj)
      simp [t', hne]
    rw [hlhs, ih t' ht'_m]
    cases m with
    | zero =>
      simp [hr0]
    | succ m' =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hrest : ∑ j ∈ Finset.range m', (t' j - t' (j + 1)) * r (j + 1) =
          ∑ j ∈ Finset.range m', (t j - t (j + 1)) * r (j + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h1 : j ≠ m' + 1 := by have := Finset.mem_range.mp hj; omega
        have h2 : j ≠ m' := by have := Finset.mem_range.mp hj; omega
        simp [t', h1, h2]
      rw [hrest]
      have hne : m' ≠ m' + 1 := by omega
      simp only [t', hne, ↓reduceIte]
      ring

private lemma exists_basis_sum_ge_coord {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℤ} (c : Fin m → ℝ)
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      (∑ i ∈ F, c i) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ))
    (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ J : Fin d ↪ Fin m, (Matrix.of fun k col : Fin d => A (J k) col).det ≠ 0 ∧
      (∑ i : Fin m, c i * t i) ≤ ∑ k : Fin d, t (J k) := by
  classical
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  -- Sort indices by decreasing t using Tuple.sort on OrderDual
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun i => OrderDual.toDual (t i))
  have hanti : Antitone (fun p : Fin m => t (σ p)) := by
    intro p q hpq
    exact Tuple.monotone_sort (fun i => OrderDual.toDual (t i)) hpq
  -- Prefix sets of size j
  let pref : ℕ → Finset (Fin m) := fun j =>
    (Finset.univ.filter (fun p : Fin m => p.1 < j)).image σ
  let sp : ℕ → Submodule ℝ (Fin d → ℝ) := fun j =>
    Submodule.span ℝ (a '' (pref j : Set (Fin m)))
  let acc : ℕ → Finset (Fin m) := fun j =>
    Finset.univ.filter (fun p : Fin m => p.1 < j ∧ a (σ p) ∉ sp p.1)
  have hpref_succ : ∀ (j : ℕ) (hj : j < m), pref (j + 1) = insert (σ ⟨j, hj⟩) (pref j) := by
    intro j hj
    ext i
    simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
      · exact Or.inr ⟨p, hlt, rfl⟩
      · left; congr; exact Fin.ext heq
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
      · exact ⟨p, Nat.lt_succ_of_lt hp, rfl⟩
  have hsp_succ : ∀ (j : ℕ) (hj : j < m), sp (j + 1) = sp j ⊔ Submodule.span ℝ {a (σ ⟨j, hj⟩)} := by
    intro j hj
    simp only [sp, hpref_succ j hj, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
    rw [sup_comm]
  have hacc_props : ∀ j ≤ m,
      LinearIndependent ℝ (fun p : acc j => a (σ p.1)) ∧
        Submodule.span ℝ (Set.range (fun p : acc j => a (σ p.1))) = sp j ∧
        (acc j).card = Module.finrank ℝ (sp j) := by
    intro j hj
    induction j with
    | zero =>
      have h0 : acc 0 = ∅ := by ext p; simp [acc]
      have hp0 : pref 0 = ∅ := by ext i; simp [pref]
      have hsp0 : sp 0 = ⊥ := by simp [sp, hp0]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; exact linearIndependent_empty_type
      · rw [hsp0, h0]
        simp [Set.range_eq_empty]
      · rw [h0, hsp0, Finset.card_empty, finrank_bot]
    | succ j ih =>
      obtain ⟨hli, hspan, hcard⟩ := ih (Nat.le_of_succ_le hj)
      let p₀ : Fin m := ⟨j, hj⟩
      by_cases hmem : a (σ p₀) ∈ sp j
      · have hacc_eq : acc (j + 1) = acc j := by
          ext p
          simp only [acc, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hp, hnot⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
            · exact ⟨hlt, hnot⟩
            · exfalso; apply hnot
              have : p = p₀ := Fin.ext heq
              rw [this]; exact hmem
          · rintro ⟨hp, hnot⟩
            exact ⟨Nat.lt_succ_of_lt hp, hnot⟩
        have hsp_eq : sp (j + 1) = sp j := by
          rw [hsp_succ j hj, sup_eq_left]
          exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
        rw [hacc_eq, hsp_eq]
        exact ⟨hli, hspan, hcard⟩
      · have hacc_eq : acc (j + 1) = insert p₀ (acc j) := by
          ext p
          simp only [acc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hp, hnot⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
            · exact Or.inr ⟨hlt, hnot⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨hp, hnot⟩)
            · exact ⟨Nat.lt_succ_self j, hmem⟩
            · exact ⟨Nat.lt_succ_of_lt hp, hnot⟩
        have hli_new : LinearIndependent ℝ (fun p : acc (j + 1) => a (σ p.1)) := by
          rw [linearIndependent_iff']
          intro s c hsum p hp
          have hp₀_mem_new : p₀ ∈ acc (j + 1) := by rw [hacc_eq]; exact Finset.mem_insert_self _ _
          let p₀' : acc (j + 1) := ⟨p₀, hp₀_mem_new⟩
          by_cases h0 : p₀' ∈ s
          · have hsplit := Finset.add_sum_erase s (fun q => c q • a (σ q.1)) h0
            have hin_sp : (∑ q ∈ s.erase p₀', c q • a (σ q.1)) ∈ sp j := by
              refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ ?_
              rw [← hspan]
              have hq_old : q.1 ∈ acc j := by
                have hq1 : q.1 ∈ insert p₀ (acc j) := hacc_eq ▸ q.2
                rw [Finset.mem_insert] at hq1
                exact hq1.resolve_left (fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h))
              exact Submodule.subset_span ⟨⟨q.1, hq_old⟩, rfl⟩
            have hc0 : c p₀' = 0 := by
              by_contra hne
              have hmem' : a (σ p₀) ∈ sp j := by
                have heq : c p₀' • a (σ p₀) = -(∑ q ∈ s.erase p₀', c q • a (σ q.1)) := by
                  have h1 : c p₀' • a (σ p₀) + ∑ q ∈ s.erase p₀', c q • a (σ q.1) = 0 := by
                    simpa [p₀'] using hsplit.trans hsum
                  exact eq_neg_of_add_eq_zero_left h1
                have h2 : a (σ p₀) = (c p₀')⁻¹ • (c p₀' • a (σ p₀)) := by
                  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
                rw [h2, heq]
                exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hin_sp)
              exact hmem hmem'
            by_cases hpp : p = p₀'
            · rw [hpp, hc0]
            · have hsum' : ∑ q ∈ s.erase p₀', c q • a (σ q.1) = 0 := by
                have h1 := hsplit.trans hsum
                rw [hc0, zero_smul, zero_add] at h1
                exact h1
              let f : acc j → acc (j + 1) := fun q =>
                ⟨q.1, by rw [hacc_eq]; exact Finset.mem_insert_of_mem q.2⟩
              have hf_inj : Function.Injective f :=
                fun _ _ h => Subtype.ext (congrArg (Subtype.val : acc (j + 1) → Fin m) h)
              let t' : Finset (acc j) := Finset.univ.filter (fun q => f q ∈ s.erase p₀')
              have hsum_t' : ∑ q ∈ t', c (f q) • a (σ q.1) = 0 := by
                rw [← hsum']
                refine Finset.sum_nbij f (fun q hq => (Finset.mem_filter.mp hq).2)
                  (fun _ _ _ _ h => hf_inj h) ?_ (fun _ _ => rfl)
                intro q hq
                have hq_old : q.1 ∈ acc j := by
                  have hq1 : q.1 ∈ insert p₀ (acc j) := hacc_eq ▸ q.2
                  rw [Finset.mem_insert] at hq1
                  exact hq1.resolve_left (fun h => (Finset.mem_erase.mp hq).1 (Subtype.ext h))
                exact ⟨⟨q.1, hq_old⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
              have hp_old : p.1 ∈ acc j := by
                have hp1 : p.1 ∈ insert p₀ (acc j) := hacc_eq ▸ p.2
                rw [Finset.mem_insert] at hp1
                exact hp1.resolve_left (fun h => hpp (Subtype.ext h))
              have hpf : ⟨p.1, hp_old⟩ ∈ t' :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hpp, hp⟩⟩
              exact linearIndependent_iff'.mp hli t' (fun q => c (f q)) hsum_t' ⟨p.1, hp_old⟩ hpf
          · let f : acc j → acc (j + 1) := fun q =>
              ⟨q.1, by rw [hacc_eq]; exact Finset.mem_insert_of_mem q.2⟩
            have hf_inj : Function.Injective f :=
              fun _ _ h => Subtype.ext (congrArg (Subtype.val : acc (j + 1) → Fin m) h)
            let t' : Finset (acc j) := Finset.univ.filter (fun q => f q ∈ s)
            have hsum_t' : ∑ q ∈ t', c (f q) • a (σ q.1) = 0 := by
              rw [← hsum]
              refine Finset.sum_nbij f (fun q hq => (Finset.mem_filter.mp hq).2)
                (fun _ _ _ _ h => hf_inj h) ?_ (fun _ _ => rfl)
              intro q hq
              have hq_old : q.1 ∈ acc j := by
                have hq1 : q.1 ∈ insert p₀ (acc j) := hacc_eq ▸ q.2
                rw [Finset.mem_insert] at hq1
                exact hq1.resolve_left (fun h => h0 ((Subtype.ext h : q = p₀') ▸ hq))
              exact ⟨⟨q.1, hq_old⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
            have hp_old : p.1 ∈ acc j := by
              have hp1 : p.1 ∈ insert p₀ (acc j) := hacc_eq ▸ p.2
              rw [Finset.mem_insert] at hp1
              exact hp1.resolve_left (fun h => h0 ((Subtype.ext h : p = p₀') ▸ hp))
            have hpf : ⟨p.1, hp_old⟩ ∈ t' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            exact linearIndependent_iff'.mp hli t' (fun q => c (f q)) hsum_t' ⟨p.1, hp_old⟩ hpf
        have hspan_new : Submodule.span ℝ (Set.range (fun p : acc (j + 1) => a (σ p.1))) = sp (j + 1) := by
          rw [hsp_succ j hj, ← hspan]
          have hrange : Set.range (fun p : acc (j + 1) => a (σ p.1)) =
              insert (a (σ p₀)) (Set.range (fun p : acc j => a (σ p.1))) := by
            ext v
            simp only [Set.mem_range, Set.mem_insert_iff, Subtype.exists, hacc_eq, Finset.mem_insert]
            constructor
            · rintro ⟨p, rfl | hp, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨p, hp, rfl⟩
            · rintro (rfl | ⟨p, hp, rfl⟩)
              · exact ⟨p₀, Or.inl rfl, rfl⟩
              · exact ⟨p, Or.inr hp, rfl⟩
          rw [hrange, Submodule.span_insert, sup_comm]
        have hcard_new : (acc (j + 1)).card = Module.finrank ℝ (sp (j + 1)) := by
          have h1 := finrank_span_eq_card hli_new
          rw [hspan_new] at h1
          simpa [Fintype.card_coe] using h1.symm
        exact ⟨hli_new, hspan_new, hcard_new⟩
  -- At j = m, sp m = ⊤ (finrank = d)
  have hpref_m : pref m = Finset.univ := by
    ext i
    simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm i, (σ.symm i).2, by simp⟩
  have hsp_m : sp m = ⊤ := by
    -- Row span of Aℝ has finrank d since Aℝ.mulVecLin is injective
    let Aℝ : Matrix (Fin m) (Fin d) ℝ := Matrix.of a
    have hinj : LinearMap.ker Aℝ.mulVecLin = ⊥ := by
      rw [Matrix.ker_mulVecLin_eq_bot_iff]
      intro x hx
      refine hfull x fun i => ?_
      have hi := congrFun hx i
      simpa [Aℝ, Matrix.mulVec, dotProduct] using hi
    have hrank_Aℝ : Aℝ.rank = d := by
      unfold Matrix.rank
      have h := LinearMap.finrank_range_add_finrank_ker Aℝ.mulVecLin
      rw [hinj, finrank_bot, add_zero, Module.finrank_fin_fun] at h
      exact h
    have hrank_tr : Aℝᵀ.rank = d := by rw [Matrix.rank_transpose, hrank_Aℝ]
    have hrange_tr : LinearMap.range Aℝᵀ.mulVecLin = sp m := by
      rw [Matrix.range_mulVecLin]
      simp only [sp, hpref_m, Finset.coe_univ, Set.image_univ]
      rfl
    have hfin : Module.finrank ℝ (sp m) = d := by
      rw [← hrange_tr]
      exact hrank_tr
    exact Submodule.eq_top_of_finrank_eq (by rw [hfin, Module.finrank_fin_fun])
  obtain ⟨hli_m, _, hcard_m⟩ := hacc_props m le_rfl
  have hcard_d : (acc m).card = d := by
    rw [hcard_m, hsp_m, finrank_top, Module.finrank_fin_fun]
  let eJ : Fin d ≃ acc m := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hcard_d)).symm
  let J : Fin d ↪ Fin m :=
    ⟨fun k => σ (eJ k).1, fun k₁ k₂ h => eJ.injective (Subtype.ext (σ.injective h))⟩
  have hJ_det : (Matrix.of fun k c : Fin d => A (J k) c).det ≠ 0 := by
    intro h0
    let AJ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k c => a (J k) c
    have hAJ0 : AJ.det = 0 := by
      have hmap : AJ = (Int.castRingHom ℝ).mapMatrix (Matrix.of fun k c : Fin d => A (J k) c) := by
        ext k c; rfl
      rw [hmap, ← RingHom.map_det (Int.castRingHom ℝ), h0, map_zero]
    have hli_J : LinearIndependent ℝ (fun k : Fin d => a (J k)) :=
      hli_m.comp eJ eJ.injective
    have hker : LinearMap.ker AJᵀ.mulVecLin = ⊥ := by
      rw [Matrix.ker_mulVecLin_eq_bot_iff]
      intro c hc
      have hsum : ∑ k : Fin d, c k • a (J k) = 0 := by
        ext r
        have hr := congrFun hc r
        simpa [AJ, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hr
      have hzero := Fintype.linearIndependent_iff.mp hli_J c hsum
      funext k; exact hzero k
    have hdet_ne : AJᵀ.det ≠ 0 := by
      intro hd0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      exact hv_ne ((Matrix.ker_mulVecLin_eq_bot_iff.mp hker) v hv0)
    rw [Matrix.det_transpose] at hdet_ne
    exact hdet_ne hAJ0
  -- Abel summation for the weight bound
  let tseq : ℕ → ℝ := fun j => if hj : j < m then t (σ ⟨j, hj⟩) else 0
  let rseq : ℕ → ℝ := fun j => (Module.finrank ℝ (sp j) : ℝ)
  have hr0 : rseq 0 = 0 := by
    have hp0 : pref 0 = ∅ := by ext i; simp [pref]
    simp [rseq, sp, hp0]
  have htm : tseq m = 0 := by simp [tseq]
  have hdiff_r : ∀ j (hj : j < m), rseq (j + 1) - rseq j = if ⟨j, hj⟩ ∈ acc m then 1 else 0 := by
    intro j hj
    have h1 := (hacc_props j (Nat.le_of_lt hj)).2.2
    have h2 := (hacc_props (j + 1) hj).2.2
    simp only [rseq, ← h1, ← h2]
    by_cases hmem : a (σ ⟨j, hj⟩) ∈ sp j
    · have hnotin : (⟨j, hj⟩ : Fin m) ∉ acc m := by simp [acc, hmem]
      have heq : acc (j + 1) = acc j := by
        ext p
        simp only [acc, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp, hnot⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
          · exact ⟨hlt, hnot⟩
          · exfalso; apply hnot; have : p = ⟨j, hj⟩ := Fin.ext heq; rwa [this]
        · rintro ⟨hp, hnot⟩; exact ⟨Nat.lt_succ_of_lt hp, hnot⟩
      simp [heq, hnotin]
    · have hin : (⟨j, hj⟩ : Fin m) ∈ acc m := by simp [acc, hmem]
      have heq : acc (j + 1) = insert ⟨j, hj⟩ (acc j) := by
        ext p
        simp only [acc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hp, hnot⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | heq
          · exact Or.inr ⟨hlt, hnot⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hp, hnot⟩)
          · exact ⟨Nat.lt_succ_self j, hmem⟩
          · exact ⟨Nat.lt_succ_of_lt hp, hnot⟩
      have hnotin : (⟨j, hj⟩ : Fin m) ∉ acc j := by simp [acc]
      rw [heq, Finset.card_insert_of_notMem hnotin]
      simp [hin]
  have hsum_J : ∑ k : Fin d, t (J k) = ∑ j ∈ Finset.range m, tseq j * (rseq (j + 1) - rseq j) := by
    have h1 : ∑ k : Fin d, t (J k) = ∑ p ∈ acc m, t (σ p) := by
      have hbij : ∑ k : Fin d, t (σ (eJ k).1) = ∑ p : acc m, t (σ p.1) :=
        Fintype.sum_equiv eJ _ _ fun _ => rfl
      rw [show (∑ k : Fin d, t (J k)) = ∑ k : Fin d, t (σ (eJ k).1) from rfl, hbij]
      exact Finset.sum_coe_sort (acc m) (fun p => t (σ p))
    rw [h1]
    have h2 : ∑ p ∈ acc m, t (σ p) = ∑ p : Fin m, t (σ p) * (if p ∈ acc m then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [h2, ← Fin.sum_univ_eq_sum_range (fun j => tseq j * (rseq (j + 1) - rseq j)) m]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [tseq, p.2, ↓reduceDIte, hdiff_r p.1 p.2]
  let cseq : ℕ → ℝ := fun j => ∑ i ∈ pref j, c i
  have hc0 : cseq 0 = 0 := by
    have hp0 : pref 0 = ∅ := by ext i; simp [pref]
    simp [cseq, hp0]
  have hdiff_c : ∀ j (hj : j < m), cseq (j + 1) - cseq j = c (σ ⟨j, hj⟩) := by
    intro j hj
    have hnotin : σ ⟨j, hj⟩ ∉ pref j := by
      simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and]
      intro p hp heq
      have hpeq : p = ⟨j, hj⟩ := σ.injective heq
      rw [hpeq] at hp
      exact lt_irrefl j hp
    simp only [cseq, hpref_succ j hj, Finset.sum_insert hnotin]
    ring
  have hsum_all : ∑ i : Fin m, c i * t i =
      ∑ j ∈ Finset.range m, (tseq j - tseq (j + 1)) * cseq (j + 1) := by
    have h1 : ∑ i : Fin m, c i * t i = ∑ p : Fin m, c (σ p) * t (σ p) :=
      (Equiv.sum_comp σ (fun i => c i * t i)).symm
    rw [h1, ← abel_sum_identity m tseq cseq hc0 htm]
    rw [← Fin.sum_univ_eq_sum_range (fun j => tseq j * (cseq (j + 1) - cseq j)) m]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [tseq, p.2, ↓reduceDIte, hdiff_c p.1 p.2]
    ring
  refine ⟨J, hJ_det, ?_⟩
  rw [hsum_J, abel_sum_identity m tseq rseq hr0 htm, hsum_all]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have htdiff : 0 ≤ tseq j - tseq (j + 1) := by
    by_cases h1 : j + 1 < m
    · simp only [tseq, hjm, h1, ↓reduceDIte, sub_nonneg]
      exact hanti (show (⟨j, hjm⟩ : Fin m) ≤ ⟨j + 1, h1⟩ from Nat.le_succ j)
    · simp only [tseq, hjm, h1, ↓reduceDIte, sub_zero]
      exact ht _
  have hrj : cseq (j + 1) ≤ rseq (j + 1) := hrank (pref (j + 1))
  exact mul_le_mul_of_nonneg_left hrj htdiff


private lemma exists_weights_leverage_ge_coord {m d : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin d) ℤ}
    (c : Fin m → ℝ) (hc_pos : ∀ i, 0 < c i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      (∑ i ∈ F, c i) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ)) :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
      ∀ i : Fin m, (1 - ε) * c i ≤ w i * ((fun j => (A i j : ℝ)) ⬝ᵥ
        ((gram (fun i j => (A i j : ℝ)) w)⁻¹ *ᵥ (fun j => (A i j : ℝ)))) := by
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set cmin : ℝ := Finset.univ.inf' hne_m c
  have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff hne_m).mpr fun i _ => hc_pos i
  have hcmin_le : ∀ i : Fin m, cmin ≤ c i := fun i => Finset.inf'_le c (Finset.mem_univ i)
  have hdet_pos : ∀ t : Fin m → ℝ, 0 < (gram a (fun i => Real.exp (t i))).det := by
    intro t
    obtain ⟨J, hJ, _⟩ := exists_basis_sum_ge_coord c hfull hrank (fun _ => 0) (fun _ => le_rfl)
    have hle := det_gram_ge_basis (fun i => Real.exp_pos (t i)) J hJ
    exact lt_of_lt_of_le (Finset.prod_pos fun k _ => Real.exp_pos _) hle
  let F : (Fin m → ℝ) → ℝ := fun t =>
    Real.log (gram a (fun i => Real.exp (t i))).det - (1 - ε) * ∑ i : Fin m, c i * t i
  have hcoerc : ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) → (ε * cmin) * (∑ i : Fin m, t i) ≤ F t := by
    intro t ht
    obtain ⟨J, hJ, hsum⟩ := exists_basis_sum_ge_coord c hfull hrank t ht
    have hle := det_gram_ge_basis (fun i => Real.exp_pos (t i)) J hJ
    have hprod : ∏ k : Fin d, Real.exp (t (J k)) = Real.exp (∑ k : Fin d, t (J k)) := by
      rw [Real.exp_sum]
    rw [hprod] at hle
    have hlog : ∑ k : Fin d, t (J k) ≤ Real.log (gram a (fun i => Real.exp (t i))).det := by
      rw [← Real.log_exp (∑ k : Fin d, t (J k))]
      exact Real.log_le_log (Real.exp_pos _) hle
    have hct : cmin * ∑ i : Fin m, t i ≤ ∑ i : Fin m, c i * t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcmin_le i) (ht i)
    simp only [F]
    have hstep1 : ε * ∑ i : Fin m, c i * t i ≤
        Real.log (gram a (fun i => Real.exp (t i))).det - (1 - ε) * ∑ i : Fin m, c i * t i := by
      linarith
    have hstep2 : (ε * cmin) * ∑ i : Fin m, t i ≤ ε * ∑ i : Fin m, c i * t i := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hct hε0.le
    linarith
  have hF_cont : Continuous F := by
    have hentry : ∀ r col : Fin d, Continuous (fun t : Fin m → ℝ => gram a (fun i => Real.exp (t i)) r col) := by
      intro r col
      simp only [gram, rankOne, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul]
      exact continuous_finsetSum _ fun i _ =>
        (Real.continuous_exp.comp (continuous_apply i)).mul continuous_const
    have hdet_cont : Continuous (fun t : Fin m → ℝ => (gram a (fun i => Real.exp (t i))).det) := by
      simp_rw [Matrix.det_apply]
      refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
      exact continuous_finsetProd _ fun r _ => hentry (σ r) r
    have hlog_cont : Continuous (fun t : Fin m → ℝ => Real.log (gram a (fun i => Real.exp (t i))).det) :=
      Continuous.log hdet_cont fun t => (hdet_pos t).ne'
    exact hlog_cont.sub (continuous_const.mul
      (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))
  have hα_pos : 0 < ε * cmin := mul_pos hε0 hcmin_pos
  set R := max 0 (F 0 / (ε * cmin)) + 1
  have hR_pos : 0 < R := by positivity
  let Box : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) R)
  have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hBox_ne : Box.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, hR_pos.le⟩⟩
  obtain ⟨tstar, htstar_mem, htstar_min⟩ := hBox_comp.exists_isMinOn hBox_ne hF_cont.continuousOn
  have htstar_nonneg : ∀ i, 0 ≤ tstar i := fun i => (htstar_mem i (Set.mem_univ i)).1
  have hglobal : ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) → F tstar ≤ F t := by
    intro t ht
    by_cases hbox : t ∈ Box
    · exact htstar_min hbox
    · have hex : ∃ i, R < t i := by
        by_contra! hle
        exact hbox fun i _ => ⟨ht i, hle i⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hsum_gt : R < ∑ i : Fin m, t i :=
        lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ => ht i) (Finset.mem_univ i₀))
      have h0_mem : (0 : Fin m → ℝ) ∈ Box := fun _ _ => ⟨le_rfl, hR_pos.le⟩
      have h1 : F tstar ≤ F 0 := htstar_min h0_mem
      have h2 : F 0 < (ε * cmin) * R := by
        have hR_ge : F 0 / (ε * cmin) < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
        exact (div_lt_iff₀' hα_pos).mp hR_ge
      have h3 : (ε * cmin) * R < (ε * cmin) * ∑ i : Fin m, t i :=
        mul_lt_mul_of_pos_left hsum_gt hα_pos
      linarith [hcoerc t ht]
  let w : Fin m → ℝ := fun i => Real.exp (tstar i)
  have hw_pos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  let M : Matrix (Fin d) (Fin d) ℝ := gram a w
  have hM_det_pos : 0 < M.det := hdet_pos tstar
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_pos.ne'
  refine ⟨w, hw_pos, fun i => ?_⟩
  set ℓ := w i * (a i ⬝ᵥ (M⁻¹ *ᵥ a i))
  set ρ := (1 - ε) * c i
  have hℓ_nonneg : 0 ≤ ℓ := by
    have hM_pd : M.PosDef := posDef_gram hw_pos hfull
    by_cases ha : a i = 0
    · simp [ℓ, ha]
    · have hpos : (0 : ℝ) < a i ⬝ᵥ (M⁻¹ *ᵥ a i) := by
        simpa [star_trivial] using hM_pd.inv.dotProduct_mulVec_pos ha
      exact mul_nonneg (hw_pos i).le hpos.le
  have hineq : ∀ s : ℝ, 0 < s → s ≤ 1 → ρ ≤ (1 + s) * ℓ := by
    intro s hs0 hs1
    let ts : Fin m → ℝ := Function.update tstar i (tstar i + s)
    have hts_nn : ∀ j, 0 ≤ ts j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp only [ts, Function.update_self]; linarith [htstar_nonneg j]
      · simp only [ts, Function.update_of_ne hj]; exact htstar_nonneg j
    have hgram_s : gram a (fun j => Real.exp (ts j)) = M + ((Real.exp s - 1) * w i) • rankOne (a i) := by
      change (∑ j : Fin m, Real.exp (ts j) • rankOne (a j)) =
        (∑ j : Fin m, w j • rankOne (a j)) + ((Real.exp s - 1) * w i) • rankOne (a i)
      have h1 : ∀ j : Fin m, Real.exp (ts j) • rankOne (a j) =
          w j • rankOne (a j) + (if j = i then ((Real.exp s - 1) * w i) • rankOne (a i) else 0) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [ts, Function.update_self, ↓reduceIte, w, Real.exp_add]
          rw [← add_smul]; congr 1; ring
        · simp [ts, hj, w]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdet_s : (gram a (fun j => Real.exp (ts j))).det = M.det * (1 + (Real.exp s - 1) * ℓ) := by
      rw [hgram_s, det_add_smul_rankOne hM_unit]
      simp only [ℓ]
      ring
    have hexp_ge : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs0.le)
    have hfac_pos : 0 < 1 + (Real.exp s - 1) * ℓ := by nlinarith
    have hsum_s : ∑ j : Fin m, c j * ts j = (∑ j : Fin m, c j * tstar j) + c i * s := by
      have h1 : ∀ j : Fin m, c j * ts j = c j * tstar j + (if j = i then c i * s else 0) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [ts, mul_add]
        · simp [ts, hj]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hF_diff : 0 ≤ Real.log (1 + (Real.exp s - 1) * ℓ) - ρ * s := by
      have hmin := hglobal ts hts_nn
      simp only [F, hdet_s, Real.log_mul hM_det_pos.ne' hfac_pos.ne', hsum_s] at hmin
      simp only [ρ]
      linarith
    have hlog_ub : Real.log (1 + (Real.exp s - 1) * ℓ) ≤ (Real.exp s - 1) * ℓ := by
      linarith [Real.log_le_sub_one_of_pos hfac_pos]
    have hexp_ub : Real.exp s - 1 ≤ s * (1 + s) := by
      have hb := Real.exp_bound (x := s) (by rw [abs_of_pos hs0]; exact hs1) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.succ_eq_add_one, Nat.factorial_two, Nat.cast_ofNat, abs_of_pos hs0] at hb
      have hle := (abs_le.mp hb).2
      nlinarith
    have h1 : ρ * s ≤ (Real.exp s - 1) * ℓ := by linarith
    have h2 : (Real.exp s - 1) * ℓ ≤ s * (1 + s) * ℓ :=
      mul_le_mul_of_nonneg_right hexp_ub hℓ_nonneg
    have h3 : ρ * s ≤ ((1 + s) * ℓ) * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  by_contra! hlt
  set s := min 1 ((ρ - ℓ) / (2 * (ℓ + 1)))
  have hs0 : 0 < s := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hbad := hineq s hs0 hs1
  have hs2 : s ≤ (ρ - ℓ) / (2 * (ℓ + 1)) := min_le_right _ _
  have hmul : s * (2 * (ℓ + 1)) ≤ ρ - ℓ := (le_div_iff₀ (by positivity)).mp hs2
  nlinarith
/-! ### Section 3: Least-squares exchange and shifted approximation -/

private def distZ (r : ℝ) : ℝ := |r - (round r : ℝ)|

private lemma distZ_le (r : ℝ) (z : ℤ) : distZ r ≤ |r - (z : ℝ)| := by
  unfold distZ
  have hhalf := abs_sub_round r
  by_cases h : z = round r
  · rw [h]
  · have hge1 : (1 : ℝ) ≤ |((round r : ℤ) - z : ℝ)| := by
      have : (1 : ℤ) ≤ |round r - z| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm h))
      exact_mod_cast this
    have htri : |((round r : ℤ) - z : ℝ)| ≤ |r - (round r : ℝ)| + |r - (z : ℝ)| := by
      have heq : ((round r : ℤ) - z : ℝ) = (r - (z : ℝ)) - (r - (round r : ℝ)) := by ring
      rw [heq]
      have := abs_sub (r - (z : ℝ)) (r - (round r : ℝ))
      linarith
    linarith

private lemma distZ_add_int (r : ℝ) (k : ℤ) : distZ (r + k) = distZ r := by
  refine le_antisymm ?_ ?_
  · have h := distZ_le (r + k) (round r + k)
    simp [distZ, Int.cast_add, add_sub_add_right_eq_sub] at h ⊢
  · have h := distZ_le r (round (r + k) - k)
    have heq : r - ((round (r + k) - k : ℤ) : ℝ) = (r + k) - (round (r + k) : ℝ) := by
      push_cast; ring
    rw [heq] at h
    exact h

private lemma continuous_distZ : Continuous distZ := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : distZ y - distZ x ≤ |y - x| := by
    have hle := distZ_le y (round x)
    have htri : |y - (round x : ℝ)| ≤ |y - x| + |x - (round x : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - (round x : ℝ))
    linarith [show distZ x = |x - (round x : ℝ)| from rfl]
  have h2 : distZ x - distZ y ≤ |y - x| := by
    have hle := distZ_le x (round y)
    have htri : |x - (round y : ℝ)| ≤ |y - x| + |y - (round y : ℝ)| := by
      have h := abs_add_le (x - y) (y - (round y : ℝ))
      rw [sub_add_sub_cancel, abs_sub_comm x y] at h
      exact h
    linarith [show distZ y = |y - (round y : ℝ)| from rfl]
  exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨h1, h2⟩) hy

private lemma quad_nonneg_linear_zero {b c : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * c) :
    b = 0 := by
  by_contra hne
  have hden : 0 < |c| + 1 := by positivity
  set t := -b / (|c| + 1)
  have ht := h t
  have hc_le : t ^ 2 * c ≤ t ^ 2 * (|c| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) (sq_nonneg t)
  have hcalc : 2 * t * b + t ^ 2 * (|c| + 1) = -(b ^ 2 / (|c| + 1)) := by
    simp only [t]; field_simp [hden.ne']; ring
  have hb2 : 0 < b ^ 2 / (|c| + 1) := div_pos (sq_pos_of_ne_zero hne) hden
  linarith

private lemma shifted_approx_strict_coord {m d : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin d) ℤ}
    (c : Fin m → ℝ) (hc_pos : ∀ i, 0 < c i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      (∑ i ∈ F, c i) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ))
    (b : Fin m → ℝ) :
    ∃ (x : Fin d → ℝ) (z : Fin m → ℤ), ∀ i : Fin m,
      |(fun j => (A i j : ℝ)) ⬝ᵥ x - b i - (z i : ℝ)| ≤ (1 - (1 - ε) * c i) / 2 := by
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  obtain ⟨w, hw_pos, hlev⟩ := exists_weights_leverage_ge_coord hm c hc_pos hε0 hε1 hfull hrank
  let M : Matrix (Fin d) (Fin d) ℝ := gram a w
  have hM_pd : M.PosDef := posDef_gram hw_pos hfull
  have hM_unit : IsUnit M := hM_pd.isUnit
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
  let Ψ : (Fin d → ℝ) → ℝ := fun x => ∑ i : Fin m, w i * (distZ (a i ⬝ᵥ x - b i)) ^ 2
  have hΨ_cont : Continuous Ψ :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_distZ.comp
        ((continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).sub
          continuous_const)).pow 2)
  have hΨ_per : ∀ (x : Fin d → ℝ) (k : Fin d → ℤ), Ψ (fun j => x j - (k j : ℝ)) = Ψ x := by
    intro x k
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    have hdot : a i ⬝ᵥ (fun j => x j - (k j : ℝ)) - b i =
        (a i ⬝ᵥ x - b i) + (-(∑ j : Fin d, A i j * k j) : ℤ) := by
      simp only [dotProduct, a, Int.cast_neg, Int.cast_sum, Int.cast_mul, mul_sub,
        Finset.sum_sub_distrib]
      ring
    rw [hdot, distZ_add_int]
  let Cube : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  have hCube_comp : IsCompact Cube := isCompact_univ_pi fun _ => isCompact_Icc
  have hCube_ne : Cube.Nonempty := ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x₀, _, hx₀_min⟩ := hCube_comp.exists_isMinOn hCube_ne hΨ_cont.continuousOn
  have hΨ_global : ∀ x : Fin d → ℝ, Ψ x₀ ≤ Ψ x := by
    intro x
    let k : Fin d → ℤ := fun j => ⌊x j⌋
    let x' : Fin d → ℝ := fun j => x j - (k j : ℝ)
    have hx'_mem : x' ∈ Cube := fun j _ => ⟨Int.fract_nonneg (x j), (Int.fract_lt_one (x j)).le⟩
    rw [← hΨ_per x k]
    exact hx₀_min hx'_mem
  let z₀ : Fin m → ℤ := fun i => round (a i ⬝ᵥ x₀ - b i)
  let Φ : (Fin d → ℝ) → (Fin m → ℤ) → ℝ := fun x z =>
    ∑ i : Fin m, w i * (a i ⬝ᵥ x - b i - (z i : ℝ)) ^ 2
  have hΦ_min : ∀ (x : Fin d → ℝ) (z : Fin m → ℤ), Φ x₀ z₀ ≤ Φ x z := by
    intro x z
    have h1 : Φ x₀ z₀ = Ψ x₀ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [distZ, z₀, sq_abs]
    have h2 : Ψ x ≤ Φ x z :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (by
          have hd := distZ_le (a i ⬝ᵥ x - b i) (z i)
          have hnn : 0 ≤ distZ (a i ⬝ᵥ x - b i) := abs_nonneg _
          nlinarith [sq_abs (a i ⬝ᵥ x - b i - (z i : ℝ))])
        (hw_pos i).le
    linarith [hΨ_global x]
  let r : Fin m → ℝ := fun i => a i ⬝ᵥ x₀ - b i - (z₀ i : ℝ)
  have hnormal : ∀ v : Fin d → ℝ, ∑ i : Fin m, w i * r i * (a i ⬝ᵥ v) = 0 := by
    intro v
    apply quad_nonneg_linear_zero (c := ∑ i : Fin m, w i * (a i ⬝ᵥ v) ^ 2)
    intro t
    have hle := hΦ_min (x₀ + t • v) z₀
    have hexp : Φ (x₀ + t • v) z₀ - Φ x₀ z₀ =
        2 * t * (∑ i : Fin m, w i * r i * (a i ⬝ᵥ v)) +
          t ^ 2 * (∑ i : Fin m, w i * (a i ⬝ᵥ v) ^ 2) := by
      simp only [Φ, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : a i ⬝ᵥ (x₀ + t • v) - b i - (z₀ i : ℝ) = r i + t * (a i ⬝ᵥ v) := by
        simp only [r, dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      rw [hd]
      ring
    linarith
  refine ⟨x₀, z₀, fun i => ?_⟩
  let h : Fin d → ℝ := w i • (M⁻¹ *ᵥ a i)
  set ℓ := w i * (a i ⬝ᵥ (M⁻¹ *ᵥ a i))
  have hℓ_ge : (1 - ε) * c i ≤ ℓ := hlev i
  have hah : a i ⬝ᵥ h = ℓ := by
    simp only [h, ℓ, dotProduct_smul, smul_eq_mul]
  have hM_h : M *ᵥ h = w i • a i := by
    simp only [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
  have hquad_h : ∑ j : Fin m, w j * (a j ⬝ᵥ h) ^ 2 = w i * ℓ := by
    rw [← dot_gram_mulVec, show gram a w = M from rfl, hM_h, dotProduct_smul, smul_eq_mul,
      dotProduct_comm h (a i), hah]
  have hstep : ∀ ε : ℤ, (ε : ℝ) ^ 2 = 1 → 2 * (ε : ℝ) * r i ≤ 1 - ℓ := by
    intro ε hε2
    let x₁ : Fin d → ℝ := x₀ + (ε : ℝ) • h
    let z₁ : Fin m → ℤ := Function.update z₀ i (z₀ i + ε)
    have hdiff : Φ x₁ z₁ - Φ x₀ z₀ = w i * (1 - ℓ - 2 * (ε : ℝ) * r i) := by
      have hterm : ∀ j : Fin m,
          w j * (a j ⬝ᵥ x₁ - b j - (z₁ j : ℝ)) ^ 2 - w j * (r j) ^ 2 =
            2 * (ε : ℝ) * (w j * r j * (a j ⬝ᵥ h)) + (ε : ℝ) ^ 2 * (w j * (a j ⬝ᵥ h) ^ 2) +
              (if j = i then w i * ((ε : ℝ) ^ 2 - 2 * (ε : ℝ) * r i - 2 * (ε : ℝ) ^ 2 * (a i ⬝ᵥ h)) else 0) := by
        intro j
        have hd : a j ⬝ᵥ x₁ = a j ⬝ᵥ x₀ + (ε : ℝ) * (a j ⬝ᵥ h) := by
          simp only [x₁, dotProduct_add, dotProduct_smul, smul_eq_mul]
        by_cases hj : j = i
        · subst hj
          simp only [z₁, Function.update_self, Int.cast_add, ↓reduceIte, hd]
          have hsub : a j ⬝ᵥ x₀ + (ε : ℝ) * (a j ⬝ᵥ h) - b j - ((z₀ j : ℝ) + (ε : ℝ)) =
              r j + (ε : ℝ) * (a j ⬝ᵥ h) - (ε : ℝ) := by simp only [r]; ring
          rw [hsub]
          ring
        · rw [if_neg hj, add_zero, hd]
          have hz : z₁ j = z₀ j := Function.update_of_ne hj _ z₀
          rw [hz]
          have hsub : a j ⬝ᵥ x₀ + (ε : ℝ) * (a j ⬝ᵥ h) - b j - (z₀ j : ℝ) =
              r j + (ε : ℝ) * (a j ⬝ᵥ h) := by simp only [r]; ring
          rw [hsub]
          ring
      change ∑ j : Fin m, w j * (a j ⬝ᵥ x₁ - b j - (z₁ j : ℝ)) ^ 2 - ∑ j : Fin m, w j * (r j) ^ 2 = _
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum, hnormal h, hquad_h, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, hah, hε2]
      ring
    have hge0 : 0 ≤ Φ x₁ z₁ - Φ x₀ z₀ := sub_nonneg.mpr (hΦ_min x₁ z₁)
    rw [hdiff] at hge0
    have hnn : 0 ≤ 1 - ℓ - 2 * (ε : ℝ) * r i := nonneg_of_mul_nonneg_right hge0 (hw_pos i)
    linarith
  have hp := hstep 1 (by norm_num)
  have hm := hstep (-1) (by norm_num)
  push_cast at hp hm
  rw [abs_le]
  constructor <;> linarith


private lemma shifted_approx_coord {m d : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin d) ℤ}
    (c : Fin m → ℝ) (hc_pos : ∀ i, 0 < c i) (hc_le : ∀ i, c i ≤ 1)
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      (∑ i ∈ F, c i) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ))
    (b : Fin m → ℝ) :
    ∃ (x : Fin d → ℝ) (z : Fin m → ℤ), ∀ i : Fin m,
      |(fun j => (A i j : ℝ)) ⬝ᵥ x - b i - (z i : ℝ)| ≤ (1 - c i) / 2 := by
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let H : (Fin d → ℝ) → ℝ := fun x =>
    Finset.univ.sup' hne_m fun i => distZ (a i ⬝ᵥ x - b i) - (1 - c i) / 2
  have hH_cont : Continuous H := by
    refine Continuous.finset_sup'_apply hne_m fun i _ => (continuous_distZ.comp ?_).sub continuous_const
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).sub
      continuous_const
  have hH_per : ∀ (x : Fin d → ℝ) (k : Fin d → ℤ), H (fun j => x j - (k j : ℝ)) = H x := by
    intro x k
    refine Finset.sup'_congr hne_m rfl fun i _ => ?_
    have hdot : a i ⬝ᵥ (fun j => x j - (k j : ℝ)) - b i =
        (a i ⬝ᵥ x - b i) + (-(∑ j : Fin d, A i j * k j) : ℤ) := by
      simp only [dotProduct, a, Int.cast_neg, Int.cast_sum, Int.cast_mul, mul_sub,
        Finset.sum_sub_distrib]
      ring
    rw [hdot, distZ_add_int]
  let Cube : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  obtain ⟨xstar, _, hxstar_min⟩ :=
    (isCompact_univ_pi fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩ hH_cont.continuousOn
  have hH_le_all : ∀ ε : ℝ, 0 < ε → ε < 1 → H xstar ≤ ε / 2 := by
    intro ε hε0 hε1
    obtain ⟨x, z, hxz⟩ := shifted_approx_strict_coord hm c hc_pos hε0 hε1 hfull hrank b
    let k : Fin d → ℤ := fun j => ⌊x j⌋
    let x' : Fin d → ℝ := fun j => x j - (k j : ℝ)
    have hx'_mem : x' ∈ Cube := fun j _ => ⟨Int.fract_nonneg (x j), (Int.fract_lt_one (x j)).le⟩
    have h1 : H xstar ≤ H x := by
      rw [← hH_per x k]
      exact hxstar_min hx'_mem
    have h2 : H x ≤ ε / 2 := by
      refine Finset.sup'_le hne_m _ fun i _ => ?_
      have hd := (distZ_le (a i ⬝ᵥ x - b i) (z i)).trans (hxz i)
      have hci : c i ≤ 1 := hc_le i
      nlinarith
    exact h1.trans h2
  have hH_le0 : H xstar ≤ 0 := by
    by_contra! hgt
    set ε := min (1 / 2 : ℝ) (H xstar)
    have hε0 : 0 < ε := lt_min (by norm_num) hgt
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hle := hH_le_all ε hε0 hε1
    have hε_le : ε ≤ H xstar := min_le_right _ _
    linarith
  refine ⟨xstar, fun i => round (a i ⬝ᵥ xstar - b i), fun i => ?_⟩
  have hi := (Finset.le_sup' (fun i => distZ (a i ⬝ᵥ xstar - b i) - (1 - c i) / 2)
    (Finset.mem_univ i)).trans hH_le0
  linarith [show distZ (a i ⬝ᵥ xstar - b i) = |a i ⬝ᵥ xstar - b i - (round (a i ⬝ᵥ xstar - b i) : ℝ)| from rfl]
/-! ### Section 4: Graph incidence, spanning tree, fundamental cycles, and H2 -/

private def incMat {n m : ℕ} (tail head : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℤ :=
  fun v e => (if tail e = v then 1 else 0) - (if head e = v then 1 else 0)

private lemma incMat_mulVec_single {n m : ℕ} (tail head : Fin m → Fin n) (e : Fin m) :
    incMat tail head *ᵥ Pi.single e (1 : ℤ) =
      Pi.single (tail e) (1 : ℤ) - Pi.single (head e) (1 : ℤ) := by
  ext v
  simp only [incMat, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
  by_cases h1 : v = tail e <;> by_cases h2 : v = head e <;> simp [h1, h2, eq_comm]

private lemma sum_incMat_mulVec_real {n m : ℕ} (tail head : Fin m → Fin n)
    (f : Fin m → ℝ) (S : Finset (Fin n)) :
    ∑ v ∈ S, ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ f) v =
      ∑ e : Fin m, ((if tail e ∈ S then f e else 0) - (if head e ∈ S then f e else 0)) := by
  simp only [incMat, Matrix.mulVec, Matrix.map_apply, dotProduct, Int.cast_sub, Int.cast_ite,
    Int.cast_one, Int.cast_zero, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
  · by_cases h : tail e ∈ S
    · simp [Finset.sum_ite_eq, h]
    · simp [Finset.sum_ite_eq, h]
  · by_cases h : head e ∈ S
    · simp [Finset.sum_ite_eq, h]
    · simp [Finset.sum_ite_eq, h]

private lemma sum_incMat_mulVec_int {n m : ℕ} (tail head : Fin m → Fin n)
    (f : Fin m → ℤ) (S : Finset (Fin n)) :
    ∑ v ∈ S, (incMat tail head *ᵥ f) v =
      ∑ e : Fin m, ((if tail e ∈ S then f e else 0) - (if head e ∈ S then f e else 0)) := by
  simp only [incMat, Matrix.mulVec, dotProduct, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := S)]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
  · by_cases h : tail e ∈ S <;> simp [Finset.sum_ite_eq, h]
  · by_cases h : head e ∈ S <;> simp [Finset.sum_ite_eq, h]

private lemma exists_spanning_tree {n m : ℕ} (hn : 0 < n)
    (tail head : Fin m → Fin n)
    (hconn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∃ e : Fin m, (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S)) :
    ∃ (T : Finset (Fin m)),
      T.card = n - 1 ∧
      (∀ x y : Fin n, ∃ p : Fin m → ℤ, (∀ e, e ∉ T → p e = 0) ∧
        incMat tail head *ᵥ p = Pi.single x 1 - Pi.single y 1) ∧
      (∀ g : Fin m → ℝ, (∀ e, e ∉ T → g e = 0) →
        (incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ g = 0 → g = 0) := by
  classical
  have hstep : ∀ k < n, ∃ (V : Finset (Fin n)) (T : Finset (Fin m)),
      V.card = k + 1 ∧ T.card = k ∧
      (∀ e ∈ T, tail e ∈ V ∧ head e ∈ V) ∧
      (∀ x ∈ V, ∀ y ∈ V, ∃ p : Fin m → ℤ, (∀ e, e ∉ T → p e = 0) ∧
        incMat tail head *ᵥ p = Pi.single x 1 - Pi.single y 1) ∧
      (∀ g : Fin m → ℝ, (∀ e, e ∉ T → g e = 0) →
        (incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ g = 0 → g = 0) := by
    intro k
    induction k with
    | zero =>
      intro h0
      refine ⟨{⟨0, h0⟩}, ∅, by simp, by simp, by simp, ?_, ?_⟩
      · intro x hx y hy
        rw [Finset.mem_singleton] at hx hy
        subst hx; subst hy
        exact ⟨0, fun _ _ => rfl, by simp⟩
      · intro g hsupp _
        funext e
        exact hsupp e (Finset.notMem_empty e)
    | succ k ih =>
      intro hk
      obtain ⟨V, T, hVcard, hTcard, hTin, hpaths, hpeel⟩ := ih (Nat.lt_of_succ_lt hk)
      have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
      have hVneq : V ≠ Finset.univ := by
        intro heq
        rw [heq, Finset.card_univ, Fintype.card_fin] at hVcard
        omega
      obtain ⟨e0, he0⟩ := hconn V hVne hVneq
      have he0_notT : e0 ∉ T := by
        intro hmem
        have ⟨ht, hh⟩ := hTin e0 hmem
        rcases he0 with ⟨_, hnh⟩ | ⟨_, hnt⟩
        · exact hnh hh
        · exact hnt ht
      -- Let u ∈ V, w ∉ V be the endpoints of e0
      have hcase : ∃ u w : Fin n, u ∈ V ∧ w ∉ V ∧
          ∃ sgn : ℤ, (sgn = 1 ∨ sgn = -1) ∧
            incMat tail head *ᵥ (Pi.single e0 sgn) = Pi.single w 1 - Pi.single u 1 ∧
            ((tail e0 = w ∧ head e0 = u) ∨ (tail e0 = u ∧ head e0 = w)) := by
        rcases he0 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · refine ⟨tail e0, head e0, ht, hh, -1, Or.inr rfl, ?_, Or.inr ⟨rfl, rfl⟩⟩
          have h1 : (Pi.single e0 (-1 : ℤ) : Fin m → ℤ) = -(Pi.single e0 (1 : ℤ)) := by
            ext e; by_cases he : e = e0 <;> simp [he]
          rw [h1, Matrix.mulVec_neg, incMat_mulVec_single]
          abel
        · refine ⟨head e0, tail e0, hh, ht, 1, Or.inl rfl, ?_, Or.inl ⟨rfl, rfl⟩⟩
          exact incMat_mulVec_single tail head e0
      obtain ⟨u, w, huV, hwV, sgn, hsgn, hsgn_eq, hends⟩ := hcase
      refine ⟨insert w V, insert e0 T,
        by rw [Finset.card_insert_of_notMem hwV, hVcard],
        by rw [Finset.card_insert_of_notMem he0_notT, hTcard], ?_, ?_, ?_⟩
      · intro e he
        rw [Finset.mem_insert] at he
        rcases he with rfl | heT
        · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem huV⟩
          · rw [h1, h2]; exact ⟨Finset.mem_insert_of_mem huV, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hTin e heT).1, Finset.mem_insert_of_mem (hTin e heT).2⟩
      · intro x hx y hy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hxV <;> rcases hy with rfl | hyV
        · exact ⟨0, fun _ _ => rfl, by simp⟩
        · obtain ⟨p, hpsupp, hpeq⟩ := hpaths u huV y hyV
          refine ⟨Pi.single e0 sgn + p, ?_, ?_⟩
          · intro e he
            rw [Finset.mem_insert, not_or] at he
            simp [Pi.single_eq_of_ne he.1, hpsupp e he.2]
          · rw [Matrix.mulVec_add, hsgn_eq, hpeq]
            abel
        · obtain ⟨p, hpsupp, hpeq⟩ := hpaths x hxV u huV
          refine ⟨p - Pi.single e0 sgn, ?_, ?_⟩
          · intro e he
            rw [Finset.mem_insert, not_or] at he
            simp [Pi.single_eq_of_ne he.1, hpsupp e he.2]
          · rw [Matrix.mulVec_sub, hpeq, hsgn_eq]
            abel
        · obtain ⟨p, hpsupp, hpeq⟩ := hpaths x hxV y hyV
          exact ⟨p, fun e he => hpsupp e (fun h => he (Finset.mem_insert_of_mem h)), hpeq⟩
      · intro g hgsupp hg0
        have hg_e0 : g e0 = 0 := by
          have hw0 := congrFun hg0 w
          simp only [incMat, Matrix.mulVec, Matrix.map_apply, dotProduct, Pi.zero_apply] at hw0
          have honly : ∀ e : Fin m, e ≠ e0 →
              (((if tail e = w then (1 : ℤ) else 0) - if head e = w then 1 else 0 : ℤ) : ℝ) * g e = 0 := by
            intro e he
            by_cases heT : e ∈ T
            · have ⟨ht, hh⟩ := hTin e heT
              have h1 : tail e ≠ w := fun h => hwV (h ▸ ht)
              have h2 : head e ≠ w := fun h => hwV (h ▸ hh)
              simp [h1, h2]
            · have hnot : e ∉ insert e0 T := by simp [he, heT]
              rw [hgsupp e hnot, mul_zero]
          rw [Finset.sum_eq_single e0 (fun e _ he => honly e he) (fun h => absurd (Finset.mem_univ e0) h)] at hw0
          have hne_uw : u ≠ w := fun h => hwV (h ▸ huV)
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, h2, ↓reduceIte, hne_uw, sub_zero, Int.cast_one, one_mul] at hw0
            exact hw0
          · simp only [h1, h2, hne_uw, ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_one,
              neg_mul, one_mul, neg_eq_zero] at hw0
            exact hw0
        refine hpeel g (fun e heT => ?_) hg0
        by_cases he0' : e = e0
        · rw [he0', hg_e0]
        · exact hgsupp e (by simp [he0', heT])
  obtain ⟨V, T, hVcard, hTcard, _, hpaths, hpeel⟩ := hstep (n - 1) (by omega)
  have hVuniv : V = Finset.univ := Finset.eq_univ_of_card V (by rw [Fintype.card_fin]; omega)
  refine ⟨T, hTcard, fun x y => hpaths x (hVuniv ▸ Finset.mem_univ x) y (hVuniv ▸ Finset.mem_univ y), hpeel⟩


private def cutCount {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n)) : ℤ :=
  ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1

private def internalEdges {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun e : Fin m => tail e ∈ S ∧ head e ∈ S)

private lemma coordinate_boundary_approx {h m : ℕ} (hh : 2 ≤ h)
    (tail head : Fin m → Fin h)
    (hconn : ∀ S : Finset (Fin h), S.Nonempty → S ≠ Finset.univ →
      ∃ e : Fin m, (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S))
    (p : Fin m → ℝ) (hp0 : ∀ e, 0 < p e) (hp1 : ∀ e, p e < 1)
    (hpsum : ∑ e : Fin m, p e = (h : ℝ) - 1)
    (hpX : ∀ X : Finset (Fin h), X.Nonempty → ∑ e ∈ internalEdges tail head X, p e ≤ (X.card : ℝ) - 1)
    (β : Fin h → ZMod 3) (hβ : ∑ v : Fin h, β v = 0) :
    ∃ (u : Fin m → ℝ) (η : Fin h → ℤ),
      (∀ e, |u e| ≤ 3 * p e) ∧
      (∀ v, (η v : ℝ) = ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ u) v) ∧
      (∑ v : Fin h, η v) = 0 ∧
      (∀ v, ((η v : ℤ) : ZMod 3) = β v) ∧
      (∀ S : Finset (Fin h), ((∑ v ∈ S, η v) - cutCount tail head S) % 2 = 0) := by
  classical
  have hh_pos : 0 < h := by omega
  have hm_gt : h - 1 < m := by
    by_contra! hle
    have hm0_ne : m ≠ 0 := by
      rintro rfl
      simp at hpsum
      have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm0_ne⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ e : Fin m, p e < (m : ℝ) := by
      calc ∑ e : Fin m, p e < ∑ _e : Fin m, (1 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hne fun e _ => hp1 e
        _ = (m : ℝ) := by simp
    have hleR : (m : ℝ) ≤ (h : ℝ) - 1 := by
      have : (m : ℝ) ≤ ((h - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at this
      exact this
    linarith
  have hm_pos : 0 < m := by omega
  -- Spanning tree T and fundamental cycle matrix U
  obtain ⟨T, hTcard, hTpaths, hTpeel⟩ := exists_spanning_tree hh_pos tail head hconn
  let nonT : Finset (Fin m) := Finset.univ \ T
  set d := m - (h - 1)
  have hnonT_card : nonT.card = d := by
    simp [nonT, Finset.card_sdiff, hTcard, d]
  let eCol : Fin d ≃ nonT := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hnonT_card)).symm
  let pathVec : Fin h → Fin h → (Fin m → ℤ) := fun x y => Classical.choose (hTpaths x y)
  have hpath_supp : ∀ x y e, e ∉ T → pathVec x y e = 0 :=
    fun x y => (Classical.choose_spec (hTpaths x y)).1
  have hpath_bdry : ∀ x y, incMat tail head *ᵥ pathVec x y = Pi.single x 1 - Pi.single y 1 :=
    fun x y => (Classical.choose_spec (hTpaths x y)).2
  let U : Matrix (Fin m) (Fin d) ℤ := fun e j =>
    (if e = (eCol j).1 then (1 : ℤ) else 0) + pathVec (head (eCol j).1) (tail (eCol j).1) e
  let B : Matrix (Fin h) (Fin m) ℤ := incMat tail head
  let Bℝ : Matrix (Fin h) (Fin m) ℝ := B.map (Int.cast : ℤ → ℝ)
  let Uℝ : Matrix (Fin m) (Fin d) ℝ := U.map (Int.cast : ℤ → ℝ)
  have hBU_col : ∀ j : Fin d, B *ᵥ (fun e => U e j) = 0 := by
    intro j
    have h1 : (fun e => U e j) = (Pi.single (eCol j).1 (1 : ℤ) : Fin m → ℤ) +
        pathVec (head (eCol j).1) (tail (eCol j).1) := by
      ext e
      simp [U, Pi.single_apply]
    rw [h1, Matrix.mulVec_add, incMat_mulVec_single, hpath_bdry]
    abel
  have hBUℝ : ∀ x : Fin d → ℝ, Bℝ *ᵥ (Uℝ *ᵥ x) = 0 := by
    intro x
    have hmul : Bℝ * Uℝ = 0 := by
      ext v j
      have hZ : (B * U) v j = 0 := by
        have hv := congrFun (hBU_col j) v
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv
      have hmap : (B * U).map (Int.cast : ℤ → ℝ) = Bℝ * Uℝ := by
        ext r col
        simp [Bℝ, Uℝ, Matrix.mul_apply]
      rw [← hmap, Matrix.map_apply, hZ, Int.cast_zero, Matrix.zero_apply]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  have hU_nonT : ∀ (j : Fin d) (k : Fin d), U (eCol k).1 j = if k = j then 1 else 0 := by
    intro j k
    have hk_notT : (eCol k).1 ∉ T := (Finset.mem_sdiff.mp (eCol k).2).2
    simp only [U, hpath_supp _ _ _ hk_notT, add_zero]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (eCol k).1 ≠ (eCol j).1 := fun heq => hkj (eCol.injective (Subtype.ext heq))
      simp [hne, hkj]
  have hU_full : ∀ x : Fin d → ℝ, (∀ e, (fun j => (U e j : ℝ)) ⬝ᵥ x = 0) → x = 0 := by
    intro x hx
    funext k
    have hk := hx (eCol k).1
    simp only [dotProduct, hU_nonT, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  -- Coordinatewise rank inequality for c_e = 1 - p_e
  let c : Fin m → ℝ := fun e => 1 - p e
  have hc_pos : ∀ e, 0 < c e := fun e => sub_pos.mpr (hp1 e)
  have hc_le : ∀ e, c e ≤ 1 := fun e => by simp only [c]; linarith [hp0 e]
  have hrank : ∀ F : Finset (Fin m),
      (∑ e ∈ F, c e) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (U i j : ℝ)) '' (F : Set (Fin m)))) : ℝ) := by
    intro F
    let UF : Matrix F (Fin d) ℝ := fun e j => Uℝ e.1 j
    have hspan_eq : Module.finrank ℝ (Submodule.span ℝ ((fun i j => (U i j : ℝ)) '' (F : Set (Fin m)))) =
        UF.rank := by
      rw [← Matrix.rank_transpose]
      unfold Matrix.rank
      rw [Matrix.range_mulVecLin]
      have hset : ((fun i j => (U i j : ℝ)) '' (F : Set (Fin m))) = Set.range UFᵀ.col := by
        ext v
        simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
        constructor
        · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
        · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
      rw [hset]
    rw [hspan_eq]
    let AdjF : Fin h → Fin h → Prop := fun u v =>
      ∃ e : Fin m, e ∉ F ∧ ((tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u))
    let ReachF : Fin h → Fin h → Prop := Relation.ReflTransGen AdjF
    have hReach_refl : ∀ v, ReachF v v := fun _ => Relation.ReflTransGen.refl
    have hReach_symm : ∀ u v, ReachF u v → ReachF v u := by
      intro u v hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.head ?_ ih
        rcases hstep with ⟨e, he, h1 | h2⟩
        · exact ⟨e, he, Or.inr h1⟩
        · exact ⟨e, he, Or.inl h2⟩
    have hReach_trans : ∀ u v w, ReachF u v → ReachF v w → ReachF u w :=
      fun _ _ _ => Relation.ReflTransGen.trans
    let comp : Fin h → Finset (Fin h) := fun v => Finset.univ.filter (fun w => ReachF v w)
    let comps : Finset (Finset (Fin h)) := Finset.univ.image comp
    have hcomp_mem : ∀ v, v ∈ comp v := fun v => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hReach_refl v⟩
    have hcomp_eq : ∀ u v, ReachF u v → comp u = comp v := by
      intro u v huv
      ext w
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hr => hReach_trans v u w (hReach_symm u v huv) hr, fun hr => hReach_trans u v w huv hr⟩
    have hcomp_disj : Set.PairwiseDisjoint (comps : Set (Finset (Fin h))) id := by
      intro X hX Y hY hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwX hwY
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
      have huw : ReachF u w := (Finset.mem_filter.mp hwX).2
      have hvw : ReachF v w := (Finset.mem_filter.mp hwY).2
      exact hne (hcomp_eq u v (hReach_trans u w v huw (hReach_symm v w hvw)))
    have hcomp_biUnion : comps.biUnion id = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
      exact ⟨comp v, Finset.mem_image_of_mem comp (Finset.mem_univ v), hcomp_mem v⟩
    have hsum_comp_card : ∑ X ∈ comps, X.card = h := by
      have hc1 := Finset.card_biUnion hcomp_disj
      rw [hcomp_biUnion, Finset.card_univ, Fintype.card_fin] at hc1
      simpa using hc1.symm
    have hcomp_ne : ∀ X ∈ comps, X.Nonempty := by
      intro X hX
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
      exact ⟨u, hcomp_mem u⟩
    have hcomp_pos : ∀ X ∈ comps, 1 ≤ X.card := fun X hX => Finset.card_pos.mpr (hcomp_ne X hX)
    let complF : Finset (Fin m) := Finset.univ \ F
    let BF : Matrix (Fin h) complF ℝ := fun v e => Bℝ v e.1
    let φ : LinearMap.ker UF.mulVecLin →ₗ[ℝ] LinearMap.ker BF.mulVecLin :=
      { toFun := fun ⟨x, hx⟩ =>
          ⟨fun e => (Uℝ *ᵥ x) e.1, by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            ext v
            have h0 := congrFun (hBUℝ x) v
            rw [← h0]
            have hzero : ∀ e ∈ F, Bℝ v e * (Uℝ *ᵥ x) e = 0 := by
              intro e he
              have he0 : (Uℝ *ᵥ x) e = 0 := by
                have hker := LinearMap.mem_ker.mp hx
                rw [Matrix.mulVecLin_apply] at hker
                simpa [UF, Matrix.mulVec, dotProduct] using congrFun hker ⟨e, he⟩
              rw [he0, mul_zero]
            have hsplit : ∑ e : Fin m, Bℝ v e * (Uℝ *ᵥ x) e =
                ∑ e ∈ complF, Bℝ v e * (Uℝ *ᵥ x) e + ∑ e ∈ F, Bℝ v e * (Uℝ *ᵥ x) e := by
              rw [← Finset.sum_sdiff (Finset.subset_univ F)]
            change ∑ e : complF, Bℝ v e.1 * (Uℝ *ᵥ x) e.1 = ∑ e : Fin m, Bℝ v e * (Uℝ *ᵥ x) e
            rw [hsplit, Finset.sum_eq_zero hzero, add_zero]
            exact Finset.sum_coe_sort complF (fun e => Bℝ v e * (Uℝ *ᵥ x) e)⟩
        map_add' := fun x y => by ext e; simp [Matrix.mulVec_add]
        map_smul' := fun s x => by ext e; simp [Matrix.mulVec_smul] }
    have hφ_inj : Function.Injective φ := by
      intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      apply Subtype.ext
      have hdiff : Uℝ *ᵥ (x₁ - x₂) = 0 := by
        ext e
        by_cases he : e ∈ F
        · have hk1 := LinearMap.mem_ker.mp hx₁
          have hk2 := LinearMap.mem_ker.mp hx₂
          rw [Matrix.mulVecLin_apply] at hk1 hk2
          have h1 : (Uℝ *ᵥ x₁) e = 0 := by
            simpa [UF, Matrix.mulVec, dotProduct] using congrFun hk1 ⟨e, he⟩
          have h2 : (Uℝ *ᵥ x₂) e = 0 := by
            simpa [UF, Matrix.mulVec, dotProduct] using congrFun hk2 ⟨e, he⟩
          simp [Matrix.mulVec_sub, h1, h2]
        · have hec : e ∈ complF := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
          have hc := congrFun (congrArg Subtype.val heq) ⟨e, hec⟩
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hc
          simp [Matrix.mulVec_sub, hc]
      have h0 : x₁ - x₂ = 0 := hU_full (x₁ - x₂) fun e => by
        simpa [Uℝ, Matrix.mulVec, dotProduct] using congrFun hdiff e
      exact sub_eq_zero.mp h0
    have hker_UF_le : Module.finrank ℝ (LinearMap.ker UF.mulVecLin) ≤
        Module.finrank ℝ (LinearMap.ker BF.mulVecLin) :=
      LinearMap.finrank_le_finrank_of_injective hφ_inj
    let ψ : LinearMap.ker BFᵀ.mulVecLin →ₗ[ℝ] (comps → ℝ) :=
      { toFun := fun ⟨y, _⟩ X =>
          let v0 := Classical.choose (hcomp_ne X.1 X.2)
          y v0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hψ_inj : Function.Injective ψ := by
      intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
      apply Subtype.ext
      have hconst : ∀ (y : Fin h → ℝ), y ∈ LinearMap.ker BFᵀ.mulVecLin →
          ∀ u v, ReachF u v → y u = y v := by
        intro y hy u v huv
        induction huv with
        | refl => rfl
        | @tail b w _ hstep ih =>
          rw [ih]
          have hker := LinearMap.mem_ker.mp hy
          rw [Matrix.mulVecLin_apply] at hker
          have hedge : ∀ e : Fin m, e ∉ F → y (tail e) = y (head e) := by
            intro e heF
            have hec : e ∈ complF := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heF⟩
            have h0 : ∑ v : Fin h, (((if tail e = v then (1 : ℤ) else 0) -
                if head e = v then 1 else 0 : ℤ) : ℝ) * y v = 0 := by
              have h0' := congrFun hker ⟨e, hec⟩
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h0'
              simpa [BF, Bℝ, B, incMat, Matrix.map_apply] using h0'
            simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte] at h0
            linarith
          rcases hstep with ⟨e, heF, ⟨ht, hh'⟩ | ⟨ht, hh'⟩⟩
          · rw [← ht, ← hh', hedge e heF]
          · rw [← ht, ← hh', (hedge e heF).symm]
      funext v
      dsimp only
      let X : comps := ⟨comp v, Finset.mem_image_of_mem comp (Finset.mem_univ v)⟩
      let v0 := Classical.choose (hcomp_ne X.1 X.2)
      have hv0 : v0 ∈ comp v := Classical.choose_spec (hcomp_ne X.1 X.2)
      have hreach : ReachF v v0 := (Finset.mem_filter.mp hv0).2
      have hval : y₁ v0 = y₂ v0 := congrFun heq X
      rw [hconst y₁ hy₁ v v0 hreach, hconst y₂ hy₂ v v0 hreach, hval]
    have hker_BFt_le : Module.finrank ℝ (LinearMap.ker BFᵀ.mulVecLin) ≤ comps.card := by
      have hr := LinearMap.finrank_le_finrank_of_injective hψ_inj
      simpa [Module.finrank_pi, Fintype.card_coe] using hr
    have hBFt_rn := LinearMap.finrank_range_add_finrank_ker BFᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hBFt_rn
    have hBF_rn := LinearMap.finrank_range_add_finrank_ker BF.mulVecLin
    rw [Module.finrank_pi, Fintype.card_coe] at hBF_rn
    have hBF_rank_eq : Module.finrank ℝ (LinearMap.range BF.mulVecLin) =
        Module.finrank ℝ (LinearMap.range BFᵀ.mulVecLin) :=
      (Matrix.rank_transpose BF).symm
    have hUF_rn := LinearMap.finrank_range_add_finrank_ker UF.mulVecLin
    rw [Module.finrank_fin_fun] at hUF_rn
    have hcomplF_card : complF.card = m - F.card := by
      simp [complF, Finset.card_sdiff]
    have hF_le_m : F.card ≤ m := by simpa using Finset.card_le_univ F
    have hcomps_pos : 1 ≤ comps.card :=
      Finset.card_pos.mpr ⟨comp ⟨0, hh_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hUF_rank_ge : F.card + 1 ≤ UF.rank + comps.card := by
      change F.card + 1 ≤ Module.finrank ℝ (LinearMap.range UF.mulVecLin) + comps.card
      omega
    -- Bound p(complF) ≤ ∑_{X ∈ comps} p(E(X)) ≤ h - comps.card
    have hp_compl : ∑ e ∈ complF, p e ≤ (h : ℝ) - (comps.card : ℝ) := by
      have hdisj_int : Set.PairwiseDisjoint (comps : Set (Finset (Fin h))) (internalEdges tail head) := by
        intro X hX Y hY hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e heX heY
        have h1 := (Finset.mem_filter.mp heX).2.1
        have h2 := (Finset.mem_filter.mp heY).2.1
        exact Finset.disjoint_left.mp (hcomp_disj hX hY hne) h1 h2
      have hsub : complF ⊆ comps.biUnion (internalEdges tail head) := by
        intro e he
        have heF : e ∉ F := (Finset.mem_sdiff.mp he).2
        refine Finset.mem_biUnion.mpr ⟨comp (tail e),
          Finset.mem_image_of_mem comp (Finset.mem_univ _), ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcomp_mem (tail e), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.single ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩⟩
      calc ∑ e ∈ complF, p e
          ≤ ∑ e ∈ comps.biUnion (internalEdges tail head), p e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => (hp0 e).le
        _ = ∑ X ∈ comps, ∑ e ∈ internalEdges tail head X, p e :=
            Finset.sum_biUnion hdisj_int
        _ ≤ ∑ X ∈ comps, ((X.card : ℝ) - 1) :=
            Finset.sum_le_sum fun X hX => hpX X (hcomp_ne X hX)
        _ = (∑ X ∈ comps, (X.card : ℝ)) - (comps.card : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (h : ℝ) - (comps.card : ℝ) := by
            rw [← Nat.cast_sum, hsum_comp_card]
    have hp_split : (∑ e ∈ complF, p e) + (∑ e ∈ F, p e) = (h : ℝ) - 1 := by
      rw [Finset.sum_sdiff (Finset.subset_univ F), hpsum]
    have hc_sum : ∑ e ∈ F, c e = (F.card : ℝ) - ∑ e ∈ F, p e := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hUF_geR : (F.card : ℝ) + 1 ≤ (UF.rank : ℝ) + (comps.card : ℝ) := by
      exact_mod_cast hUF_rank_ge
    linarith
  -- Integer routing along T to get a : Fin m → ℤ with 2 B a - B 1 ≡ β (mod 3)
  let v0 : Fin h := ⟨0, hh_pos⟩
  let deg1 : Fin h → ℤ := fun v => (B *ᵥ (fun _ => (1 : ℤ))) v
  have hsum_deg1 : ∑ v : Fin h, deg1 v = 0 := by
    simp only [deg1]
    rw [sum_incMat_mulVec_int]
    simp
  let δ : Fin h → ℤ := fun v =>
    if v = v0 then -∑ w ∈ Finset.univ.erase v0, ((2 * (β w + (deg1 w : ZMod 3))).val : ℤ)
    else ((2 * (β v + (deg1 v : ZMod 3))).val : ℤ)
  have hsum_δ : ∑ v : Fin h, δ v = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
    have h1 : δ v0 = -∑ w ∈ Finset.univ.erase v0, ((2 * (β w + (deg1 w : ZMod 3))).val : ℤ) := by
      simp [δ]
    have h2 : ∑ w ∈ Finset.univ.erase v0, δ w =
        ∑ w ∈ Finset.univ.erase v0, ((2 * (β w + (deg1 w : ZMod 3))).val : ℤ) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [δ, (Finset.mem_erase.mp hw).1]
    rw [h1, h2, neg_add_cancel]
  have hδ_mod : ∀ v : Fin h, ((2 * δ v - deg1 v : ℤ) : ZMod 3) = β v := by
    have hne : ∀ w : Fin h, w ≠ v0 → ((2 * δ w - deg1 w : ℤ) : ZMod 3) = β w := by
      intro w hw
      simp only [δ, hw, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val]
      have h4 : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
      calc (2 : ZMod 3) * (2 * (β w + (deg1 w : ZMod 3))) - (deg1 w : ZMod 3)
          = ((2 : ZMod 3) * 2) * (β w + (deg1 w : ZMod 3)) - (deg1 w : ZMod 3) := by ring
        _ = 1 * (β w + (deg1 w : ZMod 3)) - (deg1 w : ZMod 3) := by rw [h4]
        _ = β w := by ring
    intro v
    by_cases hv : v = v0
    · subst hv
      have hsum_all : ∑ w : Fin h, (((2 * δ w - deg1 w : ℤ) : ZMod 3) - β w) = 0 := by
        simp only [Finset.sum_sub_distrib, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
          ← Finset.mul_sum, ← Int.cast_sum, hsum_δ, hsum_deg1, hβ, Int.cast_zero, mul_zero,
          sub_self]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)] at hsum_all
      have hrest : ∑ w ∈ Finset.univ.erase v0, (((2 * δ w - deg1 w : ℤ) : ZMod 3) - β w) = 0 :=
        Finset.sum_eq_zero fun w hw => by rw [hne w (Finset.mem_erase.mp hw).1, sub_self]
      rw [hrest, add_zero] at hsum_all
      exact sub_eq_zero.mp hsum_all
    · exact hne v hv
  let a : Fin m → ℤ := fun e => ∑ v : Fin h, δ v * pathVec v v0 e
  have hBa : B *ᵥ a = δ := by
    have ha_sum : a = ∑ v : Fin h, δ v • pathVec v v0 := by
      ext e
      simp [a, Finset.sum_apply]
    rw [ha_sum, Matrix.mulVec_sum]
    ext w
    simp only [B, Matrix.mulVec_smul, hpath_bdry, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero]
    have h1 : ∑ v : Fin h, (if w = v then δ v else 0) = δ w := by simp
    have h2 : ∑ v : Fin h, (if w = v0 then δ v else 0) = 0 := by
      by_cases hw : w = v0
      · simp [hw, hsum_δ]
      · simp [hw]
    rw [h1, h2, sub_zero]
  -- Apply shifted_approx_coord with b = (1/2 - a) / 3
  let b : Fin m → ℝ := fun e => (1 / 2 - (a e : ℝ)) / 3
  obtain ⟨x, z, hxz⟩ := shifted_approx_coord hm_pos c hc_pos hc_le hU_full hrank b
  let u : Fin m → ℝ := fun e => 6 * ((Uℝ *ᵥ x) e - b e - (z e : ℝ))
  let η : Fin h → ℤ := fun v => 2 * (B *ᵥ a) v - (B *ᵥ (fun _ => (1 : ℤ))) v - 6 * (B *ᵥ z) v
  have hη_eq : ∀ v : Fin h, (η v : ℝ) = (Bℝ *ᵥ u) v := by
    intro v
    have hu_eq : u = 6 • (Uℝ *ᵥ x) + 2 • (fun e => (a e : ℝ)) -
        (fun _ : Fin m => (1 : ℝ)) - 6 • (fun e => (z e : ℝ)) := by
      funext e
      simp only [u, b, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      ring
    rw [hu_eq, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hBUℝ x]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_zero, zero_add,
      η, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have hBaR : (Bℝ *ᵥ (fun e => (a e : ℝ))) v = ((B *ᵥ a) v : ℝ) := by
      simp [Bℝ, Matrix.mulVec, dotProduct]
    have hB1R : (Bℝ *ᵥ (fun _ : Fin m => (1 : ℝ))) v = ((B *ᵥ (fun _ => (1 : ℤ))) v : ℝ) := by
      simp [Bℝ, Matrix.mulVec, dotProduct]
    have hBzR : (Bℝ *ᵥ (fun e => (z e : ℝ))) v = ((B *ᵥ z) v : ℝ) := by
      simp [Bℝ, Matrix.mulVec, dotProduct]
    rw [hBaR, hB1R, hBzR]
    simp
  refine ⟨u, η, ?_, hη_eq, ?_, ?_, ?_⟩
  · intro e
    have h1 := hxz e
    have hU_apply : (Uℝ *ᵥ x) e = (fun j => (U e j : ℝ)) ⬝ᵥ x := by
      simp [Uℝ, Matrix.mulVec, dotProduct]
    rw [← hU_apply] at h1
    have h2 : |u e| = 6 * |(Uℝ *ᵥ x) e - b e - (z e : ℝ)| := by simp [u, abs_mul]
    have h3 : (1 - c e) / 2 = p e / 2 := by simp [c]
    linarith
  · have hsumR : ((∑ v : Fin h, η v : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]
      simp_rw [hη_eq]
      rw [sum_incMat_mulVec_real]
      simp
    exact_mod_cast hsumR
  · intro v
    simp only [η, hBa]
    have h6 : ((6 : ℤ) : ZMod 3) = 0 := by decide
    have hmod := hδ_mod v
    simp only [deg1] at hmod
    calc ((2 * δ v - (B *ᵥ (fun _ => (1 : ℤ))) v - 6 * (B *ᵥ z) v : ℤ) : ZMod 3)
        = ((2 * δ v - (B *ᵥ (fun _ => (1 : ℤ))) v : ℤ) : ZMod 3) -
            ((6 : ℤ) : ZMod 3) * (((B *ᵥ z) v : ℤ) : ZMod 3) := by push_cast; ring
      _ = β v := by rw [hmod, h6, zero_mul, sub_zero]
  · intro S
    have hsum_η : ∑ v ∈ S, η v =
        2 * ∑ v ∈ S, (B *ᵥ a) v - ∑ v ∈ S, (B *ᵥ (fun _ => (1 : ℤ))) v - 6 * ∑ v ∈ S, (B *ᵥ z) v := by
      simp only [η, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpar : (∑ v ∈ S, (B *ᵥ (fun _ => (1 : ℤ))) v - cutCount tail head S) % 2 = 0 := by
      rw [sum_incMat_mulVec_int]
      simp only [cutCount, ← Finset.sum_sub_distrib]
      have heven : ∀ e : Fin m, 2 ∣ ((if tail e ∈ S then (1 : ℤ) else 0) -
          (if head e ∈ S then 1 else 0) - if tail e ∈ S ↔ head e ∈ S then 0 else 1) := by
        intro e
        by_cases ht : tail e ∈ S <;> by_cases hh' : head e ∈ S <;> simp [ht, hh']
      exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun e _ => heven e)
    rw [hsum_η]
    omega

/-! ### Section 2: Orientation cut criterion, bonds, Z3-connectivity, and simplicity -/

private lemma cutCount_compl {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n)) :
    cutCount tail head (Finset.univ \ S) = cutCount tail head S := by
  unfold cutCount
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]

private lemma cutCount_nonneg {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n)) :
    0 ≤ cutCount tail head S :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma cutCount_handshaking {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (S : Finset (Fin n)) :
    (∑ v ∈ S, cutCount tail head {v}) =
      2 * ((internalEdges tail head S).card : ℤ) + cutCount tail head S := by
  unfold cutCount internalEdges
  rw [Finset.sum_comm, ← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hj : ∀ v : Fin n,
      (if tail e ∈ ({v} : Finset _) ↔ head e ∈ ({v} : Finset _) then (0 : ℤ) else 1) =
        (if tail e = v then 1 else 0) + (if head e = v then 1 else 0) := by
    intro v
    have hne := hloop e
    simp only [Finset.mem_singleton]
    by_cases h1 : tail e = v <;> by_cases h2 : head e = v
    · exfalso; exact hne (h1.trans h2.symm)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hj]
  rw [Finset.sum_add_distrib]
  by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]

private lemma allocate_edges {n m : ℕ} (tail head : Fin m → Fin n) (k : Fin n → ℕ)
    (ht : ∑ v, k v = m)
    (hc : ∀ S : Finset (Fin n), (internalEdges tail head S).card ≤ ∑ v ∈ S, k v) :
    ∃ o : Fin m → Fin n, (∀ e, o e = tail e ∨ o e = head e) ∧
      ∀ v, (∑ e : Fin m, if o e = v then (1 : ℤ) else 0) = k v := by
  classical
  let L : Fin m → Finset (Σ v : Fin n, Fin (k v)) := fun e =>
    Finset.univ.filter (fun p => p.1 = tail e ∨ p.1 = head e)
  have hall : ∀ F : Finset (Fin m), F.card ≤ (F.biUnion L).card := by
    intro F
    let S := F.image tail ∪ F.image head
    have hsub : F ⊆ internalEdges tail head S := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
    refine (Finset.card_le_card hsub).trans ((hc S).trans ?_)
    let T := S.sigma (fun v => (Finset.univ : Finset (Fin (k v))))
    have heq : T.card = ∑ v ∈ S, k v := by simp [T, Finset.card_sigma]
    rw [← heq]
    apply Finset.card_le_card
    rintro ⟨v, j⟩ hv
    have h : v ∈ S := (Finset.mem_sigma.mp hv).1
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
  obtain ⟨f, hinj, hok⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hall
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [Fintype.card_sigma, ht]⟩
  refine ⟨fun e => (f e).1, fun e => (Finset.mem_filter.mp (hok e)).2, fun v => ?_⟩
  let w : (Σ u : Fin n, Fin (k u)) → ℤ := fun p => if p.1 = v then (1 : ℤ) else 0
  calc ∑ e : Fin m, (if (f e).1 = v then (1 : ℤ) else 0)
      = ∑ p : (Σ u : Fin n, Fin (k u)), w p := (Equiv.ofBijective f hbij).sum_comp w
    _ = (k v : ℤ) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single v]
        · simp [w]
        · intro u _ hu; simp [w, hu]
        · simp

private lemma oriented_incMat {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (z : Fin n → ℤ) (hz : ∑ v, z v = 0)
    (hcut : ∀ S : Finset (Fin n),
      ((∑ v ∈ S, z v) - cutCount tail head S) % 2 = 0 ∧ ∑ v ∈ S, z v ≤ cutCount tail head S) :
    ∃ f : Fin m → ℤ, (∀ e, f e = 1 ∨ f e = -1) ∧ incMat tail head *ᵥ f = z := by
  let d : Fin n → ℤ := fun v => cutCount tail head {v}
  have hneg_cut : ∀ S : Finset (Fin n), -(∑ v ∈ S, z v) ≤ cutCount tail head S := by
    intro S
    have hc := (hcut (Finset.univ \ S)).2
    rw [cutCount_compl] at hc
    have hsplit : ∑ v ∈ Finset.univ \ S, z v + ∑ v ∈ S, z v = 0 := by
      rw [Finset.sum_sdiff (Finset.subset_univ S), hz]
    linarith
  let k : Fin n → ℕ := fun v => ((d v + z v) / 2).toNat
  have hkv : ∀ v, 2 * (k v : ℤ) = d v + z v := by
    intro v
    have h1 := hcut {v}
    have h2 := hneg_cut {v}
    rw [Finset.sum_singleton] at h1 h2
    simp only [k, d] at *
    omega
  have hks : ∀ S : Finset (Fin n),
      2 * ((∑ v ∈ S, k v : ℕ) : ℤ) =
        2 * ((internalEdges tail head S).card : ℤ) + cutCount tail head S + ∑ v ∈ S, z v := by
    intro S
    rw [Nat.cast_sum, Finset.mul_sum]
    simp_rw [hkv]
    rw [Finset.sum_add_distrib, cutCount_handshaking tail head hloop S]
  have hkt : ∑ v : Fin n, k v = m := by
    have h := hks Finset.univ
    have hcu : cutCount tail head Finset.univ = 0 := by simp [cutCount]
    have heu : (internalEdges tail head Finset.univ).card = m := by simp [internalEdges]
    rw [hcu, heu, hz] at h
    omega
  have hkc : ∀ S : Finset (Fin n), (internalEdges tail head S).card ≤ ∑ v ∈ S, k v := by
    intro S
    have h1 := hks S
    have h2 := hneg_cut S
    omega
  obtain ⟨o, ho, hk⟩ := allocate_edges tail head k hkt hkc
  let f : Fin m → ℤ := fun e => if o e = tail e then 1 else -1
  refine ⟨f, fun e => by simp only [f]; split_ifs <;> simp, ?_⟩
  ext v
  have hiden : (incMat tail head *ᵥ f) v =
      2 * (∑ e : Fin m, if o e = v then (1 : ℤ) else 0) - d v := by
    simp only [incMat, Matrix.mulVec, dotProduct, d, cutCount, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hoe := ho e
    have hne := hloop e
    simp only [f, Finset.mem_singleton]
    rcases hoe with h1 | h1
    · rw [h1, if_pos rfl]
      by_cases ht : tail e = v <;> by_cases hh : head e = v
      · exfalso; exact hne (ht.trans hh.symm)
      · simp [ht, hh]
      · simp [ht, hh]
      · simp [ht, hh]
    · rw [h1, if_neg hne.symm]
      by_cases ht : tail e = v <;> by_cases hh : head e = v
      · exfalso; exact hne (ht.trans hh.symm)
      · simp [ht, hh]
      · simp [ht, hh]
      · simp [ht, hh]
  rw [hiden, hk v, hkv v]
  ring

private def GraphConnected {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ e : Fin m, (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S)

private def InducedAdj {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n))
    (u v : Fin n) : Prop :=
  u ∈ S ∧ v ∈ S ∧ ∃ e : Fin m, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)

private def InducedConnected {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (InducedAdj tail head S) u v

private def IsBond {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧ InducedConnected tail head S ∧
    InducedConnected tail head (Finset.univ \ S)

private lemma inducedAdj_symm {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n))
    {u v : Fin n} (h : InducedAdj tail head S u v) : InducedAdj tail head S v u := by
  rcases h with ⟨hu, hv, e, h1 | h2⟩
  · exact ⟨hv, hu, e, Or.inr h1⟩
  · exact ⟨hv, hu, e, Or.inl h2⟩

private lemma inducedReach_symm {n m : ℕ} (tail head : Fin m → Fin n) (S : Finset (Fin n))
    {u v : Fin n} (h : Relation.ReflTransGen (InducedAdj tail head S) u v) :
    Relation.ReflTransGen (InducedAdj tail head S) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (inducedAdj_symm tail head S hstep) ih

private lemma inducedReach_mono {n m : ℕ} (tail head : Fin m → Fin n) {S T : Finset (Fin n)}
    (hST : S ⊆ T) {u v : Fin n} (h : Relation.ReflTransGen (InducedAdj tail head S) u v) :
    Relation.ReflTransGen (InducedAdj tail head T) u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩

private lemma inducedConnected_edges_ge {n m : ℕ} (tail head : Fin m → Fin n)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hconn : InducedConnected tail head S) :
    S.card - 1 ≤ (internalEdges tail head S).card := by
  classical
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let ES := internalEdges tail head S
  let eE : Fin ES.card ≃ ES := (Fintype.equivFinOfCardEq (by simp)).symm
  let t' : Fin ES.card → Fin S.card := fun e => eS.symm ⟨tail (eE e).1, (Finset.mem_filter.mp (eE e).2).2.1⟩
  let h' : Fin ES.card → Fin S.card := fun e => eS.symm ⟨head (eE e).1, (Finset.mem_filter.mp (eE e).2).2.2⟩
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hconn' : GraphConnected t' h' := by
    intro A hAne hAneq
    obtain ⟨a, haA⟩ := hAne
    have hnot : ∃ b : Fin S.card, b ∉ A := by
      by_contra! hall
      exact hAneq (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨b, hbA⟩ := hnot
    have hreach := hconn (eS a).1 (eS a).2 (eS b).1 (eS b).2
    -- Walk along the path from eS a to eS b until leaving A.image eS
    have hstep_find : ∀ u v : Fin n, Relation.ReflTransGen (InducedAdj tail head S) u v →
        ∀ (hu : u ∈ S) (hv : v ∈ S), eS.symm ⟨u, hu⟩ ∈ A → eS.symm ⟨v, hv⟩ ∉ A →
          ∃ e : Fin ES.card, (t' e ∈ A ∧ h' e ∉ A) ∨ (h' e ∈ A ∧ t' e ∉ A) := by
      intro u v hr
      induction hr with
      | refl => intro hu hv h1 h2; exact absurd h1 h2
      | @tail x y _ hadj ih =>
        intro hu hy hux hynot
        have hxS : x ∈ S := hadj.1
        by_cases hxA : eS.symm ⟨x, hxS⟩ ∈ A
        · rcases hadj.2.2 with ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
          · have heES : e ∈ ES := Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht.symm ▸ hxS, hh.symm ▸ hy⟩
            let e' : Fin ES.card := eE.symm ⟨e, heES⟩
            have hte : t' e' = eS.symm ⟨x, hxS⟩ := by
              simp only [t', e', Equiv.apply_symm_apply]
              congr 1; exact Subtype.ext ht
            have hhe : h' e' = eS.symm ⟨y, hy⟩ := by
              simp only [h', e', Equiv.apply_symm_apply]
              congr 1; exact Subtype.ext hh
            exact ⟨e', Or.inl ⟨hte ▸ hxA, hhe ▸ hynot⟩⟩
          · have heES : e ∈ ES := Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht.symm ▸ hy, hh.symm ▸ hxS⟩
            let e' : Fin ES.card := eE.symm ⟨e, heES⟩
            have hte : t' e' = eS.symm ⟨y, hy⟩ := by
              simp only [t', e', Equiv.apply_symm_apply]
              congr 1; exact Subtype.ext ht
            have hhe : h' e' = eS.symm ⟨x, hxS⟩ := by
              simp only [h', e', Equiv.apply_symm_apply]
              congr 1; exact Subtype.ext hh
            exact ⟨e', Or.inr ⟨hhe ▸ hxA, hte ▸ hynot⟩⟩
        · exact ih hu hxS hux hxA
    exact hstep_find (eS a).1 (eS b).1 hreach (eS a).2 (eS b).2 (by simpa using haA) (by simpa using hbA)
  obtain ⟨T, hTcard, _, _⟩ := exists_spanning_tree hSpos t' h' hconn'
  rw [← hTcard]
  simpa using Finset.card_le_univ T

private lemma exists_violated_bond {n m : ℕ} (tail head : Fin m → Fin n)
    (hconn : GraphConnected tail head) (η : Fin n → ℤ) (hη : ∑ v, η v = 0)
    (S₀ : Finset (Fin n)) (hviol : cutCount tail head S₀ < ∑ v ∈ S₀, η v) :
    ∃ S : Finset (Fin n), IsBond tail head S ∧ cutCount tail head S < ∑ v ∈ S, η v := by
  classical
  -- Helper: decompose any set A into its induced connected components
  have hcomp_decomp : ∀ A : Finset (Fin n), ∃ comps : Finset (Finset (Fin n)),
      (∀ K ∈ comps, K.Nonempty ∧ K ⊆ A ∧ InducedConnected tail head K) ∧
      Set.PairwiseDisjoint (comps : Set (Finset (Fin n))) id ∧
      comps.biUnion id = A ∧
      cutCount tail head A = ∑ K ∈ comps, cutCount tail head K ∧
      (∀ K ∈ comps, ∀ e : Fin m, (tail e ∈ K ∧ head e ∈ A → head e ∈ K) ∧
        (head e ∈ K ∧ tail e ∈ A → tail e ∈ K)) := by
    intro A
    let compA : Fin n → Finset (Fin n) := fun v =>
      A.filter (fun w => Relation.ReflTransGen (InducedAdj tail head A) v w)
    let comps := A.image compA
    have hmem_self : ∀ v ∈ A, v ∈ compA v := fun v hv =>
      Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
    have hcomp_eq : ∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (InducedAdj tail head A) u v →
        compA u = compA v := by
      intro u _ v _ huv
      ext w
      simp only [compA, Finset.mem_filter]
      exact ⟨fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (inducedReach_symm tail head A huv) huw⟩,
        fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩⟩
    have hclosed : ∀ K ∈ comps, ∀ e : Fin m,
        (tail e ∈ K ∧ head e ∈ A → head e ∈ K) ∧ (head e ∈ K ∧ tail e ∈ A → tail e ∈ K) := by
      intro K hK e
      obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hK
      constructor
      · rintro ⟨ht, hh⟩
        have h1 := (Finset.mem_filter.mp ht).2
        have htA := (Finset.mem_filter.mp ht).1
        exact Finset.mem_filter.mpr ⟨hh, h1.tail ⟨htA, hh, e, Or.inl ⟨rfl, rfl⟩⟩⟩
      · rintro ⟨hh, ht⟩
        have h1 := (Finset.mem_filter.mp hh).2
        have hhA := (Finset.mem_filter.mp hh).1
        exact Finset.mem_filter.mpr ⟨ht, h1.tail ⟨hhA, ht, e, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hK_props : ∀ K ∈ comps, K.Nonempty ∧ K ⊆ A ∧ InducedConnected tail head K := by
      intro K hK
      obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hK
      refine ⟨⟨u, hmem_self u huA⟩, Finset.filter_subset _ A, ?_⟩
      intro x hx y hy
      have hxA := (Finset.mem_filter.mp hx).1
      have hux := (Finset.mem_filter.mp hx).2
      have huy := (Finset.mem_filter.mp hy).2
      have hxy : Relation.ReflTransGen (InducedAdj tail head A) x y :=
        Relation.ReflTransGen.trans (inducedReach_symm tail head A hux) huy
      -- Every vertex along the path from x to y lies in compA u
      have hlift : ∀ a b : Fin n, Relation.ReflTransGen (InducedAdj tail head A) a b →
          a ∈ compA u → Relation.ReflTransGen (InducedAdj tail head (compA u)) a b := by
        intro a b hr
        induction hr with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail p q hpa hpq ih =>
          intro ha
          have hp : p ∈ compA u :=
            Finset.mem_filter.mpr ⟨hpq.1, Relation.ReflTransGen.trans (Finset.mem_filter.mp ha).2 hpa⟩
          have hq : q ∈ compA u :=
            Finset.mem_filter.mpr ⟨hpq.2.1, (Finset.mem_filter.mp hp).2.tail hpq⟩
          exact (ih ha).tail ⟨hp, hq, hpq.2.2⟩
      exact hlift x y hxy hx
    have hdisj : Set.PairwiseDisjoint (comps : Set (Finset (Fin n))) id := by
      intro X hX Y hY hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwX hwY
      obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hY
      have huw := (Finset.mem_filter.mp hwX).2
      have hvw := (Finset.mem_filter.mp hwY).2
      exact hne (hcomp_eq u huA v hvA (Relation.ReflTransGen.trans huw (inducedReach_symm tail head A hvw)))
    have hbiU : comps.biUnion id = A := by
      ext v
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨K, hK, hvK⟩; exact (hK_props K hK).2.1 hvK
      · intro hvA; exact ⟨compA v, Finset.mem_image_of_mem compA hvA, hmem_self v hvA⟩
    have hcut_eq : cutCount tail head A = ∑ K ∈ comps, cutCount tail head K := by
      unfold cutCount
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases ht : tail e ∈ A <;> by_cases hh : head e ∈ A
      · simp only [ht, hh, iff_self, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun K hK => ?_
        have hc := hclosed K hK e
        by_cases htK : tail e ∈ K
        · simp [htK, hc.1 ⟨htK, hh⟩]
        · have hhK : head e ∉ K := fun h => htK (hc.2 ⟨h, ht⟩)
          simp [htK, hhK]
      · simp only [ht, hh, iff_false, not_true_eq_false, ↓reduceIte]
        have hK0 : compA (tail e) ∈ comps := Finset.mem_image_of_mem compA ht
        rw [Finset.sum_eq_single (compA (tail e))]
        · have ht0 : tail e ∈ compA (tail e) := hmem_self _ ht
          have hh0 : head e ∉ compA (tail e) := fun h => hh ((hK_props _ hK0).2.1 h)
          simp [ht0, hh0]
        · intro K hK hKne
          have htK : tail e ∉ K := fun h =>
            Finset.disjoint_left.mp (hdisj hK hK0 hKne) h (hmem_self _ ht)
          have hhK : head e ∉ K := fun h => hh ((hK_props K hK).2.1 h)
          simp [htK, hhK]
        · intro h; exact absurd hK0 h
      · simp only [ht, hh, iff_true, ↓reduceIte]
        have hK0 : compA (head e) ∈ comps := Finset.mem_image_of_mem compA hh
        rw [Finset.sum_eq_single (compA (head e))]
        · have hh0 : head e ∈ compA (head e) := hmem_self _ hh
          have ht0 : tail e ∉ compA (head e) := fun h => ht ((hK_props _ hK0).2.1 h)
          simp [ht0, hh0]
        · intro K hK hKne
          have hhK : head e ∉ K := fun h =>
            Finset.disjoint_left.mp (hdisj hK hK0 hKne) h (hmem_self _ hh)
          have htK : tail e ∉ K := fun h => ht ((hK_props K hK).2.1 h)
          simp [htK, hhK]
        · intro h; exact absurd hK0 h
      · simp only [ht, hh, iff_self, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun K hK => ?_
        have htK : tail e ∉ K := fun h => ht ((hK_props K hK).2.1 h)
        have hhK : head e ∉ K := fun h => hh ((hK_props K hK).2.1 h)
        simp [htK, hhK]
    exact ⟨comps, hK_props, hdisj, hbiU, hcut_eq, hclosed⟩
  -- Step 1: find a connected violated shore S₁
  obtain ⟨comps₁, hK₁, hdisj₁, hbiU₁, hcut₁, _⟩ := hcomp_decomp S₀
  have hsum₁ : ∑ v ∈ S₀, η v = ∑ K ∈ comps₁, ∑ v ∈ K, η v := by
    rw [← hbiU₁, Finset.sum_biUnion hdisj₁]
    rfl
  have hex₁ : ∃ K ∈ comps₁, cutCount tail head K < ∑ v ∈ K, η v := by
    by_contra! hall
    have hle := Finset.sum_le_sum hall
    linarith
  obtain ⟨S₁, hS₁_mem, hS₁_viol⟩ := hex₁
  have ⟨hS₁_ne, _, hS₁_conn⟩ := hK₁ S₁ hS₁_mem
  have hS₁_neq : S₁ ≠ Finset.univ := by
    intro heq; rw [heq] at hS₁_viol; simp [cutCount, hη] at hS₁_viol
  -- Step 2: decompose T₁ = univ \ S₁ into connected components
  let T₁ := Finset.univ \ S₁
  obtain ⟨comps₂, hK₂, hdisj₂, hbiU₂, hcut₂, hclosed₂⟩ := hcomp_decomp T₁
  have hcut_ST : cutCount tail head S₁ = ∑ L ∈ comps₂, cutCount tail head L := by
    rw [← cutCount_compl tail head S₁, hcut₂]
  have hsum_ST : ∑ v ∈ S₁, η v = ∑ L ∈ comps₂, -(∑ v ∈ L, η v) := by
    have hsplit : ∑ v ∈ T₁, η v + ∑ v ∈ S₁, η v = 0 := by
      rw [Finset.sum_sdiff (Finset.subset_univ S₁), hη]
    have hT₁ : ∑ v ∈ T₁, η v = ∑ L ∈ comps₂, ∑ v ∈ L, η v := by
      rw [← hbiU₂, Finset.sum_biUnion hdisj₂]; rfl
    rw [Finset.sum_neg_distrib]
    linarith
  have hex₂ : ∃ L ∈ comps₂, cutCount tail head L < -(∑ v ∈ L, η v) := by
    by_contra! hall
    have hle := Finset.sum_le_sum hall
    linarith
  obtain ⟨L, hL_mem, hL_viol⟩ := hex₂
  have ⟨hL_ne, hL_sub, hL_conn⟩ := hK₂ L hL_mem
  let S := Finset.univ \ L
  have hS_compl : Finset.univ \ S = L := by
    ext v; simp [S]
  have hS_ne : S.Nonempty := by
    obtain ⟨v0, hv0⟩ := hS₁_ne
    exact ⟨v0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp (hL_sub h)).2 hv0⟩⟩
  have hS_neq : S ≠ Finset.univ := by
    obtain ⟨w, hw⟩ := hL_ne
    intro heq
    have := Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ w : w ∈ S)
    exact this.2 hw
  have hS₁_sub_S : S₁ ⊆ S := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_sdiff.mp (hL_sub h)).2 hv⟩
  have hS_conn : InducedConnected tail head S := by
    obtain ⟨v0, hv0⟩ := hS₁_ne
    -- Every vertex in S can reach v0 inside S
    have hto_v0 : ∀ u ∈ S, Relation.ReflTransGen (InducedAdj tail head S) u v0 := by
      intro u hu
      by_cases huS₁ : u ∈ S₁
      · exact inducedReach_mono tail head hS₁_sub_S (hS₁_conn u huS₁ v0 hv0)
      · have huT₁ : u ∈ T₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS₁⟩
        rw [← hbiU₂] at huT₁
        obtain ⟨L', hL'_mem, huL'⟩ := Finset.mem_biUnion.mp huT₁
        have hL'_ne_L : L' ≠ L := fun heq => (Finset.mem_sdiff.mp hu).2 (heq ▸ huL')
        have hL'_sub_S : L' ⊆ S := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
            Finset.disjoint_left.mp (hdisj₂ hL'_mem hL_mem hL'_ne_L) hx⟩
        have ⟨hL'_ne, hL'_sub_T₁, hL'_conn⟩ := hK₂ L' hL'_mem
        have hL'_neq_univ : L' ≠ Finset.univ := by
          intro heq; exact (Finset.mem_sdiff.mp (hL'_sub_T₁ (heq ▸ Finset.mem_univ v0))).2 hv0
        -- Since G is connected, L' has an edge leaving L'; by component closure it must go to S₁
        obtain ⟨e, he⟩ := hconn L' hL'_ne hL'_neq_univ
        have hbridge : ∃ x ∈ L', ∃ y ∈ S₁, InducedAdj tail head S x y := by
          rcases he with ⟨ht, hh⟩ | ⟨hh, ht⟩
          · have hyS₁ : head e ∈ S₁ := by
              by_contra hnot
              have hhT₁ : head e ∈ T₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              exact hh ((hclosed₂ L' hL'_mem e).1 ⟨ht, hhT₁⟩)
            exact ⟨tail e, ht, head e, hyS₁, hL'_sub_S ht, hS₁_sub_S hyS₁, e, Or.inl ⟨rfl, rfl⟩⟩
          · have hyS₁ : tail e ∈ S₁ := by
              by_contra hnot
              have htT₁ : tail e ∈ T₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              exact ht ((hclosed₂ L' hL'_mem e).2 ⟨hh, htT₁⟩)
            exact ⟨head e, hh, tail e, hyS₁, hL'_sub_S hh, hS₁_sub_S hyS₁, e, Or.inr ⟨rfl, rfl⟩⟩
        obtain ⟨x, hxL', y, hyS₁, hxy⟩ := hbridge
        have hp1 := inducedReach_mono tail head hL'_sub_S (hL'_conn u huL' x hxL')
        have hp2 := inducedReach_mono tail head hS₁_sub_S (hS₁_conn y hyS₁ v0 hv0)
        exact (hp1.tail hxy).trans hp2
    intro u hu w hw
    exact (hto_v0 u hu).trans (inducedReach_symm tail head S (hto_v0 w hw))
  refine ⟨S, ⟨hS_ne, hS_neq, hS_conn, hS_compl ▸ hL_conn⟩, ?_⟩
  have hsum_SL : ∑ v ∈ S, η v = -(∑ v ∈ L, η v) := by
    have hsplit : ∑ v ∈ S, η v + ∑ v ∈ L, η v = 0 := by
      rw [Finset.sum_sdiff (Finset.subset_univ L), hη]
    linarith
  rw [hsum_SL, show cutCount tail head S = cutCount tail head L from cutCount_compl tail head L]
  exact hL_viol

private lemma oriented_of_bonds {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (hconn : GraphConnected tail head)
    (η : Fin n → ℤ) (hη : ∑ v, η v = 0)
    (hpar : ∀ S : Finset (Fin n), ((∑ v ∈ S, η v) - cutCount tail head S) % 2 = 0)
    (hbonds : ∀ S : Finset (Fin n), IsBond tail head S → ∑ v ∈ S, η v ≤ cutCount tail head S) :
    ∃ f : Fin m → ℤ, (∀ e, f e = 1 ∨ f e = -1) ∧ incMat tail head *ᵥ f = η := by
  refine oriented_incMat tail head hloop η hη fun S => ⟨hpar S, ?_⟩
  by_contra! hviol
  obtain ⟨B, hB_bond, hB_viol⟩ := exists_violated_bond tail head hconn η hη S hviol
  linarith [hbonds B hB_bond]

private def RealizesBoundary {n m : ℕ} (tail head : Fin m → Fin n) (β : Fin n → ZMod 3) : Prop :=
  ∃ s : Fin m → ℤ, (∀ e, s e = 1 ∨ s e = -1) ∧
    ∀ v : Fin n, (((incMat tail head *ᵥ s) v : ℤ) : ZMod 3) = β v

private def IsStronglyZ3Connected {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ∀ β : Fin n → ZMod 3, (∑ v : Fin n, β v) = 0 → RealizesBoundary tail head β

private def HasStrongSubgraph {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ∃ (k l : ℕ) (embV : Fin k → Fin n) (embE : Fin l → Fin m) (t' h' : Fin l → Fin k),
    2 ≤ k ∧ Function.Injective embV ∧ Function.Injective embE ∧
    (∀ e, embV (t' e) = tail (embE e) ∧ embV (h' e) = head (embE e)) ∧
    IsStronglyZ3Connected t' h'

private def IsZ3Reduced {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ¬ HasStrongSubgraph tail head

private def IsSimple {n m : ℕ} (tail head : Fin m → Fin n) : Prop :=
  ∀ e₁ e₂ : Fin m, (tail e₁ = tail e₂ ∧ head e₁ = head e₂) ∨
    (tail e₁ = head e₂ ∧ head e₁ = tail e₂) → e₁ = e₂

private lemma two_parallel_stronglyZ3Connected (t' h' : Fin 2 → Fin 2)
    (ht' : ∀ e, t' e ≠ h' e) : IsStronglyZ3Connected t' h' := by
  intro β hβ
  have hβ1 : β 1 = -β 0 := eq_neg_of_add_eq_zero_right (by simpa [Fin.sum_univ_two] using hβ)
  -- For any orientation s on Fin 2, (incMat *ᵥ s) 0 = ±s 0 ± s 1
  let sgn : Fin 2 → ℤ := fun e => if t' e = 0 then 1 else -1
  have hsgn_eq : ∀ s : Fin 2 → ℤ,
      (incMat t' h' *ᵥ s) 0 = sgn 0 * s 0 + sgn 1 * s 1 ∧
      (incMat t' h' *ᵥ s) 1 = -(sgn 0 * s 0 + sgn 1 * s 1) := by
    intro s
    have h01 : ∀ e : Fin 2, (t' e = 0 ∧ h' e = 1) ∨ (t' e = 1 ∧ h' e = 0) := by
      intro e
      have hne := ht' e
      fin_cases e <;> [ (have := t' 0; have := h' 0); (have := t' 1; have := h' 1) ]
      all_goals
        match h1 : t' _, h2 : h' _ with
        | 0, 0 => exact absurd (h1.trans h2.symm) hne
        | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
        | 1, 0 => exact Or.inr ⟨rfl, rfl⟩
        | 1, 1 => exact absurd (h1.trans h2.symm) hne
    rcases h01 0 with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩ <;>
      rcases h01 1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;>
      simp [incMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sgn, ht0, hh0, ht1, hh1] <;>
      ring_nf
  have hpick : ∃ a b : ℤ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ ((a + b : ℤ) : ZMod 3) = β 0 := by
    generalize β 0 = x
    fin_cases x
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by change ((1 + -1 : ℤ) : ZMod 3) = 0; simp⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by change ((-1 + -1 : ℤ) : ZMod 3) = 1; decide⟩
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by change ((1 + 1 : ℤ) : ZMod 3) = 2; decide⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hpick
  let s : Fin 2 → ℤ := fun e => if e = 0 then sgn 0 * a else sgn 1 * b
  have hsgn2 : ∀ e, sgn e * sgn e = 1 := fun e => by simp only [sgn]; split_ifs <;> norm_num
  have hs0 : s 0 = sgn 0 * a := by simp [s]
  have hs1 : s 1 = sgn 1 * b := by simp [s]
  refine ⟨s, fun e => ?_, fun v => ?_⟩
  · fin_cases e
    · change s 0 = 1 ∨ s 0 = -1
      rw [hs0]; simp only [sgn]; split_ifs <;> rcases ha with rfl | rfl <;> simp
    · change s 1 = 1 ∨ s 1 = -1
      rw [hs1]; simp only [sgn]; split_ifs <;> rcases hb with rfl | rfl <;> simp
  · have heq := hsgn_eq s
    have hsum : sgn 0 * s 0 + sgn 1 * s 1 = a + b := by
      rw [hs0, hs1, ← mul_assoc, hsgn2 0, one_mul, ← mul_assoc, hsgn2 1, one_mul]
    fin_cases v
    · change (((incMat t' h' *ᵥ s) 0 : ℤ) : ZMod 3) = β 0
      rw [heq.1, hsum, hab]
    · change (((incMat t' h' *ᵥ s) 1 : ℤ) : ZMod 3) = β 1
      rw [heq.2, hsum, Int.cast_neg, hab, hβ1]

private lemma isZ3Reduced_isSimple {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (hred : IsZ3Reduced tail head) : IsSimple tail head := by
  intro e₁ e₂ hpar
  by_contra hne
  apply hred
  let u := tail e₁
  let w := head e₁
  have huw : u ≠ w := hloop e₁
  let embV : Fin 2 → Fin n := ![u, w]
  let embE : Fin 2 → Fin m := ![e₁, e₂]
  have hembV_inj : Function.Injective embV := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [embV] at hij ⊢
    · exact absurd hij huw
    · exact absurd hij.symm huw
  have hembE_inj : Function.Injective embE := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [embE] at hij ⊢
    · exact absurd hij hne
    · exact absurd hij.symm hne
  rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · refine ⟨2, 2, embV, embE, ![0, 0], ![1, 1], le_rfl, hembV_inj, hembE_inj, ?_,
      two_parallel_stronglyZ3Connected _ _ (fun e => by fin_cases e <;> decide)⟩
    intro e; fin_cases e <;> simp [embV, embE, u, w, ht, hh]
  · refine ⟨2, 2, embV, embE, ![0, 1], ![1, 0], le_rfl, hembV_inj, hembE_inj, ?_,
      two_parallel_stronglyZ3Connected _ _ (fun e => by fin_cases e <;> decide)⟩
    intro e; fin_cases e <;> simp [embV, embE, u, w, ht, hh]

private lemma isSimple_deg_lt {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (hsimp : IsSimple tail head) (v : Fin n) :
    cutCount tail head {v} < (n : ℤ) := by
  let inc := Finset.univ.filter (fun e : Fin m => tail e = v ∨ head e = v)
  let other : Fin m → Fin n := fun e => if tail e = v then head e else tail e
  have hcut_eq : cutCount tail head {v} = (inc.card : ℤ) := by
    unfold cutCount inc
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne := hloop e
    simp only [Finset.mem_singleton, Nat.cast_one]
    by_cases ht : tail e = v <;> by_cases hh : head e = v
    · exfalso; exact hne (ht.trans hh.symm)
    · simp [ht, hh]
    · simp [ht, hh]
    · simp [ht, hh]
  have hinj : Set.InjOn other (inc : Set (Fin m)) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := (Finset.mem_filter.mp he₁).2
    have h2 := (Finset.mem_filter.mp he₂).2
    apply hsimp e₁ e₂
    rcases h1 with ht1 | hh1 <;> rcases h2 with ht2 | hh2
    · simp only [other, ht1, ht2, ↓reduceIte] at heq
      exact Or.inl ⟨ht1.trans ht2.symm, heq⟩
    · have hnt2 : tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh2.symm)
      simp only [other, ht1, hnt2, ↓reduceIte] at heq
      exact Or.inr ⟨ht1.trans hh2.symm, heq⟩
    · have hnt1 : tail e₁ ≠ v := fun h => hloop e₁ (h.trans hh1.symm)
      simp only [other, hnt1, ht2, ↓reduceIte] at heq
      exact Or.inr ⟨heq, hh1.trans ht2.symm⟩
    · have hnt1 : tail e₁ ≠ v := fun h => hloop e₁ (h.trans hh1.symm)
      have hnt2 : tail e₂ ≠ v := fun h => hloop e₂ (h.trans hh2.symm)
      simp only [other, hnt1, hnt2, ↓reduceIte] at heq
      exact Or.inl ⟨heq, hh1.trans hh2.symm⟩
  have hsub : inc.image other ⊆ Finset.univ.erase v := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    have h1 := (Finset.mem_filter.mp he).2
    rcases h1 with ht | hh
    · simp only [other, ht, ↓reduceIte]; exact fun h => hloop e (ht.trans h.symm)
    · have hnt : tail e ≠ v := fun h => hloop e (h.trans hh.symm)
      simp only [other, hnt, ↓reduceIte]; exact hnt
  have hcard : inc.card ≤ n - 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    have hle := Finset.card_le_card hsub
    simpa [Finset.card_erase_of_mem, Fintype.card_fin] using hle
  have hnpos : 0 < n := by simpa using Fintype.card_pos_iff.mpr ⟨v⟩
  rw [hcut_eq]
  omega

private lemma isSimple_internal_le_choose2 {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (hsimp : IsSimple tail head) (S : Finset (Fin n)) :
    2 * (internalEdges tail head S).card ≤ S.card * (S.card - 1) := by
  classical
  let E := internalEdges tail head S
  let pairs := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  have hpairs_card : pairs.card = S.card * (S.card - 1) := by
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
      have heq : (S ×ˢ S).filter (fun p => p.1 = p.2) = S.image (fun v => (v, v)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩,
          fun ⟨v, hv, h1, h2⟩ => ⟨⟨h1 ▸ hv, h2 ▸ hv⟩, h1.symm.trans h2⟩⟩
      rw [heq, Finset.card_image_of_injective]
      intro a b h; exact (Prod.mk.inj h).1
    have hadd := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : Fin n × Fin n => p.1 = p.2)
    rw [hdiag, Finset.card_product] at hadd
    have hadd' : S.card + pairs.card = S.card * S.card := by simpa [pairs] using hadd
    have : S.card * (S.card - 1) + S.card = S.card * S.card := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, add_comm]
    omega
  -- Map (e, b) ∈ E ×ˢ {false, true} into pairs injectively
  let f : Fin m × Bool → Fin n × Fin n := fun p =>
    if p.2 then (tail p.1, head p.1) else (head p.1, tail p.1)
  have hinj : Set.InjOn f ↑(E ×ˢ (Finset.univ : Finset Bool)) := by
    rintro ⟨e₁, b₁⟩ _ ⟨e₂, b₂⟩ _ heq
    cases b₁ <;> cases b₂ <;> simp only [f, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at heq
    · have he := hsimp e₁ e₂ (Or.inl ⟨heq.2, heq.1⟩); subst he; rfl
    · have he := hsimp e₁ e₂ (Or.inr ⟨heq.2, heq.1⟩); subst he; exact absurd heq.1 (hloop e₁).symm
    · have he := hsimp e₁ e₂ (Or.inr ⟨heq.1, heq.2⟩); subst he; exact absurd heq.1 (hloop e₁)
    · have he := hsimp e₁ e₂ (Or.inl ⟨heq.1, heq.2⟩); subst he; rfl
  have hsub : (E ×ˢ (Finset.univ : Finset Bool)).image f ⊆ pairs := by
    intro q hq
    obtain ⟨⟨e, b⟩, heb, rfl⟩ := Finset.mem_image.mp hq
    have he := (Finset.mem_product.mp heb).1
    have ⟨ht, hh⟩ := (Finset.mem_filter.mp he).2
    cases b <;> simp only [f, ↓reduceIte, Bool.false_eq_true, pairs, Finset.mem_filter,
      Finset.mem_product]
    · exact ⟨⟨hh, ht⟩, (hloop e).symm⟩
    · exact ⟨⟨ht, hh⟩, hloop e⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, hpairs_card] at hle
  simp only [Finset.card_univ, Fintype.card_bool, E] at hle
  omega

/-! ### Section 3: Uniform density slack (lem:dense-slack) and (3,6)-sparsity (thm:reduced-density) -/

private lemma dense_slack_stronglyZ3Connected {h m : ℕ} (hh : 3 ≤ h)
    (tail head : Fin m → Fin h) (hloop : ∀ e, tail e ≠ head e)
    (hm : 3 * h - 5 ≤ m)
    (hunif : ∀ Y : Finset (Fin h), Y.Nonempty → Y ≠ Finset.univ →
      (h - 1) * (internalEdges tail head Y).card ≤ m * (Y.card - 1)) :
    IsStronglyZ3Connected tail head := by
  classical
  have hm_pos : 0 < m := by omega
  have hconn : GraphConnected tail head := by
    intro S hSne hSneq
    by_contra! hno
    let T := Finset.univ \ S
    have hScard : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hTne : T.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hSneq (Finset.eq_univ_iff_forall.mpr fun v => hsub (Finset.mem_univ v))
    have hTneq : T ≠ Finset.univ := by
      intro heq
      obtain ⟨v, hv⟩ := hSne
      exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ v : v ∈ T)).2 hv
    have hTcard : 1 ≤ T.card := Finset.card_pos.mpr hTne
    have hSTcard : S.card + T.card = h := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [add_comm] at h1
      simpa [T, Fintype.card_fin] using h1
    have hdisj : Disjoint (internalEdges tail head S) (internalEdges tail head T) := by
      rw [Finset.disjoint_left]
      intro e heS heT
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp heT).2.1).2 (Finset.mem_filter.mp heS).2.1
    have hunion : internalEdges tail head S ∪ internalEdges tail head T = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, internalEdges, Finset.mem_filter,
        true_and, T, Finset.mem_sdiff]
      by_cases ht : tail e ∈ S
      · left; exact ⟨ht, (hno e).1 ht⟩
      · right; exact ⟨ht, fun hh' => ht ((hno e).2 hh')⟩
    have hm_eq : (internalEdges tail head S).card + (internalEdges tail head T).card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have h1 := hunif S hSne hSneq
    have h2 := hunif T hTne hTneq
    have hsum : (h - 1) * m ≤ m * (h - 2) := by
      have h3 : (h - 1) * ((internalEdges tail head S).card + (internalEdges tail head T).card) ≤
          m * (S.card - 1) + m * (T.card - 1) := by rw [mul_add]; exact Nat.add_le_add h1 h2
      rw [hm_eq, ← mul_add] at h3
      have h4 : (S.card - 1) + (T.card - 1) = h - 2 := by omega
      rwa [h4] at h3
    have hlt : h - 2 < h - 1 := by omega
    have := Nat.mul_lt_mul_of_pos_left hlt hm_pos
    linarith
  let p : Fin m → ℝ := fun _ => ((h : ℝ) - 1) / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hp0 : ∀ e, 0 < p e := fun _ =>
    div_pos (by linarith [show (3 : ℝ) ≤ (h : ℝ) by exact_mod_cast hh]) hmR
  have hp1 : ∀ e, p e < 1 := fun _ => by
    rw [div_lt_one hmR]
    have hlt : (h : ℝ) - 1 < (m : ℝ) := by
      have : h - 1 < m := by omega
      have hR : ((h - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one] at hR
      exact hR
    exact hlt
  have hpsum : ∑ e : Fin m, p e = (h : ℝ) - 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmR.ne']
  have hpX : ∀ X : Finset (Fin h), X.Nonempty →
      ∑ e ∈ internalEdges tail head X, p e ≤ (X.card : ℝ) - 1 := by
    intro X hXne
    simp only [p, Finset.sum_const, nsmul_eq_mul]
    by_cases hXu : X = Finset.univ
    · subst hXu
      have he : (internalEdges tail head Finset.univ).card = m := by simp [internalEdges]
      rw [he, Finset.card_univ, Fintype.card_fin]
      field_simp [hmR.ne']
      exact le_rfl
    · have hu := hunif X hXne hXu
      have huR : ((h - 1 : ℕ) : ℝ) * ((internalEdges tail head X).card : ℝ) ≤
          (m : ℝ) * ((X.card - 1 : ℕ) : ℝ) := by exact_mod_cast hu
      have hX1 : 1 ≤ X.card := Finset.card_pos.mpr hXne
      rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_sub hX1, Nat.cast_one] at huR
      rw [mul_div_assoc', div_le_iff₀ hmR]
      linarith
  intro β hβ
  obtain ⟨u, η, hu_bd, hη_eq, hη_sum, hη_mod, hη_par⟩ :=
    coordinate_boundary_approx (by omega : 2 ≤ h) tail head hconn p hp0 hp1 hpsum hpX β hβ
  have hbonds : ∀ S : Finset (Fin h), IsBond tail head S → ∑ v ∈ S, η v ≤ cutCount tail head S := by
    intro S ⟨hSne, hSneq, hSconn, hTconn⟩
    let T := Finset.univ \ S
    have hTne : T.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hSneq (Finset.eq_univ_iff_forall.mpr fun v => hsub (Finset.mem_univ v))
    have heS := inducedConnected_edges_ge tail head S hSne hSconn
    have heT := inducedConnected_edges_ge tail head T hTne hTconn
    have hSTcard : S.card + T.card = h := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [add_comm] at h1
      simpa [T, Fintype.card_fin] using h1
    have hcut_eq : cutCount tail head S + ((internalEdges tail head S).card : ℤ) +
        ((internalEdges tail head T).card : ℤ) = (m : ℤ) := by
      have h1 : ∀ e : Fin m,
          (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) +
          (if tail e ∈ S ∧ head e ∈ S then (1 : ℤ) else 0) +
          (if tail e ∈ T ∧ head e ∈ T then (1 : ℤ) else 0) = 1 := by
        intro e
        by_cases ht : tail e ∈ S <;> by_cases hh' : head e ∈ S <;> simp [T, ht, hh']
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => h1 e)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_filter] at hsum
      have hcS : (∑ _e ∈ internalEdges tail head S, (1 : ℤ)) = ((internalEdges tail head S).card : ℤ) := by
        simp [internalEdges]
      have hcT : (∑ _e ∈ internalEdges tail head T, (1 : ℤ)) = ((internalEdges tail head T).card : ℤ) := by
        simp [internalEdges]
      simpa [cutCount, internalEdges] using hsum
    have hcut_lt : cutCount tail head S < (m : ℤ) := by
      have hScard : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hTcard : 1 ≤ T.card := Finset.card_pos.mpr hTne
      omega
    -- Bound ∑_{v ∈ S} η v ≤ (3 * (h - 1) / m) * cutCount S < cutCount S + 2
    have hreal : (∑ v ∈ S, (η v : ℝ)) ≤ (3 * ((h : ℝ) - 1) / (m : ℝ)) * (cutCount tail head S : ℝ) := by
      simp_rw [hη_eq]
      rw [sum_incMat_mulVec_real]
      simp only [cutCount, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hbe : |u e| ≤ 3 * ((h : ℝ) - 1) / (m : ℝ) := by
        have := hu_bd e; simp only [p] at this; linarith [mul_div_assoc' (3 : ℝ) ((h : ℝ) - 1) (m : ℝ)]
      by_cases ht : tail e ∈ S <;> by_cases hh' : head e ∈ S
      · simp [ht, hh']
      · rw [if_pos ht, if_neg hh', sub_zero, if_neg (by simp [ht, hh']), mul_one]
        exact (le_abs_self (u e)).trans hbe
      · rw [if_neg ht, if_pos hh', zero_sub, if_neg (by simp [ht, hh']), mul_one]
        exact (neg_le_abs (u e)).trans hbe
      · simp [ht, hh']
    have hcut_nn : (0 : ℝ) ≤ (cutCount tail head S : ℝ) := by exact_mod_cast cutCount_nonneg tail head S
    have hmul : (m : ℝ) * (∑ v ∈ S, (η v : ℝ)) ≤ 3 * ((h : ℝ) - 1) * (cutCount tail head S : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hreal hmR.le
      have h2 : (m : ℝ) * (3 * ((h : ℝ) - 1) / (m : ℝ) * (cutCount tail head S : ℝ)) =
          3 * ((h : ℝ) - 1) * (cutCount tail head S : ℝ) := by field_simp [hmR.ne']
      linarith
    have h3h : 3 * ((h : ℝ) - 1) ≤ (m : ℝ) + 2 := by
      have : (3 * h - 5 : ℕ) ≤ m := hm
      have hR : ((3 * h - 5 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 5 ≤ 3 * h)] at hR
      push_cast at hR
      linarith
    have hcut_ltR : (cutCount tail head S : ℝ) < (m : ℝ) := by exact_mod_cast hcut_lt
    have hlt2 : (m : ℝ) * (∑ v ∈ S, (η v : ℝ)) < (m : ℝ) * ((cutCount tail head S : ℝ) + 2) := by
      nlinarith
    have hlt_real : (∑ v ∈ S, (η v : ℝ)) < (cutCount tail head S : ℝ) + 2 :=
      lt_of_mul_lt_mul_left hlt2 hmR.le
    have hlt_int : ∑ v ∈ S, η v < cutCount tail head S + 2 := by
      have : ((∑ v ∈ S, η v : ℤ) : ℝ) < ((cutCount tail head S + 2 : ℤ) : ℝ) := by
        push_cast; exact hlt_real
      exact_mod_cast this
    have hparS := hη_par S
    omega
  obtain ⟨f, hf_sgn, hf_eq⟩ := oriented_of_bonds tail head hloop hconn η hη_sum hη_par hbonds
  refine ⟨f, hf_sgn, fun v => ?_⟩
  rw [hf_eq, hη_mod v]

private lemma isZ3Reduced_sparse36 {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (hred : IsZ3Reduced tail head) :
    IsSimple tail head ∧
      ∀ Y : Finset (Fin n), 3 ≤ Y.card → (internalEdges tail head Y).card ≤ 3 * Y.card - 6 := by
  classical
  have hsimp : IsSimple tail head := isZ3Reduced_isSimple tail head hloop hred
  refine ⟨hsimp, ?_⟩
  by_contra! hbad
  let Bad := Finset.univ.filter (fun Y : Finset (Fin n) =>
    3 ≤ Y.card ∧ 3 * Y.card - 6 < (internalEdges tail head Y).card)
  obtain ⟨Y₀, hY₀_card, hY₀_gt⟩ := hbad
  have hBad_ne : Bad.Nonempty := ⟨Y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY₀_card, hY₀_gt⟩⟩
  obtain ⟨Y, hY_mem, hY_min⟩ := Finset.exists_min_image Bad Finset.card hBad_ne
  have ⟨hY3, hYgt⟩ := (Finset.mem_filter.mp hY_mem).2
  -- Simplicity forces Y.card ≥ 5
  have hY5 : 5 ≤ Y.card := by
    have hc2 := isSimple_internal_le_choose2 tail head hloop hsimp Y
    by_contra! hlt
    have : Y.card = 3 ∨ Y.card = 4 := by omega
    rcases this with h | h <;> rw [h] at hc2 hYgt <;> omega
  -- Pick exactly M = 3 * Y.card - 5 edges inside E(Y)
  set h := Y.card
  set M := 3 * h - 5
  have hM_le : M ≤ (internalEdges tail head Y).card := by omega
  obtain ⟨EH, hEH_sub, hEH_card⟩ := Finset.exists_subset_card_eq hM_le
  let eV : Fin h ≃ Y := (Fintype.equivFinOfCardEq (by simp [h])).symm
  let eE : Fin M ≃ EH := (Fintype.equivFinOfCardEq (by simp [hEH_card])).symm
  let embV : Fin h → Fin n := fun i => (eV i).1
  let embE : Fin M → Fin m := fun j => (eE j).1
  have hembV_inj : Function.Injective embV := fun i j hij => eV.injective (Subtype.ext hij)
  have hembE_inj : Function.Injective embE := fun i j hij => eE.injective (Subtype.ext hij)
  let t' : Fin M → Fin h := fun j =>
    eV.symm ⟨tail (embE j), (Finset.mem_filter.mp (hEH_sub (eE j).2)).2.1⟩
  let h' : Fin M → Fin h := fun j =>
    eV.symm ⟨head (embE j), (Finset.mem_filter.mp (hEH_sub (eE j).2)).2.2⟩
  have hcompat : ∀ j : Fin M, embV (t' j) = tail (embE j) ∧ embV (h' j) = head (embE j) := by
    intro j
    simp [embV, t', h']
  have hloop' : ∀ j : Fin M, t' j ≠ h' j := by
    intro j heq
    have := congrArg embV heq
    rw [(hcompat j).1, (hcompat j).2] at this
    exact hloop (embE j) this
  have hunif : ∀ X : Finset (Fin h), X.Nonempty → X ≠ Finset.univ →
      (h - 1) * (internalEdges t' h' X).card ≤ M * (X.card - 1) := by
    intro X hXne hXneq
    let X' : Finset (Fin n) := X.image embV
    have hX'_card : X'.card = X.card := Finset.card_image_of_injective X hembV_inj
    have hX'_lt : X'.card < h := by
      rw [hX'_card]
      have hle : X.card ≤ h := by simpa using Finset.card_le_univ X
      have hne : X.card ≠ h := fun heq =>
        hXneq (Finset.eq_univ_of_card X (by simpa using heq))
      omega
    have he_le : (internalEdges t' h' X).card ≤ (internalEdges tail head X').card := by
      have hsub : (internalEdges t' h' X).image embE ⊆ internalEdges tail head X' := by
        intro e he
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        have ⟨htj, hhj⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← (hcompat j).1]; exact Finset.mem_image_of_mem embV htj
        · rw [← (hcompat j).2]; exact Finset.mem_image_of_mem embV hhj
      rw [← Finset.card_image_of_injective _ hembE_inj]
      exact Finset.card_le_card hsub
    by_cases hX1 : X.card = 1
    · have h0 : (internalEdges t' h' X).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have ⟨htj, hhj⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hX1
        rw [hx, Finset.mem_singleton] at htj hhj
        exact hloop' j (htj.trans hhj.symm)
      rw [h0]; simp
    · by_cases hX2 : X.card = 2
      · have hc2 := isSimple_internal_le_choose2 tail head hloop hsimp X'
        rw [hX'_card, hX2] at hc2
        have h1 : (internalEdges t' h' X).card ≤ 1 := by omega
        calc (h - 1) * (internalEdges t' h' X).card
            ≤ (h - 1) * 1 := Nat.mul_le_mul_left _ h1
          _ ≤ M * (2 - 1) := by omega
          _ = M * (X.card - 1) := by rw [hX2]
      · have hX3 : 3 ≤ X.card := by
          have hpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
          omega
        have hnotbad : (internalEdges tail head X').card ≤ 3 * X'.card - 6 := by
          by_contra! hgt
          have hmem : X' ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hgt⟩
          have hle := hY_min X' hmem
          omega
        rw [hX'_card] at hnotbad
        have he3 : (internalEdges t' h' X).card ≤ 3 * X.card - 6 := he_le.trans hnotbad
        have hcalc : (h - 1) * (3 * X.card - 6) ≤ M * (X.card - 1) := by
          zify [show 1 ≤ h by omega, show 6 ≤ 3 * X.card by omega, show 1 ≤ X.card by omega]
          have hM : (M : ℤ) = 3 * (h : ℤ) - 5 := by omega
          rw [hM]
          nlinarith
        exact (Nat.mul_le_mul_left _ he3).trans hcalc
  have hstrong : IsStronglyZ3Connected t' h' :=
    dense_slack_stronglyZ3Connected (by omega) t' h' hloop' le_rfl hunif
  exact hred ⟨h, M, embV, embE, t', h', by omega, hembV_inj, hembE_inj, hcompat, hstrong⟩

/-! ### Section 4: (3,6)-tight graphs and the degree-five lemma (lem:tight-degree-five) -/

private lemma induced_comp_decomp {n m : ℕ} (tail head : Fin m → Fin n) (A : Finset (Fin n)) :
    ∃ comps : Finset (Finset (Fin n)),
      (∀ K ∈ comps, K.Nonempty ∧ K ⊆ A ∧ InducedConnected tail head K) ∧
      Set.PairwiseDisjoint (comps : Set (Finset (Fin n))) id ∧
      comps.biUnion id = A ∧
      (∀ K ∈ comps, ∀ e : Fin m, (tail e ∈ K ∧ head e ∈ A → head e ∈ K) ∧
        (head e ∈ K ∧ tail e ∈ A → tail e ∈ K)) := by
  classical
  let compA : Fin n → Finset (Fin n) := fun v =>
    A.filter (fun w => Relation.ReflTransGen (InducedAdj tail head A) v w)
  let comps := A.image compA
  have hmem_self : ∀ v ∈ A, v ∈ compA v := fun v hv =>
    Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
  have hcomp_eq : ∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (InducedAdj tail head A) u v →
      compA u = compA v := by
    intro u _ v _ huv
    ext w
    simp only [compA, Finset.mem_filter]
    exact ⟨fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (inducedReach_symm tail head A huv) huw⟩,
      fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩⟩
  have hclosed : ∀ K ∈ comps, ∀ e : Fin m,
      (tail e ∈ K ∧ head e ∈ A → head e ∈ K) ∧ (head e ∈ K ∧ tail e ∈ A → tail e ∈ K) := by
    intro K hK e
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hK
    constructor
    · rintro ⟨ht, hh⟩
      exact Finset.mem_filter.mpr ⟨hh, (Finset.mem_filter.mp ht).2.tail
        ⟨(Finset.mem_filter.mp ht).1, hh, e, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨hh, ht⟩
      exact Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hh).2.tail
        ⟨(Finset.mem_filter.mp hh).1, ht, e, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hK_props : ∀ K ∈ comps, K.Nonempty ∧ K ⊆ A ∧ InducedConnected tail head K := by
    intro K hK
    obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hK
    refine ⟨⟨u, hmem_self u huA⟩, Finset.filter_subset _ A, ?_⟩
    intro x hx y hy
    have hxy : Relation.ReflTransGen (InducedAdj tail head A) x y :=
      Relation.ReflTransGen.trans (inducedReach_symm tail head A (Finset.mem_filter.mp hx).2)
        (Finset.mem_filter.mp hy).2
    have hlift : ∀ a b : Fin n, Relation.ReflTransGen (InducedAdj tail head A) a b →
        a ∈ compA u → Relation.ReflTransGen (InducedAdj tail head (compA u)) a b := by
      intro a b hr
      induction hr with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail p q hpa hpq ih =>
        intro ha
        have hp : p ∈ compA u :=
          Finset.mem_filter.mpr ⟨hpq.1, Relation.ReflTransGen.trans (Finset.mem_filter.mp ha).2 hpa⟩
        have hq : q ∈ compA u :=
          Finset.mem_filter.mpr ⟨hpq.2.1, (Finset.mem_filter.mp hp).2.tail hpq⟩
        exact (ih ha).tail ⟨hp, hq, hpq.2.2⟩
    exact hlift x y hxy hx
  have hdisj : Set.PairwiseDisjoint (comps : Set (Finset (Fin n))) id := by
    intro X hX Y hY hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwX hwY
    obtain ⟨u, huA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hY
    exact hne (hcomp_eq u huA v hvA
      (Relation.ReflTransGen.trans (Finset.mem_filter.mp hwX).2
        (inducedReach_symm tail head A (Finset.mem_filter.mp hwY).2)))
  have hbiU : comps.biUnion id = A := by
    ext v
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨K, hK, hvK⟩; exact (hK_props K hK).2.1 hvK
    · intro hvA; exact ⟨compA v, Finset.mem_image_of_mem compA hvA, hmem_self v hvA⟩
  exact ⟨comps, hK_props, hdisj, hbiU, hclosed⟩

private def IsTight36 {h m : ℕ} (tail head : Fin m → Fin h) : Prop :=
  5 ≤ h ∧ (∀ e, tail e ≠ head e) ∧ IsSimple tail head ∧ m + 6 = 3 * h ∧
    ∀ X : Finset (Fin h), 3 ≤ X.card → (internalEdges tail head X).card ≤ 3 * X.card - 6

private lemma cut_plus_internal_eq {h m : ℕ} (tail head : Fin m → Fin h) (S : Finset (Fin h)) :
    cutCount tail head S + ((internalEdges tail head S).card : ℤ) +
      ((internalEdges tail head (Finset.univ \ S)).card : ℤ) = (m : ℤ) := by
  have h1 : ∀ e : Fin m,
      (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) +
      (if tail e ∈ S ∧ head e ∈ S then (1 : ℤ) else 0) +
      (if tail e ∈ Finset.univ \ S ∧ head e ∈ Finset.univ \ S then (1 : ℤ) else 0) = 1 := by
    intro e
    by_cases ht : tail e ∈ S <;> by_cases hh' : head e ∈ S <;> simp [ht, hh']
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => h1 e)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_filter] at hsum
  simpa [cutCount, internalEdges] using hsum

private lemma tight_min_deg {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) (v : Fin h) : 3 ≤ cutCount tail head {v} := by
  obtain ⟨hh, hloop, _, hm, hsp⟩ := ht
  have heq := cut_plus_internal_eq tail head {v}
  have h0 : (internalEdges tail head {v}).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
    rw [Finset.mem_singleton] at h1 h2
    exact hloop e (h1.trans h2.symm)
  have hcompl_card : (Finset.univ \ ({v} : Finset (Fin h))).card = h - 1 := by
    simp [Finset.card_sdiff]
  have hle := hsp (Finset.univ \ {v}) (by omega)
  rw [hcompl_card] at hle
  rw [h0] at heq
  omega

private lemma tight_cut_ge_six {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) (S : Finset (Fin h))
    (hS : 3 ≤ S.card) (hT : 3 ≤ (Finset.univ \ S).card) : 6 ≤ cutCount tail head S := by
  obtain ⟨_, _, _, hm, hsp⟩ := ht
  have heq := cut_plus_internal_eq tail head S
  have hST : S.card + (Finset.univ \ S).card = h := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [add_comm] at h1
    simpa [Fintype.card_fin] using h1
  have h1 := hsp S hS
  have h2 := hsp (Finset.univ \ S) hT
  omega

private lemma tight_cut_ge_three {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) (S : Finset (Fin h))
    (hSne : S.Nonempty) (hSneq : S ≠ Finset.univ) : 3 ≤ cutCount tail head S := by
  have ⟨hh, hloop, hsimp, _, _⟩ := ht
  let T := Finset.univ \ S
  have hST : S.card + T.card = h := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [add_comm] at h1
    simpa [T, Fintype.card_fin] using h1
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hTpos : 1 ≤ T.card := by
    have hne : T.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hSneq (Finset.eq_univ_iff_forall.mpr fun v => hsub (Finset.mem_univ v))
    exact Finset.card_pos.mpr hne
  have hsmall : ∀ A : Finset (Fin h), (A.card = 1 ∨ A.card = 2) → 3 ≤ cutCount tail head A := by
    intro A hA
    rcases hA with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact tight_min_deg ht v
    · have hhand := cutCount_handshaking tail head hloop A
      have hdeg : 6 ≤ ∑ v ∈ A, cutCount tail head {v} := by
        calc (6 : ℤ) = ∑ _v ∈ A, (3 : ℤ) := by rw [Finset.sum_const, h2]; norm_num
          _ ≤ ∑ v ∈ A, cutCount tail head {v} := Finset.sum_le_sum fun v _ => tight_min_deg ht v
      have hc2 := isSimple_internal_le_choose2 tail head hloop hsimp A
      rw [h2] at hc2
      omega
  by_cases hS3 : 3 ≤ S.card
  · by_cases hT3 : 3 ≤ T.card
    · exact (by norm_num : (3 : ℤ) ≤ 6).trans (tight_cut_ge_six ht S hS3 hT3)
    · rw [← cutCount_compl tail head S]
      exact hsmall T (by omega)
  · exact hsmall S (by omega)

private lemma tight_connected {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) : GraphConnected tail head := by
  intro S hSne hSneq
  have h3 := tight_cut_ge_three ht S hSne hSneq
  by_contra! hno
  have h0 : cutCount tail head S = 0 := by
    unfold cutCount
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases ht' : tail e ∈ S
    · simp [ht', (hno e).1 ht']
    · have hh' : head e ∉ S := fun hh' => ht' ((hno e).2 hh')
      simp [ht', hh']
  omega

private lemma tight_exists_deg_le_five {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) : ∃ v : Fin h, cutCount tail head {v} ≤ 5 := by
  obtain ⟨hh, hloop, _, hm, _⟩ := ht
  have hhand := cutCount_handshaking tail head hloop Finset.univ
  have hcu : cutCount tail head Finset.univ = 0 := by simp [cutCount]
  have heu : (internalEdges tail head Finset.univ).card = m := by simp [internalEdges]
  rw [hcu, heu, add_zero] at hhand
  by_contra! hall
  have hge : 6 * (h : ℤ) ≤ ∑ v : Fin h, cutCount tail head {v} := by
    calc 6 * (h : ℤ) = ∑ _v : Fin h, (6 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ v : Fin h, cutCount tail head {v} := Finset.sum_le_sum fun v _ => by linarith [hall v]
  omega

private lemma tree_bond_vertex_formula {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) (hh6 : 6 ≤ h)
    (u : Fin m → ℝ) (η : Fin h → ℤ)
    (hu_bd : ∀ e, |u e| ≤ ((h : ℝ) - 1) / ((h : ℝ) - 2))
    (hη_eq : ∀ v, (η v : ℝ) = ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ u) v)
    (hη_par : ∀ S : Finset (Fin h), ((∑ v ∈ S, η v) - cutCount tail head S) % 2 = 0)
    (S : Finset (Fin h)) (hS_bond : IsBond tail head S)
    (hviol : cutCount tail head S + 2 ≤ ∑ v ∈ S, η v) :
    cutCount tail head S = 2 * (h : ℤ) - 4 ∧
    (∀ w ∈ S,
      let dC : ℤ := ∑ e : Fin m, if (tail e = w ∧ head e ∉ S) ∨ (head e = w ∧ tail e ∉ S) then 1 else 0
      let dS : ℤ := ∑ e ∈ internalEdges tail head S, if tail e = w ∨ head e = w then 1 else 0
      η w = dC + 2 - dS) := by
  classical
  have ⟨hh, hloop, hsimp, hm, _⟩ := ht
  obtain ⟨hSne, hSneq, hSconn, hTconn⟩ := hS_bond
  let T := Finset.univ \ S
  have hTne : T.Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hSneq (Finset.eq_univ_iff_forall.mpr fun v => hsub (Finset.mem_univ v))
  have hSTcard : S.card + T.card = h := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [add_comm] at h1
    simpa [T, Fintype.card_fin] using h1
  have heS_ge := inducedConnected_edges_ge tail head S hSne hSconn
  have heT_ge := inducedConnected_edges_ge tail head T hTne hTconn
  have hcut_eq : cutCount tail head S + ((internalEdges tail head S).card : ℤ) +
      ((internalEdges tail head T).card : ℤ) = (m : ℤ) := cut_plus_internal_eq tail head S
  have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hTcard_pos : 1 ≤ T.card := Finset.card_pos.mpr hTne
  have hc_le : cutCount tail head S ≤ 2 * (h : ℤ) - 4 := by omega
  set a : ℝ := ((h : ℝ) - 1) / ((h : ℝ) - 2)
  have hh2_pos : (0 : ℝ) < (h : ℝ) - 2 := by
    have h6R : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh6
    linarith
  -- Outward value of u across S
  let dirS : Fin m → ℝ := fun e =>
    if tail e ∈ S ∧ head e ∉ S then u e else if head e ∈ S ∧ tail e ∉ S then -u e else 0
  have hηS_dir : (∑ v ∈ S, (η v : ℝ)) = ∑ e : Fin m, dirS e := by
    simp_rw [hη_eq]
    rw [sum_incMat_mulVec_real]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ht' : tail e ∈ S <;> by_cases hh' : head e ∈ S <;> simp [dirS, ht', hh']
  have hdir_le : ∀ e : Fin m,
      dirS e ≤ (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else a) := by
    intro e
    by_cases ht' : tail e ∈ S <;> by_cases hh' : head e ∈ S
    · simp [dirS, ht', hh']
    · simp only [dirS, ht', hh', not_false_eq_true, and_self, ↓reduceIte, iff_false]
      exact (le_abs_self (u e)).trans (hu_bd e)
    · simp only [dirS, ht', hh', not_false_eq_true, and_self, false_and, ↓reduceIte, iff_true]
      exact (neg_le_abs (u e)).trans (hu_bd e)
    · simp [dirS, ht', hh']
  have hsum_dir_le : (∑ v ∈ S, (η v : ℝ)) ≤ a * (cutCount tail head S : ℝ) := by
    rw [hηS_dir]
    calc ∑ e : Fin m, dirS e
        ≤ ∑ e : Fin m, (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else a) :=
          Finset.sum_le_sum fun e _ => hdir_le e
      _ = a * (cutCount tail head S : ℝ) := by
          simp only [cutCount, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
  have hc_ge : 2 * (h : ℤ) - 4 ≤ cutCount tail head S := by
    have h1 : (cutCount tail head S : ℝ) + 2 ≤ a * (cutCount tail head S : ℝ) := by
      have hvR : ((cutCount tail head S + 2 : ℤ) : ℝ) ≤ ((∑ v ∈ S, η v : ℤ) : ℝ) := by
        exact_mod_cast hviol
      push_cast at hvR
      linarith
    have hmul : ((h : ℝ) - 2) * ((cutCount tail head S : ℝ) + 2) ≤
        ((h : ℝ) - 1) * (cutCount tail head S : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hh2_pos.le
      have ha : ((h : ℝ) - 2) * (a * (cutCount tail head S : ℝ)) =
          ((h : ℝ) - 1) * (cutCount tail head S : ℝ) := by
        simp only [a]; field_simp [hh2_pos.ne']
      linarith
    have hR : 2 * (h : ℝ) - 4 ≤ (cutCount tail head S : ℝ) := by nlinarith
    have hcast : ((2 * (h : ℤ) - 4 : ℤ) : ℝ) ≤ (cutCount tail head S : ℝ) := by push_cast; exact hR
    exact_mod_cast hcast
  have hc_eq : cutCount tail head S = 2 * (h : ℤ) - 4 := le_antisymm hc_le hc_ge
  have heS_eq : (internalEdges tail head S).card = S.card - 1 := by omega
  have hηS_eq : ∑ v ∈ S, η v = 2 * (h : ℤ) - 2 := by
    have h1 : (∑ v ∈ S, (η v : ℝ)) ≤ 2 * (h : ℝ) - 2 := by
      have ha_val : a * (cutCount tail head S : ℝ) = 2 * (h : ℝ) - 2 := by
        rw [hc_eq]
        push_cast
        simp only [a]
        field_simp [hh2_pos.ne']
        ring
      linarith
    have h1Z : ∑ v ∈ S, η v ≤ 2 * (h : ℤ) - 2 := by
      have : ((∑ v ∈ S, η v : ℤ) : ℝ) ≤ ((2 * (h : ℤ) - 2 : ℤ) : ℝ) := by push_cast; exact h1
      exact_mod_cast this
    omega
  -- Every crossing edge attains equality dirS e = a
  have hcross_eq : ∀ e : Fin m,
      (tail e ∈ S ∧ head e ∉ S → u e = a) ∧ (head e ∈ S ∧ tail e ∉ S → u e = -a) := by
    have hsum_eq : ∑ e : Fin m, ((if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else a) - dirS e) = 0 := by
      rw [Finset.sum_sub_distrib, ← hηS_dir]
      have h1 : (∑ e : Fin m, (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else a)) =
          a * (cutCount tail head S : ℝ) := by
        simp only [cutCount, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      have ha_val : a * (cutCount tail head S : ℝ) = 2 * (h : ℝ) - 2 := by
        rw [hc_eq]; push_cast; simp only [a]; field_simp [hh2_pos.ne']; ring
      have hηR : (∑ v ∈ S, (η v : ℝ)) = 2 * (h : ℝ) - 2 := by
        have : ((∑ v ∈ S, η v : ℤ) : ℝ) = ((2 * (h : ℤ) - 2 : ℤ) : ℝ) := by exact_mod_cast hηS_eq
        push_cast at this; exact this
      linarith
    have hall0 : ∀ e ∈ (Finset.univ : Finset (Fin m)),
        (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else a) - dirS e = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ => sub_nonneg.mpr (hdir_le e)).mp hsum_eq
    intro e
    have he0 := hall0 e (Finset.mem_univ e)
    constructor
    · rintro ⟨ht', hh'⟩
      have h1 : (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else a) = a := by simp [ht', hh']
      have h2 : dirS e = u e := by simp [dirS, ht', hh']
      linarith
    · rintro ⟨hh', ht'⟩
      have h1 : (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else a) = a := by simp [ht', hh']
      have h2 : dirS e = -u e := by simp [dirS, ht', hh']
      linarith
  refine ⟨hc_eq, fun w hwS => ?_⟩
  -- Decompose S \ {w} into connected components
  let Sw := S.erase w
  obtain ⟨comps, hK_props, hK_disj, hK_biU, hK_closed⟩ := induced_comp_decomp tail head Sw
  let edgesToW : Finset (Fin h) → Finset (Fin m) := fun K =>
    Finset.univ.filter (fun e : Fin m => (tail e ∈ K ∧ head e = w) ∨ (head e ∈ K ∧ tail e = w))
  -- Every component K has at least 1 edge to w
  have hedgesToW_pos : ∀ K ∈ comps, 1 ≤ (edgesToW K).card := by
    intro K hK
    obtain ⟨hKne, hKsub, _⟩ := hK_props K hK
    obtain ⟨x, hxK⟩ := hKne
    have hxS : x ∈ S := (Finset.mem_erase.mp (hKsub hxK)).2
    have hreach := hSconn x hxS w hwS
    have hfind : ∀ p q : Fin h, Relation.ReflTransGen (InducedAdj tail head S) p q →
        p ∈ K → q ∉ K → ∃ e ∈ edgesToW K, True := by
      intro p q hr
      induction hr with
      | refl => intro h1 h2; exact absurd h1 h2
      | @tail y z _ hadj ih =>
        intro hp hz
        by_cases hyK : y ∈ K
        · have hzS : z ∈ S := hadj.2.1
          have hzw : z = w := by
            by_contra hne
            have hzSw : z ∈ Sw := Finset.mem_erase.mpr ⟨hne, hzS⟩
            rcases hadj.2.2 with ⟨e, ⟨ht', hh'⟩ | ⟨ht', hh'⟩⟩
            · exact hz (hh' ▸ (hK_closed K hK e).1 ⟨ht'.symm ▸ hyK, hh'.symm ▸ hzSw⟩)
            · exact hz (ht' ▸ (hK_closed K hK e).2 ⟨hh'.symm ▸ hyK, ht'.symm ▸ hzSw⟩)
          rcases hadj.2.2 with ⟨e, ⟨ht', hh'⟩ | ⟨ht', hh'⟩⟩
          · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht'.symm ▸ hyK, hh'.trans hzw⟩⟩, trivial⟩
          · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨hh'.symm ▸ hyK, ht'.trans hzw⟩⟩, trivial⟩
        · exact ih hp hyK
    have hw_notK : w ∉ K := fun h => (Finset.mem_erase.mp (hKsub h)).1 rfl
    obtain ⟨e, he, _⟩ := hfind x w hreach hxK hw_notK
    exact Finset.card_pos.mpr ⟨e, he⟩
  -- Partition internalEdges S into ⋃_K internalEdges K and ⋃_K edgesToW K
  have hpart_disj_int : Set.PairwiseDisjoint (comps : Set (Finset (Fin h))) (internalEdges tail head) := by
    intro X hX Y hY hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e heX heY
    exact Finset.disjoint_left.mp (hK_disj hX hY hne)
      (Finset.mem_filter.mp heX).2.1 (Finset.mem_filter.mp heY).2.1
  have hpart_disj_w : Set.PairwiseDisjoint (comps : Set (Finset (Fin h))) edgesToW := by
    intro X hX Y hY hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e heX heY
    have h1 := (Finset.mem_filter.mp heX).2
    have h2 := (Finset.mem_filter.mp heY).2
    rcases h1 with ⟨htX, hhW⟩ | ⟨hhX, htW⟩ <;> rcases h2 with ⟨htY, _⟩ | ⟨hhY, _⟩
    · exact Finset.disjoint_left.mp (hK_disj hX hY hne) htX htY
    · exact (Finset.mem_erase.mp ((hK_props Y hY).2.1 hhY)).1 hhW
    · exact (Finset.mem_erase.mp ((hK_props Y hY).2.1 htY)).1 htW
    · exact Finset.disjoint_left.mp (hK_disj hX hY hne) hhX hhY
  have hdisj_int_w : Disjoint (comps.biUnion (internalEdges tail head)) (comps.biUnion edgesToW) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨X, hX, heX⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨Y, hY, heY⟩ := Finset.mem_biUnion.mp h2
    have ⟨htX, hhX⟩ := (Finset.mem_filter.mp heX).2
    rcases (Finset.mem_filter.mp heY).2 with ⟨_, hhW⟩ | ⟨_, htW⟩
    · exact (Finset.mem_erase.mp ((hK_props X hX).2.1 hhX)).1 hhW
    · exact (Finset.mem_erase.mp ((hK_props X hX).2.1 htX)).1 htW
  have hunion_ES : comps.biUnion (internalEdges tail head) ∪ comps.biUnion edgesToW =
      internalEdges tail head S := by
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, internalEdges, edgesToW, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨K, hK, htK, hhK⟩ | ⟨K, hK, ⟨htK, hhW⟩ | ⟨hhK, htW⟩⟩)
      · exact ⟨(Finset.mem_erase.mp ((hK_props K hK).2.1 htK)).2,
               (Finset.mem_erase.mp ((hK_props K hK).2.1 hhK)).2⟩
      · exact ⟨(Finset.mem_erase.mp ((hK_props K hK).2.1 htK)).2, hhW ▸ hwS⟩
      · exact ⟨htW ▸ hwS, (Finset.mem_erase.mp ((hK_props K hK).2.1 hhK)).2⟩
    · rintro ⟨htS, hhS⟩
      by_cases htw : tail e = w
      · have hhw : head e ≠ w := fun h => hloop e (htw.trans h.symm)
        have hhSw : head e ∈ Sw := Finset.mem_erase.mpr ⟨hhw, hhS⟩
        rw [← hK_biU] at hhSw
        obtain ⟨K, hK, hhK⟩ := Finset.mem_biUnion.mp hhSw
        exact Or.inr ⟨K, hK, Or.inr ⟨hhK, htw⟩⟩
      · by_cases hhw : head e = w
        · have htSw : tail e ∈ Sw := Finset.mem_erase.mpr ⟨htw, htS⟩
          rw [← hK_biU] at htSw
          obtain ⟨K, hK, htK⟩ := Finset.mem_biUnion.mp htSw
          exact Or.inr ⟨K, hK, Or.inl ⟨htK, hhw⟩⟩
        · have htSw : tail e ∈ Sw := Finset.mem_erase.mpr ⟨htw, htS⟩
          have hhSw : head e ∈ Sw := Finset.mem_erase.mpr ⟨hhw, hhS⟩
          rw [← hK_biU] at htSw
          obtain ⟨K, hK, htK⟩ := Finset.mem_biUnion.mp htSw
          exact Or.inl ⟨K, hK, htK, (hK_closed K hK e).1 ⟨htK, hhSw⟩⟩
  have hES_sum : (internalEdges tail head S).card =
      ∑ K ∈ comps, ((internalEdges tail head K).card + (edgesToW K).card) := by
    rw [← hunion_ES, Finset.card_union_of_disjoint hdisj_int_w, Finset.card_biUnion hpart_disj_int,
      Finset.card_biUnion hpart_disj_w, ← Finset.sum_add_distrib]
  have hSw_sum : ∑ K ∈ comps, K.card = S.card - 1 := by
    have h1 := Finset.card_biUnion hK_disj
    rw [hK_biU] at h1
    simpa [Sw, Finset.card_erase_of_mem hwS] using h1.symm
  -- Each term ≥ K.card, while total sum = S.card - 1 = ∑ K.card, so equality holds for every K!
  have hK_ge : ∀ K ∈ comps, K.card ≤ (internalEdges tail head K).card + (edgesToW K).card := by
    intro K hK
    have ⟨hKne, _, hKconn⟩ := hK_props K hK
    have h1 := inducedConnected_edges_ge tail head K hKne hKconn
    have h2 := hedgesToW_pos K hK
    have h3 : 1 ≤ K.card := Finset.card_pos.mpr hKne
    omega
  have hK_exact : ∀ K ∈ comps, (internalEdges tail head K).card = K.card - 1 ∧ (edgesToW K).card = 1 := by
    have hall_eq : ∀ K ∈ comps, (internalEdges tail head K).card + (edgesToW K).card = K.card := by
      have htot : ∑ K ∈ comps, ((internalEdges tail head K).card + (edgesToW K).card) =
          ∑ K ∈ comps, K.card := by rw [← hES_sum, heS_eq, hSw_sum]
      intro K hK
      by_contra hne
      have hgt : K.card < (internalEdges tail head K).card + (edgesToW K).card :=
        lt_of_le_of_ne (hK_ge K hK) (Ne.symm hne)
      have hlt := Finset.sum_lt_sum hK_ge ⟨K, hK, hgt⟩
      omega
    intro K hK
    have h1 := inducedConnected_edges_ge tail head K (hK_props K hK).1 (hK_props K hK).2.2
    have h2 := hedgesToW_pos K hK
    have h3 := hall_eq K hK
    have h4 : 1 ≤ K.card := Finset.card_pos.mpr (hK_props K hK).1
    omega
  -- Compute η(K) = b_K + 1 for every K ∈ comps
  let crossK : Finset (Fin h) → ℤ := fun K =>
    ∑ e : Fin m, if (tail e ∈ K ∧ head e ∉ S) ∨ (head e ∈ K ∧ tail e ∉ S) then 1 else 0
  have hηK : ∀ K ∈ comps, ∑ v ∈ K, η v = crossK K + 1 := by
    intro K hK
    obtain ⟨hKne, hKsubSw, _⟩ := hK_props K hK
    have hKsubS : K ⊆ S := fun x hx => (Finset.mem_erase.mp (hKsubSw hx)).2
    have ⟨heK_eq, hKw_eq⟩ := hK_exact K hK
    obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hKw_eq
    have he0_mem : e0 ∈ edgesToW K := he0_eq ▸ Finset.mem_singleton_self e0
    -- Every edge crossing K is either e0 (to w) or in crossK K (to T)
    have hcutK_eq : cutCount tail head K = crossK K + 1 := by
      have h1 : ∀ e : Fin m,
          (if tail e ∈ K ↔ head e ∈ K then (0 : ℤ) else 1) =
            (if (tail e ∈ K ∧ head e ∉ S) ∨ (head e ∈ K ∧ tail e ∉ S) then 1 else 0) +
            (if e = e0 then 1 else 0) := by
        intro e
        have he_in_w : e ∈ edgesToW K ↔ e = e0 := by rw [he0_eq, Finset.mem_singleton]
        by_cases htK : tail e ∈ K <;> by_cases hhK : head e ∈ K
        · have htS := hKsubS htK; have hhS := hKsubS hhK
          have hne0 : e ≠ e0 := by
            intro h; subst h
            rcases (Finset.mem_filter.mp he0_mem).2 with ⟨_, hhw⟩ | ⟨_, htw⟩
            · exact (Finset.mem_erase.mp (hKsubSw hhK)).1 hhw
            · exact (Finset.mem_erase.mp (hKsubSw htK)).1 htw
          simp [htK, hhK, htS, hhS, hne0]
        · by_cases hhS : head e ∈ S
          · have hhw : head e = w := by
              by_contra hne
              exact hhK ((hK_closed K hK e).1 ⟨htK, Finset.mem_erase.mpr ⟨hne, hhS⟩⟩)
            have he0' : e = e0 := he_in_w.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨htK, hhw⟩⟩)
            rw [if_pos he0']
            simp [htK, hhK, hhS, hKsubS htK]
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨_, hhw⟩ | ⟨hhK', _⟩
              · exact hhS (hhw ▸ hwS)
              · exact hhK hhK'
            simp [htK, hhK, hhS, hne0]
        · by_cases htS : tail e ∈ S
          · have htw : tail e = w := by
              by_contra hne
              exact htK ((hK_closed K hK e).2 ⟨hhK, Finset.mem_erase.mpr ⟨hne, htS⟩⟩)
            have he0' : e = e0 := he_in_w.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨hhK, htw⟩⟩)
            rw [if_pos he0']
            simp [htK, hhK, htS, hKsubS hhK]
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨_, htw⟩
              · exact htK htK'
              · exact htS (htw ▸ hwS)
            simp [htK, hhK, htS, hne0]
        · have hne0 : e ≠ e0 := by
            intro h; subst h
            rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨hhK', _⟩
            · exact htK htK'
            · exact hhK hhK'
          simp [htK, hhK, hne0]
      unfold cutCount crossK
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp
    -- Bound 2 ≤ crossK K ≤ 2h - 6 using min degree 3 on K and on S \ K
    have hbK_ge2 : 2 ≤ crossK K := by
      have hhand := cutCount_handshaking tail head hloop K
      have hdeg : 3 * (K.card : ℤ) ≤ ∑ v ∈ K, cutCount tail head {v} := by
        calc 3 * (K.card : ℤ) = ∑ _v ∈ K, (3 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ v ∈ K, cutCount tail head {v} := Finset.sum_le_sum fun v _ => tight_min_deg ht v
      have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
      omega
    have hbK_le : crossK K ≤ 2 * (h : ℤ) - 6 := by
      let R := S \ K
      have hRne : R.Nonempty := ⟨w, Finset.mem_sdiff.mpr ⟨hwS, fun h => (Finset.mem_erase.mp (hKsubSw h)).1 rfl⟩⟩
      have hRcard : R.card + K.card = S.card := Finset.card_sdiff_add_card_eq_card hKsubS
      have hRpos : 1 ≤ R.card := Finset.card_pos.mpr hRne
      have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
      -- Count edges inside R: internalEdges S = internalEdges K ⊔ internalEdges R ⊔ {e0}
      have heR_le : (internalEdges tail head R).card + (internalEdges tail head K).card + 1 ≤
          (internalEdges tail head S).card := by
        have hdisj1 : Disjoint (internalEdges tail head R) (internalEdges tail head K) := by
          rw [Finset.disjoint_left]
          intro e heR heK
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp heR).2.1).2 (Finset.mem_filter.mp heK).2.1
        have he0_notR : e0 ∉ internalEdges tail head R := by
          intro h
          have ⟨htR, hhR⟩ := (Finset.mem_filter.mp h).2
          rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨hhK', _⟩
          · exact (Finset.mem_sdiff.mp htR).2 htK'
          · exact (Finset.mem_sdiff.mp hhR).2 hhK'
        have he0_notK : e0 ∉ internalEdges tail head K := by
          intro h
          have ⟨htK', hhK'⟩ := (Finset.mem_filter.mp h).2
          rcases (Finset.mem_filter.mp he0_mem).2 with ⟨_, hhw⟩ | ⟨_, htw⟩
          · exact (Finset.mem_erase.mp (hKsubSw hhK')).1 hhw
          · exact (Finset.mem_erase.mp (hKsubSw htK')).1 htw
        have hsub : insert e0 (internalEdges tail head R ∪ internalEdges tail head K) ⊆
            internalEdges tail head S := by
          intro e he
          rw [Finset.mem_insert, Finset.mem_union] at he
          rcases he with rfl | heR | heK
          · rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', hhw⟩ | ⟨hhK', htw⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKsubS htK', hhw ▸ hwS⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw ▸ hwS, hKsubS hhK'⟩
          · have ⟨htR, hhR⟩ := (Finset.mem_filter.mp heR).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp htR).1,
              (Finset.mem_sdiff.mp hhR).1⟩
          · have ⟨htK', hhK'⟩ := (Finset.mem_filter.mp heK).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKsubS htK', hKsubS hhK'⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [he0_notR, he0_notK]),
            Finset.card_union_of_disjoint hdisj1] at hcard
        omega
      -- cutCount R = (cutCount S - crossK K) + 1
      have hcutR_eq : cutCount tail head R + crossK K = cutCount tail head S + 1 := by
        have h1 : ∀ e : Fin m,
            (if tail e ∈ R ↔ head e ∈ R then (0 : ℤ) else 1) +
            (if (tail e ∈ K ∧ head e ∉ S) ∨ (head e ∈ K ∧ tail e ∉ S) then 1 else 0) =
            (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) + (if e = e0 then 1 else 0) := by
          intro e
          have he_in_w : e ∈ edgesToW K ↔ e = e0 := by rw [he0_eq, Finset.mem_singleton]
          by_cases htS : tail e ∈ S <;> by_cases hhS : head e ∈ S <;>
            by_cases htK : tail e ∈ K <;> by_cases hhK : head e ∈ K
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨_, hhw⟩ | ⟨_, htw⟩
              · exact (Finset.mem_erase.mp (hKsubSw hhK)).1 hhw
              · exact (Finset.mem_erase.mp (hKsubSw htK)).1 htw
            simp [R, htS, hhS, htK, hhK, hne0]
          · have hhw : head e = w := by
              by_contra hne
              exact hhK ((hK_closed K hK e).1 ⟨htK, Finset.mem_erase.mpr ⟨hne, hhS⟩⟩)
            have he0' : e = e0 := he_in_w.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨htK, hhw⟩⟩)
            rw [if_pos he0']
            simp [R, htS, hhS, htK, hhK]
          · have htw : tail e = w := by
              by_contra hne
              exact htK ((hK_closed K hK e).2 ⟨hhK, Finset.mem_erase.mpr ⟨hne, htS⟩⟩)
            have he0' : e = e0 := he_in_w.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨hhK, htw⟩⟩)
            rw [if_pos he0']
            simp [R, htS, hhS, htK, hhK]
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨hhK', _⟩
              · exact htK htK'
              · exact hhK hhK'
            simp [R, htS, hhS, htK, hhK, hne0]
          · exact absurd (hKsubS hhK) hhS
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨_, hhw⟩ | ⟨hhK', _⟩
              · exact hhS (hhw ▸ hwS)
              · exact hhK hhK'
            simp [R, htS, hhS, htK, hhK, hne0]
          · exact absurd (hKsubS hhK) hhS
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨hhK', _⟩
              · exact htK htK'
              · exact hhK hhK'
            simp [R, htS, hhS, htK, hhK, hne0]
          · exact absurd (hKsubS htK) htS
          · exact absurd (hKsubS htK) htS
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨_, htw⟩
              · exact htK htK'
              · exact htS (htw ▸ hwS)
            simp [R, htS, hhS, htK, hhK, hne0]
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨hhK', _⟩
              · exact htK htK'
              · exact hhK hhK'
            simp [R, htS, hhS, htK, hhK, hne0]
          · exact absurd (hKsubS htK) htS
          · exact absurd (hKsubS htK) htS
          · exact absurd (hKsubS hhK) hhS
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨hhK', _⟩
              · exact htK htK'
              · exact hhK hhK'
            simp [R, htS, hhS, htK, hhK, hne0]
        unfold cutCount crossK
        rw [← Finset.sum_add_distrib]
        simp_rw [h1]
        rw [Finset.sum_add_distrib]
        simp
      have hhand := cutCount_handshaking tail head hloop R
      have hdeg : 3 * (R.card : ℤ) ≤ ∑ v ∈ R, cutCount tail head {v} := by
        calc 3 * (R.card : ℤ) = ∑ _v ∈ R, (3 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ v ∈ R, cutCount tail head {v} := Finset.sum_le_sum fun v _ => tight_min_deg ht v
      omega
    -- Now evaluate ∑_{v ∈ K} η v = a * crossK K ± u e0 ∈ [a*(b-1), a*(b+1)]
    have hηK_val : ∃ val : ℝ, |val| ≤ a ∧ (∑ v ∈ K, (η v : ℝ)) = a * (crossK K : ℝ) + val := by
      let val : ℝ := (if tail e0 ∈ K then u e0 else 0) - (if head e0 ∈ K then u e0 else 0)
      have hval_le : |val| ≤ a := by
        have hu0 := hu_bd e0
        by_cases htK : tail e0 ∈ K <;> by_cases hhK : head e0 ∈ K
        · simp [val, htK, hhK]; exact le_trans (abs_nonneg _) hu0
        · simp only [val, htK, hhK, ↓reduceIte, sub_zero]; exact hu0
        · simp only [val, htK, hhK, ↓reduceIte, zero_sub, abs_neg]; exact hu0
        · simp [val, htK, hhK]; exact le_trans (abs_nonneg _) hu0
      refine ⟨val, hval_le, ?_⟩
      simp_rw [hη_eq]
      rw [sum_incMat_mulVec_real]
      have hsum_term : ∀ e : Fin m,
          ((if tail e ∈ K then u e else 0) - (if head e ∈ K then u e else 0)) =
            (if (tail e ∈ K ∧ head e ∉ S) ∨ (head e ∈ K ∧ tail e ∉ S) then a else 0) +
            (if e = e0 then val else 0) := by
        intro e
        have he_in_w : e ∈ edgesToW K ↔ e = e0 := by rw [he0_eq, Finset.mem_singleton]
        by_cases htK : tail e ∈ K <;> by_cases hhK : head e ∈ K
        · have htS := hKsubS htK; have hhS := hKsubS hhK
          have hne0 : e ≠ e0 := by
            intro h; subst h
            rcases (Finset.mem_filter.mp he0_mem).2 with ⟨_, hhw⟩ | ⟨_, htw⟩
            · exact (Finset.mem_erase.mp (hKsubSw hhK)).1 hhw
            · exact (Finset.mem_erase.mp (hKsubSw htK)).1 htw
          simp [htK, hhK, htS, hhS, hne0]
        · by_cases hhS : head e ∈ S
          · have hhw : head e = w := by
              by_contra hne
              exact hhK ((hK_closed K hK e).1 ⟨htK, Finset.mem_erase.mpr ⟨hne, hhS⟩⟩)
            have he0' : e = e0 := he_in_w.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨htK, hhw⟩⟩)
            subst he0'
            simp [val, htK, hhK, hhS, hKsubS htK]
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨_, hhw⟩ | ⟨hhK', _⟩
              · exact hhS (hhw ▸ hwS)
              · exact hhK hhK'
            have hue := (hcross_eq e).1 ⟨hKsubS htK, hhS⟩
            simp [htK, hhK, hhS, hne0, hue]
        · by_cases htS : tail e ∈ S
          · have htw : tail e = w := by
              by_contra hne
              exact htK ((hK_closed K hK e).2 ⟨hhK, Finset.mem_erase.mpr ⟨hne, htS⟩⟩)
            have he0' : e = e0 := he_in_w.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨hhK, htw⟩⟩)
            subst he0'
            simp [val, htK, hhK, htS, hKsubS hhK]
          · have hne0 : e ≠ e0 := by
              intro h; subst h
              rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨_, htw⟩
              · exact htK htK'
              · exact htS (htw ▸ hwS)
            have hue := (hcross_eq e).2 ⟨hKsubS hhK, htS⟩
            simp [htK, hhK, htS, hne0, hue]
        · have hne0 : e ≠ e0 := by
            intro h; subst h
            rcases (Finset.mem_filter.mp he0_mem).2 with ⟨htK', _⟩ | ⟨hhK', _⟩
            · exact htK htK'
            · exact hhK hhK'
          simp [htK, hhK, hne0]
      simp_rw [hsum_term]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, crossK, Int.cast_sum,
        Int.cast_ite, Int.cast_one, Int.cast_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    obtain ⟨val, hval_le, hηK_real⟩ := hηK_val
    have hval_bounds := abs_le.mp hval_le
    have hbK_ge2R : (2 : ℝ) ≤ (crossK K : ℝ) := by exact_mod_cast hbK_ge2
    have hbK_leR : (crossK K : ℝ) ≤ 2 * (h : ℝ) - 6 := by
      have : ((crossK K : ℤ) : ℝ) ≤ ((2 * (h : ℤ) - 6 : ℤ) : ℝ) := by exact_mod_cast hbK_le
      push_cast at this; exact this
    have ha_eq : a = 1 + 1 / ((h : ℝ) - 2) := by
      simp only [a]; field_simp [hh2_pos.ne']; ring
    have hgt : (crossK K : ℝ) - 1 < (∑ v ∈ K, (η v : ℝ)) := by
      have h1 : (crossK K : ℝ) - 1 < a * ((crossK K : ℝ) - 1) := by
        rw [ha_eq]
        have hpos : 0 < ((crossK K : ℝ) - 1) / ((h : ℝ) - 2) := div_pos (by linarith) hh2_pos
        linarith [show (1 + 1 / ((h : ℝ) - 2)) * ((crossK K : ℝ) - 1) =
          ((crossK K : ℝ) - 1) + ((crossK K : ℝ) - 1) / ((h : ℝ) - 2) by ring]
      linarith
    have hlt : (∑ v ∈ K, (η v : ℝ)) < (crossK K : ℝ) + 3 := by
      have h1 : a * ((crossK K : ℝ) + 1) < (crossK K : ℝ) + 3 := by
        rw [ha_eq]
        have hlt2 : ((crossK K : ℝ) + 1) / ((h : ℝ) - 2) < 2 := by
          rw [div_lt_iff₀ hh2_pos]; linarith
        linarith [show (1 + 1 / ((h : ℝ) - 2)) * ((crossK K : ℝ) + 1) =
          ((crossK K : ℝ) + 1) + ((crossK K : ℝ) + 1) / ((h : ℝ) - 2) by ring]
      linarith
    have hgtZ : crossK K - 1 < ∑ v ∈ K, η v := by
      have : ((crossK K - 1 : ℤ) : ℝ) < ((∑ v ∈ K, η v : ℤ) : ℝ) := by push_cast; exact hgt
      exact_mod_cast this
    have hltZ : ∑ v ∈ K, η v < crossK K + 3 := by
      have : ((∑ v ∈ K, η v : ℤ) : ℝ) < ((crossK K + 3 : ℤ) : ℝ) := by push_cast; exact hlt
      exact_mod_cast this
    have hparK := hη_par K
    rw [hcutK_eq] at hparK
    omega
  -- Sum η(K) over K ∈ comps and subtract from η(S) = 2h - 2
  dsimp only
  set dC : ℤ := ∑ e : Fin m, if (tail e = w ∧ head e ∉ S) ∨ (head e = w ∧ tail e ∉ S) then 1 else 0
  set dS : ℤ := ∑ e ∈ internalEdges tail head S, if tail e = w ∨ head e = w then 1 else 0
  have hsum_η_Sw : ∑ v ∈ Sw, η v = ∑ K ∈ comps, (crossK K + 1) := by
    rw [← hK_biU, Finset.sum_biUnion hK_disj]
    exact Finset.sum_congr rfl fun K hK => hηK K hK
  have hsum_η_split : η w + ∑ v ∈ Sw, η v = 2 * (h : ℤ) - 2 := by
    rw [Finset.add_sum_erase S η hwS, hηS_eq]
  have hsum_cross : dC + ∑ K ∈ comps, crossK K = cutCount tail head S := by
    unfold crossK cutCount
    rw [Finset.sum_comm]
    dsimp only [dC]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases htS : tail e ∈ S <;> by_cases hhS : head e ∈ S
    · simp only [htS, hhS, not_true_eq_false, and_false, or_self, ↓reduceIte, iff_self, zero_add]
      refine Finset.sum_eq_zero fun K _ => by simp
    · by_cases htw : tail e = w
      · have h1 : (if (tail e = w ∧ head e ∉ S) ∨ (head e = w ∧ tail e ∉ S) then (1 : ℤ) else 0) = 1 := by
          simp [htw, hhS]
        have h2 : (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) = 1 := by simp [htS, hhS]
        have hrest : ∑ K ∈ comps, (if (tail e ∈ K ∧ head e ∉ S) ∨ (head e ∈ K ∧ tail e ∉ S) then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun K hK => ?_
          have hw_notK : w ∉ K := fun h => (Finset.mem_erase.mp ((hK_props K hK).2.1 h)).1 rfl
          simp [htw, hw_notK, hwS]
        rw [h1, h2, hrest, add_zero]
      · have htSw : tail e ∈ Sw := Finset.mem_erase.mpr ⟨htw, htS⟩
        rw [← hK_biU] at htSw
        obtain ⟨K0, hK0, htK0⟩ := Finset.mem_biUnion.mp htSw
        dsimp only [id_eq] at htK0
        have h1 : (if (tail e = w ∧ head e ∉ S) ∨ (head e = w ∧ tail e ∉ S) then (1 : ℤ) else 0) = 0 := by
          simp [htw, htS]
        have h2 : (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) = 1 := by simp [htS, hhS]
        rw [h1, h2, zero_add, Finset.sum_eq_single K0]
        · simp [htK0, hhS]
        · intro K hK hKne
          have htnotK : tail e ∉ K := fun h => Finset.disjoint_left.mp (hK_disj hK hK0 hKne) h htK0
          simp [htnotK, htS]
        · intro h; exact absurd hK0 h
    · by_cases hhw : head e = w
      · have h1 : (if (tail e = w ∧ head e ∉ S) ∨ (head e = w ∧ tail e ∉ S) then (1 : ℤ) else 0) = 1 := by
          simp [hhw, htS]
        have h2 : (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) = 1 := by simp [htS, hhS]
        have hrest : ∑ K ∈ comps, (if (tail e ∈ K ∧ head e ∉ S) ∨ (head e ∈ K ∧ tail e ∉ S) then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun K hK => ?_
          have hw_notK : w ∉ K := fun h => (Finset.mem_erase.mp ((hK_props K hK).2.1 h)).1 rfl
          simp [hhw, hw_notK, hwS]
        rw [h1, h2, hrest, add_zero]
      · have hhSw : head e ∈ Sw := Finset.mem_erase.mpr ⟨hhw, hhS⟩
        rw [← hK_biU] at hhSw
        obtain ⟨K0, hK0, hhK0⟩ := Finset.mem_biUnion.mp hhSw
        dsimp only [id_eq] at hhK0
        have h1 : (if (tail e = w ∧ head e ∉ S) ∨ (head e = w ∧ tail e ∉ S) then (1 : ℤ) else 0) = 0 := by
          simp [hhw, hhS]
        have h2 : (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) = 1 := by simp [htS, hhS]
        rw [h1, h2, zero_add, Finset.sum_eq_single K0]
        · simp [hhK0, htS]
        · intro K hK hKne
          have hhnotK : head e ∉ K := fun h => Finset.disjoint_left.mp (hK_disj hK hK0 hKne) h hhK0
          simp [hhnotK, hhS]
        · intro h; exact absurd hK0 h
    · have h1 : (if (tail e = w ∧ head e ∉ S) ∨ (head e = w ∧ tail e ∉ S) then (1 : ℤ) else 0) = 0 := by
        have htw : tail e ≠ w := fun h => htS (h ▸ hwS)
        have hhw : head e ≠ w := fun h => hhS (h ▸ hwS)
        simp [htw, hhw]
      have h2 : (if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) = 0 := by simp [htS, hhS]
      rw [h1, h2, zero_add]
      refine Finset.sum_eq_zero fun K hK => ?_
      have htnotK : tail e ∉ K := fun h => htS (Finset.mem_erase.mp ((hK_props K hK).2.1 h)).2
      have hhnotK : head e ∉ K := fun h => hhS (Finset.mem_erase.mp ((hK_props K hK).2.1 h)).2
      simp [htnotK, hhnotK]
  have hdS_eq : dS = (comps.card : ℤ) := by
    have hset : (internalEdges tail head S).filter (fun e => tail e = w ∨ head e = w) =
        comps.biUnion edgesToW := by
      ext e
      simp only [Finset.mem_filter, internalEdges, Finset.mem_univ, true_and, Finset.mem_biUnion,
        edgesToW]
      constructor
      · rintro ⟨⟨htS, hhS⟩, htw | hhw⟩
        · have hhw : head e ≠ w := fun h => hloop e (htw.trans h.symm)
          have hhSw : head e ∈ Sw := Finset.mem_erase.mpr ⟨hhw, hhS⟩
          rw [← hK_biU] at hhSw
          obtain ⟨K, hK, hhK⟩ := Finset.mem_biUnion.mp hhSw
          exact ⟨K, hK, Or.inr ⟨hhK, htw⟩⟩
        · have htw : tail e ≠ w := fun h => hloop e (h.trans hhw.symm)
          have htSw : tail e ∈ Sw := Finset.mem_erase.mpr ⟨htw, htS⟩
          rw [← hK_biU] at htSw
          obtain ⟨K, hK, htK⟩ := Finset.mem_biUnion.mp htSw
          exact ⟨K, hK, Or.inl ⟨htK, hhw⟩⟩
      · rintro ⟨K, hK, ⟨htK, hhw⟩ | ⟨hhK, htw⟩⟩
        · exact ⟨⟨(Finset.mem_erase.mp ((hK_props K hK).2.1 htK)).2, hhw ▸ hwS⟩, Or.inr hhw⟩
        · exact ⟨⟨htw ▸ hwS, (Finset.mem_erase.mp ((hK_props K hK).2.1 hhK)).2⟩, Or.inl htw⟩
    have hcard : ((internalEdges tail head S).filter (fun e => tail e = w ∨ head e = w)).card =
        comps.card := by
      rw [hset, Finset.card_biUnion hpart_disj_w]
      calc ∑ K ∈ comps, (edgesToW K).card = ∑ _K ∈ comps, 1 :=
            Finset.sum_congr rfl fun K hK => (hK_exact K hK).2
        _ = comps.card := by simp
    have hdS_card : dS = (((internalEdges tail head S).filter (fun e => tail e = w ∨ head e = w)).card : ℤ) := by
      simp only [dS, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hdS_card, hcard]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_η_Sw
  omega

private lemma tight_degree_five {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) (hh6 : 6 ≤ h) (v : Fin h)
    (hv_deg : cutCount tail head {v} = 5)
    (β : Fin h → ZMod 3) (hβ : ∑ w, β w = 0) (hβv : β v = 0) :
    RealizesBoundary tail head β := by
  classical
  by_contra hno
  have ⟨hh, hloop, hsimp, hm, hsp⟩ := ht
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hh2_pos : (0 : ℝ) < (h : ℝ) - 2 := by
    have h6R : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh6
    linarith
  have hm_eqR : (m : ℝ) = 3 * ((h : ℝ) - 2) := by
    have : (m : ℝ) + 6 = 3 * (h : ℝ) := by exact_mod_cast hm
    linarith
  set a : ℝ := ((h : ℝ) - 1) / ((h : ℝ) - 2)
  let p0 : Fin m → ℝ := fun _ => a / 3
  let incV : Fin m → Prop := fun e => tail e = v ∨ head e = v
  let Δ : Fin m → ℝ := fun e => (if incV e then (1 : ℝ) else 0) - 5 / (m : ℝ)
  have hincV_card : (Finset.univ.filter incV).card = 5 := by
    have h1 : cutCount tail head {v} = ((Finset.univ.filter incV).card : ℤ) := by
      unfold cutCount
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne := hloop e
      simp only [Finset.mem_singleton, Nat.cast_one]
      by_cases h1' : tail e = v <;> by_cases h2' : head e = v
      · exfalso; exact hne (h1'.trans h2'.symm)
      · simp [h1', h2']
      · simp [h1', h2']
      · simp [h1', h2']
    omega
  have hΔ_sum : ∑ e : Fin m, Δ e = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, hincV_card, nsmul_eq_mul, mul_one]
    field_simp [hmR.ne']
    ring
  have hp0_sum : ∑ e : Fin m, p0 e = (h : ℝ) - 1 := by
    simp only [p0, a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm_eqR]
    field_simp [hh2_pos.ne']
  -- For every k : ℕ, t_k = 1 / (6 * (h - 2) * (k + 1)) gives a valid perturbation p^t
  let tseq : ℕ → ℝ := fun k => 1 / (6 * ((h : ℝ) - 2) * ((k : ℝ) + 1))
  have htseq_pos : ∀ k, 0 < tseq k := fun k => by positivity
  have htseq_le : ∀ k, tseq k ≤ 1 / (6 * ((h : ℝ) - 2)) := fun k => by
    simp only [tseq]
    apply one_div_le_one_div_of_le (by positivity)
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hpt_valid : ∀ k : ℕ,
      let pt : Fin m → ℝ := fun e => p0 e + tseq k * Δ e
      (∀ e, 0 < pt e) ∧ (∀ e, pt e < 1) ∧ (∑ e, pt e = (h : ℝ) - 1) ∧
      (∀ X : Finset (Fin h), X.Nonempty → ∑ e ∈ internalEdges tail head X, pt e ≤ (X.card : ℝ) - 1) := by
    intro k pt
    have ht0 := htseq_pos k
    have htle := htseq_le k
    have hh6R : (6 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh6
    have hp0_ge : (1 / 3 : ℝ) ≤ a / 3 := by
      have : (1 : ℝ) ≤ a := by simp only [a]; rw [one_le_div hh2_pos]; linarith
      linarith
    have hp0_le : a / 3 ≤ 5 / 12 := by
      have : a ≤ 5 / 4 := by simp only [a]; rw [div_le_iff₀ hh2_pos]; linarith
      linarith
    have hΔ_ge : ∀ e, -(1 : ℝ) ≤ Δ e := by
      intro e
      have : 5 / (m : ℝ) ≤ 1 := by rw [div_le_one hmR]; linarith [hm_eqR]
      simp only [Δ]; split_ifs <;> linarith
    have hΔ_le : ∀ e, Δ e ≤ 1 := by
      intro e
      have : 0 ≤ 5 / (m : ℝ) := by positivity
      simp only [Δ]; split_ifs <;> linarith
    have htle1 : tseq k ≤ 1 / 24 := by
      refine htle.trans ?_
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e; simp only [pt, p0]; nlinarith [hΔ_ge e]
    · intro e; simp only [pt, p0]; nlinarith [hΔ_le e]
    · simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp0_sum, hΔ_sum, mul_zero, add_zero]
    · intro X hXne
      by_cases hX1 : X.card = 1
      · have h0 : internalEdges tail head X = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hX1
          rw [hx, Finset.mem_singleton] at h1 h2
          exact hloop e (h1.trans h2.symm)
        rw [h0, Finset.sum_empty, hX1]; simp
      · by_cases hXu : X = Finset.univ
        · subst hXu
          have heu : internalEdges tail head Finset.univ = Finset.univ := by
            ext e; simp [internalEdges]
          rw [heu, Finset.card_univ, Fintype.card_fin]
          simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp0_sum, hΔ_sum, mul_zero, add_zero]
          exact le_rfl
        · have hXlt : X.card < h := by
            have hle : X.card ≤ h := by simpa using Finset.card_le_univ X
            have hne : X.card ≠ h := fun heq => hXu (Finset.eq_univ_of_card X (by simpa using heq))
            omega
          have hXge2 : 2 ≤ X.card := by have := Finset.card_pos.mpr hXne; omega
          -- Bound p0(E(X)) ≤ (|X| - 1) - 1/(h - 2)
          have hp0_X : ∑ e ∈ internalEdges tail head X, p0 e ≤
              ((X.card : ℝ) - 1) - 1 / ((h : ℝ) - 2) := by
            simp only [p0, Finset.sum_const, nsmul_eq_mul]
            by_cases hX2 : X.card = 2
            · have hc2 := isSimple_internal_le_choose2 tail head hloop hsimp X
              rw [hX2] at hc2
              have he1 : ((internalEdges tail head X).card : ℝ) ≤ 1 := by exact_mod_cast (show (internalEdges tail head X).card ≤ 1 by omega)
              rw [hX2]
              have ha_pos : 0 ≤ a / 3 := by positivity
              have hstep : ((internalEdges tail head X).card : ℝ) * (a / 3) ≤ 1 * (a / 3) :=
                mul_le_mul_of_nonneg_right he1 ha_pos
              have hcomp : a / 3 ≤ 1 - 1 / ((h : ℝ) - 2) := by
                simp only [a]; rw [div_div, le_sub_iff_add_le]
                field_simp [hh2_pos.ne']
                linarith
              push_cast; linarith
            · have hX3 : 3 ≤ X.card := by omega
              have hspX := hsp X hX3
              have heR : ((internalEdges tail head X).card : ℝ) ≤ 3 * (X.card : ℝ) - 6 := by
                have : ((internalEdges tail head X).card : ℝ) ≤ ((3 * X.card - 6 : ℕ) : ℝ) := by
                  exact_mod_cast hspX
                rw [Nat.cast_sub (by omega : 6 ≤ 3 * X.card)] at this
                push_cast at this; exact this
              have ha_pos : 0 ≤ a / 3 := by positivity
              have hstep : ((internalEdges tail head X).card : ℝ) * (a / 3) ≤ (3 * (X.card : ℝ) - 6) * (a / 3) :=
                mul_le_mul_of_nonneg_right heR ha_pos
              have hXltR : (X.card : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hXlt
              have hcalc : (3 * (X.card : ℝ) - 6) * (a / 3) =
                  ((X.card : ℝ) - 1) - ((h : ℝ) - (X.card : ℝ)) / ((h : ℝ) - 2) := by
                simp only [a]; field_simp [hh2_pos.ne']; ring
              have hdiv : 1 / ((h : ℝ) - 2) ≤ ((h : ℝ) - (X.card : ℝ)) / ((h : ℝ) - 2) :=
                div_le_div_of_nonneg_right (by linarith) hh2_pos.le
              linarith
          -- Bound Δ(E(X)) ≤ 5
          have hΔ_X : ∑ e ∈ internalEdges tail head X, Δ e ≤ 5 := by
            calc ∑ e ∈ internalEdges tail head X, Δ e
                ≤ ∑ e ∈ internalEdges tail head X, (if incV e then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum fun e _ => by simp only [Δ]; linarith [show (0 : ℝ) ≤ 5 / (m : ℝ) by positivity]
              _ ≤ ∑ e : Fin m, (if incV e then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by split_ifs <;> norm_num
              _ = 5 := by
                  rw [← Finset.sum_filter]
                  simp [hincV_card]
          simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hprod : tseq k * ∑ e ∈ internalEdges tail head X, Δ e ≤ 5 / (6 * ((h : ℝ) - 2)) := by
            calc tseq k * ∑ e ∈ internalEdges tail head X, Δ e
                ≤ tseq k * 5 := mul_le_mul_of_nonneg_left hΔ_X ht0.le
              _ ≤ (1 / (6 * ((h : ℝ) - 2))) * 5 := mul_le_mul_of_nonneg_right htle (by norm_num)
              _ = 5 / (6 * ((h : ℝ) - 2)) := by ring
          have h56 : 5 / (6 * ((h : ℝ) - 2)) ≤ 1 / ((h : ℝ) - 2) := by
            rw [div_le_div_iff₀ (by positivity) hh2_pos]; linarith
          linarith
  -- For each k, obtain u_k, η_k and a violated bond S_k
  have hex_k : ∀ k : ℕ, ∃ (u : Fin m → ℝ) (η : Fin h → ℤ) (S : Finset (Fin h)),
      (∀ e, |u e| ≤ 3 * (p0 e + tseq k * Δ e)) ∧
      (∀ w, (η w : ℝ) = ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ u) w) ∧
      (∑ w, η w) = 0 ∧
      (∀ w, ((η w : ℤ) : ZMod 3) = β w) ∧
      (∀ A, ((∑ w ∈ A, η w) - cutCount tail head A) % 2 = 0) ∧
      IsBond tail head S ∧ cutCount tail head S + 2 ≤ ∑ w ∈ S, η w := by
    intro k
    obtain ⟨hp0k, hp1k, hpsumk, hpXk⟩ := hpt_valid k
    obtain ⟨u, η, hub, hηeq, hηsum, hηmod, hηpar⟩ :=
      coordinate_boundary_approx (by omega : 2 ≤ h) tail head (tight_connected ht)
        (fun e => p0 e + tseq k * Δ e) hp0k hp1k hpsumk hpXk β hβ
    have hviol : ∃ S, IsBond tail head S ∧ cutCount tail head S < ∑ w ∈ S, η w := by
      by_contra! hok
      obtain ⟨f, hf_sgn, hf_eq⟩ :=
        oriented_of_bonds tail head hloop (tight_connected ht) η hηsum hηpar hok
      exact hno ⟨f, hf_sgn, fun w => by rw [hf_eq, hηmod w]⟩
    obtain ⟨S, hSbond, hSlt⟩ := hviol
    have hparS := hηpar S
    exact ⟨u, η, S, hub, hηeq, hηsum, hηmod, hηpar, hSbond, by omega⟩
  choose uk ηk Sk huk_bd hηk_eq hηk_sum hηk_mod hηk_par hSk_bond hSk_viol using hex_k
  -- Bound ηk uniformly so (ηk, Sk) takes values in a finite type
  have huk_le3 : ∀ k e, |uk k e| ≤ 3 := by
    intro k e
    have h1 := huk_bd k e
    have h2 := (hpt_valid k).2.1 e
    linarith
  have hηk_bd : ∀ k w, |ηk k w| ≤ 3 * (m : ℤ) := by
    intro k w
    have hR : |(ηk k w : ℝ)| ≤ 3 * (m : ℝ) := by
      rw [hηk_eq k w]
      simp only [incMat, Matrix.mulVec, Matrix.map_apply, dotProduct, Int.cast_sub, Int.cast_ite,
        Int.cast_one, Int.cast_zero]
      calc |∑ e : Fin m, ((if tail e = w then (1 : ℝ) else 0) - (if head e = w then 1 else 0)) * uk k e|
          ≤ ∑ e : Fin m, |((if tail e = w then (1 : ℝ) else 0) - (if head e = w then 1 else 0)) * uk k e| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Fin m, (3 : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            rw [abs_mul]
            have hc1 : |(if tail e = w then (1 : ℝ) else 0) - (if head e = w then 1 else 0)| ≤ 1 := by
              by_cases h1' : tail e = w <;> by_cases h2' : head e = w <;> simp [h1', h2']
            have hc2 := huk_le3 k e
            nlinarith [abs_nonneg (uk k e)]
        _ = 3 * (m : ℝ) := by simp [mul_comm]
    have hcast : ((|ηk k w| : ℤ) : ℝ) ≤ ((3 * (m : ℤ) : ℤ) : ℝ) := by push_cast; exact hR
    exact_mod_cast hcast
  -- Pigeonhole on finite range of (ηk, Sk)
  let Bnd := Set.Icc (-(3 * (m : ℤ))) (3 * (m : ℤ))
  have _ : Finite Bnd := Set.finite_Icc _ _
  let tag : ℕ → (Fin h → Bnd) × Finset (Fin h) := fun k =>
    (fun w => ⟨ηk k w, abs_le.mp (hηk_bd k w)⟩, Sk k)
  obtain ⟨⟨η0_bnd, S⟩, hinf⟩ := Finite.exists_infinite_fiber tag
  let η : Fin h → ℤ := fun w => (η0_bnd w).1
  -- Extract strictly increasing subsequence φ : ℕ → ℕ in the fiber
  have hfreq : ∀ N : ℕ, ∃ k ≥ N, ηk k = η ∧ Sk k = S := by
    intro N
    have hinf' : (tag ⁻¹' {(η0_bnd, S)}).Infinite := Set.infinite_coe_iff.mp hinf
    have hnotfin : ¬ (tag ⁻¹' {(η0_bnd, S)} ⊆ Set.Iio N) := fun hsub =>
      hinf' ((Set.finite_Iio N).subset hsub)
    rw [Set.not_subset] at hnotfin
    obtain ⟨k, hk_mem, hk_not⟩ := hnotfin
    have hge : N ≤ k := not_lt.mp hk_not
    have hteq : tag k = (η0_bnd, S) := hk_mem
    have h1 : ηk k = η := by
      funext w
      exact congrArg Subtype.val (congrFun (congrArg Prod.fst hteq) w)
    have h2 : Sk k = S := congrArg Prod.snd hteq
    exact ⟨k, hge, h1, h2⟩
  -- Build strictly increasing sequence φ with ηk (φ j) = η, Sk (φ j) = S
  let recIdx : ℕ → ℕ := Nat.rec
    (Classical.choose (hfreq 0))
    (fun _ prev => Classical.choose (hfreq (prev + 1)))
  have hrec_spec : ∀ j, ηk (recIdx j) = η ∧ Sk (recIdx j) = S := by
    intro j
    cases j with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ j => exact (Classical.choose_spec (hfreq (recIdx j + 1))).2
  have hrec_strict : StrictMono recIdx := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    exact Nat.lt_of_succ_le (Classical.choose_spec (hfreq (recIdx j + 1))).1
  -- Compactness in [-3, 3]^m gives convergent subsequence uk (recIdx (ψ j)) → u
  let Cube3 : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m => Set.Icc (-(3 : ℝ)) 3)
  have hCube3_comp : IsCompact Cube3 := isCompact_univ_pi fun _ => isCompact_Icc
  have hin_cube : ∀ j, uk (recIdx j) ∈ Cube3 := fun j e _ => abs_le.mp (huk_le3 (recIdx j) e)
  obtain ⟨u, _, ψ, hψ_strict, hu_tend⟩ := hCube3_comp.tendsto_subseq hin_cube
  let idx : ℕ → ℕ := recIdx ∘ ψ
  have hidx_strict : StrictMono idx := hrec_strict.comp hψ_strict
  have hidx_ge : ∀ j, j ≤ idx j := hidx_strict.id_le
  have htseq_tend : Tendsto (fun j => tseq (idx j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (6 * ((h : ℝ) - 2) * ε))
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (htseq_pos (idx j))]
    simp only [tseq]
    rw [div_lt_iff₀ (by positivity)]
    have hNj : (N : ℝ) ≤ (idx j : ℝ) := by exact_mod_cast (hj.trans (hidx_ge j))
    have h1 : 1 < 6 * ((h : ℝ) - 2) * ε * (N : ℝ) := by
      have hpos : 0 < 6 * ((h : ℝ) - 2) * ε := by positivity
      have := (div_lt_iff₀ hpos).mp hN
      linarith
    have h2 : (N : ℝ) ≤ (idx j : ℝ) + 1 := by linarith
    have h3 : 6 * ((h : ℝ) - 2) * ε * (N : ℝ) ≤ 6 * ((h : ℝ) - 2) * ε * ((idx j : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hu_bd : ∀ e, |u e| ≤ a := by
    intro e
    have h1 : Tendsto (fun j => |uk (idx j) e|) atTop (𝓝 |u e|) :=
      (continuous_abs.comp (continuous_apply e)).continuousAt.tendsto.comp hu_tend
    have h2 : Tendsto (fun j => 3 * (p0 e + tseq (idx j) * Δ e)) atTop (𝓝 a) := by
      have heq : 3 * (p0 e + 0 * Δ e) = a := by simp only [p0]; ring
      rw [← heq]
      exact ((htseq_tend.mul_const (Δ e)).const_add (p0 e)).const_mul 3
    exact le_of_tendsto_of_tendsto' h1 h2 fun j => huk_bd (idx j) e
  have hη_eq_u : ∀ w, (η w : ℝ) = ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ u) w := by
    intro w
    have hcont : Continuous (fun f : Fin m → ℝ => ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ f) w) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
    have h1 : Tendsto (fun j => ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ uk (idx j)) w)
        atTop (𝓝 (((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ u) w)) :=
      hcont.continuousAt.tendsto.comp hu_tend
    have h2 : (fun j => ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ uk (idx j)) w) =
        fun _ => (η w : ℝ) := by
      funext j
      simp only [idx, Function.comp_apply]
      rw [← hηk_eq (recIdx (ψ j)) w, (hrec_spec (ψ j)).1]
    rw [h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hS_bond : IsBond tail head S := (hrec_spec 0).2 ▸ hSk_bond (recIdx 0)
  have hS_viol : cutCount tail head S + 2 ≤ ∑ w ∈ S, η w := by
    have h := hSk_viol (recIdx 0)
    rwa [(hrec_spec 0).1, (hrec_spec 0).2] at h
  have hη_par : ∀ A, ((∑ w ∈ A, η w) - cutCount tail head A) % 2 = 0 := by
    intro A; have h := hηk_par (recIdx 0) A; rwa [(hrec_spec 0).1] at h
  have hη_mod : ∀ w, ((η w : ℤ) : ZMod 3) = β w := by
    intro w; have h := hηk_mod (recIdx 0) w; rwa [(hrec_spec 0).1] at h
  -- Apply tree_bond_vertex_formula to get d_C(v) ≤ 3
  let dC_v : ℤ := ∑ e : Fin m, if (tail e = v ∨ head e = v) ∧ ¬ (tail e ∈ S ↔ head e ∈ S) then 1 else 0
  have hdCv_le3 : dC_v ≤ 3 := by
    have hcut_form : cutCount tail head S = 2 * (h : ℤ) - 4 ∧
        (v ∈ S → ∃ dS : ℤ, dC_v + dS = 5 ∧ η v = dC_v + 2 - dS) ∧
        (v ∉ S → ∃ dT : ℤ, dC_v + dT = 5 ∧ η v = -(dC_v + 2 - dT)) := by
      have hfS := tree_bond_vertex_formula ht hh6 u η hu_bd hη_eq_u hη_par S hS_bond hS_viol
      refine ⟨hfS.1, fun hvS => ?_, fun hvT => ?_⟩
      · let dS : ℤ := ∑ e ∈ internalEdges tail head S, if tail e = v ∨ head e = v then 1 else 0
        have hdCS_eq : (∑ e : Fin m, if (tail e = v ∧ head e ∉ S) ∨ (head e = v ∧ tail e ∉ S) then (1 : ℤ) else 0) = dC_v := by
          unfold dC_v
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne := hloop e
          by_cases h1 : tail e = v <;> by_cases h2 : head e = v
          · exfalso; exact hne (h1.trans h2.symm)
          · by_cases hhS : head e ∈ S <;> simp [h1, h2, hvS, hhS]
          · by_cases htS : tail e ∈ S <;> simp [h1, h2, hvS, htS]
          · simp [h1, h2]
        have hsum5 : dC_v + dS = 5 := by
          rw [← hv_deg]
          unfold cutCount
          simp only [dC_v, dS, internalEdges, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne := hloop e
          simp only [Finset.mem_singleton]
          by_cases h1 : tail e = v <;> by_cases h2 : head e = v
          · exfalso; exact hne (h1.trans h2.symm)
          · by_cases hhS : head e ∈ S <;> simp [h1, h2, hvS, hhS]
          · by_cases htS : tail e ∈ S <;> simp [h1, h2, hvS, htS]
          · simp [h1, h2]
        have hfSv := hfS.2 v hvS
        dsimp only at hfSv
        rw [hdCS_eq] at hfSv
        exact ⟨dS, hsum5, hfSv⟩
      · let T := Finset.univ \ S
        have hT_bond : IsBond tail head T := by
          refine ⟨⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvT⟩⟩, ?_, hS_bond.2.2.2, ?_⟩
          · obtain ⟨x, hxS⟩ := hS_bond.1
            intro heq; exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_univ x : x ∈ T)).2 hxS
          · have : Finset.univ \ T = S := by ext x; simp [T]
            rw [this]; exact hS_bond.2.2.1
        have hneg_eq : ∀ w, ((-η w : ℤ) : ℝ) = ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ (-u)) w := by
          intro w; rw [Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg, hη_eq_u w]
        have hneg_par : ∀ A, ((∑ w ∈ A, -η w) - cutCount tail head A) % 2 = 0 := by
          intro A; rw [Finset.sum_neg_distrib]; have := hη_par A; omega
        have hneg_viol : cutCount tail head T + 2 ≤ ∑ w ∈ T, -η w := by
          rw [cutCount_compl, Finset.sum_neg_distrib]
          have htot : ∑ w ∈ T, η w + ∑ w ∈ S, η w = 0 := by
            rw [Finset.sum_sdiff (Finset.subset_univ S)]
            have h := hηk_sum (recIdx 0); rwa [(hrec_spec 0).1] at h
          linarith
        have hfT := tree_bond_vertex_formula ht hh6 (-u) (fun w => -η w)
          (fun e => by simpa using hu_bd e) hneg_eq hneg_par T hT_bond hneg_viol
        have hvT_mem : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvT⟩
        have hfTv := hfT.2 v hvT_mem
        dsimp only at hfTv
        let dT : ℤ := ∑ e ∈ internalEdges tail head T, if tail e = v ∨ head e = v then 1 else 0
        have hdCT_eq : (∑ e : Fin m, if (tail e = v ∧ head e ∉ T) ∨ (head e = v ∧ tail e ∉ T) then (1 : ℤ) else 0) = dC_v := by
          unfold dC_v
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne := hloop e
          by_cases h1 : tail e = v <;> by_cases h2 : head e = v
          · exfalso; exact hne (h1.trans h2.symm)
          · by_cases hhS : head e ∈ S <;> simp [T, h1, h2, hvT, hhS]
          · by_cases htS : tail e ∈ S <;> simp [T, h1, h2, hvT, htS]
          · simp [h1, h2]
        have hsum5 : dC_v + dT = 5 := by
          rw [← hv_deg]
          unfold cutCount
          simp only [dC_v, dT, internalEdges, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hne := hloop e
          simp only [Finset.mem_singleton]
          by_cases h1 : tail e = v <;> by_cases h2 : head e = v
          · exfalso; exact hne (h1.trans h2.symm)
          · by_cases hhS : head e ∈ S <;> simp [T, h1, h2, hvT, hhS]
          · by_cases htS : tail e ∈ S <;> simp [T, h1, h2, hvT, htS]
          · simp [h1, h2]
        rw [hdCT_eq] at hfTv
        exact ⟨dT, hsum5, by linarith⟩
    have hηv3 : 3 ∣ η v := by
      have h0 : ((η v : ℤ) : ZMod 3) = 0 := (hη_mod v).trans hβv
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (η v) 3).mp h0
    have hdCv_nn : 0 ≤ dC_v := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hdC5 : dC_v ≤ 5 := by
      rw [← hv_deg]; unfold cutCount dC_v
      refine Finset.sum_le_sum fun e _ => ?_
      have hne := hloop e
      simp only [Finset.mem_singleton]
      by_cases h1 : tail e = v <;> by_cases h2 : head e = v
      · exfalso; exact hne (h1.trans h2.symm)
      · split_ifs <;> simp_all
      · split_ifs <;> simp_all
      · simp [h1, h2]
    by_cases hvS : v ∈ S
    · obtain ⟨dS, h5, hform⟩ := hcut_form.2.1 hvS
      omega
    · obtain ⟨dT, h5, hform⟩ := hcut_form.2.2 hvS
      omega
  -- Now evaluate the perturbation at k0 = recIdx 0: Δ(C) ≤ -1/3 gives contradiction!
  have hcS_eq : cutCount tail head S = 2 * (h : ℤ) - 4 :=
    (tree_bond_vertex_formula ht hh6 u η hu_bd hη_eq_u hη_par S hS_bond hS_viol).1
  let k0 := recIdx 0
  have hbound_k0 : (∑ w ∈ S, (η w : ℝ)) ≤
      ∑ e : Fin m, (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else 3 * (p0 e + tseq k0 * Δ e)) := by
    have hη_k0 : ∀ w, (η w : ℝ) = ((incMat tail head).map (Int.cast : ℤ → ℝ) *ᵥ uk k0) w := fun w => by
      rw [← hηk_eq k0 w, (hrec_spec 0).1]
    simp_rw [hη_k0]
    rw [sum_incMat_mulVec_real]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases ht' : tail e ∈ S <;> by_cases hh' : head e ∈ S
    · simp [ht', hh']
    · rw [if_pos ht', if_neg hh', sub_zero, if_neg (by simp [ht', hh'])]
      exact (le_abs_self (uk k0 e)).trans (huk_bd k0 e)
    · rw [if_neg ht', if_pos hh', zero_sub, if_neg (by simp [ht', hh'])]
      exact (neg_le_abs (uk k0 e)).trans (huk_bd k0 e)
    · simp [ht', hh']
  -- Compute ∑_{e ∈ C} Δ e = dC_v - 5 * |C| / m ≤ 3 - 10/3 = -1/3
  have hΔC : (∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else Δ e) ≤ -(1 / 3 : ℝ) := by
    have hsplit : (∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else Δ e) =
        (dC_v : ℝ) - (5 / (m : ℝ)) * (cutCount tail head S : ℝ) := by
      simp only [dC_v, cutCount, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hcr : tail e ∈ S ↔ head e ∈ S
      · simp [hcr]
      · by_cases hinc : tail e = v ∨ head e = v <;> simp [hcr, hinc, Δ, incV]
    rw [hsplit, hcS_eq]
    push_cast
    rw [hm_eqR]
    have hratio : 5 / (3 * ((h : ℝ) - 2)) * (2 * (h : ℝ) - 4) = 10 / 3 := by
      field_simp [hh2_pos.ne']; ring
    have hdCvR : (dC_v : ℝ) ≤ 3 := by exact_mod_cast hdCv_le3
    linarith
  -- Compute RHS of hbound_k0 = (|C| + 2) + 3 * tseq k0 * Δ(C) < |C| + 2
  have hrhs_eq : (∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else 3 * (p0 e + tseq k0 * Δ e)) =
      a * (cutCount tail head S : ℝ) +
        3 * tseq k0 * (∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else Δ e) := by
    have hterm : ∀ e : Fin m,
        (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else 3 * (p0 e + tseq k0 * Δ e)) =
          a * (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else 1) +
          3 * tseq k0 * (if tail e ∈ S ↔ head e ∈ S then (0 : ℝ) else Δ e) := by
      intro e; simp only [p0]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [cutCount, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one]
  have haC : a * (cutCount tail head S : ℝ) = (cutCount tail head S : ℝ) + 2 := by
    rw [hcS_eq]; push_cast; simp only [a]; field_simp [hh2_pos.ne']; ring
  have hviolR : (cutCount tail head S : ℝ) + 2 ≤ ∑ w ∈ S, (η w : ℝ) := by
    have : ((cutCount tail head S + 2 : ℤ) : ℝ) ≤ ((∑ w ∈ S, η w : ℤ) : ℝ) := by
      exact_mod_cast hS_viol
    push_cast at this; exact this
  have htk0 : 0 < tseq k0 := htseq_pos k0
  nlinarith

/-! ### Section 5: Contraction potential (lem:critical-potential), splitting (lem:tight-splitting), W4 base case, and thm:tight-strong -/

private lemma strongSubgraph_nonempty_edges {k l : ℕ} {t' h' : Fin l → Fin k}
    (hk : 2 ≤ k) (hstrong : IsStronglyZ3Connected t' h') : 0 < l := by
  by_contra! hl0
  have hl : l = 0 := by omega
  subst hl
  let v0 : Fin k := ⟨0, by omega⟩
  let v1 : Fin k := ⟨1, by omega⟩
  have hne : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  let β : Fin k → ZMod 3 := fun v => if v = v0 then 1 else if v = v1 then -1 else 0
  have hβ : ∑ v : Fin k, β v = 0 := by
    have hsplit : ∑ v : Fin k, β v = β v0 + ∑ v ∈ Finset.univ.erase v0, β v :=
      (Finset.add_sum_erase Finset.univ β (Finset.mem_univ v0)).symm
    rw [hsplit]
    have hv1_mem : v1 ∈ Finset.univ.erase v0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v1⟩
    rw [← Finset.add_sum_erase _ β hv1_mem]
    have hrest : ∑ v ∈ (Finset.univ.erase v0).erase v1, β v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        have h1 : v ≠ v1 := (Finset.mem_erase.mp hv).1
        have h0 : v ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp [β, h0, h1]
    rw [hrest, add_zero]
    simp [β, hne.symm]
  obtain ⟨s, _, hs⟩ := hstrong β hβ
  have h0 := hs v0
  simp only [incMat, Matrix.mulVec, dotProduct, Finset.univ_eq_empty, Finset.sum_empty,
    Int.cast_zero, β, ↓reduceIte] at h0
  exact (by decide : (0 : ZMod 3) ≠ 1) h0

private lemma sum_subtype_dite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : {a : α // P a} → ℤ) :
    (∑ x : {a : α // P a}, f x) = ∑ a : α, if h : P a then f ⟨a, h⟩ else 0 := by
  classical
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij (fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : {a : α // a ∈ Finset.univ.filter P} → α) h))
    ?_ (fun _ _ => rfl)
  intro y _
  exact ⟨⟨y.1, (Finset.mem_filter.mp y.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩

private lemma merge_quotient_lift {q m : ℕ} {t h : Fin m → Fin q}
    (hloop : ∀ e, t e ≠ h e) (γ : Fin q → ZMod 3) (hγ : ∑ v, γ v = 0)
    (hcontr : ∀ e0 : Fin m,
      ∃ (q' m' : ℕ) (ψ : Fin q → Fin q') (embE' : Fin m' ≃ {e : Fin m // ψ (t e) ≠ ψ (h e)}),
        (∀ x y : Fin q, ψ x = ψ y ↔ x = y ∨ (x = t e0 ∧ y = h e0) ∨ (x = h e0 ∧ y = t e0)) ∧
        RealizesBoundary (fun j => ψ (t (embE' j).1)) (fun j => ψ (h (embE' j).1))
          (fun y => ∑ v ∈ Finset.univ.filter (fun v => ψ v = y), γ v))
    (hsub : HasStrongSubgraph t h) : RealizesBoundary t h γ := by
  classical
  obtain ⟨k, l, embV, embE, t', h', hk, hembV_inj, hembE_inj, hcompat, hstrong⟩ := hsub
  have hl_pos : 0 < l := strongSubgraph_nonempty_edges hk hstrong
  let e0 : Fin m := embE ⟨0, hl_pos⟩
  obtain ⟨q', m', ψ, embE', hψ_eq, sψ, hsψ_sgn, hsψ_bdry⟩ := hcontr e0
  let S : Finset (Fin q) := Finset.univ.image embV
  let EQ : Finset (Fin m) := Finset.univ.image embE
  have ht0_mem : t e0 ∈ S := by
    rw [← (hcompat ⟨0, hl_pos⟩).1]; exact Finset.mem_image_of_mem embV (Finset.mem_univ _)
  have hh0_mem : h e0 ∈ S := by
    rw [← (hcompat ⟨0, hl_pos⟩).2]; exact Finset.mem_image_of_mem embV (Finset.mem_univ _)
  -- Define s_out on edges outside EQ
  let s_out : Fin m → ℤ := fun e =>
    if he : ψ (t e) ≠ ψ (h e) then sψ (embE'.symm ⟨e, he⟩) else 1
  have hs_out_sgn : ∀ e, s_out e = 1 ∨ s_out e = -1 := fun e => by
    simp only [s_out]
    split_ifs with he
    · exact hsψ_sgn _
    · exact Or.inl rfl
  -- Boundary contribution of edges outside EQ
  let bdry_out : Fin q → ℤ := fun v =>
    ∑ e ∈ Finset.univ \ EQ, ((if t e = v then (1 : ℤ) else 0) - (if h e = v then 1 else 0)) * s_out e
  have hsum_bdry_out : ∑ v : Fin q, bdry_out v = 0 := by
    simp only [bdry_out]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sub_self]
  -- For every v ∉ S, bdry_out v ≡ γ v (mod 3)
  have hout_ok : ∀ v : Fin q, v ∉ S → ((bdry_out v : ℤ) : ZMod 3) = γ v := by
    intro v hvS
    have hv_ne_t0 : v ≠ t e0 := fun heq => hvS (heq ▸ ht0_mem)
    have hv_ne_h0 : v ≠ h e0 := fun heq => hvS (heq ▸ hh0_mem)
    have hψ_v : ∀ x : Fin q, ψ x = ψ v ↔ x = v := by
      intro x
      rw [hψ_eq]
      constructor
      · rintro (rfl | ⟨_, h2⟩ | ⟨_, h2⟩)
        · rfl
        · exact absurd h2 hv_ne_h0
        · exact absurd h2 hv_ne_t0
      · rintro rfl; exact Or.inl rfl
    have hγ_eq : (∑ x ∈ Finset.univ.filter (fun x => ψ x = ψ v), γ x) = γ v := by
      have hset : Finset.univ.filter (fun x => ψ x = ψ v) = {v} := by
        ext x; simp [hψ_v]
      rw [hset, Finset.sum_singleton]
    have hbd_eq : bdry_out v = (incMat (fun j => ψ (t (embE' j).1)) (fun j => ψ (h (embE' j).1)) *ᵥ sψ) (ψ v) := by
      simp only [incMat, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp embE'.symm]
      simp only [Equiv.apply_symm_apply]
      rw [sum_subtype_dite (fun e : Fin m => ψ (t e) ≠ ψ (h e))
        (fun x => ((if ψ (t x.1) = ψ v then (1 : ℤ) else 0) - (if ψ (h x.1) = ψ v then 1 else 0)) *
          sψ (embE'.symm x))]
      simp only [bdry_out]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Fin m => e ∉ EQ)]
      have hnot_zero : ∑ e ∈ Finset.univ.filter (fun e : Fin m => ¬ e ∉ EQ),
          (if he : ψ (t e) ≠ ψ (h e) then
            ((if ψ (t e) = ψ v then (1 : ℤ) else 0) - (if ψ (h e) = ψ v then 1 else 0)) * sψ (embE'.symm ⟨e, he⟩)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have heQ : e ∈ EQ := not_not.mp (Finset.mem_filter.mp he).2
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heQ
        have htv : t (embE j) ≠ v := fun h1 => hvS (h1 ▸ (hcompat j).1 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        have hhv : h (embE j) ≠ v := fun h1 => hvS (h1 ▸ (hcompat j).2 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        simp [hψ_v, htv, hhv]
      rw [hnot_zero, add_zero]
      have hsdiff_eq : Finset.univ \ EQ = Finset.univ.filter (fun e : Fin m => e ∉ EQ) := by
        ext e; simp
      rw [hsdiff_eq]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [s_out, hψ_v]
      by_cases he : ψ (t e) ≠ ψ (h e)
      · simp [he]
      · simp only [he, ↓reduceDIte]
        have he' : ψ (t e) = ψ (h e) := not_not.mp he
        have hte_ne_he := hloop e
        rw [hψ_eq] at he'
        rcases he' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1 hte_ne_he
        · have htv : t e ≠ v := fun h3 => hv_ne_t0 (h3.symm.trans h1)
          have hhv : h e ≠ v := fun h3 => hv_ne_h0 (h3.symm.trans h2)
          simp [htv, hhv]
        · have htv : t e ≠ v := fun h3 => hv_ne_h0 (h3.symm.trans h1)
          have hhv : h e ≠ v := fun h3 => hv_ne_t0 (h3.symm.trans h2)
          simp [htv, hhv]
    rw [hbd_eq, hsψ_bdry (ψ v)]
    exact hγ_eq
  -- Define residual boundary β on Fin k
  let β : Fin k → ZMod 3 := fun u => γ (embV u) - ((bdry_out (embV u) : ℤ) : ZMod 3)
  have hβ_sum : ∑ u : Fin k, β u = 0 := by
    have hS_sum : ∑ u : Fin k, β u = ∑ v ∈ S, (γ v - ((bdry_out v : ℤ) : ZMod 3)) := by
      simp only [S]
      rw [Finset.sum_image (fun _ _ _ _ heq => hembV_inj heq)]
    rw [hS_sum]
    have htot : ∑ v : Fin q, (γ v - ((bdry_out v : ℤ) : ZMod 3)) = 0 := by
      rw [Finset.sum_sub_distrib, hγ, ← Int.cast_sum, hsum_bdry_out, Int.cast_zero, sub_zero]
    rw [← Finset.sum_sdiff (Finset.subset_univ S)] at htot
    have hcompl0 : ∑ v ∈ Finset.univ \ S, (γ v - ((bdry_out v : ℤ) : ZMod 3)) = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [hout_ok v (Finset.mem_sdiff.mp hv).2, sub_self]
    rw [hcompl0, zero_add] at htot
    exact htot
  obtain ⟨o, ho_sgn, ho_bdry⟩ := hstrong β hβ_sum
  -- Combine s_out (outside EQ) and o (inside EQ)
  let s_all : Fin m → ℤ := fun e =>
    if he : e ∈ EQ then o (Classical.choose (Finset.mem_image.mp he)) else s_out e
  have hs_all_EQ : ∀ j : Fin l, s_all (embE j) = o j := by
    intro j
    have hj : embE j ∈ EQ := Finset.mem_image_of_mem embE (Finset.mem_univ j)
    simp only [s_all, hj, ↓reduceDIte]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp hj)).2
    rw [hembE_inj hspec]
  refine ⟨s_all, fun e => ?_, fun v => ?_⟩
  · simp only [s_all]
    split_ifs with he
    · exact ho_sgn _
    · exact hs_out_sgn e
  · have hsplit_bdry : (incMat t h *ᵥ s_all) v =
        bdry_out v + ∑ j : Fin l, ((if t (embE j) = v then (1 : ℤ) else 0) -
          (if h (embE j) = v then 1 else 0)) * o j := by
      simp only [incMat, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sdiff (Finset.subset_univ EQ)]
      congr 1
      · refine Finset.sum_congr rfl fun e he => ?_
        have hnot : e ∉ EQ := (Finset.mem_sdiff.mp he).2
        simp [s_all, hnot]
      · simp only [EQ]
        rw [Finset.sum_image (fun _ _ _ _ heq => hembE_inj heq)]
        refine Finset.sum_congr rfl fun j _ => by rw [hs_all_EQ j]
    rw [hsplit_bdry, Int.cast_add]
    by_cases hvS : v ∈ S
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvS
      have hQ_eq : (∑ j : Fin l, ((if t (embE j) = embV u then (1 : ℤ) else 0) -
          (if h (embE j) = embV u then 1 else 0)) * o j) = (incMat t' h' *ᵥ o) u := by
        simp only [incMat, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← (hcompat j).1, ← (hcompat j).2, hembV_inj.eq_iff]
      rw [hQ_eq, ho_bdry u]
      simp only [β]
      ring
    · have hQ0 : ∑ j : Fin l, ((if t (embE j) = v then (1 : ℤ) else 0) -
          (if h (embE j) = v then 1 else 0)) * o j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have htv : t (embE j) ≠ v := fun h1 => hvS (h1 ▸ (hcompat j).1 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        have hhv : h (embE j) ≠ v := fun h1 => hvS (h1 ▸ (hcompat j).2 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        simp [htv, hhv]
      rw [hQ0, Int.cast_zero, add_zero, hout_ok v hvS]

private lemma critical_potential {n m : ℕ} (hn : 1 ≤ n) (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e)
    (h2conn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutCount tail head S)
    (γ : Fin n → ZMod 3) (hγ : ∑ v, γ v = 0) (hinfeas : ¬ RealizesBoundary tail head γ)
    (hσ : ∀ X : Finset (Fin n), 2 ≤ X.card → (internalEdges tail head X).card + 1 ≤ 3 * (X.card - 1)) :
    m + 6 ≤ 3 * n ∧
    (m + 6 = 3 * n → IsSimple tail head ∧
      ∀ X : Finset (Fin n), 3 ≤ X.card → (internalEdges tail head X).card ≤ 3 * X.card - 6) := by
  classical
  -- A quotient by a surjection φ : Fin n → Fin q
  let Good : ℕ → Prop := fun q =>
    1 ≤ q ∧ q ≤ n ∧
    ∃ (φ : Fin n → Fin q) (mq : ℕ) (eφ : Fin mq ≃ {e : Fin m // φ (tail e) ≠ φ (head e)}),
      Function.Surjective φ ∧
      ¬ RealizesBoundary (fun j => φ (tail (eφ j).1)) (fun j => φ (head (eφ j).1))
        (fun y => ∑ v ∈ Finset.univ.filter (fun v => φ v = y), γ v)
  have hGood_n : Good n := by
    let eAll : Fin m ≃ {e : Fin m // tail e ≠ head e} :=
      { toFun := fun e => ⟨e, hloop e⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine ⟨hn, le_rfl, id, m, eAll, Function.surjective_id, ?_⟩
    have hγid : (fun y : Fin n => ∑ v ∈ Finset.univ.filter (fun v => v = y), γ v) = γ := by
      funext y
      have hset : Finset.univ.filter (fun v : Fin n => v = y) = {y} := by ext v; simp
      rw [hset, Finset.sum_singleton]
    simpa [eAll, hγid] using hinfeas
  let q := Nat.find (⟨n, hGood_n⟩ : ∃ q, Good q)
  have hq_good : Good q := Nat.find_spec (⟨n, hGood_n⟩ : ∃ q, Good q)
  have hq_min : ∀ q' < q, ¬ Good q' := fun q' hlt => Nat.find_min (⟨n, hGood_n⟩ : ∃ q, Good q) hlt
  obtain ⟨hq1, hqn, φ, mq, eφ, hφ_surj, hq_infeas⟩ := hq_good
  let tq : Fin mq → Fin q := fun j => φ (tail (eφ j).1)
  let hq : Fin mq → Fin q := fun j => φ (head (eφ j).1)
  let γq : Fin q → ZMod 3 := fun y => ∑ v ∈ Finset.univ.filter (fun v => φ v = y), γ v
  have hloop_q : ∀ j, tq j ≠ hq j := fun j => (eφ j).2
  have hγq_sum : ∑ y : Fin q, γq y = 0 := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := φ) (fun _ _ => Finset.mem_univ _) γ
    simpa [γq, hγ] using h
  -- Cut size on quotient equals cut size of preimage
  have hcut_q : ∀ S : Finset (Fin q),
      cutCount tq hq S = cutCount tail head (Finset.univ.filter (fun v => φ v ∈ S)) := by
    intro S
    unfold cutCount
    rw [← Equiv.sum_comp eφ.symm]
    simp only [tq, hq, Equiv.apply_symm_apply]
    rw [sum_subtype_dite (fun e : Fin m => φ (tail e) ≠ φ (head e))
      (fun x => if φ (tail x.1) ∈ S ↔ φ (head x.1) ∈ S then (0 : ℤ) else 1)]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : φ (tail e) ≠ φ (head e)
    · simp [he]
    · have he' : φ (tail e) = φ (head e) := not_not.mp he
      simp [he']
  have h2conn_q : ∀ S : Finset (Fin q), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutCount tq hq S := by
    intro S hSne hSneq
    rw [hcut_q S]
    let S' := Finset.univ.filter (fun v => φ v ∈ S)
    have hS'ne : S'.Nonempty := by
      obtain ⟨y, hyS⟩ := hSne
      obtain ⟨v, rfl⟩ := hφ_surj y
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyS⟩⟩
    have hS'neq : S' ≠ Finset.univ := by
      have hex : ∃ y : Fin q, y ∉ S := by
        by_contra! hall; exact hSneq (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨y, hyS⟩ := hex
      obtain ⟨v, rfl⟩ := hφ_surj y
      intro heq
      exact hyS (Finset.mem_filter.mp (heq ▸ Finset.mem_univ v : v ∈ S')).2
    exact h2conn S' hS'ne hS'neq
  -- q ≥ 3: cannot be 1 or 2
  have hq3 : 3 ≤ q := by
    by_contra! hlt
    have h12 : q = 1 ∨ q = 2 := by omega
    rcases h12 with hq1' | hq2'
    · apply hq_infeas
      refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun y => ?_⟩
      have hmq0 : mq = 0 := by
        by_contra hne
        let j0 : Fin mq := ⟨0, Nat.pos_of_ne_zero hne⟩
        have : tq j0 = hq j0 := Fin.ext (by have h1 := (tq j0).2; have h2 := (hq j0).2; omega)
        exact hloop_q j0 this
      have hy0 : γq y = 0 := by
        have hsum := hγq_sum
        have huniv : (Finset.univ : Finset (Fin q)) = {y} := by
          ext z; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by omega)
        rw [huniv, Finset.sum_singleton] at hsum
        exact hsum
      have hinc0 : (incMat tq hq *ᵥ (fun _ => (1 : ℤ))) y = 0 := by
        subst hmq0; simp [incMat, Matrix.mulVec, dotProduct]
      dsimp only
      change (((incMat tq hq *ᵥ fun _ => (1 : ℤ)) y : ℤ) : ZMod 3) = γq y
      rw [hinc0, Int.cast_zero, hy0]
    · -- q = 2 and 2 ≤ cutCount {0} implies mq ≥ 2 parallel edges between 0 and 1
      let v0 : Fin q := ⟨0, by omega⟩
      have hc2 := h2conn_q {v0} (Finset.singleton_nonempty v0) (by
        intro heq
        have h1 : (⟨1, by omega⟩ : Fin q) ∈ ({v0} : Finset (Fin q)) := heq ▸ Finset.mem_univ _
        rw [Finset.mem_singleton] at h1
        have := congrArg Fin.val h1
        simp [v0] at this)
      have hmq_ge2 : 2 ≤ mq := by
        have hle : cutCount tq hq {v0} ≤ (mq : ℤ) := by
          unfold cutCount
          calc (∑ j : Fin mq, if tq j ∈ ({v0} : Finset _) ↔ hq j ∈ ({v0} : Finset _) then (0 : ℤ) else 1)
              ≤ ∑ _j : Fin mq, (1 : ℤ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = (mq : ℤ) := by simp
        omega
      let j0 : Fin mq := ⟨0, by omega⟩
      let j1 : Fin mq := ⟨1, by omega⟩
      have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
      let eQ : Fin 2 ≃ Fin q := finCongr hq2'.symm
      -- Orient all edges outside {j0, j1} by +1, then realize residual on {j0, j1}
      let rest : Finset (Fin mq) := (Finset.univ.erase j0).erase j1
      let bRest : Fin q → ℤ := fun v =>
        ∑ j ∈ rest, ((if tq j = v then (1 : ℤ) else 0) - (if hq j = v then 1 else 0))
      have hbRest_sum : ∑ v : Fin q, bRest v = 0 := by
        simp only [bRest]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => by simp [Finset.sum_sub_distrib]
      let β2 : Fin 2 → ZMod 3 := fun i => γq (eQ i) - ((bRest (eQ i) : ℤ) : ZMod 3)
      have hβ2_sum : ∑ i : Fin 2, β2 i = 0 := by
        have h1 : ∑ i : Fin 2, β2 i = ∑ v : Fin q, (γq v - ((bRest v : ℤ) : ZMod 3)) :=
          Equiv.sum_comp eQ (fun v => γq v - ((bRest v : ℤ) : ZMod 3))
        rw [h1, Finset.sum_sub_distrib, hγq_sum, ← Int.cast_sum, hbRest_sum, Int.cast_zero, sub_zero]
      let t2 : Fin 2 → Fin 2 := ![eQ.symm (tq j0), eQ.symm (tq j1)]
      let h2 : Fin 2 → Fin 2 := ![eQ.symm (hq j0), eQ.symm (hq j1)]
      have hloop2 : ∀ i : Fin 2, t2 i ≠ h2 i := by
        intro i; fin_cases i
        · exact fun heq => hloop_q j0 (eQ.symm.injective heq)
        · exact fun heq => hloop_q j1 (eQ.symm.injective heq)
      obtain ⟨s2, hs2_sgn, hs2_bdry⟩ := two_parallel_stronglyZ3Connected t2 h2 hloop2 β2 hβ2_sum
      let s_all : Fin mq → ℤ := fun j => if j = j0 then s2 0 else if j = j1 then s2 1 else 1
      apply hq_infeas
      refine ⟨s_all, fun j => ?_, fun v => ?_⟩
      · simp only [s_all]; split_ifs
        · exact hs2_sgn 0
        · exact hs2_sgn 1
        · exact Or.inl rfl
      · have hsplit : (incMat tq hq *ᵥ s_all) v =
            bRest v + (incMat t2 h2 *ᵥ s2) (eQ.symm v) := by
          simp only [incMat, Matrix.mulVec, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          have hj1_mem : j1 ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
          rw [← Finset.add_sum_erase _ _ hj1_mem]
          have hrest_eq : ∑ j ∈ rest, ((if tq j = v then (1 : ℤ) else 0) -
              (if hq j = v then 1 else 0)) * s_all j = bRest v := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hnj1 : j ≠ j1 := (Finset.mem_erase.mp hj).1
            have hnj0 : j ≠ j0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [s_all, hnj0, hnj1]
          rw [hrest_eq]
          simp only [Fin.sum_univ_two, s_all, ↓reduceIte, hj01.symm, t2, h2, Matrix.cons_val_zero,
            Matrix.cons_val_one, eQ.symm.injective.eq_iff]
          ring
        rw [hsplit, Int.cast_add, hs2_bdry (eQ.symm v)]
        simp only [β2, Equiv.apply_symm_apply]
        ring
  -- Show (tq, hq) is Z3-reduced using minimality of q and merge_quotient_lift
  have hred_q : IsZ3Reduced tq hq := by
    intro hsub
    apply hq_infeas
    refine merge_quotient_lift hloop_q γq hγq_sum (fun j0 => ?_) hsub
    -- Build surjection ψ : Fin q → Fin (q - 1) merging hq j0 into tq j0
    let u0 := tq j0
    let w0 := hq j0
    have huw : u0 ≠ w0 := hloop_q j0
    let rem : Finset (Fin q) := Finset.univ.erase w0
    have hrem_card : rem.card = q - 1 := by
      simp only [rem, Finset.card_erase_of_mem (Finset.mem_univ w0), Finset.card_univ, Fintype.card_fin]
    let eRem : rem ≃ Fin (q - 1) := Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hrem_card)
    have hu0_rem : u0 ∈ rem := Finset.mem_erase.mpr ⟨huw, Finset.mem_univ u0⟩
    let ψ : Fin q → Fin (q - 1) := fun x =>
      if hx : x = w0 then eRem ⟨u0, hu0_rem⟩ else eRem ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
    have hψ_surj : Function.Surjective ψ := by
      intro z
      refine ⟨(eRem.symm z).1, ?_⟩
      have hne : (eRem.symm z).1 ≠ w0 := (Finset.mem_erase.mp (eRem.symm z).2).1
      simp [ψ, hne]
    have hψ_eq : ∀ x y : Fin q, ψ x = ψ y ↔ x = y ∨ (x = u0 ∧ y = w0) ∨ (x = w0 ∧ y = u0) := by
      intro x y
      by_cases hx : x = w0 <;> by_cases hy : y = w0
      · subst hx; subst hy; simp [ψ]
      · subst hx
        simp only [ψ, ↓reduceDIte, hy, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
        refine ⟨fun h => Or.inr (Or.inr ⟨trivial, h.symm⟩), fun h => ?_⟩
        rcases h with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact absurd h1.symm hy
        · exact False.elim h2
        · exact h2.symm
      · subst hy
        simp only [ψ, ↓reduceDIte, hx, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
        refine ⟨fun h => Or.inr (Or.inl ⟨h, trivial⟩), fun h => ?_⟩
        rcases h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact False.elim h1
        · exact h1
        · exact False.elim h1
      · simp only [ψ, hx, hy, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
        refine ⟨fun h => Or.inl h, fun h => ?_⟩
        rcases h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h1
        · exact False.elim h2
        · exact False.elim h1
    let E' := Finset.univ.filter (fun j : Fin mq => ψ (tq j) ≠ ψ (hq j))
    let m' := E'.card
    let embE' : Fin m' ≃ {j : Fin mq // ψ (tq j) ≠ ψ (hq j)} :=
      (Fintype.equivFinOfCardEq (by simp [m', E', Fintype.card_subtype])).symm
    refine ⟨q - 1, m', ψ, embE', hψ_eq, ?_⟩
    -- Use minimality of q: ¬ Good (q - 1), with surjection ψ ∘ φ : Fin n → Fin (q - 1)
    have hnotgood := hq_min (q - 1) (by omega)
    let E_comp := Finset.univ.filter (fun e : Fin m => ψ (φ (tail e)) ≠ ψ (φ (head e)))
    let m_comp := E_comp.card
    let eComp : Fin m_comp ≃ {e : Fin m // ψ (φ (tail e)) ≠ ψ (φ (head e))} :=
      (Fintype.equivFinOfCardEq (by simp [m_comp, E_comp, Fintype.card_subtype])).symm
    have hreal_comp : RealizesBoundary (fun j => ψ (φ (tail (eComp j).1)))
        (fun j => ψ (φ (head (eComp j).1)))
        (fun z => ∑ v ∈ Finset.univ.filter (fun v => ψ (φ v) = z), γ v) := by
      by_contra hno'
      exact hnotgood ⟨by omega, by omega, ψ ∘ φ, m_comp, eComp, hψ_surj.comp hφ_surj, hno'⟩
    -- Identify the two quotient graphs (same edges & same vertex boundary)
    have hγ_comp : ∀ z : Fin (q - 1),
        (∑ y ∈ Finset.univ.filter (fun y => ψ y = z), γq y) =
        (∑ v ∈ Finset.univ.filter (fun v => ψ (φ v) = z), γ v) := by
      intro z
      simp only [γq]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext v; simp
      · intro y₁ _ y₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv1 hv2
        exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    -- Bijection between Fin m' and Fin m_comp preserving endpoints
    let eqE : Fin m' ≃ Fin m_comp :=
      { toFun := fun j => eComp.symm ⟨(eφ (embE' j).1).1, (embE' j).2⟩
        invFun := fun i =>
          have hne_φ : φ (tail (eComp i).1) ≠ φ (head (eComp i).1) :=
            fun heq => (eComp i).2 (congrArg ψ heq)
          embE'.symm ⟨eφ.symm ⟨(eComp i).1, hne_φ⟩, by
            have h1 : (eφ (eφ.symm ⟨(eComp i).1, hne_φ⟩)).1 = (eComp i).1 := by simp
            simpa [tq, hq, h1] using (eComp i).2⟩
        left_inv := fun j => by
          apply embE'.injective; apply Subtype.ext; apply eφ.injective; apply Subtype.ext
          simp
        right_inv := fun i => by
          apply eComp.injective; apply Subtype.ext
          simp }
    obtain ⟨sc, hsc_sgn, hsc_bdry⟩ := hreal_comp
    refine ⟨fun j => sc (eqE j), fun j => hsc_sgn (eqE j), fun z => ?_⟩
    dsimp only
    have hscz := hsc_bdry z
    dsimp only at hscz
    rw [hγ_comp z, ← hscz]
    congr 1
    simp only [incMat, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eqE]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [tq, hq, eqE]
  -- Apply thm:reduced-density to (tq, hq)
  obtain ⟨hsimp_q, hsp_q⟩ := isZ3Reduced_sparse36 tq hq hloop_q hred_q
  have hmq_le : mq + 6 ≤ 3 * q := by
    have h1 := hsp_q Finset.univ (by simpa using hq3)
    have heu : (internalEdges tq hq Finset.univ).card = mq := by simp [internalEdges]
    rw [heu, Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- Potential contraction identity: n = ∑ |fib y|, m = mq + ∑ e(fib y)
  let fib : Fin q → Finset (Fin n) := fun y => Finset.univ.filter (fun v => φ v = y)
  have hfib_pos : ∀ y : Fin q, 1 ≤ (fib y).card := fun y => by
    obtain ⟨v, hv⟩ := hφ_surj y
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hfib_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q))) fib := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have hsum_n : ∑ y : Fin q, (fib y).card = n := by
    have h := Finset.card_biUnion hfib_disj
    have hbiU : Finset.univ.biUnion fib = Finset.univ := by ext v; simp [fib]
    rw [hbiU, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hsum_m : mq + ∑ y : Fin q, (internalEdges tail head (fib y)).card = m := by
    let P := Finset.univ.filter (fun e : Fin m => φ (tail e) ≠ φ (head e))
    have hP_card : P.card = mq := by
      have h1 : Fintype.card {e : Fin m // φ (tail e) ≠ φ (head e)} = mq := by
        simpa using (Fintype.card_congr eφ).symm
      simpa [P, Fintype.card_subtype] using h1
    have hint_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q))) (fun y => internalEdges tail head (fib y)) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp he1).2.1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp he2).2.1).2)
    have hdisj_P : Disjoint P (Finset.univ.biUnion (fun y => internalEdges tail head (fib y))) := by
      rw [Finset.disjoint_left]
      intro e heP heU
      obtain ⟨y, _, heY⟩ := Finset.mem_biUnion.mp heU
      have ⟨ht, hh⟩ := (Finset.mem_filter.mp heY).2
      exact (Finset.mem_filter.mp heP).2
        ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hh).2.symm)
    have hunion_m : P ∪ Finset.univ.biUnion (fun y => internalEdges tail head (fib y)) = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, P, Finset.mem_filter, true_and,
        Finset.mem_biUnion, internalEdges, fib]
      by_cases heq : φ (tail e) = φ (head e)
      · right; exact ⟨φ (tail e), rfl, heq.symm⟩
      · left; exact heq
    have hcard := Finset.card_union_of_disjoint hdisj_P
    rw [hunion_m, Finset.card_univ, Fintype.card_fin, hP_card, Finset.card_biUnion hint_disj] at hcard
    exact hcard.symm
  have hfib_le : ∀ y : Fin q, (internalEdges tail head (fib y)).card ≤ 3 * ((fib y).card - 1) := by
    intro y
    by_cases h1 : (fib y).card = 1
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
      have h0 : (internalEdges tail head (fib y)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        have ⟨ht, hh⟩ := (Finset.mem_filter.mp he).2
        rw [hv, Finset.mem_singleton] at ht hh
        exact hloop e (ht.trans hh.symm)
      omega
    · have h2 : 2 ≤ (fib y).card := by have := hfib_pos y; omega
      have := hσ (fib y) h2
      omega
  have hsum_fib_le : ∑ y : Fin q, (internalEdges tail head (fib y)).card ≤ 3 * (n - q) := by
    calc ∑ y : Fin q, (internalEdges tail head (fib y)).card
        ≤ ∑ y : Fin q, 3 * ((fib y).card - 1) := Finset.sum_le_sum fun y _ => hfib_le y
      _ = 3 * ∑ y : Fin q, ((fib y).card - 1) := (Finset.mul_sum _ _ _).symm
      _ = 3 * (n - q) := by
          congr 1
          have hadd : (∑ y : Fin q, ((fib y).card - 1)) + q = n := by
            calc (∑ y : Fin q, ((fib y).card - 1)) + q
                = (∑ y : Fin q, ((fib y).card - 1)) + ∑ _y : Fin q, 1 := by simp
              _ = ∑ y : Fin q, ((fib y).card - 1 + 1) := (Finset.sum_add_distrib).symm
              _ = ∑ y : Fin q, (fib y).card := Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (hfib_pos y)
              _ = n := hsum_n
          omega
  refine ⟨by omega, fun heq_tight => ?_⟩
  -- Equality forces every fiber to have card 1, so φ is bijective!
  have hfib1 : ∀ y : Fin q, (fib y).card = 1 := by
    intro y
    by_contra hne
    have h2 : 2 ≤ (fib y).card := by have := hfib_pos y; omega
    have hstrict : (internalEdges tail head (fib y)).card < 3 * ((fib y).card - 1) := by
      have := hσ (fib y) h2; omega
    have hlt := Finset.sum_lt_sum (fun z _ => hfib_le z) ⟨y, Finset.mem_univ y, hstrict⟩
    have h3 : ∑ z : Fin q, 3 * ((fib z).card - 1) = 3 * (n - q) := by
      rw [← Finset.mul_sum]
      congr 1
      have hadd : (∑ z : Fin q, ((fib z).card - 1)) + q = n := by
        calc (∑ z : Fin q, ((fib z).card - 1)) + q
            = (∑ z : Fin q, ((fib z).card - 1)) + ∑ _z : Fin q, 1 := by simp
          _ = ∑ z : Fin q, ((fib z).card - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ z : Fin q, (fib z).card := Finset.sum_congr rfl fun z _ => Nat.sub_add_cancel (hfib_pos z)
          _ = n := hsum_n
      omega
    omega
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hfib1 (φ u))
    have hu : u ∈ fib (φ u) := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hv : v ∈ fib (φ u) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.symm⟩
    rw [hw, Finset.mem_singleton] at hu hv
    exact hu.trans hv.symm
  -- Transfer IsSimple and (3,6)-sparsity from (tq, hq) back to (tail, head) via bijection φ
  have hne_all : ∀ e : Fin m, φ (tail e) ≠ φ (head e) := fun e heq => hloop e (hφ_inj heq)
  constructor
  · intro e₁ e₂ hpar
    let j₁ := eφ.symm ⟨e₁, hne_all e₁⟩
    let j₂ := eφ.symm ⟨e₂, hne_all e₂⟩
    have hpar_q : (tq j₁ = tq j₂ ∧ hq j₁ = hq j₂) ∨ (tq j₁ = hq j₂ ∧ hq j₁ = tq j₂) := by
      simp only [tq, hq, j₁, j₂, Equiv.apply_symm_apply]
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg φ h1, congrArg φ h2⟩
      · exact Or.inr ⟨congrArg φ h1, congrArg φ h2⟩
    have hj : j₁ = j₂ := hsimp_q j₁ j₂ hpar_q
    have := congrArg (fun j => (eφ j).1) hj
    simpa [j₁, j₂] using this
  · intro X hX3
    let Xq := X.image φ
    have hXq_card : Xq.card = X.card := Finset.card_image_of_injective X hφ_inj
    have hsp := hsp_q Xq (by omega)
    rw [hXq_card] at hsp
    have hcard_eq : (internalEdges tail head X).card = (internalEdges tq hq Xq).card := by
      refine Finset.card_bij (fun e _ => eφ.symm ⟨e, hne_all e⟩) ?_ ?_ ?_
      · intro e he
        have ⟨ht, hh⟩ := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [tq, Equiv.apply_symm_apply]; exact Finset.mem_image_of_mem φ ht
        · simp only [hq, Equiv.apply_symm_apply]; exact Finset.mem_image_of_mem φ hh
      · intro e₁ _ e₂ _ heq
        have := congrArg (fun j => (eφ j).1) heq
        simpa using this
      · intro j hj
        have ⟨ht, hh⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨u, huX, hu⟩ := Finset.mem_image.mp ht
        obtain ⟨w, hwX, hw⟩ := Finset.mem_image.mp hh
        refine ⟨(eφ j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hφ_inj hu) ▸ huX, (hφ_inj hw) ▸ hwX⟩, ?_⟩
        simp
    omega

private def wheelOk (b : ZMod 3) (prev cur : Bool) : Bool :=
  decide (((if cur then (1 : ZMod 3) else -1) - (if prev then 1 else -1)) ≠ b)

private lemma wheel4_rim_exists :
    ∀ b0 b1 b2 b3 : ZMod 3, ∃ x0 x1 x2 x3 : Bool,
      wheelOk b0 x3 x0 && wheelOk b1 x0 x1 && wheelOk b2 x1 x2 && wheelOk b3 x2 x3 = true := by
  decide

private lemma wheel4_orient (b0 b1 b2 b3 : ZMod 3) :
    ∃ (x0 x1 x2 x3 s0 s1 s2 s3 : ℤ),
      (x0 = 1 ∨ x0 = -1) ∧ (x1 = 1 ∨ x1 = -1) ∧ (x2 = 1 ∨ x2 = -1) ∧ (x3 = 1 ∨ x3 = -1) ∧
      (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧
      ((x0 - x3 + s0 : ℤ) : ZMod 3) = b0 ∧
      ((x1 - x0 + s1 : ℤ) : ZMod 3) = b1 ∧
      ((x2 - x1 + s2 : ℤ) : ZMod 3) = b2 ∧
      ((x3 - x2 + s3 : ℤ) : ZMod 3) = b3 := by
  obtain ⟨r0, r1, r2, r3, hok⟩ := wheel4_rim_exists b0 b1 b2 b3
  simp only [Bool.and_eq_true, wheelOk, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  let toZ : Bool → ℤ := fun b => if b then 1 else -1
  have htoZ_sgn : ∀ b, toZ b = 1 ∨ toZ b = -1 := fun b => by cases b <;> simp [toZ]
  have htoZ_cast : ∀ b, ((toZ b : ℤ) : ZMod 3) = if b then 1 else -1 := fun b => by cases b <;> simp [toZ]
  have hpick_s : ∀ (b : ZMod 3) (prev cur : Bool),
      ((if cur then (1 : ZMod 3) else -1) - (if prev then 1 else -1)) ≠ b →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ((toZ cur - toZ prev + s : ℤ) : ZMod 3) = b := by
    intro b prev cur hne
    let d : ZMod 3 := b - ((if cur then (1 : ZMod 3) else -1) - (if prev then 1 else -1))
    have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hcases : d = 1 ∨ d = -1 := by
      generalize d = z at hd0 ⊢
      fin_cases z
      · exact absurd rfl hd0
      · exact Or.inl rfl
      · exact Or.inr (by change (2 : ZMod 3) = -1; decide)
    rcases hcases with hd1 | hdm1
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [Int.cast_add, Int.cast_sub, htoZ_cast, htoZ_cast, Int.cast_one]
      have : b = ((if cur then (1 : ZMod 3) else -1) - (if prev then 1 else -1)) + d := by simp [d]
      rw [this, hd1]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [Int.cast_add, Int.cast_sub, htoZ_cast, htoZ_cast, Int.cast_neg, Int.cast_one]
      have : b = ((if cur then (1 : ZMod 3) else -1) - (if prev then 1 else -1)) + d := by simp [d]
      rw [this, hdm1]
  obtain ⟨s0, hs0, he0⟩ := hpick_s b0 r3 r0 h0
  obtain ⟨s1, hs1, he1⟩ := hpick_s b1 r0 r1 h1
  obtain ⟨s2, hs2, he2⟩ := hpick_s b2 r1 r2 h2
  obtain ⟨s3, hs3, he3⟩ := hpick_s b3 r2 r3 h3
  exact ⟨toZ r0, toZ r1, toZ r2, toZ r3, s0, s1, s2, s3,
    htoZ_sgn r0, htoZ_sgn r1, htoZ_sgn r2, htoZ_sgn r3, hs0, hs1, hs2, hs3, he0, he1, he2, he3⟩

private lemma tight_five_stronglyZ3Connected {m : ℕ} {tail head : Fin m → Fin 5}
    (ht : IsTight36 tail head) : IsStronglyZ3Connected tail head := by
  classical
  have ⟨_, hloop, hsimp, hm, _⟩ := ht
  have hm9 : m = 9 := by omega
  -- Ordered pairs (a, b) with a < b in Fin 5
  let allPairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter (fun p => p.1 < p.2)
  have hallPairs_card : allPairs.card = 10 := by decide
  let edgePair : Fin m → Fin 5 × Fin 5 := fun e => (min (tail e) (head e), max (tail e) (head e))
  have hedgePair_mem : ∀ e : Fin m, edgePair e ∈ allPairs := by
    intro e
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [edgePair]
    exact lt_of_le_of_ne (min_le_max) (fun h => hloop e (by
      rcases le_total (tail e) (head e) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at h; exact h
      · rw [min_eq_right hle, max_eq_left hle] at h; exact h.symm))
  have hedgePair_inj : Function.Injective edgePair := by
    intro e₁ e₂ heq
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    apply hsimp e₁ e₂
    rcases le_total (tail e₁) (head e₁) with hle1 | hle1 <;>
      rcases le_total (tail e₂) (head e₂) with hle2 | hle2
    · rw [min_eq_left hle1, min_eq_left hle2] at h1
      rw [max_eq_right hle1, max_eq_right hle2] at h2
      exact Or.inl ⟨h1, h2⟩
    · rw [min_eq_left hle1, min_eq_right hle2] at h1
      rw [max_eq_right hle1, max_eq_left hle2] at h2
      exact Or.inr ⟨h1, h2⟩
    · rw [min_eq_right hle1, min_eq_left hle2] at h1
      rw [max_eq_left hle1, max_eq_right hle2] at h2
      exact Or.inr ⟨h2, h1⟩
    · rw [min_eq_right hle1, min_eq_right hle2] at h1
      rw [max_eq_left hle1, max_eq_left hle2] at h2
      exact Or.inl ⟨h2, h1⟩
  have hmiss : ∃ p ∈ allPairs, p ∉ Finset.univ.image edgePair := by
    by_contra! hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hedgePair_inj, Finset.card_univ, Fintype.card_fin,
      hallPairs_card] at hle
    omega
  obtain ⟨⟨v0, v2⟩, hv02_mem, hv02_not⟩ := hmiss
  have hv02_lt : v0 < v2 := (Finset.mem_filter.mp hv02_mem).2
  have hv02_ne : v0 ≠ v2 := hv02_lt.ne
  -- Every other pair in allPairs \ {(v0, v2)} is hit by edgePair!
  have himg_eq : Finset.univ.image edgePair = allPairs.erase (v0, v2) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      refine Finset.mem_erase.mpr ⟨fun heq => hv02_not (heq ▸ hp), ?_⟩
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
      exact hedgePair_mem e
    · rw [Finset.card_erase_of_mem hv02_mem, hallPairs_card,
        Finset.card_image_of_injective _ hedgePair_inj, Finset.card_univ, Fintype.card_fin]
      omega
  -- Pick the 3 remaining vertices {hub, v1, v3}
  let rem3 : Finset (Fin 5) := Finset.univ \ {v0, v2}
  have hrem3_card : rem3.card = 3 := by
    simp [rem3, Finset.card_sdiff, Finset.card_pair hv02_ne]
  let e3 : Fin 3 ≃ rem3 := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hrem3_card)).symm
  let hub := (e3 0).1
  let v1 := (e3 1).1
  let v3 := (e3 2).1
  have hne_pair : ∀ x y : Fin 5, x ≠ y → (x = v0 ∧ y = v2 → False) → (x = v2 ∧ y = v0 → False) →
      ∃ e : Fin m, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x) := by
    intro x y hxy h1 h2
    let p : Fin 5 × Fin 5 := (min x y, max x y)
    have hp_all : p ∈ allPairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [p]
      refine lt_of_le_of_ne min_le_max ?_
      intro h; rcases le_total x y with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at h; exact hxy h
      · rw [min_eq_right hle, max_eq_left hle] at h; exact hxy h.symm
    have hp_ne : p ≠ (v0, v2) := by
      intro heq
      have hmin := (Prod.mk.inj heq).1
      have hmax := (Prod.mk.inj heq).2
      change min x y = v0 at hmin
      change max x y = v2 at hmax
      rcases le_total x y with hle | hle
      · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax; exact h1 ⟨hmin, hmax⟩
      · rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax; exact h2 ⟨hmax, hmin⟩
    have hp_img : p ∈ Finset.univ.image edgePair := himg_eq ▸ Finset.mem_erase.mpr ⟨hp_ne, hp_all⟩
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hp_img
    refine ⟨e, ?_⟩
    have hmin := (Prod.mk.inj he).1
    have hmax := (Prod.mk.inj he).2
    change min (tail e) (head e) = min x y at hmin
    change max (tail e) (head e) = max x y at hmax
    rcases le_total (tail e) (head e) with hle1 | hle1 <;> rcases le_total x y with hle2 | hle2
    · rw [min_eq_left hle1, min_eq_left hle2] at hmin; rw [max_eq_right hle1, max_eq_right hle2] at hmax
      exact Or.inl ⟨hmin, hmax⟩
    · rw [min_eq_left hle1, min_eq_right hle2] at hmin; rw [max_eq_right hle1, max_eq_left hle2] at hmax
      exact Or.inr ⟨hmin, hmax⟩
    · rw [min_eq_right hle1, min_eq_left hle2] at hmin; rw [max_eq_left hle1, max_eq_right hle2] at hmax
      exact Or.inr ⟨hmax, hmin⟩
    · rw [min_eq_right hle1, min_eq_right hle2] at hmin; rw [max_eq_left hle1, max_eq_left hle2] at hmax
      exact Or.inl ⟨hmax, hmin⟩
  -- Distinctness of {hub, v0, v1, v2, v3}
  have hhub_not : hub ≠ v0 ∧ hub ≠ v2 := by
    have h := (Finset.mem_sdiff.mp (e3 0).2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hv1_not : v1 ≠ v0 ∧ v1 ≠ v2 := by
    have h := (Finset.mem_sdiff.mp (e3 1).2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hv3_not : v3 ≠ v0 ∧ v3 ≠ v2 := by
    have h := (Finset.mem_sdiff.mp (e3 2).2).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hhub_v1 : hub ≠ v1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (e3.injective (Subtype.ext h))
  have hhub_v3 : hub ≠ v3 := fun h => (by decide : (0 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
  have hv1_v3 : v1 ≠ v3 := fun h => (by decide : (1 : Fin 3) ≠ 2) (e3.injective (Subtype.ext h))
  -- Extract the 8 wheel edges
  obtain ⟨e01, he01⟩ := hne_pair v0 v1 hv1_not.1.symm (fun ⟨_, h⟩ => hv1_not.2 h) (fun ⟨h, _⟩ => hv02_ne h)
  obtain ⟨e12, he12⟩ := hne_pair v1 v2 hv1_not.2 (fun ⟨h, _⟩ => hv1_not.1 h) (fun ⟨_, h⟩ => hv02_ne h.symm)
  obtain ⟨e23, he23⟩ := hne_pair v2 v3 hv3_not.2.symm (fun ⟨h, _⟩ => hv02_ne h.symm) (fun ⟨_, h⟩ => hv3_not.1 h)
  obtain ⟨e30, he30⟩ := hne_pair v3 v0 hv3_not.1 (fun ⟨h, _⟩ => hv3_not.1 h) (fun ⟨h, _⟩ => hv3_not.2 h)
  obtain ⟨eh0, heh0⟩ := hne_pair v0 hub hhub_not.1.symm (fun ⟨_, h⟩ => hhub_not.2 h) (fun ⟨h, _⟩ => hv02_ne h)
  obtain ⟨eh1, heh1⟩ := hne_pair v1 hub hhub_v1.symm (fun ⟨h, _⟩ => hv1_not.1 h) (fun ⟨h, _⟩ => hv1_not.2 h)
  obtain ⟨eh2, heh2⟩ := hne_pair v2 hub hhub_not.2.symm (fun ⟨h, _⟩ => hv02_ne h.symm) (fun ⟨_, h⟩ => hhub_not.1 h)
  obtain ⟨eh3, heh3⟩ := hne_pair v3 hub hhub_v3.symm (fun ⟨h, _⟩ => hv3_not.1 h) (fun ⟨h, _⟩ => hv3_not.2 h)
  obtain ⟨e13, he13⟩ := hne_pair v1 v3 hv1_v3 (fun ⟨h, _⟩ => hv1_not.1 h) (fun ⟨h, _⟩ => hv1_not.2 h)
  -- Helper: orient an edge e between x and y to achieve net +val at x, -val at y
  let orientXY : Fin m → Fin 5 → ℤ → ℤ := fun e x val => if tail e = x then val else -val
  have horient_sgn : ∀ e x val, (val = 1 ∨ val = -1) → orientXY e x val = 1 ∨ orientXY e x val = -1 := by
    intro e x val hv; simp only [orientXY]; split_ifs <;> rcases hv with rfl | rfl <;> simp
  have horient_term : ∀ e x y val, x ≠ y →
      ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) →
      ∀ v : Fin 5, ((if tail e = v then (1 : ℤ) else 0) - (if head e = v then 1 else 0)) * orientXY e x val =
        (if x = v then val else 0) - (if y = v then val else 0) := by
    intro e x y val hxy hpair v
    rcases hpair with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
    · simp only [orientXY, ht', hh', ↓reduceIte]
      by_cases h1 : x = v <;> by_cases h2 : y = v
      · exact absurd (h1.trans h2.symm) hxy
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · simp only [orientXY, ht', hh', hxy.symm, ↓reduceIte]
      by_cases h1 : x = v <;> by_cases h2 : y = v
      · exact absurd (h1.trans h2.symm) hxy
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  -- Show the 9 edges are pairwise distinct and exhaust Fin m via vertex coloring vIdx : Fin 5 → Fin 5
  let edgeList : Fin 9 → Fin m := fun i =>
    match i.1 with
    | 0 => e01 | 1 => e12 | 2 => e23 | 3 => e30 | 4 => eh0 | 5 => eh1 | 6 => eh2 | 7 => eh3 | _ => e13
  let vIdx : Fin 5 → Fin 5 := fun w =>
    if w = hub then 0 else if w = v0 then 1 else if w = v1 then 2 else if w = v2 then 3 else 4
  have hvIdx_hub : vIdx hub = 0 := by simp [vIdx]
  have hvIdx_v0 : vIdx v0 = 1 := by simp [vIdx, hhub_not.1.symm]
  have hvIdx_v1 : vIdx v1 = 2 := by simp [vIdx, hhub_v1.symm, hv1_not.1]
  have hvIdx_v2 : vIdx v2 = 3 := by simp [vIdx, hhub_not.2.symm, hv02_ne.symm, hv1_not.2.symm]
  have hvIdx_v3 : vIdx v3 = 4 := by simp [vIdx, hhub_v3.symm, hv3_not.1, hv1_v3.symm, hv3_not.2]
  let codeOf : Fin 9 → Fin 5 × Fin 5 := fun i =>
    match i.1 with
    | 0 => (1, 2) | 1 => (2, 3) | 2 => (3, 4) | 3 => (1, 4)
    | 4 => (0, 1) | 5 => (0, 2) | 6 => (0, 3) | 7 => (0, 4) | _ => (2, 4)
  have hcode_eq : ∀ i : Fin 9,
      (min (vIdx (tail (edgeList i))) (vIdx (head (edgeList i))),
       max (vIdx (tail (edgeList i))) (vIdx (head (edgeList i)))) = codeOf i := by
    have hhelper : ∀ e x y (a b : Fin 5), a ≤ b → vIdx x = a → vIdx y = b →
        ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) →
        (min (vIdx (tail e)) (vIdx (head e)), max (vIdx (tail e)) (vIdx (head e))) = (a, b) := by
      intro e x y a b hab hx hy hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hx, hy, min_eq_left hab, max_eq_right hab]
      · rw [hx, hy, min_eq_right hab, max_eq_left hab]
    intro i
    fin_cases i
    · exact hhelper e01 v0 v1 1 2 (by decide) hvIdx_v0 hvIdx_v1 he01
    · exact hhelper e12 v1 v2 2 3 (by decide) hvIdx_v1 hvIdx_v2 he12
    · exact hhelper e23 v2 v3 3 4 (by decide) hvIdx_v2 hvIdx_v3 he23
    · exact hhelper e30 v0 v3 1 4 (by decide) hvIdx_v0 hvIdx_v3 (Or.symm he30)
    · exact hhelper eh0 hub v0 0 1 (by decide) hvIdx_hub hvIdx_v0 (Or.symm heh0)
    · exact hhelper eh1 hub v1 0 2 (by decide) hvIdx_hub hvIdx_v1 (Or.symm heh1)
    · exact hhelper eh2 hub v2 0 3 (by decide) hvIdx_hub hvIdx_v2 (Or.symm heh2)
    · exact hhelper eh3 hub v3 0 4 (by decide) hvIdx_hub hvIdx_v3 (Or.symm heh3)
    · exact hhelper e13 v1 v3 2 4 (by decide) hvIdx_v1 hvIdx_v3 he13
  have hcode_inj : Function.Injective codeOf := by decide
  have hedgeList_inj : Function.Injective edgeList := by
    intro i j hij
    apply hcode_inj
    rw [← hcode_eq i, ← hcode_eq j, hij]
  let eqEdges : Fin 9 ≃ Fin m :=
    Equiv.ofBijective edgeList ((Fintype.bijective_iff_injective_and_card edgeList).mpr
      ⟨hedgeList_inj, by simp [hm9]⟩)
  -- Realize any balanced β
  intro β hβ
  -- Subtract chord e13 oriented v1 → v3 (+1 at v1, -1 at v3)
  let b0 : ZMod 3 := β v0
  let b1 : ZMod 3 := β v1 - 1
  let b2 : ZMod 3 := β v2
  let b3 : ZMod 3 := β v3 + 1
  obtain ⟨x0, x1, x2, x3, s0, s1, s2, s3, hx0, hx1, hx2, hx3, hs0, hs1, hs2, hs3,
    heq0, heq1, heq2, heq3⟩ := wheel4_orient b0 b1 b2 b3
  let signFn : Fin 9 → ℤ := fun i =>
    match i.1 with
    | 0 => orientXY e01 v0 x0 | 1 => orientXY e12 v1 x1 | 2 => orientXY e23 v2 x2
    | 3 => orientXY e30 v3 x3 | 4 => orientXY eh0 v0 s0 | 5 => orientXY eh1 v1 s1
    | 6 => orientXY eh2 v2 s2 | 7 => orientXY eh3 v3 s3 | _ => orientXY e13 v1 1
  let s : Fin m → ℤ := fun e => signFn (eqEdges.symm e)
  have hs_sgn : ∀ e, s e = 1 ∨ s e = -1 := by
    intro e
    change signFn (eqEdges.symm e) = 1 ∨ signFn (eqEdges.symm e) = -1
    generalize eqEdges.symm e = i
    fin_cases i
    · exact horient_sgn _ _ _ hx0
    · exact horient_sgn _ _ _ hx1
    · exact horient_sgn _ _ _ hx2
    · exact horient_sgn _ _ _ hx3
    · exact horient_sgn _ _ _ hs0
    · exact horient_sgn _ _ _ hs1
    · exact horient_sgn _ _ _ hs2
    · exact horient_sgn _ _ _ hs3
    · exact horient_sgn _ _ _ (Or.inl rfl)
  have hbdry_eval : ∀ v : Fin 5, (incMat tail head *ᵥ s) v =
      ((if v0 = v then x0 else 0) - (if v1 = v then x0 else 0)) +
      ((if v1 = v then x1 else 0) - (if v2 = v then x1 else 0)) +
      ((if v2 = v then x2 else 0) - (if v3 = v then x2 else 0)) +
      ((if v3 = v then x3 else 0) - (if v0 = v then x3 else 0)) +
      ((if v0 = v then s0 else 0) - (if hub = v then s0 else 0)) +
      ((if v1 = v then s1 else 0) - (if hub = v then s1 else 0)) +
      ((if v2 = v then s2 else 0) - (if hub = v then s2 else 0)) +
      ((if v3 = v then s3 else 0) - (if hub = v then s3 else 0)) +
      ((if v1 = v then (1 : ℤ) else 0) - (if v3 = v then 1 else 0)) := by
    intro v
    simp only [incMat, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eqEdges]
    simp only [s, Equiv.symm_apply_apply]
    simp only [eqEdges, Equiv.ofBijective_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
      edgeList, signFn]
    rw [horient_term e01 v0 v1 x0 hv1_not.1.symm he01 v,
        horient_term e12 v1 v2 x1 hv1_not.2 he12 v,
        horient_term e23 v2 v3 x2 hv3_not.2.symm he23 v,
        horient_term e30 v3 v0 x3 hv3_not.1 he30 v,
        horient_term eh0 v0 hub s0 hhub_not.1.symm heh0 v,
        horient_term eh1 v1 hub s1 hhub_v1.symm heh1 v,
        horient_term eh2 v2 hub s2 hhub_not.2.symm heh2 v,
        horient_term eh3 v3 hub s3 hhub_v3.symm heh3 v,
        horient_term e13 v1 v3 1 hv1_v3 he13 v]
    ring
  have hok_v0 : (((incMat tail head *ᵥ s) v0 : ℤ) : ZMod 3) = β v0 := by
    rw [hbdry_eval v0]
    simp only [↓reduceIte, hv1_not.1, hv02_ne.symm, hv3_not.1, hhub_not.1, sub_zero, zero_sub,
      add_zero]
    have : x0 + -x3 + s0 = x0 - x3 + s0 := by ring
    rw [this]; exact heq0
  have hok_v1 : (((incMat tail head *ᵥ s) v1 : ℤ) : ZMod 3) = β v1 := by
    rw [hbdry_eval v1]
    simp only [↓reduceIte, hv1_not.1.symm, hv1_not.2.symm, hv1_v3.symm, hhub_v1, sub_zero, zero_sub,
      add_zero]
    have : -x0 + x1 + s1 + 1 = (x1 - x0 + s1) + 1 := by ring
    rw [this, Int.cast_add, heq1, Int.cast_one]
    simp [b1]
  have hok_v2 : (((incMat tail head *ᵥ s) v2 : ℤ) : ZMod 3) = β v2 := by
    rw [hbdry_eval v2]
    simp only [↓reduceIte, hv02_ne, hv1_not.2, hv3_not.2, hhub_not.2, sub_zero, zero_sub,
      add_zero, zero_add]
    have : -x1 + x2 + s2 = x2 - x1 + s2 := by ring
    rw [this]; exact heq2
  have hok_v3 : (((incMat tail head *ᵥ s) v3 : ℤ) : ZMod 3) = β v3 := by
    rw [hbdry_eval v3]
    simp only [↓reduceIte, hv3_not.1.symm, hv1_v3, hv3_not.2.symm, hhub_v3, sub_zero, zero_sub,
      add_zero, zero_add]
    have : -x2 + x3 + s3 + -1 = (x3 - x2 + s3) - 1 := by ring
    rw [this, Int.cast_sub, heq3, Int.cast_one]
    simp [b3]
  -- hub follows from ∑ bdry = 0 = ∑ β
  have hok_hub : (((incMat tail head *ᵥ s) hub : ℤ) : ZMod 3) = β hub := by
    have hsum0 : ∑ v : Fin 5, (((incMat tail head *ᵥ s) v : ℤ) : ZMod 3) = 0 := by
      rw [← Int.cast_sum, sum_incMat_mulVec_int]
      simp
    have h5 : (Finset.univ : Finset (Fin 5)) = {hub, v0, v1, v2, v3} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_insert_of_notMem (by simp [hhub_not.1, hhub_not.2, hhub_v1, hhub_v3])]
      rw [Finset.card_insert_of_notMem (by simp [hv1_not.1.symm, hv02_ne, hv3_not.1.symm])]
      rw [Finset.card_insert_of_notMem (by simp [hv1_not.2, hv1_v3])]
      rw [Finset.card_pair hv3_not.2.symm]
    have hs1 : ∑ v : Fin 5, (((incMat tail head *ᵥ s) v : ℤ) : ZMod 3) =
        (((incMat tail head *ᵥ s) hub : ℤ) : ZMod 3) + β v0 + β v1 + β v2 + β v3 := by
      rw [h5]
      rw [Finset.sum_insert (by simp [hhub_not.1, hhub_not.2, hhub_v1, hhub_v3])]
      rw [Finset.sum_insert (by simp [hv1_not.1.symm, hv02_ne, hv3_not.1.symm])]
      rw [Finset.sum_insert (by simp [hv1_not.2, hv1_v3])]
      rw [Finset.sum_pair hv3_not.2.symm]
      rw [hok_v0, hok_v1, hok_v2, hok_v3]
      ring
    have hs2 : ∑ v : Fin 5, β v = β hub + β v0 + β v1 + β v2 + β v3 := by
      rw [h5]
      rw [Finset.sum_insert (by simp [hhub_not.1, hhub_not.2, hhub_v1, hhub_v3])]
      rw [Finset.sum_insert (by simp [hv1_not.1.symm, hv02_ne, hv3_not.1.symm])]
      rw [Finset.sum_insert (by simp [hv1_not.2, hv1_v3])]
      rw [Finset.sum_pair hv3_not.2.symm]
      ring
    rw [hsum0] at hs1
    rw [hβ] at hs2
    have hdiff : (((incMat tail head *ᵥ s) hub : ℤ) : ZMod 3) - β hub = 0 := by
      linear_combination hs2 - hs1
    exact sub_eq_zero.mp hdiff
  refine ⟨s, hs_sgn, fun v => ?_⟩
  by_cases h0 : v = v0
  · subst h0; exact hok_v0
  by_cases h1 : v = v1
  · subst h1; exact hok_v1
  by_cases h2 : v = v2
  · subst h2; exact hok_v2
  by_cases h3 : v = v3
  · subst h3; exact hok_v3
  have hv_rem : v ∈ rem3 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [h0, h2]⟩
  let hidx := e3.symm ⟨v, hv_rem⟩
  have hval : v = (e3 hidx).1 := by simp [hidx]
  generalize hidx_eq : hidx = k
  rw [hidx_eq] at hval
  fin_cases k
  · change v = hub at hval; rw [hval]; exact hok_hub
  · change v = v1 at hval; exact absurd hval h1
  · change v = v3 at hval; exact absurd hval h3

private lemma tight_split_step {h m : ℕ} {tail head : Fin m → Fin h}
    (ht : IsTight36 tail head) (hh6 : 6 ≤ h)
    (ih : ∀ m' (t' h' : Fin m' → Fin (h - 1)), IsTight36 t' h' → IsStronglyZ3Connected t' h')
    (u : Fin h) (r ℓ : ℕ)
    (hr_eq : cutCount tail head {u} = (r : ℤ))
    (hr_le5 : r ≤ 5) (h2ℓ : 2 * ℓ ≤ r) (hℓ_pos : 1 ≤ ℓ) (hrm : r - ℓ = 2 ∨ r - ℓ = 3)
    (β : Fin h → ZMod 3) (hβ : ∑ v, β v = 0)
    (hβu_zero : r = 2 * ℓ → β u = 0)
    (hβu_ne : 2 * ℓ < r → β u ≠ 0) :
    RealizesBoundary tail head β := by
  classical
  have ⟨hh, hloop, hsimp, hm, hsp⟩ := ht
  -- Vertex bijection Fin (h - 1) ≃ univ.erase u
  let V' : Finset (Fin h) := Finset.univ.erase u
  have hV'_card : V'.card = h - 1 := by simp [V', Finset.card_erase_of_mem]
  let eV : Fin (h - 1) ≃ V' := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hV'_card)).symm
  -- Incident edges of u
  let incU : Finset (Fin m) := Finset.univ.filter (fun e => tail e = u ∨ head e = u)
  have hincU_card : incU.card = r := by
    have h1 : cutCount tail head {u} = (incU.card : ℤ) := by
      unfold cutCount incU
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne := hloop e
      simp only [Finset.mem_singleton, Nat.cast_one]
      by_cases h1' : tail e = u <;> by_cases h2' : head e = u
      · exfalso; exact hne (h1'.trans h2'.symm)
      · simp [h1', h2']
      · simp [h1', h2']
      · simp [h1', h2']
    omega
  let eInc : Fin r ≃ incU := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hincU_card)).symm
  let nb : Fin r → Fin h := fun j =>
    if tail (eInc j).1 = u then head (eInc j).1 else tail (eInc j).1
  have hnb_ne : ∀ j : Fin r, nb j ≠ u := by
    intro j
    have hj := (Finset.mem_filter.mp (eInc j).2).2
    simp only [nb]
    rcases hj with h1 | h2
    · rw [if_pos h1]; exact fun h => hloop _ (h1.trans h.symm)
    · have hnt : tail (eInc j).1 ≠ u := fun h => hloop _ (h.trans h2.symm)
      rw [if_neg hnt]; exact hnt
  have hnb_inj : Function.Injective nb := by
    intro j₁ j₂ heq
    have h1 := (Finset.mem_filter.mp (eInc j₁).2).2
    have h2 := (Finset.mem_filter.mp (eInc j₂).2).2
    apply eInc.injective; apply Subtype.ext; apply hsimp
    rcases h1 with ht1 | hh1 <;> rcases h2 with ht2 | hh2
    · simp only [nb, ht1, ht2, ↓reduceIte] at heq; exact Or.inl ⟨ht1.trans ht2.symm, heq⟩
    · have hnt2 : tail (eInc j₂).1 ≠ u := fun h => hloop _ (h.trans hh2.symm)
      simp only [nb, ht1, hnt2, ↓reduceIte] at heq; exact Or.inr ⟨ht1.trans hh2.symm, heq⟩
    · have hnt1 : tail (eInc j₁).1 ≠ u := fun h => hloop _ (h.trans hh1.symm)
      simp only [nb, hnt1, ht2, ↓reduceIte] at heq; exact Or.inr ⟨heq, hh1.trans ht2.symm⟩
    · have hnt1 : tail (eInc j₁).1 ≠ u := fun h => hloop _ (h.trans hh1.symm)
      have hnt2 : tail (eInc j₂).1 ≠ u := fun h => hloop _ (h.trans hh2.symm)
      simp only [nb, hnt1, hnt2, ↓reduceIte] at heq; exact Or.inl ⟨heq, hh1.trans hh2.symm⟩
  let nb' : Fin r → Fin (h - 1) := fun j => eV.symm ⟨nb j, Finset.mem_erase.mpr ⟨hnb_ne j, Finset.mem_univ _⟩⟩
  have hnb'_inj : Function.Injective nb' := fun j₁ j₂ h => hnb_inj (congrArg Subtype.val (eV.symm.injective h))
  -- Edges outside incU
  let remE : Finset (Fin m) := Finset.univ \ incU
  have hremE_card : remE.card = m - r := by
    simp [remE, Finset.card_sdiff, hincU_card]
  have hr_le_m : r ≤ m := by omega
  let eRemE : Fin (m - r) ≃ remE := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hremE_card)).symm
  -- Orient the (r - 2ℓ) unpaired incident edges to give net β u at u
  -- Number of unpaired edges is ucnt = r - 2ℓ ∈ {0, 1, 2}
  set ucnt := r - 2 * ℓ
  have hucnt_le : ucnt ≤ 2 := by omega
  -- Choose common outward-from-u sign s_unp ∈ {1, -1} so that ucnt * s_unp ≡ β u (mod 3)
  have hex_sunp : ∃ sunp : ℤ, (sunp = 1 ∨ sunp = -1) ∧ ((ucnt : ℤ) * sunp : ZMod 3) = β u := by
    by_cases h0 : ucnt = 0
    · refine ⟨1, Or.inl rfl, ?_⟩
      have : r = 2 * ℓ := by omega
      rw [h0, hβu_zero this]; simp
    · have hne : β u ≠ 0 := hβu_ne (by omega)
      have h12 : ucnt = 1 ∨ ucnt = 2 := by omega
      have hβ12 : β u = 1 ∨ β u = 2 := by
        generalize β u = z at hne ⊢
        fin_cases z
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h12 with h1 | h2 <;> rcases hβ12 with hb1 | hb2
      · exact ⟨1, Or.inl rfl, by rw [h1, hb1]; decide⟩
      · exact ⟨-1, Or.inr rfl, by rw [h1, hb2]; decide⟩
      · exact ⟨-1, Or.inr rfl, by rw [h2, hb1]; decide⟩
      · exact ⟨1, Or.inl rfl, by rw [h2, hb2]; decide⟩
  obtain ⟨sunp, hsunp_sgn, hsunp_eq⟩ := hex_sunp
  -- Unpaired indices: j : Fin r with 2 * ℓ ≤ j.1
  -- Sign on an edge e ∈ incU to achieve outward-from-u value val: if tail e = u then val else -val
  let orientFromU : Fin r → ℤ → ℤ := fun j val => if tail (eInc j).1 = u then val else -val
  have horientU_sgn : ∀ j val, (val = 1 ∨ val = -1) → orientFromU j val = 1 ∨ orientFromU j val = -1 := by
    intro j val hv; simp only [orientFromU]; split_ifs <;> rcases hv with rfl | rfl <;> simp
  have horientU_bdry : ∀ j val (v : Fin h),
      ((if tail (eInc j).1 = v then (1 : ℤ) else 0) - (if head (eInc j).1 = v then 1 else 0)) *
        orientFromU j val =
      (if u = v then val else 0) - (if nb j = v then val else 0) := by
    intro j val v
    have hj := (Finset.mem_filter.mp (eInc j).2).2
    have hne := hnb_ne j
    rcases hj with ht' | hh'
    · simp only [orientFromU, nb, ht', ↓reduceIte]
      by_cases h1 : u = v <;> by_cases h2 : head (eInc j).1 = v
      · exfalso; exact hloop _ (ht'.trans (h1.trans h2.symm))
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · have hnt : tail (eInc j).1 ≠ u := fun h => hloop _ (h.trans hh'.symm)
      simp only [orientFromU, nb, hnt, hh', ↓reduceIte]
      by_cases h1 : u = v <;> by_cases h2 : tail (eInc j).1 = v
      · exfalso; exact hnt (h2.trans h1.symm)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  -- Boundary contribution of unpaired edges
  let unpSet : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => 2 * ℓ ≤ j.1)
  have hunp_card : unpSet.card = ucnt := by
    have heq : unpSet = (Finset.range ucnt).attach.image
        (fun x => (⟨2 * ℓ + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin r)) := by
      ext j
      simp only [unpSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; have := j.2; exact ⟨j.1 - 2 * ℓ, by omega, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, hk, rfl⟩; simp
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (by have := congrArg Fin.val hxy; dsimp at this; omega)
  let bUnp : Fin h → ℤ := fun v =>
    ∑ j ∈ unpSet, ((if u = v then sunp else 0) - (if nb j = v then sunp else 0))
  have hbUnp_u : ((bUnp u : ℤ) : ZMod 3) = β u := by
    have h1 : bUnp u = (ucnt : ℤ) * sunp := by
      have h2 : bUnp u = ∑ _j ∈ unpSet, sunp :=
        Finset.sum_congr rfl fun j _ => by simp [hnb_ne j]
      rw [h2, Finset.sum_const, hunp_card, nsmul_eq_mul]
    rw [h1, Int.cast_mul]
    exact hsunp_eq
  have hbUnp_sum : ∑ v : Fin h, bUnp v = 0 := by
    simp only [bUnp]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => by simp [Finset.sum_sub_distrib]
  -- Build H' on Fin (h - 1) with m' = (m - r) + ℓ edges
  set m' := (m - r) + ℓ
  let t' : Fin m' → Fin (h - 1) := fun e =>
    if he : e.1 < m - r then
      let orig := (eRemE ⟨e.1, he⟩).1
      eV.symm ⟨tail orig, Finset.mem_erase.mpr ⟨fun h1 => (Finset.mem_sdiff.mp (eRemE ⟨e.1, he⟩).2).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩), Finset.mem_univ _⟩⟩
    else
      let k := e.1 - (m - r)
      nb' ⟨2 * k, by omega⟩
  let h' : Fin m' → Fin (h - 1) := fun e =>
    if he : e.1 < m - r then
      let orig := (eRemE ⟨e.1, he⟩).1
      eV.symm ⟨head orig, Finset.mem_erase.mpr ⟨fun h1 => (Finset.mem_sdiff.mp (eRemE ⟨e.1, he⟩).2).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩), Finset.mem_univ _⟩⟩
    else
      let k := e.1 - (m - r)
      nb' ⟨2 * k + 1, by omega⟩
  let β' : Fin (h - 1) → ZMod 3 := fun v => β (eV v).1 - ((bUnp (eV v).1 : ℤ) : ZMod 3)
  have hβ'_sum : ∑ v : Fin (h - 1), β' v = 0 := by
    have h1 : ∑ v : Fin (h - 1), β' v = ∑ w ∈ V', (β w - ((bUnp w : ℤ) : ZMod 3)) := by
      have h2 := Equiv.sum_comp eV (fun x : V' => β x.1 - ((bUnp x.1 : ℤ) : ZMod 3))
      rw [show (∑ v : Fin (h - 1), β' v) = ∑ v : Fin (h - 1), (β (eV v).1 - ((bUnp (eV v).1 : ℤ) : ZMod 3)) from rfl, h2]
      exact Finset.sum_coe_sort V' (fun w => β w - ((bUnp w : ℤ) : ZMod 3))
    rw [h1]
    have htot : ∑ w : Fin h, (β w - ((bUnp w : ℤ) : ZMod 3)) = 0 := by
      rw [Finset.sum_sub_distrib, hβ, ← Int.cast_sum, hbUnp_sum, Int.cast_zero, sub_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at htot
    rw [hbUnp_u, sub_self, zero_add] at htot
    exact htot
  have hloop' : ∀ e : Fin m', t' e ≠ h' e := by
    intro e
    simp only [t', h']
    split_ifs with he
    · intro heq
      have hval := congrArg Subtype.val (eV.symm.injective heq)
      exact hloop _ hval
    · intro heq
      have h1 := congrArg Fin.val (hnb'_inj heq)
      dsimp only at h1
      omega
  -- Lifting lemma: RealizesBoundary t' h' β' → RealizesBoundary tail head β
  have hlift : RealizesBoundary t' h' β' → RealizesBoundary tail head β := by
    rintro ⟨s', hs'_sgn, hs'_bdry⟩
    let s : Fin m → ℤ := fun e =>
      if he : e ∈ incU then
        let j := eInc.symm ⟨e, he⟩
        if hj : j.1 < 2 * ℓ then
          let k := j.1 / 2
          let sNew := s' ⟨(m - r) + k, by omega⟩
          -- For j = 2k (first of pair): orient nb(2k) → u with value sNew (so orientFromU with -sNew!)
          -- For j = 2k+1 (second of pair): orient u → nb(2k+1) with value sNew (so orientFromU with +sNew!)
          if j.1 % 2 = 0 then orientFromU j (-sNew) else orientFromU j sNew
        else
          orientFromU j sunp
      else
        let i := eRemE.symm ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩
        s' ⟨i.1, by omega⟩
    refine ⟨s, fun e => ?_, fun v => ?_⟩
    · simp only [s]
      split_ifs with he hj hmod
      · refine horientU_sgn _ _ ?_
        rcases hs'_sgn ⟨(m - r) + (eInc.symm ⟨e, he⟩).1 / 2, by omega⟩ with h1 | h1 <;> simp [h1]
      · exact horientU_sgn _ _ (hs'_sgn _)
      · exact horientU_sgn _ _ hsunp_sgn
      · exact hs'_sgn _
    · -- Split incMat *ᵥ s into remE + paired incU + unpaired incU
      have hsplit : (incMat tail head *ᵥ s) v =
          (∑ i : Fin (m - r), ((if tail (eRemE i).1 = v then (1 : ℤ) else 0) -
              (if head (eRemE i).1 = v then 1 else 0)) * s' ⟨i.1, by omega⟩) +
          (∑ k : Fin ℓ, ((if nb ⟨2 * k.1, by omega⟩ = v then (1 : ℤ) else 0) -
              (if nb ⟨2 * k.1 + 1, by omega⟩ = v then 1 else 0)) * s' ⟨(m - r) + k.1, by omega⟩) +
          bUnp v := by
        simp only [incMat, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_sdiff (Finset.subset_univ incU)]
        -- First sum over remE
        have hrem_sum : ∑ e ∈ remE, ((if tail e = v then (1 : ℤ) else 0) -
            (if head e = v then 1 else 0)) * s e =
            ∑ i : Fin (m - r), ((if tail (eRemE i).1 = v then (1 : ℤ) else 0) -
              (if head (eRemE i).1 = v then 1 else 0)) * s' ⟨i.1, by omega⟩ := by
          rw [← Finset.sum_coe_sort remE, ← Equiv.sum_comp eRemE]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnot : (eRemE i).1 ∉ incU := (Finset.mem_sdiff.mp (eRemE i).2).2
          simp [s, hnot]
        -- Second sum over incU = paired + unpaired
        have hinc_sum : ∑ e ∈ incU, ((if tail e = v then (1 : ℤ) else 0) -
            (if head e = v then 1 else 0)) * s e =
            (∑ k : Fin ℓ, ((if nb ⟨2 * k.1, by omega⟩ = v then (1 : ℤ) else 0) -
              (if nb ⟨2 * k.1 + 1, by omega⟩ = v then 1 else 0)) * s' ⟨(m - r) + k.1, by omega⟩) +
            bUnp v := by
          rw [← Finset.sum_coe_sort incU, ← Equiv.sum_comp eInc]
          rw [← Finset.sum_sdiff (Finset.subset_univ unpSet)]
          have hunp_eq : ∑ j ∈ unpSet, ((if tail (eInc j).1 = v then (1 : ℤ) else 0) -
              (if head (eInc j).1 = v then 1 else 0)) * s (eInc j).1 = bUnp v := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hge : ¬ j.1 < 2 * ℓ := not_lt.mpr (Finset.mem_filter.mp hj).2
            have hse : s (eInc j).1 = orientFromU j sunp := by
              simp only [s, (eInc j).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, hge]
            rw [hse, horientU_bdry j sunp v]
          rw [hunp_eq]
          congr 1
          -- Sum over Finset.univ \ unpSet = {j : Fin r | j.1 < 2 * ℓ} paired into k : Fin ℓ
          let pairSet := Finset.univ \ unpSet
          have hpair_eq : ∑ j ∈ pairSet, ((if tail (eInc j).1 = v then (1 : ℤ) else 0) -
              (if head (eInc j).1 = v then 1 else 0)) * s (eInc j).1 =
              ∑ k : Fin ℓ, (
                ((if tail (eInc ⟨2 * k.1, by omega⟩).1 = v then (1 : ℤ) else 0) -
                  (if head (eInc ⟨2 * k.1, by omega⟩).1 = v then 1 else 0)) *
                  s (eInc ⟨2 * k.1, by omega⟩).1 +
                ((if tail (eInc ⟨2 * k.1 + 1, by omega⟩).1 = v then (1 : ℤ) else 0) -
                  (if head (eInc ⟨2 * k.1 + 1, by omega⟩).1 = v then 1 else 0)) *
                  s (eInc ⟨2 * k.1 + 1, by omega⟩).1) := by
            -- Bijection Fin ℓ × Bool ≃ pairSet
            let ePair : Fin ℓ × Bool → Fin r := fun p =>
              if p.2 then ⟨2 * p.1.1, by omega⟩ else ⟨2 * p.1.1 + 1, by omega⟩
            have hePair_inj : Function.Injective ePair := by
              rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ heq
              have hv := congrArg Fin.val heq
              cases b₁ <;> cases b₂ <;> simp only [ePair, ↓reduceIte, Bool.false_eq_true] at hv
              · change 2 * k₁.1 + 1 = 2 * k₂.1 + 1 at hv
                exact Prod.ext (Fin.ext (show k₁.1 = k₂.1 by omega)) rfl
              · change 2 * k₁.1 + 1 = 2 * k₂.1 at hv; omega
              · change 2 * k₁.1 = 2 * k₂.1 + 1 at hv; omega
              · change 2 * k₁.1 = 2 * k₂.1 at hv
                exact Prod.ext (Fin.ext (show k₁.1 = k₂.1 by omega)) rfl
            have hset_eq : pairSet = Finset.univ.image ePair := by
              ext j
              simp only [pairSet, unpSet, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
                true_and, not_le, Finset.mem_image]
              constructor
              · intro hj
                by_cases hmod : j.1 % 2 = 0
                · exact ⟨(⟨j.1 / 2, by omega⟩, true), Fin.ext (by simp [ePair]; omega)⟩
                · exact ⟨(⟨j.1 / 2, by omega⟩, false), Fin.ext (by simp [ePair]; omega)⟩
              · rintro ⟨⟨k, b⟩, rfl⟩
                cases b
                · simp [ePair]; omega
                · simp [ePair]
            rw [hset_eq, Finset.sum_image (fun _ _ _ _ h => hePair_inj h), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [ePair]
          rw [hpair_eq]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h2k_lt : 2 * k.1 < 2 * ℓ := by omega
          have h2k1_lt : 2 * k.1 + 1 < 2 * ℓ := by omega
          have hs_even : s (eInc ⟨2 * k.1, by omega⟩).1 =
              orientFromU ⟨2 * k.1, by omega⟩ (-s' ⟨(m - r) + k.1, by omega⟩) := by
            simp only [s, (eInc _).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, h2k_lt,
              Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
          have hs_odd : s (eInc ⟨2 * k.1 + 1, by omega⟩).1 =
              orientFromU ⟨2 * k.1 + 1, by omega⟩ (s' ⟨(m - r) + k.1, by omega⟩) := by
            have hmod : (2 * k.1 + 1) % 2 ≠ 0 := by omega
            have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
            simp only [s, (eInc _).2, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply, h2k1_lt,
              hmod, ↓reduceIte, hdiv]
          rw [hs_even, hs_odd, horientU_bdry, horientU_bdry]
          by_cases h1 : u = v <;> by_cases h2 : nb ⟨2 * k.1, by omega⟩ = v <;>
            by_cases h3 : nb ⟨2 * k.1 + 1, by omega⟩ = v <;> simp [h1, h2, h3]
        rw [hrem_sum, hinc_sum]
        ring
      rw [hsplit]
      by_cases hvu : v = u
      · rw [hvu]
        have hrem0 : ∑ i : Fin (m - r), ((if tail (eRemE i).1 = u then (1 : ℤ) else 0) -
            (if head (eRemE i).1 = u then 1 else 0)) * s' ⟨i.1, by omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot := (Finset.mem_sdiff.mp (eRemE i).2).2
          simp only [incU, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
          simp [hnot.1, hnot.2]
        have hpair0 : ∑ k : Fin ℓ, ((if nb ⟨2 * k.1, by omega⟩ = u then (1 : ℤ) else 0) -
            (if nb ⟨2 * k.1 + 1, by omega⟩ = u then 1 else 0)) * s' ⟨(m - r) + k.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [hnb_ne]
        rw [hrem0, hpair0, zero_add, zero_add, hbUnp_u]
      · let v' : Fin (h - 1) := eV.symm ⟨v, Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩⟩
        have hv'_eq : (eV v').1 = v := by simp [v']
        have hinc'_eq : (incMat t' h' *ᵥ s') v' =
            (∑ i : Fin (m - r), ((if tail (eRemE i).1 = v then (1 : ℤ) else 0) -
              (if head (eRemE i).1 = v then 1 else 0)) * s' ⟨i.1, by omega⟩) +
            (∑ k : Fin ℓ, ((if nb ⟨2 * k.1, by omega⟩ = v then (1 : ℤ) else 0) -
              (if nb ⟨2 * k.1 + 1, by omega⟩ = v then 1 else 0)) * s' ⟨(m - r) + k.1, by omega⟩) := by
          simp only [incMat, Matrix.mulVec, dotProduct]
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [t', h', Fin.val_castAdd, i.2, ↓reduceDIte]
            have h1 : (eV.symm ⟨tail (eRemE i).1, Finset.mem_erase.mpr ⟨fun h1 => (Finset.mem_sdiff.mp (eRemE i).2).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩), Finset.mem_univ _⟩⟩ = v') ↔ tail (eRemE i).1 = v := by
              simp only [v', Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
            have h2 : (eV.symm ⟨head (eRemE i).1, Finset.mem_erase.mpr ⟨fun h1 => (Finset.mem_sdiff.mp (eRemE i).2).2
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩), Finset.mem_univ _⟩⟩ = v') ↔ head (eRemE i).1 = v := by
              simp only [v', Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
            simp only [h1, h2]
            rfl
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hge : ¬ (m - r + k.1 < m - r) := by omega
            simp only [t', h', Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
            have h1 : (nb' ⟨2 * k.1, by omega⟩ = v') ↔ nb ⟨2 * k.1, by omega⟩ = v := by
              simp only [nb', v', Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
            have h2 : (nb' ⟨2 * k.1 + 1, by omega⟩ = v') ↔ nb ⟨2 * k.1 + 1, by omega⟩ = v := by
              simp only [nb', v', Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
            simp only [h1, h2]
            rfl
        rw [← hinc'_eq, Int.cast_add, hs'_bdry v']
        simp only [β', hv'_eq]
        ring
  -- Check if β' is already realizable; if not, apply critical_potential!
  by_cases hreal : RealizesBoundary t' h' β'
  · exact hlift hreal
  -- Verify 2-edge-connectivity of H'
  have hcut_ge_any : ∀ A : Finset (Fin (h - 1)),
      let A' : Finset (Fin h) := A.image (fun x => (eV x).1)
      let incAU := Finset.univ.filter (fun e : Fin m =>
        (tail e ∈ A' ∧ head e = u) ∨ (head e ∈ A' ∧ tail e = u))
      cutCount tail head A' - (incAU.card : ℤ) ≤ cutCount t' h' A := by
    intro A A' incAU
    have hu_notA' : u ∉ A' := by
      intro hu'; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hu'
      exact (Finset.mem_erase.mp (eV x).2).1 hx
    have hcut_rem : cutCount tail head A' - (incAU.card : ℤ) =
        ∑ i : Fin (m - r), if tail (eRemE i).1 ∈ A' ↔ head (eRemE i).1 ∈ A' then (0 : ℤ) else 1 := by
      unfold cutCount
      rw [← Finset.sum_sdiff (Finset.subset_univ incU)]
      have hrem_eq : ∑ e ∈ remE, (if tail e ∈ A' ↔ head e ∈ A' then (0 : ℤ) else 1) =
          ∑ i : Fin (m - r), if tail (eRemE i).1 ∈ A' ↔ head (eRemE i).1 ∈ A' then (0 : ℤ) else 1 := by
        rw [← Finset.sum_coe_sort remE, ← Equiv.sum_comp eRemE]
      have hinc_eq : ∑ e ∈ incU, (if tail e ∈ A' ↔ head e ∈ A' then (0 : ℤ) else 1) =
          (incAU.card : ℤ) := by
        simp only [incAU, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
        rw [← Finset.sum_sdiff (Finset.subset_univ incU)]
        have h0 : ∑ e ∈ remE, (if (tail e ∈ A' ∧ head e = u) ∨ (head e ∈ A' ∧ tail e = u) then (1 : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hnot := (Finset.mem_sdiff.mp he).2
          simp only [incU, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
          simp [hnot.1, hnot.2]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun e he => ?_
        have h1 := (Finset.mem_filter.mp he).2
        rcases h1 with ht' | hh'
        · have hnh : head e ≠ u := fun h => hloop e (ht'.trans h.symm)
          by_cases hhA : head e ∈ A' <;> simp [ht', hnh, hu_notA', hhA]
        · have hnt : tail e ≠ u := fun h => hloop e (h.trans hh'.symm)
          by_cases htA : tail e ∈ A' <;> simp [hh', hnt, hu_notA', htA]
      rw [hrem_eq, hinc_eq]; ring
    rw [hcut_rem]
    unfold cutCount
    rw [Fin.sum_univ_add]
    have hnonneg : 0 ≤ ∑ k : Fin ℓ,
        if t' (Fin.natAdd (m - r) k) ∈ A ↔ h' (Fin.natAdd (m - r) k) ∈ A then (0 : ℤ) else 1 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hleft : (∑ i : Fin (m - r),
        if t' (Fin.castAdd ℓ i) ∈ A ↔ h' (Fin.castAdd ℓ i) ∈ A then (0 : ℤ) else 1) =
        ∑ i : Fin (m - r), if tail (eRemE i).1 ∈ A' ↔ head (eRemE i).1 ∈ A' then (0 : ℤ) else 1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [t', h', Fin.val_castAdd, i.2, ↓reduceDIte]
      have hmem_iff : ∀ (w : Fin h) (hw : w ∈ V'), eV.symm ⟨w, hw⟩ ∈ A ↔ w ∈ A' := by
        intro w hw
        simp only [A', Finset.mem_image]
        constructor
        · intro hmem; exact ⟨eV.symm ⟨w, hw⟩, hmem, by simp⟩
        · rintro ⟨x, hx, hxw⟩
          have : eV.symm ⟨w, hw⟩ = x := by
            apply eV.injective; apply Subtype.ext; simpa using hxw.symm
          rwa [this]
      simp only [hmem_iff]
    linarith
  have h2conn' : ∀ S : Finset (Fin (h - 1)), S.Nonempty → S ≠ Finset.univ → 2 ≤ cutCount t' h' S := by
    intro S hSne hSneq
    let S' : Finset (Fin h) := S.image (fun x => (eV x).1)
    have hS'_card : S'.card = S.card :=
      Finset.card_image_of_injective S fun _ _ h => eV.injective (Subtype.ext h)
    let incS'U := Finset.univ.filter (fun e : Fin m =>
      (tail e ∈ S' ∧ head e = u) ∨ (head e ∈ S' ∧ tail e = u))
    have hcut_ge : cutCount tail head S' - (incS'U.card : ℤ) ≤ cutCount t' h' S := hcut_ge_any S
    let T := Finset.univ \ S
    have hST_card : S.card + T.card = h - 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [add_comm] at h1; simpa [T, Fintype.card_fin] using h1
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hTne : T.Nonempty := by
      rw [Finset.sdiff_nonempty]; intro hsub
      exact hSneq (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
    have hinc_le_card : ∀ A : Finset (Fin h), u ∉ A →
        (Finset.univ.filter (fun e : Fin m => (tail e ∈ A ∧ head e = u) ∨ (head e ∈ A ∧ tail e = u))).card ≤ A.card := by
      intro A _
      let FA := Finset.univ.filter (fun e : Fin m => (tail e ∈ A ∧ head e = u) ∨ (head e ∈ A ∧ tail e = u))
      let otherU : Fin m → Fin h := fun e => if tail e = u then head e else tail e
      have hinj : Set.InjOn otherU (FA : Set (Fin m)) := by
        intro e₁ he₁ e₂ he₂ heq
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        apply hsimp e₁ e₂
        rcases h1 with ⟨_, hh1⟩ | ⟨_, ht1⟩ <;> rcases h2 with ⟨_, hh2⟩ | ⟨_, ht2⟩
        · have hnt1 : tail e₁ ≠ u := fun h => hloop e₁ (h.trans hh1.symm)
          have hnt2 : tail e₂ ≠ u := fun h => hloop e₂ (h.trans hh2.symm)
          simp only [otherU, hnt1, hnt2, ↓reduceIte] at heq; exact Or.inl ⟨heq, hh1.trans hh2.symm⟩
        · have hnt1 : tail e₁ ≠ u := fun h => hloop e₁ (h.trans hh1.symm)
          simp only [otherU, hnt1, ht2, ↓reduceIte] at heq; exact Or.inr ⟨heq, hh1.trans ht2.symm⟩
        · have hnt2 : tail e₂ ≠ u := fun h => hloop e₂ (h.trans hh2.symm)
          simp only [otherU, ht1, hnt2, ↓reduceIte] at heq; exact Or.inr ⟨ht1.trans hh2.symm, heq⟩
        · simp only [otherU, ht1, ht2, ↓reduceIte] at heq; exact Or.inl ⟨ht1.trans ht2.symm, heq⟩
      have hsub : FA.image otherU ⊆ A := by
        intro w hw
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
        rcases (Finset.mem_filter.mp he).2 with ⟨htA, hhu⟩ | ⟨hhA, htu⟩
        · have hnt : tail e ≠ u := fun h => hloop e (h.trans hhu.symm)
          simp [otherU, hnt, htA]
        · simp [otherU, htu, hhA]
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    -- Handle |S| ≤ 2, |T| ≤ 2, or both ≥ 3
    have hsmall : ∀ (A : Finset (Fin (h - 1))), A.card = 1 ∨ A.card = 2 →
        let A' := A.image (fun x => (eV x).1)
        let incA := Finset.univ.filter (fun e : Fin m =>
          (tail e ∈ A' ∧ head e = u) ∨ (head e ∈ A' ∧ tail e = u))
        2 ≤ cutCount tail head A' - (incA.card : ℤ) := by
      intro A hA A' incA
      have hA'_card : A'.card = A.card :=
        Finset.card_image_of_injective A fun _ _ h => eV.injective (Subtype.ext h)
      have hu_notA' : u ∉ A' := by
        intro hu'; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hu'
        exact (Finset.mem_erase.mp (eV x).2).1 hx
      have hinc_le : incA.card ≤ A'.card := hinc_le_card A' hu_notA'
      rcases hA with h1 | h2
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        have hA'_sing : A' = {(eV x).1} := by simp [A']
        have hdeg := tight_min_deg ht (eV x).1
        have hinc1 : incA.card ≤ 1 := by rw [hA'_card, Finset.card_singleton] at hinc_le; exact hinc_le
        rw [hA'_sing]
        omega
      · have hhand := cutCount_handshaking tail head hloop A'
        have hdeg : 6 ≤ ∑ w ∈ A', cutCount tail head {w} := by
          calc (6 : ℤ) = ∑ _w ∈ A', (3 : ℤ) := by rw [Finset.sum_const, hA'_card, h2]; norm_num
            _ ≤ ∑ w ∈ A', cutCount tail head {w} := Finset.sum_le_sum fun w _ => tight_min_deg ht w
        have hc2 := isSimple_internal_le_choose2 tail head hloop hsimp A'
        have hinc2 : incA.card ≤ 2 := by omega
        rw [hA'_card, h2] at hc2
        omega
    by_cases hS3 : 3 ≤ S.card
    · by_cases hT3 : 3 ≤ T.card
      · let T' : Finset (Fin h) := T.image (fun x => (eV x).1)
        have hT'_card : T'.card = T.card :=
          Finset.card_image_of_injective T fun _ _ h => eV.injective (Subtype.ext h)
        let incT'U := Finset.univ.filter (fun e : Fin m =>
          (tail e ∈ T' ∧ head e = u) ∨ (head e ∈ T' ∧ tail e = u))
        have hdisj_inc : Disjoint incS'U incT'U := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have hS'T' : Disjoint S' T' := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hw1
            obtain ⟨y, hyT, hyx⟩ := Finset.mem_image.mp hw2
            have heq : x = y := eV.injective (Subtype.ext hyx.symm)
            exact (Finset.mem_sdiff.mp (heq ▸ hyT)).2 hxS
          rcases (Finset.mem_filter.mp h1).2 with ⟨ht1, hh1⟩ | ⟨hh1, ht1⟩ <;>
            rcases (Finset.mem_filter.mp h2).2 with ⟨ht2, hh2⟩ | ⟨hh2, ht2⟩
          · exact Finset.disjoint_left.mp hS'T' ht1 ht2
          · exact hloop e (ht2.trans hh1.symm)
          · exact hloop e (ht1.trans hh2.symm)
          · exact Finset.disjoint_left.mp hS'T' hh1 hh2
        have hsub_inc : incS'U ∪ incT'U ⊆ incU := by
          intro e he
          rw [Finset.mem_union] at he
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
          rcases he with h1 | h2
          · rcases (Finset.mem_filter.mp h1).2 with ⟨_, h⟩ | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
          · rcases (Finset.mem_filter.mp h2).2 with ⟨_, h⟩ | ⟨_, h⟩
            · exact Or.inr h
            · exact Or.inl h
        have hsum_inc : incS'U.card + incT'U.card ≤ 5 := by
          have h1 := Finset.card_le_card hsub_inc
          rw [Finset.card_union_of_disjoint hdisj_inc, hincU_card] at h1
          omega
        by_cases hS2 : incS'U.card ≤ 2
        · have hcompl_card : (Finset.univ \ S').card = h - S.card := by
            simp [Finset.card_sdiff, hS'_card]
          have h6 := tight_cut_ge_six ht S' (by omega) (by omega)
          omega
        · have hT2 : incT'U.card ≤ 2 := by omega
          have hcompl_card : (Finset.univ \ T').card = h - T.card := by
            simp [Finset.card_sdiff, hT'_card]
          have h6 := tight_cut_ge_six ht T' (by omega) (by omega)
          rw [← cutCount_compl t' h' S]
          have hcutT : cutCount tail head T' - (incT'U.card : ℤ) ≤ cutCount t' h' T := hcut_ge_any T
          change 2 ≤ cutCount t' h' T
          omega
      · rw [← cutCount_compl t' h' S]
        change 2 ≤ cutCount t' h' T
        exact (hsmall T (by omega)).trans (hcut_ge_any T)
    · exact (hsmall S (by omega)).trans hcut_ge
  -- Verify σ_{H'}(X) ≥ 1 for all |X| ≥ 2
  have hσ' : ∀ X : Finset (Fin (h - 1)), 2 ≤ X.card →
      (internalEdges t' h' X).card + 1 ≤ 3 * (X.card - 1) := by
    intro X hX2
    let X' : Finset (Fin h) := X.image (fun x => (eV x).1)
    have hX'_card : X'.card = X.card :=
      Finset.card_image_of_injective X fun _ _ h => eV.injective (Subtype.ext h)
    have hu_notX' : u ∉ X' := by
      intro hu'; obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hu'
      exact (Finset.mem_erase.mp (eV x).2).1 hx
    -- Split internalEdges t' h' X into old edges (≤ e_H(X')) + new edges (j of them)
    let oldE := (internalEdges t' h' X).filter (fun e : Fin m' => e.1 < m - r)
    let newE := (internalEdges t' h' X).filter (fun e : Fin m' => ¬ e.1 < m - r)
    have hcard_split : (internalEdges t' h' X).card = oldE.card + newE.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hold_le : oldE.card ≤ (internalEdges tail head X').card := by
      let f : Fin m' → Fin m := fun e => if he : e.1 < m - r then (eRemE ⟨e.1, he⟩).1 else (eInc ⟨0, by omega⟩).1
      have hinj : Set.InjOn f (oldE : Set (Fin m')) := by
        intro e₁ he₁ e₂ he₂ heq
        have hlt1 := (Finset.mem_filter.mp he₁).2
        have hlt2 := (Finset.mem_filter.mp he₂).2
        simp only [f, hlt1, hlt2, ↓reduceDIte] at heq
        have h1 : (⟨e₁.1, hlt1⟩ : Fin (m - r)) = ⟨e₂.1, hlt2⟩ := eRemE.injective (Subtype.ext heq)
        have hval : e₁.1 = e₂.1 := congrArg (Fin.val : Fin (m - r) → ℕ) h1
        exact Fin.ext hval
      have hsub : oldE.image f ⊆ internalEdges tail head X' := by
        intro e he
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        have ⟨he'int, hlt⟩ := Finset.mem_filter.mp he'
        have ⟨ht', hh'⟩ := (Finset.mem_filter.mp he'int).2
        simp only [f, hlt, ↓reduceDIte]
        simp only [t', h', hlt, ↓reduceDIte] at ht' hh'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨_, ht', by simp⟩
        · exact Finset.mem_image.mpr ⟨_, hh', by simp⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    -- Each new edge in newE contributes 2 distinct incident edges of u inside X' ∪ {u}
    let j := newE.card
    have hnew_2j : 2 * j ≤ X.card ∧
        (internalEdges tail head X').card + 2 * j ≤ (internalEdges tail head (insert u X')).card := by
      -- Map newE × Bool → incU ∩ internalEdges (insert u X') via k ↦ (2k or 2k+1)
      let g : Fin m' × Bool → Fin r := fun p =>
        if p.2 then ⟨2 * (p.1.1 - (m - r)), by have := p.1.2; omega⟩
        else ⟨2 * (p.1.1 - (m - r)) + 1, by have := p.1.2; omega⟩
      have hg_inj : Set.InjOn g ↑(newE ×ˢ (Finset.univ : Finset Bool)) := by
        rintro ⟨e₁, b₁⟩ he₁ ⟨e₂, b₂⟩ he₂ heq
        have hge1 : ¬ e₁.1 < m - r := (Finset.mem_filter.mp (Finset.mem_product.mp he₁).1).2
        have hge2 : ¬ e₂.1 < m - r := (Finset.mem_filter.mp (Finset.mem_product.mp he₂).1).2
        have hv := congrArg Fin.val heq
        cases b₁ <;> cases b₂ <;> simp only [g, ↓reduceIte, Bool.false_eq_true] at hv
        · change 2 * (e₁.1 - (m - r)) + 1 = 2 * (e₂.1 - (m - r)) + 1 at hv
          exact Prod.ext (Fin.ext (show e₁.1 = e₂.1 by omega)) rfl
        · change 2 * (e₁.1 - (m - r)) + 1 = 2 * (e₂.1 - (m - r)) at hv; omega
        · change 2 * (e₁.1 - (m - r)) = 2 * (e₂.1 - (m - r)) + 1 at hv; omega
        · change 2 * (e₁.1 - (m - r)) = 2 * (e₂.1 - (m - r)) at hv
          exact Prod.ext (Fin.ext (show e₁.1 = e₂.1 by omega)) rfl
      have hg_nb : ∀ p ∈ newE ×ˢ (Finset.univ : Finset Bool), nb' (g p) ∈ X := by
        rintro ⟨e, b⟩ hp
        have he := (Finset.mem_product.mp hp).1
        have ⟨hint, hge⟩ := Finset.mem_filter.mp he
        have ⟨ht', hh'⟩ := (Finset.mem_filter.mp hint).2
        simp only [t', h', hge, ↓reduceDIte] at ht' hh'
        cases b <;> simp [g, ht', hh']
      have h2j_leX : 2 * j ≤ X.card := by
        have hinj2 : Set.InjOn (nb' ∘ g) ↑(newE ×ˢ (Finset.univ : Finset Bool)) :=
          fun p₁ hp₁ p₂ hp₂ heq => hg_inj hp₁ hp₂ (hnb'_inj heq)
        have hsub : (newE ×ˢ (Finset.univ : Finset Bool)).image (nb' ∘ g) ⊆ X := by
          intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hg_nb p hp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injOn hinj2, Finset.card_product, Finset.card_univ,
          Fintype.card_bool] at hle
        omega
      -- Also each eInc (g p) is an edge of insert u X' not in internalEdges X'
      let gE : Fin m' × Bool → Fin m := fun p => (eInc (g p)).1
      have hgE_inj : Set.InjOn gE ↑(newE ×ˢ (Finset.univ : Finset Bool)) :=
        fun p₁ hp₁ p₂ hp₂ heq => hg_inj hp₁ hp₂ (eInc.injective (Subtype.ext heq))
      let imgE := (newE ×ˢ (Finset.univ : Finset Bool)).image gE
      have himg_disj : Disjoint (internalEdges tail head X') imgE := by
        rw [Finset.disjoint_left]
        intro e heX heI
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp heI
        have ⟨htX, hhX⟩ := (Finset.mem_filter.mp heX).2
        rcases (Finset.mem_filter.mp (eInc (g p)).2).2 with h1 | h2
        · exact hu_notX' (h1 ▸ htX)
        · exact hu_notX' (h2 ▸ hhX)
      have himg_sub : internalEdges tail head X' ∪ imgE ⊆ internalEdges tail head (insert u X') := by
        intro e he
        rw [Finset.mem_union] at he
        rcases he with heX | heI
        · have ⟨htX, hhX⟩ := (Finset.mem_filter.mp heX).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem htX,
            Finset.mem_insert_of_mem hhX⟩
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp heI
          have hnbX : nb (g p) ∈ X' := by
            have := hg_nb p hp
            exact Finset.mem_image.mpr ⟨nb' (g p), this, by simp [nb']⟩
          rcases (Finset.mem_filter.mp (eInc (g p)).2).2 with h1 | h2
          · have hhead : head (eInc (g p)).1 = nb (g p) := by simp [nb, h1]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm ▸ Finset.mem_insert_self u X',
              hhead.symm ▸ Finset.mem_insert_of_mem hnbX⟩
          · have hnt : tail (eInc (g p)).1 ≠ u := fun h => hloop _ (h.trans h2.symm)
            have htail : tail (eInc (g p)).1 = nb (g p) := by simp [nb, hnt]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              htail.symm ▸ Finset.mem_insert_of_mem hnbX, h2.symm ▸ Finset.mem_insert_self u X'⟩
      have hcard := Finset.card_le_card himg_sub
      rw [Finset.card_union_of_disjoint himg_disj, Finset.card_image_of_injOn hgE_inj,
        Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
      exact ⟨h2j_leX, by omega⟩
    by_cases hXeq2 : X.card = 2
    · have hc2 := isSimple_internal_le_choose2 tail head hloop hsimp X'
      rw [hX'_card, hXeq2] at hc2
      have := hnew_2j.1
      omega
    · have hX3 : 3 ≤ X.card := by omega
      have hsp1 := hsp X' (by omega)
      have hsp2 := hsp (insert u X') (by rw [Finset.card_insert_of_notMem hu_notX']; omega)
      rw [Finset.card_insert_of_notMem hu_notX', hX'_card] at hsp2
      rw [hX'_card] at hsp1
      have := hnew_2j.2
      omega
  -- Apply critical_potential to (t', h', β')
  have hcp := critical_potential (by omega : 1 ≤ h - 1) t' h' hloop' h2conn' β' hβ'_sum hreal hσ'
  rcases hrm with h5 | h6
  · -- Potential 5: m' + 6 = 3*h - 2 > 3*(h - 1), contradicting hcp.1!
    have : m' + 6 ≤ 3 * (h - 1) := hcp.1
    omega
  · -- Potential 6: m' + 6 = 3*(h - 1), so H' is (3,6)-tight on h - 1 ≥ 5 vertices!
    have hm'_eq : m' + 6 = 3 * (h - 1) := by omega
    obtain ⟨hsimp', hsp'⟩ := hcp.2 hm'_eq
    have htight' : IsTight36 t' h' := ⟨by omega, hloop', hsimp', hm'_eq, hsp'⟩
    exact absurd (ih m' t' h' htight' β' hβ'_sum) hreal

private lemma tight_stronglyZ3Connected :
    ∀ (h m : ℕ) (tail head : Fin m → Fin h),
      IsTight36 tail head → IsStronglyZ3Connected tail head := by
  intro h
  induction h with
  | zero => intro _ _ _ ht; exact absurd ht.1 (by omega)
  | succ h ih =>
    intro m tail head ht
    by_cases h5 : h + 1 = 5
    · have hh4 : h = 4 := by omega
      subst hh4
      exact tight_five_stronglyZ3Connected ht
    · have hh6 : 6 ≤ h + 1 := by have := ht.1; omega
      have ih' : ∀ m' (t' h' : Fin m' → Fin (h + 1 - 1)), IsTight36 t' h' → IsStronglyZ3Connected t' h' :=
        fun m' t' h' ht' => ih m' t' h' ht'
      obtain ⟨u, hu_le5⟩ := tight_exists_deg_le_five ht
      have hu_ge3 := tight_min_deg ht u
      intro β hβ
      have hdeg345 : cutCount tail head {u} = 3 ∨ cutCount tail head {u} = 4 ∨ cutCount tail head {u} = 5 := by
        omega
      rcases hdeg345 with hd3 | hd4 | hd5
      · by_cases hβu : β u = 0
        · -- deg(u) = 3, β(u) = 0: orient all 3 incident edges away from u, delete u, apply ih!
          classical
          have ⟨_, hloop, hsimp, hm, hsp⟩ := ht
          let V' : Finset (Fin (h + 1)) := Finset.univ.erase u
          have hV'_card : V'.card = h := by simp [V', Finset.card_erase_of_mem]
          let eV : Fin h ≃ V' := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hV'_card)).symm
          let incU := Finset.univ.filter (fun e : Fin m => tail e = u ∨ head e = u)
          have hincU_card : incU.card = 3 := by
            have h1 : cutCount tail head {u} = (incU.card : ℤ) := by
              unfold cutCount incU
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun e _ => ?_
              have hne := hloop e
              simp only [Finset.mem_singleton, Nat.cast_one]
              by_cases h1' : tail e = u <;> by_cases h2' : head e = u
              · exfalso; exact hne (h1'.trans h2'.symm)
              · simp [h1', h2']
              · simp [h1', h2']
              · simp [h1', h2']
            omega
          let remE := Finset.univ \ incU
          have hremE_card : remE.card = m - 3 := by
            simp [remE, Finset.card_sdiff, hincU_card]
          let eRemE : Fin (m - 3) ≃ remE := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hremE_card)).symm
          let t' : Fin (m - 3) → Fin h := fun i =>
            eV.symm ⟨tail (eRemE i).1, Finset.mem_erase.mpr ⟨fun h1 =>
              (Finset.mem_sdiff.mp (eRemE i).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩),
              Finset.mem_univ _⟩⟩
          let h' : Fin (m - 3) → Fin h := fun i =>
            eV.symm ⟨head (eRemE i).1, Finset.mem_erase.mpr ⟨fun h1 =>
              (Finset.mem_sdiff.mp (eRemE i).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩),
              Finset.mem_univ _⟩⟩
          have htight' : IsTight36 t' h' := by
            refine ⟨by omega, ?_, ?_, by omega, ?_⟩
            · intro i heq; exact hloop _ (congrArg Subtype.val (eV.symm.injective heq))
            · intro i₁ i₂ hpar
              apply eRemE.injective; apply Subtype.ext; apply hsimp
              rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨congrArg Subtype.val (eV.symm.injective h1), congrArg Subtype.val (eV.symm.injective h2)⟩
              · exact Or.inr ⟨congrArg Subtype.val (eV.symm.injective h1), congrArg Subtype.val (eV.symm.injective h2)⟩
            · intro X hX3
              let X' := X.image (fun x => (eV x).1)
              have hX'_card : X'.card = X.card :=
                Finset.card_image_of_injective X fun _ _ h => eV.injective (Subtype.ext h)
              have hle : (internalEdges t' h' X).card ≤ (internalEdges tail head X').card := by
                have hsub : (internalEdges t' h' X).image (fun i => (eRemE i).1) ⊆ internalEdges tail head X' := by
                  intro e he
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
                  have ⟨ht', hh'⟩ := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.mem_image.mpr ⟨t' i, ht', by simp [t']⟩,
                    Finset.mem_image.mpr ⟨h' i, hh', by simp [h']⟩⟩
                rw [← Finset.card_image_of_injective _ (fun _ _ h => eRemE.injective (Subtype.ext h))]
                exact Finset.card_le_card hsub
              exact hle.trans (hX'_card ▸ hsp X' (by omega))
          -- Orient all 3 edges in incU outward from u (+1 at u)
          let sInc : Fin m → ℤ := fun e => if tail e = u then 1 else -1
          let bInc : Fin (h + 1) → ℤ := fun v =>
            ∑ e ∈ incU, ((if tail e = v then (1 : ℤ) else 0) - (if head e = v then 1 else 0)) * sInc e
          have hbInc_u : ((bInc u : ℤ) : ZMod 3) = 0 := by
            have h3 : bInc u = 3 := by
              have hterm : ∀ e ∈ incU,
                  ((if tail e = u then (1 : ℤ) else 0) - (if head e = u then 1 else 0)) * sInc e = 1 := by
                intro e he
                rcases (Finset.mem_filter.mp he).2 with h1 | h2
                · have hnh : head e ≠ u := fun h => hloop e (h1.trans h.symm)
                  simp [sInc, h1, hnh]
                · have hnt : tail e ≠ u := fun h => hloop e (h.trans h2.symm)
                  simp [sInc, hnt, h2]
              simp only [bInc]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, hincU_card]
              norm_num
            rw [h3]; decide
          have hbInc_sum : ∑ v : Fin (h + 1), bInc v = 0 := by
            simp only [bInc]; rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun e _ => by
              simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
          let β' : Fin h → ZMod 3 := fun v => β (eV v).1 - ((bInc (eV v).1 : ℤ) : ZMod 3)
          have hβ'_sum : ∑ v : Fin h, β' v = 0 := by
            have h1 : ∑ v : Fin h, β' v = ∑ w ∈ V', (β w - ((bInc w : ℤ) : ZMod 3)) := by
              have h2 := Equiv.sum_comp eV (fun x : V' => β x.1 - ((bInc x.1 : ℤ) : ZMod 3))
              rw [show (∑ v : Fin h, β' v) = ∑ v : Fin h, (β (eV v).1 - ((bInc (eV v).1 : ℤ) : ZMod 3)) from rfl, h2]
              exact Finset.sum_coe_sort V' (fun w => β w - ((bInc w : ℤ) : ZMod 3))
            rw [h1]
            have htot : ∑ w : Fin (h + 1), (β w - ((bInc w : ℤ) : ZMod 3)) = 0 := by
              rw [Finset.sum_sub_distrib, hβ, ← Int.cast_sum, hbInc_sum, Int.cast_zero, sub_zero]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at htot
            rw [hβu, hbInc_u, sub_self, zero_add] at htot
            exact htot
          obtain ⟨s', hs'_sgn, hs'_bdry⟩ := ih (m - 3) t' h' htight' β' hβ'_sum
          let s : Fin m → ℤ := fun e =>
            if he : e ∈ incU then sInc e else s' (eRemE.symm ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩)
          refine ⟨s, fun e => ?_, fun v => ?_⟩
          · simp only [s]; split_ifs with he
            · simp only [sInc]; split_ifs <;> simp
            · exact hs'_sgn _
          · have hsplit : (incMat tail head *ᵥ s) v =
                (∑ i : Fin (m - 3), ((if tail (eRemE i).1 = v then (1 : ℤ) else 0) -
                  (if head (eRemE i).1 = v then 1 else 0)) * s' i) + bInc v := by
              simp only [incMat, Matrix.mulVec, dotProduct]
              rw [← Finset.sum_sdiff (Finset.subset_univ incU)]
              congr 1
              · rw [← Finset.sum_coe_sort remE, ← Equiv.sum_comp eRemE]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hnot : (eRemE i).1 ∉ incU := (Finset.mem_sdiff.mp (eRemE i).2).2
                simp [s, hnot]
              · refine Finset.sum_congr rfl fun e he => by simp [s, he]
            rw [hsplit]
            by_cases hvu : v = u
            · rw [hvu]
              have hrem0 : ∑ i : Fin (m - 3), ((if tail (eRemE i).1 = u then (1 : ℤ) else 0) -
                  (if head (eRemE i).1 = u then 1 else 0)) * s' i = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                have hnot := (Finset.mem_sdiff.mp (eRemE i).2).2
                simp only [incU, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
                simp [hnot.1, hnot.2]
              rw [hrem0, zero_add, hbInc_u, hβu]
            · let v' : Fin h := eV.symm ⟨v, Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩⟩
              have hv'_eq : (eV v').1 = v := by simp [v']
              have hinc'_eq : (incMat t' h' *ᵥ s') v' =
                  ∑ i : Fin (m - 3), ((if tail (eRemE i).1 = v then (1 : ℤ) else 0) -
                    (if head (eRemE i).1 = v then 1 else 0)) * s' i := by
                simp only [incMat, Matrix.mulVec, dotProduct]
                refine Finset.sum_congr rfl fun i _ => ?_
                have h1 : (t' i = v') ↔ tail (eRemE i).1 = v := by
                  simp only [t', v', Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
                have h2 : (h' i = v') ↔ head (eRemE i).1 = v := by
                  simp only [h', v', Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
                simp only [h1, h2]
              rw [← hinc'_eq, Int.cast_add, hs'_bdry v']
              simp only [β', hv'_eq]
              ring
        · exact tight_split_step ht hh6 ih' u 3 1 hd3 (by omega) (by omega) le_rfl (Or.inl rfl) β hβ
            (fun h => by omega) (fun _ => hβu)
      · by_cases hβu : β u = 0
        · exact tight_split_step ht hh6 ih' u 4 2 hd4 (by omega) (by omega) (by omega) (Or.inl rfl) β hβ
            (fun _ => hβu) (fun h => by omega)
        · exact tight_split_step ht hh6 ih' u 4 1 hd4 (by omega) (by omega) le_rfl (Or.inr rfl) β hβ
            (fun h => by omega) (fun _ => hβu)
      · by_cases hβu : β u = 0
        · exact tight_degree_five ht hh6 u hd5 β hβ hβu
        · exact tight_split_step ht hh6 ih' u 5 2 hd5 le_rfl (by omega) (by omega) (Or.inr rfl) β hβ
            (fun h => by omega) (fun _ => hβu)

/-! ### Section 6: Bridge from IsThreeFlowCritical to OMA.R_arxiv_2003_09162_R2_H2_R1.H1 -/

private lemma liftBoundary_incMat {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e) (s : Fin m → ℤ) (hs_sgn : ∀ e, s e = 1 ∨ s e = -1)
    (hs_mod : ∀ v : Fin n, (((incMat tail head *ᵥ s) v : ℤ) : ZMod 3) = 0) :
    ∃ f : Fin m → ℤ, OMA.S_arxiv_2003_09162.IsNowhereZeroFlow tail head 3 f := by
  let z : Fin n → ℤ := incMat tail head *ᵥ s
  have hz_sum : ∑ v : Fin n, z v = 0 := by
    simp only [z, sum_incMat_mulVec_int]
    simp
  have hz_dvd : ∀ v : Fin n, 3 ∣ z v := fun v =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd (z v) 3).mp (hs_mod v)
  have hz_cut : ∀ S : Finset (Fin n),
      ((∑ v ∈ S, z v) - cutCount tail head S) % 2 = 0 ∧ ∑ v ∈ S, z v ≤ cutCount tail head S := by
    intro S
    have hsumS : ∑ v ∈ S, z v =
        ∑ e : Fin m, ((if tail e ∈ S then s e else 0) - (if head e ∈ S then s e else 0)) :=
      sum_incMat_mulVec_int tail head s S
    rw [hsumS]
    constructor
    · unfold cutCount
      rw [← Finset.sum_sub_distrib]
      have heven : ∀ e : Fin m, 2 ∣ (((if tail e ∈ S then s e else 0) -
          (if head e ∈ S then s e else 0)) - if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1) := by
        intro e
        rcases hs_sgn e with h | h <;> by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;>
          simp [h, ht, hh]
      exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun e _ => heven e)
    · unfold cutCount
      refine Finset.sum_le_sum fun e _ => ?_
      rcases hs_sgn e with h | h <;> by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;>
        simp [h, ht, hh]
  let y : Fin n → ℤ := fun v => z v / 3
  have hy3 : ∀ v, 3 * y v = z v := fun v => by
    obtain ⟨k, hk⟩ := hz_dvd v
    simp only [y, hk]
    omega
  have hy_sum_S : ∀ S : Finset (Fin n), 3 * ∑ v ∈ S, y v = ∑ v ∈ S, z v := fun S => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => hy3 v
  have hy_sum : ∑ v : Fin n, y v = 0 := by
    have := hy_sum_S Finset.univ
    rw [hz_sum] at this
    omega
  have hy_cut : ∀ S : Finset (Fin n),
      ((∑ v ∈ S, y v) - cutCount tail head S) % 2 = 0 ∧ ∑ v ∈ S, y v ≤ cutCount tail head S := by
    intro S
    have h1 := hz_cut S
    have h2 := hy_sum_S S
    have h3 := cutCount_nonneg tail head S
    omega
  obtain ⟨g, hg_sgn, hg_eq⟩ := oriented_incMat tail head hloop y hy_sum hy_cut
  let f : Fin m → ℤ := fun e => (s e - 3 * g e) / 2
  have hf_double : ∀ e, 2 * f e = s e - 3 * g e := fun e => by
    simp only [f]
    rcases hs_sgn e with h1 | h1 <;> rcases hg_sgn e with h2 | h2 <;> norm_num [h1, h2]
  refine ⟨f, fun e => ?_, fun v => ?_⟩
  · simp only [f]
    rcases hs_sgn e with h1 | h1 <;> rcases hg_sgn e with h2 | h2 <;> norm_num [h1, h2]
  · have h2f : 2 * (incMat tail head *ᵥ f) v = 0 := by
      have hcalc : 2 * (incMat tail head *ᵥ f) v =
          (incMat tail head *ᵥ s) v - 3 * (incMat tail head *ᵥ g) v := by
        simp only [incMat, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hd := hf_double e
        rw [mul_left_comm, hd]
        ring
      rw [hcalc, hg_eq]
      change z v - 3 * y v = 0
      linarith [hy3 v]
    have h0 : (incMat tail head *ᵥ f) v = 0 := by omega
    simp only [incMat, Matrix.mulVec, dotProduct, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, ← Finset.sum_filter] at h0
    linarith

private lemma threeFlowCritical_isZ3Reduced {n m : ℕ} (tail head : Fin m → Fin n)
    (hloop : ∀ e, tail e ≠ head e)
    (hcrit : OMA.S_arxiv_2003_09162.IsThreeFlowCritical tail head) :
    IsZ3Reduced tail head := by
  classical
  rintro ⟨k, l, embV, embE, t', h', hk, hembV_inj, hembE_inj, hcompat, hstrong⟩
  have hl_pos : 0 < l := strongSubgraph_nonempty_edges hk hstrong
  let e0 : Fin m := embE ⟨0, hl_pos⟩
  obtain ⟨f, hf_nz, hf_bal⟩ := hcrit.2.2 e0
  let s0 : {x : Fin m // x ≠ e0} → ℤ := fun x => if f x = 1 ∨ f x = -2 then 1 else -1
  have hs0_sgn : ∀ x, s0 x = 1 ∨ s0 x = -1 := fun x => by simp only [s0]; split_ifs <;> simp
  have hs0_mod : ∀ x, ((s0 x : ℤ) : ZMod 3) = ((f x : ℤ) : ZMod 3) := by
    intro x
    have ⟨hpos, hlt⟩ := hf_nz x
    have hcases : f x = 1 ∨ f x = -2 ∨ f x = -1 ∨ f x = 2 := by
      rcases le_or_gt 0 (f x) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hpos hlt; omega
      · rw [abs_of_neg hneg] at hpos hlt; omega
    rcases hcases with h | h | h | h <;> simp only [s0, h] <;> decide
  let S : Finset (Fin n) := Finset.univ.image embV
  let EQ : Finset (Fin m) := Finset.univ.image embE
  have ht0_mem : tail e0 ∈ S := by
    rw [← (hcompat ⟨0, hl_pos⟩).1]; exact Finset.mem_image_of_mem embV (Finset.mem_univ _)
  have hh0_mem : head e0 ∈ S := by
    rw [← (hcompat ⟨0, hl_pos⟩).2]; exact Finset.mem_image_of_mem embV (Finset.mem_univ _)
  have he0_mem : e0 ∈ EQ := Finset.mem_image_of_mem embE (Finset.mem_univ _)
  let s_out : Fin m → ℤ := fun e => if he : e ≠ e0 then s0 ⟨e, he⟩ else 1
  have hs_out_sgn : ∀ e, s_out e = 1 ∨ s_out e = -1 := fun e => by
    simp only [s_out]; split_ifs with he
    · exact hs0_sgn _
    · exact Or.inl rfl
  let bdry_out : Fin n → ℤ := fun v =>
    ∑ e ∈ Finset.univ \ EQ, ((if tail e = v then (1 : ℤ) else 0) - (if head e = v then 1 else 0)) * s_out e
  have hsum_bdry_out : ∑ v : Fin n, bdry_out v = 0 := by
    simp only [bdry_out]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => by
      simp [sub_mul, ite_mul, Finset.sum_sub_distrib]
  -- For v ∉ S, bdry_out v ≡ 0 (mod 3)
  have hout_zero : ∀ v : Fin n, v ∉ S → ((bdry_out v : ℤ) : ZMod 3) = 0 := by
    intro v hvS
    have hv_ne_t0 : v ≠ tail e0 := fun heq => hvS (heq ▸ ht0_mem)
    have hv_ne_h0 : v ≠ head e0 := fun heq => hvS (heq ▸ hh0_mem)
    have hmerge_iff : ∀ w : Fin n, OMA.S_arxiv_2003_09162.merge tail head e0 w = v ↔ w = v := by
      intro w
      unfold OMA.S_arxiv_2003_09162.merge
      by_cases hw : w = head e0
      · subst hw; simp [hv_ne_t0.symm, hv_ne_h0.symm]
      · simp [hw]
    have hbal0 : (∑ x : {x : Fin m // x ≠ e0},
        ((if tail x.1 = v then (1 : ℤ) else 0) - (if head x.1 = v then 1 else 0)) * f x) = 0 := by
      have hv := hf_bal v
      simp only [hmerge_iff] at hv
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, ← Finset.sum_filter]
      linarith
    have hmod_eq : ((bdry_out v : ℤ) : ZMod 3) =
        ((∑ x : {x : Fin m // x ≠ e0},
          ((if tail x.1 = v then (1 : ℤ) else 0) - (if head x.1 = v then 1 else 0)) * s0 x : ℤ) : ZMod 3) := by
      congr 1
      rw [sum_subtype_dite (fun e : Fin m => e ≠ e0)
        (fun x => ((if tail x.1 = v then (1 : ℤ) else 0) - (if head x.1 = v then 1 else 0)) * s0 x)]
      simp only [bdry_out]
      rw [← Finset.sum_sdiff (Finset.subset_univ EQ)]
      have hEQ0 : ∑ e ∈ EQ, (if he : e ≠ e0 then
          ((if tail e = v then (1 : ℤ) else 0) - (if head e = v then 1 else 0)) * s0 ⟨e, he⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
        have htv : tail (embE j) ≠ v := fun h1 =>
          hvS (h1 ▸ (hcompat j).1 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        have hhv : head (embE j) ≠ v := fun h1 =>
          hvS (h1 ▸ (hcompat j).2 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        simp [htv, hhv]
      rw [hEQ0, add_zero]
      refine Finset.sum_congr rfl fun e he => ?_
      have hne0 : e ≠ e0 := fun heq => (Finset.mem_sdiff.mp he).2 (heq ▸ he0_mem)
      simp [s_out, hne0]
    rw [hmod_eq, Int.cast_sum]
    have hcongr : (∑ x : {x : Fin m // x ≠ e0},
        ((((if tail x.1 = v then (1 : ℤ) else 0) - (if head x.1 = v then 1 else 0)) * s0 x : ℤ) : ZMod 3)) =
        ∑ x : {x : Fin m // x ≠ e0},
        ((((if tail x.1 = v then (1 : ℤ) else 0) - (if head x.1 = v then 1 else 0)) * f x : ℤ) : ZMod 3) := by
      refine Finset.sum_congr rfl fun x _ => by rw [Int.cast_mul, Int.cast_mul, hs0_mod x]
    rw [hcongr, ← Int.cast_sum, hbal0, Int.cast_zero]
  let β : Fin k → ZMod 3 := fun u => -((bdry_out (embV u) : ℤ) : ZMod 3)
  have hβ_sum : ∑ u : Fin k, β u = 0 := by
    have hS_sum : ∑ u : Fin k, β u = ∑ v ∈ S, -((bdry_out v : ℤ) : ZMod 3) := by
      simp only [S]
      rw [Finset.sum_image (fun _ _ _ _ heq => hembV_inj heq)]
    rw [hS_sum]
    have htot : ∑ v : Fin n, -((bdry_out v : ℤ) : ZMod 3) = 0 := by
      rw [Finset.sum_neg_distrib, ← Int.cast_sum, hsum_bdry_out, Int.cast_zero, neg_zero]
    rw [← Finset.sum_sdiff (Finset.subset_univ S)] at htot
    have hcompl0 : ∑ v ∈ Finset.univ \ S, -((bdry_out v : ℤ) : ZMod 3) = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [hout_zero v (Finset.mem_sdiff.mp hv).2, neg_zero]
    rw [hcompl0, zero_add] at htot
    exact htot
  obtain ⟨o, ho_sgn, ho_bdry⟩ := hstrong β hβ_sum
  let s_all : Fin m → ℤ := fun e =>
    if he : e ∈ EQ then o (Classical.choose (Finset.mem_image.mp he)) else s_out e
  have hs_all_EQ : ∀ j : Fin l, s_all (embE j) = o j := by
    intro j
    have hj : embE j ∈ EQ := Finset.mem_image_of_mem embE (Finset.mem_univ j)
    simp only [s_all, hj, ↓reduceDIte]
    rw [hembE_inj (Classical.choose_spec (Finset.mem_image.mp hj)).2]
  have hs_all_sgn : ∀ e, s_all e = 1 ∨ s_all e = -1 := fun e => by
    simp only [s_all]; split_ifs with he
    · exact ho_sgn _
    · exact hs_out_sgn e
  have hs_all_mod : ∀ v : Fin n, (((incMat tail head *ᵥ s_all) v : ℤ) : ZMod 3) = 0 := by
    intro v
    have hsplit : (incMat tail head *ᵥ s_all) v =
        bdry_out v + ∑ j : Fin l, ((if tail (embE j) = v then (1 : ℤ) else 0) -
          (if head (embE j) = v then 1 else 0)) * o j := by
      simp only [incMat, Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sdiff (Finset.subset_univ EQ)]
      congr 1
      · refine Finset.sum_congr rfl fun e he => by simp [s_all, (Finset.mem_sdiff.mp he).2]
      · simp only [EQ]
        rw [Finset.sum_image (fun _ _ _ _ heq => hembE_inj heq)]
        refine Finset.sum_congr rfl fun j _ => by rw [hs_all_EQ j]
    rw [hsplit, Int.cast_add]
    by_cases hvS : v ∈ S
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvS
      have hQ_eq : (∑ j : Fin l, ((if tail (embE j) = embV u then (1 : ℤ) else 0) -
          (if head (embE j) = embV u then 1 else 0)) * o j) = (incMat t' h' *ᵥ o) u := by
        simp only [incMat, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← (hcompat j).1, ← (hcompat j).2, hembV_inj.eq_iff]
      rw [hQ_eq, ho_bdry u]
      simp [β]
    · have hQ0 : ∑ j : Fin l, ((if tail (embE j) = v then (1 : ℤ) else 0) -
          (if head (embE j) = v then 1 else 0)) * o j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have htv : tail (embE j) ≠ v := fun h1 =>
          hvS (h1 ▸ (hcompat j).1 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        have hhv : head (embE j) ≠ v := fun h1 =>
          hvS (h1 ▸ (hcompat j).2 ▸ Finset.mem_image_of_mem embV (Finset.mem_univ _))
        simp [htv, hhv]
      rw [hQ0, Int.cast_zero, add_zero, hout_zero v hvS]
  exact hcrit.2.1 (liftBoundary_incMat tail head hloop s_all hs_all_sgn hs_all_mod)

theorem graph_h1_proof : OMA.R_arxiv_2003_09162_R2_H2_R1.H1 := by
  classical
  intro n m tail head _hn hloop hcrit c
  have hred : IsZ3Reduced tail head := threeFlowCritical_isZ3Reduced tail head hloop hcrit
  obtain ⟨hsimp, hsp⟩ := isZ3Reduced_sparse36 tail head hloop hred
  refine ⟨fun v => isSimple_deg_lt tail head hloop hsimp v, fun S => ?_⟩
  change (internalEdges tail head S).card ≤ 2 * (S.card - 1) ∨
    (internalEdges tail head S).card + 7 ≤ 3 * S.card
  by_cases hS4 : S.card ≤ 4
  · left
    have hc2 := isSimple_internal_le_choose2 tail head hloop hsimp S
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h] at hc2 ⊢ <;> omega
  · right
    have hS5 : 5 ≤ S.card := by omega
    have hle6 := hsp S (by omega)
    by_contra! hgt
    have heq6 : (internalEdges tail head S).card + 6 = 3 * S.card := by omega
    -- Induced subgraph on S is (3,6)-tight on S.card ≥ 5 vertices, hence strongly Z3-connected!
    let k := S.card
    let ES := internalEdges tail head S
    let l := ES.card
    let eV : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
    let eE : Fin l ≃ ES := (Fintype.equivFinOfCardEq (by simp [l])).symm
    let embV : Fin k → Fin n := fun i => (eV i).1
    let embE : Fin l → Fin m := fun j => (eE j).1
    have hembV_inj : Function.Injective embV := fun _ _ h => eV.injective (Subtype.ext h)
    have hembE_inj : Function.Injective embE := fun _ _ h => eE.injective (Subtype.ext h)
    let t' : Fin l → Fin k := fun j =>
      eV.symm ⟨tail (embE j), (Finset.mem_filter.mp (eE j).2).2.1⟩
    let h' : Fin l → Fin k := fun j =>
      eV.symm ⟨head (embE j), (Finset.mem_filter.mp (eE j).2).2.2⟩
    have hcompat : ∀ j : Fin l, embV (t' j) = tail (embE j) ∧ embV (h' j) = head (embE j) :=
      fun j => by simp [embV, t', h']
    have htight : IsTight36 t' h' := by
      refine ⟨hS5, ?_, ?_, heq6, ?_⟩
      · intro j heq
        have := congrArg embV heq
        rw [(hcompat j).1, (hcompat j).2] at this
        exact hloop (embE j) this
      · intro j₁ j₂ hpar
        apply hembE_inj; apply hsimp
        rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by rw [← (hcompat j₁).1, ← (hcompat j₂).1, h1],
                        by rw [← (hcompat j₁).2, ← (hcompat j₂).2, h2]⟩
        · exact Or.inr ⟨by rw [← (hcompat j₁).1, ← (hcompat j₂).2, h1],
                        by rw [← (hcompat j₁).2, ← (hcompat j₂).1, h2]⟩
      · intro X hX3
        let X' := X.image embV
        have hX'_card : X'.card = X.card := Finset.card_image_of_injective X hembV_inj
        have hle : (internalEdges t' h' X).card ≤ (internalEdges tail head X').card := by
          have hsub : (internalEdges t' h' X).image embE ⊆ internalEdges tail head X' := by
            intro e he
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
            have ⟨htj, hhj⟩ := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hcompat j).1 ▸ Finset.mem_image_of_mem embV htj,
              (hcompat j).2 ▸ Finset.mem_image_of_mem embV hhj⟩
          rw [← Finset.card_image_of_injective _ hembE_inj]
          exact Finset.card_le_card hsub
        exact hle.trans (hX'_card ▸ hsp X' (by omega))
    have hstrong : IsStronglyZ3Connected t' h' := tight_stronglyZ3Connected k l t' h' htight
    exact hred ⟨k, l, embV, embE, t', h', by omega, hembV_inj, hembE_inj, hcompat, hstrong⟩

end

end OMA.P_arxiv_2003_09162_R2_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2003_09162_R2_H2_R1.H1 :=
  OMA.P_arxiv_2003_09162_R2_H2_R1_H1.graph_h1_proof
