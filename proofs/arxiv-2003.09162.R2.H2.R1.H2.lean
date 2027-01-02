import OMAReductions.R_arxiv_2003_09162_R2_H2_R1

namespace OMA.P_arxiv_2003_09162_R2_H2_R1_H2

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

private lemma exists_basis_sum_ge {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℤ} {μ : ℝ}
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      μ * (F.card : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ))
    (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∃ J : Fin d ↪ Fin m, (Matrix.of fun k c : Fin d => A (J k) c).det ≠ 0 ∧
      μ * (∑ i : Fin m, t i) ≤ ∑ k : Fin d, t (J k) := by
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
  have hpref_card : ∀ j ≤ m, (pref j).card = j := by
    intro j hj
    rw [Finset.card_image_of_injective _ σ.injective]
    have heq : (Finset.univ.filter (fun p : Fin m => p.1 < j)) =
        (Finset.range j).attach.image (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hj⟩) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun h => ⟨p.1, h, rfl⟩, fun ⟨k, hk, hkp⟩ => hkp ▸ hk⟩
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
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
  have hsum_all : ∑ i : Fin m, t i = ∑ j ∈ Finset.range m, (tseq j - tseq (j + 1)) * ((j + 1 : ℕ) : ℝ) := by
    have h1 : ∑ i : Fin m, t i = ∑ p : Fin m, t (σ p) := (Equiv.sum_comp σ t).symm
    rw [h1, ← abel_sum_identity m tseq (fun j => (j : ℝ)) (by simp) htm]
    rw [← Fin.sum_univ_eq_sum_range (fun j => tseq j * (((j + 1 : ℕ) : ℝ) - (j : ℝ))) m]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [tseq, p.2, ↓reduceDIte, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨J, hJ_det, ?_⟩
  rw [hsum_J, abel_sum_identity m tseq rseq hr0 htm, hsum_all, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have htdiff : 0 ≤ tseq j - tseq (j + 1) := by
    by_cases h1 : j + 1 < m
    · simp only [tseq, hjm, h1, ↓reduceDIte, sub_nonneg]
      exact hanti (show (⟨j, hjm⟩ : Fin m) ≤ ⟨j + 1, h1⟩ from Nat.le_succ j)
    · simp only [tseq, hjm, h1, ↓reduceDIte, sub_zero]
      exact ht _
  have hrj : μ * ((j + 1 : ℕ) : ℝ) ≤ rseq (j + 1) := by
    have hcard := hpref_card (j + 1) hjm
    have hr := hrank (pref (j + 1))
    rw [hcard] at hr
    exact hr
  calc μ * ((tseq j - tseq (j + 1)) * ((j + 1 : ℕ) : ℝ))
      = (tseq j - tseq (j + 1)) * (μ * ((j + 1 : ℕ) : ℝ)) := by ring
    _ ≤ (tseq j - tseq (j + 1)) * rseq (j + 1) :=
        mul_le_mul_of_nonneg_left hrj htdiff

private lemma exists_weights_leverage_ge {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℤ} {μ ρ : ℝ}
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      μ * (F.card : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ))
    (hρμ : ρ < μ) :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
      ∀ i : Fin m, ρ ≤ w i * ((fun j => (A i j : ℝ)) ⬝ᵥ
        ((gram (fun i j => (A i j : ℝ)) w)⁻¹ *ᵥ (fun j => (A i j : ℝ)))) := by
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  have hdet_pos : ∀ t : Fin m → ℝ, 0 < (gram a (fun i => Real.exp (t i))).det := by
    intro t
    obtain ⟨J, hJ, _⟩ := exists_basis_sum_ge hfull hrank (fun _ => 0) (fun _ => le_rfl)
    have hle := det_gram_ge_basis (fun i => Real.exp_pos (t i)) J hJ
    exact lt_of_lt_of_le (Finset.prod_pos fun k _ => Real.exp_pos _) hle
  let F : (Fin m → ℝ) → ℝ := fun t =>
    Real.log (gram a (fun i => Real.exp (t i))).det - ρ * ∑ i : Fin m, t i
  have hcoerc : ∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) → (μ - ρ) * (∑ i : Fin m, t i) ≤ F t := by
    intro t ht
    obtain ⟨J, hJ, hsum⟩ := exists_basis_sum_ge hfull hrank t ht
    have hle := det_gram_ge_basis (fun i => Real.exp_pos (t i)) J hJ
    have hprod : ∏ k : Fin d, Real.exp (t (J k)) = Real.exp (∑ k : Fin d, t (J k)) := by
      rw [Real.exp_sum]
    rw [hprod] at hle
    have hlog : ∑ k : Fin d, t (J k) ≤ Real.log (gram a (fun i => Real.exp (t i))).det := by
      rw [← Real.log_exp (∑ k : Fin d, t (J k))]
      exact Real.log_le_log (Real.exp_pos _) hle
    simp only [F]
    linarith
  have hF_cont : Continuous F := by
    have hentry : ∀ r c : Fin d, Continuous (fun t : Fin m → ℝ => gram a (fun i => Real.exp (t i)) r c) := by
      intro r c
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
    exact hlog_cont.sub (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_apply i))
  set R := max 0 (F 0 / (μ - ρ)) + 1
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
      have h2 : F 0 < (μ - ρ) * R := by
        have hμρ : 0 < μ - ρ := sub_pos.mpr hρμ
        have hR_ge : F 0 / (μ - ρ) < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
        exact (div_lt_iff₀' hμρ).mp hR_ge
      have h3 : (μ - ρ) * R < (μ - ρ) * ∑ i : Fin m, t i :=
        mul_lt_mul_of_pos_left hsum_gt (sub_pos.mpr hρμ)
      linarith [hcoerc t ht]
  let w : Fin m → ℝ := fun i => Real.exp (tstar i)
  have hw_pos : ∀ i, 0 < w i := fun i => Real.exp_pos _
  let M : Matrix (Fin d) (Fin d) ℝ := gram a w
  have hM_det_pos : 0 < M.det := hdet_pos tstar
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_pos.ne'
  refine ⟨w, hw_pos, fun i => ?_⟩
  set ℓ := w i * (a i ⬝ᵥ (M⁻¹ *ᵥ a i))
  have hℓ_nonneg : 0 ≤ ℓ := by
    have hM_pd : M.PosDef := posDef_gram hw_pos hfull
    by_cases ha : a i = 0
    · simp [ℓ, ha]
    · have hpos : (0 : ℝ) < a i ⬝ᵥ (M⁻¹ *ᵥ a i) := by
        simpa [star_trivial] using hM_pd.inv.dotProduct_mulVec_pos ha
      exact mul_nonneg (hw_pos i).le hpos.le
  -- Compare F at tstar + s * e_i for small s > 0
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
    have hsum_s : ∑ j : Fin m, ts j = (∑ j : Fin m, tstar j) + s := by
      have h1 : ∀ j : Fin m, ts j = tstar j + (if j = i then s else 0) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [ts]
        · simp [ts, hj]
      simp_rw [h1]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hF_diff : 0 ≤ Real.log (1 + (Real.exp s - 1) * ℓ) - ρ * s := by
      have hmin := hglobal ts hts_nn
      simp only [F, hdet_s, Real.log_mul hM_det_pos.ne' hfac_pos.ne', hsum_s] at hmin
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

private lemma shifted_approx_strict {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℤ} {μ ρ : ℝ}
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      μ * (F.card : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ))
    (hρμ : ρ < μ) (b : Fin m → ℝ) :
    ∃ (x : Fin d → ℝ) (z : Fin m → ℤ), ∀ i : Fin m,
      |(fun j => (A i j : ℝ)) ⬝ᵥ x - b i - (z i : ℝ)| ≤ (1 - ρ) / 2 := by
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  obtain ⟨w, hw_pos, hlev⟩ := exists_weights_leverage_ge hfull hrank hρμ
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
  have hℓ_ge : ρ ≤ ℓ := hlev i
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

private lemma shifted_approx {m d : ℕ} (hm : 0 < m) {A : Matrix (Fin m) (Fin d) ℤ} {μ : ℝ}
    (_hμ : 0 < μ)
    (hfull : ∀ x : Fin d → ℝ, (∀ i, (fun j => (A i j : ℝ)) ⬝ᵥ x = 0) → x = 0)
    (hrank : ∀ F : Finset (Fin m),
      μ * (F.card : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (A i j : ℝ)) '' (F : Set (Fin m)))) : ℝ))
    (b : Fin m → ℝ) :
    ∃ (x : Fin d → ℝ) (z : Fin m → ℤ), ∀ i : Fin m,
      |(fun j => (A i j : ℝ)) ⬝ᵥ x - b i - (z i : ℝ)| ≤ (1 - μ) / 2 := by
  let a : Fin m → Fin d → ℝ := fun i j => (A i j : ℝ)
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let H : (Fin d → ℝ) → ℝ := fun x =>
    Finset.univ.sup' hne_m fun i => distZ (a i ⬝ᵥ x - b i)
  have hH_cont : Continuous H := by
    refine Continuous.finset_sup'_apply hne_m fun i _ => continuous_distZ.comp ?_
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
  have hH_le_all : ∀ ρ : ℝ, ρ < μ → H xstar ≤ (1 - ρ) / 2 := by
    intro ρ hρμ
    obtain ⟨x, z, hxz⟩ := shifted_approx_strict hfull hrank hρμ b
    let k : Fin d → ℤ := fun j => ⌊x j⌋
    let x' : Fin d → ℝ := fun j => x j - (k j : ℝ)
    have hx'_mem : x' ∈ Cube := fun j _ => ⟨Int.fract_nonneg (x j), (Int.fract_lt_one (x j)).le⟩
    have h1 : H xstar ≤ H x := by
      rw [← hH_per x k]
      exact hxstar_min hx'_mem
    have h2 : H x ≤ (1 - ρ) / 2 := by
      refine Finset.sup'_le hne_m _ fun i _ => ?_
      exact (distZ_le (a i ⬝ᵥ x - b i) (z i)).trans (hxz i)
    exact h1.trans h2
  have hH_mu : H xstar ≤ (1 - μ) / 2 := by
    by_contra! hgt
    have hρμ : μ - (H xstar - (1 - μ) / 2) < μ := by linarith
    have hle := hH_le_all (μ - (H xstar - (1 - μ) / 2)) hρμ
    linarith
  refine ⟨xstar, fun i => round (a i ⬝ᵥ xstar - b i), fun i => ?_⟩
  exact (Finset.le_sup' (fun i => distZ (a i ⬝ᵥ xstar - b i)) (Finset.mem_univ i)).trans hH_mu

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

theorem graph_h2_proof :
    ∀ (n m : ℕ) (tail head : Fin m → Fin n),
      13 ≤ n → m + 7 = 3 * n → (∀ e, tail e ≠ head e) →
      (∀ S : Finset (Fin n), (n - 1) * (Finset.univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)).card ≤
          m * (S.card - 1)) →
      let c := fun S : Finset (Fin n) =>
        ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
      ∃ η : Fin n → ℤ, (∑ v, η v) = 0 ∧ (∀ v, η v % 3 = 0) ∧
        ∀ S, ((∑ v ∈ S, η v) - c S) % 2 = 0 ∧
          (m : ℤ) * ((∑ v ∈ S, η v) - c S) ≤ 4 * c S := by
  classical
  intro n m tail head hn hmn hloop hunif c
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < m := by omega
  -- Step 1: Graph is connected (every proper nonempty cut has an edge)
  have hconn : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∃ e : Fin m, (tail e ∈ S ∧ head e ∉ S) ∨ (head e ∈ S ∧ tail e ∉ S) := by
    intro S hSne hSneq
    by_contra! hno
    let T := Finset.univ \ S
    have hScard : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have hTne : T.Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hSneq (Finset.eq_univ_iff_forall.mpr fun v => hsub (Finset.mem_univ v))
    have hTcard : 1 ≤ T.card := Finset.card_pos.mpr hTne
    have hSTcard : S.card + T.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [add_comm] at this
      simpa [T, Fintype.card_fin] using this
    let ES := Finset.univ.filter (fun e : Fin m => tail e ∈ S ∧ head e ∈ S)
    let ET := Finset.univ.filter (fun e : Fin m => tail e ∈ T ∧ head e ∈ T)
    have hdisj : Disjoint ES ET := by
      rw [Finset.disjoint_left]
      intro e heS heT
      have h1 := (Finset.mem_filter.mp heS).2.1
      have h2 := (Finset.mem_filter.mp heT).2.1
      exact (Finset.mem_sdiff.mp h2).2 h1
    have hunion : ES ∪ ET = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, ES, ET, Finset.mem_filter,
        true_and, T, Finset.mem_sdiff]
      by_cases ht : tail e ∈ S
      · left; exact ⟨ht, (hno e).1 ht⟩
      · right; exact ⟨ht, fun hh => ht ((hno e).2 hh)⟩
    have hm_eq : ES.card + ET.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have h1 := hunif S
    have h2 := hunif T
    have hsum : (n - 1) * (ES.card + ET.card) ≤ m * (S.card - 1) + m * (T.card - 1) := by
      rw [mul_add]; exact Nat.add_le_add h1 h2
    rw [hm_eq] at hsum
    have hsum2 : m * (S.card - 1) + m * (T.card - 1) = m * (n - 2) := by
      rw [← mul_add]; congr 1; omega
    rw [hsum2] at hsum
    have hlt : n - 2 < n - 1 := by omega
    have := Nat.mul_lt_mul_of_pos_left hlt hm_pos
    linarith
  -- Step 2: Spanning tree T and fundamental cycle matrix U : Matrix (Fin m) (Fin d) ℤ
  obtain ⟨T, hTcard, hTpaths, hTpeel⟩ := exists_spanning_tree hn_pos tail head hconn
  let nonT : Finset (Fin m) := Finset.univ \ T
  set d := m - (n - 1)
  have hnonT_card : nonT.card = d := by
    simp [nonT, Finset.card_sdiff, hTcard, d]
  let eCol : Fin d ≃ nonT := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hnonT_card)).symm
  let pathVec : Fin n → Fin n → (Fin m → ℤ) := fun x y => Classical.choose (hTpaths x y)
  have hpath_supp : ∀ x y e, e ∉ T → pathVec x y e = 0 :=
    fun x y => (Classical.choose_spec (hTpaths x y)).1
  have hpath_bdry : ∀ x y, incMat tail head *ᵥ pathVec x y = Pi.single x 1 - Pi.single y 1 :=
    fun x y => (Classical.choose_spec (hTpaths x y)).2
  let U : Matrix (Fin m) (Fin d) ℤ := fun e j =>
    (if e = (eCol j).1 then (1 : ℤ) else 0) + pathVec (head (eCol j).1) (tail (eCol j).1) e
  let B : Matrix (Fin n) (Fin m) ℤ := incMat tail head
  let Bℝ : Matrix (Fin n) (Fin m) ℝ := B.map (Int.cast : ℤ → ℝ)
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
        ext r c
        simp [Bℝ, Uℝ, Matrix.mul_apply]
      rw [← hmap, Matrix.map_apply, hZ, Int.cast_zero, Matrix.zero_apply]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  have hU_nonT : ∀ (j : Fin d) (k : Fin d), U (eCol k).1 j = if k = j then 1 else 0 := by
    intro j k
    have hk_notT : (eCol k).1 ∉ T := (Finset.mem_sdiff.mp (eCol k).2).2
    simp only [U, hpath_supp _ _ _ hk_notT, add_zero]
    by_cases h : k = j
    · subst h; simp
    · have hne : (eCol k).1 ≠ (eCol j).1 := fun heq => h (eCol.injective (Subtype.ext heq))
      simp [hne, h]
  have hU_full : ∀ x : Fin d → ℝ, (∀ e, (fun j => (U e j : ℝ)) ⬝ᵥ x = 0) → x = 0 := by
    intro x hx
    funext k
    have hk := hx (eCol k).1
    simp only [dotProduct, hU_nonT, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  have hrange_U : LinearMap.range Uℝ.mulVecLin = LinearMap.ker Bℝ.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      exact hBUℝ x
    · intro f hf
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hf
      let x : Fin d → ℝ := fun j => f (eCol j).1
      refine ⟨x, ?_⟩
      rw [Matrix.mulVecLin_apply]
      have hdiff0 : f - Uℝ *ᵥ x = 0 := by
        refine hTpeel (f - Uℝ *ᵥ x) (fun e heT => ?_) ?_
        · have he_nonT : e ∈ nonT := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heT⟩
          let k := eCol.symm ⟨e, he_nonT⟩
          have hk_eq : (eCol k).1 = e := by simp [k]
          rw [← hk_eq]
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Uℝ, Matrix.map_apply, hU_nonT,
            Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, x, sub_self]
        · rw [Matrix.mulVec_sub, hf, hBUℝ x, sub_zero]
      exact (sub_eq_zero.mp hdiff0).symm
  -- Step 3: Rank-ratio lower bound with μ = 1 - (n - 1) / m
  set μ : ℝ := 1 - ((n - 1 : ℕ) : ℝ) / (m : ℝ)
  have hμ_pos : 0 < μ := by
    have hlt : ((n - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show n - 1 < m by omega)
    have : ((n - 1 : ℕ) : ℝ) / (m : ℝ) < 1 := (div_lt_one (by exact_mod_cast hm_pos)).mpr hlt
    linarith
  have hrank : ∀ F : Finset (Fin m),
      μ * (F.card : ℝ) ≤ (Module.finrank ℝ (Submodule.span ℝ ((fun i j => (U i j : ℝ)) '' (F : Set (Fin m)))) : ℝ) := by
    intro F
    -- Let UF : Matrix F (Fin d) ℝ be row restriction of Uℝ to F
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
    -- Connected components of G - F
    let AdjF : Fin n → Fin n → Prop := fun u v =>
      ∃ e : Fin m, e ∉ F ∧ ((tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u))
    let ReachF : Fin n → Fin n → Prop := Relation.ReflTransGen AdjF
    have hReach_refl : ∀ v, ReachF v v := fun _ => Relation.ReflTransGen.refl
    have hReach_symm : ∀ u v, ReachF u v → ReachF v u := by
      intro u v h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.head ?_ ih
        rcases hstep with ⟨e, he, h1 | h2⟩
        · exact ⟨e, he, Or.inr h1⟩
        · exact ⟨e, he, Or.inl h2⟩
    have hReach_trans : ∀ u v w, ReachF u v → ReachF v w → ReachF u w :=
      fun _ _ _ => Relation.ReflTransGen.trans
    let comp : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun w => ReachF v w)
    let comps : Finset (Finset (Fin n)) := Finset.univ.image comp
    have hcomp_mem : ∀ v, v ∈ comp v := fun v => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hReach_refl v⟩
    have hcomp_eq : ∀ u v, ReachF u v → comp u = comp v := by
      intro u v huv
      ext w
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hReach_trans v u w (hReach_symm u v huv) h, fun h => hReach_trans u v w huv h⟩
    have hcomp_disj : Set.PairwiseDisjoint (comps : Set (Finset (Fin n))) id := by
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
    have hsum_comp_card : ∑ X ∈ comps, X.card = n := by
      have h := Finset.card_biUnion hcomp_disj
      rw [hcomp_biUnion, Finset.card_univ, Fintype.card_fin] at h
      simpa using h.symm
    have hcomp_pos : ∀ X ∈ comps, 1 ≤ X.card := by
      intro X hX
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
      exact Finset.card_pos.mpr ⟨u, hcomp_mem u⟩
    -- Rank-nullity on UF and B_{E \ F}
    let complF : Finset (Fin m) := Finset.univ \ F
    let BF : Matrix (Fin n) complF ℝ := fun v e => Bℝ v e.1
    -- ker UF.mulVecLin ≃ₗ ker BF.mulVecLin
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
                have := congrFun hker ⟨e, he⟩
                simpa [UF, Matrix.mulVec, dotProduct] using this
              rw [he0, mul_zero]
            have hsplit : ∑ e : Fin m, Bℝ v e * (Uℝ *ᵥ x) e =
                ∑ e ∈ complF, Bℝ v e * (Uℝ *ᵥ x) e + ∑ e ∈ F, Bℝ v e * (Uℝ *ᵥ x) e := by
              rw [← Finset.sum_sdiff (Finset.subset_univ F)]
            change ∑ e : complF, Bℝ v e.1 * (Uℝ *ᵥ x) e.1 = ∑ e : Fin m, Bℝ v e * (Uℝ *ᵥ x) e
            rw [hsplit, Finset.sum_eq_zero hzero, add_zero]
            exact Finset.sum_coe_sort complF (fun e => Bℝ v e * (Uℝ *ᵥ x) e)⟩
        map_add' := fun x y => by ext e; simp [Matrix.mulVec_add]
        map_smul' := fun c x => by ext e; simp [Matrix.mulVec_smul] }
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
        have := congrFun hdiff e
        simpa [Uℝ, Matrix.mulVec, dotProduct] using this
      exact sub_eq_zero.mp h0
    have hker_UF_le : Module.finrank ℝ (LinearMap.ker UF.mulVecLin) ≤
        Module.finrank ℝ (LinearMap.ker BF.mulVecLin) :=
      LinearMap.finrank_le_finrank_of_injective hφ_inj
    -- ker BFᵀ.mulVecLin injects into (comps → ℝ)
    let ψ : LinearMap.ker BFᵀ.mulVecLin →ₗ[ℝ] (comps → ℝ) :=
      { toFun := fun ⟨y, _⟩ X =>
          let v0 := Classical.choose (Finset.card_pos.mp (hcomp_pos X.1 X.2))
          y v0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hψ_inj : Function.Injective ψ := by
      intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
      apply Subtype.ext
      have hconst : ∀ (y : Fin n → ℝ), y ∈ LinearMap.ker BFᵀ.mulVecLin →
          ∀ u v, ReachF u v → y u = y v := by
        intro y hy u v huv
        induction huv with
        | refl => rfl
        | @tail b c _ hstep ih =>
          rw [ih]
          have hker := LinearMap.mem_ker.mp hy
          rw [Matrix.mulVecLin_apply] at hker
          have hedge : ∀ e : Fin m, e ∉ F → y (tail e) = y (head e) := by
            intro e heF
            have hec : e ∈ complF := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heF⟩
            have h0 : ∑ v : Fin n, (((if tail e = v then (1 : ℤ) else 0) -
                if head e = v then 1 else 0 : ℤ) : ℝ) * y v = 0 := by
              have h0' := congrFun hker ⟨e, hec⟩
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h0'
              simpa [BF, Bℝ, B, incMat, Matrix.map_apply] using h0'
            simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
              ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte] at h0
            linarith
          rcases hstep with ⟨e, heF, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
          · rw [← ht, ← hh, hedge e heF]
          · rw [← ht, ← hh, (hedge e heF).symm]
      funext v
      dsimp only
      let X : comps := ⟨comp v, Finset.mem_image_of_mem comp (Finset.mem_univ v)⟩
      let v0 := Classical.choose (Finset.card_pos.mp (hcomp_pos X.1 X.2))
      have hv0 : v0 ∈ comp v := Classical.choose_spec (Finset.card_pos.mp (hcomp_pos X.1 X.2))
      have hreach : ReachF v v0 := (Finset.mem_filter.mp hv0).2
      have hval : y₁ v0 = y₂ v0 := congrFun heq X
      rw [hconst y₁ hy₁ v v0 hreach, hconst y₂ hy₂ v v0 hreach, hval]
    have hker_BFt_le : Module.finrank ℝ (LinearMap.ker BFᵀ.mulVecLin) ≤ comps.card := by
      have h := LinearMap.finrank_le_finrank_of_injective hψ_inj
      simpa [Module.finrank_pi, Fintype.card_coe] using h
    -- Rank-nullity arithmetic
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
      Finset.card_pos.mpr ⟨comp ⟨0, hn_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hUF_rank_ge : F.card + 1 ≤ UF.rank + comps.card := by
      change F.card + 1 ≤ Module.finrank ℝ (LinearMap.range UF.mulVecLin) + comps.card
      omega
    -- Count edges in complF partitioned by components
    have hcompl_le : complF.card ≤
        ∑ X ∈ comps, (Finset.univ.filter (fun e : Fin m => tail e ∈ X ∧ head e ∈ X)).card := by
      have hsub : complF ⊆ comps.biUnion (fun X => Finset.univ.filter (fun e : Fin m => tail e ∈ X ∧ head e ∈ X)) := by
        intro e he
        have heF : e ∉ F := (Finset.mem_sdiff.mp he).2
        refine Finset.mem_biUnion.mpr ⟨comp (tail e),
          Finset.mem_image_of_mem comp (Finset.mem_univ _), ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcomp_mem (tail e), ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Relation.ReflTransGen.single ⟨e, heF, Or.inl ⟨rfl, rfl⟩⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_unif : (n - 1) * complF.card ≤ m * (n - comps.card) := by
      calc (n - 1) * complF.card
          ≤ (n - 1) * ∑ X ∈ comps, (Finset.univ.filter (fun e : Fin m => tail e ∈ X ∧ head e ∈ X)).card :=
            Nat.mul_le_mul_left _ hcompl_le
        _ = ∑ X ∈ comps, (n - 1) * (Finset.univ.filter (fun e : Fin m => tail e ∈ X ∧ head e ∈ X)).card :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ X ∈ comps, m * (X.card - 1) := Finset.sum_le_sum fun X _ => hunif X
        _ = m * ∑ X ∈ comps, (X.card - 1) := (Finset.mul_sum _ _ _).symm
        _ = m * (n - comps.card) := by
            congr 1
            have hadd : (∑ X ∈ comps, (X.card - 1)) + comps.card = ∑ X ∈ comps, X.card := by
              rw [show comps.card = ∑ _X ∈ comps, 1 by simp, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun X hX => Nat.sub_add_cancel (hcomp_pos X hX)
            rw [hsum_comp_card] at hadd
            omega
    have hcomps_le_n : comps.card ≤ n := by
      have h1 : comps.card = ∑ _X ∈ comps, 1 := by simp
      have h2 : ∑ _X ∈ comps, 1 ≤ ∑ X ∈ comps, X.card :=
        Finset.sum_le_sum fun X hX => hcomp_pos X hX
      omega
    have hrm_le : (comps.card - 1) * m ≤ (n - 1) * F.card := by
      have h1 : (n - 1) * (m - F.card) ≤ m * (n - comps.card) := by rwa [hcomplF_card] at hsum_unif
      zify [hF_le_m, hcomps_le_n, hcomps_pos, show 1 ≤ n by omega] at h1 ⊢
      nlinarith
    have hrm_leR : ((comps.card - 1 : ℕ) : ℝ) * (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (F.card : ℝ) := by
      exact_mod_cast hrm_le
    have hr_bound : ((comps.card - 1 : ℕ) : ℝ) ≤ (((n - 1 : ℕ) : ℝ) / (m : ℝ)) * (F.card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hm_pos)]
      exact hrm_leR
    have hUF_geR : (F.card : ℝ) - ((comps.card - 1 : ℕ) : ℝ) ≤ (UF.rank : ℝ) := by
      have h1 : (F.card : ℝ) + 1 ≤ (UF.rank : ℝ) + (comps.card : ℝ) := by exact_mod_cast hUF_rank_ge
      have h2 : ((comps.card - 1 : ℕ) : ℝ) = (comps.card : ℝ) - 1 := by
        rw [Nat.cast_sub hcomps_pos, Nat.cast_one]
      linarith
    simp only [μ]
    linarith
  -- Step 4: Apply shifted_approx with b = 1/2
  obtain ⟨x, z, hxz⟩ := shifted_approx hm_pos hμ_pos hU_full hrank (fun _ => (1 / 2 : ℝ))
  let u : Fin m → ℝ := fun e => 6 * ((Uℝ *ᵥ x) e - 1 / 2 - (z e : ℝ))
  let η : Fin n → ℤ := fun v => -3 * (B *ᵥ (fun _ => (1 : ℤ))) v - 6 * (B *ᵥ z) v
  have hη_eq : ∀ v : Fin n, (η v : ℝ) = (Bℝ *ᵥ u) v := by
    intro v
    have hu_eq : u = 6 • (Uℝ *ᵥ x) - 3 • (fun _ : Fin m => (1 : ℝ)) - 6 • (fun e => (z e : ℝ)) := by
      funext e
      simp only [u, Pi.sub_apply, Pi.smul_apply]
      ring
    rw [hu_eq, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hBUℝ x]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_zero, zero_sub, η, Int.cast_sub,
      Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    have hB1 : (Bℝ *ᵥ (fun _ : Fin m => (1 : ℝ))) v = ((B *ᵥ (fun _ : Fin m => (1 : ℤ))) v : ℝ) := by
      simp [Bℝ, Matrix.mulVec, dotProduct]
    have hBz : (Bℝ *ᵥ (fun e => (z e : ℝ))) v = ((B *ᵥ z) v : ℝ) := by
      simp [Bℝ, Matrix.mulVec, dotProduct]
    rw [hB1, hBz]
    ring
  have hu_bound : ∀ e : Fin m, |u e| ≤ 1 + 4 / (m : ℝ) := by
    intro e
    have h1 := hxz e
    have hU_apply : (Uℝ *ᵥ x) e = (fun j => (U e j : ℝ)) ⬝ᵥ x := by
      simp [Uℝ, Matrix.mulVec, dotProduct]
    rw [← hU_apply] at h1
    have h2 : |u e| = 6 * |(Uℝ *ᵥ x) e - 1 / 2 - (z e : ℝ)| := by
      simp [u, abs_mul]
    have h3 : 6 * ((1 - μ) / 2) = 1 + 4 / (m : ℝ) := by
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hmnR : (m : ℝ) + 7 = 3 * (n : ℝ) := by exact_mod_cast hmn
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      simp only [μ, hn1]
      field_simp [hmR]
      linarith
    linarith
  refine ⟨η, ?_, ?_, ?_⟩
  · -- Sum η = 0
    have hsumR : ((∑ v : Fin n, η v : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]
      simp_rw [hη_eq]
      rw [sum_incMat_mulVec_real]
      simp
    exact_mod_cast hsumR
  · -- η v % 3 = 0
    intro v
    simp only [η]
    omega
  · -- Parity and cut bound for every S
    intro S
    constructor
    · -- Parity: (∑ v ∈ S, η v - c S) % 2 = 0
      have hsum_η : ∑ v ∈ S, η v =
          -3 * ∑ v ∈ S, (B *ᵥ (fun _ => (1 : ℤ))) v - 6 * ∑ v ∈ S, (B *ᵥ z) v := by
        simp only [η, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hpar : (∑ v ∈ S, (B *ᵥ (fun _ => (1 : ℤ))) v - c S) % 2 = 0 := by
        rw [sum_incMat_mulVec_int]
        simp only [c, ← Finset.sum_sub_distrib]
        have heven : ∀ e : Fin m, 2 ∣ ((if tail e ∈ S then (1 : ℤ) else 0) -
            (if head e ∈ S then 1 else 0) - if tail e ∈ S ↔ head e ∈ S then 0 else 1) := by
          intro e
          by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S <;> simp [ht, hh]
        exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun e _ => heven e)
      rw [hsum_η]
      omega
    · -- Cut bound: m * (∑ v ∈ S, η v - c S) ≤ 4 * c S
      have hreal : (∑ v ∈ S, (η v : ℝ)) ≤ (1 + 4 / (m : ℝ)) * (c S : ℝ) := by
        simp_rw [hη_eq]
        rw [sum_incMat_mulVec_real]
        simp only [c, Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases ht : tail e ∈ S <;> by_cases hh : head e ∈ S
        · simp [ht, hh]
        · rw [if_pos ht, if_neg hh, sub_zero, if_neg (by simp [ht, hh]), mul_one]
          exact (le_abs_self (u e)).trans (hu_bound e)
        · rw [if_neg ht, if_pos hh, zero_sub, if_neg (by simp [ht, hh]), mul_one]
          exact (neg_le_abs (u e)).trans (hu_bound e)
        · simp [ht, hh]
      have hmul := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos.le)
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
      have hcalc : (m : ℝ) * ((1 + 4 / (m : ℝ)) * (c S : ℝ)) = (m : ℝ) * (c S : ℝ) + 4 * (c S : ℝ) := by
        field_simp [hmR]
      rw [hcalc] at hmul
      have hcast : ((m : ℤ) * ((∑ v ∈ S, η v) - c S) : ℝ) ≤ (4 * c S : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hcast

end

end OMA.P_arxiv_2003_09162_R2_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2003_09162_R2_H2_R1.H2 :=
  OMA.P_arxiv_2003_09162_R2_H2_R1_H2.graph_h2_proof
