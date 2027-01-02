import OMAStatements.S_mo_404174_c2
-- Problem: mo-404174-c2
-- Upstream: open-math-agents statements/mo-404174-c2.lean (declaration OMA.S_mo_404174_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Ad(SU(n))-invariant negative trace inner product, non-invariant perturbed inner product for n >= 2, and uniqueness up to positive scalar on su(2). -/
namespace OMA.P1
open OMA.S_mo_404174_c2

private noncomputable def negTraceForm (n : ℕ) :
    LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => -((X * Y).trace.re))
    (fun X₁ X₂ Y => by simp [add_mul, Matrix.trace_add]; ring)
    (fun c X Y => by simp [Matrix.trace_smul, Complex.real_smul])
    (fun X Y₁ Y₂ => by simp [mul_add, Matrix.trace_add]; ring)
    (fun c X Y => by simp [Matrix.trace_smul, Complex.real_smul])

private lemma negTraceForm_apply (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    negTraceForm n X Y = -((X * Y).trace.re) := rfl

private lemma negTraceForm_isInner (n : ℕ) : IsInner n (negTraceForm n) := by
  constructor
  · intro X Y
    simp only [negTraceForm_apply, Matrix.trace_mul_comm X Y]
  · intro X hX hne
    rw [negTraceForm_apply]
    have hneg : -(X * X) = X.conjTranspose * X := by
      rw [hX.1, neg_mul]
    have htr : -((X * X).trace.re) = (X.conjTranspose * X).trace.re := by
      rw [← hneg, Matrix.trace_neg, Complex.neg_re]
    rw [htr]
    have hsum : (X.conjTranspose * X).trace.re =
        ∑ i : Fin n, ∑ j : Fin n, ((X j i).re ^ 2 + (X j i).im ^ 2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add, sq]
    rw [hsum]
    have hex : ∃ i j : Fin n, X j i ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne
      ext j i
      exact hall i j
    rcases hex with ⟨i₀, j₀, hij⟩
    have hpos : 0 < (X j₀ i₀).re ^ 2 + (X j₀ i₀).im ^ 2 := by
      have hre_or_im : (X j₀ i₀).re ≠ 0 ∨ (X j₀ i₀).im ≠ 0 := by
        by_contra hboth
        push_neg at hboth
        exact hij (Complex.ext hboth.1 hboth.2)
      rcases hre_or_im with h | h
      · have : 0 < (X j₀ i₀).re ^ 2 := sq_pos_of_ne_zero h
        linarith [sq_nonneg (X j₀ i₀).im]
      · have : 0 < (X j₀ i₀).im ^ 2 := sq_pos_of_ne_zero h
        linarith [sq_nonneg (X j₀ i₀).re]
    have hinner_nn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, ((X j i).re ^ 2 + (X j i).im ^ 2) :=
      fun i => Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsingle : (X j₀ i₀).re ^ 2 + (X j₀ i₀).im ^ 2 ≤
        ∑ j : Fin n, ((X j i₀).re ^ 2 + (X j i₀).im ^ 2) :=
      Finset.single_le_sum (f := fun j => (X j i₀).re ^ 2 + (X j i₀).im ^ 2)
        (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j₀)
    have houter : ∑ j : Fin n, ((X j i₀).re ^ 2 + (X j i₀).im ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, ((X j i).re ^ 2 + (X j i).im ^ 2) :=
      Finset.single_le_sum (fun i _ => hinner_nn i) (Finset.mem_univ i₀)
    linarith

private lemma negTraceForm_adInv (n : ℕ) : AdInv n (negTraceForm n) := by
  intro g hg X Y _ _
  simp only [negTraceForm_apply]
  have hunit : star g * g = 1 := (Matrix.mem_unitaryGroup_iff'.mp hg.1)
  have hmul : g * X * star g * (g * Y * star g) = g * (X * Y) * star g := by
    calc g * X * star g * (g * Y * star g)
        = g * X * (star g * g) * Y * star g := by simp only [Matrix.mul_assoc]
      _ = g * X * 1 * Y * star g := by rw [hunit]
      _ = g * (X * Y) * star g := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hunit, Matrix.one_mul]

private lemma exists_non_adInv (n : ℕ) (hn : 2 ≤ n) :
    ∃ B, IsInner n B ∧ ¬ AdInv n B := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    negTraceForm n +
    LinearMap.mk₂ ℝ (fun X Y => (X i0 i0).im * (Y i0 i0).im)
      (fun X₁ X₂ Y => by simp [add_mul])
      (fun c X Y => by simp [Complex.real_smul]; ring)
      (fun X Y₁ Y₂ => by simp [mul_add])
      (fun c X Y => by simp [Complex.real_smul]; ring)
  refine ⟨B, ?_, ?_⟩
  · constructor
    · intro X Y
      simp only [B, LinearMap.add_apply, LinearMap.mk₂_apply, negTraceForm_apply,
        Matrix.trace_mul_comm X Y, mul_comm]
    · intro X hX hne
      have hpos := (negTraceForm_isInner n).2 X hX hne
      have hsq : 0 ≤ (X i0 i0).im * (X i0 i0).im := mul_self_nonneg _
      simp only [B, LinearMap.add_apply, LinearMap.mk₂_apply]
      linarith
  · intro had
    -- X = diag(I, -I, 0, ...)
    let X : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j =>
        if i = i0 ∧ j = i0 then Complex.I
        else if i = i1 ∧ j = i1 then -Complex.I
        else 0
    have hX_su : IsSu n X := by
      constructor
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, X, Matrix.of_apply]
        by_cases h1 : j = i0 ∧ i = i0
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · by_cases h2 : j = i1 ∧ i = i1
          · rcases h2 with ⟨rfl, rfl⟩; simp [h01.symm]
          · have h1' : ¬(i = i0 ∧ j = i0) := fun h => h1 ⟨h.2, h.1⟩
            have h2' : ¬(i = i1 ∧ j = i1) := fun h => h2 ⟨h.2, h.1⟩
            simp [h1, h2, h1', h2']
      · simp only [Matrix.trace, Matrix.diag, X, Matrix.of_apply]
        have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ ({i0, i1} : Finset (Fin n)) →
            (if i = i0 ∧ i = i0 then Complex.I else if i = i1 ∧ i = i1 then -Complex.I else 0) = 0 := by
          intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
        rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hsub, Finset.sum_pair h01]
        simp [h01.symm]
    -- g = 2x2 rotation by π/4 in (i0, i1) block, identity elsewhere
    let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
    have hc_sq : c * c = (2 : ℂ)⁻¹ := by
      simp only [c]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    have hc_conj : star c = c := by simp [c]
    have hc_star : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
    let g : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j =>
        if i = i0 ∧ j = i0 then c
        else if i = i0 ∧ j = i1 then c
        else if i = i1 ∧ j = i0 then -c
        else if i = i1 ∧ j = i1 then c
        else if i = j then 1
        else 0
    have hg_unit : g ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply]
      have hg_row : ∀ a k : Fin n, g a k =
          if a = i0 then if k = i0 then c else if k = i1 then c else 0
          else if a = i1 then if k = i0 then -c else if k = i1 then c else 0
          else if a = k then 1 else 0 := by
        intro a k
        simp only [g, Matrix.of_apply]
        by_cases ha0 : a = i0
        · subst ha0
          by_cases hk0 : k = i0
          · simp [hk0]
          · by_cases hk1 : k = i1
            · simp [hk0, hk1, h01]
            · simp [hk0, hk1, Ne.symm hk0]
        · by_cases ha1 : a = i1
          · subst ha1
            by_cases hk0 : k = i0
            · simp [hk0, h01.symm]
            · by_cases hk1 : k = i1
              · simp [hk0, hk1, h01.symm]
              · simp [hk0, hk1, h01.symm, Ne.symm hk1]
          · simp [ha0, ha1]
      have hterm : ∀ k : Fin n, g i k * star (g j k) =
          (if i = i0 then if k = i0 then c else if k = i1 then c else 0
           else if i = i1 then if k = i0 then -c else if k = i1 then c else 0
           else if i = k then 1 else 0) *
          (if j = i0 then if k = i0 then c else if k = i1 then c else 0
           else if j = i1 then if k = i0 then -c else if k = i1 then c else 0
           else if j = k then 1 else 0) := by
        intro k
        rw [hg_row i k, hg_row j k]
        congr 1
        by_cases hj0 : j = i0
        · simp only [hj0, if_true]
          by_cases hk0 : k = i0 <;> by_cases hk1 : k = i1 <;> simp [hk0, hk1, hc_star]
        · by_cases hj1 : j = i1
          · simp only [hj0, hj1, if_false, if_true]
            by_cases hk0 : k = i0 <;> by_cases hk1 : k = i1 <;> simp [hk0, hk1, h01.symm, hc_star]
          · simp only [hj0, hj1, if_false]
            by_cases hjk : j = k <;> simp [hjk]
      simp_rw [hterm]
      by_cases hi0 : i = i0
      · subst hi0
        have hsub : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i0, i1} : Finset (Fin n)) →
            (if k = i0 then c else if k = i1 then c else 0) *
            (if j = i0 then if k = i0 then c else if k = i1 then c else 0
             else if j = i1 then if k = i0 then -c else if k = i1 then c else 0
             else if j = k then 1 else 0) = 0 := by
          intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hk.1, hk.2]
        simp only [if_true]
        rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hsub, Finset.sum_pair h01]
        by_cases hj0 : j = i0
        · subst hj0; simp [h01, h01.symm, hc_sq]; norm_num
        · by_cases hj1 : j = i1
          · subst hj1; simp [h01, h01.symm]
          · simp [hj0, hj1, h01.symm, Ne.symm hj0, Ne.symm hj1]
      · by_cases hi1 : i = i1
        · subst hi1
          have hsub : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i0, i1} : Finset (Fin n)) →
              (if k = i0 then -c else if k = i1 then c else 0) *
              (if j = i0 then if k = i0 then c else if k = i1 then c else 0
               else if j = i1 then if k = i0 then -c else if k = i1 then c else 0
               else if j = k then 1 else 0) = 0 := by
            intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk.1, hk.2]
          simp only [h01.symm, if_false, if_true]
          rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hsub, Finset.sum_pair h01]
          by_cases hj0 : j = i0
          · subst hj0; simp [h01.symm]
          · by_cases hj1 : j = i1
            · subst hj1; simp [h01.symm, hc_sq]; norm_num
            · simp [hj0, hj1, h01.symm, Ne.symm hj0, Ne.symm hj1]
        · simp only [hi0, hi1, if_false]
          rw [Finset.sum_eq_single i]
          · by_cases hj0 : j = i0
            · subst hj0; simp [hi0, hi1, Ne.symm hi0]
            · by_cases hj1 : j = i1
              · subst hj1; simp [hi0, hi1, Ne.symm hi1]
              · simp [hj0, hj1, eq_comm]
          · intro k _ hki; simp [Ne.symm hki]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hg_det : g.det = 1 := by
      -- Compute det g by cofactor or by noticing g = 1 outside {i0, i1}
      -- Even simpler: g.det = ∑ σ, sign σ * ∏ i, g i (σ i); only σ fixing all i ∉ {i0, i1} contribute!
      rw [Matrix.det_apply]
      let S : Finset (Equiv.Perm (Fin n)) := {1, Equiv.swap i0 i1}
      have hsub : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), σ ∉ S →
          Equiv.Perm.sign σ • ∏ i : Fin n, g (σ i) i = 0 := by
        intro σ _ hσ
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
        have hex : ∃ i : Fin n, g (σ i) i = 0 := by
          by_contra hall
          push_neg at hall
          have hfix : ∀ i : Fin n, i ≠ i0 → i ≠ i1 → σ i = i := by
            intro i hi0 hi1
            have hne := hall i
            simp only [g, Matrix.of_apply, hi0, hi1, and_false, if_false] at hne
            by_contra hsi
            simp [hsi] at hne
          have h0_mem : σ i0 = i0 ∨ σ i0 = i1 := by
            by_contra hboth
            push_neg at hboth
            have h1 := σ.injective (hfix (σ i0) hboth.1 hboth.2)
            exact hboth.1 h1
          rcases h0_mem with h0 | h0
          · have h1 : σ i1 = i1 := by
              by_contra h1ne
              by_cases h10 : σ i1 = i0
              · exact h01 (σ.injective (h0.trans h10.symm))
              · have h2 := σ.injective (hfix (σ i1) h10 h1ne)
                exact h1ne h2
            apply hσ.1
            ext i
            by_cases hi0 : i = i0
            · subst hi0; simp [h0]
            · by_cases hi1 : i = i1
              · subst hi1; simp [h1]
              · simp [hfix i hi0 hi1]
          · have h1 : σ i1 = i0 := by
              by_contra h1ne
              by_cases h11 : σ i1 = i1
              · exact h01 (σ.injective (h0.trans h11.symm))
              · have h2 := σ.injective (hfix (σ i1) h1ne h11)
                exact h11 h2
            apply hσ.2
            ext i
            by_cases hi0 : i = i0
            · subst hi0; simp [h0]
            · by_cases hi1 : i = i1
              · subst hi1; simp [h1]
              · simp [hfix i hi0 hi1, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        rcases hex with ⟨i, hi⟩
        have hprod0 : ∏ j : Fin n, g (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        rw [hprod0, smul_zero]
      have hne_swap : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap i0 i1 := by
        intro h
        have := congrArg (fun σ : Equiv.Perm (Fin n) => σ i0) h
        simp [h01] at this
      rw [← Finset.sum_subset (Finset.subset_univ S) hsub, Finset.sum_pair hne_swap]
      have hprod1 : ∏ i : Fin n, g i i = c * c := by
        have hsub' : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ ({i0, i1} : Finset (Fin n)) → g i i = 1 := by
          intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [g, hi.1, hi.2]
        rw [← Finset.prod_subset (Finset.subset_univ {i0, i1}) hsub', Finset.prod_pair h01]
        simp [g, h01, h01.symm]
      have hprod2 : ∏ i : Fin n, g (Equiv.swap i0 i1 i) i = -(c * c) := by
        have hsub' : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ ({i0, i1} : Finset (Fin n)) →
            g (Equiv.swap i0 i1 i) i = 1 := by
          intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [g, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, hi.1, hi.2]
        rw [← Finset.prod_subset (Finset.subset_univ {i0, i1}) hsub', Finset.prod_pair h01]
        simp [g, h01, h01.symm]
      simp only [map_one, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq,
        Equiv.Perm.sign_swap h01, Units.val_neg, Units.val_one, neg_smul, one_zsmul,
        hprod1, hprod2, hc_sq]
      norm_num
    have hg_su : g ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := ⟨hg_unit, hg_det⟩
    have hinv := had g hg_su X X hX_su hX_su
    have hneg_eq := negTraceForm_adInv n g hg_su X X hX_su hX_su
    simp only [B, LinearMap.add_apply, LinearMap.mk₂_apply] at hinv
    rw [hneg_eq] at hinv
    -- Compute (g * X * star g) i0 i0 = 0 whereas X i0 i0 = I
    have hX00 : (X i0 i0).im = 1 := by simp [X]
    have hgX00 : (g * X * star g) i0 i0 = 0 := by
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      have hXg : ∀ k : Fin n, (∑ l : Fin n, g i0 l * X l k) * star (g i0 k) =
          if k = i0 then c * Complex.I * c else if k = i1 then c * (-Complex.I) * c else 0 := by
        intro k
        by_cases hk0 : k = i0
        · subst hk0
          rw [Finset.sum_eq_single i0]
          · simp [g, X, hc_conj, hc_star]
          · intro l _ hl0; by_cases hl1 : l = i1 <;> simp [X, hl0, hl1, h01, h01.symm]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · by_cases hk1 : k = i1
          · subst hk1
            rw [Finset.sum_eq_single i1]
            · simp [g, X, h01, h01.symm, hc_conj, hc_star]
            · intro l _ hl1; by_cases hl0 : l = i0 <;> simp [X, hl0, hl1, h01, h01.symm]
            · intro h; exact absurd (Finset.mem_univ i1) h
          · have h0 : ∑ l : Fin n, g i0 l * X l k = 0 :=
              Finset.sum_eq_zero fun l _ => by simp [X, hk0, hk1]
            simp [h0, hk0, hk1]
      simp_rw [hXg]
      have hsub : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i0, i1} : Finset (Fin n)) →
          (if k = i0 then c * Complex.I * c else if k = i1 then c * (-Complex.I) * c else 0) = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2]
      rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) hsub, Finset.sum_pair h01]
      simp [h01.symm]
    rw [hgX00, hX00] at hinv
    simp at hinv

private lemma su2_unique (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    (hInner : IsInner 2 B) (hAd : AdInv 2 B) :
    ∃ c : ℝ, 0 < c ∧ ∀ X Y, IsSu 2 X → IsSu 2 Y → B X Y = c * (-(X * Y).trace.re) := by
  let e1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let e2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  let e3 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
  have he1 : IsSu 2 e1 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Matrix.conjTranspose]
    · simp [e1, Matrix.trace, Fin.sum_univ_two]
  have he2 : IsSu 2 e2 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.conjTranspose]
    · simp [e2, Matrix.trace, Fin.sum_univ_two]
  have he3 : IsSu 2 e3 := by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e3, Matrix.conjTranspose]
    · simp [e3, Matrix.trace, Fin.sum_univ_two]
  have he1_ne : e1 ≠ 0 := by
    intro h; have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [e1] at this
  -- g1 = diag(I, -I) ∈ SU(2): Ad(g1)(e1) = e1, Ad(g1)(e2) = -e2, Ad(g1)(e3) = -e3
  let g1 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  have hg1 : g1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [g1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    · simp [g1, Matrix.det_fin_two]
  have hg1_e1 : g1 * e1 * star g1 = e1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g1, e1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  have hg1_e2 : g1 * e2 * star g1 = -e2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g1, e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  have hg1_e3 : g1 * e3 * star g1 = -e3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g1, e3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  have hB12 : B e1 e2 = 0 := by
    have h := hAd g1 hg1 e1 e2 he1 he2
    rw [hg1_e1, hg1_e2, map_neg] at h; linarith
  have hB13 : B e1 e3 = 0 := by
    have h := hAd g1 hg1 e1 e3 he1 he3
    rw [hg1_e1, hg1_e3, map_neg] at h; linarith
  -- g2 = !![0, 1; -1, 0] ∈ SU(2): Ad(g2)(e2) = e2, Ad(g2)(e3) = -e3
  let g2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hg2 : g2 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [g2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    · simp [g2, Matrix.det_fin_two]
  have hg2_e2 : g2 * e2 * star g2 = e2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g2, e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  have hg2_e3 : g2 * e3 * star g2 = -e3 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g2, e3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  have hB23 : B e2 e3 = 0 := by
    have h := hAd g2 hg2 e2 e3 he2 he3
    rw [hg2_e2, hg2_e3, map_neg] at h; linarith
  -- g3 = c * !![1, 1; -1, 1] ∈ SU(2): Ad(g3)(e1) = -e3 (wait: let's check!)
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ)
  have hs_sq : s * s = (2 : ℂ)⁻¹ := by
    simp only [s]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hs_star : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
  let g3 : Matrix (Fin 2) (Fin 2) ℂ := !![s, s; -s, s]
  have hg3 : g3 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [g3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hs_star, hs_sq] <;> norm_num
    · simp [g3, Matrix.det_fin_two, hs_sq]; norm_num
  have hg3_e1 : g3 * e1 * star g3 = -e3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g3, e1, e3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hs_star] <;>
      ring_nf <;> simp [show s ^ 2 = (2 : ℂ)⁻¹ by rw [sq, hs_sq]] <;> ring
  have hB33 : B e3 e3 = B e1 e1 := by
    have h := hAd g3 hg3 e1 e1 he1 he1
    simp only [hg3_e1, map_neg, LinearMap.neg_apply, neg_neg] at h
    exact h
  -- g4 = !![s, s*I; s*I, s] ∈ SU(2): Ad(g4)(e1) = e2
  let g4 : Matrix (Fin 2) (Fin 2) ℂ := !![s, s * Complex.I; s * Complex.I, s]
  have hg4 : g4 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [g4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hs_star] <;>
        ring_nf <;> simp [show s ^ 2 = (2 : ℂ)⁻¹ by rw [sq, hs_sq]] <;> norm_num
    · simp [g4, Matrix.det_fin_two]; ring_nf; simp [show s ^ 2 = (2 : ℂ)⁻¹ by rw [sq, hs_sq]]; norm_num
  have hg4_e1 : g4 * e1 * star g4 = e2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g4, e1, e2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose, hs_star] <;>
      ring_nf <;> simp [show s ^ 2 = (2 : ℂ)⁻¹ by rw [sq, hs_sq]] <;> ring
  have hB22 : B e2 e2 = B e1 e1 := by
    have h := hAd g4 hg4 e1 e1 he1 he1
    rw [hg4_e1] at h
    exact h
  -- Every X ∈ su(2) is a real linear combination of e1, e2, e3
  have hdecomp : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsSu 2 X →
      X = (X 0 0).im • e1 + (X 0 1).re • e2 + (X 0 1).im • e3 := by
    intro X ⟨hskew, htr⟩
    have h00 : (X 0 0).re = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hskew
      simp [Matrix.conjTranspose] at h; linarith
    have h11 : X 1 1 = -X 0 0 := by
      simp [Matrix.trace, Fin.sum_univ_two] at htr
      linear_combination htr
    have h10 : X 1 0 = -star (X 0 1) := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hskew
      simp [Matrix.conjTranspose] at h
      rw [Complex.star_def]
      linear_combination h
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [e1, e2, e3, Complex.real_smul, h00]
    · apply Complex.ext <;> simp [e1, e2, e3, Complex.real_smul]
    · apply Complex.ext <;> simp [e1, e2, e3, Complex.real_smul, h10]
    · apply Complex.ext <;> simp [e1, e2, e3, Complex.real_smul, h11, h00]
  refine ⟨B e1 e1 / 2, div_pos (hInner.2 e1 he1 he1_ne) two_pos, ?_⟩
  intro X Y hX hY
  have hX' := hdecomp X hX
  have hY' := hdecomp Y hY
  have hB21 : B e2 e1 = 0 := (hInner.1 e2 e1).trans hB12
  have hB31 : B e3 e1 = 0 := (hInner.1 e3 e1).trans hB13
  have hB32 : B e3 e2 = 0 := (hInner.1 e3 e2).trans hB23
  have hLHS : B X Y = B e1 e1 * ((X 0 0).im * (Y 0 0).im + (X 0 1).re * (Y 0 1).re + (X 0 1).im * (Y 0 1).im) := by
    conv_lhs => rw [hX', hY']
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB12, hB13, hB21, hB23, hB31, hB32, hB22, hB33]
    ring
  have hRHS : -((X * Y).trace.re) = 2 * ((X 0 0).im * (Y 0 0).im + (X 0 1).re * (Y 0 1).re + (X 0 1).im * (Y 0 1).im) := by
    conv_lhs => rw [hX', hY']
    simp [e1, e2, e3, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
    ring
  rw [hLHS, hRHS]
  ring

theorem sol_aux :
    (∀ n : ℕ, 2 ≤ n → ∃ B, IsInner n B ∧ ¬ AdInv n B) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ B, IsInner n B ∧ AdInv n B) ∧
    (∀ B, IsInner 2 B → AdInv 2 B →
      ∃ c : ℝ, 0 < c ∧ ∀ X Y, IsSu 2 X → IsSu 2 Y → B X Y = c * (-(X * Y).trace.re)) :=
  ⟨exists_non_adInv, fun n _ => ⟨negTraceForm n, negTraceForm_isInner n, negTraceForm_adInv n⟩, su2_unique⟩


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_404174_c2.main := OMA.P1.sol_aux
