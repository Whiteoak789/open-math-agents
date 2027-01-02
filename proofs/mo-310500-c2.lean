import OMAStatements.S_mo_310500_c2
-- Problem: mo-310500-c2
-- Upstream: open-math-agents statements/mo-310500-c2.lean (declaration OMA.S_mo_310500_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Continuous-time semigroup positivity and Kato / Hess-Schrader-Uhlenbrock domination for finite-graph bundle heat kernels via diagonal shift and exponential power series. -/
namespace OMA.P1
open OMA.S_mo_310500_c2

private lemma twistLaplacian_apply {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℝ] E)) (d : Fin n → ℝ)
    (v : Fin n → E) (i : Fin n) :
    twistLaplacian W U d v i = (∑ j : Fin n, W i j • U i j (v j)) - d i • v i := by
  simp [twistLaplacian]

private lemma scalLaplacian_apply {n : ℕ}
    (W : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (f : Fin n → ℝ) (i : Fin n) :
    scalLaplacian W d f i = (∑ j : Fin n, W i j * f j) - d i * f i := by
  simp [scalLaplacian]

private lemma shift_scal_nonneg {n : ℕ} (W : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (M : ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hM : ∀ i, d i ≤ M)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Fin n) :
    0 ≤ (scalLaplacian W d + M • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) f i := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scalLaplacian_apply]
  have h1 : 0 ≤ ∑ j : Fin n, W i j * f j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hW i j) (hf j)
  have h2 : 0 ≤ (M - d i) * f i := mul_nonneg (sub_nonneg.mpr (hM i)) (hf i)
  linarith

private lemma shift_scal_pow_nonneg {n : ℕ} (W : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (M : ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hM : ∀ i, d i ≤ M)
    (k : ℕ) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Fin n) :
    0 ≤ ((scalLaplacian W d + M • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) ^ k) f i := by
  induction k generalizing f i with
  | zero => simpa using hf i
  | succ k ih =>
    rw [pow_succ']
    exact shift_scal_nonneg W d M hW hM _ (fun j => ih f hf j) i

private lemma shift_scal_mono {n : ℕ} (W : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (M : ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hM : ∀ i, d i ≤ M)
    (f g : Fin n → ℝ) (hfg : ∀ i, f i ≤ g i) (i : Fin n) :
    (scalLaplacian W d + M • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) f i ≤
      (scalLaplacian W d + M • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) g i := by
  have hsub := shift_scal_nonneg W d M hW hM (g - f) (fun j => sub_nonneg.mpr (hfg j)) i
  rw [map_sub, Pi.sub_apply] at hsub
  linarith

private lemma shift_twist_dom {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℝ] E)) (d : Fin n → ℝ) (M : ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hM : ∀ i, d i ≤ M)
    (v : Fin n → E) (i : Fin n) :
    ‖(twistLaplacian W U d + M • (1 : (Fin n → E) →L[ℝ] (Fin n → E))) v i‖ ≤
      (scalLaplacian W d + M • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) (fun j => ‖v j‖) i := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    twistLaplacian_apply, scalLaplacian_apply]
  have heq : (∑ j : Fin n, W i j • U i j (v j)) - d i • v i + M • v i =
      (∑ j : Fin n, W i j • U i j (v j)) + (M - d i) • v i := by
    rw [sub_smul]; abel
  rw [heq]
  calc ‖(∑ j : Fin n, W i j • U i j (v j)) + (M - d i) • v i‖
      ≤ ‖∑ j : Fin n, W i j • U i j (v j)‖ + ‖(M - d i) • v i‖ := norm_add_le _ _
    _ ≤ (∑ j : Fin n, ‖W i j • U i j (v j)‖) + ‖(M - d i) • v i‖ := by
        gcongr; exact norm_sum_le _ _
    _ = (∑ j : Fin n, W i j * ‖v j‖) + (M - d i) * ‖v i‖ := by
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hW i j), (U i j).norm_map]
        · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hM i))]
    _ = (∑ j : Fin n, W i j * ‖v j‖) - d i * ‖v i‖ + M * ‖v i‖ := by ring

private lemma shift_twist_pow_dom {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℝ] E)) (d : Fin n → ℝ) (M : ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (hM : ∀ i, d i ≤ M)
    (k : ℕ) (v : Fin n → E) (i : Fin n) :
    ‖((twistLaplacian W U d + M • (1 : (Fin n → E) →L[ℝ] (Fin n → E))) ^ k) v i‖ ≤
      ((scalLaplacian W d + M • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) ^ k) (fun j => ‖v j‖) i := by
  induction k generalizing v i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    calc ‖(twistLaplacian W U d + M • 1) (((twistLaplacian W U d + M • 1) ^ k) v) i‖
        ≤ (scalLaplacian W d + M • 1)
            (fun j => ‖((twistLaplacian W U d + M • 1) ^ k) v j‖) i :=
          shift_twist_dom W U d M hW hM _ i
      _ ≤ (scalLaplacian W d + M • 1)
            (((scalLaplacian W d + M • 1) ^ k) (fun j => ‖v j‖)) i :=
          shift_scal_mono W d M hW hM _ _ (fun j => ih v j) i

private lemma exp_shift_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : F →L[ℝ] F) (t M : ℝ) :
    NormedSpace.exp (t • L) =
      Real.exp (-(t * M)) • NormedSpace.exp (t • (L + M • (1 : F →L[ℝ] F))) := by
  letI : NormedAlgebra ℚ (F →L[ℝ] F) := NormedAlgebra.restrictScalars ℚ ℝ (F →L[ℝ] F)
  have hsplit : t • L = (-(t * M)) • (1 : F →L[ℝ] F) + t • (L + M • (1 : F →L[ℝ] F)) := by
    rw [smul_add, smul_smul, neg_smul]; abel
  have hcomm : Commute ((-(t * M)) • (1 : F →L[ℝ] F)) (t • (L + M • (1 : F →L[ℝ] F))) := by
    simp [Commute, SemiconjBy]
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm]
  have h1 : NormedSpace.exp ((-(t * M)) • (1 : F →L[ℝ] F)) =
      Real.exp (-(t * M)) • (1 : F →L[ℝ] F) := by
    have ha : (-(t * M)) • (1 : F →L[ℝ] F) = algebraMap ℝ (F →L[ℝ] F) (-(t * M)) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [ha, ← NormedSpace.map_exp (algebraMap ℝ (F →L[ℝ] F)) (continuous_algebraMap ℝ (F →L[ℝ] F))]
    simp [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  rw [h1, smul_mul_assoc, one_mul]

private lemma exp_summable_terms {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : F →L[ℝ] F) :
    Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • A ^ k) := by
  have hs := NormedSpace.expSeries_summable (𝕂 := ℝ) A
  simpa [NormedSpace.expSeries_apply_eq] using hs

private lemma exp_apply_coord {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : (Fin n → E) →L[ℝ] (Fin n → E)) (v : Fin n → E) (i : Fin n) :
    NormedSpace.exp A v i = ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (A ^ k) v i) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  let ev : ((Fin n → E) →L[ℝ] (Fin n → E)) →L[ℝ] E :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.apply ℝ (Fin n → E) v)
  have h := ev.map_tsum (exp_summable_terms A)
  simpa [ev] using h

theorem sol_aux : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (W : Fin n → Fin n → ℝ) (U : Fin n → Fin n → (E →ₗᵢ[ℝ] E))
    (d : Fin n → ℝ),
    (∀ i j, 0 ≤ W i j) →
    (∀ (t : ℝ), 0 ≤ t → ∀ (f : Fin n → ℝ), (∀ i, 0 ≤ f i) →
      ∀ i, 0 ≤ NormedSpace.exp (t • scalLaplacian W d) f i) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (v : Fin n → E) (i : Fin n),
      ‖NormedSpace.exp (t • twistLaplacian W U d) v i‖ ≤
        NormedSpace.exp (t • scalLaplacian W d) (fun j => ‖v j‖) i) := by
  intro n E _ _ _ W U d hW
  let M : ℝ := ∑ i : Fin n, |d i|
  have hM : ∀ i : Fin n, d i ≤ M := fun i =>
    (le_abs_self (d i)).trans (Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ i))
  let As : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := scalLaplacian W d + M • 1
  let At : (Fin n → E) →L[ℝ] (Fin n → E) := twistLaplacian W U d + M • 1
  constructor
  · intro t ht f hf i
    rw [exp_shift_eq (scalLaplacian W d) t M, ContinuousLinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
    rw [exp_apply_coord (t • As) f i]
    refine tsum_nonneg fun k => ?_
    rw [smul_pow, ContinuousLinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (pow_nonneg ht k) (shift_scal_pow_nonneg W d M hW hM k f hf i))
  · intro t ht v i
    rw [exp_shift_eq (twistLaplacian W U d) t M, exp_shift_eq (scalLaplacian W d) t M,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)),
      smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    rw [exp_apply_coord (t • At) v i, exp_apply_coord (t • As) (fun j => ‖v j‖) i]
    have hsumm_s : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((t • As) ^ k) (fun j => ‖v j‖) i) := by
      let ev : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (fun j => ‖v j‖))
      simpa [ev] using ev.summable (exp_summable_terms (t • As))
    have hsumm_norm : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • ((t • At) ^ k) v i‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsumm_s
      rw [smul_pow, smul_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
        Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
        Real.norm_of_nonneg (pow_nonneg ht k), smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (shift_twist_pow_dom W U d M hW hM k v i) (pow_nonneg ht k))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
    refine Summable.tsum_le_tsum (fun k => ?_) hsumm_norm hsumm_s
    rw [smul_pow, smul_pow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Real.norm_of_nonneg (pow_nonneg ht k), smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (shift_twist_pow_dom W U d M hW hM k v i) (pow_nonneg ht k))
      (inv_nonneg.mpr (Nat.cast_nonneg _))


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_mo_310500_c2.main := OMA.P1.sol_aux
