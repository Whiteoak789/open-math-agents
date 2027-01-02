import OMAReductions.R_mo_471120_R2
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.P_mo_471120_R2_H3

open OMA.S_mo_471120 Bundle Manifold Filter Topology Set Metric ContinuousLinearMap
open scoped BigOperators ContDiff Manifold BoundedContinuousFunction

noncomputable section

private def e7 (i : Fin 7) : Coordinates 7 := EuclideanSpace.single i (1 : ℝ)

private lemma norm_e7 (i : Fin 7) : ‖e7 i‖ = 1 := by
  simp [e7]

private lemma e7_apply (i j : Fin 7) : (e7 i).ofLp j = if j = i then 1 else 0 := by
  simp [e7, PiLp.single_apply]

private lemma e7_expand (v : Coordinates 7) : v = ∑ i : Fin 7, v i • e7 i := by
  ext j
  simp [e7, Pi.single_apply]

/-! ### Section 1: Multilinear coordinate expansion in `Coordinates 7` -/

private def basisMultilin (k : ℕ) (ι : Fin k → Fin 7) : Coordinates 7 [×k]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℝ).compContinuousLinearMap
    (fun j => EuclideanSpace.proj (ι j))

private lemma basisMultilin_apply (k : ℕ) (ι : Fin k → Fin 7) (v : Fin k → Coordinates 7) :
    basisMultilin k ι v = ∏ j : Fin k, v j (ι j) := by
  simp [basisMultilin, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]

private lemma norm_basisMultilin_le (k : ℕ) (ι : Fin k → Fin 7) :
    ‖basisMultilin k ι‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul, basisMultilin_apply, Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => ?_)
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v j) (ι j)

private def fromCoords (k : ℕ) (c : (Fin k → Fin 7) → ℝ) : Coordinates 7 [×k]→L[ℝ] ℝ :=
  ∑ ι : Fin k → Fin 7, c ι • basisMultilin k ι

private lemma fromCoords_apply (k : ℕ) (c : (Fin k → Fin 7) → ℝ) (v : Fin k → Coordinates 7) :
    fromCoords k c v = ∑ ι : Fin k → Fin 7, c ι * ∏ j : Fin k, v j (ι j) := by
  simp [fromCoords, basisMultilin_apply]

private lemma fromCoords_sub (k : ℕ) (c₁ c₂ : (Fin k → Fin 7) → ℝ) :
    fromCoords k c₁ - fromCoords k c₂ = fromCoords k (fun ι => c₁ ι - c₂ ι) := by
  ext v
  simp only [sub_apply, fromCoords_apply, ← Finset.sum_sub_distrib, sub_mul]

private lemma norm_fromCoords_le (k : ℕ) (c : (Fin k → Fin 7) → ℝ) :
    ‖fromCoords k c‖ ≤ ∑ ι : Fin k → Fin 7, |c ι| := by
  unfold fromCoords
  calc ‖∑ ι : Fin k → Fin 7, c ι • basisMultilin k ι‖
      ≤ ∑ ι : Fin k → Fin 7, ‖c ι • basisMultilin k ι‖ := norm_sum_le _ _
    _ = ∑ ι : Fin k → Fin 7, |c ι| * ‖basisMultilin k ι‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ ι : Fin k → Fin 7, |c ι| * 1 := by
        refine Finset.sum_le_sum fun ι _ => ?_
        exact mul_le_mul_of_nonneg_left (norm_basisMultilin_le k ι) (abs_nonneg _)
    _ = ∑ ι : Fin k → Fin 7, |c ι| := by simp

private lemma multilinear_eq_fromCoords {k : ℕ} (M : Coordinates 7 [×k]→L[ℝ] ℝ) :
    M = fromCoords k (fun ι => M (fun j => e7 (ι j))) := by
  ext v
  rw [fromCoords_apply]
  have hv : v = fun j => ∑ i ∈ (Finset.univ : Finset (Fin 7)), v j i • e7 i := by
    funext j
    exact e7_expand (v j)
  conv_lhs => rw [hv]
  rw [M.map_sum_finset]
  simp only [Fintype.piFinset_univ, ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

private lemma abs_eval_e7_le {k : ℕ} (M : Coordinates 7 [×k]→L[ℝ] ℝ) (ι : Fin k → Fin 7) :
    |M (fun j => e7 (ι j))| ≤ ‖M‖ := by
  have h := M.le_opNorm (fun j => e7 (ι j))
  simpa [norm_e7, Real.norm_eq_abs] using h

private lemma continuousOn_fromCoords {k : ℕ} {s : Set (Coordinates 7)}
    {c : (Fin k → Fin 7) → Coordinates 7 → ℝ} (hc : ∀ ι, ContinuousOn (c ι) s) :
    ContinuousOn (fun z => fromCoords k (fun ι => c ι z)) s := by
  unfold fromCoords
  exact continuousOn_finsetSum _ fun ι _ => (hc ι).smul continuousOn_const

/-! ### Section 2: Bilinear forms from matrices and positive-definiteness -/

private def matToBilin (M : Matrix (Fin 7) (Fin 7) ℝ) :
    Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ :=
  ∑ r : Fin 7, ∑ s : Fin 7,
    M r s • ((EuclideanSpace.proj r).smulRight (EuclideanSpace.proj s))

private lemma matToBilin_apply (M : Matrix (Fin 7) (Fin 7) ℝ) (v w : Coordinates 7) :
    matToBilin M v w = ∑ r : Fin 7, ∑ s : Fin 7, M r s * (v r * w s) := by
  simp only [matToBilin, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

private lemma matToBilin_symm_of_eq {M : Matrix (Fin 7) (Fin 7) ℝ}
    (hsym : ∀ r s, M r s = M s r) (v w : Coordinates 7) :
    matToBilin M v w = matToBilin M w v := by
  rw [matToBilin_apply, matToBilin_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hsym s r]
  ring

private lemma matToBilin_pos_of_symm_psd_det {M : Matrix (Fin 7) (Fin 7) ℝ}
    (hsym : ∀ r s, M r s = M s r)
    (hpsd : ∀ w : Coordinates 7, 0 ≤ matToBilin M w w)
    (hdet : M.det ≠ 0) :
    ∀ w : Coordinates 7, w ≠ 0 → 0 < matToBilin M w w := by
  intro w hw
  rcases lt_or_eq_of_le (hpsd w) with hpos | hzero
  · exact hpos
  · exfalso
    have horth : ∀ y : Coordinates 7, matToBilin M y w = 0 := by
      intro y
      by_contra hne
      set b := matToBilin M y w
      set a := matToBilin M y y
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a := by
        intro t
        have h1 := hpsd (w + t • y)
        have h2 : matToBilin M (w + t • y) (w + t • y) =
            matToBilin M w w + t * matToBilin M w y +
              t * matToBilin M y w + t ^ 2 * matToBilin M y y := by
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
          ring
        rw [h2, ← hzero, matToBilin_symm_of_eq hsym w y] at h1
        linarith
      have hden : 0 < |a| + 1 := by positivity
      set t := -b / (|a| + 1)
      have ht := hquad t
      have ha_le : t ^ 2 * a ≤ t ^ 2 * (|a| + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        linarith [le_abs_self a]
      have hcalc : 2 * t * b + t ^ 2 * (|a| + 1) = -(b ^ 2 / (|a| + 1)) := by
        simp only [t]
        field_simp [hden.ne']
        ring
      have hb2 : 0 < b ^ 2 / (|a| + 1) := div_pos (sq_pos_of_ne_zero hne) hden
      linarith
    have hmul : M.mulVec (fun s => w s) = 0 := by
      ext r
      have h1 := horth (e7 r)
      rw [matToBilin_apply] at h1
      simp only [e7_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] at h1
      simpa [Matrix.mulVec, dotProduct] using h1
    have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
    obtain ⟨U, hU⟩ := hu
    have hinv : (↑U⁻¹ : Matrix (Fin 7) (Fin 7) ℝ) * M = 1 := by
      rw [← hU]
      exact_mod_cast U.inv_mul
    have hw0 : (fun s => w s) = 0 := by
      have h2 := congrArg (Matrix.mulVec (↑U⁻¹ : Matrix (Fin 7) (Fin 7) ℝ)) hmul
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact h2
    apply hw
    ext s
    exact congrFun hw0 s

private lemma contDiffOn_matToBilin {s : Set (Coordinates 7)}
    {G : Coordinates 7 → Matrix (Fin 7) (Fin 7) ℝ}
    (hG : ∀ r t, ContDiffOn ℝ ∞ (fun z => G z r t) s) :
    ContDiffOn ℝ ∞ (fun z => matToBilin (G z)) s := by
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  unfold matToBilin
  refine ContDiffOn.sum fun r _ => ContDiffOn.sum fun t _ => ?_
  exact (hG r t).smul contDiffOn_const

private def pullbackMatBilin {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V]
    (L : V →L[ℝ] Coordinates 7) (M : Matrix (Fin 7) (Fin 7) ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ r : Fin 7, ∑ s : Fin 7,
    M r s • (((EuclideanSpace.proj r).comp L).smulRight ((EuclideanSpace.proj s).comp L))

private lemma pullbackMatBilin_apply {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V]
    (L : V →L[ℝ] Coordinates 7) (M : Matrix (Fin 7) (Fin 7) ℝ) (v w : V) :
    pullbackMatBilin L M v w = matToBilin M (L v) (L w) := by
  simp only [pullbackMatBilin, matToBilin_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  rfl

private lemma tendsto_matrix_det {M : ℕ → Matrix (Fin 7) (Fin 7) ℝ}
    {M₀ : Matrix (Fin 7) (Fin 7) ℝ}
    (hM : ∀ r s, Tendsto (fun m => M m r s) atTop (𝓝 (M₀ r s))) :
    Tendsto (fun m => (M m).det) atTop (𝓝 M₀.det) := by
  simp_rw [Matrix.det_apply]
  refine tendsto_finsetSum _ fun σ _ => ?_
  refine Tendsto.const_smul ?_ _
  exact tendsto_finsetProd _ fun i _ => hM (σ i) i

/-! ### Section 3: Smoothness of uniform limits of iterated derivatives -/

private lemma contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv
    {B : Set (Coordinates 7)} (hB : IsOpen B)
    {f : ℕ → Coordinates 7 → ℝ} (hf : ∀ m, ContDiffOn ℝ ∞ (f m) B)
    {L : ∀ k : ℕ, Coordinates 7 → (Coordinates 7 [×k]→L[ℝ] ℝ)}
    (hLcont : ∀ k, ContinuousOn (L k) B)
    (hconv : ∀ k, TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (f m)) (L k) atTop B) :
    ContDiffOn ℝ ∞ (fun z => L 0 z Fin.elim0) B := by
  set g : Coordinates 7 → ℝ := fun z => L 0 z Fin.elim0
  have hhas_step : ∀ k : ℕ,
      (∀ y ∈ B, iteratedFDeriv ℝ k g y = L k y) →
      ∀ z ∈ B, HasFDerivAt (iteratedFDeriv ℝ k g)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Coordinates 7) ℝ)
          (L (k + 1) z)) z := by
    intro k ih z hz
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Coordinates 7) ℝ
    have hconv_deriv : TendstoUniformlyOn
        (fun m y => e (iteratedFDeriv ℝ (k + 1) (f m) y))
        (fun y => e (L (k + 1) y)) atTop B :=
      e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hconv (k + 1))
    have hf_has : ∀ m, ∀ y ∈ B, HasFDerivAt (iteratedFDeriv ℝ k (f m))
        (e (iteratedFDeriv ℝ (k + 1) (f m) y)) y := by
      intro m y hy
      have hcd : ContDiffAt ℝ ∞ (f m) y := (hf m).contDiffAt (hB.mem_nhds hy)
      have hlt : ((k : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞) := by
        exact_mod_cast ENat.natCast_lt_top k
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (f m)) y :=
        hcd.differentiableAt_iteratedFDeriv hlt
      have heq : fderiv ℝ (iteratedFDeriv ℝ k (f m)) y =
          e (iteratedFDeriv ℝ (k + 1) (f m) y) := by
        rw [fderiv_iteratedFDeriv]
        rfl
      rw [← heq]
      exact hdiff.hasFDerivAt
    have hpt : ∀ y ∈ B, Tendsto (fun m => iteratedFDeriv ℝ k (f m) y) atTop
        (𝓝 (iteratedFDeriv ℝ k g y)) := by
      intro y hy
      rw [ih y hy]
      exact (hconv k).tendsto_at hy
    exact hasFDerivAt_of_tendstoUniformlyOn hB hconv_deriv hf_has hpt hz
  have hiter : ∀ k : ℕ, ∀ z ∈ B, iteratedFDeriv ℝ k g z = L k z := by
    intro k
    induction k with
    | zero =>
      intro z _
      ext v
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      rw [hv, iteratedFDeriv_zero_apply]
    | succ k ih =>
      intro z hz
      have hhas := hhas_step k ih z hz
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hhas.fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Coordinates 7) ℝ).symm_apply_apply
        (L (k + 1) z)
  refine contDiffOn_of_continuousOn_differentiableOn (n := (⊤ : ℕ∞)) ?_ ?_
  · intro m _
    refine (hLcont m).congr fun z hz => ?_
    rw [iteratedFDerivWithin_of_isOpen m hB hz, hiter m z hz]
  · intro m _ z hz
    have heq : iteratedFDerivWithin ℝ m g B =ᶠ[𝓝 z] iteratedFDeriv ℝ m g :=
      Filter.eventuallyEq_of_mem (hB.mem_nhds hz) fun y hy =>
        iteratedFDerivWithin_of_isOpen m hB hy
    exact ((hhas_step m (hiter m) z hz).differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt

/-! ### Section 4: Diagonal Arzela-Ascoli extraction for scalar families on compact balls -/

private lemma exists_subseq_tendstoUniformlyOn_ball
    {c₀ : Coordinates 7} {r₀ : ℝ} (K_eq : Set (Coordinates 7))
    (hK : K_eq = Metric.closedBall c₀ r₀)
    {F : ℕ → Coordinates 7 → ℝ} {M L : ℝ} {N₀ : ℕ}
    (hcont : ∀ m, ContinuousOn (F m) K_eq)
    (hbound : ∀ m ≥ N₀, ∀ z ∈ K_eq, |F m z| ≤ M)
    (hlip : ∀ m ≥ N₀, ∀ y ∈ K_eq, ∀ z ∈ K_eq, |F m y - F m z| ≤ L * ‖y - z‖)
    (v : ℕ → ℕ) (hv : StrictMono v) :
    ∃ (w : ℕ → ℕ) (g : Coordinates 7 → ℝ), StrictMono w ∧ ContinuousOn g K_eq ∧
      TendstoUniformlyOn (fun n => F (v (w n))) g atTop K_eq := by
  have hKcomp : IsCompact K_eq := hK ▸ isCompact_closedBall c₀ r₀
  have : CompactSpace K_eq := isCompact_iff_compactSpace.mp hKcomp
  set M' := max 0 M
  set L' := max 0 L
  let φ : ℕ → (K_eq →ᵇ ℝ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z : K_eq => F (v (n + N₀)) z.1,
        (hcont (v (n + N₀))).comp_continuous continuous_subtype_val fun z => z.2⟩
  let S : Set (K_eq →ᵇ ℝ) := Set.range φ
  have hin : ∀ f ∈ S, ∀ z : K_eq, f z ∈ Set.Icc (-M') M' := by
    rintro _ ⟨n, rfl⟩ z
    have hvn : N₀ ≤ v (n + N₀) := le_trans (Nat.le_add_left N₀ n) (hv.id_le (n + N₀))
    have hb := (hbound (v (n + N₀)) hvn z.1 z.2).trans (le_max_right 0 M)
    exact abs_le.mp hb
  have hequi : Equicontinuous (fun f : S => (f.1 : K_eq → ℝ)) := by
    intro z
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    set δ := ε / (2 * (L' + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨Metric.ball z δ, Metric.ball_mem_nhds z hδ, fun y₁ hy₁ y₂ hy₂ f => ?_⟩
    rcases f.2 with ⟨n, hn⟩
    have hvn : N₀ ≤ v (n + N₀) := le_trans (Nat.le_add_left N₀ n) (hv.id_le (n + N₀))
    rw [← hn]
    change dist (F (v (n + N₀)) y₁.1) (F (v (n + N₀)) y₂.1) < ε
    rw [Real.dist_eq]
    have h1 := hlip (v (n + N₀)) hvn y₁.1 y₁.2 y₂.1 y₂.2
    have h2 : L * ‖y₁.1 - y₂.1‖ ≤ L' * ‖y₁.1 - y₂.1‖ :=
      mul_le_mul_of_nonneg_right (le_max_right 0 L) (norm_nonneg _)
    have hdist : ‖y₁.1 - y₂.1‖ < 2 * δ := by
      have hd1 : dist y₁ z < δ := Metric.mem_ball.mp hy₁
      have hd2 : dist y₂ z < δ := Metric.mem_ball.mp hy₂
      have htri : dist y₁ y₂ ≤ dist y₁ z + dist z y₂ := dist_triangle y₁ z y₂
      rw [dist_comm z y₂] at htri
      have hlt : dist y₁ y₂ < 2 * δ := by linarith
      simpa [Subtype.dist_eq, dist_eq_norm] using hlt
    have h4 : L' * ‖y₁.1 - y₂.1‖ < (L' + 1) * (2 * δ) := by
      calc L' * ‖y₁.1 - y₂.1‖ ≤ L' * (2 * δ) :=
            mul_le_mul_of_nonneg_left hdist.le (le_max_left 0 L)
        _ < (L' + 1) * (2 * δ) := by nlinarith
    have h5 : (L' + 1) * (2 * δ) = ε := by
      simp only [δ]
      field_simp [show (L' + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hcl : IsCompact (closure S) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M') M') isCompact_Icc S
      (fun f z hf => hin f hf z) hequi
  have hmem : ∀ n, φ n ∈ closure S := fun n => subset_closure ⟨n, rfl⟩
  obtain ⟨g_bcf, _, ψ, hψ_mono, hψ_tend⟩ := hcl.isSeqCompact hmem
  let w : ℕ → ℕ := fun n => ψ n + N₀
  have hw_mono : StrictMono w := fun a b hab => Nat.add_lt_add_right (hψ_mono hab) N₀
  classical
  let g : Coordinates 7 → ℝ := fun z => if hz : z ∈ K_eq then g_bcf ⟨z, hz⟩ else 0
  have hg_cont : ContinuousOn g K_eq := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K_eq.domRestrict g = fun z : K_eq => g_bcf z := by
      funext z
      simp [Set.domRestrict, g, z.2]
    rw [heq]
    exact g_bcf.continuous
  have htu : TendstoUniformlyOn (fun n => F (v (w n))) g atTop K_eq := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hψ_tend
    obtain ⟨N, hN⟩ := hψ_tend ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz => ?_⟩
    have hd : dist (φ (ψ n)) g_bcf < ε := hN n hn
    have hpt : dist (φ (ψ n) ⟨z, hz⟩) (g_bcf ⟨z, hz⟩) ≤ dist (φ (ψ n)) g_bcf :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨z, hz⟩ : K_eq)
    rw [dist_comm]
    simpa [g, hz, φ, w] using lt_of_le_of_lt hpt hd
  exact ⟨w, g, hw_mono, hg_cont, htu⟩

private lemma exists_diagonal_subseq {ι : Type*} [Countable ι] [Nonempty ι]
    (P : ι → (ℕ → ℕ) → Prop)
    (hcomp : ∀ i (u f : ℕ → ℕ), Tendsto f atTop atTop → P i u → P i (u ∘ f))
    (hshift : ∀ i (u : ℕ → ℕ) (N : ℕ), P i (fun m => u (N + m)) → P i u)
    (hextract : ∀ i (u : ℕ → ℕ), StrictMono u → ∃ v : ℕ → ℕ, StrictMono v ∧ P i (u ∘ v)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ i, P i u := by
  obtain ⟨enum, henum⟩ := exists_surjective_nat ι
  let step : (Σ' u : ℕ → ℕ, StrictMono u) → ℕ → (Σ' u : ℕ → ℕ, StrictMono u) :=
    fun s n =>
      let h := hextract (enum n) s.1 s.2
      ⟨s.1 ∘ Classical.choose h, s.2.comp (Classical.choose_spec h).1⟩
  let seq : ℕ → (Σ' u : ℕ → ℕ, StrictMono u) :=
    Nat.rec ⟨id, strictMono_id⟩ (fun n s => step s n)
  have hseq_P : ∀ n, P (enum n) (seq (n + 1)).1 := by
    intro n
    change P (enum n) ((seq n).1 ∘ Classical.choose (hextract (enum n) (seq n).1 (seq n).2))
    exact (Classical.choose_spec (hextract (enum n) (seq n).1 (seq n).2)).2
  have hseq_sub : ∀ n d, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq (n + d)).1 = (seq n).1 ∘ ρ := by
    intro n d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ρ, hρ, heq⟩ := ih
      let ψ := Classical.choose (hextract (enum (n + d)) (seq (n + d)).1 (seq (n + d)).2)
      have hψ : StrictMono ψ :=
        (Classical.choose_spec (hextract (enum (n + d)) (seq (n + d)).1 (seq (n + d)).2)).1
      refine ⟨ρ ∘ ψ, hρ.comp hψ, ?_⟩
      change (seq (n + d)).1 ∘ ψ = (seq n).1 ∘ (ρ ∘ ψ)
      rw [heq]
      rfl
  let u : ℕ → ℕ := fun n => (seq n).1 n
  have hu_mono : StrictMono u := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    let ψ := Classical.choose (hextract (enum n) (seq n).1 (seq n).2)
    have hψ : StrictMono ψ :=
      (Classical.choose_spec (hextract (enum n) (seq n).1 (seq n).2)).1
    have hle : n < ψ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hψ.id_le (n + 1))
    exact (seq n).2 hle
  have hu_P : ∀ i, P i u := by
    intro i
    obtain ⟨n, rfl⟩ := henum i
    apply hshift (enum n) u (n + 1)
    have htail : ∀ m, ∃ k, u (n + 1 + m) = (seq (n + 1)).1 k ∧ n + 1 + m ≤ k := by
      intro m
      obtain ⟨ρ, hρ, heq⟩ := hseq_sub (n + 1) m
      refine ⟨ρ (n + 1 + m), ?_, hρ.id_le _⟩
      change (seq (n + 1 + m)).1 (n + 1 + m) = _
      rw [heq]
      rfl
    let f : ℕ → ℕ := fun m => Classical.choose (htail m)
    have hf_eq : (fun m => u (n + 1 + m)) = (seq (n + 1)).1 ∘ f := by
      funext m
      exact (Classical.choose_spec (htail m)).1
    have hf_tend : Tendsto f atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun m hm => le_trans (by omega) (Classical.choose_spec (htail m)).2⟩
    rw [hf_eq]
    exact hcomp (enum n) (seq (n + 1)).1 f hf_tend (hseq_P n)
  exact ⟨u, hu_mono, hu_P⟩

/-! ### Section 5: Manifold / chart / trivialization bridge -/

section ManifoldBridge

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Coordinates 7) X] [IsManifold (𝓡 7) ∞ X]

private lemma symmL_eq_mfderiv_chartAt_symm {x : X} {z : Coordinates 7}
    (hz : z ∈ (chartAt (Coordinates 7) x).target) :
    (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ
      ((chartAt (Coordinates 7) x).symm z) =
      mfderiv (𝓡 7) (𝓡 7) (chartAt (Coordinates 7) x).symm z := by
  have hp : (chartAt (Coordinates 7) x).symm z ∈ (chartAt (Coordinates 7) x).source :=
    (chartAt (Coordinates 7) x).map_target hz
  have h := TangentBundle.symmL_trivializationAt (I := 𝓡 7) (x₀ := x) hp
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hrt : extChartAt (𝓡 7) x ((chartAt (Coordinates 7) x).symm z) = z := by
    simpa [extChartAt] using (chartAt (Coordinates 7) x).right_inv hz
  rw [hrt] at h
  simpa [extChartAt] using h

private lemma hom_triv_baseSet_inner (x : X) :
    (trivializationAt (Coordinates 7 →L[ℝ] ℝ)
      (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] Bundle.Trivial X ℝ b) x).baseSet =
      (chartAt (Coordinates 7) x).source := by
  rw [hom_trivializationAt_baseSet]
  simp

private lemma hom_triv_baseSet_bilin (x : X) :
    (trivializationAt (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)
      (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] TangentSpace (𝓡 7) b →L[ℝ] ℝ) x).baseSet =
      (chartAt (Coordinates 7) x).source := by
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : ∀ b : X, ContinuousAdd (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  let _ : ∀ b : X, ContinuousSMul ℝ (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  change (trivializationAt (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)
      (fun b : X => TangentSpace (𝓡 7) b →L[ℝ]
        (TangentSpace (𝓡 7) b →L[ℝ] Bundle.Trivial X ℝ b)) x).baseSet = _
  rw [hom_trivializationAt_baseSet, hom_triv_baseSet_inner]
  simp

omit [ChartedSpace (Coordinates 7) X] [IsManifold (𝓡 7) ∞ X] in
private lemma trivial_clmAt_apply (x p : X) (r : ℝ) :
    (trivializationAt ℝ (Bundle.Trivial X ℝ) x).continuousLinearMapAt ℝ p r = r := by
  change (trivializationAt ℝ (Bundle.Trivial X ℝ) x).linearMapAt ℝ p r = r
  rw [Trivialization.coe_linearMapAt_of_mem _ (by simp)]
  rfl

private lemma hom_triv_apply_bilin {x p : X} (hp : p ∈ (chartAt (Coordinates 7) x).source)
    (B : TangentSpace (𝓡 7) p →L[ℝ] TangentSpace (𝓡 7) p →L[ℝ] ℝ)
    (v w : Coordinates 7) :
    (trivializationAt (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)
      (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] TangentSpace (𝓡 7) b →L[ℝ] ℝ) x ⟨p, B⟩).2 v w =
      B ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ p v)
        ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ p w) := by
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : ∀ b : X, ContinuousAdd (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  let _ : ∀ b : X, ContinuousSMul ℝ (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  have hp_in : p ∈ (trivializationAt (Coordinates 7 →L[ℝ] ℝ)
      (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] Bundle.Trivial X ℝ b) x).baseSet := by
    rw [hom_triv_baseSet_inner]
    exact hp
  change (trivializationAt (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)
      (fun b : X => TangentSpace (𝓡 7) b →L[ℝ]
        (TangentSpace (𝓡 7) b →L[ℝ] Bundle.Trivial X ℝ b)) x ⟨p, B⟩).2 v w = _
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  change (trivializationAt (Coordinates 7 →L[ℝ] ℝ)
      (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] Bundle.Trivial X ℝ b) x).linearMapAt ℝ p
        (B ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ p v)) w = _
  rw [Trivialization.coe_linearMapAt_of_mem _ hp_in]
  dsimp only
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply]
  exact trivial_clmAt_apply x p _

private lemma metricMatrix_eq_triv (g : SmoothMetric 7 X) {x : X} {z : Coordinates 7}
    (hz : z ∈ (chartAt (Coordinates 7) x).target) (r s : Fin 7) :
    metricMatrix g x z r s =
      (trivializationAt (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)
        (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] TangentSpace (𝓡 7) b →L[ℝ] ℝ) x
        ⟨(chartAt (Coordinates 7) x).symm z, g.inner ((chartAt (Coordinates 7) x).symm z)⟩).2
        (e7 r) (e7 s) := by
  have hp : (chartAt (Coordinates 7) x).symm z ∈ (chartAt (Coordinates 7) x).source :=
    (chartAt (Coordinates 7) x).map_target hz
  rw [hom_triv_apply_bilin hp, symmL_eq_mfderiv_chartAt_symm hz]
  rfl

private lemma inner_congr (g : SmoothMetric 7 X) {p q : X} (h : p = q)
    (u v : Coordinates 7) :
    g.inner p u v = g.inner q u v := by
  subst h
  rfl

private lemma inner_eq_matToBilin_metricMatrix (g : SmoothMetric 7 X) {x p : X}
    (hp : p ∈ (chartAt (Coordinates 7) x).source) (v w : TangentSpace (𝓡 7) p) :
    g.inner p v w =
      matToBilin (metricMatrix g x (chartAt (Coordinates 7) x p))
        ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).continuousLinearMapAt ℝ p v)
        ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).continuousLinearMapAt ℝ p w) := by
  set T := (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).continuousLinearMapAt ℝ p
  set D := (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ p
  have hp1 : p ∈ (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).baseSet := by
    simpa using hp
  have hDT : ∀ u : TangentSpace (𝓡 7) p, D (T u) = u := fun u =>
    (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL_continuousLinearMapAt hp1 u
  have hz : chartAt (Coordinates 7) x p ∈ (chartAt (Coordinates 7) x).target :=
    (chartAt (Coordinates 7) x).map_source hp
  have hD_eq : D = mfderiv (𝓡 7) (𝓡 7) (chartAt (Coordinates 7) x).symm (chartAt (Coordinates 7) x p) := by
    have h := symmL_eq_mfderiv_chartAt_symm hz
    rwa [(chartAt (Coordinates 7) x).left_inv hp] at h
  rw [matToBilin_apply]
  conv_lhs => rw [← hDT v, ← hDT w, e7_expand (T v), e7_expand (T w)]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  have hmat : metricMatrix g x (chartAt (Coordinates 7) x p) r s = g.inner p (D (e7 r)) (D (e7 s)) := by
    unfold metricMatrix
    simp only [← hD_eq, e7]
    exact inner_congr g ((chartAt (Coordinates 7) x).left_inv hp) _ _
  rw [hmat]
  ring

private lemma matToBilin_metricMatrix_eq_inner (g : SmoothMetric 7 X) {x : X} {z : Coordinates 7}
    (hz : z ∈ (chartAt (Coordinates 7) x).target) (v w : Coordinates 7) :
    matToBilin (metricMatrix g x z) v w =
      g.inner ((chartAt (Coordinates 7) x).symm z)
        ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ
          ((chartAt (Coordinates 7) x).symm z) v)
        ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ
          ((chartAt (Coordinates 7) x).symm z) w) := by
  have hp : (chartAt (Coordinates 7) x).symm z ∈ (chartAt (Coordinates 7) x).source :=
    (chartAt (Coordinates 7) x).map_target hz
  have hp1 : (chartAt (Coordinates 7) x).symm z ∈
      (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).baseSet := by
    simpa using hp
  have h := inner_eq_matToBilin_metricMatrix g hp
    ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ
      ((chartAt (Coordinates 7) x).symm z) v)
    ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ
      ((chartAt (Coordinates 7) x).symm z) w)
  rw [(chartAt (Coordinates 7) x).right_inv hz,
    (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).continuousLinearMapAt_symmL hp1,
    (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).continuousLinearMapAt_symmL hp1] at h
  exact h.symm

private lemma contDiffOn_metricMatrix (g : SmoothMetric 7 X) (x : X) (r s : Fin 7) :
    ContDiffOn ℝ ∞ (fun z => metricMatrix g x z r s) (chartAt (Coordinates 7) x).target := by
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : ∀ b : X, ContinuousAdd (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  let _ : ∀ b : X, ContinuousSMul ℝ (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  intro z hz
  have hp : (chartAt (Coordinates 7) x).symm z ∈ (chartAt (Coordinates 7) x).source :=
    (chartAt (Coordinates 7) x).map_target hz
  let e := trivializationAt (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)
    (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] TangentSpace (𝓡 7) b →L[ℝ] ℝ) x
  have hmem : (chartAt (Coordinates 7) x).symm z ∈ e.baseSet := by
    rw [hom_triv_baseSet_bilin]
    exact hp
  have hsec : ContMDiffAt (𝓡 7) 𝓘(ℝ, Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) ∞
      (fun p => (e ⟨p, g.inner p⟩).2) ((chartAt (Coordinates 7) x).symm z) :=
    (e.contMDiffAt_section_iff hmem).mp (g.contMDiff ((chartAt (Coordinates 7) x).symm z))
  have hsymm : ContMDiffAt (𝓡 7) (𝓡 7) ∞ (chartAt (Coordinates 7) x).symm z :=
    (contMDiffOn_chart_symm (I := 𝓡 7) (x := x)).contMDiffAt
      ((chartAt (Coordinates 7) x).open_target.mem_nhds hz)
  have hcomp : ContMDiffAt (𝓡 7) 𝓘(ℝ, Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) ∞
      (fun y => (e ⟨(chartAt (Coordinates 7) x).symm y, g.inner ((chartAt (Coordinates 7) x).symm y)⟩).2) z :=
    hsec.comp z hsymm
  have hcd : ContDiffAt ℝ ∞
      (fun y => (e ⟨(chartAt (Coordinates 7) x).symm y, g.inner ((chartAt (Coordinates 7) x).symm y)⟩).2) z :=
    contMDiffAt_iff_contDiffAt.mp hcomp
  let ev : (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (e7 s)).comp
      (ContinuousLinearMap.apply ℝ (Coordinates 7 →L[ℝ] ℝ) (e7 r))
  have heval : ContDiffAt ℝ ∞
      (fun y => (e ⟨(chartAt (Coordinates 7) x).symm y, g.inner ((chartAt (Coordinates 7) x).symm y)⟩).2
        (e7 r) (e7 s)) z :=
    ev.contDiff.contDiffAt.comp z hcd
  have heq : (fun y => metricMatrix g x y r s) =ᶠ[𝓝 z]
      (fun y => (e ⟨(chartAt (Coordinates 7) x).symm y, g.inner ((chartAt (Coordinates 7) x).symm y)⟩).2
        (e7 r) (e7 s)) :=
    Filter.eventuallyEq_of_mem ((chartAt (Coordinates 7) x).open_target.mem_nhds hz) fun y hy =>
      metricMatrix_eq_triv g hy r s
  exact (heval.congr_of_eventuallyEq heq).contDiffWithinAt

private lemma contMDiffAt_bilin_section
    (gInner : ∀ p : X, TangentSpace (𝓡 7) p →L[ℝ] TangentSpace (𝓡 7) p →L[ℝ] ℝ)
    {p₀ x : X} (hp₀ : p₀ ∈ (chartAt (Coordinates 7) x).source)
    {F : X → Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ}
    (hF : ContMDiffAt (𝓡 7) 𝓘(ℝ, Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) ∞ F p₀)
    (heq : ∀ᶠ p in 𝓝 p₀, ∀ v w : Coordinates 7,
      gInner p ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ p v)
               ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x).symmL ℝ p w) = F p v w) :
    ContMDiffAt (𝓡 7) ((𝓡 7).prod 𝓘(ℝ, Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) p (gInner p)) p₀ := by
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) := inferInstance
  let _ : ∀ b : X, ContinuousAdd (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  let _ : ∀ b : X, ContinuousSMul ℝ (TangentSpace (𝓡 7) b →L[ℝ] ℝ) := fun _ => inferInstance
  let e := trivializationAt (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)
    (fun b : X => TangentSpace (𝓡 7) b →L[ℝ] TangentSpace (𝓡 7) b →L[ℝ] ℝ) x
  have hmem : p₀ ∈ e.baseSet := by
    rw [hom_triv_baseSet_bilin]
    exact hp₀
  rw [e.contMDiffAt_section_iff hmem]
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [heq, (chartAt (Coordinates 7) x).open_source.mem_nhds hp₀] with p hp hpsrc
  ext v w
  rw [hom_triv_apply_bilin hpsrc]
  exact hp v w

end ManifoldBridge

/-! ### Section 6: Main Proof of H3 -/

private lemma h3_proof : OMA.R_mo_471120_R2.H3 := by
  intro X _ _ _ hEx
  classical
  -- Step 1: Compactness and nonemptiness of X from homeomorphism to UnitSphere 7
  obtain ⟨eSphere⟩ := hEx.1
  have hSphereComp : CompactSpace (UnitSphere 7) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Coordinates 8) 1)
  have hXcomp : CompactSpace X := by
    refine ⟨?_⟩
    rw [← eSphere.symm.range_eq_univ]
    exact isCompact_range eSphere.symm.continuous
  have hXne : Nonempty X := by
    refine ⟨eSphere.symm ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩⟩
    simp [UnitSphere]
  -- Choose a closed ball K x inside (chartAt _ x).target around chartAt _ x x
  have hrad : ∀ x : X, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt (Coordinates 7) x x) r ⊆ (chartAt (Coordinates 7) x).target := by
    intro x
    have hmem : chartAt (Coordinates 7) x x ∈ (chartAt (Coordinates 7) x).target :=
      (chartAt (Coordinates 7) x).map_source (mem_chart_source (Coordinates 7) x)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (chartAt (Coordinates 7) x).open_target _ hmem
    refine ⟨δ / 2, half_pos hδ, fun z hz => hball ?_⟩
    exact lt_of_le_of_lt hz (half_lt_self hδ)
  let rad : X → ℝ := fun x => Classical.choose (hrad x)
  have hrad_pos : ∀ x, 0 < rad x := fun x => (Classical.choose_spec (hrad x)).1
  have hrad_sub : ∀ x, Metric.closedBall (chartAt (Coordinates 7) x x) (rad x) ⊆
      (chartAt (Coordinates 7) x).target := fun x => (Classical.choose_spec (hrad x)).2
  let K : X → Set (Coordinates 7) := fun x =>
    Metric.closedBall (chartAt (Coordinates 7) x x) (rad x)
  let U : X → Set X := fun x =>
    (chartAt (Coordinates 7) x).source ∩
      (chartAt (Coordinates 7) x) ⁻¹' Metric.ball (chartAt (Coordinates 7) x x) (rad x)
  have hU_open : ∀ x, IsOpen (U x) := fun x =>
    (chartAt (Coordinates 7) x).continuousOn_toFun.isOpen_inter_preimage
      (chartAt (Coordinates 7) x).open_source Metric.isOpen_ball
  have hU_mem : ∀ x, x ∈ U x := fun x =>
    ⟨mem_chart_source (Coordinates 7) x, Metric.mem_ball_self (hrad_pos x)⟩
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, U x := fun p _ => Set.mem_iUnion.mpr ⟨p, hU_mem p⟩
  obtain ⟨A, hA_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  have hA_cover : ∀ p : X, ∃ x ∈ A, p ∈ U x := fun p => by
    have hp : p ∈ ⋃ x ∈ A, U x := hA_cov (Set.mem_univ p)
    simpa [Set.mem_iUnion] using hp
  have hA_ne : Nonempty {x : X // x ∈ A} := by
    obtain ⟨p₀⟩ := hXne
    obtain ⟨x₀, hx₀, _⟩ := hA_cover p₀
    exact ⟨⟨x₀, hx₀⟩⟩
  refine ⟨A, K, fun x _ => ⟨isCompact_closedBall _ _, hrad_sub x⟩, ?_⟩
  -- Step 2: Given bounds C and sequence of smooth metrics g
  intro C g hbound
  -- Index type for diagonal Arzela-Ascoli: (x ∈ A, r, s, k, ι : Fin k → Fin 7)
  let Idx := {x : X // x ∈ A} × Fin 7 × Fin 7 × (Σ k : ℕ, Fin k → Fin 7)
  have : Countable Idx := inferInstance
  have : Nonempty Idx := ⟨⟨Classical.arbitrary _, 0, 0, ⟨0, Fin.elim0⟩⟩⟩
  let F_coord : Idx → ℕ → Coordinates 7 → ℝ := fun ⟨⟨x, _⟩, r, s, ⟨k, ι⟩⟩ m z =>
    iteratedFDeriv ℝ k (fun y => metricMatrix (g m) x y r s) z (fun j => e7 (ι j))
  let P : Idx → (ℕ → ℕ) → Prop := fun idx u =>
    ∃ hlim : Coordinates 7 → ℝ, ContinuousOn hlim (K idx.1.1) ∧
      TendstoUniformlyOn (fun m => F_coord idx (u m)) hlim atTop (K idx.1.1)
  have hP_comp : ∀ idx (u f : ℕ → ℕ), Tendsto f atTop atTop → P idx u → P idx (u ∘ f) := by
    rintro idx u f hf ⟨hlim, hcont, htu⟩
    refine ⟨hlim, hcont, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    exact hf.eventually ((Metric.tendstoUniformlyOn_iff.mp htu) ε hε)
  have hP_shift : ∀ idx (u : ℕ → ℕ) (N : ℕ), P idx (fun m => u (N + m)) → P idx u := by
    rintro idx u N ⟨hlim, hcont, htu⟩
    refine ⟨hlim, hcont, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp htu) ε hε)
    refine Filter.eventually_atTop.mpr ⟨N + N', fun m hm z hz => ?_⟩
    have h1 := hN' (m - N) (by omega) z hz
    dsimp only at h1
    have h2 : N + (m - N) = m := by omega
    rwa [h2] at h1
  have hP_extract : ∀ idx (v : ℕ → ℕ), StrictMono v → ∃ w : ℕ → ℕ, StrictMono w ∧ P idx (v ∘ w) := by
    rintro ⟨⟨x, hxA⟩, r, s, ⟨k, ι⟩⟩ v hv
    have hf_smooth : ∀ m, ContDiffOn ℝ ∞ (fun y => metricMatrix (g m) x y r s)
        (chartAt (Coordinates 7) x).target :=
      fun m => contDiffOn_metricMatrix (g m) x r s
    have hF_cont : ∀ m, ContinuousOn (F_coord ⟨⟨x, hxA⟩, r, s, ⟨k, ι⟩⟩ m) (K x) := by
      intro m z hz
      have hcd : ContDiffAt ℝ ∞ (fun y => metricMatrix (g m) x y r s) z :=
        (hf_smooth m).contDiffAt ((chartAt (Coordinates 7) x).open_target.mem_nhds (hrad_sub x hz))
      have hlt : ((k : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞) := by
        exact_mod_cast ENat.natCast_lt_top k
      have hcm : ContinuousAt (iteratedFDeriv ℝ k (fun y => metricMatrix (g m) x y r s)) z :=
        (hcd.differentiableAt_iteratedFDeriv hlt).continuousAt
      let ev : (Coordinates 7 [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Coordinates 7) ℝ (fun j => e7 (ι j))
      exact (ev.continuous.continuousAt.comp hcm).continuousWithinAt
    have hF_bound : ∀ m ≥ k + 1, ∀ z ∈ K x,
        |F_coord ⟨⟨x, hxA⟩, r, s, ⟨k, ι⟩⟩ m z| ≤ C k := by
      intro m hm z hz
      have h1 := abs_eval_e7_le (iteratedFDeriv ℝ k (fun y => metricMatrix (g m) x y r s) z) ι
      have h2 := (hbound m x hxA z hz).2 k (by omega) r s
      exact h1.trans h2
    have hF_lip : ∀ m ≥ k + 1, ∀ y ∈ K x, ∀ z ∈ K x,
        |F_coord ⟨⟨x, hxA⟩, r, s, ⟨k, ι⟩⟩ m y - F_coord ⟨⟨x, hxA⟩, r, s, ⟨k, ι⟩⟩ m z| ≤
          C (k + 1) * ‖y - z‖ := by
      intro m hm y hy z hz
      have hconvK : Convex ℝ (K x) := convex_closedBall _ _
      have hderiv : ∀ w ∈ K x, HasFDerivWithinAt
          (iteratedFDeriv ℝ k (fun y' => metricMatrix (g m) x y' r s))
          (fderiv ℝ (iteratedFDeriv ℝ k (fun y' => metricMatrix (g m) x y' r s)) w) (K x) w := by
        intro w hw
        have hcd : ContDiffAt ℝ ∞ (fun y' => metricMatrix (g m) x y' r s) w :=
          (hf_smooth m).contDiffAt ((chartAt (Coordinates 7) x).open_target.mem_nhds (hrad_sub x hw))
        have hlt : ((k : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞) := by
          exact_mod_cast ENat.natCast_lt_top k
        exact (hcd.differentiableAt_iteratedFDeriv hlt).hasFDerivAt.hasFDerivWithinAt
      have hderiv_bound : ∀ w ∈ K x,
          ‖fderiv ℝ (iteratedFDeriv ℝ k (fun y' => metricMatrix (g m) x y' r s)) w‖ ≤ C (k + 1) := by
        intro w hw
        rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
        exact (hbound m x hxA w hw).2 (k + 1) hm r s
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hderiv_bound hconvK hz hy
      have heval : |F_coord ⟨⟨x, hxA⟩, r, s, ⟨k, ι⟩⟩ m y - F_coord ⟨⟨x, hxA⟩, r, s, ⟨k, ι⟩⟩ m z| ≤
          ‖iteratedFDeriv ℝ k (fun y' => metricMatrix (g m) x y' r s) y -
            iteratedFDeriv ℝ k (fun y' => metricMatrix (g m) x y' r s) z‖ := by
        simpa [F_coord, sub_apply] using
          abs_eval_e7_le (iteratedFDeriv ℝ k (fun y' => metricMatrix (g m) x y' r s) y -
            iteratedFDeriv ℝ k (fun y' => metricMatrix (g m) x y' r s) z) ι
      exact heval.trans hmv
    obtain ⟨w, hlim, hw_mono, hlim_cont, hlim_tu⟩ :=
      exists_subseq_tendstoUniformlyOn_ball (K x) rfl hF_cont hF_bound hF_lip v hv
    exact ⟨w, hw_mono, hlim, hlim_cont, hlim_tu⟩
  obtain ⟨u, hu_mono, hu_P⟩ := exists_diagonal_subseq P hP_comp hP_shift hP_extract
  -- Step 3: Reassemble smooth limit matrices GMat x on K x (and C^∞ on ball)
  let cLim : ∀ idx : Idx, Coordinates 7 → ℝ := fun idx => Classical.choose (hu_P idx)
  have hcLim_cont : ∀ idx, ContinuousOn (cLim idx) (K idx.1.1) :=
    fun idx => (Classical.choose_spec (hu_P idx)).1
  have hcLim_tu : ∀ idx, TendstoUniformlyOn (fun m => F_coord idx (u m)) (cLim idx) atTop (K idx.1.1) :=
    fun idx => (Classical.choose_spec (hu_P idx)).2
  let LLim : ∀ (x : {x : X // x ∈ A}) (r s : Fin 7) (k : ℕ),
      Coordinates 7 → (Coordinates 7 [×k]→L[ℝ] ℝ) :=
    fun x r s k z => fromCoords k (fun ι => cLim ⟨x, r, s, ⟨k, ι⟩⟩ z)
  have hLLim_cont : ∀ x r s k, ContinuousOn (LLim x r s k) (K x.1) :=
    fun x r s k => continuousOn_fromCoords fun ι => hcLim_cont ⟨x, r, s, ⟨k, ι⟩⟩
  have hLLim_tu : ∀ x r s k,
      TendstoUniformlyOn (fun m => iteratedFDeriv ℝ k (fun y => metricMatrix (g (u m)) x.1 y r s))
        (LLim x r s k) atTop (K x.1) := by
    intro x r s k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hcard : (0 : ℝ) < (Fintype.card (Fin k → Fin 7) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin k → Fin 7)
    set δ := ε / (Fintype.card (Fin k → Fin 7) : ℝ)
    have hδ : 0 < δ := div_pos hε hcard
    have hall : ∀ᶠ m in atTop, ∀ ι : Fin k → Fin 7, ∀ z ∈ K x.1,
        dist (cLim ⟨x, r, s, ⟨k, ι⟩⟩ z) (F_coord ⟨x, r, s, ⟨k, ι⟩⟩ (u m) z) < δ :=
      Filter.eventually_all.mpr fun ι =>
        (Metric.tendstoUniformlyOn_iff.mp (hcLim_tu ⟨x, r, s, ⟨k, ι⟩⟩)) δ hδ
    filter_upwards [hall] with m hm z hz
    rw [dist_eq_norm]
    have hsub : LLim x r s k z - iteratedFDeriv ℝ k (fun y => metricMatrix (g (u m)) x.1 y r s) z =
        fromCoords k (fun ι => cLim ⟨x, r, s, ⟨k, ι⟩⟩ z - F_coord ⟨x, r, s, ⟨k, ι⟩⟩ (u m) z) := by
      rw [multilinear_eq_fromCoords (iteratedFDeriv ℝ k (fun y => metricMatrix (g (u m)) x.1 y r s) z),
        ← fromCoords_sub]
    rw [hsub]
    calc ‖fromCoords k (fun ι => cLim ⟨x, r, s, ⟨k, ι⟩⟩ z - F_coord ⟨x, r, s, ⟨k, ι⟩⟩ (u m) z)‖
        ≤ ∑ ι : Fin k → Fin 7, |cLim ⟨x, r, s, ⟨k, ι⟩⟩ z - F_coord ⟨x, r, s, ⟨k, ι⟩⟩ (u m) z| :=
          norm_fromCoords_le k _
      _ < ∑ _ι : Fin k → Fin 7, δ := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ι _ => ?_
          simpa [Real.dist_eq] using hm ι z hz
      _ = (Fintype.card (Fin k → Fin 7) : ℝ) * δ := by simp
      _ = ε := mul_div_cancel₀ ε hcard.ne'
  let GMat : ∀ (x : {x : X // x ∈ A}), Coordinates 7 → Matrix (Fin 7) (Fin 7) ℝ :=
    fun x z r s => LLim x r s 0 z Fin.elim0
  have hGMat_tu : ∀ x r s,
      TendstoUniformlyOn (fun m z => metricMatrix (g (u m)) x.1 z r s)
        (fun z => GMat x z r s) atTop (K x.1) := by
    intro x r s
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hLLim_tu x r s 0)) ε hε] with m hm z hz
    have h1 := hm z hz
    rw [dist_eq_norm] at h1
    have h2 : |GMat x z r s - metricMatrix (g (u m)) x.1 z r s| ≤
        ‖LLim x r s 0 z - iteratedFDeriv ℝ 0 (fun y => metricMatrix (g (u m)) x.1 y r s) z‖ := by
      have hev := (LLim x r s 0 z -
        iteratedFDeriv ℝ 0 (fun y => metricMatrix (g (u m)) x.1 y r s) z).le_opNorm Fin.elim0
      simpa [GMat, iteratedFDeriv_zero_apply, Real.norm_eq_abs] using hev
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h2 h1
  have hGMat_cont : ∀ x r s, ContinuousOn (fun z => GMat x z r s) (K x.1) := by
    intro x r s
    let ev : (Coordinates 7 [×0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Coordinates 7) ℝ Fin.elim0
    exact ev.continuous.comp_continuousOn (hLLim_cont x r s 0)
  have hGMat_smooth : ∀ x r s,
      ContDiffOn ℝ ∞ (fun z => GMat x z r s) (Metric.ball (chartAt (Coordinates 7) x.1 x.1) (rad x.1)) := by
    intro x r s
    have hsub : Metric.ball (chartAt (Coordinates 7) x.1 x.1) (rad x.1) ⊆ K x.1 :=
      Metric.ball_subset_closedBall
    exact contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv Metric.isOpen_ball
      (fun m => (contDiffOn_metricMatrix (g (u m)) x.1 r s).mono (hsub.trans (hrad_sub x.1)))
      (fun k => (hLLim_cont x r s k).mono hsub)
      (fun k => (hLLim_tu x r s k).mono hsub)
  -- Step 4: Properties of GMat x z on K x.1 (symmetric, psd, positive definite)
  have hGMat_symm : ∀ x, ∀ z ∈ K x.1, ∀ r s, GMat x z r s = GMat x z s r := by
    intro x z hz r s
    have h1 := (hGMat_tu x r s).tendsto_at hz
    have h2 := (hGMat_tu x s r).tendsto_at hz
    have heq : (fun m => metricMatrix (g (u m)) x.1 z r s) =
        (fun m => metricMatrix (g (u m)) x.1 z s r) := by
      funext m
      exact (g (u m)).symm _ _ _
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hGMat_psd : ∀ x, ∀ z ∈ K x.1, ∀ w : Coordinates 7, 0 ≤ matToBilin (GMat x z) w w := by
    intro x z hz w
    have hconv : Tendsto (fun m => matToBilin (metricMatrix (g (u m)) x.1 z) w w) atTop
        (𝓝 (matToBilin (GMat x z) w w)) := by
      simp_rw [matToBilin_apply]
      refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ?_
      exact ((hGMat_tu x r s).tendsto_at hz).mul_const _
    refine ge_of_tendsto hconv (Filter.Eventually.of_forall fun m => ?_)
    rw [matToBilin_metricMatrix_eq_inner (g (u m)) (hrad_sub x.1 hz)]
    set vec := (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).symmL ℝ
      ((chartAt (Coordinates 7) x.1).symm z) w
    by_cases hv0 : vec = 0
    · simp [hv0]
    · exact ((g (u m)).pos _ vec hv0).le
  have hGMat_det_ne : ∀ x, ∀ z ∈ K x.1, (GMat x z).det ≠ 0 := by
    intro x z hz
    have hdet_tend : Tendsto (fun m => C 0 * (metricMatrix (g (u m)) x.1 z).det) atTop
        (𝓝 (C 0 * (GMat x z).det)) :=
      (tendsto_matrix_det fun r s => (hGMat_tu x r s).tendsto_at hz).const_mul (C 0)
    have hge : 1 ≤ C 0 * (GMat x z).det :=
      ge_of_tendsto hdet_tend (Filter.Eventually.of_forall fun m => (hbound (u m) x.1 x.2 z hz).1)
    intro h0
    rw [h0, mul_zero] at hge
    linarith
  have hGMat_pos : ∀ x, ∀ z ∈ K x.1, ∀ w : Coordinates 7, w ≠ 0 → 0 < matToBilin (GMat x z) w w :=
    fun x z hz => matToBilin_pos_of_symm_psd_det (hGMat_symm x z hz) (hGMat_psd x z hz)
      (hGMat_det_ne x z hz)
  -- Step 5: Assemble global SmoothMetric g'
  let pickX : X → {x : X // x ∈ A} := fun p =>
    ⟨Classical.choose (hA_cover p), (Classical.choose_spec (hA_cover p)).1⟩
  have hpickX_mem : ∀ p, p ∈ U (pickX p).1 := fun p => (Classical.choose_spec (hA_cover p)).2
  let gInner : ∀ p : X, TangentSpace (𝓡 7) p →L[ℝ] TangentSpace (𝓡 7) p →L[ℝ] ℝ := fun p =>
    pullbackMatBilin
      ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) (pickX p).1).continuousLinearMapAt ℝ p)
      (GMat (pickX p) (chartAt (Coordinates 7) (pickX p).1 p))
  have hgInner_tendsto : ∀ (x : {x : X // x ∈ A}) (p : X), p ∈ U x.1 →
      ∀ v w : TangentSpace (𝓡 7) p,
        Tendsto (fun m => (g (u m)).inner p v w) atTop
          (𝓝 (matToBilin (GMat x (chartAt (Coordinates 7) x.1 p))
            ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p v)
            ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p w))) := by
    intro x p hp v w
    have hpsrc : p ∈ (chartAt (Coordinates 7) x.1).source := hp.1
    have hzK : chartAt (Coordinates 7) x.1 p ∈ K x.1 := Metric.ball_subset_closedBall hp.2
    have heq : (fun m => (g (u m)).inner p v w) = fun m =>
        matToBilin (metricMatrix (g (u m)) x.1 (chartAt (Coordinates 7) x.1 p))
          ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p v)
          ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p w) := by
      funext m
      exact inner_eq_matToBilin_metricMatrix (g (u m)) hpsrc v w
    rw [heq]
    simp_rw [matToBilin_apply]
    refine tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => ?_
    exact ((hGMat_tu x r s).tendsto_at hzK).mul_const _
  have hgInner_chart : ∀ (x : {x : X // x ∈ A}) (p : X), p ∈ U x.1 →
      ∀ v w : TangentSpace (𝓡 7) p,
        gInner p v w = matToBilin (GMat x (chartAt (Coordinates 7) x.1 p))
          ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p v)
          ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p w) := by
    intro x p hp v w
    rw [show gInner p v w = matToBilin (GMat (pickX p) (chartAt (Coordinates 7) (pickX p).1 p))
        ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) (pickX p).1).continuousLinearMapAt ℝ p v)
        ((trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) (pickX p).1).continuousLinearMapAt ℝ p w)
      from pullbackMatBilin_apply _ _ v w]
    exact tendsto_nhds_unique (hgInner_tendsto (pickX p) p (hpickX_mem p) v w)
      (hgInner_tendsto x p hp v w)
  have hgInner_symm : ∀ p v w, gInner p v w = gInner p w v := by
    intro p v w
    rw [hgInner_chart (pickX p) p (hpickX_mem p) v w,
      hgInner_chart (pickX p) p (hpickX_mem p) w v]
    have h1 := hgInner_tendsto (pickX p) p (hpickX_mem p) v w
    have h2 := hgInner_tendsto (pickX p) p (hpickX_mem p) w v
    have heq : (fun m => (g (u m)).inner p v w) = (fun m => (g (u m)).inner p w v) := by
      funext m
      exact (g (u m)).symm p v w
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hgInner_pos : ∀ p (v : TangentSpace (𝓡 7) p), v ≠ 0 → 0 < gInner p v v := by
    intro p v hv
    set x := pickX p
    have hpsrc : p ∈ (chartAt (Coordinates 7) x.1).source := (hpickX_mem p).1
    have hp1 : p ∈ (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).baseSet := by
      simpa using hpsrc
    have hzK : chartAt (Coordinates 7) x.1 p ∈ K x.1 := Metric.ball_subset_closedBall (hpickX_mem p).2
    set w := (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p v
    have hw0 : w ≠ 0 := by
      intro h0
      apply hv
      have hDT : (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).symmL ℝ p w = v :=
        (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).symmL_continuousLinearMapAt hp1 v
      rw [← hDT, h0, map_zero]
    rw [hgInner_chart x p (hpickX_mem p) v v]
    exact hGMat_pos x (chartAt (Coordinates 7) x.1 p) hzK w hw0
  have hgInner_vonN : ∀ p : X, Bornology.IsVonNBounded ℝ {v : TangentSpace (𝓡 7) p | gInner p v v < 1} := by
    intro p
    change Bornology.IsVonNBounded ℝ {v : Coordinates 7 | gInner p v v < 1}
    let q : Coordinates 7 → ℝ := fun v => gInner p v v
    have hq_cont : Continuous q := (gInner p).continuous.clm_apply continuous_id
    have hScomp : IsCompact (Metric.sphere (0 : Coordinates 7) 1) := isCompact_sphere 0 1
    have hSne : (Metric.sphere (0 : Coordinates 7) 1).Nonempty :=
      ⟨e7 0, by simp [norm_e7]⟩
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := hScomp.exists_isMinOn hSne hq_cont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀S
      simp [h0] at h1
    set c := q v₀
    have hc : 0 < c := hgInner_pos p v₀ hv₀_ne
    have hq_lb : ∀ v : Coordinates 7, c * ‖v‖ ^ 2 ≤ q v := by
      intro v
      by_cases hv : v = 0
      · subst hv
        have h0 : q 0 = 0 := by
          change gInner p (0 : TangentSpace (𝓡 7) p) (0 : TangentSpace (𝓡 7) p) = 0
          simp
        rw [h0]
        simp
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        set w := (‖v‖⁻¹ : ℝ) • v
        have hwS : w ∈ Metric.sphere (0 : Coordinates 7) 1 := by
          simp [w, norm_smul, inv_mul_cancel₀ hnv.ne']
        have hmin : c ≤ q w := hv₀_min hwS
        have hqw : q w = (‖v‖⁻¹) ^ 2 * q v := by
          let v' : TangentSpace (𝓡 7) p := v
          change gInner p ((‖v‖⁻¹ : ℝ) • v') ((‖v‖⁻¹ : ℝ) • v') = (‖v‖⁻¹) ^ 2 * gInner p v' v'
          rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        rw [hqw] at hmin
        have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
        have hcancel : (‖v‖⁻¹) ^ 2 * q v * ‖v‖ ^ 2 = q v := by
          field_simp [hnv.ne']
        linarith
    set R := (Real.sqrt c)⁻¹ + 1
    refine (NormedSpace.isVonNBounded_ball ℝ (Coordinates 7) R).subset ?_
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Metric.mem_ball, dist_zero_right]
    have h1 : c * ‖v‖ ^ 2 < 1 := lt_of_le_of_lt (hq_lb v) hv
    have h2 : ‖v‖ ^ 2 < c⁻¹ := by
      have hm := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hc)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_one] at hm
    have h3 : (Real.sqrt c)⁻¹ ^ 2 = c⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hc.le]
    have h4 : ‖v‖ < (Real.sqrt c)⁻¹ := by
      have hsq : ‖v‖ ^ 2 < ((Real.sqrt c)⁻¹) ^ 2 := by linarith
      nlinarith [norm_nonneg v, inv_nonneg.mpr (Real.sqrt_nonneg c)]
    linarith
  have hgInner_smooth : ContMDiff (𝓡 7)
      ((𝓡 7).prod 𝓘(ℝ, Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) p (gInner p)) := by
    intro p₀
    set x := pickX p₀
    have hp₀U : p₀ ∈ U x.1 := hpickX_mem p₀
    have hchart : ContMDiffAt (𝓡 7) (𝓡 7) ∞ (chartAt (Coordinates 7) x.1) p₀ :=
      (contMDiffOn_chart (I := 𝓡 7) (x := x.1)).contMDiffAt
        ((chartAt (Coordinates 7) x.1).open_source.mem_nhds hp₀U.1)
    have hbilin : ContDiffAt ℝ ∞ (fun z => matToBilin (GMat x z))
        (chartAt (Coordinates 7) x.1 p₀) :=
      (contDiffOn_matToBilin fun r s => hGMat_smooth x r s).contDiffAt
        (Metric.isOpen_ball.mem_nhds hp₀U.2)
    have hF : ContMDiffAt (𝓡 7) 𝓘(ℝ, Coordinates 7 →L[ℝ] Coordinates 7 →L[ℝ] ℝ) ∞
        (fun p => matToBilin (GMat x (chartAt (Coordinates 7) x.1 p))) p₀ :=
      (contMDiffAt_iff_contDiffAt.mpr hbilin).comp p₀ hchart
    refine contMDiffAt_bilin_section gInner hp₀U.1 hF ?_
    filter_upwards [(hU_open x.1).mem_nhds hp₀U] with p hp v w
    have hp1 : p ∈ (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).baseSet := by
      simpa using hp.1
    rw [hgInner_chart x p hp,
      (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt_symmL hp1,
      (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt_symmL hp1]
  let g' : SmoothMetric 7 X :=
    { inner := gInner
      symm := hgInner_symm
      pos := hgInner_pos
      isVonNBounded := hgInner_vonN
      contMDiff := hgInner_smooth }
  -- Step 6: Uniform quadratic-form ratio convergence on all of X
  refine ⟨u, g', hu_mono, ?_⟩
  intro ε hε
  have hchart_unif : ∀ x : {x : X // x ∈ A}, ∀ᶠ m in atTop,
      ∀ z ∈ K x.1, ∀ w : Coordinates 7,
        |matToBilin (metricMatrix (g (u m)) x.1 z) w w - matToBilin (GMat x z) w w| ≤
          ε * matToBilin (GMat x z) w w := by
    intro x
    have hKcomp : IsCompact (K x.1) := isCompact_closedBall _ _
    have hScomp : IsCompact (Metric.sphere (0 : Coordinates 7) 1) := isCompact_sphere 0 1
    have hprod_comp : IsCompact (K x.1 ×ˢ Metric.sphere (0 : Coordinates 7) 1) :=
      hKcomp.prod hScomp
    have hprod_ne : (K x.1 ×ˢ Metric.sphere (0 : Coordinates 7) 1).Nonempty :=
      ⟨(chartAt (Coordinates 7) x.1 x.1, e7 0),
        Metric.mem_closedBall_self (hrad_pos x.1).le, by simp [norm_e7]⟩
    let Q : Coordinates 7 × Coordinates 7 → ℝ := fun zw => matToBilin (GMat x zw.1) zw.2 zw.2
    have hQ_cont : ContinuousOn Q (K x.1 ×ˢ Metric.sphere (0 : Coordinates 7) 1) := by
      have hQ_eq : Q = fun zw => ∑ r : Fin 7, ∑ s : Fin 7, GMat x zw.1 r s * (zw.2 r * zw.2 s) := by
        funext zw
        exact matToBilin_apply (GMat x zw.1) zw.2 zw.2
      rw [hQ_eq]
      refine continuousOn_finsetSum _ fun r _ => continuousOn_finsetSum _ fun s _ => ?_
      have h1 : ContinuousOn (fun zw : Coordinates 7 × Coordinates 7 => GMat x zw.1 r s)
          (K x.1 ×ˢ Metric.sphere (0 : Coordinates 7) 1) :=
        (hGMat_cont x r s).comp continuousOn_fst (fun zw hzw => hzw.1)
      have h2 : ContinuousOn (fun zw : Coordinates 7 × Coordinates 7 => zw.2 r * zw.2 s)
          (K x.1 ×ˢ Metric.sphere (0 : Coordinates 7) 1) :=
        (((EuclideanSpace.proj r).continuous.comp continuous_snd).mul
          ((EuclideanSpace.proj s).continuous.comp continuous_snd)).continuousOn
      exact h1.mul h2
    obtain ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, hmin⟩ := hprod_comp.exists_isMinOn hprod_ne hQ_cont
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have h1 : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere] using hw₀
      simp [h0] at h1
    set δ := Q (z₀, w₀)
    have hδ : 0 < δ := hGMat_pos x z₀ hz₀ w₀ hw₀_ne
    have hlb : ∀ z ∈ K x.1, ∀ w : Coordinates 7, δ * ‖w‖ ^ 2 ≤ matToBilin (GMat x z) w w := by
      intro z hz w
      by_cases hw : w = 0
      · simp [hw]
      · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
        set w' := (‖w‖⁻¹ : ℝ) • w
        have hw'S : w' ∈ Metric.sphere (0 : Coordinates 7) 1 := by
          simp [w', norm_smul, inv_mul_cancel₀ hnw.ne']
        have hm1 : δ ≤ Q (z, w') := hmin ⟨hz, hw'S⟩
        have hqw' : Q (z, w') = (‖w‖⁻¹) ^ 2 * matToBilin (GMat x z) w w := by
          simp only [Q, w', map_smul, smul_apply, smul_eq_mul]
          ring
        rw [hqw'] at hm1
        have hmul := mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖w‖)
        have hcancel : (‖w‖⁻¹) ^ 2 * matToBilin (GMat x z) w w * ‖w‖ ^ 2 =
            matToBilin (GMat x z) w w := by
          field_simp [hnw.ne']
        linarith
    set η := ε * δ / 49
    have hη : 0 < η := by positivity
    have hall : ∀ᶠ m in atTop, ∀ r s : Fin 7, ∀ z ∈ K x.1,
        |metricMatrix (g (u m)) x.1 z r s - GMat x z r s| < η := by
      refine Filter.eventually_all.mpr fun r => Filter.eventually_all.mpr fun s => ?_
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hGMat_tu x r s)) η hη] with m hm z hz
      have h1 := hm z hz
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact h1
    filter_upwards [hall] with m hm z hz w
    have hdiff : matToBilin (metricMatrix (g (u m)) x.1 z) w w - matToBilin (GMat x z) w w =
        ∑ r : Fin 7, ∑ s : Fin 7,
          (metricMatrix (g (u m)) x.1 z r s - GMat x z r s) * (w r * w s) := by
      simp only [matToBilin_apply, ← Finset.sum_sub_distrib, ← sub_mul]
    rw [hdiff]
    have hbound1 : |∑ r : Fin 7, ∑ s : Fin 7,
          (metricMatrix (g (u m)) x.1 z r s - GMat x z r s) * (w r * w s)| ≤
        ∑ r : Fin 7, ∑ s : Fin 7, η * ‖w‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_mul, abs_mul]
      have h1 : |metricMatrix (g (u m)) x.1 z r s - GMat x z r s| ≤ η := (hm r s z hz).le
      have h2 : |w r| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w r
      have h3 : |w s| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w s
      have h4 : |w r| * |w s| ≤ ‖w‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
      exact mul_le_mul h1 h4 (by positivity) hη.le
    have hsum_eq : (∑ _r : Fin 7, ∑ _s : Fin 7, η * ‖w‖ ^ 2) = ε * (δ * ‖w‖ ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
      ring
    calc |∑ r : Fin 7, ∑ s : Fin 7,
            (metricMatrix (g (u m)) x.1 z r s - GMat x z r s) * (w r * w s)|
        ≤ ∑ _r : Fin 7, ∑ _s : Fin 7, η * ‖w‖ ^ 2 := hbound1
      _ = ε * (δ * ‖w‖ ^ 2) := hsum_eq
      _ ≤ ε * matToBilin (GMat x z) w w :=
          mul_le_mul_of_nonneg_left (hlb z hz w) hε.le
  have hallA : ∀ᶠ m in atTop, ∀ x : {x : X // x ∈ A},
      ∀ z ∈ K x.1, ∀ w : Coordinates 7,
        |matToBilin (metricMatrix (g (u m)) x.1 z) w w - matToBilin (GMat x z) w w| ≤
          ε * matToBilin (GMat x z) w w :=
    Filter.eventually_all.mpr hchart_unif
  filter_upwards [hallA] with m hm p v
  set x := pickX p
  have hpU : p ∈ U x.1 := hpickX_mem p
  have hzK : chartAt (Coordinates 7) x.1 p ∈ K x.1 := Metric.ball_subset_closedBall hpU.2
  set w := (trivializationAt (Coordinates 7) (TangentSpace (𝓡 7)) x.1).continuousLinearMapAt ℝ p v
  rw [inner_eq_matToBilin_metricMatrix (g (u m)) hpU.1 v v]
  change |matToBilin (metricMatrix (g (u m)) x.1 (chartAt (Coordinates 7) x.1 p)) w w -
      gInner p v v| ≤ ε * gInner p v v
  rw [hgInner_chart x p hpU v v]
  exact hm x (chartAt (Coordinates 7) x.1 p) hzK w

end

end OMA.P_mo_471120_R2_H3

theorem OMA.solution : OMA.R_mo_471120_R2.H3 :=
  OMA.P_mo_471120_R2_H3.h3_proof
