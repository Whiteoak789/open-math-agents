import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Small-L3 regularity for 3D smooth Navier-Stokes solutions on R^3 x [0, T) with
sup_{t in [0, T)} ||v(., t)||_{L^3} <= C <= 1.
-/

namespace NS_SmallL3

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry Filter Topology Metric
open scoped Laplacian ENNReal NNReal BigOperators RealInnerProductSpace

noncomputable section

abbrev E3 := ℝ³

def e (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mk3_zero (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] lemma mk3_one (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] lemma mk3_two (a b c : ℝ) : mk3 a b c 2 = c := rfl

lemma mk3_eta (x : E3) : mk3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma e3_eq_sum (x : E3) : x = ∑ i : Fin 3, x i • e i := by
  ext j
  change x j = ∑ i : Fin 3, x i * (EuclideanSpace.single i (1 : ℝ) j)
  fin_cases j <;> simp [PiLp.single_apply]

lemma le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

lemma add_nat_le_infty (a b : ℕ) : (a : WithTop ℕ∞) + (b : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  have h : (a : WithTop ℕ∞) + (b : WithTop ℕ∞) = ((a + b : ℕ) : WithTop ℕ∞) := by norm_cast
  rw [h]; exact le_infty (a + b)

-- =========================================================================
-- MODULE 1: Coordinate calculus, compact-support & global H^1 IBP, curl/Laplacian
-- =========================================================================

def comp (k : Fin 3) (u : E3 → E3) (x : E3) : ℝ := u x k

def pderiv (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (e i)

def projE3 (k : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

@[simp] lemma projE3_apply (k : Fin 3) (x : E3) : projE3 k x = x k := rfl

lemma contDiff_comp {n : WithTop ℕ∞} {u : E3 → E3} (hu : ContDiff ℝ n u) (k : Fin 3) :
    ContDiff ℝ n (comp k u) :=
  (projE3 k).contDiff.comp hu

lemma contDiff_pderiv {n : ℕ} {f : E3 → ℝ} (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (n : WithTop ℕ∞) (pderiv i f) := by
  have hle : ((n : WithTop ℕ∞) + 1) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
  exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hf.fderiv_right hle)

lemma contDiff_pderiv_infty {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (pderiv i f) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))

lemma pderiv_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  simpa [pderiv] using congrArg (fun L => L (e i)) (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv

lemma pderiv_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  simpa [pderiv] using congrArg (fun L => L (e i)) (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv

lemma pderiv_neg {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pderiv i (fun y => -f y) x = -pderiv i f x := by
  have h := congrArg (fun L => L (e i)) hf.hasFDerivAt.fun_neg.fderiv
  simp only [neg_apply] at h
  exact h

lemma pderiv_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 3) : pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have h := congrArg (fun L => L (e i)) (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  change pderiv i (fun y => f y * g y) x = f x * pderiv i g x + g x * pderiv i f x at h
  linarith

lemma pderiv_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {x : E3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin 3) :
    pderiv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv i (f a) x := by
  simpa [pderiv] using congrArg (fun L => L (e i))
    (HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt).fderiv

lemma hasCompactSupport_pderiv {f : E3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (pderiv i f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx => by
    by_contra hnot
    have hz : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hx (by simp [pderiv, hz.fderiv_eq])

lemma hasDerivAt_line_pderiv {f : E3 → ℝ} {x : E3} {i : Fin 3} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • e i)) :
    HasDerivAt (fun s : ℝ => f (x + s • e i)) (pderiv i f (x + t • e i)) t := by
  have hlin : HasDerivAt (fun s : ℝ => x + s • e i) (e i) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • e i) ((1 : ℝ) • e i) t :=
      (hasDerivAt_id t).smul_const (e i)
    simpa using h1.const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

lemma pderiv_comm {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : E3) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have h1 : pderiv i (pderiv j f) x = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    have hfd : HasFDerivAt (pderiv j f)
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hf1.hasFDerivAt
    exact congrArg (fun L => L (e i)) hfd.fderiv
  have h2 : pderiv j (pderiv i f) x = fderiv ℝ (fderiv ℝ f) x (e j) (e i) := by
    have hfd : HasFDerivAt (pderiv i f)
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hf1.hasFDerivAt
    exact congrArg (fun L => L (e j)) hfd.fderiv
  rw [h1, h2]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) (e i) (e j)

lemma pderiv_comp_eq_fderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (i k : Fin 3) :
    pderiv i (comp k u) x = (fderiv ℝ u x (e i)) k := by
  have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u x)) x :=
    (projE3 k).hasFDerivAt.comp x hu.hasFDerivAt
  simpa [pderiv, projE3] using congrArg (fun L => L (e i)) hfd.fderiv

lemma fderiv_apply_comp {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (w : E3) (k : Fin 3) :
    (fderiv ℝ u x w) k = ∑ j : Fin 3, w j * pderiv j (comp k u) x := by
  conv_lhs => rw [e3_eq_sum w]
  rw [map_sum]
  simp only [map_smul, pderiv_comp_eq_fderiv hu]
  change (∑ j : Fin 3, w j • fderiv ℝ u x (e j)) k = _
  simp [Fin.sum_univ_three]

lemma divergence_eq_sum_pderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) :
    ∇⬝ u x = ∑ j : Fin 3, pderiv j (comp j u) x := by
  unfold divergence
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hbj : b j = e j := by simp [b, e]
  have hrep : ∀ v : E3, b.repr v j = v j := fun v => by simp [b]
  rw [hbj, hrep, ContinuousLinearMap.coe_coe, pderiv_comp_eq_fderiv hu]

lemma gradient_apply_eq_pderiv {p : E3 → ℝ} {x : E3} (k : Fin 3) :
    gradient p x k = pderiv k p x := by
  have h1 : inner ℝ (gradient p x) (e k) = fderiv ℝ p x (e k) := inner_gradient_left
  have h2 : inner ℝ (gradient p x) (e k) = gradient p x k := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases k <;> simp [e]
  rw [← h2, h1]; rfl

def lapScalar (f : E3 → ℝ) (x : E3) : ℝ := ∑ j : Fin 3, pderiv j (pderiv j f) x

def gradSq (f : E3 → ℝ) (x : E3) : ℝ := ∑ j : Fin 3, (pderiv j f x) ^ 2

lemma laplacian_apply_eq_lapScalar {u : E3 → E3} (hu : ContDiff ℝ 2 u) (x : E3) (k : Fin 3) :
    (Δ u x) k = lapScalar (comp k u) x := by
  have hlap := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hval := congrFun hlap x
  rw [hval]
  change (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun (Fin 3) ℝ j,
    EuclideanSpace.basisFun (Fin 3) ℝ j]) k = _
  have hsum : (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun (Fin 3) ℝ j,
      EuclideanSpace.basisFun (Fin 3) ℝ j]) k =
      ∑ j : Fin 3, (iteratedFDeriv ℝ 2 u x ![e j, e j]) k := by
    simp [e, Fin.sum_univ_three]
  rw [hsum, lapScalar]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
  have hcomp_eq : pderiv j (comp k u) = fun y => (projE3 k) ((fderiv ℝ u y) (e j)) := by
    ext y; exact pderiv_comp_eq_fderiv (hu.differentiable (by simp) y) j k
  rw [hcomp_eq]
  have hL : HasFDerivAt (fun y => projE3 k ((ContinuousLinearMap.apply ℝ E3 (e j)) (fderiv ℝ u y)))
      (((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).hasFDerivAt.comp x hu1.hasFDerivAt
  simpa [pderiv, projE3] using (congrArg (fun L => L (e j)) hL.fderiv).symm

lemma pderiv_iteratedFDeriv_comp {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (m : ℕ)
    (v : Fin m → E3) (i k : Fin 3) (x : E3) :
    pderiv i (fun y => (iteratedFDeriv ℝ m u y v) k) x =
      (iteratedFDeriv ℝ (m + 1) u x (Fin.cons (e i) v)) k := by
  let evalV : ContinuousMultilinearMap ℝ (fun _ : Fin m => E3) E3 →L[ℝ] ℝ :=
    (projE3 k).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E3) E3 v)
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m u) x :=
    (hu.iteratedFDeriv_right (i := m) (m := (1 : ℕ)) (add_nat_le_infty 1 m)).differentiable (by simp) x
  have hfd : HasFDerivAt (fun y => evalV (iteratedFDeriv ℝ m u y))
      (evalV.comp (fderiv ℝ (iteratedFDeriv ℝ m u) x)) x :=
    evalV.hasFDerivAt.comp x hdiff.hasFDerivAt
  have heq := congrArg (fun L => L (e i)) hfd.fderiv
  change pderiv i (fun y => (iteratedFDeriv ℝ m u y v) k) x =
    ((fderiv ℝ (iteratedFDeriv ℝ m u) x (e i)) v) k at heq
  rw [heq, iteratedFDeriv_succ_apply_left]
  simp [Fin.cons_zero, Fin.tail_cons]

lemma abs_iteratedFDeriv_comp_le {u : E3 → E3} {m : ℕ} {v : Fin m → E3}
    (hv : ∀ r : Fin m, ‖v r‖ = 1) (k : Fin 3) (x : E3) :
    |(iteratedFDeriv ℝ m u x v) k| ≤ ‖iteratedFDeriv ℝ m u x‖ := by
  calc |(iteratedFDeriv ℝ m u x v) k|
      = ‖(iteratedFDeriv ℝ m u x v) k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖iteratedFDeriv ℝ m u x v‖ := PiLp.norm_apply_le _ k
    _ ≤ ‖iteratedFDeriv ℝ m u x‖ * ∏ r : Fin m, ‖v r‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ m u x‖ := by simp [hv]

-- Measure-preserving R^3 splitting & compact-support IBP

def prod3Equiv : (ℝ × (ℝ × ℝ)) ≃ᵐ E3 where
  toFun p := mk3 p.1 p.2.1 p.2.2
  invFun x := (x 0, (x 1, x 2))
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv x := mk3_eta x
  measurable_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]; intro i; fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd
  measurable_invFun :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.prodMk
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).measurable.prodMk
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable))

lemma continuous_prod3Equiv : Continuous prod3Equiv := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

lemma prod3Equiv_measurePreserving :
    MeasurePreserving prod3Equiv (volume.prod (volume.prod volume)) (volume : Measure E3) := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (volume.prod volume) (volume : Measure (Fin 2 → ℝ)) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      ((volume : Measure ℝ).prod (volume.prod volume))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod h1
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (Fin 3 → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h4 : MeasurePreserving (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure E3) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hcomp := h4.comp (h3.comp h2)
  convert hcomp using 1
  ext ⟨a, b, c⟩ i; fin_cases i <;> rfl

def swap0Linear (i : Fin 3) : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (fun j => x (Equiv.swap (0 : Fin 3) i j))
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl

def swap0 (i : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (swap0Linear i) (swap0Linear i)
      (by ext x j; simp [swap0Linear])
      (by ext x j; simp [swap0Linear])
    norm_map' := fun x => by
      change ‖swap0Linear i x‖ = ‖x‖
      have hs12 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      have hs21 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      have hsq : ‖swap0Linear i x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        fin_cases i <;> simp [swap0Linear, Fin.sum_univ_three, hs12, hs21] <;> ring
      nlinarith [norm_nonneg (swap0Linear i x), norm_nonneg x] }

lemma swap0_e0 (i : Fin 3) : swap0 i (e 0) = e i := by
  ext j
  change (e 0) (Equiv.swap (0 : Fin 3) i j) = (e i) j
  fin_cases i <;> fin_cases j <;> simp [e, PiLp.single_apply] <;> decide

lemma integral_deriv_eq_zero_of_compactSupport {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) : ∫ s : ℝ, deriv h s = 0 := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0 + 1
  have hsupp : Function.support (deriv h) ⊆ Ioc (-M) M := by
    intro s hs'
    have hts : s ∈ tsupport h := by
      by_contra hnot
      have hz : h =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hs' (by rw [hz.deriv_eq]; simp)
    have hball : s ∈ closedBall (0 : ℝ) R := hR hts
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    exact ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
  have hleft : h (-M) = 0 := by
    by_contra hne
    have hball : -M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left R 0]
  have hright : h M = 0 := by
    by_contra hne
    have hball : M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left R 0]
  have hint_eq : ∫ s : ℝ, deriv h s = ∫ s in (-M)..M, deriv h s := by
    rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 0])]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs' =>
      Function.notMem_support.mp fun hm => hs' (hsupp hm)).symm
  rw [hint_eq, intervalIntegral.integral_deriv_eq_sub
    (fun s _ => hc.differentiable (by simp) s)
    ((hc.continuous_deriv (by simp)).intervalIntegrable (-M) M), hright, hleft, sub_self]

lemma integral_pderiv_eq_zero {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (i : Fin 3) : ∫ x : E3, pderiv i f x = 0 := by
  let g : E3 → ℝ := fun y => f (swap0 i y)
  have hg_cd : ContDiff ℝ 1 g := hf.comp (swap0 i).contDiff
  have hg_cs : HasCompactSupport g := hs.comp_homeomorph (swap0 i).toHomeomorph
  have hp_eq : ∀ y : E3, pderiv 0 g y = pderiv i f (swap0 i y) := fun y => by
    have hfd : HasFDerivAt g ((fderiv ℝ f (swap0 i y)).comp (swap0 i).toContinuousLinearMap) y :=
      (hf.differentiable (by simp) (swap0 i y)).hasFDerivAt.comp y (swap0 i).toContinuousLinearMap.hasFDerivAt
    simpa [pderiv, swap0_e0] using congrArg (fun L => L (e 0)) hfd.fderiv
  have h1 : ∫ x : E3, pderiv i f x = ∫ y : E3, pderiv 0 g y := by
    rw [← (swap0 i).measurePreserving.integral_comp (swap0 i).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (pderiv i f)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hp_eq y).symm)
  rw [h1, (prod3Equiv_measurePreserving.integral_comp prod3Equiv.measurableEmbedding (pderiv 0 g)).symm]
  have hp0_cont : Continuous (pderiv 0 g) := (contDiff_pderiv (n := 0) hg_cd 0).continuous
  have hp0_cs : HasCompactSupport (pderiv 0 g) := hasCompactSupport_pderiv hg_cs 0
  have hint_g : Integrable (pderiv 0 g) volume := hp0_cont.integrable_of_hasCompactSupport hp0_cs
  have hint_p : Integrable (fun p : ℝ × (ℝ × ℝ) => pderiv 0 g (prod3Equiv p))
      (volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integrable_comp_emb prod3Equiv.measurableEmbedding).mpr hint_g
  rw [MeasureTheory.integral_prod_symm (fun p : ℝ × (ℝ × ℝ) => pderiv 0 g (prod3Equiv p)) hint_p]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  let h : ℝ → ℝ := fun s => g (mk3 s q.1 q.2)
  have hline : ∀ s : ℝ, mk3 s q.1 q.2 = mk3 0 q.1 q.2 + s • e 0 := fun s => by
    ext j; fin_cases j <;> simp [mk3, e]
  have hh_cd : ContDiff ℝ 1 h := hg_cd.comp (by
    have heq : (fun s : ℝ => mk3 s q.1 q.2) = fun s => mk3 0 q.1 q.2 + s • e 0 := funext hline
    rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
  have hh_cs : HasCompactSupport h := by
    obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : E3)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun s hs' => ?_
    have hmem : mk3 s q.1 q.2 ∈ closedBall (0 : E3) R := hR (subset_tsupport g hs')
    rw [mem_closedBall, dist_zero_right] at hmem ⊢
    calc ‖s‖ = ‖(mk3 s q.1 q.2) 0‖ := rfl
      _ ≤ ‖mk3 s q.1 q.2‖ := PiLp.norm_apply_le _ 0
      _ ≤ R := hmem
  have hderiv_eq : ∀ s : ℝ, pderiv 0 g (prod3Equiv (s, q)) = deriv h s := fun s => by
    have hfd := hasDerivAt_line_pderiv (x := mk3 0 q.1 q.2) (i := 0) (t := s)
      (hg_cd.differentiable (by simp) (mk3 0 q.1 q.2 + s • e 0))
    have hcon : (fun r : ℝ => g (mk3 0 q.1 q.2 + r • e 0)) = h := by
      ext r; change g (mk3 0 q.1 q.2 + r • e 0) = g (mk3 r q.1 q.2); rw [← hline r]
    rw [hcon] at hfd
    have heq2 : prod3Equiv (s, q) = mk3 0 q.1 q.2 + s • e 0 := hline s
    rw [heq2, hfd.deriv]
  simp_rw [hderiv_eq]
  exact integral_deriv_eq_zero_of_compactSupport hh_cd hh_cs

lemma integral_mul_pderiv_eq_neg {f g : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport (fun x => f x * g x)) (i : Fin 3) :
    ∫ x : E3, f x * pderiv i g x = -∫ x : E3, pderiv i f x * g x := by
  have h0 : ∫ x : E3, pderiv i (fun y => f y * g y) x = 0 :=
    integral_pderiv_eq_zero (hf.mul hg) hcs i
  have hpeq : ∀ x : E3, pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x :=
    fun x => pderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x) i
  simp_rw [hpeq] at h0
  have hcs1 : HasCompactSupport (fun x => pderiv i f x * g x) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hz : (fun y => f y * g y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      by_cases hgx : g x = 0
      · exact hx (by simp [hgx])
      · have hgn : ∀ᶠ y in 𝓝 x, g y ≠ 0 := hg.continuous.continuousAt.eventually_ne hgx
        have hfz : f =ᶠ[𝓝 x] 0 := by
          filter_upwards [hz, hgn] with y hy hgy
          exact (mul_eq_zero.mp hy).resolve_right hgy
        exact hx (by simp [pderiv, hfz.fderiv_eq])
  have hcs2 : HasCompactSupport (fun x => f x * pderiv i g x) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx => by
      by_contra hnot
      have hz : (fun y => f y * g y) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      by_cases hfx : f x = 0
      · exact hx (by simp [hfx])
      · have hfn : ∀ᶠ y in 𝓝 x, f y ≠ 0 := hf.continuous.continuousAt.eventually_ne hfx
        have hgz : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [hz, hfn] with y hy hfy
          exact (mul_eq_zero.mp hy).resolve_left hfy
        exact hx (by simp [pderiv, hgz.fderiv_eq])
  have hint1 : Integrable (fun x => pderiv i f x * g x) volume :=
    ((contDiff_pderiv (n := 0) hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport hcs1
  have hint2 : Integrable (fun x => f x * pderiv i g x) volume :=
    (hf.continuous.mul (contDiff_pderiv (n := 0) hg i).continuous).integrable_of_hasCompactSupport hcs2
  rw [integral_add hint1 hint2] at h0
  linarith

-- Smooth radial cutoff family

lemma exists_smooth_cutoff :
    ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ φ : E3 → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
        (∀ x, ‖x‖ ≤ R → φ x = 1) ∧
        (∀ x, 2 * R < ‖x‖ → φ x = 0) ∧
        (∀ i : Fin 3, ∀ x, |pderiv i φ x| ≤ Cφ / R) := by
  let b : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, by norm_num⟩
  have hb_cd : ContDiff ℝ ∞ (b : E3 → ℝ) := b.contDiff
  have hb_cs : HasCompactSupport (b : E3 → ℝ) := b.hasCompactSupport
  have hfd_cont : Continuous (fun x : E3 => ‖fderiv ℝ (b : E3 → ℝ) x‖) :=
    (hb_cd.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := hb_cs.isCompact.exists_bound_of_continuousOn hfd_cont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right C 1), fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  let φ : E3 → ℝ := fun x => b (R⁻¹ • x)
  have hφ_cd : ContDiff ℝ ∞ φ := hb_cd.comp (contDiff_id.const_smul R⁻¹)
  have hφ_out : ∀ x : E3, 2 * R < ‖x‖ → φ x = 0 := fun x hx => by
    apply b.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
    exact (le_div_iff₀ hR_pos).mpr hx.le
  have hφ_cs : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * R)) fun x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hx (hφ_out x hgt)
  refine ⟨φ, hφ_cd, hφ_cs, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_, hφ_out, fun i x => ?_⟩
  · apply b.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    rw [inv_mul_le_iff₀ hR_pos, mul_one]; exact hx
  · have hfd : HasFDerivAt φ ((fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E3)) x :=
      (hb_cd.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul R⁻¹)
    have hpd : pderiv i φ x = R⁻¹ * fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) (e i) := by
      simpa [pderiv, map_smul, smul_eq_mul] using congrArg (fun L => L (e i)) hfd.fderiv
    rw [hpd, abs_mul, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hR_pos.le
    by_cases hmem : R⁻¹ • x ∈ tsupport (b : E3 → ℝ)
    · calc |fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) (e i)|
          = ‖fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) (e i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x)‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x)‖ := by rw [norm_e, mul_one]
        _ ≤ C := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC (R⁻¹ • x) hmem
        _ ≤ max C 1 := le_max_left C 1
    · have hz : (b : E3 → ℝ) =ᶠ[𝓝 (R⁻¹ • x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hmem
      have hf0 : fderiv ℝ (b : E3 → ℝ) (R⁻¹ • x) = 0 := by rw [hz.fderiv_eq]; simp
      simp [hf0, le_trans zero_le_one (le_max_right C 1)]

-- Elementary L^2 product integrability and global H^1 IBP on R^3

lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  have hdom : Integrable (fun x => (f x ^ 2 + g x ^ 2) / 2) μ := (hf2.add hg2).div_const 2
  refine hdom.mono' (hf_m.mul hg_m) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  have h1 : f x * g x ≤ (f x ^ 2 + g x ^ 2) / 2 := by nlinarith [sq_nonneg (f x - g x)]
  have h2 : -(f x * g x) ≤ (f x ^ 2 + g x ^ 2) / 2 := by nlinarith [sq_nonneg (f x + g x)]
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma integral_mul_pderiv_eq_neg_global {f g : E3 → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin 3)
    (hf2 : Integrable (fun x => f x ^ 2) volume)
    (hg2 : Integrable (fun x => g x ^ 2) volume)
    (hdf2 : Integrable (fun x => pderiv i f x ^ 2) volume)
    (hdg2 : Integrable (fun x => pderiv i g x ^ 2) volume) :
    ∫ x : E3, f x * pderiv i g x = -∫ x : E3, pderiv i f x * g x := by
  obtain ⟨Cφ, hCφ_pos, hcut⟩ := exists_smooth_cutoff
  have hfg : Integrable (fun x => f x * g x) volume :=
    integrable_mul_of_sq hf.continuous.aestronglyMeasurable hg.continuous.aestronglyMeasurable hf2 hg2
  have hf_dg : Integrable (fun x => f x * pderiv i g x) volume :=
    integrable_mul_of_sq hf.continuous.aestronglyMeasurable
      (contDiff_pderiv (n := 0) hg i).continuous.aestronglyMeasurable hf2 hdg2
  have hdf_g : Integrable (fun x => pderiv i f x * g x) volume :=
    integrable_mul_of_sq (contDiff_pderiv (n := 0) hf i).continuous.aestronglyMeasurable
      hg.continuous.aestronglyMeasurable hdf2 hg2
  have hsum_int : Integrable (fun x => f x * pderiv i g x + pderiv i f x * g x) volume :=
    hf_dg.add hdf_g
  suffices hzero : ∫ x : E3, (f x * pderiv i g x + pderiv i f x * g x) = 0 by
    rw [integral_add hf_dg hdf_g] at hzero; linarith
  have hR_bound : ∀ n : ℕ, ∃ φ : E3 → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ (n + 1 : ℝ) → φ x = 1) ∧
      |∫ x : E3, φ x * (f x * pderiv i g x + pderiv i f x * g x)| ≤
        (Cφ / (n + 1 : ℝ)) * ∫ x : E3, |f x * g x| := fun n => by
    have hR1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    obtain ⟨φ, hφ_cd, hφ_cs, hφ01, hφ1, _, hφd⟩ := hcut (n + 1 : ℝ) hR1
    refine ⟨φ, hφ_cd, hφ01, hφ1, ?_⟩
    have hcs_fg : HasCompactSupport (fun x => (φ x * f x) * g x) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0])
    have hibp := integral_mul_pderiv_eq_neg ((hφ_cd.of_le (le_infty 1)).mul hf) hg hcs_fg i
    have hprod : ∀ x, pderiv i (fun y => φ y * f y) x * g x =
        φ x * (pderiv i f x * g x) + pderiv i φ x * (f x * g x) := fun x => by
      rw [pderiv_mul (hφ_cd.differentiable (by simp) x) (hf.differentiable (by simp) x) i]; ring
    simp_rw [hprod] at hibp
    have hcs_a : HasCompactSupport (fun x => φ x * (pderiv i f x * g x)) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0])
    have hcs_b : HasCompactSupport (fun x => pderiv i φ x * (f x * g x)) :=
      HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_pderiv hφ_cs i).isCompact fun x hx =>
        subset_tsupport (pderiv i φ) fun h0 => hx (by simp [h0])
    have hint_a : Integrable (fun x => φ x * (pderiv i f x * g x)) volume :=
      (hφ_cd.continuous.mul ((contDiff_pderiv (n := 0) hf i).continuous.mul hg.continuous)).integrable_of_hasCompactSupport hcs_a
    have hint_b : Integrable (fun x => pderiv i φ x * (f x * g x)) volume :=
      ((contDiff_pderiv (n := 0) (hφ_cd.of_le (le_infty 1)) i).continuous.mul (hf.continuous.mul hg.continuous)).integrable_of_hasCompactSupport hcs_b
    have hcs_c : HasCompactSupport (fun x => φ x * (f x * pderiv i g x)) :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [h0])
    have hint_c : Integrable (fun x => φ x * (f x * pderiv i g x)) volume :=
      (hφ_cd.continuous.mul (hf.continuous.mul (contDiff_pderiv (n := 0) hg i).continuous)).integrable_of_hasCompactSupport hcs_c
    rw [integral_add hint_a hint_b] at hibp
    have hmul_assoc : (fun x => φ x * f x * pderiv i g x) = fun x => φ x * (f x * pderiv i g x) := by
      ext x; ring
    rw [hmul_assoc] at hibp
    have hcomb : ∫ x : E3, φ x * (f x * pderiv i g x + pderiv i f x * g x) =
        -∫ x : E3, pderiv i φ x * (f x * g x) := by
      have : (fun x => φ x * (f x * pderiv i g x + pderiv i f x * g x)) =
          fun x => φ x * (f x * pderiv i g x) + φ x * (pderiv i f x * g x) := by ext x; ring
      rw [this, integral_add hint_c hint_a]
      linarith
    rw [hcomb, abs_neg]
    calc |∫ x : E3, pderiv i φ x * (f x * g x)|
        ≤ ∫ x : E3, |pderiv i φ x * (f x * g x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : E3, (Cφ / (n + 1 : ℝ)) * |f x * g x| := by
          refine integral_mono hint_b.abs (hfg.abs.const_mul _) fun x => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hφd i x) (abs_nonneg _)
      _ = (Cφ / (n + 1 : ℝ)) * ∫ x : E3, |f x * g x| := integral_const_mul _ _
  choose φ hφ_cd hφ01 hφ1 hbd using hR_bound
  have hlim_lhs : Tendsto (fun n : ℕ => ∫ x : E3, φ n x * (f x * pderiv i g x + pderiv i f x * g x))
      atTop (𝓝 (∫ x : E3, (f x * pderiv i g x + pderiv i f x * g x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x * pderiv i g x + pderiv i f x * g x|)
      (fun n => (hφ_cd n).continuous.aestronglyMeasurable.mul hsum_int.aestronglyMeasurable)
      hsum_int.abs (fun n => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ01 n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hφ01 n x).2
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun n hn => ?_
      have hle : ‖x‖ ≤ (n + 1 : ℝ) := by
        have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
        have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [hφ1 n x hle, one_mul]
  have hlim_rhs : Tendsto (fun n : ℕ => (Cφ / (n + 1 : ℝ)) * ∫ x : E3, |f x * g x|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Cφ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h0.mul_const (∫ x : E3, |f x * g x|)
  have hlim_zero : Tendsto (fun n : ℕ => ∫ x : E3, φ n x * (f x * pderiv i g x + pderiv i f x * g x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hlim_rhs
    simpa [Real.norm_eq_abs] using hbd n
  exact tendsto_nhds_unique hlim_lhs hlim_zero

-- Vector calculus identities (curl, Laplacian, Hessian)

def curl (u : E3 → E3) (x : E3) : E3 :=
  mk3 (pderiv 1 (comp 2 u) x - pderiv 2 (comp 1 u) x)
      (pderiv 2 (comp 0 u) x - pderiv 0 (comp 2 u) x)
      (pderiv 0 (comp 1 u) x - pderiv 1 (comp 0 u) x)

lemma contDiff_curl_comp {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (a : Fin 3) :
    ContDiff ℝ ∞ (comp a (curl u)) := by
  fin_cases a
  · exact (contDiff_pderiv_infty (contDiff_comp hu 2) 1).sub (contDiff_pderiv_infty (contDiff_comp hu 1) 2)
  · exact (contDiff_pderiv_infty (contDiff_comp hu 0) 2).sub (contDiff_pderiv_infty (contDiff_comp hu 2) 0)
  · exact (contDiff_pderiv_infty (contDiff_comp hu 1) 0).sub (contDiff_pderiv_infty (contDiff_comp hu 0) 1)

lemma contDiff_curl {u : E3 → E3} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (curl u) := by
  have hpi : ContDiff ℝ ∞ (fun x : E3 => (fun a : Fin 3 => comp a (curl u) x)) :=
    contDiff_pi.mpr fun a => contDiff_curl_comp hu a
  have heq : curl u = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv ∘
      (fun x : E3 => (fun a : Fin 3 => comp a (curl u) x)) := by
    ext x a; rfl
  rw [heq]
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

lemma div_curl_eq_zero {u : E3 → E3} (hu : ContDiff ℝ ∞ u) (x : E3) :
    ∇⬝ (curl u) x = 0 := by
  rw [divergence_eq_sum_pderiv ((contDiff_curl hu).differentiable (by simp) x), Fin.sum_univ_three]
  have hc : ∀ k : Fin 3, ContDiff ℝ 2 (comp k u) := fun k => (contDiff_comp hu k).of_le (le_infty 2)
  have hd : ∀ i k : Fin 3, DifferentiableAt ℝ (pderiv i (comp k u)) x := fun i k =>
    (contDiff_pderiv_infty (contDiff_comp hu k) i).differentiable (by simp) x
  have h0 : pderiv 0 (comp 0 (curl u)) x =
      pderiv 0 (pderiv 1 (comp 2 u)) x - pderiv 0 (pderiv 2 (comp 1 u)) x :=
    pderiv_sub (hd 1 2) (hd 2 1) 0
  have h1 : pderiv 1 (comp 1 (curl u)) x =
      pderiv 1 (pderiv 2 (comp 0 u)) x - pderiv 1 (pderiv 0 (comp 2 u)) x :=
    pderiv_sub (hd 2 0) (hd 0 2) 1
  have h2 : pderiv 2 (comp 2 (curl u)) x =
      pderiv 2 (pderiv 0 (comp 1 u)) x - pderiv 2 (pderiv 1 (comp 0 u)) x :=
    pderiv_sub (hd 0 1) (hd 1 0) 2
  rw [h0, h1, h2, pderiv_comm (hc 2) 0 1 x, pderiv_comm (hc 1) 0 2 x, pderiv_comm (hc 0) 1 2 x]
  ring

lemma curl_curl_eq_neg_lapScalar {u : E3 → E3} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ y, ∇⬝ u y = 0) (x : E3) (a : Fin 3) :
    comp a (curl (curl u)) x = -lapScalar (comp a u) x := by
  have hc : ∀ k : Fin 3, ContDiff ℝ 2 (comp k u) := fun k => (contDiff_comp hu k).of_le (le_infty 2)
  have hd : ∀ i k : Fin 3, DifferentiableAt ℝ (pderiv i (comp k u)) x := fun i k =>
    (contDiff_pderiv_infty (contDiff_comp hu k) i).differentiable (by simp) x
  have hdiv_d : ∀ i : Fin 3, pderiv i (pderiv 0 (comp 0 u)) x + pderiv i (pderiv 1 (comp 1 u)) x +
      pderiv i (pderiv 2 (comp 2 u)) x = 0 := fun i => by
    have hfn : (fun y => pderiv 0 (comp 0 u) y + pderiv 1 (comp 1 u) y + pderiv 2 (comp 2 u) y) =
        fun _ => (0 : ℝ) := by
      ext y
      have hy := hdiv y
      rw [divergence_eq_sum_pderiv (hu.differentiable (by simp) y), Fin.sum_univ_three] at hy
      exact hy
    have h0 : pderiv i (fun y => pderiv 0 (comp 0 u) y + pderiv 1 (comp 1 u) y + pderiv 2 (comp 2 u) y) x = 0 := by
      rw [hfn]; simp [pderiv]
    rw [pderiv_add ((hd 0 0).fun_add (hd 1 1)) (hd 2 2) i, pderiv_add (hd 0 0) (hd 1 1) i] at h0
    exact h0
  fin_cases a
  · change pderiv 1 (comp 2 (curl u)) x - pderiv 2 (comp 1 (curl u)) x = -lapScalar (comp 0 u) x
    rw [show comp 2 (curl u) = fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y from rfl,
      show comp 1 (curl u) = fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y from rfl,
      pderiv_sub (hd 0 1) (hd 1 0) 1, pderiv_sub (hd 2 0) (hd 0 2) 2,
      pderiv_comm (hc 1) 1 0 x, pderiv_comm (hc 2) 2 0 x, lapScalar, Fin.sum_univ_three]
    linarith [hdiv_d 0]
  · change pderiv 2 (comp 0 (curl u)) x - pderiv 0 (comp 2 (curl u)) x = -lapScalar (comp 1 u) x
    rw [show comp 0 (curl u) = fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y from rfl,
      show comp 2 (curl u) = fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y from rfl,
      pderiv_sub (hd 1 2) (hd 2 1) 2, pderiv_sub (hd 0 1) (hd 1 0) 0,
      pderiv_comm (hc 2) 2 1 x, pderiv_comm (hc 0) 0 1 x, lapScalar, Fin.sum_univ_three]
    linarith [hdiv_d 1]
  · change pderiv 0 (comp 1 (curl u)) x - pderiv 1 (comp 0 (curl u)) x = -lapScalar (comp 2 u) x
    rw [show comp 1 (curl u) = fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y from rfl,
      show comp 0 (curl u) = fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y from rfl,
      pderiv_sub (hd 2 0) (hd 0 2) 0, pderiv_sub (hd 1 2) (hd 2 1) 1,
      pderiv_comm (hc 0) 0 2 x, pderiv_comm (hc 1) 1 2 x, lapScalar, Fin.sum_univ_three]
    linarith [hdiv_d 2]

lemma integral_inner_curl {w g : E3 → E3} (hw : ContDiff ℝ 1 w) (hg : ContDiff ℝ 1 g)
    (hw0 : ∀ a, Integrable (fun x => comp a w x ^ 2) volume)
    (hw1 : ∀ i a, Integrable (fun x => pderiv i (comp a w) x ^ 2) volume)
    (hg0 : ∀ a, Integrable (fun x => comp a g x ^ 2) volume)
    (hg1 : ∀ i a, Integrable (fun x => pderiv i (comp a g) x ^ 2) volume) :
    ∫ x : E3, ∑ a : Fin 3, comp a w x * comp a (curl g) x =
      ∫ x : E3, ∑ a : Fin 3, comp a (curl w) x * comp a g x := by
  have hibp : ∀ (a b i : Fin 3),
      ∫ x : E3, comp a w x * pderiv i (comp b g) x =
        -∫ x : E3, pderiv i (comp a w) x * comp b g x := fun a b i =>
    integral_mul_pderiv_eq_neg_global (contDiff_comp hw a) (contDiff_comp hg b) i
      (hw0 a) (hg0 b) (hw1 i a) (hg1 i b)
  have hint_wg : ∀ (a b i : Fin 3), Integrable (fun x => comp a w x * pderiv i (comp b g) x) volume :=
    fun a b i => integrable_mul_of_sq (contDiff_comp hw a).continuous.aestronglyMeasurable
      (contDiff_pderiv (n := 0) (contDiff_comp hg b) i).continuous.aestronglyMeasurable (hw0 a) (hg1 i b)
  have hint_dwg : ∀ (a b i : Fin 3), Integrable (fun x => pderiv i (comp a w) x * comp b g x) volume :=
    fun a b i => integrable_mul_of_sq (contDiff_pderiv (n := 0) (contDiff_comp hw a) i).continuous.aestronglyMeasurable
      (contDiff_comp hg b).continuous.aestronglyMeasurable (hw1 i a) (hg0 b)
  have hlhs : (fun x => ∑ a : Fin 3, comp a w x * comp a (curl g) x) =
      fun x => ((comp 0 w x * pderiv 1 (comp 2 g) x - comp 0 w x * pderiv 2 (comp 1 g) x) +
        (comp 1 w x * pderiv 2 (comp 0 g) x - comp 1 w x * pderiv 0 (comp 2 g) x)) +
        (comp 2 w x * pderiv 0 (comp 1 g) x - comp 2 w x * pderiv 1 (comp 0 g) x) := by
    ext x; simp only [Fin.sum_univ_three, comp, curl, mk3_zero, mk3_one, mk3_two]; ring
  have hrhs : (fun x => ∑ a : Fin 3, comp a (curl w) x * comp a g x) =
      fun x => ((pderiv 1 (comp 2 w) x * comp 0 g x - pderiv 2 (comp 1 w) x * comp 0 g x) +
        (pderiv 2 (comp 0 w) x * comp 1 g x - pderiv 0 (comp 2 w) x * comp 1 g x)) +
        (pderiv 0 (comp 1 w) x * comp 2 g x - pderiv 1 (comp 0 w) x * comp 2 g x) := by
    ext x; simp only [Fin.sum_univ_three, comp, curl, mk3_zero, mk3_one, mk3_two]; ring
  have hsub : ∀ {f₁ f₂ : E3 → ℝ}, Integrable f₁ volume → Integrable f₂ volume →
      Integrable (fun x => f₁ x - f₂ x) volume := fun h1 h2 => h1.sub h2
  have hadd : ∀ {f₁ f₂ : E3 → ℝ}, Integrable f₁ volume → Integrable f₂ volume →
      Integrable (fun x => f₁ x + f₂ x) volume := fun h1 h2 => h1.add h2
  have hia : ∀ {f₁ f₂ : E3 → ℝ}, Integrable f₁ volume → Integrable f₂ volume →
      ∫ x : E3, (f₁ x + f₂ x) = (∫ x : E3, f₁ x) + (∫ x : E3, f₂ x) := fun h1 h2 => integral_add h1 h2
  have his : ∀ {f₁ f₂ : E3 → ℝ}, Integrable f₁ volume → Integrable f₂ volume →
      ∫ x : E3, (f₁ x - f₂ x) = (∫ x : E3, f₁ x) - (∫ x : E3, f₂ x) := fun h1 h2 => integral_sub h1 h2
  rw [hlhs, hrhs,
    hia (hadd (hsub (hint_wg 0 2 1) (hint_wg 0 1 2)) (hsub (hint_wg 1 0 2) (hint_wg 1 2 0)))
      (hsub (hint_wg 2 1 0) (hint_wg 2 0 1)),
    hia (hsub (hint_wg 0 2 1) (hint_wg 0 1 2)) (hsub (hint_wg 1 0 2) (hint_wg 1 2 0)),
    his (hint_wg 0 2 1) (hint_wg 0 1 2),
    his (hint_wg 1 0 2) (hint_wg 1 2 0),
    his (hint_wg 2 1 0) (hint_wg 2 0 1),
    hia (hadd (hsub (hint_dwg 2 0 1) (hint_dwg 1 0 2)) (hsub (hint_dwg 0 1 2) (hint_dwg 2 1 0)))
      (hsub (hint_dwg 1 2 0) (hint_dwg 0 2 1)),
    hia (hsub (hint_dwg 2 0 1) (hint_dwg 1 0 2)) (hsub (hint_dwg 0 1 2) (hint_dwg 2 1 0)),
    his (hint_dwg 2 0 1) (hint_dwg 1 0 2),
    his (hint_dwg 0 1 2) (hint_dwg 2 1 0),
    his (hint_dwg 1 2 0) (hint_dwg 0 2 1),
    hibp 0 2 1, hibp 0 1 2, hibp 1 0 2, hibp 1 2 0, hibp 2 1 0, hibp 2 0 1]
  ring

lemma integral_hessian_eq_lapScalar_sq {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (h1 : ∀ i, Integrable (fun x => pderiv i f x ^ 2) volume)
    (h2 : ∀ i j, Integrable (fun x => pderiv i (pderiv j f) x ^ 2) volume)
    (h3 : ∀ i j k, Integrable (fun x => pderiv i (pderiv j (pderiv k f)) x ^ 2) volume) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∫ x : E3, pderiv j (pderiv k f) x ^ 2) =
      ∫ x : E3, lapScalar f x ^ 2 := by
  have hterm : ∀ j k : Fin 3,
      ∫ x : E3, pderiv j (pderiv k f) x ^ 2 =
        ∫ x : E3, pderiv j (pderiv j f) x * pderiv k (pderiv k f) x := fun j k => by
    have h1' : ∫ x : E3, pderiv j (pderiv k f) x * pderiv j (pderiv k f) x =
        -∫ x : E3, pderiv k f x * pderiv j (pderiv j (pderiv k f)) x := by
      have hibp := integral_mul_pderiv_eq_neg_global (contDiff_pderiv_infty hf k |>.of_le (le_infty 1))
        (contDiff_pderiv_infty (contDiff_pderiv_infty hf k) j |>.of_le (le_infty 1)) j
        (h1 k) (h2 j k) (h2 j k) (h3 j j k)
      linarith
    have hcomm : ∀ x, pderiv j (pderiv j (pderiv k f)) x = pderiv k (pderiv j (pderiv j f)) x := fun x => by
      have ha : pderiv j (pderiv k f) = pderiv k (pderiv j f) :=
        funext fun y => pderiv_comm (hf.of_le (le_infty 2)) j k y
      rw [ha, pderiv_comm ((contDiff_pderiv_infty hf j).of_le (le_infty 2)) j k x]
    have h2' : ∫ x : E3, pderiv k f x * pderiv k (pderiv j (pderiv j f)) x =
        -∫ x : E3, pderiv k (pderiv k f) x * pderiv j (pderiv j f) x :=
      integral_mul_pderiv_eq_neg_global (contDiff_pderiv_infty hf k |>.of_le (le_infty 1))
        (contDiff_pderiv_infty (contDiff_pderiv_infty hf j) j |>.of_le (le_infty 1)) k
        (h1 k) (h2 j j) (h2 k k) (h3 k j j)
    have hsq_eq : (fun x => pderiv j (pderiv k f) x ^ 2) =
        fun x => pderiv j (pderiv k f) x * pderiv j (pderiv k f) x := by ext x; ring
    rw [hsq_eq, h1']
    simp_rw [hcomm]
    rw [h2', neg_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  simp_rw [hterm]
  have hprod_int : ∀ j k : Fin 3,
      Integrable (fun x => pderiv j (pderiv j f) x * pderiv k (pderiv k f) x) volume := fun j k =>
    integrable_mul_of_sq (contDiff_pderiv_infty (contDiff_pderiv_infty hf j) j).continuous.aestronglyMeasurable
      (contDiff_pderiv_infty (contDiff_pderiv_infty hf k) k).continuous.aestronglyMeasurable (h2 j j) (h2 k k)
  have hinner : ∀ j : Fin 3,
      ∑ k : Fin 3, ∫ x : E3, pderiv j (pderiv j f) x * pderiv k (pderiv k f) x =
        ∫ x : E3, ∑ k : Fin 3, pderiv j (pderiv j f) x * pderiv k (pderiv k f) x := fun j =>
    (integral_finsetSum _ fun k _ => hprod_int j k).symm
  simp_rw [hinner]
  rw [← integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hprod_int j k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [lapScalar, Fin.sum_univ_three]
  ring

-- =========================================================================
-- MODULE 2: Elementary Cauchy-Schwarz, Holder (2,3,6) & (3,3,3), Sharp 3D Sobolev
-- =========================================================================

lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => f x * g x) μ := integrable_mul_of_sq hf_m hg_m hf2 hg2
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t => by
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by ext x; ring
    have hia : ∫ x, ((t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2) ∂μ =
        (∫ x, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) ∂μ) + ∫ x, g x ^ 2 ∂μ :=
      integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2
    have his : ∫ x, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) ∂μ =
        (∫ x, t ^ 2 * f x ^ 2 ∂μ) - ∫ x, 2 * t * (f x * g x) ∂μ :=
      integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    rw [hexp, hia, his, integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hC_nn : 0 ≤ C := integral_nonneg fun x => sq_nonneg _
  by_cases hA : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * B + C := fun t => by simpa [hA] using hquad t
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin ((C + 1) / (2 * B))
      have hmul : -2 * ((C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    simp [hA, hB0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have h := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA]; ring
    rw [hcalc] at h
    have hmul : 0 ≤ ((A * C - B ^ 2) / A) * A := mul_nonneg h hA_pos.le
    rw [div_mul_cancel₀ _ hA] at hmul
    linarith

lemma integral_abs_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hf2' : Integrable (fun x => |f x| ^ 2) μ := hf2.congr (Filter.Eventually.of_forall fun _ => (sq_abs _).symm)
  have hg2' : Integrable (fun x => |g x| ^ 2) μ := hg2.congr (Filter.Eventually.of_forall fun _ => (sq_abs _).symm)
  have hsq := integral_mul_sq_le (continuous_abs.comp_aestronglyMeasurable hf_m)
    (continuous_abs.comp_aestronglyMeasurable hg_m) hf2' hg2'
  simp_rw [sq_abs] at hsq
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hsq

lemma hasDerivAt_abs_cube (t : ℝ) : HasDerivAt (fun s : ℝ => |s| ^ 3) (3 * t * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ => |s| ^ 3) =ᶠ[𝓝 t] fun s => -(s ^ 3) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]; ring
    have hd : HasDerivAt (fun s : ℝ => -(s ^ 3)) (-(3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).fun_neg
    have hval : -(3 * t ^ 2) = 3 * t * |t| := by rw [abs_of_neg ht]; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero, mul_zero, zero_add]
    have hcont : Continuous (fun s : ℝ => s * |s|) := continuous_id.mul continuous_abs
    have hlim0 : Tendsto (fun s : ℝ => s * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : ℝ) * |(0 : ℝ)|)) :=
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun s : ℝ => s * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by simpa using hlim0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [smul_eq_mul]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · rw [abs_of_neg hneg]; field_simp [hs]
    · rw [abs_of_pos hpos]; field_simp [hs]
  · have hev : (fun s : ℝ => |s| ^ 3) =ᶠ[𝓝 t] fun s => s ^ 3 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    have hval : 3 * t ^ 2 = 3 * t * |t| := by rw [abs_of_pos ht]; ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev

lemma abs_cube_le_integral_deriv_1d {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (t : ℝ) :
    |h t| ^ 3 ≤ (3 / 2 : ℝ) * ∫ s : ℝ, h s ^ 2 * |deriv h s| := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max (max R |t|) 0 + 1
  have ht_ge : -M ≤ t := by linarith [le_max_left (max R |t|) 0, le_max_right R |t|, neg_abs_le t]
  have ht_le : t ≤ M := by linarith [le_max_left (max R |t|) 0, le_max_right R |t|, le_abs_self t]
  have hleft : h (-M) = 0 := by
    by_contra hne
    have hball : -M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left (max R |t|) 0, le_max_left R |t|]
  have hright : h M = 0 := by
    by_contra hne
    have hball : M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left (max R |t|) 0, le_max_left R |t|]
  have hd_cube : ∀ s : ℝ, HasDerivAt (fun r => |h r| ^ 3) (3 * h s * |h s| * deriv h s) s := fun s =>
    (hasDerivAt_abs_cube (h s)).comp s (hc.differentiable (by simp) s).hasDerivAt
  have hcont_d : Continuous (fun s => 3 * h s * |h s| * deriv h s) :=
    (((continuous_const.mul hc.continuous).mul hc.continuous.abs).mul (hc.continuous_deriv (by simp)))
  have hcont_abs : Continuous (fun s => 3 * (h s ^ 2 * |deriv h s|)) :=
    continuous_const.mul ((hc.continuous.pow 2).mul (hc.continuous_deriv (by simp)).abs)
  have hpt : ∀ s : ℝ, |3 * h s * |h s| * deriv h s| = 3 * (h s ^ 2 * |deriv h s|) := fun s => by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_abs]
    have : |h s| * |h s| = h s ^ 2 := by rw [← sq, sq_abs]
    linarith [show 3 * |h s| * |h s| * |deriv h s| = 3 * (|h s| * |h s| * |deriv h s|) by ring,
      show |h s| * |h s| * |deriv h s| = h s ^ 2 * |deriv h s| by rw [this]]
  have hL : |h t| ^ 3 ≤ ∫ s in (-M)..t, 3 * (h s ^ 2 * |deriv h s|) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_cube s)
      (hcont_d.intervalIntegrable (-M) t)
    rw [hleft, abs_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero] at hftc
    calc |h t| ^ 3 = |(|h t| ^ 3)| := (abs_of_nonneg (pow_nonneg (abs_nonneg (h t)) 3)).symm
      _ = |∫ s in (-M)..t, 3 * h s * |h s| * deriv h s| := by rw [hftc]
      _ ≤ ∫ s in (-M)..t, |3 * h s * |h s| * deriv h s| :=
            intervalIntegral.abs_integral_le_integral_abs ht_ge
      _ = ∫ s in (-M)..t, 3 * (h s ^ 2 * |deriv h s|) := by simp_rw [hpt]
  have hR' : |h t| ^ 3 ≤ ∫ s in t..M, 3 * (h s ^ 2 * |deriv h s|) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_cube s)
      (hcont_d.intervalIntegrable t M)
    rw [hright, abs_zero, zero_pow (by norm_num : 3 ≠ 0), zero_sub] at hftc
    calc |h t| ^ 3 = |(|h t| ^ 3)| := (abs_of_nonneg (pow_nonneg (abs_nonneg (h t)) 3)).symm
      _ = |-(|h t| ^ 3)| := (abs_neg _).symm
      _ = |∫ s in t..M, 3 * h s * |h s| * deriv h s| := by rw [hftc]
      _ ≤ ∫ s in t..M, |3 * h s * |h s| * deriv h s| :=
            intervalIntegral.abs_integral_le_integral_abs ht_le
      _ = ∫ s in t..M, 3 * (h s ^ 2 * |deriv h s|) := by simp_rw [hpt]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable (μ := volume) (-M) t) (hcont_abs.intervalIntegrable (μ := volume) t M)
  have hint_full : Integrable (fun s => h s ^ 2 * |deriv h s|) volume := by
    have hcs : HasCompactSupport (fun s => h s ^ 2 * |deriv h s|) :=
      HasCompactSupport.of_support_subset_isCompact hs.isCompact fun s hs' =>
        subset_tsupport h fun h0 => hs' (by simp [h0])
    exact ((hc.continuous.pow 2).mul (hc.continuous_deriv (by simp)).abs).integrable_of_hasCompactSupport hcs
  have hle_full : ∫ s in (-M)..M, 3 * (h s ^ 2 * |deriv h s|) ≤ 3 * ∫ s : ℝ, h s ^ 2 * |deriv h s| ∂volume := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact setIntegral_le_integral hint_full (Filter.Eventually.of_forall fun s =>
      mul_nonneg (sq_nonneg _) (abs_nonneg _))
  linarith

lemma pow_four_le_integral_deriv_1d {h : ℝ → ℝ} (hc : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (t : ℝ) :
    h t ^ 4 ≤ 2 * ∫ s : ℝ, |h s| ^ 3 * |deriv h s| := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max (max R |t|) 0 + 1
  have ht_ge : -M ≤ t := by linarith [le_max_left (max R |t|) 0, le_max_right R |t|, neg_abs_le t]
  have ht_le : t ≤ M := by linarith [le_max_left (max R |t|) 0, le_max_right R |t|, le_abs_self t]
  have hleft : h (-M) = 0 := by
    by_contra hne
    have hball : -M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left (max R |t|) 0, le_max_left R |t|]
  have hright : h M = 0 := by
    by_contra hne
    have hball : M ∈ closedBall (0 : ℝ) R := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hball
    linarith [le_max_left (max R |t|) 0, le_max_left R |t|]
  have hd4 : ∀ s : ℝ, HasDerivAt (fun r => h r ^ 4) (4 * h s ^ 3 * deriv h s) s := fun s => by
    have h1 := (hc.differentiable (by simp) s).hasDerivAt.fun_pow 4
    simpa [mul_assoc] using h1
  have hcont_d : Continuous (fun s => 4 * h s ^ 3 * deriv h s) :=
    (continuous_const.mul (hc.continuous.pow 3)).mul (hc.continuous_deriv (by simp))
  have hcont_abs : Continuous (fun s => 4 * (|h s| ^ 3 * |deriv h s|)) :=
    continuous_const.mul ((hc.continuous.abs.pow 3).mul (hc.continuous_deriv (by simp)).abs)
  have hpt : ∀ s : ℝ, |4 * h s ^ 3 * deriv h s| = 4 * (|h s| ^ 3 * |deriv h s|) := fun s => by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow]; ring
  have hnn4 : 0 ≤ h t ^ 4 := by positivity
  have hL : h t ^ 4 ≤ ∫ s in (-M)..t, 4 * (|h s| ^ 3 * |deriv h s|) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd4 s)
      (hcont_d.intervalIntegrable (-M) t)
    rw [hleft, zero_pow (by norm_num : 4 ≠ 0), sub_zero] at hftc
    calc h t ^ 4 = |∫ s in (-M)..t, 4 * h s ^ 3 * deriv h s| := by rw [hftc, abs_of_nonneg hnn4]
      _ ≤ ∫ s in (-M)..t, |4 * h s ^ 3 * deriv h s| := intervalIntegral.abs_integral_le_integral_abs ht_ge
      _ = ∫ s in (-M)..t, 4 * (|h s| ^ 3 * |deriv h s|) := by simp_rw [hpt]
  have hR' : h t ^ 4 ≤ ∫ s in t..M, 4 * (|h s| ^ 3 * |deriv h s|) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd4 s)
      (hcont_d.intervalIntegrable t M)
    rw [hright, zero_pow (by norm_num : 4 ≠ 0), zero_sub] at hftc
    calc h t ^ 4 = |-(h t ^ 4)| := by rw [abs_neg, abs_of_nonneg hnn4]
      _ = |∫ s in t..M, 4 * h s ^ 3 * deriv h s| := by rw [hftc]
      _ ≤ ∫ s in t..M, |4 * h s ^ 3 * deriv h s| := intervalIntegral.abs_integral_le_integral_abs ht_le
      _ = ∫ s in t..M, 4 * (|h s| ^ 3 * |deriv h s|) := by simp_rw [hpt]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable (μ := volume) (-M) t) (hcont_abs.intervalIntegrable (μ := volume) t M)
  have hint_full : Integrable (fun s => |h s| ^ 3 * |deriv h s|) volume := by
    have hcs : HasCompactSupport (fun s => |h s| ^ 3 * |deriv h s|) :=
      HasCompactSupport.of_support_subset_isCompact hs.isCompact fun s hs' =>
        subset_tsupport h fun h0 => hs' (by simp [h0])
    exact ((hc.continuous.abs.pow 3).mul (hc.continuous_deriv (by simp)).abs).integrable_of_hasCompactSupport hcs
  have hle_full : ∫ s in (-M)..M, 4 * (|h s| ^ 3 * |deriv h s|) ≤ 4 * ∫ s : ℝ, |h s| ^ 3 * |deriv h s| ∂volume := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact setIntegral_le_integral hint_full (Filter.Eventually.of_forall fun s =>
      mul_nonneg (pow_nonneg (abs_nonneg _) 3) (abs_nonneg _))
  linarith

-- Compact-support box / slice helpers for sharp 3D Sobolev

private lemma cs_box_integrable {R : ℝ} {F : ℝ × (ℝ × ℝ) → ℝ} (hFc : Continuous F)
    (hFv : ∀ a b c, R < |a| ∨ R < |b| ∨ R < |c| → F (a, (b, c)) = 0) :
    Integrable F (volume.prod (volume.prod volume)) := by
  refine hFc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -max R 0) (b := max R 0)).prod
      ((isCompact_Icc (a := -max R 0) (b := max R 0)).prod
        (isCompact_Icc (a := -max R 0) (b := max R 0)))) fun ⟨a, b, c⟩ hne => ?_
  by_contra hnot
  refine hne (hFv a b c ?_)
  by_contra hle; push Not at hle
  exact hnot ⟨abs_le.mp (hle.1.trans (le_max_left R 0)),
    abs_le.mp (hle.2.1.trans (le_max_left R 0)),
    abs_le.mp (hle.2.2.trans (le_max_left R 0))⟩

private lemma cs_slice2_integrable {R : ℝ} {F : ℝ × ℝ → ℝ} (hFc : Continuous F)
    (hFv : ∀ a b, R < |a| ∨ R < |b| → F (a, b) = 0) :
    Integrable F (volume.prod volume) := by
  refine hFc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -max R 0) (b := max R 0)).prod
      (isCompact_Icc (a := -max R 0) (b := max R 0))) fun ⟨a, b⟩ hne => ?_
  by_contra hnot
  refine hne (hFv a b ?_)
  by_contra hle; push Not at hle
  exact hnot ⟨abs_le.mp (hle.1.trans (le_max_left R 0)), abs_le.mp (hle.2.trans (le_max_left R 0))⟩

private lemma cs_vanish_of_ball {g : E3 → ℝ} {R : ℝ} (hR : tsupport g ⊆ closedBall (0 : E3) R)
    (a b c : ℝ) (h : R < |a| ∨ R < |b| ∨ R < |c|) : g (mk3 a b c) = 0 := by
  by_contra hne
  have hmem : mk3 a b c ∈ closedBall (0 : E3) R := hR (subset_tsupport g hne)
  rw [mem_closedBall, dist_zero_right] at hmem
  rcases h with ha | hb | hc
  · have : |a| ≤ ‖mk3 a b c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mk3 a b c) 0
    linarith
  · have : |b| ≤ ‖mk3 a b c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mk3 a b c) 1
    linarith
  · have : |c| ≤ ‖mk3 a b c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mk3 a b c) 2
    linarith

private lemma cs_pderiv_vanish_of_ball {g : E3 → ℝ} {R : ℝ} (hR : tsupport g ⊆ closedBall (0 : E3) R)
    (i : Fin 3) (a b c : ℝ) (h : R < |a| ∨ R < |b| ∨ R < |c|) : pderiv i g (mk3 a b c) = 0 := by
  by_contra hne
  have hts : mk3 a b c ∈ tsupport g := by
    by_contra hnot
    have hz : g =ᶠ[𝓝 (mk3 a b c)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact hne (by simp [pderiv, hz.fderiv_eq])
  have hmem : mk3 a b c ∈ closedBall (0 : E3) R := hR hts
  rw [mem_closedBall, dist_zero_right] at hmem
  rcases h with ha | hb | hc
  · have : |a| ≤ ‖mk3 a b c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mk3 a b c) 0
    linarith
  · have : |b| ≤ ‖mk3 a b c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mk3 a b c) 1
    linarith
  · have : |c| ≤ ‖mk3 a b c‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mk3 a b c) 2
    linarith

private lemma sobolev_L6_G4_slice {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) {R : ℝ}
    (hR : tsupport g ⊆ closedBall (0 : E3) R) (c : ℝ) :
    ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 4 ∂(volume.prod volume) ≤
      2 * Real.sqrt (∫ x : E3, g x ^ 6) * Real.sqrt (∫ x : E3, pderiv 2 g x ^ 2) := by
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p => g (prod3Equiv p)
  let D2 : ℝ × (ℝ × ℝ) → ℝ := fun p => pderiv 2 g (prod3Equiv p)
  have hG_cont : Continuous G := hg.continuous.comp continuous_prod3Equiv
  have hD2_cont : Continuous D2 := (contDiff_pderiv (n := 0) hg 2).continuous.comp continuous_prod3Equiv
  have hpt4 : ∀ a b : ℝ, g (mk3 a b c) ^ 4 ≤ 2 * ∫ w : ℝ, |g (mk3 a b w)| ^ 3 * |pderiv 2 g (mk3 a b w)| ∂volume := fun a b => by
    have hstep : ∀ w : ℝ, mk3 a b w = mk3 a b 0 + w • e 2 := fun w => by
      ext j; fin_cases j <;> simp [mk3, e]
    have hc : ContDiff ℝ 1 (fun w : ℝ => g (mk3 a b w)) := hg.comp (by
      have heq : (fun w : ℝ => mk3 a b w) = fun w => mk3 a b 0 + w • e 2 := funext hstep
      change ContDiff ℝ 1 (fun w : ℝ => mk3 a b w)
      rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
    have hcs' : HasCompactSupport (fun w : ℝ => g (mk3 a b w)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 0) (b := max R 0)) fun w hne => by
        by_contra hnot; refine hne (cs_vanish_of_ball hR a b w (Or.inr (Or.inr ?_)))
        by_contra hle; push Not at hle; exact hnot (abs_le.mp (hle.trans (le_max_left R 0)))
    have hd : ∀ w, deriv (fun r : ℝ => g (mk3 a b r)) w = pderiv 2 g (mk3 a b w) := fun w => by
      have hfd := hasDerivAt_line_pderiv (x := mk3 a b 0) (i := 2) (t := w)
        (hg.differentiable (by simp) (mk3 a b 0 + w • e 2))
      have hcon : (fun r : ℝ => g (mk3 a b 0 + r • e 2)) = fun r => g (mk3 a b r) := by
        ext r; rw [← hstep r]
      rw [hcon, ← hstep w] at hfd; exact hfd.deriv
    simpa [hd] using pow_four_le_integral_deriv_1d hc hcs' c
  have hint_lhs : Integrable (fun q : ℝ × ℝ => g (mk3 q.1 q.2 c) ^ 4) (volume.prod volume) :=
    cs_slice2_integrable ((hG_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 4)
      (fun a b h => by rw [cs_vanish_of_ball hR a b c (h.imp id Or.inl)]; ring)
  have hint_3d : Integrable (fun p : ℝ × (ℝ × ℝ) => |G p| ^ 3 * |D2 p|)
      (volume.prod (volume.prod volume)) :=
    cs_box_integrable ((hG_cont.abs.pow 3).mul hD2_cont.abs)
      (fun a b c' h => by change |g (mk3 a b c')| ^ 3 * |pderiv 2 g (mk3 a b c')| = 0; rw [cs_vanish_of_ball hR a b c' h]; simp)
  let eAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have heAssoc : MeasurePreserving eAssoc ((volume.prod volume).prod volume)
      (volume.prod (volume.prod volume)) :=
    MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)
  have hint_assoc : Integrable (fun r : (ℝ × ℝ) × ℝ => |G (eAssoc r)| ^ 3 * |D2 (eAssoc r)|)
      ((volume.prod volume).prod volume) :=
    (heAssoc.integrable_comp_emb eAssoc.measurableEmbedding).mpr hint_3d
  have hint_rhs : Integrable (fun q : ℝ × ℝ => 2 * ∫ w : ℝ, |g (mk3 q.1 q.2 w)| ^ 3 * |pderiv 2 g (mk3 q.1 q.2 w)| ∂volume)
      (volume.prod volume) := hint_assoc.integral_prod_left.const_mul 2
  have hstep1 : ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 4 ∂(volume.prod volume) ≤
      2 * ∫ p : ℝ × (ℝ × ℝ), |G p| ^ 3 * |D2 p| ∂(volume.prod (volume.prod volume)) := by
    calc ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 4 ∂(volume.prod volume)
        ≤ ∫ q : ℝ × ℝ, (2 * ∫ w : ℝ, |g (mk3 q.1 q.2 w)| ^ 3 * |pderiv 2 g (mk3 q.1 q.2 w)| ∂volume) ∂(volume.prod volume) :=
          integral_mono hint_lhs hint_rhs fun ⟨a, b⟩ => hpt4 a b
      _ = 2 * ∫ q : ℝ × ℝ, (∫ w : ℝ, |G (eAssoc (q, w))| ^ 3 * |D2 (eAssoc (q, w))| ∂volume) ∂(volume.prod volume) := by
          rw [integral_const_mul]; rfl
      _ = 2 * ∫ r : (ℝ × ℝ) × ℝ, |G (eAssoc r)| ^ 3 * |D2 (eAssoc r)| ∂((volume.prod volume).prod volume) := by
          rw [← MeasureTheory.integral_prod _ hint_assoc]
      _ = 2 * ∫ p : ℝ × (ℝ × ℝ), |G p| ^ 3 * |D2 p| ∂(volume.prod (volume.prod volume)) := by
          rw [heAssoc.integral_comp eAssoc.measurableEmbedding (fun p => |G p| ^ 3 * |D2 p|)]
  have hpow6 : (fun p => (|G p| ^ 3) ^ 2) = fun p => G p ^ 6 := by
    ext p; rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
  have hcs_3d := integral_abs_mul_le_sqrt (μ := volume.prod (volume.prod volume))
    (f := fun p => |G p| ^ 3) (g := D2)
    (hG_cont.abs.pow 3).aestronglyMeasurable hD2_cont.aestronglyMeasurable
    (by rw [hpow6]; exact cs_box_integrable (hG_cont.pow 6) (fun a b c' h => by change g (mk3 a b c') ^ 6 = 0; rw [cs_vanish_of_ball hR a b c' h]; ring))
    (cs_box_integrable (hD2_cont.pow 2) (fun a b c' h => by change pderiv 2 g (mk3 a b c') ^ 2 = 0; rw [cs_pderiv_vanish_of_ball hR 2 a b c' h]; ring))
  have habs3 : (fun p => |(|G p| ^ 3)| * |D2 p|) = fun p => |G p| ^ 3 * |D2 p| := by
    ext p; rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  have hI6_eq : ∫ x : E3, g x ^ 6 = ∫ p : ℝ × (ℝ × ℝ), G p ^ 6 ∂(volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integral_comp prod3Equiv.measurableEmbedding (fun x => g x ^ 6)).symm
  have hJ2_eq : ∫ x : E3, pderiv 2 g x ^ 2 = ∫ p : ℝ × (ℝ × ℝ), D2 p ^ 2 ∂(volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integral_comp prod3Equiv.measurableEmbedding (fun x => pderiv 2 g x ^ 2)).symm
  rw [habs3, hpow6, ← hI6_eq, ← hJ2_eq] at hcs_3d
  linarith

private lemma sobolev_L6_slice6 {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) {R : ℝ}
    (hR : tsupport g ⊆ closedBall (0 : E3) R) (c : ℝ) :
    ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 6 ∂(volume.prod volume) ≤
      (9 / 2 : ℝ) * Real.sqrt (∫ x : E3, g x ^ 6) * Real.sqrt (∫ x : E3, pderiv 2 g x ^ 2) *
        (Real.sqrt (∫ q : ℝ × ℝ, pderiv 0 g (mk3 q.1 q.2 c) ^ 2 ∂(volume.prod volume)) *
         Real.sqrt (∫ q : ℝ × ℝ, pderiv 1 g (mk3 q.1 q.2 c) ^ 2 ∂(volume.prod volume))) := by
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p => g (prod3Equiv p)
  let D0 : ℝ × (ℝ × ℝ) → ℝ := fun p => pderiv 0 g (prod3Equiv p)
  let D1 : ℝ × (ℝ × ℝ) → ℝ := fun p => pderiv 1 g (prod3Equiv p)
  have hG_cont : Continuous G := hg.continuous.comp continuous_prod3Equiv
  have hD0_cont : Continuous D0 := (contDiff_pderiv (n := 0) hg 0).continuous.comp continuous_prod3Equiv
  have hD1_cont : Continuous D1 := (contDiff_pderiv (n := 0) hg 1).continuous.comp continuous_prod3Equiv
  let B0 : ℝ → ℝ := fun b => (3 / 2 : ℝ) * ∫ u : ℝ, g (mk3 u b c) ^ 2 * |pderiv 0 g (mk3 u b c)| ∂volume
  let B1 : ℝ → ℝ := fun a => (3 / 2 : ℝ) * ∫ v : ℝ, g (mk3 a v c) ^ 2 * |pderiv 1 g (mk3 a v c)| ∂volume
  have hB0_ge : ∀ a b : ℝ, |g (mk3 a b c)| ^ 3 ≤ B0 b := fun a b => by
    have hstep : ∀ u : ℝ, mk3 u b c = mk3 0 b c + u • e 0 := fun u => by
      ext j; fin_cases j <;> simp [mk3, e]
    have hc : ContDiff ℝ 1 (fun u : ℝ => g (mk3 u b c)) := hg.comp (by
      have heq : (fun u : ℝ => mk3 u b c) = fun u => mk3 0 b c + u • e 0 := funext hstep
      rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
    have hcs' : HasCompactSupport (fun u : ℝ => g (mk3 u b c)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 0) (b := max R 0)) fun u hne => by
        by_contra hnot; refine hne (cs_vanish_of_ball hR u b c (Or.inl ?_))
        by_contra hle; push Not at hle; exact hnot (abs_le.mp (hle.trans (le_max_left R 0)))
    have hd : ∀ u, deriv (fun r : ℝ => g (mk3 r b c)) u = pderiv 0 g (mk3 u b c) := fun u => by
      have hfd := hasDerivAt_line_pderiv (x := mk3 0 b c) (i := 0) (t := u)
        (hg.differentiable (by simp) (mk3 0 b c + u • e 0))
      have hcon : (fun r : ℝ => g (mk3 0 b c + r • e 0)) = fun r => g (mk3 r b c) := by
        ext r; rw [← hstep r]
      rw [hcon, ← hstep u] at hfd; exact hfd.deriv
    simpa [B0, hd] using abs_cube_le_integral_deriv_1d hc hcs' a
  have hB1_ge : ∀ a b : ℝ, |g (mk3 a b c)| ^ 3 ≤ B1 a := fun a b => by
    have hstep : ∀ v : ℝ, mk3 a v c = mk3 a 0 c + v • e 1 := fun v => by
      ext j; fin_cases j <;> simp [mk3, e]
    have hc : ContDiff ℝ 1 (fun v : ℝ => g (mk3 a v c)) := hg.comp (by
      have heq : (fun v : ℝ => mk3 a v c) = fun v => mk3 a 0 c + v • e 1 := funext hstep
      rw [heq]; exact contDiff_const.add (contDiff_id.smul contDiff_const))
    have hcs' : HasCompactSupport (fun v : ℝ => g (mk3 a v c)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -max R 0) (b := max R 0)) fun v hne => by
        by_contra hnot; refine hne (cs_vanish_of_ball hR a v c (Or.inr (Or.inl ?_)))
        by_contra hle; push Not at hle; exact hnot (abs_le.mp (hle.trans (le_max_left R 0)))
    have hd : ∀ v, deriv (fun r : ℝ => g (mk3 a r c)) v = pderiv 1 g (mk3 a v c) := fun v => by
      have hfd := hasDerivAt_line_pderiv (x := mk3 a 0 c) (i := 1) (t := v)
        (hg.differentiable (by simp) (mk3 a 0 c + v • e 1))
      have hcon : (fun r : ℝ => g (mk3 a 0 c + r • e 1)) = fun r => g (mk3 a r c) := by
        ext r; rw [← hstep r]
      rw [hcon, ← hstep v] at hfd; exact hfd.deriv
    simpa [B1, hd] using abs_cube_le_integral_deriv_1d hc hcs' b
  have hG6_le : ∀ a b : ℝ, g (mk3 a b c) ^ 6 ≤ B1 a * B0 b := fun a b => by
    have h1 := hB1_ge a b
    have h2 := hB0_ge a b
    have heq : g (mk3 a b c) ^ 6 = |g (mk3 a b c)| ^ 3 * |g (mk3 a b c)| ^ 3 := by
      have hsq : |g (mk3 a b c)| ^ 2 = g (mk3 a b c) ^ 2 := sq_abs _
      calc g (mk3 a b c) ^ 6 = (g (mk3 a b c) ^ 2) ^ 3 := by ring
        _ = (|g (mk3 a b c)| ^ 2) ^ 3 := by rw [← hsq]
        _ = |g (mk3 a b c)| ^ 3 * |g (mk3 a b c)| ^ 3 := by ring
    rw [heq]
    exact mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) 3) (le_trans (pow_nonneg (abs_nonneg _) 3) h1)
  have hG2_D0_int : Integrable (fun q : ℝ × ℝ => g (mk3 q.1 q.2 c) ^ 2 * |pderiv 0 g (mk3 q.1 q.2 c)|)
      (volume.prod volume) :=
    cs_slice2_integrable (((hG_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 2).mul
      (hD0_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).abs)
      (fun a b h => by rw [cs_vanish_of_ball hR a b c (h.imp id Or.inl)]; simp)
  have hG2_D1_int : Integrable (fun q : ℝ × ℝ => g (mk3 q.1 q.2 c) ^ 2 * |pderiv 1 g (mk3 q.1 q.2 c)|)
      (volume.prod volume) :=
    cs_slice2_integrable (((hG_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 2).mul
      (hD1_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).abs)
      (fun a b h => by rw [cs_vanish_of_ball hR a b c (h.imp id Or.inl)]; simp)
  have hB0_int : Integrable B0 volume := (hG2_D0_int.integral_prod_right).const_mul (3 / 2 : ℝ)
  have hB1_int : Integrable B1 volume := (hG2_D1_int.integral_prod_left).const_mul (3 / 2 : ℝ)
  have hG6_int : Integrable (fun q : ℝ × ℝ => g (mk3 q.1 q.2 c) ^ 6) (volume.prod volume) :=
    cs_slice2_integrable ((hG_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 6)
      (fun a b h => by rw [cs_vanish_of_ball hR a b c (h.imp id Or.inl)]; ring)
  have hstepA : ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 6 ∂(volume.prod volume) ≤ (∫ a : ℝ, B1 a) * (∫ b : ℝ, B0 b) := by
    calc ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 6 ∂(volume.prod volume)
        ≤ ∫ q : ℝ × ℝ, B1 q.1 * B0 q.2 ∂(volume.prod volume) :=
          integral_mono hG6_int (hB1_int.mul_prod hB0_int) fun ⟨a, b⟩ => hG6_le a b
      _ = (∫ a : ℝ, B1 a) * (∫ b : ℝ, B0 b) := integral_prod_mul B1 B0
  have hIntB0 : ∫ b : ℝ, B0 b = (3 / 2 : ℝ) * ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 2 * |pderiv 0 g (mk3 q.1 q.2 c)| ∂(volume.prod volume) := by
    dsimp only [B0]; rw [integral_const_mul, ← MeasureTheory.integral_prod_symm _ hG2_D0_int]
  have hIntB1 : ∫ a : ℝ, B1 a = (3 / 2 : ℝ) * ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 2 * |pderiv 1 g (mk3 q.1 q.2 c)| ∂(volume.prod volume) := by
    dsimp only [B1]; rw [integral_const_mul, ← MeasureTheory.integral_prod _ hG2_D1_int]
  have hpow4 : (fun q : ℝ × ℝ => (g (mk3 q.1 q.2 c) ^ 2) ^ 2) = fun q => g (mk3 q.1 q.2 c) ^ 4 := by
    ext q; ring
  have hG4_int : Integrable (fun q : ℝ × ℝ => (g (mk3 q.1 q.2 c) ^ 2) ^ 2) (volume.prod volume) := by
    rw [hpow4]
    exact cs_slice2_integrable ((hG_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 4)
      (fun a b h => by rw [cs_vanish_of_ball hR a b c (h.imp id Or.inl)]; ring)
  have hD0_2d : Integrable (fun q : ℝ × ℝ => pderiv 0 g (mk3 q.1 q.2 c) ^ 2) (volume.prod volume) :=
    cs_slice2_integrable ((hD0_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 2)
      (fun a b h => by rw [cs_pderiv_vanish_of_ball hR 0 a b c (h.imp id Or.inl)]; ring)
  have hD1_2d : Integrable (fun q : ℝ × ℝ => pderiv 1 g (mk3 q.1 q.2 c) ^ 2) (volume.prod volume) :=
    cs_slice2_integrable ((hD1_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 2)
      (fun a b h => by rw [cs_pderiv_vanish_of_ball hR 1 a b c (h.imp id Or.inl)]; ring)
  have hcs0 := integral_abs_mul_le_sqrt (μ := volume.prod volume)
    (f := fun q : ℝ × ℝ => g (mk3 q.1 q.2 c) ^ 2) (g := fun q : ℝ × ℝ => pderiv 0 g (mk3 q.1 q.2 c))
    ((hG_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 2).aestronglyMeasurable
    (hD0_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).aestronglyMeasurable
    hG4_int hD0_2d
  have hcs1 := integral_abs_mul_le_sqrt (μ := volume.prod volume)
    (f := fun q : ℝ × ℝ => g (mk3 q.1 q.2 c) ^ 2) (g := fun q : ℝ × ℝ => pderiv 1 g (mk3 q.1 q.2 c))
    ((hG_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 2).aestronglyMeasurable
    (hD1_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).aestronglyMeasurable
    hG4_int hD1_2d
  have habs2 : ∀ (i : Fin 3), (fun q : ℝ × ℝ => |g (mk3 q.1 q.2 c) ^ 2| * |pderiv i g (mk3 q.1 q.2 c)|) =
      fun q => g (mk3 q.1 q.2 c) ^ 2 * |pderiv i g (mk3 q.1 q.2 c)| := fun i => by
    ext q; rw [abs_of_nonneg (sq_nonneg _)]
  rw [habs2 0, hpow4] at hcs0
  rw [habs2 1, hpow4] at hcs1
  set M4 := ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 4 ∂(volume.prod volume)
  set S0c := ∫ q : ℝ × ℝ, pderiv 0 g (mk3 q.1 q.2 c) ^ 2 ∂(volume.prod volume)
  set S1c := ∫ q : ℝ × ℝ, pderiv 1 g (mk3 q.1 q.2 c) ^ 2 ∂(volume.prod volume)
  have hM4_nn : 0 ≤ M4 := integral_nonneg fun _ => by positivity
  have hprod_le : (∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 2 * |pderiv 1 g (mk3 q.1 q.2 c)| ∂(volume.prod volume)) *
      (∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 2 * |pderiv 0 g (mk3 q.1 q.2 c)| ∂(volume.prod volume)) ≤
      M4 * (Real.sqrt S0c * Real.sqrt S1c) := by
    have hnn0 : 0 ≤ ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 2 * |pderiv 0 g (mk3 q.1 q.2 c)| ∂(volume.prod volume) :=
      integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
    have hm := mul_le_mul hcs1 hcs0 hnn0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hsq : Real.sqrt M4 * Real.sqrt S1c * (Real.sqrt M4 * Real.sqrt S0c) =
        M4 * (Real.sqrt S0c * Real.sqrt S1c) := by
      calc Real.sqrt M4 * Real.sqrt S1c * (Real.sqrt M4 * Real.sqrt S0c)
          = (Real.sqrt M4 * Real.sqrt M4) * (Real.sqrt S0c * Real.sqrt S1c) := by ring
        _ = M4 * (Real.sqrt S0c * Real.sqrt S1c) := by rw [Real.mul_self_sqrt hM4_nn]
    rwa [hsq] at hm
  have hM4_bd := sobolev_L6_G4_slice hg hR c
  have hS_nn : 0 ≤ Real.sqrt S0c * Real.sqrt S1c := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 6 ∂(volume.prod volume)
      ≤ (∫ a : ℝ, B1 a) * (∫ b : ℝ, B0 b) := hstepA
    _ = (9 / 4 : ℝ) * ((∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 2 * |pderiv 1 g (mk3 q.1 q.2 c)| ∂(volume.prod volume)) *
        (∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 2 * |pderiv 0 g (mk3 q.1 q.2 c)| ∂(volume.prod volume))) := by
        rw [hIntB0, hIntB1]; ring
    _ ≤ (9 / 4 : ℝ) * (M4 * (Real.sqrt S0c * Real.sqrt S1c)) := by nlinarith
    _ ≤ (9 / 4 : ℝ) * ((2 * Real.sqrt (∫ x : E3, g x ^ 6) * Real.sqrt (∫ x : E3, pderiv 2 g x ^ 2)) *
        (Real.sqrt S0c * Real.sqrt S1c)) := by nlinarith
    _ = (9 / 2 : ℝ) * Real.sqrt (∫ x : E3, g x ^ 6) * Real.sqrt (∫ x : E3, pderiv 2 g x ^ 2) *
        (Real.sqrt S0c * Real.sqrt S1c) := by ring

-- Sharp 3D Sobolev for C_c^1: integral g^6 <= (3/4) * (integral |grad g|^2)^3

lemma sobolev_L6_compactSupport {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) :
    ∫ x : E3, g x ^ 6 ≤ (3 / 4 : ℝ) * (∫ x : E3, gradSq g x) ^ 3 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : E3)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun p => g (prod3Equiv p)
  let D0 : ℝ × (ℝ × ℝ) → ℝ := fun p => pderiv 0 g (prod3Equiv p)
  let D1 : ℝ × (ℝ × ℝ) → ℝ := fun p => pderiv 1 g (prod3Equiv p)
  have hG_cont : Continuous G := hg.continuous.comp continuous_prod3Equiv
  have hD0_cont : Continuous D0 := (contDiff_pderiv (n := 0) hg 0).continuous.comp continuous_prod3Equiv
  have hD1_cont : Continuous D1 := (contDiff_pderiv (n := 0) hg 1).continuous.comp continuous_prod3Equiv
  set I6 := ∫ x : E3, g x ^ 6
  set J0 := ∫ x : E3, pderiv 0 g x ^ 2
  set J1 := ∫ x : E3, pderiv 1 g x ^ 2
  set J2 := ∫ x : E3, pderiv 2 g x ^ 2
  let S0 : ℝ → ℝ := fun c => ∫ q : ℝ × ℝ, pderiv 0 g (mk3 q.1 q.2 c) ^ 2 ∂(volume.prod volume)
  let S1 : ℝ → ℝ := fun c => ∫ q : ℝ × ℝ, pderiv 1 g (mk3 q.1 q.2 c) ^ 2 ∂(volume.prod volume)
  let eAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  have heAssoc : MeasurePreserving eAssoc ((volume.prod volume).prod volume)
      (volume.prod (volume.prod volume)) :=
    MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)
  have hG6_3d : Integrable (fun p : ℝ × (ℝ × ℝ) => G p ^ 6) (volume.prod (volume.prod volume)) :=
    cs_box_integrable (hG_cont.pow 6) (fun a b c h => by change g (mk3 a b c) ^ 6 = 0; rw [cs_vanish_of_ball hR a b c h]; ring)
  have hD0_3d : Integrable (fun p : ℝ × (ℝ × ℝ) => D0 p ^ 2) (volume.prod (volume.prod volume)) :=
    cs_box_integrable (hD0_cont.pow 2) (fun a b c h => by change pderiv 0 g (mk3 a b c) ^ 2 = 0; rw [cs_pderiv_vanish_of_ball hR 0 a b c h]; ring)
  have hD1_3d : Integrable (fun p : ℝ × (ℝ × ℝ) => D1 p ^ 2) (volume.prod (volume.prod volume)) :=
    cs_box_integrable (hD1_cont.pow 2) (fun a b c h => by change pderiv 1 g (mk3 a b c) ^ 2 = 0; rw [cs_pderiv_vanish_of_ball hR 1 a b c h]; ring)
  have hG6_a : Integrable (fun r : (ℝ × ℝ) × ℝ => G (eAssoc r) ^ 6) ((volume.prod volume).prod volume) :=
    (heAssoc.integrable_comp_emb eAssoc.measurableEmbedding).mpr hG6_3d
  have hD0_a : Integrable (fun r : (ℝ × ℝ) × ℝ => D0 (eAssoc r) ^ 2) ((volume.prod volume).prod volume) :=
    (heAssoc.integrable_comp_emb eAssoc.measurableEmbedding).mpr hD0_3d
  have hD1_a : Integrable (fun r : (ℝ × ℝ) × ℝ => D1 (eAssoc r) ^ 2) ((volume.prod volume).prod volume) :=
    (heAssoc.integrable_comp_emb eAssoc.measurableEmbedding).mpr hD1_3d
  have hS0_int : Integrable S0 volume := hD0_a.integral_prod_right
  have hS1_int : Integrable S1 volume := hD1_a.integral_prod_right
  have hI6_eq : I6 = ∫ p : ℝ × (ℝ × ℝ), G p ^ 6 ∂(volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integral_comp prod3Equiv.measurableEmbedding (fun x => g x ^ 6)).symm
  have hJ0_eq : J0 = ∫ p : ℝ × (ℝ × ℝ), D0 p ^ 2 ∂(volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integral_comp prod3Equiv.measurableEmbedding (fun x => pderiv 0 g x ^ 2)).symm
  have hJ1_eq : J1 = ∫ p : ℝ × (ℝ × ℝ), D1 p ^ 2 ∂(volume.prod (volume.prod volume)) :=
    (prod3Equiv_measurePreserving.integral_comp prod3Equiv.measurableEmbedding (fun x => pderiv 1 g x ^ 2)).symm
  have hS0_sum : ∫ c : ℝ, S0 c = J0 := by
    rw [hJ0_eq, ← heAssoc.integral_comp eAssoc.measurableEmbedding (fun p => D0 p ^ 2),
      MeasureTheory.integral_prod_symm _ hD0_a]; rfl
  have hS1_sum : ∫ c : ℝ, S1 c = J1 := by
    rw [hJ1_eq, ← heAssoc.integral_comp eAssoc.measurableEmbedding (fun p => D1 p ^ 2),
      MeasureTheory.integral_prod_symm _ hD1_a]; rfl
  have hI6_sum : ∫ c : ℝ, (∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 6 ∂(volume.prod volume)) = I6 := by
    rw [hI6_eq, ← heAssoc.integral_comp eAssoc.measurableEmbedding (fun p => G p ^ 6),
      MeasureTheory.integral_prod_symm _ hG6_a]; rfl
  have hS0_nn : ∀ c, 0 ≤ S0 c := fun c => integral_nonneg fun _ => sq_nonneg _
  have hS1_nn : ∀ c, 0 ≤ S1 c := fun c => integral_nonneg fun _ => sq_nonneg _
  have hsqrt_prod_int : Integrable (fun c : ℝ => Real.sqrt (S0 c) * Real.sqrt (S1 c)) volume :=
    integrable_mul_of_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hS0_int.aestronglyMeasurable)
      (Real.continuous_sqrt.comp_aestronglyMeasurable hS1_int.aestronglyMeasurable)
      (hS0_int.congr (Filter.Eventually.of_forall fun c => (Real.sq_sqrt (hS0_nn c)).symm))
      (hS1_int.congr (Filter.Eventually.of_forall fun c => (Real.sq_sqrt (hS1_nn c)).symm))
  have hcs_c := integral_abs_mul_le_sqrt (μ := volume)
    (f := fun c => Real.sqrt (S0 c)) (g := fun c => Real.sqrt (S1 c))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hS0_int.aestronglyMeasurable)
    (Real.continuous_sqrt.comp_aestronglyMeasurable hS1_int.aestronglyMeasurable)
    (hS0_int.congr (Filter.Eventually.of_forall fun c => (Real.sq_sqrt (hS0_nn c)).symm))
    (hS1_int.congr (Filter.Eventually.of_forall fun c => (Real.sq_sqrt (hS1_nn c)).symm))
  have habs_sc : (fun c => |Real.sqrt (S0 c)| * |Real.sqrt (S1 c)|) =
      fun c => Real.sqrt (S0 c) * Real.sqrt (S1 c) := by
    ext c; rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq_s0 : (fun c => Real.sqrt (S0 c) ^ 2) = S0 := funext fun c => Real.sq_sqrt (hS0_nn c)
  have hsq_s1 : (fun c => Real.sqrt (S1 c) ^ 2) = S1 := funext fun c => Real.sq_sqrt (hS1_nn c)
  rw [habs_sc, hsq_s0, hsq_s1, hS0_sum, hS1_sum] at hcs_c
  have hI6_bd : I6 ≤ (9 / 2 : ℝ) * Real.sqrt I6 * Real.sqrt J2 * (Real.sqrt J0 * Real.sqrt J1) := by
    calc I6 = ∫ c : ℝ, (∫ q : ℝ × ℝ, g (mk3 q.1 q.2 c) ^ 6 ∂(volume.prod volume)) := hI6_sum.symm
      _ ≤ ∫ c : ℝ, (9 / 2 : ℝ) * Real.sqrt I6 * Real.sqrt J2 * (Real.sqrt (S0 c) * Real.sqrt (S1 c)) :=
          integral_mono hG6_a.integral_prod_right (hsqrt_prod_int.const_mul _) (fun c => sobolev_L6_slice6 hg hR c)
      _ = (9 / 2 : ℝ) * Real.sqrt I6 * Real.sqrt J2 * ∫ c : ℝ, Real.sqrt (S0 c) * Real.sqrt (S1 c) :=
          integral_const_mul _ _
      _ ≤ (9 / 2 : ℝ) * Real.sqrt I6 * Real.sqrt J2 * (Real.sqrt J0 * Real.sqrt J1) :=
          mul_le_mul_of_nonneg_left hcs_c (by positivity)
  have hI6_nn : 0 ≤ I6 := integral_nonneg fun _ => by positivity
  have hJ0_nn : 0 ≤ J0 := integral_nonneg fun _ => sq_nonneg _
  have hJ1_nn : 0 ≤ J1 := integral_nonneg fun _ => sq_nonneg _
  have hJ2_nn : 0 ≤ J2 := integral_nonneg fun _ => sq_nonneg _
  have hsq_bd : I6 ^ 2 ≤ (81 / 4 : ℝ) * I6 * (J0 * J1 * J2) := by
    have hm := pow_le_pow_left₀ hI6_nn hI6_bd 2
    have hcalc : ((9 / 2 : ℝ) * Real.sqrt I6 * Real.sqrt J2 * (Real.sqrt J0 * Real.sqrt J1)) ^ 2 =
        (81 / 4 : ℝ) * I6 * (J0 * J1 * J2) := by
      calc ((9 / 2 : ℝ) * Real.sqrt I6 * Real.sqrt J2 * (Real.sqrt J0 * Real.sqrt J1)) ^ 2
          = (81 / 4 : ℝ) * (Real.sqrt I6) ^ 2 * ((Real.sqrt J0) ^ 2 * (Real.sqrt J1) ^ 2 * (Real.sqrt J2) ^ 2) := by ring
        _ = (81 / 4 : ℝ) * I6 * (J0 * J1 * J2) := by
            rw [Real.sq_sqrt hI6_nn, Real.sq_sqrt hJ0_nn, Real.sq_sqrt hJ1_nn, Real.sq_sqrt hJ2_nn]
    linarith
  have hI6_le_prod : I6 ≤ (81 / 4 : ℝ) * (J0 * J1 * J2) := by
    by_cases h0 : I6 = 0
    · rw [h0]; positivity
    · have hpos : 0 < I6 := lt_of_le_of_ne hI6_nn (Ne.symm h0)
      nlinarith
  have hamgm : 27 * (J0 * J1 * J2) ≤ (J0 + J1 + J2) ^ 3 := by
    have h1 : 0 ≤ (J0 + J1 + J2) * ((J0 - J1) ^ 2 + (J1 - J2) ^ 2 + (J2 - J0) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ J0 * (J1 - J2) ^ 2 + J1 * (J2 - J0) ^ 2 + J2 * (J0 - J1) ^ 2 := by positivity
    nlinarith
  have hgrad_sum : ∫ x : E3, gradSq g x = J0 + J1 + J2 := by
    have hint_j : ∀ j : Fin 3, Integrable (fun x : E3 => pderiv j g x ^ 2) volume := fun j =>
      ((contDiff_pderiv (n := 0) hg j).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_pderiv hcs j).isCompact fun x hx =>
          subset_tsupport (pderiv j g) fun h0 => hx (by simp [h0]))
    have hsum : (fun x => gradSq g x) = fun x => (pderiv 0 g x ^ 2 + pderiv 1 g x ^ 2) + pderiv 2 g x ^ 2 := by
      ext x; simp [gradSq, Fin.sum_univ_three]
    have hia1 : ∫ x : E3, ((pderiv 0 g x ^ 2 + pderiv 1 g x ^ 2) + pderiv 2 g x ^ 2) =
        (∫ x : E3, (pderiv 0 g x ^ 2 + pderiv 1 g x ^ 2)) + J2 :=
      integral_add ((hint_j 0).add (hint_j 1)) (hint_j 2)
    have hia2 : ∫ x : E3, (pderiv 0 g x ^ 2 + pderiv 1 g x ^ 2) = J0 + J1 :=
      integral_add (hint_j 0) (hint_j 1)
    rw [hsum, hia1, hia2]
  rw [hgrad_sum]
  linarith

-- Extend Sobolev L^6 from C_c^1 to all C^1 ∩ H^1 via smooth cutoff

lemma sobolev_L6_H1 {f : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x => f x ^ 2) volume)
    (hdf2 : ∀ j : Fin 3, Integrable (fun x => pderiv j f x ^ 2) volume) :
    Integrable (fun x => f x ^ 6) volume ∧
      ∫ x : E3, f x ^ 6 ≤ (3 / 4 : ℝ) * (∫ x : E3, gradSq f x) ^ 3 := by
  obtain ⟨Cφ, hCφ_pos, hcut⟩ := exists_smooth_cutoff
  have hG_int : Integrable (fun x => gradSq f x) volume :=
    integrable_finsetSum _ fun j _ => hdf2 j
  set G := ∫ x : E3, gradSq f x
  set F2 := ∫ x : E3, f x ^ 2
  have hG_nn : 0 ≤ G := integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hF2_nn : 0 ≤ F2 := integral_nonneg fun _ => sq_nonneg _
  have hstep : ∀ n : ℕ, ∫⁻ x : E3, ENNReal.ofReal ((if ‖x‖ ≤ (n + 1 : ℝ) then f x ^ 6 else 0)) ≤
      ENNReal.ofReal ((3 / 4 : ℝ) * ((1 + 1 / (n + 1 : ℝ)) * G + (6 * Cφ ^ 2 / (n + 1 : ℝ)) * F2) ^ 3) := fun n => by
    set R : ℝ := (n + 1 : ℝ)
    have hR1 : (1 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hR_pos : (0 : ℝ) < R := by linarith
    obtain ⟨φ, hφ_cd, hφ_cs, hφ01, hφ1, _, hφd⟩ := hcut R hR1
    let g : E3 → ℝ := fun x => φ x * f x
    have hg_cd : ContDiff ℝ 1 g := (hφ_cd.of_le (le_infty 1)).mul hf
    have hg_cs : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx =>
        subset_tsupport φ fun h0 => hx (by simp [g, h0])
    have hsob := sobolev_L6_compactSupport hg_cd hg_cs
    have hpt_grad : ∀ x : E3, gradSq g x ≤
        (1 + 1 / R) * gradSq f x + (6 * Cφ ^ 2 / R) * f x ^ 2 := fun x => by
      have hterm : ∀ j : Fin 3, pderiv j g x ^ 2 ≤
          (1 + 1 / R) * pderiv j f x ^ 2 + (2 * Cφ ^ 2 / R) * f x ^ 2 := fun j => by
        have hpd : pderiv j g x = φ x * pderiv j f x + pderiv j φ x * f x := by
          have := pderiv_mul (hφ_cd.differentiable (by simp) x) (hf.differentiable (by simp) x) j
          change pderiv j (fun y => φ y * f y) x = _
          linarith
        rw [hpd]
        set a := φ x * pderiv j f x
        set b := pderiv j φ x * f x
        have hsplit : (a + b) ^ 2 ≤ (1 + 1 / R) * a ^ 2 + (1 + R) * b ^ 2 := by
          have hsq : 0 ≤ (1 / R) * (a - R * b) ^ 2 := by positivity
          have hid : (1 + 1 / R) * a ^ 2 + (1 + R) * b ^ 2 - (a + b) ^ 2 = (1 / R) * (a - R * b) ^ 2 := by
            field_simp [hR_pos.ne']; ring
          linarith
        have ha2 : a ^ 2 ≤ pderiv j f x ^ 2 := by
          have hφ2 : φ x ^ 2 ≤ 1 := by nlinarith [(hφ01 x).1, (hφ01 x).2]
          nlinarith [sq_nonneg (pderiv j f x), show a ^ 2 = φ x ^ 2 * pderiv j f x ^ 2 by ring]
        have hb2 : b ^ 2 ≤ (Cφ / R) ^ 2 * f x ^ 2 := by
          have h1 : |pderiv j φ x| ≤ Cφ / R := hφd j x
          have h2 : pderiv j φ x ^ 2 ≤ (Cφ / R) ^ 2 := by
            rw [← sq_abs (pderiv j φ x)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          nlinarith [sq_nonneg (f x), show b ^ 2 = pderiv j φ x ^ 2 * f x ^ 2 by ring]
        have hcoeff : (1 + R) * (Cφ / R) ^ 2 ≤ 2 * Cφ ^ 2 / R := by
          rw [div_pow, ← mul_div_assoc]
          have h1 : (1 + R) * Cφ ^ 2 ≤ 2 * R * Cφ ^ 2 := by nlinarith [sq_nonneg Cφ]
          have h2 : (1 + R) * Cφ ^ 2 / R ^ 2 ≤ 2 * R * Cφ ^ 2 / R ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg R)
          have h3 : 2 * R * Cφ ^ 2 / R ^ 2 = 2 * Cφ ^ 2 / R := by field_simp [hR_pos.ne']
          linarith
        have hcoeff1 : (1 + 1 / R) * a ^ 2 ≤ (1 + 1 / R) * pderiv j f x ^ 2 :=
          mul_le_mul_of_nonneg_left ha2 (by positivity)
        have hcoeff2 : (1 + R) * b ^ 2 ≤ (2 * Cφ ^ 2 / R) * f x ^ 2 := by
          calc (1 + R) * b ^ 2 ≤ (1 + R) * ((Cφ / R) ^ 2 * f x ^ 2) :=
                mul_le_mul_of_nonneg_left hb2 (by linarith)
            _ = ((1 + R) * (Cφ / R) ^ 2) * f x ^ 2 := by ring
            _ ≤ (2 * Cφ ^ 2 / R) * f x ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        linarith
      simp only [gradSq, Fin.sum_univ_three]
      have h3 : (2 * Cφ ^ 2 / R) * f x ^ 2 + (2 * Cφ ^ 2 / R) * f x ^ 2 + (2 * Cφ ^ 2 / R) * f x ^ 2 =
          (6 * Cφ ^ 2 / R) * f x ^ 2 := by ring
      linarith [hterm 0, hterm 1, hterm 2, h3]
    have hg_grad_int : Integrable (fun x => gradSq g x) volume :=
      integrable_finsetSum _ fun j _ =>
        ((contDiff_pderiv (n := 0) hg_cd j).continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_pderiv hg_cs j).isCompact fun x hx =>
            subset_tsupport (pderiv j g) fun h0 => hx (by simp [h0]))
    have hgrad_le : ∫ x : E3, gradSq g x ≤ (1 + 1 / R) * G + (6 * Cφ ^ 2 / R) * F2 := by
      have hia : ∫ x : E3, ((1 + 1 / R) * gradSq f x + (6 * Cφ ^ 2 / R) * f x ^ 2) =
          (∫ x : E3, (1 + 1 / R) * gradSq f x) + ∫ x : E3, (6 * Cφ ^ 2 / R) * f x ^ 2 :=
        integral_add (hG_int.const_mul _) (hf2.const_mul _)
      calc ∫ x : E3, gradSq g x
          ≤ ∫ x : E3, ((1 + 1 / R) * gradSq f x + (6 * Cφ ^ 2 / R) * f x ^ 2) :=
            integral_mono hg_grad_int ((hG_int.const_mul _).add (hf2.const_mul _)) hpt_grad
        _ = (1 + 1 / R) * G + (6 * Cφ ^ 2 / R) * F2 := by
            rw [hia, integral_const_mul, integral_const_mul]
    have hgrad_nn : 0 ≤ ∫ x : E3, gradSq g x := integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hg6_le : ∫ x : E3, g x ^ 6 ≤ (3 / 4 : ℝ) * ((1 + 1 / R) * G + (6 * Cφ ^ 2 / R) * F2) ^ 3 :=
      hsob.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgrad_nn hgrad_le 3) (by norm_num))
    have hg6_int : Integrable (fun x => g x ^ 6) volume :=
      (hg_cd.continuous.pow 6).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun x hx =>
          subset_tsupport g fun h0 => hx (by simp [h0]))
    have hlint_g : ∫⁻ x : E3, ENNReal.ofReal (g x ^ 6) = ENNReal.ofReal (∫ x : E3, g x ^ 6) :=
      (ofReal_integral_eq_lintegral_ofReal hg6_int (Filter.Eventually.of_forall fun _ => by positivity)).symm
    calc ∫⁻ x : E3, ENNReal.ofReal (if ‖x‖ ≤ R then f x ^ 6 else 0)
        ≤ ∫⁻ x : E3, ENNReal.ofReal (g x ^ 6) := by
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
          split_ifs with hx
          · simp [g, hφ1 x hx]
          · positivity
      _ = ENNReal.ofReal (∫ x : E3, g x ^ 6) := hlint_g
      _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) * ((1 + 1 / R) * G + (6 * Cφ ^ 2 / R) * F2) ^ 3) :=
          ENNReal.ofReal_le_ofReal hg6_le
  -- Pass to limit by monotone convergence (lintegral_iSup)
  let fn : ℕ → E3 → ℝ≥0∞ := fun n x => ENNReal.ofReal (if ‖x‖ ≤ (n + 1 : ℝ) then f x ^ 6 else 0)
  have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
    ENNReal.measurable_ofReal.comp <| Measurable.ite
      (measurableSet_le continuous_norm.measurable measurable_const) (hf.continuous.pow 6).measurable measurable_const
  have hfn_mono : Monotone fn := fun m n hmn x => by
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with hm hn hn
    · exact le_rfl
    · exfalso; exact hn (hm.trans (by exact_mod_cast Nat.succ_le_succ hmn))
    · positivity
    · exact le_rfl
  have hfn_sup : (fun x => ⨆ n, fn n x) = fun x => ENNReal.ofReal (f x ^ 6) := by
    ext x
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (by split_ifs <;> [exact le_rfl; positivity])) ?_
    refine le_iSup_of_le (Nat.ceil ‖x‖) ?_
    have hle : ‖x‖ ≤ (Nat.ceil ‖x‖ + 1 : ℝ) := by linarith [Nat.le_ceil ‖x‖]
    simp [fn, hle]
  have hlint_le : ∫⁻ x : E3, ENNReal.ofReal (f x ^ 6) ≤ ENNReal.ofReal ((3 / 4 : ℝ) * G ^ 3) := by
    rw [← hfn_sup, lintegral_iSup hfn_meas hfn_mono]
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((3 / 4 : ℝ) *
        ((1 + 1 / (n + 1 : ℝ)) * G + (6 * Cφ ^ 2 / (n + 1 : ℝ)) * F2) ^ 3))
        atTop (𝓝 (ENNReal.ofReal ((3 / 4 : ℝ) * G ^ 3))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ => 6 * Cφ ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h3 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) * G + (6 * Cφ ^ 2 / ((n : ℝ) + 1)) * F2)
          atTop (𝓝 G) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add h1).mul_const G).add (h2.mul_const F2)
      exact (h3.pow 3).const_mul (3 / 4 : ℝ)
    refine iSup_le fun m => ?_
    have hev : ∀ n ≥ m, ∫⁻ x, fn m x ≤ ENNReal.ofReal ((3 / 4 : ℝ) *
        ((1 + 1 / (n + 1 : ℝ)) * G + (6 * Cφ ^ 2 / (n + 1 : ℝ)) * F2) ^ 3) := fun n hn =>
      (lintegral_mono (hfn_mono hn)).trans (hstep n)
    exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨m, hev⟩)
  have hf6_int : Integrable (fun x => f x ^ 6) volume := by
    refine ⟨(hf.continuous.pow 6).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x => ‖f x ^ 6‖ₑ) = fun x => ENNReal.ofReal (f x ^ 6) := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hf6_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity)
    hf6_int.aestronglyMeasurable]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

-- Elementary 3-factor Holder inequalities (3,3,3) and (2,3,6) + Vector Sobolev

lemma holder_3_3_3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c : α → ℝ}
    (ha_m : AEStronglyMeasurable a μ) (hb_m : AEStronglyMeasurable b μ) (hc_m : AEStronglyMeasurable c μ)
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x) (hc_nn : ∀ x, 0 ≤ c x)
    (ha3 : Integrable (fun x => a x ^ 3) μ)
    (hb3 : Integrable (fun x => b x ^ 3) μ)
    (hc3 : Integrable (fun x => c x ^ 3) μ) :
    Integrable (fun x => a x * b x * c x) μ ∧
      (∫ x, a x * b x * c x ∂μ) ^ 3 ≤ (∫ x, a x ^ 3 ∂μ) * (∫ x, b x ^ 3 ∂μ) * (∫ x, c x ^ 3 ∂μ) := by
  have hyoung : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
    intro x y z hx hy hz
    have h1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hint : Integrable (fun x => a x * b x * c x) μ := by
    refine (((ha3.add hb3).add hc3).div_const 3).mono' ((ha_m.mul hb_m).mul hc_m)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ha_nn x) (hb_nn x)) (hc_nn x))]
    exact hyoung _ _ _ (ha_nn x) (hb_nn x) (hc_nn x)
  refine ⟨hint, ?_⟩
  set A := ∫ x, a x ^ 3 ∂μ
  set B := ∫ x, b x ^ 3 ∂μ
  set C := ∫ x, c x ^ 3 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun x => pow_nonneg (ha_nn x) 3
  have hB_nn : 0 ≤ B := integral_nonneg fun x => pow_nonneg (hb_nn x) 3
  have hC_nn : 0 ≤ C := integral_nonneg fun x => pow_nonneg (hc_nn x) 3
  by_cases h0 : A = 0 ∨ B = 0 ∨ C = 0
  · have hzero : ∫ x, a x * b x * c x ∂μ = 0 := by
      rcases h0 with hA | hB | hC
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (ha_nn x) 3) ha3).mp hA
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        have hax : a x = 0 := eq_zero_of_pow_eq_zero hx
        simp [hax]
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (hb_nn x) 3) hb3).mp hB
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        have hbx : b x = 0 := eq_zero_of_pow_eq_zero hx
        simp [hbx]
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (hc_nn x) 3) hc3).mp hC
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        have hcx : c x = 0 := eq_zero_of_pow_eq_zero hx
        simp [hcx]
    rw [hzero, zero_pow (by norm_num : 3 ≠ 0)]; positivity
  · push Not at h0
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm h0.1)
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm h0.2.1)
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm h0.2.2)
    set α := A ^ ((1 : ℝ) / 3)
    set β := B ^ ((1 : ℝ) / 3)
    set γ := C ^ ((1 : ℝ) / 3)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hA_pos _
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hB_pos _
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hC_pos _
    have hα3 : α ^ 3 = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num
    have hβ3 : β ^ 3 = B := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
    have hγ3 : γ ^ 3 = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]; norm_num
    have hpt : ∀ x, a x * b x * c x / (α * β * γ) ≤
        ((a x ^ 3 / A) + (b x ^ 3 / B) + (c x ^ 3 / C)) / 3 := fun x => by
      have h := hyoung (a x / α) (b x / β) (c x / γ)
        (div_nonneg (ha_nn x) hα_pos.le) (div_nonneg (hb_nn x) hβ_pos.le) (div_nonneg (hc_nn x) hγ_pos.le)
      rw [div_pow, div_pow, div_pow, hα3, hβ3, hγ3] at h
      calc a x * b x * c x / (α * β * γ) = (a x / α) * (b x / β) * (c x / γ) := by ring
        _ ≤ _ := h
    have hle1 : (∫ x, a x * b x * c x ∂μ) / (α * β * γ) ≤ 1 := by
      have hadd12 : Integrable (fun x => a x ^ 3 / A + b x ^ 3 / B) μ := (ha3.div_const A).add (hb3.div_const B)
      have hadd123 : Integrable (fun x => (a x ^ 3 / A + b x ^ 3 / B) + c x ^ 3 / C) μ := hadd12.add (hc3.div_const C)
      have h1 := integral_mono (hint.div_const _) (hadd123.div_const 3) hpt
      have hia1 : ∫ x, ((a x ^ 3 / A + b x ^ 3 / B) + c x ^ 3 / C) ∂μ =
          (∫ x, (a x ^ 3 / A + b x ^ 3 / B) ∂μ) + ∫ x, c x ^ 3 / C ∂μ :=
        integral_add hadd12 (hc3.div_const C)
      have hia2 : ∫ x, (a x ^ 3 / A + b x ^ 3 / B) ∂μ =
          (∫ x, a x ^ 3 / A ∂μ) + ∫ x, b x ^ 3 / B ∂μ :=
        integral_add (ha3.div_const A) (hb3.div_const B)
      rw [integral_div, integral_div, hia1, hia2, integral_div, integral_div, integral_div,
        div_self hA_pos.ne', div_self hB_pos.ne', div_self hC_pos.ne'] at h1
      linarith
    have hle2 : ∫ x, a x * b x * c x ∂μ ≤ α * β * γ := (div_le_one (by positivity)).mp hle1
    have hnn_int : 0 ≤ ∫ x, a x * b x * c x ∂μ :=
      integral_nonneg fun x => mul_nonneg (mul_nonneg (ha_nn x) (hb_nn x)) (hc_nn x)
    calc (∫ x, a x * b x * c x ∂μ) ^ 3 ≤ (α * β * γ) ^ 3 := pow_le_pow_left₀ hnn_int hle2 3
      _ = α ^ 3 * β ^ 3 * γ ^ 3 := by ring
      _ = A * B * C := by rw [hα3, hβ3, hγ3]

lemma holder_2_3_6 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b c : α → ℝ}
    (ha_m : AEStronglyMeasurable a μ) (hb_m : AEStronglyMeasurable b μ) (hc_m : AEStronglyMeasurable c μ)
    (ha_nn : ∀ x, 0 ≤ a x) (hb_nn : ∀ x, 0 ≤ b x) (hc_nn : ∀ x, 0 ≤ c x)
    (ha2 : Integrable (fun x => a x ^ 2) μ)
    (hb3 : Integrable (fun x => b x ^ 3) μ)
    (hc6 : Integrable (fun x => c x ^ 6) μ) :
    Integrable (fun x => a x * b x * c x) μ ∧
      (∫ x, a x * b x * c x ∂μ) ^ 6 ≤
        (∫ x, a x ^ 2 ∂μ) ^ 3 * (∫ x, b x ^ 3 ∂μ) ^ 2 * (∫ x, c x ^ 6 ∂μ) := by
  have hyoung : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x * y * z ≤ x ^ 2 / 2 + y ^ 3 / 3 + z ^ 6 / 6 := by
    intro x y z hx hy hz
    have h1 : 0 ≤ (x - y * z) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (y - z ^ 2) ^ 2 * (2 * y + z ^ 2) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith
  have hint : Integrable (fun x => a x * b x * c x) μ := by
    refine (((ha2.div_const 2).add (hb3.div_const 3)).add (hc6.div_const 6)).mono'
      ((ha_m.mul hb_m).mul hc_m) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (ha_nn x) (hb_nn x)) (hc_nn x))]
    exact hyoung _ _ _ (ha_nn x) (hb_nn x) (hc_nn x)
  refine ⟨hint, ?_⟩
  set A := ∫ x, a x ^ 2 ∂μ
  set B := ∫ x, b x ^ 3 ∂μ
  set C := ∫ x, c x ^ 6 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun x => pow_nonneg (hb_nn x) 3
  have hC_nn : 0 ≤ C := integral_nonneg fun x => by positivity
  by_cases h0 : A = 0 ∨ B = 0 ∨ C = 0
  · have hzero : ∫ x, a x * b x * c x ∂μ = 0 := by
      rcases h0 with hA | hB | hC
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) ha2).mp hA
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        have hax : a x = 0 := eq_zero_of_pow_eq_zero hx
        simp [hax]
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (hb_nn x) 3) hb3).mp hB
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        have hbx : b x = 0 := eq_zero_of_pow_eq_zero hx
        simp [hbx]
      · have hae := (integral_eq_zero_iff_of_nonneg (fun x => pow_nonneg (hc_nn x) 6) hc6).mp hC
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        have hcx : c x = 0 := eq_zero_of_pow_eq_zero hx
        simp [hcx]
    rw [hzero, zero_pow (by norm_num : 6 ≠ 0)]; positivity
  · push Not at h0
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm h0.1)
    have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm h0.2.1)
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm h0.2.2)
    set α := A ^ ((1 : ℝ) / 2)
    set β := B ^ ((1 : ℝ) / 3)
    set γ := C ^ ((1 : ℝ) / 6)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos hA_pos _
    have hβ_pos : 0 < β := Real.rpow_pos_of_pos hB_pos _
    have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hC_pos _
    have hα2 : α ^ 2 = A := by rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num
    have hβ3 : β ^ 3 = B := by rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
    have hγ6 : γ ^ 6 = C := by rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]; norm_num
    have hpt : ∀ x, a x * b x * c x / (α * β * γ) ≤
        (a x ^ 2 / A) / 2 + (b x ^ 3 / B) / 3 + (c x ^ 6 / C) / 6 := fun x => by
      have h := hyoung (a x / α) (b x / β) (c x / γ)
        (div_nonneg (ha_nn x) hα_pos.le) (div_nonneg (hb_nn x) hβ_pos.le) (div_nonneg (hc_nn x) hγ_pos.le)
      rw [div_pow, div_pow, div_pow, hα2, hβ3, hγ6] at h
      calc a x * b x * c x / (α * β * γ) = (a x / α) * (b x / β) * (c x / γ) := by ring
        _ ≤ _ := h
    have hle1 : (∫ x, a x * b x * c x ∂μ) / (α * β * γ) ≤ 1 := by
      have hadd12 : Integrable (fun x => a x ^ 2 / A / 2 + b x ^ 3 / B / 3) μ :=
        ((ha2.div_const A).div_const 2).add ((hb3.div_const B).div_const 3)
      have hadd123 : Integrable (fun x => (a x ^ 2 / A / 2 + b x ^ 3 / B / 3) + c x ^ 6 / C / 6) μ :=
        hadd12.add ((hc6.div_const C).div_const 6)
      have h1 := integral_mono (hint.div_const _) hadd123 hpt
      have hia1 : ∫ x, ((a x ^ 2 / A / 2 + b x ^ 3 / B / 3) + c x ^ 6 / C / 6) ∂μ =
          (∫ x, (a x ^ 2 / A / 2 + b x ^ 3 / B / 3) ∂μ) + ∫ x, c x ^ 6 / C / 6 ∂μ :=
        integral_add hadd12 ((hc6.div_const C).div_const 6)
      have hia2 : ∫ x, (a x ^ 2 / A / 2 + b x ^ 3 / B / 3) ∂μ =
          (∫ x, a x ^ 2 / A / 2 ∂μ) + ∫ x, b x ^ 3 / B / 3 ∂μ :=
        integral_add ((ha2.div_const A).div_const 2) ((hb3.div_const B).div_const 3)
      rw [integral_div, hia1, hia2, integral_div, integral_div, integral_div, integral_div, integral_div, integral_div,
        div_self hA_pos.ne', div_self hB_pos.ne', div_self hC_pos.ne'] at h1
      linarith
    have hle2 : ∫ x, a x * b x * c x ∂μ ≤ α * β * γ := (div_le_one (by positivity)).mp hle1
    have hnn_int : 0 ≤ ∫ x, a x * b x * c x ∂μ :=
      integral_nonneg fun x => mul_nonneg (mul_nonneg (ha_nn x) (hb_nn x)) (hc_nn x)
    calc (∫ x, a x * b x * c x ∂μ) ^ 6 ≤ (α * β * γ) ^ 6 := pow_le_pow_left₀ hnn_int hle2 6
      _ = (α ^ 2) ^ 3 * (β ^ 3) ^ 2 * γ ^ 6 := by ring
      _ = A ^ 3 * B ^ 2 * C := by rw [hα2, hβ3, hγ6]

lemma sobolev_L6_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ}
    (hf : ∀ α ∈ s, ContDiff ℝ 1 (f α))
    (hf2 : ∀ α ∈ s, Integrable (fun x => f α x ^ 2) volume)
    (hdf2 : ∀ α ∈ s, ∀ j : Fin 3, Integrable (fun x => pderiv j (f α) x ^ 2) volume) :
    Integrable (fun x => (∑ α ∈ s, f α x ^ 2) ^ 3) volume ∧
      ∫ x : E3, (∑ α ∈ s, f α x ^ 2) ^ 3 ≤
        (3 / 4 : ℝ) * (∑ α ∈ s, ∫ x : E3, gradSq (f α) x) ^ 3 := by
  have hsob : ∀ α ∈ s, Integrable (fun x => f α x ^ 6) volume ∧
      ∫ x : E3, f α x ^ 6 ≤ (3 / 4 : ℝ) * (∫ x : E3, gradSq (f α) x) ^ 3 := fun α hα =>
    sobolev_L6_H1 (hf α hα) (hf2 α hα) (hdf2 α hα)
  have hterm : ∀ α ∈ s, ∀ β ∈ s, ∀ γ ∈ s,
      Integrable (fun x => f α x ^ 2 * f β x ^ 2 * f γ x ^ 2) volume ∧
      ∫ x : E3, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2 ≤
        (3 / 4 : ℝ) * ((∫ x : E3, gradSq (f α) x) * (∫ x : E3, gradSq (f β) x) *
          (∫ x : E3, gradSq (f γ) x)) := fun α hα β hβ γ hγ => by
    have hpow6 : ∀ δ ∈ s, (fun x => (f δ x ^ 2) ^ 3) = fun x => f δ x ^ 6 := fun _ _ => by ext x; ring
    have h3 := holder_3_3_3 (μ := volume)
      (a := fun x => f α x ^ 2) (b := fun x => f β x ^ 2) (c := fun x => f γ x ^ 2)
      ((hf α hα).continuous.pow 2).aestronglyMeasurable
      ((hf β hβ).continuous.pow 2).aestronglyMeasurable
      ((hf γ hγ).continuous.pow 2).aestronglyMeasurable
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (by rw [hpow6 α hα]; exact (hsob α hα).1)
      (by rw [hpow6 β hβ]; exact (hsob β hβ).1)
      (by rw [hpow6 γ hγ]; exact (hsob γ hγ).1)
    refine ⟨h3.1, ?_⟩
    rw [hpow6 α hα, hpow6 β hβ, hpow6 γ hγ] at h3
    set Gα := ∫ x : E3, gradSq (f α) x
    set Gβ := ∫ x : E3, gradSq (f β) x
    set Gγ := ∫ x : E3, gradSq (f γ) x
    have hG_nn : ∀ δ ∈ s, 0 ≤ ∫ x : E3, gradSq (f δ) x := fun _ _ =>
      integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hI_nn : ∀ δ ∈ s, 0 ≤ ∫ x : E3, f δ x ^ 6 := fun _ _ => integral_nonneg fun _ => by positivity
    have hcub : (∫ x : E3, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2) ^ 3 ≤
        ((3 / 4 : ℝ) * (Gα * Gβ * Gγ)) ^ 3 := by
      calc (∫ x : E3, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2) ^ 3
          ≤ (∫ x, f α x ^ 6) * (∫ x, f β x ^ 6) * (∫ x, f γ x ^ 6) := h3.2
        _ ≤ ((3 / 4 : ℝ) * Gα ^ 3) * ((3 / 4 : ℝ) * Gβ ^ 3) * ((3 / 4 : ℝ) * Gγ ^ 3) := by
            have h1 := mul_le_mul (hsob α hα).2 (hsob β hβ).2 (hI_nn β hβ) (by have := hG_nn α hα; positivity)
            exact mul_le_mul h1 (hsob γ hγ).2 (hI_nn γ hγ) (by have := hG_nn α hα; have := hG_nn β hβ; positivity)
        _ = ((3 / 4 : ℝ) * (Gα * Gβ * Gγ)) ^ 3 := by ring
    have hnnL : 0 ≤ ∫ x : E3, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2 :=
      integral_nonneg fun _ => by positivity
    have hnnR : 0 ≤ (3 / 4 : ℝ) * (Gα * Gβ * Gγ) := by
      have := hG_nn α hα; have := hG_nn β hβ; have := hG_nn γ hγ; positivity
    by_contra hgt; push Not at hgt
    have hlt : ((3 / 4 : ℝ) * (Gα * Gβ * Gγ)) ^ 3 < (∫ x : E3, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hgt hnnR (by norm_num)
    linarith
  have hexp : ∀ x : E3, (∑ α ∈ s, f α x ^ 2) ^ 3 =
      ∑ α ∈ s, ∑ β ∈ s, ∑ γ ∈ s, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2 := fun x => by
    rw [pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hint_sum : Integrable (fun x => ∑ α ∈ s, ∑ β ∈ s, ∑ γ ∈ s, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2) volume :=
    integrable_finsetSum s fun α hα => integrable_finsetSum s fun β hβ =>
      integrable_finsetSum s fun γ hγ => (hterm α hα β hβ γ hγ).1
  refine ⟨hint_sum.congr (Filter.Eventually.of_forall fun x => (hexp x).symm), ?_⟩
  simp_rw [hexp]
  rw [integral_finsetSum s fun α hα => integrable_finsetSum s fun β hβ =>
    integrable_finsetSum s fun γ hγ => (hterm α hα β hβ γ hγ).1]
  have hstep1 : ∑ α ∈ s, ∫ x : E3, ∑ β ∈ s, ∑ γ ∈ s, f α x ^ 2 * f β x ^ 2 * f γ x ^ 2 ≤
      ∑ α ∈ s, ∑ β ∈ s, ∑ γ ∈ s, (3 / 4 : ℝ) * ((∫ x : E3, gradSq (f α) x) *
        (∫ x : E3, gradSq (f β) x) * (∫ x : E3, gradSq (f γ) x)) := by
    refine Finset.sum_le_sum fun α hα => ?_
    rw [integral_finsetSum s fun β hβ => integrable_finsetSum s fun γ hγ => (hterm α hα β hβ γ hγ).1]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [integral_finsetSum s fun γ hγ => (hterm α hα β hβ γ hγ).1]
    exact Finset.sum_le_sum fun γ hγ => (hterm α hα β hβ γ hγ).2
  refine hstep1.trans_eq ?_
  rw [pow_three]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]

-- =========================================================================
-- MODULE 3: 6-Line Cube-Averaging 3D Agmon Inequality f(x)^2 <= 16 sqrt(G * H)
-- =========================================================================

def cubeR (R : ℝ) : Set E3 := {z : E3 | ∀ i : Fin 3, z i ∈ Icc 0 R}

lemma cube_avg_abs_le_sqrt_grad {f : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hf2 : Integrable (fun x => f x ^ 2) volume)
    (hdf2 : ∀ j : Fin 3, Integrable (fun x => pderiv j f x ^ 2) volume)
    (x : E3) {R : ℝ} (hR : 0 < R) :
    ∫ z in cubeR R, |f (x + z)| ≤ R ^ 2 * Real.sqrt R * Real.sqrt (∫ y : E3, gradSq f y) := by
  have hsob := sobolev_L6_H1 hf hf2 hdf2
  set G := ∫ y : E3, gradSq f y
  have hG_nn : 0 ≤ G := integral_nonneg fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpre : prod3Equiv ⁻¹' cubeR R = Icc 0 R ×ˢ (Icc 0 R ×ˢ Icc 0 R) := by
    ext ⟨a, b, c⟩
    simp only [mem_preimage, mem_prod, cubeR, mem_ofPred_eq, prod3Equiv]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨ha, hb, hc⟩ i; fin_cases i <;> assumption
  have hmeas_cube : MeasurableSet (cubeR R) := by
    have : cubeR R = ⋂ i : Fin 3, {z : E3 | z i ∈ Icc 0 R} := by ext z; simp [cubeR]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable measurableSet_Icc
  have hvol : (volume (cubeR R)).toReal = R ^ 3 := by
    have h1 := prod3Equiv_measurePreserving.measure_preimage hmeas_cube.nullMeasurableSet
    rw [← h1, hpre, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le]
    ring
  have hvol_lt_top : volume (cubeR R) < ⊤ := by
    have h1 := prod3Equiv_measurePreserving.measure_preimage hmeas_cube.nullMeasurableSet
    rw [← h1, hpre, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hcomp_cube : IsCompact (cubeR R) := by
    have : cubeR R = prod3Equiv '' (Icc 0 R ×ˢ (Icc 0 R ×ˢ Icc 0 R)) := by
      rw [← hpre, prod3Equiv.surjective.image_preimage]
    rw [this]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_prod3Equiv
  have hcont_f : Continuous (fun z : E3 => f (x + z)) := hf.continuous.comp (continuous_const.add continuous_id)
  have hint6 : IntegrableOn (fun z : E3 => f (x + z) ^ 6) (cubeR R) volume :=
    (hcont_f.pow 6).continuousOn.integrableOn_compact hcomp_cube
  have hint2 : IntegrableOn (fun z : E3 => f (x + z) ^ 2) (cubeR R) volume :=
    (hcont_f.pow 2).continuousOn.integrableOn_compact hcomp_cube
  have : IsFiniteMeasure (volume.restrict (cubeR R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt_top⟩
  have hconst_int : Integrable (fun _ : E3 => (1 : ℝ)) (volume.restrict (cubeR R)) := integrable_const 1
  -- Cauchy-Schwarz on cube: (∫ |f|)^2 <= R^3 * ∫ f^2
  have hcs1 := integral_mul_sq_le (μ := volume.restrict (cubeR R))
    (f := fun z => |f (x + z)|) (g := fun _ => (1 : ℝ))
    hcont_f.abs.aestronglyMeasurable aestronglyMeasurable_const
    (hint2.congr (Filter.Eventually.of_forall fun _ => (sq_abs _).symm))
    (hconst_int.congr (Filter.Eventually.of_forall fun _ => by norm_num))
  simp only [mul_one, sq_abs, one_pow, integral_const, MeasurableSet.univ, Measure.restrict_apply,
    univ_inter, smul_eq_mul, Measure.real_def, hvol] at hcs1
  -- Jensen on cube: (∫ f^2)^3 <= (R^3)^2 * ∫ f^6 via holder_3_3_3(f^2, 1, 1)
  have hjens := holder_3_3_3 (μ := volume.restrict (cubeR R))
    (a := fun z => f (x + z) ^ 2) (b := fun _ => (1 : ℝ)) (c := fun _ => (1 : ℝ))
    (hcont_f.pow 2).aestronglyMeasurable aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ => sq_nonneg _) (fun _ => zero_le_one) (fun _ => zero_le_one)
    (hint6.congr (Filter.Eventually.of_forall fun _ => by ring))
    (hconst_int.congr (Filter.Eventually.of_forall fun _ => by norm_num))
    (hconst_int.congr (Filter.Eventually.of_forall fun _ => by norm_num))
  simp only [mul_one, one_pow, ← pow_mul, integral_const, MeasurableSet.univ, Measure.restrict_apply,
    univ_inter, smul_eq_mul, Measure.real_def, hvol] at hjens
  -- Bound ∫_{cube} f(x+z)^6 <= ∫_{R^3} f^6 <= (3/4) G^3 <= G^3
  have hf6_shift : Integrable (fun z : E3 => f (x + z) ^ 6) volume := by
    have heq : (fun z : E3 => f (x + z) ^ 6) = (fun y => f y ^ 6) ∘ (fun z => x + z) := rfl
    rw [heq]
    exact (measurePreserving_add_left volume x).integrable_comp_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding |>.mpr hsob.1
  have hcube_le_full : ∫ z in cubeR R, f (x + z) ^ 6 ≤ G ^ 3 := by
    calc ∫ z in cubeR R, f (x + z) ^ 6
        ≤ ∫ z : E3, f (x + z) ^ 6 :=
          setIntegral_le_integral hf6_shift (Filter.Eventually.of_forall fun _ => by positivity)
      _ = ∫ y : E3, f y ^ 6 := by
          have heq : (fun z : E3 => f (x + z) ^ 6) = (fun y => f y ^ 6) ∘ (fun z => x + z) := rfl
          rw [heq]
          exact (measurePreserving_add_left volume x).integral_comp
            (MeasurableEquiv.addLeft x).measurableEmbedding (fun y => f y ^ 6)
      _ ≤ (3 / 4 : ℝ) * G ^ 3 := hsob.2
      _ ≤ G ^ 3 := by nlinarith [pow_nonneg hG_nn 3]
  -- Combine into 6th power
  set I1 := ∫ z in cubeR R, |f (x + z)|
  set I2 := ∫ z in cubeR R, f (x + z) ^ 2
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => abs_nonneg _
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => sq_nonneg _
  have hpow6 : I1 ^ 6 ≤ (R ^ 2 * Real.sqrt R * Real.sqrt G) ^ 6 := by
    calc I1 ^ 6 = (I1 ^ 2) ^ 3 := by ring
      _ ≤ (I2 * R ^ 3) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) (by linarith [hcs1]) 3
      _ = I2 ^ 3 * R ^ 9 := by ring
      _ ≤ ((∫ z in cubeR R, f (x + z) ^ 6) * R ^ 3 * R ^ 3) * R ^ 9 :=
          mul_le_mul_of_nonneg_right hjens.2 (by positivity)
      _ ≤ (G ^ 3 * R ^ 3 * R ^ 3) * R ^ 9 := by nlinarith [pow_pos hR 15]
      _ = R ^ 15 * G ^ 3 := by ring
      _ = (R ^ 2 * Real.sqrt R * Real.sqrt G) ^ 6 := by
          calc R ^ 15 * G ^ 3 = R ^ 12 * ((Real.sqrt R) ^ 2) ^ 3 * ((Real.sqrt G) ^ 2) ^ 3 := by
                rw [Real.sq_sqrt hR.le, Real.sq_sqrt hG_nn]; ring
            _ = (R ^ 2 * Real.sqrt R * Real.sqrt G) ^ 6 := by ring
  by_contra hgt; push Not at hgt
  have hlt : (R ^ 2 * Real.sqrt R * Real.sqrt G) ^ 6 < I1 ^ 6 :=
    pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
  linarith

private lemma agmon_R_est {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf2 : Integrable (fun x => f x ^ 2) volume)
    (h1 : ∀ i, Integrable (fun x => pderiv i f x ^ 2) volume)
    (h2 : ∀ i j, Integrable (fun x => pderiv i (pderiv j f) x ^ 2) volume)
    (h3 : ∀ i j k, Integrable (fun x => pderiv i (pderiv j (pderiv k f)) x ^ 2) volume)
    (x : E3) {R : ℝ} (hR : 0 < R) :
    |f x| ≤ Real.sqrt (∫ y : E3, gradSq f y) / Real.sqrt R +
      4 * Real.sqrt R * Real.sqrt (∫ y : E3, lapScalar f y ^ 2) := by
  set G := ∫ y : E3, gradSq f y
  set H := ∫ y : E3, lapScalar f y ^ 2
  have hG_nn : 0 ≤ G := integral_nonneg fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hH_nn : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hhess : (∑ j : Fin 3, ∫ y : E3, gradSq (pderiv j f) y) = H := by
    have hsum : ∀ j : Fin 3, ∫ y : E3, gradSq (pderiv j f) y =
        ∑ k : Fin 3, ∫ y : E3, pderiv k (pderiv j f) y ^ 2 := fun j =>
      integral_finsetSum _ fun k _ => h2 k j
    simp_rw [hsum]
    rw [Finset.sum_comm]
    exact integral_hessian_eq_lapScalar_sq hf h1 h2 h3
  have hsum_sqrt : ∑ j : Fin 3, Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) ≤ 2 * Real.sqrt H := by
    have ha : ∀ j : Fin 3, 0 ≤ ∫ y : E3, gradSq (pderiv j f) y := fun j =>
      integral_nonneg fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
    set s0 := Real.sqrt (∫ y : E3, gradSq (pderiv 0 f) y)
    set s1 := Real.sqrt (∫ y : E3, gradSq (pderiv 1 f) y)
    set s2 := Real.sqrt (∫ y : E3, gradSq (pderiv 2 f) y)
    have hsq_sum : s0 ^ 2 + s1 ^ 2 + s2 ^ 2 = H := by
      rw [Real.sq_sqrt (ha 0), Real.sq_sqrt (ha 1), Real.sq_sqrt (ha 2), ← hhess, Fin.sum_univ_three]
    have hcs : (s0 + s1 + s2) ^ 2 ≤ 4 * H := by
      have : 0 ≤ (s0 - s1) ^ 2 + (s1 - s2) ^ 2 + (s2 - s0) ^ 2 := by positivity
      nlinarith
    rw [Fin.sum_univ_three]
    have hnn : 0 ≤ s0 + s1 + s2 := by positivity
    nlinarith [Real.sq_sqrt hH_nn, Real.sqrt_nonneg H]
  have hpt : ∀ z ∈ cubeR R,
      |f x| ≤ |f (x + z)| + R * ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)| := fun z hz => by
    have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => f (x + r • z))
        (∑ j : Fin 3, z j * pderiv j f (x + s • z)) s := fun s => by
      have h1' : HasDerivAt (fun r : ℝ => x + r • z) z s := by
        simpa using ((hasDerivAt_id s).smul_const z).const_add x
      have h2' := (hf.differentiable (by simp) (x + s • z)).hasFDerivAt.comp_hasDerivAt s h1'
      refine h2'.congr_deriv ?_
      change fderiv ℝ f (x + s • z) z = ∑ j : Fin 3, z j * pderiv j f (x + s • z)
      conv_lhs => arg 2; rw [e3_eq_sum z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; rfl
    have hcont_line : Continuous (fun s : ℝ => ∑ j : Fin 3, z j * pderiv j f (x + s • z)) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul
        ((contDiff_pderiv_infty hf j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hline s)
      (hcont_line.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero] at hftc
    have hfx : f x = f (x + z) - ∫ s in (0 : ℝ)..1, ∑ j : Fin 3, z j * pderiv j f (x + s • z) := by
      linarith
    have htri : |f x| ≤ |f (x + z)| + |∫ s in (0 : ℝ)..1, ∑ j : Fin 3, z j * pderiv j f (x + s • z)| := by
      rw [hfx]; exact abs_sub _ _
    have hint_j : ∀ j : Fin 3, IntervalIntegrable (fun s : ℝ => |pderiv j f (x + s • z)|) volume 0 1 := fun j =>
      ((contDiff_pderiv_infty hf j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).abs.intervalIntegrable 0 1
    have hcont_Rsum : Continuous (fun s : ℝ => ∑ j : Fin 3, R * |pderiv j f (x + s • z)|) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul
        ((contDiff_pderiv_infty hf j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).abs
    have habs_int : |∫ s in (0 : ℝ)..1, ∑ j : Fin 3, z j * pderiv j f (x + s • z)| ≤
        R * ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)| := by
      calc |∫ s in (0 : ℝ)..1, ∑ j : Fin 3, z j * pderiv j f (x + s • z)|
          ≤ ∫ s in (0 : ℝ)..1, |∑ j : Fin 3, z j * pderiv j f (x + s • z)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ s in (0 : ℝ)..1, ∑ j : Fin 3, R * |pderiv j f (x + s • z)| := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hcont_line.abs.intervalIntegrable 0 1)
              (hcont_Rsum.intervalIntegrable 0 1) fun s _ => ?_
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (hz j).1]
            exact mul_le_mul_of_nonneg_right (hz j).2 (abs_nonneg _)
        _ = ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, R * |pderiv j f (x + s • z)| :=
            intervalIntegral.integral_finsetSum fun j _ => (hint_j j).const_mul R
        _ = R * ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)| := by
            simp_rw [intervalIntegral.integral_const_mul, Finset.mul_sum]
    linarith
  have hpre : prod3Equiv ⁻¹' cubeR R = Icc 0 R ×ˢ (Icc 0 R ×ˢ Icc 0 R) := by
    ext ⟨a, b, c⟩
    simp only [mem_preimage, mem_prod, cubeR, mem_ofPred_eq, prod3Equiv]
    exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨ha, hb, hc⟩ i => by fin_cases i <;> assumption⟩
  have hcomp_cube : IsCompact (cubeR R) := by
    have : cubeR R = prod3Equiv '' (Icc 0 R ×ˢ (Icc 0 R ×ˢ Icc 0 R)) := by
      rw [← hpre, prod3Equiv.surjective.image_preimage]
    rw [this]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_prod3Equiv
  have hmeas_cube : MeasurableSet (cubeR R) := hcomp_cube.measurableSet
  have hvol_lt_top : volume (cubeR R) < ⊤ := by
    rw [← prod3Equiv_measurePreserving.measure_preimage hmeas_cube.nullMeasurableSet, hpre,
      Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict (cubeR R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt_top⟩
  have hvol : (volume (cubeR R)).toReal = R ^ 3 := by
    rw [← prod3Equiv_measurePreserving.measure_preimage hmeas_cube.nullMeasurableSet, hpre,
      Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR.le]
    ring
  have hswap : ∀ j : Fin 3,
      ∫ z in cubeR R, (∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|) =
        ∫ s in (0 : ℝ)..1, (∫ z in cubeR R, |pderiv j f (x + s • z)|) := fun j => by
    have hcont_2 : Continuous (fun q : E3 × ℝ => |pderiv j f (x + q.2 • q.1)|) :=
      ((contDiff_pderiv_infty hf j).continuous.comp
        (continuous_const.add (continuous_snd.smul continuous_fst))).abs
    have hint_prod : Integrable (fun q : E3 × ℝ => |pderiv j f (x + q.2 • q.1)|)
        ((volume.restrict (cubeR R)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (hcont_2.continuousOn.integrableOn_compact (hcomp_cube.prod isCompact_Icc)).mono_set
        (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (MeasureTheory.integral_prod _ hint_prod).symm.trans
      (MeasureTheory.integral_prod_symm _ hint_prod)
  have hscale_slice : ∀ (j : Fin 3) (s : ℝ), 0 < s →
      ∫ z in cubeR R, |pderiv j f (x + s • z)| ≤
        R ^ 2 * Real.sqrt R / Real.sqrt s * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) := fun j s hs => by
    have hpre_s : (fun z : E3 => s • z) ⁻¹' cubeR (s * R) = cubeR R := by
      ext z; simp only [mem_preimage, cubeR, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
      refine forall_congr' fun i => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · exact ⟨nonneg_of_mul_nonneg_right h1 hs, le_of_mul_le_mul_left h2 hs⟩
      · exact ⟨mul_nonneg hs.le h1, mul_le_mul_of_nonneg_left h2 hs.le⟩
    have hjac : ∫ z in cubeR R, |pderiv j f (x + s • z)| =
        s⁻¹ ^ 3 * ∫ w in cubeR (s * R), |pderiv j f (x + w)| := by
      have hcomp_smul : ∫ z : E3, (cubeR (s * R)).indicator (fun w => |pderiv j f (x + w)|) (s • z) =
          s⁻¹ ^ 3 * ∫ w : E3, (cubeR (s * R)).indicator (fun w => |pderiv j f (x + w)|) w := by
        have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E3)
          ((cubeR (s * R)).indicator (fun w => |pderiv j f (x + w)|)) s (hR := hs.le)
        simpa [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow] using h
      have hmeas_sR : MeasurableSet (cubeR (s * R)) := by
        have : cubeR (s * R) = ⋂ i : Fin 3, {z : E3 | z i ∈ Icc 0 (s * R)} := by ext z; simp [cubeR]
        rw [this]
        exact MeasurableSet.iInter fun i =>
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable measurableSet_Icc
      rw [← integral_indicator hmeas_cube, ← integral_indicator hmeas_sR]
      have hind : (fun z : E3 => (cubeR R).indicator (fun z => |pderiv j f (x + s • z)|) z) =
          fun z => (cubeR (s * R)).indicator (fun w => |pderiv j f (x + w)|) (s • z) := by
        ext z; by_cases hz : z ∈ cubeR R
        · have hsz : s • z ∈ cubeR (s * R) := by rwa [← hpre_s] at hz
          simp [hz, hsz]
        · have hsz : s • z ∉ cubeR (s * R) := by rwa [← hpre_s] at hz
          simp [hz, hsz]
      rw [hind, hcomp_smul]
    rw [hjac]
    have hbd := cube_avg_abs_le_sqrt_grad ((contDiff_pderiv_infty hf j).of_le (le_infty 1))
      (h1 j) (fun k => h2 k j) x (mul_pos hs hR)
    calc s⁻¹ ^ 3 * ∫ w in cubeR (s * R), |pderiv j f (x + w)|
        ≤ s⁻¹ ^ 3 * ((s * R) ^ 2 * Real.sqrt (s * R) * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = R ^ 2 * Real.sqrt R / Real.sqrt s * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) := by
          rw [Real.sqrt_mul hs.le]
          have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
          have hrat : s⁻¹ ^ 3 * ((s * R) ^ 2 * (Real.sqrt s * Real.sqrt R)) = R ^ 2 * Real.sqrt R / Real.sqrt s := by
            have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
            field_simp [hs.ne', hsq_ne]
            nlinarith [hsq]
          calc s⁻¹ ^ 3 * ((s * R) ^ 2 * (Real.sqrt s * Real.sqrt R) * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y))
              = (s⁻¹ ^ 3 * ((s * R) ^ 2 * (Real.sqrt s * Real.sqrt R))) * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) := by ring
            _ = R ^ 2 * Real.sqrt R / Real.sqrt s * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) := by rw [hrat]
  have hint_s : ∀ j : Fin 3,
      ∫ s in (0 : ℝ)..1, (∫ z in cubeR R, |pderiv j f (x + s • z)|) ≤
        2 * R ^ 2 * Real.sqrt R * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) := fun j => by
    let q : ℝ → ℝ := fun s => ∫ z in cubeR R, |pderiv j f (x + s • z)|
    have hq_cont : Continuous q := by
      have hcont2 : Continuous (fun p : ℝ × E3 => |pderiv j f (x + p.1 • p.2)|) :=
        ((contDiff_pderiv_infty hf j).continuous.comp
          (continuous_const.add (continuous_fst.smul continuous_snd))).abs
      refine continuous_iff_continuousAt.mpr fun s₀ => ?_
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).prod hcomp_cube).exists_bound_of_continuousOn hcont2.continuousOn
      refine continuousAt_of_dominated (bound := fun _ : E3 => M)
        (Filter.Eventually.of_forall fun s =>
          (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ?_ (integrable_const M)
        (Filter.Eventually.of_forall fun z =>
          (hcont2.comp (continuous_id.prodMk continuous_const)).continuousAt)
      filter_upwards [Icc_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1)] with s hs
      filter_upwards [ae_restrict_mem hmeas_cube] with z hz
      exact hM (s, z) ⟨hs, hz⟩
    set K := R ^ 2 * Real.sqrt R * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y)
    have hdelta : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∫ s in δ..1, q s ≤ 2 * K := fun δ hδ0 hδ1 => by
      have hderiv : ∀ s ∈ uIcc δ 1, HasDerivAt (fun r => 2 * K * Real.sqrt r) (K / Real.sqrt s) s := fun s hs => by
        rw [Set.uIcc_of_le hδ1] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
        have h1 := (Real.hasDerivAt_sqrt hs_pos.ne').const_mul (2 * K)
        refine h1.congr_deriv ?_; field_simp [(Real.sqrt_pos.mpr hs_pos).ne']
      have hcont_rhs : ContinuousOn (fun s => K / Real.sqrt s) (uIcc δ 1) := by
        rw [Set.uIcc_of_le hδ1]
        exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun s hs =>
          (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ0 hs.1)).ne'
      calc ∫ s in δ..1, q s
          ≤ ∫ s in δ..1, K / Real.sqrt s := by
            refine intervalIntegral.integral_mono_on hδ1 (hq_cont.intervalIntegrable δ 1)
              (hcont_rhs.intervalIntegrable) fun s hs => ?_
            have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs.1
            have h := hscale_slice j s hs_pos
            dsimp only [q, K]
            have hrw : R ^ 2 * Real.sqrt R / Real.sqrt s * Real.sqrt (∫ y, gradSq (pderiv j f) y) =
                R ^ 2 * Real.sqrt R * Real.sqrt (∫ y, gradSq (pderiv j f) y) / Real.sqrt s := by ring
            linarith
        _ = 2 * K * Real.sqrt 1 - 2 * K * Real.sqrt δ :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs.intervalIntegrable
        _ ≤ 2 * K := by rw [Real.sqrt_one]; nlinarith [Real.sqrt_nonneg δ, show 0 ≤ K by positivity]
    have hlim : Tendsto (fun n : ℕ => ∫ s in (1 / ((n : ℝ) + 2))..1, q s) atTop (𝓝 (∫ s in (0 : ℝ)..1, q s)) := by
      have hcont_int : Continuous (fun a : ℝ => ∫ s in a..1, q s) := by
        have : (fun a : ℝ => ∫ s in a..1, q s) = fun a => -(∫ s in (1 : ℝ)..a, q s) := funext fun a => by
          rw [intervalIntegral.integral_symm]
        rw [this]
        exact (intervalIntegral.continuous_primitive (fun a b => hq_cont.intervalIntegrable a b) 1).neg
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact hcont_int.continuousAt.tendsto.comp h0
    have h2K : 2 * K = 2 * R ^ 2 * Real.sqrt R * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) := by
      dsimp only [K]; ring
    rw [← h2K]
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => hdelta (1 / ((n : ℝ) + 2)) (by positivity)
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)))
  have hcont_f : Continuous (fun z : E3 => |f (x + z)|) :=
    (hf.continuous.comp (continuous_const.add continuous_id)).abs
  have hcont_j_int : ∀ j : Fin 3, Continuous (fun z : E3 => ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|) := fun j => by
    have hcont2 : Continuous (fun p : E3 × ℝ => |pderiv j f (x + p.2 • p.1)|) :=
      ((contDiff_pderiv_infty hf j).continuous.comp
        (continuous_const.add (continuous_snd.smul continuous_fst))).abs
    refine continuous_iff_continuousAt.mpr fun z₀ => ?_
    obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ 1).prod isCompact_Icc).exists_bound_of_continuousOn hcont2.continuousOn
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine continuousAt_of_dominated (bound := fun _ : ℝ => M)
      (Filter.Eventually.of_forall fun z =>
        (hcont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const M)
      (Filter.Eventually.of_forall fun s =>
        (hcont2.comp (continuous_id.prodMk continuous_const)).continuousAt)
    filter_upwards [closedBall_mem_nhds z₀ one_pos] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hM (z, s) ⟨hz, Ioc_subset_Icc_self hs⟩
  have hint_lhs : IntegrableOn (fun _ : E3 => |f x|) (cubeR R) volume := integrable_const |f x|
  have hint_rhs1 : IntegrableOn (fun z : E3 => |f (x + z)|) (cubeR R) volume :=
    hcont_f.continuousOn.integrableOn_compact hcomp_cube
  have hint_rhs2 : ∀ j : Fin 3, IntegrableOn (fun z : E3 => ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|) (cubeR R) volume :=
    fun j => (hcont_j_int j).continuousOn.integrableOn_compact hcomp_cube
  have hint_sum_j : IntegrableOn (fun z : E3 => R * ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|)
      (cubeR R) volume := (integrable_finsetSum _ fun j _ => hint_rhs2 j).const_mul R
  have hint_tot : IntegrableOn (fun z : E3 => |f (x + z)| + R * ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|)
      (cubeR R) volume := hint_rhs1.add hint_sum_j
  have hmain := setIntegral_mono_on hint_lhs hint_tot hmeas_cube hpt
  have hia : ∫ z in cubeR R, (|f (x + z)| + R * ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|) =
      (∫ z in cubeR R, |f (x + z)|) + ∫ z in cubeR R, R * ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)| :=
    integral_add hint_rhs1 hint_sum_j
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol, hia,
    integral_const_mul, integral_finsetSum _ fun j _ => hint_rhs2 j] at hmain
  have hbd1 := cube_avg_abs_le_sqrt_grad (hf.of_le (le_infty 1)) hf2 h1 x hR
  have hbd2 : ∑ j : Fin 3, ∫ z in cubeR R, (∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|) ≤
      4 * R ^ 2 * Real.sqrt R * Real.sqrt H := by
    calc ∑ j : Fin 3, ∫ z in cubeR R, (∫ s in (0 : ℝ)..1, |pderiv j f (x + s • z)|)
        = ∑ j : Fin 3, ∫ s in (0 : ℝ)..1, (∫ z in cubeR R, |pderiv j f (x + s • z)|) := by
          simp_rw [hswap]
      _ ≤ ∑ j : Fin 3, (2 * R ^ 2 * Real.sqrt R * Real.sqrt (∫ y : E3, gradSq (pderiv j f) y)) :=
          Finset.sum_le_sum fun j _ => hint_s j
      _ = 2 * R ^ 2 * Real.sqrt R * ∑ j : Fin 3, Real.sqrt (∫ y : E3, gradSq (pderiv j f) y) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * R ^ 2 * Real.sqrt R * (2 * Real.sqrt H) :=
          mul_le_mul_of_nonneg_left hsum_sqrt (by positivity)
      _ = 4 * R ^ 2 * Real.sqrt R * Real.sqrt H := by ring
  have htot : R ^ 3 * |f x| ≤ R ^ 2 * Real.sqrt R * Real.sqrt G + 4 * R ^ 3 * Real.sqrt R * Real.sqrt H := by
    nlinarith
  have hdiv : |f x| ≤ (R ^ 2 * Real.sqrt R * Real.sqrt G + 4 * R ^ 3 * Real.sqrt R * Real.sqrt H) / R ^ 3 :=
    (le_div_iff₀ (pow_pos hR 3)).mpr (by linarith)
  refine hdiv.trans_eq ?_
  have hsqR : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
  have hsq_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have h1' : R ^ 2 * Real.sqrt R * Real.sqrt G / R ^ 3 = Real.sqrt G / Real.sqrt R := by
    field_simp [hR.ne', hsq_ne]
    rw [Real.sq_sqrt hR.le]
  have h2' : 4 * R ^ 3 * Real.sqrt R * Real.sqrt H / R ^ 3 = 4 * Real.sqrt R * Real.sqrt H := by
    field_simp [hR.ne']
  rw [add_div, h1', h2']

lemma agmon_3d_sq {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf2 : Integrable (fun x => f x ^ 2) volume)
    (h1 : ∀ i, Integrable (fun x => pderiv i f x ^ 2) volume)
    (h2 : ∀ i j, Integrable (fun x => pderiv i (pderiv j f) x ^ 2) volume)
    (h3 : ∀ i j k, Integrable (fun x => pderiv i (pderiv j (pderiv k f)) x ^ 2) volume)
    (x : E3) :
    f x ^ 2 ≤ 16 * Real.sqrt ((∫ y : E3, gradSq f y) * (∫ y : E3, lapScalar f y ^ 2)) := by
  set G := ∫ y : E3, gradSq f y
  set H := ∫ y : E3, lapScalar f y ^ 2
  have hG_nn : 0 ≤ G := integral_nonneg fun y => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hH_nn : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hR_est : ∀ R : ℝ, 0 < R → |f x| ≤ Real.sqrt G / Real.sqrt R + 4 * Real.sqrt R * Real.sqrt H :=
    fun R hR => agmon_R_est hf hf2 h1 h2 h3 x hR
  by_cases hH0 : H = 0
  · have hfx0 : f x = 0 := by
      by_contra hne
      have hpos : 0 < |f x| := abs_pos.mpr hne
      set R := (2 * Real.sqrt G / |f x| + 1) ^ 2
      have hR_pos : 0 < R := by positivity
      have h := hR_est R hR_pos
      rw [hH0, Real.sqrt_zero, mul_zero, add_zero, Real.sqrt_sq (by positivity)] at h
      have h1' : Real.sqrt G / (2 * Real.sqrt G / |f x| + 1) < |f x| := by
        rw [div_lt_iff₀ (by positivity)]
        have h2' : |f x| * (2 * Real.sqrt G / |f x| + 1) = 2 * Real.sqrt G + |f x| := by
          field_simp [hpos.ne']
        nlinarith [Real.sqrt_nonneg G]
      linarith
    simp [hfx0]
  · by_cases hG0 : G = 0
    · have hfx0 : f x = 0 := by
        by_contra hne
        have hpos : 0 < |f x| := abs_pos.mpr hne
        have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
        set R := (|f x| / (8 * Real.sqrt H)) ^ 2
        have hR_pos : 0 < R := by positivity
        have h := hR_est R hR_pos
        rw [hG0, Real.sqrt_zero, zero_div, zero_add, Real.sqrt_sq (by positivity)] at h
        have h1' : 4 * (|f x| / (8 * Real.sqrt H)) * Real.sqrt H = |f x| / 2 := by
          field_simp [(Real.sqrt_pos.mpr hH_pos).ne']; ring
        linarith
      simp [hfx0]
    · have hG_pos : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
      have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
      set R := Real.sqrt G / (4 * Real.sqrt H)
      have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr hG_pos) (by positivity)
      have h := hR_est R hR_pos
      have hsq : |f x| ^ 2 ≤ (Real.sqrt G / Real.sqrt R + 4 * Real.sqrt R * Real.sqrt H) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      have hsq_R : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR_pos.le
      have hsq_G : (Real.sqrt G) ^ 2 = G := Real.sq_sqrt hG_nn
      have hsq_H : (Real.sqrt H) ^ 2 = H := Real.sq_sqrt hH_nn
      have hR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
      have hexp : (Real.sqrt G / Real.sqrt R + 4 * Real.sqrt R * Real.sqrt H) ^ 2 =
          G / R + 8 * (Real.sqrt G * Real.sqrt H) + 16 * R * H := by
        have h1' : (Real.sqrt G / Real.sqrt R + 4 * Real.sqrt R * Real.sqrt H) ^ 2 =
            (Real.sqrt G) ^ 2 / (Real.sqrt R) ^ 2 + 8 * (Real.sqrt G * Real.sqrt H) * (Real.sqrt R / Real.sqrt R) +
            16 * (Real.sqrt R) ^ 2 * (Real.sqrt H) ^ 2 := by ring
        rw [h1', hsq_R, hsq_G, hsq_H, div_self hR_ne, mul_one]
      have hterm1 : G / R = 4 * (Real.sqrt G * Real.sqrt H) := by
        dsimp only [R]
        rw [div_div_eq_mul_div]
        field_simp [(Real.sqrt_pos.mpr hG_pos).ne']
        nlinarith [hsq_G]
      have hterm2 : 16 * R * H = 4 * (Real.sqrt G * Real.sqrt H) := by
        dsimp only [R]
        field_simp [(Real.sqrt_pos.mpr hH_pos).ne']
        nlinarith [hsq_H]
      rw [hexp, hterm1, hterm2, ← Real.sqrt_mul hG_nn] at hsq
      linarith

-- =========================================================================
-- MODULE 4: Space-time smoothness, H^4/L^3 bounds, Cutoff-DCT & Enstrophy Monotonicity
-- =========================================================================

lemma contDiff_slice_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {g : E3 → ℝ → F} (hg : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (fun x => g x t) :=
  contDiffOn_univ.mp <| hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ => ⟨trivial, ht⟩)

lemma contDiffAt_uncurry_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {G : E3 × ℝ → F} (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffAt ℝ ∞ G (x, t) :=
  hg.contDiffAt <| Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ht⟩)
    (Set.prod_mono Subset.rfl Ioo_subset_Ico_self)

lemma hasDerivAt_pderiv_comm {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin 3) :
    HasDerivAt (fun s => pderiv i (fun y => G (y, s)) x)
      (pderiv i (fun y => deriv (fun s => G (y, s)) t) x) t := by
  have hca : ContDiffAt ℝ ∞ G (x, t) := contDiffAt_uncurry_Ioo hg x ht
  have hcd_fderiv : ContDiffAt ℝ ∞ (fderiv ℝ G) (x, t) := hca.fderiv_right (m := ∞) (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (e i, 0) =
      fderiv ℝ (fderiv ℝ G) (x, t) (e i, 0) (0, 1) :=
    hca.isSymmSndFDerivAt (by simp; exact le_infty 2) (0, 1) (e i, 0)
  have hp_eq : ∀ᶠ s in 𝓝 t, pderiv i (fun y => G (y, s)) x = fderiv ℝ G (x, s) (e i, 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hcs : DifferentiableAt ℝ G (x, s) :=
      (contDiffAt_uncurry_Ioo hg x hs).differentiableAt (by simp)
    have hlin : HasFDerivAt (fun y : E3 => (y, s))
        ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have hcomp := hcs.hasFDerivAt.comp x hlin
    simpa [pderiv, Function.comp_def] using congrArg (fun L => L (e i)) hcomp.fderiv
  have ht_eq : (fun y => deriv (fun s => G (y, s)) t) = fun y => fderiv ℝ G (y, t) (0, 1) := by
    ext y
    have hcy : DifferentiableAt ℝ G (y, t) :=
      (contDiffAt_uncurry_Ioo hg y ht).differentiableAt (by simp)
    exact (hcy.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).deriv
  have h1 : HasDerivAt (fun s => fderiv ℝ G (x, s) (e i, 0))
      (fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (e i, 0)) t := by
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ G) (x, t) := hcd_fderiv.differentiableAt (by simp)
    have hmap := (ContinuousLinearMap.apply ℝ ℝ (e i, 0)).hasFDerivAt.comp (x, t) hdiff_fd.hasFDerivAt
    exact hmap.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have h2 : pderiv i (fun y => deriv (fun s => G (y, s)) t) x =
      fderiv ℝ (fderiv ℝ G) (x, t) (e i, 0) (0, 1) := by
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ G) (x, t) := hcd_fderiv.differentiableAt (by simp)
    have hlin : HasFDerivAt (fun y : E3 => (y, t))
        ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hmap := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (x, t) hdiff_fd.hasFDerivAt).comp x hlin
    have hcongr : fderiv ℝ (fun y => deriv (fun s => G (y, s)) t) x =
        fderiv ℝ (fun y => fderiv ℝ G (y, t) (0, 1)) x := by rw [ht_eq]
    rw [pderiv, hcongr]
    simpa [Function.comp_def] using congrArg (fun L => L (e i)) hmap.fderiv
  rw [h2, ← hsymm]
  exact h1.congr_of_eventuallyEq hp_eq

lemma contDiffOn_pderiv_uncurry {T : ℝ} {G : E3 × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ G (univ ×ˢ Ico 0 T)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => pderiv i (fun y => G (y, q.2)) q.1) (univ ×ˢ Ico 0 T) := by
  have hud : UniqueDiffOn ℝ (univ ×ˢ Ico 0 T : Set (E3 × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ G (univ ×ˢ Ico 0 T)) (univ ×ˢ Ico 0 T) :=
    hg.fderivWithin hud (by simp)
  let ev : ((E3 × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i, 0)
  have hcd : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => fderivWithin ℝ G (univ ×ˢ Ico 0 T) q (e i, 0))
      (univ ×ˢ Ico 0 T) := ev.contDiff.comp_contDiffOn hfd
  refine hcd.congr fun q hq => ?_
  have hdg : DifferentiableWithinAt ℝ G (univ ×ˢ Ico 0 T) q :=
    hg.differentiableOn (by simp) q hq
  have h1 : HasFDerivWithinAt (fun y : E3 => (y, q.2))
      ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)) univ q.1 :=
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).hasFDerivWithinAt
  have h2 := hdg.hasFDerivWithinAt.comp q.1 h1
    (fun y _ => show (y, q.2) ∈ univ ×ˢ Ico 0 T from ⟨trivial, hq.2⟩)
  simpa [pderiv, Function.comp_def] using congrArg (fun L => L (e i)) (hasFDerivWithinAt_univ.mp h2).fderiv

lemma contDiffOn_mk3 {T : ℝ} {f0 f1 f2 : E3 × ℝ → ℝ}
    (h0 : ContDiffOn ℝ ∞ f0 (univ ×ˢ Ico 0 T))
    (h1 : ContDiffOn ℝ ∞ f1 (univ ×ˢ Ico 0 T))
    (h2 : ContDiffOn ℝ ∞ f2 (univ ×ˢ Ico 0 T)) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => mk3 (f0 q) (f1 q) (f2 q)) (univ ×ˢ Ico 0 T) := by
  have hpi : ContDiffOn ℝ ∞ (fun q : E3 × ℝ => (fun a : Fin 3 => ![f0 q, f1 q, f2 q] a)) (univ ×ˢ Ico 0 T) :=
    contDiffOn_pi.mpr fun a => by fin_cases a <;> assumption
  have heq : (fun q : E3 × ℝ => mk3 (f0 q) (f1 q) (f2 q)) =
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv ∘
        (fun q : E3 × ℝ => (fun a : Fin 3 => ![f0 q, f1 q, f2 q] a)) := by
    ext q a; rfl
  rw [heq]
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hpi

lemma contDiffOn_curl_uncurry {T : ℝ} {W : E3 → ℝ → E3}
    (hW : ContDiffOn ℝ ∞ (↿W) (univ ×ˢ Ico 0 T)) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => curl (W · q.2) q.1) (univ ×ˢ Ico 0 T) := by
  have hc : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => W q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hW
  exact contDiffOn_mk3
    ((contDiffOn_pderiv_uncurry (hc 2) 1).sub (contDiffOn_pderiv_uncurry (hc 1) 2))
    ((contDiffOn_pderiv_uncurry (hc 0) 2).sub (contDiffOn_pderiv_uncurry (hc 2) 0))
    ((contDiffOn_pderiv_uncurry (hc 1) 0).sub (contDiffOn_pderiv_uncurry (hc 0) 1))

lemma contDiffOn_lapVec_uncurry {T : ℝ} {W : E3 → ℝ → E3}
    (hW : ContDiffOn ℝ ∞ (↿W) (univ ×ˢ Ico 0 T)) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => mk3 (lapScalar (comp 0 (W · q.2)) q.1)
      (lapScalar (comp 1 (W · q.2)) q.1) (lapScalar (comp 2 (W · q.2)) q.1)) (univ ×ˢ Ico 0 T) := by
  have hc : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => W q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hW
  have hlap : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => lapScalar (comp k (W · q.2)) q.1) (univ ×ˢ Ico 0 T) :=
    fun k => ContDiffOn.sum fun j _ => contDiffOn_pderiv_uncurry (contDiffOn_pderiv_uncurry (hc k) j) j
  exact contDiffOn_mk3 (hlap 0) (hlap 1) (hlap 2)

-- L^2 and L^3 extraction from eLpNorm

lemma integral_sq_le_of_eLpNorm_le {F : Type*} [NormedAddCommGroup F] {f : E3 → F}
    (hf : Continuous f) {C : ℝ} (hC : eLpNorm f 2 volume ≤ ENNReal.ofReal C) :
    Integrable (fun x : E3 => ‖f x‖ ^ 2) volume ∧ ∫ x : E3, ‖f x‖ ^ 2 ≤ (max C 0) ^ 2 := by
  have hfin : eLpNorm f 2 volume < (⊤ : ℝ≥0∞) := lt_of_le_of_lt hC ENNReal.ofReal_lt_top
  have hmem : MemLp f 2 volume := ⟨hf.aestronglyMeasurable, hfin⟩
  have hint : Integrable (fun x : E3 => ‖f x‖ ^ 2) volume := hmem.norm.integrable_sq
  refine ⟨hint, ?_⟩
  have hle_max : eLpNorm f 2 volume ≤ ENNReal.ofReal (max C 0) :=
    hC.trans (ENNReal.ofReal_le_ofReal (le_max_left C 0))
  have hlint_eq : ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2) = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast,
      show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
  have hlint_le : ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 2) ≤ ENNReal.ofReal ((max C 0) ^ 2) := by
    rw [hlint_eq]
    calc (eLpNorm f 2 volume) ^ (2 : ℝ)
        ≤ (ENNReal.ofReal (max C 0)) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle_max (by norm_num)
      _ = ENNReal.ofReal ((max C 0) ^ (2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (le_max_right C 0) (by norm_num)
      _ = ENNReal.ofReal ((max C 0) ^ 2) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    hint.aestronglyMeasurable]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at hto

lemma integral_cube_le_of_eLpNorm_le {f : E3 → E3}
    (hf : Continuous f) {C : ℝ} (hC0 : 0 ≤ C) (hC : eLpNorm f 3 volume ≤ ENNReal.ofReal C) :
    Integrable (fun x : E3 => ‖f x‖ ^ 3) volume ∧ ∫ x : E3, ‖f x‖ ^ 3 ≤ C ^ 3 := by
  have hlint_eq : ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 3) = (eLpNorm f 3 volume) ^ (3 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast,
      show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num]
  have hlint_le : ∫⁻ x : E3, ENNReal.ofReal (‖f x‖ ^ 3) ≤ ENNReal.ofReal (C ^ 3) := by
    rw [hlint_eq]
    calc (eLpNorm f 3 volume) ^ (3 : ℝ)
        ≤ (ENNReal.ofReal C) ^ (3 : ℝ) := ENNReal.rpow_le_rpow hC (by norm_num)
      _ = ENNReal.ofReal (C ^ (3 : ℝ)) := ENNReal.ofReal_rpow_of_nonneg hC0 (by norm_num)
      _ = ENNReal.ofReal (C ^ 3) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint : Integrable (fun x : E3 => ‖f x‖ ^ 3) volume := by
    refine ⟨(hf.norm.pow 3).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x => ‖‖f x‖ ^ 3‖ₑ) = fun x => ENNReal.ofReal (‖f x‖ ^ 3) := by
      ext x; rw [← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    rw [heq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) 3)
    hint.aestronglyMeasurable]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal (pow_nonneg hC0 3)] at hto

-- Structured H^5 bundle for a smooth spatial slice u : E3 -> E3

structure H5Slice (u : E3 → E3) (B : ℝ) : Prop where
  cd : ContDiff ℝ ∞ u
  B_nn : 0 ≤ B
  p0 : ∀ k, Integrable (fun x => comp k u x ^ 2) volume ∧ ∫ x, comp k u x ^ 2 ≤ B
  p1 : ∀ i k, Integrable (fun x => pderiv i (comp k u) x ^ 2) volume ∧
    ∫ x, pderiv i (comp k u) x ^ 2 ≤ B
  p2 : ∀ i j k, Integrable (fun x => pderiv i (pderiv j (comp k u)) x ^ 2) volume ∧
    ∫ x, pderiv i (pderiv j (comp k u)) x ^ 2 ≤ B
  p3 : ∀ i j l k, Integrable (fun x => pderiv i (pderiv j (pderiv l (comp k u))) x ^ 2) volume ∧
    ∫ x, pderiv i (pderiv j (pderiv l (comp k u))) x ^ 2 ≤ B
  p4 : ∀ i j l r k, Integrable (fun x => pderiv i (pderiv j (pderiv l (pderiv r (comp k u)))) x ^ 2) volume ∧
    ∫ x, pderiv i (pderiv j (pderiv l (pderiv r (comp k u)))) x ^ 2 ≤ B
  p5 : ∀ i j l r s k, Integrable (fun x => pderiv i (pderiv j (pderiv l (pderiv r (pderiv s (comp k u))))) x ^ 2) volume ∧
    ∫ x, pderiv i (pderiv j (pderiv l (pderiv r (pderiv s (comp k u))))) x ^ 2 ≤ B

lemma integrable_sq_le_of_abs_le {f : E3 → ℝ} (hf : Continuous f) {g : E3 → ℝ}
    (hg : Integrable g volume) {B : ℝ} (hB : ∫ x, g x ≤ B) (hle : ∀ x, f x ^ 2 ≤ g x) :
    Integrable (fun x => f x ^ 2) volume ∧ ∫ x, f x ^ 2 ≤ B := by
  have hint : Integrable (fun x => f x ^ 2) volume :=
    hg.mono' (hf.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  exact ⟨hint, (integral_mono hint hg hle).trans hB⟩

lemma h5Slice_of_iteratedFDeriv {u : E3 → E3} (hu : ContDiff ℝ ∞ u) {B : ℝ} (hB_nn : 0 ≤ B)
    (hHm : ∀ m ≤ 5, Integrable (fun x => ‖iteratedFDeriv ℝ m u x‖ ^ 2) volume ∧
      ∫ x, ‖iteratedFDeriv ℝ m u x‖ ^ 2 ≤ B) : H5Slice u B := by
  have heq0 : ∀ k x, comp k u x = (iteratedFDeriv ℝ 0 u x ![]) k := fun k x => by
    simp [comp, iteratedFDeriv_zero_apply]
  have heq1 : ∀ i k x, pderiv i (comp k u) x = (iteratedFDeriv ℝ 1 u x ![e i]) k := fun i k x => by
    have h := pderiv_iteratedFDeriv_comp hu 0 ![] i k x
    have hfn : (fun y => (iteratedFDeriv ℝ 0 u y ![]) k) = comp k u := funext fun y => (heq0 k y).symm
    rw [hfn] at h
    rw [h]; refine congrArg (fun w => (iteratedFDeriv ℝ 1 u x w) k) ?_; ext r; fin_cases r; rfl
  have heq2 : ∀ i j k x, pderiv i (pderiv j (comp k u)) x = (iteratedFDeriv ℝ 2 u x ![e i, e j]) k :=
    fun i j k x => by
      have h := pderiv_iteratedFDeriv_comp hu 1 ![e j] i k x
      have hfn : (fun y => (iteratedFDeriv ℝ 1 u y ![e j]) k) = pderiv j (comp k u) :=
        funext fun y => (heq1 j k y).symm
      rw [hfn] at h
      rw [h]; refine congrArg (fun w => (iteratedFDeriv ℝ 2 u x w) k) ?_; ext r; fin_cases r <;> rfl
  have heq3 : ∀ i j l k x, pderiv i (pderiv j (pderiv l (comp k u))) x =
      (iteratedFDeriv ℝ 3 u x ![e i, e j, e l]) k := fun i j l k x => by
    have h := pderiv_iteratedFDeriv_comp hu 2 ![e j, e l] i k x
    have hfn : (fun y => (iteratedFDeriv ℝ 2 u y ![e j, e l]) k) = pderiv j (pderiv l (comp k u)) :=
      funext fun y => (heq2 j l k y).symm
    rw [hfn] at h
    rw [h]; refine congrArg (fun w => (iteratedFDeriv ℝ 3 u x w) k) ?_; ext r; fin_cases r <;> rfl
  have heq4 : ∀ i j l r k x, pderiv i (pderiv j (pderiv l (pderiv r (comp k u)))) x =
      (iteratedFDeriv ℝ 4 u x ![e i, e j, e l, e r]) k := fun i j l r k x => by
    have h := pderiv_iteratedFDeriv_comp hu 3 ![e j, e l, e r] i k x
    have hfn : (fun y => (iteratedFDeriv ℝ 3 u y ![e j, e l, e r]) k) =
        pderiv j (pderiv l (pderiv r (comp k u))) := funext fun y => (heq3 j l r k y).symm
    rw [hfn] at h
    rw [h]; refine congrArg (fun w => (iteratedFDeriv ℝ 4 u x w) k) ?_; ext s; fin_cases s <;> rfl
  have heq5 : ∀ i j l r s k x, pderiv i (pderiv j (pderiv l (pderiv r (pderiv s (comp k u))))) x =
      (iteratedFDeriv ℝ 5 u x ![e i, e j, e l, e r, e s]) k := fun i j l r s k x => by
    have h := pderiv_iteratedFDeriv_comp hu 4 ![e j, e l, e r, e s] i k x
    have hfn : (fun y => (iteratedFDeriv ℝ 4 u y ![e j, e l, e r, e s]) k) =
        pderiv j (pderiv l (pderiv r (pderiv s (comp k u)))) := funext fun y => (heq4 j l r s k y).symm
    rw [hfn] at h
    rw [h]; refine congrArg (fun w => (iteratedFDeriv ℝ 5 u x w) k) ?_; ext t; fin_cases t <;> rfl
  refine ⟨hu, hB_nn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine integrable_sq_le_of_abs_le (contDiff_comp hu k).continuous (hHm 0 (by norm_num)).1
      (hHm 0 (by norm_num)).2 fun x => ?_
    rw [heq0 k x, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_iteratedFDeriv_comp_le (fun r => Fin.elim0 r) k x) 2
  · intro i k
    refine integrable_sq_le_of_abs_le (contDiff_pderiv_infty (contDiff_comp hu k) i).continuous
      (hHm 1 (by norm_num)).1 (hHm 1 (by norm_num)).2 fun x => ?_
    rw [heq1 i k x, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_iteratedFDeriv_comp_le (fun r => by fin_cases r; exact norm_e i) k x) 2
  · intro i j k
    refine integrable_sq_le_of_abs_le (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) j) i).continuous
      (hHm 2 (by norm_num)).1 (hHm 2 (by norm_num)).2 fun x => ?_
    rw [heq2 i j k x, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_iteratedFDeriv_comp_le (fun r => by fin_cases r <;> apply norm_e) k x) 2
  · intro i j l k
    refine integrable_sq_le_of_abs_le
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) l) j) i).continuous
      (hHm 3 (by norm_num)).1 (hHm 3 (by norm_num)).2 fun x => ?_
    rw [heq3 i j l k x, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_iteratedFDeriv_comp_le (fun r => by fin_cases r <;> apply norm_e) k x) 2
  · intro i j l r k
    refine integrable_sq_le_of_abs_le
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) r) l) j) i).continuous
      (hHm 4 (by norm_num)).1 (hHm 4 (by norm_num)).2 fun x => ?_
    rw [heq4 i j l r k x, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_iteratedFDeriv_comp_le (fun s => by fin_cases s <;> apply norm_e) k x) 2
  · intro i j l r s k
    refine integrable_sq_le_of_abs_le
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hu k) s) r) l) j) i).continuous
      (hHm 5 (by norm_num)).1 (hHm 5 (by norm_num)).2 fun x => ?_
    rw [heq5 i j l r s k x, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_iteratedFDeriv_comp_le (fun t => by fin_cases t <;> apply norm_e) k x) 2

lemma h5_linfty_bounds {u : E3 → E3} {B : ℝ} (h : H5Slice u B) :
    (∀ k x, |comp k u x| ≤ 10 * Real.sqrt B) ∧
    (∀ i k x, |pderiv i (comp k u) x| ≤ 10 * Real.sqrt B) ∧
    (∀ i j k x, |pderiv i (pderiv j (comp k u)) x| ≤ 10 * Real.sqrt B) := by
  have haux : ∀ {f : E3 → ℝ}, ContDiff ℝ ∞ f →
      Integrable (fun x => f x ^ 2) volume →
      (∀ i, Integrable (fun x => pderiv i f x ^ 2) volume ∧ ∫ x, pderiv i f x ^ 2 ≤ B) →
      (∀ i j, Integrable (fun x => pderiv i (pderiv j f) x ^ 2) volume ∧ ∫ x, pderiv i (pderiv j f) x ^ 2 ≤ B) →
      (∀ i j k, Integrable (fun x => pderiv i (pderiv j (pderiv k f)) x ^ 2) volume) →
      ∀ x, |f x| ≤ 10 * Real.sqrt B := fun {f} hf hf0 hf1 hf2 hf3 x => by
    have hag := agmon_3d_sq hf hf0 (fun i => (hf1 i).1) (fun i j => (hf2 i j).1) hf3 x
    have hG_le : ∫ y : E3, gradSq f y ≤ 3 * B := by
      rw [show ∫ y : E3, gradSq f y = ∑ i : Fin 3, ∫ y : E3, pderiv i f y ^ 2 from
        integral_finsetSum _ fun i _ => (hf1 i).1, Fin.sum_univ_three]
      linarith [(hf1 0).2, (hf1 1).2, (hf1 2).2]
    have hH_le : ∫ y : E3, lapScalar f y ^ 2 ≤ 9 * B := by
      have heq := (integral_hessian_eq_lapScalar_sq hf (fun i => (hf1 i).1) (fun i j => (hf2 i j).1) hf3).symm
      rw [heq]
      have hrow : ∀ j : Fin 3, ∑ k : Fin 3, ∫ y : E3, pderiv j (pderiv k f) y ^ 2 ≤ 3 * B := fun j => by
        rw [Fin.sum_univ_three]; linarith [(hf2 j 0).2, (hf2 j 1).2, (hf2 j 2).2]
      rw [Fin.sum_univ_three]; linarith [hrow 0, hrow 1, hrow 2]
    have hH_nn : 0 ≤ ∫ y : E3, lapScalar f y ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hprod : (∫ y : E3, gradSq f y) * (∫ y : E3, lapScalar f y ^ 2) ≤ 27 * B ^ 2 := by
      have hm := mul_le_mul hG_le hH_le hH_nn (by linarith [h.B_nn])
      linarith
    have hsqrt : Real.sqrt ((∫ y : E3, gradSq f y) * (∫ y : E3, lapScalar f y ^ 2)) ≤ 6 * B := by
      calc Real.sqrt ((∫ y : E3, gradSq f y) * (∫ y : E3, lapScalar f y ^ 2))
          ≤ Real.sqrt (36 * B ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg B])
        _ = Real.sqrt ((6 * B) ^ 2) := by congr 1; ring
        _ = 6 * B := Real.sqrt_sq (by linarith [h.B_nn])
    have hsq : |f x| ^ 2 ≤ (10 * Real.sqrt B) ^ 2 := by
      rw [sq_abs]
      calc f x ^ 2 ≤ 16 * Real.sqrt ((∫ y : E3, gradSq f y) * (∫ y : E3, lapScalar f y ^ 2)) := hag
        _ ≤ 16 * (6 * B) := by linarith
        _ = 96 * B := by ring
        _ ≤ 100 * B := by linarith [h.B_nn]
        _ = (10 * Real.sqrt B) ^ 2 := by rw [mul_pow, Real.sq_sqrt h.B_nn]; ring
    nlinarith [abs_nonneg (f x), Real.sqrt_nonneg B]
  exact ⟨fun k x => haux (contDiff_comp h.cd k) (h.p0 k).1 (fun i => h.p1 i k)
      (fun i j => h.p2 i j k) (fun i j l => (h.p3 i j l k).1) x,
    fun i k x => haux (contDiff_pderiv_infty (contDiff_comp h.cd k) i) (h.p1 i k).1 (fun j => h.p2 j i k)
      (fun j l => h.p3 j l i k) (fun j l r => (h.p4 j l r i k).1) x,
    fun i j k x => haux (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd k) j) i)
      (h.p2 i j k).1 (fun l => h.p3 l i j k) (fun l r => h.p4 l r i j k)
      (fun l r s => (h.p5 l r s i j k).1) x⟩

-- Vector calculus L^2 norm identities for div-free H^4 fields

lemma integral_inner_lapScalar {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : Integrable (fun x => f x ^ 2) volume)
    (h1 : ∀ i, Integrable (fun x => pderiv i f x ^ 2) volume)
    (h2 : ∀ i, Integrable (fun x => pderiv i (pderiv i f) x ^ 2) volume) :
    ∫ x : E3, f x * lapScalar f x = -∫ x : E3, gradSq f x := by
  have hmul : ∀ i : Fin 3, Integrable (fun x => f x * pderiv i (pderiv i f) x) volume := fun i =>
    integrable_mul_of_sq hf.continuous.aestronglyMeasurable
      (contDiff_pderiv_infty (contDiff_pderiv_infty hf i) i).continuous.aestronglyMeasurable h0 (h2 i)
  have heq : (fun x => f x * lapScalar f x) = fun x => ∑ i : Fin 3, f x * pderiv i (pderiv i f) x := by
    ext x; simp [lapScalar, Finset.mul_sum]
  rw [heq, integral_finsetSum _ fun i _ => hmul i,
    show ∫ x : E3, gradSq f x = ∑ i : Fin 3, ∫ x : E3, pderiv i f x ^ 2 from
      integral_finsetSum _ fun i _ => h1 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hibp := integral_mul_pderiv_eq_neg_global (hf.of_le (le_infty 1))
    ((contDiff_pderiv_infty hf i).of_le (le_infty 1)) i h0 (h1 i) (h1 i) (h2 i)
  simpa [sq] using hibp

lemma integrable_sq_sum3 {f0 f1 f2 : E3 → ℝ} (c0 : Continuous f0) (c1 : Continuous f1) (c2 : Continuous f2)
    (h0 : Integrable (fun x => f0 x ^ 2) volume) (h1 : Integrable (fun x => f1 x ^ 2) volume)
    (h2 : Integrable (fun x => f2 x ^ 2) volume) :
    Integrable (fun x => (f0 x + f1 x + f2 x) ^ 2) volume := by
  have hdom : Integrable (fun x => 3 * (f0 x ^ 2 + f1 x ^ 2 + f2 x ^ 2)) volume :=
    ((h0.add h1).add h2).const_mul 3
  refine hdom.mono' (((c0.add c1).add c2).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f0 x - f1 x), sq_nonneg (f1 x - f2 x), sq_nonneg (f2 x - f0 x)]

lemma integrable_sq_sub2 {f0 f1 : E3 → ℝ} (c0 : Continuous f0) (c1 : Continuous f1)
    (h0 : Integrable (fun x => f0 x ^ 2) volume) (h1 : Integrable (fun x => f1 x ^ 2) volume) :
    Integrable (fun x => (f0 x - f1 x) ^ 2) volume := by
  have hdom : Integrable (fun x => 2 * (f0 x ^ 2 + f1 x ^ 2)) volume := (h0.add h1).const_mul 2
  refine hdom.mono' ((c0.sub c1).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f0 x + f1 x)]

lemma integral_sq_curl_eq_grad {u : E3 → E3} {B : ℝ} (h : H5Slice u B) (hdiv : ∀ x, ∇⬝ u x = 0) :
    (∫ x : E3, ∑ a : Fin 3, comp a (curl u) x ^ 2) = ∑ a : Fin 3, ∫ x : E3, gradSq (comp a u) x := by
  have hω0 : ∀ a, Integrable (fun x => comp a (curl u) x ^ 2) volume := fun a => by
    fin_cases a
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2).continuous (h.p1 1 2).1 (h.p1 2 1).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0).continuous (h.p1 2 0).1 (h.p1 0 2).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1).continuous (h.p1 0 1).1 (h.p1 1 0).1
  have hω1 : ∀ i a, Integrable (fun x => pderiv i (comp a (curl u)) x ^ 2) volume := fun i a => by
    have hsub : ∀ b c : Fin 3,
        pderiv i (fun y => pderiv b (comp c u) y - pderiv c (comp b u) y) =
          fun y => pderiv i (pderiv b (comp c u)) y - pderiv i (pderiv c (comp b u)) y := fun b c =>
      funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp h.cd c) b).differentiable (by simp) y)
        ((contDiff_pderiv_infty (contDiff_comp h.cd b) c).differentiable (by simp) y) i
    fin_cases a
    · change Integrable (fun x => pderiv i (fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y) x ^ 2) volume
      rw [hsub 1 2]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2) i).continuous (h.p2 i 1 2).1 (h.p2 i 2 1).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y) x ^ 2) volume
      rw [hsub 2 0]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0) i).continuous (h.p2 i 2 0).1 (h.p2 i 0 2).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y) x ^ 2) volume
      rw [hsub 0 1]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1) i).continuous (h.p2 i 0 1).1 (h.p2 i 1 0).1
  have h1 := integral_inner_curl (contDiff_curl h.cd |>.of_le (le_infty 1)) (h.cd.of_le (le_infty 1))
    hω0 hω1 (fun a => (h.p0 a).1) (fun i a => (h.p1 i a).1)
  have hsq_eq : (fun x => ∑ a : Fin 3, comp a (curl u) x ^ 2) =
      fun x => ∑ a : Fin 3, comp a (curl u) x * comp a (curl u) x := by ext x; congr 1; ext a; ring
  rw [hsq_eq, h1]
  have hcc : (fun x => ∑ a : Fin 3, comp a (curl (curl u)) x * comp a u x) =
      fun x => ∑ a : Fin 3, -(comp a u x * lapScalar (comp a u) x) := by
    ext x; refine Finset.sum_congr rfl fun a _ => ?_
    rw [curl_curl_eq_neg_lapScalar h.cd hdiv x a]; ring
  rw [hcc]
  have hlap_int : ∀ a, Integrable (fun x => lapScalar (comp a u) x ^ 2) volume := fun a => by
    have heq : (fun x => lapScalar (comp a u) x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a u)) x + pderiv 1 (pderiv 1 (comp a u)) x +
          pderiv 2 (pderiv 2 (comp a u)) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
    rw [heq]
    exact integrable_sq_sum3 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2).continuous
      (h.p2 0 0 a).1 (h.p2 1 1 a).1 (h.p2 2 2 a).1
  have hprod : ∀ a, Integrable (fun x => -(comp a u x * lapScalar (comp a u) x)) volume := fun a =>
    (integrable_mul_of_sq (contDiff_comp h.cd a).continuous.aestronglyMeasurable
      (continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) j) j).continuous).aestronglyMeasurable
      (h.p0 a).1 (hlap_int a)).neg
  rw [integral_finsetSum _ fun a _ => hprod a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_neg, integral_inner_lapScalar (contDiff_comp h.cd a) (h.p0 a).1
    (fun i => (h.p1 i a).1) (fun i => (h.p2 i i a).1), neg_neg]

lemma integral_grad_curl_eq_lap {u : E3 → E3} {B : ℝ} (h : H5Slice u B) (hdiv : ∀ x, ∇⬝ u x = 0) :
    (∑ a : Fin 3, ∫ x : E3, gradSq (comp a (curl u)) x) =
      ∫ x : E3, ∑ a : Fin 3, lapScalar (comp a u) x ^ 2 := by
  have hω_cd : ContDiff ℝ ∞ (curl u) := contDiff_curl h.cd
  have hω0 : ∀ a, Integrable (fun x => comp a (curl u) x ^ 2) volume := fun a => by
    fin_cases a
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2).continuous (h.p1 1 2).1 (h.p1 2 1).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0).continuous (h.p1 2 0).1 (h.p1 0 2).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1).continuous (h.p1 0 1).1 (h.p1 1 0).1
  have hω1 : ∀ i a, Integrable (fun x => pderiv i (comp a (curl u)) x ^ 2) volume := fun i a => by
    have hsub : ∀ b c : Fin 3, pderiv i (fun y => pderiv b (comp c u) y - pderiv c (comp b u) y) =
        fun y => pderiv i (pderiv b (comp c u)) y - pderiv i (pderiv c (comp b u)) y := fun b c =>
      funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp h.cd c) b).differentiable (by simp) y)
        ((contDiff_pderiv_infty (contDiff_comp h.cd b) c).differentiable (by simp) y) i
    fin_cases a
    · change Integrable (fun x => pderiv i (fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y) x ^ 2) volume
      rw [hsub 1 2]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2) i).continuous (h.p2 i 1 2).1 (h.p2 i 2 1).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y) x ^ 2) volume
      rw [hsub 2 0]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0) i).continuous (h.p2 i 2 0).1 (h.p2 i 0 2).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y) x ^ 2) volume
      rw [hsub 0 1]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1) i).continuous (h.p2 i 0 1).1 (h.p2 i 1 0).1
  have hω2 : ∀ i j a, Integrable (fun x => pderiv i (pderiv j (comp a (curl u))) x ^ 2) volume := fun i j a => by
    have hsub : ∀ b c : Fin 3,
        pderiv i (pderiv j (fun y => pderiv b (comp c u) y - pderiv c (comp b u) y)) =
          fun y => pderiv i (pderiv j (pderiv b (comp c u))) y - pderiv i (pderiv j (pderiv c (comp b u))) y := fun b c => by
      have h1 : pderiv j (fun y => pderiv b (comp c u) y - pderiv c (comp b u) y) =
          fun y => pderiv j (pderiv b (comp c u)) y - pderiv j (pderiv c (comp b u)) y :=
        funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp h.cd c) b).differentiable (by simp) y)
          ((contDiff_pderiv_infty (contDiff_comp h.cd b) c).differentiable (by simp) y) j
      rw [h1]
      exact funext fun y => pderiv_sub
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd c) b) j).differentiable (by simp) y)
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd b) c) j).differentiable (by simp) y) i
    fin_cases a
    · change Integrable (fun x => pderiv i (pderiv j (fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y)) x ^ 2) volume
      rw [hsub 1 2]
      exact integrable_sq_sub2
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1) j) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2) j) i).continuous
        (h.p3 i j 1 2).1 (h.p3 i j 2 1).1
    · change Integrable (fun x => pderiv i (pderiv j (fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y)) x ^ 2) volume
      rw [hsub 2 0]
      exact integrable_sq_sub2
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2) j) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0) j) i).continuous
        (h.p3 i j 2 0).1 (h.p3 i j 0 2).1
    · change Integrable (fun x => pderiv i (pderiv j (fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y)) x ^ 2) volume
      rw [hsub 0 1]
      exact integrable_sq_sub2
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0) j) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1) j) i).continuous
        (h.p3 i j 0 1).1 (h.p3 i j 1 0).1
  -- Integrate <curl ω, curl ω> = <curl(curl ω), ω> = <-Δ ω, ω> = ∑ ∫ |∇ ω_a|^2
  have hcω0 : ∀ a, Integrable (fun x => comp a (curl (curl u)) x ^ 2) volume := fun a => by
    have heq : (fun x => comp a (curl (curl u)) x ^ 2) = fun x => lapScalar (comp a u) x ^ 2 := by
      ext x; rw [curl_curl_eq_neg_lapScalar h.cd hdiv x a]; ring
    rw [heq]
    have h2' : (fun x => lapScalar (comp a u) x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a u)) x + pderiv 1 (pderiv 1 (comp a u)) x +
          pderiv 2 (pderiv 2 (comp a u)) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
    rw [h2']
    exact integrable_sq_sum3 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2).continuous
      (h.p2 0 0 a).1 (h.p2 1 1 a).1 (h.p2 2 2 a).1
  have hcω1 : ∀ i a, Integrable (fun x => pderiv i (comp a (curl (curl u))) x ^ 2) volume := fun i a => by
    have hfun : comp a (curl (curl u)) = fun y => -lapScalar (comp a u) y :=
      funext fun y => curl_curl_eq_neg_lapScalar h.cd hdiv y a
    have hpd : ∀ x, pderiv i (comp a (curl (curl u))) x =
        -(pderiv i (pderiv 0 (pderiv 0 (comp a u))) x + pderiv i (pderiv 1 (pderiv 1 (comp a u))) x +
          pderiv i (pderiv 2 (pderiv 2 (comp a u))) x) := fun x => by
      rw [hfun]
      have hd : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv j (pderiv j (comp a u))) x := fun j =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) j) j).differentiable (by simp) x
      have hlap_d : DifferentiableAt ℝ (lapScalar (comp a u)) x :=
        DifferentiableAt.fun_sum fun j _ => hd j
      rw [pderiv_neg hlap_d i]
      have hsum : pderiv i (lapScalar (comp a u)) x = ∑ j : Fin 3, pderiv i (pderiv j (pderiv j (comp a u))) x :=
        pderiv_sum Finset.univ (fun j _ => hd j) i
      rw [hsum, Fin.sum_univ_three]
    have hsq : (fun x => pderiv i (comp a (curl (curl u))) x ^ 2) =
        fun x => (pderiv i (pderiv 0 (pderiv 0 (comp a u))) x + pderiv i (pderiv 1 (pderiv 1 (comp a u))) x +
          pderiv i (pderiv 2 (pderiv 2 (comp a u))) x) ^ 2 := by ext x; rw [hpd x]; ring
    rw [hsq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2) i).continuous
      (h.p3 i 0 0 a).1 (h.p3 i 1 1 a).1 (h.p3 i 2 2 a).1
  have hibp := integral_inner_curl ((contDiff_curl hω_cd).of_le (le_infty 1)) (hω_cd.of_le (le_infty 1))
    hcω0 hcω1 hω0 hω1
  have hlhs : (fun x => ∑ a : Fin 3, comp a (curl (curl u)) x * comp a (curl (curl u)) x) =
      fun x => ∑ a : Fin 3, lapScalar (comp a u) x ^ 2 := by
    ext x; refine Finset.sum_congr rfl fun a _ => ?_
    rw [curl_curl_eq_neg_lapScalar h.cd hdiv x a]; ring
  have hrhs : (fun x => ∑ a : Fin 3, comp a (curl (curl (curl u))) x * comp a (curl u) x) =
      fun x => ∑ a : Fin 3, -(comp a (curl u) x * lapScalar (comp a (curl u)) x) := by
    ext x; refine Finset.sum_congr rfl fun a _ => ?_
    rw [curl_curl_eq_neg_lapScalar hω_cd (div_curl_eq_zero h.cd) x a]; ring
  rw [hlhs, hrhs] at hibp
  have hlapω_int : ∀ a, Integrable (fun x => lapScalar (comp a (curl u)) x ^ 2) volume := fun a => by
    have heq : (fun x => lapScalar (comp a (curl u)) x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a (curl u))) x + pderiv 1 (pderiv 1 (comp a (curl u))) x +
          pderiv 2 (pderiv 2 (comp a (curl u))) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
    rw [heq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) 2) 2).continuous
      (hω2 0 0 a) (hω2 1 1 a) (hω2 2 2 a)
  have hlapω_c : ∀ a, Continuous (lapScalar (comp a (curl u))) := fun a =>
    continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) j) j).continuous
  have hprod : ∀ a, Integrable (fun x => -(comp a (curl u) x * lapScalar (comp a (curl u)) x)) volume := fun a =>
    (integrable_mul_of_sq (contDiff_curl_comp h.cd a).continuous.aestronglyMeasurable
      (hlapω_c a).aestronglyMeasurable (hω0 a) (hlapω_int a)).neg
  rw [integral_finsetSum _ fun a _ => hprod a] at hibp
  rw [hibp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_neg, integral_inner_lapScalar (contDiff_curl_comp h.cd a) (hω0 a)
    (fun i => hω1 i a) (fun i => hω2 i i a), neg_neg]

-- Advection operator, vorticity PDE, and curl-of-vorticity PDE

def advect (u : E3 → E3) (x : E3) : E3 :=
  mk3 (∑ j : Fin 3, comp j u x * pderiv j (comp 0 u) x)
      (∑ j : Fin 3, comp j u x * pderiv j (comp 1 u) x)
      (∑ j : Fin 3, comp j u x * pderiv j (comp 2 u) x)

lemma comp_advect (u : E3 → E3) (x : E3) (k : Fin 3) :
    comp k (advect u) x = ∑ j : Fin 3, comp j u x * pderiv j (comp k u) x := by
  fin_cases k <;> rfl

lemma contDiff_advect {u : E3 → E3} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (advect u) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ (comp k (advect u)) := fun k => by
    have heq : comp k (advect u) = fun x => ∑ j : Fin 3, comp j u x * pderiv j (comp k u) x :=
      funext fun x => comp_advect u x k
    rw [heq]
    exact ContDiff.sum fun j _ => (contDiff_comp hu j).mul (contDiff_pderiv_infty (contDiff_comp hu k) j)
  have hpi : ContDiff ℝ ∞ (fun x : E3 => (fun k : Fin 3 => comp k (advect u) x)) :=
    contDiff_pi.mpr hc
  have heq : advect u = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv ∘
      (fun x : E3 => (fun k : Fin 3 => comp k (advect u) x)) := by ext x k; rfl
  rw [heq]
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

lemma contDiffOn_advect_uncurry {T : ℝ} {v : E3 → ℝ → E3}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) :
    ContDiffOn ℝ ∞ (fun q : E3 × ℝ => advect (v · q.2) q.1) (univ ×ˢ Ico 0 T) := by
  have hc : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => v q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hv
  have ha : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => ∑ j : Fin 3, v q.1 q.2 j * pderiv j (comp k (v · q.2)) q.1) (univ ×ˢ Ico 0 T) :=
    fun k => ContDiffOn.sum fun j _ => (hc j).mul (contDiffOn_pderiv_uncurry (hc k) j)
  exact contDiffOn_mk3 (ha 0) (ha 1) (ha 2)

lemma pderiv_lapScalar_comm {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : E3) :
    pderiv i (lapScalar f) x = lapScalar (pderiv i f) x := by
  have hd : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv j (pderiv j f)) x := fun j =>
    (contDiff_pderiv_infty (contDiff_pderiv_infty hf j) j).differentiable (by simp) x
  change pderiv i (fun y => ∑ j : Fin 3, pderiv j (pderiv j f) y) x = _
  rw [pderiv_sum Finset.univ (fun j _ => hd j) i, lapScalar]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := pderiv_comm ((contDiff_pderiv_infty hf j).of_le (le_infty 2)) i j x
  have h2 : pderiv i (pderiv j f) = pderiv j (pderiv i f) :=
    funext fun y => pderiv_comm (hf.of_le (le_infty 2)) i j y
  rw [h1, h2]

lemma vorticity_pde_curl {T : ℝ} {v : E3 → ℝ → E3} {p : E3 → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) (a : Fin 3) :
    HasDerivAt (fun s => curl (v · s) x a)
      (lapScalar (comp a (curl (v · t))) x - comp a (curl (advect (v · t))) x) t := by
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ContDiff ℝ ∞ (v · t) := contDiff_slice_space hv ht_ico
  have hp_s : ContDiff ℝ ∞ (p · t) := contDiff_slice_space hp ht_ico
  have hvc : ∀ k : Fin 3, ContDiff ℝ ∞ (comp k (v · t)) := fun k => contDiff_comp hv_s k
  have hvc_un : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => v q.1 q.2 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn hv
  have hdt : ∀ (k : Fin 3) (y : E3),
      deriv (fun s => v y s k) t =
        lapScalar (comp k (v · t)) y - pderiv k (p · t) y - comp k (advect (v · t)) y := fun k y => by
    have hns_y := congrArg (fun w : E3 => w k) (hns y t ht_ico)
    have hdw : derivWithin (v y ·) (Ici 0) t = deriv (v y ·) t := derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)
    have hdt_k : (deriv (v y ·) t) k = deriv (fun s => v y s k) t := by
      have hdiff_t : DifferentiableAt ℝ (v y ·) t :=
        ((contDiffAt_uncurry_Ioo hv y ht).differentiableAt (by simp)).comp t
          ((differentiableAt_const y).prodMk differentiableAt_id)
      exact ((projE3 k).hasFDerivAt.comp_hasDerivAt t hdiff_t.hasDerivAt).deriv.symm
    rw [hdw] at hns_y
    change (deriv (v y ·) t) k + (fderiv ℝ (v · t) y (v y t)) k =
      (Δ (v · t) y) k - gradient (p · t) y k at hns_y
    rw [hdt_k, fderiv_apply_comp (hv_s.differentiable (by simp) y) (v y t) k,
      laplacian_apply_eq_lapScalar (hv_s.of_le (le_infty 2)) y k,
      gradient_apply_eq_pderiv k] at hns_y
    rw [comp_advect]
    dsimp only [comp] at hns_y ⊢; linarith
  have hp_dt : ∀ (i k : Fin 3),
      pderiv i (fun y => deriv (fun s => v y s k) t) x =
        lapScalar (pderiv i (comp k (v · t))) x - pderiv i (pderiv k (p · t)) x -
        pderiv i (comp k (advect (v · t))) x := fun i k => by
    have hfn : (fun y => deriv (fun s => v y s k) t) =
        fun y => (lapScalar (comp k (v · t)) y - pderiv k (p · t) y) - comp k (advect (v · t)) y :=
      funext (hdt k)
    rw [hfn]
    have hd_lap : DifferentiableAt ℝ (lapScalar (comp k (v · t))) x :=
      DifferentiableAt.fun_sum fun j _ =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (hvc k) j) j).differentiable (by simp) x
    have hd_p : DifferentiableAt ℝ (pderiv k (p · t)) x :=
      (contDiff_pderiv_infty hp_s k).differentiable (by simp) x
    have hd_adv : DifferentiableAt ℝ (comp k (advect (v · t))) x :=
      (contDiff_comp (contDiff_advect hv_s) k).differentiable (by simp) x
    rw [pderiv_sub (hd_lap.fun_sub hd_p) hd_adv i, pderiv_sub hd_lap hd_p i,
      pderiv_lapScalar_comm (hvc k) i x]
  have hpair : ∀ (b c : Fin 3),
      HasDerivAt (fun s => pderiv b (comp c (v · s)) x - pderiv c (comp b (v · s)) x)
        (lapScalar (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y) x -
          (pderiv b (comp c (advect (v · t))) x - pderiv c (comp b (advect (v · t))) x)) t := fun b c => by
    have hd := (hasDerivAt_pderiv_comm (hvc_un c) x ht b).sub (hasDerivAt_pderiv_comm (hvc_un b) x ht c)
    refine hd.congr_deriv ?_
    rw [hp_dt b c, hp_dt c b, pderiv_comm (hp_s.of_le (le_infty 2)) b c x]
    have hlap_sub : lapScalar (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y) x =
        lapScalar (pderiv b (comp c (v · t))) x - lapScalar (pderiv c (comp b (v · t))) x := by
      simp only [lapScalar, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : pderiv j (fun y => pderiv b (comp c (v · t)) y - pderiv c (comp b (v · t)) y) =
          fun y => pderiv j (pderiv b (comp c (v · t))) y - pderiv j (pderiv c (comp b (v · t))) y :=
        funext fun y => pderiv_sub ((contDiff_pderiv_infty (hvc c) b).differentiable (by simp) y)
          ((contDiff_pderiv_infty (hvc b) c).differentiable (by simp) y) j
      rw [h1, pderiv_sub ((contDiff_pderiv_infty (contDiff_pderiv_infty (hvc c) b) j).differentiable (by simp) x)
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (hvc b) c) j).differentiable (by simp) x) j]
    rw [hlap_sub]; ring
  fin_cases a
  · exact hpair 1 2
  · exact hpair 2 0
  · exact hpair 0 1

lemma eta_pde_curl {T : ℝ} {v : E3 → ℝ → E3} {p : E3 → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (x : E3) {t : ℝ} (ht : t ∈ Ioo 0 T) (a : Fin 3) :
    HasDerivAt (fun s => curl (curl (v · s)) x a)
      (lapScalar (comp a (curl (curl (v · t)))) x - comp a (curl (curl (advect (v · t)))) x) t := by
  have ht_ico : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  have hv_s : ContDiff ℝ ∞ (v · t) := contDiff_slice_space hv ht_ico
  have hω_un : ∀ k : Fin 3, ContDiffOn ℝ ∞ (fun q : E3 × ℝ => curl (v · q.2) q.1 k) (univ ×ˢ Ico 0 T) :=
    fun k => (projE3 k).contDiff.comp_contDiffOn (contDiffOn_curl_uncurry hv)
  have hdt : ∀ (k : Fin 3) (y : E3),
      deriv (fun s => curl (v · s) y k) t =
        lapScalar (comp k (curl (v · t))) y - comp k (curl (advect (v · t))) y := fun k y =>
    (vorticity_pde_curl hns hv hp y ht k).deriv
  have hp_dt : ∀ (i k : Fin 3),
      pderiv i (fun y => deriv (fun s => curl (v · s) y k) t) x =
        lapScalar (pderiv i (comp k (curl (v · t)))) x - pderiv i (comp k (curl (advect (v · t)))) x := fun i k => by
    have hfn : (fun y => deriv (fun s => curl (v · s) y k) t) =
        fun y => lapScalar (comp k (curl (v · t))) y - comp k (curl (advect (v · t))) y := funext (hdt k)
    rw [hfn]
    have hd_lap : DifferentiableAt ℝ (lapScalar (comp k (curl (v · t)))) x :=
      DifferentiableAt.fun_sum fun j _ =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp hv_s k) j) j).differentiable (by simp) x
    have hd_adv : DifferentiableAt ℝ (comp k (curl (advect (v · t)))) x :=
      (contDiff_curl_comp (contDiff_advect hv_s) k).differentiable (by simp) x
    rw [pderiv_sub hd_lap hd_adv i, pderiv_lapScalar_comm (contDiff_curl_comp hv_s k) i x]
  have hpair : ∀ (b c : Fin 3),
      HasDerivAt (fun s => pderiv b (comp c (curl (v · s))) x - pderiv c (comp b (curl (v · s))) x)
        (lapScalar (fun y => pderiv b (comp c (curl (v · t))) y - pderiv c (comp b (curl (v · t))) y) x -
          (pderiv b (comp c (curl (advect (v · t)))) x - pderiv c (comp b (curl (advect (v · t)))) x)) t := fun b c => by
    have hd := (hasDerivAt_pderiv_comm (hω_un c) x ht b).sub (hasDerivAt_pderiv_comm (hω_un b) x ht c)
    refine hd.congr_deriv ?_
    rw [hp_dt b c, hp_dt c b]
    have hlap_sub : lapScalar (fun y => pderiv b (comp c (curl (v · t))) y - pderiv c (comp b (curl (v · t))) y) x =
        lapScalar (pderiv b (comp c (curl (v · t)))) x - lapScalar (pderiv c (comp b (curl (v · t)))) x := by
      simp only [lapScalar, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : pderiv j (fun y => pderiv b (comp c (curl (v · t))) y - pderiv c (comp b (curl (v · t))) y) =
          fun y => pderiv j (pderiv b (comp c (curl (v · t)))) y - pderiv j (pderiv c (comp b (curl (v · t)))) y :=
        funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_curl_comp hv_s c) b).differentiable (by simp) y)
          ((contDiff_pderiv_infty (contDiff_curl_comp hv_s b) c).differentiable (by simp) y) j
      rw [h1, pderiv_sub
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp hv_s c) b) j).differentiable (by simp) x)
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp hv_s b) c) j).differentiable (by simp) x) j]
    rw [hlap_sub]; ring
  fin_cases a
  · exact hpair 1 2
  · exact hpair 2 0
  · exact hpair 0 1

-- Reusable Cutoff-DCT Energy Identity for smooth time-dependent vector fields

private lemma cutoff_sq_diff_eq {T : ℝ} {W R_W : E3 → ℝ → E3}
    (hW : ContDiffOn ℝ ∞ (↿W) (univ ×ˢ Ico 0 T))
    (hRW : ContDiffOn ℝ ∞ (↿R_W) (univ ×ˢ Ico 0 T))
    (hderiv : ∀ x, ∀ s ∈ Ioo 0 T, ∀ k : Fin 3, HasDerivAt (fun r => W x r k) (R_W x s k) s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    {φ : E3 → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) {R : ℝ} (_hR : 0 < R)
    (hφ_out : ∀ x, 2 * R < ‖x‖ → φ x = 0) :
    (∫ x : E3, φ x * ∑ k : Fin 3, W x b k ^ 2) - (∫ x : E3, φ x * ∑ k : Fin 3, W x a k ^ 2) =
      ∫ s in a..b, (∫ x : E3, φ x * ∑ k : Fin 3, 2 * W x s k * R_W x s k) := by
  by_cases heq : a = b
  · subst heq; simp
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  let Y : ℝ → ℝ := fun s => ∫ x : E3, φ x * ∑ k : Fin 3, W x s k ^ 2
  let g : ℝ → ℝ := fun s => ∫ x : E3, φ x * ∑ k : Fin 3, 2 * W x s k * R_W x s k
  have hsub_ico : Icc a b ⊆ Ico 0 T := fun s hs => ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 hb⟩
  have hK : IsCompact (closedBall (0 : E3) (2 * R) ×ˢ Icc a b) :=
    (isCompact_closedBall (0 : E3) (2 * R)).prod isCompact_Icc
  have hcont_F : ContinuousOn (fun q : E3 × ℝ => φ q.1 * ∑ k : Fin 3, W q.1 q.2 k ^ 2)
      (univ ×ˢ Ico 0 T) :=
    (hφ_cd.continuous.comp continuous_fst).continuousOn.mul
      (continuousOn_finsetSum _ fun k _ => ((projE3 k).continuous.comp_continuousOn hW.continuousOn).pow 2)
  have hcont_G : ContinuousOn (fun q : E3 × ℝ => φ q.1 * ∑ k : Fin 3, 2 * W q.1 q.2 k * R_W q.1 q.2 k)
      (univ ×ˢ Ico 0 T) :=
    (hφ_cd.continuous.comp continuous_fst).continuousOn.mul
      (continuousOn_finsetSum _ fun k _ =>
        ((continuousOn_const.mul ((projE3 k).continuous.comp_continuousOn hW.continuousOn)).mul
          ((projE3 k).continuous.comp_continuousOn hRW.continuousOn)))
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hcont_F.mono (Set.prod_mono (subset_univ _) hsub_ico))
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hcont_G.mono (Set.prod_mono (subset_univ _) hsub_ico))
  let Bball : Set E3 := closedBall (0 : E3) (2 * R)
  have hB_meas : MeasurableSet Bball := measurableSet_closedBall
  have hB_fin : volume Bball < ⊤ := measure_closedBall_lt_top
  have hind_int : ∀ M : ℝ, Integrable (Bball.indicator (fun _ : E3 => M)) volume := fun M =>
    (integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas
  have hbound_F : ∀ s ∈ Icc a b, ∀ x : E3, ‖φ x * ∑ k : Fin 3, W x s k ^ 2‖ ≤ Bball.indicator (fun _ => max M1 0) x :=
    fun s hs x => by
      by_cases hx : x ∈ Bball
      · rw [indicator_of_mem hx]; exact (hM1 (x, s) ⟨hx, hs⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx]
        have hgt : 2 * R < ‖x‖ := by
          dsimp only [Bball] at hx; rw [mem_closedBall, dist_zero_right] at hx; linarith
        simp [hφ_out x hgt]
  have hbound_G : ∀ s ∈ Icc a b, ∀ x : E3, ‖φ x * ∑ k : Fin 3, 2 * W x s k * R_W x s k‖ ≤
      Bball.indicator (fun _ => max M2 0) x := fun s hs x => by
    by_cases hx : x ∈ Bball
    · rw [indicator_of_mem hx]; exact (hM2 (x, s) ⟨hx, hs⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx]
      have hgt : 2 * R < ‖x‖ := by
        dsimp only [Bball] at hx; rw [mem_closedBall, dist_zero_right] at hx; linarith
      simp [hφ_out x hgt]
  have hY_cont : ContinuousOn Y (Icc a b) := by
    refine continuousOn_of_dominated (bound := Bball.indicator (fun _ => max M1 0))
      (fun s hs => ?_) (fun s hs => Filter.Eventually.of_forall (hbound_F s hs)) (hind_int (max M1 0))
      (Filter.Eventually.of_forall fun x => ?_)
    · exact (continuousOn_univ.mp <| hcont_F.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x _ => ⟨trivial, hsub_ico hs⟩).aestronglyMeasurable
    · exact hcont_F.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨trivial, hsub_ico hs⟩
  have hg_cont : ContinuousOn g (Icc a b) := by
    refine continuousOn_of_dominated (bound := Bball.indicator (fun _ => max M2 0))
      (fun s hs => ?_) (fun s hs => Filter.Eventually.of_forall (hbound_G s hs)) (hind_int (max M2 0))
      (Filter.Eventually.of_forall fun x => ?_)
    · exact (continuousOn_univ.mp <| hcont_G.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x _ => ⟨trivial, hsub_ico hs⟩).aestronglyMeasurable
    · exact hcont_G.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨trivial, hsub_ico hs⟩
  have hY_deriv : ∀ s ∈ Ioo a b, HasDerivAt Y (g s) s := fun s hs => by
    set ε := min (s - a) (b - s)
    have hε : 0 < ε := lt_min (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
    have hball_sub : Metric.ball s ε ⊆ Ioo a b := fun r hr => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      exact ⟨by linarith [min_le_left (s - a) (b - s)], by linarith [min_le_right (s - a) (b - s)]⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r x => φ x * ∑ k : Fin 3, W x r k ^ 2)
      (F' := fun r x => φ x * ∑ k : Fin 3, 2 * W x r k * R_W x r k)
      (bound := Bball.indicator (fun _ => max M2 0))
      (Metric.ball_mem_nhds s hε)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr =>
        (continuousOn_univ.mp <| hcont_F.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨trivial, hsub_ico (Ioo_subset_Icc_self hr)⟩).aestronglyMeasurable)
      ?_ ?_ ?_ (hind_int (max M2 0)) ?_).2
    · exact (hind_int (max M1 0)).mono'
        ((continuousOn_univ.mp <| hcont_F.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x _ => ⟨trivial, hsub_ico (Ioo_subset_Icc_self hs)⟩).aestronglyMeasurable)
        (Filter.Eventually.of_forall (hbound_F s (Ioo_subset_Icc_self hs)))
    · exact (continuousOn_univ.mp <| hcont_G.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x _ => ⟨trivial, hsub_ico (Ioo_subset_Icc_self hs)⟩).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x r hr =>
        hbound_G r (Ioo_subset_Icc_self (hball_sub hr)) x
    · exact Filter.Eventually.of_forall fun x r hr => by
        have hr_ioo : r ∈ Ioo 0 T := ⟨lt_of_le_of_lt ha (hball_sub hr).1, lt_trans (hball_sub hr).2 hb⟩
        have hsum : HasDerivAt (fun t => ∑ k : Fin 3, W x t k ^ 2)
            (∑ k : Fin 3, 2 * W x r k * R_W x r k) r := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have h1 := (hderiv x r hr_ioo k).fun_pow 2
          refine h1.congr_deriv ?_; ring
        exact hsum.const_mul (φ x)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hY_cont hY_deriv
    (hg_cont.intervalIntegrable_of_Icc hab)).symm

lemma integral_sq_diff_eq {T : ℝ} {W R_W : E3 → ℝ → E3}
    (hW : ContDiffOn ℝ ∞ (↿W) (univ ×ˢ Ico 0 T))
    (hRW : ContDiffOn ℝ ∞ (↿R_W) (univ ×ˢ Ico 0 T))
    (hderiv : ∀ x, ∀ s ∈ Ioo 0 T, ∀ k : Fin 3, HasDerivAt (fun r => W x r k) (R_W x s k) s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hW2 : ∀ s ∈ Icc a b, ∀ k : Fin 3, Integrable (fun x => W x s k ^ 2) volume)
    (hF : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc a b,
      Integrable (fun x => ∑ k : Fin 3, 2 * W x s k * R_W x s k) volume ∧
      ∫ x : E3, |∑ k : Fin 3, 2 * W x s k * R_W x s k| ≤ M) :
    IntegrableOn (fun s => ∫ x : E3, ∑ k : Fin 3, 2 * W x s k * R_W x s k) (Ioc a b) volume ∧
      (∫ x : E3, ∑ k : Fin 3, W x b k ^ 2) - (∫ x : E3, ∑ k : Fin 3, W x a k ^ 2) =
        ∫ s in a..b, (∫ x : E3, ∑ k : Fin 3, 2 * W x s k * R_W x s k) := by
  obtain ⟨M, hM_nn, hFM⟩ := hF
  obtain ⟨Cφ, _, hcut⟩ := exists_smooth_cutoff
  have hphi_ex : ∀ n : ℕ, ∃ φ : E3 → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ (n + 1 : ℝ) → φ x = 1) ∧ (∀ x, 2 * (n + 1 : ℝ) < ‖x‖ → φ x = 0) := fun n => by
    obtain ⟨φ, hcd, _, h01, h1, hout, _⟩ := hcut (n + 1 : ℝ) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    exact ⟨φ, hcd, h01, h1, hout⟩
  choose φ hφ_cd hφ01 hφ1 hφout using hphi_ex
  let gn : ℕ → ℝ → ℝ := fun n s => ∫ x : E3, φ n x * ∑ k : Fin 3, 2 * W x s k * R_W x s k
  let g : ℝ → ℝ := fun s => ∫ x : E3, ∑ k : Fin 3, 2 * W x s k * R_W x s k
  have hdiff_n : ∀ n : ℕ,
      (∫ x : E3, φ n x * ∑ k : Fin 3, W x b k ^ 2) - (∫ x : E3, φ n x * ∑ k : Fin 3, W x a k ^ 2) =
        ∫ s in a..b, gn n s := fun n =>
    cutoff_sq_diff_eq hW hRW hderiv ha hab hb (hφ_cd n) (by positivity) (hφout n)
  have hY_lim : ∀ s ∈ Icc a b,
      Tendsto (fun n : ℕ => ∫ x : E3, φ n x * ∑ k : Fin 3, W x s k ^ 2)
        atTop (𝓝 (∫ x : E3, ∑ k : Fin 3, W x s k ^ 2)) := fun s hs => by
    have hsum_int : Integrable (fun x : E3 => ∑ k : Fin 3, W x s k ^ 2) volume :=
      integrable_finsetSum _ fun k _ => hW2 s hs k
    refine tendsto_integral_of_dominated_convergence (fun x => ∑ k : Fin 3, W x s k ^ 2)
      (fun n => (hφ_cd n).continuous.aestronglyMeasurable.mul hsum_int.aestronglyMeasurable)
      hsum_int (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · have hnn : 0 ≤ ∑ k : Fin 3, W x s k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (hφ01 n x).1 hnn)]
      exact mul_le_of_le_one_left hnn (hφ01 n x).2
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun n hn => ?_
      rw [hφ1 n x (by linarith [Nat.le_ceil ‖x‖, show (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]), one_mul]
  have hgn_lim : ∀ s ∈ Icc a b, Tendsto (fun n : ℕ => gn n s) atTop (𝓝 (g s)) := fun s hs => by
    have hF_int := (hFM s hs).1
    refine tendsto_integral_of_dominated_convergence (fun x => |∑ k : Fin 3, 2 * W x s k * R_W x s k|)
      (fun n => (hφ_cd n).continuous.aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
      hF_int.abs (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ01 n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hφ01 n x).2
    · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun n hn => ?_
      rw [hφ1 n x (by linarith [Nat.le_ceil ‖x‖, show (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]), one_mul]
  have hgn_cont : ∀ n : ℕ, ContinuousOn (gn n) (Icc a b) := fun n => by
    have hsub_ico : Icc a b ⊆ Ico 0 T := fun s hs => ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 hb⟩
    have hK : IsCompact (closedBall (0 : E3) (2 * (n + 1 : ℝ)) ×ˢ Icc a b) :=
      (isCompact_closedBall (0 : E3) (2 * (n + 1 : ℝ))).prod isCompact_Icc
    have hcont_G : ContinuousOn (fun q : E3 × ℝ => φ n q.1 * ∑ k : Fin 3, 2 * W q.1 q.2 k * R_W q.1 q.2 k)
        (univ ×ˢ Ico 0 T) :=
      ((hφ_cd n).continuous.comp continuous_fst).continuousOn.mul
        (continuousOn_finsetSum _ fun k _ =>
          ((continuousOn_const.mul ((projE3 k).continuous.comp_continuousOn hW.continuousOn)).mul
            ((projE3 k).continuous.comp_continuousOn hRW.continuousOn)))
    obtain ⟨Mn, hMn⟩ := hK.exists_bound_of_continuousOn (hcont_G.mono (Set.prod_mono (subset_univ _) hsub_ico))
    refine continuousOn_of_dominated (bound := (closedBall (0 : E3) (2 * (n + 1 : ℝ))).indicator (fun _ => max Mn 0))
      (fun s hs => (continuousOn_univ.mp <| hcont_G.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x _ => ⟨trivial, hsub_ico hs⟩).aestronglyMeasurable)
      (fun s hs => Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ closedBall (0 : E3) (2 * (n + 1 : ℝ))
        · rw [indicator_of_mem hx]; exact (hMn (x, s) ⟨hx, hs⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx]
          rw [mem_closedBall, dist_zero_right] at hx
          simp [hφout n x (by linarith)])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall)
      (Filter.Eventually.of_forall fun x =>
        hcont_G.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨trivial, hsub_ico hs⟩)
  have hgn_bd : ∀ (n : ℕ) (s : ℝ), s ∈ Icc a b → ‖gn n s‖ ≤ M := fun n s hs => by
    rw [Real.norm_eq_abs]
    have hF_int := (hFM s hs).1
    have hprod_int : Integrable (fun x : E3 => φ n x * ∑ k : Fin 3, 2 * W x s k * R_W x s k) volume :=
      hF_int.abs.mono' ((hφ_cd n).continuous.aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ01 n x).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hφ01 n x).2)
    calc |gn n s| ≤ ∫ x : E3, |φ n x * ∑ k : Fin 3, 2 * W x s k * R_W x s k| := abs_integral_le_integral_abs
      _ ≤ ∫ x : E3, |∑ k : Fin 3, 2 * W x s k * R_W x s k| := by
          refine integral_mono hprod_int.abs hF_int.abs fun x => ?_
          rw [abs_mul, abs_of_nonneg (hφ01 n x).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hφ01 n x).2
      _ ≤ M := (hFM s hs).2
  have hgn_meas : ∀ n : ℕ, AEStronglyMeasurable (gn n) (volume.restrict (Ioc a b)) := fun n =>
    ((hgn_cont n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc a b)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hgn_meas
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hgn_lim s (Ioc_subset_Icc_self hs))
  have hIoc_fin : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : IntegrableOn g (Ioc a b) volume :=
    (integrable_const M).mono' hg_meas (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
      have hlim_norm : Tendsto (fun n => ‖gn n s‖) atTop (𝓝 ‖g s‖) := (hgn_lim s (Ioc_subset_Icc_self hs)).norm
      exact le_of_tendsto hlim_norm (Filter.Eventually.of_forall fun n => hgn_bd n s (Ioc_subset_Icc_self hs)))
  have hint_lim : Tendsto (fun n : ℕ => ∫ s in a..b, gn n s) atTop (𝓝 (∫ s in a..b, g s)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact tendsto_integral_of_dominated_convergence (fun _ => M) hgn_meas (integrable_const M)
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hgn_bd n s (Ioc_subset_Icc_self hs))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hgn_lim s (Ioc_subset_Icc_self hs))
  have hlhs_lim : Tendsto (fun n : ℕ => (∫ x : E3, φ n x * ∑ k : Fin 3, W x b k ^ 2) -
      (∫ x : E3, φ n x * ∑ k : Fin 3, W x a k ^ 2)) atTop
      (𝓝 ((∫ x : E3, ∑ k : Fin 3, W x b k ^ 2) - (∫ x : E3, ∑ k : Fin 3, W x a k ^ 2))) :=
    (hY_lim b ⟨hab, le_rfl⟩).sub (hY_lim a ⟨le_rfl, hab⟩)
  refine ⟨hg_int, tendsto_nhds_unique hlhs_lim ?_⟩
  simpa [hdiff_n] using hint_lim

-- Advection H^2 integrability & L^2 bounds from H5Slice

lemma advect_H2_bounds {u : E3 → E3} {B : ℝ} (h : H5Slice u B) :
    (∀ a, Integrable (fun x => comp a (advect u) x ^ 2) volume ∧
      ∫ x, comp a (advect u) x ^ 2 ≤ 900 * B ^ 2) ∧
    (∀ i a, Integrable (fun x => pderiv i (comp a (advect u)) x ^ 2) volume ∧
      ∫ x, pderiv i (comp a (advect u)) x ^ 2 ≤ 3600 * B ^ 2) ∧
    (∀ i j a, Integrable (fun x => pderiv i (pderiv j (comp a (advect u))) x ^ 2) volume ∧
      ∫ x, pderiv i (pderiv j (comp a (advect u))) x ^ 2 ≤ 14400 * B ^ 2) := by
  obtain ⟨hL0, hL1, hL2⟩ := h5_linfty_bounds h
  set K := 10 * Real.sqrt B
  have hK2 : K ^ 2 = 100 * B := by dsimp only [K]; rw [mul_pow, Real.sq_sqrt h.B_nn]; ring
  have hmul_bd : ∀ {f g : E3 → ℝ}, Continuous f → Continuous g →
      (∀ x, |f x| ≤ K) → Integrable (fun x => g x ^ 2) volume → ∫ x, g x ^ 2 ≤ B →
      Integrable (fun x => (f x * g x) ^ 2) volume ∧ ∫ x, (f x * g x) ^ 2 ≤ 100 * B ^ 2 :=
    fun {f g} hf hg hfk hg2 hgB => by
      refine integrable_sq_le_of_abs_le (f := fun x => f x * g x) (hf.mul hg) (hg2.const_mul (100 * B))
        (by rw [integral_const_mul]; nlinarith [h.B_nn, hgB, show 100 * B ^ 2 = 100 * B * B by ring]) fun x => ?_
      have h1 : f x ^ 2 ≤ 100 * B := by
        rw [← hK2, ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hfk x) 2
      have : (f x * g x) ^ 2 = f x ^ 2 * g x ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hsum3_bd : ∀ {f0 f1 f2 : E3 → ℝ} {C : ℝ}, Continuous f0 → Continuous f1 → Continuous f2 →
      (Integrable (fun x => f0 x ^ 2) volume ∧ ∫ x, f0 x ^ 2 ≤ C) →
      (Integrable (fun x => f1 x ^ 2) volume ∧ ∫ x, f1 x ^ 2 ≤ C) →
      (Integrable (fun x => f2 x ^ 2) volume ∧ ∫ x, f2 x ^ 2 ≤ C) →
      Integrable (fun x => (f0 x + f1 x + f2 x) ^ 2) volume ∧ ∫ x, (f0 x + f1 x + f2 x) ^ 2 ≤ 9 * C :=
    fun {f0 f1 f2 C} c0 c1 c2 h0 h1 h2 => by
      have hint := integrable_sq_sum3 c0 c1 c2 h0.1 h1.1 h2.1
      refine ⟨hint, ?_⟩
      have hadd12 : Integrable (fun x => f0 x ^ 2 + f1 x ^ 2) volume := h0.1.add h1.1
      have hadd123 : Integrable (fun x => (f0 x ^ 2 + f1 x ^ 2) + f2 x ^ 2) volume := hadd12.add h2.1
      have hdom : Integrable (fun x => 3 * ((f0 x ^ 2 + f1 x ^ 2) + f2 x ^ 2)) volume := hadd123.const_mul 3
      have hle := integral_mono hint hdom fun x => by
        nlinarith [sq_nonneg (f0 x - f1 x), sq_nonneg (f1 x - f2 x), sq_nonneg (f2 x - f0 x)]
      have hia1 : ∫ x, ((f0 x ^ 2 + f1 x ^ 2) + f2 x ^ 2) = (∫ x, (f0 x ^ 2 + f1 x ^ 2)) + ∫ x, f2 x ^ 2 :=
        integral_add hadd12 h2.1
      have hia2 : ∫ x, (f0 x ^ 2 + f1 x ^ 2) = (∫ x, f0 x ^ 2) + ∫ x, f1 x ^ 2 := integral_add h0.1 h1.1
      rw [integral_const_mul, hia1, hia2] at hle
      linarith [h0.2, h1.2, h2.2]
  have hadd2_bd : ∀ {f0 f1 : E3 → ℝ} {C : ℝ}, Continuous f0 → Continuous f1 →
      (Integrable (fun x => f0 x ^ 2) volume ∧ ∫ x, f0 x ^ 2 ≤ C) →
      (Integrable (fun x => f1 x ^ 2) volume ∧ ∫ x, f1 x ^ 2 ≤ C) →
      Integrable (fun x => (f0 x + f1 x) ^ 2) volume ∧ ∫ x, (f0 x + f1 x) ^ 2 ≤ 4 * C :=
    fun {f0 f1 C} c0 c1 h0 h1 => by
      have hadd12 : Integrable (fun x => f0 x ^ 2 + f1 x ^ 2) volume := h0.1.add h1.1
      have hdom : Integrable (fun x => 2 * (f0 x ^ 2 + f1 x ^ 2)) volume := hadd12.const_mul 2
      have hint : Integrable (fun x => (f0 x + f1 x) ^ 2) volume :=
        hdom.mono' ((c0.add c1).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (f0 x - f1 x)])
      refine ⟨hint, ?_⟩
      have hle := integral_mono hint hdom fun x => by nlinarith [sq_nonneg (f0 x - f1 x)]
      have hia : ∫ x, (f0 x ^ 2 + f1 x ^ 2) = (∫ x, f0 x ^ 2) + ∫ x, f1 x ^ 2 := integral_add h0.1 h1.1
      rw [integral_const_mul, hia] at hle; linarith [h0.2, h1.2]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have heq : (fun x => comp a (advect u) x ^ 2) =
        fun x => (comp 0 u x * pderiv 0 (comp a u) x + comp 1 u x * pderiv 1 (comp a u) x +
          comp 2 u x * pderiv 2 (comp a u) x) ^ 2 := by
      ext x; rw [comp_advect, Fin.sum_univ_three]
    rw [heq]
    have ht : ∀ j : Fin 3, Integrable (fun x => (comp j u x * pderiv j (comp a u) x) ^ 2) volume ∧
        ∫ x, (comp j u x * pderiv j (comp a u) x) ^ 2 ≤ 100 * B ^ 2 := fun j =>
      hmul_bd (contDiff_comp h.cd j).continuous (contDiff_pderiv_infty (contDiff_comp h.cd a) j).continuous
        (hL0 j) (h.p1 j a).1 (h.p1 j a).2
    simpa [show (9 : ℝ) * (100 * B ^ 2) = 900 * B ^ 2 by ring] using
      hsum3_bd ((contDiff_comp h.cd 0).continuous.mul (contDiff_pderiv_infty (contDiff_comp h.cd a) 0).continuous)
        ((contDiff_comp h.cd 1).continuous.mul (contDiff_pderiv_infty (contDiff_comp h.cd a) 1).continuous)
        ((contDiff_comp h.cd 2).continuous.mul (contDiff_pderiv_infty (contDiff_comp h.cd a) 2).continuous)
        (ht 0) (ht 1) (ht 2)
  · intro i a
    have hpd : ∀ x, pderiv i (comp a (advect u)) x =
        ∑ k : Fin 3, (pderiv i (comp k u) x * pderiv k (comp a u) x +
          comp k u x * pderiv i (pderiv k (comp a u)) x) := fun x => by
      have hfn : comp a (advect u) = fun y => ∑ k : Fin 3, comp k u y * pderiv k (comp a u) y :=
        funext fun y => comp_advect u y a
      rw [hfn, pderiv_sum Finset.univ (fun k _ =>
        ((contDiff_comp h.cd k).differentiable (by simp) x).fun_mul
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) x)) i]
      refine Finset.sum_congr rfl fun k _ =>
        pderiv_mul ((contDiff_comp h.cd k).differentiable (by simp) x)
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) x) i
    have ht : ∀ k : Fin 3,
        Integrable (fun x => (pderiv i (comp k u) x * pderiv k (comp a u) x +
          comp k u x * pderiv i (pderiv k (comp a u)) x) ^ 2) volume ∧
        ∫ x, (pderiv i (comp k u) x * pderiv k (comp a u) x +
          comp k u x * pderiv i (pderiv k (comp a u)) x) ^ 2 ≤ 400 * B ^ 2 := fun k => by
      have ha := hmul_bd (contDiff_pderiv_infty (contDiff_comp h.cd k) i).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd a) k).continuous (hL1 i k) (h.p1 k a).1 (h.p1 k a).2
      have hb := hmul_bd (contDiff_comp h.cd k).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) i).continuous
        (hL0 k) (h.p2 i k a).1 (h.p2 i k a).2
      simpa [show (4 : ℝ) * (100 * B ^ 2) = 400 * B ^ 2 by ring] using
        hadd2_bd ((contDiff_pderiv_infty (contDiff_comp h.cd k) i).continuous.mul
            (contDiff_pderiv_infty (contDiff_comp h.cd a) k).continuous)
          ((contDiff_comp h.cd k).continuous.mul
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) i).continuous) ha hb
    have heq : (fun x => pderiv i (comp a (advect u)) x ^ 2) =
        fun x => ((pderiv i (comp 0 u) x * pderiv 0 (comp a u) x + comp 0 u x * pderiv i (pderiv 0 (comp a u)) x) +
          (pderiv i (comp 1 u) x * pderiv 1 (comp a u) x + comp 1 u x * pderiv i (pderiv 1 (comp a u)) x) +
          (pderiv i (comp 2 u) x * pderiv 2 (comp a u) x + comp 2 u x * pderiv i (pderiv 2 (comp a u)) x)) ^ 2 := by
      ext x; rw [hpd x, Fin.sum_univ_three]
    rw [heq]
    simpa [show (9 : ℝ) * (400 * B ^ 2) = 3600 * B ^ 2 by ring] using
      hsum3_bd (((contDiff_pderiv_infty (contDiff_comp h.cd 0) i).continuous.mul
          (contDiff_pderiv_infty (contDiff_comp h.cd a) 0).continuous).add
        ((contDiff_comp h.cd 0).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) i).continuous))
        (((contDiff_pderiv_infty (contDiff_comp h.cd 1) i).continuous.mul
          (contDiff_pderiv_infty (contDiff_comp h.cd a) 1).continuous).add
        ((contDiff_comp h.cd 1).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) i).continuous))
        (((contDiff_pderiv_infty (contDiff_comp h.cd 2) i).continuous.mul
          (contDiff_pderiv_infty (contDiff_comp h.cd a) 2).continuous).add
        ((contDiff_comp h.cd 2).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) i).continuous))
        (ht 0) (ht 1) (ht 2)
  · intro i j a
    have hpd1 : pderiv j (comp a (advect u)) = fun y => ∑ k : Fin 3,
        (pderiv j (comp k u) y * pderiv k (comp a u) y + comp k u y * pderiv j (pderiv k (comp a u)) y) := by
      ext y
      have hfn : comp a (advect u) = fun z => ∑ k : Fin 3, comp k u z * pderiv k (comp a u) z :=
        funext fun z => comp_advect u z a
      rw [hfn, pderiv_sum Finset.univ (fun k _ =>
        ((contDiff_comp h.cd k).differentiable (by simp) y).fun_mul
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) y)) j]
      exact Finset.sum_congr rfl fun k _ =>
        pderiv_mul ((contDiff_comp h.cd k).differentiable (by simp) y)
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) y) j
    have hpd2 : ∀ x, pderiv i (pderiv j (comp a (advect u))) x = ∑ k : Fin 3,
        ((pderiv i (pderiv j (comp k u)) x * pderiv k (comp a u) x +
          pderiv j (comp k u) x * pderiv i (pderiv k (comp a u)) x) +
        (pderiv i (comp k u) x * pderiv j (pderiv k (comp a u)) x +
          comp k u x * pderiv i (pderiv j (pderiv k (comp a u))) x)) := fun x => by
      rw [hpd1, pderiv_sum Finset.univ (fun k _ =>
        (((contDiff_pderiv_infty (contDiff_comp h.cd k) j).differentiable (by simp) x).fun_mul
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) x)).fun_add
        (((contDiff_comp h.cd k).differentiable (by simp) x).fun_mul
          ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j).differentiable (by simp) x))) i]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderiv_add
        (((contDiff_pderiv_infty (contDiff_comp h.cd k) j).differentiable (by simp) x).fun_mul
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) x))
        (((contDiff_comp h.cd k).differentiable (by simp) x).fun_mul
          ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j).differentiable (by simp) x)) i,
        pderiv_mul ((contDiff_pderiv_infty (contDiff_comp h.cd k) j).differentiable (by simp) x)
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) x) i,
        pderiv_mul ((contDiff_comp h.cd k).differentiable (by simp) x)
          ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j).differentiable (by simp) x) i]
    have ht : ∀ k : Fin 3,
        Integrable (fun x => ((pderiv i (pderiv j (comp k u)) x * pderiv k (comp a u) x +
          pderiv j (comp k u) x * pderiv i (pderiv k (comp a u)) x) +
        (pderiv i (comp k u) x * pderiv j (pderiv k (comp a u)) x +
          comp k u x * pderiv i (pderiv j (pderiv k (comp a u))) x)) ^ 2) volume ∧
        ∫ x, ((pderiv i (pderiv j (comp k u)) x * pderiv k (comp a u) x +
          pderiv j (comp k u) x * pderiv i (pderiv k (comp a u)) x) +
        (pderiv i (comp k u) x * pderiv j (pderiv k (comp a u)) x +
          comp k u x * pderiv i (pderiv j (pderiv k (comp a u))) x)) ^ 2 ≤ 1600 * B ^ 2 := fun k => by
      have c1 : Continuous fun x => pderiv i (pderiv j (comp k u)) x * pderiv k (comp a u) x :=
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd k) j) i).continuous.mul
          (contDiff_pderiv_infty (contDiff_comp h.cd a) k).continuous
      have c2 : Continuous fun x => pderiv j (comp k u) x * pderiv i (pderiv k (comp a u)) x :=
        (contDiff_pderiv_infty (contDiff_comp h.cd k) j).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) i).continuous
      have c3 : Continuous fun x => pderiv i (comp k u) x * pderiv j (pderiv k (comp a u)) x :=
        (contDiff_pderiv_infty (contDiff_comp h.cd k) i).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j).continuous
      have c4 : Continuous fun x => comp k u x * pderiv i (pderiv j (pderiv k (comp a u))) x :=
        (contDiff_comp h.cd k).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j) i).continuous
      have b1 := hmul_bd (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd k) j) i).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd a) k).continuous (hL2 i j k) (h.p1 k a).1 (h.p1 k a).2
      have b2 := hmul_bd (contDiff_pderiv_infty (contDiff_comp h.cd k) j).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) i).continuous
        (hL1 j k) (h.p2 i k a).1 (h.p2 i k a).2
      have b3 := hmul_bd (contDiff_pderiv_infty (contDiff_comp h.cd k) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j).continuous
        (hL1 i k) (h.p2 j k a).1 (h.p2 j k a).2
      have b4 := hmul_bd (contDiff_comp h.cd k).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j) i).continuous
        (hL0 k) (h.p3 i j k a).1 (h.p3 i j k a).2
      have b12 := hadd2_bd c1 c2 b1 b2
      have b34 := hadd2_bd c3 c4 b3 b4
      simpa [show (4 : ℝ) * (4 * (100 * B ^ 2)) = 1600 * B ^ 2 by ring] using
        hadd2_bd (c1.add c2) (c3.add c4) b12 b34
    have hc_k : ∀ k : Fin 3, Continuous fun x =>
        (pderiv i (pderiv j (comp k u)) x * pderiv k (comp a u) x +
          pderiv j (comp k u) x * pderiv i (pderiv k (comp a u)) x) +
        (pderiv i (comp k u) x * pderiv j (pderiv k (comp a u)) x +
          comp k u x * pderiv i (pderiv j (pderiv k (comp a u))) x) := fun k =>
      (((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd k) j) i).continuous.mul
        (contDiff_pderiv_infty (contDiff_comp h.cd a) k).continuous).add
       ((contDiff_pderiv_infty (contDiff_comp h.cd k) j).continuous.mul
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) i).continuous)).add
      (((contDiff_pderiv_infty (contDiff_comp h.cd k) i).continuous.mul
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j).continuous).add
       ((contDiff_comp h.cd k).continuous.mul
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j) i).continuous))
    have heq : (fun x => pderiv i (pderiv j (comp a (advect u))) x ^ 2) = fun x =>
        (((pderiv i (pderiv j (comp 0 u)) x * pderiv 0 (comp a u) x +
          pderiv j (comp 0 u) x * pderiv i (pderiv 0 (comp a u)) x) +
        (pderiv i (comp 0 u) x * pderiv j (pderiv 0 (comp a u)) x +
          comp 0 u x * pderiv i (pderiv j (pderiv 0 (comp a u))) x)) +
        ((pderiv i (pderiv j (comp 1 u)) x * pderiv 1 (comp a u) x +
          pderiv j (comp 1 u) x * pderiv i (pderiv 1 (comp a u)) x) +
        (pderiv i (comp 1 u) x * pderiv j (pderiv 1 (comp a u)) x +
          comp 1 u x * pderiv i (pderiv j (pderiv 1 (comp a u))) x)) +
        ((pderiv i (pderiv j (comp 2 u)) x * pderiv 2 (comp a u) x +
          pderiv j (comp 2 u) x * pderiv i (pderiv 2 (comp a u)) x) +
        (pderiv i (comp 2 u) x * pderiv j (pderiv 2 (comp a u)) x +
          comp 2 u x * pderiv i (pderiv j (pderiv 2 (comp a u))) x))) ^ 2 := by
      ext x; rw [hpd2 x, Fin.sum_univ_three]
    rw [heq]
    simpa [show (9 : ℝ) * (1600 * B ^ 2) = 14400 * B ^ 2 by ring] using
      hsum3_bd (hc_k 0) (hc_k 1) (hc_k 2) (ht 0) (ht 1) (ht 2)

-- Module 4 Key Estimate: Enstrophy RHS <= 0 when ||u||_{L^3} <= 1

lemma enstrophy_rhs_nonpos {u : E3 → E3} {B : ℝ} (h : H5Slice u B) (hdiv : ∀ x, ∇⬝ u x = 0)
    (hL3 : Integrable (fun x => ‖u x‖ ^ 3) volume ∧ ∫ x : E3, ‖u x‖ ^ 3 ≤ 1) :
    ∫ x : E3, ∑ a : Fin 3, 2 * comp a (curl u) x *
      (lapScalar (comp a (curl u)) x - comp a (curl (advect u)) x) ≤ 0 := by
  obtain ⟨hN0, hN1, _⟩ := advect_H2_bounds h
  have hω0 : ∀ a, Integrable (fun x => comp a (curl u) x ^ 2) volume := fun a => by
    fin_cases a
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2).continuous (h.p1 1 2).1 (h.p1 2 1).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0).continuous (h.p1 2 0).1 (h.p1 0 2).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1).continuous (h.p1 0 1).1 (h.p1 1 0).1
  have hω1 : ∀ i a, Integrable (fun x => pderiv i (comp a (curl u)) x ^ 2) volume := fun i a => by
    have hsub : ∀ b c : Fin 3, pderiv i (fun y => pderiv b (comp c u) y - pderiv c (comp b u) y) =
        fun y => pderiv i (pderiv b (comp c u)) y - pderiv i (pderiv c (comp b u)) y := fun b c =>
      funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp h.cd c) b).differentiable (by simp) y)
        ((contDiff_pderiv_infty (contDiff_comp h.cd b) c).differentiable (by simp) y) i
    fin_cases a
    · change Integrable (fun x => pderiv i (fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y) x ^ 2) volume
      rw [hsub 1 2]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2) i).continuous (h.p2 i 1 2).1 (h.p2 i 2 1).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y) x ^ 2) volume
      rw [hsub 2 0]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0) i).continuous (h.p2 i 2 0).1 (h.p2 i 0 2).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y) x ^ 2) volume
      rw [hsub 0 1]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1) i).continuous (h.p2 i 0 1).1 (h.p2 i 1 0).1
  have hω2 : ∀ i j a, Integrable (fun x => pderiv i (pderiv j (comp a (curl u))) x ^ 2) volume := fun i j a => by
    have hsub : ∀ b c : Fin 3,
        pderiv i (pderiv j (fun y => pderiv b (comp c u) y - pderiv c (comp b u) y)) =
          fun y => pderiv i (pderiv j (pderiv b (comp c u))) y - pderiv i (pderiv j (pderiv c (comp b u))) y := fun b c => by
      have h1 : pderiv j (fun y => pderiv b (comp c u) y - pderiv c (comp b u) y) =
          fun y => pderiv j (pderiv b (comp c u)) y - pderiv j (pderiv c (comp b u)) y :=
        funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp h.cd c) b).differentiable (by simp) y)
          ((contDiff_pderiv_infty (contDiff_comp h.cd b) c).differentiable (by simp) y) j
      rw [h1]
      exact funext fun y => pderiv_sub
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd c) b) j).differentiable (by simp) y)
        ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd b) c) j).differentiable (by simp) y) i
    fin_cases a
    · change Integrable (fun x => pderiv i (pderiv j (fun y => pderiv 1 (comp 2 u) y - pderiv 2 (comp 1 u) y)) x ^ 2) volume
      rw [hsub 1 2]
      exact integrable_sq_sub2
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 1) j) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 2) j) i).continuous
        (h.p3 i j 1 2).1 (h.p3 i j 2 1).1
    · change Integrable (fun x => pderiv i (pderiv j (fun y => pderiv 2 (comp 0 u) y - pderiv 0 (comp 2 u) y)) x ^ 2) volume
      rw [hsub 2 0]
      exact integrable_sq_sub2
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 2) j) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 2) 0) j) i).continuous
        (h.p3 i j 2 0).1 (h.p3 i j 0 2).1
    · change Integrable (fun x => pderiv i (pderiv j (fun y => pderiv 0 (comp 1 u) y - pderiv 1 (comp 0 u) y)) x ^ 2) volume
      rw [hsub 0 1]
      exact integrable_sq_sub2
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 1) 0) j) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd 0) 1) j) i).continuous
        (h.p3 i j 0 1).1 (h.p3 i j 1 0).1
  have hlapω_int : ∀ a, Integrable (fun x => lapScalar (comp a (curl u)) x ^ 2) volume := fun a => by
    have heq : (fun x => lapScalar (comp a (curl u)) x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a (curl u))) x + pderiv 1 (pderiv 1 (comp a (curl u))) x +
          pderiv 2 (pderiv 2 (comp a (curl u))) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
    rw [heq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) 2) 2).continuous
      (hω2 0 0 a) (hω2 1 1 a) (hω2 2 2 a)
  have hcN_int : ∀ a, Integrable (fun x => comp a (curl (advect u)) x ^ 2) volume := fun a => by
    fin_cases a
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h.cd) 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h.cd) 1) 2).continuous (hN1 1 2).1 (hN1 2 1).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h.cd) 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h.cd) 2) 0).continuous (hN1 2 0).1 (hN1 0 2).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h.cd) 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h.cd) 0) 1).continuous (hN1 0 1).1 (hN1 1 0).1
  have hlapω_cont : ∀ a, Continuous (lapScalar (comp a (curl u))) := fun a =>
    continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h.cd a) j) j).continuous
  have hint_t1_a : ∀ a, Integrable (fun x => comp a (curl u) x * lapScalar (comp a (curl u)) x) volume := fun a =>
    integrable_mul_of_sq (contDiff_curl_comp h.cd a).continuous.aestronglyMeasurable
      (hlapω_cont a).aestronglyMeasurable (hω0 a) (hlapω_int a)
  have hint_t1 : Integrable (fun x => ∑ a : Fin 3, comp a (curl u) x * lapScalar (comp a (curl u)) x) volume :=
    integrable_finsetSum _ fun a _ => hint_t1_a a
  have hint_t2 : Integrable (fun x => ∑ a : Fin 3, comp a (curl u) x * comp a (curl (advect u)) x) volume :=
    integrable_finsetSum _ fun a _ =>
      integrable_mul_of_sq (contDiff_curl_comp h.cd a).continuous.aestronglyMeasurable
        (contDiff_curl_comp (contDiff_advect h.cd) a).continuous.aestronglyMeasurable
        (hω0 a) (hcN_int a)
  have hsplit : (fun x => ∑ a : Fin 3, 2 * comp a (curl u) x * (lapScalar (comp a (curl u)) x - comp a (curl (advect u)) x)) =
      fun x => 2 * ((∑ a : Fin 3, comp a (curl u) x * lapScalar (comp a (curl u)) x) -
        (∑ a : Fin 3, comp a (curl u) x * comp a (curl (advect u)) x)) := by
    ext x; rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit, integral_const_mul, integral_sub hint_t1 hint_t2]
  -- Evaluate first integral = -D where D = ∫ ∑ (Δ u_a)^2
  set D := ∫ x : E3, ∑ a : Fin 3, lapScalar (comp a u) x ^ 2
  have hD_nn : 0 ≤ D := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm1 : ∫ x : E3, ∑ a : Fin 3, comp a (curl u) x * lapScalar (comp a (curl u)) x = -D := by
    rw [integral_finsetSum _ fun a _ => hint_t1_a a]
    have heach : ∀ a : Fin 3, ∫ x : E3, comp a (curl u) x * lapScalar (comp a (curl u)) x =
        -∫ x : E3, gradSq (comp a (curl u)) x := fun a =>
      integral_inner_lapScalar (contDiff_curl_comp h.cd a) (hω0 a) (fun i => hω1 i a) (fun i => hω2 i i a)
    simp_rw [heach, Finset.sum_neg_distrib, integral_grad_curl_eq_lap h hdiv]
    rfl
  -- Evaluate second integral via integral_inner_curl: - ∫ <ω, curl N> = ∫ <Δ u, N>
  have hterm2_eq : -(∫ x : E3, ∑ a : Fin 3, comp a (curl u) x * comp a (curl (advect u)) x) =
      ∫ x : E3, ∑ a : Fin 3, lapScalar (comp a u) x * comp a (advect u) x := by
    rw [integral_inner_curl ((contDiff_curl h.cd).of_le (le_infty 1)) ((contDiff_advect h.cd).of_le (le_infty 1))
      hω0 hω1 (fun a => (hN0 a).1) (fun i a => (hN1 i a).1), ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [curl_curl_eq_neg_lapScalar h.cd hdiv x a]; ring
  -- Bound ∫ <Δ u, N> <= D via Holder (2,3,6) + sobolev_L6_finset_sum
  have hlap_int : ∀ a, Integrable (fun x => lapScalar (comp a u) x ^ 2) volume := fun a => by
    have heq : (fun x => lapScalar (comp a u) x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a u)) x + pderiv 1 (pderiv 1 (comp a u)) x +
          pderiv 2 (pderiv 2 (comp a u)) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
    rw [heq]
    exact integrable_sq_sum3 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2).continuous
      (h.p2 0 0 a).1 (h.p2 1 1 a).1 (h.p2 2 2 a).1
  let fa : E3 → ℝ := fun x => Real.sqrt (∑ a : Fin 3, lapScalar (comp a u) x ^ 2)
  let fb : E3 → ℝ := fun x => ‖u x‖
  let fc : E3 → ℝ := fun x => Real.sqrt (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2)
  have hsob := sobolev_L6_finset_sum (Finset.univ : Finset (Fin 3 × Fin 3))
    (f := fun p => pderiv p.2 (comp p.1 u))
    (fun p _ => (contDiff_pderiv_infty (contDiff_comp h.cd p.1) p.2).of_le (le_infty 1))
    (fun p _ => (h.p1 p.2 p.1).1) (fun p _ j => (h.p2 j p.2 p.1).1)
  have hsob_rhs : (∑ p : Fin 3 × Fin 3, ∫ x : E3, gradSq (pderiv p.2 (comp p.1 u)) x) = D := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a : Fin 3, ∑ j : Fin 3, ∫ x : E3, gradSq (pderiv j (comp a u)) x =
        ∫ x : E3, lapScalar (comp a u) x ^ 2 := fun a => by
      have hs : ∀ j : Fin 3, ∫ x : E3, gradSq (pderiv j (comp a u)) x =
          ∑ k : Fin 3, ∫ x : E3, pderiv k (pderiv j (comp a u)) x ^ 2 := fun j =>
        integral_finsetSum _ fun k _ => (h.p2 k j a).1
      simp_rw [hs]; rw [Finset.sum_comm]
      exact integral_hessian_eq_lapScalar_sq (contDiff_comp h.cd a) (fun i => (h.p1 i a).1)
        (fun i j => (h.p2 i j a).1) (fun i j k => (h.p3 i j k a).1)
    simp_rw [hinner]
    exact (integral_finsetSum _ fun a _ => hlap_int a).symm
  have hfc6_eq : (fun x => fc x ^ 6) = fun x => (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2) ^ 3 := by
    ext x
    have hnn : 0 ≤ ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc fc x ^ 6 = ((Real.sqrt (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2)) ^ 2) ^ 3 := by ring
      _ = (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2) ^ 3 := by rw [Real.sq_sqrt hnn]
  have hfa2_eq : (fun x => fa x ^ 2) = fun x => ∑ a : Fin 3, lapScalar (comp a u) x ^ 2 := by
    ext x; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hhold := holder_2_3_6 (μ := volume) (a := fa) (b := fb) (c := fc)
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun a _ =>
      (continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) j) j).continuous).pow 2)).aestronglyMeasurable
    h.cd.continuous.norm.aestronglyMeasurable
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ =>
      (contDiff_pderiv_infty (contDiff_comp h.cd p.1) p.2).continuous.pow 2)).aestronglyMeasurable
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (by rw [hfa2_eq]; exact integrable_finsetSum _ fun a _ => hlap_int a)
    hL3.1 (by rw [hfc6_eq]; exact hsob.1)
  have hhold_le : ∫ x : E3, fa x * fb x * fc x ≤ D := by
    have h6 : (∫ x : E3, fa x * fb x * fc x) ^ 6 ≤ D ^ 6 := by
      have hbd := hhold.2
      rw [hfa2_eq, hfc6_eq] at hbd
      have hfc_le : ∫ x : E3, (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2) ^ 3 ≤ (3 / 4 : ℝ) * D ^ 3 := by
        rw [← hsob_rhs]; exact hsob.2
      have hL3_nn : 0 ≤ ∫ x : E3, ‖u x‖ ^ 3 := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3
      have hL3_sq : (∫ x : E3, ‖u x‖ ^ 3) ^ 2 ≤ 1 := by nlinarith [hL3.2]
      calc (∫ x : E3, fa x * fb x * fc x) ^ 6
          ≤ D ^ 3 * (∫ x : E3, ‖u x‖ ^ 3) ^ 2 * ∫ x : E3, (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2) ^ 3 := hbd
        _ ≤ D ^ 3 * 1 * ((3 / 4 : ℝ) * D ^ 3) := by
            have h1 : D ^ 3 * (∫ x : E3, ‖u x‖ ^ 3) ^ 2 ≤ D ^ 3 * 1 :=
              mul_le_mul_of_nonneg_left hL3_sq (pow_nonneg hD_nn 3)
            exact mul_le_mul h1 hfc_le (integral_nonneg fun _ => by positivity) (by positivity)
        _ = (3 / 4 : ℝ) * D ^ 6 := by ring
        _ ≤ D ^ 6 := by nlinarith [pow_nonneg hD_nn 6]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt hD_nn (by norm_num : 6 ≠ 0)
    linarith
  have hpt_adv : ∀ x : E3, ∑ a : Fin 3, lapScalar (comp a u) x * comp a (advect u) x ≤ fa x * fb x * fc x := fun x => by
    have hcs_a : ∀ a : Fin 3, |comp a (advect u) x| ≤ fb x * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2) := fun a => by
      rw [comp_advect]
      have h1 : (∑ j : Fin 3, comp j u x * pderiv j (comp a u) x) ^ 2 ≤
          (∑ j : Fin 3, comp j u x ^ 2) * (∑ j : Fin 3, pderiv j (comp a u) x ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => comp j u x) (fun j => pderiv j (comp a u) x)
      have hnorm : ∑ j : Fin 3, comp j u x ^ 2 = fb x ^ 2 := by
        dsimp only [fb, comp]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm] at h1
      have hrhs_nn : 0 ≤ fb x * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2) :=
        mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      have hsq : |∑ j : Fin 3, comp j u x * pderiv j (comp a u) x| ^ 2 ≤
          (fb x * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact h1
      nlinarith [abs_nonneg (∑ j : Fin 3, comp j u x * pderiv j (comp a u) x)]
    have hstep1 : ∑ a : Fin 3, lapScalar (comp a u) x * comp a (advect u) x ≤
        fb x * ∑ a : Fin 3, |lapScalar (comp a u) x| * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      calc lapScalar (comp a u) x * comp a (advect u) x
          ≤ |lapScalar (comp a u) x * comp a (advect u) x| := le_abs_self _
        _ = |lapScalar (comp a u) x| * |comp a (advect u) x| := abs_mul _ _
        _ ≤ |lapScalar (comp a u) x| * (fb x * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs_a a) (abs_nonneg _)
        _ = fb x * (|lapScalar (comp a u) x| * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2)) := by ring
    have hcs_outer : (∑ a : Fin 3, |lapScalar (comp a u) x| * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2)) ^ 2 ≤
        (fa x * fc x) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun a : Fin 3 => |lapScalar (comp a u) x|)
        (fun a : Fin 3 => Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2))
      have hl : ∑ a : Fin 3, |lapScalar (comp a u) x| ^ 2 = fa x ^ 2 := by
        simp_rw [sq_abs]; exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      have hr : ∑ a : Fin 3, (Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2)) ^ 2 = fc x ^ 2 := by
        simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        dsimp only [fc]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
      rw [hl, hr, ← mul_pow] at h1; exact h1
    have houter : ∑ a : Fin 3, |lapScalar (comp a u) x| * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2) ≤
        fa x * fc x := by
      have hnn1 : 0 ≤ ∑ a : Fin 3, |lapScalar (comp a u) x| * Real.sqrt (∑ j : Fin 3, pderiv j (comp a u) x ^ 2) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ fa x * fc x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    calc ∑ a : Fin 3, lapScalar (comp a u) x * comp a (advect u) x
        ≤ fb x * (fa x * fc x) := hstep1.trans (mul_le_mul_of_nonneg_left houter (norm_nonneg _))
      _ = fa x * fb x * fc x := by ring
  have hint_adv : Integrable (fun x => ∑ a : Fin 3, lapScalar (comp a u) x * comp a (advect u) x) volume :=
    integrable_finsetSum _ fun a _ =>
      integrable_mul_of_sq
        (continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) j) j).continuous).aestronglyMeasurable
        (contDiff_comp (contDiff_advect h.cd) a).continuous.aestronglyMeasurable (hlap_int a) (hN0 a).1
  have hterm2_le : -(∫ x : E3, ∑ a : Fin 3, comp a (curl u) x * comp a (curl (advect u)) x) ≤ D := by
    rw [hterm2_eq]
    exact (integral_mono hint_adv hhold.1 hpt_adv).trans hhold_le
  linarith

-- =========================================================================
-- MODULE 5: Curl-of-Vorticity (Delta v) Estimate & Integral Gronwall
-- =========================================================================

lemma integral_inner_curl_curl_eq_grad_inner {u : E3 → E3} {B : ℝ} (h : H5Slice u B)
    (hdiv : ∀ x, ∇⬝ u x = 0) :
    ∫ x : E3, ∑ a : Fin 3, comp a (curl (curl u)) x * comp a (curl (curl (advect u))) x =
      ∫ x : E3, ∑ a : Fin 3, ∑ j : Fin 3,
        pderiv j (comp a (curl (curl u))) x * pderiv j (comp a (advect u)) x := by
  obtain ⟨hN0, hN1, hN2⟩ := advect_H2_bounds h
  let η : E3 → E3 := curl (curl u)
  let N : E3 → E3 := advect u
  have hη_cd : ContDiff ℝ ∞ η := contDiff_curl (contDiff_curl h.cd)
  have hN_cd : ContDiff ℝ ∞ N := contDiff_advect h.cd
  have hη_eq : ∀ a x, comp a η x = -lapScalar (comp a u) x := fun a x => curl_curl_eq_neg_lapScalar h.cd hdiv x a
  have hη0 : ∀ a, Integrable (fun x => comp a η x ^ 2) volume := fun a => by
    have heq : (fun x => comp a η x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a u)) x + pderiv 1 (pderiv 1 (comp a u)) x +
          pderiv 2 (pderiv 2 (comp a u)) x) ^ 2 := by
      ext x; rw [hη_eq a x]; simp only [lapScalar, Fin.sum_univ_three]; ring
    rw [heq]
    exact integrable_sq_sum3 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2).continuous
      (h.p2 0 0 a).1 (h.p2 1 1 a).1 (h.p2 2 2 a).1
  have hη1 : ∀ i a, Integrable (fun x => pderiv i (comp a η) x ^ 2) volume := fun i a => by
    have hfun : comp a η = fun y => -lapScalar (comp a u) y := funext (hη_eq a)
    have hpd : ∀ x, pderiv i (comp a η) x = -(pderiv i (pderiv 0 (pderiv 0 (comp a u))) x +
        pderiv i (pderiv 1 (pderiv 1 (comp a u))) x + pderiv i (pderiv 2 (pderiv 2 (comp a u))) x) := fun x => by
      rw [hfun]
      have hd : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv j (pderiv j (comp a u))) x := fun j =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) j) j).differentiable (by simp) x
      have hlap_d : DifferentiableAt ℝ (lapScalar (comp a u)) x := DifferentiableAt.fun_sum fun j _ => hd j
      rw [pderiv_neg hlap_d i,
        show pderiv i (lapScalar (comp a u)) x = ∑ j : Fin 3, pderiv i (pderiv j (pderiv j (comp a u))) x from
          pderiv_sum Finset.univ (fun j _ => hd j) i, Fin.sum_univ_three]
    have heq : (fun x => pderiv i (comp a η) x ^ 2) = fun x =>
        (pderiv i (pderiv 0 (pderiv 0 (comp a u))) x + pderiv i (pderiv 1 (pderiv 1 (comp a u))) x +
          pderiv i (pderiv 2 (pderiv 2 (comp a u))) x) ^ 2 := by ext x; rw [hpd x]; ring
    rw [heq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2) i).continuous
      (h.p3 i 0 0 a).1 (h.p3 i 1 1 a).1 (h.p3 i 2 2 a).1
  have hη2 : ∀ i j a, Integrable (fun x => pderiv i (pderiv j (comp a η)) x ^ 2) volume := fun i j a => by
    have hfun : pderiv j (comp a η) = fun y => -(pderiv j (pderiv 0 (pderiv 0 (comp a u))) y +
        pderiv j (pderiv 1 (pderiv 1 (comp a u))) y + pderiv j (pderiv 2 (pderiv 2 (comp a u))) y) := by
      ext y; rw [show comp a η = fun z => -lapScalar (comp a u) z from funext (hη_eq a)]
      have hd : ∀ k : Fin 3, DifferentiableAt ℝ (pderiv k (pderiv k (comp a u))) y := fun k =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) k).differentiable (by simp) y
      have hlap_d : DifferentiableAt ℝ (lapScalar (comp a u)) y := DifferentiableAt.fun_sum fun k _ => hd k
      rw [pderiv_neg hlap_d j,
        show pderiv j (lapScalar (comp a u)) y = ∑ k : Fin 3, pderiv j (pderiv k (pderiv k (comp a u))) y from
          pderiv_sum Finset.univ (fun k _ => hd k) j, Fin.sum_univ_three]
    have hpd : ∀ x, pderiv i (pderiv j (comp a η)) x =
        -(pderiv i (pderiv j (pderiv 0 (pderiv 0 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 1 (pderiv 1 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 2 (pderiv 2 (comp a u)))) x) := fun x => by
      rw [hfun]
      have d0 : DifferentiableAt ℝ (pderiv j (pderiv 0 (pderiv 0 (comp a u)))) x :=
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0) j).differentiable (by simp) x
      have d1 : DifferentiableAt ℝ (pderiv j (pderiv 1 (pderiv 1 (comp a u)))) x :=
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1) j).differentiable (by simp) x
      have d2 : DifferentiableAt ℝ (pderiv j (pderiv 2 (pderiv 2 (comp a u)))) x :=
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2) j).differentiable (by simp) x
      rw [pderiv_neg ((d0.fun_add d1).fun_add d2) i, pderiv_add (d0.fun_add d1) d2 i, pderiv_add d0 d1 i]
    have heq : (fun x => pderiv i (pderiv j (comp a η)) x ^ 2) = fun x =>
        (pderiv i (pderiv j (pderiv 0 (pderiv 0 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 1 (pderiv 1 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 2 (pderiv 2 (comp a u)))) x) ^ 2 := by ext x; rw [hpd x]; ring
    rw [heq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0) j) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1) j) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2) j) i).continuous
      (h.p4 i j 0 0 a).1 (h.p4 i j 1 1 a).1 (h.p4 i j 2 2 a).1
  have hcN0 : ∀ a, Integrable (fun x => comp a (curl N) x ^ 2) volume := fun a => by
    fin_cases a
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 2).continuous (hN1 1 2).1 (hN1 2 1).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 0).continuous (hN1 2 0).1 (hN1 0 2).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 1).continuous (hN1 0 1).1 (hN1 1 0).1
  have hcN1 : ∀ i a, Integrable (fun x => pderiv i (comp a (curl N)) x ^ 2) volume := fun i a => by
    have hsub : ∀ b c : Fin 3, pderiv i (fun y => pderiv b (comp c N) y - pderiv c (comp b N) y) =
        fun y => pderiv i (pderiv b (comp c N)) y - pderiv i (pderiv c (comp b N)) y := fun b c =>
      funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp hN_cd c) b).differentiable (by simp) y)
        ((contDiff_pderiv_infty (contDiff_comp hN_cd b) c).differentiable (by simp) y) i
    fin_cases a
    · change Integrable (fun x => pderiv i (fun y => pderiv 1 (comp 2 N) y - pderiv 2 (comp 1 N) y) x ^ 2) volume
      rw [hsub 1 2]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 1) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 2) i).continuous (hN2 i 1 2).1 (hN2 i 2 1).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 2 (comp 0 N) y - pderiv 0 (comp 2 N) y) x ^ 2) volume
      rw [hsub 2 0]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 2) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 0) i).continuous (hN2 i 2 0).1 (hN2 i 0 2).1
    · change Integrable (fun x => pderiv i (fun y => pderiv 0 (comp 1 N) y - pderiv 1 (comp 0 N) y) x ^ 2) volume
      rw [hsub 0 1]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 0) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 1) i).continuous (hN2 i 0 1).1 (hN2 i 1 0).1
  have hcη0 : ∀ a, Integrable (fun x => comp a (curl η) x ^ 2) volume := fun a => by
    fin_cases a
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp hη_cd 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_comp hη_cd 1) 2).continuous (hη1 1 2) (hη1 2 1)
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp hη_cd 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_comp hη_cd 2) 0).continuous (hη1 2 0) (hη1 0 2)
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp hη_cd 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_comp hη_cd 0) 1).continuous (hη1 0 1) (hη1 1 0)
  have hcη1 : ∀ i a, Integrable (fun x => pderiv i (comp a (curl η)) x ^ 2) volume := fun i a => by
    have hsub : ∀ b c : Fin 3, pderiv i (fun y => pderiv b (comp c η) y - pderiv c (comp b η) y) =
        fun y => pderiv i (pderiv b (comp c η)) y - pderiv i (pderiv c (comp b η)) y := fun b c =>
      funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp hη_cd c) b).differentiable (by simp) y)
        ((contDiff_pderiv_infty (contDiff_comp hη_cd b) c).differentiable (by simp) y) i
    fin_cases a
    · change Integrable (fun x => pderiv i (fun y => pderiv 1 (comp 2 η) y - pderiv 2 (comp 1 η) y) x ^ 2) volume
      rw [hsub 1 2]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd 2) 1) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd 1) 2) i).continuous (hη2 i 1 2) (hη2 i 2 1)
    · change Integrable (fun x => pderiv i (fun y => pderiv 2 (comp 0 η) y - pderiv 0 (comp 2 η) y) x ^ 2) volume
      rw [hsub 2 0]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd 0) 2) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd 2) 0) i).continuous (hη2 i 2 0) (hη2 i 0 2)
    · change Integrable (fun x => pderiv i (fun y => pderiv 0 (comp 1 η) y - pderiv 1 (comp 0 η) y) x ^ 2) volume
      rw [hsub 0 1]
      exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd 1) 0) i).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd 0) 1) i).continuous (hη2 i 0 1) (hη2 i 1 0)
  have hstep1 := integral_inner_curl (hη_cd.of_le (le_infty 1)) ((contDiff_curl hN_cd).of_le (le_infty 1))
    hη0 hη1 hcN0 hcN1
  have hstep2 := integral_inner_curl ((contDiff_curl hη_cd).of_le (le_infty 1)) (hN_cd.of_le (le_infty 1))
    hcη0 hcη1 (fun a => (hN0 a).1) (fun i a => (hN1 i a).1)
  rw [hstep1, hstep2]
  have hcc : (fun x => ∑ a : Fin 3, comp a (curl (curl η)) x * comp a N x) =
      fun x => ∑ a : Fin 3, ∑ j : Fin 3, -(pderiv j (pderiv j (comp a η)) x * comp a N x) := by
    ext x; refine Finset.sum_congr rfl fun a _ => ?_
    rw [curl_curl_eq_neg_lapScalar hη_cd (div_curl_eq_zero (contDiff_curl h.cd)) x a, lapScalar,
      neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [hcc]
  have hterm_int : ∀ a j : Fin 3, Integrable (fun x => -(pderiv j (pderiv j (comp a η)) x * comp a N x)) volume :=
    fun a j => (integrable_mul_of_sq
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd a) j) j).continuous.aestronglyMeasurable
      (contDiff_comp hN_cd a).continuous.aestronglyMeasurable (hη2 j j a) (hN0 a).1).neg
  have hrhs_int : ∀ a j : Fin 3, Integrable (fun x => pderiv j (comp a η) x * pderiv j (comp a N) x) volume :=
    fun a j => integrable_mul_of_sq (contDiff_pderiv_infty (contDiff_comp hη_cd a) j).continuous.aestronglyMeasurable
      (contDiff_pderiv_infty (contDiff_comp hN_cd a) j).continuous.aestronglyMeasurable (hη1 j a) (hN1 j a).1
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => hterm_int a j,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => hrhs_int a j]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun j _ => hterm_int a j, integral_finsetSum _ fun j _ => hrhs_int a j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_neg]
  have hibp := integral_mul_pderiv_eq_neg_global ((contDiff_pderiv_infty (contDiff_comp hη_cd a) j).of_le (le_infty 1))
    ((contDiff_comp hN_cd a).of_le (le_infty 1)) j (hη1 j a) (hN0 a).1 (hη2 j j a) (hN1 j a).1
  linarith

-- Module 5 Key Estimate: d/dt ||Δ v||_2^2 <= 884736 * Y0^2 * ||Δ v||_2^2

lemma eta_rhs_bound {u : E3 → E3} {B Y0 : ℝ} (h : H5Slice u B) (hdiv : ∀ x, ∇⬝ u x = 0)
    (hL3 : Integrable (fun x => ‖u x‖ ^ 3) volume ∧ ∫ x : E3, ‖u x‖ ^ 3 ≤ 1)
    (hY0_nn : 0 ≤ Y0) (hY_le : (∑ a : Fin 3, ∫ x : E3, gradSq (comp a u) x) ≤ Y0) :
    ∫ x : E3, ∑ a : Fin 3, 2 * comp a (curl (curl u)) x *
      (lapScalar (comp a (curl (curl u))) x - comp a (curl (curl (advect u))) x) ≤
      884736 * Y0 ^ 2 * ∫ x : E3, ∑ a : Fin 3, comp a (curl (curl u)) x ^ 2 := by
  obtain ⟨hN0, hN1, hN2⟩ := advect_H2_bounds h
  let η : E3 → E3 := curl (curl u)
  let N : E3 → E3 := advect u
  have hη_cd : ContDiff ℝ ∞ η := contDiff_curl (contDiff_curl h.cd)
  have hN_cd : ContDiff ℝ ∞ N := contDiff_advect h.cd
  have hη_eq : ∀ a x, comp a η x = -lapScalar (comp a u) x := fun a x => curl_curl_eq_neg_lapScalar h.cd hdiv x a
  have hη0 : ∀ a, Integrable (fun x => comp a η x ^ 2) volume := fun a => by
    have heq : (fun x => comp a η x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a u)) x + pderiv 1 (pderiv 1 (comp a u)) x +
          pderiv 2 (pderiv 2 (comp a u)) x) ^ 2 := by
      ext x; rw [hη_eq a x]; simp only [lapScalar, Fin.sum_univ_three]; ring
    rw [heq]
    exact integrable_sq_sum3 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2).continuous
      (h.p2 0 0 a).1 (h.p2 1 1 a).1 (h.p2 2 2 a).1
  have hη1 : ∀ i a, Integrable (fun x => pderiv i (comp a η) x ^ 2) volume := fun i a => by
    have hfun : comp a η = fun y => -lapScalar (comp a u) y := funext (hη_eq a)
    have hpd : ∀ x, pderiv i (comp a η) x = -(pderiv i (pderiv 0 (pderiv 0 (comp a u))) x +
        pderiv i (pderiv 1 (pderiv 1 (comp a u))) x + pderiv i (pderiv 2 (pderiv 2 (comp a u))) x) := fun x => by
      rw [hfun]
      have hd : ∀ j : Fin 3, DifferentiableAt ℝ (pderiv j (pderiv j (comp a u))) x := fun j =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) j) j).differentiable (by simp) x
      have hlap_d : DifferentiableAt ℝ (lapScalar (comp a u)) x := DifferentiableAt.fun_sum fun j _ => hd j
      rw [pderiv_neg hlap_d i,
        show pderiv i (lapScalar (comp a u)) x = ∑ j : Fin 3, pderiv i (pderiv j (pderiv j (comp a u))) x from
          pderiv_sum Finset.univ (fun j _ => hd j) i, Fin.sum_univ_three]
    have heq : (fun x => pderiv i (comp a η) x ^ 2) = fun x =>
        (pderiv i (pderiv 0 (pderiv 0 (comp a u))) x + pderiv i (pderiv 1 (pderiv 1 (comp a u))) x +
          pderiv i (pderiv 2 (pderiv 2 (comp a u))) x) ^ 2 := by ext x; rw [hpd x]; ring
    rw [heq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2) i).continuous
      (h.p3 i 0 0 a).1 (h.p3 i 1 1 a).1 (h.p3 i 2 2 a).1
  have hη2 : ∀ i j a, Integrable (fun x => pderiv i (pderiv j (comp a η)) x ^ 2) volume := fun i j a => by
    have hfun : pderiv j (comp a η) = fun y => -(pderiv j (pderiv 0 (pderiv 0 (comp a u))) y +
        pderiv j (pderiv 1 (pderiv 1 (comp a u))) y + pderiv j (pderiv 2 (pderiv 2 (comp a u))) y) := by
      ext y; rw [show comp a η = fun z => -lapScalar (comp a u) z from funext (hη_eq a)]
      have hd : ∀ k : Fin 3, DifferentiableAt ℝ (pderiv k (pderiv k (comp a u))) y := fun k =>
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) k).differentiable (by simp) y
      have hlap_d : DifferentiableAt ℝ (lapScalar (comp a u)) y := DifferentiableAt.fun_sum fun k _ => hd k
      rw [pderiv_neg hlap_d j,
        show pderiv j (lapScalar (comp a u)) y = ∑ k : Fin 3, pderiv j (pderiv k (pderiv k (comp a u))) y from
          pderiv_sum Finset.univ (fun k _ => hd k) j, Fin.sum_univ_three]
    have hpd : ∀ x, pderiv i (pderiv j (comp a η)) x =
        -(pderiv i (pderiv j (pderiv 0 (pderiv 0 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 1 (pderiv 1 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 2 (pderiv 2 (comp a u)))) x) := fun x => by
      rw [hfun]
      have d0 : DifferentiableAt ℝ (pderiv j (pderiv 0 (pderiv 0 (comp a u)))) x :=
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0) j).differentiable (by simp) x
      have d1 : DifferentiableAt ℝ (pderiv j (pderiv 1 (pderiv 1 (comp a u)))) x :=
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1) j).differentiable (by simp) x
      have d2 : DifferentiableAt ℝ (pderiv j (pderiv 2 (pderiv 2 (comp a u)))) x :=
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2) j).differentiable (by simp) x
      rw [pderiv_neg ((d0.fun_add d1).fun_add d2) i, pderiv_add (d0.fun_add d1) d2 i, pderiv_add d0 d1 i]
    have heq : (fun x => pderiv i (pderiv j (comp a η)) x ^ 2) = fun x =>
        (pderiv i (pderiv j (pderiv 0 (pderiv 0 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 1 (pderiv 1 (comp a u)))) x +
          pderiv i (pderiv j (pderiv 2 (pderiv 2 (comp a u)))) x) ^ 2 := by ext x; rw [hpd x]; ring
    rw [heq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 0) 0) j) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 1) 1) j) i).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) 2) 2) j) i).continuous
      (h.p4 i j 0 0 a).1 (h.p4 i j 1 1 a).1 (h.p4 i j 2 2 a).1
  have hlapη_int : ∀ a, Integrable (fun x => lapScalar (comp a η) x ^ 2) volume := fun a => by
    have heq : (fun x => lapScalar (comp a η) x ^ 2) =
        fun x => (pderiv 0 (pderiv 0 (comp a η)) x + pderiv 1 (pderiv 1 (comp a η)) x +
          pderiv 2 (pderiv 2 (comp a η)) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
    rw [heq]
    exact integrable_sq_sum3 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd a) 2) 2).continuous
      (hη2 0 0 a) (hη2 1 1 a) (hη2 2 2 a)
  have hccN_int : ∀ a, Integrable (fun x => comp a (curl (curl N)) x ^ 2) volume := fun a => by
    have hcN1 : ∀ i b, Integrable (fun x => pderiv i (comp b (curl N)) x ^ 2) volume := fun i b => by
      have hsub : ∀ p q : Fin 3, pderiv i (fun y => pderiv p (comp q N) y - pderiv q (comp p N) y) =
          fun y => pderiv i (pderiv p (comp q N)) y - pderiv i (pderiv q (comp p N)) y := fun p q =>
        funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp hN_cd q) p).differentiable (by simp) y)
          ((contDiff_pderiv_infty (contDiff_comp hN_cd p) q).differentiable (by simp) y) i
      fin_cases b
      · change Integrable (fun x => pderiv i (fun y => pderiv 1 (comp 2 N) y - pderiv 2 (comp 1 N) y) x ^ 2) volume
        rw [hsub 1 2]
        exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 1) i).continuous
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 2) i).continuous (hN2 i 1 2).1 (hN2 i 2 1).1
      · change Integrable (fun x => pderiv i (fun y => pderiv 2 (comp 0 N) y - pderiv 0 (comp 2 N) y) x ^ 2) volume
        rw [hsub 2 0]
        exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 2) i).continuous
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 0) i).continuous (hN2 i 2 0).1 (hN2 i 0 2).1
      · change Integrable (fun x => pderiv i (fun y => pderiv 0 (comp 1 N) y - pderiv 1 (comp 0 N) y) x ^ 2) volume
        rw [hsub 0 1]
        exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 0) i).continuous
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 1) i).continuous (hN2 i 0 1).1 (hN2 i 1 0).1
    fin_cases a
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 1) 2).continuous (hcN1 1 2) (hcN1 2 1)
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 2) 0).continuous (hcN1 2 0) (hcN1 0 2)
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 0) 1).continuous (hcN1 0 1) (hcN1 1 0)
  have hlapη_cont : ∀ a, Continuous (lapScalar (comp a η)) := fun a =>
    continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hη_cd a) j) j).continuous
  have hint_t1_a : ∀ a, Integrable (fun x => comp a η x * lapScalar (comp a η) x) volume := fun a =>
    integrable_mul_of_sq (contDiff_comp hη_cd a).continuous.aestronglyMeasurable
      (hlapη_cont a).aestronglyMeasurable (hη0 a) (hlapη_int a)
  have hint_t1 : Integrable (fun x => ∑ a : Fin 3, comp a η x * lapScalar (comp a η) x) volume :=
    integrable_finsetSum _ fun a _ => hint_t1_a a
  have hint_t2 : Integrable (fun x => ∑ a : Fin 3, comp a η x * comp a (curl (curl N)) x) volume :=
    integrable_finsetSum _ fun a _ =>
      integrable_mul_of_sq (contDiff_comp hη_cd a).continuous.aestronglyMeasurable
        (contDiff_curl_comp (contDiff_curl hN_cd) a).continuous.aestronglyMeasurable
        (hη0 a) (hccN_int a)
  have hsplit : (fun x => ∑ a : Fin 3, 2 * comp a η x * (lapScalar (comp a η) x - comp a (curl (curl N)) x)) =
      fun x => 2 * ((∑ a : Fin 3, comp a η x * lapScalar (comp a η) x) -
        (∑ a : Fin 3, comp a η x * comp a (curl (curl N)) x)) := by
    ext x; rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit, integral_const_mul, integral_sub hint_t1 hint_t2, integral_inner_curl_curl_eq_grad_inner h hdiv]
  set E := ∫ x : E3, ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 η) x ^ 2
  set Z := ∫ x : E3, ∑ a : Fin 3, comp a η x ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ_nn : 0 ≤ Z := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm1 : ∫ x : E3, ∑ a : Fin 3, comp a η x * lapScalar (comp a η) x = -E := by
    rw [integral_finsetSum _ fun a _ => hint_t1_a a]
    have heach : ∀ a : Fin 3, ∫ x : E3, comp a η x * lapScalar (comp a η) x =
        -∫ x : E3, gradSq (comp a η) x := fun a =>
      integral_inner_lapScalar (contDiff_comp hη_cd a) (hη0 a) (fun i => hη1 i a) (fun i => hη2 i i a)
    simp_rw [heach, Finset.sum_neg_distrib]
    congr 1
    simp only [gradSq]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => hη1 j a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Fintype.sum_prod_type]
  -- Split ∂_j N_a = T1(a,j) + T2(a,j)
  let T1 : E3 → ℝ := fun x => ∑ a : Fin 3, ∑ j : Fin 3,
    pderiv j (comp a η) x * ∑ k : Fin 3, pderiv j (comp k u) x * pderiv k (comp a u) x
  let T2 : E3 → ℝ := fun x => ∑ a : Fin 3, ∑ j : Fin 3,
    pderiv j (comp a η) x * ∑ k : Fin 3, comp k u x * pderiv j (pderiv k (comp a u)) x
  have hgradN_split : (fun x => ∑ a : Fin 3, ∑ j : Fin 3, pderiv j (comp a η) x * pderiv j (comp a N) x) =
      fun x => T1 x + T2 x := by
    ext x
    have hpd : ∀ a j : Fin 3, pderiv j (comp a N) x =
        (∑ k : Fin 3, pderiv j (comp k u) x * pderiv k (comp a u) x) +
        (∑ k : Fin 3, comp k u x * pderiv j (pderiv k (comp a u)) x) := fun a j => by
      have hfn : comp a N = fun y => ∑ k : Fin 3, comp k u y * pderiv k (comp a u) y :=
        funext fun y => comp_advect u y a
      rw [hfn, pderiv_sum Finset.univ (fun k _ =>
        ((contDiff_comp h.cd k).differentiable (by simp) x).fun_mul
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) x)) j, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ =>
        pderiv_mul ((contDiff_comp h.cd k).differentiable (by simp) x)
          ((contDiff_pderiv_infty (contDiff_comp h.cd a) k).differentiable (by simp) x) j
    dsimp only [T1, T2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [hpd a j]; ring
  -- Bound |∫ T2| <= (23/24) * E via Holder (2,3,6) + sobolev_L6_finset_sum
  have hE_eq_third : (∑ p : Fin 3 × Fin 3 × Fin 3, ∫ x : E3, gradSq (pderiv p.2.1 (pderiv p.2.2 (comp p.1 u))) x) = E := by
    rw [Fintype.sum_prod_type]
    have hinner1 : ∀ a : Fin 3, ∑ q : Fin 3 × Fin 3, ∫ x : E3, gradSq (pderiv q.1 (pderiv q.2 (comp a u))) x =
        ∑ j : Fin 3, ∫ x : E3, pderiv j (comp a η) x ^ 2 := fun a => by
      rw [Fintype.sum_prod_type]
      have hinner2 : ∀ j : Fin 3, ∑ k : Fin 3, ∫ x : E3, gradSq (pderiv j (pderiv k (comp a u))) x =
          ∫ x : E3, lapScalar (pderiv j (comp a u)) x ^ 2 := fun j => by
        have hcomm : ∀ k : Fin 3, pderiv j (pderiv k (comp a u)) = pderiv k (pderiv j (comp a u)) := fun k =>
          funext fun y => pderiv_comm ((contDiff_comp h.cd a).of_le (le_infty 2)) j k y
        simp_rw [hcomm]
        have hs : ∀ k : Fin 3, ∫ x : E3, gradSq (pderiv k (pderiv j (comp a u))) x =
            ∑ l : Fin 3, ∫ x : E3, pderiv l (pderiv k (pderiv j (comp a u))) x ^ 2 := fun k =>
          integral_finsetSum _ fun l _ => (h.p3 l k j a).1
        simp_rw [hs]; rw [Finset.sum_comm]
        exact integral_hessian_eq_lapScalar_sq (contDiff_pderiv_infty (contDiff_comp h.cd a) j)
          (fun l => (h.p2 l j a).1) (fun l r => (h.p3 l r j a).1) (fun l r s => (h.p4 l r s j a).1)
      simp_rw [hinner2]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hfun : comp a η = fun y => -lapScalar (comp a u) y := funext (hη_eq a)
      have hlap_d : DifferentiableAt ℝ (lapScalar (comp a u)) x :=
        DifferentiableAt.fun_sum fun k _ =>
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) k).differentiable (by simp) x
      have hpd : pderiv j (comp a η) x = -lapScalar (pderiv j (comp a u)) x := by
        rw [hfun, pderiv_neg hlap_d j, pderiv_lapScalar_comm (contDiff_comp h.cd a) j x]
      rw [hpd]; ring
    simp_rw [hinner1]
    have hsum_int : ∑ a : Fin 3, ∑ j : Fin 3, ∫ x : E3, pderiv j (comp a η) x ^ 2 =
        ∫ x : E3, ∑ a : Fin 3, ∑ j : Fin 3, pderiv j (comp a η) x ^ 2 := by
      simp_rw [← integral_finsetSum _ fun j _ => hη1 j _]
      exact (integral_finsetSum _ fun a _ => integrable_finsetSum _ fun j _ => hη1 j a).symm
    rw [hsum_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Fintype.sum_prod_type]
  let fa : E3 → ℝ := fun x => Real.sqrt (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 η) x ^ 2)
  let fb : E3 → ℝ := fun x => ‖u x‖
  let fc : E3 → ℝ := fun x => Real.sqrt (∑ p : Fin 3 × Fin 3 × Fin 3, pderiv p.2.1 (pderiv p.2.2 (comp p.1 u)) x ^ 2)
  have hsob2 := sobolev_L6_finset_sum (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3))
    (f := fun p => pderiv p.2.1 (pderiv p.2.2 (comp p.1 u)))
    (fun p _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd p.1) p.2.2) p.2.1).of_le (le_infty 1))
    (fun p _ => (h.p2 p.2.1 p.2.2 p.1).1) (fun p _ l => (h.p3 l p.2.1 p.2.2 p.1).1)
  have hfa2_eq : (fun x => fa x ^ 2) = fun x => ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 η) x ^ 2 := by
    ext x; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfc6_eq : (fun x => fc x ^ 6) =
      fun x => (∑ p : Fin 3 × Fin 3 × Fin 3, pderiv p.2.1 (pderiv p.2.2 (comp p.1 u)) x ^ 2) ^ 3 := by
    ext x
    have hnn : 0 ≤ ∑ p : Fin 3 × Fin 3 × Fin 3, pderiv p.2.1 (pderiv p.2.2 (comp p.1 u)) x ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc fc x ^ 6 = ((Real.sqrt (∑ p : Fin 3 × Fin 3 × Fin 3, pderiv p.2.1 (pderiv p.2.2 (comp p.1 u)) x ^ 2)) ^ 2) ^ 3 := by ring
      _ = _ := by rw [Real.sq_sqrt hnn]
  have hhold2 := holder_2_3_6 (μ := volume) (a := fa) (b := fb) (c := fc)
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ =>
      (contDiff_pderiv_infty (contDiff_comp hη_cd p.1) p.2).continuous.pow 2)).aestronglyMeasurable
    h.cd.continuous.norm.aestronglyMeasurable
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ =>
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd p.1) p.2.2) p.2.1).continuous.pow 2)).aestronglyMeasurable
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (by rw [hfa2_eq]; exact integrable_finsetSum _ fun p _ => hη1 p.2 p.1)
    hL3.1 (by rw [hfc6_eq]; exact hsob2.1)
  have hT2_pt : ∀ x : E3, |T2 x| ≤ fa x * fb x * fc x := fun x => by
    have hcs_aj : ∀ a j : Fin 3, |∑ k : Fin 3, comp k u x * pderiv j (pderiv k (comp a u)) x| ≤
        fb x * Real.sqrt (∑ k : Fin 3, pderiv j (pderiv k (comp a u)) x ^ 2) := fun a j => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => comp k u x)
        (fun k => pderiv j (pderiv k (comp a u)) x)
      have hnorm : ∑ k : Fin 3, comp k u x ^ 2 = fb x ^ 2 := by
        dsimp only [fb, comp]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm] at h1
      have hsq : |∑ k : Fin 3, comp k u x * pderiv j (pderiv k (comp a u)) x| ^ 2 ≤
          (fb x * Real.sqrt (∑ k : Fin 3, pderiv j (pderiv k (comp a u)) x ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; exact h1
      nlinarith [abs_nonneg (∑ k : Fin 3, comp k u x * pderiv j (pderiv k (comp a u)) x),
        mul_nonneg (norm_nonneg (u x)) (Real.sqrt_nonneg (∑ k : Fin 3, pderiv j (pderiv k (comp a u)) x ^ 2))]
    have hstep1 : |T2 x| ≤ fb x * ∑ p : Fin 3 × Fin 3,
        |pderiv p.2 (comp p.1 η) x| * Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2) := by
      have hT2_eq : T2 x = ∑ p : Fin 3 × Fin 3,
          pderiv p.2 (comp p.1 η) x * ∑ k : Fin 3, comp k u x * pderiv p.2 (pderiv k (comp p.1 u)) x :=
        (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 =>
          pderiv p.2 (comp p.1 η) x * ∑ k : Fin 3, comp k u x * pderiv p.2 (pderiv k (comp p.1 u)) x)).symm
      rw [hT2_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]
      calc |pderiv p.2 (comp p.1 η) x| * |∑ k : Fin 3, comp k u x * pderiv p.2 (pderiv k (comp p.1 u)) x|
          ≤ |pderiv p.2 (comp p.1 η) x| * (fb x * Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs_aj p.1 p.2) (abs_nonneg _)
        _ = fb x * (|pderiv p.2 (comp p.1 η) x| * Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2)) := by ring
    have hcs_out : (∑ p : Fin 3 × Fin 3,
        |pderiv p.2 (comp p.1 η) x| * Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2)) ^ 2 ≤
        (fa x * fc x) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin 3 × Fin 3 => |pderiv p.2 (comp p.1 η) x|)
        (fun p : Fin 3 × Fin 3 => Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2))
      have hl : ∑ p : Fin 3 × Fin 3, |pderiv p.2 (comp p.1 η) x| ^ 2 = fa x ^ 2 := by
        simp_rw [sq_abs]; exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      have hr : ∑ p : Fin 3 × Fin 3, (Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2)) ^ 2 = fc x ^ 2 := by
        simp_rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        dsimp only [fc]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
      rw [hl, hr, ← mul_pow] at h1; exact h1
    have hout : ∑ p : Fin 3 × Fin 3,
        |pderiv p.2 (comp p.1 η) x| * Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2) ≤ fa x * fc x := by
      have hnn1 : 0 ≤ ∑ p : Fin 3 × Fin 3,
          |pderiv p.2 (comp p.1 η) x| * Real.sqrt (∑ k : Fin 3, pderiv p.2 (pderiv k (comp p.1 u)) x ^ 2) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have hnn2 : 0 ≤ fa x * fc x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    calc |T2 x| ≤ fb x * (fa x * fc x) := hstep1.trans (mul_le_mul_of_nonneg_left hout (norm_nonneg _))
      _ = fa x * fb x * fc x := by ring
  have hT2_int : Integrable T2 volume :=
    hhold2.1.mono' (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
      (contDiff_pderiv_infty (contDiff_comp hη_cd a) j).continuous.mul
        (continuous_finsetSum _ fun k _ => (contDiff_comp h.cd k).continuous.mul
          (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd a) k) j).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hT2_pt x)
  have hT2_bd : |∫ x : E3, T2 x| ≤ (23 / 24 : ℝ) * E := by
    have h6 : (∫ x : E3, fa x * fb x * fc x) ^ 6 ≤ ((23 / 24 : ℝ) * E) ^ 6 := by
      have hbd := hhold2.2
      rw [hfa2_eq, hfc6_eq] at hbd
      have hfc_le : ∫ x : E3, (∑ p : Fin 3 × Fin 3 × Fin 3, pderiv p.2.1 (pderiv p.2.2 (comp p.1 u)) x ^ 2) ^ 3 ≤
          (3 / 4 : ℝ) * E ^ 3 := by rw [← hE_eq_third]; exact hsob2.2
      have hL3_sq : (∫ x : E3, ‖u x‖ ^ 3) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ∫ x : E3, ‖u x‖ ^ 3 := integral_nonneg fun x => pow_nonneg (norm_nonneg (u x)) 3
        nlinarith [hL3.2]
      calc (∫ x : E3, fa x * fb x * fc x) ^ 6
          ≤ E ^ 3 * (∫ x : E3, ‖u x‖ ^ 3) ^ 2 *
              ∫ x : E3, (∑ p : Fin 3 × Fin 3 × Fin 3, pderiv p.2.1 (pderiv p.2.2 (comp p.1 u)) x ^ 2) ^ 3 := hbd
        _ ≤ E ^ 3 * 1 * ((3 / 4 : ℝ) * E ^ 3) := by
            have h1 := mul_le_mul_of_nonneg_left hL3_sq (pow_nonneg hE_nn 3)
            exact mul_le_mul h1 hfc_le (integral_nonneg fun _ => by positivity) (by positivity)
        _ = (3 / 4 : ℝ) * E ^ 6 := by ring
        _ ≤ ((23 / 24 : ℝ) * E) ^ 6 := by
            have hconst : (3 / 4 : ℝ) ≤ (23 / 24 : ℝ) ^ 6 := by norm_num
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hconst (pow_nonneg hE_nn 6)
    have hhold_le : ∫ x : E3, fa x * fb x * fc x ≤ (23 / 24 : ℝ) * E := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ (23 / 24 : ℝ) * E) (by norm_num : 6 ≠ 0)
      linarith
    calc |∫ x : E3, T2 x| ≤ ∫ x : E3, |T2 x| := abs_integral_le_integral_abs
      _ ≤ ∫ x : E3, fa x * fb x * fc x := integral_mono hT2_int.abs hhold2.1 hT2_pt
      _ ≤ (23 / 24 : ℝ) * E := hhold_le
  -- Bound |∫ T1| via Agmon on ∇u + Cauchy-Schwarz + two-squares
  let Du : E3 → ℝ := fun x => Real.sqrt (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2)
  have hDu_agmon : ∀ x : E3, Du x ^ 2 ≤ 16 * Real.sqrt (Z * E) := fun x => by
    have hnn_sum : 0 ≤ ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [show Du x ^ 2 = ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2 from Real.sq_sqrt hnn_sum]
    have heach : ∀ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2 ≤
        16 * Real.sqrt ((∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y) *
          (∫ y : E3, lapScalar (pderiv p.2 (comp p.1 u)) y ^ 2)) := fun p =>
      agmon_3d_sq (contDiff_pderiv_infty (contDiff_comp h.cd p.1) p.2) (h.p1 p.2 p.1).1
        (fun i => (h.p2 i p.2 p.1).1) (fun i j => (h.p3 i j p.2 p.1).1) (fun i j k => (h.p4 i j k p.2 p.1).1) x
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => Real.sqrt (∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y))
      (fun p => Real.sqrt (∫ y : E3, lapScalar (pderiv p.2 (comp p.1 u)) y ^ 2))
    have hsumG : ∑ p : Fin 3 × Fin 3, (Real.sqrt (∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y)) ^ 2 = Z := by
      have hsq : ∀ p : Fin 3 × Fin 3, (Real.sqrt (∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y)) ^ 2 =
          ∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y := fun p =>
        Real.sq_sqrt (integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      simp_rw [hsq]
      rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin 3, ∑ j : Fin 3, ∫ y : E3, gradSq (pderiv j (comp a u)) y =
          ∫ y : E3, comp a η y ^ 2 := fun a => by
        have hs : ∀ j : Fin 3, ∫ y : E3, gradSq (pderiv j (comp a u)) y =
            ∑ k : Fin 3, ∫ y : E3, pderiv k (pderiv j (comp a u)) y ^ 2 := fun j =>
          integral_finsetSum _ fun k _ => (h.p2 k j a).1
        simp_rw [hs]; rw [Finset.sum_comm]
        rw [integral_hessian_eq_lapScalar_sq (contDiff_comp h.cd a) (fun i => (h.p1 i a).1)
          (fun i j => (h.p2 i j a).1) (fun i j k => (h.p3 i j k a).1)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only; rw [hη_eq a y]; ring
      simp_rw [hinner]
      exact (integral_finsetSum _ fun a _ => hη0 a).symm
    have hsumH : ∑ p : Fin 3 × Fin 3, (Real.sqrt (∫ y : E3, lapScalar (pderiv p.2 (comp p.1 u)) y ^ 2)) ^ 2 = E := by
      have hsq : ∀ p : Fin 3 × Fin 3, (Real.sqrt (∫ y : E3, lapScalar (pderiv p.2 (comp p.1 u)) y ^ 2)) ^ 2 =
          ∫ y : E3, pderiv p.2 (comp p.1 η) y ^ 2 := fun p => by
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        have hfun : comp p.1 η = fun z => -lapScalar (comp p.1 u) z := funext (hη_eq p.1)
        have hlap_d : DifferentiableAt ℝ (lapScalar (comp p.1 u)) y :=
          DifferentiableAt.fun_sum fun k _ =>
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h.cd p.1) k) k).differentiable (by simp) y
        have hpd : pderiv p.2 (comp p.1 η) y = -lapScalar (pderiv p.2 (comp p.1 u)) y := by
          rw [hfun, pderiv_neg hlap_d p.2, pderiv_lapScalar_comm (contDiff_comp h.cd p.1) p.2 y]
        rw [hpd]; ring
      simp_rw [hsq]
      exact (integral_finsetSum _ fun p _ => hη1 p.2 p.1).symm
    rw [hsumG, hsumH] at hcs
    have hsum_le : ∑ p : Fin 3 × Fin 3,
        Real.sqrt (∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y) *
        Real.sqrt (∫ y : E3, lapScalar (pderiv p.2 (comp p.1 u)) y ^ 2) ≤ Real.sqrt (Z * E) :=
      Real.le_sqrt_of_sq_le hcs
    calc ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2
        ≤ ∑ p : Fin 3 × Fin 3, 16 * Real.sqrt ((∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y) *
            (∫ y : E3, lapScalar (pderiv p.2 (comp p.1 u)) y ^ 2)) := Finset.sum_le_sum fun p _ => heach p
      _ = 16 * ∑ p : Fin 3 × Fin 3,
            Real.sqrt (∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y) *
            Real.sqrt (∫ y : E3, lapScalar (pderiv p.2 (comp p.1 u)) y ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          have hnnG : 0 ≤ ∫ y : E3, gradSq (pderiv p.2 (comp p.1 u)) y :=
            integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [Real.sqrt_mul hnnG]
      _ ≤ 16 * Real.sqrt (Z * E) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
  set m := Real.sqrt (16 * Real.sqrt (Z * E))
  have hm_nn : 0 ≤ m := Real.sqrt_nonneg _
  have hDu_le_m : ∀ x : E3, Du x ≤ m := fun x =>
    calc Du x = Real.sqrt (Du x ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ m := Real.sqrt_le_sqrt (hDu_agmon x)
  have hT1_pt : ∀ x : E3, |T1 x| ≤ m * (fa x * Du x) := fun x => by
    have hinner_sq : ∑ p : Fin 3 × Fin 3, (∑ k : Fin 3, pderiv p.2 (comp k u) x * pderiv k (comp p.1 u) x) ^ 2 ≤
        (Du x ^ 2) ^ 2 := by
      have heach : ∀ a j : Fin 3, (∑ k : Fin 3, pderiv j (comp k u) x * pderiv k (comp a u) x) ^ 2 ≤
          (∑ k : Fin 3, pderiv j (comp k u) x ^ 2) * (∑ k : Fin 3, pderiv k (comp a u) x ^ 2) := fun a j =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => pderiv j (comp k u) x) (fun k => pderiv k (comp a u) x)
      calc ∑ p : Fin 3 × Fin 3, (∑ k : Fin 3, pderiv p.2 (comp k u) x * pderiv k (comp p.1 u) x) ^ 2
          ≤ ∑ p : Fin 3 × Fin 3, (∑ k : Fin 3, pderiv p.2 (comp k u) x ^ 2) * (∑ k : Fin 3, pderiv k (comp p.1 u) x ^ 2) :=
            Finset.sum_le_sum fun p _ => heach p.1 p.2
        _ = (∑ j : Fin 3, ∑ k : Fin 3, pderiv j (comp k u) x ^ 2) *
            (∑ a : Fin 3, ∑ k : Fin 3, pderiv k (comp a u) x ^ 2) := by
            rw [Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only
            rw [← Finset.sum_mul]
        _ = (Du x ^ 2) ^ 2 := by
            dsimp only [Du]; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), sq, Fintype.sum_prod_type]
            congr 1; rw [Finset.sum_comm]
    have hcs_T1 : |T1 x| ^ 2 ≤ (fa x * Du x ^ 2) ^ 2 := by
      have hT1_eq : T1 x = ∑ p : Fin 3 × Fin 3,
          pderiv p.2 (comp p.1 η) x * ∑ k : Fin 3, pderiv p.2 (comp k u) x * pderiv k (comp p.1 u) x :=
        (Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 =>
          pderiv p.2 (comp p.1 η) x * ∑ k : Fin 3, pderiv p.2 (comp k u) x * pderiv k (comp p.1 u) x)).symm
      rw [hT1_eq, sq_abs]
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
        (fun p => pderiv p.2 (comp p.1 η) x)
        (fun p => ∑ k : Fin 3, pderiv p.2 (comp k u) x * pderiv k (comp p.1 u) x)
      have hfa2 : ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 η) x ^ 2 = fa x ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hfa2] at h1
      calc (∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 η) x * ∑ k : Fin 3, pderiv p.2 (comp k u) x * pderiv k (comp p.1 u) x) ^ 2
          ≤ fa x ^ 2 * ∑ p : Fin 3 × Fin 3, (∑ k : Fin 3, pderiv p.2 (comp k u) x * pderiv k (comp p.1 u) x) ^ 2 := h1
        _ ≤ fa x ^ 2 * (Du x ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hinner_sq (sq_nonneg _)
        _ = (fa x * Du x ^ 2) ^ 2 := by ring
    have hle1 : |T1 x| ≤ fa x * Du x ^ 2 := by
      have hnn : 0 ≤ fa x * Du x ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      nlinarith [abs_nonneg (T1 x)]
    calc |T1 x| ≤ fa x * (Du x * Du x) := by simpa [sq] using hle1
      _ ≤ fa x * (m * Du x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hDu_le_m x) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = m * (fa x * Du x) := by ring
  have hDu2_eq : (fun x => Du x ^ 2) = fun x => ∑ p : Fin 3 × Fin 3, pderiv p.2 (comp p.1 u) x ^ 2 := by
    ext x; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hDu2_int : Integrable (fun x => Du x ^ 2) volume := by
    rw [hDu2_eq]; exact integrable_finsetSum _ fun p _ => (h.p1 p.2 p.1).1
  have hfa2_int : Integrable (fun x => fa x ^ 2) volume := by
    rw [hfa2_eq]; exact integrable_finsetSum _ fun p _ => hη1 p.2 p.1
  have hfa_Du_int : Integrable (fun x => fa x * Du x) volume :=
    integrable_mul_of_sq
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ =>
        (contDiff_pderiv_infty (contDiff_comp hη_cd p.1) p.2).continuous.pow 2)).aestronglyMeasurable
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ =>
        (contDiff_pderiv_infty (contDiff_comp h.cd p.1) p.2).continuous.pow 2)).aestronglyMeasurable
      hfa2_int hDu2_int
  have hT1_int : Integrable T1 volume :=
    (hfa_Du_int.const_mul m).mono'
      (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun j _ =>
        (contDiff_pderiv_infty (contDiff_comp hη_cd a) j).continuous.mul
          (continuous_finsetSum _ fun k _ => (contDiff_pderiv_infty (contDiff_comp h.cd k) j).continuous.mul
            (contDiff_pderiv_infty (contDiff_comp h.cd a) k).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hT1_pt x)
  have hcs_faDu := integral_abs_mul_le_sqrt (μ := volume) (f := fa) (g := Du)
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ =>
      (contDiff_pderiv_infty (contDiff_comp hη_cd p.1) p.2).continuous.pow 2)).aestronglyMeasurable
    (Real.continuous_sqrt.comp (continuous_finsetSum _ fun p _ =>
      (contDiff_pderiv_infty (contDiff_comp h.cd p.1) p.2).continuous.pow 2)).aestronglyMeasurable
    hfa2_int hDu2_int
  have habs_faDu : (fun x => |fa x| * |Du x|) = fun x => fa x * Du x := by
    ext x; rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hDu_int_eq : ∫ x : E3, Du x ^ 2 = ∑ a : Fin 3, ∫ x : E3, gradSq (comp a u) x := by
    rw [hDu2_eq, integral_finsetSum _ fun p _ => (h.p1 p.2 p.1).1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => (integral_finsetSum _ fun j _ => (h.p1 j a).1).symm
  rw [habs_faDu, hfa2_eq, hDu_int_eq] at hcs_faDu
  have hT1_bd : 2 * |∫ x : E3, T1 x| ≤ (1 / 12 : ℝ) * E + 884736 * Y0 ^ 2 * Z := by
    have hstep1 : |∫ x : E3, T1 x| ≤ m * (Real.sqrt E * Real.sqrt Y0) := by
      calc |∫ x : E3, T1 x| ≤ ∫ x : E3, |T1 x| := abs_integral_le_integral_abs
        _ ≤ ∫ x : E3, m * (fa x * Du x) := integral_mono hT1_int.abs (hfa_Du_int.const_mul m) hT1_pt
        _ = m * ∫ x : E3, fa x * Du x := integral_const_mul _ _
        _ ≤ m * (Real.sqrt E * Real.sqrt (∑ a : Fin 3, ∫ x : E3, gradSq (comp a u) x)) :=
            mul_le_mul_of_nonneg_left hcs_faDu hm_nn
        _ ≤ m * (Real.sqrt E * Real.sqrt Y0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_le) (Real.sqrt_nonneg _)) hm_nn
    set p := Real.sqrt (Real.sqrt E)
    set q := Real.sqrt Y0 * Real.sqrt (Real.sqrt Z)
    have hp4 : p ^ 4 = E := by
      calc p ^ 4 = ((Real.sqrt (Real.sqrt E)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt E) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg E)]
        _ = E := Real.sq_sqrt hE_nn
    have hq4 : q ^ 4 = Y0 ^ 2 * Z := by
      calc q ^ 4 = ((Real.sqrt Y0) ^ 2) ^ 2 * ((Real.sqrt (Real.sqrt Z)) ^ 2) ^ 2 := by ring
        _ = Y0 ^ 2 * (Real.sqrt Z) ^ 2 := by rw [Real.sq_sqrt hY0_nn, Real.sq_sqrt (Real.sqrt_nonneg Z)]
        _ = Y0 ^ 2 * Z := by rw [Real.sq_sqrt hZ_nn]
    have h8pq : 2 * (m * (Real.sqrt E * Real.sqrt Y0)) = 8 * p ^ 3 * q := by
      have hsq_eq : (2 * (m * (Real.sqrt E * Real.sqrt Y0))) ^ 2 = (8 * p ^ 3 * q) ^ 2 := by
        have hm2 : m ^ 2 = 16 * Real.sqrt (Z * E) := Real.sq_sqrt (by positivity)
        have hsqrt_ZE : Real.sqrt (Z * E) = Real.sqrt Z * Real.sqrt E := Real.sqrt_mul hZ_nn E
        have hp6 : p ^ 6 = E * Real.sqrt E := by
          calc p ^ 6 = ((Real.sqrt (Real.sqrt E)) ^ 2) ^ 3 := by ring
            _ = (Real.sqrt E) ^ 2 * Real.sqrt E := by rw [Real.sq_sqrt (Real.sqrt_nonneg E)]; ring
            _ = E * Real.sqrt E := by rw [Real.sq_sqrt hE_nn]
        have hq2 : q ^ 2 = Y0 * Real.sqrt Z := by
          calc q ^ 2 = (Real.sqrt Y0) ^ 2 * (Real.sqrt (Real.sqrt Z)) ^ 2 := by ring
            _ = Y0 * Real.sqrt Z := by rw [Real.sq_sqrt hY0_nn, Real.sq_sqrt (Real.sqrt_nonneg Z)]
        calc (2 * (m * (Real.sqrt E * Real.sqrt Y0))) ^ 2
            = 4 * m ^ 2 * (Real.sqrt E) ^ 2 * (Real.sqrt Y0) ^ 2 := by ring
          _ = 4 * (16 * (Real.sqrt Z * Real.sqrt E)) * E * Y0 := by
              rw [hm2, hsqrt_ZE, Real.sq_sqrt hE_nn, Real.sq_sqrt hY0_nn]
          _ = 64 * (E * Real.sqrt E) * (Y0 * Real.sqrt Z) := by ring
          _ = 64 * p ^ 6 * q ^ 2 := by rw [← hp6, ← hq2]
          _ = (8 * p ^ 3 * q) ^ 2 := by ring
      have hnn1 : 0 ≤ 2 * (m * (Real.sqrt E * Real.sqrt Y0)) := by positivity
      have hnn2 : 0 ≤ 8 * p ^ 3 * q := by positivity
      nlinarith
    have htwosq : 8 * p ^ 3 * q ≤ (1 / 12 : ℝ) * p ^ 4 + 884736 * q ^ 4 := by
      have s1 : 0 ≤ (1 / 24 : ℝ) * (p ^ 2 - 96 * p * q) ^ 2 := by positivity
      have s2 : 0 ≤ (1 / 24 : ℝ) * (p ^ 2 - 4608 * q ^ 2) ^ 2 := by positivity
      linarith
    rw [hp4, hq4] at htwosq
    linarith
  rw [hgradN_split, integral_add hT1_int hT2_int, hterm1]
  have h1 : -(∫ x : E3, T1 x) ≤ |∫ x : E3, T1 x| := neg_le_abs _
  have h2 : -(∫ x : E3, T2 x) ≤ |∫ x : E3, T2 x| := neg_le_abs _
  linarith

-- Integral Gronwall inequality for continuous functions on [0, T']

lemma integral_gronwall {T' A0 Z0 : ℝ} (hT' : 0 ≤ T') (hA0 : 0 ≤ A0)
    {Z : ℝ → ℝ} (hZ_cont : ContinuousOn Z (Icc 0 T'))
    (hZ_bd : ∀ t ∈ Icc 0 T', Z t ≤ Z0 + A0 * ∫ s in (0 : ℝ)..t, Z s) :
    Z T' ≤ Z0 * Real.exp (A0 * T') := by
  by_cases h0 : T' = 0
  · subst h0
    have h := hZ_bd 0 ⟨le_rfl, le_rfl⟩
    simpa using h
  have hT'_pos : 0 < T' := lt_of_le_of_ne hT' (Ne.symm h0)
  let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Z s
  let F : ℝ → ℝ := fun t => Real.exp (-A0 * t) * (Z0 + A0 * I t)
  have hI_int : ∀ a ∈ Icc 0 T', ∀ b ∈ Icc 0 T', IntervalIntegrable Z volume a b := fun a ha b hb =>
    (hZ_cont.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hI_cont : ContinuousOn I (Icc 0 T') := by
    obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ_cont
    set L := max Mz 0 + 1
    have hL_pos : 0 < L := by positivity
    refine Metric.continuousOn_iff.mpr fun t ht ε hε => ⟨ε / L, div_pos hε hL_pos, fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hsub : I s - I t = ∫ r in t..s, Z r := by
      dsimp only [I]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hI_int 0 ⟨le_rfl, hT'⟩ t ht) (hI_int t ht s hs)
      linarith
    rw [hsub]
    have hbd : ‖∫ r in t..s, Z r‖ ≤ (max Mz 0) * |s - t| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
        (hMz r (Set.uIcc_subset_Icc ht hs (Set.uIoc_subset_uIcc hr))).trans (le_max_left _ _)
    rw [Real.norm_eq_abs] at hbd
    calc |∫ r in t..s, Z r| ≤ (max Mz 0) * |s - t| := hbd
      _ ≤ L * |s - t| := mul_le_mul_of_nonneg_right (by linarith [le_max_right Mz 0]) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hF_deriv : ∀ t ∈ Ioo 0 T', HasDerivAt F
      (A0 * Real.exp (-A0 * t) * (Z t - (Z0 + A0 * I t))) t := fun t ht => by
    have hZ_at : ContinuousAt Z t := hZ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hI_d : HasDerivAt I (Z t) t := by
      have hmeas : StronglyMeasurableAtFilter Z (𝓝 t) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hZ_cont.mono Ioo_subset_Icc_self) t ht
      exact intervalIntegral.integral_hasDerivAt_right (hI_int 0 ⟨le_rfl, hT'⟩ t (Ioo_subset_Icc_self ht)) hmeas hZ_at
    have hexp_d : HasDerivAt (fun s => Real.exp (-A0 * s)) (-A0 * Real.exp (-A0 * t)) t := by
      have h1 := ((hasDerivAt_id' t).const_mul (-A0)).exp
      refine h1.congr_deriv ?_; ring
    have hlin_d : HasDerivAt (fun s => Z0 + A0 * I s) (A0 * Z t) t := (hI_d.const_mul A0).const_add Z0
    have hprod := hexp_d.mul hlin_d
    refine hprod.congr_deriv ?_; ring
  have hF_cont : ContinuousOn F (Icc 0 T') :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add (continuousOn_const.mul hI_cont))
  have hanti : AntitoneOn F (Icc 0 T') := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T') hF_cont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht; exact (hF_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hF_deriv t ht).deriv]
      have hbd := hZ_bd t (Ioo_subset_Icc_self ht)
      have hexp_pos : 0 < Real.exp (-A0 * t) := Real.exp_pos _
      nlinarith [mul_nonneg hA0 hexp_pos.le]
  have hFT' : F T' ≤ F 0 := hanti ⟨le_rfl, hT'⟩ ⟨hT', le_rfl⟩ hT'
  have hF0 : F 0 = Z0 := by simp [F, I]
  rw [hF0] at hFT'
  have hmul : Z0 + A0 * I T' ≤ Z0 * Real.exp (A0 * T') := by
    have hpos : 0 < Real.exp (A0 * T') := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_left hFT' hpos.le
    have hcancel : Real.exp (A0 * T') * Real.exp (-A0 * T') = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Z0 + A0 * I T' = (Real.exp (A0 * T') * Real.exp (-A0 * T')) * (Z0 + A0 * I T') := by rw [hcancel, one_mul]
      _ = Real.exp (A0 * T') * F T' := by dsimp only [F]; ring
      _ ≤ Real.exp (A0 * T') * Z0 := hm
      _ = Z0 * Real.exp (A0 * T') := by ring
  exact (hZ_bd T' ⟨hT', le_rfl⟩).trans hmul

-- =========================================================================
-- MODULE 6: Main Small-L^3 Regularity Theorem on R^3 x [0, T)
-- =========================================================================

lemma uniform_H5_on_Icc {T T' : ℝ} (_hT' : 0 ≤ T') (hT'T : T' < T) {v : E3 → ℝ → E3}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ S < T, ∃ C : ℝ, ∀ t ∈ Icc 0 S,
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T', H5Slice (v · t) B := by
  obtain ⟨C0, hC0⟩ := hHm 0 T' hT'T
  obtain ⟨C1, hC1⟩ := hHm 1 T' hT'T
  obtain ⟨C2, hC2⟩ := hHm 2 T' hT'T
  obtain ⟨C3, hC3⟩ := hHm 3 T' hT'T
  obtain ⟨C4, hC4⟩ := hHm 4 T' hT'T
  obtain ⟨C5, hC5⟩ := hHm 5 T' hT'T
  set C := max (max (max (max (max (max C0 0) C1) C2) C3) C4) C5
  have hC_nn : 0 ≤ C := by
    exact le_trans (le_max_right C0 0) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
  refine ⟨C ^ 2, sq_nonneg C, fun t ht => ?_⟩
  have ht_ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hT'T⟩
  have hslice := contDiff_slice_space hv ht_ico
  refine h5Slice_of_iteratedFDeriv hslice (sq_nonneg C) fun m hm => ?_
  have hcont : Continuous (iteratedFDeriv ℝ m (v · t)) :=
    (contDiff_infty.mp hslice m).continuous_iteratedFDeriv le_rfl
  have hbound : eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C := by
    interval_cases m
    · exact (hC0 t ht).trans (ENNReal.ofReal_le_ofReal (le_trans (le_max_left C0 0)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_max_left _ _)))))))
    · exact (hC1 t ht).trans (ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ C1)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))))
    · exact (hC2 t ht).trans (ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ C2)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
    · exact (hC3 t ht).trans (ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ C3)
        (le_trans (le_max_left _ _) (le_max_left _ _))))
    · exact (hC4 t ht).trans (ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ C4) (le_max_left _ _)))
    · exact (hC5 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_right _ C5))
  have hres := integral_sq_le_of_eLpNorm_le hcont hbound
  simpa [max_eq_left hC_nn] using hres

lemma enstrophy_monotone {T : ℝ} (hT : 0 < T) {v : E3 → ℝ → E3} {p : E3 → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ S < T, ∃ C : ℝ, ∀ t ∈ Icc 0 S,
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C)
    (hL3 : ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal 1)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∑ a : Fin 3, ∫ x : E3, gradSq (comp a (v · t)) x) ≤
      ∑ a : Fin 3, ∫ x : E3, gradSq (comp a (v · 0)) x := by
  obtain ⟨B, hB_nn, hH5⟩ := uniform_H5_on_Icc ht.1 ht.2 hv hHm
  let W : E3 → ℝ → E3 := fun x s => curl (v · s) x
  let R_W : E3 → ℝ → E3 := fun x s =>
    mk3 (lapScalar (comp 0 (curl (v · s))) x - comp 0 (curl (advect (v · s))) x)
        (lapScalar (comp 1 (curl (v · s))) x - comp 1 (curl (advect (v · s))) x)
        (lapScalar (comp 2 (curl (v · s))) x - comp 2 (curl (advect (v · s))) x)
  have hW_cd : ContDiffOn ℝ ∞ (↿W) (univ ×ˢ Ico 0 T) := contDiffOn_curl_uncurry hv
  have hRW_cd : ContDiffOn ℝ ∞ (↿R_W) (univ ×ˢ Ico 0 T) := by
    have hL := contDiffOn_lapVec_uncurry hW_cd
    have hC := contDiffOn_curl_uncurry (W := fun x s => advect (v · s) x) (contDiffOn_advect_uncurry hv)
    exact contDiffOn_mk3
      (((projE3 0).contDiff.comp_contDiffOn hL).sub ((projE3 0).contDiff.comp_contDiffOn hC))
      (((projE3 1).contDiff.comp_contDiffOn hL).sub ((projE3 1).contDiff.comp_contDiffOn hC))
      (((projE3 2).contDiff.comp_contDiffOn hL).sub ((projE3 2).contDiff.comp_contDiffOn hC))
  have hderiv : ∀ x, ∀ s ∈ Ioo 0 T, ∀ k : Fin 3, HasDerivAt (fun r => W x r k) (R_W x s k) s :=
    fun x s hs k => by
      have h := vorticity_pde_curl hns hv hp x hs k
      fin_cases k <;> exact h
  have hW2 : ∀ s ∈ Icc 0 t, ∀ k : Fin 3, Integrable (fun x => W x s k ^ 2) volume := fun s hs k => by
    have h5 := hH5 s hs
    fin_cases k
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h5.cd 2) 1).continuous
        (contDiff_pderiv_infty (contDiff_comp h5.cd 1) 2).continuous (h5.p1 1 2).1 (h5.p1 2 1).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h5.cd 0) 2).continuous
        (contDiff_pderiv_infty (contDiff_comp h5.cd 2) 0).continuous (h5.p1 2 0).1 (h5.p1 0 2).1
    · exact integrable_sq_sub2 (contDiff_pderiv_infty (contDiff_comp h5.cd 1) 0).continuous
        (contDiff_pderiv_infty (contDiff_comp h5.cd 0) 1).continuous (h5.p1 0 1).1 (h5.p1 1 0).1
  have hF_dom : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc 0 t,
      Integrable (fun x => ∑ k : Fin 3, 2 * W x s k * R_W x s k) volume ∧
      ∫ x : E3, |∑ k : Fin 3, 2 * W x s k * R_W x s k| ≤ M := by
    refine ⟨3 * (4 * B + 2 * (36 * B + 14400 * B ^ 2)), by positivity, fun s hs => ?_⟩
    have h5 := hH5 s hs
    obtain ⟨_, hN1, _⟩ := advect_H2_bounds h5
    have h2sub_bd : ∀ {f0 f1 : E3 → ℝ} {C : ℝ}, Continuous f0 → Continuous f1 →
        (Integrable (fun x => f0 x ^ 2) volume ∧ ∫ x, f0 x ^ 2 ≤ C) →
        (Integrable (fun x => f1 x ^ 2) volume ∧ ∫ x, f1 x ^ 2 ≤ C) →
        Integrable (fun x => (f0 x - f1 x) ^ 2) volume ∧ ∫ x, (f0 x - f1 x) ^ 2 ≤ 4 * C := fun {f0 f1 C} c0 c1 a0 a1 => by
      have hint := integrable_sq_sub2 c0 c1 a0.1 a1.1
      refine ⟨hint, ?_⟩
      have hadd12 : Integrable (fun x => f0 x ^ 2 + f1 x ^ 2) volume := a0.1.add a1.1
      have hle := integral_mono hint (hadd12.const_mul 2) fun x => by nlinarith [sq_nonneg (f0 x + f1 x)]
      have hia : ∫ x, (f0 x ^ 2 + f1 x ^ 2) = (∫ x, f0 x ^ 2) + ∫ x, f1 x ^ 2 := integral_add a0.1 a1.1
      rw [integral_const_mul, hia] at hle; linarith [a0.2, a1.2]
    have hsum3_bd : ∀ {f0 f1 f2 : E3 → ℝ} {C : ℝ}, Continuous f0 → Continuous f1 → Continuous f2 →
        (Integrable (fun x => f0 x ^ 2) volume ∧ ∫ x, f0 x ^ 2 ≤ C) →
        (Integrable (fun x => f1 x ^ 2) volume ∧ ∫ x, f1 x ^ 2 ≤ C) →
        (Integrable (fun x => f2 x ^ 2) volume ∧ ∫ x, f2 x ^ 2 ≤ C) →
        Integrable (fun x => (f0 x + f1 x + f2 x) ^ 2) volume ∧ ∫ x, (f0 x + f1 x + f2 x) ^ 2 ≤ 9 * C :=
      fun {f0 f1 f2 C} c0 c1 c2 a0 a1 a2 => by
        have hint := integrable_sq_sum3 c0 c1 c2 a0.1 a1.1 a2.1
        refine ⟨hint, ?_⟩
        have hadd12 : Integrable (fun x => f0 x ^ 2 + f1 x ^ 2) volume := a0.1.add a1.1
        have hadd123 : Integrable (fun x => (f0 x ^ 2 + f1 x ^ 2) + f2 x ^ 2) volume := hadd12.add a2.1
        have hle := integral_mono hint (hadd123.const_mul 3) fun x => by
          nlinarith [sq_nonneg (f0 x - f1 x), sq_nonneg (f1 x - f2 x), sq_nonneg (f2 x - f0 x)]
        have hia1 : ∫ x, ((f0 x ^ 2 + f1 x ^ 2) + f2 x ^ 2) = (∫ x, (f0 x ^ 2 + f1 x ^ 2)) + ∫ x, f2 x ^ 2 :=
          integral_add hadd12 a2.1
        have hia2 : ∫ x, (f0 x ^ 2 + f1 x ^ 2) = (∫ x, f0 x ^ 2) + ∫ x, f1 x ^ 2 := integral_add a0.1 a1.1
        rw [integral_const_mul, hia1, hia2] at hle; linarith [a0.2, a1.2, a2.2]
    have hW_bd : ∀ k : Fin 3, Integrable (fun x => W x s k ^ 2) volume ∧ ∫ x, W x s k ^ 2 ≤ 4 * B := fun k => by
      fin_cases k
      · exact h2sub_bd (contDiff_pderiv_infty (contDiff_comp h5.cd 2) 1).continuous
          (contDiff_pderiv_infty (contDiff_comp h5.cd 1) 2).continuous (h5.p1 1 2) (h5.p1 2 1)
      · exact h2sub_bd (contDiff_pderiv_infty (contDiff_comp h5.cd 0) 2).continuous
          (contDiff_pderiv_infty (contDiff_comp h5.cd 2) 0).continuous (h5.p1 2 0) (h5.p1 0 2)
      · exact h2sub_bd (contDiff_pderiv_infty (contDiff_comp h5.cd 1) 0).continuous
          (contDiff_pderiv_infty (contDiff_comp h5.cd 0) 1).continuous (h5.p1 0 1) (h5.p1 1 0)
    have hRW_bd : ∀ k : Fin 3, Integrable (fun x => R_W x s k ^ 2) volume ∧
        ∫ x, R_W x s k ^ 2 ≤ 2 * (36 * B + 14400 * B ^ 2) := fun k => by
      have hlap_bd : Integrable (fun x => lapScalar (comp k (curl (v · s))) x ^ 2) volume ∧
          ∫ x, lapScalar (comp k (curl (v · s))) x ^ 2 ≤ 36 * B := by
        have hω2_bd : ∀ j : Fin 3, Integrable (fun x => pderiv j (pderiv j (comp k (curl (v · s)))) x ^ 2) volume ∧
            ∫ x, pderiv j (pderiv j (comp k (curl (v · s)))) x ^ 2 ≤ 4 * B := fun j => by
          have hsub : ∀ b c : Fin 3,
              pderiv j (pderiv j (fun y => pderiv b (comp c (v · s)) y - pderiv c (comp b (v · s)) y)) =
                fun y => pderiv j (pderiv j (pderiv b (comp c (v · s)))) y -
                  pderiv j (pderiv j (pderiv c (comp b (v · s)))) y := fun b c => by
            have h1 : pderiv j (fun y => pderiv b (comp c (v · s)) y - pderiv c (comp b (v · s)) y) =
                fun y => pderiv j (pderiv b (comp c (v · s))) y - pderiv j (pderiv c (comp b (v · s))) y :=
              funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp h5.cd c) b).differentiable (by simp) y)
                ((contDiff_pderiv_infty (contDiff_comp h5.cd b) c).differentiable (by simp) y) j
            rw [h1]
            exact funext fun y => pderiv_sub
              ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd c) b) j).differentiable (by simp) y)
              ((contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd b) c) j).differentiable (by simp) y) j
          rcases ((by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k) with rfl | rfl | rfl
          · have heq : (fun x => pderiv j (pderiv j (comp 0 (curl (v · s)))) x ^ 2) = fun x =>
                (pderiv j (pderiv j (pderiv 1 (comp 2 (v · s)))) x - pderiv j (pderiv j (pderiv 2 (comp 1 (v · s)))) x) ^ 2 := by
              ext x; change pderiv j (pderiv j (fun y => pderiv 1 (comp 2 (v · s)) y - pderiv 2 (comp 1 (v · s)) y)) x ^ 2 = _; rw [hsub 1 2]
            rw [heq]
            exact h2sub_bd
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd 2) 1) j) j).continuous
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd 1) 2) j) j).continuous
              (h5.p3 j j 1 2) (h5.p3 j j 2 1)
          · have heq : (fun x => pderiv j (pderiv j (comp 1 (curl (v · s)))) x ^ 2) = fun x =>
                (pderiv j (pderiv j (pderiv 2 (comp 0 (v · s)))) x - pderiv j (pderiv j (pderiv 0 (comp 2 (v · s)))) x) ^ 2 := by
              ext x; change pderiv j (pderiv j (fun y => pderiv 2 (comp 0 (v · s)) y - pderiv 0 (comp 2 (v · s)) y)) x ^ 2 = _; rw [hsub 2 0]
            rw [heq]
            exact h2sub_bd
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd 0) 2) j) j).continuous
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd 2) 0) j) j).continuous
              (h5.p3 j j 2 0) (h5.p3 j j 0 2)
          · have heq : (fun x => pderiv j (pderiv j (comp 2 (curl (v · s)))) x ^ 2) = fun x =>
                (pderiv j (pderiv j (pderiv 0 (comp 1 (v · s)))) x - pderiv j (pderiv j (pderiv 1 (comp 0 (v · s)))) x) ^ 2 := by
              ext x; change pderiv j (pderiv j (fun y => pderiv 0 (comp 1 (v · s)) y - pderiv 1 (comp 0 (v · s)) y)) x ^ 2 = _; rw [hsub 0 1]
            rw [heq]
            exact h2sub_bd
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd 1) 0) j) j).continuous
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd 0) 1) j) j).continuous
              (h5.p3 j j 0 1) (h5.p3 j j 1 0)
        have heq : (fun x => lapScalar (comp k (curl (v · s))) x ^ 2) = fun x =>
            (pderiv 0 (pderiv 0 (comp k (curl (v · s)))) x + pderiv 1 (pderiv 1 (comp k (curl (v · s)))) x +
              pderiv 2 (pderiv 2 (comp k (curl (v · s)))) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
        rw [heq]
        simpa [show (9 : ℝ) * (4 * B) = 36 * B by ring] using
          hsum3_bd
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h5.cd k) 0) 0).continuous
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h5.cd k) 1) 1).continuous
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h5.cd k) 2) 2).continuous
            (hω2_bd 0) (hω2_bd 1) (hω2_bd 2)
      have hcN_bd : Integrable (fun x => comp k (curl (advect (v · s))) x ^ 2) volume ∧
          ∫ x, comp k (curl (advect (v · s))) x ^ 2 ≤ 14400 * B ^ 2 := by
        rcases ((by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k) with rfl | rfl | rfl
        · have heq : (fun x => comp 0 (curl (advect (v · s))) x ^ 2) = fun x =>
              (pderiv 1 (comp 2 (advect (v · s))) x - pderiv 2 (comp 1 (advect (v · s))) x) ^ 2 := rfl
          rw [heq]
          simpa [show (4 : ℝ) * (3600 * B ^ 2) = 14400 * B ^ 2 by ring] using
            h2sub_bd (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h5.cd) 2) 1).continuous
              (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h5.cd) 1) 2).continuous (hN1 1 2) (hN1 2 1)
        · have heq : (fun x => comp 1 (curl (advect (v · s))) x ^ 2) = fun x =>
              (pderiv 2 (comp 0 (advect (v · s))) x - pderiv 0 (comp 2 (advect (v · s))) x) ^ 2 := rfl
          rw [heq]
          simpa [show (4 : ℝ) * (3600 * B ^ 2) = 14400 * B ^ 2 by ring] using
            h2sub_bd (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h5.cd) 0) 2).continuous
              (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h5.cd) 2) 0).continuous (hN1 2 0) (hN1 0 2)
        · have heq : (fun x => comp 2 (curl (advect (v · s))) x ^ 2) = fun x =>
              (pderiv 0 (comp 1 (advect (v · s))) x - pderiv 1 (comp 0 (advect (v · s))) x) ^ 2 := rfl
          rw [heq]
          simpa [show (4 : ℝ) * (3600 * B ^ 2) = 14400 * B ^ 2 by ring] using
            h2sub_bd (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h5.cd) 1) 0).continuous
              (contDiff_pderiv_infty (contDiff_comp (contDiff_advect h5.cd) 0) 1).continuous (hN1 0 1) (hN1 1 0)
      have hRW_eq : (fun x => R_W x s k ^ 2) = fun x =>
          (lapScalar (comp k (curl (v · s))) x - comp k (curl (advect (v · s))) x) ^ 2 := by
        ext x; fin_cases k <;> rfl
      rw [hRW_eq]
      have hlapω_c : Continuous (lapScalar (comp k (curl (v · s)))) :=
        continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp h5.cd k) j) j).continuous
      have hint := integrable_sq_sub2 hlapω_c (contDiff_curl_comp (contDiff_advect h5.cd) k).continuous hlap_bd.1 hcN_bd.1
      refine ⟨hint, ?_⟩
      have hadd_lr : Integrable (fun x => lapScalar (comp k (curl (v · s))) x ^ 2 + comp k (curl (advect (v · s))) x ^ 2) volume :=
        hlap_bd.1.add hcN_bd.1
      have hle := integral_mono hint (hadd_lr.const_mul 2) fun x => by
        nlinarith [sq_nonneg (lapScalar (comp k (curl (v · s))) x + comp k (curl (advect (v · s))) x)]
      have hia : ∫ x, (lapScalar (comp k (curl (v · s))) x ^ 2 + comp k (curl (advect (v · s))) x ^ 2) =
          (∫ x, lapScalar (comp k (curl (v · s))) x ^ 2) + ∫ x, comp k (curl (advect (v · s))) x ^ 2 :=
        integral_add hlap_bd.1 hcN_bd.1
      rw [integral_const_mul, hia] at hle; linarith [hlap_bd.2, hcN_bd.2]
    have hprod_k : ∀ k : Fin 3, Integrable (fun x => 2 * W x s k * R_W x s k) volume ∧
        ∫ x, |2 * W x s k * R_W x s k| ≤ 4 * B + 2 * (36 * B + 14400 * B ^ 2) := fun k => by
      have hm : Integrable (fun x => W x s k * R_W x s k) volume :=
        integrable_mul_of_sq (contDiff_curl_comp h5.cd k).continuous.aestronglyMeasurable
          ((projE3 k).continuous.comp (contDiff_slice_space hRW_cd ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuous).aestronglyMeasurable
          (hW_bd k).1 (hRW_bd k).1
      have h2m : Integrable (fun x => 2 * W x s k * R_W x s k) volume := by
        simpa [mul_assoc] using hm.const_mul 2
      refine ⟨h2m, ?_⟩
      have hdom : Integrable (fun x => W x s k ^ 2 + R_W x s k ^ 2) volume := (hW_bd k).1.add (hRW_bd k).1
      have hle := integral_mono h2m.abs hdom fun x => by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (W x s k - R_W x s k), sq_nonneg (W x s k + R_W x s k)]
      have hia : ∫ x, (W x s k ^ 2 + R_W x s k ^ 2) = (∫ x, W x s k ^ 2) + ∫ x, R_W x s k ^ 2 :=
        integral_add (hW_bd k).1 (hRW_bd k).1
      rw [hia] at hle; linarith [(hW_bd k).2, (hRW_bd k).2]
    refine ⟨integrable_finsetSum _ fun k _ => (hprod_k k).1, ?_⟩
    have hle := integral_mono (integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => (hprod_k k).1).abs
      (integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => (hprod_k k).1.abs) fun x => Finset.abs_sum_le_sum_abs _ _
    rw [integral_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => (hprod_k k).1.abs, Fin.sum_univ_three] at hle
    linarith [(hprod_k 0).2, (hprod_k 1).2, (hprod_k 2).2]
  have hdiff := integral_sq_diff_eq hW_cd hRW_cd hderiv le_rfl ht.1 ht.2 hW2 hF_dom
  have hrhs_np : ∫ s in (0 : ℝ)..t, (∫ x : E3, ∑ k : Fin 3, 2 * W x s k * R_W x s k) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
    have hs_ico : s ∈ Ico 0 T := ⟨hs.1.le, lt_of_le_of_lt hs.2 ht.2⟩
    have hL3s := integral_cube_le_of_eLpNorm_le (contDiff_slice_space hv hs_ico).continuous zero_le_one (hL3 s hs_ico)
    have hsum_eq : (fun x => ∑ k : Fin 3, 2 * W x s k * R_W x s k) = fun x =>
        ∑ a : Fin 3, 2 * comp a (curl (v · s)) x *
          (lapScalar (comp a (curl (v · s))) x - comp a (curl (advect (v · s))) x) := by
      ext x; refine Finset.sum_congr rfl fun k _ => by fin_cases k <;> rfl
    rw [hsum_eq]
    exact enstrophy_rhs_nonpos (hH5 s (Ioc_subset_Icc_self hs)) (fun x => hdiv x s hs_ico)
      ⟨hL3s.1, by simpa using hL3s.2⟩
  have hYt : ∫ x : E3, ∑ k : Fin 3, W x t k ^ 2 = ∑ a : Fin 3, ∫ x : E3, gradSq (comp a (v · t)) x :=
    integral_sq_curl_eq_grad (hH5 t ⟨ht.1, le_rfl⟩) (fun x => hdiv x t ht)
  have hY0 : ∫ x : E3, ∑ k : Fin 3, W x 0 k ^ 2 = ∑ a : Fin 3, ∫ x : E3, gradSq (comp a (v · 0)) x :=
    integral_sq_curl_eq_grad (hH5 0 ⟨le_rfl, ht.1⟩) (fun x => hdiv x 0 ⟨le_rfl, hT⟩)
  linarith [hdiff.2]

lemma laplacian_gronwall {T : ℝ} (hT : 0 < T) {v : E3 → ℝ → E3} {p : E3 → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ S < T, ∃ C : ℝ, ∀ t ∈ Icc 0 S,
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C)
    (hL3 : ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal 1)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ x : E3, ∑ a : Fin 3, lapScalar (comp a (v · t)) x ^ 2) ≤
      (∫ x : E3, ∑ a : Fin 3, lapScalar (comp a (v · 0)) x ^ 2) *
        Real.exp (884736 * (∑ a : Fin 3, ∫ x : E3, gradSq (comp a (v · 0)) x) ^ 2 * T) := by
  obtain ⟨B, hB_nn, hH5⟩ := uniform_H5_on_Icc ht.1 ht.2 hv hHm
  set Y0 := ∑ a : Fin 3, ∫ x : E3, gradSq (comp a (v · 0)) x
  set A0 := 884736 * Y0 ^ 2
  have hY0_nn : 0 ≤ Y0 := Finset.sum_nonneg fun a _ =>
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA0_nn : 0 ≤ A0 := by positivity
  let W : E3 → ℝ → E3 := fun x s => curl (curl (v · s)) x
  let R_W : E3 → ℝ → E3 := fun x s =>
    mk3 (lapScalar (comp 0 (curl (curl (v · s)))) x - comp 0 (curl (curl (advect (v · s)))) x)
        (lapScalar (comp 1 (curl (curl (v · s)))) x - comp 1 (curl (curl (advect (v · s)))) x)
        (lapScalar (comp 2 (curl (curl (v · s)))) x - comp 2 (curl (curl (advect (v · s)))) x)
  have hW_cd : ContDiffOn ℝ ∞ (↿W) (univ ×ˢ Ico 0 T) :=
    contDiffOn_curl_uncurry (W := fun x s => curl (v · s) x) (contDiffOn_curl_uncurry hv)
  have hRW_cd : ContDiffOn ℝ ∞ (↿R_W) (univ ×ˢ Ico 0 T) := by
    have hL := contDiffOn_lapVec_uncurry hW_cd
    have hC := contDiffOn_curl_uncurry (W := fun x s => curl (advect (v · s)) x)
      (contDiffOn_curl_uncurry (W := fun x s => advect (v · s) x) (contDiffOn_advect_uncurry hv))
    exact contDiffOn_mk3
      (((projE3 0).contDiff.comp_contDiffOn hL).sub ((projE3 0).contDiff.comp_contDiffOn hC))
      (((projE3 1).contDiff.comp_contDiffOn hL).sub ((projE3 1).contDiff.comp_contDiffOn hC))
      (((projE3 2).contDiff.comp_contDiffOn hL).sub ((projE3 2).contDiff.comp_contDiffOn hC))
  have hderiv : ∀ x, ∀ s ∈ Ioo 0 T, ∀ k : Fin 3, HasDerivAt (fun r => W x r k) (R_W x s k) s :=
    fun x s hs k => by
      have h := eta_pde_curl hns hv hp x hs k
      fin_cases k <;> exact h
  have h2sub_bd : ∀ {f0 f1 : E3 → ℝ} {C : ℝ}, Continuous f0 → Continuous f1 →
      (Integrable (fun x => f0 x ^ 2) volume ∧ ∫ x, f0 x ^ 2 ≤ C) →
      (Integrable (fun x => f1 x ^ 2) volume ∧ ∫ x, f1 x ^ 2 ≤ C) →
      Integrable (fun x => (f0 x - f1 x) ^ 2) volume ∧ ∫ x, (f0 x - f1 x) ^ 2 ≤ 4 * C := fun {f0 f1 C} c0 c1 a0 a1 => by
    have hint := integrable_sq_sub2 c0 c1 a0.1 a1.1
    refine ⟨hint, ?_⟩
    have hadd12 : Integrable (fun x => f0 x ^ 2 + f1 x ^ 2) volume := a0.1.add a1.1
    have hle := integral_mono hint (hadd12.const_mul 2) fun x => by nlinarith [sq_nonneg (f0 x + f1 x)]
    have hia : ∫ x, (f0 x ^ 2 + f1 x ^ 2) = (∫ x, f0 x ^ 2) + ∫ x, f1 x ^ 2 := integral_add a0.1 a1.1
    rw [integral_const_mul, hia] at hle; linarith [a0.2, a1.2]
  have hsum3_bd : ∀ {f0 f1 f2 : E3 → ℝ} {C : ℝ}, Continuous f0 → Continuous f1 → Continuous f2 →
      (Integrable (fun x => f0 x ^ 2) volume ∧ ∫ x, f0 x ^ 2 ≤ C) →
      (Integrable (fun x => f1 x ^ 2) volume ∧ ∫ x, f1 x ^ 2 ≤ C) →
      (Integrable (fun x => f2 x ^ 2) volume ∧ ∫ x, f2 x ^ 2 ≤ C) →
      Integrable (fun x => (f0 x + f1 x + f2 x) ^ 2) volume ∧ ∫ x, (f0 x + f1 x + f2 x) ^ 2 ≤ 9 * C :=
    fun {f0 f1 f2 C} c0 c1 c2 a0 a1 a2 => by
      have hint := integrable_sq_sum3 c0 c1 c2 a0.1 a1.1 a2.1
      refine ⟨hint, ?_⟩
      have hadd12 : Integrable (fun x => f0 x ^ 2 + f1 x ^ 2) volume := a0.1.add a1.1
      have hadd123 : Integrable (fun x => (f0 x ^ 2 + f1 x ^ 2) + f2 x ^ 2) volume := hadd12.add a2.1
      have hle := integral_mono hint (hadd123.const_mul 3) fun x => by
        nlinarith [sq_nonneg (f0 x - f1 x), sq_nonneg (f1 x - f2 x), sq_nonneg (f2 x - f0 x)]
      have hia1 : ∫ x, ((f0 x ^ 2 + f1 x ^ 2) + f2 x ^ 2) = (∫ x, (f0 x ^ 2 + f1 x ^ 2)) + ∫ x, f2 x ^ 2 :=
        integral_add hadd12 a2.1
      have hia2 : ∫ x, (f0 x ^ 2 + f1 x ^ 2) = (∫ x, f0 x ^ 2) + ∫ x, f1 x ^ 2 := integral_add a0.1 a1.1
      rw [integral_const_mul, hia1, hia2] at hle; linarith [a0.2, a1.2, a2.2]
  have hW_bd_all : ∀ s ∈ Icc 0 t, ∀ k : Fin 3, Integrable (fun x => W x s k ^ 2) volume ∧ ∫ x, W x s k ^ 2 ≤ 9 * B :=
    fun s hs k => by
      have h5 := hH5 s hs
      have hs_ico : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have heq : (fun x => W x s k ^ 2) = fun x =>
          (pderiv 0 (pderiv 0 (comp k (v · s))) x + pderiv 1 (pderiv 1 (comp k (v · s))) x +
            pderiv 2 (pderiv 2 (comp k (v · s))) x) ^ 2 := by
        ext x
        change comp k (curl (curl (v · s))) x ^ 2 = _
        rw [curl_curl_eq_neg_lapScalar h5.cd (fun y => hdiv y s hs_ico) x k]
        simp only [lapScalar, Fin.sum_univ_three]; ring
      rw [heq]
      exact hsum3_bd
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 0) 0).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 1) 1).continuous
        (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 2) 2).continuous
        (h5.p2 0 0 k) (h5.p2 1 1 k) (h5.p2 2 2 k)
  set M := 3 * (9 * B + 2 * (81 * B + 230400 * B ^ 2))
  have hM_nn : 0 ≤ M := by positivity
  have hF_dom : ∀ s ∈ Icc 0 t,
      Integrable (fun x => ∑ k : Fin 3, 2 * W x s k * R_W x s k) volume ∧
      ∫ x : E3, |∑ k : Fin 3, 2 * W x s k * R_W x s k| ≤ M := fun s hs => by
    have h5 := hH5 s hs
    have hs_ico : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    obtain ⟨_, _, hN2⟩ := advect_H2_bounds h5
    have hRW_bd : ∀ k : Fin 3, Integrable (fun x => R_W x s k ^ 2) volume ∧
        ∫ x, R_W x s k ^ 2 ≤ 2 * (81 * B + 230400 * B ^ 2) := fun k => by
      have hlapη_bd : Integrable (fun x => lapScalar (comp k (curl (curl (v · s)))) x ^ 2) volume ∧
          ∫ x, lapScalar (comp k (curl (curl (v · s)))) x ^ 2 ≤ 81 * B := by
        have hη_fun : comp k (curl (curl (v · s))) = fun y => -lapScalar (comp k (v · s)) y :=
          funext fun y => curl_curl_eq_neg_lapScalar h5.cd (fun z => hdiv z s hs_ico) y k
        have hη2_bd : ∀ j : Fin 3, Integrable (fun x => pderiv j (pderiv j (comp k (curl (curl (v · s))))) x ^ 2) volume ∧
            ∫ x, pderiv j (pderiv j (comp k (curl (curl (v · s))))) x ^ 2 ≤ 9 * B := fun j => by
          have hpd1 : pderiv j (comp k (curl (curl (v · s)))) = fun y =>
              -(pderiv j (pderiv 0 (pderiv 0 (comp k (v · s)))) y +
                pderiv j (pderiv 1 (pderiv 1 (comp k (v · s)))) y +
                pderiv j (pderiv 2 (pderiv 2 (comp k (v · s)))) y) := by
            ext y; rw [hη_fun]
            have hd : ∀ l : Fin 3, DifferentiableAt ℝ (pderiv l (pderiv l (comp k (v · s)))) y := fun l =>
              (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) l) l).differentiable (by simp) y
            have hlap_d : DifferentiableAt ℝ (lapScalar (comp k (v · s))) y := DifferentiableAt.fun_sum fun l _ => hd l
            rw [pderiv_neg hlap_d j,
              show pderiv j (lapScalar (comp k (v · s))) y = ∑ l : Fin 3, pderiv j (pderiv l (pderiv l (comp k (v · s)))) y from
                pderiv_sum Finset.univ (fun l _ => hd l) j, Fin.sum_univ_three]
          have hpd2 : ∀ x, pderiv j (pderiv j (comp k (curl (curl (v · s))))) x =
              -(pderiv j (pderiv j (pderiv 0 (pderiv 0 (comp k (v · s))))) x +
                pderiv j (pderiv j (pderiv 1 (pderiv 1 (comp k (v · s))))) x +
                pderiv j (pderiv j (pderiv 2 (pderiv 2 (comp k (v · s))))) x) := fun x => by
            rw [hpd1]
            have d0 := (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 0) 0) j).differentiable (by simp) x
            have d1 := (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 1) 1) j).differentiable (by simp) x
            have d2 := (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 2) 2) j).differentiable (by simp) x
            rw [pderiv_neg ((d0.fun_add d1).fun_add d2) j, pderiv_add (d0.fun_add d1) d2 j, pderiv_add d0 d1 j]
          have heq : (fun x => pderiv j (pderiv j (comp k (curl (curl (v · s))))) x ^ 2) = fun x =>
              (pderiv j (pderiv j (pderiv 0 (pderiv 0 (comp k (v · s))))) x +
                pderiv j (pderiv j (pderiv 1 (pderiv 1 (comp k (v · s))))) x +
                pderiv j (pderiv j (pderiv 2 (pderiv 2 (comp k (v · s))))) x) ^ 2 := by ext x; rw [hpd2 x]; ring
          rw [heq]
          exact hsum3_bd
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 0) 0) j) j).continuous
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 1) 1) j) j).continuous
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd k) 2) 2) j) j).continuous
            (h5.p4 j j 0 0 k) (h5.p4 j j 1 1 k) (h5.p4 j j 2 2 k)
        have heq : (fun x => lapScalar (comp k (curl (curl (v · s)))) x ^ 2) = fun x =>
            (pderiv 0 (pderiv 0 (comp k (curl (curl (v · s))))) x +
              pderiv 1 (pderiv 1 (comp k (curl (curl (v · s))))) x +
              pderiv 2 (pderiv 2 (comp k (curl (curl (v · s))))) x) ^ 2 := by ext x; simp [lapScalar, Fin.sum_univ_three]
        rw [heq]
        simpa [show (9 : ℝ) * (9 * B) = 81 * B by ring] using
          hsum3_bd
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp (contDiff_curl h5.cd) k) 0) 0).continuous
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp (contDiff_curl h5.cd) k) 1) 1).continuous
            (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp (contDiff_curl h5.cd) k) 2) 2).continuous
            (hη2_bd 0) (hη2_bd 1) (hη2_bd 2)
      have hccN_bd : Integrable (fun x => comp k (curl (curl (advect (v · s)))) x ^ 2) volume ∧
          ∫ x, comp k (curl (curl (advect (v · s)))) x ^ 2 ≤ 230400 * B ^ 2 := by
        have hN_cd := contDiff_advect h5.cd
        have hcN1_bd : ∀ i b, Integrable (fun x => pderiv i (comp b (curl (advect (v · s)))) x ^ 2) volume ∧
            ∫ x, pderiv i (comp b (curl (advect (v · s)))) x ^ 2 ≤ 57600 * B ^ 2 := fun i b => by
          have hsub : ∀ p q : Fin 3, pderiv i (fun y => pderiv p (comp q (advect (v · s))) y - pderiv q (comp p (advect (v · s))) y) =
              fun y => pderiv i (pderiv p (comp q (advect (v · s)))) y - pderiv i (pderiv q (comp p (advect (v · s)))) y := fun p q =>
            funext fun y => pderiv_sub ((contDiff_pderiv_infty (contDiff_comp hN_cd q) p).differentiable (by simp) y)
              ((contDiff_pderiv_infty (contDiff_comp hN_cd p) q).differentiable (by simp) y) i
          rcases ((by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) b) with rfl | rfl | rfl
          · have heq : (fun x => pderiv i (comp 0 (curl (advect (v · s)))) x ^ 2) = fun x =>
                (pderiv i (pderiv 1 (comp 2 (advect (v · s)))) x - pderiv i (pderiv 2 (comp 1 (advect (v · s)))) x) ^ 2 := by
              ext x; change pderiv i (fun y => pderiv 1 (comp 2 (advect (v · s))) y - pderiv 2 (comp 1 (advect (v · s))) y) x ^ 2 = _; rw [hsub 1 2]
            rw [heq]
            simpa [show (4 : ℝ) * (14400 * B ^ 2) = 57600 * B ^ 2 by ring] using
              h2sub_bd (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 1) i).continuous
                (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 2) i).continuous (hN2 i 1 2) (hN2 i 2 1)
          · have heq : (fun x => pderiv i (comp 1 (curl (advect (v · s)))) x ^ 2) = fun x =>
                (pderiv i (pderiv 2 (comp 0 (advect (v · s)))) x - pderiv i (pderiv 0 (comp 2 (advect (v · s)))) x) ^ 2 := by
              ext x; change pderiv i (fun y => pderiv 2 (comp 0 (advect (v · s))) y - pderiv 0 (comp 2 (advect (v · s))) y) x ^ 2 = _; rw [hsub 2 0]
            rw [heq]
            simpa [show (4 : ℝ) * (14400 * B ^ 2) = 57600 * B ^ 2 by ring] using
              h2sub_bd (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 2) i).continuous
                (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 2) 0) i).continuous (hN2 i 2 0) (hN2 i 0 2)
          · have heq : (fun x => pderiv i (comp 2 (curl (advect (v · s)))) x ^ 2) = fun x =>
                (pderiv i (pderiv 0 (comp 1 (advect (v · s)))) x - pderiv i (pderiv 1 (comp 0 (advect (v · s)))) x) ^ 2 := by
              ext x; change pderiv i (fun y => pderiv 0 (comp 1 (advect (v · s))) y - pderiv 1 (comp 0 (advect (v · s))) y) x ^ 2 = _; rw [hsub 0 1]
            rw [heq]
            simpa [show (4 : ℝ) * (14400 * B ^ 2) = 57600 * B ^ 2 by ring] using
              h2sub_bd (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 1) 0) i).continuous
                (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp hN_cd 0) 1) i).continuous (hN2 i 0 1) (hN2 i 1 0)
        rcases ((by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k) with rfl | rfl | rfl
        · have heq : (fun x => comp 0 (curl (curl (advect (v · s)))) x ^ 2) = fun x =>
              (pderiv 1 (comp 2 (curl (advect (v · s)))) x - pderiv 2 (comp 1 (curl (advect (v · s)))) x) ^ 2 := rfl
          rw [heq]
          simpa [show (4 : ℝ) * (57600 * B ^ 2) = 230400 * B ^ 2 by ring] using
            h2sub_bd (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 2) 1).continuous
              (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 1) 2).continuous (hcN1_bd 1 2) (hcN1_bd 2 1)
        · have heq : (fun x => comp 1 (curl (curl (advect (v · s)))) x ^ 2) = fun x =>
              (pderiv 2 (comp 0 (curl (advect (v · s)))) x - pderiv 0 (comp 2 (curl (advect (v · s)))) x) ^ 2 := rfl
          rw [heq]
          simpa [show (4 : ℝ) * (57600 * B ^ 2) = 230400 * B ^ 2 by ring] using
            h2sub_bd (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 0) 2).continuous
              (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 2) 0).continuous (hcN1_bd 2 0) (hcN1_bd 0 2)
        · have heq : (fun x => comp 2 (curl (curl (advect (v · s)))) x ^ 2) = fun x =>
              (pderiv 0 (comp 1 (curl (advect (v · s)))) x - pderiv 1 (comp 0 (curl (advect (v · s)))) x) ^ 2 := rfl
          rw [heq]
          simpa [show (4 : ℝ) * (57600 * B ^ 2) = 230400 * B ^ 2 by ring] using
            h2sub_bd (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 1) 0).continuous
              (contDiff_pderiv_infty (contDiff_curl_comp hN_cd 0) 1).continuous (hcN1_bd 0 1) (hcN1_bd 1 0)
      have hRW_eq : (fun x => R_W x s k ^ 2) = fun x =>
          (lapScalar (comp k (curl (curl (v · s)))) x - comp k (curl (curl (advect (v · s)))) x) ^ 2 := by
        ext x; fin_cases k <;> rfl
      rw [hRW_eq]
      have hlapη_c : Continuous (lapScalar (comp k (curl (curl (v · s))))) :=
        continuous_finsetSum _ fun j _ => (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_curl_comp (contDiff_curl h5.cd) k) j) j).continuous
      have hint := integrable_sq_sub2 hlapη_c
        (contDiff_curl_comp (contDiff_curl (contDiff_advect h5.cd)) k).continuous hlapη_bd.1 hccN_bd.1
      refine ⟨hint, ?_⟩
      have hadd_lr : Integrable (fun x => lapScalar (comp k (curl (curl (v · s)))) x ^ 2 +
          comp k (curl (curl (advect (v · s)))) x ^ 2) volume := hlapη_bd.1.add hccN_bd.1
      have hle := integral_mono hint (hadd_lr.const_mul 2) fun x => by
        nlinarith [sq_nonneg (lapScalar (comp k (curl (curl (v · s)))) x + comp k (curl (curl (advect (v · s)))) x)]
      have hia : ∫ x, (lapScalar (comp k (curl (curl (v · s)))) x ^ 2 + comp k (curl (curl (advect (v · s)))) x ^ 2) =
          (∫ x, lapScalar (comp k (curl (curl (v · s)))) x ^ 2) + ∫ x, comp k (curl (curl (advect (v · s)))) x ^ 2 :=
        integral_add hlapη_bd.1 hccN_bd.1
      rw [integral_const_mul, hia] at hle; linarith [hlapη_bd.2, hccN_bd.2]
    have hprod_k : ∀ k : Fin 3, Integrable (fun x => 2 * W x s k * R_W x s k) volume ∧
        ∫ x, |2 * W x s k * R_W x s k| ≤ 9 * B + 2 * (81 * B + 230400 * B ^ 2) := fun k => by
      have hm : Integrable (fun x => W x s k * R_W x s k) volume :=
        integrable_mul_of_sq (contDiff_curl_comp (contDiff_curl h5.cd) k).continuous.aestronglyMeasurable
          ((projE3 k).continuous.comp (contDiff_slice_space hRW_cd hs_ico).continuous).aestronglyMeasurable
          (hW_bd_all s hs k).1 (hRW_bd k).1
      have h2m : Integrable (fun x => 2 * W x s k * R_W x s k) volume := by simpa [mul_assoc] using hm.const_mul 2
      refine ⟨h2m, ?_⟩
      have hdom : Integrable (fun x => W x s k ^ 2 + R_W x s k ^ 2) volume := (hW_bd_all s hs k).1.add (hRW_bd k).1
      have hle := integral_mono h2m.abs hdom fun x => by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (W x s k - R_W x s k), sq_nonneg (W x s k + R_W x s k)]
      have hia : ∫ x, (W x s k ^ 2 + R_W x s k ^ 2) = (∫ x, W x s k ^ 2) + ∫ x, R_W x s k ^ 2 :=
        integral_add (hW_bd_all s hs k).1 (hRW_bd k).1
      rw [hia] at hle; linarith [(hW_bd_all s hs k).2, (hRW_bd k).2]
    constructor
    · exact integrable_finsetSum _ fun k _ => (hprod_k k).1
    · have hle := integral_mono (integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => (hprod_k k).1).abs
        (integrable_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => (hprod_k k).1.abs) fun x => Finset.abs_sum_le_sum_abs _ _
      rw [integral_finsetSum (Finset.univ : Finset (Fin 3)) fun k _ => (hprod_k k).1.abs, Fin.sum_univ_three] at hle
      have hM_def : M = 3 * (9 * B + 2 * (81 * B + 230400 * B ^ 2)) := rfl
      linarith [hM_def, hle, (hprod_k 0).2, (hprod_k 1).2, (hprod_k 2).2]
  let Z : ℝ → ℝ := fun s => ∫ x : E3, ∑ k : Fin 3, W x s k ^ 2
  let g : ℝ → ℝ := fun s => ∫ x : E3, ∑ k : Fin 3, 2 * W x s k * R_W x s k
  have hdiff_ab : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, a ≤ b →
      IntegrableOn g (Ioc a b) volume ∧ Z b - Z a = ∫ s in a..b, g s := fun a ha b hb hab =>
    integral_sq_diff_eq hW_cd hRW_cd hderiv ha.1 hab (lt_of_le_of_lt hb.2 ht.2)
      (fun s hs k => (hW_bd_all s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩ k).1)
      ⟨M, hM_nn, fun s hs => hF_dom s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩⟩
  have hg_abs_le : ∀ s ∈ Icc 0 t, |g s| ≤ M := fun s hs =>
    (abs_integral_le_integral_abs).trans (hF_dom s hs).2
  have hZ_cont : ContinuousOn Z (Icc 0 t) := by
    set L := M + 1
    have hL_pos : 0 < L := by positivity
    refine Metric.continuousOn_iff.mpr fun s₁ hs₁ ε hε => ⟨ε / L, div_pos hε hL_pos, fun s₂ hs₂ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip : ∀ a ∈ Icc 0 t, ∀ b ∈ Icc 0 t, a ≤ b → |Z b - Z a| ≤ M * (b - a) := fun a ha b hb hab => by
      rw [(hdiff_ab a ha b hb hab).2]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := a) (b := b) (C := M)
        fun r hr => by
          rw [Set.uIoc_of_le hab] at hr
          rw [Real.norm_eq_abs]; exact hg_abs_le r ⟨ha.1.trans hr.1.le, hr.2.trans hb.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
      exact hbd
    have hdiff_le : |Z s₂ - Z s₁| ≤ M * |s₂ - s₁| := by
      rcases le_total s₁ s₂ with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hlip s₁ hs₁ s₂ hs₂ hle
      · rw [abs_sub_comm (Z s₂), abs_sub_comm s₂, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hlip s₂ hs₂ s₁ hs₁ hle
    calc |Z s₂ - Z s₁| ≤ M * |s₂ - s₁| := hdiff_le
      _ ≤ L * |s₂ - s₁| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hZ_gron_hyp : ∀ s ∈ Icc 0 t, Z s ≤ Z 0 + A0 * ∫ r in (0 : ℝ)..s, Z r := fun s hs => by
    have hd := hdiff_ab 0 ⟨le_rfl, ht.1⟩ s hs hs.1
    have hmono : ∫ r in (0 : ℝ)..s, g r ≤ A0 * ∫ r in (0 : ℝ)..s, Z r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hs.1
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr hd.1)
        (((hZ_cont.mono (Set.Icc_subset_Icc_right hs.2)).const_mul A0).intervalIntegrable_of_Icc hs.1)
        fun r hr => ?_
      have hr_ico : r ∈ Ico 0 T := ⟨hr.1, lt_of_le_of_lt (hr.2.trans hs.2) ht.2⟩
      have hL3r := integral_cube_le_of_eLpNorm_le (contDiff_slice_space hv hr_ico).continuous zero_le_one (hL3 r hr_ico)
      have hYr := enstrophy_monotone hT hns hdiv hv hp hHm hL3 hr_ico
      have hsum_eq : (fun x => ∑ k : Fin 3, 2 * W x r k * R_W x r k) = fun x =>
          ∑ a : Fin 3, 2 * comp a (curl (curl (v · r))) x *
            (lapScalar (comp a (curl (curl (v · r)))) x - comp a (curl (curl (advect (v · r)))) x) := by
        ext x; refine Finset.sum_congr rfl fun k _ => by fin_cases k <;> rfl
      dsimp only [g, Z, A0]
      rw [hsum_eq]
      exact eta_rhs_bound (hH5 r ⟨hr.1, hr.2.trans hs.2⟩) (fun x => hdiv x r hr_ico)
        ⟨hL3r.1, by simpa using hL3r.2⟩ hY0_nn hYr
    linarith [hd.2]
  have hgron := integral_gronwall ht.1 hA0_nn hZ_cont hZ_gron_hyp
  have hZ_eq : ∀ s ∈ Icc 0 t, Z s = ∫ x : E3, ∑ a : Fin 3, lapScalar (comp a (v · s)) x ^ 2 := fun s hs => by
    have h5 := hH5 s hs
    have hs_ico : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => Finset.sum_congr rfl fun a _ => ?_)
    change comp a (curl (curl (v · s))) x ^ 2 = _
    rw [curl_curl_eq_neg_lapScalar h5.cd (fun y => hdiv y s hs_ico) x a]; ring
  rw [hZ_eq t ⟨ht.1, le_rfl⟩, hZ_eq 0 ⟨le_rfl, ht.1⟩] at hgron
  have hZ0_nn : 0 ≤ ∫ x : E3, ∑ a : Fin 3, lapScalar (comp a (v · 0)) x ^ 2 :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hgron.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hA0_nn)) hZ0_nn)

-- Main Theorem: Uniform L^infty bound on R^3 x [0, T) for any smooth solution with ||v(.,t)||_{L^3} <= C <= 1

theorem small_L3_linfty_bound {T : ℝ} (hT : 0 < T) {v : E3 → ℝ → E3} {p : E3 → ℝ → ℝ}
    (hns : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ S < T, ∃ C : ℝ, ∀ t ∈ Icc 0 S,
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C)
    (hL3 : ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) :
    ∃ M : ℝ, ∀ x : E3, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M := by
  obtain ⟨C, _, hC1, hC_bd⟩ := hL3
  have hL3_1 : ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal 1 := fun t ht =>
    (hC_bd t ht).trans (ENNReal.ofReal_le_ofReal hC1)
  set Y0 := ∑ a : Fin 3, ∫ x : E3, gradSq (comp a (v · 0)) x
  set Z0 := ∫ x : E3, ∑ a : Fin 3, lapScalar (comp a (v · 0)) x ^ 2
  set A0 := 884736 * Y0 ^ 2
  set M := Real.sqrt (48 * Real.sqrt (Y0 * (Z0 * Real.exp (A0 * T))))
  refine ⟨M, fun x t ht => ?_⟩
  obtain ⟨B, _, hH5⟩ := uniform_H5_on_Icc ht.1 ht.2 hv hHm
  have h5 := hH5 t ⟨ht.1, le_rfl⟩
  have hYt : (∑ a : Fin 3, ∫ y : E3, gradSq (comp a (v · t)) y) ≤ Y0 :=
    enstrophy_monotone hT hns hdiv hv hp hHm hL3_1 ht
  have hZt : (∫ y : E3, ∑ a : Fin 3, lapScalar (comp a (v · t)) y ^ 2) ≤ Z0 * Real.exp (A0 * T) :=
    laplacian_gronwall hT hns hdiv hv hp hHm hL3_1 ht
  have hlap_int : ∀ a : Fin 3, Integrable (fun y => lapScalar (comp a (v · t)) y ^ 2) volume := fun a => by
    have heq : (fun y => lapScalar (comp a (v · t)) y ^ 2) = fun y =>
        (pderiv 0 (pderiv 0 (comp a (v · t))) y + pderiv 1 (pderiv 1 (comp a (v · t))) y +
          pderiv 2 (pderiv 2 (comp a (v · t))) y) ^ 2 := by ext y; simp [lapScalar, Fin.sum_univ_three]
    rw [heq]
    exact integrable_sq_sum3
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd a) 0) 0).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd a) 1) 1).continuous
      (contDiff_pderiv_infty (contDiff_pderiv_infty (contDiff_comp h5.cd a) 2) 2).continuous
      (h5.p2 0 0 a).1 (h5.p2 1 1 a).1 (h5.p2 2 2 a).1
  have hcomp_bd : ∀ a : Fin 3, comp a (v · t) x ^ 2 ≤ 16 * Real.sqrt (Y0 * (Z0 * Real.exp (A0 * T))) := fun a => by
    have hag := agmon_3d_sq (contDiff_comp h5.cd a) (h5.p0 a).1 (fun i => (h5.p1 i a).1)
      (fun i j => (h5.p2 i j a).1) (fun i j k => (h5.p3 i j k a).1) x
    have hGa : ∫ y : E3, gradSq (comp a (v · t)) y ≤ Y0 := by
      have hle : ∫ y : E3, gradSq (comp a (v · t)) y ≤ ∑ b : Fin 3, ∫ y : E3, gradSq (comp b (v · t)) y :=
        Finset.single_le_sum (f := fun b : Fin 3 => ∫ y : E3, gradSq (comp b (v · t)) y)
          (fun b _ => integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ a)
      exact hle.trans hYt
    have hHa : ∫ y : E3, lapScalar (comp a (v · t)) y ^ 2 ≤ Z0 * Real.exp (A0 * T) := by
      have hle : ∫ y : E3, lapScalar (comp a (v · t)) y ^ 2 ≤
          ∑ b : Fin 3, ∫ y : E3, lapScalar (comp b (v · t)) y ^ 2 :=
        Finset.single_le_sum (f := fun b : Fin 3 => ∫ y : E3, lapScalar (comp b (v · t)) y ^ 2)
          (fun b _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ a)
      rw [← integral_finsetSum _ fun b _ => hlap_int b] at hle
      exact hle.trans hZt
    have hGa_nn : 0 ≤ ∫ y : E3, gradSq (comp a (v · t)) y :=
      integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hHa_nn : 0 ≤ ∫ y : E3, lapScalar (comp a (v · t)) y ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hY0_nn : 0 ≤ Y0 := hGa_nn.trans hGa
    have hprod := mul_le_mul hGa hHa hHa_nn hY0_nn
    exact hag.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num))
  have hnorm_sq : ‖v x t‖ ^ 2 ≤ 48 * Real.sqrt (Y0 * (Z0 * Real.exp (A0 * T))) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (v x t).ofLp 0 ^ 2 ≤ 16 * Real.sqrt (Y0 * (Z0 * Real.exp (A0 * T))) := hcomp_bd 0
    have h1 : (v x t).ofLp 1 ^ 2 ≤ 16 * Real.sqrt (Y0 * (Z0 * Real.exp (A0 * T))) := hcomp_bd 1
    have h2 : (v x t).ofLp 2 ^ 2 ≤ 16 * Real.sqrt (Y0 * (Z0 * Real.exp (A0 * T))) := hcomp_bd 2
    linarith
  exact Real.le_sqrt_of_sq_le hnorm_sq

end
end NS_SmallL3

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro u₀ _ _ T hT _ v p ⟨hns, hdiv, _, hv, hp, hHm⟩ hL3
  exact NS_SmallL3.small_L3_linfty_bound hT hns hdiv hv hp hHm hL3
