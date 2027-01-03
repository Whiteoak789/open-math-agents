import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R2
import Mathlib

/-
Half-space backward uniqueness for parabolic differential inequalities (Escauriaza-Seregin-Sverak).
Self-contained proof of NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1.R2.H3.
-/

namespace NS_BackwardUniqueness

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

lemma e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply]

-- =========================================================================
-- MODULE 1: Coordinate calculus, Fubini, orthogonal rotation, time reversal
-- =========================================================================

def comp (k : Fin 3) (u : E3 → E3) (x : E3) : ℝ := u x k

def pderiv (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ := fderiv ℝ f x (e i)

def projE3 (k : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj k

@[simp] lemma projE3_apply (k : Fin 3) (x : E3) : projE3 k x = x k := rfl

def dx (i : Fin 3) (f : E3 × ℝ → ℝ) (p : E3 × ℝ) : ℝ :=
  pderiv i (fun x => f (x, p.2)) p.1

def dt (f : E3 × ℝ → ℝ) (p : E3 × ℝ) : ℝ :=
  deriv (fun t => f (p.1, t)) p.2

def lapX (f : E3 × ℝ → ℝ) (p : E3 × ℝ) : ℝ :=
  ∑ i : Fin 3, dx i (dx i f) p

def gradXSq (f : E3 × ℝ → ℝ) (p : E3 × ℝ) : ℝ :=
  ∑ i : Fin 3, (dx i f p) ^ 2

def lapScalar (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, pderiv i (pderiv i f) x

def gradSq (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, (pderiv i f x) ^ 2

lemma dx_eq_fderiv {f : E3 × ℝ → ℝ} {p : E3 × ℝ} (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    dx i f p = fderiv ℝ f p (e i, 0) := by
  have h1 : HasFDerivAt (fun x : E3 => (x, p.2)) (ContinuousLinearMap.inl ℝ E3 ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h2 := hf.hasFDerivAt.comp p.1 h1
  have hval := congrArg (fun L => L (e i)) h2.fderiv
  exact hval

lemma dt_eq_fderiv {f : E3 × ℝ → ℝ} {p : E3 × ℝ} (hf : DifferentiableAt ℝ f p) :
    dt f p = fderiv ℝ f p (0, 1) := by
  have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) (0, (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h2 := hf.hasFDerivAt.comp_hasDerivAt p.2 h1
  exact h2.deriv

lemma contDiffAt_dx {n : ℕ} {f : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f p) (i : Fin 3) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (dx i f) p := by
  have hev : dx i f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (e i, 0) := by
    have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
      have h1 : ContDiffAt ℝ 1 f p := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
      exact h1.eventually (by simp) |>.mono fun q hq => hq.differentiableAt (by simp)
    exact hd.mono fun q hq => dx_eq_fderiv hq i
  have hfd : ContDiffAt ℝ (n : WithTop ℕ∞) (fun q => fderiv ℝ f q (e i, 0)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).contDiff.contDiffAt.comp p
      (hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))
  exact hfd.congr_of_eventuallyEq hev

lemma contDiffAt_dt {n : ℕ} {f : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f p) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (dt f) p := by
  have hev : dt f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (0, 1) := by
    have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
      have h1 : ContDiffAt ℝ 1 f p := hf.of_le (by exact_mod_cast Nat.le_add_left 1 n)
      exact h1.eventually (by simp) |>.mono fun q hq => hq.differentiableAt (by simp)
    exact hd.mono fun q hq => dt_eq_fderiv hq
  have hfd : ContDiffAt ℝ (n : WithTop ℕ∞) (fun q => fderiv ℝ f q (0, 1)) p :=
    (ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).contDiff.contDiffAt.comp p
      (hf.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))
  exact hfd.congr_of_eventuallyEq hev

lemma contDiff_dx_infty {f : E3 × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (dx i f) := by
  have heq : dx i f = fun q => fderiv ℝ f q (e i, 0) :=
    funext fun q => dx_eq_fderiv (hf.differentiable (by simp) q) i
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

lemma contDiff_dt_infty {f : E3 × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dt f) := by
  have heq : dt f = fun q => fderiv ℝ f q (0, 1) :=
    funext fun q => dt_eq_fderiv (hf.differentiable (by simp) q)
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))

lemma dx_add {f g : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun x => g (x, p.2)) p.1) (i : Fin 3) :
    dx i (fun q => f q + g q) p = dx i f p + dx i g p := by
  simpa [dx, pderiv] using congrArg (fun L => L (e i)) (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv

lemma dx_sub {f g : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun x => g (x, p.2)) p.1) (i : Fin 3) :
    dx i (fun q => f q - g q) p = dx i f p - dx i g p := by
  simpa [dx, pderiv] using congrArg (fun L => L (e i)) (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv

lemma dx_neg {f : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1) (i : Fin 3) :
    dx i (fun q => -f q) p = -dx i f p := by
  have h := congrArg (fun L => L (e i)) hf.hasFDerivAt.fun_neg.fderiv
  simpa [dx, pderiv] using h

lemma dx_mul {f g : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1)
    (hg : DifferentiableAt ℝ (fun x => g (x, p.2)) p.1) (i : Fin 3) :
    dx i (fun q => f q * g q) p = dx i f p * g p + f p * dx i g p := by
  have h := congrArg (fun L => L (e i)) (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
  change dx i (fun q => f q * g q) p = f p * dx i g p + g p * dx i f p at h
  linarith

lemma dx_const_mul {f : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1) (c : ℝ) (i : Fin 3) :
    dx i (fun q => c * f q) p = c * dx i f p := by
  rw [dx_mul (differentiableAt_const c) hf]
  simp [dx, pderiv]

lemma dx_sum {ι : Type*} (s : Finset ι) {f : ι → E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (fun x => f a (x, p.2)) p.1) (i : Fin 3) :
    dx i (fun q => ∑ a ∈ s, f a q) p = ∑ a ∈ s, dx i (f a) p := by
  simpa [dx, pderiv] using congrArg (fun L => L (e i))
    (HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt).fderiv

lemma dx_exp {f : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun x => f (x, p.2)) p.1) (i : Fin 3) :
    dx i (fun q => Real.exp (f q)) p = Real.exp (f p) * dx i f p := by
  have h := (Real.hasDerivAt_exp (f p)).comp_hasFDerivAt p.1 hf.hasFDerivAt
  have hval : fderiv ℝ (fun x => Real.exp (f (x, p.2))) p.1 (e i) =
      (Real.exp (f p) • fderiv ℝ (fun x => f (x, p.2)) p.1) (e i) :=
    congrArg (fun L => L (e i)) h.fderiv
  simpa [dx, pderiv, smul_eq_mul] using hval

lemma dt_add {f g : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun t => f (p.1, t)) p.2)
    (hg : DifferentiableAt ℝ (fun t => g (p.1, t)) p.2) :
    dt (fun q => f q + g q) p = dt f p + dt g p :=
  (hf.hasDerivAt.fun_add hg.hasDerivAt).deriv

lemma dt_sub {f g : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun t => f (p.1, t)) p.2)
    (hg : DifferentiableAt ℝ (fun t => g (p.1, t)) p.2) :
    dt (fun q => f q - g q) p = dt f p - dt g p :=
  (hf.hasDerivAt.fun_sub hg.hasDerivAt).deriv

lemma dt_neg {f : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun t => f (p.1, t)) p.2) :
    dt (fun q => -f q) p = -dt f p :=
  hf.hasDerivAt.fun_neg.deriv

lemma dt_mul {f g : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun t => f (p.1, t)) p.2)
    (hg : DifferentiableAt ℝ (fun t => g (p.1, t)) p.2) :
    dt (fun q => f q * g q) p = dt f p * g p + f p * dt g p :=
  (hf.hasDerivAt.fun_mul hg.hasDerivAt).deriv

lemma dt_sum {ι : Type*} (s : Finset ι) {f : ι → E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (fun t => f a (p.1, t)) p.2) :
    dt (fun q => ∑ a ∈ s, f a q) p = ∑ a ∈ s, dt (f a) p :=
  (HasDerivAt.fun_sum fun a ha => (hf a ha).hasDerivAt).deriv

lemma dt_exp {f : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hf : DifferentiableAt ℝ (fun t => f (p.1, t)) p.2) :
    dt (fun q => Real.exp (f q)) p = Real.exp (f p) * dt f p := by
  exact hf.hasDerivAt.exp.deriv

lemma differentiableAt_sliceX {f : E3 × ℝ → ℝ} {p : E3 × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 :=
  hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))

lemma differentiableAt_sliceT {f : E3 × ℝ → ℝ} {p : E3 × ℝ} (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun t => f (p.1, t)) p.2 :=
  hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)

lemma dx_dx_comm {f : E3 × ℝ → ℝ} {p : E3 × ℝ} (hf : ContDiffAt ℝ 2 f p) (i j : Fin 3) :
    dx i (dx j f) p = dx j (dx i f) p := by
  have hev1 : dx j f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (e j, 0) :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun q hq => dx_eq_fderiv (hq.differentiableAt (by simp)) j
  have hev2 : dx i f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (e i, 0) :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun q hq => dx_eq_fderiv (hq.differentiableAt (by simp)) i
  have hfd1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : dx i (dx j f) p = fderiv ℝ (fderiv ℝ f) p (e i, 0) (e j, 0) := by
    have hL : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ ((e j, (0 : ℝ)))) (fderiv ℝ f q))
        ((ContinuousLinearMap.apply ℝ ℝ ((e j, (0 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((e j, (0 : ℝ)))).hasFDerivAt.comp p hfd1.hasFDerivAt
    have hL' : HasFDerivAt (dx j f)
        ((ContinuousLinearMap.apply ℝ ℝ ((e j, (0 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      hL.congr_of_eventuallyEq hev1
    rw [dx_eq_fderiv hL'.differentiableAt i, hL'.fderiv]
    rfl
  have h2 : dx j (dx i f) p = fderiv ℝ (fderiv ℝ f) p (e j, 0) (e i, 0) := by
    have hL : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))) (fderiv ℝ f q))
        ((ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).hasFDerivAt.comp p hfd1.hasFDerivAt
    have hL' : HasFDerivAt (dx i f)
        ((ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      hL.congr_of_eventuallyEq hev2
    rw [dx_eq_fderiv hL'.differentiableAt j, hL'.fderiv]
    rfl
  rw [h1, h2]
  exact hf.isSymmSndFDerivAt (x := p) (by simp) (e i, 0) (e j, 0)

lemma dx_dt_comm {f : E3 × ℝ → ℝ} {p : E3 × ℝ} (hf : ContDiffAt ℝ 2 f p) (i : Fin 3) :
    dx i (dt f) p = dt (dx i f) p := by
  have hev1 : dt f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (0, 1) :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun q hq => dt_eq_fderiv (hq.differentiableAt (by simp))
  have hev2 : dx i f =ᶠ[𝓝 p] fun q => fderiv ℝ f q (e i, 0) :=
    ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun q hq => dx_eq_fderiv (hq.differentiableAt (by simp)) i
  have hfd1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : dx i (dt f) p = fderiv ℝ (fderiv ℝ f) p (e i, 0) (0, 1) := by
    have hL : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))) (fderiv ℝ f q))
        ((ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).hasFDerivAt.comp p hfd1.hasFDerivAt
    have hL' : HasFDerivAt (dt f)
        ((ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      hL.congr_of_eventuallyEq hev1
    rw [dx_eq_fderiv hL'.differentiableAt i, hL'.fderiv]
    rfl
  have h2 : dt (dx i f) p = fderiv ℝ (fderiv ℝ f) p (0, 1) (e i, 0) := by
    have hL : HasFDerivAt (fun q => (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))) (fderiv ℝ f q))
        ((ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).hasFDerivAt.comp p hfd1.hasFDerivAt
    have hL' : HasFDerivAt (dx i f)
        ((ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      hL.congr_of_eventuallyEq hev2
    rw [dt_eq_fderiv hL'.differentiableAt, hL'.fderiv]
    rfl
  rw [h1, h2]
  exact hf.isSymmSndFDerivAt (x := p) (by simp) (e i, 0) (0, 1)

-- Measure-preserving R^3 splitting & divergence integrals = 0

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
  have hp : ∀ y : E3, pderiv 0 g y = pderiv i f (swap0 i y) := fun y => by
    have hfd : HasFDerivAt g ((fderiv ℝ f (swap0 i y)).comp (swap0 i).toContinuousLinearMap) y :=
      (hf.differentiable (by simp) (swap0 i y)).hasFDerivAt.comp y
        (swap0 i).toContinuousLinearMap.hasFDerivAt
    have hval := congrArg (fun L => L (e 0)) hfd.fderiv
    simpa [pderiv, swap0_e0] using hval
  have hmp_swap : MeasurePreserving (swap0 i).toHomeomorph.toMeasurableEquiv
      (volume : Measure E3) (volume : Measure E3) :=
    (swap0 i).measurePreserving
  have hstep1 : ∫ x : E3, pderiv i f x = ∫ y : E3, pderiv 0 g y := by
    rw [← hmp_swap.integral_comp' (g := pderiv i f)]
    exact integral_congr_ae (Eventually.of_forall fun y => (hp y).symm)
  rw [hstep1]
  have hmp := prod3Equiv_measurePreserving
  rw [← hmp.integral_comp' (g := pderiv 0 g)]
  have hg_pd_cont : Continuous (pderiv 0 g) :=
    (ContinuousLinearMap.apply ℝ ℝ (e 0)).continuous.comp (hg_cd.continuous_fderiv (by simp))
  have hg_pd_cs : HasCompactSupport (pderiv 0 g) :=
    HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun x hx => by
      by_contra hnot
      have hz : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hx (by simp [pderiv, hz.fderiv_eq])
  have hint_prod : Integrable (fun q : ℝ × (ℝ × ℝ) => pderiv 0 g (prod3Equiv q))
      (volume.prod (volume.prod volume)) :=
    (hmp.integrable_comp_emb prod3Equiv.measurableEmbedding).mpr
      (hg_pd_cont.integrable_of_hasCompactSupport hg_pd_cs)
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun bc => ?_)
  let h : ℝ → ℝ := fun a => g (mk3 a bc.1 bc.2)
  have hmk : ContDiff ℝ 1 (fun a : ℝ => mk3 a bc.1 bc.2) := by
    have heq : (fun a : ℝ => mk3 a bc.1 bc.2) = fun a => mk3 0 bc.1 bc.2 + a • e 0 := by
      ext a j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
    rw [heq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hh_cd : ContDiff ℝ 1 h := hg_cd.comp hmk
  have hh_cs : HasCompactSupport h := by
    obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : E3)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro a ha
    have hball : mk3 a bc.1 bc.2 ∈ closedBall (0 : E3) R := hR (subset_tsupport g ha)
    rw [mem_closedBall, dist_zero_right] at hball
    have habs : |a| ≤ R := by
      calc |a| = ‖mk3 a bc.1 bc.2 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖mk3 a bc.1 bc.2‖ := PiLp.norm_apply_le _ 0
        _ ≤ R := hball
    exact abs_le.mp habs
  have hderiv : ∀ a : ℝ, pderiv 0 g (prod3Equiv (a, bc)) = deriv h a := fun a => by
    have hlin : HasDerivAt (fun s : ℝ => mk3 s bc.1 bc.2) (e 0) a := by
      have heq : (fun s : ℝ => mk3 s bc.1 bc.2) = fun s => mk3 0 bc.1 bc.2 + s • e 0 := by
        ext s j; fin_cases j <;> simp [mk3, e, PiLp.single_apply]
      rw [heq]
      simpa using ((hasDerivAt_id a).smul_const (e 0)).const_add (mk3 0 bc.1 bc.2)
    have hfd := (hg_cd.differentiable (by simp) (mk3 a bc.1 bc.2)).hasFDerivAt.comp_hasDerivAt a hlin
    exact hfd.deriv.symm
  simp_rw [hderiv]
  exact integral_deriv_eq_zero_of_compactSupport hh_cd hh_cs

lemma hasCompactSupport_dx {f : E3 × ℝ → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (dx i f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun p hp => by
    by_contra hnot
    have hz : f =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hzx : (fun x => f (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hz
    exact hp (by simp [dx, pderiv, hzx.fderiv_eq])

lemma hasCompactSupport_dt {f : E3 × ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (dt f) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun p hp => by
    by_contra hnot
    have hz : f =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hzt : (fun t => f (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hz
    exact hp (by simp [dt, hzt.deriv_eq])

lemma integral_dx_eq_zero {f : E3 × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (i : Fin 3) : ∫ p : E3 × ℝ, dx i f p = 0 := by
  have hcont : Continuous (dx i f) := by
    have heq : dx i f = fun q => fderiv ℝ f q (e i, 0) :=
      funext fun q => dx_eq_fderiv (hf.differentiable (by simp) q) i
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).continuous.comp
      (hf.continuous_fderiv (by simp))
  have hint : Integrable (dx i f) := hcont.integrable_of_hasCompactSupport (hasCompactSupport_dx hs i)
  change ∫ p : E3 × ℝ, dx i f p ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  have hslice_cd : ContDiff ℝ 1 (fun x => f (x, t)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hslice_cs : HasCompactSupport (fun x => f (x, t)) :=
    HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_fst)
      fun x hx => ⟨(x, t), subset_tsupport f hx, rfl⟩
  exact integral_pderiv_eq_zero hslice_cd hslice_cs i

lemma integral_dt_eq_zero {f : E3 × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∫ p : E3 × ℝ, dt f p = 0 := by
  have hcont : Continuous (dt f) := by
    have heq : dt f = fun q => fderiv ℝ f q (0, 1) :=
      funext fun q => dt_eq_fderiv (hf.differentiable (by simp) q)
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).continuous.comp
      (hf.continuous_fderiv (by simp))
  have hint : Integrable (dt f) := hcont.integrable_of_hasCompactSupport (hasCompactSupport_dt hs)
  change ∫ p : E3 × ℝ, dt f p ∂(volume.prod volume) = 0
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have hslice_cd : ContDiff ℝ 1 (fun t => f (x, t)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hslice_cs : HasCompactSupport (fun t => f (x, t)) :=
    HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_snd)
      fun t ht => ⟨(x, t), subset_tsupport f ht, rfl⟩
  exact integral_deriv_eq_zero_of_compactSupport hslice_cd hslice_cs

-- Orthogonal frame in R^3 sending e 0 to ‖a‖⁻¹ • a

def cross3 (u v : E3) : E3 :=
  mk3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

lemma inner_cross3_left (u v : E3) : inner ℝ u (cross3 u v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3]; ring

lemma inner_cross3_right (u v : E3) : inner ℝ v (cross3 u v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross3]; ring

lemma norm_sq_cross3 (u v : E3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [cross3]; ring

lemma exists_ortho_equiv_e0 (a : E3) (ha : a ≠ 0) :
    ∃ Q : E3 ≃ₗᵢ[ℝ] E3, Q (e 0) = ‖a‖⁻¹ • a := by
  set u0 : E3 := ‖a‖⁻¹ • a
  have hu0 : ‖u0‖ = 1 := by
    simp [u0, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  let v : E3 := if |u0 0| ≤ 1 / 2 then e 0 else e 1
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; split_ifs <;> exact norm_e _
  have hv_sq : (inner ℝ u0 v) ^ 2 ≤ 3 / 4 := by
    by_cases h : |u0 0| ≤ 1 / 2
    · have hin : inner ℝ u0 v = u0 0 := by
        simp only [v, h, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_three, e_apply]
        simp
      rw [hin]
      nlinarith [sq_abs (u0 0), abs_nonneg (u0 0)]
    · have hin : inner ℝ u0 v = u0 1 := by
        simp only [v, h, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_three, e_apply]
        simp
      rw [hin]
      have hsq : (u0 0) ^ 2 + (u0 1) ^ 2 + (u0 2) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq u0
        rw [hu0, one_pow, Fin.sum_univ_three] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hlt : 1 / 2 < |u0 0| := lt_of_not_ge h
      have h0 : (1 / 4 : ℝ) < (u0 0) ^ 2 := by nlinarith [sq_abs (u0 0)]
      nlinarith [sq_nonneg (u0 2)]
  set v1 : E3 := v - inner ℝ u0 v • u0
  have hv1_ne : v1 ≠ 0 := by
    intro h0
    have hsq : ‖v1‖ ^ 2 = 1 - (inner ℝ u0 v) ^ 2 := by
      rw [show v1 = v - inner ℝ u0 v • u0 from rfl, norm_sub_sq_real, norm_smul, hu0, hv_norm,
        Real.norm_eq_abs, mul_one, inner_smul_right, real_inner_comm v u0, sq_abs]
      ring
    rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
    linarith
  set u1 : E3 := ‖v1‖⁻¹ • v1
  have hu1 : ‖u1‖ = 1 := by
    simp [u1, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv1_ne)]
  have hu01 : inner ℝ u0 u1 = 0 := by
    have h0 : inner ℝ u0 v1 = 0 := by
      simp [v1, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu0]
    simp [u1, inner_smul_right, h0]
  set u2 : E3 := cross3 u0 u1
  have hu2 : ‖u2‖ = 1 := by
    have hsq : ‖u2‖ ^ 2 = 1 := by
      rw [norm_sq_cross3, hu0, hu1, hu01]; norm_num
    nlinarith [norm_nonneg u2]
  have hu02 : inner ℝ u0 u2 = 0 := inner_cross3_left u0 u1
  have hu12 : inner ℝ u1 u2 = 0 := inner_cross3_right u0 u1
  let toLin : E3 →ₗ[ℝ] E3 :=
    { toFun := fun y => y 0 • u0 + y 1 • u1 + y 2 • u2
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [smul_add, mul_smul] }
  have hnorm_toLin (y : E3) : ‖toLin y‖ = ‖y‖ := by
    have hsq : ‖toLin y‖ ^ 2 = ‖y‖ ^ 2 := by
      change ‖y 0 • u0 + y 1 • u1 + y 2 • u2‖ ^ 2 = ‖y‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hu0, hu1, hu2, hu01, hu02, hu12,
        real_inner_comm u0 u1, real_inner_comm u0 u2, real_inner_comm u1 u2,
        starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (toLin y), norm_nonneg y]
  let invLin : E3 →ₗ[ℝ] E3 :=
    { toFun := fun z => mk3 (inner ℝ u0 z) (inner ℝ u1 z) (inner ℝ u2 z)
      map_add' := fun x y => by ext j; fin_cases j <;> simp [mk3, inner_add_right]
      map_smul' := fun c x => by ext j; fin_cases j <;> simp [mk3, inner_smul_right] }
  have hleft : ∀ y : E3, invLin (toLin y) = y := fun y => by
    ext j
    fin_cases j <;>
      simp [invLin, toLin, mk3, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hu0, hu1, hu2, hu01, hu02, hu12,
        real_inner_comm u0 u1, real_inner_comm u0 u2, real_inner_comm u1 u2]
  have hsurj : Function.Surjective toLin := by
    have hinj : Function.Injective toLin := fun x y hxy => by
      have := congrArg invLin hxy; simpa [hleft] using this
    exact LinearMap.injective_iff_surjective.mp hinj
  have hright : ∀ z : E3, toLin (invLin z) = z := fun z => by
    obtain ⟨y, rfl⟩ := hsurj z
    rw [hleft]
  refine ⟨{ toLinearEquiv := LinearEquiv.ofLinear toLin invLin
              (LinearMap.ext hright) (LinearMap.ext hleft)
            norm_map' := hnorm_toLin }, ?_⟩
  change (e 0 0) • u0 + (e 0 1) • u1 + (e 0 2) • u2 = u0
  simp [e_apply]

lemma laplacian_comp_isometry_translate (Q : E3 ≃ₗᵢ[ℝ] E3) (x0 : E3)
    {f : E3 → E3} {y : E3} (hf : ContDiffAt ℝ 2 f (x0 + Q y)) :
    Δ (fun z => f (x0 + Q z)) y = Δ f (x0 + Q y) := by
  let b0 := EuclideanSpace.basisFun (Fin 3) ℝ
  let bQ : OrthonormalBasis (Fin 3) ℝ E3 := b0.map Q
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun z => f (x0 + Q z)) b0) y
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f bQ) (x0 + Q y)
  rw [h1, h2]
  have haff_cd : ContDiff ℝ 2 (fun z : E3 => x0 + Q z) := contDiff_const.add Q.contDiff
  have hfd_aff (z : E3) : HasFDerivAt (fun w : E3 => x0 + Q w) Q.toContinuousLinearMap z := by
    have h := (hasFDerivAt_const x0 z).fun_add (Q.toContinuousLinearMap.hasFDerivAt (x := z))
    exact h.congr_fderiv (zero_add _)
  have hev_fd : fderiv ℝ (fun z => f (x0 + Q z)) =ᶠ[𝓝 y]
      fun z => (fderiv ℝ f (x0 + Q z)).comp Q.toContinuousLinearMap := by
    have hd : ∀ᶠ w in 𝓝 (x0 + Q y), DifferentiableAt ℝ f w :=
      ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
        fun w hw => hw.differentiableAt (by simp)
    exact ((haff_cd.continuous.continuousAt (x := y)).eventually hd).mono fun z hz =>
      (hz.hasFDerivAt.comp z (hfd_aff z)).fderiv
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) (x0 + Q y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  let postComp : (E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E3) :=
    ContinuousLinearMap.compL ℝ E3 E3 E3 |>.flip Q.toContinuousLinearMap
  have hfd2 : HasFDerivAt (fderiv ℝ (fun z => f (x0 + Q z)))
      ((postComp.comp (fderiv ℝ (fderiv ℝ f) (x0 + Q y))).comp Q.toContinuousLinearMap) y := by
    have hcomp1 : HasFDerivAt (fun z => postComp (fderiv ℝ f (x0 + Q z)))
        ((postComp.comp (fderiv ℝ (fderiv ℝ f) (x0 + Q y))).comp Q.toContinuousLinearMap) y :=
      postComp.hasFDerivAt.comp y (hf1.hasFDerivAt.comp y (hfd_aff y))
    exact hcomp1.congr_of_eventuallyEq hev_fd
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfd2.fderiv]
  simp [postComp, bQ, b0]

lemma lapScalar_comp_eq {u : E3 → E3} {x : E3} (hu : ContDiffAt ℝ 2 u x) (k : Fin 3) :
    (Δ u x) k = lapScalar (comp k u) x := by
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap]
  have hsum : (∑ j : Fin 3, iteratedFDeriv ℝ 2 u x ![EuclideanSpace.basisFun (Fin 3) ℝ j,
      EuclideanSpace.basisFun (Fin 3) ℝ j]) k =
      ∑ j : Fin 3, (iteratedFDeriv ℝ 2 u x ![e j, e j]) k := by
    simp [e, Fin.sum_univ_three]
  rw [hsum, lapScalar]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : pderiv j (comp k u) =ᶠ[𝓝 x] fun y => (projE3 k) ((fderiv ℝ u y) (e j)) := by
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
      ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
        fun y hy => hy.differentiableAt (by simp)
    exact hd.mono fun y hy => by
      have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u y)) y :=
        (projE3 k).hasFDerivAt.comp y hy.hasFDerivAt
      simpa [pderiv, projE3] using congrArg (fun L => L (e j)) hfd.fderiv
  have hL : HasFDerivAt (fun y => projE3 k ((ContinuousLinearMap.apply ℝ E3 (e j)) (fderiv ℝ u y)))
      (((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).hasFDerivAt.comp x hu1.hasFDerivAt
  have hL' := hL.congr_of_eventuallyEq hev
  simpa [pderiv, projE3] using (congrArg (fun L => L (e j)) hL'.fderiv).symm

lemma pderiv_comp_le_fderiv {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) (i k : Fin 3) :
    |pderiv i (comp k u) x| ≤ ‖fderiv ℝ u x‖ := by
  have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u x)) x :=
    (projE3 k).hasFDerivAt.comp x hu.hasFDerivAt
  have hval : pderiv i (comp k u) x = (fderiv ℝ u x (e i)) k := by
    simpa [pderiv, projE3] using congrArg (fun L => L (e i)) hfd.fderiv
  rw [hval]
  calc |(fderiv ℝ u x (e i)) k| = ‖(fderiv ℝ u x (e i)) k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x (e i)‖ := PiLp.norm_apply_le _ k
    _ ≤ ‖fderiv ℝ u x‖ * ‖e i‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ u x‖ := by simp [norm_e]

lemma fderiv_norm_sq_le_sum_gradSq {u : E3 → E3} {x : E3} (hu : DifferentiableAt ℝ u x) :
    ‖fderiv ℝ u x‖ ^ 2 ≤ ∑ k : Fin 3, gradSq (comp k u) x := by
  have hnonneg : 0 ≤ ∑ k : Fin 3, gradSq (comp k u) x :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖fderiv ℝ u x‖ ≤ Real.sqrt (∑ k : Fin 3, gradSq (comp k u) x) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hsq : ‖fderiv ℝ u x v‖ ^ 2 ≤ (∑ k : Fin 3, gradSq (comp k u) x) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hcomp (k : Fin 3) : (fderiv ℝ u x v) k = ∑ j : Fin 3, v j * pderiv j (comp k u) x := by
        conv_lhs => rw [e3_eq_sum v]
        rw [map_sum]
        have heq (j : Fin 3) : (fderiv ℝ u x (e j)) k = pderiv j (comp k u) x := by
          have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u x)) x :=
            (projE3 k).hasFDerivAt.comp x hu.hasFDerivAt
          simpa [pderiv, projE3] using (congrArg (fun L => L (e j)) hfd.fderiv).symm
        simp only [map_smul]
        change (∑ j : Fin 3, v j • fderiv ℝ u x (e j)) k = _
        simp [Fin.sum_univ_three, heq]
      have hcs (k : Fin 3) : ((fderiv ℝ u x v) k) ^ 2 ≤ gradSq (comp k u) x * ‖v‖ ^ 2 := by
        rw [hcomp k, gradSq, EuclideanSpace.norm_sq_eq]
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun j => pderiv j (comp k u) x) (fun j => v j)
        have h1' : (∑ j : Fin 3, v j * pderiv j (comp k u) x) ^ 2 ≤
            (∑ j : Fin 3, pderiv j (comp k u) x ^ 2) * ∑ j : Fin 3, v j ^ 2 := by
          have hc : (∑ j : Fin 3, v j * pderiv j (comp k u) x) =
              ∑ j : Fin 3, pderiv j (comp k u) x * v j :=
            Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hc]; exact h1
        simpa [Real.norm_eq_abs, sq_abs] using h1'
      simp only [Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_three, add_mul, add_mul]
      linarith [hcs 0, hcs 1, hcs 2]
    have hsq2 : ‖fderiv ℝ u x v‖ ^ 2 ≤ (Real.sqrt (∑ k : Fin 3, gradSq (comp k u) x) * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hnonneg]; exact hsq
    have hprod_nn : 0 ≤ Real.sqrt (∑ k : Fin 3, gradSq (comp k u) x) * ‖v‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
    nlinarith [norm_nonneg (fderiv ℝ u x v)]
  calc ‖fderiv ℝ u x‖ ^ 2 ≤ (Real.sqrt (∑ k : Fin 3, gradSq (comp k u) x)) ^ 2 := by
        nlinarith [norm_nonneg (fderiv ℝ u x), Real.sqrt_nonneg (∑ k : Fin 3, gradSq (comp k u) x)]
    _ = ∑ k : Fin 3, gradSq (comp k u) x := Real.sq_sqrt hnonneg

lemma pderiv_pderiv_comp_le_fderiv2 {u : E3 → E3} {x : E3} (hu : ContDiffAt ℝ 2 u x)
    (i j k : Fin 3) : |pderiv i (pderiv j (comp k u)) x| ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have hu1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : pderiv j (comp k u) =ᶠ[𝓝 x] fun y => (projE3 k) ((fderiv ℝ u y) (e j)) := by
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
      ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
        fun y hy => hy.differentiableAt (by simp)
    exact hd.mono fun y hy => by
      have hfd : HasFDerivAt (comp k u) ((projE3 k).comp (fderiv ℝ u y)) y :=
        (projE3 k).hasFDerivAt.comp y hy.hasFDerivAt
      simpa [pderiv, projE3] using congrArg (fun L => L (e j)) hfd.fderiv
  have hL : HasFDerivAt (fun y => projE3 k ((ContinuousLinearMap.apply ℝ E3 (e j)) (fderiv ℝ u y)))
      (((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    ((projE3 k).comp (ContinuousLinearMap.apply ℝ E3 (e j))).hasFDerivAt.comp x hu1.hasFDerivAt
  have hval : pderiv i (pderiv j (comp k u)) x = (fderiv ℝ (fderiv ℝ u) x (e i) (e j)) k := by
    simpa [pderiv, projE3] using congrArg (fun L => L (e i)) (hL.congr_of_eventuallyEq hev).fderiv
  rw [hval]
  calc |(fderiv ℝ (fderiv ℝ u) x (e i) (e j)) k|
      = ‖(fderiv ℝ (fderiv ℝ u) x (e i) (e j)) k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) x (e i) (e j)‖ := PiLp.norm_apply_le _ k
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) x (e i)‖ * ‖e j‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖e i‖) * ‖e j‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by simp [norm_e]

-- =========================================================================
-- MODULE 2: General smooth Carleman estimate and Weights 1 & 2
-- =========================================================================

/-
Exact pointwise divergence identity for the conjugate heat operator
when phi has spatially constant Laplacian (so dx i (lapX phi) = 0).
-/
lemma carleman_pointwise_identity
    {v phi : E3 × ℝ → ℝ} {mu : ℝ → ℝ} {p : E3 × ℝ}
    (hv : ContDiffAt ℝ 3 v p) (hphi : ContDiffAt ℝ 3 phi p) (hmu : ContDiffAt ℝ 2 mu p.2)
    (hlap_const : ∀ i : Fin 3, dx i (lapX phi) p = 0) :
    let F : E3 × ℝ → ℝ := fun q => gradXSq phi q - dt phi q
    let Sv : ℝ := lapX v p + F p * v p
    let Av : ℝ := dt v p - 2 * (∑ j : Fin 3, dx j phi p * dx j v p) - lapX phi p * v p
    let Tflux : E3 × ℝ → ℝ := fun q => -mu q.2 * gradXSq v q + mu q.2 * F q * (v q) ^ 2
    let Xflux : Fin 3 → E3 × ℝ → ℝ := fun i q =>
      2 * mu q.2 * dx i v q * dt v q
      - 4 * mu q.2 * dx i v q * (∑ j : Fin 3, dx j phi q * dx j v q)
      + 2 * mu q.2 * dx i phi q * gradXSq v q
      - 2 * mu q.2 * lapX phi q * v q * dx i v q
      - 2 * mu q.2 * F q * dx i phi q * (v q) ^ 2
    let gradTerm : ℝ :=
      deriv mu p.2 * gradXSq v p +
        4 * mu p.2 * ∑ i : Fin 3, ∑ j : Fin 3, dx j (dx i phi) p * dx i v p * dx j v p
    let Q : ℝ :=
      -deriv mu p.2 * F p - mu p.2 * dt F p +
        2 * mu p.2 * ∑ j : Fin 3, dx j F p * dx j phi p
    2 * mu p.2 * Sv * Av = dt Tflux p + (∑ i : Fin 3, dx i (Xflux i) p) + gradTerm + Q * (v p) ^ 2 := by
  intro F Sv Av Tflux Xflux gradTerm Q
  have hv2 : ContDiffAt ℝ 2 v p := hv.of_le (by norm_num)
  have hv1 : ContDiffAt ℝ 1 v p := hv.of_le (by norm_num)
  have hphi2 : ContDiffAt ℝ 2 phi p := hphi.of_le (by norm_num)
  have hphi1 : ContDiffAt ℝ 1 phi p := hphi.of_le (by norm_num)
  have hmu1 : ContDiffAt ℝ 1 mu p.2 := hmu.of_le (by norm_num)
  have hmu_p : ContDiffAt ℝ 2 (fun q : E3 × ℝ => mu q.2) p := hmu.comp p contDiffAt_snd
  have hmu_p1 : ContDiffAt ℝ 1 (fun q : E3 × ℝ => mu q.2) p := hmu_p.of_le (by norm_num)
  have hdxv2 (i : Fin 3) : ContDiffAt ℝ 2 (dx i v) p := contDiffAt_dx (n := 2) hv i
  have hdxv1 (i : Fin 3) : ContDiffAt ℝ 1 (dx i v) p := (hdxv2 i).of_le (by norm_num)
  have hdtv2 : ContDiffAt ℝ 2 (dt v) p := contDiffAt_dt (n := 2) hv
  have hdtv1 : ContDiffAt ℝ 1 (dt v) p := hdtv2.of_le (by norm_num)
  have hdxp2 (i : Fin 3) : ContDiffAt ℝ 2 (dx i phi) p := contDiffAt_dx (n := 2) hphi i
  have hdxp1 (i : Fin 3) : ContDiffAt ℝ 1 (dx i phi) p := (hdxp2 i).of_le (by norm_num)
  have hdtp2 : ContDiffAt ℝ 2 (dt phi) p := contDiffAt_dt (n := 2) hphi
  have hdtp1 : ContDiffAt ℝ 1 (dt phi) p := hdtp2.of_le (by norm_num)
  have hlapp1 : ContDiffAt ℝ 1 (lapX phi) p :=
    ContDiffAt.sum fun j _ => contDiffAt_dx (n := 1) (hdxp2 j) j
  have hF1 : ContDiffAt ℝ 1 F p :=
    (ContDiffAt.sum fun j _ => (hdxp1 j).pow 2).sub hdtp1
  have hgradv1 : ContDiffAt ℝ 1 (gradXSq v) p :=
    ContDiffAt.sum fun j _ => (hdxv1 j).pow 2
  have hdot1 : ContDiffAt ℝ 1 (fun q => ∑ j : Fin 3, dx j phi q * dx j v q) p :=
    ContDiffAt.sum fun j _ => (hdxp1 j).mul (hdxv1 j)
  -- Slice differentiability helper
  have dT {g : E3 × ℝ → ℝ} (hg : ContDiffAt ℝ 1 g p) : DifferentiableAt ℝ (fun t => g (p.1, t)) p.2 :=
    differentiableAt_sliceT (hg.differentiableAt (by simp))
  have dX {g : E3 × ℝ → ℝ} (hg : ContDiffAt ℝ 1 g p) : DifferentiableAt ℝ (fun x => g (x, p.2)) p.1 :=
    differentiableAt_sliceX (hg.differentiableAt (by simp))
  -- Compute dt Tflux
  have hdt_mu : dt (fun q : E3 × ℝ => mu q.2) p = deriv mu p.2 := rfl
  have hdt_gradv : dt (gradXSq v) p = ∑ j : Fin 3, 2 * dx j v p * dt (dx j v) p := by
    change dt (fun q => ∑ j : Fin 3, (dx j v q) ^ 2) p = _
    rw [dt_sum _ fun j _ => dT ((hdxv1 j).pow 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : (fun q => (dx j v q) ^ 2) = fun q => dx j v q * dx j v q := funext fun _ => sq _
    rw [hsq, dt_mul (dT (hdxv1 j)) (dT (hdxv1 j))]; ring
  have hdt_vsq : dt (fun q => (v q) ^ 2) p = 2 * v p * dt v p := by
    have hsq : (fun q => (v q) ^ 2) = fun q => v q * v q := funext fun _ => sq _
    rw [hsq, dt_mul (dT hv1) (dT hv1)]; ring
  have hdt_Tflux : dt Tflux p =
      -deriv mu p.2 * gradXSq v p - mu p.2 * (∑ j : Fin 3, 2 * dx j v p * dt (dx j v) p)
      + deriv mu p.2 * F p * (v p) ^ 2 + mu p.2 * dt F p * (v p) ^ 2
      + mu p.2 * F p * (2 * v p * dt v p) := by
    have h1 : ContDiffAt ℝ 1 (fun q => -mu q.2 * gradXSq v q) p := hmu_p1.neg.mul hgradv1
    have h2 : ContDiffAt ℝ 1 (fun q => mu q.2 * F q * (v q) ^ 2) p := (hmu_p1.mul hF1).mul (hv1.pow 2)
    change dt (fun q => (-mu q.2 * gradXSq v q) + (mu q.2 * F q * (v q) ^ 2)) p = _
    rw [dt_add (dT h1) (dT h2), dt_mul (dT hmu_p1.neg) (dT hgradv1),
      dt_mul (dT (hmu_p1.mul hF1)) (dT (hv1.pow 2)),
      dt_mul (dT hmu_p1) (dT hF1), dt_neg (dT hmu_p1), hdt_mu, hdt_gradv, hdt_vsq]
    ring
  -- Compute dx i (Xflux i)
  have hdx_mu (i : Fin 3) : dx i (fun q : E3 × ℝ => mu q.2) p = 0 := by
    simp [dx, pderiv]
  have hdx_vsq (i : Fin 3) : dx i (fun q => (v q) ^ 2) p = 2 * v p * dx i v p := by
    have hsq : (fun q => (v q) ^ 2) = fun q => v q * v q := funext fun _ => sq _
    rw [hsq, dx_mul (dX hv1) (dX hv1)]; ring
  have hdx_gradv (i : Fin 3) : dx i (gradXSq v) p = ∑ j : Fin 3, 2 * dx j v p * dx i (dx j v) p := by
    change dx i (fun q => ∑ j : Fin 3, (dx j v q) ^ 2) p = _
    rw [dx_sum _ fun j _ => dX ((hdxv1 j).pow 2)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : (fun q => (dx j v q) ^ 2) = fun q => dx j v q * dx j v q := funext fun _ => sq _
    rw [hsq, dx_mul (dX (hdxv1 j)) (dX (hdxv1 j))]; ring
  have hdx_dot (i : Fin 3) :
      dx i (fun q => ∑ j : Fin 3, dx j phi q * dx j v q) p =
        ∑ j : Fin 3, (dx i (dx j phi) p * dx j v p + dx j phi p * dx i (dx j v) p) := by
    rw [dx_sum _ fun j _ => dX ((hdxp1 j).mul (hdxv1 j))]
    refine Finset.sum_congr rfl fun j _ => dx_mul (dX (hdxp1 j)) (dX (hdxv1 j)) i
  have hdx_Xflux (i : Fin 3) :
      dx i (Xflux i) p =
        2 * mu p.2 * (dx i (dx i v) p * dt v p + dx i v p * dx i (dt v) p)
        - 4 * mu p.2 * (dx i (dx i v) p * (∑ j : Fin 3, dx j phi p * dx j v p) +
            dx i v p * (∑ j : Fin 3, (dx i (dx j phi) p * dx j v p + dx j phi p * dx i (dx j v) p)))
        + 2 * mu p.2 * (dx i (dx i phi) p * gradXSq v p +
            dx i phi p * (∑ j : Fin 3, 2 * dx j v p * dx i (dx j v) p))
        - 2 * mu p.2 * (lapX phi p * (dx i v p * dx i v p + v p * dx i (dx i v) p))
        - 2 * mu p.2 * ((dx i F p * dx i phi p + F p * dx i (dx i phi) p) * (v p) ^ 2 +
            F p * dx i phi p * (2 * v p * dx i v p)) := by
    have ht1 : ContDiffAt ℝ 1 (fun q => 2 * mu q.2 * dx i v q * dt v q) p :=
      ((contDiffAt_const.mul hmu_p1).mul (hdxv1 i)).mul hdtv1
    have ht2 : ContDiffAt ℝ 1 (fun q => 4 * mu q.2 * dx i v q * (∑ j : Fin 3, dx j phi q * dx j v q)) p :=
      ((contDiffAt_const.mul hmu_p1).mul (hdxv1 i)).mul hdot1
    have ht3 : ContDiffAt ℝ 1 (fun q => 2 * mu q.2 * dx i phi q * gradXSq v q) p :=
      ((contDiffAt_const.mul hmu_p1).mul (hdxp1 i)).mul hgradv1
    have ht4 : ContDiffAt ℝ 1 (fun q => 2 * mu q.2 * lapX phi q * v q * dx i v q) p :=
      (((contDiffAt_const.mul hmu_p1).mul hlapp1).mul hv1).mul (hdxv1 i)
    have ht5 : ContDiffAt ℝ 1 (fun q => 2 * mu q.2 * F q * dx i phi q * (v q) ^ 2) p :=
      (((contDiffAt_const.mul hmu_p1).mul hF1).mul (hdxp1 i)).mul (hv1.pow 2)
    have he1 : dx i (fun q => 2 * mu q.2 * dx i v q * dt v q) p =
        2 * mu p.2 * (dx i (dx i v) p * dt v p + dx i v p * dx i (dt v) p) := by
      have hfactor : (fun q => 2 * mu q.2 * dx i v q * dt v q) =
          fun q => (2 * mu q.2) * (dx i v q * dt v q) := funext fun _ => by ring
      rw [hfactor, dx_mul (dX (contDiffAt_const.mul hmu_p1)) (dX ((hdxv1 i).mul hdtv1)),
        dx_const_mul (dX hmu_p1), hdx_mu, dx_mul (dX (hdxv1 i)) (dX hdtv1)]
      ring
    have he2 : dx i (fun q => 4 * mu q.2 * dx i v q * (∑ j : Fin 3, dx j phi q * dx j v q)) p =
        4 * mu p.2 * (dx i (dx i v) p * (∑ j : Fin 3, dx j phi p * dx j v p) +
          dx i v p * (∑ j : Fin 3, (dx i (dx j phi) p * dx j v p + dx j phi p * dx i (dx j v) p))) := by
      have hfactor : (fun q => 4 * mu q.2 * dx i v q * (∑ j : Fin 3, dx j phi q * dx j v q)) =
          fun q => (4 * mu q.2) * (dx i v q * (∑ j : Fin 3, dx j phi q * dx j v q)) :=
        funext fun _ => by ring
      rw [hfactor, dx_mul (dX (contDiffAt_const.mul hmu_p1)) (dX ((hdxv1 i).mul hdot1)),
        dx_const_mul (dX hmu_p1), hdx_mu, dx_mul (dX (hdxv1 i)) (dX hdot1), hdx_dot]
      ring
    have he3 : dx i (fun q => 2 * mu q.2 * dx i phi q * gradXSq v q) p =
        2 * mu p.2 * (dx i (dx i phi) p * gradXSq v p +
          dx i phi p * (∑ j : Fin 3, 2 * dx j v p * dx i (dx j v) p)) := by
      have hfactor : (fun q => 2 * mu q.2 * dx i phi q * gradXSq v q) =
          fun q => (2 * mu q.2) * (dx i phi q * gradXSq v q) := funext fun _ => by ring
      rw [hfactor, dx_mul (dX (contDiffAt_const.mul hmu_p1)) (dX ((hdxp1 i).mul hgradv1)),
        dx_const_mul (dX hmu_p1), hdx_mu, dx_mul (dX (hdxp1 i)) (dX hgradv1), hdx_gradv]
      ring
    have he4 : dx i (fun q => 2 * mu q.2 * lapX phi q * v q * dx i v q) p =
        2 * mu p.2 * (lapX phi p * (dx i v p * dx i v p + v p * dx i (dx i v) p)) := by
      have hfactor : (fun q => 2 * mu q.2 * lapX phi q * v q * dx i v q) =
          fun q => (2 * mu q.2) * (lapX phi q * (v q * dx i v q)) := funext fun _ => by ring
      rw [hfactor, dx_mul (dX (contDiffAt_const.mul hmu_p1)) (dX (hlapp1.mul (hv1.mul (hdxv1 i)))),
        dx_const_mul (dX hmu_p1), hdx_mu, dx_mul (dX hlapp1) (dX (hv1.mul (hdxv1 i))),
        hlap_const i, dx_mul (dX hv1) (dX (hdxv1 i))]
      ring
    have he5 : dx i (fun q => 2 * mu q.2 * F q * dx i phi q * (v q) ^ 2) p =
        2 * mu p.2 * ((dx i F p * dx i phi p + F p * dx i (dx i phi) p) * (v p) ^ 2 +
          F p * dx i phi p * (2 * v p * dx i v p)) := by
      have hfactor : (fun q => 2 * mu q.2 * F q * dx i phi q * (v q) ^ 2) =
          fun q => (2 * mu q.2) * ((F q * dx i phi q) * (v q) ^ 2) := funext fun _ => by ring
      rw [hfactor, dx_mul (dX (contDiffAt_const.mul hmu_p1)) (dX ((hF1.mul (hdxp1 i)).mul (hv1.pow 2))),
        dx_const_mul (dX hmu_p1), hdx_mu, dx_mul (dX (hF1.mul (hdxp1 i))) (dX (hv1.pow 2)),
        dx_mul (dX hF1) (dX (hdxp1 i)), hdx_vsq]
      ring
    dsimp only [Xflux]
    rw [dx_sub (dX (((ht1.sub ht2).add ht3).sub ht4)) (dX ht5),
      dx_sub (dX ((ht1.sub ht2).add ht3)) (dX ht4),
      dx_add (dX (ht1.sub ht2)) (dX ht3),
      dx_sub (dX ht1) (dX ht2), he1, he2, he3, he4, he5]
  -- Now simplify sums using symmetry of second partials (Fin 3 expands completely cleanly!)
  have hcomm_vt (i : Fin 3) : dx i (dt v) p = dt (dx i v) p := dx_dt_comm hv2 i
  have hcomm_vv (i j : Fin 3) : dx i (dx j v) p = dx j (dx i v) p := dx_dx_comm hv2 i j
  have hcomm_pp (i j : Fin 3) : dx i (dx j phi) p = dx j (dx i phi) p := dx_dx_comm hphi2 i j
  rw [hdt_Tflux]
  simp_rw [hdx_Xflux]
  dsimp only [Sv, Av, gradTerm, Q, lapX, gradXSq]
  simp only [Fin.sum_univ_three]
  rw [hcomm_vt 0, hcomm_vt 1, hcomm_vt 2,
      hcomm_vv 1 0, hcomm_vv 2 0, hcomm_vv 2 1,
      hcomm_pp 1 0, hcomm_pp 2 0, hcomm_pp 2 1]
  ring

/-
Conjugate operator identity: exp(phi) * (dt u + lapX u) = Sv + Av for v = exp(phi) * u.
-/
lemma conjugate_heat_eq {u phi : E3 × ℝ → ℝ} {p : E3 × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hphi : ContDiffAt ℝ 2 phi p) :
    let v : E3 × ℝ → ℝ := fun q => Real.exp (phi q) * u q
    let F : E3 × ℝ → ℝ := fun q => gradXSq phi q - dt phi q
    Real.exp (phi p) * (dt u p + lapX u p) =
      (lapX v p + F p * v p) +
        (dt v p - 2 * (∑ j : Fin 3, dx j phi p * dx j v p) - lapX phi p * v p) := by
  intro v F
  have hu1 : ContDiffAt ℝ 1 u p := hu.of_le (by norm_num)
  have hphi1 : ContDiffAt ℝ 1 phi p := hphi.of_le (by norm_num)
  have dT {g : E3 × ℝ → ℝ} (hg : ContDiffAt ℝ 1 g p) : DifferentiableAt ℝ (fun t => g (p.1, t)) p.2 :=
    differentiableAt_sliceT (hg.differentiableAt (by simp))
  have dX {g : E3 × ℝ → ℝ} (hg : ContDiffAt ℝ 1 g p) : DifferentiableAt ℝ (fun x => g (x, p.2)) p.1 :=
    differentiableAt_sliceX (hg.differentiableAt (by simp))
  have hdtv : dt v p = Real.exp (phi p) * (dt phi p * u p + dt u p) := by
    change dt (fun q => Real.exp (phi q) * u q) p = _
    rw [dt_mul (dT hphi1.exp) (dT hu1), dt_exp (dT hphi1)]; ring
  have hdxv (i : Fin 3) : dx i v p = Real.exp (phi p) * (dx i phi p * u p + dx i u p) := by
    change dx i (fun q => Real.exp (phi q) * u q) p = _
    rw [dx_mul (dX hphi1.exp) (dX hu1), dx_exp (dX hphi1)]; ring
  have hdxv_ev (i : Fin 3) :
      dx i v =ᶠ[𝓝 p] fun q => Real.exp (phi q) * (dx i phi q * u q + dx i u q) := by
    have h1 := ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp))
    have h2 := ((hphi.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp))
    exact (h1.and h2).mono fun q ⟨hqu, hqp⟩ => by
      have du := differentiableAt_sliceX (hqu.differentiableAt (by simp))
      have dp := differentiableAt_sliceX (hqp.differentiableAt (by simp))
      change dx i (fun r => Real.exp (phi r) * u r) q = _
      rw [dx_mul (dp.exp) du, dx_exp dp]; ring
  have hdxxv (i : Fin 3) :
      dx i (dx i v) p = Real.exp (phi p) *
        ((dx i phi p) ^ 2 * u p + dx i (dx i phi) p * u p +
          2 * dx i phi p * dx i u p + dx i (dx i u) p) := by
    have hdxp1 : ContDiffAt ℝ 1 (dx i phi) p := contDiffAt_dx (n := 1) (by simpa using hphi) i
    have hdxu1 : ContDiffAt ℝ 1 (dx i u) p := contDiffAt_dx (n := 1) (by simpa using hu) i
    have hslice_ev : (fun x => dx i v (x, p.2)) =ᶠ[𝓝 p.1]
        fun x => Real.exp (phi (x, p.2)) * (dx i phi (x, p.2) * u (x, p.2) + dx i u (x, p.2)) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hdxv_ev i)
    have hcongr : dx i (dx i v) p =
        dx i (fun q => Real.exp (phi q) * (dx i phi q * u q + dx i u q)) p :=
      congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) hslice_ev.fderiv_eq
    rw [hcongr,
      dx_mul (dX hphi1.exp) (dX ((hdxp1.mul hu1).add hdxu1)),
      dx_exp (dX hphi1),
      dx_add (dX (hdxp1.mul hu1)) (dX hdxu1),
      dx_mul (dX hdxp1) (dX hu1)]
    ring
  dsimp only [F, lapX, gradXSq]
  simp only [Fin.sum_univ_three]
  rw [hdtv, hdxv 0, hdxv 1, hdxv 2, hdxxv 0, hdxxv 1, hdxxv 2]
  dsimp only [v]
  ring

lemma contDiff_of_open_and_tsupport {f : E3 × ℝ → ℝ} {U : Set (E3 × ℝ)}
    (hU : IsOpen U) (hsub : tsupport f ⊆ U) (hcd : ∀ p ∈ U, ContDiffAt ℝ ∞ f p) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ U
  · exact hcd p hp
  · have hnot : p ∉ tsupport f := fun h => hp (hsub h)
    have hz : f =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact contDiffAt_const.congr_of_eventuallyEq hz

/-
General smooth Carleman inequality for compactly supported smooth scalar functions
whose support lies in an open set U where phi, mu are smooth and lapX phi is constant in x.
-/
theorem carleman_smooth {u phi : E3 × ℝ → ℝ} {mu : ℝ → ℝ} {U : Set (E3 × ℝ)}
    (hU : IsOpen U) (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ U)
    (hphi : ∀ p ∈ U, ContDiffAt ℝ ∞ phi p)
    (hmu : ∀ p ∈ U, ContDiffAt ℝ ∞ mu p.2)
    (hmu_pos : ∀ p ∈ U, 0 ≤ mu p.2)
    (hlap_const : ∀ p ∈ U, ∀ i : Fin 3, dx i (lapX phi) p = 0) :
    let v : E3 × ℝ → ℝ := fun q => Real.exp (phi q) * u q
    let F : E3 × ℝ → ℝ := fun q => gradXSq phi q - dt phi q
    let gradTerm : E3 × ℝ → ℝ := fun p =>
      deriv mu p.2 * gradXSq v p +
        4 * mu p.2 * ∑ i : Fin 3, ∑ j : Fin 3, dx j (dx i phi) p * dx i v p * dx j v p
    let Q : E3 × ℝ → ℝ := fun p =>
      -deriv mu p.2 * F p - mu p.2 * dt F p +
        2 * mu p.2 * ∑ j : Fin 3, dx j F p * dx j phi p
    ∫ p : E3 × ℝ, (gradTerm p + Q p * (v p) ^ 2) ≤
      ∫ p : E3 × ℝ, mu p.2 * Real.exp (2 * phi p) * (dt u p + lapX u p) ^ 2 := by
  intro v F gradTerm Q
  have hv_sub : tsupport v ⊆ tsupport u := by
    refine closure_minimal (fun p hp => subset_tsupport u ?_) isClosed_closure
    intro hu0; exact hp (by simp [v, hu0])
  have hv_cs : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp => hv_sub (subset_tsupport v hp)
  have hv_cd : ContDiff ℝ ∞ v :=
    contDiff_of_open_and_tsupport hU (hv_sub.trans hsub) fun p hp =>
      (hphi p hp).exp.mul hu.contDiffAt
  have hdxv_cd (i : Fin 3) : ContDiff ℝ ∞ (dx i v) := contDiff_dx_infty hv_cd i
  have hdtv_cd : ContDiff ℝ ∞ (dt v) := contDiff_dt_infty hv_cd
  have hphi_dx_inf : ∀ p ∈ U, ∀ i : Fin 3, ContDiffAt ℝ ∞ (dx i phi) p := fun p hp i => by
    have hev : dx i phi =ᶠ[𝓝 p] fun q => fderiv ℝ phi q (e i, 0) :=
      (hU.eventually_mem hp).mono fun q hq => dx_eq_fderiv ((hphi q hq).differentiableAt (by simp)) i
    have hfd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ phi q (e i, 0)) p :=
      (ContinuousLinearMap.apply ℝ ℝ ((e i, (0 : ℝ)))).contDiff.contDiffAt.comp p
        ((hphi p hp).fderiv_right (m := ∞) (by simp))
    exact hfd.congr_of_eventuallyEq hev
  have hphi_dt_inf : ∀ p ∈ U, ContDiffAt ℝ ∞ (dt phi) p := fun p hp => by
    have hev : dt phi =ᶠ[𝓝 p] fun q => fderiv ℝ phi q (0, 1) :=
      (hU.eventually_mem hp).mono fun q hq => dt_eq_fderiv ((hphi q hq).differentiableAt (by simp))
    have hfd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ phi q (0, 1)) p :=
      (ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).contDiff.contDiffAt.comp p
        ((hphi p hp).fderiv_right (m := ∞) (by simp))
    exact hfd.congr_of_eventuallyEq hev
  have hF_inf : ∀ p ∈ U, ContDiffAt ℝ ∞ F p := fun p hp =>
    (ContDiffAt.sum fun j _ => (hphi_dx_inf p hp j).pow 2).sub (hphi_dt_inf p hp)
  have hlapp_inf : ∀ p ∈ U, ContDiffAt ℝ ∞ (lapX phi) p := fun p hp =>
    ContDiffAt.sum fun j _ => by
      have hev : dx j (dx j phi) =ᶠ[𝓝 p] fun q => fderiv ℝ (dx j phi) q (e j, 0) :=
        (hU.eventually_mem hp).mono fun q hq =>
          dx_eq_fderiv ((hphi_dx_inf q hq j).differentiableAt (by simp)) j
      exact ((ContinuousLinearMap.apply ℝ ℝ ((e j, (0 : ℝ)))).contDiff.contDiffAt.comp p
        ((hphi_dx_inf p hp j).fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq hev
  have hmu_p_inf : ∀ p ∈ U, ContDiffAt ℝ ∞ (fun q : E3 × ℝ => mu q.2) p := fun p hp =>
    (hmu p hp).comp p contDiffAt_snd
  -- Define Tflux and Xflux
  let Tflux : E3 × ℝ → ℝ := fun q => -mu q.2 * gradXSq v q + mu q.2 * F q * (v q) ^ 2
  let Xflux : Fin 3 → E3 × ℝ → ℝ := fun i q =>
    2 * mu q.2 * dx i v q * dt v q
    - 4 * mu q.2 * dx i v q * (∑ j : Fin 3, dx j phi q * dx j v q)
    + 2 * mu q.2 * dx i phi q * gradXSq v q
    - 2 * mu q.2 * lapX phi q * v q * dx i v q
    - 2 * mu q.2 * F q * dx i phi q * (v q) ^ 2
  have hT_sub : tsupport Tflux ⊆ tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hz : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hnot (hv_sub h))
    have hv0 : v p = 0 := hz.self_of_nhds
    have hdx0 (j : Fin 3) : dx j v p = 0 := by
      have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hz
      simp [dx, pderiv, hzx.fderiv_eq]
    exact hp (by simp [Tflux, gradXSq, Fin.sum_univ_three, hv0, hdx0])
  have hX_sub (i : Fin 3) : tsupport (Xflux i) ⊆ tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hz : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hnot (hv_sub h))
    have hv0 : v p = 0 := hz.self_of_nhds
    have hdx0 (j : Fin 3) : dx j v p = 0 := by
      have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hz
      simp [dx, pderiv, hzx.fderiv_eq]
    exact hp (by simp [Xflux, gradXSq, Fin.sum_univ_three, hv0, hdx0])
  have hT_cd : ContDiff ℝ ∞ Tflux :=
    contDiff_of_open_and_tsupport hU (hT_sub.trans hsub) fun p hp =>
      ((hmu_p_inf p hp).neg.mul (ContDiffAt.sum fun j _ => (hdxv_cd j).contDiffAt.pow 2)).add
        (((hmu_p_inf p hp).mul (hF_inf p hp)).mul (hv_cd.contDiffAt.pow 2))
  have hX_cd (i : Fin 3) : ContDiff ℝ ∞ (Xflux i) :=
    contDiff_of_open_and_tsupport hU ((hX_sub i).trans hsub) fun p hp =>
      ((((((contDiffAt_const.mul (hmu_p_inf p hp)).mul (hdxv_cd i).contDiffAt).mul hdtv_cd.contDiffAt).sub
        (((contDiffAt_const.mul (hmu_p_inf p hp)).mul (hdxv_cd i).contDiffAt).mul
          (ContDiffAt.sum fun j _ => (hphi_dx_inf p hp j).mul (hdxv_cd j).contDiffAt))).add
        (((contDiffAt_const.mul (hmu_p_inf p hp)).mul (hphi_dx_inf p hp i)).mul
          (ContDiffAt.sum fun j _ => (hdxv_cd j).contDiffAt.pow 2))).sub
        ((((contDiffAt_const.mul (hmu_p_inf p hp)).mul (hlapp_inf p hp)).mul hv_cd.contDiffAt).mul
          (hdxv_cd i).contDiffAt)).sub
        ((((contDiffAt_const.mul (hmu_p_inf p hp)).mul (hF_inf p hp)).mul (hphi_dx_inf p hp i)).mul
          (hv_cd.contDiffAt.pow 2))
  have hT_cs : HasCompactSupport Tflux :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp => hT_sub (subset_tsupport _ hp)
  have hX_cs (i : Fin 3) : HasCompactSupport (Xflux i) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp => hX_sub i (subset_tsupport _ hp)
  -- Pointwise inequality everywhere on E3 × ℝ
  have hpt : ∀ p : E3 × ℝ,
      dt Tflux p + (∑ i : Fin 3, dx i (Xflux i) p) + (gradTerm p + Q p * (v p) ^ 2) ≤
        mu p.2 * Real.exp (2 * phi p) * (dt u p + lapX u p) ^ 2 := by
    intro p
    by_cases hp : p ∈ U
    · have h2le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
      have h3le : (3 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)
      have hconj := conjugate_heat_eq (hu.contDiffAt.of_le h2le) ((hphi p hp).of_le h2le)
      have hdiv := carleman_pointwise_identity (hv_cd.contDiffAt.of_le h3le)
        ((hphi p hp).of_le h3le) ((hmu p hp).of_le h2le) (hlap_const p hp)
      set Sv := lapX v p + F p * v p
      set Av := dt v p - 2 * (∑ j : Fin 3, dx j phi p * dx j v p) - lapX phi p * v p
      have h2exp : Real.exp (2 * phi p) = (Real.exp (phi p)) ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
      have hsq : mu p.2 * Real.exp (2 * phi p) * (dt u p + lapX u p) ^ 2 =
          mu p.2 * (Sv + Av) ^ 2 := by
        rw [h2exp, mul_assoc, ← mul_pow, hconj]
      rw [hsq]
      have hle : 2 * mu p.2 * Sv * Av ≤ mu p.2 * (Sv + Av) ^ 2 := by
        have hnn : 0 ≤ mu p.2 * (Sv ^ 2 + Av ^ 2) :=
          mul_nonneg (hmu_pos p hp) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
      linarith [hdiv]
    · have hnot : p ∉ tsupport u := fun h => hp (hsub h)
      have hzu : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hzv : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hv_sub h)
      have hzT : Tflux =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hT_sub h)
      have hzX (i : Fin 3) : Xflux i =ᶠ[𝓝 p] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hX_sub i h)
      have hdtT0 : dt Tflux p = 0 := by
        have hzt : (fun t => Tflux (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually hzT
        simp [dt, hzt.deriv_eq]
      have hdxX0 (i : Fin 3) : dx i (Xflux i) p = 0 := by
        have hzx : (fun x => Xflux i (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually (hzX i)
        simp [dx, pderiv, hzx.fderiv_eq]
      have hv0 : v p = 0 := hzv.self_of_nhds
      have hdxv0 (i : Fin 3) : dx i v p = 0 := by
        have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hzv
        simp [dx, pderiv, hzx.fderiv_eq]
      have hdtu0 : dt u p = 0 := by
        have hzt : (fun t => u (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually hzu
        simp [dt, hzt.deriv_eq]
      have hlapu0 : lapX u p = 0 := by
        have hdxu_ev (i : Fin 3) : dx i u =ᶠ[𝓝 p] 0 := by
          have : p ∉ tsupport (dx i u) := fun h => hnot (by
            have hsub' : tsupport (dx i u) ⊆ tsupport u :=
              closure_minimal (fun q hq => by
                by_contra hq'
                have hzq : u =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq'
                have hzx : (fun x => u (x, q.2)) =ᶠ[𝓝 q.1] 0 :=
                  (continuous_id.prodMk continuous_const).continuousAt.eventually hzq
                exact hq (by simp [dx, pderiv, hzx.fderiv_eq])) isClosed_closure
            exact hsub' h)
          exact notMem_tsupport_iff_eventuallyEq.mp this
        dsimp only [lapX]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hzx : (fun x => dx i u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually (hdxu_ev i)
        change fderiv ℝ (fun x => dx i u (x, p.2)) p.1 (e i) = 0
        rw [hzx.fderiv_eq]; simp
      simp only [hdtT0, hdxX0, gradTerm, gradXSq, Fin.sum_univ_three, hv0, hdxv0, hdtu0, hlapu0]
      norm_num
  -- Integrability of each piece (all continuous with compact support in tsupport u!)
  have hint_dtT : Integrable (dt Tflux) :=
    ((contDiff_dt_infty hT_cd).continuous).integrable_of_hasCompactSupport (hasCompactSupport_dt hT_cs)
  have hint_dxX (i : Fin 3) : Integrable (dx i (Xflux i)) :=
    ((contDiff_dx_infty (hX_cd i) i).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_dx (hX_cs i) i)
  have hGQ_sub : tsupport (fun p => gradTerm p + Q p * (v p) ^ 2) ⊆ tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hz : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hv_sub h)
    have hv0 : v p = 0 := hz.self_of_nhds
    have hdx0 (j : Fin 3) : dx j v p = 0 := by
      have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hz
      simp [dx, pderiv, hzx.fderiv_eq]
    exact hp (by simp [gradTerm, gradXSq, Fin.sum_univ_three, hv0, hdx0])
  have hGQ_cd : ContDiff ℝ 0 (fun p => gradTerm p + Q p * (v p) ^ 2) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · have hdmu : ContDiffAt ℝ ∞ (fun q : E3 × ℝ => deriv mu q.2) p := by
        have hev : (fun q : E3 × ℝ => deriv mu q.2) =ᶠ[𝓝 p]
            fun q => fderiv ℝ (fun r : E3 × ℝ => mu r.2) q (0, 1) :=
          (hU.eventually_mem hp).mono fun q hq =>
            dt_eq_fderiv ((hmu_p_inf q hq).differentiableAt (by simp))
        exact ((ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).contDiff.contDiffAt.comp p
          ((hmu_p_inf p hp).fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq hev
      have hdxxp (i j : Fin 3) : ContDiffAt ℝ ∞ (dx j (dx i phi)) p := by
        have hev : dx j (dx i phi) =ᶠ[𝓝 p] fun q => fderiv ℝ (dx i phi) q (e j, 0) :=
          (hU.eventually_mem hp).mono fun q hq =>
            dx_eq_fderiv ((hphi_dx_inf q hq i).differentiableAt (by simp)) j
        exact ((ContinuousLinearMap.apply ℝ ℝ ((e j, (0 : ℝ)))).contDiff.contDiffAt.comp p
          ((hphi_dx_inf p hp i).fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq hev
      have hdtF : ContDiffAt ℝ ∞ (dt F) p := by
        have hev : dt F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (0, 1) :=
          (hU.eventually_mem hp).mono fun q hq => dt_eq_fderiv ((hF_inf q hq).differentiableAt (by simp))
        exact ((ContinuousLinearMap.apply ℝ ℝ (((0 : E3), (1 : ℝ)))).contDiff.contDiffAt.comp p
          ((hF_inf p hp).fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq hev
      have hdxF (j : Fin 3) : ContDiffAt ℝ ∞ (dx j F) p := by
        have hev : dx j F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (e j, 0) :=
          (hU.eventually_mem hp).mono fun q hq => dx_eq_fderiv ((hF_inf q hq).differentiableAt (by simp)) j
        exact ((ContinuousLinearMap.apply ℝ ℝ ((e j, (0 : ℝ)))).contDiff.contDiffAt.comp p
          ((hF_inf p hp).fderiv_right (m := ∞) (by simp))).congr_of_eventuallyEq hev
      have hGT : ContDiffAt ℝ ∞ gradTerm p :=
        (hdmu.mul (ContDiffAt.sum fun j _ => (hdxv_cd j).contDiffAt.pow 2)).add
          ((contDiffAt_const.mul (hmu_p_inf p hp)).mul
            (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
              ((hdxxp i j).mul (hdxv_cd i).contDiffAt).mul (hdxv_cd j).contDiffAt))
      have hQc : ContDiffAt ℝ ∞ Q p :=
        ((hdmu.neg.mul (hF_inf p hp)).sub ((hmu_p_inf p hp).mul hdtF)).add
          ((contDiffAt_const.mul (hmu_p_inf p hp)).mul
            (ContDiffAt.sum fun j _ => (hdxF j).mul (hphi_dx_inf p hp j)))
      exact (hGT.add (hQc.mul (hv_cd.contDiffAt.pow 2))).of_le (by simp)
    · have hz : (fun p => gradTerm p + Q p * (v p) ^ 2) =ᶠ[𝓝 p] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub (hGQ_sub h))
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hint_GQ : Integrable (fun p => gradTerm p + Q p * (v p) ^ 2) :=
    hGQ_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp =>
        hGQ_sub (subset_tsupport _ hp))
  have hRHS_sub : tsupport (fun p => mu p.2 * Real.exp (2 * phi p) * (dt u p + lapX u p) ^ 2) ⊆ tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hzu : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hdtu0 : dt u p = 0 := by
      have hzt : (fun t => u (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hzu
      simp [dt, hzt.deriv_eq]
    have hlapu0 : lapX u p = 0 := by
      dsimp only [lapX]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdx_sub : tsupport (dx i u) ⊆ tsupport u :=
        closure_minimal (fun q hq => by
          by_contra hq'
          have hzq : u =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq'
          have hzx : (fun x => u (x, q.2)) =ᶠ[𝓝 q.1] 0 :=
            (continuous_id.prodMk continuous_const).continuousAt.eventually hzq
          exact hq (by simp [dx, pderiv, hzx.fderiv_eq])) isClosed_closure
      have hzdx : dx i u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hdx_sub h)
      have hzx : (fun x => dx i u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hzdx
      change fderiv ℝ (fun x => dx i u (x, p.2)) p.1 (e i) = 0
      rw [hzx.fderiv_eq]; simp
    exact hp (by simp [hdtu0, hlapu0])
  have hRHS_cd : ContDiff ℝ 0 (fun p => mu p.2 * Real.exp (2 * phi p) * (dt u p + lapX u p) ^ 2) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · have hlapu : ContDiff ℝ ∞ (lapX u) :=
        ContDiff.sum fun j _ => contDiff_dx_infty (contDiff_dx_infty hu j) j
      exact (((hmu_p_inf p hp).mul ((contDiffAt_const.mul (hphi p hp)).exp)).mul
        (((contDiff_dt_infty hu).contDiffAt.add hlapu.contDiffAt).pow 2)).of_le (by simp)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub (hRHS_sub h)))
  have hint_RHS : Integrable (fun p => mu p.2 * Real.exp (2 * phi p) * (dt u p + lapX u p) ^ 2) :=
    hRHS_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp =>
        hRHS_sub (subset_tsupport _ hp))
  have hint_sumX : Integrable (fun p => ∑ i : Fin 3, dx i (Xflux i) p) :=
    integrable_finset_sum _ fun i _ => hint_dxX i
  have hint_div : Integrable (fun p => dt Tflux p + ∑ i : Fin 3, dx i (Xflux i) p) :=
    hint_dtT.add hint_sumX
  have hmono : ∫ p : E3 × ℝ, ((dt Tflux p + ∑ i : Fin 3, dx i (Xflux i) p) +
        (gradTerm p + Q p * (v p) ^ 2)) ≤
      ∫ p : E3 × ℝ, mu p.2 * Real.exp (2 * phi p) * (dt u p + lapX u p) ^ 2 :=
    integral_mono (hint_div.add hint_GQ) hint_RHS hpt
  rw [integral_add hint_div hint_GQ, integral_add hint_dtT hint_sumX,
    integral_finset_sum _ fun i _ => hint_dxX i,
    integral_dt_eq_zero (hT_cd.of_le (by simp)) hT_cs] at hmono
  have hzeroX : (∑ i : Fin 3, ∫ p, dx i (Xflux i) p) = 0 :=
    Finset.sum_eq_zero fun i _ =>
      integral_dx_eq_zero ((hX_cd i).of_le (by simp)) (hX_cs i) i
  rw [hzeroX, add_zero, zero_add] at hmono
  exact hmono

-- Weight 1: phi1(x,t) = beta / (t + delta)^3 - ‖x - y‖^2 / (8*(t + delta)), mu1(t) = (t + delta)^3

def phi1 (y : E3) (delta beta : ℝ) (p : E3 × ℝ) : ℝ :=
  beta / (p.2 + delta) ^ 3 - (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (8 * (p.2 + delta))

def mu1 (delta : ℝ) (t : ℝ) : ℝ := (t + delta) ^ 3

lemma carleman_weight1_smooth {u : E3 × ℝ → ℝ} {y : E3} {delta beta : ℝ}
    (hdelta : 0 < delta) (hbeta : 0 ≤ beta)
    (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ (univ : Set E3) ×ˢ Ioi 0) :
    ∫ p : E3 × ℝ,
      ((mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p) * gradXSq u p +
        (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p) * (u p) ^ 2) ≤
      ∫ p : E3 × ℝ, mu1 delta p.2 * Real.exp (2 * phi1 y delta beta p) * (dt u p + lapX u p) ^ 2 := by
  let U : Set (E3 × ℝ) := (univ : Set E3) ×ˢ Ioi 0
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
  have htau_pos (p : E3 × ℝ) (hp : p ∈ U) : 0 < p.2 + delta := by
    have : 0 < p.2 := hp.2; linarith
  have htau_ne (p : E3 × ℝ) (hp : p ∈ U) : p.2 + delta ≠ 0 := (htau_pos p hp).ne'
  have hphi_cd : ∀ p ∈ U, ContDiffAt ℝ ∞ (phi1 y delta beta) p := fun p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun q : E3 × ℝ => q.2 + delta) p := contDiffAt_snd.add contDiffAt_const
    have h2 : ContDiffAt ℝ ∞ (fun q : E3 × ℝ => ∑ i : Fin 3, (q.1 i - y i) ^ 2) p :=
      ContDiffAt.sum fun i _ =>
        (((projE3 i).contDiff.contDiffAt.comp p contDiffAt_fst).sub contDiffAt_const).pow 2
    exact (contDiffAt_const.div (h1.pow 3) (pow_ne_zero 3 (htau_ne p hp))).sub
      (h2.div (contDiffAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))
  have hmu_cd : ∀ p ∈ U, ContDiffAt ℝ ∞ (mu1 delta) p.2 := fun p _ =>
    (contDiffAt_id.add contDiffAt_const).pow 3
  have hmu_nn : ∀ p ∈ U, 0 ≤ mu1 delta p.2 := fun p hp => pow_nonneg (htau_pos p hp).le 3
  -- Explicit derivatives of phi1 on U
  have hdx_phi (p : E3 × ℝ) (hp : p ∈ U) (i : Fin 3) :
      dx i (phi1 y delta beta) p = -(p.1 i - y i) / (4 * (p.2 + delta)) := by
    have hcoord (j : Fin 3) :
        dx i (fun q : E3 × ℝ => (q.1 j - y j) ^ 2) p = if j = i then 2 * (p.1 i - y i) else 0 := by
      have hlin : HasFDerivAt (fun x : E3 => x j - y j) (projE3 j) p.1 :=
        (projE3 j).hasFDerivAt.sub_const (y j)
      have hsq : HasFDerivAt (fun x : E3 => (x j - y j) ^ 2)
          ((2 * (p.1 j - y j)) • projE3 j) p.1 := by
        have h := hlin.fun_mul hlin
        have heq : (fun x : E3 => (x j - y j) ^ 2) = fun x => (x j - y j) * (x j - y j) := by
          ext x; ring
        rw [heq]
        refine h.congr_fderiv ?_
        ext x; simp [two_mul]; ring
      have hval : fderiv ℝ (fun x : E3 => (x j - y j) ^ 2) p.1 (e i) =
          ((2 * (p.1 j - y j)) • projE3 j) (e i) := congrArg (fun L => L (e i)) hsq.fderiv
      simp only [ContinuousLinearMap.smul_apply, projE3_apply, e_apply, smul_eq_mul] at hval
      change dx i (fun q : E3 × ℝ => (q.1 j - y j) ^ 2) p = _ at hval
      rw [hval]; split_ifs with hji
      · subst hji; ring
      · ring
    have hsum_d : dx i (fun q : E3 × ℝ => ∑ j : Fin 3, (q.1 j - y j) ^ 2) p = 2 * (p.1 i - y i) := by
      rw [dx_sum _ fun j _ =>
        (((projE3 j).differentiableAt.sub (differentiableAt_const (y j))).pow 2)]
      simp_rw [hcoord]
      simp
    have h1 : DifferentiableAt ℝ (fun x : E3 => ∑ j : Fin 3, (x j - y j) ^ 2) p.1 :=
      DifferentiableAt.fun_sum fun j _ =>
        (((projE3 j).differentiableAt.sub (differentiableAt_const (y j))).pow 2)
    have hslice : dx i (phi1 y delta beta) p =
        dx i (fun q => beta / (p.2 + delta) ^ 3 - (1 / (8 * (p.2 + delta))) * (∑ j : Fin 3, (q.1 j - y j) ^ 2)) p := by
      simp only [dx, pderiv, phi1]
      congr 2; ext x; ring
    rw [hslice, dx_sub (differentiableAt_const _) ((differentiableAt_const _).mul h1),
      dx_const_mul h1, hsum_d]
    have h0 : dx i (fun _ : E3 × ℝ => beta / (p.2 + delta) ^ 3) p = 0 := by simp [dx, pderiv]
    rw [h0]; field_simp [htau_ne p hp]; ring
  have hdxx_phi (p : E3 × ℝ) (hp : p ∈ U) (i j : Fin 3) :
      dx j (dx i (phi1 y delta beta)) p = if i = j then -1 / (4 * (p.2 + delta)) else 0 := by
    have hev : (fun x : E3 => dx i (phi1 y delta beta) (x, p.2)) =ᶠ[𝓝 p.1]
        fun x : E3 => -(x i - y i) / (4 * (p.2 + delta)) :=
      Eventually.of_forall fun x => hdx_phi (x, p.2) ⟨trivial, hp.2⟩ i
    have hcongr : dx j (dx i (phi1 y delta beta)) p =
        pderiv j (fun x : E3 => (-1 / (4 * (p.2 + delta))) * (x i - y i)) p.1 := by
      have hev' : (fun x : E3 => dx i (phi1 y delta beta) (x, p.2)) =ᶠ[𝓝 p.1]
          fun x : E3 => (-1 / (4 * (p.2 + delta))) * (x i - y i) :=
        hev.mono fun x hx => by dsimp only at hx ⊢; rw [hx]; ring
      exact congrArg (fun L : E3 →L[ℝ] ℝ => L (e j)) hev'.fderiv_eq
    rw [hcongr]
    have hfd : HasFDerivAt (fun x : E3 => (-1 / (4 * (p.2 + delta))) * (x i - y i))
        ((-1 / (4 * (p.2 + delta))) • projE3 i) p.1 := by
      simpa using ((projE3 i).hasFDerivAt.sub_const (y i)).const_mul (-1 / (4 * (p.2 + delta)))
    have hval := congrArg (fun L => L (e j)) hfd.fderiv
    simp only [ContinuousLinearMap.smul_apply, projE3_apply, e_apply, smul_eq_mul] at hval
    change pderiv j (fun x : E3 => (-1 / (4 * (p.2 + delta))) * (x i - y i)) p.1 = _ at hval
    rw [hval]; split_ifs with hij
    · ring
    · ring
  have hlap_const : ∀ p ∈ U, ∀ k : Fin 3, dx k (lapX (phi1 y delta beta)) p = 0 := fun p hp k => by
    have hev : (fun x : E3 => lapX (phi1 y delta beta) (x, p.2)) =ᶠ[𝓝 p.1]
        fun _ : E3 => -3 / (4 * (p.2 + delta)) :=
      Eventually.of_forall fun x => by
        dsimp only [lapX]
        simp only [Fin.sum_univ_three, hdxx_phi (x, p.2) ⟨trivial, hp.2⟩, ↓reduceIte]
        ring
    simp [dx, pderiv, hev.fderiv_eq]
  have hdt_phi (p : E3 × ℝ) (hp : p ∈ U) :
      dt (phi1 y delta beta) p =
        -3 * beta / (p.2 + delta) ^ 4 + (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (8 * (p.2 + delta) ^ 2) := by
    have hne := htau_ne p hp
    have hlin : HasDerivAt (fun t : ℝ => t + delta) 1 p.2 := (hasDerivAt_id p.2).add_const delta
    have h1 : HasDerivAt (fun t : ℝ => beta / (t + delta) ^ 3) (-3 * beta / (p.2 + delta) ^ 4) p.2 := by
      have hp3 : HasDerivAt (fun t : ℝ => (t + delta) ^ 3) (3 * (p.2 + delta) ^ 2) p.2 := by
        simpa using hlin.fun_pow 3
      exact ((hasDerivAt_const p.2 beta).fun_div hp3 (pow_ne_zero 3 hne)).congr_deriv
        (by field_simp [hne]; ring)
    have h2 : HasDerivAt (fun t : ℝ => (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (8 * (t + delta)))
        (-(∑ i : Fin 3, (p.1 i - y i) ^ 2) / (8 * (p.2 + delta) ^ 2)) p.2 := by
      have hm : HasDerivAt (fun t : ℝ => 8 * (t + delta)) 8 p.2 := by
        simpa using hlin.const_mul 8
      exact ((hasDerivAt_const p.2 (∑ i : Fin 3, (p.1 i - y i) ^ 2)).fun_div hm
        (mul_ne_zero (by norm_num) hne)).congr_deriv (by field_simp [hne]; ring)
    have hsub' := h1.fun_sub h2
    have hval := hsub'.deriv
    change dt (phi1 y delta beta) p = _ at hval
    rw [hval]; ring
  -- Apply carleman_smooth
  have hcarl := carleman_smooth hU hu hsupp hsub hphi_cd hmu_cd hmu_nn hlap_const
  set v : E3 × ℝ → ℝ := fun q => Real.exp (phi1 y delta beta q) * u q
  set F : E3 × ℝ → ℝ := fun q => gradXSq (phi1 y delta beta) q - dt (phi1 y delta beta) q
  set gradTerm : E3 × ℝ → ℝ := fun p =>
    deriv (mu1 delta) p.2 * gradXSq v p +
      4 * mu1 delta p.2 * ∑ i : Fin 3, ∑ j : Fin 3, dx j (dx i (phi1 y delta beta)) p * dx i v p * dx j v p
  set Q : E3 × ℝ → ℝ := fun p =>
    -deriv (mu1 delta) p.2 * F p - mu1 delta p.2 * dt F p +
      2 * mu1 delta p.2 * ∑ j : Fin 3, dx j F p * dx j (phi1 y delta beta) p
  -- Pointwise lower bound on gradTerm + Q * v^2
  have hF_eq (p : E3 × ℝ) (hp : p ∈ U) :
      F p = 3 * beta / (p.2 + delta) ^ 4 - (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (16 * (p.2 + delta) ^ 2) := by
    have hne := htau_ne p hp
    dsimp only [F, gradXSq]
    rw [hdt_phi p hp]
    simp only [Fin.sum_univ_three, hdx_phi p hp]
    field_simp [hne]; ring
  have hdtF (p : E3 × ℝ) (hp : p ∈ U) :
      dt F p = -12 * beta / (p.2 + delta) ^ 5 + (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (8 * (p.2 + delta) ^ 3) := by
    have hne := htau_ne p hp
    have hev : (fun t : ℝ => F (p.1, t)) =ᶠ[𝓝 p.2]
        fun t : ℝ => 3 * beta / (t + delta) ^ 4 - (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (16 * (t + delta) ^ 2) :=
      (isOpen_Ioi.eventually_mem hp.2).mono fun t ht => hF_eq (p.1, t) ⟨trivial, ht⟩
    have hlin : HasDerivAt (fun t : ℝ => t + delta) 1 p.2 := (hasDerivAt_id p.2).add_const delta
    have h1 : HasDerivAt (fun t : ℝ => 3 * beta / (t + delta) ^ 4) (-12 * beta / (p.2 + delta) ^ 5) p.2 := by
      have hp4 : HasDerivAt (fun t : ℝ => (t + delta) ^ 4) (4 * (p.2 + delta) ^ 3) p.2 := by
        simpa using hlin.fun_pow 4
      exact ((hasDerivAt_const p.2 (3 * beta)).fun_div hp4 (pow_ne_zero 4 hne)).congr_deriv
        (by field_simp [hne]; ring)
    have h2 : HasDerivAt (fun t : ℝ => (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (16 * (t + delta) ^ 2))
        (-(∑ i : Fin 3, (p.1 i - y i) ^ 2) / (8 * (p.2 + delta) ^ 3)) p.2 := by
      have hp2 : HasDerivAt (fun t : ℝ => 16 * (t + delta) ^ 2) (32 * (p.2 + delta)) p.2 :=
        ((hlin.fun_pow 2).const_mul 16).congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_const p.2 (∑ i : Fin 3, (p.1 i - y i) ^ 2)).fun_div hp2
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne))).congr_deriv (by field_simp [hne]; ring)
    have hder := (h1.fun_sub h2).congr_of_eventuallyEq hev
    have hval := hder.deriv
    change dt F p = _ at hval
    rw [hval]; ring
  have hdxF (p : E3 × ℝ) (hp : p ∈ U) (j : Fin 3) :
      dx j F p = -(p.1 j - y j) / (8 * (p.2 + delta) ^ 2) := by
    have hne := htau_ne p hp
    have hev : (fun x : E3 => F (x, p.2)) =ᶠ[𝓝 p.1]
        fun x : E3 => 3 * beta / (p.2 + delta) ^ 4 -
          (1 / (16 * (p.2 + delta) ^ 2)) * (∑ i : Fin 3, (x i - y i) ^ 2) :=
      Eventually.of_forall fun x => by
        dsimp only; rw [hF_eq (x, p.2) ⟨trivial, hp.2⟩]; ring
    have hcongr : dx j F p =
        dx j (fun q : E3 × ℝ => 3 * beta / (p.2 + delta) ^ 4 -
          (1 / (16 * (p.2 + delta) ^ 2)) * (∑ i : Fin 3, (q.1 i - y i) ^ 2)) p :=
      congrArg (fun L : E3 →L[ℝ] ℝ => L (e j)) hev.fderiv_eq
    have hcoord (i : Fin 3) :
        dx j (fun q : E3 × ℝ => (q.1 i - y i) ^ 2) p = if i = j then 2 * (p.1 j - y j) else 0 := by
      have hlin : HasFDerivAt (fun x : E3 => x i - y i) (projE3 i) p.1 :=
        (projE3 i).hasFDerivAt.sub_const (y i)
      have hsq : HasFDerivAt (fun x : E3 => (x i - y i) ^ 2) ((2 * (p.1 i - y i)) • projE3 i) p.1 := by
        have h := hlin.fun_mul hlin
        have heq : (fun x : E3 => (x i - y i) ^ 2) = fun x => (x i - y i) * (x i - y i) := by
          ext x; ring
        rw [heq]
        refine h.congr_fderiv ?_
        ext x; simp [two_mul]; ring
      have hval : fderiv ℝ (fun x : E3 => (x i - y i) ^ 2) p.1 (e j) =
          ((2 * (p.1 i - y i)) • projE3 i) (e j) := congrArg (fun L => L (e j)) hsq.fderiv
      simp only [ContinuousLinearMap.smul_apply, projE3_apply, e_apply, smul_eq_mul] at hval
      change dx j (fun q : E3 × ℝ => (q.1 i - y i) ^ 2) p = _ at hval
      rw [hval]; split_ifs with hij
      · subst hij; ring
      · ring
    have h1 : DifferentiableAt ℝ (fun x : E3 => ∑ i : Fin 3, (x i - y i) ^ 2) p.1 :=
      DifferentiableAt.fun_sum fun i _ =>
        (((projE3 i).differentiableAt.sub (differentiableAt_const (y i))).pow 2)
    rw [hcongr, dx_sub (differentiableAt_const _) ((differentiableAt_const _).mul h1),
      dx_const_mul h1, dx_sum _ fun i _ =>
        (((projE3 i).differentiableAt.sub (differentiableAt_const (y i))).pow 2)]
    simp_rw [hcoord]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h0 : dx j (fun _ : E3 × ℝ => 3 * beta / (p.2 + delta) ^ 4) p = 0 := by simp [dx, pderiv]
    rw [h0]; field_simp [hne]; ring
  have hdmu (t : ℝ) : deriv (mu1 delta) t = 3 * (t + delta) ^ 2 := by
    have hlin : HasDerivAt (fun s : ℝ => s + delta) 1 t := (hasDerivAt_id t).add_const delta
    have hd : HasDerivAt (mu1 delta) (3 * (t + delta) ^ 2) t :=
      (hlin.fun_pow 3).congr_deriv (by simp)
    exact hd.deriv
  -- Now compare integrands pointwise!
  have hlow : ∀ p : E3 × ℝ,
      (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p) * gradXSq u p +
        (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p) * (u p) ^ 2 ≤
      gradTerm p + Q p * (v p) ^ 2 := by
    intro p
    by_cases hp : p ∈ U
    · have htp := htau_pos p hp
      have hne := htp.ne'
      have hdxv (i : Fin 3) :
          dx i v p = Real.exp (phi1 y delta beta p) * (dx i (phi1 y delta beta) p * u p + dx i u p) := by
        have dp := differentiableAt_sliceX ((hphi_cd p hp).differentiableAt (by simp))
        have du := differentiableAt_sliceX (hu.differentiable (by simp) p)
        change dx i (fun q => Real.exp (phi1 y delta beta q) * u q) p = _
        rw [dx_mul dp.exp du, dx_exp dp]; ring
      have h2exp : Real.exp (2 * phi1 y delta beta p) = (Real.exp (phi1 y delta beta p)) ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
      have hgrad_le (i : Fin 3) :
          Real.exp (2 * phi1 y delta beta p) * (dx i u p) ^ 2 ≤
            2 * (dx i v p) ^ 2 + 2 * (dx i (phi1 y delta beta) p) ^ 2 * (v p) ^ 2 := by
        have hrel : Real.exp (phi1 y delta beta p) * dx i u p =
            dx i v p - dx i (phi1 y delta beta) p * v p := by
          rw [hdxv i]; dsimp only [v]; ring
        have hsq : (Real.exp (phi1 y delta beta p) * dx i u p) ^ 2 ≤
            2 * (dx i v p) ^ 2 + 2 * (dx i (phi1 y delta beta) p * v p) ^ 2 := by
          rw [hrel]; nlinarith [sq_nonneg (dx i v p + dx i (phi1 y delta beta) p * v p)]
        rw [h2exp, ← mul_pow]; nlinarith [mul_pow (dx i (phi1 y delta beta) p) (v p) 2]
      have hgrad_sum :
          Real.exp (2 * phi1 y delta beta p) * gradXSq u p ≤
            2 * gradXSq v p + 2 * gradXSq (phi1 y delta beta) p * (v p) ^ 2 := by
        dsimp only [gradXSq]
        simp only [Fin.sum_univ_three]
        linarith [hgrad_le 0, hgrad_le 1, hgrad_le 2]
      have hGT_eq : gradTerm p = 2 * (mu1 delta p.2 / (p.2 + delta)) * gradXSq v p := by
        dsimp only [gradTerm, gradXSq, mu1]
        rw [hdmu]
        simp only [Fin.sum_univ_three, hdxx_phi p hp, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        field_simp [hne]; ring
      have hQ_eq : Q p =
          3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5 +
            2 * (mu1 delta p.2 / (p.2 + delta)) * gradXSq (phi1 y delta beta) p := by
        dsimp only [Q, gradXSq, mu1]
        rw [hdmu, hF_eq p hp, hdtF p hp]
        simp only [Fin.sum_univ_three, hdxF p hp, hdx_phi p hp]
        field_simp [hne]; ring
      have hvsq : (v p) ^ 2 = Real.exp (2 * phi1 y delta beta p) * (u p) ^ 2 := by
        dsimp only [v]; rw [mul_pow, h2exp]
      rw [hGT_eq, hQ_eq]
      have hfac : 0 ≤ mu1 delta p.2 / (p.2 + delta) := div_nonneg (hmu_nn p hp) htp.le
      have hmul := mul_le_mul_of_nonneg_left hgrad_sum hfac
      rw [hvsq] at hmul ⊢
      linarith
    · have hnot : p ∉ tsupport u := fun h => hp (hsub h)
      have hzu : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hv_sub : tsupport v ⊆ tsupport u :=
        closure_minimal (fun q hq => subset_tsupport u fun h => hq (by simp [v, h])) isClosed_closure
      have hzv : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hv_sub h)
      have hu0 : u p = 0 := hzu.self_of_nhds
      have hv0 : v p = 0 := hzv.self_of_nhds
      have hdxu0 (i : Fin 3) : dx i u p = 0 := by
        have hzx : (fun x => u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hzu
        simp [dx, pderiv, hzx.fderiv_eq]
      have hdxv0 (i : Fin 3) : dx i v p = 0 := by
        have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hzv
        simp [dx, pderiv, hzx.fderiv_eq]
      simp [gradTerm, gradXSq, Fin.sum_univ_three, hu0, hv0, hdxu0, hdxv0]
  -- Integrability of LHS and GQ
  have hLHS_sub : tsupport (fun p =>
      (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p) * gradXSq u p +
        (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p) * (u p) ^ 2) ⊆
      tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hzu : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hu0 : u p = 0 := hzu.self_of_nhds
    have hdxu0 (i : Fin 3) : dx i u p = 0 := by
      have hzx : (fun x => u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hzu
      simp [dx, pderiv, hzx.fderiv_eq]
    exact hp (by simp [gradXSq, Fin.sum_univ_three, hu0, hdxu0])
  have hLHS_cont : Continuous (fun p =>
      (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p) * gradXSq u p +
        (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p) * (u p) ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ U
    · have h1 : ContinuousAt (fun q : E3 × ℝ => mu1 delta q.2 / (q.2 + delta)) p :=
        ((hmu_cd p hp).continuousAt.comp continuousAt_snd).div
          (continuousAt_snd.add continuousAt_const) (htau_ne p hp)
      have h2 : ContinuousAt (fun q : E3 × ℝ => 3 * beta * mu1 delta q.2 / (q.2 + delta) ^ 5) p :=
        (continuousAt_const.mul ((hmu_cd p hp).continuousAt.comp continuousAt_snd)).div
          ((continuousAt_snd.add continuousAt_const).pow 5) (pow_ne_zero 5 (htau_ne p hp))
      have he : ContinuousAt (fun q => Real.exp (2 * phi1 y delta beta q)) p :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (hphi_cd p hp).continuousAt)
      have hgu : Continuous (gradXSq u) :=
        continuous_finset_sum _ fun i _ => ((contDiff_dx_infty hu i).continuous).pow 2
      exact ((h1.mul he).mul hgu.continuousAt).add ((h2.mul he).mul (hu.continuous.pow 2).continuousAt)
    · exact continuousAt_const.congr
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub (hLHS_sub h))).symm
  have hint_LHS : Integrable (fun p =>
      (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p) * gradXSq u p +
        (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p) * (u p) ^ 2) :=
    hLHS_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp =>
        hLHS_sub (subset_tsupport _ hp))
  have hv_sub_w1 : tsupport v ⊆ tsupport u :=
    closure_minimal (fun q hq => subset_tsupport u fun h => hq (by simp [v, h])) isClosed_closure
  have hGQ_sub : tsupport (fun p => gradTerm p + Q p * (v p) ^ 2) ⊆ tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hzv : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hv_sub_w1 h)
    have hv0 : v p = 0 := hzv.self_of_nhds
    have hdxv0 (i : Fin 3) : dx i v p = 0 := by
      have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hzv
      simp [dx, pderiv, hzx.fderiv_eq]
    exact hp (by simp [gradTerm, gradXSq, Fin.sum_univ_three, hv0, hdxv0])
  have hv_cd : ContDiff ℝ ∞ v :=
    contDiff_of_open_and_tsupport hU (hv_sub_w1.trans hsub)
      fun p hp => (hphi_cd p hp).exp.mul hu.contDiffAt
  have hGQ_cont : Continuous (fun p => gradTerm p + Q p * (v p) ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ U
    · have hne := htau_ne p hp
      have hev : (fun q => gradTerm q + Q q * (v q) ^ 2) =ᶠ[𝓝 p] fun q =>
          2 * (mu1 delta q.2 / (q.2 + delta)) * gradXSq v q +
            (3 * beta * mu1 delta q.2 / (q.2 + delta) ^ 5 +
              2 * (mu1 delta q.2 / (q.2 + delta)) *
                (∑ i : Fin 3, (-(q.1 i - y i) / (4 * (q.2 + delta))) ^ 2)) * (v q) ^ 2 :=
        (hU.eventually_mem hp).mono fun q hq => by
          have hGT_q : gradTerm q = 2 * (mu1 delta q.2 / (q.2 + delta)) * gradXSq v q := by
            dsimp only [gradTerm, gradXSq, mu1]; rw [hdmu]
            simp only [Fin.sum_univ_three, hdxx_phi q hq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
            field_simp [htau_ne q hq]; ring
          have hQ_q : Q q = 3 * beta * mu1 delta q.2 / (q.2 + delta) ^ 5 +
              2 * (mu1 delta q.2 / (q.2 + delta)) *
                (∑ i : Fin 3, (-(q.1 i - y i) / (4 * (q.2 + delta))) ^ 2) := by
            dsimp only [Q, mu1]; rw [hdmu, hF_eq q hq, hdtF q hq]
            simp only [Fin.sum_univ_three, hdxF q hq, hdx_phi q hq]; field_simp [htau_ne q hq]; ring
          dsimp only; rw [hGT_q, hQ_q]
      have hgv : Continuous (gradXSq v) :=
        continuous_finset_sum _ fun i _ => ((contDiff_dx_infty hv_cd i).continuous).pow 2
      have h1 : ContinuousAt (fun q : E3 × ℝ => mu1 delta q.2 / (q.2 + delta)) p :=
        ((hmu_cd p hp).continuousAt.comp continuousAt_snd).div
          (continuousAt_snd.add continuousAt_const) hne
      have h2 : ContinuousAt (fun q : E3 × ℝ => 3 * beta * mu1 delta q.2 / (q.2 + delta) ^ 5) p :=
        (continuousAt_const.mul ((hmu_cd p hp).continuousAt.comp continuousAt_snd)).div
          ((continuousAt_snd.add continuousAt_const).pow 5) (pow_ne_zero 5 hne)
      have h3 : ContinuousAt (fun q : E3 × ℝ => ∑ i : Fin 3, (-(q.1 i - y i) / (4 * (q.2 + delta))) ^ 2) p := by
        have hc (i : Fin 3) : ContinuousAt (fun q : E3 × ℝ => (-(q.1 i - y i) / (4 * (q.2 + delta))) ^ 2) p :=
          ((((projE3 i).continuous.continuousAt.comp continuousAt_fst).sub continuousAt_const).neg.div
            (continuousAt_const.mul (continuousAt_snd.add continuousAt_const))
            (mul_ne_zero (by norm_num) hne)).pow 2
        simpa only [Fin.sum_univ_three] using ((hc 0).fun_add (hc 1)).fun_add (hc 2)
      exact (((continuousAt_const.mul h1).mul hgv.continuousAt).add
        ((h2.add ((continuousAt_const.mul h1).mul h3)).mul (hv_cd.continuous.pow 2).continuousAt)).congr hev.symm
    · exact continuousAt_const.congr
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub (hGQ_sub h))).symm
  have hint_GQ : Integrable (fun p => gradTerm p + Q p * (v p) ^ 2) :=
    hGQ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp =>
        hGQ_sub (subset_tsupport _ hp))
  exact (integral_mono hint_LHS hint_GQ hlow).trans hcarl

-- Weight 2: phi2(x,t) = alpha * (T1 - t)^4 * x 0 - ((x 1)^2 + (x 2)^2) / (8*(t + T1)), mu2(t) = (t + T1)^3

def phi2 (T1 alpha : ℝ) (p : E3 × ℝ) : ℝ :=
  alpha * (T1 - p.2) ^ 4 * p.1 0 - ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (p.2 + T1))

def mu2 (T1 : ℝ) (t : ℝ) : ℝ := (t + T1) ^ 3

lemma carleman_weight2_smooth {u : E3 × ℝ → ℝ} {T1 alpha : ℝ}
    (hT1 : 0 < T1) (halpha : 0 ≤ alpha)
    (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 T1) :
    ∫ p : E3 × ℝ,
      ((mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p) * gradXSq u p +
        (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p) * (u p) ^ 2) ≤
      ∫ p : E3 × ℝ, mu2 T1 p.2 * Real.exp (2 * phi2 T1 alpha p) * (dt u p + lapX u p) ^ 2 := by
  let U : Set (E3 × ℝ) := {x : E3 | 0 < x 0} ×ˢ Ioo 0 T1
  have hU : IsOpen U := (isOpen_lt continuous_const (projE3 0).continuous).prod isOpen_Ioo
  have htau_pos (p : E3 × ℝ) (hp : p ∈ U) : 0 < p.2 + T1 := by linarith [hp.2.1]
  have htau_ne (p : E3 × ℝ) (hp : p ∈ U) : p.2 + T1 ≠ 0 := (htau_pos p hp).ne'
  have hphi_cd : ∀ p ∈ U, ContDiffAt ℝ ∞ (phi2 T1 alpha) p := fun p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun q : E3 × ℝ => q.2 + T1) p := contDiffAt_snd.add contDiffAt_const
    have h2 : ContDiffAt ℝ ∞ (fun q : E3 × ℝ => (q.1 1) ^ 2 + (q.1 2) ^ 2) p :=
      (((projE3 1).contDiff.contDiffAt.comp p contDiffAt_fst).pow 2).add
        (((projE3 2).contDiff.contDiffAt.comp p contDiffAt_fst).pow 2)
    exact ((contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_snd).pow 4)).mul
        ((projE3 0).contDiff.contDiffAt.comp p contDiffAt_fst)).sub
      (h2.div (contDiffAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))
  have hmu_cd : ∀ p ∈ U, ContDiffAt ℝ ∞ (mu2 T1) p.2 := fun p _ =>
    (contDiffAt_id.add contDiffAt_const).pow 3
  have hmu_nn : ∀ p ∈ U, 0 ≤ mu2 T1 p.2 := fun p hp => pow_nonneg (htau_pos p hp).le 3
  have hdx_phi (p : E3 × ℝ) (hp : p ∈ U) (i : Fin 3) :
      dx i (phi2 T1 alpha) p =
        if i = 0 then alpha * (T1 - p.2) ^ 4 else -(p.1 i) / (4 * (p.2 + T1)) := by
    have hcoord (j : Fin 3) : dx i (fun q : E3 × ℝ => q.1 j) p = if j = i then 1 else 0 := by
      have hval : fderiv ℝ (fun x : E3 => x j) p.1 (e i) = projE3 j (e i) :=
        congrArg (fun L => L (e i)) (projE3 j).hasFDerivAt.fderiv
      simpa [dx, pderiv, projE3_apply, e_apply] using hval
    have hcoord2 (j : Fin 3) : dx i (fun q : E3 × ℝ => (q.1 j) ^ 2) p = if j = i then 2 * p.1 i else 0 := by
      have hsq : HasFDerivAt (fun x : E3 => (x j) ^ 2) ((2 * p.1 j) • projE3 j) p.1 := by
        have h := ((projE3 j).hasFDerivAt (x := p.1)).fun_mul ((projE3 j).hasFDerivAt (x := p.1))
        have heq : (fun x : E3 => (x j) ^ 2) = fun x => x j * x j := by ext x; ring
        rw [heq]
        refine h.congr_fderiv ?_
        ext x; simp [two_mul]; ring
      have hval : fderiv ℝ (fun x : E3 => (x j) ^ 2) p.1 (e i) = ((2 * p.1 j) • projE3 j) (e i) :=
        congrArg (fun L => L (e i)) hsq.fderiv
      simp only [ContinuousLinearMap.smul_apply, projE3_apply, e_apply, smul_eq_mul] at hval
      change dx i (fun q : E3 × ℝ => (q.1 j) ^ 2) p = _ at hval
      rw [hval]; split_ifs with hji
      · subst hji; ring
      · ring
    have hslice : dx i (phi2 T1 alpha) p =
        dx i (fun q : E3 × ℝ => (alpha * (T1 - p.2) ^ 4) * q.1 0 -
          (1 / (8 * (p.2 + T1))) * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) p := by
      simp only [dx, pderiv, phi2]
      congr 2; ext x; ring
    have h1 : DifferentiableAt ℝ (fun x : E3 => (x 1) ^ 2 + (x 2) ^ 2) p.1 :=
      ((projE3 1).differentiableAt.pow 2).add ((projE3 2).differentiableAt.pow 2)
    rw [hslice, dx_sub ((differentiableAt_const _).mul (projE3 0).differentiableAt)
        ((differentiableAt_const _).mul h1),
      dx_const_mul (projE3 0).differentiableAt, dx_const_mul h1,
      dx_add ((projE3 1).differentiableAt.pow 2) ((projE3 2).differentiableAt.pow 2),
      hcoord 0, hcoord2 1, hcoord2 2]
    fin_cases i <;> simp <;> field_simp [htau_ne p hp] <;> ring
  have hdxx_phi (p : E3 × ℝ) (hp : p ∈ U) (i j : Fin 3) :
      dx j (dx i (phi2 T1 alpha)) p =
        if i = 0 then 0 else if i = j then -1 / (4 * (p.2 + T1)) else 0 := by
    have hev : (fun x : E3 => dx i (phi2 T1 alpha) (x, p.2)) =ᶠ[𝓝 p.1]
        fun x : E3 => if i = 0 then alpha * (T1 - p.2) ^ 4 else (-1 / (4 * (p.2 + T1))) * x i :=
      ((isOpen_lt continuous_const (projE3 0).continuous).eventually_mem hp.1).mono fun x hx => by
        dsimp only; rw [hdx_phi (x, p.2) ⟨hx, hp.2⟩ i]; split_ifs <;> ring
    have hcongr : dx j (dx i (phi2 T1 alpha)) p =
        pderiv j (fun x : E3 => if i = 0 then alpha * (T1 - p.2) ^ 4
          else (-1 / (4 * (p.2 + T1))) * x i) p.1 :=
      congrArg (fun L : E3 →L[ℝ] ℝ => L (e j)) hev.fderiv_eq
    rw [hcongr]
    by_cases hi0 : i = 0
    · simp [hi0, pderiv]
    · simp only [hi0, ↓reduceIte]
      have hfd : HasFDerivAt (fun x : E3 => (-1 / (4 * (p.2 + T1))) * x i)
          ((-1 / (4 * (p.2 + T1))) • projE3 i) p.1 := by
        simpa using (projE3 i).hasFDerivAt.const_mul (-1 / (4 * (p.2 + T1)))
      have hval := congrArg (fun L => L (e j)) hfd.fderiv
      simp only [ContinuousLinearMap.smul_apply, projE3_apply, e_apply, smul_eq_mul] at hval
      change pderiv j (fun x : E3 => (-1 / (4 * (p.2 + T1))) * x i) p.1 = _ at hval
      rw [hval]; split_ifs <;> ring
  have hlap_const : ∀ p ∈ U, ∀ k : Fin 3, dx k (lapX (phi2 T1 alpha)) p = 0 := fun p hp k => by
    have hev : (fun x : E3 => lapX (phi2 T1 alpha) (x, p.2)) =ᶠ[𝓝 p.1]
        fun _ : E3 => -1 / (2 * (p.2 + T1)) :=
      ((isOpen_lt continuous_const (projE3 0).continuous).eventually_mem hp.1).mono fun x hx => by
        dsimp only [lapX]
        simp only [Fin.sum_univ_three, hdxx_phi (x, p.2) ⟨hx, hp.2⟩, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        field_simp [htau_ne p hp]; ring
    simp [dx, pderiv, hev.fderiv_eq]
  have hdt_phi (p : E3 × ℝ) (hp : p ∈ U) :
      dt (phi2 T1 alpha) p =
        -4 * alpha * (T1 - p.2) ^ 3 * p.1 0 + ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (p.2 + T1) ^ 2) := by
    have hne := htau_ne p hp
    have h1 : HasDerivAt (fun t : ℝ => alpha * (T1 - t) ^ 4 * p.1 0)
        (-4 * alpha * (T1 - p.2) ^ 3 * p.1 0) p.2 := by
      have hs : HasDerivAt (fun t : ℝ => T1 - t) (-1) p.2 := by
        simpa using (hasDerivAt_const p.2 T1).fun_sub (hasDerivAt_id p.2)
      have hp4 : HasDerivAt (fun t : ℝ => (T1 - t) ^ 4) (-4 * (T1 - p.2) ^ 3) p.2 :=
        (hs.fun_pow 4).congr_deriv (by push_cast; ring)
      exact ((hp4.const_mul alpha).mul_const (p.1 0)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (t + T1)))
        (-((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (p.2 + T1) ^ 2)) p.2 := by
      have hm : HasDerivAt (fun t : ℝ => 8 * (t + T1)) 8 p.2 := by
        simpa using ((hasDerivAt_id p.2).add_const T1).const_mul 8
      exact ((hasDerivAt_const p.2 ((p.1 1) ^ 2 + (p.1 2) ^ 2)).fun_div hm
        (mul_ne_zero (by norm_num) hne)).congr_deriv (by field_simp [hne]; ring)
    have hval := (h1.fun_sub h2).deriv
    change dt (phi2 T1 alpha) p = _ at hval
    rw [hval]; ring
  have hcarl := carleman_smooth hU hu hsupp hsub hphi_cd hmu_cd hmu_nn hlap_const
  set v : E3 × ℝ → ℝ := fun q => Real.exp (phi2 T1 alpha q) * u q
  set F : E3 × ℝ → ℝ := fun q => gradXSq (phi2 T1 alpha) q - dt (phi2 T1 alpha) q
  set gradTerm : E3 × ℝ → ℝ := fun p =>
    deriv (mu2 T1) p.2 * gradXSq v p +
      4 * mu2 T1 p.2 * ∑ i : Fin 3, ∑ j : Fin 3, dx j (dx i (phi2 T1 alpha)) p * dx i v p * dx j v p
  set Q : E3 × ℝ → ℝ := fun p =>
    -deriv (mu2 T1) p.2 * F p - mu2 T1 p.2 * dt F p +
      2 * mu2 T1 p.2 * ∑ j : Fin 3, dx j F p * dx j (phi2 T1 alpha) p
  have hF_eq (p : E3 × ℝ) (hp : p ∈ U) :
      F p = alpha ^ 2 * (T1 - p.2) ^ 8 + 4 * alpha * (T1 - p.2) ^ 3 * p.1 0 -
        ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (16 * (p.2 + T1) ^ 2) := by
    have hne := htau_ne p hp
    dsimp only [F, gradXSq]
    rw [hdt_phi p hp]
    simp only [Fin.sum_univ_three, hdx_phi p hp, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring
  have hdtF (p : E3 × ℝ) (hp : p ∈ U) :
      dt F p = -8 * alpha ^ 2 * (T1 - p.2) ^ 7 - 12 * alpha * (T1 - p.2) ^ 2 * p.1 0 +
        ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (p.2 + T1) ^ 3) := by
    have hne := htau_ne p hp
    have hev : (fun t : ℝ => F (p.1, t)) =ᶠ[𝓝 p.2]
        fun t : ℝ => alpha ^ 2 * (T1 - t) ^ 8 + 4 * alpha * (T1 - t) ^ 3 * p.1 0 -
          ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (16 * (t + T1) ^ 2) :=
      (isOpen_Ioo.eventually_mem hp.2).mono fun t ht => hF_eq (p.1, t) ⟨hp.1, ht⟩
    have hs : HasDerivAt (fun t : ℝ => T1 - t) (-1) p.2 := by
      simpa using (hasDerivAt_const p.2 T1).fun_sub (hasDerivAt_id p.2)
    have h1 : HasDerivAt (fun t : ℝ => alpha ^ 2 * (T1 - t) ^ 8) (-8 * alpha ^ 2 * (T1 - p.2) ^ 7) p.2 :=
      ((hs.fun_pow 8).const_mul (alpha ^ 2)).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun t : ℝ => 4 * alpha * (T1 - t) ^ 3 * p.1 0)
        (-12 * alpha * (T1 - p.2) ^ 2 * p.1 0) p.2 :=
      (((hs.fun_pow 3).const_mul (4 * alpha)).mul_const (p.1 0)).congr_deriv
        (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
    have h3 : HasDerivAt (fun t : ℝ => ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (16 * (t + T1) ^ 2))
        (-((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (p.2 + T1) ^ 3)) p.2 := by
      have hm : HasDerivAt (fun t : ℝ => 16 * (t + T1) ^ 2) (32 * (p.2 + T1)) p.2 :=
        ((((hasDerivAt_id p.2).add_const T1).fun_pow 2).const_mul 16).congr_deriv (by simp; ring)
      exact ((hasDerivAt_const p.2 ((p.1 1) ^ 2 + (p.1 2) ^ 2)).fun_div hm
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hne))).congr_deriv (by field_simp [hne]; ring)
    have hder := ((h1.fun_add h2).fun_sub h3).congr_of_eventuallyEq hev
    have hval := hder.deriv
    change dt F p = _ at hval
    rw [hval]; ring
  have hdxF (p : E3 × ℝ) (hp : p ∈ U) (j : Fin 3) :
      dx j F p = if j = 0 then 4 * alpha * (T1 - p.2) ^ 3 else -(p.1 j) / (8 * (p.2 + T1) ^ 2) := by
    have hne := htau_ne p hp
    have hev : (fun x : E3 => F (x, p.2)) =ᶠ[𝓝 p.1]
        fun x : E3 => alpha ^ 2 * (T1 - p.2) ^ 8 + (4 * alpha * (T1 - p.2) ^ 3) * x 0 -
          (1 / (16 * (p.2 + T1) ^ 2)) * ((x 1) ^ 2 + (x 2) ^ 2) :=
      ((isOpen_lt continuous_const (projE3 0).continuous).eventually_mem hp.1).mono fun x hx => by
        dsimp only; rw [hF_eq (x, p.2) ⟨hx, hp.2⟩]; ring
    have hcongr : dx j F p =
        dx j (fun q : E3 × ℝ => alpha ^ 2 * (T1 - p.2) ^ 8 + (4 * alpha * (T1 - p.2) ^ 3) * q.1 0 -
          (1 / (16 * (p.2 + T1) ^ 2)) * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) p :=
      congrArg (fun L : E3 →L[ℝ] ℝ => L (e j)) hev.fderiv_eq
    have hcoord (i : Fin 3) : dx j (fun q : E3 × ℝ => q.1 i) p = if i = j then 1 else 0 := by
      have hval : fderiv ℝ (fun x : E3 => x i) p.1 (e j) = projE3 i (e j) :=
        congrArg (fun L => L (e j)) (projE3 i).hasFDerivAt.fderiv
      simpa [dx, pderiv, projE3_apply, e_apply] using hval
    have hcoord2 (i : Fin 3) : dx j (fun q : E3 × ℝ => (q.1 i) ^ 2) p = if i = j then 2 * p.1 j else 0 := by
      have hsq : HasFDerivAt (fun x : E3 => (x i) ^ 2) ((2 * p.1 i) • projE3 i) p.1 := by
        have h := ((projE3 i).hasFDerivAt (x := p.1)).fun_mul ((projE3 i).hasFDerivAt (x := p.1))
        have heq : (fun x : E3 => (x i) ^ 2) = fun x => x i * x i := by ext x; ring
        rw [heq]
        refine h.congr_fderiv ?_
        ext x; simp [two_mul]; ring
      have hval : fderiv ℝ (fun x : E3 => (x i) ^ 2) p.1 (e j) = ((2 * p.1 i) • projE3 i) (e j) :=
        congrArg (fun L => L (e j)) hsq.fderiv
      simp only [ContinuousLinearMap.smul_apply, projE3_apply, e_apply, smul_eq_mul] at hval
      change dx j (fun q : E3 × ℝ => (q.1 i) ^ 2) p = _ at hval
      rw [hval]; split_ifs with hij
      · subst hij; ring
      · ring
    have h1 : DifferentiableAt ℝ (fun x : E3 => (x 1) ^ 2 + (x 2) ^ 2) p.1 :=
      ((projE3 1).differentiableAt.pow 2).add ((projE3 2).differentiableAt.pow 2)
    have h0 : dx j (fun _ : E3 × ℝ => alpha ^ 2 * (T1 - p.2) ^ 8) p = 0 := by simp [dx, pderiv]
    rw [hcongr,
      dx_sub ((differentiableAt_const _).add ((differentiableAt_const _).mul (projE3 0).differentiableAt))
        ((differentiableAt_const _).mul h1),
      dx_add (differentiableAt_const _) ((differentiableAt_const _).mul (projE3 0).differentiableAt),
      h0, dx_const_mul (projE3 0).differentiableAt, dx_const_mul h1,
      dx_add ((projE3 1).differentiableAt.pow 2) ((projE3 2).differentiableAt.pow 2),
      hcoord 0, hcoord2 1, hcoord2 2]
    fin_cases j <;> simp <;> field_simp [hne] <;> ring
  have hdmu (t : ℝ) : deriv (mu2 T1) t = 3 * (t + T1) ^ 2 := by
    have hd : HasDerivAt (mu2 T1) (3 * (t + T1) ^ 2) t :=
      (((hasDerivAt_id t).add_const T1).fun_pow 3).congr_deriv (by simp)
    exact hd.deriv
  have hQ_eq (p : E3 × ℝ) (hp : p ∈ U) :
      Q p = mu2 T1 p.2 * (alpha ^ 2 * (T1 - p.2) ^ 7 * (16 - 3 * (T1 - p.2) / (p.2 + T1)) +
        alpha * p.1 0 * (24 * p.2 * (T1 - p.2) ^ 2 / (p.2 + T1)) +
        ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (p.2 + T1) ^ 3)) := by
    have hne := htau_ne p hp
    dsimp only [Q, mu2]
    rw [hdmu, hF_eq p hp, hdtF p hp]
    simp only [Fin.sum_univ_three, hdxF p hp, hdx_phi p hp, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring
  have hGT_eq (p : E3 × ℝ) (hp : p ∈ U) :
      gradTerm p = 3 * (mu2 T1 p.2 / (p.2 + T1)) * (dx 0 v p) ^ 2 +
        2 * (mu2 T1 p.2 / (p.2 + T1)) * ((dx 1 v p) ^ 2 + (dx 2 v p) ^ 2) := by
    have hne := htau_ne p hp
    dsimp only [gradTerm, gradXSq, mu2]
    rw [hdmu]
    simp only [Fin.sum_univ_three, hdxx_phi p hp, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hne]; ring
  have hlow : ∀ p : E3 × ℝ,
      (mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p) * gradXSq u p +
        (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p) * (u p) ^ 2 ≤
      gradTerm p + Q p * (v p) ^ 2 := by
    intro p
    by_cases hp : p ∈ U
    · have htp := htau_pos p hp
      have hne := htp.ne'
      have ht0 : 0 < p.2 := hp.2.1
      have ht1 : p.2 < T1 := hp.2.2
      have hx0 : 0 < p.1 0 := hp.1
      have hdxv (i : Fin 3) :
          dx i v p = Real.exp (phi2 T1 alpha p) * (dx i (phi2 T1 alpha) p * u p + dx i u p) := by
        have dp := differentiableAt_sliceX ((hphi_cd p hp).differentiableAt (by simp))
        have du := differentiableAt_sliceX (hu.differentiable (by simp) p)
        change dx i (fun q => Real.exp (phi2 T1 alpha q) * u q) p = _
        rw [dx_mul dp.exp du, dx_exp dp]; ring
      have h2exp : Real.exp (2 * phi2 T1 alpha p) = (Real.exp (phi2 T1 alpha p)) ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
      have hgrad_le (i : Fin 3) :
          Real.exp (2 * phi2 T1 alpha p) * (dx i u p) ^ 2 ≤
            2 * (dx i v p) ^ 2 + 2 * (dx i (phi2 T1 alpha) p) ^ 2 * (v p) ^ 2 := by
        have hrel : Real.exp (phi2 T1 alpha p) * dx i u p =
            dx i v p - dx i (phi2 T1 alpha) p * v p := by
          rw [hdxv i]; dsimp only [v]; ring
        have hsq : (Real.exp (phi2 T1 alpha p) * dx i u p) ^ 2 ≤
            2 * (dx i v p) ^ 2 + 2 * (dx i (phi2 T1 alpha) p * v p) ^ 2 := by
          rw [hrel]; nlinarith [sq_nonneg (dx i v p + dx i (phi2 T1 alpha) p * v p)]
        rw [h2exp, ← mul_pow]; nlinarith [mul_pow (dx i (phi2 T1 alpha) p) (v p) 2]
      have hgrad_sum :
          Real.exp (2 * phi2 T1 alpha p) * gradXSq u p ≤
            2 * gradXSq v p + 2 * gradXSq (phi2 T1 alpha) p * (v p) ^ 2 := by
        dsimp only [gradXSq]; simp only [Fin.sum_univ_three]
        linarith [hgrad_le 0, hgrad_le 1, hgrad_le 2]
      have hGT_ge : 2 * (mu2 T1 p.2 / (p.2 + T1)) * gradXSq v p ≤ gradTerm p := by
        rw [hGT_eq p hp]
        dsimp only [gradXSq]; simp only [Fin.sum_univ_three]
        have hfac : 0 ≤ mu2 T1 p.2 / (p.2 + T1) := div_nonneg (hmu_nn p hp) htp.le
        nlinarith [sq_nonneg (dx 0 v p)]
      have hratio : (T1 - p.2) / (p.2 + T1) ≤ 1 := by
        rw [div_le_one htp]; linarith
      have hQ_ge :
          11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2 +
            2 * (mu2 T1 p.2 / (p.2 + T1)) * gradXSq (phi2 T1 alpha) p ≤ Q p := by
        rw [hQ_eq p hp]
        have hgp : gradXSq (phi2 T1 alpha) p =
            alpha ^ 2 * (T1 - p.2) ^ 8 + ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (16 * (p.2 + T1) ^ 2) := by
          dsimp only [gradXSq]
          simp only [Fin.sum_univ_three, hdx_phi p hp, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          field_simp [hne]; ring
        rw [hgp]
        have hterm_x0 : 0 ≤ alpha * p.1 0 * (24 * p.2 * (T1 - p.2) ^ 2 / (p.2 + T1)) := by positivity
        have hterm_a : 11 * alpha ^ 2 * (T1 - p.2) ^ 7 +
            2 / (p.2 + T1) * (alpha ^ 2 * (T1 - p.2) ^ 8) ≤
            alpha ^ 2 * (T1 - p.2) ^ 7 * (16 - 3 * (T1 - p.2) / (p.2 + T1)) := by
          have hpow7 : 0 ≤ alpha ^ 2 * (T1 - p.2) ^ 7 := by positivity
          have hrew : 11 * alpha ^ 2 * (T1 - p.2) ^ 7 +
              2 / (p.2 + T1) * (alpha ^ 2 * (T1 - p.2) ^ 8) =
              alpha ^ 2 * (T1 - p.2) ^ 7 * (11 + 2 * ((T1 - p.2) / (p.2 + T1))) := by ring
          have hrew2 : 16 - 3 * (T1 - p.2) / (p.2 + T1) = 16 - 3 * ((T1 - p.2) / (p.2 + T1)) := by ring
          rw [hrew, hrew2]
          exact mul_le_mul_of_nonneg_left (by linarith only [hratio]) hpow7
        have hxp_eq : 2 * (mu2 T1 p.2 / (p.2 + T1)) * (((p.1 1) ^ 2 + (p.1 2) ^ 2) / (16 * (p.2 + T1) ^ 2)) =
            mu2 T1 p.2 * (((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * (p.2 + T1) ^ 3)) := by
          field_simp [hne]; ring
        have hm1 : 11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2 +
            2 * (mu2 T1 p.2 / (p.2 + T1)) * (alpha ^ 2 * (T1 - p.2) ^ 8) =
            mu2 T1 p.2 * (11 * alpha ^ 2 * (T1 - p.2) ^ 7 +
              2 / (p.2 + T1) * (alpha ^ 2 * (T1 - p.2) ^ 8)) := by ring
        have hmu_le := mul_le_mul_of_nonneg_left hterm_a (hmu_nn p hp)
        have hmu_x0 := mul_nonneg (hmu_nn p hp) hterm_x0
        have hlhs : 11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2 +
            2 * (mu2 T1 p.2 / (p.2 + T1)) *
              (alpha ^ 2 * (T1 - p.2) ^ 8 + ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (16 * (p.2 + T1) ^ 2)) =
            (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2 +
              2 * (mu2 T1 p.2 / (p.2 + T1)) * (alpha ^ 2 * (T1 - p.2) ^ 8)) +
            2 * (mu2 T1 p.2 / (p.2 + T1)) * (((p.1 1) ^ 2 + (p.1 2) ^ 2) / (16 * (p.2 + T1) ^ 2)) := by
          ring
        rw [hlhs, hm1, hxp_eq, mul_add, mul_add]
        linarith only [hmu_le, hmu_x0]
      have hvsq : (v p) ^ 2 = Real.exp (2 * phi2 T1 alpha p) * (u p) ^ 2 := by
        dsimp only [v]; rw [mul_pow, h2exp]
      have hfac : 0 ≤ mu2 T1 p.2 / (p.2 + T1) := div_nonneg (hmu_nn p hp) htp.le
      have hmul := mul_le_mul_of_nonneg_left hgrad_sum hfac
      have hQv := mul_le_mul_of_nonneg_right hQ_ge (sq_nonneg (v p))
      rw [hvsq] at hmul hQv ⊢
      linarith
    · have hnot : p ∉ tsupport u := fun h => hp (hsub h)
      have hzu : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hv_sub : tsupport v ⊆ tsupport u :=
        closure_minimal (fun q hq => subset_tsupport u fun h => hq (by simp [v, h])) isClosed_closure
      have hzv : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hv_sub h)
      have hu0 : u p = 0 := hzu.self_of_nhds
      have hv0 : v p = 0 := hzv.self_of_nhds
      have hdxu0 (i : Fin 3) : dx i u p = 0 := by
        have hzx : (fun x => u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hzu
        simp [dx, pderiv, hzx.fderiv_eq]
      have hdxv0 (i : Fin 3) : dx i v p = 0 := by
        have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually hzv
        simp [dx, pderiv, hzx.fderiv_eq]
      simp [gradTerm, gradXSq, Fin.sum_univ_three, hu0, hv0, hdxu0, hdxv0]
  have hLHS_sub : tsupport (fun p =>
      (mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p) * gradXSq u p +
        (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p) * (u p) ^ 2) ⊆
      tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hzu : u =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hu0 : u p = 0 := hzu.self_of_nhds
    have hdxu0 (i : Fin 3) : dx i u p = 0 := by
      have hzx : (fun x => u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hzu
      simp [dx, pderiv, hzx.fderiv_eq]
    exact hp (by simp [gradXSq, Fin.sum_univ_three, hu0, hdxu0])
  have hLHS_cont : Continuous (fun p =>
      (mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p) * gradXSq u p +
        (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p) * (u p) ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ U
    · have h1 : ContinuousAt (fun q : E3 × ℝ => mu2 T1 q.2 / (q.2 + T1)) p :=
        ((hmu_cd p hp).continuousAt.comp continuousAt_snd).div
          (continuousAt_snd.add continuousAt_const) (htau_ne p hp)
      have h2 : ContinuousAt (fun q : E3 × ℝ => 11 * alpha ^ 2 * (T1 - q.2) ^ 7 * mu2 T1 q.2) p :=
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_snd).pow 7)).mul
          ((hmu_cd p hp).continuousAt.comp continuousAt_snd)
      have he : ContinuousAt (fun q => Real.exp (2 * phi2 T1 alpha q)) p :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (hphi_cd p hp).continuousAt)
      have hgu : Continuous (gradXSq u) :=
        continuous_finset_sum _ fun i _ => ((contDiff_dx_infty hu i).continuous).pow 2
      exact ((h1.mul he).mul hgu.continuousAt).add ((h2.mul he).mul (hu.continuous.pow 2).continuousAt)
    · exact continuousAt_const.congr
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub (hLHS_sub h))).symm
  have hint_LHS : Integrable (fun p =>
      (mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p) * gradXSq u p +
        (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p) * (u p) ^ 2) :=
    hLHS_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp =>
        hLHS_sub (subset_tsupport _ hp))
  have hv_sub_w2 : tsupport v ⊆ tsupport u :=
    closure_minimal (fun q hq => subset_tsupport u fun h => hq (by simp [v, h])) isClosed_closure
  have hGQ_sub : tsupport (fun p => gradTerm p + Q p * (v p) ^ 2) ⊆ tsupport u := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    by_contra hnot
    have hzv : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hnot (hv_sub_w2 h)
    have hv0 : v p = 0 := hzv.self_of_nhds
    have hdxv0 (i : Fin 3) : dx i v p = 0 := by
      have hzx : (fun x => v (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually hzv
      simp [dx, pderiv, hzx.fderiv_eq]
    exact hp (by simp [gradTerm, gradXSq, Fin.sum_univ_three, hv0, hdxv0])
  have hv_cd : ContDiff ℝ ∞ v :=
    contDiff_of_open_and_tsupport hU (hv_sub_w2.trans hsub)
      fun p hp => (hphi_cd p hp).exp.mul hu.contDiffAt
  have hGQ_cont : Continuous (fun p => gradTerm p + Q p * (v p) ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ U
    · have hne := htau_ne p hp
      have hev : (fun q => gradTerm q + Q q * (v q) ^ 2) =ᶠ[𝓝 p] fun q =>
          (3 * (mu2 T1 q.2 / (q.2 + T1)) * (dx 0 v q) ^ 2 +
            2 * (mu2 T1 q.2 / (q.2 + T1)) * ((dx 1 v q) ^ 2 + (dx 2 v q) ^ 2)) +
          (mu2 T1 q.2 * (alpha ^ 2 * (T1 - q.2) ^ 7 * (16 - 3 * (T1 - q.2) / (q.2 + T1)) +
            alpha * q.1 0 * (24 * q.2 * (T1 - q.2) ^ 2 / (q.2 + T1)) +
            ((q.1 1) ^ 2 + (q.1 2) ^ 2) / (8 * (q.2 + T1) ^ 3))) * (v q) ^ 2 :=
        (hU.eventually_mem hp).mono fun q hq => by dsimp only; rw [hGT_eq q hq, hQ_eq q hq]
      have h1 : ContinuousAt (fun q : E3 × ℝ => mu2 T1 q.2 / (q.2 + T1)) p :=
        ((hmu_cd p hp).continuousAt.comp continuousAt_snd).div
          (continuousAt_snd.add continuousAt_const) hne
      have hdxv_c (i : Fin 3) : Continuous (dx i v) := (contDiff_dx_infty hv_cd i).continuous
      have hGT_c : ContinuousAt (fun q =>
          3 * (mu2 T1 q.2 / (q.2 + T1)) * (dx 0 v q) ^ 2 +
            2 * (mu2 T1 q.2 / (q.2 + T1)) * ((dx 1 v q) ^ 2 + (dx 2 v q) ^ 2)) p :=
        ((continuousAt_const.mul h1).mul ((hdxv_c 0).pow 2).continuousAt).add
          ((continuousAt_const.mul h1).mul
            ((((hdxv_c 1).pow 2).continuousAt).add (((hdxv_c 2).pow 2).continuousAt)))
      have hQ_c : ContinuousAt (fun q =>
          mu2 T1 q.2 * (alpha ^ 2 * (T1 - q.2) ^ 7 * (16 - 3 * (T1 - q.2) / (q.2 + T1)) +
            alpha * q.1 0 * (24 * q.2 * (T1 - q.2) ^ 2 / (q.2 + T1)) +
            ((q.1 1) ^ 2 + (q.1 2) ^ 2) / (8 * (q.2 + T1) ^ 3))) p := by
        have hmu_c := (hmu_cd p hp).continuousAt.comp continuousAt_snd
        have ht_c : ContinuousAt (fun q : E3 × ℝ => T1 - q.2) p := continuousAt_const.sub continuousAt_snd
        have htau_c : ContinuousAt (fun q : E3 × ℝ => q.2 + T1) p := continuousAt_snd.add continuousAt_const
        have hA : ContinuousAt (fun q : E3 × ℝ => alpha ^ 2 * (T1 - q.2) ^ 7 * (16 - 3 * (T1 - q.2) / (q.2 + T1))) p :=
          (continuousAt_const.mul (ht_c.pow 7)).mul
            (continuousAt_const.sub ((continuousAt_const.mul ht_c).div htau_c hne))
        have hB : ContinuousAt (fun q : E3 × ℝ => alpha * q.1 0 * (24 * q.2 * (T1 - q.2) ^ 2 / (q.2 + T1))) p :=
          (continuousAt_const.mul ((projE3 0).continuous.continuousAt.comp continuousAt_fst)).mul
            (((continuousAt_const.mul continuousAt_snd).mul (ht_c.pow 2)).div htau_c hne)
        have hC : ContinuousAt (fun q : E3 × ℝ => ((q.1 1) ^ 2 + (q.1 2) ^ 2) / (8 * (q.2 + T1) ^ 3)) p :=
          ((((projE3 1).continuous.continuousAt.comp continuousAt_fst).pow 2).add
            (((projE3 2).continuous.continuousAt.comp continuousAt_fst).pow 2)).div
            (continuousAt_const.mul (htau_c.pow 3)) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hne))
        exact hmu_c.mul ((hA.add hB).add hC)
      exact (hGT_c.add (hQ_c.mul (hv_cd.continuous.pow 2).continuousAt)).congr hev.symm
    · exact continuousAt_const.congr
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub (hGQ_sub h))).symm
  have hint_GQ : Integrable (fun p => gradTerm p + Q p * (v p) ^ 2) :=
    hGQ_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp =>
        hGQ_sub (subset_tsupport _ hp))
  exact (integral_mono hint_LHS hint_GQ hlow).trans hcarl

-- ============================================================================
-- MODULE 3: Smooth Cutoffs, 4D Mollification, and C^{2,1} Carleman Bridge
-- ============================================================================

local instance instIsAddHaarE3 : (volume : Measure E3).IsAddHaarMeasure := by
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
  infer_instance

local instance instIsAddLeftInvariantE3Prod : (volume : Measure (E3 × ℝ)).IsAddLeftInvariant where
  map_add_left_eq_self p := by
    change Measure.map (Prod.map (p.1 + ·) (p.2 + ·)) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map volume volume (measurable_const_add p.1) (measurable_const_add p.2),
      map_add_left_eq_self (volume : Measure E3) p.1, map_add_left_eq_self (volume : Measure ℝ) p.2]

local instance instIsNegInvariantE3Prod : (volume : Measure (E3 × ℝ)).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (Prod.map (-·) (-·)) (volume.prod volume) = volume.prod volume
    rw [← Measure.map_prod_map volume volume measurable_neg measurable_neg,
      Measure.map_neg_eq_self (volume : Measure E3), Measure.map_neg_eq_self (volume : Measure ℝ)]

lemma locallyIntegrable_of_bounded {g : E3 × ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : ∃ M : ℝ, ∀ p, |g p| ≤ M) :
    LocallyIntegrable g volume := by
  obtain ⟨M, hM⟩ := hg_bd
  rw [locallyIntegrable_iff]
  intro K hK
  refine Integrable.mono' (integrableOn_const (C := max M 0) (hs := hK.measure_lt_top.ne))
    hg_meas.restrict (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]; exact (hM p).trans (le_max_left _ 0)

-- Smooth 1D cutoffs from Real.smoothTransition

lemma smoothTransition_eventuallyEq_zero {t : ℝ} (ht : t < 0) :
    Real.smoothTransition =ᶠ[𝓝 t] 0 :=
  (isOpen_Iio.eventually_mem ht).mono fun s hs =>
    Real.smoothTransition.zero_of_nonpos (le_of_lt hs)

lemma smoothTransition_eventuallyEq_one {t : ℝ} (ht : 1 < t) :
    Real.smoothTransition =ᶠ[𝓝 t] 1 :=
  (isOpen_Ioi.eventually_mem ht).mono fun s hs =>
    Real.smoothTransition.one_of_one_le (le_of_lt hs)

lemma deriv_smoothTransition_eq_zero_of_lt {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  rw [(smoothTransition_eventuallyEq_zero ht).deriv_eq]; simp

lemma deriv_smoothTransition_eq_zero_of_gt {t : ℝ} (ht : 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rw [(smoothTransition_eventuallyEq_one ht).deriv_eq]; simp

lemma deriv_smoothTransition_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  rcases ht.lt_or_eq with hlt | rfl
  · exact deriv_smoothTransition_eq_zero_of_lt hlt
  · have htend : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [neg_zero] using h0.neg
    have h1 : Tendsto (fun n : ℕ => deriv Real.smoothTransition (-(1 / ((n : ℝ) + 1))))
        atTop (𝓝 (deriv Real.smoothTransition 0)) :=
      (hcont.continuousAt (x := 0)).tendsto.comp htend
    have h2 : (fun n : ℕ => deriv Real.smoothTransition (-(1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
      ext n
      apply deriv_smoothTransition_eq_zero_of_lt
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma deriv_smoothTransition_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  rcases ht.lt_or_eq with hgt | rfl
  · exact deriv_smoothTransition_eq_zero_of_gt hgt
  · have htend : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => deriv Real.smoothTransition (1 + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (deriv Real.smoothTransition 1)) :=
      (hcont.continuousAt (x := 1)).tendsto.comp htend
    have h2 : (fun n : ℕ => deriv Real.smoothTransition (1 + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      ext n
      apply deriv_smoothTransition_eq_zero_of_gt
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv Real.smoothTransition) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hfd : ContDiff ℝ ∞ (fderiv ℝ Real.smoothTransition) := hst.fderiv_right (by simp)
  have heq : deriv Real.smoothTransition = fun t => fderiv ℝ Real.smoothTransition t 1 := by
    ext t; exact (fderiv_apply_one_eq_deriv (f := Real.smoothTransition) (x := t)).symm
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp hfd

lemma deriv2_smoothTransition_eq_zero_of_le {t : ℝ} (ht : t ≤ 0) :
    deriv (deriv Real.smoothTransition) t = 0 := by
  have hcd : ContDiff ℝ ∞ (deriv Real.smoothTransition) := contDiff_deriv_smoothTransition
  have hcont : Continuous (deriv (deriv Real.smoothTransition)) :=
    hcd.continuous_deriv (by simp)
  have hlt_zero : ∀ s < 0, deriv (deriv Real.smoothTransition) s = 0 := fun s hs => by
    have hev : deriv Real.smoothTransition =ᶠ[𝓝 s] 0 :=
      (isOpen_Iio.eventually_mem hs).mono fun r hr => deriv_smoothTransition_eq_zero_of_lt hr
    rw [hev.deriv_eq]; simp
  rcases ht.lt_or_eq with hlt | rfl
  · exact hlt_zero t hlt
  · have htend : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have h1 : Tendsto (fun n : ℕ => deriv (deriv Real.smoothTransition) (-(1 / ((n : ℝ) + 1))))
        atTop (𝓝 (deriv (deriv Real.smoothTransition) 0)) :=
      (hcont.continuousAt (x := 0)).tendsto.comp htend
    have h2 : (fun n : ℕ => deriv (deriv Real.smoothTransition) (-(1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
      ext n
      apply hlt_zero
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma deriv2_smoothTransition_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ t) :
    deriv (deriv Real.smoothTransition) t = 0 := by
  have hcd : ContDiff ℝ ∞ (deriv Real.smoothTransition) := contDiff_deriv_smoothTransition
  have hcont : Continuous (deriv (deriv Real.smoothTransition)) :=
    hcd.continuous_deriv (by simp)
  have hgt_zero : ∀ s > 1, deriv (deriv Real.smoothTransition) s = 0 := fun s hs => by
    have hev : deriv Real.smoothTransition =ᶠ[𝓝 s] 0 :=
      (isOpen_Ioi.eventually_mem hs).mono fun r hr => deriv_smoothTransition_eq_zero_of_gt hr
    rw [hev.deriv_eq]; simp
  rcases ht.lt_or_eq with hgt | rfl
  · exact hgt_zero t hgt
  · have htend : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => deriv (deriv Real.smoothTransition) (1 + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (deriv (deriv Real.smoothTransition) 1)) :=
      (hcont.continuousAt (x := 1)).tendsto.comp htend
    have h2 : (fun n : ℕ => deriv (deriv Real.smoothTransition) (1 + 1 / ((n : ℝ) + 1))) = fun _ => 0 := by
      ext n
      apply hgt_zero
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

lemma exists_bound_deriv_smoothTransition :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K1 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have := hM t ht
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left M 0]
  · simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with hlt | hgt
    · rw [deriv_smoothTransition_eq_zero_of_lt hlt, abs_zero]; positivity
    · rw [deriv_smoothTransition_eq_zero_of_gt hgt, abs_zero]; positivity

lemma exists_bound_deriv2_smoothTransition :
    ∃ K2 : ℝ, 0 < K2 ∧ ∀ t : ℝ, |deriv (deriv Real.smoothTransition) t| ≤ K2 := by
  have hcd : ContDiff ℝ ∞ (deriv Real.smoothTransition) := contDiff_deriv_smoothTransition
  have hcont : Continuous (deriv (deriv Real.smoothTransition)) :=
    hcd.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have := hM t ht
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left M 0]
  · simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with hlt | hgt
    · rw [deriv2_smoothTransition_eq_zero_of_le hlt.le, abs_zero]; positivity
    · rw [deriv2_smoothTransition_eq_zero_of_ge hgt.le, abs_zero]; positivity

def K_st1 : ℝ := Classical.choose exists_bound_deriv_smoothTransition
def K_st2 : ℝ := Classical.choose exists_bound_deriv2_smoothTransition

lemma K_st1_pos : 0 < K_st1 := (Classical.choose_spec exists_bound_deriv_smoothTransition).1
lemma abs_deriv_smoothTransition_le (t : ℝ) : |deriv Real.smoothTransition t| ≤ K_st1 :=
  (Classical.choose_spec exists_bound_deriv_smoothTransition).2 t

lemma K_st2_pos : 0 < K_st2 := (Classical.choose_spec exists_bound_deriv2_smoothTransition).1
lemma abs_deriv2_smoothTransition_le (t : ℝ) : |deriv (deriv Real.smoothTransition) t| ≤ K_st2 :=
  (Classical.choose_spec exists_bound_deriv2_smoothTransition).2 t

def cut1 (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) * Real.smoothTransition ((d - t) / (d - c))

lemma contDiff_cut1 (a b c d : ℝ) : ContDiff ℝ ∞ (cut1 a b c d) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (t - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (d - t) / (d - c)) :=
    (contDiff_const.sub contDiff_id).div_const (d - c)
  exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp h1).mul
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp h2)

lemma cut1_nonneg (a b c d t : ℝ) : 0 ≤ cut1 a b c d t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cut1_le_one (a b c d t : ℝ) : cut1 a b c d t ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (x := (t - a) / (b - a))
  have h2 := Real.smoothTransition.le_one (x := (d - t) / (d - c))
  have h1n := Real.smoothTransition.nonneg (x := (t - a) / (b - a))
  have h2n := Real.smoothTransition.nonneg (x := (d - t) / (d - c))
  dsimp only [cut1]; nlinarith

lemma cut1_eq_zero_of_le {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) :
    cut1 a b c d t = 0 := by
  dsimp only [cut1]
  have hle : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]

lemma cut1_eq_zero_of_ge {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) :
    cut1 a b c d t = 0 := by
  dsimp only [cut1]
  have hle : (d - t) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

lemma cut1_eq_one_of_mem {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (hbt : b ≤ t) (htc : t ≤ c) : cut1 a b c d t = 1 := by
  dsimp only [cut1]
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (d - t) / (d - c) := (one_le_div (by linarith)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

lemma tsupport_cut1_subset {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    tsupport (cut1 a b c d) ⊆ Icc a d := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  by_contra hnot
  simp only [mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact ht (cut1_eq_zero_of_le hab hlt.le)
  · exact ht (cut1_eq_zero_of_ge hcd hgt.le)

lemma hasCompactSupport_cut1 {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    HasCompactSupport (cut1 a b c d) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht =>
    tsupport_cut1_subset hab hcd (subset_tsupport _ ht)

lemma cut1_eventuallyEq_left {a b c d t : ℝ} (hcd : c < d) (ht : t < c) :
    cut1 a b c d =ᶠ[𝓝 t] fun s => Real.smoothTransition ((s - a) / (b - a)) :=
  (isOpen_Iio.eventually_mem ht).mono fun s hs => by
    dsimp only [cut1]
    have h2 : 1 ≤ (d - s) / (d - c) := (one_le_div (by linarith)).mpr (by linarith [hs.out])
    rw [Real.smoothTransition.one_of_one_le h2, mul_one]

lemma cut1_eventuallyEq_right {a b c d t : ℝ} (hab : a < b) (ht : b < t) :
    cut1 a b c d =ᶠ[𝓝 t] fun s => Real.smoothTransition ((d - s) / (d - c)) :=
  (isOpen_Ioi.eventually_mem ht).mono fun s hs => by
    dsimp only [cut1]
    have h1 : 1 ≤ (s - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith [hs.out])
    rw [Real.smoothTransition.one_of_one_le h1, one_mul]

lemma deriv_cut1_left {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : t < c) :
    deriv (cut1 a b c d) t = (b - a)⁻¹ * deriv Real.smoothTransition ((t - a) / (b - a)) := by
  rw [(cut1_eventuallyEq_left hcd ht).deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (s - a) / (b - a)) ((b - a)⁻¹) t := by
    have h := ((hasDerivAt_id t).sub_const a).div_const (b - a)
    simpa [one_div] using h
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((t - a) / (b - a)))
      ((t - a) / (b - a)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  have hcomp := h2.comp t h1
  change deriv (Real.smoothTransition ∘ fun s => (s - a) / (b - a)) t = _
  rw [hcomp.deriv]; ring

lemma deriv_cut1_right {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : b < t) :
    deriv (cut1 a b c d) t = -(d - c)⁻¹ * deriv Real.smoothTransition ((d - t) / (d - c)) := by
  rw [(cut1_eventuallyEq_right hab ht).deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (d - s) / (d - c)) (-(d - c)⁻¹) t :=
    (((hasDerivAt_const t d).fun_sub (hasDerivAt_id t)).div_const (d - c)).congr_deriv (by ring)
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((d - t) / (d - c)))
      ((d - t) / (d - c)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  have hcomp := h2.comp t h1
  change deriv (Real.smoothTransition ∘ fun s => (d - s) / (d - c)) t = _
  rw [hcomp.deriv]; ring

lemma deriv2_cut1_left {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : t < c) :
    deriv (deriv (cut1 a b c d)) t =
      (b - a)⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) ((t - a) / (b - a)) := by
  have hev : deriv (cut1 a b c d) =ᶠ[𝓝 t]
      fun s => (b - a)⁻¹ * deriv Real.smoothTransition ((s - a) / (b - a)) :=
    (isOpen_Iio.eventually_mem ht).mono fun s hs => deriv_cut1_left hab hcd hs
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (s - a) / (b - a)) ((b - a)⁻¹) t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hcd_st : ContDiff ℝ ∞ (deriv Real.smoothTransition) := contDiff_deriv_smoothTransition
  have h2 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) ((t - a) / (b - a))) ((t - a) / (b - a)) :=
    (hcd_st.differentiable (by simp) _).hasDerivAt
  have hcomp := (h2.comp t h1).const_mul ((b - a)⁻¹)
  change deriv (fun s => (b - a)⁻¹ * (deriv Real.smoothTransition ∘ fun r => (r - a) / (b - a)) s) t = _
  rw [hcomp.deriv]; ring

lemma deriv2_cut1_right {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : b < t) :
    deriv (deriv (cut1 a b c d)) t =
      (d - c)⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) ((d - t) / (d - c)) := by
  have hev : deriv (cut1 a b c d) =ᶠ[𝓝 t]
      fun s => -(d - c)⁻¹ * deriv Real.smoothTransition ((d - s) / (d - c)) :=
    (isOpen_Ioi.eventually_mem ht).mono fun s hs => deriv_cut1_right hab hcd hs
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (d - s) / (d - c)) (-(d - c)⁻¹) t :=
    (((hasDerivAt_const t d).fun_sub (hasDerivAt_id t)).div_const (d - c)).congr_deriv (by ring)
  have hcd_st : ContDiff ℝ ∞ (deriv Real.smoothTransition) := contDiff_deriv_smoothTransition
  have h2 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) ((d - t) / (d - c))) ((d - t) / (d - c)) :=
    (hcd_st.differentiable (by simp) _).hasDerivAt
  have hcomp := (h2.comp t h1).const_mul (-(d - c)⁻¹)
  change deriv (fun s => -(d - c)⁻¹ * (deriv Real.smoothTransition ∘ fun r => (d - r) / (d - c)) s) t = _
  rw [hcomp.deriv]; ring

lemma deriv_cut1_eq_zero_of_not_trans {a b c d t : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ht : t ∉ Ioo a b ∪ Ioo c d) : deriv (cut1 a b c d) t = 0 := by
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at ht
  by_cases h1 : t < c
  · rw [deriv_cut1_left hab hcd h1]
    rcases ht.1 with hle | hge
    · rw [deriv_smoothTransition_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
    · rw [deriv_smoothTransition_eq_zero_of_ge ((one_le_div (by linarith)).mpr (by linarith)), mul_zero]
  · have h2 : b < t := by linarith
    rw [deriv_cut1_right hab hcd h2]
    rcases ht.2 with hle | hge
    · rw [deriv_smoothTransition_eq_zero_of_ge ((one_le_div (by linarith)).mpr (by linarith)), mul_zero]
    · rw [deriv_smoothTransition_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

lemma deriv2_cut1_eq_zero_of_not_trans {a b c d t : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ht : t ∉ Ioo a b ∪ Ioo c d) : deriv (deriv (cut1 a b c d)) t = 0 := by
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at ht
  by_cases h1 : t < c
  · rw [deriv2_cut1_left hab hcd h1]
    rcases ht.1 with hle | hge
    · rw [deriv2_smoothTransition_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
    · rw [deriv2_smoothTransition_eq_zero_of_ge ((one_le_div (by linarith)).mpr (by linarith)), mul_zero]
  · have h2 : b < t := by linarith
    rw [deriv2_cut1_right hab hcd h2]
    rcases ht.2 with hle | hge
    · rw [deriv2_smoothTransition_eq_zero_of_ge ((one_le_div (by linarith)).mpr (by linarith)), mul_zero]
    · rw [deriv2_smoothTransition_eq_zero_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]

lemma abs_deriv_cut1_le_left {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : t < c) :
    |deriv (cut1 a b c d) t| ≤ K_st1 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [deriv_cut1_left hab hcd ht, abs_mul, abs_inv, abs_of_pos hba,
    show K_st1 / (b - a) = (b - a)⁻¹ * K_st1 from by ring]
  exact mul_le_mul_of_nonneg_left (abs_deriv_smoothTransition_le _) (inv_nonneg.mpr hba.le)

lemma abs_deriv_cut1_le_right {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : b < t) :
    |deriv (cut1 a b c d) t| ≤ K_st1 / (d - c) := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  rw [deriv_cut1_right hab hcd ht, abs_mul, abs_neg, abs_inv, abs_of_pos hdc,
    show K_st1 / (d - c) = (d - c)⁻¹ * K_st1 from by ring]
  exact mul_le_mul_of_nonneg_left (abs_deriv_smoothTransition_le _) (inv_nonneg.mpr hdc.le)

lemma abs_deriv2_cut1_le_left {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : t < c) :
    |deriv (deriv (cut1 a b c d)) t| ≤ K_st2 / (b - a) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [deriv2_cut1_left hab hcd ht, abs_mul, abs_pow, abs_inv, abs_of_pos hba,
    show K_st2 / (b - a) ^ 2 = (b - a)⁻¹ ^ 2 * K_st2 from by rw [inv_pow]; ring]
  exact mul_le_mul_of_nonneg_left (abs_deriv2_smoothTransition_le _) (sq_nonneg _)

lemma abs_deriv2_cut1_le_right {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : b < t) :
    |deriv (deriv (cut1 a b c d)) t| ≤ K_st2 / (d - c) ^ 2 := by
  have hdc : 0 < d - c := sub_pos.mpr hcd
  rw [deriv2_cut1_right hab hcd ht, abs_mul, abs_pow, abs_inv, abs_of_pos hdc,
    show K_st2 / (d - c) ^ 2 = (d - c)⁻¹ ^ 2 * K_st2 from by rw [inv_pow]; ring]
  exact mul_le_mul_of_nonneg_left (abs_deriv2_smoothTransition_le _) (sq_nonneg _)

-- Normalized 1D and 4D smooth mollifiers

def bump1 (t : ℝ) : ℝ := cut1 (-1) (-1 / 2) (1 / 2) 1 t

lemma bump1_integral_pos : 0 < ∫ t : ℝ, bump1 t := by
  have hint : Integrable bump1 :=
    (contDiff_cut1 _ _ _ _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_cut1 (by norm_num) (by norm_num))
  have hle : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), bump1 t ≤ ∫ t : ℝ, bump1 t :=
    setIntegral_le_integral hint (Eventually.of_forall fun t => cut1_nonneg _ _ _ _ t)
  have heq : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), bump1 t = 1 := by
    have h1 : Set.EqOn bump1 (fun _ => (1 : ℝ)) (Icc (-1 / 2 : ℝ) (1 / 2)) := fun t ht =>
      cut1_eq_one_of_mem (by norm_num) (by norm_num) ht.1 ht.2
    rw [setIntegral_congr_fun measurableSet_Icc h1, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

def moll1 (t : ℝ) : ℝ := (∫ s : ℝ, bump1 s)⁻¹ * bump1 t

lemma contDiff_moll1 : ContDiff ℝ ∞ moll1 :=
  contDiff_const.mul (contDiff_cut1 _ _ _ _)

lemma moll1_nonneg (t : ℝ) : 0 ≤ moll1 t :=
  mul_nonneg (inv_nonneg.mpr bump1_integral_pos.le) (cut1_nonneg _ _ _ _ t)

lemma moll1_eq_zero_of_abs_ge {t : ℝ} (ht : 1 ≤ |t|) : moll1 t = 0 := by
  dsimp only [moll1, bump1]
  rcases le_abs.mp ht with h1 | h2
  · rw [cut1_eq_zero_of_ge (by norm_num) h1, mul_zero]
  · rw [cut1_eq_zero_of_le (by norm_num) (by linarith), mul_zero]

lemma hasCompactSupport_moll1 : HasCompactSupport moll1 :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => by
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    apply ht
    apply moll1_eq_zero_of_abs_ge
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

lemma integral_moll1 : ∫ t : ℝ, moll1 t = 1 := by
  dsimp only [moll1]
  rw [integral_const_mul, inv_mul_cancel₀ bump1_integral_pos.ne']

def moll1Eps (eps t : ℝ) : ℝ := eps⁻¹ * moll1 (t / eps)

lemma contDiff_moll1Eps (eps : ℝ) : ContDiff ℝ ∞ (moll1Eps eps) :=
  contDiff_const.mul (contDiff_moll1.comp (contDiff_id.div_const eps))

lemma moll1Eps_nonneg {eps : ℝ} (heps : 0 < eps) (t : ℝ) : 0 ≤ moll1Eps eps t :=
  mul_nonneg (inv_nonneg.mpr heps.le) (moll1_nonneg _)

lemma moll1Eps_eq_zero_of_abs_ge {eps t : ℝ} (heps : 0 < eps) (ht : eps ≤ |t|) :
    moll1Eps eps t = 0 := by
  dsimp only [moll1Eps]
  have h1 : 1 ≤ |t / eps| := by
    rw [abs_div, abs_of_pos heps, one_le_div heps]; exact ht
  rw [moll1_eq_zero_of_abs_ge h1, mul_zero]

lemma hasCompactSupport_moll1Eps {eps : ℝ} (heps : 0 < eps) : HasCompactSupport (moll1Eps eps) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -eps) (b := eps)) fun t ht => by
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    apply ht
    apply moll1Eps_eq_zero_of_abs_ge heps
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

lemma integral_moll1Eps {eps : ℝ} (heps : 0 < eps) : ∫ t : ℝ, moll1Eps eps t = 1 := by
  dsimp only [moll1Eps]
  rw [integral_const_mul, Measure.integral_comp_div (fun s => moll1 s) eps,
    abs_of_pos heps, smul_eq_mul, integral_moll1, mul_one, inv_mul_cancel₀ heps.ne']

def moll4 (eps : ℝ) (p : E3 × ℝ) : ℝ :=
  moll1Eps eps (p.1 0) * moll1Eps eps (p.1 1) * moll1Eps eps (p.1 2) * moll1Eps eps p.2

lemma contDiff_moll4 (eps : ℝ) : ContDiff ℝ ∞ (moll4 eps) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun p : E3 × ℝ => moll1Eps eps (p.1 i)) :=
    (contDiff_moll1Eps eps).comp ((projE3 i).contDiff.comp contDiff_fst)
  have ht : ContDiff ℝ ∞ (fun p : E3 × ℝ => moll1Eps eps p.2) :=
    (contDiff_moll1Eps eps).comp contDiff_snd
  exact (((hc 0).mul (hc 1)).mul (hc 2)).mul ht

lemma moll4_nonneg {eps : ℝ} (heps : 0 < eps) (p : E3 × ℝ) : 0 ≤ moll4 eps p :=
  mul_nonneg (mul_nonneg (mul_nonneg (moll1Eps_nonneg heps _) (moll1Eps_nonneg heps _))
    (moll1Eps_nonneg heps _)) (moll1Eps_nonneg heps _)

lemma moll4_eq_zero_of_coord_ge {eps : ℝ} (heps : 0 < eps) {p : E3 × ℝ}
    (hp : (∃ i : Fin 3, eps ≤ |p.1 i|) ∨ eps ≤ |p.2|) : moll4 eps p = 0 := by
  dsimp only [moll4]
  rcases hp with ⟨i, hi⟩ | ht
  · fin_cases i
    · have hi' : eps ≤ |p.1 0| := hi
      rw [moll1Eps_eq_zero_of_abs_ge heps hi']; ring
    · have hi' : eps ≤ |p.1 1| := hi
      rw [moll1Eps_eq_zero_of_abs_ge heps hi']; ring
    · have hi' : eps ≤ |p.1 2| := hi
      rw [moll1Eps_eq_zero_of_abs_ge heps hi']; ring
  · rw [moll1Eps_eq_zero_of_abs_ge heps ht]; ring

lemma hasCompactSupport_moll4 {eps : ℝ} (heps : 0 < eps) : HasCompactSupport (moll4 eps) := by
  let K : Set (E3 × ℝ) := closedBall (0 : E3) (2 * eps) ×ˢ Icc (-eps) eps
  have hK : IsCompact K := (isCompact_closedBall (0 : E3) (2 * eps)).prod isCompact_Icc
  refine HasCompactSupport.of_support_subset_isCompact hK fun p hp => ?_
  have hlt (i : Fin 3) : |p.1 i| < eps := by
    by_contra hge
    exact hp (moll4_eq_zero_of_coord_ge heps (Or.inl ⟨i, le_of_not_gt hge⟩))
  have hltt : |p.2| < eps := by
    by_contra hge
    exact hp (moll4_eq_zero_of_coord_ge heps (Or.inr (le_of_not_gt hge)))
  refine ⟨?_, abs_le.mp hltt.le⟩
  rw [mem_closedBall, dist_zero_right]
  have hsq : ‖p.1‖ ^ 2 ≤ (2 * eps) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (p.1 0) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hlt 0).le]
    have h1 : (p.1 1) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hlt 1).le]
    have h2 : (p.1 2) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hlt 2).le]
    nlinarith [sq_nonneg eps]
  nlinarith [norm_nonneg p.1]

lemma integral_moll4 {eps : ℝ} (heps : 0 < eps) : ∫ p : E3 × ℝ, moll4 eps p = 1 := by
  have hint : Integrable (moll4 eps) :=
    (contDiff_moll4 eps).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll4 heps)
  change ∫ p : E3 × ℝ, moll4 eps p ∂(volume.prod volume) = 1
  rw [integral_prod _ hint]
  have hinner (x : E3) :
      ∫ t : ℝ, moll4 eps (x, t) =
        moll1Eps eps (x 0) * moll1Eps eps (x 1) * moll1Eps eps (x 2) := by
    dsimp only [moll4]
    rw [integral_const_mul, integral_moll1Eps heps, mul_one]
  simp_rw [hinner]
  have hmp := prod3Equiv_measurePreserving
  rw [← hmp.integral_comp' (f := prod3Equiv)]
  have h1 : Integrable (moll1Eps eps) :=
    (contDiff_moll1Eps eps).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll1Eps heps)
  have hint3 : Integrable (fun q : ℝ × ℝ × ℝ =>
      moll1Eps eps q.1 * (moll1Eps eps q.2.1 * moll1Eps eps q.2.2)) :=
    h1.mul_prod (h1.mul_prod h1)
  have hassoc : (fun q : ℝ × ℝ × ℝ =>
      moll1Eps eps (prod3Equiv q 0) * moll1Eps eps (prod3Equiv q 1) * moll1Eps eps (prod3Equiv q 2)) =
      fun q => moll1Eps eps q.1 * (moll1Eps eps q.2.1 * moll1Eps eps q.2.2) := by
    ext q
    change moll1Eps eps (mk3 q.1 q.2.1 q.2.2 0) * moll1Eps eps (mk3 q.1 q.2.1 q.2.2 1) *
      moll1Eps eps (mk3 q.1 q.2.1 q.2.2 2) = _
    simp only [mk3_zero, mk3_one, mk3_two]; ring
  rw [hassoc]
  change ∫ q : ℝ × (ℝ × ℝ), _ ∂(volume.prod volume) = 1
  rw [integral_prod _ hint3]
  have h2 (a : ℝ) : ∫ b : ℝ × ℝ, moll1Eps eps a * (moll1Eps eps b.1 * moll1Eps eps b.2) =
      moll1Eps eps a := by
    rw [integral_const_mul]
    change moll1Eps eps a * ∫ b : ℝ × ℝ, moll1Eps eps b.1 * moll1Eps eps b.2 ∂(volume.prod volume) = _
    rw [integral_prod _ (h1.mul_prod h1)]
    simp_rw [integral_const_mul, integral_moll1Eps heps, mul_one, integral_moll1Eps heps, mul_one]
  simp_rw [h2]
  exact integral_moll1Eps heps

-- 1D FTC for globally differentiable compactly supported functions with bounded derivative

lemma integral_deriv_eq_zero_of_compactSupport_bounded {h : ℝ → ℝ}
    (hdiff : Differentiable ℝ h) (hcs : HasCompactSupport h)
    (hbd : ∃ M : ℝ, ∀ t : ℝ, |deriv h t| ≤ M) : ∫ t : ℝ, deriv h t = 0 := by
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max R 0 + 1
  have hA : 0 < A := by positivity
  have hsub_supp : tsupport (deriv h) ⊆ Icc (-A) A := by
    refine closure_minimal (fun t ht => ?_) isClosed_Icc
    by_contra hnot
    have hnot_h : t ∉ tsupport h := fun hmem => by
      have hb := hR hmem
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      have : t ∈ Icc (-A) A := abs_le.mp (by linarith [le_max_left R 0])
      exact hnot this
    have hz : h =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_h
    exact ht (by rw [hz.deriv_eq]; simp)
  have hzero_out : ∀ t ∉ Icc (-A) A, deriv h t = 0 := fun t ht => by
    by_contra hne
    exact ht (hsub_supp (subset_tsupport _ hne))
  have hzero_h : ∀ t, A ≤ |t| → h t = 0 := fun t ht => by
    by_contra hne
    have hb := hR (subset_tsupport h hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith [le_max_left R 0]
  have hint_ivl : IntervalIntegrable (deriv h) volume (-A) A := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne))
      (aestronglyMeasurable_deriv h _) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]; exact hM t
  have hftc : ∫ t in (-A)..A, deriv h t = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hdiff t) hint_ivl,
      hzero_h A (by rw [abs_of_pos hA]), hzero_h (-A) (by rw [abs_neg, abs_of_pos hA]), sub_self]
  rw [intervalIntegral.integral_of_le (by linarith)] at hftc
  have hset : ∫ t : ℝ, deriv h t = ∫ t in Ioc (-A) A, deriv h t := by
    symm
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ -A := by rw [ae_iff]; simp
    filter_upwards [hae] with t ht
    by_cases hmem : t ∈ Ioc (-A) A
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]
      have hnot : t ∉ Icc (-A) A := fun hcc => hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht), hcc.2⟩
      exact (hzero_out t hnot).symm
  rw [hset, hftc]

-- 4D Mollification via Mathlib's MeasureTheory.convolution

def mollify (eps : ℝ) (g : E3 × ℝ → ℝ) : E3 × ℝ → ℝ :=
  MeasureTheory.convolution g (moll4 eps) (ContinuousLinearMap.mul ℝ ℝ) volume

lemma mollify_eq_integral (eps : ℝ) (g : E3 × ℝ → ℝ) (p : E3 × ℝ) :
    mollify eps g p = ∫ r : E3 × ℝ, g r * moll4 eps (p - r) := rfl

lemma mollify_eq_integral_sub (eps : ℝ) (g : E3 × ℝ → ℝ) (p : E3 × ℝ) :
    mollify eps g p = ∫ q : E3 × ℝ, g (p - q) * moll4 eps q := by
  rw [mollify_eq_integral]
  have h := MeasureTheory.integral_sub_left_eq_self (fun r : E3 × ℝ => g r * moll4 eps (p - r)) volume p
  simpa [sub_sub_cancel] using h.symm

lemma contDiff_mollify {eps : ℝ} {g : E3 × ℝ → ℝ} (heps : 0 < eps)
    (hg : LocallyIntegrable g volume) : ContDiff ℝ ∞ (mollify eps g) :=
  (hasCompactSupport_moll4 heps).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hg (contDiff_moll4 eps)

lemma dx_mollify_right {eps : ℝ} {g : E3 × ℝ → ℝ} (heps : 0 < eps)
    (hg : LocallyIntegrable g volume) (i : Fin 3) (p : E3 × ℝ) :
    dx i (mollify eps g) p = ∫ r : E3 × ℝ, g r * dx i (moll4 eps) (p - r) := by
  have hcd1 : ContDiff ℝ 1 (moll4 eps) := (contDiff_moll4 eps).of_le (by simp)
  have hfd := (hasCompactSupport_moll4 heps).hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hg hcd1 p
  dsimp only [mollify]
  rw [dx_eq_fderiv hfd.differentiableAt, hfd.fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hg
    ((hasCompactSupport_moll4 heps).fderiv ℝ) (hcd1.continuous_fderiv (by simp)) p (e i, (0 : ℝ))]
  dsimp only [MeasureTheory.convolution, ContinuousLinearMap.mul_apply']
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← dx_eq_fderiv ((contDiff_moll4 eps).differentiable (by simp) (p - r))]

lemma dt_mollify_right {eps : ℝ} {g : E3 × ℝ → ℝ} (heps : 0 < eps)
    (hg : LocallyIntegrable g volume) (p : E3 × ℝ) :
    dt (mollify eps g) p = ∫ r : E3 × ℝ, g r * dt (moll4 eps) (p - r) := by
  have hcd1 : ContDiff ℝ 1 (moll4 eps) := (contDiff_moll4 eps).of_le (by simp)
  have hfd := (hasCompactSupport_moll4 heps).hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hg hcd1 p
  dsimp only [mollify]
  rw [dt_eq_fderiv hfd.differentiableAt, hfd.fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hg
    ((hasCompactSupport_moll4 heps).fderiv ℝ) (hcd1.continuous_fderiv (by simp)) p ((0 : E3), (1 : ℝ))]
  dsimp only [MeasureTheory.convolution, ContinuousLinearMap.mul_apply']
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← dt_eq_fderiv ((contDiff_moll4 eps).differentiable (by simp) (p - r))]

lemma dx_mollify_comm {eps : ℝ} {g : E3 × ℝ → ℝ} (heps : 0 < eps)
    (hg_loc : LocallyIntegrable g volume)
    (hg_cs : HasCompactSupport g)
    (hg_cdX : ∀ t : ℝ, ContDiff ℝ 1 (fun x : E3 => g (x, t)))
    (i : Fin 3) (hdx_int : Integrable (dx i g))
    (p : E3 × ℝ) :
    dx i (mollify eps g) p = mollify eps (dx i g) p := by
  rw [dx_mollify_right heps hg_loc i p, mollify_eq_integral]
  have hgm_int : Integrable (fun r : E3 × ℝ => g r * dx i (moll4 eps) (p - r)) := by
    have hcs : HasCompactSupport (dx i (moll4 eps)) :=
      hasCompactSupport_dx (hasCompactSupport_moll4 heps) i
    have hcont : Continuous (dx i (moll4 eps)) := (contDiff_dx_infty (contDiff_moll4 eps) i).continuous
    exact hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg_loc hcont p
  have hdgm_int : Integrable (fun r : E3 × ℝ => dx i g r * moll4 eps (p - r)) := by
    obtain ⟨B, hB⟩ := (hasCompactSupport_moll4 heps).isCompact.exists_bound_of_continuousOn
      (contDiff_moll4 eps).continuous.continuousOn
    refine Integrable.mono' (hdx_int.norm.mul_const (max B 0))
      (hdx_int.aestronglyMeasurable.mul
        ((contDiff_moll4 eps).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    rw [norm_mul]
    have hle : ‖moll4 eps (p - r)‖ ≤ max B 0 := by
      by_cases hm : p - r ∈ tsupport (moll4 eps)
      · exact (hB _ hm).trans (le_max_left B 0)
      · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]
        exact le_max_right B 0
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  suffices hzero : ∫ r : E3 × ℝ, (dx i g r * moll4 eps (p - r) - g r * dx i (moll4 eps) (p - r)) = 0 by
    rw [integral_sub hdgm_int hgm_int] at hzero
    linarith
  have hsub_int : Integrable (fun r : E3 × ℝ => dx i g r * moll4 eps (p - r) - g r * dx i (moll4 eps) (p - r)) :=
    hdgm_int.sub hgm_int
  change ∫ r : E3 × ℝ, _ ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hsub_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  let F : E3 → ℝ := fun x => g (x, t) * moll4 eps (p.1 - x, p.2 - t)
  have hF_cd : ContDiff ℝ 1 F := by
    have h1 : ContDiff ℝ 1 (fun x : E3 => moll4 eps (p.1 - x, p.2 - t)) :=
      ((contDiff_moll4 eps).of_le (by simp)).comp
        ((contDiff_const.sub contDiff_id).prodMk contDiff_const)
    exact (hg_cdX t).mul h1
  have hF_cs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (hg_cs.isCompact.image continuous_fst)
      fun x hx => ?_
    have hgx : g (x, t) ≠ 0 := fun h => hx (by simp [F, h])
    exact ⟨(x, t), subset_tsupport g hgx, rfl⟩
  have hpd (x : E3) :
      pderiv i F x = dx i g (x, t) * moll4 eps (p.1 - x, p.2 - t) -
        g (x, t) * dx i (moll4 eps) (p.1 - x, p.2 - t) := by
    have h1 : DifferentiableAt ℝ (fun y : E3 => g (y, t)) x := (hg_cdX t).differentiable (by simp) x
    have h2 : HasFDerivAt (fun y : E3 => moll4 eps (p.1 - y, p.2 - t))
        ((fderiv ℝ (fun z : E3 => moll4 eps (z, p.2 - t)) (p.1 - x)).comp (-ContinuousLinearMap.id ℝ E3)) x := by
      have ha : HasFDerivAt (fun y : E3 => p.1 - y) (-ContinuousLinearMap.id ℝ E3) x := by
        simpa using (hasFDerivAt_const p.1 x).fun_sub (hasFDerivAt_id x)
      have hb : HasFDerivAt (fun z : E3 => moll4 eps (z, p.2 - t))
          (fderiv ℝ (fun z : E3 => moll4 eps (z, p.2 - t)) (p.1 - x)) (p.1 - x) :=
        (differentiableAt_sliceX ((contDiff_moll4 eps).differentiable (by simp) (p.1 - x, p.2 - t))).hasFDerivAt
      exact hb.comp x ha
    have hmul := h1.hasFDerivAt.fun_mul h2
    have hval := congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) hmul.fderiv
    change pderiv i F x = _ at hval
    rw [hval]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,
      map_neg, smul_eq_mul]
    change g (x, t) * -(dx i (moll4 eps) (p.1 - x, p.2 - t)) +
      moll4 eps (p.1 - x, p.2 - t) * dx i g (x, t) = _
    ring
  have hz := integral_pderiv_eq_zero hF_cd hF_cs i
  simp_rw [hpd] at hz
  exact hz

lemma dt_mollify_comm {eps : ℝ} {g : E3 × ℝ → ℝ} (heps : 0 < eps)
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hg_diffT : ∀ x : E3, Differentiable ℝ (fun t : ℝ => g (x, t)))
    (hdt_bd : ∃ M : ℝ, ∀ q : E3 × ℝ, |dt g q| ≤ M)
    (p : E3 × ℝ) :
    dt (mollify eps g) p = mollify eps (dt g) p := by
  have hg_loc : LocallyIntegrable g volume := hg_cont.locallyIntegrable
  rw [dt_mollify_right heps hg_loc p, mollify_eq_integral]
  obtain ⟨M, hM⟩ := hdt_bd
  have hdt_meas : Measurable (dt g) :=
    measurable_deriv_with_param (f := fun x t => g (x, t)) hg_cont
  have hdt_int : Integrable (dt g) := by
    have hcs_dt : HasCompactSupport (dt g) := hasCompactSupport_dt hg_cs
    refine Integrable.mono'
      ((integrableOn_const (C := M) (hs := hcs_dt.isCompact.measure_lt_top.ne)).integrable_indicator
        hcs_dt.isCompact.measurableSet)
      hdt_meas.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ tsupport (dt g)
    · rw [indicator_of_mem hq, Real.norm_eq_abs]; exact hM q
    · rw [indicator_of_notMem hq, image_eq_zero_of_notMem_tsupport hq, norm_zero]
  have hgm_int : Integrable (fun r : E3 × ℝ => g r * dt (moll4 eps) (p - r)) :=
    (hasCompactSupport_dt (hasCompactSupport_moll4 heps)).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hg_loc (contDiff_dt_infty (contDiff_moll4 eps)).continuous p
  have hdtgm_int : Integrable (fun r : E3 × ℝ => dt g r * moll4 eps (p - r)) := by
    obtain ⟨B, hB⟩ := (hasCompactSupport_moll4 heps).isCompact.exists_bound_of_continuousOn
      (contDiff_moll4 eps).continuous.continuousOn
    refine Integrable.mono' (hdt_int.norm.mul_const (max B 0))
      (hdt_meas.aestronglyMeasurable.mul
        ((contDiff_moll4 eps).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    rw [norm_mul]
    have hle : ‖moll4 eps (p - r)‖ ≤ max B 0 := by
      by_cases hm : p - r ∈ tsupport (moll4 eps)
      · exact (hB _ hm).trans (le_max_left B 0)
      · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]
        exact le_max_right B 0
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  suffices hzero : ∫ r : E3 × ℝ, (dt g r * moll4 eps (p - r) - g r * dt (moll4 eps) (p - r)) = 0 by
    rw [integral_sub hdtgm_int hgm_int] at hzero
    linarith
  have hsub_int : Integrable (fun r : E3 × ℝ => dt g r * moll4 eps (p - r) - g r * dt (moll4 eps) (p - r)) :=
    hdtgm_int.sub hgm_int
  change ∫ r : E3 × ℝ, _ ∂(volume.prod volume) = 0
  rw [integral_prod _ hsub_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  let H : ℝ → ℝ := fun t => g (x, t) * moll4 eps (p.1 - x, p.2 - t)
  have hH_diff : Differentiable ℝ H := fun t => by
    have h2 : DifferentiableAt ℝ (fun s : ℝ => moll4 eps (p.1 - x, p.2 - s)) t :=
      ((contDiff_moll4 eps).differentiable (by simp) _).comp t
        ((differentiableAt_const _).prodMk ((differentiableAt_const p.2).sub differentiableAt_id))
    exact (hg_diffT x t).mul h2
  have hH_cs : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact (hg_cs.isCompact.image continuous_snd) fun t ht =>
      ⟨(x, t), subset_tsupport g fun h0 => ht (by simp [H, h0]), rfl⟩
  have hderivH (t : ℝ) :
      deriv H t = dt g (x, t) * moll4 eps (p.1 - x, p.2 - t) -
        g (x, t) * dt (moll4 eps) (p.1 - x, p.2 - t) := by
    have h1 : HasDerivAt (fun s : ℝ => g (x, s)) (dt g (x, t)) t := (hg_diffT x t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => moll4 eps (p.1 - x, p.2 - s))
        (-(dt (moll4 eps) (p.1 - x, p.2 - t))) t := by
      have ha : HasDerivAt (fun s : ℝ => p.2 - s) (-1) t := by
        simpa using (hasDerivAt_const t p.2).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun r : ℝ => moll4 eps (p.1 - x, r))
          (dt (moll4 eps) (p.1 - x, p.2 - t)) (p.2 - t) :=
        (differentiableAt_sliceT ((contDiff_moll4 eps).differentiable (by simp) (p.1 - x, p.2 - t))).hasDerivAt
      change HasDerivAt ((fun r : ℝ => moll4 eps (p.1 - x, r)) ∘ fun s : ℝ => p.2 - s) _ t
      exact (hb.comp t ha).congr_deriv (by ring)
    rw [(h1.fun_mul h2).deriv]; ring
  have hH_bd : ∃ B : ℝ, ∀ t : ℝ, |deriv H t| ≤ B := by
    obtain ⟨B0, hB0⟩ := hg_cs.isCompact.exists_bound_of_continuousOn hg_cont.continuousOn
    obtain ⟨B1, hB1⟩ := (hasCompactSupport_moll4 heps).isCompact.exists_bound_of_continuousOn
      (contDiff_moll4 eps).continuous.continuousOn
    obtain ⟨B2, hB2⟩ := (hasCompactSupport_dt (hasCompactSupport_moll4 heps)).isCompact.exists_bound_of_continuousOn
      (contDiff_dt_infty (contDiff_moll4 eps)).continuous.continuousOn
    refine ⟨max M 0 * max B1 0 + max B0 0 * max B2 0, fun t => ?_⟩
    rw [hderivH t]
    have hle0 : |g (x, t)| ≤ max B0 0 := by
      by_cases hm : (x, t) ∈ tsupport g
      · have hb := hB0 _ hm; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left B0 0)
      · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right B0 0
    have hle1 : |moll4 eps (p.1 - x, p.2 - t)| ≤ max B1 0 := by
      by_cases hm : (p.1 - x, p.2 - t) ∈ tsupport (moll4 eps)
      · have hb := hB1 _ hm; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left B1 0)
      · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right B1 0
    have hle2 : |dt (moll4 eps) (p.1 - x, p.2 - t)| ≤ max B2 0 := by
      by_cases hm : (p.1 - x, p.2 - t) ∈ tsupport (dt (moll4 eps))
      · have hb := hB2 _ hm; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left B2 0)
      · rw [image_eq_zero_of_notMem_tsupport hm, abs_zero]; exact le_max_right B2 0
    have hleM : |dt g (x, t)| ≤ max M 0 := (hM (x, t)).trans (le_max_left M 0)
    calc |dt g (x, t) * moll4 eps (p.1 - x, p.2 - t) - g (x, t) * dt (moll4 eps) (p.1 - x, p.2 - t)|
        ≤ |dt g (x, t) * moll4 eps (p.1 - x, p.2 - t)| + |g (x, t) * dt (moll4 eps) (p.1 - x, p.2 - t)| :=
          abs_sub _ _
      _ = |dt g (x, t)| * |moll4 eps (p.1 - x, p.2 - t)| + |g (x, t)| * |dt (moll4 eps) (p.1 - x, p.2 - t)| := by
          rw [abs_mul, abs_mul]
      _ ≤ max M 0 * max B1 0 + max B0 0 * max B2 0 :=
          add_le_add (mul_le_mul hleM hle1 (abs_nonneg _) (le_max_right M 0))
            (mul_le_mul hle0 hle2 (abs_nonneg _) (le_max_right B0 0))
  have hz := integral_deriv_eq_zero_of_compactSupport_bounded hH_diff hH_cs hH_bd
  simp_rw [hderivH] at hz
  exact hz

-- L^2 stability and convergence of mollify

lemma sq_mollify_le_integral_sq {eps : ℝ} {g : E3 × ℝ → ℝ} (heps : 0 < eps)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : ∃ M : ℝ, ∀ p, |g p| ≤ M) (p : E3 × ℝ) :
    (mollify eps g p) ^ 2 ≤ ∫ q : E3 × ℝ, (g (p - q)) ^ 2 * moll4 eps q := by
  obtain ⟨M, hM⟩ := hg_bd
  set c := mollify eps g p
  have hm_int : Integrable (moll4 eps) :=
    (contDiff_moll4 eps).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll4 heps)
  have hg_sub_meas : AEStronglyMeasurable (fun q => g (p - q)) volume :=
    hg_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume p)
  have h1_int : Integrable (fun q => g (p - q) * moll4 eps q) := by
    refine Integrable.mono' (hm_int.norm.const_mul (max M 0))
      (hg_sub_meas.mul (contDiff_moll4 eps).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (norm_nonneg _)
  have h2_int : Integrable (fun q => (g (p - q)) ^ 2 * moll4 eps q) := by
    refine Integrable.mono' (hm_int.norm.const_mul ((max M 0) ^ 2))
      ((hg_sub_meas.pow 2).mul (contDiff_moll4 eps).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) ((hM _).trans (le_max_left M 0)) 2) (norm_nonneg _)
  have hnn : 0 ≤ ∫ q : E3 × ℝ, (g (p - q) - c) ^ 2 * moll4 eps q :=
    integral_nonneg fun q => mul_nonneg (sq_nonneg _) (moll4_nonneg heps q)
  have hexp : (fun q => (g (p - q) - c) ^ 2 * moll4 eps q) =
      fun q => ((g (p - q)) ^ 2 * moll4 eps q - (2 * c) * (g (p - q) * moll4 eps q)) +
        c ^ 2 * moll4 eps q := by
    ext q; ring
  have h12_int : Integrable (fun q => (g (p - q)) ^ 2 * moll4 eps q - (2 * c) * (g (p - q) * moll4 eps q)) :=
    h2_int.sub (h1_int.const_mul (2 * c))
  rw [hexp, integral_add h12_int (hm_int.const_mul (c ^ 2)),
    integral_sub h2_int (h1_int.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    integral_moll4 heps, mul_one] at hnn
  have hc_eq : ∫ q : E3 × ℝ, g (p - q) * moll4 eps q = c := (mollify_eq_integral_sub eps g p).symm
  rw [hc_eq] at hnn
  linarith

lemma integral_sq_mollify_le {eps : ℝ} {g : E3 × ℝ → ℝ} (heps : 0 < eps)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_bd : ∃ M : ℝ, ∀ p, |g p| ≤ M)
    (hg_sq_int : Integrable (fun p : E3 × ℝ => (g p) ^ 2)) :
    Integrable (fun p : E3 × ℝ => (mollify eps g p) ^ 2) ∧
    ∫ p : E3 × ℝ, (mollify eps g p) ^ 2 ≤ ∫ p : E3 × ℝ, (g p) ^ 2 := by
  obtain ⟨M, hM⟩ := hg_bd
  have hm_int : Integrable (moll4 eps) :=
    (contDiff_moll4 eps).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll4 heps)
  have hg_loc : LocallyIntegrable g volume := locallyIntegrable_of_bounded hg_meas ⟨M, hM⟩
  have hprod_int : Integrable (fun pq : (E3 × ℝ) × (E3 × ℝ) => (g (pq.1 - pq.2)) ^ 2 * moll4 eps pq.2) := by
    let eSub : (E3 × ℝ) × (E3 × ℝ) ≃ᵐ (E3 × ℝ) × (E3 × ℝ) :=
      { toFun := fun pq => (pq.1 - pq.2, pq.2)
        invFun := fun pq => (pq.1 + pq.2, pq.2)
        left_inv := fun pq => by simp
        right_inv := fun pq => by simp
        measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
        measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
    have hmp : MeasurePreserving eSub volume volume := by
      refine ⟨eSub.measurable, ?_⟩
      change Measure.map eSub (volume.prod volume) = volume.prod volume
      ext s hs
      rw [Measure.map_apply eSub.measurable hs, Measure.prod_apply_symm (eSub.measurable hs),
        Measure.prod_apply_symm hs]
      refine lintegral_congr fun q => ?_
      have hpre : (Prod.mk · q) ⁻¹' (eSub ⁻¹' s) = (fun x => x - q) ⁻¹' ((Prod.mk · q) ⁻¹' s) := rfl
      rw [hpre, (measurePreserving_sub_right (volume : Measure (E3 × ℝ)) q).measure_preimage
        (hs.preimage measurable_prodMk_right).nullMeasurableSet]
    have hbase : Integrable (fun pq : (E3 × ℝ) × (E3 × ℝ) => (g pq.1) ^ 2 * moll4 eps pq.2) :=
      hg_sq_int.mul_prod hm_int
    exact (hmp.integrable_comp_emb eSub.measurableEmbedding).mpr hbase
  have hinner_int : Integrable (fun p : E3 × ℝ => ∫ q : E3 × ℝ, (g (p - q)) ^ 2 * moll4 eps q) :=
    hprod_int.integral_prod_left
  have hmoll_cont : Continuous (mollify eps g) := (contDiff_mollify heps hg_loc).continuous
  have hmoll_sq_int : Integrable (fun p : E3 × ℝ => (mollify eps g p) ^ 2) := by
    refine Integrable.mono' hinner_int (hmoll_cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_mollify_le_integral_sq heps hg_meas ⟨M, hM⟩ p
  refine ⟨hmoll_sq_int, ?_⟩
  calc ∫ p : E3 × ℝ, (mollify eps g p) ^ 2
      ≤ ∫ p : E3 × ℝ, ∫ q : E3 × ℝ, (g (p - q)) ^ 2 * moll4 eps q :=
        integral_mono hmoll_sq_int hinner_int (sq_mollify_le_integral_sq heps hg_meas ⟨M, hM⟩)
    _ = ∫ pq : (E3 × ℝ) × (E3 × ℝ), (g (pq.1 - pq.2)) ^ 2 * moll4 eps pq.2 :=
        (integral_prod _ hprod_int).symm
    _ = ∫ q : E3 × ℝ, ∫ p : E3 × ℝ, (g (p - q)) ^ 2 * moll4 eps q :=
        integral_prod_symm _ hprod_int
    _ = ∫ q : E3 × ℝ, (∫ p : E3 × ℝ, (g p) ^ 2) * moll4 eps q := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only
        rw [integral_mul_const, MeasureTheory.integral_sub_right_eq_self (fun p => (g p) ^ 2) q]
    _ = ∫ p : E3 × ℝ, (g p) ^ 2 := by
        rw [integral_const_mul, integral_moll4 heps, mul_one]

lemma tendsto_integral_sq_mollify_sub {g : E3 × ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_bd : ∃ M : ℝ, ∀ p, |g p| ≤ M)
    (hg_supp : ∃ K : Set (E3 × ℝ), IsCompact K ∧ ∀ p ∉ K, g p = 0) :
    Tendsto (fun n : ℕ => ∫ p : E3 × ℝ, (mollify ((n : ℝ) + 1)⁻¹ g p - g p) ^ 2) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg_bd
  obtain ⟨K, hK, hKg⟩ := hg_supp
  have hg_sq_int : Integrable (fun p : E3 × ℝ => (g p) ^ 2) := by
    refine Integrable.mono'
      ((integrableOn_const (C := (max M 0) ^ 2) (hs := hK.measure_lt_top.ne)).integrable_indicator
        hK.measurableSet)
      (hg_meas.pow 2) (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ K
    · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hM p).trans (le_max_left M 0)) 2
    · rw [indicator_of_notMem hp, hKg p hp, zero_pow (by norm_num), norm_zero]
  have hg_memLp : MemLp g 2 volume := by
    refine memLp_two_iff_integrable_sq hg_meas |>.mpr hg_sq_int
  rw [Metric.tendsto_atTop]
  intro eta heta
  -- Approximate g in L^2 by continuous compactly supported phi
  set delta_lp : ℝ≥0 := ⟨Real.sqrt (eta / 12), Real.sqrt_nonneg _⟩
  have hdelta_ne : (delta_lp : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨phi, hphi_cs, hphi_lp, hphi_cont, hphi_memLp⟩ :=
    hg_memLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hdelta_ne
  have hsub_sq_int : Integrable (fun p : E3 × ℝ => (g p - phi p) ^ 2) :=
    (memLp_two_iff_integrable_sq (hg_meas.sub hphi_cont.aestronglyMeasurable)).mp
      (hg_memLp.sub hphi_memLp)
  have hsub_sq_le : ∫ p : E3 × ℝ, (g p - phi p) ^ 2 ≤ eta / 12 := by
    have h1 := hphi_lp
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at h1
    have h2 : ∫⁻ p : E3 × ℝ, ‖g p - phi p‖ₑ ^ (2 : ℝ) ≤ (delta_lp : ℝ≥0∞) ^ (2 : ℝ) := by
      have hr : ((∫⁻ p : E3 × ℝ, ‖g p - phi p‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) ≤
          (delta_lp : ℝ≥0∞) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (by simpa using h1) (by norm_num)
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hr
    have h3 : ENNReal.ofReal (∫ p : E3 × ℝ, (g p - phi p) ^ 2) =
        ∫⁻ p : E3 × ℝ, ‖g p - phi p‖ₑ ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hsub_sq_int (Eventually.of_forall fun p => sq_nonneg _)]
      congr 1; ext p
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
        Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [← h3] at h2
    have h4 : (delta_lp : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (eta / 12) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast,
        ← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      congr 1; ext
      simp only [NNReal.coe_pow, NNReal.coe_mk, delta_lp]
      exact Real.sq_sqrt (by positivity)
    rw [h4, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact h2
  -- Bound on phi
  obtain ⟨Mphi, hMphi⟩ := hphi_cs.isCompact.exists_bound_of_continuousOn hphi_cont.continuousOn
  have hphi_bd : ∀ p : E3 × ℝ, |phi p| ≤ max Mphi 0 := fun p => by
    by_cases hp : p ∈ tsupport phi
    · have hb := hMphi p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left Mphi 0)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact le_max_right Mphi 0
  -- Uniform continuity of phi
  have hphi_uc : UniformContinuous phi := hphi_cs.uniformContinuous_of_continuous hphi_cont
  -- Fixed compact set containing support of mollify eps phi - phi for all eps ≤ 1
  obtain ⟨Rphi, hRphi⟩ := hphi_cs.isCompact.isBounded.subset_closedBall (0 : E3 × ℝ)
  set Kphi : Set (E3 × ℝ) := closedBall (0 : E3 × ℝ) (Rphi + 3)
  have hKphi : IsCompact Kphi := isCompact_closedBall _ _
  set Vphi : ℝ := (volume Kphi).toReal + 1
  have hVphi_pos : 0 < Vphi := by positivity
  set del : ℝ := Real.sqrt (eta / (12 * Vphi))
  have hdel_pos : 0 < del := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp hphi_uc del hdel_pos
  -- Choose N large enough that (N+1)⁻¹ < min 1 (r / 4)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 / r))
  refine ⟨N, fun n hn => ?_⟩
  set eps : ℝ := ((n : ℝ) + 1)⁻¹
  have heps_pos : 0 < eps := by positivity
  have heps_le1 : eps ≤ 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact inv_le_one_of_one_le₀ this
  have heps_lt_r : 2 * eps < r := by
    have hn' : 4 / r < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith [le_max_right (1 : ℝ) (4 / r)]
    have hinv : eps < r / 4 := by
      dsimp only [eps]
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have heq : (r / 4)⁻¹ = 4 / r := by field_simp [hr_pos.ne']
      linarith
    linarith
  -- Bound ‖mollify eps phi p - phi p‖ ≤ del everywhere, and vanishes outside Kphi
  have hphi_diff_le (p : E3 × ℝ) : |mollify eps phi p - phi p| ≤ del := by
    rw [mollify_eq_integral_sub]
    have hm_int : Integrable (moll4 eps) :=
      (contDiff_moll4 eps).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll4 heps_pos)
    have hrew : (∫ q : E3 × ℝ, phi (p - q) * moll4 eps q) - phi p =
        ∫ q : E3 × ℝ, (phi (p - q) - phi p) * moll4 eps q := by
      have h1 : Integrable (fun q => phi (p - q) * moll4 eps q) := by
        refine Integrable.mono' (hm_int.norm.const_mul (max Mphi 0))
          ((hphi_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (contDiff_moll4 eps).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun q => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hphi_bd _) (norm_nonneg _)
      have h2 : Integrable (fun q => phi p * moll4 eps q) := hm_int.const_mul (phi p)
      have hsub : (fun q => (phi (p - q) - phi p) * moll4 eps q) =
          fun q => phi (p - q) * moll4 eps q - phi p * moll4 eps q := by ext q; ring
      rw [hsub, integral_sub h1 h2, integral_const_mul, integral_moll4 heps_pos, mul_one]
    rw [hrew]
    calc |∫ q : E3 × ℝ, (phi (p - q) - phi p) * moll4 eps q|
        ≤ ∫ q : E3 × ℝ, |(phi (p - q) - phi p) * moll4 eps q| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q : E3 × ℝ, del * moll4 eps q := by
          refine integral_mono ?_ (hm_int.const_mul del) fun q => ?_
          · refine Integrable.mono' (hm_int.norm.const_mul (2 * max Mphi 0))
              ((((hphi_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
                (contDiff_moll4 eps).continuous).abs).aestronglyMeasurable
              (Eventually.of_forall fun q => ?_)
            rw [Real.norm_eq_abs, abs_abs, abs_mul, Real.norm_eq_abs]
            have hle : |phi (p - q) - phi p| ≤ 2 * max Mphi 0 := by
              have := abs_sub (phi (p - q)) (phi p)
              linarith [hphi_bd (p - q), hphi_bd p]
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
          · rw [abs_mul, abs_of_nonneg (moll4_nonneg heps_pos q)]
            by_cases hq : (∃ i : Fin 3, eps ≤ |q.1 i|) ∨ eps ≤ |q.2|
            · rw [moll4_eq_zero_of_coord_ge heps_pos hq, mul_zero, mul_zero]
            · push_neg at hq
              have hq_norm : ‖q‖ < r := by
                have hq1 : ‖q.1‖ ≤ 2 * eps := by
                  have hsq : ‖q.1‖ ^ 2 ≤ (2 * eps) ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
                    simp only [Real.norm_eq_abs, sq_abs]
                    have h0 : (q.1 0) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hq.1 0).le]
                    have h1 : (q.1 1) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hq.1 1).le]
                    have h2 : (q.1 2) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hq.1 2).le]
                    nlinarith [sq_nonneg eps]
                  nlinarith [norm_nonneg q.1]
                have hq2 : ‖q.2‖ ≤ 2 * eps := by
                  rw [Real.norm_eq_abs]; linarith [hq.2]
                have : ‖q‖ = max ‖q.1‖ ‖q.2‖ := Prod.norm_def q
                rw [this]; exact (max_le hq1 hq2).trans_lt heps_lt_r
              have hdist : dist (p - q) p < r := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hq_norm
              have hle : |phi (p - q) - phi p| ≤ del := by
                have := hr hdist
                rw [Real.dist_eq] at this; exact this.le
              exact mul_le_mul_of_nonneg_right hle (moll4_nonneg heps_pos q)
      _ = del := by rw [integral_const_mul, integral_moll4 heps_pos, mul_one]
  have hphi_diff_zero (p : E3 × ℝ) (hp : p ∉ Kphi) : mollify eps phi p - phi p = 0 := by
    have hnorm_gt : Rphi + 3 < ‖p‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hp; exact hp
    have hphi_p : phi p = 0 := by
      by_contra hne
      have hb := hRphi (subset_tsupport phi hne)
      rw [mem_closedBall, dist_zero_right] at hb; linarith
    have hm_p : mollify eps phi p = 0 := by
      rw [mollify_eq_integral_sub]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
      change phi (p - q) * moll4 eps q = 0
      by_cases hq : (∃ i : Fin 3, eps ≤ |q.1 i|) ∨ eps ≤ |q.2|
      · rw [moll4_eq_zero_of_coord_ge heps_pos hq, mul_zero]
      · push_neg at hq
        have hq_norm : ‖q‖ ≤ 2 := by
          have hq1 : ‖q.1‖ ≤ 2 * eps := by
            have hsq : ‖q.1‖ ^ 2 ≤ (2 * eps) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
              simp only [Real.norm_eq_abs, sq_abs]
              have h0 : (q.1 0) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hq.1 0).le]
              have h1 : (q.1 1) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hq.1 1).le]
              have h2 : (q.1 2) ^ 2 ≤ eps ^ 2 := by nlinarith [abs_le.mp (hq.1 2).le]
              nlinarith [sq_nonneg eps]
            nlinarith [norm_nonneg q.1]
          have hq2 : ‖q.2‖ ≤ 2 * eps := by rw [Real.norm_eq_abs]; linarith [hq.2]
          have : ‖q‖ = max ‖q.1‖ ‖q.2‖ := Prod.norm_def q
          rw [this]; exact (max_le hq1 hq2).trans (by linarith)
        have hsub_gt : Rphi < ‖p - q‖ := by
          have := norm_sub_norm_le p q
          linarith
        have hphi_pq : phi (p - q) = 0 := by
          by_contra hne
          have hb := hRphi (subset_tsupport phi hne)
          rw [mem_closedBall, dist_zero_right] at hb; linarith
        rw [hphi_pq, zero_mul]
    rw [hm_p, hphi_p, sub_self]
  have hphi_diff_int : Integrable (fun p : E3 × ℝ => (mollify eps phi p - phi p) ^ 2) := by
    have hcont : Continuous (fun p : E3 × ℝ => (mollify eps phi p - phi p) ^ 2) :=
      (((contDiff_mollify heps_pos hphi_cont.locallyIntegrable).continuous).sub hphi_cont).pow 2
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hKphi fun p hp => by
        by_contra hnot; exact hp (by simp [hphi_diff_zero p hnot]))
  have hphi_int_le : ∫ p : E3 × ℝ, (mollify eps phi p - phi p) ^ 2 ≤ eta / 12 := by
    have hbound_int : Integrable (Kphi.indicator (fun _ : E3 × ℝ => del ^ 2)) :=
      (integrableOn_const (C := del ^ 2) (hs := hKphi.measure_lt_top.ne)).integrable_indicator
        hKphi.measurableSet
    have hle : ∫ p : E3 × ℝ, (mollify eps phi p - phi p) ^ 2 ≤
        ∫ p : E3 × ℝ, Kphi.indicator (fun _ => del ^ 2) p := by
      refine integral_mono hphi_diff_int hbound_int fun p => ?_
      by_cases hp : p ∈ Kphi
      · rw [indicator_of_mem hp]
        have := pow_le_pow_left₀ (abs_nonneg _) (hphi_diff_le p) 2
        rwa [sq_abs] at this
      · rw [indicator_of_notMem hp, hphi_diff_zero p hp, zero_pow (by norm_num)]
    calc ∫ p : E3 × ℝ, (mollify eps phi p - phi p) ^ 2
        ≤ ∫ p : E3 × ℝ, Kphi.indicator (fun _ => del ^ 2) p := hle
      _ = (volume Kphi).toReal * del ^ 2 := by
          rw [integral_indicator hKphi.measurableSet, setIntegral_const, smul_eq_mul,
            Measure.real_def]
      _ ≤ Vphi * del ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          dsimp only [Vphi]; linarith
      _ = eta / 12 := by
          dsimp only [del]
          rw [Real.sq_sqrt (by positivity)]
          field_simp [hVphi_pos.ne']
  -- Apply L^2 stability to g - phi
  have hsub_bd : ∃ M2 : ℝ, ∀ p : E3 × ℝ, |g p - phi p| ≤ M2 :=
    ⟨max M 0 + max Mphi 0, fun p =>
      (abs_sub (g p) (phi p)).trans (add_le_add ((hM p).trans (le_max_left M 0)) (hphi_bd p))⟩
  have ⟨hmoll_sub_int, hmoll_sub_le⟩ :=
    integral_sq_mollify_le heps_pos (hg_meas.sub hphi_cont.aestronglyMeasurable) hsub_bd hsub_sq_int
  -- Split mollify eps g - g = mollify eps (g - phi) + (mollify eps phi - phi) + (phi - g)
  have hmoll_lin (p : E3 × ℝ) : mollify eps g p - mollify eps phi p = mollify eps (g - phi) p := by
    rw [mollify_eq_integral_sub, mollify_eq_integral_sub, mollify_eq_integral_sub]
    have hm_int : Integrable (moll4 eps) :=
      (contDiff_moll4 eps).continuous.integrable_of_hasCompactSupport (hasCompactSupport_moll4 heps_pos)
    have h1 : Integrable (fun q => g (p - q) * moll4 eps q) := by
      refine Integrable.mono' (hm_int.norm.const_mul (max M 0))
        ((hg_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume p)).mul
          (contDiff_moll4 eps).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (norm_nonneg _)
    have h2 : Integrable (fun q => phi (p - q) * moll4 eps q) := by
      refine Integrable.mono' (hm_int.norm.const_mul (max Mphi 0))
        ((hphi_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (contDiff_moll4 eps).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hphi_bd _) (norm_nonneg _)
    rw [← integral_sub h1 h2]
    congr 1; ext q; simp [sub_mul]
  have hpt_le (p : E3 × ℝ) :
      (mollify eps g p - g p) ^ 2 ≤
        3 * (mollify eps (g - phi) p) ^ 2 + 3 * (mollify eps phi p - phi p) ^ 2 + 3 * (g p - phi p) ^ 2 := by
    have hsplit : mollify eps g p - g p =
        mollify eps (g - phi) p + (mollify eps phi p - phi p) - (g p - phi p) := by
      rw [← hmoll_lin p]; ring
    rw [hsplit]
    set a := mollify eps (g - phi) p
    set b := mollify eps phi p - phi p
    set c := g p - phi p
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
  have hg_loc : LocallyIntegrable g volume := locallyIntegrable_of_bounded hg_meas ⟨M, hM⟩
  have htotal_int : Integrable (fun p : E3 × ℝ => (mollify eps g p - g p) ^ 2) := by
    have hmeas := (((contDiff_mollify heps_pos hg_loc).continuous.aestronglyMeasurable.sub hg_meas).pow 2)
    refine Integrable.mono'
      (((hmoll_sub_int.const_mul 3).add (hphi_diff_int.const_mul 3)).add (hsub_sq_int.const_mul 3))
      hmeas (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt_le p
  have hsum_int : Integrable (fun p : E3 × ℝ =>
      3 * (mollify eps (g - phi) p) ^ 2 + 3 * (mollify eps phi p - phi p) ^ 2 + 3 * (g p - phi p) ^ 2) :=
    ((hmoll_sub_int.const_mul 3).add (hphi_diff_int.const_mul 3)).add (hsub_sq_int.const_mul 3)
  have hint_le : ∫ p : E3 × ℝ, (mollify eps g p - g p) ^ 2 ≤ 3 * (eta / 12) + 3 * (eta / 12) + 3 * (eta / 12) := by
    have h1 := integral_mono htotal_int hsum_int hpt_le
    have hsum1 : Integrable (fun p => 3 * (mollify eps (g - phi) p) ^ 2 + 3 * (mollify eps phi p - phi p) ^ 2) :=
      (hmoll_sub_int.const_mul 3).add (hphi_diff_int.const_mul 3)
    rw [integral_add hsum1 (hsub_sq_int.const_mul 3),
      integral_add (hmoll_sub_int.const_mul 3) (hphi_diff_int.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at h1
    change ∫ p, (mollify eps (g - phi) p) ^ 2 ≤ ∫ p, (g p - phi p) ^ 2 at hmoll_sub_le
    linarith [hmoll_sub_le, hphi_int_le, hsub_sq_le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p => sq_nonneg _)]
  linarith [hint_le, heta]

-- Weighted L^2 integral convergence: if ∫ (A_n - A)^2 → 0 and w is bounded, then ∫ w A_n^2 → ∫ w A^2

lemma tendsto_integral_weighted_sq {w : E3 × ℝ → ℝ} {A : ℕ → E3 × ℝ → ℝ} {B : E3 × ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w volume)
    (hB_sq : Integrable (fun p => (B p) ^ 2))
    (hA_sq : ∀ n, Integrable (fun p => (A n p) ^ 2))
    (hdiff_sq : ∀ n, Integrable (fun p => (A n p - B p) ^ 2))
    (hw_bd : ∃ Mw : ℝ, 0 ≤ Mw ∧ ∀ p, |w p| ≤ Mw)
    (htend : Tendsto (fun n => ∫ p : E3 × ℝ, (A n p - B p) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p : E3 × ℝ, w p * (A n p) ^ 2) atTop
      (𝓝 (∫ p : E3 × ℝ, w p * (B p) ^ 2)) := by
  obtain ⟨Mw, hMw, hwM⟩ := hw_bd
  have hB_meas : AEStronglyMeasurable (fun p => (B p) ^ 2) volume := hB_sq.aestronglyMeasurable
  have hwB_int : Integrable (fun p => w p * (B p) ^ 2) := by
    refine Integrable.mono' (hB_sq.norm.const_mul Mw) (hw_meas.mul hB_meas)
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hwM p) (norm_nonneg _)
  have hwA_int (n : ℕ) : Integrable (fun p => w p * (A n p) ^ 2) := by
    refine Integrable.mono' ((hA_sq n).norm.const_mul Mw)
      (hw_meas.mul (hA_sq n).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hwM p) (norm_nonneg _)
  rw [Metric.tendsto_atTop]
  intro eta heta
  set IB : ℝ := ∫ p : E3 × ℝ, (B p) ^ 2
  have hIB_nn : 0 ≤ IB := integral_nonneg fun p => sq_nonneg _
  set lam : ℝ := eta / (2 * (Mw + 1) * (IB + 1))
  have hlam_pos : 0 < lam := by positivity
  set C_lam : ℝ := (Mw + 1) * (1 + lam⁻¹)
  have hClam_pos : 0 < C_lam := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (eta / (2 * C_lam)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hdn : ∫ p : E3 × ℝ, (A n p - B p) ^ 2 < eta / (2 * C_lam) := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p => sq_nonneg _)] at this
  have hpt (p : E3 × ℝ) :
      |w p * (A n p) ^ 2 - w p * (B p) ^ 2| ≤
        (Mw + 1) * (1 + lam⁻¹) * (A n p - B p) ^ 2 + (Mw + 1) * lam * (B p) ^ 2 := by
    have h1 : w p * (A n p) ^ 2 - w p * (B p) ^ 2 = w p * ((A n p) ^ 2 - (B p) ^ 2) := by ring
    rw [h1, abs_mul]
    have h2 : |(A n p) ^ 2 - (B p) ^ 2| ≤ (1 + lam⁻¹) * (A n p - B p) ^ 2 + lam * (B p) ^ 2 := by
      have hid : (A n p) ^ 2 - (B p) ^ 2 = (A n p - B p) ^ 2 + 2 * B p * (A n p - B p) := by ring
      rw [hid]
      have htri : |(A n p - B p) ^ 2 + 2 * B p * (A n p - B p)| ≤
          (A n p - B p) ^ 2 + 2 * |B p| * |A n p - B p| := by
        calc |(A n p - B p) ^ 2 + 2 * B p * (A n p - B p)|
            ≤ |(A n p - B p) ^ 2| + |2 * B p * (A n p - B p)| := abs_add_le _ _
          _ = (A n p - B p) ^ 2 + 2 * |B p| * |A n p - B p| := by
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hamgm : 2 * |B p| * |A n p - B p| ≤ lam * (B p) ^ 2 + lam⁻¹ * (A n p - B p) ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt lam * |B p| - (Real.sqrt lam)⁻¹ * |A n p - B p|) ^ 2 := sq_nonneg _
        have hsq1 : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
        have hsq2 : ((Real.sqrt lam)⁻¹) ^ 2 = lam⁻¹ := by rw [inv_pow, hsq1]
        have hmul : Real.sqrt lam * (Real.sqrt lam)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam_pos).ne'
        have hexp : (Real.sqrt lam * |B p| - (Real.sqrt lam)⁻¹ * |A n p - B p|) ^ 2 =
            lam * (B p) ^ 2 - 2 * |B p| * |A n p - B p| + lam⁻¹ * (A n p - B p) ^ 2 := by
          calc (Real.sqrt lam * |B p| - (Real.sqrt lam)⁻¹ * |A n p - B p|) ^ 2
              = (Real.sqrt lam) ^ 2 * |B p| ^ 2 -
                  2 * (Real.sqrt lam * (Real.sqrt lam)⁻¹) * |B p| * |A n p - B p| +
                  ((Real.sqrt lam)⁻¹) ^ 2 * |A n p - B p| ^ 2 := by ring
            _ = lam * (B p) ^ 2 - 2 * |B p| * |A n p - B p| + lam⁻¹ * (A n p - B p) ^ 2 := by
                rw [hsq1, hsq2, hmul, sq_abs, sq_abs]; ring
        linarith only [hsq, hexp]
      linarith
    have hmw : |w p| ≤ Mw + 1 := by linarith [hwM p]
    have hnn : 0 ≤ (1 + lam⁻¹) * (A n p - B p) ^ 2 + lam * (B p) ^ 2 := by positivity
    calc |w p| * |(A n p) ^ 2 - (B p) ^ 2|
        ≤ (Mw + 1) * ((1 + lam⁻¹) * (A n p - B p) ^ 2 + lam * (B p) ^ 2) :=
          mul_le_mul hmw h2 (abs_nonneg _) (by positivity)
      _ = (Mw + 1) * (1 + lam⁻¹) * (A n p - B p) ^ 2 + (Mw + 1) * lam * (B p) ^ 2 := by ring
  rw [Real.dist_eq, ← integral_sub (hwA_int n) hwB_int]
  have hRHS_int : Integrable (fun p : E3 × ℝ =>
      C_lam * (A n p - B p) ^ 2 + (Mw + 1) * lam * (B p) ^ 2) :=
    ((hdiff_sq n).const_mul C_lam).add (hB_sq.const_mul ((Mw + 1) * lam))
  calc |∫ p : E3 × ℝ, (w p * (A n p) ^ 2 - w p * (B p) ^ 2)|
      ≤ ∫ p : E3 × ℝ, |w p * (A n p) ^ 2 - w p * (B p) ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ p : E3 × ℝ, (C_lam * (A n p - B p) ^ 2 + (Mw + 1) * lam * (B p) ^ 2) :=
        integral_mono ((hwA_int n).sub hwB_int).abs hRHS_int hpt
    _ = C_lam * (∫ p : E3 × ℝ, (A n p - B p) ^ 2) + (Mw + 1) * lam * IB := by
        rw [integral_add ((hdiff_sq n).const_mul C_lam) (hB_sq.const_mul _),
          integral_const_mul, integral_const_mul]
    _ < eta / 2 + eta / 2 := by
        have h1 : C_lam * (∫ p : E3 × ℝ, (A n p - B p) ^ 2) < eta / 2 := by
          have := mul_lt_mul_of_pos_left hdn hClam_pos
          have heq : C_lam * (eta / (2 * C_lam)) = eta / 2 := by field_simp [hClam_pos.ne']
          linarith
        have h2 : (Mw + 1) * lam * IB < eta / 2 := by
          have hlt : IB < IB + 1 := by linarith
          have hpos : 0 < (Mw + 1) * lam := by positivity
          have hm := mul_lt_mul_of_pos_left hlt hpos
          have heq : (Mw + 1) * lam * (IB + 1) = eta / 2 := by
            dsimp only [lam]; field_simp [(by positivity : (Mw + 1) ≠ 0), (by positivity : (IB + 1) ≠ 0)]
          linarith
        linarith
    _ = eta := by ring

-- Parabolic C^{2,1} regularity bundle on {x 0 > 0} × (0, L)

structure ParabolicReg (f : E3 × ℝ → ℝ) (L M : ℝ) : Prop where
  hL : 0 < L
  hM : 0 ≤ M
  hcont : ContinuousOn f ({x : E3 | 0 < x 0} ×ˢ Icc 0 L)
  hdiffT : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, DifferentiableAt ℝ (fun s : ℝ => f (x, s)) t
  hcdX : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, ContDiffAt ℝ 2 (fun y : E3 => f (y, t)) x
  hbd_f : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, |f (x, t)| ≤ M
  hbd_dx : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, ∀ i : Fin 3, |dx i f (x, t)| ≤ M
  hbd_dxx : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, ∀ i : Fin 3, |dx i (dx i f) (x, t)| ≤ M
  hbd_dt : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, |dt f (x, t)| ≤ M

-- Global compactly supported C^{2,1} bundle (obtained by multiplying f by a smooth interior cutoff psi)

structure GlobalParabolicReg (f0 : E3 × ℝ → ℝ) (K0 : Set (E3 × ℝ)) (M0 : ℝ) : Prop where
  hK0 : IsCompact K0
  hM0 : 0 ≤ M0
  hcont : Continuous f0
  hsupp : ∀ q ∉ K0, f0 q = 0
  hcs : HasCompactSupport f0
  hcdX : ∀ t : ℝ, ContDiff ℝ 2 (fun x : E3 => f0 (x, t))
  hdiffT : ∀ x : E3, Differentiable ℝ (fun t : ℝ => f0 (x, t))
  hbd_f : ∀ q, |f0 q| ≤ M0
  hbd_dx : ∀ i : Fin 3, ∀ q, |dx i f0 q| ≤ M0
  hbd_dxx : ∀ i : Fin 3, ∀ q, |dx i (dx i f0) q| ≤ M0
  hbd_dt : ∀ q, |dt f0 q| ≤ M0
  hmeas_dx : ∀ i : Fin 3, Measurable (dx i f0)
  hmeas_dxx : ∀ i : Fin 3, Measurable (dx i (dx i f0))
  hmeas_dt : Measurable (dt f0)
  hsupp_dx : ∀ i : Fin 3, ∀ q ∉ K0, dx i f0 q = 0
  hsupp_dxx : ∀ i : Fin 3, ∀ q ∉ K0, dx i (dx i f0) q = 0
  hsupp_dt : ∀ q ∉ K0, dt f0 q = 0

lemma exists_globalParabolicReg_of_parabolicReg {f : E3 × ℝ → ℝ} {L M : ℝ}
    {K : Set (E3 × ℝ)} (hf : ParabolicReg f L M)
    (hK : IsCompact K) (hne : K.Nonempty)
    (hK_sub : K ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L) :
    ∃ (f0 : E3 × ℝ → ℝ) (K0 : Set (E3 × ℝ)) (M0 : ℝ),
      GlobalParabolicReg f0 K0 M0 ∧ ∀ q ∈ K, f0 q = f q := by
  let D : Set (E3 × ℝ) := {x : E3 | 0 < x 0} ×ˢ Ioo 0 L
  have hD_open : IsOpen D := (isOpen_lt continuous_const (projE3 0).continuous).prod isOpen_Ioo
  obtain ⟨p_x, hp_x, hmin_x⟩ := hK.exists_isMinOn hne
    ((projE3 0).continuous.comp continuous_fst).continuousOn
  obtain ⟨p_t, hp_t, hmin_t⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨p_T, hp_T, hmax_T⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3 × ℝ)
  set mx : ℝ := p_x.1 0
  set mt : ℝ := p_t.2
  set Mt : ℝ := p_T.2
  set R1 : ℝ := max (max R mx) 1
  have hmx_pos : 0 < mx := (hK_sub hp_x).1
  have hmt_pos : 0 < mt := (hK_sub hp_t).2.1
  have hMt_lt : Mt < L := (hK_sub hp_T).2.2
  have hmt_le_Mt : mt ≤ Mt := hmin_t hp_T
  have hmx_le_R1 : mx ≤ R1 := (le_max_right R mx).trans (le_max_left _ 1)
  have hR1_pos : 0 < R1 := by linarith [le_max_right (max R mx) 1]
  let psi : E3 × ℝ → ℝ := fun p =>
    cut1 (mx / 4) (mx / 2) (R1 + 1) (R1 + 2) (p.1 0) *
    cut1 (-R1 - 2) (-R1 - 1) (R1 + 1) (R1 + 2) (p.1 1) *
    cut1 (-R1 - 2) (-R1 - 1) (R1 + 1) (R1 + 2) (p.1 2) *
    cut1 (mt / 4) (mt / 2) ((Mt + L) / 2) ((Mt + 3 * L) / 4) p.2
  have hpsi_cd : ContDiff ℝ ∞ psi :=
    ((((contDiff_cut1 _ _ _ _).comp ((projE3 0).contDiff.comp contDiff_fst)).mul
      ((contDiff_cut1 _ _ _ _).comp ((projE3 1).contDiff.comp contDiff_fst))).mul
      ((contDiff_cut1 _ _ _ _).comp ((projE3 2).contDiff.comp contDiff_fst))).mul
      ((contDiff_cut1 _ _ _ _).comp contDiff_snd)
  have hpsi_sub : tsupport psi ⊆ D := by
    let B : Set (E3 × ℝ) :=
      {x : E3 | x 0 ∈ Icc (mx / 4) (R1 + 2) ∧ x 1 ∈ Icc (-R1 - 2) (R1 + 2) ∧
        x 2 ∈ Icc (-R1 - 2) (R1 + 2)} ×ˢ Icc (mt / 4) ((Mt + 3 * L) / 4)
    have hB_closed : IsClosed B := by
      have h0 : IsClosed {x : E3 | x 0 ∈ Icc (mx / 4) (R1 + 2)} :=
        isClosed_Icc.preimage (projE3 0).continuous
      have h1 : IsClosed {x : E3 | x 1 ∈ Icc (-R1 - 2) (R1 + 2)} :=
        isClosed_Icc.preimage (projE3 1).continuous
      have h2 : IsClosed {x : E3 | x 2 ∈ Icc (-R1 - 2) (R1 + 2)} :=
        isClosed_Icc.preimage (projE3 2).continuous
      exact ((h0.inter (h1.inter h2)).prod isClosed_Icc)
    have hB_sub : B ⊆ D := fun p hp => by
      have hx0 : mx / 4 ≤ p.1 0 := hp.1.1.1
      have ht1 : mt / 4 ≤ p.2 := hp.2.1
      have ht2 : p.2 ≤ (Mt + 3 * L) / 4 := hp.2.2
      exact ⟨show 0 < p.1 0 by linarith [hx0, hmx_pos],
        ⟨by linarith [ht1, hmt_pos], by linarith [ht2, hMt_lt]⟩⟩
    refine (closure_minimal (fun p hp => ?_) hB_closed).trans hB_sub
    have h0 : p.1 0 ∈ Icc (mx / 4) (R1 + 2) :=
      tsupport_cut1_subset (by linarith) (by linarith)
        (subset_tsupport (cut1 (mx / 4) (mx / 2) (R1 + 1) (R1 + 2)) fun h => hp (by simp [psi, h]))
    have h1 : p.1 1 ∈ Icc (-R1 - 2) (R1 + 2) :=
      tsupport_cut1_subset (by linarith) (by linarith)
        (subset_tsupport (cut1 (-R1 - 2) (-R1 - 1) (R1 + 1) (R1 + 2)) fun h => hp (by simp [psi, h]))
    have h2 : p.1 2 ∈ Icc (-R1 - 2) (R1 + 2) :=
      tsupport_cut1_subset (by linarith) (by linarith)
        (subset_tsupport (cut1 (-R1 - 2) (-R1 - 1) (R1 + 1) (R1 + 2)) fun h => hp (by simp [psi, h]))
    have ht : p.2 ∈ Icc (mt / 4) ((Mt + 3 * L) / 4) :=
      tsupport_cut1_subset (by linarith) (by linarith)
        (subset_tsupport (cut1 (mt / 4) (mt / 2) ((Mt + L) / 2) ((Mt + 3 * L) / 4)) fun h => hp (by simp [psi, h]))
    exact ⟨⟨h0, h1, h2⟩, ht⟩
  have hpsi_cs : HasCompactSupport psi := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E3) (2 * (R1 + 2))).prod
        (isCompact_Icc (a := mt / 4) (b := (Mt + 3 * L) / 4))) fun p hp => ?_
    have h0 : p.1 0 ∈ Icc (mx / 4) (R1 + 2) := tsupport_cut1_subset (by linarith) (by linarith)
      (subset_tsupport (cut1 (mx / 4) (mx / 2) (R1 + 1) (R1 + 2)) fun h => hp (by simp [psi, h]))
    have h1 : p.1 1 ∈ Icc (-R1 - 2) (R1 + 2) := tsupport_cut1_subset (by linarith) (by linarith)
      (subset_tsupport (cut1 (-R1 - 2) (-R1 - 1) (R1 + 1) (R1 + 2)) fun h => hp (by simp [psi, h]))
    have h2 : p.1 2 ∈ Icc (-R1 - 2) (R1 + 2) := tsupport_cut1_subset (by linarith) (by linarith)
      (subset_tsupport (cut1 (-R1 - 2) (-R1 - 1) (R1 + 1) (R1 + 2)) fun h => hp (by simp [psi, h]))
    have ht : p.2 ∈ Icc (mt / 4) ((Mt + 3 * L) / 4) := tsupport_cut1_subset (by linarith) (by linarith)
      (subset_tsupport (cut1 (mt / 4) (mt / 2) ((Mt + L) / 2) ((Mt + 3 * L) / 4)) fun h => hp (by simp [psi, h]))
    refine ⟨?_, ht⟩
    rw [mem_closedBall, dist_zero_right]
    have hsq : ‖p.1‖ ^ 2 ≤ (2 * (R1 + 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have ha0 : (p.1 0) ^ 2 ≤ (R1 + 2) ^ 2 := by nlinarith [h0.1, h0.2, hmx_pos]
      have ha1 : (p.1 1) ^ 2 ≤ (R1 + 2) ^ 2 := by nlinarith [h1.1, h1.2]
      have ha2 : (p.1 2) ^ 2 ≤ (R1 + 2) ^ 2 := by nlinarith [h2.1, h2.2]
      nlinarith [sq_nonneg (R1 + 2)]
    nlinarith [norm_nonneg p.1]
  have hpsi_one : ∀ p ∈ K, psi p = 1 := fun p hp => by
    have hnorm : ‖p‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hp
    have hcoord (i : Fin 3) : |p.1 i| ≤ R := by
      have h1 : |p.1 i| ≤ ‖p.1‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) p.1 i
      have h2 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      linarith
    have hR_le : R ≤ R1 := (le_max_left R mx).trans (le_max_left _ 1)
    have hx0_ge : mx ≤ p.1 0 := hmin_x hp
    have ht_ge : mt ≤ p.2 := hmin_t hp
    have ht_le : p.2 ≤ Mt := hmax_T hp
    dsimp only [psi]
    rw [cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith) (by linarith [(abs_le.mp (hcoord 0)).2]),
      cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith [(abs_le.mp (hcoord 1)).1])
        (by linarith [(abs_le.mp (hcoord 1)).2]),
      cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith [(abs_le.mp (hcoord 2)).1])
        (by linarith [(abs_le.mp (hcoord 2)).2]),
      cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith) (by linarith)]
    ring
  let f0 : E3 × ℝ → ℝ := fun q => psi q * f q
  have hf0_sub : tsupport f0 ⊆ tsupport psi :=
    closure_minimal (fun q hq => subset_tsupport psi fun h => hq (by simp [f0, h])) isClosed_closure
  have hf0_cs : HasCompactSupport f0 :=
    HasCompactSupport.of_support_subset_isCompact hpsi_cs.isCompact fun q hq =>
      hf0_sub (subset_tsupport _ hq)
  have hf0_cont : Continuous f0 := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q ∈ D
    · have hsub_cl : D ⊆ {x : E3 | 0 < x 0} ×ˢ Icc 0 L := prod_mono Subset.rfl Ioo_subset_Icc_self
      have hf_ca : ContinuousAt f q :=
        (hf.hcont q (hsub_cl hq)).continuousAt (Filter.mem_of_superset (hD_open.mem_nhds hq) hsub_cl)
      exact hpsi_cd.continuous.continuousAt.mul hf_ca
    · exact continuousAt_const.congr
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hq (hpsi_sub (hf0_sub h))).symm
  have hf0_cdX (t : ℝ) : ContDiff ℝ 2 (fun x : E3 => f0 (x, t)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxt : (x, t) ∈ D
    · have hpsiX : ContDiffAt ℝ 2 (fun y : E3 => psi (y, t)) x :=
        ((hpsi_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp
          (contDiff_id.prodMk contDiff_const)).contDiffAt
      exact hpsiX.mul (hf.hcdX x hxt.1 t hxt.2)
    · have hnot : (x, t) ∉ tsupport f0 := fun h => hxt (hpsi_sub (hf0_sub h))
      have hzx : (fun y : E3 => f0 (y, t)) =ᶠ[𝓝 x] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      exact contDiffAt_const.congr_of_eventuallyEq hzx
  have hf0_diffT (x : E3) : Differentiable ℝ (fun t : ℝ => f0 (x, t)) := fun t => by
    by_cases hxt : (x, t) ∈ D
    · exact (differentiableAt_sliceT (hpsi_cd.differentiable (by simp) (x, t))).mul
        (hf.hdiffT x hxt.1 t hxt.2)
    · have hnot : (x, t) ∉ tsupport f0 := fun h => hxt (hpsi_sub (hf0_sub h))
      have hzt : (fun s : ℝ => f0 (x, s)) =ᶠ[𝓝 t] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hnot)
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hzt
  -- Uniform bound B_psi on psi, dx i psi, dx i (dx i psi), dt psi
  have hbd_compact (h : E3 × ℝ → ℝ) (hc : Continuous h) (hcs : HasCompactSupport h) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q : E3 × ℝ, |h q| ≤ B := by
    obtain ⟨B, hB⟩ := hcs.isCompact.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max B 0, le_max_right _ 0, fun q => ?_⟩
    by_cases hq : q ∈ tsupport h
    · have hb := hB q hq; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
    · rw [image_eq_zero_of_notMem_tsupport hq, abs_zero]; exact le_max_right _ 0
  obtain ⟨Bp0, hBp0_nn, hBp0⟩ := hbd_compact psi hpsi_cd.continuous hpsi_cs
  obtain ⟨Bp10, hBp10_nn, hBp10⟩ := hbd_compact (dx 0 psi) (contDiff_dx_infty hpsi_cd 0).continuous (hasCompactSupport_dx hpsi_cs 0)
  obtain ⟨Bp11, hBp11_nn, hBp11⟩ := hbd_compact (dx 1 psi) (contDiff_dx_infty hpsi_cd 1).continuous (hasCompactSupport_dx hpsi_cs 1)
  obtain ⟨Bp12, hBp12_nn, hBp12⟩ := hbd_compact (dx 2 psi) (contDiff_dx_infty hpsi_cd 2).continuous (hasCompactSupport_dx hpsi_cs 2)
  obtain ⟨Bp20, hBp20_nn, hBp20⟩ := hbd_compact (dx 0 (dx 0 psi)) (contDiff_dx_infty (contDiff_dx_infty hpsi_cd 0) 0).continuous (hasCompactSupport_dx (hasCompactSupport_dx hpsi_cs 0) 0)
  obtain ⟨Bp21, hBp21_nn, hBp21⟩ := hbd_compact (dx 1 (dx 1 psi)) (contDiff_dx_infty (contDiff_dx_infty hpsi_cd 1) 1).continuous (hasCompactSupport_dx (hasCompactSupport_dx hpsi_cs 1) 1)
  obtain ⟨Bp22, hBp22_nn, hBp22⟩ := hbd_compact (dx 2 (dx 2 psi)) (contDiff_dx_infty (contDiff_dx_infty hpsi_cd 2) 2).continuous (hasCompactSupport_dx (hasCompactSupport_dx hpsi_cs 2) 2)
  obtain ⟨Bpt, hBpt_nn, hBpt⟩ := hbd_compact (dt psi) (contDiff_dt_infty hpsi_cd).continuous (hasCompactSupport_dt hpsi_cs)
  set Bpsi : ℝ := max (max (max Bp0 Bpt) (max (max Bp10 Bp11) Bp12)) (max (max Bp20 Bp21) Bp22)
  have hBpsi_nn : 0 ≤ Bpsi := le_trans hBp0_nn ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hpsi_le (q : E3 × ℝ) : |psi q| ≤ Bpsi :=
    (hBp0 q).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hdt_psi_le (q : E3 × ℝ) : |dt psi q| ≤ Bpsi :=
    (hBpt q).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hdx_psi_le (i : Fin 3) (q : E3 × ℝ) : |dx i psi q| ≤ Bpsi := by
    fin_cases i
    · exact (hBp10 q).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
    · exact (hBp11 q).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
    · exact (hBp12 q).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hdxx_psi_le (i : Fin 3) (q : E3 × ℝ) : |dx i (dx i psi) q| ≤ Bpsi := by
    fin_cases i
    · exact (hBp20 q).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hBp21 q).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hBp22 q).trans ((le_max_right _ _).trans (le_max_right _ _))
  set M0 : ℝ := 4 * Bpsi * M
  have hM0_nn : 0 ≤ M0 := by have := hf.hM; positivity
  -- Support lemmas for f0, dx i f0, dx i (dx i f0), dt f0
  have hsupp_f0 : ∀ q ∉ tsupport psi, f0 q = 0 := fun q hq =>
    image_eq_zero_of_notMem_tsupport fun h => hq (hf0_sub h)
  have hsupp_dx (i : Fin 3) : ∀ q ∉ tsupport psi, dx i f0 q = 0 := fun q hq => by
    have hzx : (fun x => f0 (x, q.2)) =ᶠ[𝓝 q.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hq (hf0_sub h))
    simp [dx, pderiv, hzx.fderiv_eq]
  have hsupp_dxx (i : Fin 3) : ∀ q ∉ tsupport psi, dx i (dx i f0) q = 0 := fun q hq => by
    have hsub : tsupport (dx i f0) ⊆ tsupport psi :=
      closure_minimal (fun r hr => by by_contra hnr; exact hr (hsupp_dx i r hnr)) isClosed_closure
    have hzx : (fun x => dx i f0 (x, q.2)) =ᶠ[𝓝 q.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hq (hsub h))
    change fderiv ℝ (fun x => dx i f0 (x, q.2)) q.1 (e i) = 0
    rw [hzx.fderiv_eq]; simp
  have hsupp_dt : ∀ q ∉ tsupport psi, dt f0 q = 0 := fun q hq => by
    have hzt : (fun t => f0 (q.1, t)) =ᶠ[𝓝 q.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hq (hf0_sub h))
    simp [dt, hzt.deriv_eq]
  -- Bounds by M0
  have hbd_f : ∀ q, |f0 q| ≤ M0 := fun q => by
    by_cases hq : q ∈ D
    · dsimp only [f0]; rw [abs_mul]
      have h1 := mul_le_mul (hpsi_le q) (hf.hbd_f q.1 hq.1 q.2 hq.2) (abs_nonneg _) hBpsi_nn
      linarith [mul_nonneg hBpsi_nn hf.hM]
    · rw [hsupp_f0 q fun h => hq (hpsi_sub h), abs_zero]; exact hM0_nn
  have hbd_dx (i : Fin 3) (q : E3 × ℝ) : |dx i f0 q| ≤ M0 := by
    by_cases hq : q ∈ D
    · have d1 := differentiableAt_sliceX (hpsi_cd.differentiable (by simp) q)
      have d2 := (hf.hcdX q.1 hq.1 q.2 hq.2).differentiableAt (by simp)
      change |dx i (fun r => psi r * f r) q| ≤ M0
      rw [dx_mul d1 d2]
      have h1 := mul_le_mul (hdx_psi_le i q) (hf.hbd_f q.1 hq.1 q.2 hq.2) (abs_nonneg _) hBpsi_nn
      have h2 := mul_le_mul (hpsi_le q) (hf.hbd_dx q.1 hq.1 q.2 hq.2 i) (abs_nonneg _) hBpsi_nn
      have htri := abs_add_le (dx i psi q * f q) (psi q * dx i f q)
      simp only [abs_mul] at htri
      linarith [mul_nonneg hBpsi_nn hf.hM]
    · rw [hsupp_dx i q fun h => hq (hpsi_sub h), abs_zero]; exact hM0_nn
  have hbd_dxx (i : Fin 3) (q : E3 × ℝ) : |dx i (dx i f0) q| ≤ M0 := by
    by_cases hq : q ∈ D
    · have hOpenX : IsOpen {x : E3 | 0 < x 0} := isOpen_lt continuous_const (projE3 0).continuous
      have hev : (fun x => dx i f0 (x, q.2)) =ᶠ[𝓝 q.1]
          fun x => dx i psi (x, q.2) * f (x, q.2) + psi (x, q.2) * dx i f (x, q.2) :=
        (hOpenX.eventually_mem hq.1).mono fun x hx =>
          dx_mul (differentiableAt_sliceX (hpsi_cd.differentiable (by simp) (x, q.2)))
            ((hf.hcdX x hx q.2 hq.2).differentiableAt (by simp)) i
      have hcongr : dx i (dx i f0) q = dx i (fun r => dx i psi r * f r + psi r * dx i f r) q :=
        congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) hev.fderiv_eq
      have dp0 := differentiableAt_sliceX (hpsi_cd.differentiable (by simp) q)
      have dp1 := differentiableAt_sliceX ((contDiff_dx_infty hpsi_cd i).differentiable (by simp) q)
      have df0 := (hf.hcdX q.1 hq.1 q.2 hq.2).differentiableAt (by simp)
      have df1 : DifferentiableAt ℝ (fun x => dx i f (x, q.2)) q.1 := by
        have hfd1 := (hf.hcdX q.1 hq.1 q.2 hq.2).fderiv_right (m := 1) (by norm_num)
        exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt.comp q.1
          (hfd1.differentiableAt (by simp)))
      rw [hcongr, dx_add (dp1.mul df0) (dp0.mul df1), dx_mul dp1 df0, dx_mul dp0 df1]
      have ha := mul_le_mul (hdxx_psi_le i q) (hf.hbd_f q.1 hq.1 q.2 hq.2) (abs_nonneg _) hBpsi_nn
      have hb := mul_le_mul (hdx_psi_le i q) (hf.hbd_dx q.1 hq.1 q.2 hq.2 i) (abs_nonneg _) hBpsi_nn
      have hc := mul_le_mul (hpsi_le q) (hf.hbd_dxx q.1 hq.1 q.2 hq.2 i) (abs_nonneg _) hBpsi_nn
      have htri1 := abs_add_le (dx i (dx i psi) q * f q + dx i psi q * dx i f q)
        (dx i psi q * dx i f q + psi q * dx i (dx i f) q)
      have htri2 := abs_add_le (dx i (dx i psi) q * f q) (dx i psi q * dx i f q)
      have htri3 := abs_add_le (dx i psi q * dx i f q) (psi q * dx i (dx i f) q)
      simp only [abs_mul] at htri2 htri3
      linarith [mul_nonneg hBpsi_nn hf.hM]
    · rw [hsupp_dxx i q fun h => hq (hpsi_sub h), abs_zero]; exact hM0_nn
  have hbd_dt (q : E3 × ℝ) : |dt f0 q| ≤ M0 := by
    by_cases hq : q ∈ D
    · have d1 := differentiableAt_sliceT (hpsi_cd.differentiable (by simp) q)
      have d2 := hf.hdiffT q.1 hq.1 q.2 hq.2
      change |dt (fun r => psi r * f r) q| ≤ M0
      rw [dt_mul d1 d2]
      have h1 := mul_le_mul (hdt_psi_le q) (hf.hbd_f q.1 hq.1 q.2 hq.2) (abs_nonneg _) hBpsi_nn
      have h2 := mul_le_mul (hpsi_le q) (hf.hbd_dt q.1 hq.1 q.2 hq.2) (abs_nonneg _) hBpsi_nn
      have htri := abs_add_le (dt psi q * f q) (psi q * dt f q)
      simp only [abs_mul] at htri
      linarith [mul_nonneg hBpsi_nn hf.hM]
    · rw [hsupp_dt q fun h => hq (hpsi_sub h), abs_zero]; exact hM0_nn
  -- Measurability via difference quotients
  have hpos_seq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun n => ne_of_gt (by positivity)⟩
  have hmeas_dx (i : Fin 3) : Measurable (dx i f0) := by
    have h1 : ∀ q : E3 × ℝ, Tendsto (fun n : ℕ =>
        ((n : ℝ) + 1) * (f0 (q.1 + ((n : ℝ) + 1)⁻¹ • e i, q.2) - f0 q)) atTop (𝓝 (dx i f0 q)) := by
      intro q
      have hline : HasDerivAt (fun s : ℝ => q.1 + s • e i) (e i) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) q.1).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (e i))
        exact h.congr_deriv (by simp)
      have hfx : HasFDerivAt (fun x : E3 => f0 (x, q.2))
          (fderiv ℝ (fun x : E3 => f0 (x, q.2)) q.1) (q.1 + (0 : ℝ) • e i) := by
        simpa only [zero_smul, add_zero] using ((hf0_cdX q.2).differentiable (by simp) q.1).hasFDerivAt
      have hdiff : HasDerivAt (fun s : ℝ => f0 (q.1 + s • e i, q.2)) (dx i f0 q) 0 := by
        change HasDerivAt ((fun x : E3 => f0 (x, q.2)) ∘ fun s : ℝ => q.1 + s • e i)
          ((fderiv ℝ (fun x : E3 => f0 (x, q.2)) q.1) (e i)) 0
        exact hfx.comp_hasDerivAt 0 hline
      refine ((hasDerivAt_iff_tendsto_slope.mp hdiff).comp hpos_seq).congr fun n => ?_
      simp [slope, vsub_eq_sub, smul_eq_mul, inv_inv]
    refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr h1)
    have hc1 : Continuous (fun q : E3 × ℝ => f0 (q.1 + ((n : ℝ) + 1)⁻¹ • e i, q.2)) :=
      hf0_cont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    exact (continuous_const.mul (hc1.sub hf0_cont)).measurable
  have hmeas_dxx (i : Fin 3) : Measurable (dx i (dx i f0)) := by
    have h1 : ∀ q : E3 × ℝ, Tendsto (fun n : ℕ =>
        ((n : ℝ) + 1) * (dx i f0 (q.1 + ((n : ℝ) + 1)⁻¹ • e i, q.2) - dx i f0 q))
        atTop (𝓝 (dx i (dx i f0) q)) := by
      intro q
      have hcd1 : ContDiff ℝ 1 (fun x : E3 => dx i f0 (x, q.2)) := by
        have hfd := (hf0_cdX q.2).fderiv_right (m := 1) (by norm_num)
        exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hfd
      have hline : HasDerivAt (fun s : ℝ => q.1 + s • e i) (e i) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) q.1).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (e i))
        exact h.congr_deriv (by simp)
      have hfx : HasFDerivAt (fun x : E3 => dx i f0 (x, q.2))
          (fderiv ℝ (fun x : E3 => dx i f0 (x, q.2)) q.1) (q.1 + (0 : ℝ) • e i) := by
        simpa only [zero_smul, add_zero] using (hcd1.differentiable (by simp) q.1).hasFDerivAt
      have hdiff : HasDerivAt (fun s : ℝ => dx i f0 (q.1 + s • e i, q.2)) (dx i (dx i f0) q) 0 := by
        change HasDerivAt ((fun x : E3 => dx i f0 (x, q.2)) ∘ fun s : ℝ => q.1 + s • e i)
          ((fderiv ℝ (fun x : E3 => dx i f0 (x, q.2)) q.1) (e i)) 0
        exact hfx.comp_hasDerivAt 0 hline
      refine ((hasDerivAt_iff_tendsto_slope.mp hdiff).comp hpos_seq).congr fun n => ?_
      simp [slope, vsub_eq_sub, smul_eq_mul, inv_inv]
    refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr h1)
    have hm1 : Measurable (fun q : E3 × ℝ => dx i f0 (q.1 + ((n : ℝ) + 1)⁻¹ • e i, q.2)) :=
      (hmeas_dx i).comp ((continuous_fst.add continuous_const).prodMk continuous_snd).measurable
    exact measurable_const.mul (hm1.sub (hmeas_dx i))
  have hmeas_dt : Measurable (dt f0) :=
    measurable_deriv_with_param (f := fun x t => f0 (x, t)) hf0_cont
  exact ⟨f0, tsupport psi, M0,
    ⟨hpsi_cs.isCompact, hM0_nn, hf0_cont, hsupp_f0, hf0_cs, hf0_cdX, hf0_diffT,
      hbd_f, hbd_dx, hbd_dxx, hbd_dt, hmeas_dx, hmeas_dxx, hmeas_dt, hsupp_dx, hsupp_dxx, hsupp_dt⟩,
    fun q hq => by dsimp only [f0]; rw [hpsi_one q hq, one_mul]⟩

-- Shared helpers for bounded measurable functions supported in a compact set

lemma integrable_sq_of_bounded_compact {h : E3 × ℝ → ℝ} {K : Set (E3 × ℝ)} {B : ℝ}
    (hK : IsCompact K) (hB : 0 ≤ B) (hm : AEStronglyMeasurable h volume)
    (hbd : ∀ p, |h p| ≤ B) (hsp : ∀ p ∉ K, h p = 0) :
    Integrable (fun p => (h p) ^ 2) := by
  refine Integrable.mono'
    ((integrableOn_const (C := B ^ 2) (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet)
    (hm.pow 2) (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd p) 2
  · rw [indicator_of_notMem hp, hsp p hp, zero_pow (by norm_num), norm_zero]

lemma integrable_of_bounded_compact {h : E3 × ℝ → ℝ} {K : Set (E3 × ℝ)} {B : ℝ}
    (hK : IsCompact K) (hm : AEStronglyMeasurable h volume)
    (hbd : ∀ p, |h p| ≤ B) (hsp : ∀ p ∉ K, h p = 0) :
    Integrable h := by
  refine Integrable.mono'
    ((integrableOn_const (C := max B 0) (hs := hK.measure_lt_top.ne)).integrable_indicator hK.measurableSet)
    hm (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact (hbd p).trans (le_max_left _ 0)
  · rw [indicator_of_notMem hp, hsp p hp, norm_zero]

lemma integrable_mollify_sub_sq {h : E3 × ℝ → ℝ} {K : Set (E3 × ℝ)} {B eps : ℝ}
    (heps : 0 < eps) (hK : IsCompact K) (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable h volume) (hbd : ∀ p, |h p| ≤ B) (hsp : ∀ p ∉ K, h p = 0) :
    Integrable (fun p => (mollify eps h p - h p) ^ 2) := by
  have h2 := integrable_sq_of_bounded_compact hK hB hm hbd hsp
  have ⟨h1, _⟩ := integral_sq_mollify_le heps hm ⟨B, hbd⟩ h2
  have hloc := locallyIntegrable_of_bounded hm ⟨B, hbd⟩
  refine Integrable.mono' ((h1.const_mul 2).add (h2.const_mul 2))
    (((contDiff_mollify heps hloc).continuous.aestronglyMeasurable.sub hm).pow 2)
    (Eventually.of_forall fun p => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (mollify eps h p + h p)]

lemma GlobalParabolicReg.dx_mollify {f0 : E3 × ℝ → ℝ} {K0 : Set (E3 × ℝ)} {M0 eps : ℝ}
    (hf : GlobalParabolicReg f0 K0 M0) (heps : 0 < eps) (i : Fin 3) :
    dx i (mollify eps f0) = mollify eps (dx i f0) := by
  ext q
  exact dx_mollify_comm heps hf.hcont.locallyIntegrable hf.hcs
    (fun t => (hf.hcdX t).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) i
    (integrable_of_bounded_compact hf.hK0 (hf.hmeas_dx i).aestronglyMeasurable (hf.hbd_dx i) (hf.hsupp_dx i)) q

lemma GlobalParabolicReg.dxx_mollify {f0 : E3 × ℝ → ℝ} {K0 : Set (E3 × ℝ)} {M0 eps : ℝ}
    (hf : GlobalParabolicReg f0 K0 M0) (heps : 0 < eps) (i : Fin 3) :
    dx i (dx i (mollify eps f0)) = mollify eps (dx i (dx i f0)) := by
  rw [hf.dx_mollify heps i]
  ext q
  have hcd1 (t : ℝ) : ContDiff ℝ 1 (fun x : E3 => dx i f0 (x, t)) := by
    have hfd := (hf.hcdX t).fderiv_right (m := 1) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hfd
  have hdx_int := integrable_of_bounded_compact hf.hK0 (hf.hmeas_dx i).aestronglyMeasurable
    (hf.hbd_dx i) (hf.hsupp_dx i)
  have hdxx_int := integrable_of_bounded_compact hf.hK0 (hf.hmeas_dxx i).aestronglyMeasurable
    (hf.hbd_dxx i) (hf.hsupp_dxx i)
  exact dx_mollify_comm heps hdx_int.locallyIntegrable (hasCompactSupport_dx hf.hcs i) hcd1 i hdxx_int q

lemma GlobalParabolicReg.dt_mollify {f0 : E3 × ℝ → ℝ} {K0 : Set (E3 × ℝ)} {M0 eps : ℝ}
    (hf : GlobalParabolicReg f0 K0 M0) (heps : 0 < eps) :
    dt (mollify eps f0) = mollify eps (dt f0) := by
  ext q
  exact dt_mollify_comm heps hf.hcont hf.hcs hf.hdiffT ⟨M0, hf.hbd_dt⟩ q

-- Step A: Convergence of ∫ wU * (chi * fn)^2

lemma tendsto_mollify_U {f0 chi wU : E3 × ℝ → ℝ} {K0 : Set (E3 × ℝ)} {M0 : ℝ}
    (hf : GlobalParabolicReg f0 K0 M0)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hwU_cont : ContinuousOn wU (tsupport chi)) :
    (∀ n : ℕ, Integrable (fun p => wU p * (chi p * mollify ((n : ℝ) + 1)⁻¹ f0 p) ^ 2)) ∧
    Integrable (fun p => wU p * (chi p * f0 p) ^ 2) ∧
    Tendsto (fun n : ℕ => ∫ p, wU p * (chi p * mollify ((n : ℝ) + 1)⁻¹ f0 p) ^ 2) atTop
      (𝓝 (∫ p, wU p * (chi p * f0 p) ^ 2)) := by
  have hK := hchi_cs.isCompact
  let fn : ℕ → E3 × ℝ → ℝ := fun n => mollify ((n : ℝ) + 1)⁻¹ f0
  let gn : ℕ → E3 × ℝ → ℝ := fun n p => chi p * fn n p
  have heps_pos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hfn_cd (n : ℕ) : ContDiff ℝ ∞ (fn n) := contDiff_mollify (heps_pos n) hf.hcont.locallyIntegrable
  have hgn_cd (n : ℕ) : ContDiff ℝ ∞ (gn n) := hchi_cd.mul (hfn_cd n)
  obtain ⟨Bchi0, hBchi0⟩ := hK.exists_bound_of_continuousOn hchi_cd.continuous.continuousOn
  set Bchi : ℝ := max Bchi0 0
  have hBchi : 0 ≤ Bchi := le_max_right _ 0
  have hchi_le (p : E3 × ℝ) (hp : p ∈ tsupport chi) : |chi p| ≤ Bchi := by
    have hb := hBchi0 p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
  obtain ⟨Bw0, hBw0⟩ := hK.exists_bound_of_continuousOn hwU_cont
  set Bw : ℝ := max Bw0 0
  have hBw : 0 ≤ Bw := le_max_right _ 0
  let wUc := (tsupport chi).indicator wU
  have hw_meas : AEStronglyMeasurable wUc volume :=
    (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr (hwU_cont.aestronglyMeasurable hK.measurableSet)
  have hw_bd (p : E3 × ℝ) : |wUc p| ≤ Bw := by
    dsimp only [wUc]
    by_cases hp : p ∈ tsupport chi
    · rw [indicator_of_mem hp]; have hb := hBw0 p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
    · rw [indicator_of_notMem hp, abs_zero]; exact hBw
  have hB_sq : Integrable (fun p => (chi p * f0 p) ^ 2) :=
    integrable_sq_of_bounded_compact hK (mul_nonneg hBchi hf.hM0)
      (hchi_cd.continuous.mul hf.hcont).aestronglyMeasurable
      (fun p => by
        by_cases hp : p ∈ tsupport chi
        · rw [abs_mul]; exact mul_le_mul (hchi_le p hp) (hf.hbd_f p) (abs_nonneg _) hBchi
        · rw [image_eq_zero_of_notMem_tsupport hp, zero_mul, abs_zero]; exact mul_nonneg hBchi hf.hM0)
      (fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, zero_mul])
  have hA_sq (n : ℕ) : Integrable (fun p => (gn n p) ^ 2) :=
    ((hgn_cd n).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun p hp => by
        by_contra hnot; exact hp (by simp [gn, image_eq_zero_of_notMem_tsupport hnot]))
  have hdiff_sq (n : ℕ) : Integrable (fun p => (gn n p - chi p * f0 p) ^ 2) :=
    (((hgn_cd n).continuous.sub (hchi_cd.continuous.mul hf.hcont)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun p hp => by
        by_contra hnot; exact hp (by simp [gn, image_eq_zero_of_notMem_tsupport hnot]))
  have hwA_int (n : ℕ) : Integrable (fun p => wU p * (gn n p) ^ 2) := by
    have h1 : Integrable (fun p => wUc p * (gn n p) ^ 2) := by
      refine Integrable.mono' ((hA_sq n).norm.const_mul Bw) (hw_meas.mul (hA_sq n).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hw_bd p) (norm_nonneg _)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wUc, indicator_of_mem hp]
    · simp [gn, image_eq_zero_of_notMem_tsupport hp]
  have hwB_int : Integrable (fun p => wU p * (chi p * f0 p) ^ 2) := by
    have h1 : Integrable (fun p => wUc p * (chi p * f0 p) ^ 2) := by
      refine Integrable.mono' (hB_sq.norm.const_mul Bw) (hw_meas.mul hB_sq.aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hw_bd p) (norm_nonneg _)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wUc, indicator_of_mem hp]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  refine ⟨hwA_int, hwB_int, ?_⟩
  have heq_n (n : ℕ) : ∫ p, wU p * (gn n p) ^ 2 = ∫ p, wUc p * (gn n p) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wUc, indicator_of_mem hp]
    · simp [gn, image_eq_zero_of_notMem_tsupport hp]
  have heq_0 : ∫ p, wU p * (chi p * f0 p) ^ 2 = ∫ p, wUc p * (chi p * f0 p) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wUc, indicator_of_mem hp]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  change Tendsto (fun n => ∫ p, wU p * (gn n p) ^ 2) atTop (𝓝 (∫ p, wU p * (chi p * f0 p) ^ 2))
  simp_rw [heq_n, heq_0]
  have ht_f0 := tendsto_integral_sq_mollify_sub hf.hcont.aestronglyMeasurable ⟨M0, hf.hbd_f⟩
    ⟨K0, hf.hK0, hf.hsupp⟩
  have hd_tend : Tendsto (fun n => ∫ p, (gn n p - chi p * f0 p) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) (fun n => ?_)
      (by simpa using ht_f0.const_mul (Bchi ^ 2))
    have hf_sub := integrable_mollify_sub_sq (heps_pos n) hf.hK0 hf.hM0
      hf.hcont.aestronglyMeasurable hf.hbd_f hf.hsupp
    rw [← integral_const_mul]
    refine integral_mono (hdiff_sq n) (hf_sub.const_mul (Bchi ^ 2)) fun p => ?_
    by_cases hp : p ∈ tsupport chi
    · have heq : gn n p - chi p * f0 p = chi p * (fn n p - f0 p) := by dsimp only [gn]; ring
      rw [heq, mul_pow]
      have hc2 : (chi p) ^ 2 ≤ Bchi ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hchi_le p hp) 2
      exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
    · rw [show gn n p = 0 by simp [gn, image_eq_zero_of_notMem_tsupport hp],
        image_eq_zero_of_notMem_tsupport hp]
      simp only [zero_mul, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  exact tendsto_integral_weighted_sq hw_meas hB_sq hA_sq hdiff_sq ⟨Bw, hBw, hw_bd⟩ hd_tend

-- Step B: Convergence of ∫ wG * (dx i (chi * fn))^2

lemma tendsto_mollify_G {f0 chi wG : E3 × ℝ → ℝ} {K0 : Set (E3 × ℝ)} {M0 : ℝ}
    (hf : GlobalParabolicReg f0 K0 M0)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hwG_cont : ContinuousOn wG (tsupport chi)) (i : Fin 3) :
    (∀ n : ℕ, Integrable (fun p => wG p * (dx i (fun q => chi q * mollify ((n : ℝ) + 1)⁻¹ f0 q) p) ^ 2)) ∧
    Integrable (fun p => wG p * (dx i (fun q => chi q * f0 q) p) ^ 2) ∧
    Tendsto (fun n : ℕ => ∫ p, wG p * (dx i (fun q => chi q * mollify ((n : ℝ) + 1)⁻¹ f0 q) p) ^ 2) atTop
      (𝓝 (∫ p, wG p * (dx i (fun q => chi q * f0 q) p) ^ 2)) := by
  have hK := hchi_cs.isCompact
  let fn : ℕ → E3 × ℝ → ℝ := fun n => mollify ((n : ℝ) + 1)⁻¹ f0
  let gn : ℕ → E3 × ℝ → ℝ := fun n p => chi p * fn n p
  have heps_pos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hfn_cd (n : ℕ) : ContDiff ℝ ∞ (fn n) := contDiff_mollify (heps_pos n) hf.hcont.locallyIntegrable
  have hgn_cd (n : ℕ) : ContDiff ℝ ∞ (gn n) := hchi_cd.mul (hfn_cd n)
  have hdx_fn (n : ℕ) : dx i (fn n) = mollify ((n : ℝ) + 1)⁻¹ (dx i f0) := hf.dx_mollify (heps_pos n) i
  have hdx_gn (n : ℕ) (p : E3 × ℝ) :
      dx i (gn n) p = dx i chi p * fn n p + chi p * dx i (fn n) p :=
    dx_mul (differentiableAt_sliceX (hchi_cd.differentiable (by simp) p))
      (differentiableAt_sliceX ((hfn_cd n).differentiable (by simp) p)) i
  have hdx_cf (p : E3 × ℝ) :
      dx i (fun q => chi q * f0 q) p = dx i chi p * f0 p + chi p * dx i f0 p :=
    dx_mul (differentiableAt_sliceX (hchi_cd.differentiable (by simp) p))
      ((hf.hcdX p.2).differentiable (by simp) p.1) i
  have hdx_chi_zero (p : E3 × ℝ) (hp : p ∉ tsupport chi) : dx i chi p = 0 := by
    have hzx : (fun x => chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dx, pderiv, hzx.fderiv_eq]
  obtain ⟨Bchi0, hBchi0⟩ := hK.exists_bound_of_continuousOn hchi_cd.continuous.continuousOn
  set Bchi : ℝ := max Bchi0 0
  have hBchi : 0 ≤ Bchi := le_max_right _ 0
  have hchi_le (p : E3 × ℝ) (hp : p ∈ tsupport chi) : |chi p| ≤ Bchi := by
    have hb := hBchi0 p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
  obtain ⟨Bdxc0, hBdxc0⟩ := hK.exists_bound_of_continuousOn (contDiff_dx_infty hchi_cd i).continuous.continuousOn
  set Bdxc : ℝ := max Bdxc0 0
  have hBdxc : 0 ≤ Bdxc := le_max_right _ 0
  have hdxc_le (p : E3 × ℝ) (hp : p ∈ tsupport chi) : |dx i chi p| ≤ Bdxc := by
    have hb := hBdxc0 p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
  obtain ⟨Bw0, hBw0⟩ := hK.exists_bound_of_continuousOn hwG_cont
  set Bw : ℝ := max Bw0 0
  have hBw : 0 ≤ Bw := le_max_right _ 0
  let wGc := (tsupport chi).indicator wG
  have hw_meas : AEStronglyMeasurable wGc volume :=
    (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr (hwG_cont.aestronglyMeasurable hK.measurableSet)
  have hw_bd (p : E3 × ℝ) : |wGc p| ≤ Bw := by
    dsimp only [wGc]
    by_cases hp : p ∈ tsupport chi
    · rw [indicator_of_mem hp]; have hb := hBw0 p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
    · rw [indicator_of_notMem hp, abs_zero]; exact hBw
  have hB_meas : AEStronglyMeasurable (dx i (fun q => chi q * f0 q)) volume := by
    rw [show dx i (fun q => chi q * f0 q) = fun q => dx i chi q * f0 q + chi q * dx i f0 q from funext hdx_cf]
    exact ((contDiff_dx_infty hchi_cd i).continuous.mul hf.hcont).aestronglyMeasurable.add
      (hchi_cd.continuous.aestronglyMeasurable.mul (hf.hmeas_dx i).aestronglyMeasurable)
  have hB_sq : Integrable (fun p => (dx i (fun q => chi q * f0 q) p) ^ 2) :=
    integrable_sq_of_bounded_compact hK (add_nonneg (mul_nonneg hBdxc hf.hM0) (mul_nonneg hBchi hf.hM0))
      hB_meas
      (fun p => by
        rw [hdx_cf p]
        by_cases hp : p ∈ tsupport chi
        · have htri := abs_add_le (dx i chi p * f0 p) (chi p * dx i f0 p)
          simp only [abs_mul] at htri
          have h1 := mul_le_mul (hdxc_le p hp) (hf.hbd_f p) (abs_nonneg _) hBdxc
          have h2 := mul_le_mul (hchi_le p hp) (hf.hbd_dx i p) (abs_nonneg _) hBchi
          linarith
        · rw [image_eq_zero_of_notMem_tsupport hp, hdx_chi_zero p hp]
          simp only [zero_mul, add_zero, abs_zero]
          exact add_nonneg (mul_nonneg hBdxc hf.hM0) (mul_nonneg hBchi hf.hM0))
      (fun p hp => by rw [hdx_cf p, image_eq_zero_of_notMem_tsupport hp, hdx_chi_zero p hp]; ring)
  have hA_sq (n : ℕ) : Integrable (fun p => (dx i (gn n) p) ^ 2) :=
    ((contDiff_dx_infty (hgn_cd n) i).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun p hp => by
        by_contra hnot
        have h0 : dx i (gn n) p = 0 := by
          rw [hdx_gn n p, image_eq_zero_of_notMem_tsupport hnot, hdx_chi_zero p hnot]; ring
        exact hp (by change (dx i (gn n) p) ^ 2 ≠ 0 at hp; simp [h0]))
  have hdiff_sq (n : ℕ) : Integrable (fun p => (dx i (gn n) p - dx i (fun q => chi q * f0 q) p) ^ 2) := by
    refine Integrable.mono' (((hA_sq n).const_mul 2).add (hB_sq.const_mul 2))
      (((contDiff_dx_infty (hgn_cd n) i).continuous.aestronglyMeasurable.sub hB_meas).pow 2)
      (Eventually.of_forall fun p => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (dx i (gn n) p + dx i (fun q => chi q * f0 q) p)]
  have hwA_int (n : ℕ) : Integrable (fun p => wG p * (dx i (gn n) p) ^ 2) := by
    have h1 : Integrable (fun p => wGc p * (dx i (gn n) p) ^ 2) := by
      refine Integrable.mono' ((hA_sq n).norm.const_mul Bw) (hw_meas.mul (hA_sq n).aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hw_bd p) (norm_nonneg _)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wGc, indicator_of_mem hp]
    · rw [hdx_gn n p, image_eq_zero_of_notMem_tsupport hp, hdx_chi_zero p hp]; simp
  have hwB_int : Integrable (fun p => wG p * (dx i (fun q => chi q * f0 q) p) ^ 2) := by
    have h1 : Integrable (fun p => wGc p * (dx i (fun q => chi q * f0 q) p) ^ 2) := by
      refine Integrable.mono' (hB_sq.norm.const_mul Bw) (hw_meas.mul hB_sq.aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hw_bd p) (norm_nonneg _)
    refine h1.congr (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wGc, indicator_of_mem hp]
    · rw [hdx_cf p, image_eq_zero_of_notMem_tsupport hp, hdx_chi_zero p hp]; simp
  refine ⟨hwA_int, hwB_int, ?_⟩
  have heq_n (n : ℕ) : ∫ p, wG p * (dx i (gn n) p) ^ 2 = ∫ p, wGc p * (dx i (gn n) p) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wGc, indicator_of_mem hp]
    · rw [hdx_gn n p, image_eq_zero_of_notMem_tsupport hp, hdx_chi_zero p hp]; simp
  have heq_0 : ∫ p, wG p * (dx i (fun q => chi q * f0 q) p) ^ 2 =
      ∫ p, wGc p * (dx i (fun q => chi q * f0 q) p) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wGc, indicator_of_mem hp]
    · rw [hdx_cf p, image_eq_zero_of_notMem_tsupport hp, hdx_chi_zero p hp]; simp
  change Tendsto (fun n => ∫ p, wG p * (dx i (gn n) p) ^ 2) atTop
    (𝓝 (∫ p, wG p * (dx i (fun q => chi q * f0 q) p) ^ 2))
  simp_rw [heq_n, heq_0]
  have ht_f0 := tendsto_integral_sq_mollify_sub hf.hcont.aestronglyMeasurable ⟨M0, hf.hbd_f⟩
    ⟨K0, hf.hK0, hf.hsupp⟩
  have ht_dx : Tendsto (fun n => ∫ p, (dx i (fn n) p - dx i f0 p) ^ 2) atTop (𝓝 0) := by
    simp_rw [hdx_fn]
    exact tendsto_integral_sq_mollify_sub (hf.hmeas_dx i).aestronglyMeasurable ⟨M0, hf.hbd_dx i⟩
      ⟨K0, hf.hK0, hf.hsupp_dx i⟩
  have hd_tend :
      Tendsto (fun n => ∫ p, (dx i (gn n) p - dx i (fun q => chi q * f0 q) p) ^ 2) atTop (𝓝 0) := by
    have htop : Tendsto (fun n =>
        (2 * Bdxc ^ 2) * (∫ p, (fn n p - f0 p) ^ 2) +
        (2 * Bchi ^ 2) * (∫ p, (dx i (fn n) p - dx i f0 p) ^ 2)) atTop (𝓝 0) := by
      simpa using (ht_f0.const_mul (2 * Bdxc ^ 2)).add (ht_dx.const_mul (2 * Bchi ^ 2))
    refine squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) (fun n => ?_) htop
    have hf_sub := integrable_mollify_sub_sq (heps_pos n) hf.hK0 hf.hM0
      hf.hcont.aestronglyMeasurable hf.hbd_f hf.hsupp
    have hdx_sub : Integrable (fun p => (dx i (fn n) p - dx i f0 p) ^ 2) := by
      simpa [hdx_fn] using integrable_mollify_sub_sq (heps_pos n) hf.hK0 hf.hM0
        (hf.hmeas_dx i).aestronglyMeasurable (hf.hbd_dx i) (hf.hsupp_dx i)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf_sub.const_mul (2 * Bdxc ^ 2)) (hdx_sub.const_mul (2 * Bchi ^ 2))]
    refine integral_mono (hdiff_sq n)
      ((hf_sub.const_mul (2 * Bdxc ^ 2)).add (hdx_sub.const_mul (2 * Bchi ^ 2))) fun p => ?_
    by_cases hp : p ∈ tsupport chi
    · have heq : dx i (gn n) p - dx i (fun q => chi q * f0 q) p =
          dx i chi p * (fn n p - f0 p) + chi p * (dx i (fn n) p - dx i f0 p) := by
        rw [hdx_gn n p, hdx_cf p]; ring
      rw [heq]
      have hsq1 : (dx i chi p) ^ 2 ≤ Bdxc ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdxc_le p hp) 2
      have hsq2 : (chi p) ^ 2 ≤ Bchi ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hchi_le p hp) 2
      have ha := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg (fn n p - f0 p))
      have hb := mul_le_mul_of_nonneg_right hsq2 (sq_nonneg (dx i (fn n) p - dx i f0 p))
      nlinarith [sq_nonneg (dx i chi p * (fn n p - f0 p) - chi p * (dx i (fn n) p - dx i f0 p))]
    · rw [hdx_gn n p, hdx_cf p, image_eq_zero_of_notMem_tsupport hp, hdx_chi_zero p hp]
      simp only [zero_mul, add_zero, sub_self, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  exact tendsto_integral_weighted_sq hw_meas hB_sq hA_sq hdiff_sq ⟨Bw, hBw, hw_bd⟩ hd_tend

-- Step C: Convergence of ∫ wR * (dt (chi * fn) + lapX (chi * fn))^2

lemma tendsto_mollify_R {f0 chi wR : E3 × ℝ → ℝ} {K0 : Set (E3 × ℝ)} {M0 : ℝ}
    (hf : GlobalParabolicReg f0 K0 M0)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hwR_cont : ContinuousOn wR (tsupport chi)) :
    Tendsto (fun n : ℕ =>
      ∫ p, wR p * (dt (fun q => chi q * mollify ((n : ℝ) + 1)⁻¹ f0 q) p +
        lapX (fun q => chi q * mollify ((n : ℝ) + 1)⁻¹ f0 q) p) ^ 2) atTop
      (𝓝 (∫ p, wR p * (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) ^ 2)) := by
  have hK := hchi_cs.isCompact
  let fn : ℕ → E3 × ℝ → ℝ := fun n => mollify ((n : ℝ) + 1)⁻¹ f0
  let gn : ℕ → E3 × ℝ → ℝ := fun n p => chi p * fn n p
  have heps_pos (n : ℕ) : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hfn_cd (n : ℕ) : ContDiff ℝ ∞ (fn n) := contDiff_mollify (heps_pos n) hf.hcont.locallyIntegrable
  have hgn_cd (n : ℕ) : ContDiff ℝ ∞ (gn n) := hchi_cd.mul (hfn_cd n)
  have hfn_cdX (n : ℕ) (t : ℝ) : ContDiff ℝ 2 (fun x => fn n (x, t)) :=
    ((hfn_cd n).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).comp
      (contDiff_id.prodMk contDiff_const)
  have hdx_fn (n : ℕ) (i : Fin 3) : dx i (fn n) = mollify ((n : ℝ) + 1)⁻¹ (dx i f0) := hf.dx_mollify (heps_pos n) i
  have hdxx_fn (n : ℕ) (i : Fin 3) : dx i (dx i (fn n)) = mollify ((n : ℝ) + 1)⁻¹ (dx i (dx i f0)) := hf.dxx_mollify (heps_pos n) i
  have hdt_fn (n : ℕ) : dt (fn n) = mollify ((n : ℝ) + 1)⁻¹ (dt f0) := hf.dt_mollify (heps_pos n)
  have hdt_gn (n : ℕ) (p : E3 × ℝ) : dt (gn n) p = dt chi p * fn n p + chi p * dt (fn n) p :=
    dt_mul (differentiableAt_sliceT (hchi_cd.differentiable (by simp) p))
      (differentiableAt_sliceT ((hfn_cd n).differentiable (by simp) p))
  have hdt_cf (p : E3 × ℝ) : dt (fun q => chi q * f0 q) p = dt chi p * f0 p + chi p * dt f0 p :=
    dt_mul (differentiableAt_sliceT (hchi_cd.differentiable (by simp) p)) (hf.hdiffT p.1 p.2)
  have hdxx_prod {h : E3 × ℝ → ℝ} (hh : ∀ t, ContDiff ℝ 2 (fun x => h (x, t))) (i : Fin 3) (p : E3 × ℝ) :
      dx i (dx i (fun q => chi q * h q)) p =
        dx i (dx i chi) p * h p + 2 * dx i chi p * dx i h p + chi p * dx i (dx i h) p := by
    have hev : (fun x => dx i (fun q => chi q * h q) (x, p.2)) =ᶠ[𝓝 p.1]
        fun x => dx i chi (x, p.2) * h (x, p.2) + chi (x, p.2) * dx i h (x, p.2) :=
      Eventually.of_forall fun x =>
        dx_mul (differentiableAt_sliceX (hchi_cd.differentiable (by simp) (x, p.2)))
          ((hh p.2).differentiable (by simp) x) i
    have hcongr : dx i (dx i (fun q => chi q * h q)) p =
        dx i (fun q => dx i chi q * h q + chi q * dx i h q) p :=
      congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) hev.fderiv_eq
    have dc0 := differentiableAt_sliceX (hchi_cd.differentiable (by simp) p)
    have dc1 := differentiableAt_sliceX ((contDiff_dx_infty hchi_cd i).differentiable (by simp) p)
    have dh0 := (hh p.2).differentiable (by simp) p.1
    have dh1 : DifferentiableAt ℝ (fun x => dx i h (x, p.2)) p.1 := by
      have hfd := (hh p.2).fderiv_right (m := 1) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hfd).differentiable (by simp) p.1
    rw [hcongr, dx_add (dc1.mul dh0) (dc0.mul dh1), dx_mul dc1 dh0, dx_mul dc0 dh1]; ring
  have hlap_prod {h : E3 × ℝ → ℝ} (hh : ∀ t, ContDiff ℝ 2 (fun x => h (x, t))) (p : E3 × ℝ) :
      lapX (fun q => chi q * h q) p =
        lapX chi p * h p + 2 * (∑ i : Fin 3, dx i chi p * dx i h p) + chi p * lapX h p := by
    dsimp only [lapX]; simp_rw [hdxx_prod hh, Fin.sum_univ_three]; ring
  have hdx_chi_zero (i : Fin 3) (p : E3 × ℝ) (hp : p ∉ tsupport chi) : dx i chi p = 0 := by
    have hzx : (fun x => chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dx, pderiv, hzx.fderiv_eq]
  have hdt_chi_zero (p : E3 × ℝ) (hp : p ∉ tsupport chi) : dt chi p = 0 := by
    have hzt : (fun t => chi (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dt, hzt.deriv_eq]
  have hlap_chi_zero (p : E3 × ℝ) (hp : p ∉ tsupport chi) : lapX chi p = 0 := by
    dsimp only [lapX]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub : tsupport (dx i chi) ⊆ tsupport chi :=
      closure_minimal (fun r hr => by by_contra hnr; exact hr (hdx_chi_zero i r hnr)) isClosed_closure
    have hzx : (fun x => dx i chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub h))
    change fderiv ℝ (fun x => dx i chi (x, p.2)) p.1 (e i) = 0
    rw [hzx.fderiv_eq]; simp
  -- Bounds on chi, dt chi, lapX chi, dx i chi, wR on K
  have hbdK (h : E3 × ℝ → ℝ) (hc : ContinuousOn h (tsupport chi)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ tsupport chi, |h p| ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max B 0, le_max_right _ 0, fun p hp => ?_⟩
    have hb := hB p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
  have hlapchi_cd : ContDiff ℝ ∞ (lapX chi) :=
    ContDiff.sum fun i _ => contDiff_dx_infty (contDiff_dx_infty hchi_cd i) i
  obtain ⟨Bchi, hBchi, hchi_le⟩ := hbdK chi hchi_cd.continuous.continuousOn
  obtain ⟨Bdtchi, hBdtchi, hdtchi_le⟩ := hbdK (dt chi) (contDiff_dt_infty hchi_cd).continuous.continuousOn
  obtain ⟨Blapchi, hBlapchi, hlapchi_le⟩ := hbdK (lapX chi) hlapchi_cd.continuous.continuousOn
  obtain ⟨Bd0, hBd0, hd0_le⟩ := hbdK (dx 0 chi) (contDiff_dx_infty hchi_cd 0).continuous.continuousOn
  obtain ⟨Bd1, hBd1, hd1_le⟩ := hbdK (dx 1 chi) (contDiff_dx_infty hchi_cd 1).continuous.continuousOn
  obtain ⟨Bd2, hBd2, hd2_le⟩ := hbdK (dx 2 chi) (contDiff_dx_infty hchi_cd 2).continuous.continuousOn
  set Bdxc : ℝ := max (max Bd0 Bd1) Bd2
  have hBdxc : 0 ≤ Bdxc := le_trans hBd0 ((le_max_left _ _).trans (le_max_left _ _))
  have hdxc_all (i : Fin 3) (p : E3 × ℝ) (hp : p ∈ tsupport chi) : |dx i chi p| ≤ Bdxc := by
    fin_cases i
    · exact (hd0_le p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hd1_le p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hd2_le p hp).trans (le_max_right _ _)
  obtain ⟨Bw, hBw, hw_le⟩ := hbdK wR hwR_cont
  let wRc := (tsupport chi).indicator wR
  have hw_meas : AEStronglyMeasurable wRc volume :=
    (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr (hwR_cont.aestronglyMeasurable hK.measurableSet)
  have hw_bd (p : E3 × ℝ) : |wRc p| ≤ Bw := by
    dsimp only [wRc]
    by_cases hp : p ∈ tsupport chi
    · rw [indicator_of_mem hp]; exact hw_le p hp
    · rw [indicator_of_notMem hp, abs_zero]; exact hBw
  have heq_n (n : ℕ) :
      ∫ p, wR p * (dt (gn n) p + lapX (gn n) p) ^ 2 =
        ∫ p, wRc p * (dt (gn n) p + lapX (gn n) p) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wRc, indicator_of_mem hp]
    · rw [hdt_gn n p, hlap_prod (hfn_cdX n) p, image_eq_zero_of_notMem_tsupport hp,
        hdt_chi_zero p hp, hlap_chi_zero p hp]; simp [hdx_chi_zero _ p hp]
  have heq_0 :
      ∫ p, wR p * (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) ^ 2 =
        ∫ p, wRc p * (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ tsupport chi
    · simp [wRc, indicator_of_mem hp]
    · rw [hdt_cf p, hlap_prod hf.hcdX p, image_eq_zero_of_notMem_tsupport hp,
        hdt_chi_zero p hp, hlap_chi_zero p hp]; simp [hdx_chi_zero _ p hp]
  change Tendsto (fun n => ∫ p, wR p * (dt (gn n) p + lapX (gn n) p) ^ 2) atTop
    (𝓝 (∫ p, wR p * (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) ^ 2))
  simp_rw [heq_n, heq_0]
  have hB_eq : (fun q => dt (fun r => chi r * f0 r) q + lapX (fun r => chi r * f0 r) q) =
      fun q => (dt chi q + lapX chi q) * f0 q +
        2 * (∑ i : Fin 3, dx i chi q * dx i f0 q) + chi q * (dt f0 q + lapX f0 q) := by
    ext q; rw [hdt_cf q, hlap_prod hf.hcdX q]; ring
  have hlap_f0_meas : Measurable (lapX f0) := Finset.measurable_sum _ fun i _ => hf.hmeas_dxx i
  have hB_meas : AEStronglyMeasurable
      (fun q => dt (fun r => chi r * f0 r) q + lapX (fun r => chi r * f0 r) q) volume := by
    rw [hB_eq]
    have h1 : AEStronglyMeasurable (fun q => (dt chi q + lapX chi q) * f0 q) volume :=
      (((contDiff_dt_infty hchi_cd).continuous.add hlapchi_cd.continuous).mul hf.hcont).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q => 2 * ∑ i : Fin 3, dx i chi q * dx i f0 q) volume := by
      have hc (i : Fin 3) : AEStronglyMeasurable (fun q => dx i chi q * dx i f0 q) volume :=
        (contDiff_dx_infty hchi_cd i).continuous.aestronglyMeasurable.mul
          (hf.hmeas_dx i).aestronglyMeasurable
      have hs : AEStronglyMeasurable (fun q => ∑ i : Fin 3, dx i chi q * dx i f0 q) volume := by
        have hrew : (fun q => ∑ i : Fin 3, dx i chi q * dx i f0 q) =
            ((fun q => dx 0 chi q * dx 0 f0 q) + (fun q => dx 1 chi q * dx 1 f0 q)) +
              (fun q => dx 2 chi q * dx 2 f0 q) := by
          ext q; simp [Fin.sum_univ_three]
        rw [hrew]; exact ((hc 0).add (hc 1)).add (hc 2)
      exact hs.const_mul 2
    have h3 : AEStronglyMeasurable (fun q => chi q * (dt f0 q + lapX f0 q)) volume :=
      hchi_cd.continuous.aestronglyMeasurable.mul
        (hf.hmeas_dt.aestronglyMeasurable.add hlap_f0_meas.aestronglyMeasurable)
    exact (h1.add h2).add h3
  set MB : ℝ := (Bdtchi + Blapchi + 6 * Bdxc + 4 * Bchi) * M0
  have hMB_nn : 0 ≤ MB := mul_nonneg (by linarith) hf.hM0
  have hB_sq : Integrable (fun p => (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) ^ 2) := by
    refine integrable_sq_of_bounded_compact hK hMB_nn hB_meas (fun p => ?_) (fun p hp => ?_)
    · by_cases hp : p ∈ tsupport chi
      · rw [show dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p =
            (dt chi p + lapX chi p) * f0 p + 2 * (∑ i : Fin 3, dx i chi p * dx i f0 p) +
            chi p * (dt f0 p + lapX f0 p) from congrFun hB_eq p]
        have h1 : |(dt chi p + lapX chi p) * f0 p| ≤ (Bdtchi + Blapchi) * M0 := by
          rw [abs_mul]
          exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (hdtchi_le p hp) (hlapchi_le p hp)))
            (hf.hbd_f p) (abs_nonneg _) (add_nonneg hBdtchi hBlapchi)
        have h2 : |2 * (∑ i : Fin 3, dx i chi p * dx i f0 p)| ≤ 6 * Bdxc * M0 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Fin.sum_univ_three]
          have ha := mul_le_mul (hdxc_all 0 p hp) (hf.hbd_dx 0 p) (abs_nonneg _) hBdxc
          have hb := mul_le_mul (hdxc_all 1 p hp) (hf.hbd_dx 1 p) (abs_nonneg _) hBdxc
          have hc := mul_le_mul (hdxc_all 2 p hp) (hf.hbd_dx 2 p) (abs_nonneg _) hBdxc
          have htri := (abs_add_le (dx 0 chi p * dx 0 f0 p + dx 1 chi p * dx 1 f0 p)
            (dx 2 chi p * dx 2 f0 p)).trans
            (add_le_add (abs_add_le (dx 0 chi p * dx 0 f0 p) (dx 1 chi p * dx 1 f0 p)) le_rfl)
          simp only [abs_mul] at htri
          linarith
        have h3 : |chi p * (dt f0 p + lapX f0 p)| ≤ 4 * Bchi * M0 := by
          rw [abs_mul]
          have hl : |lapX f0 p| ≤ 3 * M0 := by
            dsimp only [lapX]; rw [Fin.sum_univ_three]
            have htri := (abs_add_le (dx 0 (dx 0 f0) p + dx 1 (dx 1 f0) p) (dx 2 (dx 2 f0) p)).trans
              (add_le_add (abs_add_le (dx 0 (dx 0 f0) p) (dx 1 (dx 1 f0) p)) le_rfl)
            linarith [hf.hbd_dxx 0 p, hf.hbd_dxx 1 p, hf.hbd_dxx 2 p]
          have hd : |dt f0 p + lapX f0 p| ≤ 4 * M0 := by
            linarith [abs_add_le (dt f0 p) (lapX f0 p), hf.hbd_dt p]
          have hm := mul_le_mul (hchi_le p hp) hd (abs_nonneg _) hBchi
          linarith
        have htri := (abs_add_le ((dt chi p + lapX chi p) * f0 p + 2 * (∑ i : Fin 3, dx i chi p * dx i f0 p))
          (chi p * (dt f0 p + lapX f0 p))).trans
          (add_le_add (abs_add_le ((dt chi p + lapX chi p) * f0 p) (2 * (∑ i : Fin 3, dx i chi p * dx i f0 p))) le_rfl)
        dsimp only [MB]; linarith
      · rw [hdt_cf p, hlap_prod hf.hcdX p, image_eq_zero_of_notMem_tsupport hp,
          hdt_chi_zero p hp, hlap_chi_zero p hp]
        simp only [hdx_chi_zero _ p hp, zero_mul, add_zero, Finset.sum_const_zero, mul_zero, abs_zero]
        exact hMB_nn
    · rw [hdt_cf p, hlap_prod hf.hcdX p, image_eq_zero_of_notMem_tsupport hp,
        hdt_chi_zero p hp, hlap_chi_zero p hp]
      simp [hdx_chi_zero _ p hp]
  have hA_sq (n : ℕ) : Integrable (fun p => (dt (gn n) p + lapX (gn n) p) ^ 2) := by
    have hlap_gn : ContDiff ℝ ∞ (lapX (gn n)) :=
      ContDiff.sum fun i _ => contDiff_dx_infty (contDiff_dx_infty (hgn_cd n) i) i
    exact (((contDiff_dt_infty (hgn_cd n)).continuous.add hlap_gn.continuous).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun p hp => by
        by_contra hnot
        have h0 : dt (gn n) p + lapX (gn n) p = 0 := by
          rw [hdt_gn n p, hlap_prod (hfn_cdX n) p, image_eq_zero_of_notMem_tsupport hnot,
            hdt_chi_zero p hnot, hlap_chi_zero p hnot]; simp [hdx_chi_zero _ p hnot]
        exact hp (by change (dt (gn n) p + lapX (gn n) p) ^ 2 ≠ 0 at hp; simp [h0]))
  have hdiff_sq (n : ℕ) :
      Integrable (fun p =>
        (dt (gn n) p + lapX (gn n) p - (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p)) ^ 2) := by
    have hlap_gn : ContDiff ℝ ∞ (lapX (gn n)) :=
      ContDiff.sum fun i _ => contDiff_dx_infty (contDiff_dx_infty (hgn_cd n) i) i
    refine Integrable.mono' (((hA_sq n).const_mul 2).add (hB_sq.const_mul 2))
      ((((contDiff_dt_infty (hgn_cd n)).continuous.add hlap_gn.continuous).aestronglyMeasurable.sub
        hB_meas).pow 2)
      (Eventually.of_forall fun p => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (dt (gn n) p + lapX (gn n) p + (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p))]
  -- Piece L^2 limits
  have ht_f0 := tendsto_integral_sq_mollify_sub hf.hcont.aestronglyMeasurable ⟨M0, hf.hbd_f⟩ ⟨K0, hf.hK0, hf.hsupp⟩
  have ht_dx (i : Fin 3) : Tendsto (fun n => ∫ p, (dx i (fn n) p - dx i f0 p) ^ 2) atTop (𝓝 0) := by
    simp_rw [hdx_fn]
    exact tendsto_integral_sq_mollify_sub (hf.hmeas_dx i).aestronglyMeasurable ⟨M0, hf.hbd_dx i⟩ ⟨K0, hf.hK0, hf.hsupp_dx i⟩
  have ht_dxx (i : Fin 3) : Tendsto (fun n => ∫ p, (dx i (dx i (fn n)) p - dx i (dx i f0) p) ^ 2) atTop (𝓝 0) := by
    simp_rw [hdxx_fn]
    exact tendsto_integral_sq_mollify_sub (hf.hmeas_dxx i).aestronglyMeasurable ⟨M0, hf.hbd_dxx i⟩ ⟨K0, hf.hK0, hf.hsupp_dxx i⟩
  have ht_dt : Tendsto (fun n => ∫ p, (dt (fn n) p - dt f0 p) ^ 2) atTop (𝓝 0) := by
    simp_rw [hdt_fn]
    exact tendsto_integral_sq_mollify_sub hf.hmeas_dt.aestronglyMeasurable ⟨M0, hf.hbd_dt⟩ ⟨K0, hf.hK0, hf.hsupp_dt⟩
  set C0 : ℝ := 8 * (Bdtchi + Blapchi) ^ 2
  set C1 : ℝ := 32 * Bdxc ^ 2
  set C2 : ℝ := 8 * Bchi ^ 2
  have htop : Tendsto (fun n =>
      C0 * (∫ p, (fn n p - f0 p) ^ 2) +
      C1 * ((∫ p, (dx 0 (fn n) p - dx 0 f0 p) ^ 2) +
            (∫ p, (dx 1 (fn n) p - dx 1 f0 p) ^ 2) +
            (∫ p, (dx 2 (fn n) p - dx 2 f0 p) ^ 2)) +
      C2 * ((∫ p, (dt (fn n) p - dt f0 p) ^ 2) +
            (∫ p, (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) ^ 2) +
            (∫ p, (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p) ^ 2) +
            (∫ p, (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p) ^ 2))) atTop (𝓝 0) := by
    have hA := ht_f0.const_mul C0
    have hB := (((ht_dx 0).add (ht_dx 1)).add (ht_dx 2)).const_mul C1
    have hC := ((((ht_dt.add (ht_dxx 0)).add (ht_dxx 1)).add (ht_dxx 2))).const_mul C2
    simpa using (hA.add hB).add hC
  have hd_tend :
      Tendsto (fun n => ∫ p,
        (dt (gn n) p + lapX (gn n) p - (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p)) ^ 2)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun p => sq_nonneg _) (fun n => ?_) htop
    have hf_i := integrable_mollify_sub_sq (heps_pos n) hf.hK0 hf.hM0 hf.hcont.aestronglyMeasurable hf.hbd_f hf.hsupp
    have hdx_i (i : Fin 3) : Integrable (fun p => (dx i (fn n) p - dx i f0 p) ^ 2) := by
      simpa [hdx_fn] using integrable_mollify_sub_sq (heps_pos n) hf.hK0 hf.hM0
        (hf.hmeas_dx i).aestronglyMeasurable (hf.hbd_dx i) (hf.hsupp_dx i)
    have hdxx_i (i : Fin 3) : Integrable (fun p => (dx i (dx i (fn n)) p - dx i (dx i f0) p) ^ 2) := by
      simpa [hdxx_fn] using integrable_mollify_sub_sq (heps_pos n) hf.hK0 hf.hM0
        (hf.hmeas_dxx i).aestronglyMeasurable (hf.hbd_dxx i) (hf.hsupp_dxx i)
    have hdt_i : Integrable (fun p => (dt (fn n) p - dt f0 p) ^ 2) := by
      simpa [hdt_fn] using integrable_mollify_sub_sq (heps_pos n) hf.hK0 hf.hM0
        hf.hmeas_dt.aestronglyMeasurable hf.hbd_dt hf.hsupp_dt
    have i12 : Integrable (fun p => (dx 0 (fn n) p - dx 0 f0 p) ^ 2 + (dx 1 (fn n) p - dx 1 f0 p) ^ 2) :=
      (hdx_i 0).add (hdx_i 1)
    have i1 : Integrable (fun p => (dx 0 (fn n) p - dx 0 f0 p) ^ 2 + (dx 1 (fn n) p - dx 1 f0 p) ^ 2 +
        (dx 2 (fn n) p - dx 2 f0 p) ^ 2) := i12.add (hdx_i 2)
    have i2a : Integrable (fun p => (dt (fn n) p - dt f0 p) ^ 2 + (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) ^ 2) :=
      hdt_i.add (hdxx_i 0)
    have i2b : Integrable (fun p => (dt (fn n) p - dt f0 p) ^ 2 + (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) ^ 2 +
        (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p) ^ 2) := i2a.add (hdxx_i 1)
    have i2 : Integrable (fun p => (dt (fn n) p - dt f0 p) ^ 2 + (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) ^ 2 +
        (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p) ^ 2 + (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p) ^ 2) :=
      i2b.add (hdxx_i 2)
    have h01 : Integrable (fun p => C0 * (fn n p - f0 p) ^ 2 + C1 * ((dx 0 (fn n) p - dx 0 f0 p) ^ 2 +
        (dx 1 (fn n) p - dx 1 f0 p) ^ 2 + (dx 2 (fn n) p - dx 2 f0 p) ^ 2)) :=
      (hf_i.const_mul C0).add (i1.const_mul C1)
    have hsum_int : Integrable (fun p =>
        C0 * (fn n p - f0 p) ^ 2 +
        C1 * ((dx 0 (fn n) p - dx 0 f0 p) ^ 2 + (dx 1 (fn n) p - dx 1 f0 p) ^ 2 +
              (dx 2 (fn n) p - dx 2 f0 p) ^ 2) +
        C2 * ((dt (fn n) p - dt f0 p) ^ 2 + (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) ^ 2 +
              (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p) ^ 2 +
              (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p) ^ 2)) :=
      h01.add (i2.const_mul C2)
    have hsum_eq :
        ∫ p, (C0 * (fn n p - f0 p) ^ 2 +
          C1 * ((dx 0 (fn n) p - dx 0 f0 p) ^ 2 + (dx 1 (fn n) p - dx 1 f0 p) ^ 2 +
                (dx 2 (fn n) p - dx 2 f0 p) ^ 2) +
          C2 * ((dt (fn n) p - dt f0 p) ^ 2 + (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) ^ 2 +
                (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p) ^ 2 +
                (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p) ^ 2)) =
        C0 * (∫ p, (fn n p - f0 p) ^ 2) +
        C1 * ((∫ p, (dx 0 (fn n) p - dx 0 f0 p) ^ 2) +
              (∫ p, (dx 1 (fn n) p - dx 1 f0 p) ^ 2) +
              (∫ p, (dx 2 (fn n) p - dx 2 f0 p) ^ 2)) +
        C2 * ((∫ p, (dt (fn n) p - dt f0 p) ^ 2) +
              (∫ p, (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) ^ 2) +
              (∫ p, (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p) ^ 2) +
              (∫ p, (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p) ^ 2)) := by
      rw [integral_add h01 (i2.const_mul C2), integral_add (hf_i.const_mul C0) (i1.const_mul C1),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add i12 (hdx_i 2), integral_add (hdx_i 0) (hdx_i 1),
        integral_add i2b (hdxx_i 2), integral_add i2a (hdxx_i 1), integral_add hdt_i (hdxx_i 0)]
    rw [← hsum_eq]
    refine integral_mono (hdiff_sq n) hsum_int fun p => ?_
    by_cases hp : p ∈ tsupport chi
    · have heq : dt (gn n) p + lapX (gn n) p -
          (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) =
          (dt chi p + lapX chi p) * (fn n p - f0 p) +
          (2 * dx 0 chi p) * (dx 0 (fn n) p - dx 0 f0 p) +
          (2 * dx 1 chi p) * (dx 1 (fn n) p - dx 1 f0 p) +
          (2 * dx 2 chi p) * (dx 2 (fn n) p - dx 2 f0 p) +
          chi p * (dt (fn n) p - dt f0 p) +
          chi p * (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p) +
          chi p * (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p) +
          chi p * (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p) := by
        rw [hdt_gn n p, hlap_prod (hfn_cdX n) p, hdt_cf p, hlap_prod hf.hcdX p]
        dsimp only [lapX]; simp only [Fin.sum_univ_three]; ring
      rw [heq]
      have hcs8 (a1 a2 a3 a4 a5 a6 a7 a8 : ℝ) :
          (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) ^ 2 ≤
            8 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 + a8 ^ 2) := by
        have h2 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
        linarith [h2 (a1 + a2 + a3 + a4) (a5 + a6 + a7 + a8),
          h2 (a1 + a2) (a3 + a4), h2 (a5 + a6) (a7 + a8),
          h2 a1 a2, h2 a3 a4, h2 a5 a6, h2 a7 a8]
      have hsq0 : (dt chi p + lapX chi p) ^ 2 ≤ (Bdtchi + Blapchi) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add_le (dt chi p) (lapX chi p)).trans (add_le_add (hdtchi_le p hp) (hlapchi_le p hp))) 2
      have hsqc : (chi p) ^ 2 ≤ Bchi ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hchi_le p hp) 2
      have hsqd (i : Fin 3) : (2 * dx i chi p) ^ 2 ≤ 4 * Bdxc ^ 2 := by
        have h1 : (dx i chi p) ^ 2 ≤ Bdxc ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdxc_all i p hp) 2
        nlinarith
      have h8 := hcs8
        ((dt chi p + lapX chi p) * (fn n p - f0 p))
        ((2 * dx 0 chi p) * (dx 0 (fn n) p - dx 0 f0 p))
        ((2 * dx 1 chi p) * (dx 1 (fn n) p - dx 1 f0 p))
        ((2 * dx 2 chi p) * (dx 2 (fn n) p - dx 2 f0 p))
        (chi p * (dt (fn n) p - dt f0 p))
        (chi p * (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p))
        (chi p * (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p))
        (chi p * (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p))
      have m0 := mul_le_mul_of_nonneg_right hsq0 (sq_nonneg (fn n p - f0 p))
      have m1 := mul_le_mul_of_nonneg_right (hsqd 0) (sq_nonneg (dx 0 (fn n) p - dx 0 f0 p))
      have m2 := mul_le_mul_of_nonneg_right (hsqd 1) (sq_nonneg (dx 1 (fn n) p - dx 1 f0 p))
      have m3 := mul_le_mul_of_nonneg_right (hsqd 2) (sq_nonneg (dx 2 (fn n) p - dx 2 f0 p))
      have m4 := mul_le_mul_of_nonneg_right hsqc (sq_nonneg (dt (fn n) p - dt f0 p))
      have m5 := mul_le_mul_of_nonneg_right hsqc (sq_nonneg (dx 0 (dx 0 (fn n)) p - dx 0 (dx 0 f0) p))
      have m6 := mul_le_mul_of_nonneg_right hsqc (sq_nonneg (dx 1 (dx 1 (fn n)) p - dx 1 (dx 1 f0) p))
      have m7 := mul_le_mul_of_nonneg_right hsqc (sq_nonneg (dx 2 (dx 2 (fn n)) p - dx 2 (dx 2 f0) p))
      simp only [mul_pow] at h8
      dsimp only [C0, C1, C2]
      linarith only [h8, m0, m1, m2, m3, m4, m5, m6, m7]
    · rw [hdt_gn n p, hlap_prod (hfn_cdX n) p, hdt_cf p, hlap_prod hf.hcdX p,
        image_eq_zero_of_notMem_tsupport hp, hdt_chi_zero p hp, hlap_chi_zero p hp]
      simp only [hdx_chi_zero _ p hp, zero_mul, add_zero, Finset.sum_const_zero, mul_zero,
        sub_self, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  exact tendsto_integral_weighted_sq hw_meas hB_sq hA_sq hdiff_sq ⟨Bw, hBw, hw_bd⟩ hd_tend

-- General mollification bridge: lifts any smooth Carleman inequality on tsupport chi to chi * f

lemma carleman_mollify_bridge {f chi wG wU wR : E3 × ℝ → ℝ} {L M : ℝ}
    (hf : ParabolicReg f L M)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L)
    (hwG_cont : ContinuousOn wG (tsupport chi))
    (hwU_cont : ContinuousOn wU (tsupport chi))
    (hwR_cont : ContinuousOn wR (tsupport chi))
    (hsmooth : ∀ g : E3 × ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ tsupport chi →
      ∫ p : E3 × ℝ, (wG p * gradXSq g p + wU p * (g p) ^ 2) ≤
        ∫ p : E3 × ℝ, wR p * (dt g p + lapX g p) ^ 2) :
    ∫ p : E3 × ℝ, (wG p * gradXSq (fun q => chi q * f q) p + wU p * (chi p * f p) ^ 2) ≤
      ∫ p : E3 × ℝ, wR p * (dt (fun q => chi q * f q) p + lapX (fun q => chi q * f q) p) ^ 2 := by
  by_cases hne : (tsupport chi).Nonempty
  · obtain ⟨f0, K0, M0, hf0, hf0_eq⟩ :=
      exists_globalParabolicReg_of_parabolicReg hf hchi_cs.isCompact hne hchi_sub
    have hcf_eq : (fun q => chi q * f q) = fun q => chi q * f0 q := by
      ext q
      by_cases hq : q ∈ tsupport chi
      · rw [hf0_eq q hq]
      · simp [image_eq_zero_of_notMem_tsupport hq]
    rw [hcf_eq]
    simp_rw [show ∀ p, chi p * f p = chi p * f0 p from fun p => congrFun hcf_eq p]
    let gn : ℕ → E3 × ℝ → ℝ := fun n q => chi q * mollify ((n : ℝ) + 1)⁻¹ f0 q
    have hgn_cd (n : ℕ) : ContDiff ℝ ∞ (gn n) :=
      hchi_cd.mul (contDiff_mollify (by positivity) hf0.hcont.locallyIntegrable)
    have hgn_sub (n : ℕ) : tsupport (gn n) ⊆ tsupport chi :=
      closure_minimal (fun q hq => subset_tsupport chi fun h => hq (by simp [gn, h])) isClosed_closure
    have hgn_cs (n : ℕ) : HasCompactSupport (gn n) :=
      HasCompactSupport.of_support_subset_isCompact hchi_cs.isCompact fun q hq =>
        hgn_sub n (subset_tsupport _ hq)
    obtain ⟨hU_int_n, hU_int_0, hU_tend⟩ := tendsto_mollify_U hf0 hchi_cd hchi_cs hwU_cont
    obtain ⟨hG0_int_n, hG0_int_0, hG0_tend⟩ := tendsto_mollify_G hf0 hchi_cd hchi_cs hwG_cont 0
    obtain ⟨hG1_int_n, hG1_int_0, hG1_tend⟩ := tendsto_mollify_G hf0 hchi_cd hchi_cs hwG_cont 1
    obtain ⟨hG2_int_n, hG2_int_0, hG2_tend⟩ := tendsto_mollify_G hf0 hchi_cd hchi_cs hwG_cont 2
    have hR_tend := tendsto_mollify_R hf0 hchi_cd hchi_cs hwR_cont
    have hsplit_n (n : ℕ) :
        ∫ p : E3 × ℝ, (wG p * gradXSq (gn n) p + wU p * (gn n p) ^ 2) =
          (∫ p, wG p * (dx 0 (gn n) p) ^ 2) + (∫ p, wG p * (dx 1 (gn n) p) ^ 2) +
          (∫ p, wG p * (dx 2 (gn n) p) ^ 2) + (∫ p, wU p * (gn n p) ^ 2) := by
      have hrew : (fun p => wG p * gradXSq (gn n) p + wU p * (gn n p) ^ 2) =
          fun p => ((wG p * (dx 0 (gn n) p) ^ 2 + wG p * (dx 1 (gn n) p) ^ 2) +
            wG p * (dx 2 (gn n) p) ^ 2) + wU p * (gn n p) ^ 2 := by
        ext p; dsimp only [gradXSq]; simp only [Fin.sum_univ_three]; ring
      have i01 : Integrable (fun p => wG p * (dx 0 (gn n) p) ^ 2 + wG p * (dx 1 (gn n) p) ^ 2) :=
        (hG0_int_n n).add (hG1_int_n n)
      have i012 : Integrable (fun p => (wG p * (dx 0 (gn n) p) ^ 2 + wG p * (dx 1 (gn n) p) ^ 2) +
          wG p * (dx 2 (gn n) p) ^ 2) := i01.add (hG2_int_n n)
      rw [hrew, integral_add i012 (hU_int_n n), integral_add i01 (hG2_int_n n),
        integral_add (hG0_int_n n) (hG1_int_n n)]
    have hsplit_0 :
        ∫ p : E3 × ℝ, (wG p * gradXSq (fun q => chi q * f0 q) p + wU p * (chi p * f0 p) ^ 2) =
          (∫ p, wG p * (dx 0 (fun q => chi q * f0 q) p) ^ 2) +
          (∫ p, wG p * (dx 1 (fun q => chi q * f0 q) p) ^ 2) +
          (∫ p, wG p * (dx 2 (fun q => chi q * f0 q) p) ^ 2) +
          (∫ p, wU p * (chi p * f0 p) ^ 2) := by
      have hrew : (fun p => wG p * gradXSq (fun q => chi q * f0 q) p + wU p * (chi p * f0 p) ^ 2) =
          fun p => ((wG p * (dx 0 (fun q => chi q * f0 q) p) ^ 2 +
            wG p * (dx 1 (fun q => chi q * f0 q) p) ^ 2) +
            wG p * (dx 2 (fun q => chi q * f0 q) p) ^ 2) + wU p * (chi p * f0 p) ^ 2 := by
        ext p; dsimp only [gradXSq]; simp only [Fin.sum_univ_three]; ring
      have i01 : Integrable (fun p => wG p * (dx 0 (fun q => chi q * f0 q) p) ^ 2 +
          wG p * (dx 1 (fun q => chi q * f0 q) p) ^ 2) := hG0_int_0.add hG1_int_0
      have i012 : Integrable (fun p => (wG p * (dx 0 (fun q => chi q * f0 q) p) ^ 2 +
          wG p * (dx 1 (fun q => chi q * f0 q) p) ^ 2) +
          wG p * (dx 2 (fun q => chi q * f0 q) p) ^ 2) := i01.add hG2_int_0
      rw [hrew, integral_add i012 hU_int_0, integral_add i01 hG2_int_0, integral_add hG0_int_0 hG1_int_0]
    have hLHS_tend :
        Tendsto (fun n => ∫ p : E3 × ℝ, (wG p * gradXSq (gn n) p + wU p * (gn n p) ^ 2)) atTop
          (𝓝 (∫ p : E3 × ℝ, (wG p * gradXSq (fun q => chi q * f0 q) p + wU p * (chi p * f0 p) ^ 2))) := by
      simp_rw [hsplit_n, hsplit_0]
      exact (((hG0_tend.add hG1_tend).add hG2_tend).add hU_tend)
    exact le_of_tendsto_of_tendsto hLHS_tend hR_tend
      (Eventually.of_forall fun n => hsmooth (gn n) (hgn_cd n) (hgn_cs n) (hgn_sub n))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hchi0 : chi = 0 := by
      ext q; by_contra hq
      have : q ∈ tsupport chi := subset_tsupport chi hq
      rw [hne] at this; exact this
    have hprod0 : (fun q => chi q * f q) = 0 := by ext q; simp [hchi0]
    simp [hprod0, hchi0, gradXSq, lapX, dx, pderiv, dt]

-- Carleman Weight 1 and Weight 2 for C^{2,1} functions with smooth cutoff chi

lemma carleman_weight1_reg {f chi : E3 × ℝ → ℝ} {y : E3} {L M delta beta : ℝ}
    (hf : ParabolicReg f L M) (hdelta : 0 < delta) (hbeta : 0 ≤ beta)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L) :
    ∫ p : E3 × ℝ,
      ((mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p) *
          gradXSq (fun q => chi q * f q) p +
        (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p) *
          (chi p * f p) ^ 2) ≤
      ∫ p : E3 × ℝ,
        mu1 delta p.2 * Real.exp (2 * phi1 y delta beta p) *
          (dt (fun q => chi q * f q) p + lapX (fun q => chi q * f q) p) ^ 2 := by
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + delta ≠ 0 := by
    have := (hchi_sub hp).2.1; linarith
  have hphi_cont : ContinuousOn (phi1 y delta beta) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + delta) p :=
      continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => ∑ i : Fin 3, (q.1 i - y i) ^ 2) p := by
      have hc (i : Fin 3) : ContinuousAt (fun q : E3 × ℝ => (q.1 i - y i) ^ 2) p :=
        (((projE3 i).continuous.continuousAt.comp continuousAt_fst).sub continuousAt_const).pow 2
      simpa only [Fin.sum_univ_three] using ((hc 0).fun_add (hc 1)).fun_add (hc 2)
    have hca : ContinuousAt (phi1 y delta beta) p :=
      (continuousAt_const.div (h1.pow 3) (pow_ne_zero 3 (htau_ne p hp))).sub
        (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))
    exact hca.continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi1 y delta beta p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu1 delta p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG : ContinuousOn (fun p => (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p))
      (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwU : ContinuousOn
      (fun p => (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p))
      (tsupport chi) :=
    ((continuousOn_const.mul hmu_cont).div ((continuous_snd.add continuous_const).pow 5).continuousOn
      fun p hp => pow_ne_zero 5 (htau_ne p hp)).mul hexp_cont
  have hwR : ContinuousOn (fun p => mu1 delta p.2 * Real.exp (2 * phi1 y delta beta p)) (tsupport chi) :=
    hmu_cont.mul hexp_cont
  refine carleman_mollify_bridge hf hchi_cd hchi_cs hchi_sub hwG hwU hwR fun g hg_cd hg_cs hg_sub => ?_
  have hsubU : tsupport g ⊆ (univ : Set E3) ×ˢ Ioi 0 := fun p hp =>
    ⟨trivial, (hchi_sub (hg_sub hp)).2.1⟩
  exact carleman_weight1_smooth hdelta hbeta hg_cd hg_cs hsubU

lemma carleman_weight2_reg {f chi : E3 × ℝ → ℝ} {L M T1 alpha : ℝ}
    (hf : ParabolicReg f L M) (hT1 : 0 < T1) (hT1L : T1 ≤ L) (halpha : 0 ≤ alpha)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 T1) :
    ∫ p : E3 × ℝ,
      ((mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p) *
          gradXSq (fun q => chi q * f q) p +
        (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p) *
          (chi p * f p) ^ 2) ≤
      ∫ p : E3 × ℝ,
        mu2 T1 p.2 * Real.exp (2 * phi2 T1 alpha p) *
          (dt (fun q => chi q * f q) p + lapX (fun q => chi q * f q) p) ^ 2 := by
  have hsubL : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨(hchi_sub hp).1, (hchi_sub hp).2.1, (hchi_sub hp).2.2.trans_le hT1L⟩
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + T1 ≠ 0 := by
    have := (hchi_sub hp).2.1; linarith
  have hphi_cont : ContinuousOn (phi2 T1 alpha) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + T1) p :=
      continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => (q.1 1) ^ 2 + (q.1 2) ^ 2) p :=
      (((projE3 1).continuous.continuousAt.comp continuousAt_fst).pow 2).add
        (((projE3 2).continuous.continuousAt.comp continuousAt_fst).pow 2)
    have hca : ContinuousAt (phi2 T1 alpha) p :=
      ((continuousAt_const.mul ((continuousAt_const.sub continuousAt_snd).pow 4)).mul
        ((projE3 0).continuous.continuousAt.comp continuousAt_fst)).sub
        (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))
    exact hca.continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi2 T1 alpha p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu2 T1 p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG : ContinuousOn (fun p => (mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p))
      (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwU : ContinuousOn
      (fun p => (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p))
      (tsupport chi) :=
    ((continuousOn_const.mul ((continuous_const.sub continuous_snd).pow 7).continuousOn).mul hmu_cont).mul hexp_cont
  have hwR : ContinuousOn (fun p => mu2 T1 p.2 * Real.exp (2 * phi2 T1 alpha p)) (tsupport chi) :=
    hmu_cont.mul hexp_cont
  refine carleman_mollify_bridge hf hchi_cd hchi_cs hsubL hwG hwU hwR fun g hg_cd hg_cs hg_sub =>
    carleman_weight2_smooth hT1 halpha hg_cd hg_cs (hg_sub.trans hchi_sub)

-- ============================================================================
-- MODULE 4: Vector Parabolic Carleman Estimate and Step 1 (Gaussian Decay)
-- ============================================================================

-- Measure of 4D coordinate boxes

def box3 (a0 b0 a1 b1 a2 b2 : ℝ) : Set E3 :=
  {x : E3 | x 0 ∈ Icc a0 b0 ∧ x 1 ∈ Icc a1 b1 ∧ x 2 ∈ Icc a2 b2}

lemma measurableSet_box3 (a0 b0 a1 b1 a2 b2 : ℝ) :
    MeasurableSet (box3 a0 b0 a1 b1 a2 b2) := by
  have h0 : MeasurableSet {x : E3 | x 0 ∈ Icc a0 b0} :=
    measurableSet_Icc.preimage (projE3 0).continuous.measurable
  have h1 : MeasurableSet {x : E3 | x 1 ∈ Icc a1 b1} :=
    measurableSet_Icc.preimage (projE3 1).continuous.measurable
  have h2 : MeasurableSet {x : E3 | x 2 ∈ Icc a2 b2} :=
    measurableSet_Icc.preimage (projE3 2).continuous.measurable
  exact h0.inter (h1.inter h2)

lemma isCompact_box3 (a0 b0 a1 b1 a2 b2 : ℝ) : IsCompact (box3 a0 b0 a1 b1 a2 b2) := by
  have hpre : box3 a0 b0 a1 b1 a2 b2 = prod3Equiv '' (Icc a0 b0 ×ˢ (Icc a1 b1 ×ˢ Icc a2 b2)) := by
    ext x
    constructor
    · intro hx
      refine ⟨(x 0, (x 1, x 2)), ⟨hx.1, hx.2.1, hx.2.2⟩, ?_⟩
      change mk3 (x 0) (x 1) (x 2) = x
      exact mk3_eta x
    · rintro ⟨⟨c0, c1, c2⟩, ⟨h0, h1, h2⟩, rfl⟩
      exact ⟨h0, h1, h2⟩
  rw [hpre]
  have hcont : Continuous prod3Equiv := by
    change Continuous (fun q : ℝ × (ℝ × ℝ) =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q.1, q.2.1, q.2.2])
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hcont

lemma volume_box3 (a0 b0 a1 b1 a2 b2 : ℝ) :
    volume (box3 a0 b0 a1 b1 a2 b2) =
      ENNReal.ofReal (b0 - a0) * (ENNReal.ofReal (b1 - a1) * ENNReal.ofReal (b2 - a2)) := by
  have hpre : prod3Equiv ⁻¹' (box3 a0 b0 a1 b1 a2 b2) = Icc a0 b0 ×ˢ (Icc a1 b1 ×ˢ Icc a2 b2) := by
    ext ⟨c0, c1, c2⟩; rfl
  rw [← prod3Equiv_measurePreserving.measure_preimage
      (measurableSet_box3 a0 b0 a1 b1 a2 b2).nullMeasurableSet,
    hpre, Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]

lemma volume_box4_toReal {a0 b0 a1 b1 a2 b2 t0 t1 : ℝ}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (ht : t0 ≤ t1) :
    (volume (box3 a0 b0 a1 b1 a2 b2 ×ˢ Ioo t0 t1)).toReal =
      (b0 - a0) * (b1 - a1) * (b2 - a2) * (t1 - t0) := by
  change ((volume : Measure E3).prod (volume : Measure ℝ)
    (box3 a0 b0 a1 b1 a2 b2 ×ˢ Ioo t0 t1)).toReal = _
  rw [Measure.prod_prod, volume_box3, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h0),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  ring

lemma volume_box4_lt_top (a0 b0 a1 b1 a2 b2 t0 t1 : ℝ) :
    volume (box3 a0 b0 a1 b1 a2 b2 ×ˢ Ioo t0 t1) < (⊤ : ℝ≥0∞) := by
  change (volume : Measure E3).prod (volume : Measure ℝ)
    (box3 a0 b0 a1 b1 a2 b2 ×ˢ Ioo t0 t1) < (⊤ : ℝ≥0∞)
  rw [Measure.prod_prod, volume_box3, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top

-- Reusable 3D product-of-1D-functions cutoff calculus (shared by Step 1 and Step 2)

def prod3Fun (f0 f1 f2 : ℝ → ℝ) (x : E3) : ℝ := f0 (x 0) * f1 (x 1) * f2 (x 2)

lemma contDiff_prod3Fun {f0 f1 f2 : ℝ → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) :
    ContDiff ℝ ∞ (prod3Fun f0 f1 f2) :=
  ((h0.comp (projE3 0).contDiff).mul (h1.comp (projE3 1).contDiff)).mul (h2.comp (projE3 2).contDiff)

lemma pderiv_prod3Fun {f0 f1 f2 : ℝ → ℝ}
    (h0 : ContDiff ℝ 1 f0) (h1 : ContDiff ℝ 1 f1) (h2 : ContDiff ℝ 1 f2)
    (x : E3) (i : Fin 3) :
    pderiv i (prod3Fun f0 f1 f2) x =
      if i = 0 then deriv f0 (x 0) * f1 (x 1) * f2 (x 2)
      else if i = 1 then f0 (x 0) * deriv f1 (x 1) * f2 (x 2)
      else f0 (x 0) * f1 (x 1) * deriv f2 (x 2) := by
  have hcomp (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (j : Fin 3) :
      HasFDerivAt (fun z : E3 => g (z j)) ((deriv g (x j)) • projE3 j) x := by
    have hd : HasDerivAt g (deriv g (x j)) (x j) := (hg.differentiable (by simp) _).hasDerivAt
    change HasFDerivAt (g ∘ fun z : E3 => projE3 j z) _ x
    exact hd.comp_hasFDerivAt x (projE3 j).hasFDerivAt
  have hfd := ((hcomp f0 h0 0).fun_mul (hcomp f1 h1 1)).fun_mul (hcomp f2 h2 2)
  have hval := congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) hfd.fderiv
  change pderiv i (prod3Fun f0 f1 f2) x = _ at hval
  rw [hval]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, projE3_apply,
    e_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring

lemma pderiv_pderiv_prod3Fun {f0 f1 f2 : ℝ → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (x : E3) (i : Fin 3) :
    pderiv i (pderiv i (prod3Fun f0 f1 f2)) x =
      if i = 0 then deriv (deriv f0) (x 0) * f1 (x 1) * f2 (x 2)
      else if i = 1 then f0 (x 0) * deriv (deriv f1) (x 1) * f2 (x 2)
      else f0 (x 0) * f1 (x 1) * deriv (deriv f2) (x 2) := by
  have hd_cd (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) := by
    have heq : deriv g = fun s => fderiv ℝ g s 1 := by
      ext s; exact (fderiv_apply_one_eq_deriv (f := g) (x := s)).symm
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hg.fderiv_right (by simp))
  have h01 : ContDiff ℝ 1 f0 := h0.of_le (by simp)
  have h11 : ContDiff ℝ 1 f1 := h1.of_le (by simp)
  have h21 : ContDiff ℝ 1 f2 := h2.of_le (by simp)
  fin_cases i <;> dsimp only
  · change pderiv 0 (pderiv 0 (prod3Fun f0 f1 f2)) x = _
    have heq : pderiv 0 (prod3Fun f0 f1 f2) = prod3Fun (deriv f0) f1 f2 := by
      ext z; simpa [prod3Fun] using pderiv_prod3Fun h01 h11 h21 z 0
    rw [heq, pderiv_prod3Fun ((hd_cd f0 h0).of_le (by simp)) h11 h21 x 0]; simp
  · change pderiv 1 (pderiv 1 (prod3Fun f0 f1 f2)) x = _
    have heq : pderiv 1 (prod3Fun f0 f1 f2) = prod3Fun f0 (deriv f1) f2 := by
      ext z; simpa [prod3Fun] using pderiv_prod3Fun h01 h11 h21 z 1
    rw [heq, pderiv_prod3Fun h01 ((hd_cd f1 h1).of_le (by simp)) h21 x 1]; simp
  · change pderiv 2 (pderiv 2 (prod3Fun f0 f1 f2)) x = _
    have heq : pderiv 2 (prod3Fun f0 f1 f2) = prod3Fun f0 f1 (deriv f2) := by
      ext z; simpa [prod3Fun] using pderiv_prod3Fun h01 h11 h21 z 2
    rw [heq, pderiv_prod3Fun h01 h11 ((hd_cd f2 h2).of_le (by simp)) x 2]; simp

def prod4Cut (f0 f1 f2 ft : ℝ → ℝ) (p : E3 × ℝ) : ℝ :=
  prod3Fun f0 f1 f2 p.1 * ft p.2

lemma contDiff_prod4Cut {f0 f1 f2 ft : ℝ → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) (ht : ContDiff ℝ ∞ ft) :
    ContDiff ℝ ∞ (prod4Cut f0 f1 f2 ft) :=
  ((contDiff_prod3Fun h0 h1 h2).comp contDiff_fst).mul (ht.comp contDiff_snd)

lemma dx_prod4Cut {f0 f1 f2 ft : ℝ → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2)
    (i : Fin 3) (p : E3 × ℝ) :
    dx i (prod4Cut f0 f1 f2 ft) p = pderiv i (prod3Fun f0 f1 f2) p.1 * ft p.2 := by
  have h1' : DifferentiableAt ℝ (prod3Fun f0 f1 f2) p.1 :=
    (contDiff_prod3Fun h0 h1 h2).differentiable (by simp) p.1
  change dx i (fun q => prod3Fun f0 f1 f2 q.1 * ft p.2) p = _
  have hmul := dx_mul (f := fun q : E3 × ℝ => prod3Fun f0 f1 f2 q.1) (g := fun _ : E3 × ℝ => ft p.2)
    h1' (differentiableAt_const _) i
  have h0' : dx i (fun _ : E3 × ℝ => ft p.2) p = 0 := by simp [dx, pderiv]
  rw [hmul, h0', mul_zero, add_zero]; rfl

lemma gradXSq_prod4Cut {f0 f1 f2 ft : ℝ → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) (p : E3 × ℝ) :
    gradXSq (prod4Cut f0 f1 f2 ft) p = gradSq (prod3Fun f0 f1 f2) p.1 * (ft p.2) ^ 2 := by
  dsimp only [gradXSq, gradSq]; simp only [Fin.sum_univ_three, dx_prod4Cut h0 h1 h2]; ring

lemma lapX_prod4Cut {f0 f1 f2 ft : ℝ → ℝ}
    (h0 : ContDiff ℝ ∞ f0) (h1 : ContDiff ℝ ∞ f1) (h2 : ContDiff ℝ ∞ f2) (p : E3 × ℝ) :
    lapX (prod4Cut f0 f1 f2 ft) p = lapScalar (prod3Fun f0 f1 f2) p.1 * ft p.2 := by
  dsimp only [lapX, lapScalar]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hev : (fun x : E3 => dx i (prod4Cut f0 f1 f2 ft) (x, p.2)) =
      fun x => pderiv i (prod3Fun f0 f1 f2) x * ft p.2 :=
    funext fun x => dx_prod4Cut h0 h1 h2 i (x, p.2)
  change pderiv i (fun x => dx i (prod4Cut f0 f1 f2 ft) (x, p.2)) p.1 = _
  rw [hev]
  have hcd1 : DifferentiableAt ℝ (pderiv i (prod3Fun f0 f1 f2)) p.1 :=
    (((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp
      ((contDiff_prod3Fun h0 h1 h2).fderiv_right (m := ∞) (by simp))).differentiable (by simp) p.1)
  have hval := congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) (hcd1.hasFDerivAt.mul_const (ft p.2)).fderiv
  simpa [pderiv, smul_eq_mul, mul_comm] using hval

lemma dt_prod4Cut {f0 f1 f2 ft : ℝ → ℝ} (ht : ContDiff ℝ ∞ ft) (p : E3 × ℝ) :
    dt (prod4Cut f0 f1 f2 ft) p = prod3Fun f0 f1 f2 p.1 * deriv ft p.2 :=
  ((ht.differentiable (by simp) p.2).hasDerivAt.const_mul (prod3Fun f0 f1 f2 p.1)).deriv

lemma tsupport_prod4Cut_cut1_subset {a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 at0 bt0 ct0 dt0 : ℝ}
    (h0a : a0 < b0) (h0c : c0 < d0) (h1a : a1 < b1) (h1c : c1 < d1)
    (h2a : a2 < b2) (h2c : c2 < d2) (hta : at0 < bt0) (htc : ct0 < dt0) :
    tsupport (prod4Cut (cut1 a0 b0 c0 d0) (cut1 a1 b1 c1 d1) (cut1 a2 b2 c2 d2)
      (cut1 at0 bt0 ct0 dt0)) ⊆ box3 a0 d0 a1 d1 a2 d2 ×ˢ Icc at0 dt0 := by
  refine closure_minimal (fun p hp => ?_) ((isCompact_box3 _ _ _ _ _ _).isClosed.prod isClosed_Icc)
  have h0 : p.1 0 ∈ Icc a0 d0 := tsupport_cut1_subset h0a h0c
    (subset_tsupport _ fun h => hp (by simp [prod4Cut, prod3Fun, h]))
  have h1 : p.1 1 ∈ Icc a1 d1 := tsupport_cut1_subset h1a h1c
    (subset_tsupport _ fun h => hp (by simp [prod4Cut, prod3Fun, h]))
  have h2 : p.1 2 ∈ Icc a2 d2 := tsupport_cut1_subset h2a h2c
    (subset_tsupport _ fun h => hp (by simp [prod4Cut, prod3Fun, h]))
  have ht : p.2 ∈ Icc at0 dt0 := tsupport_cut1_subset hta htc
    (subset_tsupport _ fun h => hp (by simp [prod4Cut, h]))
  exact ⟨⟨h0, h1, h2⟩, ht⟩

lemma hasCompactSupport_prod4Cut_cut1 {a0 b0 c0 d0 a1 b1 c1 d1 a2 b2 c2 d2 at0 bt0 ct0 dt0 : ℝ}
    (h0a : a0 < b0) (h0c : c0 < d0) (h1a : a1 < b1) (h1c : c1 < d1)
    (h2a : a2 < b2) (h2c : c2 < d2) (hta : at0 < bt0) (htc : ct0 < dt0) :
    HasCompactSupport (prod4Cut (cut1 a0 b0 c0 d0) (cut1 a1 b1 c1 d1) (cut1 a2 b2 c2 d2)
      (cut1 at0 bt0 ct0 dt0)) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_box3 a0 d0 a1 d1 a2 d2).prod isCompact_Icc)
    fun p hp => tsupport_prod4Cut_cut1_subset h0a h0c h1a h1c h2a h2c hta htc (subset_tsupport _ hp)

lemma prod3Fun_cut1_bounds (f0 f1 f2 : ℝ → ℝ)
    (h0 : ∀ s, 0 ≤ f0 s ∧ f0 s ≤ 1) (h1 : ∀ s, 0 ≤ f1 s ∧ f1 s ≤ 1) (h2 : ∀ s, 0 ≤ f2 s ∧ f2 s ≤ 1)
    (x : E3) : 0 ≤ prod3Fun f0 f1 f2 x ∧ prod3Fun f0 f1 f2 x ≤ 1 := by
  have a0 := h0 (x 0); have a1 := h1 (x 1); have a2 := h2 (x 2)
  dsimp only [prod3Fun]
  exact ⟨mul_nonneg (mul_nonneg a0.1 a1.1) a2.1,
    (mul_le_mul (mul_le_mul a0.2 a1.2 a1.1 zero_le_one) a2.2 a2.1 (by norm_num)).trans (by norm_num)⟩

lemma abs_pderiv_prod3Fun_le {f0 f1 f2 : ℝ → ℝ} {B0 B1 B2 : ℝ}
    (h0c : ContDiff ℝ 1 f0) (h1c : ContDiff ℝ 1 f1) (h2c : ContDiff ℝ 1 f2)
    (h0 : ∀ s, 0 ≤ f0 s ∧ f0 s ≤ 1) (h1 : ∀ s, 0 ≤ f1 s ∧ f1 s ≤ 1) (h2 : ∀ s, 0 ≤ f2 s ∧ f2 s ≤ 1)
    (x : E3)
    (hd0 : |deriv f0 (x 0)| ≤ B0) (hd1 : |deriv f1 (x 1)| ≤ B1) (hd2 : |deriv f2 (x 2)| ≤ B2)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (i : Fin 3) :
    |pderiv i (prod3Fun f0 f1 f2) x| ≤ if i = 0 then B0 else if i = 1 then B1 else B2 := by
  rw [pderiv_prod3Fun h0c h1c h2c x i]
  have a0 := h0 (x 0); have a1 := h1 (x 1); have a2 := h2 (x 2)
  fin_cases i
  · change |deriv f0 (x 0) * f1 (x 1) * f2 (x 2)| ≤ B0
    rw [abs_mul, abs_mul, abs_of_nonneg a1.1, abs_of_nonneg a2.1]
    have m1 := mul_le_mul hd0 a1.2 a1.1 hB0
    have m2 := mul_le_mul m1 a2.2 a2.1 (by linarith)
    linarith
  · change |f0 (x 0) * deriv f1 (x 1) * f2 (x 2)| ≤ B1
    rw [abs_mul, abs_mul, abs_of_nonneg a0.1, abs_of_nonneg a2.1]
    have m1 := mul_le_mul a0.2 hd1 (abs_nonneg _) zero_le_one
    have m2 := mul_le_mul m1 a2.2 a2.1 (by linarith)
    linarith
  · change |f0 (x 0) * f1 (x 1) * deriv f2 (x 2)| ≤ B2
    rw [abs_mul, abs_mul, abs_of_nonneg a0.1, abs_of_nonneg a1.1]
    have m1 := mul_le_mul a0.2 a1.2 a1.1 zero_le_one
    have m2 := mul_le_mul m1 hd2 (abs_nonneg _) (by norm_num)
    linarith

lemma abs_pderiv_pderiv_prod3Fun_le {f0 f1 f2 : ℝ → ℝ} {B0 B1 B2 : ℝ}
    (h0c : ContDiff ℝ ∞ f0) (h1c : ContDiff ℝ ∞ f1) (h2c : ContDiff ℝ ∞ f2)
    (h0 : ∀ s, 0 ≤ f0 s ∧ f0 s ≤ 1) (h1 : ∀ s, 0 ≤ f1 s ∧ f1 s ≤ 1) (h2 : ∀ s, 0 ≤ f2 s ∧ f2 s ≤ 1)
    (x : E3)
    (hd0 : |deriv (deriv f0) (x 0)| ≤ B0) (hd1 : |deriv (deriv f1) (x 1)| ≤ B1)
    (hd2 : |deriv (deriv f2) (x 2)| ≤ B2)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (i : Fin 3) :
    |pderiv i (pderiv i (prod3Fun f0 f1 f2)) x| ≤ if i = 0 then B0 else if i = 1 then B1 else B2 := by
  rw [pderiv_pderiv_prod3Fun h0c h1c h2c x i]
  have a0 := h0 (x 0); have a1 := h1 (x 1); have a2 := h2 (x 2)
  fin_cases i
  · change |deriv (deriv f0) (x 0) * f1 (x 1) * f2 (x 2)| ≤ B0
    rw [abs_mul, abs_mul, abs_of_nonneg a1.1, abs_of_nonneg a2.1]
    have m1 := mul_le_mul hd0 a1.2 a1.1 hB0
    have m2 := mul_le_mul m1 a2.2 a2.1 (by linarith)
    linarith
  · change |f0 (x 0) * deriv (deriv f1) (x 1) * f2 (x 2)| ≤ B1
    rw [abs_mul, abs_mul, abs_of_nonneg a0.1, abs_of_nonneg a2.1]
    have m1 := mul_le_mul a0.2 hd1 (abs_nonneg _) zero_le_one
    have m2 := mul_le_mul m1 a2.2 a2.1 (by linarith)
    linarith
  · change |f0 (x 0) * f1 (x 1) * deriv (deriv f2) (x 2)| ≤ B2
    rw [abs_mul, abs_mul, abs_of_nonneg a0.1, abs_of_nonneg a1.1]
    have m1 := mul_le_mul a0.2 a1.2 a1.1 zero_le_one
    have m2 := mul_le_mul m1 hd2 (abs_nonneg _) (by norm_num)
    linarith

-- Half-space parabolic differential inequality bundle

structure HalfSpaceParabolic (u : E3 → ℝ → E3) (L C : ℝ) : Prop where
  hL : 0 < L
  hC : 0 < C
  hcont : ContinuousOn (fun p : E3 × ℝ => u p.1 p.2) ({x : E3 | 0 < x 0} ×ˢ Icc 0 L)
  hzero : ∀ x : E3, 0 < x 0 → u x 0 = 0
  hdiffT : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, DifferentiableAt ℝ (u x) t
  hcdX : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L, ContDiffAt ℝ 2 (fun y => u y t) x
  hbd : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L,
    ‖u x t‖ + ‖fderiv ℝ (fun y => u y t) x‖ + ‖fderiv ℝ (fderiv ℝ (fun y => u y t)) x‖ ≤ C
  hpde : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 L,
    ‖deriv (u x) t + Δ (fun y => u y t) x‖ ≤ C * (‖u x t‖ + ‖fderiv ℝ (fun y => u y t) x‖)

def uComp (k : Fin 3) (u : E3 → ℝ → E3) (p : E3 × ℝ) : ℝ := (u p.1 p.2) k

def uSq (u : E3 → ℝ → E3) (p : E3 × ℝ) : ℝ := ∑ k : Fin 3, (uComp k u p) ^ 2

def gradUSq (u : E3 → ℝ → E3) (p : E3 × ℝ) : ℝ := ∑ k : Fin 3, gradXSq (uComp k u) p

lemma uSq_eq_norm_sq (u : E3 → ℝ → E3) (p : E3 × ℝ) : uSq u p = ‖u p.1 p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; dsimp only [uSq, uComp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma uSq_nonneg (u : E3 → ℝ → E3) (p : E3 × ℝ) : 0 ≤ uSq u p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradUSq_nonneg (u : E3 → ℝ → E3) (p : E3 × ℝ) : 0 ≤ gradUSq u p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma HalfSpaceParabolic.dt_uComp_eq {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {x : E3} (hx : 0 < x 0) {t : ℝ} (ht : t ∈ Ioo 0 L)
    (k : Fin 3) : dt (uComp k u) (x, t) = (deriv (u x) t) k := by
  have hd : HasDerivAt (fun s : ℝ => (u x s) k) ((deriv (u x) t) k) t :=
    (projE3 k).hasFDerivAt.comp_hasDerivAt t (hu.hdiffT x hx t ht).hasDerivAt
  exact hd.deriv

lemma HalfSpaceParabolic.lapX_uComp_eq {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {x : E3} (hx : 0 < x 0) {t : ℝ} (ht : t ∈ Ioo 0 L)
    (k : Fin 3) : lapX (uComp k u) (x, t) = (Δ (fun y => u y t) x) k :=
  (lapScalar_comp_eq (hu.hcdX x hx t ht) k).symm

lemma HalfSpaceParabolic.parabolicReg {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) (k : Fin 3) :
    ParabolicReg (uComp k u) L (C * C + 4 * C + 1) := by
  have hC := hu.hC
  refine ⟨hu.hL, by positivity, (projE3 k).continuous.comp_continuousOn hu.hcont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht
    exact ((projE3 k).hasFDerivAt.comp_hasDerivAt t (hu.hdiffT x hx t ht).hasDerivAt).differentiableAt
  · intro x hx t ht
    exact (projE3 k).contDiff.contDiffAt.comp x (hu.hcdX x hx t ht)
  · intro x hx t ht
    have h1 : |uComp k u (x, t)| ≤ ‖u x t‖ := by
      simpa [uComp, Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (u x t) k
    have hb := hu.hbd x hx t ht
    have hnn1 := norm_nonneg (fderiv ℝ (fun y => u y t) x)
    have hnn2 := norm_nonneg (fderiv ℝ (fderiv ℝ (fun y => u y t)) x)
    nlinarith [sq_nonneg C]
  · intro x hx t ht i
    have h1 : |dx i (uComp k u) (x, t)| ≤ ‖fderiv ℝ (fun y => u y t) x‖ :=
      pderiv_comp_le_fderiv ((hu.hcdX x hx t ht).differentiableAt (by simp)) i k
    have hb := hu.hbd x hx t ht
    have hnn0 := norm_nonneg (u x t)
    have hnn2 := norm_nonneg (fderiv ℝ (fderiv ℝ (fun y => u y t)) x)
    nlinarith [sq_nonneg C]
  · intro x hx t ht i
    have h1 : |dx i (dx i (uComp k u)) (x, t)| ≤ ‖fderiv ℝ (fderiv ℝ (fun y => u y t)) x‖ :=
      pderiv_pderiv_comp_le_fderiv2 (hu.hcdX x hx t ht) i i k
    have hb := hu.hbd x hx t ht
    have hnn0 := norm_nonneg (u x t)
    have hnn1 := norm_nonneg (fderiv ℝ (fun y => u y t) x)
    nlinarith [sq_nonneg C]
  · intro x hx t ht
    have hb := hu.hbd x hx t ht
    have hp := hu.hpde x hx t ht
    have hnn0 := norm_nonneg (u x t)
    have hnn1 := norm_nonneg (fderiv ℝ (fun y => u y t) x)
    have hnn2 := norm_nonneg (fderiv ℝ (fderiv ℝ (fun y => u y t)) x)
    have hsum_le : |dt (uComp k u) (x, t) + lapX (uComp k u) (x, t)| ≤ C * C := by
      rw [hu.dt_uComp_eq hx ht k, hu.lapX_uComp_eq hx ht k]
      have h1 : |(deriv (u x) t + Δ (fun y => u y t) x) k| ≤ ‖deriv (u x) t + Δ (fun y => u y t) x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (deriv (u x) t + Δ (fun y => u y t) x) k
      have h2 : ‖u x t‖ + ‖fderiv ℝ (fun y => u y t) x‖ ≤ C := by linarith
      have h3 : C * (‖u x t‖ + ‖fderiv ℝ (fun y => u y t) x‖) ≤ C * C :=
        mul_le_mul_of_nonneg_left h2 hC.le
      exact h1.trans (hp.trans h3)
    have hlap_le : |lapX (uComp k u) (x, t)| ≤ 3 * C := by
      dsimp only [lapX]; rw [Fin.sum_univ_three]
      have hd (i : Fin 3) : |dx i (dx i (uComp k u)) (x, t)| ≤ C := by
        have h1 : |dx i (dx i (uComp k u)) (x, t)| ≤ ‖fderiv ℝ (fderiv ℝ (fun y => u y t)) x‖ :=
          pderiv_pderiv_comp_le_fderiv2 (hu.hcdX x hx t ht) i i k
        linarith
      have htri := (abs_add_le (dx 0 (dx 0 (uComp k u)) (x, t) + dx 1 (dx 1 (uComp k u)) (x, t))
        (dx 2 (dx 2 (uComp k u)) (x, t))).trans
        (add_le_add (abs_add_le (dx 0 (dx 0 (uComp k u)) (x, t)) (dx 1 (dx 1 (uComp k u)) (x, t))) le_rfl)
      linarith [hd 0, hd 1, hd 2]
    have htri := abs_add_le (dt (uComp k u) (x, t) + lapX (uComp k u) (x, t)) (-(lapX (uComp k u) (x, t)))
    rw [abs_neg] at htri
    have heq : dt (uComp k u) (x, t) + lapX (uComp k u) (x, t) + -(lapX (uComp k u) (x, t)) =
        dt (uComp k u) (x, t) := by ring
    rw [heq] at htri
    linarith

lemma HalfSpaceParabolic.uSq_le_mul_t_sq {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {x : E3} (hx : 0 < x 0) {t : ℝ} (ht : t ∈ Icc 0 L) :
    uSq u (x, t) ≤ 3 * (C * C + 4 * C + 1) ^ 2 * t ^ 2 := by
  set M := C * C + 4 * C + 1
  have hM : 0 ≤ M := by have := hu.hC; positivity
  have hcomp (k : Fin 3) : |uComp k u (x, t)| ≤ M * t := by
    have hreg := hu.parabolicReg k
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [uComp, hu.hzero x hx]
    · have hc : ContinuousOn (fun s => uComp k u (x, s)) (Icc 0 t) := by
        have h1 : ContinuousOn (fun s => (x, s)) (Icc 0 t) :=
          (continuous_const.prodMk continuous_id).continuousOn
        refine hreg.hcont.comp h1 fun s hs => ⟨hx, hs.1, hs.2.trans ht.2⟩
      have hd : DifferentiableOn ℝ (fun s => uComp k u (x, s)) (Ioo 0 t) := fun s hs =>
        (hreg.hdiffT x hx s ⟨hs.1, hs.2.trans_le ht.2⟩).differentiableWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun s => uComp k u (x, s)) ht_pos hc hd
      have h0 : uComp k u (x, 0) = 0 := by simp [uComp, hu.hzero x hx]
      rw [h0, sub_zero, sub_zero] at hc_eq
      have hval : uComp k u (x, t) = deriv (fun s => uComp k u (x, s)) c * t := by
        field_simp [ht_pos.ne'] at hc_eq; linarith
      rw [hval, abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_right (hreg.hbd_dt x hx c ⟨hc_mem.1, hc_mem.2.trans_le ht.2⟩) ht_pos.le
  dsimp only [uSq]; rw [Fin.sum_univ_three]
  have hsq (k : Fin 3) : (uComp k u (x, t)) ^ 2 ≤ (M * t) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcomp k) 2
  have := hsq 0; have := hsq 1; have := hsq 2
  nlinarith

lemma HalfSpaceParabolic.uSq_le {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {x : E3} (hx : 0 < x 0) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    uSq u (x, t) ≤ C ^ 2 := by
  rw [uSq_eq_norm_sq]
  have hb := hu.hbd x hx t ht
  have h1 : ‖u x t‖ ≤ C := by
    linarith [norm_nonneg (fderiv ℝ (fun y => u y t) x),
      norm_nonneg (fderiv ℝ (fderiv ℝ (fun y => u y t)) x)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma HalfSpaceParabolic.gradUSq_le {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {x : E3} (hx : 0 < x 0) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    gradUSq u (x, t) ≤ 9 * C ^ 2 := by
  have hb := hu.hbd x hx t ht
  have h1 : ‖fderiv ℝ (fun y => u y t) x‖ ≤ C := by
    linarith [norm_nonneg (u x t), norm_nonneg (fderiv ℝ (fderiv ℝ (fun y => u y t)) x)]
  have hd (k i : Fin 3) : (dx i (uComp k u) (x, t)) ^ 2 ≤ C ^ 2 := by
    have hle := (pderiv_comp_le_fderiv ((hu.hcdX x hx t ht).differentiableAt (by simp)) i k).trans h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  dsimp only [gradUSq, gradXSq]
  simp only [Fin.sum_univ_three]
  linarith [hd 0 0, hd 0 1, hd 0 2, hd 1 0, hd 1 1, hd 1 2, hd 2 0, hd 2 1, hd 2 2]

lemma HalfSpaceParabolic.pde_sq_le {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {x : E3} (hx : 0 < x 0) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    (∑ k : Fin 3, (dt (uComp k u) (x, t) + lapX (uComp k u) (x, t)) ^ 2) ≤
      2 * C ^ 2 * (uSq u (x, t) + gradUSq u (x, t)) := by
  have hsum : (∑ k : Fin 3, (dt (uComp k u) (x, t) + lapX (uComp k u) (x, t)) ^ 2) =
      ‖deriv (u x) t + Δ (fun y => u y t) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hu.dt_uComp_eq hx ht k, hu.lapX_uComp_eq hx ht k, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hsum]
  have hp := hu.hpde x hx t ht
  have hsq1 : ‖deriv (u x) t + Δ (fun y => u y t) x‖ ^ 2 ≤
      (C * (‖u x t‖ + ‖fderiv ℝ (fun y => u y t) x‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hsq2 : (‖u x t‖ + ‖fderiv ℝ (fun y => u y t) x‖) ^ 2 ≤
      2 * (‖u x t‖ ^ 2 + ‖fderiv ℝ (fun y => u y t) x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u x t‖ - ‖fderiv ℝ (fun y => u y t) x‖)]
  have hgrad := fderiv_norm_sq_le_sum_gradSq ((hu.hcdX x hx t ht).differentiableAt (by simp))
  have hgrad_eq : (∑ k : Fin 3, gradSq (comp k (fun y => u y t)) x) = gradUSq u (x, t) := rfl
  rw [hgrad_eq] at hgrad
  rw [mul_pow] at hsq1
  rw [uSq_eq_norm_sq]
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  nlinarith

-- Measurability & Integrability of uSq and gradUSq on measurable subsets of D L

lemma HalfSpaceParabolic.aestronglyMeasurable_uSq_on {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {S : Set (E3 × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L) :
    AEStronglyMeasurable (uSq u) (volume.restrict S) := by
  have hcont : ContinuousOn (uSq u) S := by
    have hsub : S ⊆ {x : E3 | 0 < x 0} ×ˢ Icc 0 L :=
      hS_sub.trans (prod_mono Subset.rfl Ioo_subset_Icc_self)
    have hu_c : ContinuousOn (fun p : E3 × ℝ => ‖u p.1 p.2‖ ^ 2) S :=
      (continuous_norm.comp_continuousOn (hu.hcont.mono hsub)).pow 2
    exact hu_c.congr fun p _ => uSq_eq_norm_sq u p
  exact hcont.aestronglyMeasurable hS_meas

lemma HalfSpaceParabolic.aestronglyMeasurable_dx_on {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {S : Set (E3 × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L) (k i : Fin 3) :
    AEStronglyMeasurable (dx i (uComp k u)) (volume.restrict S) := by
  let D : Set (E3 × ℝ) := {x : E3 | 0 < x 0} ×ˢ Ioo 0 L
  have hD_open : IsOpen D := (isOpen_lt continuous_const (projE3 0).continuous).prod isOpen_Ioo
  have hreg := hu.parabolicReg k
  let fD : E3 × ℝ → ℝ := D.indicator (uComp k u)
  have hfD_am : AEStronglyMeasurable fD volume :=
    (aestronglyMeasurable_indicator_iff hD_open.measurableSet).mpr
      ((hreg.hcont.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)).aestronglyMeasurable
        hD_open.measurableSet)
  let q_n : ℕ → E3 × ℝ → ℝ := fun n p =>
    ((n : ℝ) + 1) * (fD (p + (((n : ℝ) + 1)⁻¹ • e i, (0 : ℝ))) - fD p)
  have hqn_am (n : ℕ) : AEStronglyMeasurable (q_n n) volume := by
    have hshift : AEStronglyMeasurable (fun p : E3 × ℝ => fD (p + (((n : ℝ) + 1)⁻¹ • e i, (0 : ℝ)))) volume :=
      hfD_am.comp_measurePreserving (measurePreserving_add_right volume (((n : ℝ) + 1)⁻¹ • e i, (0 : ℝ)))
    exact (hshift.sub hfD_am).const_mul _
  have hlim (p : E3 × ℝ) (hp : p ∈ D) : Tendsto (fun n => q_n n p) atTop (𝓝 (dx i (uComp k u) p)) := by
    have hpos_seq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall fun n => ne_of_gt (by positivity)⟩
    have hline : HasDerivAt (fun s : ℝ => p.1 + s • e i) (e i) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) p.1).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (e i))
      exact h.congr_deriv (by simp)
    have hfx : HasFDerivAt (fun x : E3 => uComp k u (x, p.2))
        (fderiv ℝ (fun x : E3 => uComp k u (x, p.2)) p.1) (p.1 + (0 : ℝ) • e i) := by
      simpa only [zero_smul, add_zero] using
        ((hreg.hcdX p.1 hp.1 p.2 hp.2).differentiableAt (by simp)).hasFDerivAt
    have hdiff : HasDerivAt (fun s : ℝ => uComp k u (p.1 + s • e i, p.2)) (dx i (uComp k u) p) 0 := by
      change HasDerivAt ((fun x : E3 => uComp k u (x, p.2)) ∘ fun s : ℝ => p.1 + s • e i)
        ((fderiv ℝ (fun x : E3 => uComp k u (x, p.2)) p.1) (e i)) 0
      exact hfx.comp_hasDerivAt 0 hline
    have ht1 : Tendsto (fun n : ℕ =>
        ((n : ℝ) + 1) * (uComp k u (p.1 + ((n : ℝ) + 1)⁻¹ • e i, p.2) - uComp k u p))
        atTop (𝓝 (dx i (uComp k u) p)) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hdiff).comp hpos_seq).congr fun n => ?_
      simp [slope, vsub_eq_sub, smul_eq_mul, inv_inv]
    refine ht1.congr' ?_
    have hev : ∀ᶠ n : ℕ in atTop, (p.1 + ((n : ℝ) + 1)⁻¹ • e i, p.2) ∈ D := by
      have ht_pt : Tendsto (fun n : ℕ => (p.1 + ((n : ℝ) + 1)⁻¹ • e i, p.2)) atTop (𝓝 p) := by
        have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h1 : Tendsto (fun n : ℕ => p.1 + ((n : ℝ) + 1)⁻¹ • e i) atTop (𝓝 (p.1 + (0 : ℝ) • e i)) :=
          tendsto_const_nhds.add (h0.smul_const (e i))
        simpa only [zero_smul, add_zero] using h1.prodMk_nhds tendsto_const_nhds
      exact ht_pt.eventually (hD_open.mem_nhds hp)
    exact hev.mono fun n hn => by
      have hadd : p + (((n : ℝ) + 1)⁻¹ • e i, (0 : ℝ)) = (p.1 + ((n : ℝ) + 1)⁻¹ • e i, p.2) := by
        ext <;> simp
      simp only [q_n, hadd, fD, indicator_of_mem hn, indicator_of_mem hp]
  have ham_ind : AEStronglyMeasurable (D.indicator (dx i (uComp k u))) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hqn_am n).indicator hD_open.measurableSet)
      (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ D
    · simp only [indicator_of_mem hp]; exact hlim p hp
    · simp only [indicator_of_notMem hp]; exact tendsto_const_nhds
  have hae : D.indicator (dx i (uComp k u)) =ᵐ[volume.restrict S] dx i (uComp k u) := by
    change ∀ᵐ p ∂(volume.restrict S), D.indicator (dx i (uComp k u)) p = dx i (uComp k u) p
    rw [ae_restrict_iff' hS_meas]
    exact Eventually.of_forall fun p hp => indicator_of_mem (hS_sub hp) _
  exact ham_ind.restrict.congr hae

lemma HalfSpaceParabolic.aestronglyMeasurable_gradUSq_on {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {S : Set (E3 × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L) :
    AEStronglyMeasurable (gradUSq u) (volume.restrict S) := by
  have hk (k : Fin 3) : AEStronglyMeasurable (gradXSq (uComp k u)) (volume.restrict S) := by
    have hi (i : Fin 3) := (hu.aestronglyMeasurable_dx_on hS_meas hS_sub k i).pow 2
    have hrew : gradXSq (uComp k u) =
        ((fun p => (dx 0 (uComp k u) p) ^ 2) + (fun p => (dx 1 (uComp k u) p) ^ 2)) +
          (fun p => (dx 2 (uComp k u) p) ^ 2) := by
      ext p; simp [gradXSq, Fin.sum_univ_three]
    rw [hrew]; exact ((hi 0).add (hi 1)).add (hi 2)
  have hrew : gradUSq u = (gradXSq (uComp 0 u) + gradXSq (uComp 1 u)) + gradXSq (uComp 2 u) := by
    ext p; simp [gradUSq, Fin.sum_univ_three]
  rw [hrew]; exact ((hk 0).add (hk 1)).add (hk 2)

lemma HalfSpaceParabolic.integrableOn_uSq_add_gradUSq {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) {S : Set (E3 × ℝ)} (hS_meas : MeasurableSet S)
    (hS_fin : volume S < (⊤ : ℝ≥0∞)) (hS_sub : S ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L) :
    IntegrableOn (fun p => uSq u p + gradUSq u p) S volume := by
  refine Integrable.mono' (integrableOn_const (C := 10 * C ^ 2) (hs := hS_fin.ne))
    ((hu.aestronglyMeasurable_uSq_on hS_meas hS_sub).add
      (hu.aestronglyMeasurable_gradUSq_on hS_meas hS_sub)) ?_
  rw [ae_restrict_iff' hS_meas]
  exact Eventually.of_forall fun p hp => by
    have hD := hS_sub hp
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (uSq_nonneg u p) (gradUSq_nonneg u p))]
    linarith [hu.uSq_le hD.1 hD.2, hu.gradUSq_le hD.1 hD.2]

-- Helper: integrability of F * G where F is ContinuousOn K, G is bounded measurable on K, and F*G=0 outside K

lemma integrable_prod_on_compact {F G : E3 × ℝ → ℝ} {K : Set (E3 × ℝ)}
    (hK : IsCompact K) (hF_cont : ContinuousOn F K)
    (hG_meas : AEStronglyMeasurable G (volume.restrict K))
    (hG_bd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ K, |G p| ≤ MG)
    (hvan : ∀ p ∉ K, F p * G p = 0) :
    Integrable (fun p => F p * G p) := by
  have hKm := hK.measurableSet
  obtain ⟨BF, hBF⟩ := hK.exists_bound_of_continuousOn hF_cont
  obtain ⟨MG, hMG, hG_le⟩ := hG_bd
  have hmeas_res : AEStronglyMeasurable (fun p => F p * G p) (volume.restrict K) :=
    (hF_cont.aestronglyMeasurable hKm).mul hG_meas
  have hmeas : AEStronglyMeasurable (fun p => F p * G p) volume := by
    refine ((aestronglyMeasurable_indicator_iff hKm).mpr hmeas_res).congr (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ K
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp, hvan p hp]
  refine Integrable.mono'
    ((integrableOn_const (C := max BF 0 * MG) (hs := hK.measure_lt_top.ne)).integrable_indicator hKm)
    hmeas (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
    have hb := hBF p hp; rw [Real.norm_eq_abs] at hb
    exact mul_le_mul (hb.trans (le_max_left _ 0)) (hG_le p hp) (abs_nonneg _) (le_max_right _ 0)
  · rw [indicator_of_notMem hp, hvan p hp, norm_zero]

-- Helper: integrability of scalar Carleman LHS and RHS for chi * uComp k u

lemma integrable_carleman_scalar_L {u : E3 → ℝ → E3} {chi wG wU : E3 × ℝ → ℝ} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L)
    (hwG_cont : ContinuousOn wG (tsupport chi))
    (hwU_cont : ContinuousOn wU (tsupport chi)) (k : Fin 3) :
    Integrable (fun p => wG p * gradXSq (fun q => chi q * uComp k u q) p +
      wU p * (chi p * uComp k u p) ^ 2) := by
  classical
  have hK := hchi_cs.isCompact
  have hKm := hK.measurableSet
  have hreg := hu.parabolicReg k
  have hfk_m : AEStronglyMeasurable (uComp k u) (volume.restrict (tsupport chi)) :=
    (hreg.hcont.mono (hchi_sub.trans (prod_mono Subset.rfl Ioo_subset_Icc_self))).aestronglyMeasurable hKm
  have hprod_dx (i : Fin 3) : Integrable (fun p => wG p * (dx i (fun q => chi q * uComp k u q) p) ^ 2) := by
    have hdx_eq (p : E3 × ℝ) :
        dx i (fun q => chi q * uComp k u q) p =
          if p ∈ tsupport chi then dx i chi p * uComp k u p + chi p * dx i (uComp k u) p else 0 := by
      by_cases hp : p ∈ tsupport chi
      · rw [if_pos hp]
        exact dx_mul (differentiableAt_sliceX (hchi_cd.differentiable (by simp) p))
          ((hreg.hcdX p.1 (hchi_sub hp).1 p.2 (hchi_sub hp).2).differentiableAt (by simp)) i
      · rw [if_neg hp]
        have hzx : (fun x => chi (x, p.2) * uComp k u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          ((continuous_id.prodMk continuous_const).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp hp)).mono fun x hx => by
            change chi (x, p.2) * uComp k u (x, p.2) = 0
            have : chi (x, p.2) = 0 := hx; simp [this]
        simp [dx, pderiv, hzx.fderiv_eq]
    have hmeas_g : AEStronglyMeasurable (fun p => (dx i (fun q => chi q * uComp k u q) p) ^ 2)
        (volume.restrict (tsupport chi)) := by
      have h1 : AEStronglyMeasurable (fun p => dx i chi p * uComp k u p + chi p * dx i (uComp k u) p)
          (volume.restrict (tsupport chi)) :=
        (((contDiff_dx_infty hchi_cd i).continuous.continuousOn.aestronglyMeasurable hKm).mul hfk_m).add
          ((hchi_cd.continuous.continuousOn.aestronglyMeasurable hKm).mul
            (hu.aestronglyMeasurable_dx_on hKm hchi_sub k i))
      refine (h1.pow 2).congr ?_
      change ∀ᵐ p ∂(volume.restrict (tsupport chi)), _
      rw [ae_restrict_iff' hKm]
      exact Eventually.of_forall fun p hp => by simp [hdx_eq p, hp]
    obtain ⟨Bc, hBc⟩ := hK.exists_bound_of_continuousOn hchi_cd.continuous.continuousOn
    obtain ⟨Bdc, hBdc⟩ := hK.exists_bound_of_continuousOn (contDiff_dx_infty hchi_cd i).continuous.continuousOn
    set M_u := C * C + 4 * C + 1
    have hMu_nn : 0 ≤ M_u := by have := hu.hC; positivity
    refine integrable_prod_on_compact hK hwG_cont hmeas_g
      ⟨((max Bdc 0 + max Bc 0) * M_u) ^ 2, sq_nonneg _, fun p hp => ?_⟩
      (fun p hp => by simp [hdx_eq p, hp])
    rw [abs_of_nonneg (sq_nonneg _), hdx_eq p, if_pos hp, ← sq_abs]
    have h1 : |dx i chi p| ≤ max Bdc 0 := by
      have hb := hBdc p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
    have h2 : |chi p| ≤ max Bc 0 := by
      have hb := hBc p hp; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ 0)
    have h3 : |uComp k u p| ≤ M_u := hreg.hbd_f p.1 (hchi_sub hp).1 p.2 (hchi_sub hp).2
    have h4 : |dx i (uComp k u) p| ≤ M_u := hreg.hbd_dx p.1 (hchi_sub hp).1 p.2 (hchi_sub hp).2 i
    have htri := abs_add_le (dx i chi p * uComp k u p) (chi p * dx i (uComp k u) p)
    simp only [abs_mul] at htri
    have ha := mul_le_mul h1 h3 (abs_nonneg _) (le_max_right _ 0)
    have hb := mul_le_mul h2 h4 (abs_nonneg _) (le_max_right _ 0)
    have hsum : |dx i chi p * uComp k u p + chi p * dx i (uComp k u) p| ≤ (max Bdc 0 + max Bc 0) * M_u := by
      have : max Bdc 0 * M_u + max Bc 0 * M_u = (max Bdc 0 + max Bc 0) * M_u := by ring
      linarith
    exact pow_le_pow_left₀ (abs_nonneg _) hsum 2
  have hprod_u : Integrable (fun p => (wU p * (chi p) ^ 2) * (uComp k u p) ^ 2) :=
    integrable_prod_on_compact hK (hwU_cont.mul (hchi_cd.continuous.pow 2).continuousOn) (hfk_m.pow 2)
      ⟨C ^ 2, sq_nonneg C, fun p hp => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 : |uComp k u p| ≤ C := by
          have hle : |uComp k u p| ≤ ‖u p.1 p.2‖ := by
            simpa [uComp, Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (u p.1 p.2) k
          have hu2 := hu.uSq_le (hchi_sub hp).1 (hchi_sub hp).2
          rw [uSq_eq_norm_sq] at hu2
          nlinarith [norm_nonneg (u p.1 p.2), hu.hC]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2⟩
      fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]
  have hrew : (fun p => wG p * gradXSq (fun q => chi q * uComp k u q) p +
      wU p * (chi p * uComp k u p) ^ 2) =
      fun p => ((wG p * (dx 0 (fun q => chi q * uComp k u q) p) ^ 2 +
        wG p * (dx 1 (fun q => chi q * uComp k u q) p) ^ 2) +
        wG p * (dx 2 (fun q => chi q * uComp k u q) p) ^ 2) +
        (wU p * (chi p) ^ 2) * (uComp k u p) ^ 2 := by
    ext p; dsimp only [gradXSq]; simp only [Fin.sum_univ_three]; ring
  rw [hrew]
  exact (((hprod_dx 0).add (hprod_dx 1)).add (hprod_dx 2)).add hprod_u

lemma integrable_carleman_scalar_R {u : E3 → ℝ → E3} {chi wR : E3 × ℝ → ℝ} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L)
    (hwR_cont : ContinuousOn wR (tsupport chi)) (k : Fin 3) :
    Integrable (fun p => wR p *
      (dt (fun q => chi q * uComp k u q) p + lapX (fun q => chi q * uComp k u q) p) ^ 2) := by
  have hK := hchi_cs.isCompact
  have hreg := hu.parabolicReg k
  have hlapchi_c : Continuous (lapX chi) :=
    continuous_finsetSum _ fun i _ => (contDiff_dx_infty (contDiff_dx_infty hchi_cd i) i).continuous
  have hdtchi_c : Continuous (dt chi) := (contDiff_dt_infty hchi_cd).continuous
  by_cases hne : (tsupport chi).Nonempty
  · obtain ⟨f0, K0, M0, hf0, hf0_eq⟩ := exists_globalParabolicReg_of_parabolicReg hreg hK hne hchi_sub
    have hcf_eq : (fun q => chi q * uComp k u q) = fun q => chi q * f0 q := by
      ext q
      by_cases hq : q ∈ tsupport chi
      · rw [hf0_eq q hq]
      · simp [image_eq_zero_of_notMem_tsupport hq]
    rw [hcf_eq]
    have hdt_cf (p : E3 × ℝ) : dt (fun q => chi q * f0 q) p = dt chi p * f0 p + chi p * dt f0 p :=
      dt_mul (differentiableAt_sliceT (hchi_cd.differentiable (by simp) p)) (hf0.hdiffT p.1 p.2)
    have hlap_cf (p : E3 × ℝ) :
        lapX (fun q => chi q * f0 q) p =
          lapX chi p * f0 p + 2 * (∑ i : Fin 3, dx i chi p * dx i f0 p) + chi p * lapX f0 p := by
      dsimp only [lapX]
      have hdxx (i : Fin 3) :
          dx i (dx i (fun q => chi q * f0 q)) p =
            dx i (dx i chi) p * f0 p + 2 * dx i chi p * dx i f0 p + chi p * dx i (dx i f0) p := by
        have hev : (fun x => dx i (fun q => chi q * f0 q) (x, p.2)) =ᶠ[𝓝 p.1]
            fun x => dx i chi (x, p.2) * f0 (x, p.2) + chi (x, p.2) * dx i f0 (x, p.2) :=
          Eventually.of_forall fun x =>
            dx_mul (differentiableAt_sliceX (hchi_cd.differentiable (by simp) (x, p.2)))
              ((hf0.hcdX p.2).differentiable (by simp) x) i
        have hcongr : dx i (dx i (fun q => chi q * f0 q)) p =
            dx i (fun q => dx i chi q * f0 q + chi q * dx i f0 q) p :=
          congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) hev.fderiv_eq
        have dc0 := differentiableAt_sliceX (hchi_cd.differentiable (by simp) p)
        have dc1 := differentiableAt_sliceX ((contDiff_dx_infty hchi_cd i).differentiable (by simp) p)
        have dh0 := (hf0.hcdX p.2).differentiable (by simp) p.1
        have dh1 : DifferentiableAt ℝ (fun x => dx i f0 (x, p.2)) p.1 := by
          have hfd := (hf0.hcdX p.2).fderiv_right (m := 1) (by norm_num)
          exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hfd).differentiable (by simp) p.1
        rw [hcongr, dx_add (dc1.mul dh0) (dc0.mul dh1), dx_mul dc1 dh0, dx_mul dc0 dh1]; ring
      simp_rw [hdxx, Fin.sum_univ_three]; ring
    have hmeas_g : AEStronglyMeasurable
        (fun p => (dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) ^ 2)
        (volume.restrict (tsupport chi)) := by
      have hrew : (fun p => dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) =
          fun p => (dt chi p + lapX chi p) * f0 p +
            2 * (∑ i : Fin 3, dx i chi p * dx i f0 p) + chi p * (dt f0 p + lapX f0 p) := by
        ext p; rw [hdt_cf p, hlap_cf p]; ring
      have hm1 : Measurable (fun p => dt (fun q => chi q * f0 q) p + lapX (fun q => chi q * f0 q) p) := by
        rw [hrew]
        have h1 := ((hdtchi_c.add hlapchi_c).mul hf0.hcont).measurable
        have h2 : Measurable (fun p => 2 * ∑ i : Fin 3, dx i chi p * dx i f0 p) :=
          measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
            (contDiff_dx_infty hchi_cd i).continuous.measurable.mul (hf0.hmeas_dx i))
        have h3 : Measurable (fun p => chi p * (dt f0 p + lapX f0 p)) :=
          hchi_cd.continuous.measurable.mul
            (hf0.hmeas_dt.add (Finset.measurable_sum (Finset.univ : Finset (Fin 3)) fun i _ => hf0.hmeas_dxx i))
        exact (h1.add h2).add h3
      exact (hm1.pow_const 2).aestronglyMeasurable
    obtain ⟨Bc, hBc⟩ := hK.exists_bound_of_continuousOn hchi_cd.continuous.continuousOn
    obtain ⟨Bdt, hBdt⟩ := hK.exists_bound_of_continuousOn hdtchi_c.continuousOn
    obtain ⟨Blap, hBlap⟩ := hK.exists_bound_of_continuousOn hlapchi_c.continuousOn
    obtain ⟨Bd0, hBd0⟩ := hK.exists_bound_of_continuousOn (contDiff_dx_infty hchi_cd 0).continuous.continuousOn
    obtain ⟨Bd1, hBd1⟩ := hK.exists_bound_of_continuousOn (contDiff_dx_infty hchi_cd 1).continuous.continuousOn
    obtain ⟨Bd2, hBd2⟩ := hK.exists_bound_of_continuousOn (contDiff_dx_infty hchi_cd 2).continuous.continuousOn
    set MB : ℝ := max Bdt 0 * M0 + max Blap 0 * M0 +
      2 * (max Bd0 0 + max Bd1 0 + max Bd2 0) * M0 + max Bc 0 * M0 + max Bc 0 * (3 * M0)
    have hdx0 (p : E3 × ℝ) (hp : p ∉ tsupport chi) (i : Fin 3) : dx i chi p = 0 := by
      have hzx : (fun x => chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      simp [dx, pderiv, hzx.fderiv_eq]
    have hdt0 (p : E3 × ℝ) (hp : p ∉ tsupport chi) : dt chi p = 0 := by
      have hzt : (fun t => chi (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      simp [dt, hzt.deriv_eq]
    have hlap0 (p : E3 × ℝ) (hp : p ∉ tsupport chi) : lapX chi p = 0 := by
      dsimp only [lapX]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsub : tsupport (dx i chi) ⊆ tsupport chi :=
        closure_minimal (fun r hr => by by_contra hnr; exact hr (hdx0 r hnr i)) isClosed_closure
      have hzx : (fun x => dx i chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub h))
      change fderiv ℝ (fun x => dx i chi (x, p.2)) p.1 (e i) = 0
      rw [hzx.fderiv_eq]; simp
    refine integrable_prod_on_compact hK hwR_cont hmeas_g ⟨MB ^ 2, sq_nonneg _, fun p hp => ?_⟩
      (fun p hp => by
        rw [hdt_cf p, hlap_cf p, image_eq_zero_of_notMem_tsupport hp, hdt0 p hp, hlap0 p hp]
        simp [hdx0 p hp])
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [hdt_cf p, hlap_cf p]
    have hbc : |chi p| ≤ max Bc 0 := by have h := hBc p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ 0)
    have hbdt : |dt chi p| ≤ max Bdt 0 := by have h := hBdt p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ 0)
    have hblap : |lapX chi p| ≤ max Blap 0 := by have h := hBlap p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ 0)
    have hbd0 : |dx 0 chi p| ≤ max Bd0 0 := by have h := hBd0 p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ 0)
    have hbd1 : |dx 1 chi p| ≤ max Bd1 0 := by have h := hBd1 p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ 0)
    have hbd2 : |dx 2 chi p| ≤ max Bd2 0 := by have h := hBd2 p hp; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ 0)
    have hlap_f0 : |lapX f0 p| ≤ 3 * M0 := by
      dsimp only [lapX]; rw [Fin.sum_univ_three]
      have htri := (abs_add_le (dx 0 (dx 0 f0) p + dx 1 (dx 1 f0) p) (dx 2 (dx 2 f0) p)).trans
        (add_le_add (abs_add_le (dx 0 (dx 0 f0) p) (dx 1 (dx 1 f0) p)) le_rfl)
      linarith [hf0.hbd_dxx 0 p, hf0.hbd_dxx 1 p, hf0.hbd_dxx 2 p]
    have hsum_d : |2 * ∑ i : Fin 3, dx i chi p * dx i f0 p| ≤
        2 * (max Bd0 0 + max Bd1 0 + max Bd2 0) * M0 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Fin.sum_univ_three]
      have htri := (abs_add_le (dx 0 chi p * dx 0 f0 p + dx 1 chi p * dx 1 f0 p)
        (dx 2 chi p * dx 2 f0 p)).trans
        (add_le_add (abs_add_le (dx 0 chi p * dx 0 f0 p) (dx 1 chi p * dx 1 f0 p)) le_rfl)
      simp only [abs_mul] at htri
      have a0 := mul_le_mul hbd0 (hf0.hbd_dx 0 p) (abs_nonneg _) (le_max_right _ 0)
      have a1 := mul_le_mul hbd1 (hf0.hbd_dx 1 p) (abs_nonneg _) (le_max_right _ 0)
      have a2 := mul_le_mul hbd2 (hf0.hbd_dx 2 p) (abs_nonneg _) (le_max_right _ 0)
      have hdist : 2 * (max Bd0 0 * M0 + max Bd1 0 * M0 + max Bd2 0 * M0) =
          2 * (max Bd0 0 + max Bd1 0 + max Bd2 0) * M0 := by ring
      linarith
    have h1 := mul_le_mul hbdt (hf0.hbd_f p) (abs_nonneg _) (le_max_right _ 0)
    have h2 := mul_le_mul hblap (hf0.hbd_f p) (abs_nonneg _) (le_max_right _ 0)
    have h3 := mul_le_mul hbc (hf0.hbd_dt p) (abs_nonneg _) (le_max_right _ 0)
    have h4 := mul_le_mul hbc hlap_f0 (abs_nonneg _) (le_max_right _ 0)
    have ht1 := abs_add_le (dt chi p * f0 p + chi p * dt f0 p)
      (lapX chi p * f0 p + 2 * ∑ i : Fin 3, dx i chi p * dx i f0 p + chi p * lapX f0 p)
    have ht2 := abs_add_le (dt chi p * f0 p) (chi p * dt f0 p)
    have ht3 := abs_add_le (lapX chi p * f0 p + 2 * ∑ i : Fin 3, dx i chi p * dx i f0 p) (chi p * lapX f0 p)
    have ht4 := abs_add_le (lapX chi p * f0 p) (2 * ∑ i : Fin 3, dx i chi p * dx i f0 p)
    rw [abs_mul (dt chi p), abs_mul (chi p)] at ht2
    rw [abs_mul (chi p)] at ht3
    rw [abs_mul (lapX chi p)] at ht4
    dsimp only [MB]; linarith only [h1, h2, h3, h4, hsum_d, ht1, ht2, ht3, ht4]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hchi0 : chi = 0 := by
      ext q; by_contra hq
      have : q ∈ tsupport chi := subset_tsupport chi hq
      rw [hne] at this; exact this
    have hz : (fun p => wR p * (dt (fun q => chi q * uComp k u q) p +
        lapX (fun q => chi q * uComp k u q) p) ^ 2) = 0 := by
      ext p; simp [hchi0, dt, lapX, dx, pderiv]
    rw [hz]; exact integrable_zero _ _ _

-- Pointwise commutator bound for one scalar component

lemma pointwise_commutator_bound {u : E3 → ℝ → E3} {chi : E3 × ℝ → ℝ} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) (hchi_cd : ContDiff ℝ ∞ chi)
    {p : E3 × ℝ} (hD : p ∈ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L) (k : Fin 3) :
    (dt (fun q => chi q * uComp k u q) p + lapX (fun q => chi q * uComp k u q) p) ^ 2 ≤
      2 * (chi p) ^ 2 * (dt (uComp k u) p + lapX (uComp k u) p) ^ 2 +
      4 * (dt chi p) ^ 2 * (uComp k u p) ^ 2 +
      16 * (lapX chi p) ^ 2 * (uComp k u p) ^ 2 +
      64 * gradXSq chi p * gradXSq (uComp k u) p := by
  have hreg := hu.parabolicReg k
  have hdt_k : dt (fun q => chi q * uComp k u q) p =
      dt chi p * uComp k u p + chi p * dt (uComp k u) p :=
    dt_mul (differentiableAt_sliceT (hchi_cd.differentiable (by simp) p))
      (hreg.hdiffT p.1 hD.1 p.2 hD.2)
  have hlap_k : lapX (fun q => chi q * uComp k u q) p =
      lapX chi p * uComp k u p + 2 * (∑ i : Fin 3, dx i chi p * dx i (uComp k u) p) +
      chi p * lapX (uComp k u) p := by
    dsimp only [lapX]
    have hdxx (i : Fin 3) :
        dx i (dx i (fun q => chi q * uComp k u q)) p =
          dx i (dx i chi) p * uComp k u p + 2 * dx i chi p * dx i (uComp k u) p +
          chi p * dx i (dx i (uComp k u)) p := by
      have hOpenX : IsOpen {x : E3 | 0 < x 0} := isOpen_lt continuous_const (projE3 0).continuous
      have hev : (fun x => dx i (fun q => chi q * uComp k u q) (x, p.2)) =ᶠ[𝓝 p.1]
          fun x => dx i chi (x, p.2) * uComp k u (x, p.2) + chi (x, p.2) * dx i (uComp k u) (x, p.2) :=
        (hOpenX.eventually_mem hD.1).mono fun x hx =>
          dx_mul (differentiableAt_sliceX (hchi_cd.differentiable (by simp) (x, p.2)))
            ((hreg.hcdX x hx p.2 hD.2).differentiableAt (by simp)) i
      have hcongr : dx i (dx i (fun q => chi q * uComp k u q)) p =
          dx i (fun q => dx i chi q * uComp k u q + chi q * dx i (uComp k u) q) p :=
        congrArg (fun L : E3 →L[ℝ] ℝ => L (e i)) hev.fderiv_eq
      have dc0 := differentiableAt_sliceX (hchi_cd.differentiable (by simp) p)
      have dc1 := differentiableAt_sliceX ((contDiff_dx_infty hchi_cd i).differentiable (by simp) p)
      have df0 := (hreg.hcdX p.1 hD.1 p.2 hD.2).differentiableAt (by simp)
      have df1 : DifferentiableAt ℝ (fun x => dx i (uComp k u) (x, p.2)) p.1 := by
        have hfd := (hreg.hcdX p.1 hD.1 p.2 hD.2).fderiv_right (m := 1) (by norm_num)
        exact (ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt.comp p.1
          (hfd.differentiableAt (by simp))
      rw [hcongr, dx_add (dc1.mul df0) (dc0.mul df1), dx_mul dc1 df0, dx_mul dc0 df1]; ring
    simp_rw [hdxx, Fin.sum_univ_three]; ring
  rw [hdt_k, hlap_k]
  set A := chi p * (dt (uComp k u) p + lapX (uComp k u) p)
  set B := dt chi p * uComp k u p
  set D0 := lapX chi p * uComp k u p
  set E0 := 2 * dx 0 chi p * dx 0 (uComp k u) p
  set E1 := 2 * dx 1 chi p * dx 1 (uComp k u) p
  set E2 := 2 * dx 2 chi p * dx 2 (uComp k u) p
  have hrew : dt chi p * uComp k u p + chi p * dt (uComp k u) p +
      (lapX chi p * uComp k u p + 2 * ∑ i : Fin 3, dx i chi p * dx i (uComp k u) p +
        chi p * lapX (uComp k u) p) = A + (B + (D0 + (E0 + E1 + E2))) := by
    dsimp only [A, B, D0, E0, E1, E2]; simp only [Fin.sum_univ_three]; ring
  rw [hrew]
  have h1 : (A + (B + (D0 + (E0 + E1 + E2)))) ^ 2 ≤ 2 * A ^ 2 + 2 * (B + (D0 + (E0 + E1 + E2))) ^ 2 := by
    nlinarith [sq_nonneg (A - (B + (D0 + (E0 + E1 + E2))))]
  have h2 : (B + (D0 + (E0 + E1 + E2))) ^ 2 ≤ 2 * B ^ 2 + 2 * (D0 + (E0 + E1 + E2)) ^ 2 := by
    nlinarith [sq_nonneg (B - (D0 + (E0 + E1 + E2)))]
  have h3 : (D0 + (E0 + E1 + E2)) ^ 2 ≤ 4 * (D0 ^ 2 + E0 ^ 2 + E1 ^ 2 + E2 ^ 2) := by
    have ha : (D0 + E0 + (E1 + E2)) ^ 2 ≤ 2 * (D0 + E0) ^ 2 + 2 * (E1 + E2) ^ 2 := by
      nlinarith [sq_nonneg ((D0 + E0) - (E1 + E2))]
    have hb : (D0 + E0) ^ 2 ≤ 2 * (D0 ^ 2 + E0 ^ 2) := by nlinarith [sq_nonneg (D0 - E0)]
    have hc : (E1 + E2) ^ 2 ≤ 2 * (E1 ^ 2 + E2 ^ 2) := by nlinarith [sq_nonneg (E1 - E2)]
    have heq : D0 + (E0 + E1 + E2) = D0 + E0 + (E1 + E2) := by ring
    rw [heq]; linarith only [ha, hb, hc]
  have hE_le : E0 ^ 2 + E1 ^ 2 + E2 ^ 2 ≤ 4 * gradXSq chi p * gradXSq (uComp k u) p := by
    dsimp only [E0, E1, E2, gradXSq]
    simp only [Fin.sum_univ_three]
    have s01 := sq_nonneg (dx 0 chi p * dx 1 (uComp k u) p)
    have s02 := sq_nonneg (dx 0 chi p * dx 2 (uComp k u) p)
    have s10 := sq_nonneg (dx 1 chi p * dx 0 (uComp k u) p)
    have s12 := sq_nonneg (dx 1 chi p * dx 2 (uComp k u) p)
    have s20 := sq_nonneg (dx 2 chi p * dx 0 (uComp k u) p)
    have s21 := sq_nonneg (dx 2 chi p * dx 1 (uComp k u) p)
    have hexp : 4 * (dx 0 chi p ^ 2 + dx 1 chi p ^ 2 + dx 2 chi p ^ 2) *
        (dx 0 (uComp k u) p ^ 2 + dx 1 (uComp k u) p ^ 2 + dx 2 (uComp k u) p ^ 2) -
        ((2 * dx 0 chi p * dx 0 (uComp k u) p) ^ 2 + (2 * dx 1 chi p * dx 1 (uComp k u) p) ^ 2 +
          (2 * dx 2 chi p * dx 2 (uComp k u) p) ^ 2) =
        4 * ((dx 0 chi p * dx 1 (uComp k u) p) ^ 2 + (dx 0 chi p * dx 2 (uComp k u) p) ^ 2 +
          (dx 1 chi p * dx 0 (uComp k u) p) ^ 2 + (dx 1 chi p * dx 2 (uComp k u) p) ^ 2 +
          (dx 2 chi p * dx 0 (uComp k u) p) ^ 2 + (dx 2 chi p * dx 1 (uComp k u) p) ^ 2) := by ring
    linarith only [s01, s02, s10, s12, s20, s21, hexp]
  have hA2 : A ^ 2 = (chi p) ^ 2 * (dt (uComp k u) p + lapX (uComp k u) p) ^ 2 := by dsimp only [A]; ring
  have hB2 : B ^ 2 = (dt chi p) ^ 2 * (uComp k u p) ^ 2 := by dsimp only [B]; ring
  have hD2 : D0 ^ 2 = (lapX chi p) ^ 2 * (uComp k u p) ^ 2 := by dsimp only [D0]; ring
  linarith only [h1, h2, h3, hE_le, hA2, hB2, hD2]

-- Master absorbed vector Carleman inequality (short, fast, shared by Step 1 and Step 2!)

lemma vector_carleman_absorbed {u : E3 → ℝ → E3} {chi wG wU wR : E3 × ℝ → ℝ} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C)
    (hchi_cd : ContDiff ℝ ∞ chi) (hchi_cs : HasCompactSupport chi)
    (hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L)
    (hwG_cont : ContinuousOn wG (tsupport chi))
    (hwU_cont : ContinuousOn wU (tsupport chi))
    (hwR_cont : ContinuousOn wR (tsupport chi))
    (hwR_nn : ∀ p ∈ tsupport chi, 0 ≤ wR p)
    (hwG_abs : ∀ p ∈ tsupport chi, 16 * C ^ 2 * wR p ≤ wG p)
    (hwU_abs : ∀ p ∈ tsupport chi, 8 * C ^ 2 * wR p ≤ wU p)
    (hcarl : ∀ k : Fin 3,
      ∫ p : E3 × ℝ, (wG p * gradXSq (fun q => chi q * uComp k u q) p +
          wU p * (chi p * uComp k u p) ^ 2) ≤
        ∫ p : E3 × ℝ, wR p *
          (dt (fun q => chi q * uComp k u q) p + lapX (fun q => chi q * uComp k u q) p) ^ 2) :
    ∫ p : E3 × ℝ,
      ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) ≤
    ∫ p : E3 × ℝ,
      (wG p * gradXSq chi p * uSq u p +
       4 * wR p * (dt chi p) ^ 2 * uSq u p +
       16 * wR p * (lapX chi p) ^ 2 * uSq u p +
       64 * wR p * gradXSq chi p * gradUSq u p) := by
  have hK := hchi_cs.isCompact
  have hKm := hK.measurableSet
  have hdx_chi_zero {p : E3 × ℝ} (hp : p ∉ tsupport chi) (i : Fin 3) : dx i chi p = 0 := by
    have hzx : (fun x => chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dx, pderiv, hzx.fderiv_eq]
  have hdt_chi_zero {p : E3 × ℝ} (hp : p ∉ tsupport chi) : dt chi p = 0 := by
    have hzt : (fun t => chi (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dt, hzt.deriv_eq]
  have hlap_chi_zero {p : E3 × ℝ} (hp : p ∉ tsupport chi) : lapX chi p = 0 := by
    dsimp only [lapX]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub : tsupport (dx i chi) ⊆ tsupport chi :=
      closure_minimal (fun r hr => by by_contra hnr; exact hr (hdx_chi_zero hnr i)) isClosed_closure
    have hzx : (fun x => dx i chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub h))
    change fderiv ℝ (fun x => dx i chi (x, p.2)) p.1 (e i) = 0
    rw [hzx.fderiv_eq]; simp
  have hgrad_chi_zero {p : E3 × ℝ} (hp : p ∉ tsupport chi) : gradXSq chi p = 0 := by
    dsimp only [gradXSq]; simp [hdx_chi_zero hp]
  have huSq_m := hu.aestronglyMeasurable_uSq_on hKm hchi_sub
  have hgSq_m := hu.aestronglyMeasurable_gradUSq_on hKm hchi_sub
  have huSq_bd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ tsupport chi, |uSq u p| ≤ MG :=
    ⟨C ^ 2, sq_nonneg C, fun p hp => by
      rw [abs_of_nonneg (uSq_nonneg u p)]; exact hu.uSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
  have hgSq_bd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ tsupport chi, |gradUSq u p| ≤ MG :=
    ⟨9 * C ^ 2, by positivity, fun p hp => by
      rw [abs_of_nonneg (gradUSq_nonneg u p)]; exact hu.gradUSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
  have hgradchi_c : Continuous (gradXSq chi) :=
    continuous_finsetSum _ fun i _ => ((contDiff_dx_infty hchi_cd i).continuous).pow 2
  have hlapchi_c : Continuous (lapX chi) :=
    continuous_finsetSum _ fun i _ => (contDiff_dx_infty (contDiff_dx_infty hchi_cd i) i).continuous
  have hdtchi_c : Continuous (dt chi) := (contDiff_dt_infty hchi_cd).continuous
  have hint_L : Integrable (fun p =>
      (1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) :=
    (integrable_prod_on_compact hK ((continuousOn_const.mul hwG_cont).mul (hchi_cd.continuous.pow 2).continuousOn)
      hgSq_m hgSq_bd fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]).add
    (integrable_prod_on_compact hK ((continuousOn_const.mul hwU_cont).mul (hchi_cd.continuous.pow 2).continuousOn)
      huSq_m huSq_bd fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp])
  have hint_R : Integrable (fun p =>
      wG p * gradXSq chi p * uSq u p + 4 * wR p * (dt chi p) ^ 2 * uSq u p +
      16 * wR p * (lapX chi p) ^ 2 * uSq u p + 64 * wR p * gradXSq chi p * gradUSq u p) :=
    (((integrable_prod_on_compact hK (hwG_cont.mul hgradchi_c.continuousOn) huSq_m huSq_bd
        fun p hp => by simp [hgrad_chi_zero hp]).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul (hdtchi_c.pow 2).continuousOn)
        huSq_m huSq_bd fun p hp => by simp [hdt_chi_zero hp])).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul (hlapchi_c.pow 2).continuousOn)
        huSq_m huSq_bd fun p hp => by simp [hlap_chi_zero hp])).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul hgradchi_c.continuousOn)
        hgSq_m hgSq_bd fun p hp => by simp [hgrad_chi_zero hp])
  have hint_sL : Integrable (fun p => ∑ k : Fin 3,
      (wG p * gradXSq (fun q => chi q * uComp k u q) p + wU p * (chi p * uComp k u p) ^ 2)) :=
    integrable_finsetSum _ fun k _ => integrable_carleman_scalar_L hu hchi_cd hchi_cs hchi_sub hwG_cont hwU_cont k
  have hint_sR : Integrable (fun p => ∑ k : Fin 3,
      wR p * (dt (fun q => chi q * uComp k u q) p + lapX (fun q => chi q * uComp k u q) p) ^ 2) :=
    integrable_finsetSum _ fun k _ => integrable_carleman_scalar_R hu hchi_cd hchi_cs hchi_sub hwR_cont k
  have hsum_carl :
      ∫ p : E3 × ℝ, ∑ k : Fin 3,
        (wG p * gradXSq (fun q => chi q * uComp k u q) p + wU p * (chi p * uComp k u p) ^ 2) ≤
      ∫ p : E3 × ℝ, ∑ k : Fin 3,
        wR p * (dt (fun q => chi q * uComp k u q) p + lapX (fun q => chi q * uComp k u q) p) ^ 2 := by
    rw [integral_finsetSum _ fun k _ =>
        integrable_carleman_scalar_L hu hchi_cd hchi_cs hchi_sub hwG_cont hwU_cont k,
      integral_finsetSum _ fun k _ =>
        integrable_carleman_scalar_R hu hchi_cd hchi_cs hchi_sub hwR_cont k]
    exact Finset.sum_le_sum fun k _ => hcarl k
  have hpt_comb (p : E3 × ℝ) :
      ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) -
      (wG p * gradXSq chi p * uSq u p + 4 * wR p * (dt chi p) ^ 2 * uSq u p +
        16 * wR p * (lapX chi p) ^ 2 * uSq u p + 64 * wR p * gradXSq chi p * gradUSq u p) ≤
      (∑ k : Fin 3, (wG p * gradXSq (fun q => chi q * uComp k u q) p +
          wU p * (chi p * uComp k u p) ^ 2)) -
      (∑ k : Fin 3, wR p *
          (dt (fun q => chi q * uComp k u q) p + lapX (fun q => chi q * uComp k u q) p) ^ 2) := by
    by_cases hp : p ∈ tsupport chi
    · have hD := hchi_sub hp
      have hwR0 := hwR_nn p hp
      have hwG_le := hwG_abs p hp
      have hwU_le := hwU_abs p hp
      have hwG0 : 0 ≤ wG p := le_trans (by positivity) hwG_le
      have hgrad_low (k : Fin 3) :
          (1 / 2) * (chi p) ^ 2 * gradXSq (uComp k u) p - gradXSq chi p * (uComp k u p) ^ 2 ≤
            gradXSq (fun q => chi q * uComp k u q) p := by
        have hreg := hu.parabolicReg k
        dsimp only [gradXSq]
        have hi (i : Fin 3) :
            (1 / 2) * (chi p) ^ 2 * (dx i (uComp k u) p) ^ 2 - (dx i chi p) ^ 2 * (uComp k u p) ^ 2 ≤
              (dx i (fun q => chi q * uComp k u q) p) ^ 2 := by
          rw [dx_mul (differentiableAt_sliceX (hchi_cd.differentiable (by simp) p))
            ((hreg.hcdX p.1 hD.1 p.2 hD.2).differentiableAt (by simp)) i]
          nlinarith [sq_nonneg (chi p * dx i (uComp k u) p + 2 * (dx i chi p * uComp k u p))]
        simp only [Fin.sum_univ_three]; linarith only [hi 0, hi 1, hi 2]
      have hLHS_low :
          (1 / 2) * wG p * (chi p) ^ 2 * gradUSq u p - wG p * gradXSq chi p * uSq u p +
            wU p * (chi p) ^ 2 * uSq u p ≤
          ∑ k : Fin 3, (wG p * gradXSq (fun q => chi q * uComp k u q) p +
            wU p * (chi p * uComp k u p) ^ 2) := by
        have h1 (k : Fin 3) :
            (1 / 2) * wG p * (chi p) ^ 2 * gradXSq (uComp k u) p -
              wG p * gradXSq chi p * (uComp k u p) ^ 2 + wU p * (chi p) ^ 2 * (uComp k u p) ^ 2 ≤
            wG p * gradXSq (fun q => chi q * uComp k u q) p + wU p * (chi p * uComp k u p) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left (hgrad_low k) hwG0
          rw [mul_pow]; linarith only [hm]
        dsimp only [gradUSq, uSq]; simp only [Fin.sum_univ_three]; linarith only [h1 0, h1 1, h1 2]
      have hRHS_sum :
          (∑ k : Fin 3, wR p *
            (dt (fun q => chi q * uComp k u q) p + lapX (fun q => chi q * uComp k u q) p) ^ 2) ≤
          4 * C ^ 2 * wR p * (chi p) ^ 2 * (uSq u p + gradUSq u p) +
          4 * wR p * (dt chi p) ^ 2 * uSq u p +
          16 * wR p * (lapX chi p) ^ 2 * uSq u p +
          64 * wR p * gradXSq chi p * gradUSq u p := by
        have hpde := hu.pde_sq_le hD.1 hD.2
        have h1 (k : Fin 3) := mul_le_mul_of_nonneg_left (pointwise_commutator_bound hu hchi_cd hD k) hwR0
        have hpde_mul := mul_le_mul_of_nonneg_left hpde (mul_nonneg (by positivity : 0 ≤ 2 * wR p) (sq_nonneg (chi p)))
        dsimp only [uSq, gradUSq] at hpde_mul ⊢
        simp only [Fin.sum_univ_three] at h1 hpde_mul ⊢
        linarith only [h1 0, h1 1, h1 2, hpde_mul]
      have habs_G : 4 * C ^ 2 * wR p * (chi p) ^ 2 * gradUSq u p ≤
          (1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p := by
        have hm := mul_le_mul_of_nonneg_right (show 4 * C ^ 2 * wR p ≤ (1 / 4) * wG p by linarith only [hwG_le])
          (mul_nonneg (sq_nonneg (chi p)) (gradUSq_nonneg u p))
        linarith only [hm]
      have habs_U : 4 * C ^ 2 * wR p * (chi p) ^ 2 * uSq u p ≤
          (1 / 2) * wU p * (chi p) ^ 2 * uSq u p := by
        have hm := mul_le_mul_of_nonneg_right (show 4 * C ^ 2 * wR p ≤ (1 / 2) * wU p by linarith only [hwU_le])
          (mul_nonneg (sq_nonneg (chi p)) (uSq_nonneg u p))
        linarith only [hm]
      linarith only [hLHS_low, hRHS_sum, habs_G, habs_U]
    · have hprod0 (k : Fin 3) : (fun q => chi q * uComp k u q) =ᶠ[𝓝 p] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hp).mono fun q hq => by
          change chi q * uComp k u q = 0
          have : chi q = 0 := hq; simp [this]
      have hdx0 (k i : Fin 3) : dx i (fun q => chi q * uComp k u q) p = 0 := by
        have hzx : (fun x => chi (x, p.2) * uComp k u (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually (hprod0 k)
        simp [dx, pderiv, hzx.fderiv_eq]
      have hdt0 (k : Fin 3) : dt (fun q => chi q * uComp k u q) p = 0 := by
        have hzt : (fun t => chi (p.1, t) * uComp k u (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
          (continuous_const.prodMk continuous_id).continuousAt.eventually (hprod0 k)
        simp [dt, hzt.deriv_eq]
      have hlap0 (k : Fin 3) : lapX (fun q => chi q * uComp k u q) p = 0 := by
        dsimp only [lapX]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hsub : tsupport (dx i (fun q => chi q * uComp k u q)) ⊆ tsupport chi :=
          closure_minimal (fun r hr => by
            by_contra hnr
            have hzx : (fun x => chi (x, r.2) * uComp k u (x, r.2)) =ᶠ[𝓝 r.1] 0 :=
              ((continuous_id.prodMk continuous_const).continuousAt.eventually
                (notMem_tsupport_iff_eventuallyEq.mp hnr)).mono fun x hx => by
                change chi (x, r.2) * uComp k u (x, r.2) = 0
                have : chi (x, r.2) = 0 := hx; simp [this]
            exact hr (by simp [dx, pderiv, hzx.fderiv_eq])) isClosed_closure
        have hzx : (fun x => dx i (fun q => chi q * uComp k u q) (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
          (continuous_id.prodMk continuous_const).continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub h))
        change fderiv ℝ (fun x => dx i (fun q => chi q * uComp k u q) (x, p.2)) p.1 (e i) = 0
        rw [hzx.fderiv_eq]; simp
      simp [image_eq_zero_of_notMem_tsupport hp, hgrad_chi_zero hp, hdx_chi_zero hp,
        hdt_chi_zero hp, hlap_chi_zero hp, gradXSq, hdx0, hdt0, hlap0, Fin.sum_univ_three]
  have hmono := integral_mono (hint_L.sub hint_R) (hint_sL.sub hint_sR) hpt_comb
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub hint_L hint_R, integral_sub hint_sL hint_sR] at hmono
  linarith only [hmono, hsum_carl]

-- Step 1 modularized helpers (Weight 1 absorbed Carleman, LHS lower bound, RHS upper bound)

def step1Chi (y : E3) (R eps T0 : ℝ) : E3 × ℝ → ℝ :=
  prod4Cut
    (cut1 (y 0 - R) (y 0 - R / 2) (y 0 + R / 2) (y 0 + R))
    (cut1 (y 1 - R) (y 1 - R / 2) (y 1 + R / 2) (y 1 + R))
    (cut1 (y 2 - R) (y 2 - R / 2) (y 2 + R / 2) (y 2 + R))
    (cut1 eps (2 * eps) (T0 / 2) T0)

lemma step1_weight1_absorbed {u : E3 → ℝ → E3} {L C eps : ℝ} {y : E3}
    (hu : HalfSpaceParabolic u L C) (hy : 64 ≤ y 0)
    (heps : 0 < eps) (h2eps_lt : 2 * eps < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 2) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let delta := T0 / 4
    let R := y 0 / 2
    let beta := R ^ 2 * T0 ^ 2 / 1024
    let chi := step1Chi y R eps T0
    let wG : E3 × ℝ → ℝ := fun p => (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p)
    let wU : E3 × ℝ → ℝ := fun p => (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p)
    let wR : E3 × ℝ → ℝ := fun p => mu1 delta p.2 * Real.exp (2 * phi1 y delta beta p)
    ∫ p : E3 × ℝ,
      ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) ≤
    ∫ p : E3 × ℝ,
      (wG p * gradXSq chi p * uSq u p +
       4 * wR p * (dt chi p) ^ 2 * uSq u p +
       16 * wR p * (lapX chi p) ^ 2 * uSq u p +
       64 * wR p * gradXSq chi p * gradUSq u p) := by
  intro T0 delta R beta chi wG wU wR
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT0_le_C : T0 ≤ 1 / (32 * C ^ 2 + 32) := min_le_right _ _
  have hT0_le_32 : T0 ≤ 1 / 32 :=
    hT0_le_C.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg C]))
  have hT0_C_mul : (32 * C ^ 2 + 32) * T0 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hT0_le_C (by positivity : 0 ≤ 32 * C ^ 2 + 32)
    rwa [mul_one_div_cancel (by positivity : (32 * C ^ 2 + 32) ≠ 0)] at this
  have hdelta_pos : 0 < delta := by dsimp only [delta]; positivity
  have hR_ge : 32 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hbeta_pos : 0 < beta := by dsimp only [beta]; positivity
  have h2eps_lt_T02 : 2 * eps < T0 / 2 := h2eps_lt
  have hchi_cd : ContDiff ℝ ∞ chi :=
    contDiff_prod4Cut (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _)
  have hchi_supp_box : tsupport chi ⊆
      box3 (y 0 - R) (y 0 + R) (y 1 - R) (y 1 + R) (y 2 - R) (y 2 + R) ×ˢ Icc eps T0 :=
    tsupport_prod4Cut_cut1_subset (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hchi_cs : HasCompactSupport chi :=
    hasCompactSupport_prod4Cut_cut1 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp => by
    have hb := hchi_supp_box hp
    exact ⟨show 0 < p.1 0 by have := hb.1.1.1; dsimp only [R] at this; linarith,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + delta ≠ 0 := by
    have := (hchi_sub hp).2.1; linarith
  have hphi_cont : ContinuousOn (phi1 y delta beta) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + delta) p := continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => ∑ i : Fin 3, (q.1 i - y i) ^ 2) p := by
      have hc (i : Fin 3) : ContinuousAt (fun q : E3 × ℝ => (q.1 i - y i) ^ 2) p :=
        (((projE3 i).continuous.continuousAt.comp continuousAt_fst).sub continuousAt_const).pow 2
      simpa only [Fin.sum_univ_three] using ((hc 0).fun_add (hc 1)).fun_add (hc 2)
    exact ((continuousAt_const.div (h1.pow 3) (pow_ne_zero 3 (htau_ne p hp))).sub
      (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))).continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi1 y delta beta p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu1 delta p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG_cont : ContinuousOn wG (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwU_cont : ContinuousOn wU (tsupport chi) :=
    ((continuousOn_const.mul hmu_cont).div ((continuous_snd.add continuous_const).pow 5).continuousOn
      fun p hp => pow_ne_zero 5 (htau_ne p hp)).mul hexp_cont
  have hwR_cont : ContinuousOn wR (tsupport chi) := hmu_cont.mul hexp_cont
  have hwR_nn (p : E3 × ℝ) (hp : p ∈ tsupport chi) : 0 ≤ wR p :=
    mul_nonneg (pow_nonneg (by linarith [(hchi_sub hp).2.1]) 3) (Real.exp_pos _).le
  have hwG_abs (p : E3 × ℝ) (hp : p ∈ tsupport chi) : 16 * C ^ 2 * wR p ≤ wG p := by
    have hb := hchi_supp_box hp
    have htau_pos : 0 < p.2 + delta := by linarith [hb.2.1]
    have htau_le : p.2 + delta ≤ 5 * T0 / 4 := by dsimp only [delta]; linarith [hb.2.2]
    have h1 : 16 * C ^ 2 ≤ 1 / (p.2 + delta) := by
      rw [le_div_iff₀ htau_pos]
      have : 16 * C ^ 2 * (p.2 + delta) ≤ 20 * C ^ 2 * T0 := by nlinarith [sq_nonneg C]
      nlinarith
    have hrew : wG p = (1 / (p.2 + delta)) * wR p := by dsimp only [wG, wR]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right h1 (hwR_nn p hp)
  have hwU_abs (p : E3 × ℝ) (hp : p ∈ tsupport chi) : 8 * C ^ 2 * wR p ≤ wU p := by
    have hb := hchi_supp_box hp
    have htau_pos : 0 < p.2 + delta := by linarith [hb.2.1]
    have htau_le : p.2 + delta ≤ 5 * T0 / 4 := by dsimp only [delta]; linarith [hb.2.2]
    have h1 : 8 * C ^ 2 ≤ 3 * beta / (p.2 + delta) ^ 5 := by
      rw [le_div_iff₀ (pow_pos htau_pos 5)]
      have htau5 : (p.2 + delta) ^ 5 ≤ (5 * T0 / 4) ^ 5 := pow_le_pow_left₀ htau_pos.le htau_le 5
      have hR2 : 1024 ≤ R ^ 2 := by nlinarith
      have h3b : 3 * T0 ^ 2 ≤ 3 * beta := by dsimp only [beta]; nlinarith [sq_nonneg T0]
      have hT03 : (5 * T0 / 4) ^ 5 * (8 * C ^ 2) ≤ 3 * T0 ^ 2 := by
        have hpow : (5 * T0 / 4) ^ 5 = (3125 / 1024) * T0 ^ 2 * T0 * T0 * T0 := by ring
        rw [hpow]
        have hstep1 : (8 * C ^ 2) * T0 ≤ 1 / 4 := by nlinarith
        have hstep2 : T0 * T0 ≤ (1 / 32) ^ 2 := by nlinarith
        have hstep3 : (8 * C ^ 2) * T0 * (T0 * T0) ≤ (1 / 4) * (1 / 32) ^ 2 :=
          mul_le_mul hstep1 hstep2 (by positivity) (by norm_num)
        have hfinal : (3125 / 1024) * ((8 * C ^ 2) * T0 * (T0 * T0)) ≤ 3 := by linarith
        have := mul_le_mul_of_nonneg_left hfinal (sq_nonneg T0)
        linarith
      have hm := mul_le_mul_of_nonneg_left htau5 (by positivity : 0 ≤ 8 * C ^ 2)
      linarith
    have hrew : wU p = (3 * beta / (p.2 + delta) ^ 5) * wR p := by dsimp only [wU, wR]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right h1 (hwR_nn p hp)
  exact vector_carleman_absorbed hu hchi_cd hchi_cs hchi_sub hwG_cont hwU_cont hwR_cont
    hwR_nn hwG_abs hwU_abs fun k =>
    carleman_weight1_reg (hu.parabolicReg k) hdelta_pos hbeta_pos.le hchi_cd hchi_cs hchi_sub

lemma step1_lhs_lower {u : E3 → ℝ → E3} {L C a eps : ℝ} {y : E3}
    (hu : HalfSpaceParabolic u L C) (hy : 64 ≤ y 0)
    (ha0 : 0 < a) (ha1 : a < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)
    (heps : 0 < eps) (h2eps_le_a : 2 * eps ≤ a) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    let delta := T0 / 4
    let R := y 0 / 2
    let beta := R ^ 2 * T0 ^ 2 / 1024
    let chi := step1Chi y R eps T0
    let wG : E3 × ℝ → ℝ := fun p => (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p)
    let wU : E3 × ℝ → ℝ := fun p => (3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5) * Real.exp (2 * phi1 y delta beta p)
    (T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0) *
      (∫ p in (box3 (y 0 - 2) (y 0 + 2) (y 1 - 2) (y 1 + 2) (y 2 - 2) (y 2 + 2) ×ˢ Ioo a T1),
        (uSq u p + gradUSq u p)) ≤
    ∫ p : E3 × ℝ,
      ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) := by
  intro T0 T1 delta R beta chi wG wU
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT0_le_C : T0 ≤ 1 / (32 * C ^ 2 + 32) := min_le_right _ _
  have hT0_le_32 : T0 ≤ 1 / 32 :=
    hT0_le_C.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg C]))
  have hdelta_pos : 0 < delta := by dsimp only [delta]; positivity
  have hR_ge : 32 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hbeta_pos : 0 < beta := by dsimp only [beta]; positivity
  have h2eps_lt_T02 : 2 * eps < T0 / 2 := by linarith
  let B_in : Set E3 := box3 (y 0 - 2) (y 0 + 2) (y 1 - 2) (y 1 + 2) (y 2 - 2) (y 2 + 2)
  have hchi_cd : ContDiff ℝ ∞ chi :=
    contDiff_prod4Cut (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _)
  have hchi_supp_box : tsupport chi ⊆
      box3 (y 0 - R) (y 0 + R) (y 1 - R) (y 1 + R) (y 2 - R) (y 2 + R) ×ˢ Icc eps T0 :=
    tsupport_prod4Cut_cut1_subset (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hchi_cs : HasCompactSupport chi :=
    hasCompactSupport_prod4Cut_cut1 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp => by
    have hb := hchi_supp_box hp
    exact ⟨show 0 < p.1 0 by have := hb.1.1.1; dsimp only [R] at this; linarith,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + delta ≠ 0 := by
    have := (hchi_sub hp).2.1; linarith
  have hphi_cont : ContinuousOn (phi1 y delta beta) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + delta) p := continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => ∑ i : Fin 3, (q.1 i - y i) ^ 2) p := by
      have hc (i : Fin 3) : ContinuousAt (fun q : E3 × ℝ => (q.1 i - y i) ^ 2) p :=
        (((projE3 i).continuous.continuousAt.comp continuousAt_fst).sub continuousAt_const).pow 2
      simpa only [Fin.sum_univ_three] using ((hc 0).fun_add (hc 1)).fun_add (hc 2)
    exact ((continuousAt_const.div (h1.pow 3) (pow_ne_zero 3 (htau_ne p hp))).sub
      (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))).continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi1 y delta beta p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu1 delta p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG_cont : ContinuousOn wG (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwU_cont : ContinuousOn wU (tsupport chi) :=
    ((continuousOn_const.mul hmu_cont).div ((continuous_snd.add continuous_const).pow 5).continuousOn
      fun p hp => pow_ne_zero 5 (htau_ne p hp)).mul hexp_cont
  have hBm : MeasurableSet (B_in ×ˢ Ioo a T1) := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hBsub : B_in ×ˢ Ioo a T1 ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨show 0 < p.1 0 by have := hp.1.1.1; linarith,
      ⟨by linarith [hp.2.1], by dsimp only [T1] at hp; linarith [hp.2.2]⟩⟩
  have hint_in := hu.integrableOn_uSq_add_gradUSq hBm (volume_box4_lt_top _ _ _ _ _ _ _ _) hBsub
  have hK := hchi_cs.isCompact; have hKm := hK.measurableSet
  have hint_full : Integrable (fun p : E3 × ℝ =>
      (1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) :=
    (integrable_prod_on_compact hK ((continuousOn_const.mul hwG_cont).mul (hchi_cd.continuous.pow 2).continuousOn)
      (hu.aestronglyMeasurable_gradUSq_on hKm hchi_sub)
      ⟨9 * C ^ 2, by positivity, fun p hp => by
        rw [abs_of_nonneg (gradUSq_nonneg u p)]; exact hu.gradUSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
      fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]).add
    (integrable_prod_on_compact hK ((continuousOn_const.mul hwU_cont).mul (hchi_cd.continuous.pow 2).continuousOn)
      (hu.aestronglyMeasurable_uSq_on hKm hchi_sub)
      ⟨C ^ 2, sq_nonneg C, fun p hp => by
        rw [abs_of_nonneg (uSq_nonneg u p)]; exact hu.uSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
      fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp])
  have hnn_full (p : E3 × ℝ) :
      0 ≤ (1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p := by
    by_cases hp : p ∈ tsupport chi
    · have htau : 0 < p.2 + delta := by linarith [(hchi_sub hp).2.1]
      have hwG0 : 0 ≤ wG p := by dsimp only [wG, mu1]; positivity
      have hwU0 : 0 ≤ wU p := by dsimp only [wU, mu1]; positivity
      have := gradUSq_nonneg u p; have := uSq_nonneg u p; positivity
    · simp [image_eq_zero_of_notMem_tsupport hp]
  rw [← integral_const_mul]
  calc ∫ p in (B_in ×ˢ Ioo a T1), (T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0) * (uSq u p + gradUSq u p)
      ≤ ∫ p in (B_in ×ˢ Ioo a T1),
          ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) := by
        refine setIntegral_mono_on (hint_in.const_mul _) hint_full.integrableOn hBm fun p hp => ?_
        have hchi1 : chi p = 1 := by
          dsimp only [chi, step1Chi, prod4Cut, prod3Fun]
          rw [cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith [hp.1.1.1]) (by linarith [hp.1.1.2]),
            cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith [hp.1.2.1.1]) (by linarith [hp.1.2.1.2]),
            cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith [hp.1.2.2.1]) (by linarith [hp.1.2.2.2]),
            cut1_eq_one_of_mem (by linarith) (by linarith) (by linarith [hp.2.1]) (by dsimp only [T1] at hp; linarith [hp.2.2])]
          ring
        have htau_ge : T0 / 4 ≤ p.2 + delta := by dsimp only [delta]; linarith [hp.2.1]
        have htau_le : p.2 + delta ≤ 3 * T0 / 8 := by dsimp only [delta, T1] at hp ⊢; linarith [hp.2.2]
        have htau_pos : 0 < p.2 + delta := by linarith
        have hdist_le : (∑ i : Fin 3, (p.1 i - y i) ^ 2) ≤ 12 := by
          rw [Fin.sum_univ_three]
          have d0 : (p.1 0 - y 0) ^ 2 ≤ 4 := by nlinarith [hp.1.1.1, hp.1.1.2]
          have d1 : (p.1 1 - y 1) ^ 2 ≤ 4 := by nlinarith [hp.1.2.1.1, hp.1.2.1.2]
          have d2 : (p.1 2 - y 2) ^ 2 ≤ 4 := by nlinarith [hp.1.2.2.1, hp.1.2.2.2]
          linarith
        have hphi_ge : (1 / 80) * R ^ 2 / T0 ≤ phi1 y delta beta p := by
          dsimp only [phi1]
          have h1 : (1 / 54) * R ^ 2 / T0 ≤ beta / (p.2 + delta) ^ 3 := by
            rw [le_div_iff₀ (pow_pos htau_pos 3)]
            have htp3 : (p.2 + delta) ^ 3 ≤ (3 * T0 / 8) ^ 3 := pow_le_pow_left₀ htau_pos.le htau_le 3
            have hmul := mul_le_mul_of_nonneg_left htp3 (by positivity : 0 ≤ (1 / 54) * R ^ 2 / T0)
            have heq : (1 / 54) * R ^ 2 / T0 * (3 * T0 / 8) ^ 3 = beta := by
              dsimp only [beta]; field_simp [hT0_pos.ne']; ring
            linarith
          have h2 : (∑ i : Fin 3, (p.1 i - y i) ^ 2) / (8 * (p.2 + delta)) ≤ (3 / 512) * R ^ 2 / T0 := by
            have ha := div_le_div₀ (by norm_num) hdist_le (by positivity)
              (show 2 * T0 ≤ 8 * (p.2 + delta) by linarith)
            have hR2 : 1024 ≤ R ^ 2 := by nlinarith
            have hm := div_le_div_of_nonneg_right (show 6 ≤ (3 / 512) * R ^ 2 by linarith) hT0_pos.le
            have heq : 12 / (2 * T0) = 6 / T0 := by field_simp [hT0_pos.ne']; ring
            linarith
          have hm := mul_le_mul_of_nonneg_right (show (1 / 80 : ℝ) ≤ 1 / 54 - 3 / 512 by norm_num)
            (by positivity : 0 ≤ R ^ 2 / T0)
          have hrew1 : (1 / 80) * R ^ 2 / T0 = (1 / 80) * (R ^ 2 / T0) := by ring
          have hrew2 : (1 / 54) * R ^ 2 / T0 - (3 / 512) * R ^ 2 / T0 = (1 / 54 - 3 / 512) * (R ^ 2 / T0) := by ring
          linarith
        have hexp_ge : Real.exp ((1 / 40) * R ^ 2 / T0) ≤ Real.exp (2 * phi1 y delta beta p) := by
          apply Real.exp_le_exp.mpr
          have heq : (1 / 40) * R ^ 2 / T0 = 2 * ((1 / 80) * R ^ 2 / T0) := by ring
          linarith only [hphi_ge, heq]
        have hmu_div_ge : T0 ^ 2 / 16 ≤ mu1 delta p.2 / (p.2 + delta) := by
          dsimp only [mu1]
          rw [show (p.2 + delta) ^ 3 / (p.2 + delta) = (p.2 + delta) ^ 2 by field_simp [htau_pos.ne']]
          have hsq := pow_le_pow_left₀ (by linarith only [hT0_pos]) htau_ge 2
          have heq : (T0 / 4) ^ 2 = T0 ^ 2 / 16 := by ring
          linarith only [hsq, heq]
        have h3b_ge : T0 ^ 2 / 32 ≤ 3 * beta * mu1 delta p.2 / (p.2 + delta) ^ 5 := by
          dsimp only [mu1]
          rw [show 3 * beta * (p.2 + delta) ^ 3 / (p.2 + delta) ^ 5 = 3 * beta / (p.2 + delta) ^ 2 by
            field_simp [htau_pos.ne'], le_div_iff₀ (sq_pos_of_pos htau_pos)]
          have h1 : (p.2 + delta) ^ 2 ≤ (3 * T0 / 8) ^ 2 := pow_le_pow_left₀ htau_pos.le htau_le 2
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T0 ^ 2 / 32)
          have hR2 : 1024 ≤ R ^ 2 := by nlinarith only [hR_ge]
          have h3 : 3 * T0 ^ 2 ≤ 3 * beta := by
            have heq : 3 * beta = (3 * T0 ^ 2) * (R ^ 2 / 1024) := by dsimp only [beta]; ring
            rw [heq]; nlinarith only [hR2, sq_nonneg T0]
          have h4 : (T0 ^ 2 / 32) * (3 * T0 / 8) ^ 2 ≤ 3 * T0 ^ 2 := by
            have hT2 : T0 ^ 2 ≤ 1 := by nlinarith only [hT0_pos, hT0_le_32]
            have heq : (T0 ^ 2 / 32) * (3 * T0 / 8) ^ 2 = (9 / 2048) * T0 ^ 2 * T0 ^ 2 := by ring
            rw [heq]; nlinarith only [hT2, sq_nonneg T0]
          linarith only [h2, h3, h4]
        rw [hchi1, one_pow, mul_one, mul_one]
        have hwG_ge : T0 ^ 2 / 64 * Real.exp ((1 / 40) * R ^ 2 / T0) ≤ (1 / 4) * wG p := by
          dsimp only [wG]
          have hm := mul_le_mul hmu_div_ge hexp_ge (Real.exp_pos _).le (by linarith only [hmu_div_ge, sq_nonneg T0])
          linarith only [hm]
        have hwU_ge : T0 ^ 2 / 64 * Real.exp ((1 / 40) * R ^ 2 / T0) ≤ (1 / 2) * wU p := by
          dsimp only [wU]
          have hm := mul_le_mul h3b_ge hexp_ge (Real.exp_pos _).le (by linarith only [h3b_ge, sq_nonneg T0])
          linarith only [hm]
        have m1 := mul_le_mul_of_nonneg_right hwG_ge (gradUSq_nonneg u p)
        have m2 := mul_le_mul_of_nonneg_right hwU_ge (uSq_nonneg u p)
        linarith only [m1, m2]
    _ ≤ ∫ p : E3 × ℝ,
          ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) :=
        setIntegral_le_integral hint_full (Eventually.of_forall hnn_full)

lemma step1_rhs_pt_bound {u : E3 → ℝ → E3} {L C eps : ℝ} {y : E3}
    (hu : HalfSpaceParabolic u L C) (hy : 64 ≤ y 0)
    (heps : 0 < eps) (h2eps_lt : 2 * eps < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 2) (p : E3 × ℝ) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let delta := T0 / 4
    let R := y 0 / 2
    let beta := R ^ 2 * T0 ^ 2 / 1024
    let chi := step1Chi y R eps T0
    let wG : E3 × ℝ → ℝ := fun q => (mu1 delta q.2 / (q.2 + delta)) * Real.exp (2 * phi1 y delta beta q)
    let wR : E3 × ℝ → ℝ := fun q => mu1 delta q.2 * Real.exp (2 * phi1 y delta beta q)
    let B_out : Set E3 := box3 (y 0 - R) (y 0 + R) (y 1 - R) (y 1 + R) (y 2 - R) (y 2 + R)
    let K_sp : ℝ := 2 * (12 * K_st1 ^ 2) * C ^ 2 +
      16 * 2 * (144 * K_st2 ^ 2) * C ^ 2 + 64 * 2 * (12 * K_st1 ^ 2) * (9 * C ^ 2)
    let K_tm : ℝ := 4 * 2 * (2 * K_st1 / T0) ^ 2 * C ^ 2 * Real.exp ((1 / 216) * R ^ 2 / T0)
    let K_lw : ℝ := 4 * 2 * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) * Real.exp (2 * R ^ 2 / (16 * T0))
    wG p * gradXSq chi p * uSq u p + 4 * wR p * (dt chi p) ^ 2 * uSq u p +
    16 * wR p * (lapX chi p) ^ 2 * uSq u p + 64 * wR p * gradXSq chi p * gradUSq u p ≤
    (B_out ×ˢ Ioo 0 T0).indicator (fun _ => K_sp + K_tm) p +
    (B_out ×ˢ Ioo eps (2 * eps)).indicator (fun _ => K_lw) p := by
  intro T0 delta R beta chi wG wR B_out K_sp K_tm K_lw
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT0_le_C : T0 ≤ 1 / (32 * C ^ 2 + 32) := min_le_right _ _
  have hT0_le_32 : T0 ≤ 1 / 32 :=
    hT0_le_C.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg C]))
  have hdelta_pos : 0 < delta := by dsimp only [delta]; positivity
  have hR_ge : 32 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hbeta_pos : 0 < beta := by dsimp only [beta]; positivity
  have h2eps_lt_T02 : 2 * eps < T0 / 2 := h2eps_lt
  let cx (i : Fin 3) : ℝ → ℝ := cut1 (y i - R) (y i - R / 2) (y i + R / 2) (y i + R)
  let chiX : E3 → ℝ := prod3Fun (cx 0) (cx 1) (cx 2)
  let ct : ℝ → ℝ := cut1 eps (2 * eps) (T0 / 2) T0
  have hcx_cd (i : Fin 3) : ContDiff ℝ ∞ (cx i) := contDiff_cut1 _ _ _ _
  have hct_cd : ContDiff ℝ ∞ ct := contDiff_cut1 _ _ _ _
  have hcx_le1 (i : Fin 3) (s : ℝ) : 0 ≤ cx i s ∧ cx i s ≤ 1 := ⟨cut1_nonneg _ _ _ _ s, cut1_le_one _ _ _ _ s⟩
  have hchiX_le1 (x : E3) : 0 ≤ chiX x ∧ chiX x ≤ 1 :=
    prod3Fun_cut1_bounds (cx 0) (cx 1) (cx 2) (hcx_le1 0) (hcx_le1 1) (hcx_le1 2) x
  have hchi_supp_box : tsupport chi ⊆ B_out ×ˢ Icc eps T0 :=
    tsupport_prod4Cut_cut1_subset (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun q hq => by
    have hb := hchi_supp_box hq
    exact ⟨show 0 < q.1 0 by have := hb.1.1.1; dsimp only [R] at this; linarith,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have hgrad_chi (q : E3 × ℝ) : gradXSq chi q = gradSq chiX q.1 * (ct q.2) ^ 2 :=
    gradXSq_prod4Cut (hcx_cd 0) (hcx_cd 1) (hcx_cd 2) q
  have hlap_chi (q : E3 × ℝ) : lapX chi q = lapScalar chiX q.1 * ct q.2 :=
    lapX_prod4Cut (hcx_cd 0) (hcx_cd 1) (hcx_cd 2) q
  have hdt_chi (q : E3 × ℝ) : dt chi q = chiX q.1 * deriv ct q.2 := dt_prod4Cut hct_cd q
  have hdx_chiX_bd (x : E3) (i : Fin 3) : |pderiv i chiX x| ≤ 2 * K_st1 := by
    have hdc (j : Fin 3) : |deriv (cx j) (x j)| ≤ 2 * K_st1 := by
      have h1 : |deriv (cx j) (x j)| ≤ K_st1 / (R / 2) := by
        by_cases hlt : x j < y j + R / 2
        · simpa [show y j - R / 2 - (y j - R) = R / 2 by ring] using
            abs_deriv_cut1_le_left (a := y j - R) (b := y j - R / 2) (c := y j + R / 2) (d := y j + R)
              (by linarith) (by linarith) hlt
        · simpa [show y j + R - (y j + R / 2) = R / 2 by ring] using
            abs_deriv_cut1_le_right (a := y j - R) (b := y j - R / 2) (c := y j + R / 2) (d := y j + R)
              (by linarith) (by linarith) (by linarith)
      have h2 : K_st1 / (R / 2) ≤ 2 * K_st1 := by
        rw [show K_st1 / (R / 2) = (2 * K_st1) / R by ring]
        exact div_le_self (by have := K_st1_pos; positivity) (by linarith)
      exact h1.trans h2
    have hb := abs_pderiv_prod3Fun_le ((hcx_cd 0).of_le (by simp)) ((hcx_cd 1).of_le (by simp))
      ((hcx_cd 2).of_le (by simp)) (hcx_le1 0) (hcx_le1 1) (hcx_le1 2) x
      (hdc 0) (hdc 1) (hdc 2) (by have := K_st1_pos; positivity)
      (by have := K_st1_pos; positivity) (by have := K_st1_pos; positivity) i
    split_ifs at hb <;> exact hb
  have hdxx_chiX_bd (x : E3) (i : Fin 3) : |pderiv i (pderiv i chiX) x| ≤ 4 * K_st2 := by
    have hdc (j : Fin 3) : |deriv (deriv (cx j)) (x j)| ≤ 4 * K_st2 := by
      have h1 : |deriv (deriv (cx j)) (x j)| ≤ K_st2 / (R / 2) ^ 2 := by
        by_cases hlt : x j < y j + R / 2
        · simpa [show y j - R / 2 - (y j - R) = R / 2 by ring] using
            abs_deriv2_cut1_le_left (a := y j - R) (b := y j - R / 2) (c := y j + R / 2) (d := y j + R)
              (by linarith) (by linarith) hlt
        · simpa [show y j + R - (y j + R / 2) = R / 2 by ring] using
            abs_deriv2_cut1_le_right (a := y j - R) (b := y j - R / 2) (c := y j + R / 2) (d := y j + R)
              (by linarith) (by linarith) (by linarith)
      have h2 : K_st2 / (R / 2) ^ 2 ≤ 4 * K_st2 := by
        rw [show K_st2 / (R / 2) ^ 2 = (4 * K_st2) / R ^ 2 by ring]
        exact div_le_self (by have := K_st2_pos; positivity) (by nlinarith)
      exact h1.trans h2
    have hb := abs_pderiv_pderiv_prod3Fun_le (hcx_cd 0) (hcx_cd 1) (hcx_cd 2)
      (hcx_le1 0) (hcx_le1 1) (hcx_le1 2) x
      (hdc 0) (hdc 1) (hdc 2) (by have := K_st2_pos; positivity)
      (by have := K_st2_pos; positivity) (by have := K_st2_pos; positivity) i
    split_ifs at hb <;> exact hb
  have hchiX_grad_zero_in (x : E3) (hx : ∀ i : Fin 3, |x i - y i| ≤ R / 2) :
      gradSq chiX x = 0 ∧ lapScalar chiX x = 0 := by
    have hd0 (i : Fin 3) : deriv (cx i) (x i) = 0 ∧ deriv (deriv (cx i)) (x i) = 0 := by
      have hnot : x i ∉ Ioo (y i - R) (y i - R / 2) ∪ Ioo (y i + R / 2) (y i + R) := by
        simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt]
        have := abs_le.mp (hx i)
        exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      exact ⟨deriv_cut1_eq_zero_of_not_trans (by linarith) (by linarith) (by linarith) hnot,
        deriv2_cut1_eq_zero_of_not_trans (by linarith) (by linarith) (by linarith) hnot⟩
    constructor
    · dsimp only [gradSq, chiX]; rw [Fin.sum_univ_three]
      simp only [pderiv_prod3Fun ((hcx_cd 0).of_le (by simp)) ((hcx_cd 1).of_le (by simp))
        ((hcx_cd 2).of_le (by simp)), Fin.isValue, Fin.reduceEq, ↓reduceIte,
        (hd0 0).1, (hd0 1).1, (hd0 2).1, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    · dsimp only [lapScalar, chiX]; rw [Fin.sum_univ_three]
      simp only [pderiv_pderiv_prod3Fun (hcx_cd 0) (hcx_cd 1) (hcx_cd 2), Fin.isValue, Fin.reduceEq,
        ↓reduceIte, (hd0 0).2, (hd0 1).2, (hd0 2).2, mul_zero, zero_mul, add_zero]
  let B4 : Set (E3 × ℝ) := B_out ×ˢ Ioo 0 T0
  let Blow : Set (E3 × ℝ) := B_out ×ˢ Ioo eps (2 * eps)
  have hG_nn : 0 ≤ B4.indicator (fun _ => K_sp + K_tm) p + Blow.indicator (fun _ => K_lw) p :=
    add_nonneg (indicator_nonneg (fun _ _ => by positivity) p)
      (indicator_nonneg (fun _ _ => by positivity) p)
  have hdx_out {q : E3 × ℝ} (hq : q ∉ tsupport chi) (i : Fin 3) : dx i chi q = 0 := by
    have hzx : (fun x => chi (x, q.2)) =ᶠ[𝓝 q.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hq)
    simp [dx, pderiv, hzx.fderiv_eq]
  have hdt_out {q : E3 × ℝ} (hq : q ∉ tsupport chi) : dt chi q = 0 := by
    have hzt : (fun t => chi (q.1, t)) =ᶠ[𝓝 q.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hq)
    simp [dt, hzt.deriv_eq]
  have hlap_out {q : E3 × ℝ} (hq : q ∉ tsupport chi) : lapX chi q = 0 := by
    dsimp only [lapX]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub : tsupport (dx i chi) ⊆ tsupport chi :=
      closure_minimal (fun r hr => by by_contra hnr; exact hr (hdx_out hnr i)) isClosed_closure
    have hzx : (fun x => dx i chi (x, q.2)) =ᶠ[𝓝 q.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hq (hsub h))
    change fderiv ℝ (fun x => dx i chi (x, q.2)) q.1 (e i) = 0
    rw [hzx.fderiv_eq]; simp
  have hgrad_out {q : E3 × ℝ} (hq : q ∉ tsupport chi) : gradXSq chi q = 0 := by
    dsimp only [gradXSq]; simp [hdx_out hq]
  by_cases hp : p ∈ tsupport chi
  · have hb := hchi_supp_box hp; have hD := hchi_sub hp
    by_cases ht_lt : p.2 < T0
    · have hp_B4 : p ∈ B4 := ⟨hb.1, by linarith only [hb.2.1, heps], ht_lt⟩
      change _ ≤ B4.indicator (fun _ => K_sp + K_tm) p + Blow.indicator (fun _ => K_lw) p
      rw [indicator_of_mem hp_B4]
      have htau_ge : T0 / 4 ≤ p.2 + delta := by dsimp only [delta]; linarith only [hb.2.1, heps]
      have htau_le : p.2 + delta ≤ 5 * T0 / 4 := by dsimp only [delta]; linarith only [hb.2.2]
      have htau_pos : 0 < p.2 + delta := by linarith only [htau_ge, hT0_pos]
      have htau_le1 : p.2 + delta ≤ 1 := by linarith only [htau_le, hT0_le_32]
      have hmu_le2 : mu1 delta p.2 ≤ 2 := by
        dsimp only [mu1]
        have := pow_le_pow_left₀ htau_pos.le htau_le1 3
        linarith only [this]
      have hmu_div_le2 : mu1 delta p.2 / (p.2 + delta) ≤ 2 := by
        dsimp only [mu1]
        rw [show (p.2 + delta) ^ 3 / (p.2 + delta) = (p.2 + delta) ^ 2 by field_simp [htau_pos.ne']]
        nlinarith only [htau_pos, htau_le1]
      have hct_le1 : 0 ≤ ct p.2 ∧ ct p.2 ≤ 1 := ⟨cut1_nonneg _ _ _ _ _, cut1_le_one _ _ _ _ _⟩
      have huSq_le := hu.uSq_le hD.1 hD.2
      have hgSq_le := hu.gradUSq_le hD.1 hD.2
      have hsp_le :
          wG p * gradXSq chi p * uSq u p + 16 * wR p * (lapX chi p) ^ 2 * uSq u p +
          64 * wR p * gradXSq chi p * gradUSq u p ≤ K_sp := by
        by_cases hin : ∀ i : Fin 3, |p.1 i - y i| ≤ R / 2
        · have hzero := hchiX_grad_zero_in p.1 hin
          rw [hgrad_chi p, hlap_chi p, hzero.1, hzero.2]
          simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
          positivity
        · push Not at hin
          obtain ⟨i0, hi0⟩ := hin
          have hdist_ge : R ^ 2 / 4 ≤ ∑ j : Fin 3, (p.1 j - y j) ^ 2 := by
            have h1 : (R / 2) ^ 2 ≤ (p.1 i0 - y i0) ^ 2 := by
              rw [← sq_abs (p.1 i0 - y i0)]
              exact pow_le_pow_left₀ (by linarith only [hR_pos]) hi0.le 2
            have h2 : (p.1 i0 - y i0) ^ 2 ≤ ∑ j : Fin 3, (p.1 j - y j) ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg (p.1 j - y j)) (Finset.mem_univ i0)
            have heq : (R / 2) ^ 2 = R ^ 2 / 4 := by ring
            linarith only [h1, h2, heq]
          have hphi_le0 : phi1 y delta beta p ≤ 0 := by
            dsimp only [phi1]
            have h1 : beta / (p.2 + delta) ^ 3 ≤ R ^ 2 / (64 * (p.2 + delta)) := by
              rw [div_le_div_iff₀ (pow_pos htau_pos 3) (by linarith only [htau_pos])]
              have hT2 : T0 ^ 2 ≤ 16 * (p.2 + delta) ^ 2 := by nlinarith only [htau_ge, hT0_pos]
              have hmul := mul_le_mul_of_nonneg_left hT2 (mul_nonneg (sq_nonneg R) htau_pos.le)
              have heq1 : beta * (64 * (p.2 + delta)) = (1 / 16) * (R ^ 2 * (p.2 + delta) * T0 ^ 2) := by
                dsimp only [beta]; ring
              have heq2 : R ^ 2 * (p.2 + delta) * (16 * (p.2 + delta) ^ 2) = 16 * (R ^ 2 * (p.2 + delta) ^ 3) := by
                ring
              linarith only [hmul, heq1, heq2, mul_nonneg (sq_nonneg R) (pow_nonneg htau_pos.le 3)]
            have h2 : R ^ 2 / (32 * (p.2 + delta)) ≤
                (∑ j : Fin 3, (p.1 j - y j) ^ 2) / (8 * (p.2 + delta)) := by
              have ha := div_le_div_of_nonneg_right hdist_ge (by linarith only [htau_pos] : 0 ≤ 8 * (p.2 + delta))
              have heq : R ^ 2 / 4 / (8 * (p.2 + delta)) = R ^ 2 / (32 * (p.2 + delta)) := by
                field_simp [htau_pos.ne']; ring
              linarith only [ha, heq]
            have h3 : R ^ 2 / (64 * (p.2 + delta)) ≤ R ^ 2 / (32 * (p.2 + delta)) :=
              div_le_div_of_nonneg_left (sq_nonneg R) (by linarith only [htau_pos]) (by linarith only [htau_pos])
            linarith only [h1, h2, h3]
          have hexp_le1 : Real.exp (2 * phi1 y delta beta p) ≤ 1 := by
            rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [hphi_le0])
          have hwG_le2 : wG p ≤ 2 := by
            dsimp only [wG]
            have hm := mul_le_mul hmu_div_le2 hexp_le1 (Real.exp_pos _).le (by norm_num)
            linarith only [hm]
          have hwR_le2 : wR p ≤ 2 := by
            dsimp only [wR]
            have hm := mul_le_mul hmu_le2 hexp_le1 (Real.exp_pos _).le (by norm_num)
            linarith only [hm]
          have hgrad_le : gradXSq chi p ≤ 12 * K_st1 ^ 2 := by
            rw [hgrad_chi p]
            have hgx : gradSq chiX p.1 ≤ 12 * K_st1 ^ 2 := by
              dsimp only [gradSq]; rw [Fin.sum_univ_three]
              have hd (j : Fin 3) : (pderiv j chiX p.1) ^ 2 ≤ 4 * K_st1 ^ 2 := by
                rw [← sq_abs]
                have hsq := pow_le_pow_left₀ (abs_nonneg _) (hdx_chiX_bd p.1 j) 2
                have heq : (2 * K_st1) ^ 2 = 4 * K_st1 ^ 2 := by ring
                linarith only [hsq, heq]
              linarith only [hd 0, hd 1, hd 2]
            have hct2 : (ct p.2) ^ 2 ≤ 1 := by nlinarith only [hct_le1.1, hct_le1.2]
            have hgn : 0 ≤ gradSq chiX p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith only [hgx, hct2, hgn]
          have hlap_le : (lapX chi p) ^ 2 ≤ 144 * K_st2 ^ 2 := by
            rw [hlap_chi p, mul_pow]
            have hls : (lapScalar chiX p.1) ^ 2 ≤ 144 * K_st2 ^ 2 := by
              have habs : |lapScalar chiX p.1| ≤ 12 * K_st2 := by
                dsimp only [lapScalar]; rw [Fin.sum_univ_three]
                have htri := (abs_add_le (pderiv 0 (pderiv 0 chiX) p.1 + pderiv 1 (pderiv 1 chiX) p.1)
                  (pderiv 2 (pderiv 2 chiX) p.1)).trans
                  (add_le_add (abs_add_le (pderiv 0 (pderiv 0 chiX) p.1) (pderiv 1 (pderiv 1 chiX) p.1)) le_rfl)
                linarith only [htri, hdxx_chiX_bd p.1 0, hdxx_chiX_bd p.1 1, hdxx_chiX_bd p.1 2]
              rw [← sq_abs]
              have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
              have heq : (12 * K_st2) ^ 2 = 144 * K_st2 ^ 2 := by ring
              linarith only [hsq, heq]
            have hct2 : (ct p.2) ^ 2 ≤ 1 := by nlinarith only [hct_le1.1, hct_le1.2]
            nlinarith only [hls, hct2, sq_nonneg (lapScalar chiX p.1)]
          have hgx_nn : 0 ≤ gradXSq chi p := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have t1 := mul_le_mul (mul_le_mul hwG_le2 hgrad_le hgx_nn (by norm_num)) huSq_le (uSq_nonneg u p) (by positivity)
          have t2 := mul_le_mul (mul_le_mul (show 16 * wR p ≤ 16 * 2 by linarith only [hwR_le2]) hlap_le (sq_nonneg _) (by norm_num))
            huSq_le (uSq_nonneg u p) (by positivity)
          have t3 := mul_le_mul (mul_le_mul (show 64 * wR p ≤ 64 * 2 by linarith only [hwR_le2]) hgrad_le hgx_nn (by norm_num))
            hgSq_le (gradUSq_nonneg u p) (by positivity)
          dsimp only [K_sp]; linarith only [t1, t2, t3]
      have htm_le : 4 * wR p * (dt chi p) ^ 2 * uSq u p ≤ K_tm + Blow.indicator (fun _ => K_lw) p := by
        have hKtm_nn : 0 ≤ K_tm := by positivity
        have hind_nn : 0 ≤ Blow.indicator (fun _ => K_lw) p := indicator_nonneg (fun _ _ => by positivity) p
        by_cases htr : p.2 ∈ Ioo eps (2 * eps) ∪ Ioo (T0 / 2) T0
        · rcases htr with hlow | hhi
          · have hp_Blow : p ∈ Blow := ⟨hb.1, hlow⟩
            rw [indicator_of_mem hp_Blow]
            have hphi_hi : phi1 y delta beta p ≤ R ^ 2 / (16 * T0) := by
              dsimp only [phi1]
              have htp3 := pow_le_pow_left₀ (by linarith only [hT0_pos]) htau_ge 3
              have hd := div_le_div_of_nonneg_left hbeta_pos.le (pow_pos (by linarith only [hT0_pos]) 3) htp3
              have heq : beta / (T0 / 4) ^ 3 = R ^ 2 / (16 * T0) := by
                dsimp only [beta]; field_simp [hT0_pos.ne']; ring
              have h2 : 0 ≤ (∑ j : Fin 3, (p.1 j - y j) ^ 2) / (8 * (p.2 + delta)) :=
                div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [htau_pos])
              linarith only [hd, heq, h2]
            have hwR_hi : wR p ≤ 2 * Real.exp (2 * R ^ 2 / (16 * T0)) := by
              have hexp : Real.exp (2 * phi1 y delta beta p) ≤ Real.exp (2 * R ^ 2 / (16 * T0)) := by
                apply Real.exp_le_exp.mpr
                have heq : 2 * R ^ 2 / (16 * T0) = 2 * (R ^ 2 / (16 * T0)) := by ring
                linarith only [hphi_hi, heq]
              exact mul_le_mul hmu_le2 hexp (Real.exp_pos _).le (by norm_num)
            have hdct : |deriv ct p.2| ≤ K_st1 / eps := by
              simpa [show 2 * eps - eps = eps by ring] using
                abs_deriv_cut1_le_left (a := eps) (b := 2 * eps) (c := T0 / 2) (d := T0)
                  (by linarith only [heps]) (by linarith only [hT0_pos]) (hlow.2.trans h2eps_lt_T02)
            have hdt_sq : (dt chi p) ^ 2 ≤ (K_st1 / eps) ^ 2 := by
              rw [hdt_chi p, mul_pow]
              have hc1 : (chiX p.1) ^ 2 ≤ 1 := by have h := hchiX_le1 p.1; nlinarith only [h.1, h.2]
              have hd2 : (deriv ct p.2) ^ 2 ≤ (K_st1 / eps) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdct 2
              nlinarith only [hc1, hd2, sq_nonneg (deriv ct p.2)]
            have hu_t : uSq u p ≤ 12 * (C * C + 4 * C + 1) ^ 2 * eps ^ 2 := by
              have h1 := hu.uSq_le_mul_t_sq hD.1 ⟨hD.2.1.le, hD.2.2.le⟩
              have hp2 : p.2 ^ 2 ≤ (2 * eps) ^ 2 := by nlinarith only [hlow.1, hlow.2, heps]
              have hM2 : 0 ≤ 3 * (C * C + 4 * C + 1) ^ 2 := by positivity
              nlinarith only [h1, hp2, hM2]
            have hprod : (dt chi p) ^ 2 * uSq u p ≤ 12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2 := by
              have h1 := mul_le_mul hdt_sq hu_t (uSq_nonneg u p) (by positivity)
              have heq : (K_st1 / eps) ^ 2 * (12 * (C * C + 4 * C + 1) ^ 2 * eps ^ 2) =
                  12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2 := by field_simp [heps.ne']
              linarith only [h1, heq]
            have hm := mul_le_mul (show 4 * wR p ≤ 4 * 2 * Real.exp (2 * R ^ 2 / (16 * T0)) by linarith only [hwR_hi])
              hprod (mul_nonneg (sq_nonneg _) (uSq_nonneg u p)) (by positivity)
            dsimp only [K_lw]; linarith only [hm, hKtm_nn]
          · have htau_hi : 3 * T0 / 4 ≤ p.2 + delta := by dsimp only [delta]; linarith only [hhi.1]
            have hphi_hi : phi1 y delta beta p ≤ (1 / 432) * R ^ 2 / T0 := by
              dsimp only [phi1]
              have htp3 := pow_le_pow_left₀ (by linarith only [hT0_pos]) htau_hi 3
              have hd := div_le_div_of_nonneg_left hbeta_pos.le (pow_pos (by linarith only [hT0_pos]) 3) htp3
              have heq : beta / (3 * T0 / 4) ^ 3 = (1 / 432) * R ^ 2 / T0 := by
                dsimp only [beta]; field_simp [hT0_pos.ne']; ring
              have h2 : 0 ≤ (∑ j : Fin 3, (p.1 j - y j) ^ 2) / (8 * (p.2 + delta)) :=
                div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith only [htau_pos])
              linarith only [hd, heq, h2]
            have hwR_hi : wR p ≤ 2 * Real.exp ((1 / 216) * R ^ 2 / T0) := by
              have hexp : Real.exp (2 * phi1 y delta beta p) ≤ Real.exp ((1 / 216) * R ^ 2 / T0) := by
                apply Real.exp_le_exp.mpr
                have heq : (1 / 216) * R ^ 2 / T0 = 2 * ((1 / 432) * R ^ 2 / T0) := by ring
                linarith only [hphi_hi, heq]
              exact mul_le_mul hmu_le2 hexp (Real.exp_pos _).le (by norm_num)
            have hdct : |deriv ct p.2| ≤ 2 * K_st1 / T0 := by
              have h1 := abs_deriv_cut1_le_right (a := eps) (b := 2 * eps) (c := T0 / 2) (d := T0)
                (by linarith only [heps]) (by linarith only [hT0_pos]) (h2eps_lt_T02.trans hhi.1)
              have heq : K_st1 / (T0 - T0 / 2) = 2 * K_st1 / T0 := by field_simp [hT0_pos.ne']; ring
              linarith only [h1, heq]
            have hdt_sq : (dt chi p) ^ 2 ≤ (2 * K_st1 / T0) ^ 2 := by
              rw [hdt_chi p, mul_pow]
              have hc1 : (chiX p.1) ^ 2 ≤ 1 := by have h := hchiX_le1 p.1; nlinarith only [h.1, h.2]
              have hd2 : (deriv ct p.2) ^ 2 ≤ (2 * K_st1 / T0) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdct 2
              nlinarith only [hc1, hd2, sq_nonneg (deriv ct p.2)]
            have hm1 := mul_le_mul (show 4 * wR p ≤ 4 * 2 * Real.exp ((1 / 216) * R ^ 2 / T0) by linarith only [hwR_hi])
              hdt_sq (sq_nonneg _) (by positivity)
            have hm2 := mul_le_mul hm1 huSq_le (uSq_nonneg u p) (by positivity)
            have heq_tm : 4 * 2 * Real.exp ((1 / 216) * R ^ 2 / T0) * (2 * K_st1 / T0) ^ 2 * C ^ 2 = K_tm := by
              dsimp only [K_tm]; ring
            linarith only [hm2, heq_tm, hind_nn]
        · have hdct0 := deriv_cut1_eq_zero_of_not_trans (a := eps) (b := 2 * eps) (c := T0 / 2) (d := T0)
            (by linarith only [heps]) (by linarith only [h2eps_lt_T02]) (by linarith only [hT0_pos]) htr
          rw [hdt_chi p, hdct0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
          linarith only [hKtm_nn, hind_nn]
      linarith only [hsp_le, htm_le]
    · have ht_eq : p.2 = T0 := le_antisymm hb.2.2 (le_of_not_gt ht_lt)
      have hct0 : ct p.2 = 0 := cut1_eq_zero_of_ge (by linarith only [hT0_pos]) (by linarith only [ht_eq])
      have hdct0 : deriv ct p.2 = 0 :=
        deriv_cut1_eq_zero_of_not_trans (by linarith only [heps]) (by linarith only [h2eps_lt_T02]) (by linarith only [hT0_pos]) (by
          simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt]
          exact ⟨Or.inr (by linarith only [ht_eq, h2eps_lt_T02, hT0_pos]), Or.inr (by linarith only [ht_eq])⟩)
      rw [hgrad_chi p, hlap_chi p, hdt_chi p, hct0, hdct0]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero]
      exact hG_nn
  · simp only [hgrad_out hp, hdt_out hp, hlap_out hp, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, add_zero]
    exact hG_nn

lemma step1_rhs_upper {u : E3 → ℝ → E3} {L C eps : ℝ} {y : E3}
    (hu : HalfSpaceParabolic u L C) (hy : 64 ≤ y 0)
    (heps : 0 < eps) (h2eps_lt : 2 * eps < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 2) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let delta := T0 / 4
    let R := y 0 / 2
    let beta := R ^ 2 * T0 ^ 2 / 1024
    let chi := step1Chi y R eps T0
    let wG : E3 × ℝ → ℝ := fun p => (mu1 delta p.2 / (p.2 + delta)) * Real.exp (2 * phi1 y delta beta p)
    let wR : E3 × ℝ → ℝ := fun p => mu1 delta p.2 * Real.exp (2 * phi1 y delta beta p)
    let Csp := 8 * (2 * (12 * K_st1 ^ 2) * C ^ 2 +
      16 * 2 * (144 * K_st2 ^ 2) * C ^ 2 + 64 * 2 * (12 * K_st1 ^ 2) * (9 * C ^ 2))
    let Ctm := 8 * (4 * 2 * (2 * K_st1 / T0) ^ 2 * C ^ 2)
    ∫ p : E3 × ℝ,
      (wG p * gradXSq chi p * uSq u p +
       4 * wR p * (dt chi p) ^ 2 * uSq u p +
       16 * wR p * (lapX chi p) ^ 2 * uSq u p +
       64 * wR p * gradXSq chi p * gradUSq u p) ≤
    (Csp * R ^ 3 + Ctm * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0)) +
      (4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
        Real.exp (2 * R ^ 2 / (16 * T0))) * eps := by
  intro T0 delta R beta chi wG wR Csp Ctm
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT0_le_C : T0 ≤ 1 / (32 * C ^ 2 + 32) := min_le_right _ _
  have hT0_le_32 : T0 ≤ 1 / 32 :=
    hT0_le_C.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg C]))
  have hdelta_pos : 0 < delta := by dsimp only [delta]; positivity
  have hR_ge : 32 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have h2eps_lt_T02 : 2 * eps < T0 / 2 := h2eps_lt
  let B_out : Set E3 := box3 (y 0 - R) (y 0 + R) (y 1 - R) (y 1 + R) (y 2 - R) (y 2 + R)
  have hchi_cd : ContDiff ℝ ∞ chi :=
    contDiff_prod4Cut (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _)
  have hchi_supp_box : tsupport chi ⊆ B_out ×ˢ Icc eps T0 :=
    tsupport_prod4Cut_cut1_subset (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hchi_cs : HasCompactSupport chi :=
    hasCompactSupport_prod4Cut_cut1 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp => by
    have hb := hchi_supp_box hp
    exact ⟨show 0 < p.1 0 by have := hb.1.1.1; dsimp only [R] at this; linarith,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + delta ≠ 0 := by
    have := (hchi_sub hp).2.1; linarith
  have hphi_cont : ContinuousOn (phi1 y delta beta) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + delta) p := continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => ∑ i : Fin 3, (q.1 i - y i) ^ 2) p := by
      have hc (i : Fin 3) : ContinuousAt (fun q : E3 × ℝ => (q.1 i - y i) ^ 2) p :=
        (((projE3 i).continuous.continuousAt.comp continuousAt_fst).sub continuousAt_const).pow 2
      simpa only [Fin.sum_univ_three] using ((hc 0).fun_add (hc 1)).fun_add (hc 2)
    exact ((continuousAt_const.div (h1.pow 3) (pow_ne_zero 3 (htau_ne p hp))).sub
      (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))).continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi1 y delta beta p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu1 delta p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG_cont : ContinuousOn wG (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwR_cont : ContinuousOn wR (tsupport chi) := hmu_cont.mul hexp_cont
  let B4 : Set (E3 × ℝ) := B_out ×ˢ Ioo 0 T0
  let Blow : Set (E3 × ℝ) := B_out ×ˢ Ioo eps (2 * eps)
  have hB4m : MeasurableSet B4 := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hBlowm : MeasurableSet Blow := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  set K_sp : ℝ := 2 * (12 * K_st1 ^ 2) * C ^ 2 +
    16 * 2 * (144 * K_st2 ^ 2) * C ^ 2 + 64 * 2 * (12 * K_st1 ^ 2) * (9 * C ^ 2)
  set K_tm : ℝ := 4 * 2 * (2 * K_st1 / T0) ^ 2 * C ^ 2 * Real.exp ((1 / 216) * R ^ 2 / T0)
  set K_lw : ℝ := 4 * 2 * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) * Real.exp (2 * R ^ 2 / (16 * T0))
  let G_dom : E3 × ℝ → ℝ := fun p =>
    B4.indicator (fun _ => K_sp + K_tm) p + Blow.indicator (fun _ => K_lw) p
  have hi1 : Integrable (B4.indicator (fun _ : E3 × ℝ => K_sp + K_tm)) :=
    (integrableOn_const (C := K_sp + K_tm) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne)).integrable_indicator hB4m
  have hi2 : Integrable (Blow.indicator (fun _ : E3 × ℝ => K_lw)) :=
    (integrableOn_const (C := K_lw) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne)).integrable_indicator hBlowm
  have hint_dom : Integrable G_dom := hi1.add hi2
  have hdx_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) (i : Fin 3) : dx i chi p = 0 := by
    have hzx : (fun x => chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dx, pderiv, hzx.fderiv_eq]
  have hdt_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) : dt chi p = 0 := by
    have hzt : (fun t => chi (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dt, hzt.deriv_eq]
  have hlap_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) : lapX chi p = 0 := by
    dsimp only [lapX]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub : tsupport (dx i chi) ⊆ tsupport chi :=
      closure_minimal (fun r hr => by by_contra hnr; exact hr (hdx_out hnr i)) isClosed_closure
    have hzx : (fun x => dx i chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub h))
    change fderiv ℝ (fun x => dx i chi (x, p.2)) p.1 (e i) = 0
    rw [hzx.fderiv_eq]; simp
  have hgrad_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) : gradXSq chi p = 0 := by
    dsimp only [gradXSq]; simp [hdx_out hp]
  have hint_R : Integrable (fun p : E3 × ℝ =>
      wG p * gradXSq chi p * uSq u p + 4 * wR p * (dt chi p) ^ 2 * uSq u p +
      16 * wR p * (lapX chi p) ^ 2 * uSq u p + 64 * wR p * gradXSq chi p * gradUSq u p) := by
    have hK := hchi_cs.isCompact; have hKm := hK.measurableSet
    have hgradchi_c : Continuous (gradXSq chi) :=
      continuous_finsetSum _ fun i _ => ((contDiff_dx_infty hchi_cd i).continuous).pow 2
    have hlapchi_c : Continuous (lapX chi) :=
      continuous_finsetSum _ fun i _ => (contDiff_dx_infty (contDiff_dx_infty hchi_cd i) i).continuous
    have hdtchi_c : Continuous (dt chi) := (contDiff_dt_infty hchi_cd).continuous
    have huSq_m := hu.aestronglyMeasurable_uSq_on hKm hchi_sub
    have hgSq_m := hu.aestronglyMeasurable_gradUSq_on hKm hchi_sub
    have huSq_bd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ tsupport chi, |uSq u p| ≤ MG :=
      ⟨C ^ 2, sq_nonneg C, fun p hp => by
        rw [abs_of_nonneg (uSq_nonneg u p)]; exact hu.uSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
    have hgSq_bd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ tsupport chi, |gradUSq u p| ≤ MG :=
      ⟨9 * C ^ 2, by positivity, fun p hp => by
        rw [abs_of_nonneg (gradUSq_nonneg u p)]; exact hu.gradUSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
    exact (((integrable_prod_on_compact hK (hwG_cont.mul hgradchi_c.continuousOn) huSq_m huSq_bd
        fun p hp => by simp [hgrad_out hp]).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul (hdtchi_c.pow 2).continuousOn)
        huSq_m huSq_bd fun p hp => by simp [hdt_out hp])).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul (hlapchi_c.pow 2).continuousOn)
        huSq_m huSq_bd fun p hp => by simp [hlap_out hp])).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul hgradchi_c.continuousOn)
        hgSq_m hgSq_bd fun p hp => by simp [hgrad_out hp])
  have hdom_eval :
      ∫ p : E3 × ℝ, G_dom p ≤
        (Csp * R ^ 3 + Ctm * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0)) +
        (4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
          Real.exp (2 * R ^ 2 / (16 * T0))) * eps := by
    have hvol4 : (volume B4).toReal = 8 * R ^ 3 * T0 := by
      dsimp only [B4, B_out]
      rw [volume_box4_toReal (by linarith only [hR_pos]) (by linarith only [hR_pos]) (by linarith only [hR_pos]) hT0_pos.le]; ring
    have hvol_low : (volume Blow).toReal = 8 * R ^ 3 * eps := by
      dsimp only [Blow, B_out]
      rw [volume_box4_toReal (by linarith only [hR_pos]) (by linarith only [hR_pos]) (by linarith only [hR_pos]) (by linarith only [heps])]; ring
    change ∫ p : E3 × ℝ, (B4.indicator (fun _ => K_sp + K_tm) p + Blow.indicator (fun _ => K_lw) p) ≤ _
    rw [integral_add hi1 hi2, integral_indicator hB4m, integral_indicator hBlowm,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def,
      hvol4, hvol_low]
    have h1 : 8 * R ^ 3 * T0 * (K_sp + K_tm) ≤ 8 * R ^ 3 * (K_sp + K_tm) := by
      have hnn : 0 ≤ 8 * R ^ 3 * (K_sp + K_tm) := by positivity
      have hT1 : T0 ≤ 1 := by linarith only [hT0_le_32]
      nlinarith only [hnn, hT1]
    have h2 : 8 * R ^ 3 * (K_sp + K_tm) = Csp * R ^ 3 + Ctm * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0) := by
      dsimp only [Csp, Ctm, K_sp, K_tm]; ring
    have h3 : 8 * R ^ 3 * eps * K_lw =
        (4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
          Real.exp (2 * R ^ 2 / (16 * T0))) * eps := by
      dsimp only [K_lw]; ring
    linarith only [h1, h2, h3]
  exact (integral_mono hint_R hint_dom fun p => step1_rhs_pt_bound hu hy heps h2eps_lt p).trans hdom_eval

lemma step1_eps_carleman_bound {u : E3 → ℝ → E3} {L C a eps : ℝ} {y : E3}
    (hu : HalfSpaceParabolic u L C) (hy : 64 ≤ y 0)
    (ha0 : 0 < a) (ha1 : a < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)
    (heps : 0 < eps) (h2eps_le_a : 2 * eps ≤ a) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    let R := y 0 / 2
    let Csp := 8 * (2 * (12 * K_st1 ^ 2) * C ^ 2 +
      16 * 2 * (144 * K_st2 ^ 2) * C ^ 2 + 64 * 2 * (12 * K_st1 ^ 2) * (9 * C ^ 2))
    let Ctm := 8 * (4 * 2 * (2 * K_st1 / T0) ^ 2 * C ^ 2)
    let C_poly := 4 * (1600 * T0) ^ 2
    let M1 := (64 / T0 ^ 2) * (Csp + Ctm) * C_poly
    let M_low := (64 / T0 ^ 2) * (4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
      Real.exp (2 * R ^ 2 / (16 * T0)))
    ∫ p in (box3 (y 0 - 2) (y 0 + 2) (y 1 - 2) (y 1 + 2) (y 2 - 2) (y 2 + 2) ×ˢ Ioo a T1),
      (uSq u p + gradUSq u p) ≤
      M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) + M_low * eps := by
  intro T0 T1 R Csp Ctm C_poly M1 M_low
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hR_ge : 32 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have h2eps_lt : 2 * eps < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 2 := by linarith
  have hLHS_ge := step1_lhs_lower hu hy ha0 ha1 heps h2eps_le_a
  have hvec := step1_weight1_absorbed hu hy heps h2eps_lt
  have hRHS_le := step1_rhs_upper hu hy heps h2eps_lt
  let B_in : Set E3 := box3 (y 0 - 2) (y 0 + 2) (y 1 - 2) (y 1 + 2) (y 2 - 2) (y 2 + 2)
  -- Combine hLHS_ge, hvec, hRHS_le and divide by (T0^2 / 64) * exp((1/40) * R^2 / T0)!
  have hcomb := hLHS_ge.trans (hvec.trans hRHS_le)
  have hfac_pos : 0 < (T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0) := by positivity
  have hdiv : ∫ p in (B_in ×ˢ Ioo a T1), (uSq u p + gradUSq u p) ≤
      ((Csp * R ^ 3 + Ctm * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0)) +
        (4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
          Real.exp (2 * R ^ 2 / (16 * T0))) * eps) /
        ((T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0)) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]; exact hcomb
  have hexp_ge1 : 1 ≤ Real.exp ((1 / 40) * R ^ 2 / T0) := Real.one_le_exp (by positivity)
  have hmain_part :
      (Csp * R ^ 3 + Ctm * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0)) /
        ((T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0)) ≤
      M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) := by
    have h1 : Csp * R ^ 3 + Ctm * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0) ≤
        (Csp + Ctm) * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0) := by
      have he1 : 1 ≤ Real.exp ((1 / 216) * R ^ 2 / T0) := Real.one_le_exp (by positivity)
      have hnn : 0 ≤ Csp * R ^ 3 := by positivity
      nlinarith only [he1, hnn]
    have hpoly : R ^ 3 * Real.exp (-(1 / 100) * R ^ 2 / T0) ≤ C_poly := by
      have hlin := Real.add_one_le_exp ((1 / 200) * R ^ 2 / T0)
      have hsq : ((1 / 200) * R ^ 2 / T0) ^ 2 ≤ Real.exp ((1 / 100) * R ^ 2 / T0) := by
        have ha := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 200) * R ^ 2 / T0)
          (show (1 / 200) * R ^ 2 / T0 ≤ Real.exp ((1 / 200) * R ^ 2 / T0) by linarith only [hlin]) 2
        have heq : (Real.exp ((1 / 200) * R ^ 2 / T0)) ^ 2 = Real.exp ((1 / 100) * R ^ 2 / T0) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        linarith only [ha, heq]
      have hR34 : R ^ 3 ≤ R ^ 4 := by
        have hdiff : R ^ 4 - R ^ 3 = R ^ 3 * (R - 1) := by ring
        have hnn : 0 ≤ R ^ 3 * (R - 1) := mul_nonneg (pow_nonneg hR_pos.le 3) (by linarith only [hR_ge])
        linarith only [hdiff, hnn]
      have hR4 : R ^ 4 ≤ C_poly * Real.exp ((1 / 100) * R ^ 2 / T0) := by
        have hcoef : (40000 : ℝ) * T0 ^ 2 ≤ C_poly := by
          have : C_poly - 40000 * T0 ^ 2 = 10200000 * T0 ^ 2 := by dsimp only [C_poly]; ring
          linarith only [this, sq_nonneg T0]
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 40000 * T0 ^ 2)
        have heq : 40000 * T0 ^ 2 * ((1 / 200) * R ^ 2 / T0) ^ 2 = R ^ 4 := by
          field_simp [hT0_pos.ne']; ring
        have hmul2 := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos ((1 / 100) * R ^ 2 / T0)).le
        linarith only [hmul, heq, hmul2]
      have hmul := mul_le_mul_of_nonneg_right (hR34.trans hR4) (Real.exp_pos (-(1 / 100) * R ^ 2 / T0)).le
      have hcan : C_poly * Real.exp ((1 / 100) * R ^ 2 / T0) * Real.exp (-(1 / 100) * R ^ 2 / T0) = C_poly := by
        rw [mul_assoc, ← Real.exp_add]
        have : (1 / 100) * R ^ 2 / T0 + -(1 / 100) * R ^ 2 / T0 = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      linarith only [hmul, hcan]
    have hgap_exp : Real.exp ((1 / 216) * R ^ 2 / T0) / Real.exp ((1 / 40) * R ^ 2 / T0) ≤
        Real.exp (-(1 / 100) * R ^ 2 / T0) * Real.exp (-(y 0) ^ 2 / (400 * T0)) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hRy : (y 0) ^ 2 = 4 * R ^ 2 := by dsimp only [R]; ring
      rw [hRy]
      have hm := mul_le_mul_of_nonneg_right (show (1 / 216 : ℝ) - 1 / 40 ≤ -(1 / 100) - 4 / 400 by norm_num)
        (by positivity : 0 ≤ R ^ 2 / T0)
      have heq1 : (1 / 216) * R ^ 2 / T0 - (1 / 40) * R ^ 2 / T0 = ((1 / 216) - 1 / 40) * (R ^ 2 / T0) := by ring
      have heq2 : -(1 / 100) * R ^ 2 / T0 + -(4 * R ^ 2) / (400 * T0) = (-(1 / 100) - 4 / 400) * (R ^ 2 / T0) := by ring
      linarith only [hm, heq1, heq2]
    have hrew : (Csp + Ctm) * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0) /
        ((T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0)) =
        (64 / T0 ^ 2) * (Csp + Ctm) * R ^ 3 *
          (Real.exp ((1 / 216) * R ^ 2 / T0) / Real.exp ((1 / 40) * R ^ 2 / T0)) := by
      field_simp [hT0_pos.ne', (Real.exp_pos _).ne']
    calc (Csp * R ^ 3 + Ctm * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0)) /
          ((T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0))
        ≤ (Csp + Ctm) * R ^ 3 * Real.exp ((1 / 216) * R ^ 2 / T0) /
          ((T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0)) := div_le_div_of_nonneg_right h1 hfac_pos.le
      _ = (64 / T0 ^ 2) * (Csp + Ctm) * R ^ 3 *
          (Real.exp ((1 / 216) * R ^ 2 / T0) / Real.exp ((1 / 40) * R ^ 2 / T0)) := hrew
      _ ≤ (64 / T0 ^ 2) * (Csp + Ctm) * R ^ 3 *
          (Real.exp (-(1 / 100) * R ^ 2 / T0) * Real.exp (-(y 0) ^ 2 / (400 * T0))) :=
          mul_le_mul_of_nonneg_left hgap_exp (by positivity)
      _ = (64 / T0 ^ 2) * (Csp + Ctm) * (R ^ 3 * Real.exp (-(1 / 100) * R ^ 2 / T0)) *
          Real.exp (-(y 0) ^ 2 / (400 * T0)) := by ring
      _ ≤ (64 / T0 ^ 2) * (Csp + Ctm) * C_poly * Real.exp (-(y 0) ^ 2 / (400 * T0)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ (64 / T0 ^ 2) * (Csp + Ctm)))
            (Real.exp_pos _).le
      _ = M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) := rfl
  have hlow_part :
      ((4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
          Real.exp (2 * R ^ 2 / (16 * T0))) * eps) /
        ((T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0)) ≤ M_low * eps := by
    have hden : T0 ^ 2 / 64 ≤ (T0 ^ 2 / 64) * Real.exp ((1 / 40) * R ^ 2 / T0) := by
      have : 0 ≤ T0 ^ 2 / 64 := by positivity
      nlinarith only [this, hexp_ge1]
    have h1 := div_le_div_of_nonneg_left
      (show 0 ≤ 4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
        Real.exp (2 * R ^ 2 / (16 * T0)) * eps by positivity)
      (by positivity : 0 < T0 ^ 2 / 64) hden
    have heq : (4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
        Real.exp (2 * R ^ 2 / (16 * T0)) * eps) / (T0 ^ 2 / 64) = M_low * eps := by
      dsimp only [M_low]; field_simp [hT0_pos.ne']
    exact h1.trans_eq heq
  rw [add_div] at hdiv
  exact hdiv.trans (add_le_add hmain_part hlow_part)

-- Step 1 main theorem: Uniform Gaussian Spatial Decay on {x 0 ≥ 64} × (0, T1)

lemma step1_gaussian_decay {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    ∃ M1 : ℝ, 0 ≤ M1 ∧
      ∀ y : E3, 64 ≤ y 0 →
        ∫ p in (box3 (y 0 - 2) (y 0 + 2) (y 1 - 2) (y 1 + 2) (y 2 - 2) (y 2 + 2) ×ˢ Ioo 0 T1),
          (uSq u p + gradUSq u p) ≤ M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) := by
  intro T0 T1
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  set Csp : ℝ := 8 * (2 * (12 * K_st1 ^ 2) * C ^ 2 +
    16 * 2 * (144 * K_st2 ^ 2) * C ^ 2 + 64 * 2 * (12 * K_st1 ^ 2) * (9 * C ^ 2))
  set Ctm : ℝ := 8 * (4 * 2 * (2 * K_st1 / T0) ^ 2 * C ^ 2)
  set C_poly : ℝ := 4 * (1600 * T0) ^ 2
  set M1 : ℝ := (64 / T0 ^ 2) * (Csp + Ctm) * C_poly
  refine ⟨M1, by positivity, fun y hy => ?_⟩
  let B_in : Set E3 := box3 (y 0 - 2) (y 0 + 2) (y 1 - 2) (y 1 + 2) (y 2 - 2) (y 2 + 2)
  set R : ℝ := y 0 / 2
  set M_low : ℝ := (64 / T0 ^ 2) * (4 * 2 * (8 * R ^ 3) * (12 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2) *
    Real.exp (2 * R ^ 2 / (16 * T0)))
  have ha_bound (a : ℝ) (ha0 : 0 < a) (ha1 : a < T1) :
      ∫ p in (B_in ×ˢ Ioo a T1), (uSq u p + gradUSq u p) ≤
        M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) := by
    let epsSeq : ℕ → ℝ := fun n => a / (2 * ((n : ℝ) + 1))
    have hn_le (n : ℕ) :
        ∫ p in (B_in ×ˢ Ioo a T1), (uSq u p + gradUSq u p) ≤
          M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) + M_low * epsSeq n := by
      have heps : 0 < epsSeq n := by dsimp only [epsSeq]; positivity
      have h2le : 2 * epsSeq n ≤ a := by
        dsimp only [epsSeq]
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hdiv := div_le_div_of_nonneg_left ha0.le (by norm_num : (0 : ℝ) < 2)
          (show (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) by linarith only [hnn])
        linarith only [hdiv]
      exact step1_eps_carleman_bound hu hy ha0 ha1 heps h2le
    have ht_zero : Tendsto (fun n : ℕ => M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) + M_low * epsSeq n)
        atTop (𝓝 (M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)))) := by
      have he : Tendsto epsSeq atTop (𝓝 (0 : ℝ)) := by
        dsimp only [epsSeq]
        have h1 : (fun n : ℕ => a / (2 * ((n : ℝ) + 1))) = fun n : ℕ => (a / 2) * (1 / ((n : ℝ) + 1)) := by
          ext n; rw [div_eq_mul_inv, mul_inv]; ring
        rw [h1]
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a / 2)
      simpa using tendsto_const_nhds.add (he.const_mul M_low)
    exact ge_of_tendsto ht_zero (Eventually.of_forall hn_le)
  have hBin_m : MeasurableSet (B_in ×ˢ Ioo 0 T1) := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hBin_sub : B_in ×ˢ Ioo 0 T1 ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨show 0 < p.1 0 by have := hp.1.1.1; linarith,
      ⟨hp.2.1, by dsimp only [T1] at hp; linarith [hp.2.2]⟩⟩
  have hint_all := hu.integrableOn_uSq_add_gradUSq hBin_m (volume_box4_lt_top _ _ _ _ _ _ _ _) hBin_sub
  let aSeq : ℕ → ℝ := fun n => T1 / ((n : ℝ) + 2)
  have htail (n : ℕ) :
      ∫ p in (B_in ×ˢ Ioo 0 T1), (uSq u p + gradUSq u p) ≤
        M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) + (64 * (10 * C ^ 2)) * aSeq n := by
    have ha0 : 0 < aSeq n := by dsimp only [aSeq]; positivity
    have ha1 : aSeq n < T1 := by
      dsimp only [aSeq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hunion : B_in ×ˢ Ioo 0 T1 = (B_in ×ˢ Ioc 0 (aSeq n)) ∪ (B_in ×ˢ Ioo (aSeq n) T1) := by
      ext p; simp only [mem_union, mem_prod, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨hx, h0, h1⟩
        by_cases hle : p.2 ≤ aSeq n
        · exact Or.inl ⟨hx, h0, hle⟩
        · exact Or.inr ⟨hx, lt_of_not_ge hle, h1⟩
      · rintro (⟨hx, h0, h1⟩ | ⟨hx, h0, h1⟩)
        · exact ⟨hx, h0, h1.trans_lt ha1⟩
        · exact ⟨hx, ha0.trans h0, h1⟩
    have hdisj : Disjoint (B_in ×ˢ Ioc 0 (aSeq n)) (B_in ×ˢ Ioo (aSeq n) T1) := by
      rw [Set.disjoint_iff]; rintro p ⟨⟨_, _, h1⟩, ⟨_, h2, _⟩⟩; linarith
    have hm1 : MeasurableSet (B_in ×ˢ Ioc 0 (aSeq n)) :=
      (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioc
    have hm2 : MeasurableSet (B_in ×ˢ Ioo (aSeq n) T1) :=
      (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
    have hint1 : IntegrableOn (fun p => uSq u p + gradUSq u p) (B_in ×ˢ Ioc 0 (aSeq n)) volume :=
      hint_all.mono_set (by rw [hunion]; exact subset_union_left)
    have hint2 : IntegrableOn (fun p => uSq u p + gradUSq u p) (B_in ×ˢ Ioo (aSeq n) T1) volume :=
      hint_all.mono_set (by rw [hunion]; exact subset_union_right)
    rw [hunion, setIntegral_union hdisj hm2 hint1 hint2]
    have hpart1 : ∫ p in (B_in ×ˢ Ioc 0 (aSeq n)), (uSq u p + gradUSq u p) ≤ (64 * (10 * C ^ 2)) * aSeq n := by
      have hvol : (volume (B_in ×ˢ Ioc 0 (aSeq n))).toReal = 64 * aSeq n := by
        change ((volume : Measure E3).prod (volume : Measure ℝ) (B_in ×ˢ Ioc 0 (aSeq n))).toReal = _
        rw [Measure.prod_prod, volume_box3, Real.volume_Ioc,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ y 0 + 2 - (y 0 - 2)),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ y 1 + 2 - (y 1 - 2)),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ y 2 + 2 - (y 2 - 2)),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ aSeq n - 0)]
        ring
      have hfin : volume (B_in ×ˢ Ioc 0 (aSeq n)) < (⊤ : ℝ≥0∞) := by
        change (volume : Measure E3).prod (volume : Measure ℝ) (B_in ×ˢ Ioc 0 (aSeq n)) < (⊤ : ℝ≥0∞)
        rw [Measure.prod_prod, volume_box3, Real.volume_Ioc]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
      have hle := setIntegral_mono_on hint1 (integrableOn_const (C := 10 * C ^ 2) (hs := hfin.ne)) hm1
        fun p hp => by
          have hD := hBin_sub (by rw [hunion]; exact Or.inl hp)
          linarith [hu.uSq_le hD.1 hD.2, hu.gradUSq_le hD.1 hD.2]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol] at hle
      linarith
    linarith [ha_bound (aSeq n) ha0 ha1]
  have ht_lim : Tendsto (fun n : ℕ => M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)) + (64 * (10 * C ^ 2)) * aSeq n)
      atTop (𝓝 (M1 * Real.exp (-(y 0) ^ 2 / (400 * T0)))) := by
    have ha_t : Tendsto aSeq atTop (𝓝 (0 : ℝ)) := by
      dsimp only [aSeq]
      have h1 : (fun n : ℕ => T1 / ((n : ℝ) + 2)) = fun n => T1 * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
        ext n; push_cast; ring
      rw [h1]
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa using h2.const_mul T1
    simpa using tendsto_const_nhds.add (ha_t.const_mul (64 * (10 * C ^ 2)))
  exact ge_of_tendsto ht_lim (Eventually.of_forall htail)

-- Corollary for Step 2: Uniform weighted Gaussian tail bounds on boxes

lemma sum_exp_neg_sq_nat (B : ℝ) (hB : 0 < B) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 1), Real.exp (-B * ((m : ℝ) ^ 2))) ≤ 1 + 2 / B := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero]
  have hterm (k : ℕ) :
      Real.exp (-B * (((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        (2 / B) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hBm : 0 < B * ((k : ℝ) + 1) ^ 2 := by positivity
    have hexp : B * ((k : ℝ) + 1) ^ 2 ≤ Real.exp (B * ((k : ℝ) + 1) ^ 2) := by
      linarith [Real.add_one_le_exp (B * ((k : ℝ) + 1) ^ 2)]
    have hinv : Real.exp (-B * (((k + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / (B * ((k : ℝ) + 1) ^ 2) := by
      have heq : -B * (((k + 1 : ℕ) : ℝ) ^ 2) = -(B * ((k : ℝ) + 1) ^ 2) := by push_cast; ring
      rw [heq, Real.exp_neg, one_div]
      exact inv_anti₀ hBm hexp
    have hquad : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
    have hdiff : (2 / B) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        2 / (B * (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
      field_simp [hB.ne', hk1.ne', hk2.ne']; ring
    rw [hdiff]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 < B * (((k : ℝ) + 1) * ((k : ℝ) + 2)))
      (mul_le_mul_of_nonneg_left hquad hB.le)
    have hcancel : 2 / (B * (2 * ((k : ℝ) + 1) ^ 2)) = 1 / (B * ((k : ℝ) + 1) ^ 2) := by
      field_simp [hB.ne', hk1.ne']
    linarith
  have hsum : (∑ k ∈ Finset.range N, Real.exp (-B * (((k + 1 : ℕ) : ℝ) ^ 2))) ≤
      (2 / B) * (1 - 1 / ((N : ℝ) + 1)) := by
    calc (∑ k ∈ Finset.range N, Real.exp (-B * (((k + 1 : ℕ) : ℝ) ^ 2)))
        ≤ ∑ k ∈ Finset.range N, (2 / B) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (2 / B) * ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) := by
          rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro k _; push_cast; ring
      _ = (2 / B) * (1 / ((0 : ℕ) + 1 : ℝ) - 1 / ((N : ℝ) + 1)) := by
          rw [Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) N]
      _ = (2 / B) * (1 - 1 / ((N : ℝ) + 1)) := by norm_num
  have hle1 : (2 / B) * (1 - 1 / ((N : ℝ) + 1)) ≤ 2 / B := by
    have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hB]
  linarith

lemma natAbs_sub_one_sq_le_sq {j : ℤ} {x : ℝ} (hlo : (j : ℝ) ≤ x) (hhi : x ≤ (j : ℝ) + 1) :
    (((j.natAbs - 1 : ℕ) : ℝ) ^ 2) ≤ x ^ 2 := by
  by_cases hj0 : j = 0
  · subst hj0; simp [sq_nonneg]
  · by_cases hjp : 0 < j
    · have hna : ((j.natAbs - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        have hnat : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg (by omega)
        have hge1 : 1 ≤ j.natAbs := by omega
        rw [Nat.cast_sub hge1, Nat.cast_one]
        have : (j.natAbs : ℝ) = (j : ℝ) := by rw [← Int.cast_natCast, hnat]
        linarith
      rw [hna]
      have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
      nlinarith
    · have hjn : j ≤ -1 := by omega
      have hna : ((j.natAbs - 1 : ℕ) : ℝ) = -(j : ℝ) - 1 := by
        have hnat : (j.natAbs : ℤ) = -j := Int.ofNat_natAbs_of_nonpos (by omega)
        have hge1 : 1 ≤ j.natAbs := by omega
        rw [Nat.cast_sub hge1, Nat.cast_one]
        have : (j.natAbs : ℝ) = -(j : ℝ) := by rw [← Int.cast_natCast, hnat, Int.cast_neg]
        linarith
      rw [hna]
      have h1 : (j : ℝ) ≤ -1 := by exact_mod_cast hjn
      nlinarith

lemma sum_exp_neg_sq_int (B : ℝ) (hB : 0 < B) (K : ℕ) :
    (∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))) ≤ 3 + 4 / B := by
  let f : ℤ → ℝ := fun j => Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))
  let S0 : Finset ℤ := {0}
  let Spos : Finset ℤ := (Finset.range K).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ))
  let Sneg : Finset ℤ := (Finset.range K).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ))
  have hsub : Finset.Icc (-(K : ℤ)) (K : ℤ) ⊆ S0 ∪ Spos ∪ Sneg := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_union, S0, Spos, Sneg, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
    by_cases h0 : j = 0
    · exact Or.inl (Or.inl h0)
    · by_cases hp : 0 < j
      · refine Or.inl (Or.inr ⟨j.natAbs - 1, ?_, ?_⟩) <;> omega
      · refine Or.inr ⟨j.natAbs - 1, ?_, ?_⟩ <;> omega
  have hd1 : Disjoint S0 Spos := by
    rw [Finset.disjoint_left]; intro j hj0 hjp
    simp only [S0, Spos, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at hj0 hjp
    rcases hjp with ⟨m, _, hm⟩; omega
  have hd2 : Disjoint (S0 ∪ Spos) Sneg := by
    rw [Finset.disjoint_left]; intro j hj1 hjn
    simp only [Finset.mem_union, S0, Spos, Sneg, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at hj1 hjn
    rcases hjn with ⟨m, _, hm⟩
    rcases hj1 with rfl | ⟨n, _, hn⟩ <;> omega
  have hpos_sum : ∑ j ∈ Spos, f j ≤ 1 + 2 / B := by
    rw [Finset.sum_image (by intro a _ b _ h; simp only [Nat.cast_inj] at h; omega)]
    have heq : ∑ m ∈ Finset.range K, f ((m + 1 : ℕ) : ℤ) =
        ∑ m ∈ Finset.range K, Real.exp (-B * ((m : ℝ) ^ 2)) := by
      apply Finset.sum_congr rfl; intro m _; dsimp only [f]; congr 3
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
      (fun _ _ _ => (Real.exp_pos _).le)).trans (sum_exp_neg_sq_nat B hB K)
  have hneg_sum : ∑ j ∈ Sneg, f j ≤ 1 + 2 / B := by
    rw [Finset.sum_image (by intro a _ b _ h; simp only [neg_inj, Nat.cast_inj] at h; omega)]
    have heq : ∑ m ∈ Finset.range K, f (-((m + 1 : ℕ) : ℤ)) =
        ∑ m ∈ Finset.range K, Real.exp (-B * ((m : ℝ) ^ 2)) := by
      apply Finset.sum_congr rfl; intro m _; dsimp only [f]; congr 3
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
      (fun _ _ _ => (Real.exp_pos _).le)).trans (sum_exp_neg_sq_nat B hB K)
  have h0_sum : ∑ j ∈ S0, f j = 1 := by simp [S0, f]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun _ _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_union hd2, Finset.sum_union hd1, h0_sum] at hle
  change ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f j ≤ 3 + 4 / B
  have h4B : 4 / B = 2 / B + 2 / B := by ring
  linarith only [hle, hpos_sum, hneg_sum, h4B]

lemma integral_exp_neg_transverse_le {a0 b0 Rp t_lo t_hi B : ℝ}
    (hab : a0 ≤ b0) (hRp : 0 ≤ Rp) (ht : t_lo ≤ t_hi) (hB : 0 < B) :
    ∫ p in (box3 a0 b0 (-Rp) Rp (-Rp) Rp ×ˢ Ioo t_lo t_hi),
      Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) ≤
      (b0 - a0) * (t_hi - t_lo) * (3 + 4 / B) ^ 2 := by
  let S : Set (E3 × ℝ) := box3 a0 b0 (-Rp) Rp (-Rp) Rp ×ˢ Ioo t_lo t_hi
  have hSm : MeasurableSet S := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  let K : ℕ := Nat.ceil Rp
  have hRpK : Rp ≤ (K : ℝ) := Nat.le_ceil Rp
  let J : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let tile : ℤ × ℤ → Set (E3 × ℝ) := fun q =>
    box3 a0 b0 (q.1 : ℝ) ((q.1 : ℝ) + 1) (q.2 : ℝ) ((q.2 : ℝ) + 1) ×ˢ Ioo t_lo t_hi
  let c : ℤ × ℤ → ℝ := fun q =>
    Real.exp (-B * (((q.1.natAbs - 1 : ℕ) : ℝ) ^ 2)) *
    Real.exp (-B * (((q.2.natAbs - 1 : ℕ) : ℝ) ^ 2))
  have htile_m (q : ℤ × ℤ) : MeasurableSet (tile q) :=
    (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have htile_fin (q : ℤ × ℤ) : volume (tile q) < (⊤ : ℝ≥0∞) :=
    volume_box4_lt_top _ _ _ _ _ _ _ _
  have hint_L : Integrable (S.indicator (fun p : E3 × ℝ => Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)))) := by
    rw [integrable_indicator_iff hSm]
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne)) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).restrict
    · filter_upwards with p
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)])
  have hint_R : Integrable (fun p : E3 × ℝ => ∑ q ∈ J ×ˢ J, (tile q).indicator (fun _ => c q) p) :=
    integrable_finset_sum _ fun q _ => (integrableOn_const (C := c q) (hs := (htile_fin q).ne)).integrable_indicator (htile_m q)
  have hpt (p : E3 × ℝ) :
      S.indicator (fun p : E3 × ℝ => Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2))) p ≤
      ∑ q ∈ J ×ˢ J, (tile q).indicator (fun _ => c q) p := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      let q0 : ℤ × ℤ := (⌊p.1 1⌋, ⌊p.1 2⌋)
      have hq0_mem : q0 ∈ J ×ˢ J := by
        simp only [Finset.mem_product, J, Finset.mem_Icc, q0]
        refine ⟨⟨Int.le_floor.mpr (by push_cast; linarith [hp.1.2.1.1]),
          Int.floor_le_iff.mpr (by push_cast; linarith [hp.1.2.1.2])⟩,
          ⟨Int.le_floor.mpr (by push_cast; linarith [hp.1.2.2.1]),
          Int.floor_le_iff.mpr (by push_cast; linarith [hp.1.2.2.2])⟩⟩
      have hp_tile : p ∈ tile q0 := by
        refine ⟨⟨hp.1.1, ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
          ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩, hp.2⟩
      have hval : Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) ≤ c q0 := by
        dsimp only [c]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := natAbs_sub_one_sq_le_sq hp_tile.1.2.1.1 hp_tile.1.2.1.2
        have h2 := natAbs_sub_one_sq_le_sq hp_tile.1.2.2.1 hp_tile.1.2.2.2
        nlinarith
      calc Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2))
          ≤ (tile q0).indicator (fun _ => c q0) p := by rw [indicator_of_mem hp_tile]; exact hval
        _ ≤ ∑ q ∈ J ×ˢ J, (tile q).indicator (fun _ => c q) p :=
            Finset.single_le_sum (f := fun q => (tile q).indicator (fun _ => c q) p)
              (fun q _ => indicator_nonneg (fun _ _ => by dsimp only [c]; positivity) p) hq0_mem
    · rw [indicator_of_notMem hp]
      exact Finset.sum_nonneg fun q _ => indicator_nonneg (fun _ _ => by dsimp only [c]; positivity) p
  have hmono := integral_mono hint_L hint_R hpt
  rw [integral_indicator hSm] at hmono
  have hsum_eval :
      (∫ p : E3 × ℝ, ∑ q ∈ J ×ˢ J, (tile q).indicator (fun _ => c q) p) =
      (b0 - a0) * (t_hi - t_lo) *
        (∑ j ∈ J, Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))) ^ 2 := by
    rw [integral_finsetSum _ fun q _ =>
      (integrableOn_const (C := c q) (hs := (htile_fin q).ne)).integrable_indicator (htile_m q)]
    have hterm (q : ℤ × ℤ) :
        (∫ p : E3 × ℝ, (tile q).indicator (fun _ => c q) p) = (b0 - a0) * (t_hi - t_lo) * c q := by
      rw [integral_indicator (htile_m q), setIntegral_const, smul_eq_mul, Measure.real_def]
      have hv : (volume (tile q)).toReal = (b0 - a0) * (t_hi - t_lo) := by
        dsimp only [tile]
        rw [volume_box4_toReal hab (by linarith) (by linarith) ht]; ring
      rw [hv]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_product, c, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hsum_eval] at hmono
  have hJ := sum_exp_neg_sq_int B hB K
  have hJ2 : (∑ j ∈ J, Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))) ^ 2 ≤ (3 + 4 / B) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hJ 2
  have hcoef : 0 ≤ (b0 - a0) * (t_hi - t_lo) := mul_nonneg (by linarith) (by linarith)
  exact hmono.trans (mul_le_mul_of_nonneg_left hJ2 hcoef)

lemma step1_weighted_box_bound {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    ∃ M2 : ℝ, 0 ≤ M2 ∧
      ∀ (A B R_lo R_hi Rp : ℝ), 0 ≤ A → 0 < B → 64 ≤ R_lo → R_lo ≤ R_hi → 0 ≤ Rp →
        (∫ p in (box3 R_lo R_hi (-Rp) Rp (-Rp) Rp ×ˢ Ioo 0 T1),
          Real.exp (A * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p)) ≤
          M2 * (3 + 4 / B) ^ 2 * Real.exp (A + 200 * T0 * A ^ 2) ∧
        (1600 * T0 * A ≤ R_lo →
          (∫ p in (box3 R_lo R_hi (-Rp) Rp (-Rp) Rp ×ˢ Ioo 0 T1),
            Real.exp (A * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p)) ≤
            M2 * (3 + 4 / B) ^ 2 * Real.exp (A - R_lo ^ 2 / (1600 * T0))) := by
  intro T0 T1
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  rcases step1_gaussian_decay hu with ⟨M1, hM1_nn, hdecay⟩
  refine ⟨M1 * (1 + 3200 * T0), by positivity, fun A B R_lo R_hi Rp hA hB hRlo hRle hRp => ?_⟩
  let S : Set (E3 × ℝ) := box3 R_lo R_hi (-Rp) Rp (-Rp) Rp ×ˢ Ioo 0 T1
  have hSm : MeasurableSet S := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  let N0 : ℕ := Nat.floor R_lo
  let N1 : ℕ := Nat.ceil R_hi
  let K : ℕ := Nat.ceil Rp
  have hN0_ge64 : 64 ≤ N0 := Nat.le_floor (by exact_mod_cast hRlo)
  have hN0_le : (N0 : ℝ) ≤ R_lo := Nat.floor_le (by linarith)
  have hRlo_lt : R_lo < (N0 : ℝ) + 1 := Nat.lt_floor_add_one R_lo
  have hRhi_le : R_hi ≤ (N1 : ℝ) := Nat.le_ceil R_hi
  have hRp_le : Rp ≤ (K : ℝ) := Nat.le_ceil Rp
  let Ik : Finset ℕ := Finset.Ico N0 (N1 + 1)
  let J : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let Idx : Finset (ℕ × ℤ × ℤ) := Ik ×ˢ (J ×ˢ J)
  let tile : ℕ × ℤ × ℤ → Set (E3 × ℝ) := fun idx =>
    box3 (idx.1 : ℝ) ((idx.1 : ℝ) + 1) (idx.2.1 : ℝ) ((idx.2.1 : ℝ) + 1)
      (idx.2.2 : ℝ) ((idx.2.2 : ℝ) + 1) ×ˢ Ioo 0 T1
  let wIdx : ℕ × ℤ × ℤ → ℝ := fun idx =>
    Real.exp (A + A * (idx.1 : ℝ)) *
    Real.exp (-B * (((idx.2.1.natAbs - 1 : ℕ) : ℝ) ^ 2)) *
    Real.exp (-B * (((idx.2.2.natAbs - 1 : ℕ) : ℝ) ^ 2))
  let f : E3 × ℝ → ℝ := fun p =>
    Real.exp (A * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p)
  have htile_m (idx : ℕ × ℤ × ℤ) : MeasurableSet (tile idx) :=
    (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hT1_lt_L : T1 < L := by dsimp only [T1]; linarith
  have htile_sub (idx : ℕ × ℤ × ℤ) (hidx : idx ∈ Idx) :
      tile idx ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := by
    have hk : N0 ≤ idx.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hidx).1).1
    intro p hp
    refine ⟨show 0 < p.1 0 by
      have : (64 : ℝ) ≤ (idx.1 : ℝ) := by exact_mod_cast (hN0_ge64.trans hk)
      linarith [hp.1.1.1],
      ⟨hp.2.1, hp.2.2.trans hT1_lt_L⟩⟩
  have hS_sub : S ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨show 0 < p.1 0 by linarith [hp.1.1.1],
      ⟨hp.2.1, hp.2.2.trans hT1_lt_L⟩⟩
  have hint_tile (idx : ℕ × ℤ × ℤ) (hidx : idx ∈ Idx) :
      Integrable ((tile idx).indicator (fun p => wIdx idx * (uSq u p + gradUSq u p))) := by
    rw [integrable_indicator_iff (htile_m idx)]
    exact (hu.integrableOn_uSq_add_gradUSq (htile_m idx) (volume_box4_lt_top _ _ _ _ _ _ _ _)
      (htile_sub idx hidx)).const_mul (wIdx idx)
  have hint_L : Integrable (S.indicator f) := by
    rw [integrable_indicator_iff hSm]
    have hint_u := hu.integrableOn_uSq_add_gradUSq hSm (volume_box4_lt_top _ _ _ _ _ _ _ _) hS_sub
    have hmeas : AEStronglyMeasurable f (volume.restrict S) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict.mul hint_u.aestronglyMeasurable
    refine Integrable.mono' (hint_u.const_mul (Real.exp (A * R_hi))) hmeas ?_
    filter_upwards [ae_restrict_mem hSm] with p hp
    have hnn : 0 ≤ uSq u p + gradUSq u p := add_nonneg (uSq_nonneg u p) (gradUSq_nonneg u p)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hnn
    have h1 : A * p.1 0 ≤ A * R_hi := mul_le_mul_of_nonneg_left hp.1.1.2 hA
    nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
  have hint_R : Integrable (fun p : E3 × ℝ =>
      ∑ idx ∈ Idx, (tile idx).indicator (fun p => wIdx idx * (uSq u p + gradUSq u p)) p) :=
    integrable_finsetSum _ fun idx hidx => hint_tile idx hidx
  have hpt (p : E3 × ℝ) :
      S.indicator f p ≤
      ∑ idx ∈ Idx, (tile idx).indicator (fun p => wIdx idx * (uSq u p + gradUSq u p)) p := by
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      let idx0 : ℕ × ℤ × ℤ := (Nat.floor (p.1 0), (⌊p.1 1⌋, ⌊p.1 2⌋))
      have hidx0_mem : idx0 ∈ Idx := by
        simp only [Idx, Finset.mem_product, Ik, J, Finset.mem_Ico, Finset.mem_Icc, idx0]
        refine ⟨⟨Nat.floor_mono hp.1.1.1, Nat.lt_succ_of_le (Nat.floor_le_of_le (hp.1.1.2.trans hRhi_le))⟩,
          ⟨⟨Int.le_floor.mpr (by push_cast; linarith [hp.1.2.1.1]),
            Int.floor_le_iff.mpr (by push_cast; linarith [hp.1.2.1.2])⟩,
           ⟨Int.le_floor.mpr (by push_cast; linarith [hp.1.2.2.1]),
            Int.floor_le_iff.mpr (by push_cast; linarith [hp.1.2.2.2])⟩⟩⟩
      have hp_tile : p ∈ tile idx0 := by
        refine ⟨⟨⟨Nat.floor_le (by linarith [hp.1.1.1]), (Nat.lt_floor_add_one _).le⟩,
          ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
          ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩⟩, hp.2⟩
      have hval : f p ≤ wIdx idx0 * (uSq u p + gradUSq u p) := by
        dsimp only [f, wIdx]
        refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (uSq_nonneg u p) (gradUSq_nonneg u p))
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h0 : A * p.1 0 ≤ A + A * (idx0.1 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hp_tile.1.1.2 hA; linarith
        have h1 := natAbs_sub_one_sq_le_sq hp_tile.1.2.1.1 hp_tile.1.2.1.2
        have h2 := natAbs_sub_one_sq_le_sq hp_tile.1.2.2.1 hp_tile.1.2.2.2
        nlinarith
      calc f p
          ≤ (tile idx0).indicator (fun p => wIdx idx0 * (uSq u p + gradUSq u p)) p := by
            rw [indicator_of_mem hp_tile]; exact hval
        _ ≤ ∑ idx ∈ Idx, (tile idx).indicator (fun p => wIdx idx * (uSq u p + gradUSq u p)) p :=
            Finset.single_le_sum (f := fun idx => (tile idx).indicator (fun p => wIdx idx * (uSq u p + gradUSq u p)) p)
              (fun idx _ => indicator_nonneg (fun p _ =>
                mul_nonneg (by dsimp only [wIdx]; positivity)
                  (add_nonneg (uSq_nonneg u p) (gradUSq_nonneg u p))) p) hidx0_mem
    · rw [indicator_of_notMem hp]
      exact Finset.sum_nonneg fun idx _ => indicator_nonneg (fun p _ =>
        mul_nonneg (by dsimp only [wIdx]; positivity)
          (add_nonneg (uSq_nonneg u p) (gradUSq_nonneg u p))) p
  have hmono := integral_mono hint_L hint_R hpt
  rw [integral_indicator hSm, integral_finsetSum _ (fun idx hidx => hint_tile idx hidx)] at hmono
  have htile_bound (idx : ℕ × ℤ × ℤ) (hidx : idx ∈ Idx) :
      (∫ p : E3 × ℝ, (tile idx).indicator (fun p => wIdx idx * (uSq u p + gradUSq u p)) p) ≤
      wIdx idx * (M1 * Real.exp (-((idx.1 : ℝ) ^ 2) / (400 * T0))) := by
    rw [integral_indicator (htile_m idx), integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [wIdx]; positivity)
    let y : E3 := mk3 (idx.1 : ℝ) (idx.2.1 : ℝ) (idx.2.2 : ℝ)
    have hy0 : 64 ≤ y 0 := by
      have hk : N0 ≤ idx.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hidx).1).1
      have : (64 : ℝ) ≤ (idx.1 : ℝ) := by exact_mod_cast (hN0_ge64.trans hk)
      simpa [y] using this
    let BigT : Set (E3 × ℝ) := box3 (y 0 - 2) (y 0 + 2) (y 1 - 2) (y 1 + 2) (y 2 - 2) (y 2 + 2) ×ˢ Ioo 0 T1
    have hsub_big : tile idx ⊆ BigT := fun p hp => by
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hp.2⟩ <;>
        simp only [y, mk3_zero, mk3_one, mk3_two] <;> linarith [hp.1.1.1, hp.1.1.2, hp.1.2.1.1, hp.1.2.1.2, hp.1.2.2.1, hp.1.2.2.2]
    have hBig_sub : BigT ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
      ⟨show 0 < p.1 0 by linarith [hp.1.1.1, hy0],
        ⟨hp.2.1, hp.2.2.trans hT1_lt_L⟩⟩
    have hint_big := hu.integrableOn_uSq_add_gradUSq ((measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo)
      (volume_box4_lt_top _ _ _ _ _ _ _ _) hBig_sub
    have hsub_le : ∫ p in tile idx, (uSq u p + gradUSq u p) ≤ ∫ p in BigT, (uSq u p + gradUSq u p) :=
      setIntegral_mono_set hint_big
        (Eventually.of_forall fun p => add_nonneg (uSq_nonneg u p) (gradUSq_nonneg u p))
        (Eventually.of_forall hsub_big)
    have hdec := hdecay y hy0
    have hy0_eq : y 0 = (idx.1 : ℝ) := by simp [y]
    rw [hy0_eq] at hdec
    exact hsub_le.trans hdec
  have hsum_step :
      ∫ p in S, f p ≤
      M1 * (3 + 4 / B) ^ 2 * Real.exp A *
        (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) := by
    have h1 := hmono.trans (Finset.sum_le_sum fun idx hidx => htile_bound idx hidx)
    have hfac :
        (∑ idx ∈ Idx, wIdx idx * (M1 * Real.exp (-((idx.1 : ℝ) ^ 2) / (400 * T0)))) =
        M1 * (∑ j ∈ J, Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))) ^ 2 * Real.exp A *
          (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) := by
      dsimp only [Idx, wIdx]
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      have hterm (k : ℕ) (j1 j2 : ℤ) :
          Real.exp (A + A * (k : ℝ)) * Real.exp (-B * (((j1.natAbs - 1 : ℕ) : ℝ) ^ 2)) *
            Real.exp (-B * (((j2.natAbs - 1 : ℕ) : ℝ) ^ 2)) *
            (M1 * Real.exp (-((k : ℝ) ^ 2) / (400 * T0))) =
          (M1 * Real.exp A * Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) *
            (Real.exp (-B * (((j1.natAbs - 1 : ℕ) : ℝ) ^ 2)) *
             Real.exp (-B * (((j2.natAbs - 1 : ℕ) : ℝ) ^ 2))) := by
        rw [Real.exp_add A (A * (k : ℝ)), Real.exp_sub]
        have hneg : Real.exp (-((k : ℝ) ^ 2) / (400 * T0)) = (Real.exp ((k : ℝ) ^ 2 / (400 * T0)))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        rw [hneg, div_eq_mul_inv]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sq]
      ring
    rw [hfac] at h1
    have hJ2 : (∑ j ∈ J, Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))) ^ 2 ≤ (3 + 4 / B) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (sum_exp_neg_sq_int B hB K) 2
    have hnn : 0 ≤ M1 * Real.exp A * (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) :=
      mul_nonneg (mul_nonneg hM1_nn (Real.exp_pos _).le) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    calc ∫ p in S, f p
        ≤ M1 * (∑ j ∈ J, Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))) ^ 2 * Real.exp A *
            (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) := h1
      _ = (∑ j ∈ J, Real.exp (-B * (((j.natAbs - 1 : ℕ) : ℝ) ^ 2))) ^ 2 *
            (M1 * Real.exp A * (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0)))) := by ring
      _ ≤ (3 + 4 / B) ^ 2 *
            (M1 * Real.exp A * (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0)))) :=
            mul_le_mul_of_nonneg_right hJ2 hnn
      _ = M1 * (3 + 4 / B) ^ 2 * Real.exp A *
            (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) := by ring
  constructor
  · have hksum : (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) ≤
        (1 + 3200 * T0) * Real.exp (200 * T0 * A ^ 2) := by
      have hterm (k : ℕ) :
          Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0)) ≤
          Real.exp (200 * T0 * A ^ 2) * Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hsq : 0 ≤ ((k : ℝ) - 400 * T0 * A) ^ 2 / (800 * T0) := by positivity
        have h1 : A * (k : ℝ) - (k : ℝ) ^ 2 / (800 * T0) ≤ 200 * T0 * A ^ 2 := by
          have heq : 200 * T0 * A ^ 2 - (A * (k : ℝ) - (k : ℝ) ^ 2 / (800 * T0)) =
              ((k : ℝ) - 400 * T0 * A) ^ 2 / (800 * T0) := by
            field_simp [hT0_pos.ne']; ring
          linarith
        have h2 : (k : ℝ) ^ 2 / (1600 * T0) ≤ (k : ℝ) ^ 2 / (800 * T0) := by
          have : 0 ≤ (k : ℝ) ^ 2 / T0 := by positivity
          have heq1 : (k : ℝ) ^ 2 / (1600 * T0) = (1 / 1600) * ((k : ℝ) ^ 2 / T0) := by ring
          have heq2 : (k : ℝ) ^ 2 / (800 * T0) = (1 / 800) * ((k : ℝ) ^ 2 / T0) := by ring
          linarith
        have h3 : (k : ℝ) ^ 2 / (400 * T0) = (k : ℝ) ^ 2 / (800 * T0) + (k : ℝ) ^ 2 / (800 * T0) := by ring
        have h4 : -(1 / (1600 * T0)) * (k : ℝ) ^ 2 = -((k : ℝ) ^ 2 / (1600 * T0)) := by ring
        linarith
      have hsub : Ik ⊆ Finset.range (N1 + 1) := fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      calc (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0)))
          ≤ ∑ k ∈ Ik, Real.exp (200 * T0 * A ^ 2) * Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = Real.exp (200 * T0 * A ^ 2) * ∑ k ∈ Ik, Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (200 * T0 * A ^ 2) * ∑ k ∈ Finset.range (N1 + 1), Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ ≤ Real.exp (200 * T0 * A ^ 2) * (1 + 2 / (1 / (1600 * T0))) :=
            mul_le_mul_of_nonneg_left (sum_exp_neg_sq_nat (1 / (1600 * T0)) (by positivity) N1)
              (Real.exp_pos _).le
        _ = (1 + 3200 * T0) * Real.exp (200 * T0 * A ^ 2) := by field_simp [hT0_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hksum (by positivity : 0 ≤ M1 * (3 + 4 / B) ^ 2 * Real.exp A)
    have hrew : M1 * (3 + 4 / B) ^ 2 * Real.exp A * ((1 + 3200 * T0) * Real.exp (200 * T0 * A ^ 2)) =
        M1 * (1 + 3200 * T0) * (3 + 4 / B) ^ 2 * Real.exp (A + 200 * T0 * A ^ 2) := by
      rw [Real.exp_add]; ring
    exact hsum_step.trans (hmul.trans_eq hrew)
  · intro hA_small
    have hksum : (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0))) ≤
        (1 + 3200 * T0) * Real.exp (-(R_lo ^ 2) / (1600 * T0)) := by
      have hterm (k : ℕ) (hk : k ∈ Ik) :
          Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0)) ≤
          Real.exp (-(R_lo ^ 2) / (1600 * T0)) * Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hk_ge : (N0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        have hk_rel : (63 / 64 : ℝ) * R_lo ≤ (k : ℝ) := by linarith
        have hAk : A * (k : ℝ) ≤ (k : ℝ) ^ 2 / (1500 * T0) := by
          have h1 : 1500 * T0 * A ≤ (k : ℝ) := by
            have : 1500 * T0 * A ≤ (63 / 64) * (1600 * T0 * A) := by nlinarith
            linarith
          have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) k)
          rw [le_div_iff₀ (by positivity : 0 < 1500 * T0)]
          nlinarith
        have hRsq : R_lo ^ 2 / (1600 * T0) ≤ (k : ℝ) ^ 2 / (1000 * T0) := by
          have hk2 : ((63 / 64 : ℝ) * R_lo) ^ 2 ≤ (k : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hk_rel 2
          have h1 : (1000 : ℝ) * R_lo ^ 2 ≤ 1600 * (k : ℝ) ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 1600 * 1000 * T0)
          have heq1 : 1000 * R_lo ^ 2 / (1600 * 1000 * T0) = R_lo ^ 2 / (1600 * T0) := by
            field_simp [hT0_pos.ne']
          have heq2 : 1600 * (k : ℝ) ^ 2 / (1600 * 1000 * T0) = (k : ℝ) ^ 2 / (1000 * T0) := by
            field_simp [hT0_pos.ne']
          linarith
        have hcoef : (k : ℝ) ^ 2 / (1500 * T0) + (k : ℝ) ^ 2 / (1000 * T0) + (k : ℝ) ^ 2 / (1600 * T0) ≤
            (k : ℝ) ^ 2 / (400 * T0) := by
          have : 0 ≤ (k : ℝ) ^ 2 / T0 := by positivity
          have heq : (k : ℝ) ^ 2 / (400 * T0) -
              ((k : ℝ) ^ 2 / (1500 * T0) + (k : ℝ) ^ 2 / (1000 * T0) + (k : ℝ) ^ 2 / (1600 * T0)) =
              (5 / 24000) * ((k : ℝ) ^ 2 / T0) := by field_simp [hT0_pos.ne']; ring
          linarith
        have h4 : -(1 / (1600 * T0)) * (k : ℝ) ^ 2 = -((k : ℝ) ^ 2 / (1600 * T0)) := by ring
        have h5 : -(R_lo ^ 2) / (1600 * T0) = -(R_lo ^ 2 / (1600 * T0)) := by ring
        linarith
      have hsub : Ik ⊆ Finset.range (N1 + 1) := fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      calc (∑ k ∈ Ik, Real.exp (A * (k : ℝ) - (k : ℝ) ^ 2 / (400 * T0)))
          ≤ ∑ k ∈ Ik, Real.exp (-(R_lo ^ 2) / (1600 * T0)) * Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) :=
            Finset.sum_le_sum fun k hk => hterm k hk
        _ = Real.exp (-(R_lo ^ 2) / (1600 * T0)) * ∑ k ∈ Ik, Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp (-(R_lo ^ 2) / (1600 * T0)) * ∑ k ∈ Finset.range (N1 + 1), Real.exp (-(1 / (1600 * T0)) * ((k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ ≤ Real.exp (-(R_lo ^ 2) / (1600 * T0)) * (1 + 2 / (1 / (1600 * T0))) :=
            mul_le_mul_of_nonneg_left (sum_exp_neg_sq_nat (1 / (1600 * T0)) (by positivity) N1)
              (Real.exp_pos _).le
        _ = (1 + 3200 * T0) * Real.exp (-(R_lo ^ 2) / (1600 * T0)) := by field_simp [hT0_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hksum (by positivity : 0 ≤ M1 * (3 + 4 / B) ^ 2 * Real.exp A)
    have hrew : M1 * (3 + 4 / B) ^ 2 * Real.exp A * ((1 + 3200 * T0) * Real.exp (-(R_lo ^ 2) / (1600 * T0))) =
        M1 * (1 + 3200 * T0) * (3 + 4 / B) ^ 2 * Real.exp (A - R_lo ^ 2 / (1600 * T0)) := by
      have hneg : -(R_lo ^ 2) / (1600 * T0) = -(R_lo ^ 2 / (1600 * T0)) := by ring
      rw [hneg, Real.exp_neg, Real.exp_sub, div_eq_mul_inv]; ring
    exact hsum_step.trans (hmul.trans_eq hrew)

-- ============================================================================
-- MODULE 5: Step 2 (Half-Space Backward Uniqueness on {x 0 > 0} × [0, T1 / 8])
-- ============================================================================

def step2Chi (eps_x R0 Rp eps0 T1 eta : ℝ) : E3 × ℝ → ℝ :=
  prod4Cut
    (cut1 (eps_x / 4) (eps_x / 2) R0 (2 * R0))
    (cut1 (-2 * Rp) (-Rp) Rp (2 * Rp))
    (cut1 (-2 * Rp) (-Rp) Rp (2 * Rp))
    (cut1 eps0 (2 * eps0) (T1 - 2 * eta) (T1 - eta))

lemma step2_weight2_absorbed {u : E3 → ℝ → E3} {L C eps_x R0 Rp eps0 : ℝ} {m : ℕ}
    (hu : HalfSpaceParabolic u L C)
    (heps_x : 0 < eps_x) (hR0_ge : max (eps_x / 2 + 1) 64 ≤ R0) (hRp_ge : 1 ≤ Rp)
    (hm_ge : max (16 / (min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)) (C ^ 2 + 1) ≤ (m : ℝ))
    (heps0 : 0 < eps0)
    (h2eps0_lt : 2 * eps0 < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8 - 2 * (1 / (m : ℝ))) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    let alpha : ℝ := (m : ℝ) ^ 4
    let eta : ℝ := 1 / (m : ℝ)
    let chi := step2Chi eps_x R0 Rp eps0 T1 eta
    let wG : E3 × ℝ → ℝ := fun p => (mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p)
    let wU : E3 × ℝ → ℝ := fun p => (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p)
    let wR : E3 × ℝ → ℝ := fun p => mu2 T1 p.2 * Real.exp (2 * phi2 T1 alpha p)
    ∫ p : E3 × ℝ,
      ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) ≤
    ∫ p : E3 × ℝ,
      (wG p * gradXSq chi p * uSq u p +
       4 * wR p * (dt chi p) ^ 2 * uSq u p +
       16 * wR p * (lapX chi p) ^ 2 * uSq u p +
       64 * wR p * gradXSq chi p * gradUSq u p) := by
  intro T0 T1 alpha eta chi wG wU wR
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT0_le_C : T0 ≤ 1 / (32 * C ^ 2 + 32) := min_le_right _ _
  have hT0_C_mul : (32 * C ^ 2 + 32) * T0 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hT0_le_C (by positivity : 0 ≤ 32 * C ^ 2 + 32)
    rwa [mul_one_div_cancel (by positivity : (32 * C ^ 2 + 32) ≠ 0)] at this
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  have hT1_le_L : T1 ≤ L := by dsimp only [T1]; linarith only [hT0_le_L2, hT0_pos]
  have hm_ge_C : C ^ 2 + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
  have hm_pos : 0 < (m : ℝ) := by nlinarith only [hm_ge_C, sq_nonneg C]
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have halpha_nn : 0 ≤ alpha := by dsimp only [alpha]; positivity
  have hR0_pos : 0 < R0 := by linarith only [le_max_right (eps_x / 2 + 1) 64, hR0_ge]
  have hRp_pos : 0 < Rp := by linarith only [hRp_ge]
  have hchi_cd : ContDiff ℝ ∞ chi :=
    contDiff_prod4Cut (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _)
  have hchi_supp_box : tsupport chi ⊆
      box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Icc eps0 (T1 - eta) :=
    tsupport_prod4Cut_cut1_subset (by linarith only [heps_x]) (by linarith only [hR0_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [heps0]) (by linarith only [heta_pos])
  have hchi_cs : HasCompactSupport chi :=
    hasCompactSupport_prod4Cut_cut1 (by linarith only [heps_x]) (by linarith only [hR0_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [heps0]) (by linarith only [heta_pos])
  have hchi_sub_T1 : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 T1 := fun p hp => by
    have hb := hchi_supp_box hp
    exact ⟨show 0 < p.1 0 by linarith only [hb.1.1.1, heps_x],
      ⟨by linarith only [hb.2.1, heps0], by linarith only [hb.2.2, heta_pos]⟩⟩
  have hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨(hchi_sub_T1 hp).1, (hchi_sub_T1 hp).2.1, (hchi_sub_T1 hp).2.2.trans_le hT1_le_L⟩
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + T1 ≠ 0 := by
    have := (hchi_sub_T1 hp).2.1; linarith only [this, hT1_pos]
  have hphi_cont : ContinuousOn (phi2 T1 alpha) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + T1) p := continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => (q.1 1) ^ 2 + (q.1 2) ^ 2) p :=
      (((projE3 1).continuous.continuousAt.comp continuousAt_fst).pow 2).add
        (((projE3 2).continuous.continuousAt.comp continuousAt_fst).pow 2)
    exact (((continuousAt_const.mul ((continuousAt_const.sub continuousAt_snd).pow 4)).mul
      ((projE3 0).continuous.continuousAt.comp continuousAt_fst)).sub
      (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))).continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi2 T1 alpha p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu2 T1 p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG_cont : ContinuousOn wG (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwU_cont : ContinuousOn wU (tsupport chi) :=
    ((continuousOn_const.mul ((continuous_const.sub continuous_snd).pow 7).continuousOn).mul hmu_cont).mul hexp_cont
  have hwR_cont : ContinuousOn wR (tsupport chi) := hmu_cont.mul hexp_cont
  have hwR_nn (p : E3 × ℝ) (hp : p ∈ tsupport chi) : 0 ≤ wR p :=
    mul_nonneg (pow_nonneg (by linarith only [(hchi_sub_T1 hp).2.1, hT1_pos]) 3) (Real.exp_pos _).le
  have hwG_abs (p : E3 × ℝ) (hp : p ∈ tsupport chi) : 16 * C ^ 2 * wR p ≤ wG p := by
    have hD := hchi_sub_T1 hp
    have htau_pos : 0 < p.2 + T1 := by linarith only [hD.2.1, hT1_pos]
    have htau_le : p.2 + T1 ≤ T0 / 4 := by dsimp only [T1] at hD ⊢; linarith only [hD.2.2]
    have h1 : 16 * C ^ 2 ≤ 1 / (p.2 + T1) := by
      rw [le_div_iff₀ htau_pos]
      have hmul := mul_le_mul_of_nonneg_left htau_le (by positivity : 0 ≤ 16 * C ^ 2)
      nlinarith only [hmul, hT0_C_mul, hT0_pos]
    have hrew : wG p = (1 / (p.2 + T1)) * wR p := by dsimp only [wG, wR]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right h1 (hwR_nn p hp)
  have hwU_abs (p : E3 × ℝ) (hp : p ∈ tsupport chi) : 8 * C ^ 2 * wR p ≤ wU p := by
    have hb := hchi_supp_box hp
    have hdiff : eta ≤ T1 - p.2 := by linarith only [hb.2.2]
    have hpow7 : eta ^ 7 ≤ (T1 - p.2) ^ 7 := pow_le_pow_left₀ heta_pos.le hdiff 7
    have hcoef_ge : 8 * C ^ 2 ≤ 11 * alpha ^ 2 * (T1 - p.2) ^ 7 := by
      have hm1 := mul_le_mul_of_nonneg_left hpow7 (by positivity : 0 ≤ 11 * alpha ^ 2)
      have heq : 11 * alpha ^ 2 * eta ^ 7 = 11 * (m : ℝ) := by
        dsimp only [alpha, eta]; field_simp [hm_pos.ne']
      linarith only [hm1, heq, hm_ge_C, sq_nonneg C]
    have hrew : wU p = (11 * alpha ^ 2 * (T1 - p.2) ^ 7) * wR p := by dsimp only [wU, wR]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right hcoef_ge (hwR_nn p hp)
  exact vector_carleman_absorbed hu hchi_cd hchi_cs hchi_sub hwG_cont hwU_cont hwR_cont
    hwR_nn hwG_abs hwU_abs fun k =>
    carleman_weight2_reg (hu.parabolicReg k) hT1_pos hT1_le_L halpha_nn hchi_cd hchi_cs hchi_sub_T1

lemma step2_lhs_lower {u : E3 → ℝ → E3} {L C eps_x R_in a R0 Rp eps0 : ℝ} {m : ℕ}
    (hu : HalfSpaceParabolic u L C)
    (heps_x : 0 < eps_x) (hRin_gt : eps_x < R_in)
    (ha0 : 0 < a) (ha1 : a < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 64)
    (hR0_ge : max (max R_in (eps_x / 2 + 1)) 64 ≤ R0) (hRp_ge : max R_in 1 ≤ Rp)
    (hm_ge : max (16 / (min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)) (C ^ 2 + 1) ≤ (m : ℝ))
    (heps0 : 0 < eps0) (h2eps0_le_a : 2 * eps0 ≤ a) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    let alpha : ℝ := (m : ℝ) ^ 4
    let eta : ℝ := 1 / (m : ℝ)
    let chi := step2Chi eps_x R0 Rp eps0 T1 eta
    let wG : E3 × ℝ → ℝ := fun p => (mu2 T1 p.2 / (p.2 + T1)) * Real.exp (2 * phi2 T1 alpha p)
    let wU : E3 × ℝ → ℝ := fun p => (11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2) * Real.exp (2 * phi2 T1 alpha p)
    let c_low : ℝ := (11 / 2) * (7 * T1 / 8) ^ 7 * T1 ^ 3 * Real.exp (-(R_in ^ 2) / (2 * T1))
    c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) *
      (∫ p in (box3 eps_x R_in (-R_in) R_in (-R_in) R_in ×ˢ Ioo a (T1 / 8)), uSq u p) ≤
    ∫ p : E3 × ℝ,
      ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) := by
  intro T0 T1 alpha eta chi wG wU c_low
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  have hT1_le_L : T1 ≤ L := by dsimp only [T1]; linarith only [hT0_le_L2, hT0_pos]
  have hm_ge_T1 : 16 / T1 ≤ (m : ℝ) := (le_max_left _ _).trans hm_ge
  have hm_ge_C : C ^ 2 + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by nlinarith only [hm_ge_C, sq_nonneg C]
  have hm_pos : 0 < (m : ℝ) := by linarith only [hm_ge1]
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have heta_le : eta ≤ T1 / 16 := by
    dsimp only [eta]; rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 16)]
    have h1 := (div_le_iff₀ hT1_pos).mp hm_ge_T1
    linarith only [h1]
  have ha_lt_T18 : a < T1 / 8 := by dsimp only [T1]; linarith only [ha1]
  have hR0_ge_Rin : R_in ≤ R0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hR0_ge
  have hR0_ge_64 : 64 ≤ R0 := (le_max_right _ _).trans hR0_ge
  have hR0_pos : 0 < R0 := by linarith only [hR0_ge_64]
  have hRp_ge_Rin : R_in ≤ Rp := (le_max_left _ _).trans hRp_ge
  have hRp_pos : 0 < Rp := by linarith only [le_max_right R_in 1, hRp_ge]
  have hRin_pos : 0 < R_in := by linarith only [heps_x, hRin_gt]
  let B_in : Set E3 := box3 eps_x R_in (-R_in) R_in (-R_in) R_in
  have hchi_cd : ContDiff ℝ ∞ chi :=
    contDiff_prod4Cut (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _)
  have hchi_supp_box : tsupport chi ⊆
      box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Icc eps0 (T1 - eta) :=
    tsupport_prod4Cut_cut1_subset (by linarith only [heps_x]) (by linarith only [hR0_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [heps0]) (by linarith only [heta_pos])
  have hchi_cs : HasCompactSupport chi :=
    hasCompactSupport_prod4Cut_cut1 (by linarith only [heps_x]) (by linarith only [hR0_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [heps0]) (by linarith only [heta_pos])
  have hchi_sub_T1 : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 T1 := fun p hp => by
    have hb := hchi_supp_box hp
    exact ⟨show 0 < p.1 0 by linarith only [hb.1.1.1, heps_x],
      ⟨by linarith only [hb.2.1, heps0], by linarith only [hb.2.2, heta_pos]⟩⟩
  have hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨(hchi_sub_T1 hp).1, (hchi_sub_T1 hp).2.1, (hchi_sub_T1 hp).2.2.trans_le hT1_le_L⟩
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + T1 ≠ 0 := by
    have := (hchi_sub_T1 hp).2.1; linarith only [this, hT1_pos]
  have hphi_cont : ContinuousOn (phi2 T1 alpha) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + T1) p := continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => (q.1 1) ^ 2 + (q.1 2) ^ 2) p :=
      (((projE3 1).continuous.continuousAt.comp continuousAt_fst).pow 2).add
        (((projE3 2).continuous.continuousAt.comp continuousAt_fst).pow 2)
    exact (((continuousAt_const.mul ((continuousAt_const.sub continuousAt_snd).pow 4)).mul
      ((projE3 0).continuous.continuousAt.comp continuousAt_fst)).sub
      (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))).continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi2 T1 alpha p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu2 T1 p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG_cont : ContinuousOn wG (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwU_cont : ContinuousOn wU (tsupport chi) :=
    ((continuousOn_const.mul ((continuous_const.sub continuous_snd).pow 7).continuousOn).mul hmu_cont).mul hexp_cont
  have hBm : MeasurableSet (B_in ×ˢ Ioo a (T1 / 8)) := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hBsub : B_in ×ˢ Ioo a (T1 / 8) ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨show 0 < p.1 0 by linarith only [hp.1.1.1, heps_x],
      ⟨by linarith only [hp.2.1, ha0], by linarith only [hp.2.2, hT1_pos, hT1_le_L]⟩⟩
  have hint_in : IntegrableOn (uSq u) (B_in ×ˢ Ioo a (T1 / 8)) volume := by
    refine Integrable.mono' (integrableOn_const (C := C ^ 2) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne))
      (hu.aestronglyMeasurable_uSq_on hBm hBsub) ?_
    filter_upwards [ae_restrict_mem hBm] with p hp
    rw [Real.norm_of_nonneg (uSq_nonneg u p)]
    exact hu.uSq_le (hBsub hp).1 (hBsub hp).2
  have hK := hchi_cs.isCompact; have hKm := hK.measurableSet
  have hint_full : Integrable (fun p : E3 × ℝ =>
      (1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) :=
    (integrable_prod_on_compact hK ((continuousOn_const.mul hwG_cont).mul (hchi_cd.continuous.pow 2).continuousOn)
      (hu.aestronglyMeasurable_gradUSq_on hKm hchi_sub)
      ⟨9 * C ^ 2, by positivity, fun p hp => by
        rw [abs_of_nonneg (gradUSq_nonneg u p)]; exact hu.gradUSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
      fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp]).add
    (integrable_prod_on_compact hK ((continuousOn_const.mul hwU_cont).mul (hchi_cd.continuous.pow 2).continuousOn)
      (hu.aestronglyMeasurable_uSq_on hKm hchi_sub)
      ⟨C ^ 2, sq_nonneg C, fun p hp => by
        rw [abs_of_nonneg (uSq_nonneg u p)]; exact hu.uSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
      fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp])
  have hnn_full (p : E3 × ℝ) :
      0 ≤ (1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p := by
    by_cases hp : p ∈ tsupport chi
    · have hD := hchi_sub_T1 hp
      have htau : 0 < p.2 + T1 := by linarith only [hD.2.1, hT1_pos]
      have hdiff : 0 < T1 - p.2 := by linarith only [hD.2.2]
      have hwG0 : 0 ≤ wG p := by dsimp only [wG, mu2]; positivity
      have hwU0 : 0 ≤ wU p := by dsimp only [wU, mu2]; positivity
      have := gradUSq_nonneg u p; have := uSq_nonneg u p; positivity
    · simp [image_eq_zero_of_notMem_tsupport hp]
  rw [← integral_const_mul]
  calc ∫ p in (B_in ×ˢ Ioo a (T1 / 8)),
        c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) * uSq u p
      ≤ ∫ p in (B_in ×ˢ Ioo a (T1 / 8)),
          ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) := by
        refine setIntegral_mono_on (hint_in.const_mul _) hint_full.integrableOn hBm fun p hp => ?_
        have hchi1 : chi p = 1 := by
          dsimp only [chi, step2Chi, prod4Cut, prod3Fun]
          rw [cut1_eq_one_of_mem (by linarith only [heps_x]) (by linarith only [hR0_pos])
                (by linarith only [hp.1.1.1, heps_x]) (by linarith only [hp.1.1.2, hR0_ge_Rin]),
            cut1_eq_one_of_mem (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
                (by linarith only [hp.1.2.1.1, hRp_ge_Rin]) (by linarith only [hp.1.2.1.2, hRp_ge_Rin]),
            cut1_eq_one_of_mem (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
                (by linarith only [hp.1.2.2.1, hRp_ge_Rin]) (by linarith only [hp.1.2.2.2, hRp_ge_Rin]),
            cut1_eq_one_of_mem (by linarith only [heps0]) (by linarith only [heta_pos])
                (by linarith only [hp.2.1, h2eps0_le_a]) (by linarith only [hp.2.2, heta_le, hT1_pos])]
          ring
        have hdiff_ge : 7 * T1 / 8 ≤ T1 - p.2 := by linarith only [hp.2.2]
        have hdiff_nn : 0 ≤ T1 - p.2 := by linarith only [hdiff_ge, hT1_pos]
        have htau_ge : T1 ≤ p.2 + T1 := by linarith only [hp.2.1, ha0]
        have htau_pos : 0 < p.2 + T1 := by linarith only [htau_ge, hT1_pos]
        have h1_term : (2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x ≤
            2 * alpha * (T1 - p.2) ^ 4 * p.1 0 := by
          have hp4 : (7 * T1 / 8) ^ 4 ≤ (T1 - p.2) ^ 4 :=
            pow_le_pow_left₀ (by linarith only [hT1_pos]) hdiff_ge 4
          have hm1 := mul_le_mul_of_nonneg_left hp4 (by positivity : 0 ≤ 2 * alpha)
          have hm2 := mul_le_mul hm1 hp.1.1.1 heps_x.le (by positivity)
          have heq : 2 * alpha * (7 * T1 / 8) ^ 4 * eps_x =
              (2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x := by dsimp only [alpha]; ring
          linarith only [hm2, heq]
        have h2_term : ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (4 * (p.2 + T1)) ≤ R_in ^ 2 / (2 * T1) := by
          have hx1 : (p.1 1) ^ 2 ≤ R_in ^ 2 := by nlinarith only [hp.1.2.1.1, hp.1.2.1.2, hRin_pos]
          have hx2 : (p.1 2) ^ 2 ≤ R_in ^ 2 := by nlinarith only [hp.1.2.2.1, hp.1.2.2.2, hRin_pos]
          have hnum : (p.1 1) ^ 2 + (p.1 2) ^ 2 ≤ 2 * R_in ^ 2 := by linarith only [hx1, hx2]
          have hd : ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (4 * (p.2 + T1)) ≤ (2 * R_in ^ 2) / (4 * T1) :=
            div_le_div₀ (by positivity) hnum (by positivity) (by linarith only [htau_ge])
          have heq : 2 * R_in ^ 2 / (4 * T1) = R_in ^ 2 / (2 * T1) := by field_simp [hT1_pos.ne']; ring
          exact hd.trans_eq heq
        have hexp_ge : Real.exp (-(R_in ^ 2) / (2 * T1)) *
            Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) ≤
            Real.exp (2 * phi2 T1 alpha p) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have h2phi : 2 * phi2 T1 alpha p =
              2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (4 * (p.2 + T1)) := by
            dsimp only [phi2]; field_simp [htau_pos.ne']; ring
          have hneg : -(R_in ^ 2) / (2 * T1) = -(R_in ^ 2 / (2 * T1)) := by ring
          linarith only [h2phi, h1_term, h2_term, hneg]
        have hcoef_ge : 11 * (7 * T1 / 8) ^ 7 * T1 ^ 3 ≤
            11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2 := by
          have ha2 : 1 ≤ alpha ^ 2 := by
            dsimp only [alpha]; exact one_le_pow₀ (one_le_pow₀ hm_ge1)
          have hd7 : (7 * T1 / 8) ^ 7 ≤ (T1 - p.2) ^ 7 :=
            pow_le_pow_left₀ (by linarith only [hT1_pos]) hdiff_ge 7
          have hm3 : T1 ^ 3 ≤ mu2 T1 p.2 := by
            dsimp only [mu2]; exact pow_le_pow_left₀ hT1_pos.le htau_ge 3
          have h1 := mul_le_mul (show 11 ≤ 11 * alpha ^ 2 by linarith only [ha2]) hd7
            (by positivity) (by positivity)
          have h1_nn : 0 ≤ 11 * alpha ^ 2 * (T1 - p.2) ^ 7 := by positivity
          exact mul_le_mul h1 hm3 (by positivity) h1_nn
        have hwU_ge : c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) ≤
            (1 / 2) * wU p := by
          have hmu_nn : 0 ≤ mu2 T1 p.2 := by dsimp only [mu2]; positivity
          have hcoef_nn : 0 ≤ 11 * alpha ^ 2 * (T1 - p.2) ^ 7 * mu2 T1 p.2 := by positivity
          have hm := mul_le_mul hcoef_ge hexp_ge (by positivity) hcoef_nn
          have hl : (1 / 2) * (11 * (7 * T1 / 8) ^ 7 * T1 ^ 3 *
              (Real.exp (-(R_in ^ 2) / (2 * T1)) * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x))) =
              c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) := by
            dsimp only [c_low]; ring
          dsimp only [wU]; linarith only [hm, hl]
        have hG_nn : 0 ≤ (1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p := by
          have : 0 ≤ wG p := by dsimp only [wG, mu2]; positivity
          have := gradUSq_nonneg u p; positivity
        rw [hchi1, one_pow, mul_one] at hG_nn ⊢
        have hm := mul_le_mul_of_nonneg_right hwU_ge (uSq_nonneg u p)
        linarith only [hm, hG_nn]
    _ ≤ ∫ p : E3 × ℝ,
          ((1 / 4) * wG p * (chi p) ^ 2 * gradUSq u p + (1 / 2) * wU p * (chi p) ^ 2 * uSq u p) :=
        setIntegral_le_integral hint_full (Eventually.of_forall hnn_full)

lemma step2_rhs_pt_x0 {u : E3 → ℝ → E3} {L C eps_x R0 Rp T1 alpha : ℝ} {p : E3 × ℝ}
    (hu : HalfSpaceParabolic u L C)
    (hT1_pos : 0 < T1) (hT1_le_L : T1 ≤ L) (halpha_nn : 0 ≤ alpha)
    (heps_x : 0 < eps_x) (hR0_ge_ex : eps_x / 2 + 1 ≤ R0) (hR0_ge_64 : 64 ≤ R0) (hRp_pos : 0 < Rp)
    (hp_box : p.1 ∈ box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp))
    (hp_t : p.2 ∈ Ioo 0 T1)
    (hexp_le : Real.exp (2 * phi2 T1 alpha p) ≤
      Real.exp (2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - (1 / (8 * T1)) * ((p.1 1) ^ 2 + (p.1 2) ^ 2))) :
    let B : ℝ := 1 / (8 * T1)
    let A_full : ℝ := 2 * alpha * T1 ^ 4
    let chiX : E3 → ℝ := prod3Fun (cut1 (eps_x / 4) (eps_x / 2) R0 (2 * R0))
      (cut1 (-2 * Rp) (-Rp) Rp (2 * Rp)) (cut1 (-2 * Rp) (-Rp) Rp (2 * Rp))
    let S_left := box3 (eps_x / 4) (eps_x / 2) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let S_right := box3 R0 (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let K_left : ℝ := (65 * (4 * K_st1 / eps_x) ^ 2 + 48 * (16 * K_st2 / eps_x ^ 2) ^ 2) * (10 * C ^ 2)
    let K_right : ℝ := 65 * K_st1 ^ 2 + 48 * K_st2 ^ 2
    Real.exp (2 * phi2 T1 alpha p) * (pderiv 0 chiX p.1) ^ 2 * uSq u p +
    16 * Real.exp (2 * phi2 T1 alpha p) * (3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2) * uSq u p +
    64 * Real.exp (2 * phi2 T1 alpha p) * (pderiv 0 chiX p.1) ^ 2 * gradUSq u p ≤
    S_left.indicator (fun q => K_left * Real.exp (alpha * T1 ^ 4 * eps_x) *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p +
    S_right.indicator (fun q => K_right *
      Real.exp (A_full * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p := by
  intro B A_full chiX S_left S_right K_left K_right
  have hK1 := K_st1_pos; have hK2 := K_st2_pos
  have hR0_pos : 0 < R0 := by linarith only [hR0_ge_64]
  have hA_full_nn : 0 ≤ A_full := by dsimp only [A_full]; positivity
  have hD1 : 0 < p.1 0 := by linarith only [hp_box.1.1, heps_x]
  have hD : p.1 0 > 0 ∧ p.2 ∈ Ioo 0 L := ⟨hD1, hp_t.1, hp_t.2.trans_le hT1_le_L⟩
  have huSq_le := hu.uSq_le hD.1 hD.2
  have hgSq_le := hu.gradUSq_le hD.1 hD.2
  have huSq_nn := uSq_nonneg u p
  have hgSq_nn := gradUSq_nonneg u p
  have hpow4_le : (T1 - p.2) ^ 4 ≤ T1 ^ 4 :=
    pow_le_pow_left₀ (by linarith only [hp_t.2]) (by linarith only [hp_t.1]) 4
  have hA_le_full : 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 ≤ A_full * p.1 0 := by
    have hm1 := mul_le_mul_of_nonneg_left hpow4_le (by positivity : 0 ≤ 2 * alpha)
    exact mul_le_mul_of_nonneg_right hm1 hD1.le
  let cx0 : ℝ → ℝ := cut1 (eps_x / 4) (eps_x / 2) R0 (2 * R0)
  let cxp : ℝ → ℝ := cut1 (-2 * Rp) (-Rp) Rp (2 * Rp)
  have hcx0_cd : ContDiff ℝ ∞ cx0 := contDiff_cut1 _ _ _ _
  have hcxp_cd : ContDiff ℝ ∞ cxp := contDiff_cut1 _ _ _ _
  have hcxp_bd (s : ℝ) : 0 ≤ cxp s ∧ cxp s ≤ 1 := ⟨cut1_nonneg _ _ _ _ s, cut1_le_one _ _ _ _ s⟩
  have hp0_eq : pderiv 0 chiX p.1 = deriv cx0 (p.1 0) * cxp (p.1 1) * cxp (p.1 2) :=
    pderiv_prod3Fun (hcx0_cd.of_le (by simp)) (hcxp_cd.of_le (by simp))
      (hcxp_cd.of_le (by simp)) p.1 0
  have hp00_eq : pderiv 0 (pderiv 0 chiX) p.1 = deriv (deriv cx0) (p.1 0) * cxp (p.1 1) * cxp (p.1 2) :=
    pderiv_pderiv_prod3Fun hcx0_cd hcxp_cd hcxp_cd p.1 0
  have hc12 : |cxp (p.1 1) * cxp (p.1 2)| ≤ 1 := by
    have a1 := hcxp_bd (p.1 1); have a2 := hcxp_bd (p.1 2)
    rw [abs_of_nonneg (mul_nonneg a1.1 a2.1)]
    nlinarith only [a1.1, a1.2, a2.1, a2.2]
  have hKl_nn : 0 ≤ K_left := by dsimp only [K_left]; positivity
  have hKr_nn : 0 ≤ K_right := by dsimp only [K_right]; positivity
  have hnn1 : 0 ≤ S_left.indicator (fun q => K_left * Real.exp (alpha * T1 ^ 4 * eps_x) *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p :=
    indicator_nonneg (fun _ _ => by positivity) p
  have hnn2 : 0 ≤ S_right.indicator (fun q => K_right *
      Real.exp (A_full * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p :=
    indicator_nonneg (fun q _ => mul_nonneg (by positivity) (add_nonneg (uSq_nonneg u q) (gradUSq_nonneg u q))) p
  by_cases htr : p.1 0 ∈ Ioo (eps_x / 4) (eps_x / 2) ∪ Ioo R0 (2 * R0)
  · rcases htr with hlo | hhi
    · have hp_left : p ∈ S_left := ⟨⟨⟨hlo.1.le, hlo.2.le⟩, hp_box.2.1, hp_box.2.2⟩, hp_t⟩
      rw [indicator_of_mem hp_left]
      have hd1 : |deriv cx0 (p.1 0)| ≤ 4 * K_st1 / eps_x := by
        have h := abs_deriv_cut1_le_left (a := eps_x / 4) (b := eps_x / 2) (c := R0) (d := 2 * R0) (t := p.1 0)
          (by linarith only [heps_x]) (by linarith only [hR0_pos]) (by linarith only [hlo.2, hR0_ge_ex])
        have heq : K_st1 / (eps_x / 2 - eps_x / 4) = 4 * K_st1 / eps_x := by field_simp [heps_x.ne']; ring
        exact h.trans_eq heq
      have hd2 : |deriv (deriv cx0) (p.1 0)| ≤ 16 * K_st2 / eps_x ^ 2 := by
        have h := abs_deriv2_cut1_le_left (a := eps_x / 4) (b := eps_x / 2) (c := R0) (d := 2 * R0) (t := p.1 0)
          (by linarith only [heps_x]) (by linarith only [hR0_pos]) (by linarith only [hlo.2, hR0_ge_ex])
        have heq : K_st2 / (eps_x / 2 - eps_x / 4) ^ 2 = 16 * K_st2 / eps_x ^ 2 := by
          field_simp [heps_x.ne']; ring
        exact h.trans_eq heq
      have hsq1 : (pderiv 0 chiX p.1) ^ 2 ≤ (4 * K_st1 / eps_x) ^ 2 := by
        rw [hp0_eq, ← sq_abs (deriv cx0 (p.1 0) * cxp (p.1 1) * cxp (p.1 2)), mul_assoc, abs_mul]
        have h1 := mul_le_mul hd1 hc12 (abs_nonneg _) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 2
      have hsq2 : (pderiv 0 (pderiv 0 chiX) p.1) ^ 2 ≤ (16 * K_st2 / eps_x ^ 2) ^ 2 := by
        rw [hp00_eq, ← sq_abs (deriv (deriv cx0) (p.1 0) * cxp (p.1 1) * cxp (p.1 2)), mul_assoc, abs_mul]
        have h1 := mul_le_mul hd2 hc12 (abs_nonneg _) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 2
      have hexp_lo : Real.exp (2 * phi2 T1 alpha p) ≤
          Real.exp (alpha * T1 ^ 4 * eps_x) * Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) := by
        rw [← Real.exp_add]
        refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
        have hm := mul_le_mul_of_nonneg_left hlo.2.le hA_full_nn
        have heq : A_full * (eps_x / 2) = alpha * T1 ^ 4 * eps_x := by dsimp only [A_full]; ring
        have hB_eq : -(B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) = -B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) := by ring
        change 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) ≤ _
        linarith only [hA_le_full, hm, heq, hB_eq]
      have hcomb : (pderiv 0 chiX p.1) ^ 2 * uSq u p +
          16 * (3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2) * uSq u p +
          64 * (pderiv 0 chiX p.1) ^ 2 * gradUSq u p ≤ K_left := by
        have t1 := mul_le_mul hsq1 (show uSq u p ≤ 10 * C ^ 2 by linarith only [huSq_le, sq_nonneg C]) huSq_nn (by positivity)
        have t2 := mul_le_mul hsq2 (show uSq u p ≤ 10 * C ^ 2 by linarith only [huSq_le, sq_nonneg C]) huSq_nn (by positivity)
        have t3 := mul_le_mul hsq1 (show gradUSq u p ≤ 10 * C ^ 2 by linarith only [hgSq_le, sq_nonneg C]) hgSq_nn (by positivity)
        have heq : (4 * K_st1 / eps_x) ^ 2 * (10 * C ^ 2) +
            48 * ((16 * K_st2 / eps_x ^ 2) ^ 2 * (10 * C ^ 2)) +
            64 * ((4 * K_st1 / eps_x) ^ 2 * (10 * C ^ 2)) = K_left := by dsimp only [K_left]; ring
        linarith only [t1, t2, t3, heq]
      have hmul := mul_le_mul hexp_lo hcomb (by positivity) (by positivity)
      have hl : Real.exp (2 * phi2 T1 alpha p) * ((pderiv 0 chiX p.1) ^ 2 * uSq u p +
          16 * (3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2) * uSq u p +
          64 * (pderiv 0 chiX p.1) ^ 2 * gradUSq u p) =
          Real.exp (2 * phi2 T1 alpha p) * (pderiv 0 chiX p.1) ^ 2 * uSq u p +
          16 * Real.exp (2 * phi2 T1 alpha p) * (3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2) * uSq u p +
          64 * Real.exp (2 * phi2 T1 alpha p) * (pderiv 0 chiX p.1) ^ 2 * gradUSq u p := by ring
      have hr : Real.exp (alpha * T1 ^ 4 * eps_x) * Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * K_left =
          K_left * Real.exp (alpha * T1 ^ 4 * eps_x) * Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) := by ring
      linarith only [hmul, hl, hr, hnn2]
    · have hp_right : p ∈ S_right := ⟨⟨⟨hhi.1.le, hhi.2.le⟩, hp_box.2.1, hp_box.2.2⟩, hp_t⟩
      rw [indicator_of_mem hp_right]
      have hd1 : |deriv cx0 (p.1 0)| ≤ K_st1 := by
        have h := abs_deriv_cut1_le_right (a := eps_x / 4) (b := eps_x / 2) (c := R0) (d := 2 * R0) (t := p.1 0)
          (by linarith only [heps_x]) (by linarith only [hR0_pos]) (by linarith only [hhi.1, hR0_ge_ex])
        rw [show 2 * R0 - R0 = R0 by ring] at h
        exact h.trans (div_le_self hK1.le (by linarith only [hR0_ge_64]))
      have hd2 : |deriv (deriv cx0) (p.1 0)| ≤ K_st2 := by
        have h := abs_deriv2_cut1_le_right (a := eps_x / 4) (b := eps_x / 2) (c := R0) (d := 2 * R0) (t := p.1 0)
          (by linarith only [heps_x]) (by linarith only [hR0_pos]) (by linarith only [hhi.1, hR0_ge_ex])
        rw [show 2 * R0 - R0 = R0 by ring] at h
        exact h.trans (div_le_self hK2.le (by nlinarith only [hR0_ge_64]))
      have hsq1 : (pderiv 0 chiX p.1) ^ 2 ≤ K_st1 ^ 2 := by
        rw [hp0_eq, ← sq_abs (deriv cx0 (p.1 0) * cxp (p.1 1) * cxp (p.1 2)), mul_assoc, abs_mul]
        have h1 := mul_le_mul hd1 hc12 (abs_nonneg _) hK1.le
        exact pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 2
      have hsq2 : (pderiv 0 (pderiv 0 chiX) p.1) ^ 2 ≤ K_st2 ^ 2 := by
        rw [hp00_eq, ← sq_abs (deriv (deriv cx0) (p.1 0) * cxp (p.1 1) * cxp (p.1 2)), mul_assoc, abs_mul]
        have h1 := mul_le_mul hd2 hc12 (abs_nonneg _) hK2.le
        exact pow_le_pow_left₀ (by positivity) (by linarith only [h1]) 2
      have hexp_hi : Real.exp (2 * phi2 T1 alpha p) ≤
          Real.exp (A_full * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) :=
        hexp_le.trans (Real.exp_le_exp.mpr (by linarith only [hA_le_full]))
      have hcomb : (pderiv 0 chiX p.1) ^ 2 * uSq u p +
          16 * (3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2) * uSq u p +
          64 * (pderiv 0 chiX p.1) ^ 2 * gradUSq u p ≤ K_right * (uSq u p + gradUSq u p) := by
        have t1 := mul_le_mul_of_nonneg_right hsq1 huSq_nn
        have t2 := mul_le_mul_of_nonneg_right hsq2 huSq_nn
        have t3 := mul_le_mul_of_nonneg_right hsq1 hgSq_nn
        have h4 := mul_nonneg (sq_nonneg K_st1) huSq_nn
        have h5 := mul_nonneg (sq_nonneg K_st1) hgSq_nn
        have h6 := mul_nonneg (sq_nonneg K_st2) hgSq_nn
        dsimp only [K_right]; linarith only [t1, t2, t3, h4, h5, h6]
      have hmul := mul_le_mul hexp_hi hcomb (by positivity) (by positivity)
      have hl : Real.exp (2 * phi2 T1 alpha p) * ((pderiv 0 chiX p.1) ^ 2 * uSq u p +
          16 * (3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2) * uSq u p +
          64 * (pderiv 0 chiX p.1) ^ 2 * gradUSq u p) =
          Real.exp (2 * phi2 T1 alpha p) * (pderiv 0 chiX p.1) ^ 2 * uSq u p +
          16 * Real.exp (2 * phi2 T1 alpha p) * (3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2) * uSq u p +
          64 * Real.exp (2 * phi2 T1 alpha p) * (pderiv 0 chiX p.1) ^ 2 * gradUSq u p := by ring
      have hr : Real.exp (A_full * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) *
          (K_right * (uSq u p + gradUSq u p)) =
          K_right * Real.exp (A_full * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) *
          (uSq u p + gradUSq u p) := by ring
      linarith only [hmul, hl, hr, hnn1]
  · have hd10 := deriv_cut1_eq_zero_of_not_trans (by linarith only [heps_x])
      (by linarith only [hR0_ge_ex]) (by linarith only [hR0_pos]) htr
    have hd20 := deriv2_cut1_eq_zero_of_not_trans (by linarith only [heps_x])
      (by linarith only [hR0_ge_ex]) (by linarith only [hR0_pos]) htr
    rw [hp0_eq, hp00_eq, hd10, hd20]
    simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    linarith only [hnn1, hnn2]

lemma step2_rhs_pt_x12 {u : E3 → ℝ → E3} {L C eps_x R0 Rp T1 alpha : ℝ} {p : E3 × ℝ}
    (hu : HalfSpaceParabolic u L C)
    (hT1_pos : 0 < T1) (hT1_le_L : T1 ≤ L) (halpha_nn : 0 ≤ alpha)
    (heps_x : 0 < eps_x) (hRp_ge : 1 ≤ Rp)
    (hp_box : p.1 ∈ box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp))
    (hp_t : p.2 ∈ Ioo 0 T1)
    (hexp_le : Real.exp (2 * phi2 T1 alpha p) ≤
      Real.exp (2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - (1 / (8 * T1)) * ((p.1 1) ^ 2 + (p.1 2) ^ 2))) :
    let B : ℝ := 1 / (8 * T1)
    let chiX : E3 → ℝ := prod3Fun (cut1 (eps_x / 4) (eps_x / 2) R0 (2 * R0))
      (cut1 (-2 * Rp) (-Rp) Rp (2 * Rp)) (cut1 (-2 * Rp) (-Rp) Rp (2 * Rp))
    let S_all := box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let K_trans : ℝ := 2 * (65 * K_st1 ^ 2 + 48 * K_st2 ^ 2) * (10 * C ^ 2)
    Real.exp (2 * phi2 T1 alpha p) * ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * uSq u p +
    16 * Real.exp (2 * phi2 T1 alpha p) *
      (3 * (pderiv 1 (pderiv 1 chiX) p.1) ^ 2 + 3 * (pderiv 2 (pderiv 2 chiX) p.1) ^ 2) * uSq u p +
    64 * Real.exp (2 * phi2 T1 alpha p) * ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * gradUSq u p ≤
    S_all.indicator (fun _ => K_trans * Real.exp (4 * alpha * T1 ^ 4 * R0 - B * Rp ^ 2)) p := by
  intro B chiX S_all K_trans
  have hK1 := K_st1_pos; have hK2 := K_st2_pos
  have hRp_pos : 0 < Rp := by linarith only [hRp_ge]
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hD1 : 0 < p.1 0 := by linarith only [hp_box.1.1, heps_x]
  have hD : p.1 0 > 0 ∧ p.2 ∈ Ioo 0 L := ⟨hD1, hp_t.1, hp_t.2.trans_le hT1_le_L⟩
  have huSq_le := hu.uSq_le hD.1 hD.2
  have hgSq_le := hu.gradUSq_le hD.1 hD.2
  have huSq_nn := uSq_nonneg u p
  have hgSq_nn := gradUSq_nonneg u p
  have hpow4_le : (T1 - p.2) ^ 4 ≤ T1 ^ 4 :=
    pow_le_pow_left₀ (by linarith only [hp_t.2]) (by linarith only [hp_t.1]) 4
  have hA_le_4R0 : 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 ≤ 4 * alpha * T1 ^ 4 * R0 := by
    have hm1 := mul_le_mul_of_nonneg_left hpow4_le (by positivity : 0 ≤ 2 * alpha)
    have hm2 := mul_le_mul_of_nonneg_right hm1 hD1.le
    have hm3 := mul_le_mul_of_nonneg_left hp_box.1.2 (by positivity : 0 ≤ 2 * alpha * T1 ^ 4)
    have heq : 2 * alpha * T1 ^ 4 * (2 * R0) = 4 * alpha * T1 ^ 4 * R0 := by ring
    linarith only [hm2, hm3, heq]
  have hp_all : p ∈ S_all := ⟨hp_box, hp_t⟩
  rw [indicator_of_mem hp_all]
  let cx0 : ℝ → ℝ := cut1 (eps_x / 4) (eps_x / 2) R0 (2 * R0)
  let cxp : ℝ → ℝ := cut1 (-2 * Rp) (-Rp) Rp (2 * Rp)
  have hcx0_cd : ContDiff ℝ ∞ cx0 := contDiff_cut1 _ _ _ _
  have hcxp_cd : ContDiff ℝ ∞ cxp := contDiff_cut1 _ _ _ _
  have hcx0_bd (s : ℝ) : 0 ≤ cx0 s ∧ cx0 s ≤ 1 := ⟨cut1_nonneg _ _ _ _ s, cut1_le_one _ _ _ _ s⟩
  have hcxp_bd (s : ℝ) : 0 ≤ cxp s ∧ cxp s ≤ 1 := ⟨cut1_nonneg _ _ _ _ s, cut1_le_one _ _ _ _ s⟩
  have hp1_eq : pderiv 1 chiX p.1 = cx0 (p.1 0) * deriv cxp (p.1 1) * cxp (p.1 2) :=
    pderiv_prod3Fun (hcx0_cd.of_le (by simp)) (hcxp_cd.of_le (by simp))
      (hcxp_cd.of_le (by simp)) p.1 1
  have hp2_eq : pderiv 2 chiX p.1 = cx0 (p.1 0) * cxp (p.1 1) * deriv cxp (p.1 2) :=
    pderiv_prod3Fun (hcx0_cd.of_le (by simp)) (hcxp_cd.of_le (by simp))
      (hcxp_cd.of_le (by simp)) p.1 2
  have hp11_eq : pderiv 1 (pderiv 1 chiX) p.1 = cx0 (p.1 0) * deriv (deriv cxp) (p.1 1) * cxp (p.1 2) :=
    pderiv_pderiv_prod3Fun hcx0_cd hcxp_cd hcxp_cd p.1 1
  have hp22_eq : pderiv 2 (pderiv 2 chiX) p.1 = cx0 (p.1 0) * cxp (p.1 1) * deriv (deriv cxp) (p.1 2) :=
    pderiv_pderiv_prod3Fun hcx0_cd hcxp_cd hcxp_cd p.1 2
  have hKt_nn : 0 ≤ K_trans := by dsimp only [K_trans]; positivity
  by_cases htr : p.1 1 ∈ Ioo (-2 * Rp) (-Rp) ∪ Ioo Rp (2 * Rp) ∨
      p.1 2 ∈ Ioo (-2 * Rp) (-Rp) ∪ Ioo Rp (2 * Rp)
  · have hsq_rp : Rp ^ 2 ≤ (p.1 1) ^ 2 + (p.1 2) ^ 2 := by
      rcases htr with (h1 | h1) | (h2 | h2)
      · nlinarith only [h1.2, hRp_pos, sq_nonneg (p.1 2)]
      · nlinarith only [h1.1, hRp_pos, sq_nonneg (p.1 2)]
      · nlinarith only [h2.2, hRp_pos, sq_nonneg (p.1 1)]
      · nlinarith only [h2.1, hRp_pos, sq_nonneg (p.1 1)]
    have hdc (s : ℝ) : |deriv cxp s| ≤ K_st1 ∧ |deriv (deriv cxp) s| ≤ K_st2 := by
      constructor
      · by_cases hlt : s < Rp
        · have h := abs_deriv_cut1_le_left (a := -2 * Rp) (b := -Rp) (c := Rp) (d := 2 * Rp) (t := s)
            (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) hlt
          rw [show -Rp - (-2 * Rp) = Rp by ring] at h
          exact h.trans (div_le_self hK1.le hRp_ge)
        · have h := abs_deriv_cut1_le_right (a := -2 * Rp) (b := -Rp) (c := Rp) (d := 2 * Rp) (t := s)
            (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) (by linarith only [hlt, hRp_pos])
          rw [show 2 * Rp - Rp = Rp by ring] at h
          exact h.trans (div_le_self hK1.le hRp_ge)
      · by_cases hlt : s < Rp
        · have h := abs_deriv2_cut1_le_left (a := -2 * Rp) (b := -Rp) (c := Rp) (d := 2 * Rp) (t := s)
            (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) hlt
          rw [show -Rp - (-2 * Rp) = Rp by ring] at h
          exact h.trans (div_le_self hK2.le (by nlinarith only [hRp_ge]))
        · have h := abs_deriv2_cut1_le_right (a := -2 * Rp) (b := -Rp) (c := Rp) (d := 2 * Rp) (t := s)
            (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) (by linarith only [hlt, hRp_pos])
          rw [show 2 * Rp - Rp = Rp by ring] at h
          exact h.trans (div_le_self hK2.le (by nlinarith only [hRp_ge]))
    have h0 := hcx0_bd (p.1 0); have h1 := hcxp_bd (p.1 1); have h2 := hcxp_bd (p.1 2)
    have hsq_p1 : (pderiv 1 chiX p.1) ^ 2 ≤ K_st1 ^ 2 := by
      rw [hp1_eq, ← sq_abs (cx0 (p.1 0) * deriv cxp (p.1 1) * cxp (p.1 2)),
        abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_nonneg h2.1]
      have m1 := mul_le_mul h0.2 (hdc (p.1 1)).1 (abs_nonneg _) zero_le_one
      have m2 := mul_le_mul m1 h2.2 h2.1 (by linarith only [hK1])
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg h0.1 (abs_nonneg _)) h2.1) (by linarith only [m2]) 2
    have hsq_p2 : (pderiv 2 chiX p.1) ^ 2 ≤ K_st1 ^ 2 := by
      rw [hp2_eq, ← sq_abs (cx0 (p.1 0) * cxp (p.1 1) * deriv cxp (p.1 2)),
        abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_nonneg h1.1]
      have m1 := mul_le_mul h0.2 h1.2 h1.1 zero_le_one
      have m2 := mul_le_mul m1 (hdc (p.1 2)).1 (abs_nonneg _) (by norm_num)
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg h0.1 h1.1) (abs_nonneg _)) (by linarith only [m2]) 2
    have hsq_p11 : (pderiv 1 (pderiv 1 chiX) p.1) ^ 2 ≤ K_st2 ^ 2 := by
      rw [hp11_eq, ← sq_abs (cx0 (p.1 0) * deriv (deriv cxp) (p.1 1) * cxp (p.1 2)),
        abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_nonneg h2.1]
      have m1 := mul_le_mul h0.2 (hdc (p.1 1)).2 (abs_nonneg _) zero_le_one
      have m2 := mul_le_mul m1 h2.2 h2.1 (by linarith only [hK2])
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg h0.1 (abs_nonneg _)) h2.1) (by linarith only [m2]) 2
    have hsq_p22 : (pderiv 2 (pderiv 2 chiX) p.1) ^ 2 ≤ K_st2 ^ 2 := by
      rw [hp22_eq, ← sq_abs (cx0 (p.1 0) * cxp (p.1 1) * deriv (deriv cxp) (p.1 2)),
        abs_mul, abs_mul, abs_of_nonneg h0.1, abs_of_nonneg h1.1]
      have m1 := mul_le_mul h0.2 h1.2 h1.1 zero_le_one
      have m2 := mul_le_mul m1 (hdc (p.1 2)).2 (abs_nonneg _) (by norm_num)
      exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg h0.1 h1.1) (abs_nonneg _)) (by linarith only [m2]) 2
    have hexp_tr : Real.exp (2 * phi2 T1 alpha p) ≤ Real.exp (4 * alpha * T1 ^ 4 * R0 - B * Rp ^ 2) := by
      refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
      have hB_mul := mul_le_mul_of_nonneg_left hsq_rp hB_pos.le
      change 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) ≤ _
      linarith only [hA_le_4R0, hB_mul]
    have hcomb : ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * uSq u p +
        16 * (3 * (pderiv 1 (pderiv 1 chiX) p.1) ^ 2 + 3 * (pderiv 2 (pderiv 2 chiX) p.1) ^ 2) * uSq u p +
        64 * ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * gradUSq u p ≤ K_trans := by
      have t1 := mul_le_mul (show (pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2 ≤ 2 * K_st1 ^ 2 by
        linarith only [hsq_p1, hsq_p2]) (show uSq u p ≤ 10 * C ^ 2 by linarith only [huSq_le, sq_nonneg C])
        huSq_nn (by positivity)
      have t2 := mul_le_mul (show 3 * (pderiv 1 (pderiv 1 chiX) p.1) ^ 2 + 3 * (pderiv 2 (pderiv 2 chiX) p.1) ^ 2 ≤
        6 * K_st2 ^ 2 by linarith only [hsq_p11, hsq_p22])
        (show uSq u p ≤ 10 * C ^ 2 by linarith only [huSq_le, sq_nonneg C]) huSq_nn (by positivity)
      have t3 := mul_le_mul (show (pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2 ≤ 2 * K_st1 ^ 2 by
        linarith only [hsq_p1, hsq_p2]) (show gradUSq u p ≤ 10 * C ^ 2 by linarith only [hgSq_le, sq_nonneg C])
        hgSq_nn (by positivity)
      have heq : 2 * K_st1 ^ 2 * (10 * C ^ 2) + 16 * (6 * K_st2 ^ 2 * (10 * C ^ 2)) +
          64 * (2 * K_st1 ^ 2 * (10 * C ^ 2)) = K_trans := by dsimp only [K_trans]; ring
      linarith only [t1, t2, t3, heq]
    have hmul := mul_le_mul hexp_tr hcomb (by positivity) (by positivity)
    have hl : Real.exp (2 * phi2 T1 alpha p) * (((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * uSq u p +
        16 * (3 * (pderiv 1 (pderiv 1 chiX) p.1) ^ 2 + 3 * (pderiv 2 (pderiv 2 chiX) p.1) ^ 2) * uSq u p +
        64 * ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * gradUSq u p) =
        Real.exp (2 * phi2 T1 alpha p) * ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * uSq u p +
        16 * Real.exp (2 * phi2 T1 alpha p) *
          (3 * (pderiv 1 (pderiv 1 chiX) p.1) ^ 2 + 3 * (pderiv 2 (pderiv 2 chiX) p.1) ^ 2) * uSq u p +
        64 * Real.exp (2 * phi2 T1 alpha p) * ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) * gradUSq u p := by
      ring
    linarith only [hmul, hl]
  · push Not at htr
    have hd10 := deriv_cut1_eq_zero_of_not_trans (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) htr.1
    have hd20 := deriv_cut1_eq_zero_of_not_trans (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) htr.2
    have hd110 := deriv2_cut1_eq_zero_of_not_trans (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) htr.1
    have hd220 := deriv2_cut1_eq_zero_of_not_trans (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos]) htr.2
    rw [hp1_eq, hp2_eq, hp11_eq, hp22_eq, hd10, hd20, hd110, hd220]
    simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    positivity

lemma step2_rhs_pt_t {u : E3 → ℝ → E3} {L C eps_x R0 Rp eps0 T1 : ℝ} {m : ℕ} {p : E3 × ℝ}
    (hu : HalfSpaceParabolic u L C)
    (hT1_pos : 0 < T1) (hT1_le_L : T1 ≤ L) (hm_pos : 0 < (m : ℝ))
    (heps_x : 0 < eps_x) (heps0 : 0 < eps0) (h2eps0_lt : 2 * eps0 < T1 - 2 * (1 / (m : ℝ)))
    (hp_box : p.1 ∈ box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp))
    (hp_t : p.2 ∈ Ioo 0 T1)
    (hexp_le : Real.exp (2 * phi2 T1 ((m : ℝ) ^ 4) p) ≤
      Real.exp (2 * (m : ℝ) ^ 4 * (T1 - p.2) ^ 4 * p.1 0 - (1 / (8 * T1)) * ((p.1 1) ^ 2 + (p.1 2) ^ 2))) :
    let alpha : ℝ := (m : ℝ) ^ 4
    let eta : ℝ := 1 / (m : ℝ)
    let B : ℝ := 1 / (8 * T1)
    let chi := step2Chi eps_x R0 Rp eps0 T1 eta
    let S_tlow := box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo eps0 (2 * eps0)
    let S_thi_lo := box3 0 64 (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let S_thi_hi := box3 64 (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let K_tlow : ℝ := 48 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2
    4 * Real.exp (2 * phi2 T1 alpha p) * (dt chi p) ^ 2 * uSq u p ≤
    S_tlow.indicator (fun _ => K_tlow * Real.exp (4 * alpha * T1 ^ 4 * R0)) p +
    S_thi_lo.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048 *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p +
    S_thi_hi.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
      Real.exp (32 * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p := by
  intro alpha eta B chi S_tlow S_thi_lo S_thi_hi K_tlow
  have hK1 := K_st1_pos; have hC := hu.hC
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hD1 : 0 < p.1 0 := by linarith only [hp_box.1.1, heps_x]
  have hD : p.1 0 > 0 ∧ p.2 ∈ Ioo 0 L := ⟨hD1, hp_t.1, hp_t.2.trans_le hT1_le_L⟩
  have huSq_le := hu.uSq_le hD.1 hD.2
  have huSq_nn := uSq_nonneg u p
  have hgSq_nn := gradUSq_nonneg u p
  let cx0 : ℝ → ℝ := cut1 (eps_x / 4) (eps_x / 2) R0 (2 * R0)
  let cxp : ℝ → ℝ := cut1 (-2 * Rp) (-Rp) Rp (2 * Rp)
  let chiX : E3 → ℝ := prod3Fun cx0 cxp cxp
  let ct : ℝ → ℝ := cut1 eps0 (2 * eps0) (T1 - 2 * eta) (T1 - eta)
  have hct_cd : ContDiff ℝ ∞ ct := contDiff_cut1 _ _ _ _
  have hdt_chi : dt chi p = chiX p.1 * deriv ct p.2 := dt_prod4Cut hct_cd p
  have hchiX_bd : 0 ≤ chiX p.1 ∧ chiX p.1 ≤ 1 :=
    prod3Fun_cut1_bounds cx0 cxp cxp (fun s => ⟨cut1_nonneg _ _ _ _ s, cut1_le_one _ _ _ _ s⟩)
      (fun s => ⟨cut1_nonneg _ _ _ _ s, cut1_le_one _ _ _ _ s⟩)
      (fun s => ⟨cut1_nonneg _ _ _ _ s, cut1_le_one _ _ _ _ s⟩) p.1
  have hcX2 : (chiX p.1) ^ 2 ≤ 1 := by nlinarith only [hchiX_bd.1, hchiX_bd.2]
  have hKtl_nn : 0 ≤ K_tlow := by dsimp only [K_tlow]; positivity
  have hnn4 : 0 ≤ S_tlow.indicator (fun _ => K_tlow * Real.exp (4 * alpha * T1 ^ 4 * R0)) p :=
    indicator_nonneg (fun _ _ => by positivity) p
  have hnn5 : 0 ≤ S_thi_lo.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048 *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p :=
    indicator_nonneg (fun _ _ => by positivity) p
  have hnn6 : 0 ≤ S_thi_hi.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
      Real.exp (32 * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p :=
    indicator_nonneg (fun q _ => mul_nonneg (by positivity) (add_nonneg (uSq_nonneg u q) (gradUSq_nonneg u q))) p
  by_cases htr : p.2 ∈ Ioo eps0 (2 * eps0) ∪ Ioo (T1 - 2 * eta) (T1 - eta)
  · rcases htr with hlo | hhi
    · have hp_tlow : p ∈ S_tlow := ⟨hp_box, hlo⟩
      rw [indicator_of_mem hp_tlow]
      have hdct : |deriv ct p.2| ≤ K_st1 / eps0 := by
        have h := abs_deriv_cut1_le_left (a := eps0) (b := 2 * eps0) (c := T1 - 2 * eta) (d := T1 - eta) (t := p.2)
          (by linarith only [heps0]) (by linarith only [heta_pos]) (hlo.2.trans h2eps0_lt)
        rw [show 2 * eps0 - eps0 = eps0 by ring] at h
        exact h
      have hdt_sq : (dt chi p) ^ 2 ≤ (K_st1 / eps0) ^ 2 := by
        rw [hdt_chi, mul_pow]
        have hd2 : (deriv ct p.2) ^ 2 ≤ (K_st1 / eps0) ^ 2 := by
          rw [← sq_abs (deriv ct p.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hdct 2
        nlinarith only [hcX2, hd2, sq_nonneg (deriv ct p.2)]
      have hu_t : uSq u p ≤ 12 * (C * C + 4 * C + 1) ^ 2 * eps0 ^ 2 := by
        have h1 := hu.uSq_le_mul_t_sq hD.1 ⟨hD.2.1.le, hD.2.2.le⟩
        have hp2 : p.2 ^ 2 ≤ (2 * eps0) ^ 2 := by nlinarith only [hlo.1, hlo.2, heps0]
        have hM2 : 0 ≤ 3 * (C * C + 4 * C + 1) ^ 2 := by positivity
        nlinarith only [h1, hp2, hM2]
      have hprod : 4 * ((dt chi p) ^ 2 * uSq u p) ≤ K_tlow := by
        have h1 := mul_le_mul hdt_sq hu_t huSq_nn (by positivity)
        have heq : 4 * ((K_st1 / eps0) ^ 2 * (12 * (C * C + 4 * C + 1) ^ 2 * eps0 ^ 2)) = K_tlow := by
          dsimp only [K_tlow]; field_simp [heps0.ne']; ring
        linarith only [h1, heq]
      have hpow4_le : (T1 - p.2) ^ 4 ≤ T1 ^ 4 :=
        pow_le_pow_left₀ (by linarith only [hp_t.2]) (by linarith only [hp_t.1]) 4
      have hA_le_4R0 : 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 ≤ 4 * alpha * T1 ^ 4 * R0 := by
        have hm1 := mul_le_mul_of_nonneg_left hpow4_le (by positivity : 0 ≤ 2 * alpha)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hD1.le
        have hm3 := mul_le_mul_of_nonneg_left hp_box.1.2 (by positivity : 0 ≤ 2 * alpha * T1 ^ 4)
        have heq : 2 * alpha * T1 ^ 4 * (2 * R0) = 4 * alpha * T1 ^ 4 * R0 := by ring
        linarith only [hm2, hm3, heq]
      have hexp_lo : Real.exp (2 * phi2 T1 alpha p) ≤ Real.exp (4 * alpha * T1 ^ 4 * R0) := by
        refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
        have hnnB : 0 ≤ B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) :=
          mul_nonneg hB_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
        change 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) ≤ _
        linarith only [hA_le_4R0, hnnB]
      have hmul := mul_le_mul hexp_lo hprod (by positivity) (by positivity)
      have hl : Real.exp (2 * phi2 T1 alpha p) * (4 * ((dt chi p) ^ 2 * uSq u p)) =
          4 * Real.exp (2 * phi2 T1 alpha p) * (dt chi p) ^ 2 * uSq u p := by ring
      linarith only [hmul, hl, hnn5, hnn6]
    · have hdct : |deriv ct p.2| ≤ (m : ℝ) * K_st1 := by
        have h1 := abs_deriv_cut1_le_right (a := eps0) (b := 2 * eps0) (c := T1 - 2 * eta) (d := T1 - eta) (t := p.2)
          (by linarith only [heps0]) (by linarith only [heta_pos]) (h2eps0_lt.trans hhi.1)
        have heq : K_st1 / (T1 - eta - (T1 - 2 * eta)) = (m : ℝ) * K_st1 := by
          rw [show T1 - eta - (T1 - 2 * eta) = 1 / (m : ℝ) by dsimp only [eta]; ring]
          field_simp [hm_pos.ne']
        exact h1.trans_eq heq
      have hdt_sq : (dt chi p) ^ 2 ≤ K_st1 ^ 2 * (m : ℝ) ^ 2 := by
        rw [hdt_chi, mul_pow]
        have hd2 : (deriv ct p.2) ^ 2 ≤ K_st1 ^ 2 * (m : ℝ) ^ 2 := by
          rw [← sq_abs (deriv ct p.2)]
          have h := pow_le_pow_left₀ (abs_nonneg _) hdct 2
          have heq : ((m : ℝ) * K_st1) ^ 2 = K_st1 ^ 2 * (m : ℝ) ^ 2 := by ring
          linarith only [h, heq]
        nlinarith only [hcX2, hd2, sq_nonneg (deriv ct p.2)]
      have h32 : 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 ≤ 32 * p.1 0 := by
        have hdiff_le : T1 - p.2 ≤ 2 * eta := by linarith only [hhi.1]
        have hp4 : (T1 - p.2) ^ 4 ≤ (2 * eta) ^ 4 :=
          pow_le_pow_left₀ (by linarith only [hp_t.2]) hdiff_le 4
        have hm1 := mul_le_mul_of_nonneg_left hp4 (by positivity : 0 ≤ 2 * alpha)
        have heq : 2 * alpha * (2 * eta) ^ 4 = 32 := by
          dsimp only [alpha, eta]; field_simp [hm_pos.ne']; ring
        have hm2 := mul_le_mul_of_nonneg_right (show 2 * alpha * (T1 - p.2) ^ 4 ≤ 32 by linarith only [hm1, heq]) hD1.le
        linarith only [hm2]
      by_cases hx64 : p.1 0 ≤ 64
      · have hp_lo : p ∈ S_thi_lo := ⟨⟨⟨hD1.le, hx64⟩, hp_box.2.1, hp_box.2.2⟩, hp_t⟩
        rw [indicator_of_mem hp_lo]
        have hexp_lo : Real.exp (2 * phi2 T1 alpha p) ≤
            Real.exp 2048 * Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) := by
          rw [← Real.exp_add]
          refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
          have hB_eq : -(B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) = -B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) := by ring
          change 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) ≤ _
          linarith only [h32, hx64, hB_eq]
        have hprod := mul_le_mul hdt_sq huSq_le huSq_nn (by positivity)
        have hmul := mul_le_mul (show 4 * Real.exp (2 * phi2 T1 alpha p) ≤
          4 * (Real.exp 2048 * Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2))) by linarith only [hexp_lo])
          hprod (mul_nonneg (sq_nonneg _) huSq_nn) (by positivity)
        have hr : 4 * (Real.exp 2048 * Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2))) *
            (K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2) =
            4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048 *
            Real.exp (-B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) := by ring
        linarith only [hmul, hr, hnn4, hnn6]
      · have hx64' : 64 ≤ p.1 0 := le_of_not_ge hx64
        have hp_hi : p ∈ S_thi_hi := ⟨⟨⟨hx64', hp_box.1.2⟩, hp_box.2.1, hp_box.2.2⟩, hp_t⟩
        rw [indicator_of_mem hp_hi]
        have hexp_hi : Real.exp (2 * phi2 T1 alpha p) ≤
            Real.exp (32 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) :=
          hexp_le.trans (Real.exp_le_exp.mpr (by
            change 2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2) ≤ _
            linarith only [h32]))
        have hprod := mul_le_mul hdt_sq (show uSq u p ≤ uSq u p + gradUSq u p by linarith only [hgSq_nn])
          huSq_nn (by positivity)
        have hmul := mul_le_mul (show 4 * Real.exp (2 * phi2 T1 alpha p) ≤
          4 * Real.exp (32 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) by linarith only [hexp_hi])
          hprod (mul_nonneg (sq_nonneg _) huSq_nn) (by positivity)
        have hr : 4 * Real.exp (32 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) *
            (K_st1 ^ 2 * (m : ℝ) ^ 2 * (uSq u p + gradUSq u p)) =
            4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
            Real.exp (32 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p) := by ring
        linarith only [hmul, hr, hnn4, hnn5]
  · have hdct0 := deriv_cut1_eq_zero_of_not_trans (by linarith only [heps0])
      h2eps0_lt (by linarith only [heta_pos]) htr
    rw [hdt_chi, hdct0, mul_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
    linarith only [hnn4, hnn5, hnn6]

lemma step2_rhs_pt_bound {u : E3 → ℝ → E3} {L C eps_x R0 Rp eps0 : ℝ} {m : ℕ}
    (hu : HalfSpaceParabolic u L C)
    (heps_x : 0 < eps_x) (hR0_ge : max (eps_x / 2 + 1) 64 ≤ R0) (hRp_ge : 1 ≤ Rp)
    (hm_ge : max (16 / (min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)) (C ^ 2 + 1) ≤ (m : ℝ))
    (heps0 : 0 < eps0)
    (h2eps0_lt : 2 * eps0 < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8 - 2 * (1 / (m : ℝ)))
    (p : E3 × ℝ) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    let alpha : ℝ := (m : ℝ) ^ 4
    let eta : ℝ := 1 / (m : ℝ)
    let B : ℝ := 1 / (8 * T1)
    let A_full : ℝ := 2 * alpha * T1 ^ 4
    let chi := step2Chi eps_x R0 Rp eps0 T1 eta
    let wG : E3 × ℝ → ℝ := fun q => (mu2 T1 q.2 / (q.2 + T1)) * Real.exp (2 * phi2 T1 alpha q)
    let wR : E3 × ℝ → ℝ := fun q => mu2 T1 q.2 * Real.exp (2 * phi2 T1 alpha q)
    let S_left := box3 (eps_x / 4) (eps_x / 2) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let S_right := box3 R0 (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let S_all := box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let S_tlow := box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo eps0 (2 * eps0)
    let S_thi_lo := box3 0 64 (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let S_thi_hi := box3 64 (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    let K_left : ℝ := (65 * (4 * K_st1 / eps_x) ^ 2 + 48 * (16 * K_st2 / eps_x ^ 2) ^ 2) * (10 * C ^ 2)
    let K_right : ℝ := 65 * K_st1 ^ 2 + 48 * K_st2 ^ 2
    let K_trans : ℝ := 2 * (65 * K_st1 ^ 2 + 48 * K_st2 ^ 2) * (10 * C ^ 2)
    let K_tlow : ℝ := 48 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2
    wG p * gradXSq chi p * uSq u p + 4 * wR p * (dt chi p) ^ 2 * uSq u p +
    16 * wR p * (lapX chi p) ^ 2 * uSq u p + 64 * wR p * gradXSq chi p * gradUSq u p ≤
    S_left.indicator (fun q => K_left * Real.exp (alpha * T1 ^ 4 * eps_x) *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p +
    S_right.indicator (fun q => K_right *
      Real.exp (A_full * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p +
    S_all.indicator (fun _ => K_trans * Real.exp (4 * alpha * T1 ^ 4 * R0 - B * Rp ^ 2)) p +
    S_tlow.indicator (fun _ => K_tlow * Real.exp (4 * alpha * T1 ^ 4 * R0)) p +
    S_thi_lo.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048 *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p +
    S_thi_hi.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
      Real.exp (32 * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p := by
  intro T0 T1 alpha eta B A_full chi wG wR S_left S_right S_all S_tlow S_thi_lo S_thi_hi
    K_left K_right K_trans K_tlow
  have hC := hu.hC; have hL := hu.hL; have hK1 := K_st1_pos; have hK2 := K_st2_pos
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT0_le_32 : T0 ≤ 1 / 32 :=
    (min_le_right _ _).trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [sq_nonneg C]))
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  have hT1_le_L : T1 ≤ L := by dsimp only [T1]; linarith only [hT0_le_L2, hT0_pos]
  have hm_ge_C : C ^ 2 + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
  have hm_pos : 0 < (m : ℝ) := by nlinarith only [hm_ge_C, sq_nonneg C]
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have halpha_nn : 0 ≤ alpha := by dsimp only [alpha]; positivity
  have hR0_ge_ex : eps_x / 2 + 1 ≤ R0 := (le_max_left _ _).trans hR0_ge
  have hR0_ge_64 : 64 ≤ R0 := (le_max_right _ _).trans hR0_ge
  have hR0_pos : 0 < R0 := by linarith only [hR0_ge_64]
  have hRp_pos : 0 < Rp := by linarith only [hRp_ge]
  let cx0 : ℝ → ℝ := cut1 (eps_x / 4) (eps_x / 2) R0 (2 * R0)
  let cxp : ℝ → ℝ := cut1 (-2 * Rp) (-Rp) Rp (2 * Rp)
  let chiX : E3 → ℝ := prod3Fun cx0 cxp cxp
  let ct : ℝ → ℝ := cut1 eps0 (2 * eps0) (T1 - 2 * eta) (T1 - eta)
  have hcx0_cd : ContDiff ℝ ∞ cx0 := contDiff_cut1 _ _ _ _
  have hcxp_cd : ContDiff ℝ ∞ cxp := contDiff_cut1 _ _ _ _
  have hct_bd : 0 ≤ ct p.2 ∧ ct p.2 ≤ 1 := ⟨cut1_nonneg _ _ _ _ _, cut1_le_one _ _ _ _ _⟩
  have hchi_supp_box : tsupport chi ⊆
      box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Icc eps0 (T1 - eta) :=
    tsupport_prod4Cut_cut1_subset (by linarith only [heps_x]) (by linarith only [hR0_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [heps0]) (by linarith only [heta_pos])
  have hgrad_chi : gradXSq chi p = gradSq chiX p.1 * (ct p.2) ^ 2 :=
    gradXSq_prod4Cut hcx0_cd hcxp_cd hcxp_cd p
  have hlap_chi : lapX chi p = lapScalar chiX p.1 * ct p.2 :=
    lapX_prod4Cut hcx0_cd hcxp_cd hcxp_cd p
  have hKl_nn : 0 ≤ K_left := by dsimp only [K_left]; positivity
  have hKr_nn : 0 ≤ K_right := by dsimp only [K_right]; positivity
  have hKt_nn : 0 ≤ K_trans := by dsimp only [K_trans]; positivity
  have hKtl_nn : 0 ≤ K_tlow := by dsimp only [K_tlow]; positivity
  have hnn1 : 0 ≤ S_left.indicator (fun q => K_left * Real.exp (alpha * T1 ^ 4 * eps_x) *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p := indicator_nonneg (fun _ _ => by positivity) p
  have hnn2 : 0 ≤ S_right.indicator (fun q => K_right *
      Real.exp (A_full * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p :=
    indicator_nonneg (fun q _ => mul_nonneg (by positivity) (add_nonneg (uSq_nonneg u q) (gradUSq_nonneg u q))) p
  have hnn3 : 0 ≤ S_all.indicator (fun _ => K_trans * Real.exp (4 * alpha * T1 ^ 4 * R0 - B * Rp ^ 2)) p :=
    indicator_nonneg (fun _ _ => by positivity) p
  have hnn4 : 0 ≤ S_tlow.indicator (fun _ => K_tlow * Real.exp (4 * alpha * T1 ^ 4 * R0)) p :=
    indicator_nonneg (fun _ _ => by positivity) p
  have hnn5 : 0 ≤ S_thi_lo.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048 *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2))) p := indicator_nonneg (fun _ _ => by positivity) p
  have hnn6 : 0 ≤ S_thi_hi.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
      Real.exp (32 * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) p :=
    indicator_nonneg (fun q _ => mul_nonneg (by positivity) (add_nonneg (uSq_nonneg u q) (gradUSq_nonneg u q))) p
  by_cases hp : p ∈ tsupport chi
  · have hb := hchi_supp_box hp
    have hp_t : p.2 ∈ Ioo 0 T1 := ⟨by linarith only [hb.2.1, heps0], by linarith only [hb.2.2, heta_pos]⟩
    have htau_pos : 0 < p.2 + T1 := by linarith only [hp_t.1, hT1_pos]
    have htau_le : p.2 + T1 ≤ 2 * T1 := by linarith only [hp_t.2]
    have htau_le1 : p.2 + T1 ≤ 1 := by dsimp only [T1] at htau_le ⊢; linarith only [htau_le, hT0_le_32]
    have hmu_le1 : mu2 T1 p.2 ≤ 1 := by
      dsimp only [mu2]; exact (pow_le_pow_left₀ htau_pos.le htau_le1 3).trans (by norm_num)
    have hmu_div_le1 : mu2 T1 p.2 / (p.2 + T1) ≤ 1 := by
      dsimp only [mu2]
      rw [show (p.2 + T1) ^ 3 / (p.2 + T1) = (p.2 + T1) ^ 2 by field_simp [htau_pos.ne']]
      nlinarith only [htau_pos, htau_le1]
    have hwR_le_exp : wR p ≤ Real.exp (2 * phi2 T1 alpha p) := by
      dsimp only [wR]; nlinarith only [hmu_le1, Real.exp_pos (2 * phi2 T1 alpha p)]
    have hwG_le_exp : wG p ≤ Real.exp (2 * phi2 T1 alpha p) := by
      dsimp only [wG]; nlinarith only [hmu_div_le1, Real.exp_pos (2 * phi2 T1 alpha p)]
    have hexp_le : Real.exp (2 * phi2 T1 alpha p) ≤
        Real.exp (2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - (1 / (8 * T1)) * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h2phi : 2 * phi2 T1 alpha p =
          2 * alpha * (T1 - p.2) ^ 4 * p.1 0 - ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (4 * (p.2 + T1)) := by
        dsimp only [phi2]; field_simp [htau_pos.ne']; ring
      have htr : (1 / (8 * T1)) * ((p.1 1) ^ 2 + (p.1 2) ^ 2) ≤
          ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (4 * (p.2 + T1)) := by
        rw [show (1 / (8 * T1)) * ((p.1 1) ^ 2 + (p.1 2) ^ 2) = ((p.1 1) ^ 2 + (p.1 2) ^ 2) / (8 * T1) by ring]
        exact div_le_div_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (by linarith only [htau_pos]) (by linarith only [htau_le])
      linarith only [h2phi, htr]
    have hct2_le : (ct p.2) ^ 2 ≤ 1 := by nlinarith only [hct_bd.1, hct_bd.2]
    have hgrad_split : gradXSq chi p ≤
        (pderiv 0 chiX p.1) ^ 2 + ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) := by
      rw [hgrad_chi]
      have hgn : 0 ≤ gradSq chiX p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : gradSq chiX p.1 * (ct p.2) ^ 2 ≤ gradSq chiX p.1 := by nlinarith only [hct2_le, hgn]
      have hsum : gradSq chiX p.1 = (pderiv 0 chiX p.1) ^ 2 + ((pderiv 1 chiX p.1) ^ 2 + (pderiv 2 chiX p.1) ^ 2) := by
        dsimp only [gradSq]; rw [Fin.sum_univ_three]; ring
      linarith only [h1, hsum]
    have hlap_split : (lapX chi p) ^ 2 ≤
        3 * (pderiv 0 (pderiv 0 chiX) p.1) ^ 2 +
        (3 * (pderiv 1 (pderiv 1 chiX) p.1) ^ 2 + 3 * (pderiv 2 (pderiv 2 chiX) p.1) ^ 2) := by
      rw [hlap_chi, mul_pow]
      have h1 : (lapScalar chiX p.1) ^ 2 * (ct p.2) ^ 2 ≤ (lapScalar chiX p.1) ^ 2 := by
        nlinarith only [hct2_le, sq_nonneg (lapScalar chiX p.1)]
      set d0 := pderiv 0 (pderiv 0 chiX) p.1
      set d1 := pderiv 1 (pderiv 1 chiX) p.1
      set d2 := pderiv 2 (pderiv 2 chiX) p.1
      have hsum : lapScalar chiX p.1 = d0 + d1 + d2 := by dsimp only [lapScalar, d0, d1, d2]; rw [Fin.sum_univ_three]
      have hcs : (d0 + d1 + d2) ^ 2 ≤ 3 * d0 ^ 2 + (3 * d1 ^ 2 + 3 * d2 ^ 2) := by
        nlinarith only [sq_nonneg (d0 - d1), sq_nonneg (d1 - d2), sq_nonneg (d2 - d0)]
      rw [hsum] at h1 ⊢; linarith only [h1, hcs]
    have hx0_part := step2_rhs_pt_x0 hu hT1_pos hT1_le_L halpha_nn heps_x hR0_ge_ex hR0_ge_64 hRp_pos hb.1 hp_t hexp_le
    have hx12_part := step2_rhs_pt_x12 hu hT1_pos hT1_le_L halpha_nn heps_x hRp_ge hb.1 hp_t hexp_le
    have ht_part := step2_rhs_pt_t hu hT1_pos hT1_le_L hm_pos heps_x heps0 h2eps0_lt hb.1 hp_t hexp_le
    have hgx_nn : 0 ≤ gradXSq chi p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have huSq_nn := uSq_nonneg u p; have hgSq_nn := gradUSq_nonneg u p
    have hs1 := mul_le_mul_of_nonneg_right
      (mul_le_mul hwG_le_exp hgrad_split hgx_nn (Real.exp_pos _).le) huSq_nn
    have hs2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hwR_le_exp (by norm_num : (0 : ℝ) ≤ 4))
      (mul_nonneg (sq_nonneg (dt chi p)) huSq_nn)
    have hs3 := mul_le_mul_of_nonneg_right
      (mul_le_mul (show 16 * wR p ≤ 16 * Real.exp (2 * phi2 T1 alpha p) by linarith only [hwR_le_exp])
        hlap_split (sq_nonneg _) (by positivity)) huSq_nn
    have hs4 := mul_le_mul_of_nonneg_right
      (mul_le_mul (show 64 * wR p ≤ 64 * Real.exp (2 * phi2 T1 alpha p) by linarith only [hwR_le_exp])
        hgrad_split hgx_nn (by positivity)) hgSq_nn
    linarith only [hs1, hs2, hs3, hs4, hx0_part, hx12_part, ht_part]
  · have hdx_out (i : Fin 3) : dx i chi p = 0 := by
      have hzx : (fun x => chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      simp [dx, pderiv, hzx.fderiv_eq]
    have hdt_out : dt chi p = 0 := by
      have hzt : (fun t => chi (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hp)
      simp [dt, hzt.deriv_eq]
    have hlap_out : lapX chi p = 0 := by
      dsimp only [lapX]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsub : tsupport (dx i chi) ⊆ tsupport chi :=
        closure_minimal (fun r hr => by
          by_contra hnr
          have hzx : (fun x => chi (x, r.2)) =ᶠ[𝓝 r.1] 0 :=
            (continuous_id.prodMk continuous_const).continuousAt.eventually
              (notMem_tsupport_iff_eventuallyEq.mp hnr)
          exact hr (by simp [dx, pderiv, hzx.fderiv_eq])) isClosed_closure
      have hzx : (fun x => dx i chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub h))
      change fderiv ℝ (fun x => dx i chi (x, p.2)) p.1 (e i) = 0
      rw [hzx.fderiv_eq]; simp
    have hgrad_out : gradXSq chi p = 0 := by dsimp only [gradXSq]; simp [hdx_out]
    rw [hgrad_out, hdt_out, hlap_out]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, add_zero]
    linarith only [hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]

lemma step2_rhs_upper {u : E3 → ℝ → E3} {L C eps_x R0 Rp eps0 M2 : ℝ} {m : ℕ}
    (hu : HalfSpaceParabolic u L C) (hM2_nn : 0 ≤ M2)
    (hM2 : ∀ (A B R_lo R_hi Rp' : ℝ), 0 ≤ A → 0 < B → 64 ≤ R_lo → R_lo ≤ R_hi → 0 ≤ Rp' →
      (∫ p in (box3 R_lo R_hi (-Rp') Rp' (-Rp') Rp' ×ˢ Ioo 0 (min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)),
        Real.exp (A * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p)) ≤
        M2 * (3 + 4 / B) ^ 2 * Real.exp (A + 200 * min (L / 2) (1 / (32 * C ^ 2 + 32)) * A ^ 2) ∧
      (1600 * min (L / 2) (1 / (32 * C ^ 2 + 32)) * A ≤ R_lo →
        (∫ p in (box3 R_lo R_hi (-Rp') Rp' (-Rp') Rp' ×ˢ Ioo 0 (min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)),
          Real.exp (A * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p)) ≤
          M2 * (3 + 4 / B) ^ 2 * Real.exp (A - R_lo ^ 2 / (1600 * min (L / 2) (1 / (32 * C ^ 2 + 32))))))
    (heps_x : 0 < eps_x)
    (hR0_ge : max (max (eps_x / 2 + 1) 64)
      (1600 * min (L / 2) (1 / (32 * C ^ 2 + 32)) * (2 * (m : ℝ) ^ 4 * (min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8) ^ 4)) ≤ R0)
    (hRp_ge : 1 ≤ Rp)
    (hm_ge : max (16 / (min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8)) (C ^ 2 + 1) ≤ (m : ℝ))
    (heps0 : 0 < eps0)
    (h2eps0_lt : 2 * eps0 < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 8 - 2 * (1 / (m : ℝ))) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    let alpha : ℝ := (m : ℝ) ^ 4
    let eta : ℝ := 1 / (m : ℝ)
    let B : ℝ := 1 / (8 * T1)
    let chi := step2Chi eps_x R0 Rp eps0 T1 eta
    let wG : E3 × ℝ → ℝ := fun q => (mu2 T1 q.2 / (q.2 + T1)) * Real.exp (2 * phi2 T1 alpha q)
    let wR : E3 × ℝ → ℝ := fun q => mu2 T1 q.2 * Real.exp (2 * phi2 T1 alpha q)
    let K_left : ℝ := (65 * (4 * K_st1 / eps_x) ^ 2 + 48 * (16 * K_st2 / eps_x ^ 2) ^ 2) * (10 * C ^ 2)
    let K_right : ℝ := 65 * K_st1 ^ 2 + 48 * K_st2 ^ 2
    let K_trans : ℝ := 2 * (65 * K_st1 ^ 2 + 48 * K_st2 ^ 2) * (10 * C ^ 2)
    let K_tlow : ℝ := 48 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2
    let C_left : ℝ := K_left * (eps_x / 4) * T1 * (3 + 4 / B) ^ 2
    let C_top : ℝ := 4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 *
      (C ^ 2 * Real.exp 2048 * 64 * T1 + M2 * Real.exp (32 + 200 * T0 * 32 ^ 2))
    let C_right : ℝ := K_right * M2 * (3 + 4 / B) ^ 2
    ∫ p : E3 × ℝ,
      (wG p * gradXSq chi p * uSq u p +
       4 * wR p * (dt chi p) ^ 2 * uSq u p +
       16 * wR p * (lapX chi p) ^ 2 * uSq u p +
       64 * wR p * gradXSq chi p * gradUSq u p) ≤
    C_left * Real.exp (alpha * T1 ^ 4 * eps_x) +
    C_top * (m : ℝ) ^ 2 +
    C_right * Real.exp (2 * alpha * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) +
    (K_trans * (32 * R0 * T1) * Real.exp (4 * alpha * T1 ^ 4 * R0) * (4 / B ^ 2)) * (1 / Rp ^ 2) +
    (K_tlow * (32 * R0 * Rp ^ 2) * Real.exp (4 * alpha * T1 ^ 4 * R0)) * eps0 := by
  intro T0 T1 alpha eta B chi wG wR K_left K_right K_trans K_tlow C_left C_top C_right
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  have hT1_le_L : T1 ≤ L := by dsimp only [T1]; linarith only [hT0_le_L2, hT0_pos]
  have hm_ge_C : C ^ 2 + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
  have hm_pos : 0 < (m : ℝ) := by nlinarith only [hm_ge_C, sq_nonneg C]
  have heta_pos : 0 < eta := by dsimp only [eta]; positivity
  have hR0_base : max (eps_x / 2 + 1) 64 ≤ R0 := (le_max_left _ _).trans hR0_ge
  have hR0_small : 1600 * T0 * (2 * alpha * T1 ^ 4) ≤ R0 := (le_max_right _ _).trans hR0_ge
  have hR0_ge_ex : eps_x / 2 + 1 ≤ R0 := (le_max_left _ _).trans hR0_base
  have hR0_ge_64 : 64 ≤ R0 := (le_max_right _ _).trans hR0_base
  have hR0_pos : 0 < R0 := by linarith only [hR0_ge_64]
  have hRp_pos : 0 < Rp := by linarith only [hRp_ge]
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set A_full : ℝ := 2 * alpha * T1 ^ 4
  let S_left := box3 (eps_x / 4) (eps_x / 2) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
  let S_right := box3 R0 (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
  let S_all := box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
  let S_tlow := box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo eps0 (2 * eps0)
  let S_thi_lo := box3 0 64 (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
  let S_thi_hi := box3 64 (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
  have hm_left : MeasurableSet S_left := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hm_right : MeasurableSet S_right := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hm_all : MeasurableSet S_all := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hm_tlow : MeasurableSet S_tlow := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hm_thilo : MeasurableSet S_thi_lo := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hm_thihi : MeasurableSet S_thi_hi := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
  have hchi_cd : ContDiff ℝ ∞ chi :=
    contDiff_prod4Cut (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _) (contDiff_cut1 _ _ _ _)
  have hchi_supp_box : tsupport chi ⊆
      box3 (eps_x / 4) (2 * R0) (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Icc eps0 (T1 - eta) :=
    tsupport_prod4Cut_cut1_subset (by linarith only [heps_x]) (by linarith only [hR0_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [heps0]) (by linarith only [heta_pos])
  have hchi_cs : HasCompactSupport chi :=
    hasCompactSupport_prod4Cut_cut1 (by linarith only [heps_x]) (by linarith only [hR0_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [hRp_pos]) (by linarith only [hRp_pos])
      (by linarith only [heps0]) (by linarith only [heta_pos])
  have hchi_sub_T1 : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 T1 := fun p hp => by
    have hb := hchi_supp_box hp
    exact ⟨show 0 < p.1 0 by linarith only [hb.1.1.1, heps_x],
      ⟨by linarith only [hb.2.1, heps0], by linarith only [hb.2.2, heta_pos]⟩⟩
  have hchi_sub : tsupport chi ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun p hp =>
    ⟨(hchi_sub_T1 hp).1, (hchi_sub_T1 hp).2.1, (hchi_sub_T1 hp).2.2.trans_le hT1_le_L⟩
  have htau_ne (p : E3 × ℝ) (hp : p ∈ tsupport chi) : p.2 + T1 ≠ 0 := by
    have := (hchi_sub_T1 hp).2.1; linarith only [this, hT1_pos]
  have hphi_cont : ContinuousOn (phi2 T1 alpha) (tsupport chi) := fun p hp => by
    have h1 : ContinuousAt (fun q : E3 × ℝ => q.2 + T1) p := continuousAt_snd.add continuousAt_const
    have h2 : ContinuousAt (fun q : E3 × ℝ => (q.1 1) ^ 2 + (q.1 2) ^ 2) p :=
      (((projE3 1).continuous.continuousAt.comp continuousAt_fst).pow 2).add
        (((projE3 2).continuous.continuousAt.comp continuousAt_fst).pow 2)
    exact (((continuousAt_const.mul ((continuousAt_const.sub continuousAt_snd).pow 4)).mul
      ((projE3 0).continuous.continuousAt.comp continuousAt_fst)).sub
      (h2.div (continuousAt_const.mul h1) (mul_ne_zero (by norm_num) (htau_ne p hp)))).continuousWithinAt
  have hexp_cont : ContinuousOn (fun p => Real.exp (2 * phi2 T1 alpha p)) (tsupport chi) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hphi_cont)
  have hmu_cont : ContinuousOn (fun p : E3 × ℝ => mu2 T1 p.2) (tsupport chi) :=
    ((continuous_snd.add continuous_const).pow 3).continuousOn
  have hwG_cont : ContinuousOn wG (tsupport chi) :=
    (hmu_cont.div (continuous_snd.add continuous_const).continuousOn htau_ne).mul hexp_cont
  have hwR_cont : ContinuousOn wR (tsupport chi) := hmu_cont.mul hexp_cont
  have hdx_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) (i : Fin 3) : dx i chi p = 0 := by
    have hzx : (fun x => chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dx, pderiv, hzx.fderiv_eq]
  have hdt_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) : dt chi p = 0 := by
    have hzt : (fun t => chi (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)
    simp [dt, hzt.deriv_eq]
  have hlap_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) : lapX chi p = 0 := by
    dsimp only [lapX]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsub : tsupport (dx i chi) ⊆ tsupport chi :=
      closure_minimal (fun r hr => by by_contra hnr; exact hr (hdx_out hnr i)) isClosed_closure
    have hzx : (fun x => dx i chi (x, p.2)) =ᶠ[𝓝 p.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hp (hsub h))
    change fderiv ℝ (fun x => dx i chi (x, p.2)) p.1 (e i) = 0
    rw [hzx.fderiv_eq]; simp
  have hgrad_out {p : E3 × ℝ} (hp : p ∉ tsupport chi) : gradXSq chi p = 0 := by
    dsimp only [gradXSq]; simp [hdx_out hp]
  have hint_R : Integrable (fun p : E3 × ℝ =>
      wG p * gradXSq chi p * uSq u p + 4 * wR p * (dt chi p) ^ 2 * uSq u p +
      16 * wR p * (lapX chi p) ^ 2 * uSq u p + 64 * wR p * gradXSq chi p * gradUSq u p) := by
    have hK := hchi_cs.isCompact; have hKm := hK.measurableSet
    have hgradchi_c : Continuous (gradXSq chi) :=
      continuous_finsetSum _ fun i _ => ((contDiff_dx_infty hchi_cd i).continuous).pow 2
    have hlapchi_c : Continuous (lapX chi) :=
      continuous_finsetSum _ fun i _ => (contDiff_dx_infty (contDiff_dx_infty hchi_cd i) i).continuous
    have hdtchi_c : Continuous (dt chi) := (contDiff_dt_infty hchi_cd).continuous
    have huSq_m := hu.aestronglyMeasurable_uSq_on hKm hchi_sub
    have hgSq_m := hu.aestronglyMeasurable_gradUSq_on hKm hchi_sub
    have huSq_bd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ tsupport chi, |uSq u p| ≤ MG :=
      ⟨C ^ 2, sq_nonneg C, fun p hp => by
        rw [abs_of_nonneg (uSq_nonneg u p)]; exact hu.uSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
    have hgSq_bd : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ tsupport chi, |gradUSq u p| ≤ MG :=
      ⟨9 * C ^ 2, by positivity, fun p hp => by
        rw [abs_of_nonneg (gradUSq_nonneg u p)]; exact hu.gradUSq_le (hchi_sub hp).1 (hchi_sub hp).2⟩
    exact (((integrable_prod_on_compact hK (hwG_cont.mul hgradchi_c.continuousOn) huSq_m huSq_bd
        fun p hp => by simp [hgrad_out hp]).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul (hdtchi_c.pow 2).continuousOn)
        huSq_m huSq_bd fun p hp => by simp [hdt_out hp])).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul (hlapchi_c.pow 2).continuousOn)
        huSq_m huSq_bd fun p hp => by simp [hlap_out hp])).add
      (integrable_prod_on_compact hK ((continuousOn_const.mul hwR_cont).mul hgradchi_c.continuousOn)
        hgSq_m hgSq_bd fun p hp => by simp [hgrad_out hp])
  -- Integrability and bounds of the 6 dominating terms
  have hint_exp_box (a0 b0 : ℝ) :
      IntegrableOn (fun q : E3 × ℝ => Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)))
        (box3 a0 b0 (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1) volume := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne))
      (Continuous.aestronglyMeasurable (by fun_prop)).restrict ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [hB_pos, sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hint_w_box (A' a0 b0 : ℝ) (hA' : 0 ≤ A') (ha0_pos : 0 < a0) :
      IntegrableOn (fun q : E3 × ℝ =>
        Real.exp (A' * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q))
        (box3 a0 b0 (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1) volume := by
    let S' := box3 a0 b0 (-2 * Rp) (2 * Rp) (-2 * Rp) (2 * Rp) ×ˢ Ioo 0 T1
    have hm' : MeasurableSet S' := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
    have hsub' : S' ⊆ {x : E3 | 0 < x 0} ×ˢ Ioo 0 L := fun q hq =>
      ⟨show 0 < q.1 0 by linarith only [hq.1.1.1, ha0_pos], hq.2.1, hq.2.2.trans_le hT1_le_L⟩
    have hu_int := hu.integrableOn_uSq_add_gradUSq hm' (volume_box4_lt_top _ _ _ _ _ _ _ _) hsub'
    refine Integrable.mono' (hu_int.const_mul (Real.exp (A' * b0)))
      ((Continuous.aestronglyMeasurable (by fun_prop)).restrict.mul hu_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hm'] with q hq
    have hnn : 0 ≤ uSq u q + gradUSq u q := add_nonneg (uSq_nonneg u q) (gradUSq_nonneg u q)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hnn
    have h1 := mul_le_mul_of_nonneg_left hq.1.1.2 hA'
    have h2 : 0 ≤ B * ((q.1 1) ^ 2 + (q.1 2) ^ 2) := mul_nonneg hB_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith only [h1, h2]
  have hK1 := K_st1_pos; have hK2 := K_st2_pos
  have hKl_nn : 0 ≤ K_left := by dsimp only [K_left]; positivity
  have hKr_nn : 0 ≤ K_right := by dsimp only [K_right]; positivity
  have hKt_nn : 0 ≤ K_trans := by dsimp only [K_trans]; positivity
  have hKtl_nn : 0 ≤ K_tlow := by dsimp only [K_tlow]; positivity
  let g1 : E3 × ℝ → ℝ := S_left.indicator (fun q => K_left * Real.exp (alpha * T1 ^ 4 * eps_x) *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)))
  let g2 : E3 × ℝ → ℝ := S_right.indicator (fun q => K_right *
      Real.exp (A_full * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q))
  let g3 : E3 × ℝ → ℝ := S_all.indicator (fun _ => K_trans * Real.exp (4 * alpha * T1 ^ 4 * R0 - B * Rp ^ 2))
  let g4 : E3 × ℝ → ℝ := S_tlow.indicator (fun _ => K_tlow * Real.exp (4 * alpha * T1 ^ 4 * R0))
  let g5 : E3 × ℝ → ℝ := S_thi_lo.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048 *
      Real.exp (-B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)))
  let g6 : E3 × ℝ → ℝ := S_thi_hi.indicator (fun q => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
      Real.exp (32 * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q))
  have hi1 : Integrable g1 :=
    (integrable_indicator_iff hm_left).mpr ((hint_exp_box (eps_x / 4) (eps_x / 2)).const_mul _)
  have hi2 : Integrable g2 := by
    rw [integrable_indicator_iff hm_right]
    have heq : (fun q : E3 × ℝ => K_right * Real.exp (A_full * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) *
        (uSq u q + gradUSq u q)) =
        fun q => K_right * (Real.exp (A_full * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) := by
      ext q; ring
    rw [heq]
    exact (hint_w_box A_full R0 (2 * R0) (by dsimp only [A_full, alpha]; positivity) hR0_pos).const_mul _
  have hi3 : Integrable g3 :=
    (integrable_indicator_iff hm_all).mpr (integrableOn_const (C := _) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne))
  have hi4 : Integrable g4 :=
    (integrable_indicator_iff hm_tlow).mpr (integrableOn_const (C := _) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne))
  have hi5 : Integrable g5 :=
    (integrable_indicator_iff hm_thilo).mpr ((hint_exp_box 0 64).const_mul _)
  have hi6 : Integrable g6 := by
    rw [integrable_indicator_iff hm_thihi]
    have heq : (fun q : E3 × ℝ => 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
        Real.exp (32 * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) =
        fun q => (4 * K_st1 ^ 2 * (m : ℝ) ^ 2) *
          (Real.exp (32 * q.1 0 - B * ((q.1 1) ^ 2 + (q.1 2) ^ 2)) * (uSq u q + gradUSq u q)) := by
      ext q; ring
    rw [heq]
    exact (hint_w_box 32 64 (2 * R0) (by norm_num) (by norm_num)).const_mul _
  have hmono : (∫ p : E3 × ℝ,
      (wG p * gradXSq chi p * uSq u p + 4 * wR p * (dt chi p) ^ 2 * uSq u p +
       16 * wR p * (lapX chi p) ^ 2 * uSq u p + 64 * wR p * gradXSq chi p * gradUSq u p)) ≤
      ∫ p : E3 × ℝ, (((((g1 p + g2 p) + g3 p) + g4 p) + g5 p) + g6 p) :=
    integral_mono hint_R (((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6)
      fun p => step2_rhs_pt_bound hu heps_x hR0_base hRp_ge hm_ge heps0 h2eps0_lt p
  have hsplit_int :
      (∫ p : E3 × ℝ, (((((g1 p + g2 p) + g3 p) + g4 p) + g5 p) + g6 p)) =
      (∫ p, g1 p) + (∫ p, g2 p) + (∫ p, g3 p) + (∫ p, g4 p) + (∫ p, g5 p) + (∫ p, g6 p) := by
    have ha5 : Integrable (fun p => ((((g1 p + g2 p) + g3 p) + g4 p) + g5 p)) :=
      (((hi1.add hi2).add hi3).add hi4).add hi5
    have ha4 : Integrable (fun p => (((g1 p + g2 p) + g3 p) + g4 p)) := ((hi1.add hi2).add hi3).add hi4
    have ha3 : Integrable (fun p => ((g1 p + g2 p) + g3 p)) := (hi1.add hi2).add hi3
    have ha2 : Integrable (fun p => (g1 p + g2 p)) := hi1.add hi2
    rw [integral_add ha5 hi6, integral_add ha4 hi5, integral_add ha3 hi4, integral_add ha2 hi3, integral_add hi1 hi2]
  have hneg2Rp : (-2 : ℝ) * Rp = -(2 * Rp) := by ring
  -- Bound each of the 6 integrals!
  have hb1 : (∫ p : E3 × ℝ, g1 p) ≤ C_left * Real.exp (alpha * T1 ^ 4 * eps_x) := by
    dsimp only [g1]; rw [integral_indicator hm_left, integral_const_mul]
    have hS : S_left = box3 (eps_x / 4) (eps_x / 2) (-(2 * Rp)) (2 * Rp) (-(2 * Rp)) (2 * Rp) ×ˢ Ioo 0 T1 := by
      dsimp only [S_left]; rw [hneg2Rp]
    rw [hS]
    have htr := integral_exp_neg_transverse_le (a0 := eps_x / 4) (b0 := eps_x / 2) (Rp := 2 * Rp)
      (t_lo := 0) (t_hi := T1) (B := B) (by linarith only [heps_x]) (by linarith only [hRp_pos]) hT1_pos.le hB_pos
    have hm := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ K_left * Real.exp (alpha * T1 ^ 4 * eps_x))
    have heq : K_left * Real.exp (alpha * T1 ^ 4 * eps_x) * ((eps_x / 2 - eps_x / 4) * (T1 - 0) * (3 + 4 / B) ^ 2) =
        C_left * Real.exp (alpha * T1 ^ 4 * eps_x) := by dsimp only [C_left]; ring
    linarith only [hm, heq]
  have hb2 : (∫ p : E3 × ℝ, g2 p) ≤ C_right * Real.exp (2 * alpha * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) := by
    dsimp only [g2]; rw [integral_indicator hm_right]
    have heq_f : (∫ p in S_right, K_right * Real.exp (A_full * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) *
        (uSq u p + gradUSq u p)) =
        K_right * ∫ p in S_right, Real.exp (A_full * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) *
          (uSq u p + gradUSq u p) := by
      rw [← integral_const_mul]; congr 1; ext p; ring
    rw [heq_f]
    have hS : S_right = box3 R0 (2 * R0) (-(2 * Rp)) (2 * Rp) (-(2 * Rp)) (2 * Rp) ×ˢ Ioo 0 T1 := by
      dsimp only [S_right]; rw [hneg2Rp]
    rw [hS]
    have hw := (hM2 A_full B R0 (2 * R0) (2 * Rp) (by dsimp only [A_full, alpha]; positivity) hB_pos hR0_ge_64
      (by linarith only [hR0_pos]) (by linarith only [hRp_pos])).2 hR0_small
    have hm := mul_le_mul_of_nonneg_left hw hKr_nn
    have heq : K_right * (M2 * (3 + 4 / B) ^ 2 * Real.exp (A_full - R0 ^ 2 / (1600 * T0))) =
        C_right * Real.exp (2 * alpha * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) := by dsimp only [C_right, A_full]; ring
    linarith only [hm, heq]
  have hb3 : (∫ p : E3 × ℝ, g3 p) ≤
      (K_trans * (32 * R0 * T1) * Real.exp (4 * alpha * T1 ^ 4 * R0) * (4 / B ^ 2)) * (1 / Rp ^ 2) := by
    dsimp only [g3]; rw [integral_indicator hm_all, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol : (volume S_all).toReal ≤ 32 * R0 * Rp ^ 2 * T1 := by
      dsimp only [S_all]
      rw [volume_box4_toReal (by linarith only [heps_x, hR0_ge_ex]) (by linarith only [hRp_pos])
        (by linarith only [hRp_pos]) hT1_pos.le]
      have h1 : 2 * R0 - eps_x / 4 ≤ 2 * R0 := by linarith only [heps_x]
      have h2 : (2 * R0 - eps_x / 4) * (2 * Rp - -2 * Rp) * (2 * Rp - -2 * Rp) * (T1 - 0) =
          (2 * R0 - eps_x / 4) * (16 * Rp ^ 2 * T1) := by ring
      have h3 : (2 * R0) * (16 * Rp ^ 2 * T1) = 32 * R0 * Rp ^ 2 * T1 := by ring
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 16 * Rp ^ 2 * T1)
      linarith only [hm, h2, h3]
    have hexp_dec : Rp ^ 2 * Real.exp (-B * Rp ^ 2) ≤ (4 / B ^ 2) * (1 / Rp ^ 2) := by
      have hlin := Real.add_one_le_exp ((B / 2) * Rp ^ 2)
      have hsq : ((B / 2) * Rp ^ 2) ^ 2 ≤ Real.exp (B * Rp ^ 2) := by
        have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (B / 2) * Rp ^ 2)
          (show (B / 2) * Rp ^ 2 ≤ Real.exp ((B / 2) * Rp ^ 2) by linarith only [hlin]) 2
        have h2 : (Real.exp ((B / 2) * Rp ^ 2)) ^ 2 = Real.exp (B * Rp ^ 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        linarith only [h1, h2]
      have hinv : Real.exp (-B * Rp ^ 2) ≤ 1 / ((B / 2) * Rp ^ 2) ^ 2 := by
        rw [show -B * Rp ^ 2 = -(B * Rp ^ 2) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by positivity) hsq
      have hm := mul_le_mul_of_nonneg_left hinv (sq_nonneg Rp)
      have heq : Rp ^ 2 * (1 / ((B / 2) * Rp ^ 2) ^ 2) = (4 / B ^ 2) * (1 / Rp ^ 2) := by
        field_simp [hB_pos.ne', hRp_pos.ne']; ring
      linarith only [hm, heq]
    have hsplit_e : Real.exp (4 * alpha * T1 ^ 4 * R0 - B * Rp ^ 2) =
        Real.exp (4 * alpha * T1 ^ 4 * R0) * Real.exp (-B * Rp ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm1 := mul_le_mul_of_nonneg_right hvol (by positivity : 0 ≤ K_trans * Real.exp (4 * alpha * T1 ^ 4 * R0 - B * Rp ^ 2))
    rw [hsplit_e] at hm1 ⊢
    have hm2 := mul_le_mul_of_nonneg_left hexp_dec
      (by positivity : 0 ≤ K_trans * (32 * R0 * T1) * Real.exp (4 * alpha * T1 ^ 4 * R0))
    have heq1 : 32 * R0 * Rp ^ 2 * T1 * (K_trans * (Real.exp (4 * alpha * T1 ^ 4 * R0) * Real.exp (-B * Rp ^ 2))) =
        K_trans * (32 * R0 * T1) * Real.exp (4 * alpha * T1 ^ 4 * R0) * (Rp ^ 2 * Real.exp (-B * Rp ^ 2)) := by ring
    have heq2 : K_trans * (32 * R0 * T1) * Real.exp (4 * alpha * T1 ^ 4 * R0) * (4 / B ^ 2 * (1 / Rp ^ 2)) =
        K_trans * (32 * R0 * T1) * Real.exp (4 * alpha * T1 ^ 4 * R0) * (4 / B ^ 2) * (1 / Rp ^ 2) := by ring
    linarith only [hm1, hm2, heq1, heq2]
  have hb4 : (∫ p : E3 × ℝ, g4 p) ≤
      (K_tlow * (32 * R0 * Rp ^ 2) * Real.exp (4 * alpha * T1 ^ 4 * R0)) * eps0 := by
    dsimp only [g4]; rw [integral_indicator hm_tlow, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hvol : (volume S_tlow).toReal ≤ 32 * R0 * Rp ^ 2 * eps0 := by
      dsimp only [S_tlow]
      rw [volume_box4_toReal (by linarith only [heps_x, hR0_ge_ex]) (by linarith only [hRp_pos])
        (by linarith only [hRp_pos]) (by linarith only [heps0])]
      have h1 : 2 * R0 - eps_x / 4 ≤ 2 * R0 := by linarith only [heps_x]
      have h2 : (2 * R0 - eps_x / 4) * (2 * Rp - -2 * Rp) * (2 * Rp - -2 * Rp) * (2 * eps0 - eps0) =
          (2 * R0 - eps_x / 4) * (16 * Rp ^ 2 * eps0) := by ring
      have h3 : (2 * R0) * (16 * Rp ^ 2 * eps0) = 32 * R0 * Rp ^ 2 * eps0 := by ring
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 16 * Rp ^ 2 * eps0)
      linarith only [hm, h2, h3]
    have hm := mul_le_mul_of_nonneg_right hvol (by positivity : 0 ≤ K_tlow * Real.exp (4 * alpha * T1 ^ 4 * R0))
    have heq : 32 * R0 * Rp ^ 2 * eps0 * (K_tlow * Real.exp (4 * alpha * T1 ^ 4 * R0)) =
        K_tlow * (32 * R0 * Rp ^ 2) * Real.exp (4 * alpha * T1 ^ 4 * R0) * eps0 := by ring
    linarith only [hm, heq]
  have hb5 : (∫ p : E3 × ℝ, g5 p) ≤
      4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 * (C ^ 2 * Real.exp 2048 * 64 * T1) * (m : ℝ) ^ 2 := by
    dsimp only [g5]; rw [integral_indicator hm_thilo, integral_const_mul]
    have hS : S_thi_lo = box3 0 64 (-(2 * Rp)) (2 * Rp) (-(2 * Rp)) (2 * Rp) ×ˢ Ioo 0 T1 := by
      dsimp only [S_thi_lo]; rw [hneg2Rp]
    rw [hS]
    have htr := integral_exp_neg_transverse_le (a0 := 0) (b0 := 64) (Rp := 2 * Rp) (t_lo := 0) (t_hi := T1) (B := B)
      (by norm_num) (by linarith only [hRp_pos]) hT1_pos.le hB_pos
    have hm := mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048)
    have heq : 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * C ^ 2 * Real.exp 2048 * ((64 - 0) * (T1 - 0) * (3 + 4 / B) ^ 2) =
        4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 * (C ^ 2 * Real.exp 2048 * 64 * T1) * (m : ℝ) ^ 2 := by ring
    linarith only [hm, heq]
  have hb6 : (∫ p : E3 × ℝ, g6 p) ≤
      4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 * (M2 * Real.exp (32 + 200 * T0 * 32 ^ 2)) * (m : ℝ) ^ 2 := by
    dsimp only [g6]; rw [integral_indicator hm_thihi]
    have heq_f : (∫ p in S_thi_hi, 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 *
        Real.exp (32 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p)) =
        (4 * K_st1 ^ 2 * (m : ℝ) ^ 2) * ∫ p in S_thi_hi,
          Real.exp (32 * p.1 0 - B * ((p.1 1) ^ 2 + (p.1 2) ^ 2)) * (uSq u p + gradUSq u p) := by
      rw [← integral_const_mul]; congr 1; ext p; ring
    rw [heq_f]
    have hS : S_thi_hi = box3 64 (2 * R0) (-(2 * Rp)) (2 * Rp) (-(2 * Rp)) (2 * Rp) ×ˢ Ioo 0 T1 := by
      dsimp only [S_thi_hi]; rw [hneg2Rp]
    rw [hS]
    have hw := (hM2 32 B 64 (2 * R0) (2 * Rp) (by norm_num) hB_pos le_rfl
      (by linarith only [hR0_ge_64]) (by linarith only [hRp_pos])).1
    have hm := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4 * K_st1 ^ 2 * (m : ℝ) ^ 2)
    have heq : 4 * K_st1 ^ 2 * (m : ℝ) ^ 2 * (M2 * (3 + 4 / B) ^ 2 * Real.exp (32 + 200 * T0 * 32 ^ 2)) =
        4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 * (M2 * Real.exp (32 + 200 * T0 * 32 ^ 2)) * (m : ℝ) ^ 2 := by ring
    linarith only [hm, heq]
  have htop_eq : 4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 * (C ^ 2 * Real.exp 2048 * 64 * T1) * (m : ℝ) ^ 2 +
      4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 * (M2 * Real.exp (32 + 200 * T0 * 32 ^ 2)) * (m : ℝ) ^ 2 =
      C_top * (m : ℝ) ^ 2 := by dsimp only [C_top]; ring
  have hcomb := hmono.trans_eq hsplit_int
  linarith only [hcomb, hb1, hb2, hb3, hb4, hb5, hb6, htop_eq]

lemma step2_zero_integral {u : E3 → ℝ → E3} {L C eps_x R_in a : ℝ}
    (hu : HalfSpaceParabolic u L C)
    (heps_x : 0 < eps_x) (hRin_gt : eps_x < R_in)
    (ha0 : 0 < a) (ha1 : a < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 64) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    ∫ p in (box3 eps_x R_in (-R_in) R_in (-R_in) R_in ×ˢ Ioo a (T1 / 8)), uSq u p = 0 := by
  intro T0 T1
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  set B : ℝ := 1 / (8 * T1)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  rcases step1_weighted_box_bound hu with ⟨M2, hM2_nn, hM2⟩
  let B_in : Set E3 := box3 eps_x R_in (-R_in) R_in (-R_in) R_in
  set Ival : ℝ := ∫ p in (B_in ×ˢ Ioo a (T1 / 8)), uSq u p
  set c_low : ℝ := (11 / 2) * (7 * T1 / 8) ^ 7 * T1 ^ 3 * Real.exp (-(R_in ^ 2) / (2 * T1))
  have hc_low_pos : 0 < c_low := by dsimp only [c_low]; positivity
  set K_left : ℝ := (65 * (4 * K_st1 / eps_x) ^ 2 + 48 * (16 * K_st2 / eps_x ^ 2) ^ 2) * (10 * C ^ 2)
  set K_right : ℝ := 65 * K_st1 ^ 2 + 48 * K_st2 ^ 2
  set K_trans : ℝ := 2 * (65 * K_st1 ^ 2 + 48 * K_st2 ^ 2) * (10 * C ^ 2)
  set K_tlow : ℝ := 48 * K_st1 ^ 2 * (C * C + 4 * C + 1) ^ 2
  set C_left : ℝ := K_left * (eps_x / 4) * T1 * (3 + 4 / B) ^ 2
  set C_top : ℝ := 4 * K_st1 ^ 2 * (3 + 4 / B) ^ 2 *
    (C ^ 2 * Real.exp 2048 * 64 * T1 + M2 * Real.exp (32 + 200 * T0 * 32 ^ 2))
  set C_right : ℝ := K_right * M2 * (3 + 4 / B) ^ 2
  -- For any large m, take limits eps0 → 0, Rp → ∞, R0 → ∞
  have hm_bound (m : ℕ) (hm_ge : max (16 / T1) (C ^ 2 + 1) ≤ (m : ℝ)) :
      c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) * Ival ≤
        C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 := by
    have hm_ge_T1 : 16 / T1 ≤ (m : ℝ) := (le_max_left _ _).trans hm_ge
    have hm_pos : 0 < (m : ℝ) := by nlinarith only [(le_max_right _ _).trans hm_ge, sq_nonneg C]
    have heta_le : 1 / (m : ℝ) ≤ T1 / 16 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 16)]
      have := (div_le_iff₀ hT1_pos).mp hm_ge_T1; linarith only [this]
    -- Step A: for fixed R0, Rp, send eps0 → 0
    have hR0_Rp (R0 Rp : ℝ)
        (hR0 : max (max (max R_in (eps_x / 2 + 1)) 64) (1600 * T0 * (2 * (m : ℝ) ^ 4 * T1 ^ 4)) ≤ R0)
        (hRp : max R_in 1 ≤ Rp) :
        c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) * Ival ≤
          C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 +
          C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) +
          (K_trans * (32 * R0 * T1) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0) * (4 / B ^ 2)) * (1 / Rp ^ 2) := by
      let epsSeq : ℕ → ℝ := fun n => a / (2 * ((n : ℝ) + 1))
      have hR0_lhs : max (max R_in (eps_x / 2 + 1)) 64 ≤ R0 := (le_max_left _ _).trans hR0
      have hR0_rhs : max (max (eps_x / 2 + 1) 64) (1600 * T0 * (2 * (m : ℝ) ^ 4 * T1 ^ 4)) ≤ R0 :=
        max_le (max_le (((le_max_right _ _).trans (le_max_left _ _)).trans hR0_lhs)
          ((le_max_right _ _).trans hR0_lhs)) ((le_max_right _ _).trans hR0)
      have hR0_abs : max (eps_x / 2 + 1) 64 ≤ R0 := (le_max_left _ _).trans hR0_rhs
      have hRp1 : 1 ≤ Rp := (le_max_right _ _).trans hRp
      have hstep (n : ℕ) :
          c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) * Ival ≤
          C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 +
          C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) +
          (K_trans * (32 * R0 * T1) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0) * (4 / B ^ 2)) * (1 / Rp ^ 2) +
          (K_tlow * (32 * R0 * Rp ^ 2) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0)) * epsSeq n := by
        have heps0 : 0 < epsSeq n := by dsimp only [epsSeq]; positivity
        have h2le : 2 * epsSeq n ≤ a := by
          dsimp only [epsSeq]
          have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hd := div_le_div_of_nonneg_left ha0.le (by norm_num : (0 : ℝ) < 2)
            (show (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) by linarith only [hnn])
          linarith only [hd]
        have h2lt : 2 * epsSeq n < T1 - 2 * (1 / (m : ℝ)) := by
          have : a < T1 / 8 := by dsimp only [T1]; linarith only [ha1]
          linarith only [h2le, this, heta_le, hT1_pos]
        have hL1 := step2_lhs_lower hu heps_x hRin_gt ha0 ha1 hR0_lhs hRp hm_ge heps0 h2le
        have hA1 := step2_weight2_absorbed hu heps_x hR0_abs hRp1 hm_ge heps0 h2lt
        have hR1 := step2_rhs_upper hu hM2_nn hM2 heps_x hR0_rhs hRp1 hm_ge heps0 h2lt
        exact hL1.trans (hA1.trans hR1)
      have ht0 : Tendsto epsSeq atTop (𝓝 (0 : ℝ)) := by
        dsimp only [epsSeq]
        have h1 : (fun n : ℕ => a / (2 * ((n : ℝ) + 1))) = fun n : ℕ => (a / 2) * (1 / ((n : ℝ) + 1)) := by
          ext n; rw [div_eq_mul_inv, mul_inv]; ring
        rw [h1]; simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a / 2)
      have ht_rhs := (tendsto_const_nhds (x :=
        C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 +
        C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) +
        (K_trans * (32 * R0 * T1) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0) * (4 / B ^ 2)) * (1 / Rp ^ 2))).add
        (ht0.const_mul (K_tlow * (32 * R0 * Rp ^ 2) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0)))
      simp only [mul_zero, add_zero] at ht_rhs
      exact ge_of_tendsto ht_rhs (Eventually.of_forall hstep)
    -- Step B: for fixed R0, send Rp → ∞
    have hR0_only (R0 : ℝ)
        (hR0 : max (max (max R_in (eps_x / 2 + 1)) 64) (1600 * T0 * (2 * (m : ℝ) ^ 4 * T1 ^ 4)) ≤ R0) :
        c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) * Ival ≤
          C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 +
          C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) := by
      let RpSeq : ℕ → ℝ := fun n => max R_in 1 + ((n : ℝ) + 1)
      have hstep (n : ℕ) :
          c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) * Ival ≤
          C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 +
          C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4 - R0 ^ 2 / (1600 * T0)) +
          (K_trans * (32 * R0 * T1) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0) * (4 / B ^ 2)) *
            (1 / ((n : ℝ) + 1)) := by
        have hRp_ge : max R_in 1 ≤ RpSeq n := by dsimp only [RpSeq]; linarith only [Nat.cast_nonneg (α := ℝ) n]
        have h1 := hR0_Rp R0 (RpSeq n) hR0 hRp_ge
        have hRp_sq : (n : ℝ) + 1 ≤ (RpSeq n) ^ 2 := by
          have hge1 : 1 ≤ RpSeq n := (le_max_right R_in 1).trans hRp_ge
          have hge_n : (n : ℝ) + 1 ≤ RpSeq n := by
            dsimp only [RpSeq]; linarith only [le_max_right R_in 1]
          nlinarith only [hge1, hge_n]
        have hinv : 1 / (RpSeq n) ^ 2 ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hRp_sq
        have hR0_pos : 0 < R0 := by
          have : 64 ≤ R0 := ((le_max_right _ _).trans (le_max_left _ _)).trans hR0
          linarith only [this]
        have hcoef_nn : 0 ≤ K_trans * (32 * R0 * T1) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0) * (4 / B ^ 2) := by
          dsimp only [K_trans]; positivity
        have hm := mul_le_mul_of_nonneg_left hinv hcoef_nn
        linarith only [h1, hm]
      have ht_rhs := (tendsto_const_nhds (x :=
        C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 +
        C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4 - R0 ^ 2 / (1600 * T0)))).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
          (K_trans * (32 * R0 * T1) * Real.exp (4 * (m : ℝ) ^ 4 * T1 ^ 4 * R0) * (4 / B ^ 2)))
      simp only [mul_zero, add_zero] at ht_rhs
      exact ge_of_tendsto ht_rhs (Eventually.of_forall hstep)
    -- Step C: send R0 → ∞
    set R0_base : ℝ := max (max (max R_in (eps_x / 2 + 1)) 64) (1600 * T0 * (2 * (m : ℝ) ^ 4 * T1 ^ 4))
    let R0Seq : ℕ → ℝ := fun n => R0_base + ((n : ℝ) + 1)
    have hstep (n : ℕ) :
        c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) * Ival ≤
        C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2 +
        (C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4) * (1600 * T0)) * (1 / ((n : ℝ) + 1)) := by
      have hR0_ge : R0_base ≤ R0Seq n := by dsimp only [R0Seq]; linarith only [Nat.cast_nonneg (α := ℝ) n]
      have h1 := hR0_only (R0Seq n) hR0_ge
      have hR0_sq : (n : ℝ) + 1 ≤ (R0Seq n) ^ 2 := by
        have hbase_nn : 0 ≤ R0_base := by
          dsimp only [R0_base]
          exact le_trans (by norm_num) ((le_max_right _ _).trans (le_max_left _ _))
        have hge64 : 64 ≤ R0Seq n := (((le_max_right _ _).trans (le_max_left _ _)).trans hR0_ge)
        have hge_n : (n : ℝ) + 1 ≤ R0Seq n := by dsimp only [R0Seq]; linarith only [hbase_nn]
        nlinarith only [hge64, hge_n]
      have hexp_inv : Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4 - (R0Seq n) ^ 2 / (1600 * T0)) ≤
          Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4) * (1600 * T0) * (1 / ((n : ℝ) + 1)) := by
        rw [Real.exp_sub, div_eq_mul_inv]
        have hlin := Real.add_one_le_exp ((R0Seq n) ^ 2 / (1600 * T0))
        have hpos : 0 < ((n : ℝ) + 1) / (1600 * T0) := by positivity
        have hle_exp : ((n : ℝ) + 1) / (1600 * T0) ≤ Real.exp ((R0Seq n) ^ 2 / (1600 * T0)) := by
          have hd := div_le_div_of_nonneg_right hR0_sq (by positivity : 0 ≤ 1600 * T0)
          linarith only [hd, hlin]
        have hinv := inv_anti₀ hpos hle_exp
        have hm := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (2 * (m : ℝ) ^ 4 * T1 ^ 4)).le
        have heq : Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4) * (((n : ℝ) + 1) / (1600 * T0))⁻¹ =
            Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4) * (1600 * T0) * (1 / ((n : ℝ) + 1)) := by
          field_simp [hT0_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]
        linarith only [hm, heq]
      have hCr_nn : 0 ≤ C_right := by dsimp only [C_right, K_right]; positivity
      have hm := mul_le_mul_of_nonneg_left hexp_inv hCr_nn
      linarith only [h1, hm]
    have ht_rhs := (tendsto_const_nhds (x :=
      C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (C_right * Real.exp (2 * (m : ℝ) ^ 4 * T1 ^ 4) * (1600 * T0)))
    simp only [mul_zero, add_zero] at ht_rhs
    exact ge_of_tendsto ht_rhs (Eventually.of_forall hstep)
  -- Step D: divide by c_low * exp((2401/2048) m^4 T1^4 eps_x) and send m → ∞!
  let M0 : ℕ := Nat.ceil (max (16 / T1) (C ^ 2 + 1)) + 1
  set c1 : ℝ := (353 / 2048) * T1 ^ 4 * eps_x
  set c2 : ℝ := (2401 / 2048) * T1 ^ 4 * eps_x
  have hc1_pos : 0 < c1 := by dsimp only [c1]; positivity
  have hc2_pos : 0 < c2 := by dsimp only [c2]; positivity
  have hI_le_seq (n : ℕ) :
      Ival ≤ ((C_left / c_low) / c1 + (C_top / c_low) / c2) * (1 / ((n : ℝ) + 1)) := by
    let m : ℕ := M0 + n
    have hm_ge : max (16 / T1) (C ^ 2 + 1) ≤ (m : ℝ) := by
      have h1 : max (16 / T1) (C ^ 2 + 1) ≤ (Nat.ceil (max (16 / T1) (C ^ 2 + 1)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (max (16 / T1) (C ^ 2 + 1)) : ℝ) ≤ (m : ℝ) := by
        dsimp only [m, M0]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]
      linarith only [h1, h2]
    have hm_ge_n1 : (n : ℝ) + 1 ≤ (m : ℝ) := by
      dsimp only [m, M0]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) (Nat.ceil (max (16 / T1) (C ^ 2 + 1)))]
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith only [hm_ge_n1, Nat.cast_nonneg (α := ℝ) n]
    have hm_pos : 0 < (m : ℝ) := by linarith only [hm_ge1]
    have hmb := hm_bound m hm_ge
    have hfac_pos : 0 < c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x) := by positivity
    have hdiv : Ival ≤
        (C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) + C_top * (m : ℝ) ^ 2) /
          (c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x)) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]; exact hmb
    rw [add_div] at hdiv
    have hpart1 : C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) /
        (c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x)) ≤
        ((C_left / c_low) / c1) * (1 / ((n : ℝ) + 1)) := by
      have hrew : C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) /
          (c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x)) =
          (C_left / c_low) * (Real.exp (c1 * (m : ℝ) ^ 4))⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg]
        have h1 : Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) *
            Real.exp (-((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x)) =
            (Real.exp (c1 * (m : ℝ) ^ 4))⁻¹ := by
          rw [← Real.exp_add, ← Real.exp_neg]; congr 1; dsimp only [c1]; ring
        calc C_left * Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) *
              (c_low⁻¹ * Real.exp (-((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x)))
            = (C_left * c_low⁻¹) * (Real.exp ((m : ℝ) ^ 4 * T1 ^ 4 * eps_x) *
                Real.exp (-((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x))) := by ring
          _ = (C_left / c_low) * (Real.exp (c1 * (m : ℝ) ^ 4))⁻¹ := by rw [← div_eq_mul_inv, h1]
      rw [hrew]
      have hlin := Real.add_one_le_exp (c1 * (m : ℝ) ^ 4)
      have hm4 : (n : ℝ) + 1 ≤ (m : ℝ) ^ 4 := by
        have h1 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
          have : (m : ℝ) ^ 2 ≥ 1 := by nlinarith only [hm_ge1]
          nlinarith only [hm_ge1, this]
        linarith only [hm_ge_n1, h1]
      have hinv : (Real.exp (c1 * (m : ℝ) ^ 4))⁻¹ ≤ (c1 * ((n : ℝ) + 1))⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith only [hlin, hm4, hc1_pos])
      have hCL_nn : 0 ≤ C_left / c_low := by dsimp only [C_left, K_left]; positivity
      have hm := mul_le_mul_of_nonneg_left hinv hCL_nn
      have heq : (C_left / c_low) * (c1 * ((n : ℝ) + 1))⁻¹ = ((C_left / c_low) / c1) * (1 / ((n : ℝ) + 1)) := by
        field_simp [hc1_pos.ne', (by positivity : ((n : ℝ) + 1) ≠ 0)]
      linarith only [hm, heq]
    have hpart2 : C_top * (m : ℝ) ^ 2 /
        (c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x)) ≤
        ((C_top / c_low) / c2) * (1 / ((n : ℝ) + 1)) := by
      have hrew : C_top * (m : ℝ) ^ 2 /
          (c_low * Real.exp ((2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x)) =
          (C_top / c_low) * ((m : ℝ) ^ 2 * (Real.exp (c2 * (m : ℝ) ^ 4))⁻¹) := by
        have h1 : (2401 / 2048) * (m : ℝ) ^ 4 * T1 ^ 4 * eps_x = c2 * (m : ℝ) ^ 4 := by dsimp only [c2]; ring
        rw [h1]; field_simp [hc_low_pos.ne', (Real.exp_pos _).ne']
      rw [hrew]
      have hlin := Real.add_one_le_exp (c2 * (m : ℝ) ^ 4)
      have hinv : (Real.exp (c2 * (m : ℝ) ^ 4))⁻¹ ≤ (c2 * (m : ℝ) ^ 4)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith only [hlin])
      have hm1 := mul_le_mul_of_nonneg_left hinv (sq_nonneg (m : ℝ))
      have heq1 : (m : ℝ) ^ 2 * (c2 * (m : ℝ) ^ 4)⁻¹ = (1 / c2) * (1 / (m : ℝ) ^ 2) := by
        field_simp [hc2_pos.ne', hm_pos.ne']
      have hm2 : (n : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge1, hm_ge_n1]
      have hinv2 : 1 / (m : ℝ) ^ 2 ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hm2
      have hprod : (m : ℝ) ^ 2 * (Real.exp (c2 * (m : ℝ) ^ 4))⁻¹ ≤ (1 / c2) * (1 / ((n : ℝ) + 1)) := by
        have := mul_le_mul_of_nonneg_left hinv2 (by positivity : 0 ≤ 1 / c2)
        linarith only [hm1, heq1, this]
      have hCT_nn : 0 ≤ C_top / c_low := by dsimp only [C_top]; positivity
      have hm3 := mul_le_mul_of_nonneg_left hprod hCT_nn
      have heq2 : (C_top / c_low) * ((1 / c2) * (1 / ((n : ℝ) + 1))) =
          ((C_top / c_low) / c2) * (1 / ((n : ℝ) + 1)) := by ring
      linarith only [hm3, heq2]
    linarith only [hdiv, hpart1, hpart2]
  have hI_le0 : Ival ≤ 0 := by
    have ht0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      ((C_left / c_low) / c1 + (C_top / c_low) / c2)
    simp only [mul_zero] at ht0
    exact ge_of_tendsto ht0 (Eventually.of_forall hI_le_seq)
  have hI_ge0 : 0 ≤ Ival := integral_nonneg fun p => uSq_nonneg u p
  exact le_antisymm hI_le0 hI_ge0

lemma step2_backward_uniqueness_short {u : E3 → ℝ → E3} {L C : ℝ}
    (hu : HalfSpaceParabolic u L C) :
    let T0 := min (L / 2) (1 / (32 * C ^ 2 + 32))
    let T1 := T0 / 8
    ∀ x : E3, 0 < x 0 → ∀ t ∈ Icc 0 (T1 / 8), u x t = 0 := by
  intro T0 T1
  have hC := hu.hC; have hL := hu.hL
  have hT0_pos : 0 < T0 := lt_min (by positivity) (by positivity)
  have hT0_le_L2 : T0 ≤ L / 2 := min_le_left _ _
  have hT1_pos : 0 < T1 := by dsimp only [T1]; positivity
  have hT18_lt_L : T1 / 8 < L := by dsimp only [T1]; linarith only [hT0_le_L2, hT0_pos]
  -- First prove vanishing on open time slab Ioo 0 (T1 / 8)
  have hopen : ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 (T1 / 8), u x t = 0 := by
    intro x hx t ht
    by_contra hne
    have hval_pos : 0 < uSq u (x, t) := by
      rw [uSq_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    set eps_x : ℝ := x 0 / 2
    set a : ℝ := t / 2
    set R_in : ℝ := max (max (|x 0| + 1) (|x 1| + 1)) (|x 2| + 1) + 1
    have heps_x : 0 < eps_x := by dsimp only [eps_x]; linarith only [hx]
    have hRin_gt : eps_x < R_in := by
      have h0 : x 0 + 1 ≤ |x 0| + 1 := by linarith only [le_abs_self (x 0)]
      have h1 : |x 0| + 1 ≤ R_in - 1 := by
        dsimp only [R_in]; linarith only [le_max_left (|x 0| + 1) (|x 1| + 1),
          le_max_left (max (|x 0| + 1) (|x 1| + 1)) (|x 2| + 1)]
      dsimp only [eps_x]; linarith only [h0, h1, hx]
    have ha0 : 0 < a := by dsimp only [a]; linarith only [ht.1]
    have ha1 : a < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 64 := by
      have : t < min (L / 2) (1 / (32 * C ^ 2 + 32)) / 64 := by
        dsimp only [T1, T0] at ht; linarith only [ht.2]
      dsimp only [a]; linarith only [this, ht.1]
    have hzero_int := step2_zero_integral hu heps_x hRin_gt ha0 ha1
    let D_open : Set (E3 × ℝ) := {y : E3 | 0 < y 0} ×ˢ Ioo 0 L
    have hD_open : IsOpen D_open := (isOpen_lt continuous_const (projE3 0).continuous).prod isOpen_Ioo
    have hcont_uSq : ContinuousOn (uSq u) D_open :=
      (continuous_norm.comp_continuousOn (hu.hcont.mono (prod_mono Subset.rfl Ioo_subset_Icc_self))).pow 2
        |>.congr fun p _ => uSq_eq_norm_sq u p
    have hca : ContinuousAt (uSq u) (x, t) :=
      hcont_uSq.continuousAt (hD_open.mem_nhds ⟨hx, ht.1, ht.2.trans hT18_lt_L⟩)
    have hev : ∀ᶠ p in 𝓝 (x, t), uSq u (x, t) / 2 < uSq u p :=
      hca.eventually (Ioi_mem_nhds (by linarith only [hval_pos]))
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := hev
    set d : ℝ := min (min (r / 4) (x 0 / 4)) (min (t / 4) ((T1 / 8 - t) / 4))
    have hd_pos : 0 < d := by
      dsimp only [d]; exact lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by linarith only [ht.1]) (by linarith only [ht.2]))
    have hd_le_r4 : d ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hd_le_x4 : d ≤ x 0 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hd_le_t4 : d ≤ t / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hd_le_T4 : d ≤ (T1 / 8 - t) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    let Small := box3 (x 0 - d) (x 0 + d) (x 1 - d) (x 1 + d) (x 2 - d) (x 2 + d) ×ˢ Ioo (t - d) (t + d)
    let Big := box3 eps_x R_in (-R_in) R_in (-R_in) R_in ×ˢ Ioo a (T1 / 8)
    have hSmall_sub_Big : Small ⊆ Big := fun p hp => by
      have hRx0 : |x 0| + 1 ≤ R_in - 1 := by
        dsimp only [R_in]; linarith only [le_max_left (|x 0| + 1) (|x 1| + 1),
          le_max_left (max (|x 0| + 1) (|x 1| + 1)) (|x 2| + 1)]
      have hRx1 : |x 1| + 1 ≤ R_in - 1 := by
        dsimp only [R_in]; linarith only [le_max_right (|x 0| + 1) (|x 1| + 1),
          le_max_left (max (|x 0| + 1) (|x 1| + 1)) (|x 2| + 1)]
      have hRx2 : |x 2| + 1 ≤ R_in - 1 := by
        dsimp only [R_in]; linarith only [le_max_right (max (|x 0| + 1) (|x 1| + 1)) (|x 2| + 1)]
      have hd_le1 : d ≤ 1 := by
        have hT18_le1 : T1 / 8 ≤ 1 := by
          have h1 : T0 ≤ 1 / 32 := (min_le_right _ _).trans
            (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32) (by nlinarith only [sq_nonneg C]))
          dsimp only [T1]; linarith only [h1]
        linarith only [hd_le_T4, ht.1, hT18_le1]
      have ha0x := abs_le.mp (le_refl |x 0|)
      have ha1x := abs_le.mp (le_refl |x 1|)
      have ha2x := abs_le.mp (le_refl |x 2|)
      refine ⟨⟨⟨by dsimp only [eps_x]; linarith only [hp.1.1.1, hd_le_x4, hx],
          by linarith only [hp.1.1.2, hRx0, ha0x.2, hd_le1]⟩,
        ⟨by linarith only [hp.1.2.1.1, hRx1, ha1x.1, hd_le1],
          by linarith only [hp.1.2.1.2, hRx1, ha1x.2, hd_le1]⟩,
        ⟨by linarith only [hp.1.2.2.1, hRx2, ha2x.1, hd_le1],
          by linarith only [hp.1.2.2.2, hRx2, ha2x.2, hd_le1]⟩⟩,
        ⟨by dsimp only [a]; linarith only [hp.2.1, hd_le_t4, ht.1],
          by linarith only [hp.2.2, hd_le_T4, ht.2]⟩⟩
    have hSmall_dist (p : E3 × ℝ) (hp : p ∈ Small) : dist p (x, t) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm]
        have hsq : ‖p.1 - x‖ ^ 2 ≤ 3 * d ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have h0 : ‖(p.1 - x) 0‖ ^ 2 ≤ d ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs]; change (p.1 0 - x 0) ^ 2 ≤ d ^ 2
            nlinarith only [hp.1.1.1, hp.1.1.2, hd_pos]
          have h1 : ‖(p.1 - x) 1‖ ^ 2 ≤ d ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs]; change (p.1 1 - x 1) ^ 2 ≤ d ^ 2
            nlinarith only [hp.1.2.1.1, hp.1.2.1.2, hd_pos]
          have h2 : ‖(p.1 - x) 2‖ ^ 2 ≤ d ^ 2 := by
            rw [Real.norm_eq_abs, sq_abs]; change (p.1 2 - x 2) ^ 2 ≤ d ^ 2
            nlinarith only [hp.1.2.2.1, hp.1.2.2.2, hd_pos]
          linarith only [h0, h1, h2]
        nlinarith only [hsq, hd_pos, hd_le_r4, norm_nonneg (p.1 - x)]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith only [hp.2.1, hp.2.2, hd_le_r4, hd_pos]
    have hBig_m : MeasurableSet Big := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
    have hSmall_m : MeasurableSet Small := (measurableSet_box3 _ _ _ _ _ _).prod measurableSet_Ioo
    have hBig_sub : Big ⊆ D_open := fun p hp =>
      ⟨show 0 < p.1 0 by linarith only [hp.1.1.1, heps_x], by linarith only [hp.2.1, ha0], hp.2.2.trans hT18_lt_L⟩
    have hint_Big : IntegrableOn (uSq u) Big volume := by
      refine Integrable.mono' (integrableOn_const (C := C ^ 2) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne))
        (hu.aestronglyMeasurable_uSq_on hBig_m hBig_sub) ?_
      filter_upwards [ae_restrict_mem hBig_m] with p hp
      rw [Real.norm_of_nonneg (uSq_nonneg u p)]; exact hu.uSq_le (hBig_sub hp).1 (hBig_sub hp).2
    have hpos_int : 0 < ∫ p in Big, uSq u p := by
      have h1 : ∫ p in Small, (uSq u (x, t) / 2) ≤ ∫ p in Small, uSq u p :=
        setIntegral_mono_on (integrableOn_const (C := uSq u (x, t) / 2) (hs := (volume_box4_lt_top _ _ _ _ _ _ _ _).ne))
          (hint_Big.mono_set hSmall_sub_Big) hSmall_m fun p hp => (hr (hSmall_dist p hp)).le
      have h2 : ∫ p in Small, uSq u p ≤ ∫ p in Big, uSq u p :=
        setIntegral_mono_set hint_Big (Eventually.of_forall fun p => uSq_nonneg u p)
          (Eventually.of_forall hSmall_sub_Big)
      rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
      have hvol : (volume Small).toReal = 16 * d ^ 4 := by
        dsimp only [Small]
        rw [volume_box4_toReal (by linarith only [hd_pos]) (by linarith only [hd_pos])
          (by linarith only [hd_pos]) (by linarith only [hd_pos])]; ring
      rw [hvol] at h1
      have hpos : 0 < 16 * d ^ 4 * (uSq u (x, t) / 2) := by positivity
      linarith only [hpos, h1, h2]
    dsimp only [Big] at hpos_int
    linarith only [hpos_int, hzero_int]
  -- Extend to endpoints t = 0 and t = T1 / 8 by hu.hzero and continuity
  intro x hx t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact hu.hzero x hx
  · rcases ht.2.eq_or_lt with rfl | ht1
    · have hc : ContinuousOn (fun s => u x s) (Icc 0 (T1 / 8)) :=
        hu.hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨hx, hs.1, hs.2.trans hT18_lt_L.le⟩
      let sSeq : ℕ → ℝ := fun n => (T1 / 8) * (1 - 1 / ((n : ℝ) + 2))
      have hmem (n : ℕ) : sSeq n ∈ Ioo 0 (T1 / 8) := by
        dsimp only [sSeq]
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith only [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨mul_pos (by positivity) (by linarith only [hlt1]), by nlinarith only [hpos, hT1_pos]⟩
      have hlim_s : Tendsto sSeq atTop (𝓝[Icc 0 (T1 / 8)] (T1 / 8)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n => Ioo_subset_Icc_self (hmem n)⟩
        have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
          have heq : (fun n : ℕ => 1 / ((n : ℝ) + 2)) = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
            ext n; push_cast; ring
          rw [heq]; exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [sSeq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (T1 / 8)
      have hlim_u : Tendsto (fun n => u x (sSeq n)) atTop (𝓝 (u x (T1 / 8))) :=
        (hc (T1 / 8) ⟨by positivity, le_rfl⟩).tendsto.comp hlim_s
      have hzero_seq : (fun n => u x (sSeq n)) = fun _ => (0 : E3) :=
        funext fun n => hopen x hx (sSeq n) (hmem n)
      rw [hzero_seq] at hlim_u
      exact tendsto_nhds_unique hlim_u tendsto_const_nhds
    · exact hopen x hx t ⟨ht0, ht1⟩

-- ============================================================================
-- MODULE 6: Step 3 (Geometric Time-Stepping) and Coordinate Change to H3
-- ============================================================================

lemma HalfSpaceParabolic.shift_time {u : E3 → ℝ → E3} {L C t0 : ℝ}
    (hu : HalfSpaceParabolic u L C) (ht0 : 0 ≤ t0) (ht0_lt : t0 < L)
    (hzero_t0 : ∀ x : E3, 0 < x 0 → u x t0 = 0) :
    HalfSpaceParabolic (fun x t => u x (t0 + t)) (L - t0) C where
  hL := sub_pos.mpr ht0_lt
  hC := hu.hC
  hcont := hu.hcont.comp (by fun_prop : Continuous (fun p : E3 × ℝ => (p.1, t0 + p.2))).continuousOn
    fun p hp => ⟨hp.1, ⟨by linarith only [ht0, hp.2.1], by linarith only [hp.2.2]⟩⟩
  hzero := fun x hx => by simpa using hzero_t0 x hx
  hdiffT := fun x hx t ht => by
    have ht' : t0 + t ∈ Ioo 0 L := ⟨by linarith only [ht0, ht.1], by linarith only [ht.2]⟩
    exact ((hu.hdiffT x hx (t0 + t) ht').hasDerivAt.scomp t
      ((hasDerivAt_id t).const_add t0)).differentiableAt
  hcdX := fun x hx t ht =>
    hu.hcdX x hx (t0 + t) ⟨by linarith only [ht0, ht.1], by linarith only [ht.2]⟩
  hbd := fun x hx t ht =>
    hu.hbd x hx (t0 + t) ⟨by linarith only [ht0, ht.1], by linarith only [ht.2]⟩
  hpde := fun x hx t ht => by
    have ht' : t0 + t ∈ Ioo 0 L := ⟨by linarith only [ht0, ht.1], by linarith only [ht.2]⟩
    have h1 := ((hu.hdiffT x hx (t0 + t) ht').hasDerivAt.scomp t
      ((hasDerivAt_id t).const_add t0)).deriv
    rw [one_smul] at h1
    have hd : deriv (fun s => u x (t0 + s)) t = deriv (u x) (t0 + t) := h1
    rw [hd]
    exact hu.hpde x hx (t0 + t) ht'

lemma halfSpace_backward_uniqueness {u : E3 → ℝ → E3} {C : ℝ}
    (hu : HalfSpaceParabolic u 1 C) :
    ∀ x : E3, 0 < x 0 → ∀ t ∈ Ioo 0 1, u x t = 0 := by
  have hC := hu.hC
  set γ : ℝ := min (1 / 128) (1 / (2048 * C ^ 2 + 2048))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le128 : γ ≤ 1 / 128 := min_le_left _ _
  have hγ_leC : γ ≤ 1 / (2048 * C ^ 2 + 2048) := min_le_right _ _
  have h1mγ_pos : 0 < 1 - γ := by linarith only [hγ_le128]
  have h1mγ_lt1 : 1 - γ < 1 := by linarith only [hγ_pos]
  have hstep : ∀ k : ℕ, ∀ x : E3, 0 < x 0 → ∀ t ∈ Icc 0 (1 - (1 - γ) ^ k), u x t = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx t ht
      have ht0 : t = 0 := by simp only [pow_zero, sub_self] at ht; linarith only [ht.1, ht.2]
      subst ht0; exact hu.hzero x hx
    | succ k ih =>
      set ak : ℝ := 1 - (1 - γ) ^ k
      set Lk : ℝ := (1 - γ) ^ k
      have hLk_pos : 0 < Lk := pow_pos h1mγ_pos k
      have hLk_le1 : Lk ≤ 1 := pow_le_one₀ h1mγ_pos.le h1mγ_lt1.le
      have hak_nn : 0 ≤ ak := by dsimp only [ak]; linarith only [hLk_le1]
      have hak_lt1 : ak < 1 := by dsimp only [ak]; linarith only [hLk_pos]
      have h1sub : 1 - ak = Lk := by dsimp only [ak, Lk]; ring
      have hv_raw := hu.shift_time hak_nn hak_lt1 (fun x hx => ih x hx ak ⟨hak_nn, le_rfl⟩)
      have hv : HalfSpaceParabolic (fun x s => u x (ak + s)) Lk C := by rwa [h1sub] at hv_raw
      have hshort := step2_backward_uniqueness_short hv
      have hγLk_le : γ * Lk ≤ min (Lk / 2) (1 / (32 * C ^ 2 + 32)) / 8 / 8 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_min_iff]
        constructor
        · have hm := mul_le_mul_of_nonneg_right hγ_le128 hLk_pos.le
          linarith only [hm]
        · have hm1 := mul_le_mul_of_nonneg_right hγ_leC hLk_pos.le
          have hm2 := mul_le_mul_of_nonneg_left hLk_le1 (by positivity : 0 ≤ 1 / (2048 * C ^ 2 + 2048))
          have heq : (1 / (2048 * C ^ 2 + 2048)) * 1 * 8 * 8 = 1 / (32 * C ^ 2 + 32) := by
            field_simp [(by positivity : (32 * C ^ 2 + 32) ≠ 0), (by positivity : (2048 * C ^ 2 + 2048) ≠ 0)]
            ring
          linarith only [hm1, hm2, heq]
      intro x hx t ht
      by_cases hle : t ≤ ak
      · exact ih x hx t ⟨ht.1, hle⟩
      · have hnext : 1 - (1 - γ) ^ (k + 1) = ak + γ * Lk := by
          dsimp only [ak, Lk]; rw [pow_succ]; ring
        have hs_mem : t - ak ∈ Icc 0 (min (Lk / 2) (1 / (32 * C ^ 2 + 32)) / 8 / 8) :=
          ⟨by linarith only [hle], by linarith only [ht.2, hnext, hγLk_le]⟩
        have h0 := hshort x hx (t - ak) hs_mem
        simpa [add_sub_cancel] using h0
  intro x hx t ht
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr ht.2) h1mγ_lt1
  exact hstep k x hx t ⟨ht.1.le, by linarith only [hk]⟩

end
end NS_BackwardUniqueness

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R2.H3 := by
  open NS_BackwardUniqueness Set MeasureTheory InnerProductSpace ContDiff Metric in
  open scoped Topology Laplacian in
  intro a ha b C hC w hw hw0
  obtain ⟨Q, hQ⟩ := exists_ortho_equiv_e0 a ha
  have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set x0 : E3 := (b / ‖a‖) • Q (e 0)
  have ha_eq : a = ‖a‖ • Q (e 0) := by
    rw [hQ, smul_smul, mul_inv_cancel₀ hna_pos.ne', one_smul]
  have hinner_eq (x : E3) : inner ℝ a (x0 + Q x) = b + ‖a‖ * x 0 := by
    conv_lhs => rw [ha_eq]
    rw [inner_add_right, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial]
    have h1 : inner ℝ (Q (e 0)) x0 = b / ‖a‖ := by
      dsimp only [x0]
      rw [inner_smul_right, Q.inner_map_map, real_inner_self_eq_norm_sq, norm_e, one_pow, mul_one]
    have h2 : inner ℝ (Q (e 0)) (Q x) = x 0 := by
      rw [Q.inner_map_map, PiLp.inner_apply, Fin.sum_univ_three]
      simp [e_apply]
    rw [h1, h2, mul_div_cancel₀ _ hna_pos.ne']
  let u : E3 → ℝ → E3 := fun x t => w (x0 + Q x) (-t)
  have haff_fd (z : E3) : HasFDerivAt (fun y : E3 => x0 + Q y) Q.toContinuousLinearMap z := by
    have h := (hasFDerivAt_const x0 z).fun_add (Q.toContinuousLinearMap.hasFDerivAt (x := z))
    exact h.congr_fderiv (zero_add _)
  have hfd_comp_norm (L : E3 →L[ℝ] E3) : ‖L.comp Q.toContinuousLinearMap‖ = ‖L‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      change ‖L (Q v)‖ ≤ ‖L‖ * ‖v‖
      simpa [Q.norm_map] using L.le_opNorm (Q v)
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      have h1 := (L.comp Q.toContinuousLinearMap).le_opNorm (Q.symm v)
      simpa [Q.apply_symm_apply, Q.symm.norm_map] using h1
  have hu : HalfSpaceParabolic u 1 C := by
    refine ⟨zero_lt_one, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmap : ContinuousOn (fun p : E3 × ℝ => (x0 + Q p.1, -p.2)) ({x : E3 | 0 < x 0} ×ˢ Icc 0 1) :=
        ((continuous_const.add (Q.continuous.comp continuous_fst)).prodMk continuous_snd.neg).continuousOn
      exact hw.1.comp hmap fun p hp => by
        refine ⟨?_, ⟨by dsimp only; linarith only [hp.2.2], by dsimp only; linarith only [hp.2.1]⟩⟩
        change b < inner ℝ a (x0 + Q p.1)
        have hp1 : 0 < p.1 0 := hp.1
        rw [hinner_eq]; nlinarith only [hp1, hna_pos]
    · intro x hx
      have hbx : b < inner ℝ a (x0 + Q x) := by rw [hinner_eq]; nlinarith only [hx, hna_pos]
      simpa [u] using hw0 (x0 + Q x) hbx
    · intro x hx t ht
      have hbx : b < inner ℝ a (x0 + Q x) := by rw [hinner_eq]; nlinarith only [hx, hna_pos]
      have hs : -t ∈ Ioo (-1) 0 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      exact ((hw.2 (x0 + Q x) hbx (-t) hs).1.hasDerivAt.scomp t (hasDerivAt_neg t)).differentiableAt
    · intro x hx t ht
      have hbx : b < inner ℝ a (x0 + Q x) := by rw [hinner_eq]; nlinarith only [hx, hna_pos]
      have hs : -t ∈ Ioo (-1) 0 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      exact (hw.2 (x0 + Q x) hbx (-t) hs).2.1.comp x (contDiffAt_const.add Q.contDiff.contDiffAt)
    · intro x hx t ht
      have hbx : b < inner ℝ a (x0 + Q x) := by rw [hinner_eq]; nlinarith only [hx, hna_pos]
      have hs : -t ∈ Ioo (-1) 0 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      have hws := hw.2 (x0 + Q x) hbx (-t) hs
      have hcd2 : ContDiffAt ℝ 2 (fun y => w y (-t)) (x0 + Q x) := hws.2.1
      have hdiff_w : DifferentiableAt ℝ (fun y => w y (-t)) (x0 + Q x) := hcd2.differentiableAt (by norm_num)
      have hfd1 := hdiff_w.hasFDerivAt.comp x (haff_fd x)
      have hfd1_eq : fderiv ℝ (fun y => u y t) x =
          (fderiv ℝ (fun y => w y (-t)) (x0 + Q x)).comp Q.toContinuousLinearMap := hfd1.fderiv
      have hfd1_norm : ‖fderiv ℝ (fun y => u y t) x‖ = ‖fderiv ℝ (fun y => w y (-t)) (x0 + Q x)‖ := by
        rw [hfd1_eq]; exact hfd_comp_norm _
      have hfd2_le : ‖fderiv ℝ (fderiv ℝ (fun y => u y t)) x‖ ≤
          ‖fderiv ℝ (fderiv ℝ (fun y => w y (-t))) (x0 + Q x)‖ := by
        have hev_fd : fderiv ℝ (fun y => u y t) =ᶠ[𝓝 x]
            fun y => (fderiv ℝ (fun z => w z (-t)) (x0 + Q y)).comp Q.toContinuousLinearMap := by
          have hd : ∀ᶠ z in 𝓝 (x0 + Q x), DifferentiableAt ℝ (fun z => w z (-t)) z :=
            ((hcd2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
              fun z hz => hz.differentiableAt (by simp)
          exact (((continuous_const.add Q.continuous).continuousAt (x := x)).eventually hd).mono
            fun y hy => (hy.hasFDerivAt.comp y (haff_fd y)).fderiv
        have hf1 : DifferentiableAt ℝ (fderiv ℝ (fun z => w z (-t))) (x0 + Q x) :=
          (hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
        let postComp : (E3 →L[ℝ] E3) →L[ℝ] (E3 →L[ℝ] E3) :=
          ContinuousLinearMap.compL ℝ E3 E3 E3 |>.flip Q.toContinuousLinearMap
        have hfd2 : HasFDerivAt (fderiv ℝ (fun y => u y t))
            ((postComp.comp (fderiv ℝ (fderiv ℝ (fun z => w z (-t))) (x0 + Q x))).comp
              Q.toContinuousLinearMap) x :=
          (postComp.hasFDerivAt.comp x (hf1.hasFDerivAt.comp x (haff_fd x))).congr_of_eventuallyEq hev_fd
        rw [hfd2.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _
          (norm_nonneg (fderiv ℝ (fderiv ℝ (fun z => w z (-t))) (x0 + Q x))) fun v => ?_
        change ‖((fderiv ℝ (fderiv ℝ (fun z => w z (-t))) (x0 + Q x)) (Q v)).comp Q.toContinuousLinearMap‖ ≤ _
        rw [hfd_comp_norm]
        simpa [Q.norm_map] using (fderiv ℝ (fderiv ℝ (fun z => w z (-t))) (x0 + Q x)).le_opNorm (Q v)
      have hbd_w := hws.2.2.1
      change ‖w (x0 + Q x) (-t)‖ + ‖fderiv ℝ (fun y => u y t) x‖ + ‖fderiv ℝ (fderiv ℝ (fun y => u y t)) x‖ ≤ C
      linarith only [hbd_w, hfd1_norm, hfd2_le]
    · intro x hx t ht
      have hbx : b < inner ℝ a (x0 + Q x) := by rw [hinner_eq]; nlinarith only [hx, hna_pos]
      have hs : -t ∈ Ioo (-1) 0 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
      have hws := hw.2 (x0 + Q x) hbx (-t) hs
      have hcd2 : ContDiffAt ℝ 2 (fun y => w y (-t)) (x0 + Q x) := hws.2.1
      have hdt_eq : deriv (u x) t = -deriv (w (x0 + Q x)) (-t) := by
        have h1 := (hws.1.hasDerivAt.scomp t (hasDerivAt_neg t)).deriv
        rw [neg_one_smul] at h1
        exact h1
      have hlap_eq : Δ (fun y => u y t) x = Δ (fun y => w y (-t)) (x0 + Q x) := by
        dsimp only [u]
        exact laplacian_comp_isometry_translate (f := fun y => w y (-t)) Q x0 hcd2
      have hdiff_w : DifferentiableAt ℝ (fun y => w y (-t)) (x0 + Q x) := hcd2.differentiableAt (by norm_num)
      have hfd1 := hdiff_w.hasFDerivAt.comp x (haff_fd x)
      have hfd1_eq : fderiv ℝ (fun y => u y t) x =
          (fderiv ℝ (fun y => w y (-t)) (x0 + Q x)).comp Q.toContinuousLinearMap := hfd1.fderiv
      have hfd1_norm : ‖fderiv ℝ (fun y => u y t) x‖ = ‖fderiv ℝ (fun y => w y (-t)) (x0 + Q x)‖ := by
        rw [hfd1_eq]; exact hfd_comp_norm _
      have hneg_norm : ‖deriv (u x) t + Δ (fun y => u y t) x‖ =
          ‖deriv (w (x0 + Q x)) (-t) - Δ (fun y => w y (-t)) (x0 + Q x)‖ := by
        rw [hdt_eq, hlap_eq, ← norm_neg]
        congr 1; abel
      rw [hneg_norm, hfd1_norm]
      exact hws.2.2.2
  have hzero_u := halfSpace_backward_uniqueness hu
  intro y hy s hs
  let x : E3 := Q.symm (y - x0)
  have hQx : x0 + Q x = y := by simp [x]
  have hx0_pos : 0 < x 0 := by
    have hin := hinner_eq x
    rw [hQx] at hin
    nlinarith only [hin, hy, hna_pos]
  have ht_mem : -s ∈ Ioo 0 1 := ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  have h0 := hzero_u x hx0_pos (-s) ht_mem
  simpa [u, hQx] using h0
