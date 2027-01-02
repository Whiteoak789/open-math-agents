import OMAReductions.R_mo_444173_R1
import Mathlib

/-!
# Generic finiteness of periodic points for area-preserving sphere maps (`mo-444173.R1.H3`)

Question: https://mathoverflow.net/questions/444173

For every `q > 0`, the smooth area-preserving diffeomorphisms of the two-sphere for which `f^q` has only finitely many
fixed points contain a dense open set.

This is a known result: it is the periodic-point part of the Kupka-Smale theorem for conservative systems. See
R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970), 562-603; the attribution is as
given in later papers (for example arXiv:1011.4692, Theorem 0.1). No novelty is claimed. The argument below was written for this file.
It does not settle the question: the hypotheses `H1` and `H2` of the reduction are untouched.

Proof.
1. Iterates and their derivatives depend continuously on the map, so "every fixed point of `f^n` is nondegenerate" is an
   open condition (`N_open`), and it forces finitely many fixed points (`N_finite`).
2. A twist rotates a small polar cap about its axis and is the identity outside. Twists preserve area and depend
   continuously on the angle.
3. Density is by induction on `n` (`Q_dense`). Points whose period is a proper divisor of `n` are finitely many; small
   twists about them make them nondegenerate (`fix_all`).
4. Near a point of least period `n`, compose with two twists with tilted axes (`local_pert`). By the inverse function theorem
   the bad parameters, with a dilation as third parameter, lie in the image of a critical set, which has measure zero
   (`sard_param`).
5. Compactness of the sphere combines the local perturbations (`step`).
-/

/-! ### Radial extensions and their derivatives -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : E) 1

theorem unit_mem {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

open Classical in
/-- The radial extension of a sphere map. -/
noncomputable def R (p : Equiv.Perm S) (x : E) : E :=
  if hx : x = 0 then 0 else ‖x‖ • (p ⟨‖x‖⁻¹ • x, unit_mem hx⟩ : E)

/-- The property defining smooth area-preserving maps. -/
def Good (p : Equiv.Perm S) : Prop :=
  ContDiffOn ℝ ∞ (R p) {0}ᶜ ∧ ContDiffOn ℝ ∞ (R p.symm) {0}ᶜ ∧
    ∀ x : S, LinearMap.det (fderiv ℝ (R p) (x : E)).toLinearMap = 1

/-- The group of smooth area-preserving maps, with the topology of the statement. -/
def A := {p : Equiv.Perm S // Good p}

instance : TopologicalSpace A := TopologicalSpace.generateFrom {U | ∃ (f : A) (k : ℕ) (ε : ℝ), 0 < ε ∧
    U = {g : A | ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε}}

theorem S_norm (x : S) : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
theorem S_ne (x : S) : (x : E) ≠ 0 := fun h => by have := S_norm x; rw [h, norm_zero] at this; exact zero_ne_one this

theorem R_zero (p : Equiv.Perm S) : R p 0 = 0 := by simp [R]
theorem R_of_ne (p : Equiv.Perm S) {x : E} (hx : x ≠ 0) :
    R p x = ‖x‖ • (p ⟨‖x‖⁻¹ • x, unit_mem hx⟩ : E) := by simp [R, hx]

theorem R_coe (p : Equiv.Perm S) (x : S) : R p x = p x := by
  have e : (⟨‖(x : E)‖⁻¹ • (x : E), unit_mem (S_ne x)⟩ : S) = x := Subtype.ext (by simp [S_norm x])
  rw [R_of_ne p (S_ne x), e, S_norm, one_smul]

theorem R_smul (p : Equiv.Perm S) {c : ℝ} (hc : 0 < c) (x : E) : R p (c • x) = c • R p x := by
  by_cases hx : x = 0
  · simp [hx, R_zero]
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  rw [R_of_ne p hx, R_of_ne p hcx]
  have h : ‖c • x‖ = c * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
  have h2 : ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
    rw [h, smul_smul]; congr 1; field_simp
  have e : (⟨‖c • x‖⁻¹ • (c • x), unit_mem hcx⟩ : S) = ⟨‖x‖⁻¹ • x, unit_mem hx⟩ := Subtype.ext h2
  rw [e, h, mul_smul]

theorem norm_R (p : Equiv.Perm S) (x : E) : ‖R p x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, R_zero]
  rw [R_of_ne p hx, norm_smul, S_norm, mul_one, norm_norm]

theorem R_ne (p : Equiv.Perm S) {x : E} (hx : x ≠ 0) : R p x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_R]; exact norm_ne_zero_iff.mpr hx

theorem polar {x : E} (hx : x ≠ 0) : x = ‖x‖ • ((⟨‖x‖⁻¹ • x, unit_mem hx⟩ : S) : E) := by
  change x = ‖x‖ • (‖x‖⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem R_mul (p q : Equiv.Perm S) (x : E) : R (p * q) x = R p (R q x) := by
  by_cases hx : x = 0
  · simp [hx, R_zero]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [polar hx, R_smul _ hn, R_smul _ hn, R_smul _ hn, R_coe, R_coe, R_coe]; rfl

theorem R_one (x : E) : R 1 x = x := by
  by_cases hx : x = 0
  · simp [hx, R_zero]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [polar hx, R_smul _ hn, R_coe]; rfl

theorem R_symm (p : Equiv.Perm S) (x : E) : R p.symm (R p x) = x := by
  rw [← R_mul]; convert R_one x; exact inv_mul_cancel p

theorem R_ext {p q : Equiv.Perm S} (h : ∀ x : S, R p x = R q x) : p = q := by
  ext1 x; apply Subtype.ext; rw [← R_coe, ← R_coe, h]

theorem Good.at {p : Equiv.Perm S} (h : Good p) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (R p) x :=
  h.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
theorem Good.symm_at {p : Equiv.Perm S} (h : Good p) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (R p.symm) x :=
  h.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
theorem Good.diff {p : Equiv.Perm S} (h : Good p) {x : E} (hx : x ≠ 0) : DifferentiableAt ℝ (R p) x :=
  (h.at hx).differentiableAt (by simp)

/-- Derivative of the radial extension. -/
noncomputable def D (p : Equiv.Perm S) (x : E) : E →L[ℝ] E := fderiv ℝ (R p) x

theorem Good.has {p : Equiv.Perm S} (h : Good p) {x : E} (hx : x ≠ 0) : HasFDerivAt (R p) (D p x) x :=
  (h.diff hx).hasFDerivAt

theorem Good.D_mul {p q : Equiv.Perm S} (hp : Good p) (hq : Good q) {x : E} (hx : x ≠ 0) :
    D (p * q) x = (D p (R q x)).comp (D q x) := by
  have h := (hp.has (R_ne q hx)).comp x (hq.has hx)
  have e : R (p * q) = R p ∘ R q := funext (R_mul p q)
  rw [D, e]; exact h.fderiv

theorem Good.mul {p q : Equiv.Perm S} (hp : Good p) (hq : Good q) : Good (p * q) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro x hx
    have e : R (p * q) = R p ∘ R q := funext (R_mul p q)
    rw [e]
    exact ((hp.at (R_ne q hx)).comp x (hq.at hx)).contDiffWithinAt
  · intro x hx
    have e : R (p * q).symm = R q.symm ∘ R p.symm := funext (R_mul q.symm p.symm)
    rw [e]
    exact ((hq.symm_at (R_ne p.symm hx)).comp x (hp.symm_at hx)).contDiffWithinAt
  · change LinearMap.det (D (p * q) x).toLinearMap = 1
    rw [hp.D_mul hq (S_ne x), ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, R_coe]
    exact (congrArg₂ (· * ·) (hp.2.2 (q x)) (hq.2.2 x)).trans (one_mul 1)

theorem D_one (x : E) : D 1 x = ContinuousLinearMap.id ℝ E := by
  have e : R 1 = id := funext R_one
  rw [D, e, fderiv_id]

theorem good_one : Good 1 := by
  have e : R 1 = id := funext R_one
  refine ⟨by rw [e]; exact contDiff_id.contDiffOn, ?_, fun x => ?_⟩
  · change ContDiffOn ℝ ∞ (R (1 : Equiv.Perm S)) _
    rw [e]; exact contDiff_id.contDiffOn
  · change LinearMap.det (D 1 x).toLinearMap = 1
    rw [D_one]; exact LinearMap.det_id

theorem Good.pow {p : Equiv.Perm S} (hp : Good p) : ∀ n : ℕ, Good (p ^ n)
  | 0 => by rw [pow_zero]; exact good_one
  | n+1 => by rw [pow_succ]; exact (hp.pow n).mul hp

theorem Good.D_smul {p : Equiv.Perm S} (hp : Good p) {c : ℝ} (hc : 0 < c) {x : E} (hx : x ≠ 0) :
    D p (c • x) = D p x := by
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  have h1 : HasFDerivAt (fun y : E => R p (c • y)) ((D p (c • x)).comp (c • ContinuousLinearMap.id ℝ E)) x :=
    (hp.has hcx).comp x ((hasFDerivAt_id x).const_smul c)
  have h2 : HasFDerivAt (fun y : E => R p (c • y)) (c • D p x) x := by
    simp_rw [R_smul p hc]; exact (hp.has hx).const_smul c
  have h3 := h1.unique h2
  ext1 v
  have h4 := congrArg (fun L : E →L[ℝ] E => L v) h3
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul] at h4
  exact smul_right_injective E hc.ne' h4

theorem Good.D_self {p : Equiv.Perm S} (hp : Good p) {x : E} (hx : x ≠ 0) : D p x x = R p x := by
  have h0 : HasDerivAt (fun t : ℝ => t • x) ((1:ℝ) • x) 1 := (hasDerivAt_id (1:ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => R p (t • x)) (D p x ((1:ℝ) • x)) 1 := by
    have := hp.has hx
    rw [← one_smul ℝ x] at this
    have h := this.comp_hasDerivAt (1:ℝ) h0
    rw [one_smul] at h ⊢
    exact h
  have h2 : HasDerivAt (fun t : ℝ => R p (t • x)) ((1:ℝ) • R p x) 1 := by
    refine ((hasDerivAt_id (1:ℝ)).smul_const (R p x)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact R_smul p ht x
  have := h1.unique h2
  simpa using this

theorem Good.D_inner {p : Equiv.Perm S} (hp : Good p) {x : E} (hx : x ≠ 0) (v : E) :
    ⟪R p x, D p x v⟫ = ⟪x, v⟫ := by
  have h1 := (hp.has hx).norm_sq
  have h2 : HasFDerivAt (fun y => ‖R p y‖^2) (2 • (innerSL ℝ x)) x := by
    simp_rw [norm_R]; exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h := congrArg (fun L : E →L[ℝ] ℝ => L v) (h1.unique h2)
  simpa using h

end OMA.KS

/-! ### Continuity in the topology of the statement -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

theorem ball_nhds (f : A) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : A in 𝓝 f, ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε := by
  have h : IsOpen {g : A | ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε} := TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, k, ε, hε, rfl⟩
  exact h.mem_nhds (by intro j _ x; simpa using hε)

theorem near_val (f : A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : A in 𝓝 f, ∀ x : S, ‖R g.val x - R f.val x‖ < ε ∧ ‖D g.val x - D f.val x‖ ≤ ε := by
  filter_upwards [ball_nhds f 1 hε] with g hg x
  constructor
  · have h := hg 0 (by norm_num) x
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
      ← map_sub, LinearIsometryEquiv.norm_map] at h
    exact h
  · have h := hg 1 le_rfl x
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    have h2 := (iteratedFDeriv ℝ 1 (R g.val) (x : E) - iteratedFDeriv ℝ 1 (R f.val) (x : E)).le_opNorm (fun _ => v)
    have h3 : (iteratedFDeriv ℝ 1 (R g.val) (x : E) - iteratedFDeriv ℝ 1 (R f.val) (x : E)) (fun _ => v) =
        (D g.val x - D f.val x) v := by
      simp [D, iteratedFDeriv_one_apply]
    rw [h3] at h2
    simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg v))

theorem cont_val : Continuous fun q : A × S => R q.1.val (q.2 : E) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f, x⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ y : S in 𝓝 x, ‖R f.val y - R f.val x‖ < ε/2 := by
    have : ContinuousAt (fun y : S => R f.val (y : E)) x :=
      ((f.2.at (S_ne x)).continuousAt).comp continuous_subtype_val.continuousAt
    have := Metric.tendsto_nhds.mp this (ε/2) (half_pos hε)
    simpa only [dist_eq_norm] using this
  filter_upwards [(near_val f (half_pos hε)).prod_inl_nhds x, h1.prod_inr_nhds f] with q h2 h3
  rw [dist_eq_norm]
  have := norm_add_le (R q.1.val q.2 - R f.val q.2) (R f.val q.2 - R f.val x)
  rw [sub_add_sub_cancel] at this
  linarith [(h2 q.2).1]

theorem cont_der : Continuous fun q : A × S => D q.1.val (q.2 : E) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨f, x⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ y : S in 𝓝 x, ‖D f.val y - D f.val x‖ < ε/2 := by
    have h0 : ContinuousAt (D f.val) (x : E) :=
      ((f.2.at (S_ne x)).fderiv_right (m := 0) (by simp)).continuousAt
    have : ContinuousAt (fun y : S => D f.val (y : E)) x :=
      h0.comp continuous_subtype_val.continuousAt
    have := Metric.tendsto_nhds.mp this (ε/2) (half_pos hε)
    simpa only [dist_eq_norm] using this
  filter_upwards [(near_val f (half_pos (half_pos hε))).prod_inl_nhds x, h1.prod_inr_nhds f] with q h2 h3
  rw [dist_eq_norm]
  have := norm_add_le (D q.1.val q.2 - D f.val q.2) (D f.val q.2 - D f.val x)
  rw [sub_add_sub_cancel] at this
  linarith [(h2 q.2).2]

theorem cont_ev : Continuous fun q : A × S => q.1.val q.2 := by
  rw [continuous_induced_rng]
  simpa only [Function.comp_def, R_coe] using cont_val

theorem cont_pow (n : ℕ) : Continuous fun q : A × S => (q.1.val ^ n) q.2 := by
  induction n with
  | zero => simpa using continuous_snd
  | succ n ih =>
    have : (fun q : A × S => (q.1.val ^ (n+1)) q.2) = (fun q : A × S => (q.1.val ^ n) q.2) ∘ fun q => (q.1, q.1.val q.2) := by
      funext q; simp [pow_succ]
    rw [this]
    exact ih.comp (continuous_fst.prodMk cont_ev)

theorem cont_D_pow (n : ℕ) : Continuous fun q : A × S => D (q.1.val ^ n) (q.2 : E) := by
  induction n with
  | zero => simp only [pow_zero, D_one]; exact continuous_const
  | succ n ih =>
    have : (fun q : A × S => D (q.1.val ^ (n+1)) (q.2 : E)) =
        fun q : A × S => (D (q.1.val ^ n) (q.1.val q.2 : S)).comp (D q.1.val q.2) := by
      funext q; rw [pow_succ, (q.1.2.pow n).D_mul q.1.2 (S_ne q.2), R_coe]
    rw [this]
    exact (ih.comp (continuous_fst.prodMk cont_ev)).clm_comp cont_der

/-- Composition in the group. -/
def mulA (f g : A) : A := ⟨f.val * g.val, f.2.mul g.2⟩

section family
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iter_smooth {G : F → E → E} (h : ∀ s, ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ (fun q : F × E => G q.1 q.2) (s, x))
    (j : ℕ) : ∀ s, ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ (fun q : F × E => iteratedFDeriv ℝ j (G q.1) q.2) (s, x) := by
  induction j with
  | zero =>
    intro s x hx
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
    exact (LinearIsometryEquiv.contDiff _).contDiffAt.comp (s, x) (h s x hx)
  | succ j ih =>
    intro s x hx
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def]
    refine (LinearIsometryEquiv.contDiff _).contDiffAt.comp (s, x) ?_
    refine ContDiffAt.fderiv (f := fun (q : F × E) (y : E) => iteratedFDeriv ℝ j (G q.1) y) (n := ∞) ?_ contDiffAt_snd (by simp)
    have h1 : ContDiffAt ℝ ∞ (fun z : (F × E) × E => (z.1.1, z.2)) ((s, x), x) :=
      (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact ContDiffAt.comp ((s, x), x) (ih s x hx) h1

theorem family_cont {g : F → A}
    (h : ∀ s, ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ (fun q : F × E => R (g q.1).val q.2) (s, x)) : Continuous g := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨f, k, ε, hε, rfl⟩
  have e : g ⁻¹' {g : A | ∀ j ≤ k, ∀ x : S, ‖iteratedFDeriv ℝ j (R g.val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε} = ⋂ j ∈ Finset.range (k+1), {s | ∀ x : S, ‖iteratedFDeriv ℝ j (R (g s).val) (x : E) -
      iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε} := by
    ext s; simp
  rw [e]
  refine isOpen_biInter_finset fun j _ => ?_
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hc : Continuous fun q : F × S => ‖iteratedFDeriv ℝ j (R (g q.1).val) (q.2 : E) - iteratedFDeriv ℝ j (R f.val) (q.2 : E)‖ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, x⟩
    have h1 := (iter_smooth (G := fun s => R (g s).val) h j s x (S_ne x)).continuousAt
    have h2 : ContinuousAt (fun q : F × S => (q.1, (q.2 : E))) (s, x) := by fun_prop
    have h3 : ContinuousAt (fun q : F × S => iteratedFDeriv ℝ j (R (g q.1).val) (q.2 : E)) (s, x) :=
      ContinuousAt.comp (g := fun z : F × E => iteratedFDeriv ℝ j (R (g z.1).val) z.2)
        (f := fun q : F × S => (q.1, (q.2 : E))) (x := (s, x)) h1 h2
    have h4 : ContinuousAt (iteratedFDeriv ℝ j (R f.val)) (x : E) :=
      (iter_smooth (F := ℝ) (G := fun _ => R f.val) (fun s x hx => (f.2.at hx).comp (s, x) contDiffAt_snd) j 0 x (S_ne x)).continuousAt.comp
        (f := fun y : E => ((0:ℝ), y)) (by fun_prop)
    have h5 : ContinuousAt (fun q : F × S => iteratedFDeriv ℝ j (R f.val) (q.2 : E)) (s, x) :=
      ContinuousAt.comp (f := fun q : F × S => (q.2 : E)) h4 (by fun_prop)
    exact (h3.sub h5).norm
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := s) (K := (univ : Set S))
    (P := fun s x => ‖iteratedFDeriv ℝ j (R (g s).val) (x : E) - iteratedFDeriv ℝ j (R f.val) (x : E)‖ < ε)
    (fun x _ => hc.continuousAt.eventually_lt continuousAt_const (hs x))
  filter_upwards [this] with t ht x using ht x (mem_univ x)

end family

end OMA.KS

/-! ### Nondegenerate fixed points -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- `D(g^n)(x) - 1 + x xᵀ`: invertible at a fixed point exactly when 1 is not an eigenvalue on the tangent plane. -/
noncomputable def M (n : ℕ) (g : A) (x : S) : E →L[ℝ] E :=
  D (g.val ^ n) x - ContinuousLinearMap.id ℝ E + (innerSL ℝ (x : E)).smulRight (x : E)

/-- A point is good for `n` if it is not fixed by `g^n` or is a nondegenerate fixed point. -/
def Nice (n : ℕ) (g : A) (x : S) : Prop := (g.val ^ n) x = x → (M n g x).det ≠ 0

theorem M_apply (n : ℕ) (g : A) (x : S) (v : E) : M n g x v = D (g.val ^ n) x v - v + ⟪(x : E), v⟫ • (x : E) := by
  simp [M]

theorem det_ne {T : E →L[ℝ] E} : T.det ≠ 0 ↔ ∀ v, T v = 0 → v = 0 := by
  rw [ContinuousLinearMap.det, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.ker_eq_bot']
  rfl

theorem D_perp {g : A} {n : ℕ} {x : S} (hx : (g.val ^ n) x = x) (v : E) : ⟪(x : E), D (g.val ^ n) x v⟫ = ⟪(x : E), v⟫ := by
  have := (g.2.pow n).D_inner (S_ne x) v
  rwa [R_coe, hx] at this

theorem nd_iff {n : ℕ} {g : A} {x : S} (hx : (g.val ^ n) x = x) :
    (M n g x).det ≠ 0 ↔ ∀ v : E, ⟪(x : E), v⟫ = 0 → D (g.val ^ n) x v = v → v = 0 := by
  rw [det_ne]
  constructor
  · intro h v h1 h2
    exact h v (by rw [M_apply, h1, h2]; simp)
  · intro h v hv
    rw [M_apply] at hv
    have h1 := congrArg (fun w => ⟪(x : E), w⟫) hv
    simp only [inner_add_right, inner_sub_right, D_perp hx, inner_smul_right, real_inner_self_eq_norm_sq, S_norm,
      inner_zero_right] at h1
    have h2 : ⟪(x : E), v⟫ = 0 := by linarith
    refine h v h2 ?_
    rw [h2, zero_smul, add_zero] at hv
    exact sub_eq_zero.mp hv

theorem cont_det (n : ℕ) : Continuous fun q : A × S => (M n q.1 q.2).det := by
  have h : Continuous fun q : A × S => M n q.1 q.2 := by
    unfold M
    refine ((cont_D_pow n).sub continuous_const).add ?_
    have h1 : Continuous fun q : A × S => (q.2 : E) := by fun_prop
    exact (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp (((innerSL ℝ).continuous.comp h1).prodMk h1)
  exact ContinuousLinearMap.continuous_det.comp h

theorem nice_open {n : ℕ} {f : A} {x : S} (h : Nice n f x) : ∀ᶠ q : A × S in 𝓝 (f, x), Nice n q.1 q.2 := by
  by_cases hx : (f.val ^ n) x = x
  · have h1 : ∀ᶠ q : A × S in 𝓝 (f, x), (M n q.1 q.2).det ≠ 0 :=
      (isOpen_ne_fun (cont_det n) continuous_const).mem_nhds (h hx)
    exact h1.mono fun q hq _ => hq
  · have h1 : ∀ᶠ q : A × S in 𝓝 (f, x), (q.1.val ^ n) q.2 ≠ q.2 :=
      (isOpen_ne_fun (cont_pow n) continuous_snd).mem_nhds hx
    exact h1.mono fun q hq h2 => absurd h2 hq

theorem nice_on_open {n : ℕ} {K : Set S} (hK : IsCompact K) : IsOpen {g : A | ∀ x ∈ K, Nice n g x} := by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  exact hK.eventually_forall_of_forall_eventually (P := fun g x => Nice n g x) fun x hx => nice_open (hf x hx)

/-- Near a nondegenerate fixed point, nearby maps have at most one fixed point. -/
theorem unique_near {n : ℕ} {f : A} {z : S} (hz : (f.val ^ n) z = z) (hd : (M n f z).det ≠ 0) :
    ∃ V ∈ 𝓝 f, ∃ B ∈ 𝓝 z, ∀ g ∈ V, ∀ x ∈ B, ∀ y ∈ B, (g.val ^ n) x = x → (g.val ^ n) y = y → x = y := by
  obtain ⟨K, hK, hA⟩ := LinearMap.exists_antilipschitzWith (M n f z).toLinearMap
    (LinearMap.ker_eq_bot'.mpr (det_ne.mp hd))
  have hK' : (0 : ℝ) < K := hK
  set ε : ℝ := 1 / (4 * K) with hε
  have hε0 : 0 < ε := by positivity
  have h1 : ∀ᶠ q : A × S in 𝓝 (f, z), ‖D (q.1.val ^ n) (q.2 : E) - D (f.val ^ n) z‖ < ε := by
    have := Metric.tendsto_nhds.mp ((cont_D_pow n).continuousAt (x := (f, z))) ε hε0
    simpa only [dist_eq_norm] using this
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, ha, pb, hb, hab⟩ := h1
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp hb
  have h2 : ∀ᶠ y : E in 𝓝 (z : E), dist (‖y‖⁻¹ • y) (z : E) < r := by
    have hc : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) (z : E) :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (S_ne z))).smul continuousAt_id
    have := Metric.tendsto_nhds.mp hc r hr
    simpa [S_norm] using this
  have h3 : ∀ᶠ y : E in 𝓝 (z : E), y ≠ 0 := isOpen_ne.mem_nhds (S_ne z)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff.mp (h2.and h3)
  set t := min ρ ε with ht
  have ht0 : 0 < t := lt_min hρ hε0
  refine ⟨{g | pa g}, ha, {x : S | dist (x : E) z < t}, ?_, ?_⟩
  · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using ht0)
  intro g hg x hx y hy fx fy
  have hder : ∀ w ∈ Metric.ball (z : E) t, HasFDerivWithinAt (R (g.val ^ n)) (D (g.val ^ n) w) (Metric.ball (z : E) t) w := by
    intro w hw
    exact ((g.2.pow n).has (hρb (lt_of_lt_of_le hw (min_le_left _ _))).2).hasFDerivWithinAt
  have hbd : ∀ w ∈ Metric.ball (z : E) t, ‖D (g.val ^ n) w - D (f.val ^ n) z‖ ≤ ε := by
    intro w hw
    obtain ⟨h4, h5⟩ := hρb (lt_of_lt_of_le hw (min_le_left _ _))
    have h6 : D (g.val ^ n) w = D (g.val ^ n) ((⟨‖w‖⁻¹ • w, unit_mem h5⟩ : S) : E) := by
      conv_lhs => rw [polar h5]
      exact (g.2.pow n).D_smul (norm_pos_iff.mpr h5) (S_ne _)
    rw [h6]
    exact (hab hg (hrb (y := ⟨‖w‖⁻¹ • w, unit_mem h5⟩) h4)).le
  have hmv := (convex_ball (z : E) t).norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hbd
    (x := (x : E)) (y := (y : E)) hx hy
  rw [R_coe, R_coe, fx, fy] at hmv
  have hin : |⟪(z : E), (y : E) - x⟫| ≤ ε * ‖(y : E) - x‖ := by
    have e1 : ⟪(y : E) + x, (y : E) - x⟫ = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        S_norm, S_norm, real_inner_comm]; ring
    have e2 : 2 * ⟪(z : E), (y : E) - x⟫ = ⟪((z : E) - y) + ((z : E) - x), (y : E) - x⟫ := by
      have : ((z : E) - y) + ((z : E) - x) = (2:ℝ) • (z : E) - ((y : E) + x) := by rw [two_smul]; abel
      rw [this, inner_sub_left, e1, inner_smul_left]; simp
    have e3 : ‖((z : E) - y) + ((z : E) - x)‖ ≤ 2 * ε := by
      have a1 : ‖(z : E) - y‖ < t := by rw [← dist_eq_norm, dist_comm]; exact hy
      have a2 : ‖(z : E) - x‖ < t := by rw [← dist_eq_norm, dist_comm]; exact hx
      have := norm_add_le ((z : E) - y) ((z : E) - x)
      have := min_le_right ρ ε
      linarith
    have e4 := (abs_real_inner_le_norm (((z : E) - y) + ((z : E) - x)) ((y : E) - x)).trans
      (mul_le_mul_of_nonneg_right e3 (norm_nonneg _))
    rw [← e2, abs_mul, abs_two] at e4
    linarith
  have hM : ‖M n f z ((y : E) - x)‖ ≤ 2 * ε * ‖(y : E) - x‖ := by
    rw [M_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, S_norm, mul_one, norm_sub_rev, Real.norm_eq_abs]
    linarith
  have h7 := hA.le_mul_dist ((y : E) - x) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h7
  have h8 : ‖(y : E) - x‖ ≤ K * (2 * ε * ‖(y : E) - x‖) := h7.trans (mul_le_mul_of_nonneg_left hM hK'.le)
  have h9 : K * (2 * ε * ‖(y : E) - x‖) = ‖(y : E) - x‖ / 2 := by rw [hε]; field_simp; ring
  have h10 : ‖(y : E) - x‖ = 0 := by have := norm_nonneg ((y : E) - x); linarith
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h10)).symm

/-- Maps all of whose fixed points of the `n`-th iterate are nondegenerate. -/
def N (n : ℕ) : Set A := {g | ∀ x ∈ (univ : Set S), Nice n g x}

theorem N_open (n : ℕ) : IsOpen (N n) := nice_on_open isCompact_univ

theorem N_finite {n : ℕ} {g : A} (hg : g ∈ N n) : {x : S | (g.val ^ n) x = x}.Finite := by
  have h : ∀ x : S, ∃ U ∈ 𝓝 x, ({x : S | (g.val ^ n) x = x} ∩ U).Subsingleton := by
    intro x
    by_cases hx : (g.val ^ n) x = x
    · obtain ⟨V, hV, B, hB, h⟩ := unique_near hx (hg x (mem_univ x) hx)
      exact ⟨B, hB, fun a ha b hb => h g (mem_of_mem_nhds hV) a ha.2 b hb.2 ha.1 hb.1⟩
    · have hc : Continuous fun y : S => (g.val ^ n) y := (cont_pow n).comp (continuous_const.prodMk continuous_id)
      exact ⟨{y | (g.val ^ n) y ≠ y}, (isOpen_ne_fun hc continuous_id).mem_nhds hx, fun a ha => absurd ha.1 ha.2⟩
  choose U hU hs using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine (t.finite_toSet.biUnion fun x _ => (hs x).finite).subset fun y hy => ?_
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ y))
  exact mem_iUnion₂.mpr ⟨x, hx, hy, hxy⟩

end OMA.KS

/-! ### The model twist -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- Cutoff on heights: `0` below `c`, `1` above `(1+c)/2`. -/
noncomputable def chi (c a : ℝ) : ℝ := Real.smoothTransition (2 * (a - c) / (1 - c))

theorem chi_smooth (c : ℝ) : ContDiff ℝ ∞ (chi c) := by
  unfold chi
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The rotation angle at a point. -/
noncomputable def th (c s : ℝ) (x : E) : ℝ := s * chi c (x 2 * ‖x‖⁻¹)

/-- Twist about the third axis. -/
noncomputable def tw (c s : ℝ) (x : E) : E :=
  !₂[Real.cos (th c s x) * x 0 - Real.sin (th c s x) * x 1, Real.sin (th c s x) * x 0 + Real.cos (th c s x) * x 1, x 2]

theorem tw0 (c s : ℝ) (x : E) : tw c s x 0 = Real.cos (th c s x) * x 0 - Real.sin (th c s x) * x 1 := rfl
theorem tw1 (c s : ℝ) (x : E) : tw c s x 1 = Real.sin (th c s x) * x 0 + Real.cos (th c s x) * x 1 := rfl
theorem tw2 (c s : ℝ) (x : E) : tw c s x 2 = x 2 := rfl

theorem E_ext {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

theorem norm_tw (c s : ℝ) (x : E) : ‖tw c s x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, tw0, tw1, tw2]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq (th c s x)

theorem th_tw (c s t : ℝ) (x : E) : th c s (tw c t x) = th c s x := by
  simp only [th, tw2, norm_tw]

theorem tw_neg (c s : ℝ) (x : E) : tw c (-s) (tw c s x) = x := by
  have h : th c (-s) (tw c s x) = - th c s x := by rw [th_tw]; simp [th]
  have e := Real.sin_sq_add_cos_sq (th c s x)
  apply E_ext
  · rw [tw0, h, tw0, tw1, Real.cos_neg, Real.sin_neg]; linear_combination x 0 * e
  · rw [tw1, h, tw0, tw1, Real.cos_neg, Real.sin_neg]; linear_combination x 1 * e
  · rfl

theorem th_smul (c s : ℝ) {r : ℝ} (hr : 0 < r) (x : E) : th c s (r • x) = th c s x := by
  have : (r • x) 2 * ‖r • x‖⁻¹ = x 2 * ‖x‖⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply, smul_eq_mul, mul_inv]; field_simp
  rw [th, th, this]

theorem tw_smul (c s : ℝ) {r : ℝ} (hr : 0 < r) (x : E) : tw c s (r • x) = r • tw c s x := by
  apply E_ext <;> simp only [tw0, tw1, tw2, th_smul c s hr, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem th_smooth (c : ℝ) (s : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => th c q.1 q.2) (s, x) := by
  unfold th
  refine contDiffAt_fst.mul ((chi_smooth c).contDiffAt.comp (s, x) ?_)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × E => q.2 2) (s, x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp (s, x) contDiffAt_snd
  exact h2.mul ((contDiffAt_snd.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx))

theorem tw_smooth (c : ℝ) (s : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E => tw c q.1 q.2) (s, x) := by
  have hp (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : ℝ × E => q.2 i) (s, x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (s, x) contDiffAt_snd
  have hc := Real.contDiff_cos.contDiffAt.comp (s, x) (th_smooth c s hx)
  have hs := Real.contDiff_sin.contDiffAt.comp (s, x) (th_smooth c s hx)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact (hc.mul (hp 0)).sub (hs.mul (hp 1))
  · exact (hs.mul (hp 0)).add (hc.mul (hp 1))
  · exact hp 2

theorem tw_smooth' (c s : ℝ) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (tw c s) x :=
  (tw_smooth c s hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem th_diff (c s : ℝ) {x : E} (hx : x ≠ 0) : DifferentiableAt ℝ (th c s) x :=
  ((th_smooth c s hx).comp x (f := fun y : E => (s, y)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

/-- The angle does not change along the rotation direction. -/
theorem th_rot (c s : ℝ) {x : E} (hx : x ≠ 0) : fderiv ℝ (th c s) x !₂[-x 1, x 0, 0] = 0 := by
  let γ : ℝ → E := fun t => !₂[Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1, x 2]
  have h0 : γ 0 = x := by apply E_ext <;> simp [γ]
  have hγ : HasDerivAt γ !₂[-x 1, x 0, 0] 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hasStrictFDerivAt_euclidean.mpr fun i => ?_).hasFDerivAt
    rw [hasStrictFDerivAt_iff_hasStrictDerivAt]
    fin_cases i
    · exact (show HasStrictDerivAt (fun t => (γ t) 0) _ 0 from ((Real.hasStrictDerivAt_cos 0).mul_const (x 0)).sub ((Real.hasStrictDerivAt_sin 0).mul_const (x 1))).congr_deriv (by simp)
    · exact (show HasStrictDerivAt (fun t => (γ t) 1) _ 0 from ((Real.hasStrictDerivAt_sin 0).mul_const (x 0)).add ((Real.hasStrictDerivAt_cos 0).mul_const (x 1))).congr_deriv (by simp)
    · exact (show HasStrictDerivAt (fun t => (γ t) 2) _ 0 from hasStrictDerivAt_const (0:ℝ) (x 2)).congr_deriv (by simp)
  have hn (t : ℝ) : ‖γ t‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, γ]
    simp
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq t
  have h1 : HasDerivAt (fun t => th c s (γ t)) (fderiv ℝ (th c s) x !₂[-x 1, x 0, 0]) 0 := by
    have := (th_diff c s hx).hasFDerivAt
    rw [← h0] at this
    have h := this.comp_hasDerivAt 0 hγ
    rw [h0] at h
    exact h
  have h2 : (fun t => th c s (γ t)) = fun _ => th c s x := by
    funext t
    have : γ t 2 = x 2 := rfl
    rw [th, th, hn, this]
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const _ _)

/-- The derivative of a twist, in coordinates. -/
theorem tw_deriv (c s : ℝ) {x : E} (hx : x ≠ 0) (v : E) :
    let l := fderiv ℝ (th c s) x
    let C := Real.cos (th c s x)
    let Z := Real.sin (th c s x)
    fderiv ℝ (tw c s) x v 0 = C * v 0 - Z * v 1 + l v * (-Z * x 0 - C * x 1) ∧
    fderiv ℝ (tw c s) x v 1 = Z * v 0 + C * v 1 + l v * (C * x 0 - Z * x 1) ∧
    fderiv ℝ (tw c s) x v 2 = v 2 := by
  intro l C Z
  have ht := (th_diff c s hx).hasFDerivAt
  have hp (i : Fin 3) : HasFDerivAt (fun y : E => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hT := ((tw_smooth' c s hx).differentiableAt (by simp)).hasFDerivAt
  have hc (i : Fin 3) : HasFDerivAt (fun y => tw c s y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (tw c s) x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hT
  refine ⟨?_, ?_, ?_⟩
  · have h := (hc 0).unique ((ht.cos.mul (hp 0)).sub (ht.sin.mul (hp 1)))
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) h
    simp at h
    rw [h]; simp only [l, C, Z]; ring
  · have h := (hc 1).unique ((ht.sin.mul (hp 0)).add (ht.cos.mul (hp 1)))
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) h
    simp at h
    rw [h]; simp only [l, C, Z]; ring
  · exact congrArg (fun L : E →L[ℝ] ℝ => L v) ((hc 2).unique (hp 2))

theorem tw_det (c s : ℝ) {x : E} (hx : x ≠ 0) : LinearMap.det (fderiv ℝ (tw c s) x).toLinearMap = 1 := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have he (i j : Fin 3) : LinearMap.toMatrix b b (fderiv ℝ (tw c s) x).toLinearMap i j =
      fderiv ℝ (tw c s) x (EuclideanSpace.single j 1) i := by
    rw [LinearMap.toMatrix_apply]; simp [hb]
  have hd := tw_deriv c s hx
  have hr := th_rot c s hx
  have hv : (!₂[-x 1, x 0, 0] : E) = (-x 1) • EuclideanSpace.single 0 (1:ℝ) + (x 0) • EuclideanSpace.single 1 (1:ℝ) := by
    apply E_ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hr
  simp only [he, (hd _).1, (hd _).2.1, (hd _).2.2]
  simp
  linear_combination Real.sin_sq_add_cos_sq (th c s x) + (Real.sin (th c s x) ^ 2 + Real.cos (th c s x) ^ 2) * hr

end OMA.KS

/-! ### Twists in the group -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- A sphere permutation from a norm-preserving bijection of space. -/
noncomputable def mk (G H : E → E) (hG : ∀ x, ‖G x‖ = ‖x‖) (hH : ∀ x, ‖H x‖ = ‖x‖) (l : ∀ x, H (G x) = x)
    (r : ∀ x, G (H x) = x) : Equiv.Perm S where
  toFun x := ⟨G x, by rw [mem_sphere_zero_iff_norm, hG, S_norm]⟩
  invFun x := ⟨H x, by rw [mem_sphere_zero_iff_norm, hH, S_norm]⟩
  left_inv x := Subtype.ext (l x)
  right_inv x := Subtype.ext (r x)

theorem R_mk {G H : E → E} (hG : ∀ x, ‖G x‖ = ‖x‖) (hH : ∀ x, ‖H x‖ = ‖x‖) (l : ∀ x, H (G x) = x)
    (r : ∀ x, G (H x) = x) (hs : ∀ c : ℝ, 0 < c → ∀ x, G (c • x) = c • G x) : R (mk G H hG hH l r) = G := by
  funext x
  by_cases hx : x = 0
  · have : G 0 = 0 := by rw [← norm_eq_zero, hG, norm_zero]
    rw [hx, R_zero, this]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [polar hx, R_smul _ hn, hs _ hn, R_coe]; rfl

variable (b : OrthonormalBasis (Fin 3) ℝ E)

/-- Twist about the third vector of an orthonormal basis. -/
noncomputable def T (c s : ℝ) (x : E) : E := b.repr.symm (tw c s (b.repr x))

theorem norm_T (c s : ℝ) (x : E) : ‖T b c s x‖ = ‖x‖ := by
  rw [T, LinearIsometryEquiv.norm_map, norm_tw, LinearIsometryEquiv.norm_map]
theorem T_neg (c s : ℝ) (x : E) : T b c (-s) (T b c s x) = x := by
  simp only [T, LinearIsometryEquiv.apply_symm_apply, tw_neg, LinearIsometryEquiv.symm_apply_apply]
theorem T_neg' (c s : ℝ) (x : E) : T b c s (T b c (-s) x) = x := by
  simpa using T_neg b c (-s) x
theorem T_smul (c s : ℝ) {r : ℝ} (hr : 0 < r) (x : E) : T b c s (r • x) = r • T b c s x := by
  simp only [T, map_smul, tw_smul c s hr]

theorem repr_ne {x : E} (hx : x ≠ 0) : b.repr x ≠ 0 := by
  rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map]; exact norm_ne_zero_iff.mpr hx

theorem T_smooth (c s : ℝ) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun q : ℝ × E => T b c q.1 q.2) (s, x) := by
  unfold T
  refine b.repr.symm.contDiff.contDiffAt.comp (s, x) ?_
  exact ContDiffAt.comp (g := fun q : ℝ × E => tw c q.1 q.2) (f := fun q : ℝ × E => (q.1, b.repr q.2)) (s, x)
    (tw_smooth c s (repr_ne b hx)) (contDiffAt_fst.prodMk (b.repr.contDiff.contDiffAt.comp (s, x) contDiffAt_snd))

theorem T_smooth' (c s : ℝ) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (T b c s) x :=
  ContDiffAt.comp (g := fun q : ℝ × E => T b c q.1 q.2) (f := fun y : E => (s, y)) x (T_smooth b c s hx)
    (contDiffAt_const.prodMk contDiffAt_id)

theorem T_fderiv (c s : ℝ) {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (T b c s) x v = b.repr.symm (fderiv ℝ (tw c s) (b.repr x) (b.repr v)) := by
  have h1 := ((tw_smooth' c s (repr_ne b hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp x (b.repr.toContinuousLinearEquiv.hasFDerivAt (x := x))
  have h3 := (b.repr.symm.toContinuousLinearEquiv.hasFDerivAt (x := tw c s (b.repr x))).comp x h2
  have h4 : fderiv ℝ (T b c s) x = _ := h3.fderiv
  rw [h4]; rfl

theorem T_det (c s : ℝ) {x : E} (hx : x ≠ 0) : LinearMap.det (fderiv ℝ (T b c s) x).toLinearMap = 1 := by
  have h : (fderiv ℝ (T b c s) x).toLinearMap = (b.repr.symm.toLinearEquiv : E →ₗ[ℝ] E) ∘ₗ
      (fderiv ℝ (tw c s) (b.repr x)).toLinearMap ∘ₗ (b.repr.symm.toLinearEquiv.symm : E →ₗ[ℝ] E) := by
    ext1 v; exact T_fderiv b c s hx v
  rw [h, LinearMap.det_conj, tw_det c s (repr_ne b hx)]

/-- The twist as an element of the group. -/
noncomputable def twA (c s : ℝ) : A := ⟨mk (T b c s) (T b c (-s)) (norm_T b c s) (norm_T b c (-s)) (T_neg b c s) (T_neg' b c s), by
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [R_mk (norm_T b c s) (norm_T b c (-s)) (T_neg b c s) (T_neg' b c s) fun r hr => T_smul b c s hr]
    exact fun x hx => (T_smooth' b c s hx).contDiffWithinAt
  · have : R (mk (T b c s) (T b c (-s)) (norm_T b c s) (norm_T b c (-s)) (T_neg b c s) (T_neg' b c s)).symm = T b c (-s) :=
      R_mk (norm_T b c (-s)) (norm_T b c s) (T_neg' b c s) (T_neg b c s) fun r hr => T_smul b c (-s) hr
    rw [this]
    exact fun x hx => (T_smooth' b c (-s) hx).contDiffWithinAt
  · rw [R_mk (norm_T b c s) (norm_T b c (-s)) (T_neg b c s) (T_neg' b c s) fun r hr => T_smul b c s hr]
    exact T_det b c s (S_ne x)⟩

theorem R_twA (c s : ℝ) : R (twA b c s).val = T b c s :=
  R_mk (norm_T b c s) (norm_T b c (-s)) (T_neg b c s) (T_neg' b c s) fun r hr => T_smul b c s hr

theorem repr_two (x : E) : b.repr x 2 = ⟪b 2, x⟫ := b.repr_apply_apply x 2

/-- Outside the polar cap the twist is the identity. -/
theorem T_out {c : ℝ} (hc : c < 1) (s : ℝ) {x : E} (h : ⟪b 2, x⟫ ≤ c * ‖x‖) : T b c s x = x := by
  by_cases hx : x = 0
  · rw [hx, ← norm_eq_zero, norm_T, norm_zero]
  have h1 : th c s (b.repr x) = 0 := by
    rw [th, repr_two, LinearIsometryEquiv.norm_map, chi, Real.smoothTransition.zero_of_nonpos, mul_zero]
    have : ⟪b 2, x⟫ * ‖x‖⁻¹ ≤ c := by
      rw [← div_eq_mul_inv]; exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr h
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h2 : tw c s (b.repr x) = b.repr x := by
    apply E_ext <;> simp [tw0, tw1, tw2, h1]
  rw [T, h2, LinearIsometryEquiv.symm_apply_apply]

theorem T_zero (c : ℝ) (x : E) : T b c 0 x = x := by
  have h1 : th c 0 (b.repr x) = 0 := by simp [th]
  have h2 : tw c 0 (b.repr x) = b.repr x := by
    apply E_ext <;> simp [tw0, tw1, tw2, h1]
  rw [T, h2, LinearIsometryEquiv.symm_apply_apply]

theorem T_height (c s : ℝ) (x : E) : ⟪b 2, T b c s x⟫ = ⟪b 2, x⟫ := by
  rw [← repr_two, ← repr_two, T, LinearIsometryEquiv.apply_symm_apply, tw2]

theorem T_axis (c s : ℝ) : T b c s (b 2) = b 2 := by
  have h2 : tw c s (b.repr (b 2)) = b.repr (b 2) := by
    apply E_ext <;> simp [tw0, tw1, tw2]
  rw [T, h2, LinearIsometryEquiv.symm_apply_apply]

theorem b_ne (i : Fin 3) : b i ≠ 0 := b.orthonormal.ne_zero i

theorem T_axis_deriv {c : ℝ} (hc : c < 1) (s : ℝ) (v : E) :
    b.repr (fderiv ℝ (T b c s) (b 2) v) 0 = Real.cos s * b.repr v 0 - Real.sin s * b.repr v 1 ∧
    b.repr (fderiv ℝ (T b c s) (b 2) v) 1 = Real.sin s * b.repr v 0 + Real.cos s * b.repr v 1 ∧
    b.repr (fderiv ℝ (T b c s) (b 2) v) 2 = b.repr v 2 := by
  rw [T_fderiv b c s (b_ne b 2), LinearIsometryEquiv.apply_symm_apply]
  have h1 : th c s (b.repr (b 2)) = s := by
    rw [th, LinearIsometryEquiv.norm_map, b.orthonormal.1 2, chi, Real.smoothTransition.one_of_one_le, mul_one]
    have : 0 < 1 - c := by linarith
    simp only [OrthonormalBasis.repr_self, PiLp.single_apply, if_true, inv_one, mul_one]
    rw [le_div_iff₀ this]; linarith
  obtain ⟨h3, h4, h5⟩ := tw_deriv c s (repr_ne b (b_ne b 2)) (b.repr v)
  rw [h1] at h3 h4
  refine ⟨?_, ?_, h5⟩
  · rw [h3]; simp
  · rw [h4]; simp

/-- Composing with a one-parameter twist is a continuous perturbation. -/
theorem twist_cont (g : A) (c : ℝ) : Continuous fun s : ℝ => mulA g (twA b c s) := by
  refine family_cont fun s x hx => ?_
  have e : (fun q : ℝ × E => R (mulA g (twA b c q.1)).val q.2) = R g.val ∘ fun q : ℝ × E => T b c q.1 q.2 := by
    funext q
    change R (g.val * (twA b c q.1).val) q.2 = _
    rw [R_mul, R_twA]; rfl
  rw [e]
  refine ContDiffAt.comp (s, x) (g.2.at ?_) (T_smooth b c s hx)
  rw [← norm_ne_zero_iff, norm_T]; exact norm_ne_zero_iff.mpr hx

theorem exists_basis (z : S) : ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 2 = z := by
  have h : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => (z : E)) := by
    refine ⟨fun i => S_norm z, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 2 rfl⟩

end OMA.KS

/-! ### Avoiding finitely many rotation traces -/

namespace OMA.KS
open Set Filter Topology Polynomial
open scoped ContDiff RealInnerProductSpace

/-- Chebyshev-like polynomials: coefficients of powers of a map with `T² = τ T - 1`. -/
noncomputable def pp : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => X * pp (n+1) - pp n

theorem pp_monic : ∀ n : ℕ, (pp (n+1)).Monic ∧ (pp (n+1)).natDegree = n ∧ (pp n).degree < (n+1 : ℕ)
  | 0 => by
    refine ⟨monic_one, natDegree_one, ?_⟩
    simp [pp]
  | n+1 => by
    obtain ⟨h1, h2, h3⟩ := pp_monic n
    have h4 : (X * pp (n+1)).Monic := monic_X.mul h1
    have h5 : (X * pp (n+1)).natDegree = n+1 := by rw [monic_X.natDegree_mul h1, natDegree_X, h2]; ring
    have h6 : (pp n).degree < (X * pp (n+1)).degree := by rw [degree_eq_natDegree h4.ne_zero, h5]; exact h3
    have e : pp (n+1+1) = X * pp (n+1) - pp n := rfl
    refine ⟨e ▸ h4.sub_of_left h6, ?_, ?_⟩
    · rw [e, natDegree_sub_eq_left_of_natDegree_lt, h5]
      by_cases h0 : pp n = 0
      · rw [h0, h5]; simp
      · exact natDegree_lt_natDegree h0 h6
    · rw [degree_eq_natDegree h1.ne_zero, h2]; exact_mod_cast (by omega : n < n+1+1)

/-- If `T² w = τ T w - w` and `T^m w = w ≠ 0`, then `τ` is in a fixed finite set. -/
theorem trace_finite {m : ℕ} (hm : 0 < m) : ∃ C : Set ℝ, C.Finite ∧ ∀ (T : E →L[ℝ] E) (w : E) (τ : ℝ), w ≠ 0 →
    T (T w) = τ • T w - w → (T^[m]) w = w → τ ∈ C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨{x | (pp (k+1)).IsRoot x} ∪ {2, -2}, (finite_setOf_isRoot (pp_monic k).1.ne_zero).union (by simp), ?_⟩
  intro T w τ hw hT hk
  have hit : ∀ j : ℕ, (T^[j+1]) w = (pp (j+1)).eval τ • T w - (pp j).eval τ • w := by
    intro j
    induction j with
    | zero => simp [pp]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, map_sub, map_smul, map_smul, hT]
      have e : (pp (j+1+1)).eval τ = τ * (pp (j+1)).eval τ - (pp j).eval τ := by simp [pp]
      rw [e]; module
  by_cases hq : (pp (k+1)).eval τ = 0
  · exact Or.inl hq
  right
  rw [Nat.succ_eq_add_one, hit k] at hk
  set q := (pp (k+1)).eval τ
  set r := (pp k).eval τ
  have h1 : T w = ((1 + r)/q) • w := by
    have : q • T w = (1 + r) • w := by rw [add_smul, one_smul]; exact sub_eq_iff_eq_add.mp hk
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hq, one_smul]
  set l := (1 + r)/q
  have h2 : ∀ j : ℕ, (T^[j]) w = l^j • w := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, map_smul, h1, smul_smul, pow_succ]
  have h3 : l^(k+1) = 1 := by
    have : l^(k+1) • w = (1:ℝ) • w := by rw [← h2, one_smul, hit k]; exact hk
    exact smul_left_injective ℝ hw this
  have h4 : l*l - τ*l + 1 = 0 := by
    have : (l*l - τ*l + 1) • w = 0 := by
      have h5 := hT
      rw [h1, map_smul, h1] at h5
      rw [add_smul, sub_smul, one_smul, mul_smul, mul_smul, h5]; abel
    exact (smul_eq_zero.mp this).resolve_right hw
  have h5 : |l| = 1 := by
    have := congrArg abs h3
    rw [abs_pow, abs_one] at this
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg l) (by omega)).mp this
  rcases (abs_eq zero_le_one).mp h5 with h | h <;> rw [h] at h4
  · left; linarith
  · right; rw [mem_singleton_iff]; linarith

theorem trig_avoid {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) {C : Set ℝ} (hC : C.Finite) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), α * Real.cos s + β * Real.sin s ∉ C := by
  have h1 : ∀ c : ℝ, ∀ᶠ s in 𝓝[≠] (0:ℝ), α * Real.cos s + β * Real.sin s ≠ c := by
    intro c
    have ha : AnalyticAt ℝ (fun s => α * Real.cos s + β * Real.sin s - c) 0 := by
      have h1 := Real.analyticAt_cos (x := 0)
      have h2 := Real.analyticAt_sin (x := 0)
      fun_prop
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h0
      set t := min ε 1 / 2 with ht
      have t0 : 0 < t := by positivity
      have t1 : t < ε := by have := min_le_left ε 1; linarith
      have t2 : t ≤ 1 := by have := min_le_right ε 1; linarith
      have e1 := hb (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos t0])
      have e2 := hb (y := -t) (by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos t0])
      have e3 := hb (y := 0) (by simpa using hε)
      rw [Real.cos_neg, Real.sin_neg] at e2
      rw [Real.cos_zero, Real.sin_zero] at e3
      have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_gt_three])
      have hβ : β = 0 := by
        have : β * Real.sin t = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hs.ne'
      have hα : α = 0 := by
        have : α * (Real.cos t - 1) = 0 := by rw [hβ] at e1; linarith
        refine (mul_eq_zero.mp this).resolve_right fun h7 => ?_
        have := Real.sin_sq_add_cos_sq t
        have h8 : Real.cos t = 1 := by linarith
        rw [h8] at this
        nlinarith
      exact h.elim (· hα) (· hβ)
    · exact h0.mono fun s hs h2 => hs (by rw [h2, sub_self])
  have h2 := (hC.eventually_all (l := 𝓝[≠] (0:ℝ)) (p := fun c s => α * Real.cos s + β * Real.sin s ≠ c)).mpr fun c _ => h1 c
  exact h2.mono fun s hs hm => hs _ hm rfl

variable (b : OrthonormalBasis (Fin 3) ℝ E)

theorem coord (v : E) : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 + b.repr v 2 • b 2 := by
  conv_lhs => rw [← b.sum_repr v, Fin.sum_univ_three]

/-- A determinant-one map fixing the axis, composed with small rotations about the axis, has no periodic tangent vector. -/
theorem rot_avoid {L : E →L[ℝ] E} (hz : L (b 2) = b 2) (hp : ∀ v, ⟪b 2, L v⟫ = ⟪b 2, v⟫)
    (hd : LinearMap.det L.toLinearMap = 1) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ Q : E →L[ℝ] E, (∀ v, b.repr (Q v) 0 = Real.cos s * b.repr v 0 - Real.sin s * b.repr v 1 ∧
      b.repr (Q v) 1 = Real.sin s * b.repr v 0 + Real.cos s * b.repr v 1 ∧ b.repr (Q v) 2 = b.repr v 2) →
      ∀ w, ⟪b 2, w⟫ = 0 → ((L.comp Q)^[m]) w = w → w = 0 := by
  obtain ⟨C, hC, hCw⟩ := trace_finite hm
  set a := b.repr (L (b 0)) 0 with ha
  set e := b.repr (L (b 1)) 0 with he
  set c := b.repr (L (b 0)) 1 with hc
  set d := b.repr (L (b 1)) 1 with hdd
  have hL (v : E) : b.repr (L v) 0 = a * b.repr v 0 + e * b.repr v 1 ∧ b.repr (L v) 1 = c * b.repr v 0 + d * b.repr v 1 ∧
      b.repr (L v) 2 = b.repr v 2 := by
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [coord b v]
      simp [hz, ← ha, ← he]; ring
    · conv_lhs => rw [coord b v]
      simp [hz, ← hc, ← hdd]; ring
    · rw [repr_two, repr_two, hp]
  have hdet : a * d - e * c = 1 := by
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_three] at hd
    have h1 (i j : Fin 3) : LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap i j = b.repr (L (b j)) i := by
      rw [LinearMap.toMatrix_apply]; simp
    simp only [h1, hz, (hL _).2.2] at hd
    simp [← ha, ← he, ← hc, ← hdd] at hd
    linarith
  have hne : a + d ≠ 0 ∨ e - c ≠ 0 := by
    by_contra! h
    have h1 : d = -a := by linarith [h.1]
    have h2 : c = e := by linarith [h.2]
    rw [h1, h2] at hdet
    nlinarith [sq_nonneg a, sq_nonneg e]
  filter_upwards [trig_avoid hne hC] with s hs Q hQ w hw hper
  by_contra hw0
  refine hs (hCw (L.comp Q) w _ hw0 ?_ hper)
  have hw2 : b.repr w 2 = 0 := by rw [repr_two, hw]
  have hsc := Real.sin_sq_add_cos_sq s
  apply b.repr.injective
  have h0 (v : E) := (hL (Q v)).1
  have h1 (v : E) := (hL (Q v)).2.1
  have h2 (v : E) := (hL (Q v)).2.2
  apply E_ext
  · simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, h0, h1,
      (hQ _).1, (hQ _).2.1]
    linear_combination (-(b.repr w 0) * (Real.sin s ^ 2 + Real.cos s ^ 2)) * hdet - b.repr w 0 * hsc
  · simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, h0, h1,
      (hQ _).1, (hQ _).2.1]
    linear_combination (-(b.repr w 1) * (Real.sin s ^ 2 + Real.cos s ^ 2)) * hdet - b.repr w 1 * hsc
  · simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, h2,
      (hQ _).2.2, hw2]
    ring

end OMA.KS

/-! ### Points whose period is a proper divisor -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- Every iterate below `n` has only nondegenerate fixed points. -/
def Q (n : ℕ) : Set A := {g | ∀ j ∈ Iio n, 0 < j → g ∈ N j}
/-- Points whose period is a proper divisor of `n`. -/
def Z (n : ℕ) (g : A) : Set S := {x | ∃ j ∈ Iio n, 0 < j ∧ j ∣ n ∧ (g.val ^ j) x = x}

theorem Q_open (n : ℕ) : IsOpen (Q n) := by
  have : Q n = ⋂ j ∈ Iio n, {g | 0 < j → g ∈ N j} := by ext g; simp [Q]
  rw [this]
  refine (finite_Iio n).isOpen_biInter fun j _ => ?_
  by_cases hj : 0 < j
  · simpa [hj] using N_open j
  · simp [hj]

theorem Z_finite {n : ℕ} {g : A} (hg : g ∈ Q n) : (Z n g).Finite := by
  refine ((finite_Iio n).biUnion (t := fun j => {x | 0 < j ∧ (g.val ^ j) x = x}) fun j hj => ?_).subset ?_
  · by_cases h0 : 0 < j
    · simpa [h0] using N_finite (hg j hj h0)
    · simp [h0]
  · rintro x ⟨j, hj, h0, -, hx⟩
    exact mem_iUnion₂.mpr ⟨j, hj, h0, hx⟩

theorem Z_inv {n : ℕ} {g : A} {x : S} (hx : x ∈ Z n g) (i : ℕ) : (g.val ^ i) x ∈ Z n g := by
  obtain ⟨j, hj, h0, hd, h⟩ := hx
  refine ⟨j, hj, h0, hd, ?_⟩
  rw [← Equiv.Perm.mul_apply, pow_mul_comm, Equiv.Perm.mul_apply, h]

theorem agree {n : ℕ} {g g' : A} (h : ∀ y ∈ Z n g, g'.val y = g.val y) {x : S} (hx : x ∈ Z n g) (i : ℕ) :
    (g'.val ^ i) x = (g.val ^ i) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h _ (Z_inv hx i)]

theorem Z_stable {n : ℕ} {g : A} (hg : g ∈ Q n) :
    ∀ᶠ g' in 𝓝 g, (∀ y ∈ Z n g, g'.val y = g.val y) → Z n g' = Z n g := by
  have h1 : ∀ᶠ g' in 𝓝 g, ∀ j ∈ Iio n, 0 < j ∧ j ∣ n → ∀ x ∈ (univ : Set S),
      (∀ y ∈ Z n g, g'.val y = g.val y) → (g'.val ^ j) x = x → x ∈ Z n g := by
    refine ((finite_Iio n).eventually_all).mpr fun j hj => ?_
    by_cases h0 : 0 < j ∧ j ∣ n
    swap
    · exact Eventually.of_forall fun g' h => absurd h h0
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := g) (K := (univ : Set S))
      (P := fun g' x => (∀ y ∈ Z n g, g'.val y = g.val y) → (g'.val ^ j) x = x → x ∈ Z n g) (fun x _ => by
        by_cases hx : (g.val ^ j) x = x
        · obtain ⟨V, hV, B, hB, h⟩ := unique_near hx (hg j hj h0.1 x (mem_univ x) hx)
          have hxZ : x ∈ Z n g := ⟨j, hj, h0.1, h0.2, hx⟩
          filter_upwards [prod_mem_nhds hV hB] with q hq ha hf
          rw [h q.1 hq.1 q.2 hq.2 x (mem_of_mem_nhds hB) hf ((agree ha hxZ j).trans hx)]
          exact hxZ
        · have h1 : ∀ᶠ q : A × S in 𝓝 (g, x), (q.1.val ^ j) q.2 ≠ q.2 :=
            (isOpen_ne_fun (cont_pow j) continuous_snd).mem_nhds hx
          exact h1.mono fun q hq _ h2 => absurd h2 hq)
    exact this.mono fun g' h _ => h
  filter_upwards [h1] with g' h ha
  ext x
  constructor
  · rintro ⟨j, hj, h0, hd, hx⟩
    exact h j hj ⟨h0, hd⟩ x (mem_univ x) ha hx
  · intro hx
    obtain ⟨j, hj, h0, hd, hf⟩ := hx
    exact ⟨j, hj, h0, hd, (agree ha ⟨j, hj, h0, hd, hf⟩ j).trans hf⟩

theorem D_iter {p : Equiv.Perm S} (hp : Good p) {z : S} (hz : p z = z) (m : ℕ) :
    (p ^ m) z = z ∧ ∀ v, D (p ^ m) z v = ((D p z)^[m]) v := by
  induction m with
  | zero => exact ⟨rfl, fun v => by rw [pow_zero, D_one]; rfl⟩
  | succ m ih =>
    refine ⟨by rw [pow_succ', Equiv.Perm.mul_apply, ih.1, hz], fun v => ?_⟩
    rw [pow_succ', hp.D_mul (hp.pow m) (S_ne z), ContinuousLinearMap.comp_apply, R_coe, ih.1, ih.2,
      Function.iterate_succ_apply']

theorem D_tw_out (b : OrthonormalBasis (Fin 3) ℝ E) {c : ℝ} (hc : c < 1) (s : ℝ) {y : S} (h : ⟪b 2, (y : E)⟫ < c) :
    D (twA b c s).val y = ContinuousLinearMap.id ℝ E := by
  have h1 : ∀ᶠ x : E in 𝓝 (y : E), R (twA b c s).val x = x := by
    have h2 : IsOpen {x : E | ⟪b 2, x⟫ < c * ‖x‖} := isOpen_lt (by fun_prop) (by fun_prop)
    filter_upwards [h2.mem_nhds (by simpa [S_norm] using h)] with x hx
    rw [R_twA, T_out b hc s (le_of_lt hx)]
  rw [D, EventuallyEq.fderiv_eq (f := id) h1, fderiv_id]

/-- One bad periodic point can be made nondegenerate without moving the periodic points. -/
theorem fix_one {n : ℕ} {g : A} (hg : g ∈ Q n) {W : Set A} (hW : W ∈ 𝓝 g) {z : S} (hz : z ∈ Z n g) :
    ∃ g' ∈ Q n ∩ W, Z n g' = Z n g ∧ Nice n g' z ∧ ∀ y ∈ Z n g, Nice n g y → Nice n g' y := by
  obtain ⟨b, hb⟩ := exists_basis z
  obtain ⟨c, hc1, hcZ⟩ : ∃ c < (1:ℝ), ∀ y ∈ Z n g, y ≠ z → ⟪b 2, (y : E)⟫ < c := by
    have h : ∀ᶠ c in 𝓝[<] (1:ℝ), ∀ y ∈ Z n g, y ≠ z → ⟪b 2, (y : E)⟫ < c := by
      refine (Z_finite hg).eventually_all.mpr fun y _ => ?_
      by_cases hy : y = z
      · exact Eventually.of_forall fun c h => absurd hy h
      · have : ⟪b 2, (y : E)⟫ < 1 := by
          rw [hb]
          exact inner_lt_one_iff_real_of_norm_eq_one (S_norm z) (S_norm y) |>.mpr fun h => hy (Subtype.ext h.symm)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds this)] with c hc _ using hc
    obtain ⟨c, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨c, h2, h1⟩
  let G : ℝ → A := fun s => mulA g (twA b c s)
  have hG0 : G 0 = g := by
    apply Subtype.ext
    apply R_ext
    intro x
    change R (g.val * (twA b c 0).val) x = _
    rw [R_mul, R_twA, T_zero]
  have hGt : Tendsto G (𝓝[≠] 0) (𝓝 g) := by
    have := (twist_cont b g c).tendsto 0
    change Tendsto G (𝓝 0) (𝓝 (G 0)) at this
    rw [hG0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have htw (s : ℝ) (y : S) (hy : y ∈ Z n g) : (twA b c s).val y = y := by
    apply Subtype.ext
    rw [← R_coe, R_twA]
    by_cases h : y = z
    · rw [h, ← hb, T_axis]
    · exact T_out b hc1 s (by rw [S_norm, mul_one]; exact (hcZ y hy h).le)
  have hag (s : ℝ) : ∀ y ∈ Z n g, (G s).val y = g.val y := fun y hy => by
    change g.val ((twA b c s).val y) = _
    rw [htw s y hy]
  -- the least period of z
  set d := Function.minimalPeriod g.val z with hd
  obtain ⟨j, hj, hj0, hjn, hjz⟩ := id hz
  have hper {i : ℕ} : Function.IsPeriodicPt g.val i z ↔ (g.val ^ i) z = z := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
  have hdj : d ∣ j := (hper.mpr hjz).minimalPeriod_dvd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdj hj0
  have hdz : (g.val ^ d) z = z := hper.mp (Function.isPeriodicPt_minimalPeriod _ _)
  have hlt (i : ℕ) (h0 : 0 < i) (h1 : i < d) : (g.val ^ i) z ≠ z := fun h =>
    absurd ((hper.mpr h).minimalPeriod_le h0) (not_le.mpr h1)
  obtain ⟨m, hm⟩ := hdj.trans hjn
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le j) hj
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm; omega
  have hD1 (s : ℝ) (i : ℕ) (hi : i + 1 ≤ d) :
      D ((G s).val ^ (i+1)) z = (D (g.val ^ (i+1)) z).comp (D (twA b c s).val z) := by
    induction i with
    | zero =>
      rw [zero_add, pow_one, pow_one]
      change D (g.val * (twA b c s).val) z = _
      rw [g.2.D_mul (twA b c s).2 (S_ne z), R_coe, htw s z hz]
    | succ i ih =>
      have hy := Z_inv hz (i+1)
      have hne := hlt (i+1) (by omega) (by omega)
      rw [pow_succ' _ (i+1), pow_succ' _ (i+1), (G s).2.D_mul ((G s).2.pow _) (S_ne z), g.2.D_mul (g.2.pow _) (S_ne z),
        ih (by omega), R_coe, R_coe, agree (hag s) hz]
      have h1 : D (G s).val ((g.val ^ (i+1)) z) = D g.val ((g.val ^ (i+1)) z) := by
        change D (g.val * (twA b c s).val) _ = _
        rw [g.2.D_mul (twA b c s).2 (S_ne _), R_coe, htw s _ hy, D_tw_out b hc1 s (hcZ _ hy hne), ContinuousLinearMap.comp_id]
      rw [h1]; rfl
  have hav := rot_avoid b (L := D (g.val ^ d) z)
    (by rw [hb, (g.2.pow d).D_self (S_ne z), R_coe, hdz]) (fun v => by rw [hb, D_perp hdz]) ((g.2.pow d).2.2 z) hm0
  have e1 : ∀ᶠ s in 𝓝[≠] (0:ℝ), G s ∈ Q n ∩ W := hGt ((Filter.inter_mem ((Q_open n).mem_nhds hg) hW))
  have e2 : ∀ᶠ s in 𝓝[≠] (0:ℝ), Z n (G s) = Z n g := (hGt.eventually (Z_stable hg)).mono fun s h => h (hag s)
  have e3 : ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ y ∈ Z n g, Nice n g y → Nice n (G s) y := by
    refine (Z_finite hg).eventually_all.mpr fun y _ => ?_
    by_cases hy : Nice n g y
    · have h1 : Tendsto (fun s => (G s, y)) (𝓝[≠] 0) (𝓝 (g, y)) := hGt.prodMk_nhds tendsto_const_nhds
      exact (h1.eventually (nice_open hy)).mono fun s h _ => h
    · exact Eventually.of_forall fun s h => absurd h hy
  obtain ⟨s, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3.and hav))).exists
  refine ⟨G s, h1, h2, ?_, h3⟩
  intro hfix
  rw [nd_iff hfix]
  intro v hv hDv
  have hGd : ((G s).val ^ d) z = z := (agree (hag s) hz d).trans hdz
  refine h4 (D (twA b c s).val z) (fun v => ?_) v (by rw [hb]; exact hv) ?_
  · have := T_axis_deriv b hc1 s v
    rw [hb] at this
    rw [D, R_twA]; exact this
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
    have h5 := hD1 s i (by omega)
    rw [← Nat.succ_eq_add_one, ← hi] at h5
    rw [← h5, ← (D_iter ((G s).2.pow d) hGd m).2, ← pow_mul, ← hm]
    exact hDv

theorem fix_all {n : ℕ} {f : A} (hf : f ∈ Q n) {W : Set A} (hW : IsOpen W) (hfW : f ∈ W) :
    ∃ g ∈ Q n ∩ W, ∀ x ∈ Z n g, Nice n g x := by
  classical
  have h : ∀ Y : Finset S, (Y : Set S) ⊆ Z n f → ∃ g ∈ Q n ∩ W, Z n g = Z n f ∧ ∀ y ∈ Y, Nice n g y := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => exact fun _ => ⟨f, ⟨hf, hfW⟩, rfl, by simp⟩
    | insert a Y _ ih =>
      intro hY
      rw [Finset.coe_insert, insert_subset_iff] at hY
      obtain ⟨g, hg, hZ, hN⟩ := ih hY.2
      obtain ⟨g', h1, h2, h3, h4⟩ := fix_one hg.1 (hW.mem_nhds hg.2) (z := a) (hZ ▸ hY.1)
      refine ⟨g', h1, h2.trans hZ, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h3
      · exact h4 y (hZ ▸ hY.2 hy) (hN y hy)
  obtain ⟨g, hg, hZ, hN⟩ := h (Z_finite hf).toFinset (by simp)
  exact ⟨g, hg, fun x hx => hN x (by rw [hZ] at hx; simpa using hx)⟩

end OMA.KS

/-! ### Inverse functions and tilted frames -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

theorem Good.D_symm {p : Equiv.Perm S} (hp : Good p) (x : S) :
    (D p.symm (p x)).comp (D p x) = ContinuousLinearMap.id ℝ E := by
  have h1 : HasFDerivAt (R p.symm) (D p.symm (p x)) (R p x) := by
    rw [R_coe]; exact ((hp.symm_at (S_ne (p x))).differentiableAt (by simp)).hasFDerivAt
  have h2 := h1.comp (x : E) (hp.has (S_ne x))
  have e : R p.symm ∘ R p = id := funext (R_symm p)
  rw [e] at h2
  exact h2.unique (hasFDerivAt_id _)

theorem Good.symm {p : Equiv.Perm S} (hp : Good p) : Good p.symm := by
  refine ⟨hp.2.1, hp.1, fun x => ?_⟩
  have h := congrArg (fun L : E →L[ℝ] E => LinearMap.det L.toLinearMap) (hp.D_symm (p.symm x))
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Equiv.apply_symm_apply] at h
  rw [show LinearMap.det (D p (p.symm x)).toLinearMap = 1 from hp.2.2 _, mul_one] at h
  exact h.trans LinearMap.det_id

theorem local_inverse {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] {X : H → H} {a : H}
    (hX : ContDiffAt ℝ ∞ X a) (hi : ∀ v, fderiv ℝ X a v = 0 → v = 0) :
    ∃ ψ : H → H, (∀ᶠ q in 𝓝 a, ψ (X q) = q) ∧ ∀ᶠ y in 𝓝 (X a), DifferentiableAt ℝ ψ y := by
  have : CompleteSpace H := FiniteDimensional.complete ℝ H
  let e : H ≃L[ℝ] H := (LinearEquiv.ofInjectiveEndo (fderiv ℝ X a).toLinearMap
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hi))).toContinuousLinearEquiv
  have he : (e : H →L[ℝ] H) = fderiv ℝ X a := by ext v; rfl
  have hd : HasFDerivAt X (e : H →L[ℝ] H) a := by rw [he]; exact (hX.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hX.localInverse hd (by simp), ?_, ?_⟩
  · exact (hX.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
  · have h := hX.to_localInverse hd (by simp)
    exact ((h.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)

theorem T_sderiv (b : OrthonormalBasis (Fin 3) ℝ E) (c : ℝ) (x : E) :
    HasDerivAt (fun s => T b c s x)
      (chi c (b.repr x 2 * ‖x‖⁻¹) • (-(b.repr x 1) • b 0 + b.repr x 0 • b 1)) 0 := by
  set k := chi c (b.repr x 2 * ‖x‖⁻¹) with hk
  have hth (s : ℝ) : th c s (b.repr x) = s * k := by rw [th, LinearIsometryEquiv.norm_map]
  have h1 : HasDerivAt (fun s => tw c s (b.repr x)) !₂[-k * b.repr x 1, k * b.repr x 0, 0] 0 := by
    have hs : HasStrictDerivAt (fun s : ℝ => s * k) k 0 := by simpa using (hasStrictDerivAt_id (0:ℝ)).mul_const k
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hasStrictFDerivAt_euclidean.mpr fun i => ?_).hasFDerivAt
    rw [hasStrictFDerivAt_iff_hasStrictDerivAt]
    fin_cases i
    · have h := (hs.cos.mul_const (b.repr x 0)).sub (hs.sin.mul_const (b.repr x 1))
      refine (show HasStrictDerivAt (fun s => tw c s (b.repr x) 0) _ 0 from ?_)
      simp only [tw0, hth]
      exact h.congr_deriv (by simp)
    · have h := (hs.sin.mul_const (b.repr x 0)).add (hs.cos.mul_const (b.repr x 1))
      refine (show HasStrictDerivAt (fun s => tw c s (b.repr x) 1) _ 0 from ?_)
      simp only [tw1, hth]
      exact h.congr_deriv (by simp)
    · exact (show HasStrictDerivAt (fun s => tw c s (b.repr x) 2) _ 0 from hasStrictDerivAt_const (0:ℝ) (b.repr x 2)).congr_deriv (by simp)
  have h2 := b.repr.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0:ℝ) h1
  refine (show HasDerivAt (fun s => T b c s x) _ 0 from h2).congr_deriv ?_
  apply b.repr.injective
  apply E_ext <;> simp

theorem basis_of {v : Fin 3 → E} (h : Orthonormal ℝ v) : ∃ b : OrthonormalBasis (Fin 3) ℝ E, ∀ i, b i = v i := by
  have h' : Orthonormal ℝ ((univ : Set (Fin 3)).domRestrict v) := h.comp _ Subtype.val_injective
  obtain ⟨b, hb⟩ := h'.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, fun i => hb i (mem_univ i)⟩

/-- Two frames whose axes are tilted by a small angle from a given point, in perpendicular directions. -/
theorem tilted (b : OrthonormalBasis (Fin 3) ℝ E) (α : ℝ) : ∃ b₁ b₂ : OrthonormalBasis (Fin 3) ℝ E,
    b₁ 0 = Real.cos α • b 0 - Real.sin α • b 2 ∧ b₁ 1 = b 1 ∧ b₁ 2 = Real.sin α • b 0 + Real.cos α • b 2 ∧
    b₂ 0 = b 0 ∧ b₂ 1 = Real.cos α • b 1 - Real.sin α • b 2 ∧ b₂ 2 = Real.sin α • b 1 + Real.cos α • b 2 := by
  have hsc := Real.sin_sq_add_cos_sq α
  have hb (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then (1:ℝ) else 0 := b.inner_eq_ite i j
  have h1 : Orthonormal ℝ ![Real.cos α • b 0 - Real.sin α • b 2, b 1, Real.sin α • b 0 + Real.cos α • b 2] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hb,
        -inner_self_eq_norm_sq_to_K] <;> nlinarith
  have h2 : Orthonormal ℝ ![b 0, Real.cos α • b 1 - Real.sin α • b 2, Real.sin α • b 1 + Real.cos α • b 2] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hb,
        -inner_self_eq_norm_sq_to_K] <;> nlinarith
  obtain ⟨b₁, h1'⟩ := basis_of h1
  obtain ⟨b₂, h2'⟩ := basis_of h2
  exact ⟨b₁, b₂, h1' 0, h1' 1, h1' 2, h2' 0, h2' 1, h2' 2⟩

end OMA.KS

/-! ### Parametric transversality -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- Parametric transversality in equal dimensions: for almost every small parameter `s`, the graph of `Θ s`
has no tangency with the graph of `h` near `x₀`. -/
theorem sard_param {Θ : E → E → E} {x₀ : E} (hΘ : ContDiffAt ℝ ∞ (fun q : E × E => Θ q.1 q.2) (0, x₀))
    (hi : ∀ v, fderiv ℝ (fun s => Θ s x₀) 0 v = 0 → v = 0) : ∃ δ > 0, ∀ h : E → E,
      MeasureTheory.volume {s : E | ‖s‖ < δ ∧ ∃ x, ‖x - x₀‖ < δ ∧ Θ s x = h x ∧ DifferentiableAt ℝ h x ∧
        ∃ v ≠ 0, fderiv ℝ (Θ s) x v = fderiv ℝ h x v} = 0 := by
  set X : E × E → E × E := fun q => (Θ q.1 q.2, q.2) with hX
  have hXs : ContDiffAt ℝ ∞ X (0, x₀) := hΘ.prodMk contDiffAt_snd
  have hinj : ∀ v, fderiv ℝ X (0, x₀) v = 0 → v = 0 := by
    intro v hv
    have h1 := (hΘ.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt X ((fderiv ℝ (fun q : E × E => Θ q.1 q.2) (0, x₀)).prod (ContinuousLinearMap.snd ℝ E E)) (0, x₀) :=
      h1.prodMk hasFDerivAt_snd
    rw [h2.fderiv, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    obtain ⟨h3, h4⟩ := hv
    have h4 : v.2 = 0 := h4
    have h5 : HasFDerivAt (fun s : E => Θ s x₀) ((fderiv ℝ (fun q : E × E => Θ q.1 q.2) (0, x₀)).comp
        (ContinuousLinearMap.inl ℝ E E)) 0 :=
      HasFDerivAt.comp (g := fun q : E × E => Θ q.1 q.2) (f := fun s : E => (s, x₀)) 0 h1 (hasFDerivAt_prodMk_left 0 x₀)
    have h6 : v = (v.1, 0) := Prod.ext rfl h4
    have h7 : v.1 = 0 := hi v.1 (by rw [h5.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ← h6]; exact h3)
    rw [h6, h7]; rfl
  obtain ⟨ψ, hψ, hd⟩ := local_inverse hXs hinj
  have hd' := hXs.continuousAt.eventually hd
  have hΘ' : ∀ᶠ q : E × E in 𝓝 (0, x₀), ContDiffAt ℝ 1 (fun q : E × E => Θ q.1 q.2) q :=
    (hΘ.of_le (m := 1) (by simp)).eventually (by simp)
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (hψ.eventually_nhds.and (hd'.and hΘ'))
  refine ⟨δ, hδ, fun h => ?_⟩
  set σ : E → E := fun y => (ψ (h y, y)).1 with hσ
  refine MeasureTheory.measure_mono_null (t := σ '' {x | DifferentiableAt ℝ σ x ∧ (fderiv ℝ σ x).det = 0}) ?_
    (MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (fun x hx => hx.1.hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2))
  rintro s ⟨hs, x, hx, he, hh, v, hv0, hv⟩
  obtain ⟨a1, a2, a3⟩ := H (y := (s, x)) (by
    rw [Prod.dist_eq]; exact max_lt (by simpa using hs) (by simpa [dist_eq_norm] using hx))
  have a4 : DifferentiableAt ℝ ψ (h x, x) := by rw [← he]; exact a2
  have b1 : HasFDerivAt σ ((ContinuousLinearMap.fst ℝ E E).comp ((fderiv ℝ ψ (h x, x)).comp
      ((fderiv ℝ h x).prod (ContinuousLinearMap.id ℝ E)))) x :=
    hasFDerivAt_fst.comp x (HasFDerivAt.comp (g := ψ) (f := fun y => (h y, y)) x a4.hasFDerivAt
      (hh.hasFDerivAt.prodMk (hasFDerivAt_id x)))
  have c0 : DifferentiableAt ℝ (Θ s) x :=
    DifferentiableAt.comp (g := fun q : E × E => Θ q.1 q.2) (f := fun y : E => (s, y)) x
      (a3.differentiableAt (by simp)) (by fun_prop)
  have b2 : HasFDerivAt (fun y => (ψ (Θ s y, y)).1) ((ContinuousLinearMap.fst ℝ E E).comp ((fderiv ℝ ψ (h x, x)).comp
      ((fderiv ℝ (Θ s) x).prod (ContinuousLinearMap.id ℝ E)))) x :=
    hasFDerivAt_fst.comp x (HasFDerivAt.comp (g := ψ) (f := fun y => (Θ s y, y)) x (by rw [he]; exact a4.hasFDerivAt)
      (c0.hasFDerivAt.prodMk (hasFDerivAt_id x)))
  have b3 : HasFDerivAt (fun y => (ψ (Θ s y, y)).1) (0 : E →L[ℝ] E) x := by
    refine (hasFDerivAt_const s x).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun y : E => (s, y)) x := by fun_prop
    filter_upwards [hc.eventually a1] with y hy
    exact congrArg Prod.fst hy
  have b4 : fderiv ℝ σ x v = 0 := by
    have := congrArg (fun L : E →L[ℝ] E => L v) (b2.unique b3)
    rw [b1.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] at this ⊢
    rw [← hv]; exact this
  refine ⟨x, ⟨b1.differentiableAt, ?_⟩, ?_⟩
  · by_contra hne
    exact hv0 (det_ne.mp hne v b4)
  · change (ψ (h x, x)).1 = s
    rw [← he]
    exact congrArg Prod.fst a1.self_of_nhds

/-- The derivative only depends on the sphere map near the point. -/
theorem D_congr {p q : Equiv.Perm S} {x : S} {r : ℝ} (hr : 0 < r) (h : ∀ y : S, dist (y : E) x < r → p y = q y) :
    D p x = D q x := by
  have h2 : ∀ᶠ y : E in 𝓝 (x : E), dist (‖y‖⁻¹ • y) (x : E) < r := by
    have hc : ContinuousAt (fun y : E => ‖y‖⁻¹ • y) (x : E) :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr (S_ne x))).smul continuousAt_id
    have := Metric.tendsto_nhds.mp hc r hr
    simpa [S_norm] using this
  have h3 : ∀ᶠ y : E in 𝓝 (x : E), y ≠ 0 := isOpen_ne.mem_nhds (S_ne x)
  refine EventuallyEq.fderiv_eq ?_
  filter_upwards [h2, h3] with y hy hy0
  rw [R_of_ne p hy0, R_of_ne q hy0, h ⟨_, unit_mem hy0⟩ hy]

/-- If points of a disc do not return before time `n`, composing with a map supported in the disc is simple. -/
theorem pow_support {g t : Equiv.Perm S} {U : Set S} {n : ℕ} (hn : 0 < n) (ht : ∀ x, x ∉ U → t x = x)
    (hg : ∀ x ∈ U, ∀ j, 0 < j → j < n → (g ^ j) x ∉ U) {x : S} (hx : x ∈ U) : ((g * t) ^ n) x = (g ^ n * t) x := by
  have htU : t x ∈ U := by
    by_contra h
    exact h ((t.injective (ht _ h)).symm ▸ hx)
  have h : ∀ j, j + 1 ≤ n → ((g * t) ^ (j+1)) x = (g ^ (j+1)) (t x) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), Equiv.Perm.mul_apply, ht _ (hg _ htU (j+1) (by omega) (by omega)),
        pow_succ' g (j+1), Equiv.Perm.mul_apply]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact h j le_rfl

/-- The two-parameter family of twists, with a dilation as third parameter. -/
noncomputable def Th (b₁ b₂ : OrthonormalBasis (Fin 3) ℝ E) (c : ℝ) (s x : E) : E :=
  (1 + s 2) • T b₁ c (s 0) (T b₂ c (s 1) x)

theorem T_ne (b : OrthonormalBasis (Fin 3) ℝ E) (c s : ℝ) {x : E} (hx : x ≠ 0) : T b c s x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_T]; exact norm_ne_zero_iff.mpr hx

theorem TT_smooth (b₁ b₂ : OrthonormalBasis (Fin 3) ℝ E) (c : ℝ) (s : E) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E × E => T b₁ c (q.1 0) (T b₂ c (q.1 1) q.2)) (s, x) := by
  have hp (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : E × E => q.1 i) (s, x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : E →L[ℝ] ℝ).contDiff.contDiffAt.comp (s, x) contDiffAt_fst
  have h1 : ContDiffAt ℝ ∞ (fun q : E × E => T b₂ c (q.1 1) q.2) (s, x) :=
    ContDiffAt.comp (g := fun q : ℝ × E => T b₂ c q.1 q.2) (f := fun q : E × E => (q.1 1, q.2)) (s, x)
      (T_smooth b₂ c _ hx) ((hp 1).prodMk contDiffAt_snd)
  exact ContDiffAt.comp (g := fun q : ℝ × E => T b₁ c q.1 q.2) (f := fun q : E × E => (q.1 0, T b₂ c (q.1 1) q.2)) (s, x)
      (T_smooth b₁ c _ (T_ne b₂ c _ hx)) ((hp 0).prodMk h1)

theorem Th_smooth (b₁ b₂ : OrthonormalBasis (Fin 3) ℝ E) (c : ℝ) (s : E) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E × E => Th b₁ b₂ c q.1 q.2) (s, x) := by
  have hp : ContDiffAt ℝ ∞ (fun q : E × E => q.1 2) (s, x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E →L[ℝ] ℝ).contDiff.contDiffAt.comp (s, x) contDiffAt_fst
  exact (contDiffAt_const.add hp).smul (TT_smooth b₁ b₂ c s hx)

theorem Th_deriv (b b₁ b₂ : OrthonormalBasis (Fin 3) ℝ E) {c α : ℝ} (hα : Real.sin α ≠ 0) (hk : chi c (Real.cos α) ≠ 0)
    (h10 : b₁ 0 = Real.cos α • b 0 - Real.sin α • b 2) (h11 : b₁ 1 = b 1) (h12 : b₁ 2 = Real.sin α • b 0 + Real.cos α • b 2)
    (h20 : b₂ 0 = b 0) (h21 : b₂ 1 = Real.cos α • b 1 - Real.sin α • b 2) (h22 : b₂ 2 = Real.sin α • b 1 + Real.cos α • b 2)
    (v : E) (hv : fderiv ℝ (fun s => Th b₁ b₂ c s (b 2)) 0 v = 0) : v = 0 := by
  have hb (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then (1:ℝ) else 0 := b.inner_eq_ite i j
  have hn : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hdiff : DifferentiableAt ℝ (fun s => Th b₁ b₂ c s (b 2)) 0 := by
    have := (Th_smooth b₁ b₂ c 0 (b_ne b 2)).differentiableAt (by simp)
    exact DifferentiableAt.comp (g := fun q : E × E => Th b₁ b₂ c q.1 q.2) (f := fun s : E => (s, b 2)) 0 this (by fun_prop)
  set L := fderiv ℝ (fun s => Th b₁ b₂ c s (b 2)) 0 with hL
  have line (i : Fin 3) : HasDerivAt (fun t : ℝ => Th b₁ b₂ c (t • EuclideanSpace.single i (1:ℝ)) (b 2))
      (L (EuclideanSpace.single i (1:ℝ))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (EuclideanSpace.single i (1:ℝ) : E)) (EuclideanSpace.single i (1:ℝ)) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const (EuclideanSpace.single i (1:ℝ) : E)
    exact HasFDerivAt.comp_hasDerivAt (0:ℝ) (l := fun s => Th b₁ b₂ c s (b 2))
      (f := fun t : ℝ => t • (EuclideanSpace.single i (1:ℝ) : E)) (by rw [zero_smul]; exact hdiff.hasFDerivAt) h1
  have r1 : b₁.repr (b 2) 2 * ‖b 2‖⁻¹ = Real.cos α := by
    rw [b₁.repr_apply_apply, h12, hn]; simp [inner_add_left, inner_smul_left, hb, -inner_self_eq_norm_sq_to_K]
  have r2 : b₂.repr (b 2) 2 * ‖b 2‖⁻¹ = Real.cos α := by
    rw [b₂.repr_apply_apply, h22, hn]; simp [inner_add_left, inner_smul_left, hb, -inner_self_eq_norm_sq_to_K]
  have l0 : L (EuclideanSpace.single 0 (1:ℝ)) = (-(chi c (Real.cos α) * Real.sin α)) • b 1 := by
    have h := T_sderiv b₁ c (b 2)
    have e : (fun t : ℝ => Th b₁ b₂ c (t • EuclideanSpace.single 0 (1:ℝ)) (b 2)) = fun t => T b₁ c t (b 2) := by
      funext t; simp [Th, T_zero]
    have h2 := line 0
    rw [e] at h2
    rw [h2.unique h, r1, b₁.repr_apply_apply, b₁.repr_apply_apply, h10, h11]
    simp [inner_sub_left, inner_smul_left, hb, -inner_self_eq_norm_sq_to_K, smul_smul]
  have l1 : L (EuclideanSpace.single 1 (1:ℝ)) = (chi c (Real.cos α) * Real.sin α) • b 0 := by
    have h := T_sderiv b₂ c (b 2)
    have e : (fun t : ℝ => Th b₁ b₂ c (t • EuclideanSpace.single 1 (1:ℝ)) (b 2)) = fun t => T b₂ c t (b 2) := by
      funext t; simp [Th, T_zero]
    have h2 := line 1
    rw [e] at h2
    rw [h2.unique h, r2, b₂.repr_apply_apply, b₂.repr_apply_apply, h20, h21]
    simp [inner_sub_left, inner_smul_left, hb, -inner_self_eq_norm_sq_to_K, smul_smul]
  have l2 : L (EuclideanSpace.single 2 (1:ℝ)) = b 2 := by
    have e : (fun t : ℝ => Th b₁ b₂ c (t • EuclideanSpace.single 2 (1:ℝ)) (b 2)) = fun t => (1 + t) • b 2 := by
      funext t; simp [Th, T_zero]
    have h2 := line 2
    rw [e] at h2
    have h3 : HasDerivAt (fun t : ℝ => (1 + t) • b 2) ((1:ℝ) • b 2) 0 := ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const (b 2)
    rw [h2.unique h3, one_smul]
  have hvs : v = v 0 • EuclideanSpace.single 0 (1:ℝ) + v 1 • EuclideanSpace.single 1 (1:ℝ) + v 2 • EuclideanSpace.single 2 (1:ℝ) := by
    apply E_ext <;> simp
  rw [hvs, map_add, map_add, map_smul, map_smul, map_smul, l0, l1, l2] at hv
  have g0 := congrArg (fun w => ⟪b 0, w⟫) hv
  have g1 := congrArg (fun w => ⟪b 1, w⟫) hv
  have g2 := congrArg (fun w => ⟪b 2, w⟫) hv
  simp only [inner_add_right, inner_smul_right, hb, inner_zero_right] at g0 g1 g2
  have hkk := mul_ne_zero hk hα
  have v0 : v 0 = 0 := by simpa [hk, hα] using g1
  have v1 : v 1 = 0 := by simpa [hk, hα] using g0
  have v2 : v 2 = 0 := by simpa using g2
  exact E_ext v0 v1 v2

end OMA.KS

/-! ### Local perturbation and conclusion -/

namespace OMA.KS
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

theorem A_ext {f g : A} (h : ∀ x : S, f.val x = g.val x) : f = g := Subtype.ext (Equiv.ext h)

theorem chi_ne {c a : ℝ} (hc : c < 1) (h : c < a) : chi c a ≠ 0 := by
  have : 0 < 2 * (a - c) / (1 - c) := div_pos (by linarith) (by linarith)
  exact (Real.smoothTransition.pos_of_pos this).ne'

/-- The cap of a tilted twist lies in a small disc. -/
theorem cap_near {c : ℝ} {p x₀ : E} {x : S} (hp : ‖p‖ = 1) (h0 : ‖x₀‖ = 1) (h1 : c < ⟪p, x₀⟫) (h2 : c < ⟪p, (x : E)⟫) :
    dist (x : E) x₀ < 2 * √(2 - 2 * c) := by
  have key (y : E) (hy : ‖y‖ = 1) (h : c < ⟪p, y⟫) : dist p y < √(2 - 2 * c) := by
    rw [dist_eq_norm]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [norm_sub_sq_real, hp, hy]; linarith
  have a1 := key x₀ h0 h1
  have a2 := key x (S_norm x) h2
  have := dist_triangle_left (x : E) x₀ p
  linarith

theorem no_return {f : A} {n : ℕ} {x₀ : S} (h : ∀ j, 0 < j → j < n → (f.val ^ j) x₀ ≠ x₀) :
    ∃ r > 0, ∀ᶠ g in 𝓝 f, ∀ x : S, dist (x : E) x₀ < r → ∀ j, 0 < j → j < n → ¬ dist ((g.val ^ j) x : E) x₀ < r := by
  have h1 : ∀ j ∈ Iio n, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ q : A × S in 𝓝 (f, x₀), 0 < j → ρ < dist ((q.1.val ^ j) q.2 : E) x₀ := by
    intro j hj
    by_cases h0 : 0 < j
    swap
    · exact Eventually.of_forall fun ρ => Eventually.of_forall fun q h => absurd h h0
    have hpos : 0 < dist ((f.val ^ j) x₀ : E) x₀ := dist_pos.mpr fun e => h j h0 hj (Subtype.ext e)
    have hc : Continuous fun q : A × S => dist ((q.1.val ^ j) q.2 : E) (x₀ : E) :=
      Continuous.dist (f := fun q : A × S => ((q.1.val ^ j) q.2 : E)) (continuous_subtype_val.comp (cont_pow j)) continuous_const
    have h2 : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < dist ((f.val ^ j) x₀ : E) x₀ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)
    refine h2.mono fun ρ hρ => ?_
    have h3 : ∀ᶠ q : A × S in 𝓝 (f, x₀), ρ < dist ((q.1.val ^ j) q.2 : E) x₀ :=
      (isOpen_lt continuous_const hc).mem_nhds hρ
    exact h3.mono fun q hq _ => hq
  obtain ⟨ρ, h2, hρ⟩ := ((((finite_Iio n).eventually_all).mpr h1).and self_mem_nhdsWithin).exists
  have h3 := ((finite_Iio n).eventually_all).mpr h2
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨pa, ha, pb, hpb, hab⟩ := h3
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.mp hpb
  have hρ' : (0:ℝ) < ρ := hρ
  refine ⟨min r ρ, lt_min hr hρ', ?_⟩
  filter_upwards [ha] with g hg x hx j h0 hj hlt
  have := hab hg (hrb (y := x) (lt_of_lt_of_le hx (min_le_left _ _))) j hj h0
  exact absurd (hlt.trans_le (min_le_right _ _)) (not_lt.mpr this.le)

/-- Local perturbation at a point of least period `n`. -/
theorem local_pert {f : A} {n : ℕ} (hn : 0 < n) {x₀ : S} (hp : ∀ j, 0 < j → j < n → (f.val ^ j) x₀ ≠ x₀) :
    ∃ V ∈ 𝓝 f, ∃ K ∈ 𝓝 x₀, IsCompact K ∧ ∀ g ∈ V, g ∈ closure {g' : A | ∀ x ∈ K, Nice n g' x} := by
  obtain ⟨b, hb⟩ := exists_basis x₀
  obtain ⟨r, hr, hV⟩ := no_return hp
  -- choose the caps
  obtain ⟨c, hc0, hc1, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 2 * √(2 - 2 * c) < r := by
    have h1 : Tendsto (fun c : ℝ => 2 * √(2 - 2 * c)) (𝓝[<] 1) (𝓝 0) := by
      have : ContinuousAt (fun c : ℝ => 2 * √(2 - 2 * c)) 1 := by fun_prop
      have h := this.tendsto
      norm_num at h
      exact h.mono_left nhdsWithin_le_nhds
    have h5 : ∀ᶠ c in 𝓝[<] (1:ℝ), 0 < c := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (zero_lt_one' ℝ))
    obtain ⟨c, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds hr)).and (h5.and self_mem_nhdsWithin)).exists
    exact ⟨c, h3, h4, h2⟩
  set α := Real.arccos ((1 + c) / 2) with hα
  have hcos : Real.cos α = (1 + c) / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hsin : Real.sin α ≠ 0 := by
    intro h
    have := Real.sin_sq_add_cos_sq α
    rw [h, hcos] at this; nlinarith
  have hcα : c < Real.cos α := by rw [hcos]; linarith
  obtain ⟨b₁, b₂, h10, h11, h12, h20, h21, h22⟩ := tilted b α
  have hib (i j : Fin 3) : ⟪b i, b j⟫ = if i = j then (1:ℝ) else 0 := b.inner_eq_ite i j
  have a1 : c < ⟪b₁ 2, (x₀ : E)⟫ := by
    rw [h12, ← hb]; simpa [inner_add_left, inner_smul_left, hib, -inner_self_eq_norm_sq_to_K] using hcα
  have a2 : c < ⟪b₂ 2, (x₀ : E)⟫ := by
    rw [h22, ← hb]; simpa [inner_add_left, inner_smul_left, hib, -inner_self_eq_norm_sq_to_K] using hcα
  have out (b' : OrthonormalBasis (Fin 3) ℝ E) (h : c < ⟪b' 2, (x₀ : E)⟫) (s : ℝ) (x : S) (hx : ¬ dist (x : E) x₀ < r) :
      (twA b' c s).val x = x := by
    apply Subtype.ext
    rw [← R_coe, R_twA]
    refine T_out b' hc1 s ?_
    rw [S_norm, mul_one]
    by_contra hlt
    exact hx ((cap_near (b'.orthonormal.1 2) (S_norm x₀) h (not_le.mp hlt)).trans hcr)
  let τ : E → A := fun s => mulA (twA b₁ c (s 0)) (twA b₂ c (s 1))
  have hτR (s x : E) : R (τ s).val x = T b₁ c (s 0) (T b₂ c (s 1) x) := by
    change R ((twA b₁ c (s 0)).val * (twA b₂ c (s 1)).val) x = _
    rw [R_mul, R_twA, R_twA]
  have hτout (s : E) (x : S) (hx : ¬ dist (x : E) x₀ < r) : (τ s).val x = x := by
    change (twA b₁ c (s 0)).val ((twA b₂ c (s 1)).val x) = x
    rw [out b₂ a2 _ x hx, out b₁ a1 _ x hx]
  have hcont (g : A) : Continuous fun s => mulA g (τ s) := by
    refine family_cont fun s x hx => ?_
    have e : (fun q : E × E => R (mulA g (τ q.1)).val q.2) = R g.val ∘ fun q : E × E => T b₁ c (q.1 0) (T b₂ c (q.1 1) q.2) := by
      funext q
      change R (g.val * (τ q.1).val) q.2 = _
      rw [R_mul, hτR]; rfl
    rw [e]
    exact ContDiffAt.comp (s, x) (g.2.at (T_ne b₁ c _ (T_ne b₂ c _ hx))) (TT_smooth b₁ b₂ c s hx)
  have hτ0 (g : A) : mulA g (τ 0) = g := by
    apply A_ext
    intro x
    change g.val ((τ 0).val x) = g.val x
    congr 1
    apply Subtype.ext
    rw [← R_coe, hτR]; simp [T_zero]
  obtain ⟨δ, hδ, H⟩ := sard_param (Θ := Th b₁ b₂ c) (x₀ := (x₀ : E)) (Th_smooth b₁ b₂ c 0 (S_ne x₀))
    (by rw [← hb]; exact Th_deriv b b₁ b₂ hsin (chi_ne hc1 hcα) h10 h11 h12 h20 h21 h22)
  refine ⟨_, hV, {x : S | dist (x : E) x₀ ≤ min (r/2) (δ/4)}, ?_, ?_, ?_⟩
  · have : IsOpen {x : S | dist (x : E) x₀ < min (r/2) (δ/4)} := isOpen_lt (by fun_prop) continuous_const
    exact mem_of_superset (this.mem_nhds (by simp [hr, hδ])) fun x hx => le_of_lt (show dist (x : E) x₀ < min (r/2) (δ/4) from hx)
  · exact (isClosed_le (by fun_prop) continuous_const).isCompact
  intro g hg
  have hg : ∀ x : S, dist (x : E) x₀ < r → ∀ j, 0 < j → j < n → ¬ dist ((g.val ^ j) x : E) x₀ < r := hg
  rw [mem_closure_iff_nhds]
  intro W hW
  have hW' : ∀ᶠ s in 𝓝 (0:E), mulA g (τ s) ∈ W := by
    have h1 := (hcont g).tendsto 0
    change Tendsto _ _ (𝓝 (mulA g (τ 0))) at h1
    rw [hτ0] at h1
    exact h1.eventually hW
  obtain ⟨η, hη, hηW⟩ := Metric.eventually_nhds_iff.mp hW'
  set m := min η (min (δ/4) (1/2)) with hm
  have hm0 : 0 < m := by positivity
  set p := g.val ^ n with hpdef
  have hpg : Good p := g.2.pow n
  have hnull := H fun x => ‖x‖ • R p.symm x
  obtain ⟨s, hs, hsB⟩ : ∃ s ∈ Metric.ball (0:E) m, s ∉ {s : E | ‖s‖ < δ ∧ ∃ x : E, ‖x - (x₀ : E)‖ < δ ∧
      Th b₁ b₂ c s x = (fun x => ‖x‖ • R p.symm x) x ∧ DifferentiableAt ℝ (fun x => ‖x‖ • R p.symm x) x ∧
        ∃ v ≠ 0, fderiv ℝ (Th b₁ b₂ c s) x v = fderiv ℝ (fun x => ‖x‖ • R p.symm x) x v} := by
    by_contra hcon
    push Not at hcon
    have h1 := MeasureTheory.measure_mono_null hcon hnull
    exact (Metric.measure_ball_pos MeasureTheory.volume (0:E) hm0).ne' h1
  have hs' : ‖s‖ < m := by simpa using hs
  have hsδ : ‖s‖ < δ/4 := hs'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsh : ‖s‖ < 1/2 := hs'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨mulA g (τ s), hηW (by simpa using hs'.trans_le (min_le_left _ _)), ?_⟩
  intro x hx hfix
  have hx : dist (x : E) x₀ ≤ min (r/2) (δ/4) := hx
  have hxr : dist (x : E) x₀ < r := by have := hx.trans (min_le_left _ _); linarith
  have hxδ : dist (x : E) x₀ ≤ δ/4 := hx.trans (min_le_right _ _)
  have hpow (y : S) (hy : dist (y : E) x₀ < r) : ((mulA g (τ s)).val ^ n) y = (p * (τ s).val) y :=
    pow_support (U := {y : S | dist (y : E) x₀ < r}) hn (hτout s) hg hy
  have hDe : D ((mulA g (τ s)).val ^ n) x = (D p (R (τ s).val x)).comp (D (τ s).val x) := by
    rw [← hpg.D_mul (τ s).2 (S_ne x)]
    refine D_congr (sub_pos.mpr hxr) fun y hy => hpow y ?_
    have := dist_triangle (y : E) x x₀
    linarith
  rw [nd_iff hfix]
  intro v hv hDv
  by_contra hv0
  apply hsB
  -- the third parameter is the scale
  have hl : |s 2| < 1/2 := by
    have := PiLp.norm_apply_le s 2
    rw [Real.norm_eq_abs] at this; linarith
  have hlδ : |s 2| < δ/4 := by
    have := PiLp.norm_apply_le s 2
    rw [Real.norm_eq_abs] at this; linarith
  set l := 1 + s 2 with hldef
  have hl0 : 0 < l := by have := neg_abs_le (s 2); linarith
  have hlx : l • (x : E) ≠ 0 := smul_ne_zero hl0.ne' (S_ne x)
  have hnl : ‖l • (x : E)‖ = l := by rw [norm_smul, S_norm, mul_one, Real.norm_of_nonneg hl0.le]
  have hfix' : p ((τ s).val x) = x := (hpow x hxr).symm.trans hfix
  have hsx : p.symm x = (τ s).val x := by rw [Equiv.symm_apply_eq]; exact hfix'.symm
  have hRx : R p.symm x = R (τ s).val x := by rw [R_coe, R_coe, hsx]
  have hsymm := hpg.symm
  have hnorm : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (x : E)) (l • (x : E)) := by
    have h1 := ((hasStrictFDerivAt_norm_sq (l • (x : E))).hasFDerivAt).sqrt (by rw [hnl]; positivity)
    have e : (fun y : E => √(‖y‖ ^ 2)) = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg y)
    rw [e] at h1
    refine h1.congr_fderiv ?_
    ext w
    rw [hnl, Real.sqrt_sq hl0.le]
    simp [inner_smul_left]
    field_simp
  have hh : HasFDerivAt (fun y => ‖y‖ • R p.symm y) (‖l • (x : E)‖ • D p.symm (l • (x : E)) +
      (innerSL ℝ (x : E)).smulRight (R p.symm (l • (x : E)))) (l • (x : E)) := hnorm.smul (hsymm.has hlx)
  have hThe : Th b₁ b₂ c s = fun y => l • R (τ s).val y := by
    funext y; rw [hτR]; rfl
  have hTh : HasFDerivAt (Th b₁ b₂ c s) (l • D (τ s).val (l • (x : E))) (l • (x : E)) := by
    rw [hThe]; exact ((τ s).2.has hlx).const_smul l
  refine ⟨by linarith, l • (x : E), ?_, ?_, hh.differentiableAt, v, hv0, ?_⟩
  · have e : l • (x : E) - x₀ = s 2 • (x : E) + ((x : E) - x₀) := by rw [hldef, add_smul, one_smul]; abel
    have := norm_add_le (s 2 • (x : E)) ((x : E) - x₀)
    rw [← e, norm_smul, S_norm, mul_one, Real.norm_eq_abs, ← dist_eq_norm (x : E)] at this
    linarith
  · change _ = ‖l • (x : E)‖ • R p.symm (l • (x : E))
    rw [hThe, hnl, R_smul _ hl0, hRx]
    change l • R (τ s).val (l • (x : E)) = _
    rw [R_smul _ hl0]
  · rw [hTh.fderiv, hh.fderiv, hnl, (τ s).2.D_smul hl0 (S_ne x), hsymm.D_smul hl0 (S_ne x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hv, zero_smul, add_zero]
    congr 1
    have h1 := hpg.D_symm ((τ s).val x)
    rw [hfix'] at h1
    have h2 := congrArg (fun L : E →L[ℝ] E => L (D (τ s).val x v)) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    rw [hDe, ContinuousLinearMap.comp_apply, R_coe] at hDv
    rw [hDv] at h2
    exact h2.symm

theorem not_Z {n : ℕ} (hn : 0 < n) {g : A} {x : S} (hx : (g.val ^ n) x = x) (hZ : x ∉ Z n g) :
    ∀ j, 0 < j → j < n → (g.val ^ j) x ≠ x := by
  intro j h0 hj h
  have hper {i : ℕ} : Function.IsPeriodicPt g.val i x ↔ (g.val ^ i) x = x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
  have h1 := (hper.mpr h).minimalPeriod_dvd
  refine hZ ⟨Function.minimalPeriod g.val x, lt_of_le_of_lt (Nat.le_of_dvd h0 h1) hj, Nat.pos_of_dvd_of_pos h1 h0,
    (hper.mpr hx).minimalPeriod_dvd, hper.mp (Function.isPeriodicPt_minimalPeriod _ _)⟩

theorem step {n : ℕ} (hn : 0 < n) {W : Set A} (hW : IsOpen W) {f : A} (hf : f ∈ Q n) (hfW : f ∈ W) :
    ∃ g ∈ Q n ∩ W, g ∈ N n := by
  classical
  obtain ⟨g, hg, hZ⟩ := fix_all hf hW hfW
  have h : ∀ x : S, ∃ V ∈ 𝓝 g, ∃ K ∈ 𝓝 x, IsCompact K ∧ ∀ h ∈ V, h ∈ closure {g' : A | ∀ y ∈ K, Nice n g' y} := by
    intro x
    by_cases hx : Nice n g x
    · have h1 := nice_open hx
      rw [nhds_prod_eq, eventually_prod_iff] at h1
      obtain ⟨pa, ha, pb, hpb, hab⟩ := h1
      obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (x := x) hpb
      exact ⟨_, ha, K, hK, hKc, fun h hh => subset_closure fun y hy => hab hh (hKs hy)⟩
    · have hfx : (g.val ^ n) x = x := by
        by_contra h; exact hx fun h' => absurd h' h
      exact local_pert hn (not_Z hn hfx fun h => hx (hZ x h))
  choose V hV K hK hKc hcl using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ => hK x
  set U : Set A := (Q n ∩ W) ∩ ⋂ x ∈ t, interior (V x) with hU
  have hUo : IsOpen U := ((Q_open n).inter hW).inter (isOpen_biInter_finset fun x _ => isOpen_interior)
  have hgU : g ∈ U := ⟨hg, mem_iInter₂.mpr fun x _ => mem_interior_iff_mem_nhds.mpr (hV x)⟩
  have h : ∀ Y : Finset S, Y ⊆ t → ∃ g' ∈ U, ∀ x ∈ Y, ∀ y ∈ K x, Nice n g' y := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => exact fun _ => ⟨g, hgU, by simp⟩
    | insert a Y _ ih =>
      intro hY
      rw [Finset.insert_subset_iff] at hY
      obtain ⟨g', h1, h2⟩ := ih hY.2
      have hO : IsOpen (U ∩ ⋂ x ∈ Y, {g' : A | ∀ y ∈ K x, Nice n g' y}) :=
        hUo.inter (isOpen_biInter_finset fun x _ => nice_on_open (hKc x))
      obtain ⟨g'', h3, h4⟩ := mem_closure_iff.mp (hcl a g' (interior_subset (mem_iInter₂.mp h1.2 a hY.1))) _ hO
        ⟨h1, mem_iInter₂.mpr h2⟩
      refine ⟨g'', h3.1, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h4
      · exact mem_iInter₂.mp h3.2 x hx
  obtain ⟨g', h1, h2⟩ := h t subset_rfl
  refine ⟨g', h1.1, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  exact h2 x hx y hxy

theorem Q_dense (n : ℕ) : Dense (Q n) := by
  induction n with
  | zero => 
    have : Q 0 = univ := eq_univ_of_forall fun g j hj => absurd hj (Nat.not_lt_zero j)
    rw [this]; exact dense_univ
  | succ n ih =>
    rw [dense_iff_inter_open] at ih ⊢
    intro W hW hne
    obtain ⟨f, hfW, hf⟩ := ih W hW hne
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨f, hfW, fun j hj h0 => by have : j < 0 + 1 := hj; omega⟩
    · obtain ⟨g, hg, hN⟩ := step hn hW hf hfW
      refine ⟨g, hg.2, fun j hj h0 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact hg.1 j h h0
      · exact hN

theorem main (q : ℕ) (hq : 0 < q) : Dense (interior {f : A | {x : S | (f.val ^ q) x = x}.Finite}) :=
  by
  have h1 : N q ⊆ interior {f : A | {x : S | (f.val ^ q) x = x}.Finite} :=
    interior_maximal (fun _ hg => N_finite hg) (N_open q)
  exact (Q_dense (q+1)).mono fun g (hg : g ∈ Q (q+1)) => h1 (hg q (Nat.lt_succ_self q) hq)

end OMA.KS

/-- For each `q > 0`, a dense open set of smooth area-preserving sphere maps has finitely many points fixed by the `q`-th iterate. -/
theorem OMA.solution : OMA.R_mo_444173_R1.H3 := OMA.KS.main
