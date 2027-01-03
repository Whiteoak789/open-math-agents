import OMAStatements.S_mo_304034
import Mathlib

-- Assembled verbatim from closed PR-lane R1 tree of mo-304034 (45 family pts, PR lane).
-- Registered to agy by ops (worklog 2027-01-03 ~03:35 AEDT); payout confirmed.
-- Source pin: lefttosolve2/open-math-agents main d953a72a9aa09c45c60fe654e3e7df9421a80ae0
--   statements/mo-304034.lean    blob 44b1e2a039a42706e3a732bd99a83e45428b12e2 (5,886 B, imported)
--   reductions/mo-304034.R1.lean blob 3fa6dc3d52f46df1d5f40289d6ab952b1a726bb2 (4,342 B)
--   proofs/mo-304034.R1.H1.lean  blob 043199bc381b11f89324ded26569bc88e04aa5ef (116,109 B)
--   proofs/mo-304034.R1.H2.lean  blob a317e645d49a9bd7484bd3320bea5b809298b215 (524,050 B)
-- Structural edits: strip imports, wrap R1/H1/H2 in OMAWrap_* sections, close H1:9 unclosed
-- `noncomputable section` with `end` before `end OMAWrap_H1`, rename H1/H2 `OMA.solution` to
-- `e_mo304034_h1` / `e_mo304034_h2`, and connect via `OMA.R_mo_304034_R1.main`.
-- Credits: statement @Stevesgt40; reduction R1 + H1 @bigdegenenergy; H2 per main file.

-- === R1 (reductions/mo-304034.R1.lean) ===
section OMAWrap_R1
/-!
Reduction of `mo-304034` (vanishing of L² harmonic (p, q)-forms outside middle degree for a
bounded global Kähler potential) into two modular steps:

1. `H1` (proved in `proofs/mo-304034.R1.H1.lean`): Completeness-to-cutoffs. From `[CompleteSpace Y]`
   and the local auxiliary metric comparison in `potential n f`, construct smooth compactly
   supported cutoff functions `χ : Y → ℝ` equal to `1` on any given compact set `K` with
   Riemannian gradient norm `|dχ|_g ≤ ε` for any `ε > 0`.
2. `H2` (open step, strictly easier than `mo-304034`): Vanishing of L² harmonic `(p, q)`-forms
   for `1 ≤ n` and `p + q ≠ n` on a second-countable complex manifold with a bounded smooth
   strictly plurisubharmonic potential `f` that ALREADY admits such smooth gradient-bounded
   compactly supported cutoffs.

Why `H2` is strictly easier than `mo-304034`:
- `[CompleteSpace Y]` and the local auxiliary distance bound in `potential n f` are completely
  eliminated; the entire intrinsic chain-distance, Hopf-Rinow compactness, local Euclidean
  mollification, and biholomorphic metric-invariance smoothing layer is closed by `H1`.
- The `n = 0` degenerate case is closed directly in `main`.
- `H2` isolates the pure Kähler / L² Hodge core: weighted Bochner-Kodaira-Nakano identity with
  weight `φ = ±f`, Andreotti-Vesentini density using the supplied cutoffs `χ`, Riesz
  representation, and the cutoff limit `ε → 0`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_304034_R1

open OMA.S_mo_304034
open MeasureTheory Manifold
open scoped ContDiff

noncomputable section

/-- Step 1 (closed): Completeness + local distance comparison in `potential n f` yields
smooth compactly supported cutoffs with arbitrarily small Riemannian gradient norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Y : Type) [MetricSpace Y] [CompleteSpace Y]
    [ChartedSpace (Model n) Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    (f : Y → ℝ), potential n f →
    ∀ (K : Set Y), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ χ : Y → ℝ,
        HasCompactSupport χ ∧
        (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
        (∀ y ∈ K, χ y = 1) ∧
        (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
        (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
          |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v))

/-- Step 2 (open): L² harmonic `(p, q)`-forms with `p + q ≠ n` vanish for `1 ≤ n` on any
second-countable complex manifold with a bounded smooth global Kähler potential admitting
a smooth gradient-bounded cutoff exhaustion. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (Y : Type) [MetricSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (Model n) Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
      (f : Y → ℝ),
      ((∃ B : ℝ, ∀ y, |f y| ≤ B) ∧
        ∀ c : Chart n Y, let h := f ∘ c.val.symm
          ContDiffOn ℝ ∞ h c.val.target ∧
          ∀ x ∈ c.val.target, ∀ v : Model n, v ≠ 0 → 0 < metric h x v v) →
      (∀ (K : Set Y), IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ χ : Y → ℝ,
          HasCompactSupport χ ∧
          (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
          (∀ y ∈ K, χ y = 1) ∧
          (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
          (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
            |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v))) →
      ∀ p q : ℕ, p + q ≠ n → ∀ a : Chart n Y → Form n (p + q),
        harmonic p q f a → ∀ (c : Chart n Y) (x : Model n), x ∈ c.val.target → a c x = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_304034.main := by
  intro h1 h2 n Y _ _ _ _ _ f hf p q hpq a ha c x hx
  by_cases hn : n = 0
  · subst hn
    have hpos : 0 < p + q := Nat.pos_of_ne_zero hpq
    ext v
    have hv0 : v ⟨0, hpos⟩ = 0 := Subsingleton.elim _ _
    exact (a c x).map_coord_zero ⟨0, hpos⟩ hv0
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    exact h2 n hn1 Y f
      ⟨hf.1, fun d => ⟨(hf.2 d).1, fun z hz => ((hf.2 d).2 z hz).1⟩⟩
      (h1 n Y f hf) p q hpq a ha c x hx

end

end OMA.R_mo_304034_R1
end OMAWrap_R1

-- === H1 (proofs/mo-304034.R1.H1.lean) ===
section OMAWrap_H1
-- Credit: @bigdegenenergy
open OMA.S_mo_304034
open MeasureTheory Manifold Filter Topology
open scoped ContDiff Convolution Classical

noncomputable section

namespace OMA.P_mo_304034_R1_H1

variable {n : ℕ} {Y : Type} [MetricSpace Y] [ChartedSpace (Model n) Y]

/-! ### Section 1: Biholomorphic invariance and compactness bounds for `metric` -/

lemma metric_zero_left (h : Model n → ℝ) (x v : Model n) :
    metric h x 0 v = 0 := by
  simp [metric]

lemma metric_smul_both (h : Model n → ℝ) (x : Model n) (t : ℝ) (u v : Model n) :
    metric h x (t • u) (t • v) = t ^ 2 * metric h x u v := by
  unfold metric
  have hI : Complex.I • (t • u) = t • (Complex.I • u) := by
    ext i; simp [Complex.real_smul]; ring
  have hIv : Complex.I • (t • v) = t • (Complex.I • v) := by
    ext i; simp [Complex.real_smul]; ring
  rw [hI, hIv]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma metric_neg_both (h : Model n → ℝ) (x u v : Model n) :
    metric h x (-u) (-v) = metric h x u v := by
  have := metric_smul_both h x (-1) u v
  simpa using this

lemma metric_nonneg_of_pos (h : Model n → ℝ) (x : Model n)
    (hpos : ∀ v : Model n, v ≠ 0 → 0 < metric h x v v) (v : Model n) :
    0 ≤ metric h x v v := by
  by_cases hv : v = 0
  · subst hv; simp [metric]
  · exact le_of_lt (hpos v hv)

lemma metric_continuousOn {h : Model n → ℝ} {U : Set (Model n)}
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U) :
    ContinuousOn (fun p : Model n × Model n => metric h p.1 p.2 p.2) (U ×ˢ Set.univ) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ h) U := by
    have := hh.fderiv_of_isOpen hU (m := ∞) (by simp)
    simpa using this
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ h)) U := by
    have := h1.fderiv_of_isOpen hU (m := ∞) (by simp)
    simpa using this
  have hcontD : ContinuousOn (fderiv ℝ (fderiv ℝ h)) U := h2.continuousOn
  have h_eval1 : ContinuousOn (fun p : Model n × Model n =>
      fderiv ℝ (fderiv ℝ h) p.1 p.2 p.2) (U ×ˢ Set.univ) := by
    have hD1 : ContinuousOn (fun p : Model n × Model n =>
        fderiv ℝ (fderiv ℝ h) p.1 p.2) (U ×ˢ Set.univ) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hcontD.comp continuousOn_fst (fun p hp => hp.1)).prodMk continuousOn_snd)
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hD1.prodMk continuousOn_snd)
  have h_eval2 : ContinuousOn (fun p : Model n × Model n =>
      fderiv ℝ (fderiv ℝ h) p.1 (Complex.I • p.2) (Complex.I • p.2)) (U ×ˢ Set.univ) := by
    have hI : ContinuousOn (fun p : Model n × Model n => Complex.I • p.2) (U ×ˢ Set.univ) :=
      (continuous_const_smul Complex.I).comp_continuousOn continuousOn_snd
    have hD1 : ContinuousOn (fun p : Model n × Model n =>
        fderiv ℝ (fderiv ℝ h) p.1 (Complex.I • p.2)) (U ×ˢ Set.univ) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((hcontD.comp continuousOn_fst (fun p hp => hp.1)).prodMk hI)
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (hD1.prodMk hI)
  exact (h_eval1.add h_eval2).div_const 2

lemma metric_comp_biholo [IsManifold 𝓘(ℂ, Model n) ∞ Y] {f : Y → ℝ}
    (hf : ∀ c : Chart n Y, ContDiffOn ℝ ∞ (f ∘ c.val.symm) c.val.target)
    (c d : Chart n Y) {x : Model n} (hx : x ∈ c.val.target)
    (hxd : c.val.symm x ∈ d.val.source) (v : Model n) :
    let T := d.val ∘ c.val.symm
    metric (f ∘ c.val.symm) x v v =
      metric (f ∘ d.val.symm) (T x) (fderiv ℝ T x v) (fderiv ℝ T x v) := by
  intro T
  have hT_mem : c.val.symm.trans d.val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) c.property d.property
  have hT_cd : ContDiffOn ℂ ∞ T (c.val.symm.trans d.val).source := by
    have := (mem_groupoid_of_pregroupoid).mp hT_mem
    simpa [T, contDiffPregroupoid] using this.1
  have hx_src : x ∈ (c.val.symm.trans d.val).source := ⟨hx, hxd⟩
  have hsrc_open : IsOpen (c.val.symm.trans d.val).source :=
    (c.val.symm.trans d.val).open_source
  have hT_at : ContDiffAt ℂ ∞ T x := hT_cd.contDiffAt (hsrc_open.mem_nhds hx_src)
  have hT_atR : ContDiffAt ℝ ∞ T x := hT_at.restrict_scalars ℝ
  have hTx_tgt : T x ∈ d.val.target := d.val.map_source hxd
  have hd_at : ContDiffAt ℝ ∞ (f ∘ d.val.symm) (T x) :=
    (hf d).contDiffAt (d.val.open_target.mem_nhds hTx_tgt)
  have heq : f ∘ c.val.symm =ᶠ[𝓝 x] (f ∘ d.val.symm) ∘ T := by
    filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
    simp only [Function.comp_apply, T]
    have hy2 : c.val.symm y ∈ d.val.source := hy.2
    rw [d.val.left_inv hy2]
  have h_fderiv_eq : fderiv ℝ (f ∘ c.val.symm) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ (f ∘ d.val.symm) (T y)).comp (fderiv ℝ T y) := by
    have h1 : fderiv ℝ (f ∘ c.val.symm) =ᶠ[𝓝 x] fderiv ℝ ((f ∘ d.val.symm) ∘ T) :=
      heq.fderiv
    have hT_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ T y := by
      filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
      exact ((hT_cd.contDiffAt (hsrc_open.mem_nhds hy)).restrict_scalars ℝ).differentiableAt (by simp)
    have hd_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f ∘ d.val.symm) (T y) := by
      filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
      have hTy_tgt : T y ∈ d.val.target := d.val.map_source hy.2
      exact ((hf d).contDiffAt (d.val.open_target.mem_nhds hTy_tgt)).differentiableAt (by simp)
    filter_upwards [h1, hT_ev, hd_ev] with y hy hTy hdy
    rw [hy]
    exact fderiv_comp y hdy hTy
  have hD2 : fderiv ℝ (fderiv ℝ (f ∘ c.val.symm)) x =
      fderiv ℝ (fun y => (fderiv ℝ (f ∘ d.val.symm) (T y)).comp (fderiv ℝ T y)) x :=
    h_fderiv_eq.fderiv_eq
  have h_hd1 : HasFDerivAt (fun y => fderiv ℝ (f ∘ d.val.symm) (T y))
      ((fderiv ℝ (fderiv ℝ (f ∘ d.val.symm)) (T x)).comp (fderiv ℝ T x)) x := by
    have hhd' : ContDiffAt ℝ ∞ (fderiv ℝ (f ∘ d.val.symm)) (T x) := by
      simpa using hd_at.fderiv_right (m := ∞) (by simp)
    exact (hhd'.differentiableAt (by simp)).hasFDerivAt.comp x
      (hT_atR.differentiableAt (by simp)).hasFDerivAt
  have h_T1 : HasFDerivAt (fun y => fderiv ℝ T y) (fderiv ℝ (fderiv ℝ T) x) x := by
    have hT' : ContDiffAt ℝ ∞ (fderiv ℝ T) x := by
      simpa using hT_atR.fderiv_right (m := ∞) (by simp)
    exact (hT'.differentiableAt (by simp)).hasFDerivAt
  have hcomp_deriv := h_hd1.clm_comp h_T1
  have hD2_apply : ∀ u w : Model n,
      fderiv ℝ (fderiv ℝ (f ∘ c.val.symm)) x u w =
        fderiv ℝ (fderiv ℝ (f ∘ d.val.symm)) (T x) (fderiv ℝ T x u) (fderiv ℝ T x w) +
        fderiv ℝ (f ∘ d.val.symm) (T x) (fderiv ℝ (fderiv ℝ T) x u w) := by
    intro u w
    rw [hD2, hcomp_deriv.fderiv]
    simp [ContinuousLinearMap.compL]
    ring
  have hT_clin : ∀ u : Model n, fderiv ℝ T x (Complex.I • u) = Complex.I • fderiv ℝ T x u := by
    intro u
    have hC := (hT_at.differentiableAt (by simp)).hasFDerivAt
    have hR := hC.restrictScalars ℝ
    rw [hR.fderiv]
    simp
  have hT2_eq_C : ∀ u w : Model n,
      fderiv ℝ (fderiv ℝ T) x u w = fderiv ℂ (fderiv ℂ T) x u w := by
    intro u w
    have hfeq : (fun y => fderiv ℝ T y w) =ᶠ[𝓝 x] (fun y => fderiv ℂ T y w) := by
      filter_upwards [hsrc_open.mem_nhds hx_src] with y hy
      have hCy := ((hT_cd.contDiffAt (hsrc_open.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      rw [(hCy.restrictScalars ℝ).fderiv, hCy.fderiv]
      rfl
    have h1 : HasFDerivAt (fun y => fderiv ℝ T y w)
        ((fderiv ℝ (fderiv ℝ T) x).flip w) x := by
      simpa using h_T1.clm_apply (hasFDerivAt_const w x)
    have hTC' : ContDiffAt ℂ ∞ (fderiv ℂ T) x := by
      simpa using hT_at.fderiv_right (m := ∞) (by simp)
    have h2C : HasFDerivAt (fun y => fderiv ℂ T y w)
        ((fderiv ℂ (fderiv ℂ T) x).flip w) x := by
      simpa using (hTC'.differentiableAt (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h2R : HasFDerivAt (fun y => fderiv ℂ T y w)
        (((fderiv ℂ (fderiv ℂ T) x).flip w).restrictScalars ℝ) x := h2C.restrictScalars ℝ
    have hfe := hfeq.fderiv_eq (𝕜 := ℝ)
    rw [h1.fderiv, h2R.fderiv] at hfe
    have := congrArg (fun L : Model n →L[ℝ] Model n => L u) hfe
    simpa using this
  have hT2_I : fderiv ℝ (fderiv ℝ T) x (Complex.I • v) (Complex.I • v) =
      -(fderiv ℝ (fderiv ℝ T) x v v) := by
    rw [hT2_eq_C, hT2_eq_C]
    simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  unfold metric
  dsimp only
  rw [hD2_apply v v, hD2_apply (Complex.I • v) (Complex.I • v), hT_clin v, hT2_I, map_neg]
  ring

lemma metric_bounds_on_compact {h : Model n → ℝ} {U K : Set (Model n)}
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U)
    (hpos : ∀ x ∈ U, ∀ v : Model n, v ≠ 0 → 0 < metric h x v v)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ K, ∀ v : Model n, c₁ * ‖v‖ ^ 2 ≤ metric h x v v ∧ metric h x v v ≤ c₂ * ‖v‖ ^ 2) ∧
    (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, ∀ y ∈ U, ‖y - x‖ < δ → ∀ v : Model n,
        metric h y v v ≤ (1 + η) * metric h x v v) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨⟨1, 1, zero_lt_one, zero_lt_one, fun x _ v => ?_⟩,
      fun η hη => ⟨1, zero_lt_one, fun x _ y _ _ v => ?_⟩⟩
    · have hv : v = 0 := Subsingleton.elim _ _
      rw [hv, metric_zero_left, norm_zero]; norm_num
    · have hv : v = 0 := Subsingleton.elim _ _
      rw [hv, metric_zero_left, metric_zero_left]; simp
  have hS_comp : IsCompact (Metric.sphere (0 : Model n) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : Model n) 1).Nonempty := by
    refine ⟨axis (⟨0, Nat.pos_of_ne_zero hn⟩, false), ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    rw [Pi.norm_def]
    have h1 : Finset.univ.sup (fun i : Fin n => ‖axis (⟨0, Nat.pos_of_ne_zero hn⟩, false) i‖₊) = 1 := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        dsimp [axis]; split_ifs <;> simp
      · refine Finset.le_sup_of_le (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩) ?_
        simp [axis]
    simp [h1]
  have hcont := metric_continuousOn hh hU
  by_cases hKne : K.Nonempty
  · have hKS_comp : IsCompact (K ×ˢ Metric.sphere (0 : Model n) 1) := hK.prod hS_comp
    have hKS_ne : (K ×ˢ Metric.sphere (0 : Model n) 1).Nonempty := hKne.prod hS_ne
    have hcontKS : ContinuousOn (fun p : Model n × Model n => metric h p.1 p.2 p.2)
        (K ×ˢ Metric.sphere (0 : Model n) 1) :=
      hcont.mono (Set.prod_mono hKU (Set.subset_univ _))
    obtain ⟨pmin, hpmin_mem, hpmin⟩ := hKS_comp.exists_isMinOn hKS_ne hcontKS
    obtain ⟨pmax, hpmax_mem, hpmax⟩ := hKS_comp.exists_isMaxOn hKS_ne hcontKS
    have hpmin_ne : pmin.2 ≠ 0 := by
      intro h0; have := hpmin_mem.2; simp [h0] at this
    have hc1_pos : 0 < metric h pmin.1 pmin.2 pmin.2 := hpos pmin.1 (hKU hpmin_mem.1) pmin.2 hpmin_ne
    have hpmax_ne : pmax.2 ≠ 0 := by
      intro h0; have := hpmax_mem.2; simp [h0] at this
    have hc2_pos : 0 < metric h pmax.1 pmax.2 pmax.2 := hpos pmax.1 (hKU hpmax_mem.1) pmax.2 hpmax_ne
    generalize hc1_eq : metric h pmin.1 pmin.2 pmin.2 = c₁ at hc1_pos
    generalize hc2_eq : metric h pmax.1 pmax.2 pmax.2 = c₂ at hc2_pos
    have hpmin' : ∀ x ∈ K, ∀ w ∈ Metric.sphere (0 : Model n) 1, c₁ ≤ metric h x w w := by
      intro x hx w hw
      rw [← hc1_eq]
      exact isMinOn_iff.mp hpmin (x, w) ⟨hx, hw⟩
    have hpmax' : ∀ x ∈ K, ∀ w ∈ Metric.sphere (0 : Model n) 1, metric h x w w ≤ c₂ := by
      intro x hx w hw
      rw [← hc2_eq]
      exact isMaxOn_iff.mp hpmax (x, w) ⟨hx, hw⟩
    have hbounds : ∀ x ∈ K, ∀ v : Model n,
        c₁ * ‖v‖ ^ 2 ≤ metric h x v v ∧ metric h x v v ≤ c₂ * ‖v‖ ^ 2 := by
      intro x hx v
      by_cases hv : v = 0
      · subst hv; simp [metric_zero_left]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        set w := ‖v‖⁻¹ • v
        have hw : w ∈ Metric.sphere (0 : Model n) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnv.ne']
        have hv_eq : v = ‖v‖ • w := by
          simp [w, smul_smul, mul_inv_cancel₀ hnv.ne']
        have hm_eq : metric h x v v = ‖v‖ ^ 2 * metric h x w w := by
          conv_lhs => rw [hv_eq]
          exact metric_smul_both h x ‖v‖ w w
        have hlo : c₁ ≤ metric h x w w := hpmin' x hx w hw
        have hhi : metric h x w w ≤ c₂ := hpmax' x hx w hw
        rw [hm_eq]
        constructor
        · nlinarith [sq_nonneg ‖v‖]
        · nlinarith [sq_nonneg ‖v‖]
    refine ⟨⟨c₁, c₂, hc1_pos, hc2_pos, hbounds⟩, fun η hη => ?_⟩
    -- Uniform continuity on a compact thickening of K
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := hK.exists_cthickening_subset_open hU hKU
    have hK' : IsCompact (Metric.cthickening r₀ K) := hK.cthickening
    have huc : UniformContinuousOn (fun p : Model n × Model n => metric h p.1 p.2 p.2)
        (Metric.cthickening r₀ K ×ˢ Metric.sphere (0 : Model n) 1) :=
      (hK'.prod hS_comp).uniformContinuousOn_of_continuous
        (hcont.mono (Set.prod_mono hr₀_sub (Set.subset_univ _)))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc (η * c₁) (mul_pos hη hc1_pos)
    refine ⟨min r₀ δ₁, lt_min hr₀ hδ₁, fun x hx y hy hxy v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [metric_zero_left]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set w := ‖v‖⁻¹ • v
      have hw : w ∈ Metric.sphere (0 : Model n) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnv.ne']
      have hy_th : y ∈ Metric.cthickening r₀ K :=
        Metric.thickening_subset_cthickening r₀ K (Metric.mem_thickening_iff.mpr
          ⟨x, hx, by rw [dist_eq_norm]; exact lt_of_lt_of_le hxy (min_le_left _ _)⟩)
      have hx_th : x ∈ Metric.cthickening r₀ K :=
        Metric.thickening_subset_cthickening r₀ K (Metric.mem_thickening_iff.mpr ⟨x, hx, by simp [hr₀]⟩)
      have hdist_p : dist (y, w) (x, w) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact lt_of_lt_of_le hxy (min_le_right _ _)
      have hdiff := hδ₁_spec (y, w) ⟨hy_th, hw⟩ (x, w) ⟨hx_th, hw⟩ hdist_p
      rw [Real.dist_eq] at hdiff
      have hlo : c₁ ≤ metric h x w w := hpmin' x hx w hw
      have hmw : metric h y w w ≤ (1 + η) * metric h x w w := by
        have hle := (abs_lt.mp hdiff).2
        nlinarith
      have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hnv.ne']
      have hmy : metric h y v v = ‖v‖ ^ 2 * metric h y w w := by
        conv_lhs => rw [hv_eq]; exact metric_smul_both h y ‖v‖ w w
      have hmx : metric h x v v = ‖v‖ ^ 2 * metric h x w w := by
        conv_lhs => rw [hv_eq]; exact metric_smul_both h x ‖v‖ w w
      rw [hmy, hmx]
      nlinarith [sq_nonneg ‖v‖]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨⟨1, 1, zero_lt_one, zero_lt_one, fun x hx => False.elim hx⟩,
      fun _ _ => ⟨1, zero_lt_one, fun x hx => False.elim hx⟩⟩

/-! ### Section 2: Chart-segment chains and intrinsic distance -/

def Step (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p q : Y) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ (c : Chart n Y) (x y : Model n),
    x ∈ c.val.target ∧ y ∈ c.val.target ∧
    c.val.symm x = p ∧ c.val.symm y = q ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ c.val.target) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (metric (f ∘ c.val.symm) ((1 - t) • x + t • y) (y - x) (y - x)) ≤ L)

lemma Step.symm {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Step n f p q L) : Step n f q p L := by
  rcases h with ⟨hL, c, x, y, hx, hy, hxp, hyq, hseg, hlen⟩
  refine ⟨hL, c, y, x, hy, hx, hyq, hxp, fun t ht => ?_, fun t ht => ?_⟩
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq : (1 - t) • y + t • x = (1 - (1 - t)) • x + (1 - t) • y := by module
    rw [heq]; exact hseg (1 - t) ht'
  · have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq : (1 - t) • y + t • x = (1 - (1 - t)) • x + (1 - t) • y := by module
    have hv : x - y = -(y - x) := by abel
    rw [heq, hv, metric_neg_both]
    exact hlen (1 - t) ht'

lemma Step.split {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Step n f p q L)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ z : Y, Step n f p z (s * L) ∧ Step n f z q ((1 - s) * L) := by
  rcases h with ⟨hL, c, x, y, hx, hy, hxp, hyq, hseg, hlen⟩
  set m := (1 - s) • x + s • y
  have hm : m ∈ c.val.target := hseg s hs
  refine ⟨c.val.symm m, ?_, ?_⟩
  · refine ⟨mul_nonneg hs.1 hL, c, x, m, hx, hm, hxp, rfl, fun t ht => ?_, fun t ht => ?_⟩
    · have hts : t * s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
      have heq : (1 - t) • x + t • m = (1 - t * s) • x + (t * s) • y := by
        dsimp [m]; module
      rw [heq]; exact hseg (t * s) hts
    · have hts : t * s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
      have heq : (1 - t) • x + t • m = (1 - t * s) • x + (t * s) • y := by
        dsimp [m]; module
      have hv : m - x = s • (y - x) := by dsimp [m]; module
      rw [heq, hv, metric_smul_both, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
      exact mul_le_mul_of_nonneg_left (hlen (t * s) hts) hs.1
  · refine ⟨mul_nonneg (sub_nonneg.mpr hs.2) hL, c, m, y, hm, hy, rfl, hyq,
      fun t ht => ?_, fun t ht => ?_⟩
    · have hts : s + t * (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs.1, hs.2]⟩
      have heq : (1 - t) • m + t • y =
          (1 - (s + t * (1 - s))) • x + (s + t * (1 - s)) • y := by
        dsimp [m]; module
      rw [heq]; exact hseg (s + t * (1 - s)) hts
    · have hts : s + t * (1 - s) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs.1, hs.2]⟩
      have heq : (1 - t) • m + t • y =
          (1 - (s + t * (1 - s))) • x + (s + t * (1 - s)) • y := by
        dsimp [m]; module
      have hv : y - m = (1 - s) • (y - x) := by dsimp [m]; module
      rw [heq, hv, metric_smul_both, Real.sqrt_mul (sq_nonneg (1 - s)),
        Real.sqrt_sq (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (hlen (s + t * (1 - s)) hts) (sub_nonneg.mpr hs.2)

lemma Step.dist_le {f : Y → ℝ} (hf : potential n f) {p q : Y} {L : ℝ} (h : Step n f p q L) :
    dist p q ≤ 2 * L := by
  rcases h with ⟨hL, c, x, y, hx, hy, hxp, hyq, hseg, hlen⟩
  set seg : ℝ → Model n := fun t => (1 - t) • x + t • y
  set g : ℝ → ℝ := fun t => dist (c.val.symm (seg 0)) (c.val.symm (seg t)) - 2 * t * L
  have hseg_cont : Continuous seg := by fun_prop
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t => c.val.symm (seg t)) (Set.Icc 0 1) :=
      c.val.continuousOn_invFun.comp hseg_cont.continuousOn (fun t ht => hseg t ht)
    exact ((continuous_const.dist continuous_id).comp_continuousOn h1).sub (by fun_prop)
  set A := {t ∈ Set.Icc (0 : ℝ) 1 | g t ≤ 0}
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [g]
  have hA_bdd : BddAbove A := ⟨1, fun t ht => ht.1.2⟩
  set s := sSup A
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hA_bdd h0A, csSup_le ⟨0, h0A⟩ fun t ht => ht.1.2⟩
  have hA_closed : IsClosed A :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsA : s ∈ A := hA_closed.csSup_mem ⟨0, h0A⟩ hA_bdd
  have hs_eq_one : s = 1 := by
    by_contra hne
    have hs_lt : s < 1 := lt_of_le_of_ne hs_mem.2 hne
    obtain ⟨r, hr, hr_spec⟩ := ((hf.2 c).2 (seg s) (hseg s hs_mem)).2
    have hstep_pos : ∃ δ > 0, s + δ ≤ 1 ∧ dist (seg s) (seg (s + δ)) < r := by
      have hsub : ∀ δ : ℝ, seg (s + δ) - seg s = δ • (y - x) := by
        intro δ; dsimp [seg]; module
      refine ⟨min ((1 - s) / 2) (r / (2 * (‖y - x‖ + 1))), ?_, ?_, ?_⟩
      · exact lt_min (by linarith) (div_pos hr (by positivity))
      · linarith [min_le_left ((1 - s) / 2) (r / (2 * (‖y - x‖ + 1)))]
      · rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg
          (le_of_lt (lt_min (by linarith) (div_pos hr (by positivity))))]
        have h1 : min ((1 - s) / 2) (r / (2 * (‖y - x‖ + 1))) ≤ r / (2 * (‖y - x‖ + 1)) :=
          min_le_right _ _
        have h2 : 0 < ‖y - x‖ + 1 := by positivity
        have h3 : r / (2 * (‖y - x‖ + 1)) * ‖y - x‖ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h3
    obtain ⟨δ, hδ, hsδ_le, hdist_r⟩ := hstep_pos
    have hsδ_mem : s + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs_mem.1], hsδ_le⟩
    have hloc := hr_spec (seg (s + δ)) (hseg (s + δ) hsδ_mem) hdist_r
    have hsub : seg (s + δ) - seg s = δ • (y - x) := by dsimp [seg]; module
    rw [hsub, metric_smul_both, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq (le_of_lt hδ)] at hloc
    have hstep_bound : dist (c.val.symm (seg s)) (c.val.symm (seg (s + δ))) ≤ 2 * δ * L := by
      have := hlen s hs_mem
      nlinarith
    have hgsδ : g (s + δ) ≤ 0 := by
      have htri := dist_triangle (c.val.symm (seg 0)) (c.val.symm (seg s)) (c.val.symm (seg (s + δ)))
      have hgs : g s ≤ 0 := hsA.2
      dsimp [g] at hgs ⊢
      linarith
    have hle : s + δ ≤ s := le_csSup hA_bdd ⟨hsδ_mem, hgsδ⟩
    linarith
  have hg1 : g 1 ≤ 0 := by rw [← hs_eq_one]; exact hsA.2
  have h0 : seg 0 = x := by simp [seg]
  have h1 : seg 1 = y := by simp [seg]
  dsimp [g] at hg1
  rw [h0, h1, hxp, hyq] at hg1
  linarith

inductive Chain (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) : Y → Y → ℝ → Prop
  | nil (p : Y) : Chain n f p p 0
  | cons {p q r : Y} {L₁ L₂ : ℝ} : Step n f p q L₁ → Chain n f q r L₂ → Chain n f p r (L₁ + L₂)

lemma Chain.nonneg {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) : 0 ≤ L := by
  induction h with
  | nil _ => exact le_rfl
  | cons h1 _ ih => exact add_nonneg h1.1 ih

lemma Chain.trans {f : Y → ℝ} {p q r : Y} {L₁ L₂ : ℝ}
    (h1 : Chain n f p q L₁) (h2 : Chain n f q r L₂) : Chain n f p r (L₁ + L₂) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hs _ ih =>
    rw [add_assoc]
    exact Chain.cons hs (ih h2)

lemma Chain.single {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Step n f p q L) : Chain n f p q L := by
  have := Chain.cons h (Chain.nil q)
  simpa using this

lemma Chain.symm {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) : Chain n f q p L := by
  induction h with
  | nil _ => exact Chain.nil _
  | cons hs _ ih =>
    rw [add_comm]
    exact ih.trans (Chain.single hs.symm)

lemma Chain.dist_le {f : Y → ℝ} (hf : potential n f) {p q : Y} {L : ℝ} (h : Chain n f p q L) :
    dist p q ≤ 2 * L := by
  induction h with
  | nil _ => simp
  | @cons p q r L₁ L₂ hs _ ih =>
    have h1 := hs.dist_le hf
    have htri := dist_triangle p q r
    linarith

lemma Chain.intermediate {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) :
    ∀ R : ℝ, 0 ≤ R → R ≤ L → ∃ z : Y, Chain n f p z R ∧ Chain n f z q (L - R) := by
  induction h with
  | nil p =>
    intro R hR0 hR1
    have hR : R = 0 := le_antisymm hR1 hR0
    subst hR
    exact ⟨p, Chain.nil p, by simpa using Chain.nil p⟩
  | @cons p q r L₁ L₂ hs ht ih =>
    intro R hR0 hRle
    by_cases hRL1 : R ≤ L₁
    · by_cases hL1 : L₁ = 0
      · have hR : R = 0 := le_antisymm (by linarith) hR0
        subst hR
        refine ⟨p, Chain.nil p, ?_⟩
        simpa using Chain.cons hs ht
      · have hL1_pos : 0 < L₁ := lt_of_le_of_ne hs.1 (Ne.symm hL1)
        have hs_mem : R / L₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hR0 (le_of_lt hL1_pos), (div_le_one hL1_pos).mpr hRL1⟩
        obtain ⟨z, hz1, hz2⟩ := hs.split hs_mem
        have hm1 : R / L₁ * L₁ = R := div_mul_cancel₀ R hL1
        have hm2 : (1 - R / L₁) * L₁ = L₁ - R := by field_simp
        rw [hm1] at hz1
        rw [hm2] at hz2
        refine ⟨z, Chain.single hz1, ?_⟩
        have hsum : L₁ + L₂ - R = (L₁ - R) + L₂ := by ring
        rw [hsum]
        exact Chain.cons hz2 ht
    · push Not at hRL1
      obtain ⟨z, hz1, hz2⟩ := ih (R - L₁) (by linarith) (by linarith)
      refine ⟨z, ?_, ?_⟩
      · have hsum : L₁ + (R - L₁) = R := by ring
        rw [← hsum]
        exact Chain.cons hs hz1
      · have hsub : L₂ - (R - L₁) = L₁ + L₂ - R := by ring
        rwa [hsub] at hz2

def Reachable (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p q : Y) : Prop :=
  ∃ L : ℝ, Chain n f p q L

def Comp (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p : Y) : Set Y :=
  {q | Reachable n f p q}

def chainDist (n : ℕ) [ChartedSpace (Model n) Y] (f : Y → ℝ) (p q : Y) : ℝ :=
  sInf {L : ℝ | Chain n f p q L}

lemma Reachable.refl (f : Y → ℝ) (p : Y) : Reachable n f p p := ⟨0, Chain.nil p⟩
lemma Reachable.symm {f : Y → ℝ} {p q : Y} (h : Reachable n f p q) : Reachable n f q p :=
  let ⟨L, hL⟩ := h; ⟨L, hL.symm⟩
lemma Reachable.trans {f : Y → ℝ} {p q r : Y} (h1 : Reachable n f p q) (h2 : Reachable n f q r) :
    Reachable n f p r :=
  let ⟨L₁, hL₁⟩ := h1; let ⟨L₂, hL₂⟩ := h2; ⟨L₁ + L₂, hL₁.trans hL₂⟩

lemma chainDist_nonneg (f : Y → ℝ) (p q : Y) : 0 ≤ chainDist n f p q := by
  apply Real.sInf_nonneg
  intro L hL
  exact hL.nonneg

lemma chainDist_le_of_chain {f : Y → ℝ} {p q : Y} {L : ℝ} (h : Chain n f p q L) :
    chainDist n f p q ≤ L := by
  apply csInf_le ⟨0, fun _ h' => h'.nonneg⟩ h

lemma chainDist_self (f : Y → ℝ) (p : Y) : chainDist n f p p = 0 :=
  le_antisymm (chainDist_le_of_chain (Chain.nil p)) (chainDist_nonneg f p p)

lemma chainDist_comm (f : Y → ℝ) (p q : Y) : chainDist n f p q = chainDist n f q p := by
  unfold chainDist
  congr 1
  ext L
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma chainDist_triangle {f : Y → ℝ} {p q r : Y}
    (h1 : Reachable n f p q) (h2 : Reachable n f q r) :
    chainDist n f p r ≤ chainDist n f p q + chainDist n f q r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨L₁, hL₁, hL₁_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ h1).mp
    (lt_add_of_pos_right (chainDist n f p q) (half_pos hε))
  obtain ⟨L₂, hL₂, hL₂_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ h2).mp
    (lt_add_of_pos_right (chainDist n f q r) (half_pos hε))
  have hle := chainDist_le_of_chain (hL₁.trans hL₂)
  linarith

lemma dist_le_two_mul_chainDist {f : Y → ℝ} (hf : potential n f) {p q : Y}
    (h : Reachable n f p q) : dist p q ≤ 2 * chainDist n f p q := by
  have hle : dist p q / 2 ≤ chainDist n f p q := by
    apply le_csInf h
    intro L hL
    have := hL.dist_le hf
    linarith
  linarith

lemma exists_step_near {f : Y → ℝ} (hf : potential n f) (c : Chart n Y)
    {x : Model n} (hx : x ∈ c.val.target) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, Metric.ball x δ ⊆ c.val.target ∧
      ∀ y ∈ Metric.ball x δ,
        Step n f (c.val.symm x) (c.val.symm y)
          ((1 + η) * Real.sqrt (metric (f ∘ c.val.symm) x (y - x) (y - x))) := by
  have hη2 : 0 < (1 + η) ^ 2 - 1 := by nlinarith
  have h_open := c.val.open_target
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp h_open x hx
  have hbm := metric_bounds_on_compact (hf.2 c).1 h_open
    (fun z hz => ((hf.2 c).2 z hz).1) isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hbm.2 ((1 + η) ^ 2 - 1) hη2
  refine ⟨min r₁ δ₁, lt_min hr₁ hδ₁, ?_, fun y hy => ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  · have hy_r1 : y ∈ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_left _ _) hy
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Metric.ball x (min r₁ δ₁) := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (1 - t) • x + t • y - x = t • (y - x) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      have hy_lt : ‖y - x‖ < min r₁ δ₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy_lt
    refine ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), c, x, y, hx, hr₁_sub hy_r1, rfl, rfl,
      fun t ht => (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub (hseg t ht),
      fun t ht => ?_⟩
    set z := (1 - t) • x + t • y
    have hz_mem : z ∈ c.val.target :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub (hseg t ht)
    have hz_norm : ‖z - x‖ < δ₁ := by
      have := hseg t ht
      rw [Metric.mem_ball, dist_eq_norm] at this
      exact lt_of_lt_of_le this (min_le_right _ _)
    have hbound := hδ₁_spec x (Set.mem_singleton x) z hz_mem hz_norm (y - x)
    have h1 : 1 + ((1 + η) ^ 2 - 1) = (1 + η) ^ 2 := by ring
    rw [h1] at hbound
    have hsq : Real.sqrt (metric (f ∘ c.val.symm) z (y - x) (y - x)) ≤
        Real.sqrt ((1 + η) ^ 2 * metric (f ∘ c.val.symm) x (y - x) (y - x)) :=
      Real.sqrt_le_sqrt hbound
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at hsq

lemma isOpen_comp {f : Y → ℝ} (hf : potential n f) (p : Y) : IsOpen (Comp n f p) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  let c : Chart n Y := ⟨chartAt (Model n) q, chart_mem_atlas (Model n) q⟩
  have hq_src : q ∈ c.val.source := mem_chart_source (Model n) q
  have hxq : c.val q ∈ c.val.target := c.val.map_source hq_src
  obtain ⟨δ, hδ, hsub, hstep⟩ := exists_step_near hf c hxq zero_lt_one
  have hmem : c.val ⁻¹' Metric.ball (c.val q) δ ∩ c.val.source ∈ 𝓝 q := by
    have h1 : ContinuousAt c.val q := c.val.continuousAt hq_src
    exact Filter.inter_mem (h1.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ))
      (c.val.open_source.mem_nhds hq_src)
  refine Filter.mem_of_superset hmem ?_
  intro z hz
  have hz_ball : c.val z ∈ Metric.ball (c.val q) δ := hz.1
  have hst := hstep (c.val z) hz_ball
  rw [c.val.left_inv hq_src, c.val.left_inv hz.2] at hst
  exact hq.trans ⟨_, Chain.single hst⟩

lemma isClosed_comp {f : Y → ℝ} (hf : potential n f) (p : Y) : IsClosed (Comp n f p) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro q hq
  refine Filter.mem_of_superset ((isOpen_comp hf q).mem_nhds (Reachable.refl f q)) ?_
  intro z hz hzp
  exact hq (hzp.trans hz.symm)

lemma continuousOn_chainDist {f : Y → ℝ} (hf : potential n f) (y₀ : Y) :
    ContinuousOn (chainDist n f y₀) (Comp n f y₀) := by
  intro q hq
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let c : Chart n Y := ⟨chartAt (Model n) q, chart_mem_atlas (Model n) q⟩
  have hq_src : q ∈ c.val.source := mem_chart_source (Model n) q
  have hxq : c.val q ∈ c.val.target := c.val.map_source hq_src
  obtain ⟨δ, hδ, hsub, hstep⟩ := exists_step_near hf c hxq zero_lt_one
  have hbm := metric_bounds_on_compact (hf.2 c).1 c.val.open_target
    (fun z hz => ((hf.2 c).2 z hz).1) isCompact_singleton (Set.singleton_subset_iff.mpr hxq)
  obtain ⟨_, c₂, _, hc2_pos, hc2_spec⟩ := hbm.1
  set δ' := min δ (ε / (4 * Real.sqrt c₂ + 1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos hε (by positivity))
  have hnhds : c.val ⁻¹' Metric.ball (c.val q) δ' ∩ c.val.source ∈ 𝓝 q := by
    have h1 : ContinuousAt c.val q := c.val.continuousAt hq_src
    exact Filter.inter_mem (h1.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ'))
      (c.val.open_source.mem_nhds hq_src)
  refine Filter.mem_of_superset (nhdsWithin_le_nhds hnhds) ?_
  intro z hz
  have hz_ball : c.val z ∈ Metric.ball (c.val q) δ :=
    Metric.ball_subset_ball (min_le_left _ _) hz.1
  have hst := hstep (c.val z) hz_ball
  rw [c.val.left_inv hq_src, c.val.left_inv hz.2] at hst
  have hreach_qz : Reachable n f q z := ⟨_, Chain.single hst⟩
  have hcd_le : chainDist n f q z ≤
      2 * Real.sqrt (metric (f ∘ c.val.symm) (c.val q) (c.val z - c.val q) (c.val z - c.val q)) := by
    have := chainDist_le_of_chain (Chain.single hst)
    linarith
  have hm_le : metric (f ∘ c.val.symm) (c.val q) (c.val z - c.val q) (c.val z - c.val q) ≤
      c₂ * ‖c.val z - c.val q‖ ^ 2 :=
    (hc2_spec (c.val q) (Set.mem_singleton _) (c.val z - c.val q)).2
  have hsq_le : Real.sqrt (metric (f ∘ c.val.symm) (c.val q) (c.val z - c.val q) (c.val z - c.val q)) ≤
      Real.sqrt c₂ * ‖c.val z - c.val q‖ := by
    calc Real.sqrt _ ≤ Real.sqrt (c₂ * ‖c.val z - c.val q‖ ^ 2) := Real.sqrt_le_sqrt hm_le
      _ = Real.sqrt c₂ * ‖c.val z - c.val q‖ := by
          rw [Real.sqrt_mul (le_of_lt hc2_pos), Real.sqrt_sq (norm_nonneg _)]
  have hnorm_lt : ‖c.val z - c.val q‖ < ε / (4 * Real.sqrt c₂ + 1) := by
    have h1 : dist (c.val z) (c.val q) < δ' := hz.1
    rw [dist_eq_norm] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hcd_lt : chainDist n f q z < ε := by
    have h1 : 2 * (Real.sqrt c₂ * ‖c.val z - c.val q‖) < ε := by
      have hpos : 0 < 4 * Real.sqrt c₂ + 1 := by positivity
      have hmul : 2 * Real.sqrt c₂ * (ε / (4 * Real.sqrt c₂ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith [Real.sqrt_nonneg c₂]
      have hle2 : 2 * Real.sqrt c₂ * ‖c.val z - c.val q‖ ≤
          2 * Real.sqrt c₂ * (ε / (4 * Real.sqrt c₂ + 1)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hnorm_lt) (by positivity)
      linarith
    linarith
  show dist (chainDist n f y₀ z) (chainDist n f y₀ q) < ε
  rw [Real.dist_eq, abs_lt]
  have htri1 := chainDist_triangle hq hreach_qz
  have htri2 := chainDist_triangle (hq.trans hreach_qz) hreach_qz.symm
  rw [chainDist_comm f z q] at htri2
  exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Hopf-Rinow (closed `chainDist`-balls are compact) -/

lemma isClosed_closedChainBall {f : Y → ℝ} (hf : potential n f) (y₀ : Y) (R : ℝ) :
    IsClosed {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R} := by
  exact (continuousOn_chainDist hf y₀).preimage_isClosed_of_isClosed
    (isClosed_comp hf y₀) isClosed_Iic

lemma exists_compact_closedChainBall {f : Y → ℝ} (hf : potential n f) (p : Y) :
    ∃ r > 0, IsCompact {q ∈ Comp n f p | chainDist n f p q ≤ r} := by
  let c : Chart n Y := ⟨chartAt (Model n) p, chart_mem_atlas (Model n) p⟩
  have hp_src : p ∈ c.val.source := mem_chart_source (Model n) p
  have hxp : c.val p ∈ c.val.target := c.val.map_source hp_src
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp c.val.open_target (c.val p) hxp
  have hcb_sub : Metric.closedBall (c.val p) (δ / 2) ⊆ c.val.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hK_comp : IsCompact (c.val.symm '' Metric.closedBall (c.val p) (δ / 2)) :=
    (isCompact_closedBall (c.val p) (δ / 2)).image_of_continuousOn
      (c.val.continuousOn_invFun.mono hcb_sub)
  have hK_nhds : c.val.symm '' Metric.closedBall (c.val p) (δ / 2) ∈ 𝓝 p := by
    have hcont : ContinuousAt c.val p := c.val.continuousAt hp_src
    have hpre : c.val ⁻¹' Metric.closedBall (c.val p) (δ / 2) ∩ c.val.source ∈ 𝓝 p :=
      Filter.inter_mem (hcont.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hδ)))
        (c.val.open_source.mem_nhds hp_src)
    refine Filter.mem_of_superset hpre ?_
    intro z hz
    exact ⟨c.val z, hz.1, c.val.left_inv hz.2⟩
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hK_nhds
  refine ⟨ρ / 3, by positivity, ?_⟩
  refine hK_comp.of_isClosed_subset (isClosed_closedChainBall hf p (ρ / 3)) ?_
  intro q hq
  apply hρ_sub
  rw [Metric.mem_ball, dist_comm]
  have hreach : Reachable n f p q := hq.1
  have hd := dist_le_two_mul_chainDist hf hreach
  linarith [hq.2]

theorem isCompact_closedChainBall [CompleteSpace Y] {f : Y → ℝ} (hf : potential n f)
    (y₀ : Y) (R : ℝ) :
    IsCompact {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R} := by
  by_cases hR0 : R < 0
  · have hempty : {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R} = ∅ := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; exact lt_of_lt_of_le hR0 (chainDist_nonneg f y₀ q)
    rw [hempty]; exact isCompact_empty
  push Not at hR0
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ IsCompact {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ r}}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    have heq : {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 0} = {y₀} := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro hq
        have hreach : Reachable n f y₀ q := hq.1
        have hd := dist_le_two_mul_chainDist hf hreach
        have h0 : dist y₀ q = 0 := le_antisymm (by linarith [hq.2]) dist_nonneg
        exact (dist_eq_zero.mp h0).symm
      · rintro rfl
        exact ⟨Reachable.refl f q, by rw [chainDist_self]⟩
    rw [heq]; exact isCompact_singleton
  have hnot_bdd : ¬ BddAbove S := by
    intro hbdd
    set Rstar := sSup S
    have hRstar_nonneg : 0 ≤ Rstar := le_csSup hbdd h0S
    set Kstar := {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ Rstar}
    have hKstar_comp : IsCompact Kstar := by
      rw [isCompact_iff_totallyBounded_isComplete]
      refine ⟨?_, (isClosed_closedChainBall hf y₀ Rstar).isComplete⟩
      rw [Metric.totallyBounded_iff]
      intro ε hε
      by_cases hsmall : Rstar ≤ ε / 4
      · refine ⟨{y₀}, Set.finite_singleton y₀, ?_⟩
        intro q hq
        simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
          Metric.mem_ball, dist_comm]
        have hreach : Reachable n f y₀ q := hq.1
        have hd := dist_le_two_mul_chainDist hf hreach
        linarith [hq.2]
      · push Not at hsmall
        obtain ⟨R', hR'S, hR'_gt⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp
          (show Rstar - ε / 4 < Rstar by linarith)
        have hK'_tb := hR'S.2.totallyBounded
        rw [Metric.totallyBounded_iff] at hK'_tb
        obtain ⟨t, ht_fin, ht_cov⟩ := hK'_tb (ε / 2) (half_pos hε)
        refine ⟨t, ht_fin, fun q hq => ?_⟩
        have hcd_lt : chainDist n f y₀ q < R' + ε / 4 := by linarith [hq.2]
        have hreach : Reachable n f y₀ q := hq.1
        obtain ⟨L, hL_ch, hL_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ hreach).mp hcd_lt
        by_cases hLR' : L ≤ R'
        · have hqK' : q ∈ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R'} :=
            ⟨hq.1, le_trans (chainDist_le_of_chain hL_ch) hLR'⟩
          have hmem := ht_cov hqK'
          simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
          rcases hmem with ⟨p, hp, hdist⟩
          exact ⟨p, hp, Metric.ball_subset_ball (by linarith) hdist⟩
        · push Not at hLR'
          obtain ⟨z, hz1, hz2⟩ := hL_ch.intermediate R' hR'S.1 (le_of_lt hLR')
          have hzK' : z ∈ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ R'} :=
            ⟨⟨R', hz1⟩, chainDist_le_of_chain hz1⟩
          have hmem := ht_cov hzK'
          simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
          rcases hmem with ⟨p, hp, hdist_pz⟩
          refine ⟨p, hp, ?_⟩
          rw [Metric.mem_ball] at hdist_pz ⊢
          have hzq := hz2.dist_le hf
          have htri := dist_triangle q z p
          rw [dist_comm q z] at htri
          linarith
    choose r hr_pos hr_comp using fun p : Kstar => exists_compact_closedChainBall hf p.1
    set U : Kstar → Set Y := fun p => {q ∈ Comp n f y₀ | chainDist n f p.1 q < r p / 2}
    have hU_open : ∀ p : Kstar, IsOpen (U p) := by
      intro p
      have hcont : ContinuousOn (chainDist n f p.1) (Comp n f p.1) := continuousOn_chainDist hf p.1
      have hp_reach : Reachable n f y₀ p.1 := p.2.1
      have hcomp_eq : Comp n f y₀ = Comp n f p.1 := by
        ext q; exact ⟨fun hq => hp_reach.symm.trans hq, fun hq => hp_reach.trans hq⟩
      have h1 : IsOpen (Comp n f p.1 ∩ (chainDist n f p.1) ⁻¹' Set.Iio (r p / 2)) :=
        hcont.isOpen_inter_preimage (isOpen_comp hf p.1) isOpen_Iio
      simpa [U, hcomp_eq, Set.inter_def] using h1
    have hKstar_cov : Kstar ⊆ ⋃ p : Kstar, U p := by
      intro p hp
      refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp.1, ?_⟩
      rw [chainDist_self]; exact half_pos (hr_pos ⟨p, hp⟩)
    obtain ⟨F, hF_cov⟩ := hKstar_comp.elim_finite_subcover U hU_open hKstar_cov
    have hF_ne : F.Nonempty := by
      have hy0 : y₀ ∈ Kstar := ⟨Reachable.refl f y₀, by rw [chainDist_self]; exact hRstar_nonneg⟩
      have hmem := hF_cov hy0
      simp only [Set.mem_iUnion, exists_prop] at hmem
      rcases hmem with ⟨p, hpF, _⟩
      exact ⟨p, hpF⟩
    set η := F.inf' hF_ne (fun p => r p / 2)
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro p _
      exact half_pos (hr_pos p)
    have hbig_comp : IsCompact {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ Rstar + η / 2} := by
      have hunion_comp : IsCompact (⋃ p ∈ F, {q ∈ Comp n f p.1 | chainDist n f p.1 q ≤ r p}) :=
        F.isCompact_biUnion fun p _ => hr_comp p
      refine hunion_comp.of_isClosed_subset (isClosed_closedChainBall hf y₀ (Rstar + η / 2)) ?_
      intro q hq
      have hcd_lt : chainDist n f y₀ q < Rstar + η := by linarith [hq.2]
      have hreach : Reachable n f y₀ q := hq.1
      obtain ⟨L, hL_ch, hL_lt⟩ := (csInf_lt_iff ⟨0, fun _ h => h.nonneg⟩ hreach).mp hcd_lt
      by_cases hLR : L ≤ Rstar
      · have hqK : q ∈ Kstar := ⟨hq.1, le_trans (chainDist_le_of_chain hL_ch) hLR⟩
        have hmem := hF_cov hqK
        simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
        rcases hmem with ⟨p, hpF, hqU⟩
        have hp_reach : Reachable n f y₀ p.1 := p.2.1
        refine ⟨p, hpF, hp_reach.symm.trans hqU.1, le_of_lt (lt_trans hqU.2 (by linarith [hr_pos p]))⟩
      · push Not at hLR
        obtain ⟨z, hz1, hz2⟩ := hL_ch.intermediate Rstar hRstar_nonneg (le_of_lt hLR)
        have hzK : z ∈ Kstar := ⟨⟨Rstar, hz1⟩, chainDist_le_of_chain hz1⟩
        have hmem := hF_cov hzK
        simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
        rcases hmem with ⟨p, hpF, hzU⟩
        have hp_reach : Reachable n f y₀ p.1 := p.2.1
        refine ⟨p, hpF, hp_reach.symm.trans hreach, ?_⟩
        have hpz : Reachable n f p.1 z := hp_reach.symm.trans hzU.1
        have hzq : Reachable n f z q := ⟨L - Rstar, hz2⟩
        have htri := chainDist_triangle hpz hzq
        have hzq_le : chainDist n f z q ≤ L - Rstar := chainDist_le_of_chain hz2
        have hη_le : η ≤ r p / 2 := Finset.inf'_le _ hpF
        linarith [hzU.2]
    have hmemS : Rstar + η / 2 ∈ S := ⟨by linarith, hbig_comp⟩
    have hle := le_csSup hbdd hmemS
    linarith
  rw [not_bddAbove_iff] at hnot_bdd
  obtain ⟨R', hR'S, hR'_gt⟩ := hnot_bdd R
  exact hR'S.2.of_isClosed_subset (isClosed_closedChainBall hf y₀ R)
    (fun q hq => ⟨hq.1, le_trans hq.2 (le_of_lt hR'_gt)⟩)

/-! ### Section 4: Smooth product bump and local Euclidean mollification -/

def bump1D (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) where
  rIn := r / 4
  rOut := r / 2
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

def prodBump (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Model n) : ℝ :=
  ∏ j : Fin n, (bump1D r hr (z j).re) * (bump1D r hr (z j).im)

lemma prodBump_contDiff (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (prodBump n r hr) := by
  unfold prodBump
  have hterm : ∀ j : Fin n, ContDiff ℝ ∞ (fun z : Model n => (bump1D r hr (z j).re) * (bump1D r hr (z j).im)) := by
    intro j
    have hre : ContDiff ℝ ∞ (fun z : Model n => (z j).re) :=
      Complex.reCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff
    have him : ContDiff ℝ ∞ (fun z : Model n => (z j).im) :=
      Complex.imCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) j).contDiff
    exact ((bump1D r hr).contDiff.comp hre).mul ((bump1D r hr).contDiff.comp him)
  suffices ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun z : Model n => ∏ j ∈ s, (bump1D r hr (z j).re) * (bump1D r hr (z j).im)) from
    this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using contDiff_const
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    exact (hterm a).mul ih

lemma prodBump_nonneg (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Model n) :
    0 ≤ prodBump n r hr z := by
  unfold prodBump
  exact Finset.prod_nonneg fun j _ => mul_nonneg (bump1D r hr).nonneg (bump1D r hr).nonneg

lemma prodBump_le_one (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Model n) :
    prodBump n r hr z ≤ 1 := by
  unfold prodBump
  exact Finset.prod_le_one (fun j _ => mul_nonneg (bump1D r hr).nonneg (bump1D r hr).nonneg)
    (fun j _ => mul_le_one₀ (bump1D r hr).le_one (bump1D r hr).nonneg (bump1D r hr).le_one)

lemma prodBump_eq_one_of_norm_le (n : ℕ) (r : ℝ) (hr : 0 < r) {z : Model n}
    (hz : ‖z‖ ≤ r / 4) : prodBump n r hr z = 1 := by
  unfold prodBump
  refine Finset.prod_eq_one fun j _ => ?_
  have hj : ‖z j‖ ≤ r / 4 := le_trans (norm_le_pi_norm z j) hz
  have hre : (z j).re ∈ Metric.closedBall (0 : ℝ) (bump1D r hr).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact le_trans (Complex.abs_re_le_norm (z j)) hj
  have him : (z j).im ∈ Metric.closedBall (0 : ℝ) (bump1D r hr).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact le_trans (Complex.abs_im_le_norm (z j)) hj
  rw [(bump1D r hr).one_of_mem_closedBall hre, (bump1D r hr).one_of_mem_closedBall him, mul_one]

lemma prodBump_eq_zero_of_norm_ge (n : ℕ) (r : ℝ) (hr : 0 < r) {z : Model n}
    (hz : r ≤ ‖z‖) : prodBump n r hr z = 0 := by
  have hpi : ∃ j : Fin n, r ≤ ‖z j‖ := by
    by_contra hno
    push Not at hno
    have hlt : ‖z‖ < r := by
      rw [pi_norm_lt_iff hr]
      exact hno
    linarith
  obtain ⟨j, hj⟩ := hpi
  have htri : ‖z j‖ ≤ |(z j).re| + |(z j).im| := by
    have hdecomp : z j = ((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I := (Complex.re_add_im (z j)).symm
    calc ‖z j‖ = ‖((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I‖ := by rw [← hdecomp]
      _ ≤ ‖((z j).re : ℂ)‖ + ‖((z j).im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(z j).re| + |(z j).im| := by simp
  unfold prodBump
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  by_cases hre : r / 2 ≤ |(z j).re|
  · have h0 : bump1D r hr (z j).re = 0 := by
      apply (bump1D r hr).zero_of_le_dist
      simpa [bump1D, Real.dist_eq] using hre
    rw [h0, zero_mul]
  · have him : r / 2 ≤ |(z j).im| := by linarith
    have h0 : bump1D r hr (z j).im = 0 := by
      apply (bump1D r hr).zero_of_le_dist
      simpa [bump1D, Real.dist_eq] using him
    rw [h0, mul_zero]

lemma prodBump_hasCompactSupport (n : ℕ) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (prodBump n r hr) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Model n) r) ?_
  intro z hz
  rw [Function.mem_support] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hz (prodBump_eq_zero_of_norm_ge n r hr (le_of_lt hgt))

lemma prodBump_integral_pos (n : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < ∫ z : Model n, prodBump n r hr z := by
  have hint : Integrable (prodBump n r hr) volume :=
    (prodBump_contDiff n r hr).continuous.integrable_of_hasCompactSupport
      (prodBump_hasCompactSupport n r hr)
  have hball_meas : MeasurableSet (Metric.ball (0 : Model n) (r / 4)) :=
    Metric.isOpen_ball.measurableSet
  have hle : ∫ z in Metric.ball (0 : Model n) (r / 4), prodBump n r hr z ≤
      ∫ z : Model n, prodBump n r hr z :=
    setIntegral_le_integral hint (ae_of_all _ (prodBump_nonneg n r hr))
  have heq : ∫ z in Metric.ball (0 : Model n) (r / 4), prodBump n r hr z =
      ∫ _ in Metric.ball (0 : Model n) (r / 4), (1 : ℝ) := by
    refine setIntegral_congr_fun hball_meas fun z hz => ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact prodBump_eq_one_of_norm_le n r hr (le_of_lt hz)
  have hpos_meas : 0 < (volume (Metric.ball (0 : Model n) (r / 4))).toReal := by
    have hne : volume (Metric.ball (0 : Model n) (r / 4)) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by linarith))).ne'
    have htop : volume (Metric.ball (0 : Model n) (r / 4)) ≠ ⊤ :=
      measure_ball_lt_top.ne
    exact ENNReal.toReal_pos hne htop
  rw [heq, setIntegral_const, smul_eq_mul, mul_one] at hle
  exact lt_of_lt_of_le hpos_meas hle

def normBump (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Model n) : ℝ :=
  prodBump n δ hδ z / ∫ w : Model n, prodBump n δ hδ w

lemma normBump_contDiff (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ ∞ (normBump n δ hδ) :=
  (prodBump_contDiff n δ hδ).div_const _

lemma normBump_norm_lt_of_ne_zero (n : ℕ) (δ : ℝ) (hδ : 0 < δ) {z : Model n}
    (hz : normBump n δ hδ z ≠ 0) : ‖z‖ < δ := by
  by_contra hge
  push Not at hge
  apply hz
  unfold normBump
  rw [prodBump_eq_zero_of_norm_ge n δ hδ hge, zero_div]

lemma normBump_hasCompactSupport (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (normBump n δ hδ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Model n) δ) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_lt (normBump_norm_lt_of_ne_zero n δ hδ hz)

lemma normBump_nonneg (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (z : Model n) : 0 ≤ normBump n δ hδ z :=
  div_nonneg (prodBump_nonneg n δ hδ z) (le_of_lt (prodBump_integral_pos n δ hδ))

lemma normBump_integrable (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : Integrable (normBump n δ hδ) volume :=
  (normBump_contDiff n δ hδ).continuous.integrable_of_hasCompactSupport (normBump_hasCompactSupport n δ hδ)

lemma normBump_integral_eq_one (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∫ z : Model n, normBump n δ hδ z = 1 := by
  unfold normBump
  rw [integral_div, div_self (prodBump_integral_pos n δ hδ).ne']

lemma mollify_chart {f : Y → ℝ} (hf : potential n f) (y₀ : Y) (c : Chart n Y)
    {x₀ : Model n} {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hball : Metric.closedBall x₀ r ⊆ c.val.target)
    (hcomp : c.val.symm '' Metric.closedBall x₀ r ⊆ Comp n f y₀) :
    ∃ ρ_smooth : Model n → ℝ,
      ContDiff ℝ ∞ ρ_smooth ∧
      (∀ x ∈ Metric.closedBall x₀ (r / 2),
        |ρ_smooth x - chainDist n f y₀ (c.val.symm x)| ≤ τ) ∧
      (∀ x ∈ Metric.closedBall x₀ (r / 2), ∀ v : Model n,
        |fderiv ℝ ρ_smooth x v| ≤ 2 * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
  have hB_comp : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hρ_cont : ContinuousOn (fun z => chainDist n f y₀ (c.val.symm z)) (Metric.closedBall x₀ r) :=
    (continuousOn_chainDist hf y₀).comp (c.val.continuousOn_invFun.mono hball)
      (fun z hz => hcomp ⟨z, hz, rfl⟩)
  have hρ_uc : UniformContinuousOn (fun z => chainDist n f y₀ (c.val.symm z)) (Metric.closedBall x₀ r) :=
    hB_comp.uniformContinuousOn_of_continuous hρ_cont
  rw [Metric.uniformContinuousOn_iff] at hρ_uc
  obtain ⟨δ_uc, hδ_uc, hδ_uc_spec⟩ := hρ_uc τ hτ
  have hbm := metric_bounds_on_compact (hf.2 c).1 c.val.open_target
    (fun z hz => ((hf.2 c).2 z hz).1) hB_comp hball
  obtain ⟨δ_m1, hδ_m1, hδ_m1_spec⟩ := hbm.2 (1 / 3) (by norm_num)
  obtain ⟨δ_m2, hδ_m2, hδ_m2_spec⟩ := hbm.2 (5 / 4) (by norm_num)
  let δ := min (r / 4) (min δ_uc δ_m1)
  have hδ : 0 < δ := lt_min (by linarith) (lt_min hδ_uc hδ_m1)
  let η : Model n → ℝ := normBump n δ hδ
  have hη_cd : ContDiff ℝ ∞ η := normBump_contDiff n δ hδ
  have hη_cs : HasCompactSupport η := normBump_hasCompactSupport n δ hδ
  have hη_nonneg : ∀ z, 0 ≤ η z := normBump_nonneg n δ hδ
  have hη_int : Integrable η volume := normBump_integrable n δ hδ
  have hη_one : ∫ z, η z = 1 := normBump_integral_eq_one n δ hδ
  have hη_supp : ∀ z, η z ≠ 0 → ‖z‖ < δ := fun z hz => normBump_norm_lt_of_ne_zero n δ hδ hz
  let g : Model n → ℝ := (Metric.closedBall x₀ r).indicator (fun z => chainDist n f y₀ (c.val.symm z))
  have hg_int : Integrable g volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact hρ_cont.integrableOn_compact hB_comp
  let ρ_smooth : Model n → ℝ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hρs_cd : ContDiff ℝ ∞ ρ_smooth :=
    hη_cs.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) (n := (⊤ : ℕ∞))
      hη_cd hg_int.locallyIntegrable
  have hbdd_g : ∃ C, ∀ z, ‖g z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hB_comp.exists_bound_of_continuousOn hρ_cont
    refine ⟨max C 0, fun z => ?_⟩
    dsimp only [g]
    by_cases hz : z ∈ Metric.closedBall x₀ r
    · rw [Set.indicator_of_mem hz]; exact le_trans (hC z hz) (le_max_left _ _)
    · rw [Set.indicator_of_notMem hz, norm_zero]; exact le_max_right _ _
  obtain ⟨Cg, hCg⟩ := hbdd_g
  have hint_at : ∀ u : Model n, Integrable (fun y => η y * g (u - y)) volume := fun u => by
    have hmeas : AEStronglyMeasurable (fun y => η y * g (u - y)) volume :=
      hη_cd.continuous.aestronglyMeasurable.mul
        (hg_int.comp_sub_left u).aestronglyMeasurable
    refine (hη_int.norm.const_mul Cg).mono' hmeas (ae_of_all _ fun y => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hCg (u - y)) (norm_nonneg _)
  refine ⟨ρ_smooth, hρs_cd, ?_, ?_⟩
  · -- Part 1: |ρ_smooth x - ρ x| ≤ τ on closedBall x₀ (r/2)
    intro x hx
    have hxB : x ∈ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (by linarith) hx
    have hgx : g x = chainDist n f y₀ (c.val.symm x) := Set.indicator_of_mem hxB _
    rw [← hgx]
    have hdiff_eq : ρ_smooth x - g x = ∫ y, η y * (g (x - y) - g x) := by
      have hconv : ρ_smooth x = ∫ y, η y * g (x - y) := by
        simp [ρ_smooth, MeasureTheory.convolution_def]
      rw [hconv]
      have hconst : g x = ∫ y, η y * g x := by
        rw [integral_mul_const, hη_one, one_mul]
      conv_lhs => rw [hconst]
      rw [← integral_sub (hint_at x) (hη_int.mul_const (g x))]
      congr 1; ext y; ring
    rw [hdiff_eq]
    calc |∫ y, η y * (g (x - y) - g x)|
        ≤ ∫ y, ‖η y * (g (x - y) - g x)‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y => η y * (g (x - y) - g x))
      _ ≤ ∫ y, η y * τ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hη_int.mul_const τ) (ae_of_all _ fun y => ?_)
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg (hη_nonneg y), Real.norm_eq_abs]
          by_cases hη0 : η y = 0
          · simp [hη0]
          · have hy_lt : ‖y‖ < δ := hη_supp y hη0
            have hxy_B : x - y ∈ Metric.closedBall x₀ r := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
              have htri : ‖x - y - x₀‖ ≤ ‖x - x₀‖ + ‖y‖ := by
                have : x - y - x₀ = (x - x₀) - y := by abel
                rw [this]; exact norm_sub_le _ _
              have hy_r : ‖y‖ < r / 4 := lt_of_lt_of_le hy_lt (min_le_left _ _)
              linarith
            have hdist_uc : dist (x - y) x < δ_uc := by
              rw [dist_eq_norm]
              have : x - y - x = -y := by abel
              rw [this, norm_neg]
              exact lt_of_lt_of_le hy_lt ((min_le_right _ _).trans (min_le_left _ _))
            have hle_τ : |g (x - y) - g x| ≤ τ := by
              dsimp only [g]
              rw [Set.indicator_of_mem hxy_B, Set.indicator_of_mem hxB]
              have hlt := hδ_uc_spec (x - y) hxy_B x hxB hdist_uc
              rw [Real.dist_eq] at hlt
              exact le_of_lt hlt
            exact mul_le_mul_of_nonneg_left hle_τ (hη_nonneg y)
      _ = τ := by rw [integral_mul_const, hη_one, one_mul]
  · -- Part 2: |fderiv ℝ ρ_smooth x v| ≤ 2 * √(metric h x v v)
    intro x hx v
    have hdiff_t : ∀ t : ℝ, 0 < t → t < min (r / 4) δ_m2 / (‖v‖ + 1) →
        |ρ_smooth (x + t • v) - ρ_smooth x| ≤
          2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
      intro t ht ht_lt
      have htv_lt : t * ‖v‖ < min (r / 4) δ_m2 := by
        have hpos : 0 < ‖v‖ + 1 := by positivity
        have h1 : t * (‖v‖ + 1) < min (r / 4) δ_m2 := (lt_div_iff₀ hpos).mp ht_lt
        nlinarith [norm_nonneg v]
      have hdiff_eq : ρ_smooth (x + t • v) - ρ_smooth x =
          ∫ y, η y * (g (x + t • v - y) - g (x - y)) := by
        have h1 : ρ_smooth (x + t • v) = ∫ y, η y * g (x + t • v - y) := by
          simp [ρ_smooth, MeasureTheory.convolution_def]
        have h2 : ρ_smooth x = ∫ y, η y * g (x - y) := by
          simp [ρ_smooth, MeasureTheory.convolution_def]
        rw [h1, h2, ← integral_sub (hint_at (x + t • v)) (hint_at x)]
        congr 1; ext y; ring
      rw [hdiff_eq]
      calc |∫ y, η y * (g (x + t • v - y) - g (x - y))|
          ≤ ∫ y, ‖η y * (g (x + t • v - y) - g (x - y))‖ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun y => η y * (g (x + t • v - y) - g (x - y)))
        _ ≤ ∫ y, η y * (2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (hη_int.mul_const _) (ae_of_all _ fun y => ?_)
            dsimp only
            rw [norm_mul, Real.norm_of_nonneg (hη_nonneg y), Real.norm_eq_abs]
            by_cases hη0 : η y = 0
            · simp [hη0]
            · have hy_lt : ‖y‖ < δ := hη_supp y hη0
              let z := x - y
              let w := x + t • v - y
              have hz_34 : z ∈ Metric.closedBall x₀ (3 * r / 4) := by
                rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
                have htri : ‖z - x₀‖ ≤ ‖x - x₀‖ + ‖y‖ := by
                  have : z - x₀ = (x - x₀) - y := by dsimp [z]; abel
                  rw [this]; exact norm_sub_le _ _
                have hy_r : ‖y‖ < r / 4 := lt_of_lt_of_le hy_lt (min_le_left _ _)
                linarith
              have hz_B : z ∈ Metric.closedBall x₀ r :=
                Metric.closedBall_subset_closedBall (by linarith) hz_34
              have hwz : w - z = t • v := by dsimp [z, w]; abel
              have hw_B : w ∈ Metric.closedBall x₀ r := by
                rw [Metric.mem_closedBall, dist_eq_norm] at hz_34 ⊢
                have htri : ‖w - x₀‖ ≤ ‖z - x₀‖ + ‖w - z‖ := by
                  have : w - x₀ = (z - x₀) + (w - z) := by abel
                  rw [this]; exact norm_add_le _ _
                rw [hwz, norm_smul, Real.norm_of_nonneg (le_of_lt ht)] at htri
                have : t * ‖v‖ < r / 4 := lt_of_lt_of_le htv_lt (min_le_left _ _)
                linarith
              have hstep_zw : Step n f (c.val.symm z) (c.val.symm w)
                  ((3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z))) := by
                have hsegB : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • z + s • w ∈ Metric.closedBall x₀ r := by
                  intro s hs
                  exact (convex_closedBall x₀ r) hz_B hw_B (sub_nonneg.mpr hs.2) hs.1 (by ring)
                refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),
                  c, z, w, hball hz_B, hball hw_B, rfl, rfl,
                  fun s hs => hball (hsegB s hs), fun s hs => ?_⟩
                let u := (1 - s) • z + s • w
                have hu_mem : u ∈ c.val.target := hball (hsegB s hs)
                have huz_norm : ‖u - z‖ < δ_m2 := by
                  have : u - z = s • (w - z) := by dsimp [u]; module
                  rw [this, norm_smul, Real.norm_of_nonneg hs.1, hwz, norm_smul,
                    Real.norm_of_nonneg (le_of_lt ht)]
                  have h1 : s * (t * ‖v‖) ≤ t * ‖v‖ :=
                    mul_le_of_le_one_left (mul_nonneg (le_of_lt ht) (norm_nonneg v)) hs.2
                  exact lt_of_le_of_lt h1 (lt_of_lt_of_le htv_lt (min_le_right _ _))
                have hm := hδ_m2_spec z hz_B u hu_mem huz_norm (w - z)
                have h94 : (1 : ℝ) + 5 / 4 = (3 / 2) ^ 2 := by norm_num
                rw [h94] at hm
                have hsq := Real.sqrt_le_sqrt hm
                rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsq
              have hreach_zw : Reachable n f (c.val.symm z) (c.val.symm w) :=
                ⟨_, Chain.single hstep_zw⟩
              have hcd_zw : chainDist n f (c.val.symm z) (c.val.symm w) ≤
                  (3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z)) :=
                chainDist_le_of_chain (Chain.single hstep_zw)
              have hrz : Reachable n f y₀ (c.val.symm z) := hcomp ⟨z, hz_B, rfl⟩
              have hrw : Reachable n f y₀ (c.val.symm w) := hcomp ⟨w, hw_B, rfl⟩
              have htri1 := chainDist_triangle hrz hreach_zw
              have htri2 := chainDist_triangle hrw hreach_zw.symm
              rw [chainDist_comm f (c.val.symm w) (c.val.symm z)] at htri2
              have hdiff_gzw : |g w - g z| ≤
                  (3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z)) := by
                dsimp only [g]
                rw [Set.indicator_of_mem hw_B, Set.indicator_of_mem hz_B, abs_le]
                exact ⟨by linarith, by linarith⟩
              have hzx_norm : ‖z - x‖ < δ_m1 := by
                have : z - x = -y := by dsimp [z]; abel
                rw [this, norm_neg]
                exact lt_of_lt_of_le hy_lt ((min_le_right _ _).trans (min_le_right _ _))
              have hxB : x ∈ Metric.closedBall x₀ r := Metric.closedBall_subset_closedBall (by linarith) hx
              have hmz_le : metric (f ∘ c.val.symm) z v v ≤
                  (4 / 3 : ℝ) * metric (f ∘ c.val.symm) x v v := by
                have := hδ_m1_spec x hxB z (hball hz_B) hzx_norm v
                linarith
              have hstep2 : (3 / 2 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) z (w - z) (w - z)) ≤
                  2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
                rw [hwz, metric_smul_both, Real.sqrt_mul (sq_nonneg t),
                  Real.sqrt_sq (le_of_lt ht)]
                have hsq1 : Real.sqrt (metric (f ∘ c.val.symm) z v v) ≤
                    Real.sqrt ((4 / 3 : ℝ) * metric (f ∘ c.val.symm) x v v) :=
                  Real.sqrt_le_sqrt hmz_le
                have hsq2 : Real.sqrt ((4 / 3 : ℝ) * metric (f ∘ c.val.symm) x v v) =
                    Real.sqrt (4 / 3 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) x v v) :=
                  Real.sqrt_mul (by norm_num) _
                have h32 : (3 / 2 : ℝ) * Real.sqrt (4 / 3 : ℝ) ≤ 2 := by
                  have hsq_le : ((3 / 2 : ℝ) * Real.sqrt (4 / 3 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
                    rw [mul_pow, Real.sq_sqrt (by norm_num)]
                    norm_num
                  nlinarith [Real.sqrt_nonneg (4 / 3 : ℝ)]
                have hsq_nn : 0 ≤ Real.sqrt (metric (f ∘ c.val.symm) x v v) := Real.sqrt_nonneg _
                calc (3 / 2 : ℝ) * (t * Real.sqrt (metric (f ∘ c.val.symm) z v v))
                    ≤ (3 / 2 : ℝ) * (t * (Real.sqrt (4 / 3 : ℝ) * Real.sqrt (metric (f ∘ c.val.symm) x v v))) := by
                      rw [← hsq2]
                      exact mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hsq1 (le_of_lt ht)) (by norm_num)
                  _ = ((3 / 2 : ℝ) * Real.sqrt (4 / 3 : ℝ)) *
                        (t * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by ring
                  _ ≤ 2 * (t * Real.sqrt (metric (f ∘ c.val.symm) x v v)) :=
                      mul_le_mul_of_nonneg_right h32 (mul_nonneg (le_of_lt ht) hsq_nn)
                  _ = 2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by ring
              exact mul_le_mul_of_nonneg_left (le_trans hdiff_gzw hstep2) (hη_nonneg y)
        _ = 2 * t * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
            rw [integral_mul_const, hη_one, one_mul]
    have hcurve : HasDerivAt (fun t : ℝ => ρ_smooth (x + t • v)) (fderiv ℝ ρ_smooth x v) 0 := by
      have h1 : HasFDerivAt ρ_smooth (fderiv ℝ ρ_smooth x) (x + (0 : ℝ) • v) := by
        simpa using (hρs_cd.differentiable (by simp) x).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
      exact h1.comp_hasDerivAt 0 h2
    have htend : Tendsto (fun t : ℝ => |t⁻¹ * (ρ_smooth (x + t • v) - ρ_smooth x)|)
        (𝓝[>] (0 : ℝ)) (𝓝 |fderiv ℝ ρ_smooth x v|) := by
      have hs := hcurve.tendsto_slope_zero_right
      simpa [slope_def_field, div_eq_inv_mul] using hs.abs
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        |t⁻¹ * (ρ_smooth (x + t • v) - ρ_smooth x)| ≤
          2 * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by
      have hpos_eps : 0 < min (r / 4) δ_m2 / (‖v‖ + 1) :=
        div_pos (lt_min (by linarith) hδ_m2) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hpos_eps] with t ht
      rw [abs_mul, abs_inv, abs_of_pos ht.1]
      have hd := hdiff_t t ht.1 ht.2
      rw [inv_mul_le_iff₀ ht.1]
      linarith
    exact le_of_tendsto htend hev

/-! ### Section 5: Smooth cutoff on a single component -/

lemma chart_bump_smooth [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    (c : Chart n Y) {x₀ : Model n} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall x₀ r ⊆ c.val.target) :
    let b : Y → ℝ := fun y => if y ∈ c.val.source then prodBump n (r / 2) (by linarith) (c.val y - x₀) else 0
    (∀ d : Chart n Y, ContDiffOn ℝ ∞ (b ∘ d.val.symm) d.val.target) ∧
    (∀ y, 0 ≤ b y) ∧
    (∀ y ∈ c.val.symm '' Metric.ball x₀ (r / 8), b y = 1) ∧
    (∀ y, b y ≠ 0 → y ∈ c.val.symm '' Metric.closedBall x₀ (r / 2)) := by
  intro b
  have hK_comp : IsCompact (c.val.symm '' Metric.closedBall x₀ (r / 2)) :=
    (isCompact_closedBall x₀ (r / 2)).image_of_continuousOn
      (c.val.continuousOn_invFun.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hball))
  have hsupp : ∀ y, b y ≠ 0 → y ∈ c.val.symm '' Metric.closedBall x₀ (r / 2) := by
    intro y hy
    by_cases hys : y ∈ c.val.source
    · dsimp [b] at hy
      rw [if_pos hys] at hy
      have hlt : ‖c.val y - x₀‖ < r / 2 := by
        by_contra hge
        push Not at hge
        exact hy (prodBump_eq_zero_of_norm_ge n (r / 2) (by linarith) hge)
      exact ⟨c.val y, by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt hlt,
        c.val.left_inv hys⟩
    · dsimp [b] at hy; rw [if_neg hys] at hy; exact False.elim (hy rfl)
  refine ⟨fun d => ?_, fun y => ?_, fun y hy => ?_, hsupp⟩
  · intro x hx
    by_cases hyK : d.val.symm x ∈ c.val.symm '' Metric.closedBall x₀ (r / 2)
    · rcases hyK with ⟨z, hz, hzy⟩
      have hxs : d.val.symm x ∈ c.val.source := by
        rw [← hzy]
        exact c.val.map_target (hball (Metric.closedBall_subset_closedBall (by linarith) hz))
      have hT_mem : d.val.symm.trans c.val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
        StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) d.property c.property
      have hT_cd : ContDiffOn ℝ ∞ (c.val ∘ d.val.symm) (d.val.symm.trans c.val).source := by
        have := hT_mem.1
        simpa [contDiffPregroupoid] using this.restrict_scalars ℝ
      have hopen := (d.val.symm.trans c.val).open_source
      have hx_src : x ∈ (d.val.symm.trans c.val).source := ⟨hx, hxs⟩
      have hT_at : ContDiffAt ℝ ∞ (c.val ∘ d.val.symm) x := hT_cd.contDiffAt (hopen.mem_nhds hx_src)
      have hcomp_cd : ContDiffAt ℝ ∞
          (fun w => prodBump n (r / 2) (by linarith) (c.val (d.val.symm w) - x₀)) x :=
        (prodBump_contDiff n (r / 2) (by linarith)).contDiffAt.comp x
          (hT_at.sub contDiffAt_const)
      have heq : b ∘ d.val.symm =ᶠ[𝓝 x]
          (fun w => prodBump n (r / 2) (by linarith) (c.val (d.val.symm w) - x₀)) := by
        filter_upwards [hopen.mem_nhds hx_src] with w hw
        have hw2 : d.val.symm w ∈ c.val.source := hw.2
        simp only [Function.comp_apply, b, if_pos hw2]
      exact (hcomp_cd.congr_of_eventuallyEq heq).contDiffWithinAt
    · have hopen_compl : IsOpen (c.val.symm '' Metric.closedBall x₀ (r / 2))ᶜ :=
        hK_comp.isClosed.isOpen_compl
      have hcont : ContinuousAt d.val.symm x := d.val.symm.continuousAt hx
      have hnhds : d.val.symm ⁻¹' (c.val.symm '' Metric.closedBall x₀ (r / 2))ᶜ ∈ 𝓝 x :=
        hcont.preimage_mem_nhds (hopen_compl.mem_nhds hyK)
      have heq : b ∘ d.val.symm =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        by_contra hne
        exact hw (hsupp (d.val.symm w) hne)
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · dsimp [b]; split_ifs
    · exact prodBump_nonneg n (r / 2) (by linarith) _
    · exact le_rfl
  · rcases hy with ⟨z, hz, rfl⟩
    have hz_tgt : z ∈ c.val.target :=
      hball (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))
    have hsrc : c.val.symm z ∈ c.val.source := c.val.map_target hz_tgt
    dsimp [b]
    rw [if_pos hsrc, c.val.right_inv hz_tgt]
    apply prodBump_eq_one_of_norm_le
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith

lemma cutoff_on_comp [CompleteSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    {f : Y → ℝ} (hf : potential n f) (y₀ : Y)
    {K : Set Y} (hK : IsCompact K) (hK_sub : K ⊆ Comp n f y₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : Y → ℝ,
      HasCompactSupport χ ∧
      (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
      (∀ y ∈ K, χ y = 1) ∧
      (∀ y, y ∉ Comp n f y₀ → χ y = 0) ∧
      (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
      (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
        |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
  -- Bound chainDist on compact K
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, chainDist n f y₀ y ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨y, hyK, hymax⟩ := hK.exists_isMaxOn hKne ((continuousOn_chainDist hf y₀).mono hK_sub)
      exact ⟨chainDist n f y₀ y, chainDist_nonneg f y₀ y,
        fun z hz => isMaxOn_iff.mp hymax z hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne; exact ⟨0, le_rfl, fun _ h => False.elim h⟩
  obtain ⟨M, hM0, hM_spec⟩ := hM_exists
  -- Fixed 1D cutoff φ₀ : ℝ → ℝ (1 on [-1, 1], 0 outside (-2, 2))
  let φ₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hφ₀_deriv_cont : Continuous (deriv φ₀) :=
    (φ₀.contDiff : ContDiff ℝ ∞ φ₀).continuous_deriv (by simp)
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : ℝ) 2).exists_bound_of_continuousOn
    hφ₀_deriv_cont.continuousOn
  set L := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ₀_deriv_le : ∀ t : ℝ, |deriv φ₀ t| ≤ L := by
    intro t
    by_cases ht : |t| ≤ 2
    · have hmem : t ∈ Metric.closedBall (0 : ℝ) 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using ht
      exact le_trans (by simpa [Real.norm_eq_abs] using hL₀ t hmem) (le_max_left _ _)
    · push Not at ht
      have hev : (φ₀ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        apply φ₀.zero_of_le_dist
        simpa [φ₀, Real.dist_eq] using le_of_lt hs
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_of_lt hL_pos
  -- Choose R large enough
  set R := max (M + 2) (3 * L / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_M : M + 2 ≤ R := le_max_left _ _
  have hR_eps : 3 * L / R ≤ ε := by
    have h1 : 3 * L / ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_le_iff₀ hR_pos]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  -- Compact ball C = {q ∈ Comp y₀ | chainDist y₀ q ≤ 3*R}
  set C := {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 3 * R}
  set U := {q ∈ Comp n f y₀ | chainDist n f y₀ q < 3 * R}
  have hC_comp : IsCompact C := isCompact_closedChainBall hf y₀ (3 * R)
  have hU_open : IsOpen U := by
    have h1 := (continuousOn_chainDist hf y₀).isOpen_inter_preimage
      (isOpen_comp hf y₀) (isOpen_Iio (a := 3 * R))
    simpa [U, Set.inter_def] using h1
  -- Cover C by finitely many chart balls whose closed balls stay in Comp y₀
  have hcov_pt : ∀ p ∈ C, ∃ (c : Chart n Y) (r : ℝ), 0 < r ∧
      p ∈ c.val.source ∧ Metric.closedBall (c.val p) r ⊆ c.val.target ∧
      c.val.symm '' Metric.closedBall (c.val p) r ⊆ Comp n f y₀ := by
    intro p hp
    let c : Chart n Y := ⟨chartAt (Model n) p, chart_mem_atlas (Model n) p⟩
    have hp_src : p ∈ c.val.source := mem_chart_source (Model n) p
    have hxp : c.val p ∈ c.val.target := c.val.map_source hp_src
    have hopen_int : IsOpen (c.val.target ∩ c.val.symm ⁻¹' Comp n f y₀) := by
      have hpre := c.val.continuousOn_invFun.isOpen_inter_preimage c.val.open_target
        (isOpen_comp hf y₀)
      exact hpre
    have hxp_int : c.val p ∈ c.val.target ∩ c.val.symm ⁻¹' Comp n f y₀ :=
      ⟨hxp, by simpa [c.val.left_inv hp_src] using hp.1⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen_int (c.val p) hxp_int
    refine ⟨c, δ / 2, half_pos hδ, hp_src, ?_, ?_⟩
    · intro z hz
      exact (hsub (Metric.closedBall_subset_ball (by linarith) hz)).1
    · rintro q ⟨z, hz, rfl⟩
      exact (hsub (Metric.closedBall_subset_ball (by linarith) hz)).2
  choose ch rad hrad_pos hp_src hball_tgt hball_comp using fun p : C => hcov_pt p.1 p.2
  set V : C → Set Y := fun p => (ch p).val.symm '' Metric.ball ((ch p).val p.1) (rad p / 8)
  have hV_open : ∀ p : C, IsOpen (V p) := by
    intro p
    have hsub : Metric.ball ((ch p).val p.1) (rad p / 8) ⊆ (ch p).val.target :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p]))).trans (hball_tgt p)
    exact (ch p).val.isOpen_image_symm_of_subset_target Metric.isOpen_ball hsub
  have hC_cov : C ⊆ ⋃ p : C, V p := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (ch ⟨p, hp⟩).val p,
      Metric.mem_ball_self (by linarith [hrad_pos ⟨p, hp⟩]), (ch ⟨p, hp⟩).val.left_inv (hp_src ⟨p, hp⟩)⟩
  obtain ⟨F, hF_cov⟩ := hC_comp.elim_finite_subcover V hV_open hC_cov
  -- Build bump functions b_p and partition of unity ψ_p on an open neighborhood W of C
  set b : C → Y → ℝ := fun p y =>
    if y ∈ (ch p).val.source then
      prodBump n (rad p / 2) (by linarith [hrad_pos p]) ((ch p).val y - (ch p).val p.1)
    else 0
  have hb_props : ∀ p : C,
      (∀ d : Chart n Y, ContDiffOn ℝ ∞ (b p ∘ d.val.symm) d.val.target) ∧
      (∀ y, 0 ≤ b p y) ∧
      (∀ y ∈ V p, b p y = 1) ∧
      (∀ y, b p y ≠ 0 → y ∈ (ch p).val.symm '' Metric.closedBall ((ch p).val p.1) (rad p / 2)) :=
    fun p => chart_bump_smooth (ch p) (hrad_pos p) (hball_tgt p)
  set S : Y → ℝ := fun y => ∑ p ∈ F, b p y
  have hS_pos_C : ∀ y ∈ C, 0 < S y := by
    intro y hy
    have hmem := hF_cov hy
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨p, hpF, hyV⟩
    have hbp : b p y = 1 := (hb_props p).2.2.1 y hyV
    have hle : b p y ≤ S y := Finset.single_le_sum (fun q _ => (hb_props q).2.1 y) hpF
    linarith
  have hS_cd : ∀ d : Chart n Y, ContDiffOn ℝ ∞ (S ∘ d.val.symm) d.val.target := by
    intro d
    have heq : S ∘ d.val.symm = fun x => ∑ p ∈ F, (b p ∘ d.val.symm) x := by ext x; simp [S]
    rw [heq]
    exact ContDiffOn.sum fun p _ => (hb_props p).1 d
  set ψ : C → Y → ℝ := fun p y => b p y / S y
  have hψ_nonneg : ∀ p y, y ∈ C → 0 ≤ ψ p y := fun p y hy =>
    div_nonneg ((hb_props p).2.1 y) (le_of_lt (hS_pos_C y hy))
  have hψ_sum : ∀ y ∈ C, ∑ p ∈ F, ψ p y = 1 := by
    intro y hy
    dsimp [ψ]
    rw [← Finset.sum_div, div_self (hS_pos_C y hy).ne']
  -- Bound |dψ_p|_g on each compact support piece K_p = closedBall (ch p p) (rad p / 2)
  have hψ_grad_bound : ∀ p ∈ F, ∃ B_p : ℝ, 0 ≤ B_p ∧
      ∀ x ∈ Metric.closedBall ((ch p).val p.1) (rad p / 2),
        (ch p).val.symm x ∈ U →
        ∀ v : Model n,
          |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v| ≤
            B_p * Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) := by
    intro p _
    set K_p := Metric.closedBall ((ch p).val p.1) (rad p / 2)
    have hKp_comp : IsCompact K_p := isCompact_closedBall _ _
    have hKp_sub : K_p ⊆ (ch p).val.target :=
      (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p])).trans (hball_tgt p)
    have hbm := metric_bounds_on_compact (hf.2 (ch p)).1 (ch p).val.open_target
      (fun z hz => ((hf.2 (ch p)).2 z hz).1) hKp_comp hKp_sub
    obtain ⟨c₁, _, hc1_pos, _, hc1_spec⟩ := hbm.1
    -- Bound ‖fderiv ℝ (ψ p ∘ c⁻¹) x‖ on K_p ∩ (c⁻¹ ⁻¹' C)
    set K_pC := K_p ∩ (ch p).val.symm ⁻¹' C
    have hKpC_comp : IsCompact K_pC := by
      have hcl : IsClosed K_pC :=
        ((ch p).val.continuousOn_invFun.mono hKp_sub).preimage_isClosed_of_isClosed
          Metric.isClosed_closedBall (isClosed_closedChainBall hf y₀ (3 * R))
      exact hKp_comp.of_isClosed_subset hcl Set.inter_subset_left
    have hψ_cd_on : ∀ x ∈ K_pC, ContDiffAt ℝ ∞ (ψ p ∘ (ch p).val.symm) x := by
      intro x hx
      have hxt : x ∈ (ch p).val.target := hKp_sub hx.1
      have hS_pos : 0 < (S ∘ (ch p).val.symm) x := hS_pos_C _ hx.2
      have hb_at : ContDiffAt ℝ ∞ (b p ∘ (ch p).val.symm) x :=
        ((hb_props p).1 (ch p)).contDiffAt ((ch p).val.open_target.mem_nhds hxt)
      have hS_at : ContDiffAt ℝ ∞ (S ∘ (ch p).val.symm) x :=
        (hS_cd (ch p)).contDiffAt ((ch p).val.open_target.mem_nhds hxt)
      exact hb_at.div hS_at hS_pos.ne'
    have hderiv_cont : ContinuousOn (fun x => ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x‖) K_pC := by
      intro x hx
      have hcd := hψ_cd_on x hx
      have hf' : ContDiffAt ℝ ∞ (fderiv ℝ (ψ p ∘ (ch p).val.symm)) x := by
        simpa using hcd.fderiv_right (m := ∞) (by simp)
      exact hf'.continuousAt.norm.continuousWithinAt
    obtain ⟨D_p, hD_p⟩ := hKpC_comp.exists_bound_of_continuousOn hderiv_cont
    refine ⟨max D_p 0 / Real.sqrt c₁, div_nonneg (le_max_right _ _) (Real.sqrt_nonneg _),
      fun x hx hxU v => ?_⟩
    have hxC : (ch p).val.symm x ∈ C := ⟨hxU.1, le_of_lt hxU.2⟩
    have hnorm_le : ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x‖ ≤ max D_p 0 := by
      have h1 := hD_p x ⟨hx, hxC⟩
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1 (le_max_left _ _)
    have hval_le : |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v| ≤ max D_p 0 * ‖v‖ := by
      calc |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v|
          = ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (ψ p ∘ (ch p).val.symm) x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ ≤ max D_p 0 * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v)
    have hmet_lo : Real.sqrt c₁ * ‖v‖ ≤ Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) := by
      calc Real.sqrt c₁ * ‖v‖ = Real.sqrt (c₁ * ‖v‖ ^ 2) := by
            rw [Real.sqrt_mul (le_of_lt hc1_pos), Real.sqrt_sq (norm_nonneg v)]
        _ ≤ Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) :=
            Real.sqrt_le_sqrt (hc1_spec x hx v).1
    have hsq_pos : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc1_pos
    calc |fderiv ℝ (ψ p ∘ (ch p).val.symm) x v|
        ≤ max D_p 0 * ‖v‖ := hval_le
      _ = (max D_p 0 / Real.sqrt c₁) * (Real.sqrt c₁ * ‖v‖) := by field_simp
      _ ≤ (max D_p 0 / Real.sqrt c₁) * Real.sqrt (metric (f ∘ (ch p).val.symm) x v v) :=
          mul_le_mul_of_nonneg_left hmet_lo (div_nonneg (le_max_right _ _) (le_of_lt hsq_pos))
  choose B_p hBp_nn hBp_spec using fun p : F => hψ_grad_bound p.1 p.2
  set B_sum : ℝ := ∑ p : F, B_p p
  have hBsum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun p _ => hBp_nn p
  set τ : ℝ := min (1 / 4) (1 / (B_sum + 1))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos zero_lt_one (by linarith))
  -- Mollify chainDist in each chart p ∈ F with accuracy τ
  choose ρ_loc hρ_cd hρ_close hρ_grad using fun p : F =>
    mollify_chart hf y₀ (ch p.1) (hrad_pos p.1) hτ_pos (hball_tgt p.1) (hball_comp p.1)
  -- Glue into ρ_tilde on Y
  set term : F → Y → ℝ := fun p y =>
    if y ∈ (ch p.1).val.source then ψ p.1 y * ρ_loc p ((ch p.1).val y) else 0
  set ρ_tilde : Y → ℝ := fun y => ∑ p : F, term p y
  -- Smoothness and derivative of each term on U in ANY chart d
  have hterm_cd : ∀ (p : F) (d : Chart n Y) (x : Model n),
      x ∈ d.val.target → d.val.symm x ∈ U →
      ContDiffAt ℝ ∞ (term p ∘ d.val.symm) x := by
    intro p d x hx hxU
    have hxC : d.val.symm x ∈ C := ⟨hxU.1, le_of_lt hxU.2⟩
    have hK_comp : IsCompact ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((ch p.1).val.continuousOn_invFun.mono
          ((Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1])).trans (hball_tgt p.1)))
    by_cases hyK : d.val.symm x ∈ (ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)
    · rcases hyK with ⟨z, hz, hzy⟩
      have hxs : d.val.symm x ∈ (ch p.1).val.source := by
        rw [← hzy]
        exact (ch p.1).val.map_target
          (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))
      have hT_mem : d.val.symm.trans (ch p.1).val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
        StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) d.property (ch p.1).property
      have hT_cd : ContDiffOn ℝ ∞ ((ch p.1).val ∘ d.val.symm) (d.val.symm.trans (ch p.1).val).source := by
        simpa [contDiffPregroupoid] using hT_mem.1.restrict_scalars ℝ
      have hopen := (d.val.symm.trans (ch p.1).val).open_source
      have hx_src : x ∈ (d.val.symm.trans (ch p.1).val).source := ⟨hx, hxs⟩
      have hT_at : ContDiffAt ℝ ∞ ((ch p.1).val ∘ d.val.symm) x := hT_cd.contDiffAt (hopen.mem_nhds hx_src)
      have hb_at : ContDiffAt ℝ ∞ (b p.1 ∘ d.val.symm) x :=
        ((hb_props p.1).1 d).contDiffAt (d.val.open_target.mem_nhds hx)
      have hS_at : ContDiffAt ℝ ∞ (S ∘ d.val.symm) x :=
        (hS_cd d).contDiffAt (d.val.open_target.mem_nhds hx)
      have hψ_at : ContDiffAt ℝ ∞ (ψ p.1 ∘ d.val.symm) x :=
        hb_at.div hS_at (hS_pos_C _ hxC).ne'
      have hρ_at : ContDiffAt ℝ ∞ (fun w => ρ_loc p ((ch p.1).val (d.val.symm w))) x :=
        (hρ_cd p).contDiffAt.comp x hT_at
      have heq : term p ∘ d.val.symm =ᶠ[𝓝 x]
          fun w => (ψ p.1 ∘ d.val.symm) w * ρ_loc p ((ch p.1).val (d.val.symm w)) := by
        filter_upwards [hopen.mem_nhds hx_src] with w hw
        have hw2 : d.val.symm w ∈ (ch p.1).val.source := hw.2
        simp only [Function.comp_apply, term, if_pos hw2]
      exact (hψ_at.mul hρ_at).congr_of_eventuallyEq heq
    · have hopen_compl : IsOpen ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ :=
        hK_comp.isClosed.isOpen_compl
      have hnhds : d.val.symm ⁻¹' ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ ∈ 𝓝 x :=
        (d.val.symm.continuousAt hx).preimage_mem_nhds (hopen_compl.mem_nhds hyK)
      have heq : term p ∘ d.val.symm =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        simp only [Function.comp_apply, term]
        split_ifs with hws
        · have hb0 : b p.1 (d.val.symm w) = 0 := by
            by_contra hne; exact hw ((hb_props p.1).2.2.2 _ hne)
          simp [ψ, hb0]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq heq
  -- Approximation |ρ_tilde y - chainDist y₀ y| ≤ 1/4 on U
  have hρt_close : ∀ y ∈ U, |ρ_tilde y - chainDist n f y₀ y| ≤ 1 / 4 := by
    intro y hy
    have hyC : y ∈ C := ⟨hy.1, le_of_lt hy.2⟩
    have hsum1 : ∑ p : F, ψ p.1 y = 1 := by
      rw [Finset.sum_coe_sort F (fun q => ψ q y)]
      exact hψ_sum y hyC
    have hterm_eq : ∀ p : F, term p y - ψ p.1 y * chainDist n f y₀ y =
        if y ∈ (ch p.1).val.source then ψ p.1 y * (ρ_loc p ((ch p.1).val y) - chainDist n f y₀ y) else 0 := by
      intro p
      dsimp [term]
      split_ifs with hys
      · ring
      · have hb0 : b p.1 y = 0 := by
          dsimp [b]; rw [if_neg hys]
        simp [ψ, hb0]
    have hdiff : ρ_tilde y - chainDist n f y₀ y =
        ∑ p : F, (term p y - ψ p.1 y * chainDist n f y₀ y) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    rw [hdiff]
    calc |∑ p : F, (term p y - ψ p.1 y * chainDist n f y₀ y)|
        ≤ ∑ p : F, |term p y - ψ p.1 y * chainDist n f y₀ y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : F, ψ p.1 y * τ := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [hterm_eq p]
          split_ifs with hys
          · by_cases hb0 : b p.1 y = 0
            · simp [ψ, hb0]
            · have hyK := (hb_props p.1).2.2.2 y hb0
              rcases hyK with ⟨z, hz, hzy⟩
              have hcy : (ch p.1).val y = z := by
                rw [← hzy, (ch p.1).val.right_inv
                  (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))]
              have hcl := hρ_close p z hz
              rw [hzy] at hcl
              rw [hcy, abs_mul, abs_of_nonneg (hψ_nonneg p.1 y hyC)]
              exact mul_le_mul_of_nonneg_left hcl (hψ_nonneg p.1 y hyC)
          · simp only [abs_zero]
            exact mul_nonneg (hψ_nonneg p.1 y hyC) (le_of_lt hτ_pos)
      _ = τ := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ 1 / 4 := min_le_left _ _
  -- Gradient bound |fderiv ℝ (ρ_tilde ∘ d⁻¹) x v| ≤ 3 * √(metric (f ∘ d⁻¹) x v v) on U
  have hρt_grad : ∀ (d : Chart n Y) (x : Model n), x ∈ d.val.target → d.val.symm x ∈ U →
      ∀ v : Model n, |fderiv ℝ (ρ_tilde ∘ d.val.symm) x v| ≤
        3 * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
    intro d x hx hxU v
    have hxC : d.val.symm x ∈ C := ⟨hxU.1, le_of_lt hxU.2⟩
    set ρ0 := chainDist n f y₀ (d.val.symm x)
    -- ∑_p fderiv (ψ_p ∘ d⁻¹) x = 0 since ∑_p ψ_p = 1 on open U
    have hψ_at_d : ∀ p : F, ContDiffAt ℝ ∞ (ψ p.1 ∘ d.val.symm) x := fun p => by
      have hb_at : ContDiffAt ℝ ∞ (b p.1 ∘ d.val.symm) x :=
        ((hb_props p.1).1 d).contDiffAt (d.val.open_target.mem_nhds hx)
      have hS_at : ContDiffAt ℝ ∞ (S ∘ d.val.symm) x :=
        (hS_cd d).contDiffAt (d.val.open_target.mem_nhds hx)
      exact hb_at.div hS_at (hS_pos_C _ hxC).ne'
    have hsum_ψ_deriv : ∑ p : F, fderiv ℝ (ψ p.1 ∘ d.val.symm) x v = 0 := by
      have hnhds : d.val.symm ⁻¹' U ∈ 𝓝 x :=
        (d.val.symm.continuousAt hx).preimage_mem_nhds (hU_open.mem_nhds hxU)
      have heq : (fun w => ∑ p : F, (ψ p.1 ∘ d.val.symm) w) =ᶠ[𝓝 x] Function.const (Model n) (1 : ℝ) := by
        filter_upwards [hnhds] with w hw
        have hwC : d.val.symm w ∈ C := ⟨hw.1, le_of_lt hw.2⟩
        change ∑ p : F, ψ p.1 (d.val.symm w) = 1
        rw [Finset.sum_coe_sort F (fun q => ψ q (d.val.symm w))]
        exact hψ_sum (d.val.symm w) hwC
      have hfd := heq.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_const, fderiv_fun_sum (fun p _ => (hψ_at_d p).differentiableAt (by simp))] at hfd
      have := congrArg (fun L : Model n →L[ℝ] ℝ => L v) hfd
      simpa using this
    -- Decompose fderiv (ρ_tilde ∘ d⁻¹) x v
    have hsum_term_fd : fderiv ℝ (ρ_tilde ∘ d.val.symm) x v =
        ∑ p : F, fderiv ℝ (term p ∘ d.val.symm) x v := by
      have heq : ρ_tilde ∘ d.val.symm = fun w => ∑ p : F, (term p ∘ d.val.symm) w := by
        ext w; simp [ρ_tilde]
      rw [heq, fderiv_fun_sum (fun p _ => (hterm_cd p d x hx hxU).differentiableAt (by simp))]
      simp
    have hterm_bound : ∀ p : F,
        |fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v| ≤
          (2 * ψ p.1 (d.val.symm x) + τ * B_p p) *
            Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
      intro p
      have hK_comp : IsCompact ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((ch p.1).val.continuousOn_invFun.mono
            ((Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1])).trans (hball_tgt p.1)))
      by_cases hyK : d.val.symm x ∈ (ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2)
      · rcases hyK with ⟨z, hz, hzy⟩
        have hxs : d.val.symm x ∈ (ch p.1).val.source := by
          rw [← hzy]
          exact (ch p.1).val.map_target
            (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))
        have hT_mem : d.val.symm.trans (ch p.1).val ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
          StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Model n)) d.property (ch p.1).property
        have hT_cd : ContDiffOn ℝ ∞ ((ch p.1).val ∘ d.val.symm) (d.val.symm.trans (ch p.1).val).source := by
          simpa [contDiffPregroupoid] using hT_mem.1.restrict_scalars ℝ
        have hopen := (d.val.symm.trans (ch p.1).val).open_source
        have hx_src : x ∈ (d.val.symm.trans (ch p.1).val).source := ⟨hx, hxs⟩
        set T := (ch p.1).val ∘ d.val.symm
        have hT_at : ContDiffAt ℝ ∞ T x := hT_cd.contDiffAt (hopen.mem_nhds hx_src)
        have hTx : T x = z := by
          dsimp [T]; rw [← hzy, (ch p.1).val.right_inv
            (hball_tgt p.1 (Metric.closedBall_subset_closedBall (by linarith [hrad_pos p.1]) hz))]
        have hheq : term p ∘ d.val.symm =ᶠ[𝓝 x]
            fun w => (ψ p.1 ∘ d.val.symm) w * (ρ_loc p ∘ T) w := by
          filter_upwards [hopen.mem_nhds hx_src] with w hw
          have hw2 : d.val.symm w ∈ (ch p.1).val.source := hw.2
          simp only [Function.comp_apply, term, T, if_pos hw2]
        have hρT_diff : DifferentiableAt ℝ (ρ_loc p ∘ T) x :=
          ((hρ_cd p).differentiable (by simp) (T x)).comp x (hT_at.differentiableAt (by simp))
        have hprod : fderiv ℝ (term p ∘ d.val.symm) x v =
            ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p ∘ T) x v +
            ρ_loc p (T x) * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v := by
          rw [hheq.fderiv_eq (𝕜 := ℝ)]
          have hmul := ((hψ_at_d p).differentiableAt (by simp)).hasFDerivAt.mul hρT_diff.hasFDerivAt
          change fderiv ℝ ((ψ p.1 ∘ d.val.symm) * (ρ_loc p ∘ T)) x v = _
          rw [hmul.fderiv]
          simp [mul_comm]
        have hchain_ρ : fderiv ℝ (ρ_loc p ∘ T) x v = fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v) := by
          rw [fderiv_comp x ((hρ_cd p).differentiable (by simp) (T x)) (hT_at.differentiableAt (by simp))]
          rfl
        have hchain_ψ : fderiv ℝ (ψ p.1 ∘ d.val.symm) x v =
            fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v) := by
          have hψ_eq : ψ p.1 ∘ d.val.symm =ᶠ[𝓝 x] (ψ p.1 ∘ (ch p.1).val.symm) ∘ T := by
            filter_upwards [hopen.mem_nhds hx_src] with w hw
            have hw2 : d.val.symm w ∈ (ch p.1).val.source := hw.2
            simp only [Function.comp_apply, T]; rw [(ch p.1).val.left_inv hw2]
          have hψ_c_at : ContDiffAt ℝ ∞ (ψ p.1 ∘ (ch p.1).val.symm) (T x) := by
            have hTx_tgt : T x ∈ (ch p.1).val.target := (ch p.1).val.map_source hxs
            have hb_at := ((hb_props p.1).1 (ch p.1)).contDiffAt ((ch p.1).val.open_target.mem_nhds hTx_tgt)
            have hS_at := (hS_cd (ch p.1)).contDiffAt ((ch p.1).val.open_target.mem_nhds hTx_tgt)
            have hS_pos : 0 < (S ∘ (ch p.1).val.symm) (T x) := by
              simp only [Function.comp_apply, T]; rw [(ch p.1).val.left_inv hxs]; exact hS_pos_C _ hxC
            exact hb_at.div hS_at hS_pos.ne'
          rw [hψ_eq.fderiv_eq (𝕜 := ℝ),
            fderiv_comp x (hψ_c_at.differentiableAt (by simp)) (hT_at.differentiableAt (by simp))]
          rfl
        have hmet_eq : metric (f ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v) (fderiv ℝ T x v) =
            metric (f ∘ d.val.symm) x v v :=
          (metric_comp_biholo (fun c => (hf.2 c).1) d (ch p.1) hx hxs v).symm
        have hb1 : |fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v)| ≤
            2 * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [← hmet_eq, hTx]
          exact hρ_grad p z hz (fderiv ℝ T x v)
        have hb2 : |fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)| ≤
            B_p p * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [← hmet_eq, hTx]
          exact hBp_spec p z hz (by rwa [hzy]) (fderiv ℝ T x v)
        have hb3 : |ρ_loc p (T x) - ρ0| ≤ τ := by
          rw [hTx]; dsimp [ρ0]; rw [← hzy]
          exact hρ_close p z hz
        have hrewrite : fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v =
            ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v) +
            (ρ_loc p (T x) - ρ0) * fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v) := by
          rw [hprod, hchain_ρ, hchain_ψ]; ring
        rw [hrewrite]
        calc |ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v) +
              (ρ_loc p (T x) - ρ0) * fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)|
            ≤ |ψ p.1 (d.val.symm x) * fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v)| +
              |(ρ_loc p (T x) - ρ0) * fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)| :=
              abs_add_le _ _
          _ = ψ p.1 (d.val.symm x) * |fderiv ℝ (ρ_loc p) (T x) (fderiv ℝ T x v)| +
              |ρ_loc p (T x) - ρ0| * |fderiv ℝ (ψ p.1 ∘ (ch p.1).val.symm) (T x) (fderiv ℝ T x v)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hψ_nonneg p.1 _ hxC)]
          _ ≤ ψ p.1 (d.val.symm x) * (2 * Real.sqrt (metric (f ∘ d.val.symm) x v v)) +
              τ * (B_p p * Real.sqrt (metric (f ∘ d.val.symm) x v v)) := by
              have h1 := mul_le_mul_of_nonneg_left hb1 (hψ_nonneg p.1 _ hxC)
              have h2 := mul_le_mul hb3 hb2 (abs_nonneg _) (le_of_lt hτ_pos)
              linarith
          _ = (2 * ψ p.1 (d.val.symm x) + τ * B_p p) *
              Real.sqrt (metric (f ∘ d.val.symm) x v v) := by ring
      · have hopen_compl : IsOpen ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ :=
          hK_comp.isClosed.isOpen_compl
        have hnhds : d.val.symm ⁻¹' ((ch p.1).val.symm '' Metric.closedBall ((ch p.1).val p.1.1) (rad p.1 / 2))ᶜ ∈ 𝓝 x :=
          (d.val.symm.continuousAt hx).preimage_mem_nhds (hopen_compl.mem_nhds hyK)
        have hterm0 : term p ∘ d.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
          filter_upwards [hnhds] with w hw
          simp only [Function.comp_apply, Function.const_apply, term]
          split_ifs with hws
          · have hb0 : b p.1 (d.val.symm w) = 0 := by
              by_contra hne; exact hw ((hb_props p.1).2.2.2 _ hne)
            simp [ψ, hb0]
          · rfl
        have hψ0 : ψ p.1 ∘ d.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
          filter_upwards [hnhds] with w hw
          simp only [Function.comp_apply, Function.const_apply, ψ]
          have hb0 : b p.1 (d.val.symm w) = 0 := by
            by_contra hne; exact hw ((hb_props p.1).2.2.2 _ hne)
          simp [hb0]
        rw [hterm0.fderiv_eq (𝕜 := ℝ), hψ0.fderiv_eq (𝕜 := ℝ)]
        simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, mul_zero, sub_self, abs_zero]
        exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (hψ_nonneg p.1 _ hxC))
          (mul_nonneg (le_of_lt hτ_pos) (hBp_nn p))) (Real.sqrt_nonneg _)
    -- Sum over p ∈ F
    have hsum1 : ∑ p : F, ψ p.1 (d.val.symm x) = 1 := by
      rw [Finset.sum_coe_sort F (fun q => ψ q (d.val.symm x))]
      exact hψ_sum (d.val.symm x) hxC
    have hsub0 : fderiv ℝ (ρ_tilde ∘ d.val.symm) x v =
        ∑ p : F, (fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ψ_deriv, mul_zero, sub_zero, hsum_term_fd]
    rw [hsub0]
    calc |∑ p : F, (fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v)|
        ≤ ∑ p : F, |fderiv ℝ (term p ∘ d.val.symm) x v - ρ0 * fderiv ℝ (ψ p.1 ∘ d.val.symm) x v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : F, (2 * ψ p.1 (d.val.symm x) + τ * B_p p) *
            Real.sqrt (metric (f ∘ d.val.symm) x v v) :=
          Finset.sum_le_sum fun p _ => hterm_bound p
      _ = (2 * (∑ p : F, ψ p.1 (d.val.symm x)) + τ * B_sum) *
            Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * Real.sqrt (metric (f ∘ d.val.symm) x v v) := by
          rw [hsum1, mul_one]
          have hτB : τ * B_sum ≤ 1 := by
            have h1 : τ ≤ 1 / (B_sum + 1) := min_le_right _ _
            have h2 : (1 / (B_sum + 1)) * B_sum ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one (by linarith)]
              linarith
            exact le_trans (mul_le_mul_of_nonneg_right h1 hBsum_nn) h2
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  -- Define final cutoff χ on Comp y₀
  set χ : Y → ℝ := fun y => if y ∈ U then φ₀ (ρ_tilde y / R) else 0
  have hχ_supp : ∀ y, χ y ≠ 0 → y ∈ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} := by
    intro y hy
    by_cases hyU : y ∈ U
    · dsimp [χ] at hy; rw [if_pos hyU] at hy
      refine ⟨hyU.1, ?_⟩
      by_contra hgt; push Not at hgt
      have hcl := hρt_close y hyU
      have hrt : 2 * R ≤ ρ_tilde y := by linarith [(abs_le.mp hcl).1]
      have hdiv : 2 ≤ ρ_tilde y / R := (le_div_iff₀ hR_pos).mpr (by linarith)
      have h0 : φ₀ (ρ_tilde y / R) = 0 := by
        apply φ₀.zero_of_le_dist
        dsimp only [φ₀]
        rw [Real.dist_eq, sub_zero]
        exact le_trans hdiv (le_abs_self _)
      exact hy h0
    · dsimp [χ] at hy; rw [if_neg hyU] at hy; exact False.elim (hy rfl)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- HasCompactSupport χ
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedChainBall hf y₀ (2 * R + 1)) (fun y hy => hχ_supp y hy)
  · -- 0 ≤ χ y ∧ χ y ≤ 1
    intro y; dsimp [χ]; split_ifs
    · exact ⟨φ₀.nonneg, φ₀.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · -- ∀ y ∈ K, χ y = 1
    intro y hyK
    have hyU : y ∈ U := ⟨hK_sub hyK, by linarith [hM_spec y hyK]⟩
    dsimp [χ]; rw [if_pos hyU]
    apply φ₀.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR_pos]
    rw [div_le_one hR_pos]
    have hcl := hρt_close y hyU
    have hcd_nn : 0 ≤ chainDist n f y₀ y := chainDist_nonneg f y₀ y
    have hcd_le := hM_spec y hyK
    rw [abs_le] at hcl ⊢
    exact ⟨by linarith, by linarith⟩
  · -- ∀ y ∉ Comp y₀, χ y = 0
    intro y hy
    dsimp [χ]; rw [if_neg (fun h => hy h.1)]
  · -- ContDiffOn ℝ ∞ (χ ∘ c⁻¹) c.target
    intro c x hx
    by_cases hxU : c.val.symm x ∈ U
    · have hnhds : c.val.symm ⁻¹' U ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hU_open.mem_nhds hxU)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] (φ₀ : ℝ → ℝ) ∘ (fun w => ρ_tilde (c.val.symm w) / R) := by
        filter_upwards [hnhds] with w hw
        have hwU : c.val.symm w ∈ U := hw
        simp only [Function.comp_apply, χ, if_pos hwU]
      have hρt_at : ContDiffAt ℝ ∞ (ρ_tilde ∘ c.val.symm) x := by
        have hsum : ρ_tilde ∘ c.val.symm = fun w => ∑ p : F, (term p ∘ c.val.symm) w := by
          ext w; simp [ρ_tilde]
        rw [hsum]
        exact ContDiffAt.sum fun p _ => hterm_cd p c x hx hxU
      exact (((φ₀.contDiff : ContDiff ℝ ∞ φ₀).contDiffAt.comp x (hρt_at.div_const R)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · have hK_closed : IsClosed {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} :=
        isClosed_closedChainBall hf y₀ (2 * R + 1)
      have hx_not_K : c.val.symm x ∉ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} := by
        intro hmem; apply hxU
        refine ⟨hmem.1, ?_⟩
        linarith [hmem.2]
      have hnhds : c.val.symm ⁻¹' ({q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1}ᶜ) ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hK_closed.isOpen_compl.mem_nhds hx_not_K)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        by_contra hne
        exact hw (hχ_supp (c.val.symm w) hne)
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · -- Gradient bound |fderiv ℝ (χ ∘ c⁻¹) x v| ≤ ε * √(metric (f ∘ c⁻¹) x v v)
    intro c x hx v
    by_cases hxU : c.val.symm x ∈ U
    · have hnhds : c.val.symm ⁻¹' U ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hU_open.mem_nhds hxU)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] (φ₀ : ℝ → ℝ) ∘ (fun w => ρ_tilde (c.val.symm w) / R) := by
        filter_upwards [hnhds] with w hw
        have hwU : c.val.symm w ∈ U := hw
        simp only [Function.comp_apply, χ, if_pos hwU]
      have hρt_at : ContDiffAt ℝ ∞ (ρ_tilde ∘ c.val.symm) x := by
        have hsum : ρ_tilde ∘ c.val.symm = fun w => ∑ p : F, (term p ∘ c.val.symm) w := by
          ext w; simp [ρ_tilde]
        rw [hsum]
        exact ContDiffAt.sum fun p _ => hterm_cd p c x hx hxU
      have hρt_diff : DifferentiableAt ℝ (ρ_tilde ∘ c.val.symm) x :=
        hρt_at.differentiableAt (by simp)
      have hdiv_fd : HasFDerivAt (fun w => ρ_tilde (c.val.symm w) / R)
          ((1 / R) • fderiv ℝ (ρ_tilde ∘ c.val.symm) x) x := by
        simpa [div_eq_inv_mul, smul_eq_mul] using
          hρt_diff.hasFDerivAt.const_mul (1 / R)
      have hφ_deriv : HasDerivAt (φ₀ : ℝ → ℝ) (deriv φ₀ (ρ_tilde (c.val.symm x) / R))
          (ρ_tilde (c.val.symm x) / R) :=
        ((φ₀.contDiff : ContDiff ℝ ∞ φ₀).differentiable (by simp) _).hasDerivAt
      have hcomp_fd := hφ_deriv.comp_hasFDerivAt x hdiv_fd
      rw [heq.fderiv_eq (𝕜 := ℝ), hcomp_fd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
      have hg := hρt_grad c x hx hxU v
      have hd := hφ₀_deriv_le (ρ_tilde (c.val.symm x) / R)
      have hsq_nn : 0 ≤ Real.sqrt (metric (f ∘ c.val.symm) x v v) := Real.sqrt_nonneg _
      calc |deriv φ₀ (ρ_tilde (c.val.symm x) / R)| * ((1 / R) * |fderiv ℝ (ρ_tilde ∘ c.val.symm) x v|)
          ≤ L * ((1 / R) * (3 * Real.sqrt (metric (f ∘ c.val.symm) x v v))) := by
            refine mul_le_mul hd ?_ (by positivity) (le_of_lt hL_pos)
            exact mul_le_mul_of_nonneg_left hg (by positivity)
        _ = (3 * L / R) * Real.sqrt (metric (f ∘ c.val.symm) x v v) := by ring
        _ ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v) :=
            mul_le_mul_of_nonneg_right hR_eps hsq_nn
    · have hK_closed : IsClosed {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} :=
        isClosed_closedChainBall hf y₀ (2 * R + 1)
      have hx_not_K : c.val.symm x ∉ {q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1} := by
        intro hmem; apply hxU; exact ⟨hmem.1, by linarith [hmem.2]⟩
      have hnhds : c.val.symm ⁻¹' ({q ∈ Comp n f y₀ | chainDist n f y₀ q ≤ 2 * R + 1}ᶜ) ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hK_closed.isOpen_compl.mem_nhds hx_not_K)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        by_contra hne; exact hw (hχ_supp (c.val.symm w) hne)
      rw [heq.fderiv_eq (𝕜 := ℝ)]
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
      exact mul_nonneg (le_of_lt hε) (Real.sqrt_nonneg _)

/-! ### Section 6: Assembly across connected components (full proof of H1) -/

theorem hasCutoffExhaustion_of_potential [CompleteSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y]
    {f : Y → ℝ} (hf : potential n f) :
    ∀ (K : Set Y), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ χ : Y → ℝ,
        HasCompactSupport χ ∧
        (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧
        (∀ y ∈ K, χ y = 1) ∧
        (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ ∘ c.val.symm) c.val.target) ∧
        (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
          |fderiv ℝ (χ ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
  intro K hK ε hε
  -- Cover compact K by finitely many open components Comp y
  have hK_cov : K ⊆ ⋃ p : K, Comp n f p.1 :=
    fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Reachable.refl f p⟩
  obtain ⟨F₀, hF₀_cov⟩ := hK.elim_finite_subcover (fun p : K => Comp n f p.1)
    (fun p => isOpen_comp hf p.1) hK_cov
  -- Deduplicate components so they are pairwise disjoint
  classical
  let reps : Finset Y := (F₀.image Subtype.val).toList.foldl
    (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) ∅
  have hreps_sub : ∀ y ∈ F₀.image Subtype.val, ∃ z ∈ reps, Reachable n f z y := by
    have hinv : ∀ (l : List Y) (init : Finset Y),
        (∀ a ∈ init, ∃ z ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
          Reachable n f z a) ∧
        (∀ a ∈ l, ∃ z ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
          Reachable n f z a) := by
      intro l
      induction l with
      | nil =>
        intro init
        exact ⟨fun a ha => ⟨a, ha, Reachable.refl f a⟩, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons]
        by_cases hex : ∃ z ∈ init, Reachable n f z hd
        · rw [if_pos hex]
          obtain ⟨ih1, ih2⟩ := ih init
          refine ⟨ih1, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | htl
          · rcases hex with ⟨z₀, hz₀, hreach⟩
            obtain ⟨z, hz, hzz₀⟩ := ih1 z₀ hz₀
            exact ⟨z, hz, hzz₀.trans hreach⟩
          · exact ih2 a htl
        · rw [if_neg hex]
          obtain ⟨ih1, ih2⟩ := ih (insert hd init)
          refine ⟨fun a ha => ih1 a (Finset.mem_insert_of_mem ha), fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | htl
          · exact ih1 a (Finset.mem_insert_self a init)
          · exact ih2 a htl
    intro y hy
    exact (hinv _ ∅).2 y (Finset.mem_toList.mpr hy)
  have hreps_disj : ∀ z₁ ∈ reps, ∀ z₂ ∈ reps, z₁ ≠ z₂ → ¬ Reachable n f z₁ z₂ := by
    have hinv : ∀ (l : List Y) (init : Finset Y),
        (∀ z₁ ∈ init, ∀ z₂ ∈ init, z₁ ≠ z₂ → ¬ Reachable n f z₁ z₂) →
        ∀ z₁ ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
        ∀ z₂ ∈ l.foldl (fun acc y => if ∃ z ∈ acc, Reachable n f z y then acc else insert y acc) init,
          z₁ ≠ z₂ → ¬ Reachable n f z₁ z₂ := by
      intro l
      induction l with
      | nil => intro init h; exact h
      | cons hd tl ih =>
        intro init h
        simp only [List.foldl_cons]
        by_cases hex : ∃ z ∈ init, Reachable n f z hd
        · rw [if_pos hex]; exact ih init h
        · rw [if_neg hex]
          refine ih (insert hd init) ?_
          intro z₁ hz₁ z₂ hz₂ hne hreach
          rcases Finset.mem_insert.mp hz₁ with rfl | hz₁' <;>
          rcases Finset.mem_insert.mp hz₂ with rfl | hz₂'
          · exact hne rfl
          · exact hex ⟨z₂, hz₂', hreach.symm⟩
          · exact hex ⟨z₁, hz₁', hreach⟩
          · exact h z₁ hz₁' z₂ hz₂' hne hreach
    exact hinv _ ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
  have hK_cov_reps : K ⊆ ⋃ z ∈ reps, Comp n f z := by
    intro y hyK
    have hmem := hF₀_cov hyK
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨p, hpF, hp_reach⟩
    obtain ⟨z, hz_reps, hz_reach⟩ := hreps_sub p.1 (Finset.mem_image_of_mem Subtype.val hpF)
    exact Set.mem_iUnion₂.mpr ⟨z, hz_reps, hz_reach.trans hp_reach⟩
  -- Build cutoff χ_z on each component Comp z for z ∈ reps
  have hex_comp : ∀ z : reps, ∃ χ_z : Y → ℝ,
      HasCompactSupport χ_z ∧
      (∀ y, 0 ≤ χ_z y ∧ χ_z y ≤ 1) ∧
      (∀ y ∈ K ∩ Comp n f z.1, χ_z y = 1) ∧
      (∀ y, y ∉ Comp n f z.1 → χ_z y = 0) ∧
      (∀ c : Chart n Y, ContDiffOn ℝ ∞ (χ_z ∘ c.val.symm) c.val.target) ∧
      (∀ c : Chart n Y, ∀ x ∈ c.val.target, ∀ v : Model n,
        |fderiv ℝ (χ_z ∘ c.val.symm) x v| ≤ ε * Real.sqrt (metric (f ∘ c.val.symm) x v v)) := by
    intro z
    exact cutoff_on_comp hf z.1 (hK.inter_right (isClosed_comp hf z.1)) Set.inter_subset_right hε
  choose χ_comp hχ_cs hχ_01 hχ_one hχ_zero hχ_cd hχ_grad using hex_comp
  set χ : Y → ℝ := fun y => ∑ z : reps, χ_comp z y
  have hdisj_at : ∀ y : Y, ∀ z₁ z₂ : reps, z₁ ≠ z₂ → y ∈ Comp n f z₁.1 → y ∉ Comp n f z₂.1 := by
    intro y z₁ z₂ hne hy1 hy2
    exact hreps_disj z₁.1 z₁.2 z₂.1 z₂.2 (fun h => hne (Subtype.ext h)) (hy1.trans hy2.symm)
  refine ⟨χ, ?_, ?_, ?_, ?_, ?_⟩
  · -- HasCompactSupport χ
    have hsub : Function.support χ ⊆ ⋃ z : reps, tsupport (χ_comp z) := by
      intro y hy
      rw [Function.mem_support] at hy
      have hex : ∃ z : reps, χ_comp z y ≠ 0 := by
        by_contra hall; push Not at hall
        apply hy; simp [χ, hall]
      rcases hex with ⟨z, hz⟩
      exact Set.mem_iUnion.mpr ⟨z, subset_tsupport _ hz⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun z => hχ_cs z) hsub
  · -- 0 ≤ χ y ∧ χ y ≤ 1
    intro y
    refine ⟨Finset.sum_nonneg fun z _ => (hχ_01 z y).1, ?_⟩
    by_cases hex : ∃ z : reps, y ∈ Comp n f z.1
    · rcases hex with ⟨z₀, hz₀⟩
      have heq : χ y = χ_comp z₀ y := by
        dsimp [χ]
        rw [Finset.sum_eq_single z₀]
        · intro z _ hne; exact hχ_zero z y (hdisj_at y z₀ z hne.symm hz₀)
        · intro h; exact False.elim (h (Finset.mem_univ z₀))
      rw [heq]; exact (hχ_01 z₀ y).2
    · push Not at hex
      have heq : χ y = 0 := by
        dsimp [χ]
        exact Finset.sum_eq_zero fun z _ => hχ_zero z y (hex z)
      rw [heq]; exact zero_le_one
  · -- ∀ y ∈ K, χ y = 1
    intro y hyK
    have hmem := hK_cov_reps hyK
    simp only [Set.mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨z₀, hz₀_reps, hy_comp⟩
    set z₀' : reps := ⟨z₀, hz₀_reps⟩
    have heq : χ y = χ_comp z₀' y := by
      dsimp [χ]
      rw [Finset.sum_eq_single z₀']
      · intro z _ hne; exact hχ_zero z y (hdisj_at y z₀' z hne.symm hy_comp)
      · intro h; exact False.elim (h (Finset.mem_univ z₀'))
    rw [heq]; exact hχ_one z₀' y ⟨hyK, hy_comp⟩
  · -- ContDiffOn ℝ ∞ (χ ∘ c⁻¹) c.target
    intro c
    have heq : χ ∘ c.val.symm = fun x => ∑ z : reps, (χ_comp z ∘ c.val.symm) x := by
      ext x; simp [χ]
    rw [heq]
    exact ContDiffOn.sum fun z _ => hχ_cd z c
  · -- Gradient bound
    intro c x hx v
    by_cases hex : ∃ z : reps, c.val.symm x ∈ Comp n f z.1
    · rcases hex with ⟨z₀, hz₀⟩
      have hnhds : c.val.symm ⁻¹' Comp n f z₀.1 ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds ((isOpen_comp hf z₀.1).mem_nhds hz₀)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] χ_comp z₀ ∘ c.val.symm := by
        filter_upwards [hnhds] with w hw
        simp only [Function.comp_apply, χ]
        rw [Finset.sum_eq_single z₀]
        · intro z _ hne; exact hχ_zero z _ (hdisj_at _ z₀ z hne.symm hw)
        · intro h; exact False.elim (h (Finset.mem_univ z₀))
      rw [heq.fderiv_eq (𝕜 := ℝ)]
      exact hχ_grad z₀ c x hx v
    · push Not at hex
      have hclosed : IsClosed (⋃ z : reps, Comp n f z.1) :=
        isClosed_iUnion_of_finite fun z => isClosed_comp hf z.1
      have hnot_in : c.val.symm x ∉ ⋃ z : reps, Comp n f z.1 := by
        simp only [Set.mem_iUnion, not_exists]; exact hex
      have hnhds : c.val.symm ⁻¹' (⋃ z : reps, Comp n f z.1)ᶜ ∈ 𝓝 x :=
        (c.val.symm.continuousAt hx).preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hnot_in)
      have heq : χ ∘ c.val.symm =ᶠ[𝓝 x] Function.const (Model n) (0 : ℝ) := by
        filter_upwards [hnhds] with w hw
        simp only [Function.comp_apply, Function.const_apply, χ]
        refine Finset.sum_eq_zero fun z _ => hχ_zero z _ ?_
        intro hmem; exact hw (Set.mem_iUnion.mpr ⟨z, hmem⟩)
      rw [heq.fderiv_eq (𝕜 := ℝ)]
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, abs_zero]
      exact mul_nonneg (le_of_lt hε) (Real.sqrt_nonneg _)

end OMA.P_mo_304034_R1_H1

theorem e_mo304034_h1 : OMA.R_mo_304034_R1.H1 := by
  intro n Y _ _ _ _ f hf
  exact OMA.P_mo_304034_R1_H1.hasCutoffExhaustion_of_potential hf


end -- closes unclosed `noncomputable section` from original H1 line 9
end OMAWrap_H1

-- === H2 (proofs/mo-304034.R1.H2.lean) ===
section OMAWrap_H2
open OMA.S_mo_304034 MeasureTheory Manifold
open scoped ContDiff
namespace OMA.MO304034
noncomputable section
abbrev k0:=ℝ
abbrev k1:=ℂ
abbrev k2:=Model
abbrev k3:=Axis
abbrev k4:=Chart
abbrev k5:=Form
abbrev k6:=Complex.ofRealCLM
abbrev k7:=Complex.conjCLE
abbrev k8(𝕜 E F:Type*)[NontriviallyNormedField 𝕜][NormedAddCommGroup E][NormedSpace 𝕜 E][NormedAddCommGroup F][NormedSpace 𝕜 F]{ι:Type*}[Fintype ι](v:ι->E):=ContinuousAlternatingMap.apply 𝕜 E F v
abbrev k9{E F:Type*}[NormedAddCommGroup E][NormedSpace k0 E][NormedAddCommGroup F][NormedSpace k0 F](g:E->F)(s:Set E):=ContDiffOn k0 ∞ g s
abbrev ka{E F:Type*}[NormedAddCommGroup E][NormedSpace k0 E][NormedAddCommGroup F][NormedSpace k0 F](g:E->F)(x:E):=DifferentiableAt k0 g x
lemma kb{X:Type*}[NormedAddCommGroup X][NormedSpace k0 X]{s:Set X}{g:X->k0}(h:ContDiffOn k0 ∞ g s):ContDiffOn k0 ∞ (λ x=>(g x:k1)) s:=Complex.ofRealCLM.contDiff.comp_contDiffOn h
lemma kc{X:Type*}[TopologicalSpace X]{s:Set X}{g:X->k0}(h:ContinuousOn g s):ContinuousOn (λ x=>(g x:k1)) s:=Complex.continuous_ofReal.comp_continuousOn h
lemma kd{X:Type*}[TopologicalSpace X]{g:X->k0}(h:Continuous g):Continuous (λ x=>(g x:k1)):=Complex.continuous_ofReal.comp h
lemma ke{X:Type*}[NormedAddCommGroup X][NormedSpace k0 X]{g:X->k0}{a:X→L[k0] k0}(x:X)(h:HasFDerivAt g a x):HasFDerivAt (Complex.ofRealCLM∘g) (Complex.ofRealCLM.comp a) x:=Complex.ofRealCLM.hasFDerivAt.comp x h
abbrev kf{α E:Type*}[MeasurableSpace α][NormedAddCommGroup E](g:α->E)(μ:Measure α:=by volume_tac):=Integrable g μ
abbrev kg{α E:Type*}[MeasurableSpace α][NormedAddCommGroup E](g:α->E)(s:Set α)(μ:Measure α:=by volume_tac):=IntegrableOn g s μ
abbrev kh{α E:Type*}[MeasurableSpace α][TopologicalSpace E](g:α->E)(μ:Measure α:=by volume_tac):=AEStronglyMeasurable g μ
abbrev ki{α β:Type*}[TopologicalSpace α][Zero β](g:α->β):=HasCompactSupport g
abbrev kj{α β:Type*}[TopologicalSpace α][TopologicalSpace β](g:α->β)(s:Set α):=ContinuousOn g s
abbrev kk{α:Type*}[TopologicalSpace α](s:Set α):=IsCompact s
abbrev kl{α:Type*}[TopologicalSpace α](s:Set α):=IsOpen s
abbrev km{α:Type*}[TopologicalSpace α](s:Set α):=IsClosed s
open Real (sqrt exp smoothTransition)
open Metric (ball closedBall cauchySeq_iff isClosed_closedBall)
open Complex (I)
open ContinuousLinearMap (proj)
open ContinuousAlternatingMap (alternatizeUncurryFin alternatizeUncurryFinCLM)
open ENNReal (ofReal)
open Matrix (mulVec toLin' vecCons one_mulVec)
open Submodule (span span_le subset_span)
open Fintype (card)
open Finset (sum_empty mem_insert_self)
alias kn:=Finset.sum_congr
alias ko:=Filter.Eventually.of_forall
alias kp:=Filter.Eventually.of_forall
alias kq:=ContinuousAlternatingMap.smul_apply
alias kr:=ContinuousAlternatingMap.sub_apply
alias ks:=ContinuousAlternatingMap.add_apply
alias kt:=ContinuousAlternatingMap.alternatizeUncurryFin_apply
alias ku:=ContinuousAlternatingMap.alternatizeUncurryFin_add
alias kv:=image_eq_zero_of_notMem_tsupport
alias kw:=Set.indicator_of_notMem
alias kx:=Set.indicator_of_mem
alias ky:=isClosed_tsupport
alias kz:=mul_le_mul_of_nonneg_right
alias kA:=mul_le_mul_of_nonneg_left
alias kB:=Finset.mul_sum
alias kC:=Finset.sum_mul
alias kD:=Finset.smul_sum
alias kE:=Finset.sum_add_distrib
alias kF:=Finset.sum_sub_distrib
alias kG:=Finset.sum_neg_distrib
alias kH:=Finset.sum_comm
alias kI:=Finset.sum_eq_zero
alias kJ:=Finset.sum_eq_single
alias kK:=Finset.sum_le_sum
alias kL:=Finset.sum_nonneg
alias kM:=Finset.mem_univ
alias kN:=Finset.card_univ
alias kO:=Finset.sum_const
alias kP:=Finset.sum_ite_eq'
alias kQ:=Finset.sum_mul_sq_le_sq_mul_sq
alias kR:=Finset.sum_apply
alias kS:=Fintype.sum_prod_type
alias kT:=MeasureTheory.integral_const_mul
alias kU:=MeasureTheory.integral_congr_ae
alias kV:=MeasureTheory.integral_add
alias kW:=MeasureTheory.integral_sub
alias kX:=MeasureTheory.integral_mono
alias kY:=MeasureTheory.integral_nonneg
alias kZ:=MeasureTheory.integral_neg
alias j0:=MeasureTheory.integral_indicator
alias j1:=MeasureTheory.setIntegral_congr_fun
alias j2:=MeasureTheory.ofReal_integral_eq_lintegral_ofReal
alias j3:=Complex.star_def
alias j4:=Complex.conj_ofReal
alias j5:=Complex.ofReal_mul
alias j6:=Complex.ofReal_sub
alias j7:=Complex.ofReal_neg
alias j8:=Complex.ofReal_one
alias j9:=Complex.ofReal_zero
alias ja:=Complex.ofReal_prod
alias jb:=Complex.ofReal_sum
alias jc:=Complex.ofReal_inv
alias jd:=Complex.ofReal_natCast
alias je:=Complex.ofReal_ne_zero
alias jf:=Complex.re_ofReal_mul
alias jg:=Complex.real_smul
alias jh:=Complex.norm_real
alias ji:=Complex.norm_I
alias jj:=Complex.conj_I
alias jk:=Complex.I_sq
alias jl:=Complex.continuous_ofReal
alias jm:=closure_minimal
alias jn:=smul_eq_mul
alias jo:=smul_smul
alias jp:=smul_zero
alias jq:=zero_smul
alias jr:=one_smul
alias js:=norm_nonneg
alias jt:=norm_mul
alias ju:=norm_zero
alias jv:=norm_smul
alias jw:=norm_add_le
alias jx:=norm_sub_le
alias jy:=norm_sum_le
alias jz:=sq_nonneg
alias jA:=mul_pow
alias jB:=mul_nonneg
alias jC:=mul_pos
alias jD:=add_nonneg
alias jE:=div_nonneg
alias jF:=div_pos
alias jG:=pow_le_pow_left₀
alias jH:=mul_le_mul
alias jI:=le_max_left
alias jJ:=le_max_right
alias jK:=min_le_left
alias jL:=min_le_right
alias jM:=lt_min
alias jN:=zero_le_two
alias jO:=zero_lt_one
alias jP:=two_ne_zero
alias jQ:=Real.norm_eq_abs
alias jR:=abs_of_nonneg
alias jS:=abs_nonneg
alias jT:=Real.sqrt_pos
alias jU:=Real.sq_sqrt
alias jV:=Real.sqrt_sq
alias jW:=Real.exp_add
alias jX:=contDiffOn_infty_iff_fderiv_of_isOpen
alias jY:=contDiff_infty_iff_fderiv
alias jZ:=MeasureTheory.memLp_two_iff_integrable_sq_norm
alias m0:=aestronglyMeasurable_indicator_iff
alias m1:=MeasureTheory.aestronglyMeasurable_const
alias m2:=continuous_const
alias m3:=continuous_id
alias m4:=continuousOn_const
alias m5:=contDiff_const
alias m6:=contDiff_id
alias m7:=contDiffOn_const
alias m8:=fderiv_of_notMem_tsupport
alias m9:=fderiv_fun_mul
alias ma:=fderiv_const_apply
alias mb:=interior_subset
alias mc:=inner_add_left
alias md:=inner_add_right
alias me:=inner_sub_right
alias mf:=inner_zero_right
alias mg:=star_mul'
alias mh:=star_sum
alias mi:=star_add
alias mj:=star_star
alias ml:=map_add
alias mm:=map_sub
alias mn:=map_smul
alias mo:=map_zero
alias mq:=map_sum
alias mr:=map_mul
alias ms:=map_neg
alias mu:=map_inv₀
alias mv:=map_natCast
alias mw:=congrArg
alias mx:=ContinuousLinearMap.comp_apply
alias my:=ContinuousLinearMap.ext
alias mz:=LinearMap.coe_mk
alias mA:=LinearMap.comp_apply
alias mB:=AddHom.coe_mk
alias mC:=Pi.add_apply
alias mD:=Pi.sub_apply
alias mE:=Pi.smul_apply
alias mF:=Pi.star_apply
alias mG:=star_trivial
alias mH:=dist_eq_norm
alias mI:=dist_comm
alias mJ:=dist_nonneg
alias mK:=Metric.mem_closedBall
alias mL:=Metric.mem_ball
alias mM:=Metric.mem_closure_iff
alias mN:=Set.mem_univ
alias mO:=Set.image_subset_iff
alias mP:=MeasureTheory.ae_all_iff
alias mQ:=zsmul_eq_mul
alias mR:=nsmul_eq_mul
alias mS:=inv_mul_cancel₀
alias mT:=mul_inv_cancel₀
alias mU:=mul_div_cancel₀
alias mV:=div_mul_cancel₀
alias mW:=div_eq_mul_inv
alias mX:=mul_div_assoc
alias mY:=mul_comm
alias mZ:=mul_assoc
alias w0:=mul_left_comm
alias w1:=add_comm
alias w2:=sub_self
alias w3:=sub_zero
alias w4:=zero_sub
alias w5:=add_zero
alias w6:=zero_add
alias w7:=one_mul
alias w8:=mul_one
alias w9:=zero_mul
alias wa:=mul_zero
alias wb:=neg_mul
alias wc:=le_rfl
alias wd:=Function.comp_apply
alias we:=DirectSum.induction_on
alias wg:=DirectSum.toModule_lof
alias wh:=mem_closure_iff_seq_limit
alias wi:=isUnit_iff_ne_zero
alias wk:=Subtype.ext
alias wl:=ite_mul
alias wm:=sub_eq_add_neg
alias wn:=add_sub_cancel
alias wo:=sub_add_cancel
alias wp:=mul_add
alias wq:=mul_sub
alias wr:=sub_mul
alias ws:=Finset.prod_congr
alias wt:=Finset.prod_mul_distrib
alias wv:=Finset.sum_ite_eq
alias ww:=Finset.single_le_sum
alias wx:=dist_zero_right
alias wy:=le_of_sq_le_sq
alias wz:=inv_pos
alias wA:=norm_pos_iff
alias wB:=norm_eq_zero
alias wC:=mul_ne_zero
alias wD:=mul_left_cancel₀
alias wE:=le_antisymm
alias wF:=lt_of_lt_of_le
alias wG:=add_le_add
alias wH:=isOpen_interior
alias wI:=isCompact_closedBall
alias wJ:=tendsto_nhds_unique
alias wK:=tendsto_const_nhds
alias wL:=Metric.tendsto_atTop
alias wM:=continuous_fst
alias wN:=continuous_snd
alias wO:=continuousOn_fst
alias wP:=hasFDerivAt_const
alias wQ:=hasFDerivAt_id
alias wR:=continuous_iff_continuousAt
alias wS:=Set.not_nonempty_iff_eq_empty
alias wT:=Set.inter_subset_right
alias wU:=Set.image_mono
alias wV:=Filter.eventuallyEq_of_mem
alias wW:=Finset.aestronglyMeasurable_fun_sum
alias wX:=ContinuousLinearMap.flip_apply
alias wY:=Filter.Tendsto.mul
alias wZ:=Real.sqrt_mul
alias p0:=Real.contDiff_exp
alias p1:=Complex.continuous_re
alias p2:=Complex.re_add_im
alias p3:=Set.subset_iUnion
alias p4:=Metric.mem_sphere
alias p5:=Metric.mem_closedBall_self
alias p6:=Submodule.coe_sum
alias p7:=AlternatingMap.map_smul_univ
alias p8:=Matrix.mul_apply
alias p9:=Matrix.mul_nonsing_inv
alias pa:=Matrix.inv_eq_right_inv
alias pb:=Fintype.sum_equiv
alias pd:=Fin.append_left
alias pe:=Fin.append_right
alias pf:=sq_eq_zero_iff
alias pg:=zero_pow
alias ph:=mul_div_cancel_left₀
alias pj:=eq_neg_of_add_eq_zero_left
alias pk:=hasFDerivAt_iff_isLittleO_nhds_zero
alias pl:=MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
alias pm:=Matrix.det_mul
alias pn:=Complex.div_ofReal_re
alias po:=Matrix.one_apply
alias pp:=ContinuousAlternatingMap.compContinuousLinearMap_apply
alias pq:=Finset.mem_insert_of_mem
alias pr:=Finset.sum_insert
alias ps:=exists_contDiff_tsupport_subset
alias pt:=Finset.induction_on
alias pu:=Matrix.mulVec_mulVec
alias pv:=Matrix.det_transpose
alias pw:=Submodule.coe_smul_of_tower
alias px:=integral_conj
alias py:=smul_comm
alias pz:=le_of_tendsto_of_tendsto
alias pA:=ContinuousLinearMap.comp_zero
alias pB:=Matrix.nonsing_inv_mul
alias pC:=ContinuousAlternatingMap.alternatizeUncurryFin_smul
alias pD:=Finset.sum_div
alias pE:=Complex.mul_re
alias pF:=ContinuousLinearMap.comp_id
alias pG:=Finset.prod_eq_zero
alias pH:=pi_norm_le_iff_of_nonneg
alias pI:=continuousOn_finsetSum
alias pJ:=integral_finsetSum
alias pK:=integrable_finsetSum
alias pL:=continuousOn_finsetProd
alias pM:=tendsto_finsetSum
alias pN:=smul_apply
alias pO:=sum_apply
alias pP:=Function.comp_def
alias pQ:=Complex.ofReal_re
alias pR:=Complex.ofReal_im
alias pS:=Complex.add_re
alias pT:=Complex.sub_re
alias pU:=Real.exp_zero
alias pV:=Set.inter_subset_left
alias pW:=ENNReal.ofReal_mul
alias pX:=ENNReal.ofReal_le_ofReal
alias pY:=ENNReal.ofReal_lt_top
alias pZ:=exists_compact_subset
alias k00:=Metric.closedBall_subset_closedBall
alias k01:=Metric.ball_subset_closedBall
alias k02:=MeasureTheory.Measure.restrict_restrict
alias k03:=MeasureTheory.Measure.restrict_mono_measure
alias k04:=MeasureTheory.Measure.measure_pos_of_mem_nhds
alias k05:=Submodule.topologicalClosure_mono
alias k06:=Fintype.card_fin
alias k07:=Fintype.prod_sum
alias k08:=Real.sqrt_sq_eq_abs
alias k09:=Real.rpow_nonneg
alias k0a:=ContinuousAlternatingMap.neg_one_pow_smul_map_insertNth
alias k0b:=ContinuousLinearMap.proj_apply
alias k0c:=sub_nonneg
alias k0d:=zero_le_one
alias k0e:=Set.subset_union_left
alias k0f:=Set.subset_union_right
alias k0g:=Set.mem_iUnion
alias k0h:=Complex.conj_re
alias k0i:=inner_self_eq_norm_sq
variable {n k p q:ℕ}
def qo(v:k2 n)(i:k3 n):k0:=if i.2 then (v i.1).im else (v i.1).re
def zM(w:k3 n->k0):k2 n:=∑ i,w i•axis i
lemma q39(w:k3 n->k0)(i:Fin n):zM w i=(w (i,false):k1)+(w (i,true):k1)*I:=by simp [zM,Fintype.sum_prod_type,Finset.sum_apply,axis,Complex.real_smul,add_comm]
lemma qD(v:k2 n):zM (qo v)=v:=by funext i;rw[q39];exact p2 _
lemma q11(w:k3 n->k0):qo (zM w)=w:=by funext ⟨i,b⟩;cases b <;> simp [qo,q39]
lemma q4a(A:k2 n [⋀^Fin k]→L[k0] k1)(c:A≠0):∃ r:Fin k->k3 n,A (axis∘r)≠0:=by
 by_contra! h
 apply c
 ext v;let g:=λ i j=>qo (v i) j•axis j;have a:v=λ i=>∑ j,g i j:=funext λ i=>(qD (v i)).symm;let B:=A.toAlternatingMap;change B.toMultilinearMap v=0;rw[a,B.toMultilinearMap.map_sum (α:=λ _=>k3 n) g];apply kI
 intro r _;change B (λ i=>qo (v i) (r i)•(axis∘r) i)=0;rw[B.map_smul_univ,show B (axis∘r)=0 from h r,jp]
lemma q3U(A:k2 n [⋀^Fin (p+q)]→L[k0] k1)(d:∀ z:k1,‖z‖=1->∀ v:Fin (p+q)->k2 n,A (λ i=>z•v i)=z^p*(star z)^q*A v)(v:Fin (p+q)->k2 n):∑ i,A (Function.update v i (I•v i)) =(((p:k1)-q)*I)*A v:=by
 let u:=λ t:k0=>Complex.exp (t*I)
 have a:HasDerivAt u I 0:=by simpa[u] using (((hasDerivAt_id' (0:k0)).ofReal_comp.mul_const I).cexp)
 let w:=λ t:k0=>λ i=>u t•v i;have f:HasDerivAt w (λ i=>I•v i) 0:=hasDerivAt_pi.mpr λ i=>a.smul_const (v i)
 have c:w 0=v:=by simp [w,u]
 have eq:A∘w=λ t=>u t ^ p*(star (u t)) ^ q*A v:=funext λ t=>d _ (Complex.norm_exp_ofReal_mul_I t) v;have h:=(A.hasFDerivAt (w 0)).comp_hasDerivAt 0 f;rw[eq,c,ContinuousMultilinearMap.linearDeriv_apply] at h;have h':=((a.pow p).mul (a.star.pow q)).mul_const (A v);have e:=h.unique h';simp [u] at e;rw[e];ring
def qm(i:k3 n):k3 n:=(i.1,!i.2)
lemma q3v:Function.Injective (qm (n:=n)):=by
 apply Function.LeftInverse.injective (g:=qm)
 rintro ⟨i,b⟩;simp [qm]
lemma q4C(A:k2 n [⋀^Fin k]→L[k0] k1)(r:Fin k->k3 n)(i:Fin k):‖A (Function.update (axis∘r) i (I•axis (r i)))‖ =‖A (axis∘Function.update r i (qm (r i)))‖:=by
 have c:axis∘Function.update r i (qm (r i)) =
    Function.update (axis∘r) i (axis (qm (r i))):=by
   funext j;by_cases hj:j=i <;> simp [hj]
 rw[c];generalize r i=a;rcases a with ⟨l,b⟩;cases b
 . have e:I•axis (l,false)=axis (qm (l,false)):=by
    funext j;simp [axis,qm,mul_ite]
   rw[e]
 . have e:I•axis (l,true)=-axis (qm (l,true)):=by
    funext j;by_cases hj:j=l <;> simp [axis,qm,hj]
   rw[e];change ‖A.toAlternatingMap _‖=_;rw[A.toAlternatingMap.map_update_neg,norm_neg];rfl
lemma q4s(A:k2 n [⋀^Fin (p+q)]→L[k0] k1)(ht:∀ z:k1,‖z‖=1->∀ v:Fin (p+q)->k2 n,A (λ i=>z•v i)=z^p*(star z)^q*A v)(l:A≠0):p<=n/\q<=n:=by
 obtain ⟨c,d⟩:=q4a A l;obtain ⟨r,_,x⟩:=Finset.univ.exists_max_image (λ r:Fin (p+q)->k3 n=> ‖A (axis∘r)‖) ⟨c,kM _⟩;have y:=wF (wA.mpr d) (x c (kM _))
 have o:Function.Injective r:=by intro i j e;by_contra hij;exact (wA.mp y) (A.map_eq_zero_of_eq _ (mw axis e) hij)
 let t:=Finset.univ.image r;let s:=Finset.univ.filter λ i=>qm (r i)∉t
 have hc:s.card<=tᶜ.card:=by
   refine Finset.card_le_card_of_injOn (qm∘r) ?_ (q3v.comp o).injOn
   intro i h;exact Finset.mem_compl.mpr (Finset.mem_filter.mp h).2
 have hc':p+q<=n*2:=by simpa[k3] using Fintype.card_le_of_injective r o
 rw[Finset.card_compl] at hc;simp [t,Finset.card_image_of_injective _ o,k3] at hc;let D:=λ i=>A (Function.update (axis∘r) i (I•axis (r i)))
 have hs:∑ i∈s,D i=∑ i,D i:=by
   apply Finset.sum_subset (Finset.subset_univ _)
   intro i _ h
   have hm:qm (r i)∈t:=by simpa[s] using h
   obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hm
   have f:j≠i:=by intro e;subst j;have hb:=mw Prod.snd hj;simp [qm] at hb
   apply wB.mp
   change ‖A _‖=0
   rw[q4C,A.map_eq_zero_of_eq _ (i:=j) (j:=i) (by simp [f,hj]) f,norm_zero]
 have a:|(p:k0)-q| * ‖A (axis∘r)‖<=s.card*‖A (axis∘r)‖:=by
   calc
    _=‖∑ i,D i‖:=by dsimp only[D];change _=‖∑ i,A (Function.update (axis∘r) i (I•(axis∘r) i))‖;rw[q3U A ht (axis∘r),jt,jt,ji,w8,<- jd,<- jd,<- j6,jh,jQ]
    _=‖∑ i∈s,D i‖:=by rw[hs]
    _<=∑ i∈s,‖D i‖:=jy _ _
    _<=∑ _i∈s,‖A (axis∘r)‖:=by
     refine kK λ i _=>?_
     dsimp only[D];rw[q4C];exact x _ (kM _)
    _=_:=by simp
 have h:=abs_le.mp (le_of_mul_le_mul_right a y)
 have hl:(s.card:k0)+(p+q)<=n*2:=by exact_mod_cast (show s.card+(p+q)<=n*2 by omega)
 constructor
 . exact_mod_cast (show (p:k0)<=n by linarith)
 . exact_mod_cast (show (q:k0)<=n by linarith)
lemma q3A{h:k2 n->k0}{x:k2 n}(hs:ContDiffAt k0 ∞ h x)(c:∀ v:k2 n,v≠0->0 < metric h x v v):(gram h x).PosDef:=by
 apply Matrix.PosDef.of_dotProduct_mulVec_pos
 . have symm:=hs.isSymmSndFDerivAt (by simp;decide)
   ext i j;simp only[Matrix.conjTranspose_apply,mG,gram,metric];rw[symm.eq (axis j) (axis i),symm.eq (I•axis j) (I•axis i)]
 intro w a
 have hw':zM w≠0:=by
   intro d;apply a
   rw[<- q11 w,d];ext ⟨i,b⟩;simp [qo]
 apply lt_of_lt_of_eq (c _ hw')
 simp only[zM,metric,gram,mulVec,dotProduct,mF,mG,kD,py I (_:k0),mq,mn,pO,pN,jn,kB,<- kE,pD];apply kn rfl
 intro i _;apply kn rfl
 intro j _
 have symm:=hs.isSymmSndFDerivAt (by simp;decide)
 rw[symm.eq (axis j) (axis i),symm.eq (I•axis j) (I•axis i)];ring
def q02{ι:Type}(G:Matrix ι ι k0)(k:ℕ):Matrix (Fin k->ι) (Fin k->ι) k0:=λ i j=>∏ l,G (i l) (j l)
lemma q2V{ι:Type}[Fintype ι]{G:Matrix ι ι k0}(h:G.PosDef)(k:ℕ):(q02 G k).PosDef:=by
 classical
 induction k with
 | zero=>
   have e:q02 G 0=1:=by ext i j;rw[Subsingleton.elim i j];simp [q02]
   rw[e];exact Matrix.PosDef.one
 | succ k ih=>
   let e:=λ i:Fin (k+1)->ι=>(i 0,λ l:Fin k=>i l.succ)
   have a:Function.Injective e:=by
    intro i j hij;funext l;cases l using Fin.cases with
    | zero=>exact mw Prod.fst hij
    | succ l=>exact congrFun (mw Prod.snd hij) l
   have c:q02 G (k+1)=(Matrix.kroneckerMap (·*·) G (q02 G k)).submatrix e e:=by ext i j;exact Fin.prod_univ_succ _
   rw[c];exact (h.kronecker ih).submatrix a
lemma q2M(h:k2 n->k0)(a:k5 n k)(x:k2 n):
  let M:=q02 (gram h x)⁻¹ k;let u:=λ i:Fin k->k3 n=>(a x (axis∘i)).re;let v:=λ i:Fin k->k3 n=>(a x (axis∘i)).im
  (pairing h a a x).re=sqrt (gram h x).det *
   (star u ⬝ᵥ M.mulVec u+star v ⬝ᵥ M.mulVec v):=by
 simp only[pairing,<- ja,pE,pQ,pR,w9,w3,Complex.re_sum,dotProduct,mulVec,mF,mG,kB,<- kE,q02];apply kn rfl
 intro i _;apply kn rfl
 intro j _;simp only[Complex.mul_im,pQ,pR,j3,k0h,Complex.conj_im];ring
lemma vH{h:k2 n->k0}{a:k5 n k}{x:k2 n}(d:(gram h x).PosDef)(p:a x≠0):0 < (pairing h a a x).re:=by
 rw[q2M];apply jC (jT.mpr d.det_pos)
 have c:=q2V d.inv k;let u:=λ i:Fin k->k3 n=>(a x (axis∘i)).re;let v:=λ i:Fin k->k3 n=>(a x (axis∘i)).im;by_cases hu:u=0
 . have f:v≠0:=by
    obtain ⟨r,l⟩:=q4a _ p;intro o;exact l (Complex.ext (congrFun hu r) (congrFun o r))
   exact add_pos_of_nonneg_of_pos (c.posSemidef.dotProduct_mulVec_nonneg u) (c.dotProduct_mulVec_pos f)
 . exact add_pos_of_pos_of_nonneg (c.dotProduct_mulVec_pos hu)
    (c.posSemidef.dotProduct_mulVec_nonneg v)
lemma q40{h:k2 n->k0}{x:k2 n}(hs:ContDiffAt k0 ∞ h x):ContinuousAt (gram h) x:=by
 have a:ContinuousAt (fderiv k0 (fderiv k0 h)) x:=((hs.fderiv_right (m:=1) (by decide)).fderiv_right (m:=0) (by decide)).continuousAt
 refine continuousAt_pi.mpr λ i=>continuousAt_pi.mpr λ j=>?_
 unfold gram metric;exact (((a.clm_apply continuousAt_const).clm_apply continuousAt_const).add ((a.clm_apply continuousAt_const).clm_apply continuousAt_const)).div_const _
lemma zs{h:k2 n->k0}{a b:k5 n k}{x:k2 n}(hs:ContDiffAt k0 ∞ h x)(o:(gram h x).PosDef)(r:ContinuousAt a x)(q:ContinuousAt b x):ContinuousAt (pairing h a b) x:=by
 have hg':=q40 hs
 have c:ContinuousAt (λ y=>(gram h y)⁻¹) x:=by
  refine (continuousAt_matrix_inv _ ?_).comp hg'
  rw[Ring.inverse_eq_inv'];exact continuousAt_inv₀ o.det_pos.ne'
 have f (i j:k3 n):ContinuousAt (λ y=>(gram h y)⁻¹ i j) x:=continuousAt_pi.mp (continuousAt_pi.mp c i) j;have p (v:Fin k->k2 n):ContinuousAt (λ y=>a y v) x:=(continuous_eval_const v).continuousAt.comp r;have he' (v:Fin k->k2 n):ContinuousAt (λ y=>b y v) x:=(continuous_eval_const v).continuousAt.comp q;have d:ContinuousAt (λ y=>(gram h y).det) x:=(m3.matrix_det.continuousAt.comp hg');unfold pairing;dsimp only
 refine ContinuousAt.mul (jl.continuousAt.comp d.sqrt) ?_
 unfold ContinuousAt;refine pM _ λ i _=>pM _ λ j _=>?_
 refine wY (wY ?_ (p _)) (he' _).star
 exact tendsto_finsetProd _ λ l _=> jl.continuousAt.comp (f (i l) (j l))
lemma q1C{h:k2 n->k0}{a:k5 n k}{x:k2 n}(hs:ContDiffAt k0 ∞ h x)(d:(gram h x).PosDef)(c:ContinuousAt a x):ContinuousAt (λ y=>(pairing h a a y).re) x:=p1.continuousAt.comp (zs hs d c c)
lemma q4x{U:Set (k2 n)}(l:kl U){h:k2 n->k0}{a:k5 n k}(hs:k9 h U)(hp:∀ x∈U,∀ v:k2 n,v≠0->0 < metric h x v v)(ha:kj a U){x:k2 n}(p:x∈U)(q:a x≠0):∃ K:Set (k2 n),kk K/\K⊆U/\0 < ∫ y in K,(pairing h a a y).re:=by
 let d:=λ y=>(pairing h a a y).re;have r (y) (c:y∈U):=q3A (hs.contDiffAt (l.mem_nhds c)) (hp y c);have hc (y) (c:y∈U):ContinuousAt d y:=q1C (hs.contDiffAt (l.mem_nhds c)) (r y c) (ha.continuousAt (l.mem_nhds c));obtain ⟨K,t,o,i⟩:=pZ l p;refine ⟨K,t,i,?_⟩
 have hi:kg d K volume:=ContinuousOn.integrableOn_compact t λ y c=>(hc y (i c)).continuousWithinAt
 have hn:∀ y∈K,0<=d y:=by
  intro y c;by_cases hz:a y=0
  . simp [d,pairing,hz]
  exact (vH (r y (i c)) hz).le
 refine (setIntegral_pos_iff_support_of_nonneg_ae (μ:=volume) (s:=K) (f:=d) ((ae_restrict_iff' t.measurableSet).mpr (kp hn)) hi).mpr ?_
 refine k04 volume (x:=x) ?_
 exact Filter.inter_mem ((hc x p).eventually_ne (vH (r x p) q).ne') (mem_interior_iff_mem_nhds.mp o)
def J(n:ℕ):k2 n →L[k0] k2 n:=I•ContinuousLinearMap.id k0 _
def v7(a:k5 n k):k5 n k:=λ x=>(a x).compContinuousLinearMap (J n)
lemma q1y(a:k5 n k)(x:k2 n)(v:Fin k->k2 n):v7 a x v=a x (λ i=>I•v i):=rfl
lemma q38{a:k5 n k}(c:ContDiff k0 ∞ a):ContDiff k0 ∞ (v7 a):=(ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin k) (F:=k1) (J n)).contDiff.comp c
lemma vp(a:k5 n k)(x:k2 n)(c:k1):extDeriv (c•a) x=c•extDeriv a x:=by
 unfold extDeriv;erw[congrFun (fderiv_const_smul_field (𝕜:=k0) (f:=a) c) x,mE]
 ext v;simp only[kt,pN,kq,kD];apply kn rfl
 intro i _;exact py _ _ _
def qJ(a:k5 n k):k5 n (k+1):=(2⁻¹:k1)•(extDeriv a+(-I*(-1:k1)^(k+1))•v7 (extDeriv (v7 a)))
lemma q4l{a:k5 n (p+q)}{U:Set (k2 n)}(r:kl U)(l:∀ x∈U,∀ z:k1,‖z‖=1->∀ v:Fin (p+q)->k2 n,a x (λ i=>z•v i)=z^p*(star z)^q*a x v){x:k2 n}(h:x∈U)(d:extDeriv a x=0):qJ a x=0:=by
 let c:=I^p*(star I)^q
 have o:v7 a =ᶠ[nhds x] c•a:=by
  filter_upwards [r.mem_nhds h] with y hy
  ext v;exact l y hy _ ji v
 have he':extDeriv (v7 a) x=0:=by rw[o.extDeriv_eq,vp,d,jp]
 have f:v7 (extDeriv (v7 a)) x=0:=by ext v;rw[q1y,he'];rfl
 ext v;simp [qJ,f,d]
def qt(i:k3 n):k0:=if i.2 then -1 else 1
lemma q03(i:k3 n):qt i*qt i=1:=by unfold qt;split <;> simp
lemma q0R(i:k3 n):I•axis i=qt i•axis (qm i):=by rcases i with ⟨l,b⟩;funext j;cases b <;> by_cases he:j=l <;> simp [qm,qt,axis,he]
lemma q0y(h:k2 n->k0)(x:k2 n)(i j:k3 n):gram h x i j=qt i*qt j*gram h x (qm i) (qm j):=by
 have e:metric h x (I•axis i) (I•axis j) =
   metric h x (axis i) (axis j):=by
  simp [metric,smul_smul,add_comm]
 rw[q0R,q0R] at e;unfold gram;rw[<- e];simp only[metric,py I (_:k0),mn,pN,jn];ring
def vm(n:ℕ):Equiv.Perm (k3 n) where
 toFun:=qm
 invFun:=qm
 left_inv:=by rintro ⟨i,b⟩;simp [qm]
 right_inv:=by rintro ⟨i,b⟩;simp [qm]
lemma q25{h:k2 n->k0}{x:k2 n}(a:(gram h x).PosDef)(i j:k3 n):(gram h x)⁻¹ i j=qt i*qt j*(gram h x)⁻¹ (qm i) (qm j):=by
 let G:=gram h x;let B:Matrix (k3 n) (k3 n) k0:=λ l r=>qt l*qt r*G⁻¹ (qm l) (qm r)
 have c:G*B=1:=by
  ext l r
  calc
   _=qt l*qt r*(G*G⁻¹) (qm l) (qm r):=by
    rw[p8,p8,kB];refine pb (vm n) _ _ λ m=>?_
    change gram h x l m*(qt m*qt r*G⁻¹ (qm m) (qm r)) =qt l*qt r*(G (qm l) (qm m)*G⁻¹ (qm m) (qm r));rw[q0y h x l m];dsimp only[G];linear_combination qt l*qt r*gram h x (qm l) (qm m) *(gram h x)⁻¹ (qm m) (qm r)*q03 m
   _=_:=by
    rw[p9 _ (wi.mpr a.det_pos.ne')];by_cases e:l=r
    . subst l;simp [q03]
    . simp [e,q3v.ne e]
 exact mw (λ M:Matrix (k3 n) (k3 n) k0=>M i j) (pa c)
def q13(n k:ℕ):Equiv.Perm (Fin k->k3 n):=Equiv.arrowCongr (Equiv.refl _) (vm n)
lemma q3Y(a:k5 n k)(x:k2 n)(i:Fin k->k3 n):v7 a x (axis∘i)=(∏ r,(qt (i r):k1))*a x (axis∘q13 n k i):=by rw[q1y];simp only[wd,q0R];change (a x).toAlternatingMap (λ r=>qt (i r)•(axis∘q13 n k i) r)=_;rw[p7,jg,ja];rfl
lemma q44{h:k2 n->k0}{x:k2 n}(l:(gram h x).PosDef)(a b:k5 n k):pairing h (v7 a) (v7 b) x=pairing h a b x:=by
 unfold pairing;dsimp only
 apply mw (_*·)
 refine pb (q13 n k) _ _ λ i=>?_
 refine pb (q13 n k) _ _ λ j=>?_
 have f:∏ r,((gram h x)⁻¹ (q13 n k i r) (q13 n k j r):k1) =(∏ r,((gram h x)⁻¹ (i r) (j r):k1)) *
   (∏ r,(qt (i r):k1))*(∏ r,(qt (j r):k1)):=by
  rw[<- wt,<- wt];apply ws rfl
  intro r _;change ((gram h x)⁻¹ (qm (i r)) (qm (j r)):k1)=_;rw[q25 l (i r) (j r)];push_cast;have d:=mw Complex.ofReal (q03 (i r));have c:=mw Complex.ofReal (q03 (j r));push_cast at d c;linear_combination-((gram h x)⁻¹ (qm (i r)) (qm (j r)):k1) *((qt (j r):k1) ^ 2*d+c)
 rw[f,q3Y,q3Y,mg];simp only[<- ja,j3,j4];ring
lemma q3Q{h:k2 n->k0}{x:k2 n}(d:(gram h x).PosDef)(a b:k5 n k)(c:k1)(f:v7 a x=c•a x):c*pairing h a (v7 b) x=pairing h a b x:=by
 conv_rhs=>rw[<- q44 d]
 simp only[pairing,f,kq,jn];rw[w0];congr 1;simp only[kB];apply kn rfl
 intro i _;apply kn rfl
 intro j _;ring
lemma q2u(h:k2 n->k0)(x:k2 n)(a b d e:k5 n k)(s t:k1)(c:e x=s•(b x+t•d x)):pairing h a e x=star s*(pairing h a b x+star t*pairing h a d x):=by
 simp only[pairing,c,kq,ks,jn,mg,mi,kB,<- kE];apply kn rfl
 intro i _;apply kn rfl
 intro j _;ring
lemma q3V{h:k2 n->k0}{a:k5 n (k+1)}{U:Set (k2 n)}(hU:kl U)(q:∀ x∈U,(gram h x).PosDef)(hc:coclosed h U (k+1) a){c:k1}(hn:c≠0)(p:∀ x∈U,v7 a x=c•a x)(b:k5 n k)(f:ContDiff k0 ∞ b)(o:ki b)(hs:tsupport b⊆U):(∫ x in U,pairing h a (qJ b) x)=0:=by
 let s:k1:=2⁻¹;let t:=-I*(-1:k1)^(k+1);let r:=t*star c⁻¹;let e:k5 n k:=s•(b+r•v7 b);have y:ContDiff k0 ∞ e:=(f.add ((q38 f).const_smul r)).const_smul s
 have d:tsupport e⊆tsupport b:=by
  apply closure_mono
  intro x hx hz;change e x≠0 at hx;apply hx
  ext v;simp [e,v7,show b x=0 from hz]
 have i:ki e:=IsCompact.of_isClosed_subset o (ky _) d;refine Eq.trans ?_ (hc e y i (d.trans hs))
 apply j1 hU.measurableSet
 intro x hx
 have hd:extDeriv e x=s•(extDeriv b x+r•extDeriv (v7 b) x):=by
  have l:ContDiff k0 ∞ (r•v7 b):=(q38 f).const_smul r;unfold e
  rw[vp,extDeriv_add (f.differentiable (by decide) x)
   (l.differentiable (by decide) x),vp]
 rw[q2u h x a (extDeriv b) (v7 (extDeriv (v7 b))) (qJ b) s t rfl,q2u h x a (extDeriv b) (extDeriv (v7 b)) (extDeriv e) s r hd,<- q3Q (q x hx) a (extDeriv (v7 b)) c (p x hx)];simp only[r,mg,mj];field_simp
section Wirtinger
open ContinuousAlternatingMap
abbrev qi(n k:ℕ):=k2 n [⋀^Fin k]→L[k0] k1
def W(n k:ℕ):(k2 n →L[k0] qi n k) →L[k0] (k2 n →L[k0] qi n k):=(2⁻¹:k1)•(ContinuousLinearMap.id k0 _+I•(ContinuousLinearMap.compL k0 (k2 n) (k2 n) (qi n k)).flip (J n))
lemma q4e(f:k2 n →L[k0] qi n k)(v:k2 n):W n k f v=(2⁻¹:k1)•(f v+I•f (J n v)):=rfl
lemma q2k(c:k1)(f:k2 n →L[k0] qi n k):alternatizeUncurryFin (c•f)=c•alternatizeUncurryFin f:=by ext v;simp only[alternatizeUncurryFin_apply,_root_.smul_apply,kq,kD];exact kn rfl λ _ _=>py _ _ _
lemma q4t(A:qi n k)(v:Fin k->k2 n):A (λ i=>J n (J n (v i)))=(-1:k1)^k*A v:=by
 have a:(λ i=>J n (J n (v i)))=λ i=>(-1:k0)•v i:=by funext i;change I•I•v i=_;simp [smul_smul]
 rw[a];change A.toAlternatingMap (λ i=>(-1:k0)•v i)=_;rw[p7,jg];simp
lemma q2L{a:k5 n k}{x:k2 n}(d:ka a x):v7 (extDeriv (v7 a)) x =(-1:k1)^k•alternatizeUncurryFin ((fderiv k0 a x).comp (J n)):=by
 let R:=compContinuousLinearMapCLM (ι:=Fin k) (F:=k1) (J n);have c:fderiv k0 (v7 a) x=R.comp (fderiv k0 a x):=(R.hasFDerivAt.comp x d.hasFDerivAt).fderiv;ext v;rw[q1y,extDeriv,c,alternatizeUncurryFin_apply,kq,alternatizeUncurryFin_apply,kD];refine kn rfl λ i _=>?_
 rw[py ((-1:k1)^k)];exact mw (λ z:k1=>(-1:ℤ)^i.1•z) (q4t (fderiv k0 a x (J n (v i))) (i.removeNth v))
lemma q0o{a:k5 n k}{x:k2 n}(f:ka a x):qJ a x=alternatizeUncurryFin (W n k (fderiv k0 a x)):=by
 change _=alternatizeUncurryFin ((2⁻¹:k1)•(fderiv k0 a x +I•(fderiv k0 a x).comp (J n)));rw[q2k,alternatizeUncurryFin_add,q2k];simp only[qJ,mE,mC,q2L f,jo]
 have d:-I*(-1:k1)^(k+1)*(-1:k1)^k=I:=by
  rw[pow_succ]
  have c:((-1:k1)^k)^2=1:=by rw[<- pow_mul,mY,pow_mul];simp
  linear_combination I*c
 rw[d];rfl
def q2j(n k:ℕ):(k2 n →L[k0] qi n k) →L[k0] qi n (k+1):=(alternatizeUncurryFinCLM k0 (k2 n) k1).comp (W n k)
def q3q(H:k2 n →L[k0] k2 n →L[k0] qi n k):k2 n →L[k0] k2 n →L[k0] qi n k:=((W n k).comp ((W n k).comp H).flip).flip
lemma q49{H:k2 n →L[k0] k2 n →L[k0] qi n k}(h:∀ u v,H u v=H v u)(u v:k2 n):q3q H u v=q3q H v u:=by change (2⁻¹:k1)•(W n k (H u) v+I•W n k (H (J n u)) v) =(2⁻¹:k1)•(W n k (H v) u+I•W n k (H (J n v)) u);simp only[q4e];rw[h v u,h v (J n u),h (J n v) u,h (J n v) (J n u)];module
lemma q4o(H:k2 n →L[k0] k2 n →L[k0] qi n k):W n (k+1) ((q2j n k).comp H) =(alternatizeUncurryFinCLM k0 (k2 n) k1).comp (q3q H):=by
 apply my
 intro u;change (2⁻¹:k1)•(alternatizeUncurryFin (W n k (H u)) +I•alternatizeUncurryFin (W n k (H (J n u)))) =alternatizeUncurryFin (q3q H u);rw[<- q2k,<- alternatizeUncurryFin_add,<- q2k];apply mw alternatizeUncurryFin
 apply my
 intro v;rfl
def zp(F:k2 n->k2 n)(a:k5 n k):k5 n k:=λ x=>(a (F x)).compContinuousLinearMap (fderiv k0 F x)
lemma q3X{F:k2 n->k2 n}{x:k2 n}(c:DifferentiableAt k1 F x)(a:k5 n k):v7 (zp F a) x=zp F (v7 a) x:=by ext v;simp only[zp,q1y,pp,pP,c.fderiv_restrictScalars k0,ContinuousLinearMap.coe_restrictScalars',mn]
lemma q32{F:k2 n->k2 n}{x:k2 n}(o:ContDiffAt k0 ∞ F x)(c:∀ᶠ y in nhds x,DifferentiableAt k1 F y){a:k5 n k}(h:ka a (F x)):qJ (zp F a) x=zp F (qJ a) x:=by
 have f (b:k5 n k)(l:ka b (F x)):extDeriv (zp F b) x=zp F (extDeriv b) x:=extDeriv_pullback l o (by simp;decide)
 have i:ka (v7 a) (F x):=(compContinuousLinearMapCLM (ι:=Fin k) (F:=k1) (J n)).differentiableAt.comp _ h;have d:v7 (zp F a) =ᶠ[nhds x] zp F (v7 a):=c.mono λ _ hy=>q3X hy a
 have he':v7 (extDeriv (v7 (zp F a))) x=zp F (v7 (extDeriv (v7 a))) x:=by rw[<- q3X c.self_of_nhds];exact mw (λ A:qi n (k+1)=>A.compContinuousLinearMap (J n)) (d.extDeriv_eq.trans (f _ i))
 ext v;simp only[qJ,mE,mC,f _ h,he'];rfl
end Wirtinger
def zF(n k:ℕ):k0:=if n < k then 1 else -1
lemma q4O(a:k≠n):1<=zF n k*((k:k0)-n):=by
 unfold zF;split
 . have:(n:k0)+1<=k:=by exact_mod_cast (show n+1<=k by omega)
   linarith
 . have:(k:k0)+1<=n:=by exact_mod_cast (show k+1<=n by omega)
   linarith
section Operators
variable {T E:Type}[AddCommGroup T][Module k1 T][NormedAddCommGroup E][InnerProductSpace k1 E]
structure Operators(T:Type)[AddCommGroup T][Module k1 T](n k:ℕ) where
 P:Module.End k1 T
 Q:Module.End k1 T
 Pstar:Module.End k1 T
 Qstar:Module.End k1 T
 L:Module.End k1 T
 Lambda:Module.End k1 T
 kahlerP:Pstar=I•(Lambda*Q-Q*Lambda)
 kahlerQ:Qstar=-I•(Lambda*P-P*Lambda)
 curvature:I•(P*Q+Q*P)=(zF n k:k1)•L
 complex:Q*Q=0
def Operators.degree(D:Operators T n k):Set T:={u | (D.L*D.Lambda-D.Lambda*D.L) u=((k:k1)-n)•u}
lemma Operators.identity(D:Operators T n k):D.Q*D.Qstar+D.Qstar*D.Q-(D.P*D.Pstar+D.Pstar*D.P) =(zF n k:k1)•(D.L*D.Lambda-D.Lambda*D.L):=by rw[smul_sub,<- smul_mul_assoc,<- mul_smul_comm,<- D.curvature,D.kahlerP,D.kahlerQ];simp only[neg_smul,mul_neg,wb,mul_smul_comm,smul_mul_assoc,<- smul_neg,<- smul_add,<- smul_sub];congr 1;noncomm_ring
def zo(j:T →ₗ[k1] E)(P S:Module.End k1 T):Prop:=∀ u v:T,inner k1 (j (P u)) (j v)=inner k1 (j u) (j (S v))
lemma q2g{j:T →ₗ[k1] E}{P S:Module.End k1 T}(h:zo j P S)(u:T):(inner k1 (j u) (j ((P*S+S*P) u))).re=‖j (S u)‖^2+‖j (P u)‖^2:=by
 simp only[LinearMap.add_apply,Module.End.mul_apply,ml,md,pS];rw[<- h u (P u)];have a:=mw Complex.re (h (S u) u)
 have he':(inner k1 (j u) (j (P (S u)))).re=(inner k1 (j (S u)) (j (S u))).re:=by rw[<- a,<- inner_conj_symm];exact k0h _
 rw[he'];exact congrArg₂ (·+·) (k0i (𝕜:=k1) _) (k0i (𝕜:=k1) _)
lemma Operators.estimate(D:Operators T n k)(f:k≠n){j:T →ₗ[k1] E}(l:zo j D.P D.Pstar)(i:zo j D.Q D.Qstar){u:T}(c:u∈D.degree):‖j u‖^2<=‖j (D.Qstar u)‖^2+‖j (D.Q u)‖^2:=by have a:=mw (λ A:Module.End k1 T=>(inner k1 (j u) (j (A u))).re) D.identity;change (D.L*D.Lambda-D.Lambda*D.L) u=((k:k1)-n)•u at c;simp only[LinearMap.sub_apply,LinearMap.smul_apply,c,mm,mn,me,inner_smul_right,pT,q2g i,q2g l] at a;have d:(inner k1 (j u) (j u)).re=‖j u‖^2:=k0i (𝕜:=k1) (j u);simp only[pE,pT,Complex.sub_im,pQ,pR,Complex.natCast_re,Complex.natCast_im,w2,w9,w3,d] at a;have h:=kz (q4O f) (jz ‖j u‖);nlinarith only[a,h,jz ‖j (D.P u)‖,jz ‖j (D.Pstar u)‖]
end Operators
section Global
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
def q4B(f:Y->k0)(K:Set Y)(d:k0)(a:Y->k0):Prop:=ki a/\(∀ y,0<=a y/\a y<=1)/\(∀ y∈K,a y=1)/\(∀ c:k4 n Y,k9 (a∘c.1.symm) c.1.target)/\(∀ c:k4 n Y,∀ x∈c.1.target,∀ v:k2 n,
  |fderiv k0 (a∘c.1.symm) x v|<=d*sqrt (metric (f∘c.1.symm) x v v))
variable {T E:Type}[AddCommGroup T][Module k1 T][NormedAddCommGroup E][InnerProductSpace k1 E]
def q0J(D:Operators T n k)(j:T →ₗ[k1] E):Set (E × k0):=(λ u=>(j u,‖j (D.Qstar u)‖^2+‖j (D.Q u)‖^2)) '' D.degree
lemma q3n(D:Operators T n k)(c:k≠n){j:T →ₗ[k1] E}(f:zo j D.P D.Pstar)(d:zo j D.Q D.Qstar){v:E}{t:k0}(a:(v,t)∈closure (q0J D j)):‖v‖^2<=t:=by
 have h:q0J D j⊆{w:E × k0 | ‖w.1‖^2<=w.2}:=by rintro _ ⟨u,hu,rfl⟩;exact D.estimate c f d hu
 exact jm h (isClosed_le (wM.norm.pow 2) wN) a
omit [InnerProductSpace ℂ E] in
lemma q3r(u:E)(h:∀ a:k0,0 < a->∃ v:E,‖u-v‖<=a/\‖v‖^2<=(a*‖u‖)^2):u=0:=by
 by_contra hn;have i:=wA.mpr hn;let a:=min (‖u‖/4) (1/4)
 have l:0 < a:=by unfold a;positivity
 obtain ⟨v,n,c⟩:=h a l
 have o:‖v‖<=a*‖u‖:=wy c (by positivity)
 have f:a<=‖u‖/4:=jK _ _;have d:a*‖u‖<=1/4*‖u‖:=kz (jL _ _) i.le;linarith [norm_le_norm_sub_add u v]
structure q2h(f:Y->k0)(a:k4 n Y->k5 n k)
  (T E:Type) [AddCommGroup T] [Module k1 T] [NormedAddCommGroup E]
  [InnerProductSpace k1 E] where
 D:Operators T n k
 j:T →ₗ[k1] E
 adjP:zo j D.P D.Pstar
 adjQ:zo j D.Q D.Qstar
 alpha:E
 closed:∀ w,inner k1 (j (D.Qstar w)) alpha=0
 eval:E →L[k1] k1
 lower:Set T
 kills:∀ w∈lower,eval (j (D.Q w))=0
 mass:∀(c:k4 n Y) (K:Set (k2 n)),kk K->K⊆c.1.target →
  (∫ x in K,(pairing (f∘c.1.symm) (a c) (a c) x).re)<=(eval alpha).re
 approx:∀ u∈(span k1 (insert alpha ((λ w=>j (D.Q w)) '' lower))).topologicalClosure,(∀ w∈lower,inner k1 (j (D.Q w)) u=0) →
  (∀ w,inner k1 (j (D.Qstar w)) u=0) →
  ∀ ε:k0,0 < ε->∃ K:Set Y,kk K ∧
   ∀ χ,q4B (n:=n) f K ε χ →
    ∃ (v:E) (t:k0),(v,t)∈closure (q0J D j) ∧
     ‖u-v‖<=ε/\t<=(ε*‖u‖)^2
variable [CompleteSpace E]{f:Y->k0}{a:k4 n Y->k5 n k}
lemma q2h.vanish(R:q2h f a T E)(hk:k≠n)(p:∀ K:Set Y,kk K->∀ d:k0,0 < d->∃ o,q4B (n:=n) f K d o):R.eval R.alpha=0:=by
 let S:=(λ w=>R.j (R.D.Q w)) '' R.lower;let M:=span k1 S;let N:=span k1 (insert R.alpha S);have h3:M<=N:=Submodule.span_mono (Set.subset_insert _ _);obtain ⟨b,hb,u,hu,he⟩:=M.topologicalClosure.exists_add_mem_mem_orthogonal R.alpha
 have hn:u∈N.topologicalClosure:=by
  have r:R.alpha∈N:=subset_span (Set.mem_insert _ _)
  rw[show u=R.alpha-b by rw[he];abel]
  exact N.topologicalClosure.sub_mem (N.le_topologicalClosure r) (k05 h3 hb)
 have q (w)(hw:w∈R.lower):inner k1 (R.j (R.D.Q w)) u=0:=by
  apply Submodule.inner_right_of_mem_orthogonal _ hu
  exact M.le_topologicalClosure (subset_span ⟨w,hw,rfl⟩)
 have hd (w):inner k1 (R.j (R.D.Qstar w)) u=0:=by
  let l:=innerSL k1 (R.j (R.D.Qstar w))
  have h1:N<=l.ker:=by
   apply Submodule.span_le.mpr
   rintro y (h | ⟨z,_,rfl⟩)
   . rw[h];exact R.closed w
   . change inner k1 (R.j (R.D.Qstar w)) (R.j (R.D.Q z))=0;apply inner_eq_zero_symm.mp
     rw[<- R.adjQ (R.D.Q z) w];have x:R.D.Q (R.D.Q z)=0:=DFunLike.congr_fun R.D.complex z;rw[x,mo,inner_zero_left]
  exact N.topologicalClosure_minimal h1 l.isClosed_ker hn
 have x:u=0:=by
  refine q3r u λ d hε=>?_
  obtain ⟨K,hK,i⟩:=R.approx u hn q hd d hε;obtain ⟨o,hc⟩:=p K hK d hε;obtain ⟨v,t,hv,c,ht⟩:=i o hc;exact ⟨v,c,(q3n R.D hk R.adjP R.adjQ hv).trans ht⟩
 have hM:M<=R.eval.ker:=by
  apply Submodule.span_le.mpr
  rintro y ⟨w,hw,rfl⟩;exact R.kills w hw
 rw[he,x,w5];exact M.topologicalClosure_minimal hM R.eval.isClosed_ker hb
end Global
section Pieces
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
structure Pieces(n:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y] where
 m:ℕ
 chart:Fin m->k4 n Y
 sets:Fin m → Set (k2 n)
 valid:∀ i,kk (sets i)/\sets i⊆(chart i).1.target
 separate:∀ i j,i≠j →
  Disjoint ((chart i).1.symm '' sets i) ((chart j).1.symm '' sets j)
def Pieces.region(P:Pieces n Y):Set Y:=⋃ i,(P.chart i).1.symm '' P.sets i
lemma Pieces.compact(P:Pieces n Y):kk P.region:=isCompact_iUnion λ i=>(P.valid i).1.image_of_continuousOn ((P.chart i).1.continuousOn_symm.mono (P.valid i).2)
def Pieces.mass(P:Pieces n Y)(f:Y->k0)(a:k4 n Y->k5 n k):k0:=∑ i,∫ x in P.sets i,(pairing (f∘(P.chart i).1.symm) (a (P.chart i)) (a (P.chart i)) x).re
def Pieces.join(P Q:Pieces n Y)(h:Disjoint P.region Q.region):Pieces n Y where
 m:=P.m+Q.m
 chart:=Fin.append P.chart Q.chart
 sets:=Fin.append P.sets Q.sets
 valid:=by
  intro i;cases i using Fin.addCases with
  | left i=>simpa only [pd] using P.valid i
  | right i=>simpa only [pe] using Q.valid i
 separate:=by
  have c (i:Fin P.m)(j:Fin Q.m):Disjoint ((P.chart i).1.symm '' P.sets i) ((Q.chart j).1.symm '' Q.sets j):=h.mono (p3 (λ l=>(P.chart l).1.symm '' P.sets l) i) (p3 (λ l=>(Q.chart l).1.symm '' Q.sets l) j);intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only[pd,pe] <;> intro a
  . exact P.separate _ _ λ e=>a (mw _ e)
  . exact c _ _
  . exact (c _ _).symm
  . exact Q.separate _ _ λ e=>a (mw _ e)
lemma Pieces.mass_join(P Q:Pieces n Y)(h:Disjoint P.region Q.region)(f:Y->k0)(a:k4 n Y->k5 n k):(P.join Q h).mass f a=P.mass f a+Q.mass f a:=by
 unfold Pieces.mass;erw[Fin.sum_univ_add (a:=P.m) (b:=Q.m)]
 simp only[Pieces.join,pd,pe]
lemma q4u{f:Y->k0}{a:k4 n Y->k5 n k}(q:squareIntegrable f a){d:k0}(c:0 < d):∃ K:Set Y,kk K/\∀ P:Pieces n Y,Disjoint K P.region->P.mass f a < d:=by
 let S:=Set.range (λ P:Pieces n Y=>P.mass f a)
 have l:S.Nonempty:=by let P:Pieces n Y:=⟨0,Fin.elim0,Fin.elim0,λ i=>i.elim0,λ i=>i.elim0⟩;exact ⟨_,P,rfl⟩
 have p:BddAbove S:=by
  obtain ⟨B,r⟩:=q;refine ⟨B,?_⟩
  rintro _ ⟨P,rfl⟩;exact r P.m P.chart P.sets P.valid P.separate
 obtain ⟨_,⟨P,rfl⟩,hp⟩:=exists_lt_of_lt_csSup l (sub_lt_self (sSup S) c);refine ⟨P.region,P.compact,λ Q h=>?_⟩
 have o:(P.join Q h).mass f a<=sSup S:=le_csSup p ⟨_,rfl⟩;rw[Pieces.mass_join] at o;linarith
end Pieces
def q2K(h:k2 n->k0)(U:Set (k2 n)):(k:ℕ)->k5 n k->Prop
 | 0,_=>True
 | m+1,a=>∀ b:k5 n m,ContDiff k0 ∞ b->ki b →
    tsupport b⊆U->(∫ x in U,pairing h a (qJ b) x)=0
lemma q3e{h:k2 n->k0}{a:k5 n k}{U:Set (k2 n)}(o:kl U)(i:∀ x∈U,(gram h x).PosDef)(l:coclosed h U k a){c:k1}(f:c≠0)(d:∀ x∈U,v7 a x=c•a x):q2K h U k a:=by
 cases k with
 | zero=>trivial
 | succ k=>exact q3V o i l f d
lemma q2s{B t:k0}(a:|t|<=B):exp (-B)<=exp (-(zF n k*t))/\exp (-(zF n k*t))<=exp B:=by obtain ⟨d,c⟩:=abs_le.mp a;simp only[Real.exp_le_exp,zF];split <;> constructor <;> linarith
section Reduction
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
def q1n(f:Y->k0)(a:k4 n Y->k5 n k):Prop:=∃ (T E:Type) (_:AddCommGroup T) (_:Module k1 T) (_:NormedAddCommGroup E) (_:InnerProductSpace k1 E) (_:CompleteSpace E),Nonempty (q2h f a T E)
def q2S:Prop:=∀(n:ℕ),1<=n->∀(Y:Type) [MetricSpace Y] [SecondCountableTopology Y] [ChartedSpace (k2 n) Y] [IsManifold 𝓘(k1,k2 n) ∞ Y] (f:Y->k0) (p q:ℕ),p<=n->q<=n->p+q≠n->∀(a:k4 n Y->k5 n (p+q)),harmonic p q f a->(∃ B:k0,(∀ y,|f y|<=B)/\∀ y,exp (-B)<=exp (-(zF n (p+q)*f y))/\exp (-(zF n (p+q)*f y))<=exp B)->(∀ d:k0,0 < d->∃ K:Set Y,kk K/\∀ P:Pieces n Y,Disjoint K P.region->P.mass f a < d)->(∀ c:k4 n Y,let h:=f∘c.1.symm
   k9 h c.1.target ∧
   (∀ x∈c.1.target,∀ v:k2 n,v≠0->0 < metric h x v v) ∧
   (∀ x∈c.1.target,(gram h x).PosDef) ∧
   (∀ x∈c.1.target,qJ (a c) x=0)/\q2K h c.1.target (p+q) (a c)) →
  q1n f a
theorem h2_of_construction(l:q2S):OMA.R_mo_304034_R1.H2:=by
 intro n hn Y _ _ _ _ f hf hχ p q hk a ha c x hx;by_contra hne;obtain ⟨hp,hq⟩:=q4s _ ((ha.2 c).2.2 x hx).2.1 hne;obtain ⟨B,hB⟩:=hf.1
 have hw:q1n f a:=by
  refine l n hn Y f p q hp hq hk a ha ⟨B,hB,λ y=>q2s (hB y)⟩ (λ _ hδ=>q4u ha.1 hδ) ?_
  intro d;have r:=d.1.open_target;have hg (y) (i:y∈d.1.target):=q3A ((hf.2 d).1.contDiffAt (r.mem_nhds i)) ((hf.2 d).2 y i);refine ⟨(hf.2 d).1,(hf.2 d).2,hg,?_,?_⟩
  . exact λ y i=>q4l r (λ z hz=>((ha.2 d).2.2 z hz).2.1)
     i ((ha.2 d).2.2 y i).1
  . refine q3e r hg (ha.2 d).2.1
     (c:=I^p*(star I)^q) (by simp) ?_
    intro y i;ext v;exact ((ha.2 d).2.2 y i).2.1 _ ji v
 obtain ⟨T,E,_,_,_,_,_,⟨R⟩⟩:=hw;obtain ⟨K,hK,t,o⟩:=q4x c.1.open_target (hf.2 c).1 (hf.2 c).2 (ha.2 c).1.continuousOn hx hne;have h:=o.trans_le (R.mass c K hK t);rw[R.vanish hk hχ,Complex.zero_re] at h;exact lt_irrefl _ h
end Reduction
section Covariance
lemma q1D{F:k2 n->k2 n}{x:k2 n}(a:DifferentiableAt k1 F x)(v:k2 n):fderiv k0 F x (I•v)=I•fderiv k0 F x v:=by rw[a.fderiv_restrictScalars k0];exact mn (fderiv k1 F x) _ _
lemma q4F{F:k2 n->k2 n}{x:k2 n}(a:ContDiffAt k0 ∞ F x)(l:∀ᶠ y in nhds x,DifferentiableAt k1 F y)(u v:k2 n):fderiv k0 (fderiv k0 F) x (I•u) (I•v)=-fderiv k0 (fderiv k0 F) x u v:=by
 have d:=(a.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
 have c (w z:k2 n):fderiv k0 (fderiv k0 F) x w (I•z) =
    I•fderiv k0 (fderiv k0 F) x w z:=by
  have i:(λ y=>fderiv k0 F y (I•z)) =ᶠ[nhds x] I•(λ y=>fderiv k0 F y z):=l.mono λ _ hy=>q1D hy z;have h:=i.fderiv_eq (𝕜:=k0);rw[congrFun (fderiv_const_smul_field (𝕜:=k0) (f:=λ y=>fderiv k0 F y z) I) x,mE,fderiv_clm_apply d (differentiableAt_const _),fderiv_clm_apply d (differentiableAt_const _)] at h;simpa using DFunLike.congr_fun h w
 have hs:=a.isSymmSndFDerivAt (by simp;decide)
 rw[c,hs.eq _ v,c,hs.eq v u,jo,Complex.I_mul_I,neg_one_smul]
lemma vI{F:k2 n->k2 n}{x:k2 n}(a:ContDiffAt k0 ∞ F x)(d:∀ᶠ y in nhds x,DifferentiableAt k1 F y){h g:k2 n->k0}(f:ContDiffAt k0 ∞ g (F x))(l:h =ᶠ[nhds x] g∘F)(u v:k2 n):metric h x u v=metric g (F x) (fderiv k0 F x u) (fderiv k0 F x v):=by
 have c:=a.differentiableAt (by decide)
 have he':fderiv k0 h =ᶠ[nhds x] λ y=>
   ((fderiv k0 g∘F) y).comp (fderiv k0 F y):=by
  refine (l.fderiv (𝕜:=k0)).trans ?_
  filter_upwards [d,c.continuousAt.eventually ((f.of_le (show (1:WithTop ℕ∞)<=∞ by decide)).eventually (by simp))]
   with y hy hy'
  exact fderiv_comp y (hy'.differentiableAt (by decide)) (hy.restrictScalars k0)
 have i:=(f.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
 have o:=(a.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
 unfold metric;rw[he'.fderiv_eq,fderiv_clm_comp (i.comp x c) o,fderiv_comp x i c];simp only[add_apply,mx,ContinuousLinearMap.compL_apply,wX,q4F a d,q1D d.self_of_nhds,ms];ring
def zw(n:ℕ):k2 n ≃ₗ[k0] (k3 n->k0) where
 toFun:=qo
 invFun:=zM
 left_inv:=qD
 right_inv:=q11
 map_add':=by intro x y;funext ⟨i,b⟩;cases b <;> simp [qo]
 map_smul':=by intro r x;funext ⟨i,b⟩;cases b <;> simp [qo,Complex.real_smul]
def q3h(A:k2 n →L[k0] k2 n):Matrix (k3 n) (k3 n) k0:=λ i j=>qo (A (axis j)) i
lemma q0X(A:k2 n →L[k0] k2 n):(q3h A).det=A.det:=by
 let b:=Module.Basis.ofEquivFun (zw n)
 have c (j:k3 n):b j=axis j:=by unfold b;rw[Module.Basis.coe_ofEquivFun];change zM (Pi.single j 1)=_;simp [zM,Pi.single_apply]
 have a:q3h A=LinearMap.toMatrix b b A.toLinearMap:=by ext i j;rw[LinearMap.toMatrix_apply,c,Module.Basis.ofEquivFun_repr_apply];rfl
 rw[a,LinearMap.det_toMatrix]
open scoped Matrix
lemma q15{h g:k2 n->k0}{x y:k2 n}{A:k2 n →L[k0] k2 n}(a:∀ u v,metric h x u v=metric g y (A u) (A v)):gram h x=(q3h A)ᵀ*gram g y*q3h A:=by
 ext i j;rw[gram,a,<- qD (A (axis i)),<- qD (A (axis j))];simp only[zM,metric,p8,Matrix.transpose_apply,gram,q3h,kD,py I (_:k0),mq,mn,pO,pN,jn,kB,kC,<- kE,pD];apply kn rfl
 intro l _;apply kn rfl
 intro r _;ring
lemma q4D{ι:Type}[Fintype ι](A B:Matrix ι ι k0)(k:ℕ):q02 (A*B) k=q02 A k*q02 B k:=by ext i j;simp only[q02,p8,k07,wt]
lemma q3y{ι:Type}[Fintype ι][DecidableEq ι]{G H A:Matrix ι ι k0}(f:G.PosDef)(c:G=Aᵀ*H*A):A*G⁻¹*Aᵀ=H⁻¹:=by
 have a:=f.det_pos.ne';rw[c,pm,pm,pv] at a;have h:=wi.mpr (right_ne_zero_of_mul a)
 have d:IsUnit Aᵀ.det:=by rwa[pv]
 rw[c,Matrix.mul_inv_rev,Matrix.mul_inv_rev,<- Matrix.mul_assoc,p9 _ h,w7,Matrix.mul_assoc,pB _ d,w8]
def q07(G:Matrix (k3 n) (k3 n) k0)(k:ℕ):=(q02 G k).map Complex.ofRealHom
lemma q3s(G H:Matrix (k3 n) (k3 n) k0)(k:ℕ):q07 (G*H) k=q07 G k*q07 H k:=by unfold q07;rw[q4D,Matrix.map_mul]
def coeff(a:qi n k):(Fin k->k3 n)->k1:=λ i=>a (axis∘i)
lemma q2E{a b:qi n k}{A:k2 n →L[k0] k2 n}(d:∀ v,a v=b (λ i=>A (v i))):coeff a=(q07 (q3h A) k)ᵀ *ᵥ coeff b:=by
 funext i;let g:=λ l j=>qo (A (axis (i l))) j•axis j;have c:(λ l=>A ((axis∘i) l))=λ l=>∑ j,g l j:=funext λ l=>(qD _).symm;rw[coeff,d,c];change b.toAlternatingMap.toMultilinearMap (λ l=>∑ j,g l j)=_;rw[b.toAlternatingMap.toMultilinearMap.map_sum (α:=λ _=>k3 n) g];apply kn rfl
 intro r _;change b.toAlternatingMap (λ l=>qo (A (axis (i l))) (r l)•(axis∘r) l)=_;rw[p7,jg];rfl
lemma q4f(G:Matrix (k3 n) (k3 n) k0)(x:(Fin k->k3 n)->k1):star ((q07 G k)ᵀ *ᵥ x)=(q07 G k)ᵀ *ᵥ star x:=by funext i;simp [mulVec,dotProduct,q07]
lemma q1Y(h:k2 n->k0)(a b:k5 n k)(x:k2 n):pairing h a b x=(sqrt (gram h x).det:k1) *(coeff (a x) ⬝ᵥ q07 (gram h x)⁻¹ k *ᵥ star (coeff (b x))):=by
 simp only[pairing,dotProduct,mulVec,q07,Matrix.map_apply,q02,coeff,mF,Complex.ofRealHom_eq_coe,ja,kB];apply kn rfl
 intro i _;apply kn rfl
 intro j _;ring
lemma q1B{h g:k2 n->k0}{x y:k2 n}{A:k2 n →L[k0] k2 n}(o:(gram h x).PosDef)(p:∀ u v,metric h x u v=metric g y (A u) (A v)){a b c d:k5 n k}(t:∀ v,a x v=c y (λ i=>A (v i)))(r:∀ v,b x v=d y (λ i=>A (v i))):pairing h a b x=|A.det|•pairing g c d y:=by
 have f:=q15 p
 have q:sqrt (gram h x).det=|A.det| * sqrt (gram g y).det:=by
  rw[f,pm,pm,pv,q0X,
   show A.det*(gram g y).det*A.det=A.det ^ 2*(gram g y).det by ring,
   wZ (jz _),k08]
 have l:q07 (q3h A) k*q07 (gram h x)⁻¹ k*(q07 (q3h A) k)ᵀ =
   q07 (gram g y)⁻¹ k:=by
  rw[<- q3y o f,q3s,q3s];rfl
 rw[q1Y,q1Y,q,q2E t,q2E r,q4f,dotProduct_comm,Matrix.dotProduct_transpose_mulVec,pu,pu,l,jg,j5,mZ]
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]
lemma qR(c d:k4 n Y):ContDiffOn k1 ∞ (d.1∘c.1.symm) (c.1.symm.trans d.1).source:=by have a:=((contDiffGroupoid ∞ 𝓘(k1,k2 n)).compatible c.prop d.prop).1;change ContDiffOn k1 ∞ (d.1∘c.1.symm) ((c.1.symm.trans d.1).source ∩ Set.range (id:k2 n->k2 n)) at a;simpa using a
def vx(a:k4 n Y->k5 n k):Prop:=∀ c d:k4 n Y,∀ x∈(c.1.symm.trans d.1).source,∀ v:Fin k->k2 n,a c x v=a d (d.1 (c.1.symm x)) (λ i=>fderiv k0 (d.1∘c.1.symm) x (v i))
structure q5(n:ℕ){Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
  (f:Y->k0):Prop where
 smooth:∀ c:k4 n Y,k9 (f∘c.1.symm) c.1.target
 pos:∀ c:k4 n Y,∀ x∈c.1.target,(gram (f∘c.1.symm) x).PosDef
variable {f:Y->k0}
lemma q5.transition(l:q5 n f)(c d:k4 n Y){x:k2 n}(a:x∈(c.1.symm.trans d.1).source)(u v:k2 n):metric (f∘c.1.symm) x u v =metric (f∘d.1.symm) (d.1 (c.1.symm x)) (fderiv k0 (d.1∘c.1.symm) x u) (fderiv k0 (d.1∘c.1.symm) x v):=by
 have h:=(c.1.symm.trans d.1).open_source;have i:=qR c d;refine vI ((i.contDiffAt (h.mem_nhds a)).restrict_scalars k0) ?_ ((l.smooth d).contDiffAt (d.1.open_target.mem_nhds (d.1.map_source a.2))) ?_ u v
 . filter_upwards [h.mem_nhds a] with y hy
   exact (i.contDiffAt (h.mem_nhds hy)).differentiableAt (by decide)
 . filter_upwards [h.mem_nhds a] with y hy
   simp only[wd,d.1.left_inv (show c.1.symm y∈d.1.source from hy.2)]
end Covariance
section GlobalDensity
open scoped ENNReal
open Set
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][MeasurableSpace Y][BorelSpace Y]
def q0d(c:k4 n Y)(s:Set Y):Set (k2 n):=c.1.symm ⁻¹' s ∩ c.1.target
lemma q1A(c:k4 n Y){s:Set Y}(hs:MeasurableSet s):MeasurableSet (q0d c s):=by
 have a:=(continuousOn_iff_continuous_domRestrict.mp c.1.continuousOn_symm).measurable hs;have h:=MeasurableSet.subtype_image c.1.open_target.measurableSet a;convert h using 1
 ext x;simp [q0d,and_comm]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q1X(c:k4 n Y){s:Set Y}(hs:s⊆c.1.source):q0d c s=c.1 '' s:=by
 ext x;constructor
 . intro d;exact ⟨_,d.1,c.1.right_inv d.2⟩
 . rintro ⟨y,a,rfl⟩
   exact ⟨show c.1.symm (c.1 y)∈s by rwa[c.1.left_inv (hs a)],
    c.1.map_source (hs a)⟩
def zQ(a:k4 n Y->k2 n->k0)(c:k4 n Y):Measure Y:=((volume.withDensity (λ x=>ofReal (a c x))).restrict c.1.target).map c.1.symm
lemma vJ(a:k4 n Y->k2 n->k0)(c:k4 n Y){s:Set Y}(hs:MeasurableSet s):zQ a c s=∫⁻ x in q0d c s,ofReal (a c x):=by rw[zQ,Measure.map_apply_of_aemeasurable (c.1.continuousOn_symm.aemeasurable c.1.open_target.measurableSet) hs,Measure.restrict_apply' c.1.open_target.measurableSet];exact withDensity_apply _ (q1A c hs)
def q27(a:k4 n Y->k2 n->k0):Measure Y:=⨆ c,zQ a c
def v6(a:k4 n Y->k2 n->k0):Prop:=∀ c d:k4 n Y,∀ x∈(c.1.symm.trans d.1).source,a c x=|(fderiv k0 (d.1∘c.1.symm) x).det| * a d (d.1 (c.1.symm x))
variable [IsManifold 𝓘(k1,k2 n) ∞ Y]{ρ:k4 n Y->k2 n->k0}
lemma v6.eq(f:v6 ρ)(c d:k4 n Y){s:Set Y}(hs:MeasurableSet s)(l:s⊆c.1.source)(i:s⊆d.1.source):zQ ρ c s=zQ ρ d s:=by
 let F:=d.1∘c.1.symm;have h:q0d c s⊆(c.1.symm.trans d.1).source:=λ _ a=>⟨a.2,i a.1⟩
 have q:q0d d s=F '' q0d c s:=by
  rw[q1X d i,q1X c l,<- Set.image_comp]
  exact Set.image_congr λ y hy=>by simp [F,c.1.left_inv (l hy)]
 have o:Set.InjOn F (q0d c s):=(c.1.symm.trans d.1).injOn.mono h
 have p (x)(a:x∈q0d c s):HasFDerivWithinAt F (fderiv k0 F x) (q0d c s) x:=((((qR c d).contDiffAt ((c.1.symm.trans d.1).open_source.mem_nhds (h a))).restrict_scalars k0).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
 rw[vJ ρ c hs,vJ ρ d hs,q,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (q1A c hs) p o];apply setLIntegral_congr_fun (q1A c hs)
 intro x a;dsimp only
 rw[f c d x (h a),pW (jS _)];rfl
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q05(a:k4 n Y->k2 n->k0)(c:k4 n Y):(zQ a c).restrict c.1.source=zQ a c:=by
 ext s hs;rw[Measure.restrict_apply hs,vJ a c (hs.inter c.1.open_source.measurableSet),vJ a c hs]
 have d:q0d c (s ∩ c.1.source)=q0d c s:=by exact Set.ext λ _=>⟨λ h=>⟨h.1.1,h.2⟩,λ h=>⟨⟨h.1,c.1.map_target h.2⟩,h.2⟩⟩
 rw[d]
lemma v6.restrict(f:v6 ρ)(c:k4 n Y):(q27 ρ).restrict c.1.source=zQ ρ c:=by
 have a:=c.1.open_source.measurableSet
 have i (d:k4 n Y):(zQ ρ d).restrict c.1.source =
    (zQ ρ c).restrict d.1.source:=by
   conv_lhs=>rw[<- q05 ρ d,k02 a]
   conv_rhs=>rw[<- q05 ρ c,k02 d.1.open_source.measurableSet,Set.inter_comm]
   ext s hs;rw[Measure.restrict_apply hs,Measure.restrict_apply hs];exact f.eq d c (hs.inter (a.inter d.1.open_source.measurableSet)) (λ _ hx=>hx.2.2) (λ _ hx=>hx.2.1)
 have h:q27 ρ<=zQ ρ c+(q27 ρ).restrict c.1.sourceᶜ:=by
   apply iSup_le
   intro d
   calc
    zQ ρ d=(zQ ρ d).restrict c.1.source +(zQ ρ d).restrict c.1.sourceᶜ:=(Measure.restrict_add_restrict_compl a).symm
    _<=_:=wG (by rw[i];exact Measure.restrict_le_self)
     (k03 (le_iSup (zQ ρ) d) _)
 apply wE
 . refine (k03 h _).trans ?_
   rw[Measure.restrict_add,q05,k02 a,Set.inter_compl_self,Measure.restrict_empty,w5]
 . exact (q05 ρ c) ▸
    k03 (le_iSup (zQ ρ) c) c.1.source
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q3t(c:k4 n Y){K:Set (k2 n)}(hs:K⊆c.1.target):q0d c (c.1.symm '' K)=K:=by rw[q1X c (mO.mpr λ _ hy=>c.1.map_target (hs hy)),<- image_comp];exact (Set.image_congr (show EqOn (c.1∘c.1.symm) id K from λ _ hy=>c.1.right_inv (hs hy))).trans (Set.image_id _)
lemma v6.mass(i:v6 ρ)(c:k4 n Y){K:Set (k2 n)}(a:kk K)(hs:K⊆c.1.target)(o:kj (ρ c) K)(l:∀ x∈K,0<=ρ c x):q27 ρ (c.1.symm '' K)=ofReal (∫ x in K,ρ c x):=by have d:=(a.image_of_continuousOn (c.1.continuousOn_symm.mono hs)).measurableSet;have h:c.1.symm '' K⊆c.1.source:=mO.mpr λ _ hy=>c.1.map_target (hs hy);have f:=mw (λ μ:Measure Y=>μ (c.1.symm '' K)) (i.restrict c);rw[Measure.restrict_apply d,inter_eq_left.mpr h,vJ ρ c d,q3t c hs] at f;rw[f,j2 (o.integrableOn_compact a) ((ae_restrict_iff' a.measurableSet).mpr (kp l))]
lemma v6.locallyFinite(f:v6 ρ)(o:∀ c,kj (ρ c) c.1.target)(i:∀ c,∀ x∈c.1.target,0<=ρ c x):IsLocallyFiniteMeasure (q27 ρ):=by
 constructor
 intro y;let c:k4 n Y:=⟨chartAt (k2 n) y,chart_mem_atlas _ _⟩;have a:y∈c.1.source:=mem_chart_source _ _;obtain ⟨K,p,l,d⟩:=pZ c.1.open_target (c.1.map_source a);refine ⟨c.1.symm '' K,?_,?_⟩
 . have h:=c.1.symm.image_mem_nhds (c.1.map_source a)
    (mem_interior_iff_mem_nhds.mp l)
   rwa[c.1.left_inv a] at h
 . rw[f.mass c p d ((o c).mono d) (λ x hx=>i c x (d hx))];exact pY
lemma v6.integral(i:v6 ρ)(c:k4 n Y){s:Set Y}(hs:MeasurableSet s)(h:s⊆c.1.source)(p:kj (ρ c) c.1.target)(l:∀ x∈c.1.target,0<=ρ c x){E:Type}[NormedAddCommGroup E][NormedSpace k0 E]{g:Y->E}(f:kh g ((q27 ρ).restrict s)):∫ y in s,g y ∂q27 ρ=∫ x in q0d c s,(ρ c x)•g (c.1.symm x):=by
 let μ:Measure (k2 n):=volume.withDensity (λ x=>ofReal (ρ c x));have d:=q1A c hs;have a:q0d c s⊆c.1.target:=inter_subset_right
 have o:(q27 ρ).restrict s=(μ.restrict (q0d c s)).map c.1.symm:=by rw[<- Measure.restrict_restrict_of_subset (μ:=q27 ρ) h,i.restrict c,zQ,Measure.restrict_map_of_aemeasurable (c.1.continuousOn_symm.aemeasurable c.1.open_target.measurableSet) hs,Measure.restrict_restrict' c.1.open_target.measurableSet];rfl
 rw[o] at f ⊢;rw[integral_map ((c.1.continuousOn_symm.mono a).aemeasurable d) f];unfold μ;rw[setIntegral_withDensity_eq_setIntegral_toReal_smul₀ ((p.mono a).aemeasurable d).ennreal_ofReal (kp λ _=>pY) _ d];apply j1 d
 intro x hx;dsimp only
 rw[ENNReal.toReal_ofReal (l x (a hx))]
end GlobalDensity
section Total
open scoped ENNReal
open Set
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
lemma Pieces.region_join(P Q:Pieces n Y)(h:Disjoint P.region Q.region):(P.join Q h).region=P.region ∪ Q.region:=by
 ext y;simp only[Pieces.region,k0g,Set.mem_union];constructor
 . rintro ⟨i,a⟩;cases i using Fin.addCases with
   | left i=>exact Or.inl ⟨i,by simpa only [join,pd] using a⟩
   | right i=>exact Or.inr ⟨i,by simpa only [join,pe] using a⟩
 . rintro (⟨i,a⟩ | ⟨i,a⟩)
   . exact ⟨Fin.castAdd Q.m i,by simpa only [join,pd] using a⟩
   . exact ⟨Fin.natAdd P.m i,by simpa only [join,pe] using a⟩
lemma q4E(c:k4 n Y){K:Set Y}(a:kk K)(hs:K⊆c.1.source):∃ P:Pieces n Y,P.region=K:=by
 let P:Pieces n Y:=⟨1,λ _=>c,λ _=>c.1 '' K,λ _=>
  ⟨a.image_of_continuousOn (c.1.continuousOn.mono hs),image_subset_iff.mpr λ _ hy=>c.1.map_source (hs hy)⟩,
  λ i j h=>(h (Subsingleton.elim i j)).elim⟩
 refine ⟨P,?_⟩
 simp only[Pieces.region,P,iUnion_const,<- image_comp];exact (Set.image_congr (show EqOn (c.1.symm∘c.1) id K from λ _ hy=>c.1.left_inv (hs hy))).trans (Set.image_id _)
variable [MeasurableSpace Y][BorelSpace Y]
lemma q23(μ:Measure Y)[Measure.InnerRegular μ]{B:ℝ≥0∞}(hb:∀ P:Pieces n Y,μ P.region<=B):μ univ<=B:=by
 classical
 have f (t:Finset (k4 n Y))(s:Set Y)(hs:MeasurableSet s)(p:s⊆⋃ c∈t,c.1.source)(P:Pieces n Y)(hp:Disjoint P.region s):
    μ P.region+μ s<=B:=by
  induction t using pt generalizing s P with
  | empty=>
    have q:s=∅:=by simpa using p
    simpa[q] using hb P
  | @insert c t _ ih=>
    have v:=c.1.open_source.measurableSet
    have l:s \ c.1.source⊆⋃ d∈t,d.1.source:=by intro y hy;have h:=p hy.1;rw[Finset.set_biUnion_insert] at h;exact h.resolve_left hy.2
    have hx:μ (s ∩ c.1.source) =
      ⨆ K:Set Y,⨆ _:K⊆s ∩ c.1.source/\kk K,μ K:=by
     simp only[iSup_and,(hs.inter v).measure_eq_iSup_isCompact μ]
    have r:∃ K:Set Y,K⊆s ∩ c.1.source/\kk K:=⟨∅,empty_subset _,isCompact_empty⟩;rw[<- measure_inter_add_sdiff s v,<- add_assoc,w1 (μ P.region),add_assoc,hx,ENNReal.biSup_add' r (λ K=>μ K)];refine iSup_le λ K=>iSup_le λ a=>?_
    obtain ⟨Q,x⟩:=q4E c a.2 (a.1.trans inter_subset_right);have hd:Disjoint P.region Q.region:=x.symm ▸ hp.mono_right (a.1.trans inter_subset_left)
    have hd':Disjoint (P.join Q hd).region (s \ c.1.source):=by rw[Pieces.region_join,x,disjoint_union_left];exact ⟨hp.mono_right sdiff_subset,disjoint_left.mpr λ _ h h'=>h'.2 (a.1 h).2⟩
    have hh:=ih _ (hs.diff v) l _ hd';rw[Pieces.region_join,measure_union hd Q.compact.measurableSet,x] at hh;rwa[<- add_assoc,w1 (μ K)]
 rw[MeasurableSet.univ.measure_eq_iSup_isCompact μ];refine iSup_le λ K=>iSup_le λ _=>iSup_le λ a=>?_
 have o:K⊆⋃ c:k4 n Y,c.1.source:=λ y _=>mem_iUnion.mpr ⟨⟨chartAt (k2 n) y,chart_mem_atlas _ _⟩,mem_chart_source _ _⟩;obtain ⟨t,p⟩:=a.elim_finite_subcover _ (λ c=>c.1.open_source) o;let P:Pieces n Y:=⟨0,Fin.elim0,Fin.elim0,λ i=>i.elim0,λ i=>i.elim0⟩
 have q:P.region=∅:=by simp [P,Pieces.region]
 simpa only [q,measure_empty,zero_add] using f t K a.measurableSet p P (by simp [q])
end Total
section Point
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]{f:Y->k0}
abbrev zl(n k:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y]:=
 k4 n Y->k5 n k
def qF(n:ℕ){Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y](y:Y):k4 n Y:=⟨chartAt (k2 n) y,chart_mem_atlas _ _⟩
lemma qK(y:Y):y∈(qF n y).1.source:=mem_chart_source _ _
def zx(f:Y->k0)(c:k4 n Y)(x:k2 n):=sqrt (gram (f∘c.1.symm) x).det
lemma q5.factor_cont(a:q5 n f)(c:k4 n Y):kj (zx f c) c.1.target:=by intro x hx;have d:=q40 ((a.smooth c).contDiffAt (c.1.open_target.mem_nhds hx));exact (m3.matrix_det.continuousAt.comp d).sqrt.continuousWithinAt
lemma q5.factor_pos(d:q5 n f)(c:k4 n Y){x}(a:x∈c.1.target):0 < zx f c x:=jT.mpr (d.pos c x a).det_pos
lemma q5.continuous(d:q5 n f):Continuous f:=by
 rw[wR];intro y;let c:=qF n y;have a:y∈c.1.source:=qK y;have h:=(d.smooth c).continuousOn.continuousAt (c.1.open_target.mem_nhds (c.1.map_source a))
 exact (h.comp (c.1.continuousAt a)).congr (by
  filter_upwards [c.1.open_source.mem_nhds a] with z hz
  simp [c.1.left_inv hz])
def scalar(f:Y->k0)(a b:zl n k Y)(y:Y):k1:=
 let c:=qF n y;pairing (f∘c.1.symm) (b c) (a c) (c.1 y)/(zx f c (c.1 y):k1)
lemma q45{g:k2 n->k0}{x:k2 n}(c:(gram g x).PosDef)(a b:k5 n k):star (pairing g b a x)=pairing g a b x:=by
 have hs (i j):(gram g x)⁻¹ i j=(gram g x)⁻¹ j i:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M j i) c.inv.isHermitian.eq
 simp only[pairing,<- ja,mg,mh,j3,j4,Complex.conj_conj];congr 1;rw[kH];apply kn rfl
 intro i _;apply kn rfl
 intro j _;have d:(∏ r,(gram g x)⁻¹ (j r) (i r))=∏ r,(gram g x)⁻¹ (i r) (j r):=ws rfl λ _ _=>hs _ _;rw[d];ring
lemma zA(h:q5 n f)(a:zl n k Y)(y:Y):0<=(scalar f a a y).re:=by
 let c:=qF n y;have d:c.1 y∈c.1.target:=c.1.map_source (qK y)
 have i:0<=(pairing (f∘c.1.symm) (a c) (a c) (c.1 y)).re:=by
  by_cases hz:a c (c.1 y)=0
  . simp [pairing,hz]
  exact (vH (h.pos c _ d) hz).le
 unfold scalar;rw[pn];exact jE i (h.factor_pos c d).le
abbrev q14(h:q5 n f)(k:ℕ)(y:Y):PreInnerProductSpace.Core k1 (zl n k Y) where
 inner a b:=scalar f a b y
 conj_inner_symm a b:=by
  let c:=qF n y;have l:=h.pos c _ (c.1.map_source (qK y));change star (scalar f b a y)=scalar f a b y;unfold scalar;dsimp only
  rw[star_div₀,q45 l];simp [c]
 re_inner_nonneg a:=zA h a y
 add_left a b d:=by change scalar f (a+b) d y=scalar f a d y+scalar f b d y;simp only[scalar,pairing,mC,ks,mi,wp,kE,add_div]
 smul_left a b r:=by
  change scalar f (r•a) b y=star r*scalar f a b y;simp only[scalar,pairing,mE,kq,jn,mg,<- mX,kB,pD];refine kn rfl λ i _=>kn rfl λ j _=>?_
  ring
variable [IsManifold 𝓘(k1,k2 n) ∞ Y]
lemma q5.factor_transform(a:q5 n f):v6 (zx (n:=n) f):=by
 intro c d x hx;let A:=fderiv k0 (d.1∘c.1.symm) x;unfold zx
 rw[q15 (a.transition c d hx),pm,pm,pv,q0X,show A.det*(gram (f∘d.1.symm) (d.1 (c.1.symm x))).det*A.det =A.det ^ 2*(gram (f∘d.1.symm) (d.1 (c.1.symm x))).det by ring,
  wZ (jz _),k08]
lemma vs(i:q5 n f){a b:zl n k Y}(q:vx a)(p:vx b)(c:k4 n Y){x:k2 n}(l:x∈c.1.target):(zx f c x:k1)*scalar f a b (c.1.symm x) =pairing (f∘c.1.symm) (b c) (a c) x:=by let d:=qF n (c.1.symm x);have h:x∈(c.1.symm.trans d.1).source:=⟨l,qK _⟩;have o:(zx f d (d.1 (c.1.symm x)):k1)≠0:=je.mpr (i.factor_pos d (d.1.map_source h.2)).ne';rw[q1B (i.pos c x l) (i.transition c d h) (p c d x h) (q c d x h),i.factor_transform c d x h,j5,jg];change _*(_/(zx f d (d.1 (c.1.symm x)):k1))=_;rw[mZ,mU _ o]
def zc(a:zl n k Y):Prop:=vx a/\∀ c,kj (a c) c.1.target
lemma q0h(d:q5 n f){a b:zl n k Y}(q:zc a)(p:zc b):Continuous (scalar f a b):=by
 rw[wR];intro y;let c:=qF n y;have i:y∈c.1.source:=qK y;have l:=c.1.map_source i;have h:=c.1.open_target.mem_nhds l;have t:=zs ((d.smooth c).contDiffAt h) (d.pos c _ l) ((p.2 c).continuousAt h) ((q.2 c).continuousAt h);have r:=jl.continuousAt.comp ((d.factor_cont c).continuousAt h);refine ((t.div r (je.mpr (d.factor_pos c l).ne')).comp (c.1.continuousAt i)).congr ?_
 filter_upwards [c.1.open_source.mem_nhds i] with z hz
 have o:=vs d q.1 p.1 c (c.1.map_source hz);rw[c.1.left_inv hz] at o;exact (div_eq_iff (je.mpr (d.factor_pos c (c.1.map_source hz)).ne')).mpr (o.symm.trans (mY _ _))
end Point
section FormMass
open scoped ENNReal
open Set
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][MeasurableSpace Y][BorelSpace Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}
def vS(n:ℕ){Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][MeasurableSpace Y](f:Y->k0):Measure Y:=q27 (zx (n:=n) f)
lemma q5.locallyFinite(a:q5 n f):IsLocallyFiniteMeasure (vS n f):=a.factor_transform.locallyFinite a.factor_cont (λ c _ hx=>(a.factor_pos c hx).le)
def qL(f:Y->k0)(a:zl n k Y)(y:Y):=(scalar f a a y).re
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma zc.size_cont(d:q5 n f){a:zl n k Y}(c:zc a):Continuous (qL f a):=p1.comp (q0h d c c)
lemma q3I(d:q5 n f){a:zl n k Y}(h:zc a)(c:k4 n Y){K:Set (k2 n)}(i:kk K)(hs:K⊆c.1.target):(∫ y in c.1.symm '' K,qL f a y ∂vS n f) =∫ x in K,(pairing (f∘c.1.symm) (a c) (a c) x).re:=by
 have o:=(i.image_of_continuousOn (c.1.continuousOn_symm.mono hs)).measurableSet;have l:c.1.symm '' K⊆c.1.source:=mO.mpr λ _ hy=>c.1.map_target (hs hy);rw[vS,d.factor_transform.integral c o l (d.factor_cont c) (λ _ hx=>(d.factor_pos c hx).le) (h.size_cont d).aestronglyMeasurable,q3t c hs];apply j1 i.measurableSet
 intro x hx;simpa[qL] using mw Complex.re (vs d h.1 h.1 c (hs hx))
lemma q4g(c:q5 n f){a:zl n k Y}(l:zc a)(P:Pieces n Y):((vS n f).withDensity (λ y=>ofReal (qL f a y))) P.region =ofReal (P.mass f a):=by
 let o:=c.locallyFinite;let U:=λ i=>(P.chart i).1.symm '' P.sets i;have d (i):kk (U i):=(P.valid i).1.image_of_continuousOn ((P.chart i).1.continuousOn_symm.mono (P.valid i).2);have p:P.mass f a=∑ i,∫ y in U i,qL f a y ∂vS n f:=kn rfl λ i _=> (q3I c l _ (P.valid i).1 (P.valid i).2).symm;have h (y:Y):0<=qL f a y:=zA c a y;have q:Pairwise (λ i j=>Disjoint (U i) (U j)):=λ i j=>P.separate i j;rw[p,ENNReal.ofReal_sum_of_nonneg (λ _ _=>kY h),Pieces.region,measure_iUnion q (λ i=>(d i).measurableSet),tsum_fintype];apply kn rfl
 intro i _;exact (withDensity_apply _ (d i).measurableSet).trans (j2 ((l.size_cont c).continuousOn.integrableOn_compact (d i)) (kp h)).symm
lemma q2N [SecondCountableTopology Y](d:q5 n f){a:zl n k Y}(i:zc a)(hs:squareIntegrable f a):kf (qL f a) (vS n f):=by
 let o:=d.locallyFinite;let p:=ChartedSpace.locallyCompactSpace (k2 n) Y;let c:=(vS n f).withDensity (λ y=>ofReal (qL f a y));let l:IsLocallyFiniteMeasure c:=IsLocallyFiniteMeasure.withDensity_ofReal (i.size_cont d);obtain ⟨B,q⟩:=hs
 have h:c univ<=ofReal B:=by
  refine q23 (n:=n) c λ P=>?_
  unfold c;rw[q4g d i];exact pX (q P.m P.chart P.sets P.valid P.separate)
 refine ⟨(i.size_cont d).aestronglyMeasurable,?_⟩
 rw[hasFiniteIntegral_iff_ofReal (f:=qL f a) (kp (zA d a))];unfold c at h;rw[withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h;exact h.trans_lt pY
lemma q4w(d:q5 n f){a:zl n k Y}(l:zc a)(i:kf (qL f a) (vS n f))(c:k4 n Y)(K:Set (k2 n))(h:kk K)(hs:K⊆c.1.target):(∫ x in K,(pairing (f∘c.1.symm) (a c) (a c) x).re)<=∫ y,qL f a y ∂vS n f:=by rw[<- q3I d l c h hs];exact setIntegral_le_integral i (kp (zA d a))
end FormMass
section FormSpace
open scoped ComplexConjugate
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]{f:Y->k0}
lemma q43(c:q5 n f)(a b:zl n k Y)(y:Y):‖scalar f a b y‖<=qL f a y+qL f b y:=by
 let l:=q14 c k y;have h:=InnerProductSpace.Core.inner_mul_inner_self_le (𝕜:=k1) a b;rw[InnerProductSpace.Core.norm_inner_symm b a] at h;change ‖scalar f a b y‖*‖scalar f a b y‖<=qL f a y*qL f b y at h;have i:0<=qL f a y:=zA c a y;have d:0<=qL f b y:=zA c b y;apply wy _ (jD i d)
 nlinarith [jB i d]
lemma q1z(c:q5 n f)(a b d:zl n k Y)(y:Y):scalar f (a+b) d y=scalar f a d y+scalar f b d y:=(q14 c k y).add_left _ _ _
lemma scalar_add'(c:q5 n f)(a b d:zl n k Y)(y:Y):scalar f a (b+d) y=scalar f a b y+scalar f a d y:=by let h:=q14 c k y;exact InnerProductSpace.Core.inner_add_right (𝕜:=k1) a b d
lemma q1c(c:q5 n f)(r:k1)(a b:zl n k Y)(y:Y):scalar f (r•a) b y=conj r*scalar f a b y:=(q14 c k y).smul_left _ _ _
lemma scalar_smul'(c:q5 n f)(r:k1)(a b:zl n k Y)(y:Y):scalar f a (r•b) y=r*scalar f a b y:=by let d:=q14 c k y;exact InnerProductSpace.Core.inner_smul_right (𝕜:=k1) a b
def v8(g:Y->k0)(a:zl n k Y):zl n k Y:=λ c x=>(g (c.1.symm x):k1)•a c x
lemma q2t{g:Y->k0}(h:Continuous g){a:zl n k Y}(f:zc a):zc (v8 g a):=by
 constructor
 . intro c d x hx v;simp only[v8,kq,f.1 c d x hx v,d.1.left_inv (show c.1.symm x∈d.1.source from hx.2)]
 . intro c;exact (kd h).comp_continuousOn c.1.continuousOn_symm |>.smul (f.2 c)
lemma zN(g:Y->k0)(a b:zl n k Y)(y:Y):scalar f (v8 g a) b y=(g y:k1)*scalar f a b y:=by
 have c:(qF n y).1.symm ((qF n y).1 y)=y:=(qF n y).1.left_inv (qK y);simp only[scalar,pairing,v8,c,kq,jn,mg,j3,j4,<- mX,kB,pD];refine kn rfl λ _ _=>kn rfl λ _ _=>?_
 ring
lemma q0c(c:q5 n f)(a b:zl n k Y)(y:Y):conj (scalar f b a y)=scalar f a b y:=(q14 c k y).conj_inner_symm _ _
variable [MeasurableSpace Y][BorelSpace Y][IsManifold 𝓘(k1,k2 n) ∞ Y]
lemma v3(c:q5 n f){a b:zl n k Y}(l:zc a)(i:zc b)(h:kf (qL f a) (vS n f))(d:kf (qL f b) (vS n f)):kf (scalar f a b) (vS n f):=(h.add d).mono' (q0h c l i).aestronglyMeasurable (kp (q43 c a b))
def qa(i:q5 n f)(k:ℕ):Submodule k1 (zl n k Y) where
 carrier:={a | zc a/\kf (qL f a) (vS n f)}
 zero_mem':=by
  refine ⟨⟨?_,λ c=>m4⟩,?_⟩
  . intro c d x hx v;simp
  . have l:qL f (0:zl n k Y)=0:=by
     funext y;simp [qL,scalar,pairing]
    rw[l];exact integrable_zero Y k0 (vS n f)
 add_mem':=by
  rintro a b ⟨ha,hi⟩ ⟨hb,hj⟩;refine ⟨⟨?_,λ c=>(ha.2 c).add (hb.2 c)⟩,?_⟩
  . intro c d x hx v;simp only[mC,ks,ha.1 c d x hx v,hb.1 c d x hx v]
  . have h:=((v3 i ha ha hi hi).add (v3 i ha hb hi hj)).add
     ((v3 i hb ha hj hi).add (v3 i hb hb hj hj))
    have l:scalar f (a+b) (a+b)=(scalar f a a+scalar f a b) +
      (scalar f b a+scalar f b b):=by
     funext y;simp only[q1z i,scalar_add' i,mC]
    unfold qL;rw[l];exact h.re
 smul_mem':=by
  rintro r a ⟨ha,hi⟩;refine ⟨⟨?_,λ c=>(ha.2 c).const_smul r⟩,?_⟩
  . intro c d x hx v;simp only[mE,kq,ha.1 c d x hx v]
  . have l:scalar f (r•a) (r•a)=λ y=>conj r*(r*scalar f a a y):=by
     funext y;rw[q1c i,scalar_smul' i]
    unfold qL;rw[l];exact (((v3 i ha ha hi hi).const_mul r).const_mul (conj r)).re
structure zW(Y:Type)[MetricSpace Y] where
 w:Y->k0
 cont:Continuous w
 pos:∀ y,0 < w y
 bound:∃ C:k0,∀ y,w y<=C/\(w y)⁻¹<=C
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q3d(W:zW Y):Continuous (λ y=>(W.w y)⁻¹):=W.cont.inv₀ λ y=>(W.pos y).ne'
def qd(c:q5 n f)(k:ℕ){B:k0}(a:∀ y,|f y|<=B):zW Y where
 w y:=exp (-(zF n k*f y))
 cont:=((m2.mul c.continuous).neg).rexp
 pos _:=Real.exp_pos _
 bound:=by
  refine ⟨exp B,λ y=>⟨(q2s (n:=n) (k:=k) (a y)).2,?_⟩⟩
  rw[<- Real.exp_neg,neg_neg,Real.exp_le_exp];have h:=abs_le.mp (a y);unfold zF;split <;> linarith
variable (hf:q5 n f)(W:zW Y)
lemma q0A(a b:qa hf k):kf (scalar f a.1 b.1) (vS n f):=v3 hf a.property.1 b.property.1 a.property.2 b.property.2
def q1M(a:qa hf k):qa hf k:=by
 let g:=λ y=>(W.w y)⁻¹;have d:Continuous g:=q3d W;refine ⟨v8 g a.1,q2t d a.property.1,?_⟩
 have h:qL f (v8 g a.1)=λ y=>g y*(g y*qL f a.1 y):=by funext y;unfold qL;rw[zN,<- q0c hf (a.1) (v8 g a.1),zN,mr,j4,q0c hf];simp
 rw[h];obtain ⟨C,i⟩:=W.bound
 have c:∀ᵐ y ∂vS n f,‖g y‖<=C:=kp λ y=>by rw[jQ,abs_of_pos (wz.mpr (W.pos y))];exact (i y).2
 exact (a.property.2.bdd_mul d.aestronglyMeasurable c).bdd_mul d.aestronglyMeasurable c
def qS(a b:qa hf k)(y:Y):k1:=W.w y*scalar f a.1 b.1 y/(k.factorial:k1)
lemma vC(a b:qa hf k):kf (qS hf W a b) (vS n f):=by
 obtain ⟨C,d⟩:=W.bound
 have c:∀ᵐ y ∂vS n f,‖(W.w y:k1)‖<=C:=kp λ y=>by rw[jh,jQ,abs_of_pos (W.pos y)];exact (d y).1
 exact ((q0A hf a b).bdd_mul (kd W.cont).aestronglyMeasurable c).div_const _
abbrev q42(k:ℕ):PreInnerProductSpace.Core k1 (qa hf k) where
 inner a b:=∫ y,qS hf W a b y ∂vS n f
 conj_inner_symm a b:=by
  change conj (∫ y,qS hf W b a y ∂vS n f)=_;rw[<- px];apply kU
  refine kp λ y=>?_
  simp only[qS,map_div₀,mr,j4,mv,q0c hf]
 re_inner_nonneg a:=by
  rw[<- integral_re (vC hf W a a)];apply kY
  intro y;change 0<=(qS hf W a a y).re;unfold qS;rw[<- jd,pn,jf]
  exact jE (jB (W.pos y).le (zA hf a.1 y)) (by positivity)
 add_left a b d:=by
  rw[<- kV (vC hf W a d) (vC hf W b d)];apply kU
  refine kp λ y=>?_
  simp only[qS,Submodule.coe_add,q1z hf,wp,add_div]
 smul_left a b r:=by
  rw[<- kT];apply kU
  refine kp λ y=>?_
  simp only[qS,pw,q1c hf];ring
end FormSpace
section SumSpace
open UniformSpace
open scoped ComplexConjugate
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][MeasurableSpace Y][BorelSpace Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}(hf:q5 n f)(W:zW Y)
structure q7(E:Type)[NormedAddCommGroup E][InnerProductSpace k1 E] where
 put:∀ k,qa hf k →ₗ[k1] E
 same:∀ k (a b:qa hf k),inner k1 (put k a) (put k b)=∫ y,qS hf W a b y ∂vS n f
 different:∀ k l,k≠l->∀(a:qa hf k) (b:qa hf l),inner k1 (put k a) (put l b)=0
lemma q3l{V:Type}[AddCommGroup V][Module k1 V](c:PreInnerProductSpace.Core k1 V):∃ (E:Type) (_:NormedAddCommGroup E) (_:InnerProductSpace k1 E) (_:CompleteSpace E) (j:V →ₗ[k1] E),DenseRange j/\∀ a b,inner k1 (j a) (j b)=c.inner a b:=by
 let d:SeminormedAddCommGroup V:=InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=k1);let f:=InnerProductSpace.ofCore c;refine ⟨Completion V,inferInstance,inferInstance,inferInstance,Completion.toComplₗᵢ.toLinearMap,Completion.denseRange_coe,?_⟩
 exact λ a b=>Completion.inner_coe (𝕜:=k1) a b
lemma q3m(k:ℕ):∃ (E:Type) (_:NormedAddCommGroup E) (_:InnerProductSpace k1 E) (_:CompleteSpace E) (j:qa hf k →ₗ[k1] E),DenseRange j/\∀ a b,inner k1 (j a) (j b)=∫ y,qS hf W a b y ∂vS n f:=by exact q3l (q42 hf W k)
lemma q3H:∃ (E:Type) (_:NormedAddCommGroup E) (_:InnerProductSpace k1 E) (_:CompleteSpace E),Nonempty (q7 hf W E):=by
 choose G ng ip cp j hj using q3m hf W;let J (k):qa hf k →ₗ[k1] lp G 2:=(lp.lsingle (𝕜:=k1) (E:=G) 2 k).comp (j k);refine ⟨lp G 2,inferInstance,inferInstance,inferInstance,⟨⟨J,?_,?_⟩⟩⟩
 . intro k a b;change inner k1 (lp.single 2 k (j k a):lp G 2) (lp.single 2 k (j k b))=_;rw[lp.inner_single_left,lp.single_apply_self];exact (hj k).2 a b
 . intro k l h a b;change inner k1 (lp.single 2 k (j k a):lp G 2) (lp.single 2 l (j l b))=0;rw[lp.inner_single_left,lp.single_apply_ne _ _ _ h,mf]
variable {hf W}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
def q7.eval(H:q7 hf W E)(a:qa hf k):E →L[k1] k1:=(k.factorial:k1)•innerSL k1 (H.put k (q1M hf W a))
lemma q7.eval_put(H:q7 hf W E)(a b:qa hf k):H.eval a (H.put k b)=∫ y,scalar f a.1 b.1 y ∂vS n f:=by
 change (k.factorial:k1)*inner k1 (H.put k (q1M hf W a)) (H.put k b)=_;rw[H.same,<- kT];apply kU
 refine kp λ y=>?_
 have c:(W.w y:k1)≠0:=je.mpr (W.pos y).ne'
 have d:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
 change (k.factorial:k1)*((W.w y:k1) *scalar f (v8 (λ z=>(W.w z)⁻¹) a.1) b.1 y/(k.factorial:k1))=_;rw[zN,jc];field_simp
lemma q7.mass(H:q7 hf W E)(a:qa hf k)(c:k4 n Y)(K:Set (k2 n))(d:kk K)(hs:K⊆c.1.target):(∫ x in K,(pairing (f∘c.1.symm) (a.1 c) (a.1 c) x).re)<=(H.eval a (H.put k a)).re:=by rw[H.eval_put];exact (q4w hf a.property.1 a.property.2 c K d hs).trans_eq (integral_re (q0A hf a a))
end SumSpace
section Localization
open scoped ComplexConjugate
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][MeasurableSpace Y][BorelSpace Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}{hf:q5 n f}{W:zW Y}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
def qj(a:zl n k Y)(K:Set Y):Prop:=∀ c,∀ x∈c.1.target,c.1.symm x∉K->a c x=0
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma qj.scalar_zero{a:zl n k Y}{K:Set Y}(i:qj a K)(b:zl n k Y){y:Y}(l:y∉K):scalar f a b y=0:=by
 let c:=qF n y;have h:y∈c.1.source:=qK y
 have d:=i c _ (c.1.map_source h) (by rwa[c.1.left_inv h])
 simp only[c] at d;simp [scalar,pairing,d]
lemma q7.local_eval(H:q7 hf W E)(a b:qa hf k)(c:k4 n Y)(hs:qj b.1 c.1.source):conj (H.eval a (H.put k b)) =∫ x in c.1.target,pairing (f∘c.1.symm) (a.1 c) (b.1 c) x:=by
 have d:q0d c c.1.source=c.1.target:=Set.ext λ _=>⟨λ h=>h.2,λ h=>⟨c.1.map_target h,h⟩⟩;rw[H.eval_put,<- px];simp_rw[q0c hf];rw[<- pl (s:=c.1.source) (λ _ hy=>hs.scalar_zero a.1 hy),vS,hf.factor_transform.integral c c.1.open_source.measurableSet (Set.Subset.refl _) (hf.factor_cont c) (λ _ hx=>(hf.factor_pos c hx).le) (q0A hf b a).aestronglyMeasurable.restrict,d];apply j1 c.1.open_target.measurableSet
 intro x hx;exact jg.trans (vs hf b.property.1.1 a.property.1.1 c hx)
lemma q7.kills(H:q7 hf W E)(a b:qa hf (k+1))(c:k4 n Y)(hs:qj b.1 c.1.source)(o:q2K (f∘c.1.symm) c.1.target (k+1) (a.1 c))(t:k5 n k)(h:ContDiff k0 ∞ t)(i:ki t)(d:tsupport t⊆c.1.target)(l:Set.EqOn (b.1 c) (qJ t) c.1.target):H.eval a (H.put (k+1) b)=0:=by
 apply (starRingEnd k1).injective
 rw[H.local_eval a b c hs,mo];refine Eq.trans ?_ (o t h i d)
 apply j1 c.1.open_target.measurableSet
 intro x hx;simp only[pairing,l hx]
end Localization
section TestForms
open ContinuousAlternatingMap
lemma zv{a b:k5 n k}{x:k2 n}(h:a =ᶠ[nhds x] b):qJ a x=qJ b x:=by
 have c:v7 a =ᶠ[nhds x] v7 b:=h.mono λ y hy=>by simp [v7,hy]
 simp only[qJ,mE,mC,h.extDeriv_eq,v7,c.extDeriv_eq]
lemma q2d{a b:k5 n k}{x:k2 n}(d:ka a x)(c:ka b x):qJ (a+b) x=qJ a x+qJ b x:=by rw[q0o (d.add c),q0o d,q0o c,fderiv_add d c,_root_.map_add,alternatizeUncurryFin_add]
lemma q1F(a:k5 n k)(x:k2 n)(r:k1):qJ (r•a) x=r•qJ a x:=by
 have d {l}(b:k5 n l):v7 (r•b)=r•v7 b:=by funext y;ext v;rfl
 have c:v7 (extDeriv (v7 (r•a))) x=r•v7 (extDeriv (v7 a)) x:=by rw[d,v7,vp];ext v;rfl
 simp only[qJ,mE,mC,vp,c];module
lemma q10(x:k2 n):qJ (0:k5 n k) x=0:=by change qJ (λ _:k2 n=>(0:qi n k)) x=0;rw[q0o (differentiableAt_const _),ma,_root_.map_zero];exact (alternatizeUncurryFinCLM k0 (k2 n) k1).map_zero
lemma q2P{U:Set (k2 n)}(c:kl U){a:k5 n k}(f:k9 a U):k9 (qJ a) U:=by
 have d:=(jX c).mp f;refine ((q2j n k).contDiff.comp_contDiffOn d.2).congr ?_
 exact λ _ hx=>q0o ((d.1 _ hx).differentiableAt (c.mem_nhds hx))
lemma q0N{U:Set (k2 n)}(c:kl U){a:k5 n k}(f:k9 a U){x}(d:x∈U):qJ (qJ a) x=0:=by
 have h:qJ a =ᶠ[nhds x] q2j n k∘fderiv k0 a:=by
  filter_upwards [c.mem_nhds d] with y hy
  exact q0o ((f.contDiffAt (c.mem_nhds hy)).differentiableAt (by decide))
 have hs:=f.contDiffAt (c.mem_nhds d)
 have i:=(hs.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
 rw[q0o (((q2P c f).contDiffAt (c.mem_nhds d)).differentiableAt (by decide)),
  h.fderiv_eq,((q2j n k).hasFDerivAt.comp x i.hasFDerivAt).fderiv,q4o]
 exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric (q49 (hs.isSymmSndFDerivAt (by simp;decide)))
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
def q1T(n k:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y]:Submodule k1 (zl n k Y) where
 carrier:={a | vx a/\(∀ c,k9 (a c) c.1.target) ∧
  (∀ c x,x∉c.1.target->a c x=0)/\∃ K:Set Y,kk K/\qj a K}
 zero_mem':=by
  refine ⟨?_,λ _=>m7,λ _ _ _=>rfl,∅,isCompact_empty,λ _ _ _ _=>rfl⟩
  intro c d x hx v;simp
 add_mem':=by
  rintro a b ⟨ha,hda,hza,K,hK,hKa⟩ ⟨hb,hdb,hzb,L,hL,hLb⟩;refine ⟨?_,λ c=>(hda c).add (hdb c),?_,K ∪ L,hK.union hL,?_⟩
  . intro c d x hx v;simp only[mC,ks,ha c d x hx v,hb c d x hx v]
  . intro c x hx;simp [hza c x hx,hzb c x hx]
  . intro c x hx hn;simp [hKa c x hx (λ h=>hn (.inl h)),hLb c x hx (λ h=>hn (.inr h))]
 smul_mem':=by
  rintro r a ⟨ha,hda,hza,K,hK,hKa⟩;refine ⟨?_,λ c=>(hda c).const_smul r,?_,K,hK,?_⟩
  . intro c d x hx v;simp only[mE,kq,ha c d x hx v]
  . intro c x hx;simp [hza c x hx]
  . intro c x hx hn;simp [hKa c x hx hn]
abbrev qH(n k:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y]:=
 ↥(q1T n k Y)
lemma z3{a b:qH n k Y}(d:∀ c,∀ x∈c.1.target,a.1 c x=b.1 c x):a=b:=by
 apply wk
 funext c x;by_cases hx:x∈c.1.target
 . exact d c x hx
 . rw[a.property.2.2.1 c x hx,b.property.2.2.1 c x hx]
def zr(a:zl n k Y):zl n (k+1) Y:=λ c=>c.1.target.indicator (qJ (a c))
lemma qQ(a:zl n k Y)(c:k4 n Y){x}(d:x∈c.1.target):zr a c x=qJ (a c) x:=kx d _
lemma vr{a:zl n k Y}{K:Set Y}(d:km K)(h:qj a K):qj (zr a) K:=by
 intro c x hx hn
 have f:a c =ᶠ[nhds x] 0:=by
  filter_upwards [c.1.open_target.mem_nhds hx,(c.1.symm.continuousAt hx).preimage_mem_nhds (d.isOpen_compl.mem_nhds hn)] with y hy hy'
  exact h c y hy hy'
 rw[qQ a c hx,zv f,q10]
variable [IsManifold 𝓘(k1,k2 n) ∞ Y]
lemma q3W(a:qH n k Y):zr a.1∈q1T n (k+1) Y:=by
 obtain ⟨r,hs,_,K,i,o⟩:=a.property;refine ⟨?_,?_,λ _ _ hx=>kw hx _,K,i,vr i.isClosed o⟩
 . intro c d x hx v;let F:=d.1∘c.1.symm;have h:=(c.1.symm.trans d.1).open_source;have l:=qR c d
   have p:a.1 c =ᶠ[nhds x] zp F (a.1 d):=by
    filter_upwards [h.mem_nhds hx] with y hy
    ext w;exact r c d y hy w
   have q:∀ᶠ y in nhds x,DifferentiableAt k1 F y:=by
    filter_upwards [h.mem_nhds hx] with y hy
    exact (l.contDiffAt (h.mem_nhds hy)).differentiableAt (by decide)
   have f:F x∈d.1.target:=d.1.map_source hx.2
   rw[qQ _ c hx.1,qQ _ d (x:=d.1 (c.1.symm x)) f,zv p,q32 ((l.contDiffAt (h.mem_nhds hx)).restrict_scalars k0) q (((hs d).contDiffAt (d.1.open_target.mem_nhds f)).differentiableAt (by decide))]
   rfl
 . intro c;exact (q2P c.1.open_target (hs c)).congr (λ _ hx=>qQ _ _ hx)
def za(n k:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]:qH n k Y →ₗ[k1] qH n (k+1) Y where
 toFun a:=⟨zr a.1,q3W a⟩
 map_add' a b:=by
  refine z3 λ c x hx=>?_
  change zr (a.1+b.1) c x=zr a.1 c x+zr b.1 c x;rw[qQ _ _ hx,qQ _ _ hx,qQ _ _ hx];have d:=c.1.open_target.mem_nhds hx
  exact q2d (((a.property.2.1 c).contDiffAt d).differentiableAt (by decide))
   (((b.property.2.1 c).contDiffAt d).differentiableAt (by decide))
 map_smul' r a:=by
  refine z3 λ c x hx=>?_
  change zr (r•a.1) c x=r•zr a.1 c x;rw[qQ _ _ hx,qQ _ _ hx];exact q1F (a.1 c) x r
lemma q4I(a:qH n k Y):za n (k+1) Y (za n k Y a)=0:=by
 refine z3 λ c x hx=>?_
 have d:zr a.1 c =ᶠ[nhds x] qJ (a.1 c):=by
  filter_upwards [c.1.open_target.mem_nhds hx] with y hy
  exact qQ _ _ hy
 change zr (zr a.1) c x=0;rw[qQ _ _ hx,zv d];exact q0N c.1.open_target (a.property.2.1 c) hx
variable [MeasurableSpace Y][BorelSpace Y]{f:Y->k0}
lemma q1U(d:q5 n f)(a:qH n k Y):a.1∈qa d k:=by
 let p:=d.locallyFinite;obtain ⟨o,hs,_,K,i,l⟩:=a.property;have h:zc a.1:=⟨o,λ c=>(hs c).continuousOn⟩;refine ⟨h,(h.size_cont d).integrable_of_hasCompactSupport ?_⟩
 refine i.of_isClosed_subset (ky _) (jm ?_ i.isClosed)
 intro y hy;by_contra hn
 exact hy (show qL f a.1 y=0 by unfold qL;rw[l.scalar_zero a.1 hn,Complex.zero_re])
def qe(c:q5 n f)(k:ℕ):qH n k Y →ₗ[k1] qa c k where
 toFun a:=⟨a.1,q1U c a⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
end TestForms
section Graded
open scoped DirectSum
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
abbrev qx(n:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y]:=
 ⨁ l:ℕ,qH n l Y
end Graded
local instance testGroup {Y:Type} [MetricSpace Y] [ChartedSpace (k2 n) Y] :AddCommGroup (qH n k Y):=Module.addCommMonoidToAddCommGroup k1
section Graded
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
def q3(k:ℕ):qH n k Y →ₗ[k1] qx n Y:=DirectSum.lof k1 ℕ (λ l=>qH n l Y) k
variable [IsManifold 𝓘(k1,k2 n) ∞ Y]
def z0(n:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]:Module.End k1 (qx n Y):=DirectSum.toModule k1 ℕ _ λ l=>(q3 (l+1)).comp (za n l Y)
lemma zb(a:qH n k Y):z0 n Y (q3 k a)=q3 (k+1) (za n k Y a):=by unfold z0 q3;rw[wg,mA]
lemma q4y:z0 n Y*z0 n Y=0:=by
 apply DirectSum.linearMap_ext
 intro l;apply LinearMap.ext
 intro a;change z0 n Y (z0 n Y (q3 l a))=0;rw[zb,zb,q4I,mo]
variable [MeasurableSpace Y][BorelSpace Y]{f:Y->k0}{hf:q5 n f}{W:zW Y}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
def q7.embed(H:q7 hf W E):qx n Y →ₗ[k1] E:=DirectSum.toModule k1 ℕ E λ l=>(H.put l).comp (qe hf l)
lemma q7.embed_put(H:q7 hf W E)(a:qH n k Y):H.embed (q3 k a)=H.put k (qe hf k a):=by unfold q7.embed q3;rw[wg,mA]
def zJ(n:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y]:ℕ → Set (qx n Y)
 | 0=>∅
 | k+1=>{w | ∃ (a:qH n k Y) (c:k4 n Y) (t:k5 n k),w=q3 k a/\ContDiff k0 ∞ t/\ki t/\tsupport t⊆c.1.target ∧
    Set.EqOn (a.1 c) t c.1.target ∧
    ∃ K:Set Y,kk K/\K⊆c.1.source/\qj a.1 K}
lemma q7.kills_lower(H:q7 hf W E)(a:qa hf k)(v:∀ c,q2K (f∘c.1.symm) c.1.target k (a.1 c))(w:qx n Y)(l:w∈zJ n Y k):H.eval a (H.embed (z0 n Y w))=0:=by
 cases k with
 | zero=>exact False.elim l
 | succ k=>
   obtain ⟨b,c,t,rfl,p,q,o,r,K,hK,i,y⟩:=l;rw[zb,H.embed_put];refine H.kills a _ c ?_ (v c) t p q o ?_
   . intro d x hx hn;exact vr hK.isClosed y d x hx (λ h=>hn (i h))
   . intro x hx;change zr b.1 c x=qJ t x;rw[qQ _ _ hx];exact zv (wV (c.1.open_target.mem_nhds hx) r)
end Graded
section Plateau
open Set
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]
def qc(n:ℕ){Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y](a:Y->k0):=∀ c:k4 n Y,k9 (a∘c.1.symm) c.1.target
lemma q1k(y:Y):∃ (s:Set Y) (a:Y->k0),s∈nhds y/\qc n a/\(∀ z∈s,a z=1)/\∃ (K:Set Y) (c:k4 n Y),kk K/\K⊆c.1.source/\∀ z∉K,a z=0:=by
 classical
 let c:=qF n y;have i:y∈c.1.source:=qK y;have hx:=c.1.map_source i;obtain ⟨b,r,hk,q,_,he⟩:=ps (n:=⊤) (c.1.open_target.mem_nhds hx);let K:=c.1.symm '' tsupport b;have v:kk K:=IsCompact.image_of_continuousOn hk (c.1.continuousOn_symm.mono r);have o:K⊆c.1.source:=image_subset_iff.mpr λ _ f=>c.1.map_target (r f);let g:=λ x=>smoothTransition (2*b x);have hg:ContDiff k0 ∞ g:=Real.smoothTransition.contDiff.comp (m5.mul q);let a:=c.1.source.indicator (g∘c.1)
 have f (z)(l:z∉K):a z=0:=by
   by_cases h:z∈c.1.source
   . have h0:b (c.1 z)=0:=by
      by_contra hn';exact l ⟨_,subset_closure (show c.1 z∈Function.support b from hn'),c.1.left_inv h⟩
     simp [a,h,g,h0]
   . exact indicator_of_notMem h _
 let s:={z | z∈c.1.source/\1 < 2*b (c.1 z)};refine ⟨s,a,?_,?_,?_,K,c,v,o,f⟩
 . have hh:ContinuousAt (λ z=>2*b (c.1 z)) y:=continuousAt_const.mul (q.continuous.continuousAt.comp (c.1.continuousAt i))
   exact Filter.inter_mem (c.1.open_source.mem_nhds i) (hh.eventually (Ioi_mem_nhds (show 1 < 2*b (c.1 y) by rw[he];norm_num)))
 . intro d x hdx;by_cases h:d.1.symm x∈c.1.source
   . have t:x∈(d.1.symm.trans c.1).source:=⟨hdx,h⟩;have p:=(d.1.symm.trans c.1).open_source.mem_nhds t;have ht:=((qR d c).contDiffAt p).restrict_scalars k0;refine ((hg.contDiffAt.comp x ht).congr_of_eventuallyEq ?_).contDiffWithinAt
     filter_upwards [p] with u hu'
     exact indicator_of_mem (show d.1.symm u∈c.1.source from hu'.2) _
   . have l:=mt (@o _) h;refine ((contDiffAt_const (c:=(0:k0))).congr_of_eventuallyEq ?_).contDiffWithinAt
     filter_upwards [(d.1.symm.continuousAt hdx).preimage_mem_nhds (v.isClosed.isOpen_compl.mem_nhds l)] with u h'
     exact f _ h'
 . intro z hz';rw[show a z=g (c.1 z) from indicator_of_mem hz'.1 _];exact Real.smoothTransition.one_of_one_le hz'.2.le
lemma q4K{K:Set Y}(l:kk K):∃ d:Y->k0,qc n d/\(∀ z∈K,d z=1)/\∃ L:Set Y,kk L/\∀ z∉L,d z=0:=by
 refine l.induction_on ?_ ?_ ?_ ?_
 . exact ⟨0,λ _=>m7,λ _ h=>h.elim,∅,isCompact_empty,λ _ _=>rfl⟩
 . rintro s t h ⟨d,a,i,hk'⟩;exact ⟨d,a,λ z f=>i z (h f),hk'⟩
 . rintro s t ⟨d,a,i,A,hA,f⟩ ⟨ψ,hψ,hp,B,hB,hw⟩;refine ⟨λ z=>d z+ψ z-d z*ψ z,λ c=>((a c).add (hψ c)).sub ((a c).mul (hψ c)),?_,A ∪ B,hA.union hB,?_⟩
   . rintro z (h | h)
     . dsimp only;rw[i z h];ring
     . dsimp only;rw[hp z h];ring
   . intro z h;simp [f z (λ h'=>h (.inl h')),hw z (λ h'=>h (.inr h'))]
 . intro y _;obtain ⟨s,d,hs,a,i,L,_,o,_,f⟩:=q1k (n:=n) y;exact ⟨s,mem_nhdsWithin_of_mem_nhds hs,d,a,i,L,o,f⟩
end Plateau
section ClosureEquation
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
def q2T(K:Set Y)(a b:zl n k Y):Prop:=∀ c,∀ x∈c.1.target,c.1.symm x∈K->a c x=b c x
lemma q2T.mono{K L:Set Y}{a b:zl n k Y}(h:q2T L a b)(hs:K⊆L):q2T K a b:=λ c x hx hy=>h c x hx (hs hy)
lemma q2T.scalar{K:Set Y}{a b:zl n k Y}(h:q2T K a b)(f:Y->k0)(t:zl n k Y){y:Y}(l:y∈K):OMA.MO304034.scalar f t a y=OMA.MO304034.scalar f t b y:=by
 let c:=qF n y;have d:y∈c.1.source:=qK y
 have i:=h c _ (c.1.map_source d) (by rwa[c.1.left_inv d])
 simp only[c] at i;simp only[OMA.MO304034.scalar,pairing,i]
variable [IsManifold 𝓘(k1,k2 n) ∞ Y]
lemma q2o{a:zl n k Y}(ha:vx a)(hs:∀ c,k9 (a c) c.1.target)(hd:∀ c,∀ x∈c.1.target,qJ (a c) x=0){K:Set Y}(y:kk K):∃ b:qH n k Y,q2T K b.1 a/\q2T K (za n k Y b).1 0:=by
 let hl:=ChartedSpace.locallyCompactSpace (k2 n) Y;obtain ⟨A,hA,o,_⟩:=exists_compact_between y isOpen_univ (Set.subset_univ K);obtain ⟨r,q,he,L,hL,t⟩:=q4K (n:=n) hA;let b:zl n k Y:=λ c=>c.1.target.indicator (v8 r a c);have p (c:k4 n Y) (x) (f:x∈c.1.target) :b c x=(r (c.1.symm x):k1)•a c x:=kx f _
 have hb:b∈q1T n k Y:=by
  refine ⟨?_,?_,λ _ _ h=>kw h _,L,hL,?_⟩
  . intro c d x f v;have i:c.1.symm x∈d.1.source:=f.2;rw[p c x f.1,p d _ (d.1.map_source i),d.1.left_inv i,kq,kq,ha c d x f v]
  . intro c;exact (((kb (q c)).smul (hs c))).congr (λ _ f=>p c _ f)
  . intro c x f hn;rw[p _ _ f,t _ hn,j9];ext v;simp
 have l:q2T A b a:=by intro c x f i;rw[p _ _ f,he _ i,j8,jr]
 refine ⟨⟨b,hb⟩,l.mono (o.trans mb),?_⟩
 intro c x f i
 have h:b c =ᶠ[nhds x] a c:=by
  filter_upwards [c.1.open_target.mem_nhds f,(c.1.symm.continuousAt f).preimage_mem_nhds (wH.mem_nhds (o i))] with z hz' hu
  exact l c z hz' (mb hu)
 change zr b c x=0;rw[qQ _ _ f,zv h,hd c x f]
variable [MeasurableSpace Y][BorelSpace Y]{f:Y->k0}{hf:q5 n f}{W:zW Y}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
lemma q7.locality(H:q7 hf W E)(w:qx n Y)(k:ℕ):∃ K:Set Y,kk K/\∀ a b:qa hf k,q2T K a.1 b.1->inner k1 (H.embed w) (H.put k a)=inner k1 (H.embed w) (H.put k b):=by
 induction w using we with
 | zero=>exact ⟨∅,isCompact_empty,λ _ _ _=>by simp⟩
 | add u v hu hv=>
   obtain ⟨A,p,d⟩:=hu;obtain ⟨B,o,c⟩:=hv;refine ⟨A ∪ B,p.union o,λ a b he=>?_⟩
   rw[ml,mc,mc,d a b (he.mono k0e),c a b (he.mono k0f)]
 | of l t=>
   obtain ⟨K,i,hs⟩:=t.property.2.2.2;refine ⟨K,i,λ a b he=>?_⟩
   change inner k1 (H.embed (q3 l t)) _=inner k1 (H.embed (q3 l t)) _;rw[H.embed_put];by_cases h:l=k
   . subst l;rw[H.same,H.same];apply kU
     refine kp λ y=>?_
     change (W.w y:k1)*scalar f t.1 a.1 y/(k.factorial:k1) =(W.w y:k1)*scalar f t.1 b.1 y/(k.factorial:k1);by_cases hy:y∈K
     . rw[he.scalar f t.1 hy]
     . rw[hs.scalar_zero a.1 hy,hs.scalar_zero b.1 hy]
   . rw[H.different _ _ h,H.different _ _ h]
lemma q7.closed(H:q7 hf W E){S:Module.End k1 (qx n Y)}(d:zo (T:=qx n Y) H.embed (z0 n Y) S)(a:qa hf k)(hs:∀ c,k9 (a.1 c) c.1.target)(i:∀ c,∀ x∈c.1.target,qJ (a.1 c) x=0)(w:qx n Y):inner k1 (H.embed (S w)) (H.put k a)=0:=by
 obtain ⟨A,q,o⟩:=H.locality (S w) k;obtain ⟨B,p,l⟩:=H.locality w (k+1);obtain ⟨b,h,f⟩:=q2o a.property.1.1 hs i (q.union p);rw[<- o (qe hf k b) a (h.mono k0e),<- H.embed_put];apply inner_eq_zero_symm.mp
 rw[<- d,zb,H.embed_put];apply inner_eq_zero_symm.mp
 rw[l _ 0 (f.mono k0f),mo,mf]
end ClosureEquation
section WeightedDifferentials
open ContinuousAlternatingMap
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
lemma q4N{U:Set (k2 n)}(c:kl U){a:k5 n k}(d:k9 a U):k9 (extDeriv a) U:=by change k9 ((alternatizeUncurryFinCLM (n:=k) k0 (k2 n) k1)∘fderiv k0 a) U;exact (alternatizeUncurryFinCLM (n:=k) k0 (k2 n) k1).contDiff.comp_contDiffOn ((jX c).mp d).2
lemma q4G(x:k2 n):extDeriv (0:k5 n k) x=0:=by change extDeriv (λ _:k2 n=>(0:qi n k)) x=0;rw[extDeriv,ma];exact (alternatizeUncurryFinCLM k0 (k2 n) k1).map_zero
def q1m(a:zl n k Y):zl n (k+1) Y:=λ c=>c.1.target.indicator (extDeriv (a c))
lemma vq(a:zl n k Y)(c:k4 n Y){x}(d:x∈c.1.target):q1m a c x=extDeriv (a c) x:=kx d _
lemma q3J{a:zl n k Y}{K:Set Y}(d:km K)(h:qj a K):qj (q1m a) K:=by
 intro c x hx hn
 have f:a c =ᶠ[nhds x] 0:=by
  filter_upwards [c.1.open_target.mem_nhds hx,(c.1.symm.continuousAt hx).preimage_mem_nhds (d.isOpen_compl.mem_nhds hn)] with y hy hy'
  exact h c y hy hy'
 rw[vq a c hx,f.extDeriv_eq,q4G]
variable [IsManifold 𝓘(k1,k2 n) ∞ Y]
lemma q4n(a:qH n k Y):q1m a.1∈q1T n (k+1) Y:=by
 obtain ⟨q,hs,_,K,i,l⟩:=a.property;refine ⟨?_,?_,λ _ _ hx=>kw hx _,K,i,q3J i.isClosed l⟩
 . intro c d x hx v;let F:=d.1∘c.1.symm;have h:=(c.1.symm.trans d.1).open_source;have p:=qR c d
   have o:a.1 c =ᶠ[nhds x] zp F (a.1 d):=by
    filter_upwards [h.mem_nhds hx] with y hy
    ext w;exact q c d y hy w
   have f:F x∈d.1.target:=d.1.map_source hx.2
   rw[vq _ c hx.1,vq _ d (x:=d.1 (c.1.symm x)) f,o.extDeriv_eq,
    show extDeriv (zp F (a.1 d)) x=zp F (extDeriv (a.1 d)) x from extDeriv_pullback (((hs d).contDiffAt (d.1.open_target.mem_nhds f)).differentiableAt (by decide)) ((p.contDiffAt (h.mem_nhds hx)).restrict_scalars k0) (by simp;decide)]
   rfl
 . intro c;exact (q4N c.1.open_target (hs c)).congr (λ _ hx=>vq _ _ hx)
def q4J(n k:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]:qH n k Y →ₗ[k1] qH n (k+1) Y where
 toFun a:=⟨q1m a.1,q4n a⟩
 map_add' a b:=by
  refine z3 λ c x hx=>?_
  change q1m (a.1+b.1) c x=q1m a.1 c x+q1m b.1 c x;rw[vq _ _ hx,vq _ _ hx,vq _ _ hx];have d:=c.1.open_target.mem_nhds hx
  exact extDeriv_add (((a.property.2.1 c).contDiffAt d).differentiableAt (by decide))
   (((b.property.2.1 c).contDiffAt d).differentiableAt (by decide))
 map_smul' r a:=by
  refine z3 λ c x hx=>?_
  change q1m (r•a.1) c x=r•q1m a.1 c x;rw[vq _ _ hx,vq _ _ hx];exact vp (a.1 c) x r
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q4v{g:Y->k0}(o:qc n g)(a:qH n k Y):v8 g a.1∈q1T n k Y:=by
 obtain ⟨p,hs,f,K,l,i⟩:=a.property;refine ⟨?_,λ c=>(kb (o c)).smul (hs c),?_,K,l,?_⟩
 . intro c d x hx v;have h:c.1.symm x∈d.1.source:=hx.2;simp only[v8,kq,p c d x hx v,d.1.left_inv h]
 . intro c x hx;ext v;simp [v8,f c x hx]
 . intro c x hx hn;ext v;simp [v8,i c x hx hn]
def qn{g:Y->k0}(d:qc n g)(k:ℕ):Module.End k1 (qH n k Y) where
 toFun a:=⟨v8 g a.1,q4v d a⟩
 map_add' a b:=by
  refine z3 λ c x _=>?_
  exact smul_add (g (c.1.symm x):k1) (a.1 c x) (b.1 c x)
 map_smul' r a:=by
  refine z3 λ c x _=>?_
  exact py (g (c.1.symm x):k1) r (a.1 c x)
variable {f:Y->k0}
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma qv(a:q5 n f)(s:k0):qc n (λ y=>exp (s*f y)):=λ c=>(m7.mul (a.smooth c)).exp
def q1P(a:q5 n f)(s:k0)(l:ℕ):qH n l Y →ₗ[k1] qH n (l+1) Y:=(qn (qv a s) (l+1)).comp ((q4J n l Y-za n l Y).comp (qn (qv a (-s)) l))
def vG(a:q5 n f)(s:k0):Module.End k1 (qx n Y):=DirectSum.toModule k1 ℕ _ λ l=>(q3 (l+1)).comp (q1P a s l)
lemma vL(c:q5 n f)(s:k0)(a:qH n k Y):vG c s (q3 k a)=q3 (k+1) (q1P c s k a):=by unfold vG q3;rw[wg,mA]
def qB(c:q5 n f)(k:ℕ)(a:Module.End k1 (qx n Y)):Operators (qx n Y) n k where
 P:=vG c (zF n k)
 Q:=z0 n Y
 Pstar:=I•(a*z0 n Y-z0 n Y*a)
 Qstar:=-I•(a*vG c (zF n k)-vG c (zF n k)*a)
 L:=(zF n k:k1)⁻¹•(I•(vG c (zF n k)*z0 n Y+z0 n Y*vG c (zF n k)))
 Lambda:=a
 kahlerP:=rfl
 kahlerQ:=rfl
 curvature:=by
  have h:(zF n k:k1)≠0:=by unfold zF;split <;> simp
  rw[smul_inv_smul₀ h]
 complex:=q4y
end WeightedDifferentials
section Multipliers
open scoped ENNReal ComplexConjugate
open Set Filter
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][MeasurableSpace Y][BorelSpace Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}{hf:q5 n f}{W:zW Y}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma qc.cont{g:Y->k0}(d:qc n g):Continuous g:=by
 rw[wR];intro y;let c:=qF n y;have a:y∈c.1.source:=qK y;have h:=(d c).continuousOn.continuousAt (c.1.open_target.mem_nhds (c.1.map_source a))
 exact (h.comp (c.1.continuousAt a)).congr (by
  filter_upwards [c.1.open_source.mem_nhds a] with z hz
  simp [c.1.left_inv hz])
def q2J(g:Y->k0):Prop:=Continuous g/\∀ y,0<=g y/\g y<=1
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q2J.sub{g:Y->k0}(h:q2J g):q2J (λ y=>1-g y):=⟨m2.sub h.1,λ y=>⟨k0c.mpr (h.2 y).2,sub_le_self _ (h.2 y).1⟩⟩
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma zG(c:q5 n f)(g:Y->k0)(a b:zl n k Y)(y:Y):scalar f a (v8 g b) y=(g y:k1)*scalar f a b y:=by rw[<- q0c c,zN,mr,j4,q0c c]
variable {g:Y->k0}
def zi(h:q5 n f)(d:q2J g)(k:ℕ):Module.End k1 (qa h k) where
 toFun a:=by
  refine ⟨v8 g a.1,q2t d.1 a.property.1,?_⟩
  have l:qL f (v8 g a.1)=λ y=>g y*(g y*qL f a.1 y):=by funext y;simp only[qL,zN,zG h,jf]
  rw[l]
  have i:∀ᵐ y ∂vS n f,‖g y‖<=1:=ko λ y=>by rw[jQ,jR (d.2 y).1];exact (d.2 y).2
  exact (a.property.2.bdd_mul d.1.aestronglyMeasurable i).bdd_mul d.1.aestronglyMeasurable i
 map_add' a b:=by
  apply wk
  funext c x;exact smul_add (g (c.1.symm x):k1) (a.1 c x) (b.1 c x)
 map_smul' r a:=by
  apply wk
  funext c x;exact py (g (c.1.symm x):k1) r (a.1 c x)
lemma q46(d:q2J g)(a:qa hf k):a-zi hf d k a=zi hf d.sub k a:=by
 apply wk
 funext c x;change a.1 c x-(g (c.1.symm x):k1)•a.1 c x =((1-g (c.1.symm x):k0):k1)•a.1 c x;ext v;simp [sub_mul]
def zE(W:zW Y)(a:qa hf k)(y:Y):=(qS hf W a a y).re
lemma zu(W:zW Y)(a:qa hf k):kf (zE W a) (vS n f):=(vC hf W a a).re
lemma q0E(W:zW Y)(a:qa hf k)(y:Y):0<=zE W a y:=by
 unfold zE qS;rw[<- jd,pn,jf]
 exact jE (jB (W.pos y).le (zA hf a.1 y)) (by positivity)
lemma q7.norm_sq(H:q7 hf W E)(a:qa hf k):‖H.put k a‖^2=∫ y,zE W a y ∂vS n f:=by rw[<- k0i (𝕜:=k1),H.same];exact (integral_re (vC hf W a a)).symm
lemma q0M(W:zW Y)(c:q2J g)(a:qa hf k)(y:Y):zE W (zi hf c k a) y=g y ^ 2*zE W a y:=by change ((W.w y:k1)*scalar f (v8 g a.1) (v8 g a.1) y/(k.factorial:k1)).re=_;unfold zE qS;rw[zN,zG hf,<- jf];congr 1;push_cast;ring
lemma q7.contract(H:q7 hf W E)(c:q2J g)(a:qa hf k):‖H.put k (zi hf c k a)‖<=‖H.put k a‖:=by
 apply wy _ (js _)
 rw[H.norm_sq,H.norm_sq];refine kX (zu _ _) (zu _ _) λ y=>?_
 rw[q0M];exact mul_le_of_le_one_left (q0E _ _ _) (pow_le_one₀ (c.2 y).1 (c.2 y).2)
lemma q7.tight [SecondCountableTopology Y](H:q7 hf W E)(a:qa hf k){l:k0}(d:0 < l):∃ K:Set Y,kk K/\∀(h:Y->k0) (c:q2J h),(∀ y∈K,h y=1)->‖H.put k a-H.put k (zi hf c k a)‖<=l:=by
 let r:=ChartedSpace.locallyCompactSpace (k2 n) Y;let μ:=(vS n f).withDensity (λ y=>ofReal (zE W a y));let q:IsFiniteMeasure μ:=isFiniteMeasure_withDensity_ofReal (zu W a).2;obtain ⟨K,_,o,i⟩:=MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr (pow_pos d 2)).ne';refine ⟨K,o,λ h c he=>?_⟩
 apply wy _ d.le
 rw[<- mm,q46,H.norm_sq];have p:=zu W (zi hf c.sub k a)
 have heq:∫ y,zE W (zi hf c.sub k a) y ∂vS n f =
    ∫ y in Kᶜ,zE W (zi hf c.sub k a) y ∂vS n f:=by
   refine (pl λ y hy=>?_).symm
   rw[q0M];simp [he y (not_not.mp hy)]
 rw[heq];refine (kX p.restrict (zu W a).restrict ?_).trans ?_
 . intro y;rw[q0M];exact mul_le_of_le_one_left (q0E _ _ _) (pow_le_one₀ (c.sub.2 y).1 (c.sub.2 y).2)
 . unfold μ at i;rw[<- Set.compl_eq_univ_sdiff,withDensity_apply _ o.measurableSet.compl,<- j2 (zu W a).restrict (ko (q0E W a))] at i;exact (ENNReal.ofReal_lt_ofReal_iff'.mp i).1.le
end Multipliers
section Limits
open Filter Set
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][MeasurableSpace Y][BorelSpace Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}{hf:q5 n f}{W:zW Y}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]{g:Y->k0}
def qs(a:qc n g):Module.End k1 (qx n Y):=DirectSum.toModule k1 ℕ _ λ l=>(q3 l).comp (qn a l)
omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma vy(c:qc n g)(a:qH n k Y):qs c (q3 k a)=q3 k (qn c k a):=by unfold qs q3;rw[wg,mA]
lemma q7.move(H:q7 hf W E)(c:qc n g)(d:q2J g)(w:qx n Y)(a:qa hf k):inner k1 (H.embed w) (H.put k (zi hf d k a)) =inner k1 (H.embed (qs c w)) (H.put k a):=by
 induction w using we with
 | zero=>simp
 | add s t hs ht=>rw[ml,ml,ml,mc,mc,hs,ht]
 | of l t=>
   change inner k1 (H.embed (q3 l t)) _=inner k1 (H.embed (qs c (q3 l t))) _;rw[vy,H.embed_put,H.embed_put];by_cases h:l=k
   . subst l;rw[H.same,H.same];apply kU
     refine ko λ y=>?_
     change (W.w y:k1)*scalar f t.1 (v8 g a.1) y/(k.factorial:k1) =(W.w y:k1)*scalar f (v8 g t.1) a.1 y/(k.factorial:k1);rw[zN,zG hf]
   . rw[H.different _ _ h,H.different _ _ h]
def q7.over(H:q7 hf W E)(k:ℕ)(K:Set Y):Set E:=closure (H.put k '' {a | qj a.1 K})
lemma q7.degree_mem(H:q7 hf W E)(a:qa hf k){u:E}(c:u∈(span k1 (insert (H.put k a) ((λ w=>H.embed (z0 n Y w)) '' zJ n Y k))).topologicalClosure):u∈closure (Set.range (H.put k)):=by
 have d:span k1 (insert (H.put k a) ((λ w=>H.embed (z0 n Y w)) ''
    zJ n Y k))<=LinearMap.range (H.put k):=by
  refine Submodule.span_le.mpr ?_
  rintro z (h | ⟨w,hw,rfl⟩)
  . exact ⟨a,h.symm⟩
  . cases k with
    | zero=>exact False.elim hw
    | succ k=>
      obtain ⟨b,_,_,rfl,_⟩:=hw
      exact ⟨qe hf (k+1) (za n k Y b),by
       simp only[zb,H.embed_put]⟩
 exact k05 d c
end Limits
section SpanTests
open Set
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y]
lemma q2B(a:qH n k Y)(c:k4 n Y){K:Set Y}(p:kk K)(f:K⊆c.1.source)(hs:qj a.1 K):q3 k a∈zJ n Y (k+1):=by
 have i:=p.image_of_continuousOn (c.1.continuousOn.mono f);have q:c.1 '' K⊆c.1.target:=image_subset_iff.mpr λ _ hy=>c.1.map_source (f hy)
 have l (x:k2 n)(d:x∉c.1 '' K):a.1 c x=0:=by
   by_cases h:x∈c.1.target
   . exact hs c x h (λ r=>d ⟨_,r,c.1.right_inv h⟩)
   . exact a.property.2.2.1 c x h
 have o:tsupport (a.1 c)⊆c.1 '' K:=by
   apply jm _ i.isClosed
   intro x d;by_contra hn;exact d (l x hn)
 refine ⟨a,c,a.1 c,rfl,?_,i.of_isClosed_subset (ky _) o,o.trans q,Set.eqOn_refl _ _,K,p,f,hs⟩
 apply contDiff_iff_contDiffAt.mpr
 intro x;by_cases d:x∈c.1 '' K
 . exact (a.property.2.1 c).contDiffAt (c.1.open_target.mem_nhds (q d))
 . refine (contDiffAt_const (c:=(0:qi n k))).congr_of_eventuallyEq ?_
   filter_upwards [i.isClosed.isOpen_compl.mem_nhds d] with y hy
   exact l y hy
variable [IsManifold 𝓘(k1,k2 n) ∞ Y]
lemma q4A{K:Set Y}(hk:kk K)(k:ℕ):∃ (i:Y->k0) (f:qc n i),(∀ y∈K,i y=1)/\∀ a:qH n k Y,q3 k (qn f k a)∈span k1 (zJ n Y (k+1)):=by
 refine hk.induction_on ?_ ?_ ?_ ?_
 . have q:qc n (0:Y->k0):=λ _=>m7;refine ⟨0,q,λ _ h=>h.elim,λ a=>?_⟩
   have o:qn q k a=0:=by
     refine z3 λ c x _=>?_
     change ((0:k0):k1)•a.1 c x=0;ext v;simp
   rw[o,mo];exact Submodule.zero_mem _
 . rintro s t hst ⟨i,f,l,h⟩;exact ⟨i,f,λ y hy=>l y (hst hy),h⟩
 . rintro s t ⟨i,f,l,hA⟩ ⟨ψ,hψ,hp,hB⟩;let g:=λ y=>i y+ψ y-i y*ψ y;have p:qc n g:=λ c=> ((f c).add (hψ c)).sub ((f c).mul (hψ c));refine ⟨g,p,?_,λ a=>?_⟩
   . rintro y (h | h)
     . unfold g;rw[l y h];ring
     . unfold g;rw[hp y h];ring
   . have h:qn p k a=qn f k a+qn hψ k a +
        (-1:k1)•qn f k (qn hψ k a):=by
       refine z3 λ c x _=>?_
       change (g (c.1.symm x):k1)•a.1 c x =(i (c.1.symm x):k1)•a.1 c x+(ψ (c.1.symm x):k1)•a.1 c x +(-1:k1)•(i (c.1.symm x):k1)•(ψ (c.1.symm x):k1)•a.1 c x;ext v;simp only[g,kq,ks,jn,Complex.ofReal_add,j6,j5];ring
     rw[h,ml,ml,mn];exact Submodule.add_mem _ (Submodule.add_mem _ (hA a) (hB a)) (Submodule.smul_mem _ _ (hA _))
 . intro y _;obtain ⟨s,i,hs,f,l,L,c,hL,r,o⟩:=q1k (n:=n) y;refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,i,f,l,λ a=>subset_span (q2B _ c hL r ?_)⟩
   intro d x _ hn;change (i (d.1.symm x):k1)•a.1 d x=0;ext v;simp [o _ hn]
lemma q22(a:qH n k Y):q3 k a∈span k1 (zJ n Y (k+1)):=by
 obtain ⟨K,o,hs⟩:=a.property.2.2.2;obtain ⟨f,d,i,h⟩:=q4A (n:=n) o k
 have l:qn d k a=a:=by
  refine z3 λ c x hx=>?_
  change (f (c.1.symm x):k1)•a.1 c x=a.1 c x;by_cases hy:c.1.symm x∈K
  . rw[i _ hy,j8,jr]
  . ext v;simp [hs c x hx hy]
 exact l ▸ h a
variable [MeasurableSpace Y][BorelSpace Y]{f:Y->k0}{hf:q5 n f}{W:zW Y}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
lemma q7.lower_all(H:q7 hf W E){u:E}(f:u∈closure (Set.range (H.put k)))(d:∀ w∈zJ n Y k,inner k1 (H.embed (z0 n Y w)) u=0)(w:qx n Y):inner k1 (H.embed (z0 n Y w)) u=0:=by
 induction w using we with
 | zero=>simp
 | add s t hs ht=>rw[ml,ml,mc,hs,ht,w5]
 | of l a=>
   change inner k1 (H.embed (z0 n Y (q3 l a))) u=0;by_cases h:l+1=k
   . subst k;let F:=(innerSL k1 u).toLinearMap.comp (H.embed.comp (z0 n Y));have c:span k1 (zJ n Y (l+1))<=LinearMap.ker F:=Submodule.span_le.mpr λ z hz=>inner_eq_zero_symm.mp (d z hz);exact inner_eq_zero_symm.mp (show F (q3 l a)=0 from c (q22 a))
   . rw[zb,H.embed_put];let z:=H.put (l+1) (qe hf (l+1) (za n l Y a))
     have c:range (H.put k)⊆(innerSL k1 z).ker:=by rintro _ ⟨b,rfl⟩;exact H.different _ _ h _ b
     exact jm c (innerSL k1 z).isClosed_ker f
end SpanTests
section KahlerAlgebra
open scoped Matrix
def qy(r:k3 n):k2 n →L[k0] k1:=k6.comp ((if r.2 then Complex.imCLM else Complex.reCLM).comp (proj r.1))
lemma zm(r:k3 n)(v:k2 n):qy r v=(qo v r:k1):=by rcases r with ⟨i,b⟩;cases b <;> rfl
lemma zO(r s:k3 n):qy r (axis s)=if s=r then 1 else 0:=by
 rw[zm];rcases r with ⟨i,b⟩;rcases s with ⟨j,c⟩;by_cases h1:j=i
 . subst h1;cases b <;> cases c <;> simp [qo,axis]
 . cases b <;> simp [qo,axis,h1,Ne.symm h1]
def z6(α:k2 n →L[k0] k1)(a:qi n k):qi n (k+1):=alternatizeUncurryFin (α.smulRight a)
lemma zd(α:k2 n →L[k0] k1)(a:qi n k)(v:Fin (k+1)->k2 n):z6 α a v=∑ i:Fin (k+1),(-1:ℤ)^i.1•(α (v i)*a (i.removeNth v)):=by simp [z6,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
def qh(r:k3 n):qi n k →ₗ[k1] qi n (k+1) where
 toFun a:=z6 (qy r) a
 map_add' a b:=by ext v;simp [zd,mul_add,Finset.sum_add_distrib]
 map_smul' c a:=by
  ext v;simp only[zd,RingHom.id_apply,kq,jn,kB];refine kn rfl λ i _=>?_
  rw[mQ,mQ];ring
def qg(r:k3 n):qi n (k+1) →ₗ[k1] qi n k where
 toFun a:=a.curryLeft (axis r)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma zU(r:k3 n)(a:qi n k)(v:Fin (k+1)->k2 n):qh r a v=∑ i:Fin (k+1),(-1:ℤ)^i.1•((qo (v i) r:k1)*a (i.removeNth v)):=by simp [qh,zd,zm]
lemma vK(r:k3 n)(a:qi n (k+1))(v:Fin k->k2 n):qg r a v=a (vecCons (axis r) v):=rfl
lemma qq{ι:Type}(s:Finset ι)(f:ι->qi n k)(v:Fin k->k2 n):(∑ i∈s,f i) v=∑ i∈s,f i v:=by
 classical
 induction s using pt with
 | empty=>simp
 | insert x t hx ih=>rw[pr hx,pr hx,ks,ih]
lemma zz(α:k2 n →L[k0] k1)(a:qi n k):z6 α a=∑ r:k3 n,α (axis r)•qh r a:=by
 ext v;rw[zd,qq];simp only[kq,jn,zU,kB];rw[kH];refine kn rfl λ i _=>?_
 have c:α (v i)=∑ r:k3 n,(qo (v i) r:k1)*α (axis r):=by
  conv_lhs=>rw[<- qD (v i)]
  simp [zM,map_sum,Complex.real_smul]
 rw[c,kC,kD];refine kn rfl λ r _=>?_
 rw[mQ,mQ];ring
lemma v2(r s:k3 n)(a:qi n 0):qg r (qh s a)=(if r=s then (1:k1) else 0)•a:=by
 ext v;rw[vK,zU,Fin.sum_univ_one];simp only[Fin.val_zero,pow_zero,one_zsmul,Matrix.cons_val_zero,kq,jn]
 have c:(qo (axis r) s:k1)=if r=s then 1 else 0:=by rw[<- zm,zO]
 rw[c,Subsingleton.elim (Fin.removeNth 0 (vecCons (axis r) v)) v]
lemma q1N(r s:k3 n)(a:qi n (k+1)):qg r (qh s a)+qh s (qg r a)=(if r=s then (1:k1) else 0)•a:=by
 ext v
 have c:Fin.removeNth 0 (vecCons (axis r) v)=v:=by funext j;rfl
 have d:(qo (axis r) s:k1)=if r=s then 1 else 0:=by rw[<- zm,zO]
 rw[ks,vK,zU,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_zsmul,Matrix.cons_val_zero,c,d,zU,kq,jn];simp only[vK]
 suffices h:∑ i:Fin (k+1),(-1:ℤ) ^ (i.succ:ℕ) •
    ((qo (vecCons (axis r) v i.succ) s:k1) *a (i.succ.removeNth (vecCons (axis r) v))) +
    ∑ i:Fin (k+1),(-1:ℤ) ^ (i:ℕ) •
     ((qo (v i) s:k1)*a (vecCons (axis r) (i.removeNth v)))=0 by
  linear_combination h
 rw[<- kE];refine kI λ i _=>?_
 have f:i.succ.removeNth (vecCons (axis r) v) =
    vecCons (axis r) (i.removeNth v):=by
  funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>
    change vecCons (axis r) v (i.succ.succAbove j.succ)=v (i.succAbove j)
    have hs:i.succ.succAbove j.succ=(i.succAbove j).succ:=by
     ext
     simp only[Fin.succAbove,Fin.val_succ];split_ifs with d h2
     . rfl
     . simp_all [Fin.lt_def]
     . simp_all [Fin.lt_def];omega
     . rfl
    rw[hs];rfl
 rw[Matrix.cons_val_succ,f,Fin.val_succ,pow_succ,mQ,mQ];push_cast;ring
lemma q1K(a:qi n (k+1)):∑ r:k3 n,qh r (qg r a)=((k+1:ℕ):k1)•a:=by
 have c:∑ r:k3 n,qh r (qg r a) =
   alternatizeUncurryFin (a.curryLeft):=by
  ext v;rw[qq,kt];simp only[zU,vK];rw[kH];refine kn rfl λ i _=>?_
  rw[<- kD];congr 1;change ∑ r:k3 n,(qo (v i) r:k1)*(a.curryLeft (axis r)) (i.removeNth v) =(a.curryLeft (v i)) (i.removeNth v);conv_rhs=>rw[<- qD (v i)]
  simp [zM,map_sum,Complex.real_smul]
 rw[c,ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft];ext v;simp
lemma q0w(r:k3 n):qt (qm r)=- qt r:=by rcases r with ⟨i,b⟩;cases b <;> simp [qt,qm]
def qb(G:Matrix (k3 n) (k3 n) k0)(r s:k3 n):k0:=qt r*G (qm r) s
def qf(G:Matrix (k3 n) (k3 n) k0)(r s:k3 n):k0:=-qt s*G⁻¹ r (qm s)
lemma q3R{G:Matrix (k3 n) (k3 n) k0}(hs:G.IsHermitian)(a:∀ r s,G r s=qt r*qt s*G (qm r) (qm s))(r s:k3 n):qb G s r=- qb G r s:=by
 have c:G (qm s) r=G r (qm s):=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M r (qm s)) hs.eq
 unfold qb
 rw[c,a r (qm s),show qm (qm s)=s by rcases s with ⟨i,b⟩;simp [qm],q0w]
 linear_combination-(qt r*G (qm r) s)*q03 s
lemma q2v{G:Matrix (k3 n) (k3 n) k0}(c:G.PosDef)(a:∀ r s,G⁻¹ r s=qt r*qt s*G⁻¹ (qm r) (qm s))(r s:k3 n):qf G s r=- qf G r s:=by
 have d:G⁻¹ s (qm r)=G⁻¹ (qm r) s:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M (qm r) s) c.inv.isHermitian.eq
 unfold qf
 rw[d,a (qm r) s,show qm (qm r)=r by rcases r with ⟨i,b⟩;simp [qm],q0w]
 linear_combination (qt s*G⁻¹ r (qm s))*q03 r
lemma q0q{G:Matrix (k3 n) (k3 n) k0}(d:G.PosDef)(a b:k3 n):∑ c:k3 n,qb G a c*qf G c b=if a=b then -1 else 0:=by
 have f:(G*G⁻¹) (qm a) (qm b)=if a=b then 1 else 0:=by
  rw[p9 _ (wi.mpr d.det_pos.ne')];by_cases h:a=b
  . subst h;simp
  . simp [h,q3v.ne h]
 calc
  ∑ c:k3 n,qb G a c*qf G c b
    = (- qt a*qt b)*(G*G⁻¹) (qm a) (qm b):=by
      rw[p8,kB];refine kn rfl λ c _=>?_
      unfold qb qf;ring
  _=if a=b then -1 else 0:=by
      rw[f];split_ifs with h
      . subst h;linear_combination-q03 a
      . ring
def zZ(G:Matrix (k3 n) (k3 n) k0)(k:ℕ):qi n k →ₗ[k1] qi n (k+2) where
 toFun a:=(2⁻¹:k1)•∑ r:k3 n,∑ s:k3 n,(qb G r s:k1)•qh r (qh s a)
 map_add' a b:=by simp only[ml,smul_add,kE]
 map_smul' c a:=by simp only[RingHom.id_apply,mn,py (_:k1) c,<- kD]
def q8(G:Matrix (k3 n) (k3 n) k0)(k:ℕ):qi n (k+2) →ₗ[k1] qi n k where
 toFun a:=(2⁻¹:k1)•∑ r:k3 n,∑ s:k3 n,(qf G r s:k1)•qg s (qg r a)
 map_add' a b:=by simp only[ml,smul_add,kE]
 map_smul' c a:=by simp only[RingHom.id_apply,mn,py (_:k1) c,<- kD]
lemma z1(r s:k3 n)(a:qi n (k+1)):qg r (qh s a)=(if r=s then (1:k1) else 0)•a-qh s (qg r a):=eq_sub_of_add_eq (q1N r s a)
lemma q4h{G:Matrix (k3 n) (k3 n) k0}(c:G.PosDef):∑ a:k3 n,∑ b:k3 n,qb G a b*qf G b a=- (2*(n:k0)):=by
 have h:∀ a:k3 n,∑ b:k3 n,qb G a b*qf G b a=-1:=λ a=>by simpa using q0q c a a
 simp only[h,kO,kN,Fintype.card_prod,k06,Fintype.card_bool,mR];push_cast;ring
lemma q1Z{G:Matrix (k3 n) (k3 n) k0}(v:G.PosDef)(hj:∀ r s,G r s=qt r*qt s*G (qm r) (qm s))(t:∀ r s,G⁻¹ r s=qt r*qt s*G⁻¹ (qm r) (qm s))(a:qi n (k+1)):∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•((if s=q then (1:k1) else 0)•qh p (qg r a)-(if s=p then (1:k1) else 0)•qh q (qg r a)+(if r=p then (1:k1) else 0)•qh q (qg s a)-(if r=q then (1:k1) else 0)•qh p (qg s a)) =(4:k1)•∑ x:k3 n,qh x (qg x a):=by
 have d:=q3R v.isHermitian hj;have c:=q2v v t
 have l (x y:k3 n):
    (∑ z:k3 n,(qb G x z*qf G z y:k1))=if x=y then -1 else 0:=by
  have:=mw Complex.ofReal (q0q v x y)
  push_cast at this;simpa[apply_ite] using this
 have o:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•((if s=q then (1:k1) else 0)•qh p (qg r a)) =
    ∑ x:k3 n,qh x (qg x a):=by
  have f (p q r:k3 n):∑ s:k3 n,(qb G p q*qf G r s:k1)•((if s=q then (1:k1) else 0)•qh p (qg r a)) =
     (qb G p q*qf G r q:k1)•qh p (qg r a):=by
    have h (s:k3 n):(qb G p q*qf G r s:k1)•((if s=q then (1:k1) else 0)•qh p (qg r a)) =
      if s=q then (qb G p q*qf G r s:k1)•qh p (qg r a) else 0:=by
     split_ifs <;> module
    simp_rw[h];simp only[kP,kM,↓reduceIte]
  simp_rw[f];trans ∑ p:k3 n,∑ r:k3 n,(∑ q:k3 n,(qb G p q*qf G r q:k1))•qh p (qg r a)
  . refine kn rfl λ p _=>?_
    rw[kH];refine kn rfl λ r _=>?_
    rw[<- Finset.sum_smul]
  . refine kn rfl λ p _=>?_
    have hs (r:k3 n):(∑ q:k3 n,(qb G p q*qf G r q:k1)) =
      if p=r then 1 else 0:=by
     have:(∑ q:k3 n,(qb G p q*qf G r q:k1)) =
       - ∑ q:k3 n,(qb G p q*qf G q r:k1):=by
      rw[<- kG];refine kn rfl λ q _=>?_
      rw[c q r];push_cast;ring
     rw[this,l p r];split_ifs <;> ring
    have h (r:k3 n):(∑ q:k3 n,(qb G p q*qf G r q:k1))•qh p (qg r a) =
      if p=r then qh p (qg r a) else 0:=by
     rw[hs r];split_ifs <;> module
    simp_rw[h];simp only[wv,kM,↓reduceIte]
 have h2:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•((if s=p then (1:k1) else 0)•qh q (qg r a)) =
    - ∑ x:k3 n,qh x (qg x a):=by
  rw[kH]
  have i:∀ q p r s:k3 n,(qb G p q*qf G r s:k1)•((if s=p then (1:k1) else 0)•qh q (qg r a)) =
     - ((qb G q p*qf G r s:k1)•((if s=p then (1:k1) else 0)•qh q (qg r a))):=by
    intro q p r s
    have h:(qb G p q*qf G r s:k1)=- (qb G q p*qf G r s:k1):=by rw[d q p];push_cast;ring
    rw[h];module
  simp_rw[i,kG];exact mw Neg.neg o
 have h3:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•((if r=p then (1:k1) else 0)•qh q (qg s a)) =
    ∑ x:k3 n,qh x (qg x a):=by
  rw[kH]
  have i (q p:k3 n):∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•((if r=p then (1:k1) else 0)•qh q (qg s a)) =∑ s:k3 n,∑ r:k3 n,
     (qb G q p*qf G s r:k1)•((if r=p then (1:k1) else 0)•qh q (qg s a)):=by
    rw[kH];refine kn rfl λ s _=>kn rfl λ r _=>?_
    rw[d q p,c s r];congr 1;push_cast;ring
  simp_rw[i];exact o
 have h4:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•((if r=q then (1:k1) else 0)•qh p (qg s a)) =
    - ∑ x:k3 n,qh x (qg x a):=by
  have i (p q:k3 n):∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•((if r=q then (1:k1) else 0)•qh p (qg s a))=- ∑ s:k3 n,∑ r:k3 n,
     (qb G p q*qf G s r:k1)•((if r=q then (1:k1) else 0)•qh p (qg s a)):=by
    rw[kH,<- kG];refine kn rfl λ s _=>?_
    rw[<- kG];refine kn rfl λ r _=>?_
    have h:(qb G p q*qf G r s:k1)=- (qb G p q*qf G s r:k1):=by rw[c s r];push_cast;ring
    rw[h];module
  simp_rw[i,kG];exact mw Neg.neg o
 simp only[smul_sub,smul_add,kF,kE,o,h2,h3,h4];module
lemma zS{ι:Type}(s:Finset ι)(c:ι->k1)(x:qi n k):(∑ i∈s,c i)•x=∑ i∈s,c i•x:=by ext v;rw[kq,jn,qq,kC];rfl
lemma q0x{G:Matrix (k3 n) (k3 n) k0}(t:G.PosDef)(l:∀ r s,G⁻¹ r s=qt r*qt s*G⁻¹ (qm r) (qm s))(a:qi n k):∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0)-(if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) =(-4*(n:k1))•a:=by
 have d:=q2v t l
 have h:(∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G q p:k1)) =
   - (2*(n:k1)):=by
  have:=mw Complex.ofReal (q4h t)
  push_cast at this;simpa using this
 have v:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0))•a) =
   (-2*(n:k1))•a:=by
  have y (p q:k3 n):∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0))•a) =
    (qb G p q*qf G q p:k1)•a:=by
   have o (r s:k3 n):(qb G p q*qf G r s:k1)•(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0))•a) =
     if s=p then (if r=q then (qb G p q*qf G r s:k1)•a else 0) else 0:=by
    split_ifs <;> module
   simp_rw[o];simp only[kP,kM,↓reduceIte]
  have c:∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G q p:k1)•a =
    (∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G q p:k1))•a:=by
   rw[zS];refine kn rfl λ p _=>(zS _ _ _).symm
  have heq:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0))•a) =∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G q p:k1)•a:=kn rfl λ p _=>kn rfl λ q _=>y p q;rw[heq,c,h];module
 have h2:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•(((if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) =
   (2*(n:k1))•a:=by
  have x (p q:k3 n):∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•(((if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) =
    (qb G p q*qf G p q:k1)•a:=by
   have o (r s:k3 n):(qb G p q*qf G r s:k1)•(((if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) =
     if s=q then (if r=p then (qb G p q*qf G r s:k1)•a else 0) else 0:=by
    split_ifs <;> module
   simp_rw[o];simp only[kP,kM,↓reduceIte]
  have f:(∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G p q:k1)) =
    - ∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G q p:k1):=by
   simp_rw[<- kG];refine kn rfl λ p _=>kn rfl λ q _=>?_
   rw[d p q];push_cast;ring
  have c:∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G p q:k1)•a =
    (∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G p q:k1))•a:=by
   rw[zS];refine kn rfl λ p _=>(zS _ _ _).symm
  have heq:∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•(((if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) =∑ p:k3 n,∑ q:k3 n,(qb G p q*qf G p q:k1)•a:=kn rfl λ p _=>kn rfl λ q _=>x p q;rw[heq,c,f,h];module
 have i (p q r s:k3 n):(qb G p q*qf G r s:k1)•(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0)-(if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) =(qb G p q*qf G r s:k1)•(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0))•a)-(qb G p q*qf G r s:k1)•(((if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a):=by module
 simp_rw[i,kF];rw[v,h2];module
lemma v9(G:Matrix (k3 n) (k3 n) k0)(a:qi n k):q8 G k (zZ G k a) =(4⁻¹:k1)•∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•qg s (qg r (qh p (qh q a))):=by
 simp only[q8,zZ,mz,mB,mn,mq,kD,jo];refine kn rfl λ p _=>kn rfl λ q _=> kn rfl λ r _=>kn rfl λ s _=>?_
 congr 1;ring
lemma q3w{G:Matrix (k3 n) (k3 n) k0}(l:G.PosDef)(i:∀ r s,G⁻¹ r s=qt r*qt s*G⁻¹ (qm r) (qm s))(a:qi n 0):-q8 G 0 (zZ G 0 a)=((0:k1)-n)•a:=by
 rw[v9]
 have h:∀ x:qi n 0,- ((4⁻¹:k1)•x)=(4⁻¹:k1)•(-x):=λ _=>by module
 rw[h,<- kG];simp_rw[<- kG]
 have f (c:k1)(x:qi n 0):- (c•x)=c•(-x):=by module
 simp_rw[f]
 have d (p q r s:k3 n):- qg s (qg r (qh p (qh q a))) =(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0)
   - (if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a):=by
  rw[z1 r p (qh q a),mm,v2 r q a,mn,mn,mn,v2 s q a,v2 s p a];module
 simp_rw[d];rw[q0x l i];module
lemma q3T{G:Matrix (k3 n) (k3 n) k0}(l:G.PosDef)(o:∀ r s,G r s=qt r*qt s*G (qm r) (qm s))(i:∀ r s,G⁻¹ r s=qt r*qt s*G⁻¹ (qm r) (qm s))(a:qi n 1):-q8 G 1 (zZ G 1 a)=((1:k1)-n)•a:=by
 rw[v9]
 have h:∀ x:qi n 1,- ((4⁻¹:k1)•x)=(4⁻¹:k1)•(-x):=λ _=>by module
 rw[h,<- kG];simp_rw[<- kG]
 have f (c:k1)(x:qi n 1):- (c•x)=c•(-x):=by module
 simp_rw[f]
 have d (p q r s:k3 n):- qg s (qg r (qh p (qh q a))) =(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0)-(if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) +((if s=q then (1:k1) else 0)•qh p (qg r a)-(if s=p then (1:k1) else 0)•qh q (qg r a)+(if r=p then (1:k1) else 0)•qh q (qg s a)
   - (if r=q then (1:k1) else 0)•qh p (qg s a)):=by
  rw[z1 r p (qh q a),z1 r q a,mm,mn,mm,mn,mm,mn,z1 s q a,z1 s p a,z1 s p (qh q (qg r a)),v2 s q (qg r a),mn];module
 simp_rw[d,smul_add,kE];rw[q0x l i,q1Z l o i,q1K];push_cast;module
lemma q3g{G:Matrix (k3 n) (k3 n) k0}(i:G.PosDef)(l:∀ r s,G r s=qt r*qt s*G (qm r) (qm s))(h:∀ r s,G⁻¹ r s=qt r*qt s*G⁻¹ (qm r) (qm s))(a:qi n (k+2)):zZ G k (q8 G k a)-q8 G (k+2) (zZ G (k+2) a) =(((k+2:ℕ):k1)-n)•a:=by
 have o:zZ G k (q8 G k a) =(4⁻¹:k1)•∑ p:k3 n,∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,
     (qb G p q*qf G r s:k1)•qh p (qh q (qg s (qg r a))):=by
  have t:zZ G k (q8 G k a) =(4⁻¹:k1)•∑ r:k3 n,∑ s:k3 n,∑ p:k3 n,∑ q:k3 n,
      (qb G p q*qf G r s:k1)•qh p (qh q (qg s (qg r a))):=by
    simp only[q8,zZ,mz,mB,mn,mq,kD,jo];refine kn rfl λ r _=>kn rfl λ s _=> kn rfl λ p _=>kn rfl λ q _=>?_
    congr 1;ring
  rw[t];congr 1;trans ∑ r:k3 n,∑ p:k3 n,∑ q:k3 n,∑ s:k3 n,(qb G p q*qf G r s:k1)•qh p (qh q (qg s (qg r a)))
  . refine kn rfl λ r _=>?_
    rw[kH];refine kn rfl λ p _=>kH
  . rw[kH];refine kn rfl λ p _=>kH
 have d (c:k1)(x y:qi n (k+2)):c•x-c•y=c•(x-y):=by module
 rw[o,v9,d];simp_rw[<- kF,d]
 have f (p q r s:k3 n):qh p (qh q (qg s (qg r a)))-qg s (qg r (qh p (qh q a))) =(((if r=q then (1:k1) else 0)*(if s=p then (1:k1) else 0)-(if r=p then (1:k1) else 0)*(if s=q then (1:k1) else 0))•a) +((if s=q then (1:k1) else 0)•qh p (qg r a)-(if s=p then (1:k1) else 0)•qh q (qg r a)+(if r=p then (1:k1) else 0)•qh q (qg s a)
    - (if r=q then (1:k1) else 0)•qh p (qg s a)):=by
  rw[z1 r p (qh q a),z1 r q a,mm,mn,mm,mn,mm,mn,z1 s q a,z1 s p a,z1 s p (qh q (qg r a)),z1 s q (qg r a),mm,mn];module
 simp_rw[f,smul_add,kE];rw[q0x i h,q1Z i l h,q1K];push_cast;module
def q4(G:Matrix (k3 n) (k3 n) k0)(k:ℕ)(a b:qi n k):k1:=(k.factorial:k1)⁻¹*∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1))*star (a (axis∘i))*b (axis∘j)
lemma qU{h:k2 n->k0}{x:k2 n}(f:(gram h x).PosDef)(a b:k5 n k):pairing h b a x =(sqrt (gram h x).det:k1)*(k.factorial:k1)*q4 (gram h x) k (a x) (b x):=by
 have d:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
 have hs (r s:k3 n):(gram h x)⁻¹ r s=(gram h x)⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) f.inv.isHermitian.eq
 unfold pairing q4;dsimp only
 rw[mZ,<- mZ (k.factorial:k1),mT d,w7];congr 1;rw[kH];refine kn rfl λ i _=>?_
 refine kn rfl λ j _=>?_
 have c:(∏ r:Fin k,((gram h x)⁻¹ (j r) (i r):k1)) =∏ r:Fin k,((gram h x)⁻¹ (i r) (j r):k1):=ws rfl λ r _=>by rw[hs]
 rw[c];ring
lemma q0W(G:Matrix (k3 n) (k3 n) k0)(a b c:qi n k):q4 G k (a+b) c=q4 G k a c+q4 G k b c:=by
 unfold q4;rw[<- wp];congr 1;rw[<- kE];refine kn rfl λ i _=>?_
 rw[<- kE];refine kn rfl λ j _=>?_
 simp only[ks,mi];ring
lemma zT(G:Matrix (k3 n) (k3 n) k0)(a b c:qi n k):q4 G k a (b+c)=q4 G k a b+q4 G k a c:=by
 unfold q4;rw[<- wp];congr 1;rw[<- kE];refine kn rfl λ i _=>?_
 rw[<- kE];refine kn rfl λ j _=>?_
 simp only[ks];ring
lemma vd(G:Matrix (k3 n) (k3 n) k0)(r:k1)(a b:qi n k):q4 G k (r•a) b=star r*q4 G k a b:=by
 unfold q4;rw[w0];congr 1;rw[kB];refine kn rfl λ i _=>?_
 rw[kB];refine kn rfl λ j _=>?_
 simp only[kq,jn,mg];ring
lemma z2(G:Matrix (k3 n) (k3 n) k0)(r:k1)(a b:qi n k):q4 G k a (r•b)=r*q4 G k a b:=by
 unfold q4;rw[w0];congr 1;rw[kB];refine kn rfl λ i _=>?_
 rw[kB];refine kn rfl λ j _=>?_
 simp only[kq,jn];ring
lemma q28(G:Matrix (k3 n) (k3 n) k0)(b:qi n k):q4 G k 0 b=0:=by simp [q4]
lemma q0v(G:Matrix (k3 n) (k3 n) k0)(a:qi n k):q4 G k a 0=0:=by simp [q4]
lemma vZ{ι:Type}(s:Finset ι)(G:Matrix (k3 n) (k3 n) k0)(f:ι->qi n k)(b:qi n k):q4 G k (∑ i∈s,f i) b=∑ i∈s,q4 G k (f i) b:=by
 classical
 induction s using pt with
 | empty=>rw[sum_empty,sum_empty,q28]
 | insert x t hx ih=>rw[pr hx,q0W,ih,pr hx]
lemma vc{ι:Type}(s:Finset ι)(G:Matrix (k3 n) (k3 n) k0)(a:qi n k)(f:ι->qi n k):q4 G k a (∑ i∈s,f i)=∑ i∈s,q4 G k a (f i):=by
 classical
 induction s using pt with
 | empty=>rw[sum_empty,sum_empty,q0v]
 | insert x t hx ih=>rw[pr hx,zT,ih,pr hx]
def q08(p:Fin (k+1)):(Fin (k+1)->k3 n) ≃ k3 n × (Fin k->k3 n) where
 toFun i:=(i p,p.removeNth i)
 invFun x:=p.insertNth x.1 x.2
 left_inv i:=Fin.insertNth_self_removeNth p i
 right_inv:=λ⟨a,b⟩=>Prod.ext (Fin.insertNth_apply_same (α:=λ _=>k3 n) p a b)
  (Fin.removeNth_insertNth (α:=λ _=>k3 n) p a b)
lemma q0D(G:Matrix (k3 n) (k3 n) k0)(r:k3 n)(a:qi n k)(b:qi n (k+1)):q4 G (k+1) (qh r a) b =q4 G k a (∑ s:k3 n,(G⁻¹ r s:k1)•qg s b):=by
 have hk:((k+1:ℕ):k1)*(((k+1).factorial:k1)⁻¹)=(k.factorial:k1)⁻¹:=by rw[Nat.factorial_succ,Nat.cast_mul,mul_inv,<- mZ,mT (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),w7]
 rw[vc];simp_rw[z2]
 have h1:∑ i:Fin (k+1)->k3 n,∑ j:Fin (k+1)->k3 n,(∏ m:Fin (k+1),(G⁻¹ (i m) (j m):k1))*star (qh r a (axis∘i))*b (axis∘j) =∑ p:Fin (k+1),∑ s:k3 n,(G⁻¹ r s:k1) *∑ c:Fin k->k3 n,∑ d:Fin k->k3 n,(∏ m:Fin k,(G⁻¹ (c m) (d m):k1))*star (a (axis∘c)) *
        qg s b (axis∘d):=by
  have he (i:Fin (k+1)->k3 n):star (qh r a (axis∘i)) =∑ p:Fin (k+1),(-1:ℤ)^p.1 •
       ((if i p=r then (1:k1) else 0)*star (a (axis∘p.removeNth i))):=by
    rw[zU,mh];refine kn rfl λ p _=>?_
    have hc:(qo ((axis∘i) p) r:k1)=if i p=r then 1 else 0:=by rw[wd,<- zm,zO]
    have y:p.removeNth (axis∘i)=axis∘p.removeNth i:=rfl;rw[hc,y,mQ,mQ,mg,mg]
    have o:star (((-1:ℤ)^p.1:ℤ):k1)=(((-1:ℤ)^p.1:ℤ):k1):=by simp
    rw[o];split_ifs <;> simp
  simp_rw[he,kB,kC];rw[kH];conv_lhs=>arg 2;ext j;rw[kH]
  rw[kH];refine kn rfl λ p _=>?_
  rw[<- pb (q08 p).symm _ _ (λ _=>rfl)];simp_rw[<- pb (q08 p).symm _ _ (λ _=>rfl)];rw[kS];refine (kn rfl λ u _=>kn rfl λ c _=> kS _).trans ?_
  have f:∀(u:k3 n) (c:Fin k->k3 n) (s:k3 n) (d:Fin k->k3 n),(∏ m:Fin (k+1),(G⁻¹ (p.insertNth (α:=λ _=>k3 n) u c m) (p.insertNth (α:=λ _=>k3 n) s d m):k1)) *((-1:ℤ)^p.1•((if (p.insertNth (α:=λ _=>k3 n) u c p)=r then (1:k1) else 0) *star (a (axis∘p.removeNth (p.insertNth (α:=λ _=>k3 n) u c))))) *b (axis∘p.insertNth (α:=λ _=>k3 n) s d) =(if u=r then (1:k1) else 0)*(G⁻¹ u s:k1) *(∏ m:Fin k,(G⁻¹ (c m) (d m):k1))*star (a (axis∘c)) *
        qg s b (axis∘d):=by
    intro u c s d
    have t:∏ m:Fin (k+1),(G⁻¹ (p.insertNth (α:=λ _=>k3 n) u c m) (p.insertNth (α:=λ _=>k3 n) s d m):k1) =
       (G⁻¹ u s:k1)*∏ m:Fin k,(G⁻¹ (c m) (d m):k1):=by
      rw[p.prod_univ_succAbove];simp [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    have hb:(-1:ℤ)^p.1•b (axis∘p.insertNth s d)=qg s b (axis∘d):=by
      have v:axis∘p.insertNth s d=p.insertNth (axis s) (axis∘d):=by funext m;cases m using p.succAboveCases <;> simp
      rw[v,k0a];rfl
    have x:p.removeNth (p.insertNth (α:=λ _=>k3 n) u c)=c:=Fin.removeNth_insertNth (α:=λ _=>k3 n) p u c;have q:p.insertNth (α:=λ _=>k3 n) u c p=u:=Fin.insertNth_apply_same (α:=λ _=>k3 n) p u c;rw[t,q,x,<- hb,mQ,mQ];ring
  simp only[q08,Equiv.coe_fn_symm_mk];have l:∑ s:k3 n,∑ d:Fin k->k3 n,∑ u:k3 n,∑ c:Fin k->k3 n,(∏ m:Fin (k+1),(G⁻¹ (p.insertNth (α:=λ _=>k3 n) u c m) (p.insertNth (α:=λ _=>k3 n) s d m):k1)) *((-1:ℤ)^p.1•((if p.insertNth (α:=λ _=>k3 n) u c p=r then (1:k1) else 0) *star (a (axis∘p.removeNth (p.insertNth (α:=λ _=>k3 n) u c))))) *b (axis∘p.insertNth (α:=λ _=>k3 n) s d) =∑ s:k3 n,∑ d:Fin k->k3 n,∑ u:k3 n,∑ c:Fin k->k3 n,(if u=r then (1:k1) else 0)*(G⁻¹ u s:k1) *(∏ m:Fin k,(G⁻¹ (c m) (d m):k1))*star (a (axis∘c)) *qg s b (axis∘d):=kn rfl λ s _=>kn rfl λ d _=> kn rfl λ u _=>kn rfl λ c _=>f u c s d;refine l.trans ?_
  refine kn rfl λ s _=>?_
  trans ∑ u:k3 n,(if u=r then (1:k1) else 0) *((G⁻¹ u s:k1)*∑ c:Fin k->k3 n,∑ d:Fin k->k3 n,(∏ m:Fin k,(G⁻¹ (c m) (d m):k1))*star (a (axis∘c)) *qg s b (axis∘d))
  . rw[kH];refine kn rfl λ u _=>?_
    rw[kH,kB,kB];refine kn rfl λ c _=>?_
    rw[kB,kB];refine kn rfl λ d _=>?_
    ring
  . rw[kJ r]
    . simp [Finset.mul_sum]
    . intro u _ hu;simp [hu]
    . intro h;exact (h (kM r)).elim
 unfold q4;rw[h1,kO,kN,k06,mR,<- mZ,mY (((k+1).factorial:k1)⁻¹),hk,kB];refine kn rfl λ s _=>?_
 ring
def qX(G:Matrix (k3 n) (k3 n) k0)(α:k2 n →L[k0] k1):qi n (k+1) →ₗ[k1] qi n k where
 toFun b:=∑ r:k3 n,∑ s:k3 n,(star (α (axis r))*(G⁻¹ r s:k1))•qg s b
 map_add' b c:=by simp only[ml,smul_add,kE]
 map_smul' c b:=by simp only[RingHom.id_apply,mn,py (_:k1) c,<- kD]
lemma zP(G:Matrix (k3 n) (k3 n) k0)(α:k2 n →L[k0] k1)(a:qi n k)(b:qi n (k+1)):q4 G (k+1) (z6 α a) b=q4 G k a (qX G α b):=by rw[zz,vZ];simp_rw[vd,q0D,vc,z2];unfold qX;simp only[mz,mB,vc,z2,kB,mZ]
lemma q1W{G:Matrix (k3 n) (k3 n) k0}(h:G.PosDef)(a:qi n k)(b:qi n (k+2)):q4 G (k+2) (zZ G k a) b=q4 G k a (q8 G k b):=by
 have hs (r s:k3 n):G⁻¹ r s=G⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) h.inv.isHermitian.eq
 have c (p q:k3 n):
     ∑ r:k3 n,∑ s:k3 n,qb G r s*G⁻¹ r p*G⁻¹ s q=qf G p q:=by
   calc
     ∑ r:k3 n,∑ s:k3 n,qb G r s*G⁻¹ r p*G⁻¹ s q
      = ∑ r:k3 n,qt r*G⁻¹ r p*(G*G⁻¹) (qm r) q:=by
        refine kn rfl λ r _=>?_
        rw[p8,kB];refine kn rfl λ s _=>?_
        unfold qb;ring
     _=∑ r:k3 n,qt r*G⁻¹ r p*(if qm r=q then 1 else 0):=by
        refine kn rfl λ r _=>?_
        rw[p9 _ (wi.mpr h.det_pos.ne')];simp [Matrix.one_apply]
     _=∑ t:k3 n,qt (qm t)*G⁻¹ (qm t) p*(if t=q then 1 else 0):=by
        refine pb (vm n) _ _ λ r=>?_
        have o:qm (qm r)=r:=by rcases r with ⟨i,b⟩;simp [qm]
        simp only[vm,Equiv.coe_fn_mk,o];rfl
     _=qt (qm q)*G⁻¹ (qm q) p:=by simp
     _=qf G p q:=by rw[q0w,hs (qm q) p];unfold qf;ring
 have f (x:k0):star (x:k1)=(x:k1):=j4 x
 have d:star (2⁻¹:k1)=2⁻¹:=by rw[j3,mu,map_ofNat]
 unfold zZ q8;simp only[mz,mB,vd,z2,vZ,vc,q0D,d,f];congr 1;simp only[kB];trans ∑ p:k3 n,∑ q:k3 n,(∑ r:k3 n,∑ s:k3 n,(qb G r s*G⁻¹ r p*G⁻¹ s q:k1)) *q4 G k a (qg q (qg p b))
 . simp_rw[kC];trans ∑ r:k3 n,∑ p:k3 n,∑ q:k3 n,∑ s:k3 n,(qb G r s:k1)*((G⁻¹ r p:k1)*((G⁻¹ s q:k1)*q4 G k a (qg q (qg p b))))
   . refine kn rfl λ r _=>?_
     rw[kH];refine kn rfl λ p _=>kH
   . rw[kH];refine kn rfl λ p _=>?_
     rw[kH];refine kn rfl λ q _=>kn rfl λ r _=> kn rfl λ s _=>?_
     ring
 . refine kn rfl λ p _=>kn rfl λ q _=>?_
   have l:=mw Complex.ofReal (c p q);push_cast at l;rw[l]
def vM(G:Matrix (k3 n) (k3 n) k0)(α:k2 n →L[k0] k1):k1:=∑ r:k3 n,∑ s:k3 n,(G⁻¹ r s:k1)*star (α (axis r))*α (axis s)
lemma q2l(G:Matrix (k3 n) (k3 n) k0)(α:k2 n →L[k0] k1)(a:qi n 0):qX G α (z6 α a)=vM G α•a:=by
 rw[zz];unfold qX vM;simp only[mz,mB,mq,mn,v2,jo,kD];rw[zS];trans ∑ r:k3 n,∑ s:k3 n,∑ p:k3 n,(star (α (axis r))*(G⁻¹ r s:k1)*α (axis p)*(if s=p then (1:k1) else 0))•a
 . rw[kH];refine kn rfl λ r _=>?_
   rw[kH];refine kn rfl λ s _=>kn rfl λ p _=>?_
   congr 1;ring
 . refine kn rfl λ r _=>?_
   rw[zS];refine kn rfl λ s _=>?_
   have c (p:k3 n):(star (α (axis r))*(G⁻¹ r s:k1)*α (axis p)*(if s=p then (1:k1) else 0))•a =
      if s=p then ((G⁻¹ r s:k1)*star (α (axis r))*α (axis p))•a else 0:=by
    split_ifs
    . congr 1;ring
    . simp only[wa];module
   simp_rw[c];simp only[wv,kM,↓reduceIte]
lemma q2y(G:Matrix (k3 n) (k3 n) k0)(α:k2 n →L[k0] k1)(a:qi n (k+1)):qX G α (z6 α a)+z6 α (qX G α a)=vM G α•a:=by
 rw[zz α a,zz α (qX G α a)];unfold qX vM;simp only[mz,mB,mq,mn,kD,jo]
 have f:∑ p:k3 n,∑ r:k3 n,∑ s:k3 n,(α (axis p)*(star (α (axis r))*(G⁻¹ r s:k1)))•qg s (qh p a) =∑ r:k3 n,∑ s:k3 n,∑ p:k3 n,
   (star (α (axis r))*(G⁻¹ r s:k1)*α (axis p))•qg s (qh p a):=by
  rw[kH];refine kn rfl λ r _=>?_
  rw[kH];refine kn rfl λ s _=>kn rfl λ p _=>?_
  congr 1;ring
 have h2:∑ p:k3 n,∑ r:k3 n,∑ s:k3 n,(α (axis p)*(star (α (axis r))*(G⁻¹ r s:k1)))•qh p (qg s a) =∑ r:k3 n,∑ s:k3 n,∑ p:k3 n,
   (star (α (axis r))*(G⁻¹ r s:k1)*α (axis p))•qh p (qg s a):=by
  rw[kH];refine kn rfl λ r _=>?_
  rw[kH];refine kn rfl λ s _=>kn rfl λ p _=>?_
  congr 1;ring
 rw[f,h2,<- kE,zS];refine kn rfl λ r _=>?_
 rw[<- kE,zS];refine kn rfl λ s _=>?_
 rw[<- kE]
 have h (p:k3 n):(star (α (axis r))*(G⁻¹ r s:k1)*α (axis p))•qg s (qh p a) +(star (α (axis r))*(G⁻¹ r s:k1)*α (axis p))•qh p (qg s a) =
   if s=p then ((G⁻¹ r s:k1)*star (α (axis r))*α (axis p))•a else 0:=by
  have d (c:k1)(x y:qi n (k+1)):c•x+c•y=c•(x+y):=by module
  rw[d,q1N];split_ifs <;> module
 simp_rw[h];simp only[wv,kM,↓reduceIte]
def zV(α:k2 n →L[k0] k0):k2 n →L[k0] k1:=(2⁻¹:k1)•(k6.comp α+I•k6.comp (α.comp (J n)))
lemma q0C(α:k2 n →L[k0] k0)(v:k2 n):zV α v=(2⁻¹:k1)*((α v:k1)+I*(α (I•v):k1)):=rfl
lemma vt(h:k2 n->k0)(x:k2 n)(u w:k3 n->k0):metric h x (zM u) (zM w)=∑ p:k3 n,∑ q:k3 n,u p*w q*gram h x p q:=by
 simp only[zM,metric,kD,py I (_:k0),mq,mn,pO,pN,jn,kB,<- kE,pD];rw[kH];refine kn rfl λ p _=>kn rfl λ q _=>?_
 unfold gram metric;ring
lemma q1u{h:k2 n->k0}{x:k2 n}(y:(gram h x).PosDef)(α:k2 n →L[k0] k0){t:k0}(_hε:0<=t)(hb:∀ v:k2 n,|α v|<=t*sqrt (metric h x v v)):(vM (gram h x) (zV α)).re<=t^2:=by
 let G:=gram h x;let R:=∑ r:k3 n,∑ s:k3 n,G⁻¹ r s*α (axis r)*α (axis s)
 have a:0<=R:=by
  have hq:=y.inv.posSemidef.dotProduct_mulVec_nonneg (λ r=>α (axis r));refine hq.trans_eq ?_
  simp only[dotProduct,mulVec,mF,mG,kB,R];refine kn rfl λ r _=>kn rfl λ s _=>?_
  ring
 have h5:R<=t^2:=by
  let v:k2 n:=zM (λ s=>∑ r:k3 n,G⁻¹ r s*α (axis r))
  have h4:α v=R:=by simp only[v,zM,mq,mn,jn,kC,R];rw[kH]
  have h3:metric h x v v=R:=by
    have hs (r s:k3 n):G⁻¹ r s=G⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) y.inv.isHermitian.eq
    rw[vt]
    have i (p:k3 n):∑ q:k3 n,(∑ r:k3 n,G⁻¹ r p*α (axis r)) *(∑ s:k3 n,G⁻¹ s q*α (axis s))*G p q =
       ∑ r:k3 n,∑ s:k3 n,α (axis r)*α (axis s)*G⁻¹ r p*(G*G⁻¹) p s:=by
      calc
       _=∑ q:k3 n,∑ r:k3 n,∑ s:k3 n,α (axis r)*α (axis s)*G⁻¹ r p*(G p q*G⁻¹ q s):=by
         refine kn rfl λ q _=>?_
         rw[kC,kC];refine kn rfl λ r _=>?_
         rw[kB,kC];refine kn rfl λ s _=>?_
         rw[hs s q];ring
       _=∑ r:k3 n,∑ s:k3 n,∑ q:k3 n,α (axis r)*α (axis s)*G⁻¹ r p*(G p q*G⁻¹ q s):=by rw[kH];refine kn rfl λ r _=>kH
       _=_:=by
         refine kn rfl λ r _=>kn rfl λ s _=>?_
         rw[<- kB,<- p8]
    rw[kn rfl λ p _=>i p];rw[kH];trans ∑ r:k3 n,∑ s:k3 n,∑ p:k3 n,α (axis r)*α (axis s)*G⁻¹ r p*(G*G⁻¹) p s
    . refine kn rfl λ r _=>kH
    . have hI:G*G⁻¹=1:=p9 _ (wi.mpr y.det_pos.ne')
      have l (r s:k3 n):∑ p:k3 n,α (axis r)*α (axis s)*G⁻¹ r p*(G*G⁻¹) p s =
         G⁻¹ r s*α (axis r)*α (axis s):=by
       rw[hI,kJ s]
       . rw[Matrix.one_apply_eq];ring
       . intro p _ hp;rw[Matrix.one_apply_ne hp,wa]
       . intro h;exact (h (kM s)).elim
      refine kn rfl λ r _=>kn rfl λ s _=>l r s
  have o:=hb v;rw[h4,h3,jR a] at o;have d:=mul_self_le_mul_self a o;rw[mul_mul_mul_comm,Real.mul_self_sqrt a] at d;by_cases h0:R=0
  . rw[h0];positivity
  . exact le_of_mul_le_mul_right (by rw[sq];exact d) (lt_of_le_of_ne a (Ne.symm h0))
 have h1:(vM G (zV α)).re=R/2:=by
  have ha (r:k3 n):zV α (axis r) =
      (2⁻¹:k1)*((α (axis r):k1)+I*(qt r*α (axis (qm r)):k0)):=by
    rw[q0C,q0R,mn,jn]
  have f (r s:k3 n):((G⁻¹ r s:k1)*star (zV α (axis r))*zV α (axis s)).re =4⁻¹*(G⁻¹ r s*α (axis r)*α (axis s) +
       G⁻¹ r s*qt r*qt s*α (axis (qm r))*α (axis (qm s))):=by
    rw[ha r,ha s];simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im];ring
  have c:∑ r:k3 n,∑ s:k3 n,
      G⁻¹ r s*qt r*qt s*α (axis (qm r))*α (axis (qm s))=R:=by
    refine pb (vm n) _ _ λ r=>?_
    refine pb (vm n) _ _ λ s=>?_
    change G⁻¹ r s*qt r*qt s*α (axis (qm r))*α (axis (qm s)) =G⁻¹ (qm r) (qm s)*α (axis (qm r))*α (axis (qm s));rw[q25 y r s];have sr:=q03 r;have ss:=q03 s;linear_combination G⁻¹ (qm r) (qm s)*α (axis (qm r))*α (axis (qm s)) *(qt s ^ 2*sr+ss)
  unfold vM;simp only[Complex.re_sum,f,<- kB,kE,c];change 4⁻¹*(R+R)=R/2;ring
 rw[h1];linarith [a]
lemma q3u(h:k2 n->k0)(x u v:k2 n):∑ r:k3 n,∑ s:k3 n,qb (gram h x) r s*qo u r*qo v s =metric h x (I•u) v:=by
 have c:I•u=zM (λ p=>qt (qm p)*qo u (qm p)):=by
  conv_lhs=>rw[<- qD u]
  simp only[zM,kD,py I (_:k0),q0R,jo];refine pb (vm n) _ _ λ r=>?_
  have a:qm (qm r)=r:=by rcases r with ⟨i,b⟩;simp [qm]
  simp only[vm,Equiv.coe_fn_mk,a,mY]
 rw[c];conv_rhs=>rw[<- qD v]
 rw[vt];refine pb (vm n) _ _ λ r=>?_
 refine kn rfl λ s _=>?_
 have a:qm (qm r)=r:=by rcases r with ⟨i,b⟩;simp [qm]
 simp only[vm,Equiv.coe_fn_mk,a];unfold qb;ring
lemma q3a{h g:k2 n->k0}{x y:k2 n}{A:k2 n →L[k0] k2 n}(o:∀ v,A (I•v)=I•A v)(l:∀ u v,metric h x u v=metric g y (A u) (A v))(a:qi n k):(zZ (gram g y) k a).compContinuousLinearMap A =zZ (gram h x) k (a.compContinuousLinearMap A):=by
 have t (u v:k2 n):∑ r:k3 n,∑ s:k3 n,(qb (gram h x) r s:k1)*(qo u r:k1)*(qo v s:k1) =
    (metric h x (I•u) v:k1):=by
  have d:=mw Complex.ofReal (q3u h x u v);push_cast at d;exact d
 have h2 (u v:k2 n):∑ r:k3 n,∑ s:k3 n,(qb (gram g y) r s:k1)*(qo (A u) r:k1)*(qo (A v) s:k1) =
    (metric h x (I•u) v:k1):=by
  have d:=mw Complex.ofReal (q3u g y (A u) (A v));push_cast at d;rw[l (I•u) v,o u];exact d
 ext v;simp only[pp,pP,zZ,mz,mB,kq,jn];rw[qq,qq];simp only[qq,kq,jn,zU];congr 1
 have c (G:Matrix (k3 n) (k3 n) k0)(b:qi n k)(w:Fin (k+2)->k2 n):∑ r:k3 n,∑ s:k3 n,(qb G r s:k1) *∑ p:Fin (k+2),(-1:ℤ)^p.1•((qo (w p) r:k1) *∑ q:Fin (k+1),(-1:ℤ)^q.1•((qo (p.removeNth w q) s:k1)*b (q.removeNth (p.removeNth w)))) =∑ p:Fin (k+2),∑ q:Fin (k+1),(-1:ℤ)^p.1•(-1:ℤ)^q.1•((∑ r:k3 n,∑ s:k3 n,(qb G r s:k1)*(qo (w p) r:k1)*(qo (p.removeNth w q) s:k1)) *
      b (q.removeNth (p.removeNth w))):=by
  simp_rw[mQ,kB,kC];trans ∑ r:k3 n,∑ p:Fin (k+2),∑ q:Fin (k+1),∑ s:k3 n,(qb G r s:k1)*(↑((-1:ℤ)^p.1)*((qo (w p) r:k1) *(↑((-1:ℤ)^q.1)*((qo (p.removeNth w q) s:k1)*b (q.removeNth (p.removeNth w))))))
  . refine kn rfl λ r _=>?_
    rw[kH];refine kn rfl λ p _=>kH
  . rw[kH];refine kn rfl λ p _=>?_
    rw[kH];refine kn rfl λ q _=>?_
    rw[kB,kB];refine kn rfl λ r _=>?_
    rw[kB,kB];refine kn rfl λ s _=>?_
    ring
 rw[c,c];refine kn rfl λ p _=>kn rfl λ q _=>?_
 have d:p.removeNth (λ i=>A (v i))=λ i=>A (p.removeNth v i):=rfl;have f:q.removeNth (λ i=>A (p.removeNth v i)) =λ i=>A (q.removeNth (p.removeNth v) i):=rfl;rw[d,f,h2 (v p) (p.removeNth v q),t (v p) (p.removeNth v q)];rfl
lemma vv{G:Matrix (k3 n) (k3 n) k0}(q:G.PosDef)(a:qi n k):(∀ b:qi n k,q4 G k b a=0)<->a=0:=by
 constructor
 . intro h;by_contra hn;have x:=h a
   have c:0 < (q4 G k a a).re:=by
    have d:=q2V q.inv k;let u:=λ i:Fin k->k3 n=>(a (axis∘i)).re;let v:=λ i:Fin k->k3 n=>(a (axis∘i)).im
    have f:(q4 G k a a).re =(k.factorial:k0)⁻¹*(star u ⬝ᵥ (q02 G⁻¹ k).mulVec u +
        star v ⬝ᵥ (q02 G⁻¹ k).mulVec v):=by
      unfold q4;rw[<- jd,<- jc,jf];congr 1;simp only[Complex.re_sum,dotProduct,mulVec,mF,mG,kB,<- kE,q02,u,v];refine kn rfl λ i _=>kn rfl λ j _=>?_
      have p:(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) =((∏ r:Fin k,G⁻¹ (i r) (j r):k0):k1):=(ja _ _).symm
      rw[show (∏ r:Fin k,(G⁻¹ (i r) (j r):k1))*star (a (axis∘i))*a (axis∘j) =
        ((∏ r:Fin k,G⁻¹ (i r) (j r):k0):k1)*(star (a (axis∘i))*a (axis∘j)) by
       rw[p,mZ]]
      rw[jf];simp [Complex.mul_re];ring
    rw[f]
    apply jC (wz.mpr (by exact_mod_cast k.factorial_pos))
    by_cases hu:u=0
    . have l:v≠0:=by
       obtain ⟨r,o⟩:=q4a _ hn;intro t;exact o (Complex.ext (congrFun hu r) (congrFun t r))
      exact add_pos_of_nonneg_of_pos (d.posSemidef.dotProduct_mulVec_nonneg u) (d.dotProduct_mulVec_pos l)
    . exact add_pos_of_pos_of_nonneg (d.dotProduct_mulVec_pos hu)
       (d.posSemidef.dotProduct_mulVec_nonneg v)
   rw[x,Complex.zero_re] at c;exact lt_irrefl _ c
 . rintro rfl b;exact q0v G b
lemma q06{h g:k2 n->k0}{x y:k2 n}{A:k2 n →L[k0] k2 n}(o:(gram h x).PosDef)(f:(gram g y).PosDef)(r:∀ u v,metric h x u v=metric g y (A u) (A v))(a b:qi n k):q4 (gram h x) k (a.compContinuousLinearMap A) (b.compContinuousLinearMap A) =q4 (gram g y) k a b:=by
 have q:=q15 r
 have i:A.det≠0:=by have p:=o.det_pos.ne';rw[q,pm,pm,pv,q0X] at p;exact right_ne_zero_of_mul p
 have l:=q1B (h:=h) (g:=g) (x:=x) (y:=y) (A:=A) o r (a:=λ _=>b.compContinuousLinearMap A) (b:=λ _=>a.compContinuousLinearMap A) (c:=λ _=>b) (d:=λ _=>a) (λ _=>rfl) (λ _=>rfl);rw[qU o,qU f] at l
 have t:sqrt (gram h x).det=|A.det| * sqrt (gram g y).det:=by
  rw[q,pm,pm,pv,q0X,
    show A.det*(gram g y).det*A.det=A.det ^ 2*(gram g y).det by ring,
    wZ (jz _),k08]
 rw[t,jg,j5] at l
 have hc:(((|A.det|:k0):k1)*(sqrt (gram g y).det:k1)*(k.factorial:k1))≠0:=by
  refine wC (wC ?_ ?_) ?_
  . exact je.mpr (abs_ne_zero.mpr i)
  . exact je.mpr (jT.mpr f.det_pos).ne'
  . exact_mod_cast k.factorial_ne_zero
 apply wD hc
 linear_combination l
lemma q1p{h g:k2 n->k0}{x y:k2 n}{A:k2 n →L[k0] k2 n}(l:(gram h x).PosDef)(d:(gram g y).PosDef)(hJ:∀ v,A (I•v)=I•A v)(p:∀ u v,metric h x u v=metric g y (A u) (A v))(a:qi n (k+2)):(q8 (gram g y) k a).compContinuousLinearMap A =q8 (gram h x) k (a.compContinuousLinearMap A):=by
 apply sub_eq_zero.mp
 apply (vv l _).mp
 intro b
 have o:A.det≠0:=by have hn:=l.det_pos.ne';rw[q15 p,pm,pm,pv,q0X] at hn;exact right_ne_zero_of_mul hn
 have c:IsUnit (q3h A).det:=by rw[q0X];exact wi.mpr o
 let B:k2 n →L[k0] k2 n:=((zw n).symm.toLinearMap.comp
   ((toLin' (q3h A)⁻¹).comp (zw n).toLinearMap)).toContinuousLinearMap
 have t (v:k2 n):B (A v)=v:=by
  have h0:qo (A v)=(q3h A) *ᵥ qo v:=by
   funext r;conv_lhs=>rw[<- qD v]
   simp only[zM,mq,mn,q3h,mulVec,dotProduct];change (zw n) (∑ i,qo v i•A (axis i)) r=_;rw[mq];simp only[kR,mn,mE,jn];refine kn rfl λ i _=>?_
   change qo v i*qo (A (axis i)) r=qo (A (axis i)) r*qo v i;ring
  change zM ((q3h A)⁻¹ *ᵥ qo (A v))=v;rw[h0,pu,pB _ c,one_mulVec,qD]
 let q:qi n k:=b.compContinuousLinearMap B
 have hb:b=q.compContinuousLinearMap A:=by ext v;simp only[q,pp,pP];congr 1;funext i;exact (t (v i)).symm
 rw[hb]
 have f (z:qi n k):q4 (gram h x) k (q.compContinuousLinearMap A) (-z) =
    - q4 (gram h x) k (q.compContinuousLinearMap A) z:=by
  rw[show -z=(-1:k1)•z from (neg_one_smul k1 z).symm,z2];ring
 rw[wm,zT,f,q06 l d p,<- q1W d,<- q06 l d p,q3a hJ p,q1W l];ring
end KahlerAlgebra
section GlobalKahlerOps
open scoped Matrix
lemma qu{U:Set (k2 n)}(f:kl U){h:k2 n->k0}(hs:k9 h U)(r s:k3 n):k9 (λ x=>gram h x r s) U:=by have c:=((jX f).mp hs).2;have a:=((jX f).mp c).2;have d (u v:k2 n):k9 (λ x=>fderiv k0 (fderiv k0 h) x u v) U:=(a.clm_apply m7).clm_apply m7;unfold gram metric;exact ((d (axis r) (axis s)).add (d (I•axis r) (I•axis s))).div_const 2
lemma ze{ι:Type}{U:Set (k2 n)}{R:Type}[NormedCommRing R][NormedAlgebra k0 R](s:Finset ι){f:ι->k2 n->R}(d:∀ i∈s,k9 (f i) U):k9 (λ x=>∏ i∈s,f i x) U:=by
 classical
 induction s using pt with
 | empty=>simpa using (m7 (c:=(1:R)))
 | insert a t ha ih=>
   have h:(λ x=>∏ i∈insert a t,f i x)=λ x=>f a x*∏ i∈t,f i x:=by funext x;exact Finset.prod_insert ha
   rw[h];exact (d a (mem_insert_self a t)).mul (ih λ i hi=>d i (pq hi))
lemma qI{U:Set (k2 n)}{M:k2 n->Matrix (k3 n) (k3 n) k0}(d:∀ r s,k9 (λ x=>M x r s) U):k9 (λ x=>(M x).det) U:=by
 have c:(λ x=>(M x).det) =
   λ x=>∑ a:Equiv.Perm (k3 n),((Equiv.Perm.sign a:ℤ):k0)*∏ i:k3 n,M x (a i) i:=by
  funext x;rw[Matrix.det_apply];refine kn rfl λ a _=>?_
  simp [Units.smul_def]
 rw[c];exact ContDiffOn.sum λ a _=> m7.mul (ze Finset.univ λ i _=>d (a i) i)
lemma z8{U:Set (k2 n)}(p:kl U){h:k2 n->k0}(hs:k9 h U)(l:∀ x∈U,(gram h x).PosDef)(r s:k3 n):k9 (λ x=>(gram h x)⁻¹ r s) U:=by
 have f:=qu p hs;have a:k9 (λ x=>(gram h x).det) U:=qI f
 have d:k9 (λ x=>(gram h x).adjugate r s) U:=by
  have o:(λ x=>(gram h x).adjugate r s) =
     λ x=>((gram h x).updateRow s (Pi.single (M:=λ _=>k0) r (1:k0))).det:=by
    funext x;exact Matrix.adjugate_apply _ r s
  rw[o];refine qI λ i j=>?_
  by_cases hi:i=s
  . subst hi;simpa[Matrix.updateRow_self] using (m7 (c:=(Pi.single (M:=λ _=>k0) r (1:k0) j)))
  . simpa[Matrix.updateRow_ne hi] using f i j
 have heq:(λ x=>(gram h x)⁻¹ r s) =
    λ x=>((gram h x).det)⁻¹*(gram h x).adjugate r s:=by
  funext x;rw[Matrix.inv_def,Matrix.smul_apply,jn,Ring.inverse_eq_inv']
 rw[heq];exact (a.inv λ x hx=>(l x hx).det_pos.ne').mul d
def zB(r:k3 n)(k:ℕ):qi n (k+1) →L[k0] qi n k:=(ContinuousLinearMap.apply k0 (qi n k) (axis r)).comp (ContinuousAlternatingMap.curryLeftLI (𝕜:=k0) (E:=k2 n) (F:=k1) (n:=k)).toContinuousLinearMap
def zk(r:k3 n)(k:ℕ):qi n k →L[k0] qi n (k+1):=
 ((qh r).restrictScalars k0).mkContinuous ((k+1:k0)*‖qy r‖) λ a=>by
  change ‖alternatizeUncurryFin ((qy r).smulRight a)‖<=_;refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
  rw[mZ]
  refine kA ?_ (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ v=>?_
  rw[ContinuousLinearMap.smulRight_apply,jv]
  calc
   ‖qy r v‖*‖a‖<=(‖qy r‖*‖v‖)*‖a‖:=kz ((qy r).le_opNorm v) (js a)
   _=‖qy r‖*‖a‖*‖v‖:=by ring
lemma q09{U:Set (k2 n)}(l:kl U){h:k2 n->k0}(hs:k9 h U)(c:∀ x∈U,(gram h x).PosDef){a:k5 n (k+2)}(i:k9 a U):k9 (λ x=>q8 (gram h x) k (a x)) U:=by
 have d:(λ x=>q8 (gram h x) k (a x)) =λ x=>(2⁻¹:k1)•∑ r:k3 n,∑ s:k3 n,(qf (gram h x) r s:k1)•zB s k (zB r (k+1) (a x)):=rfl;rw[d];refine ContDiffOn.const_smul (2⁻¹:k1) (ContDiffOn.sum λ r _=>ContDiffOn.sum λ s _=>?_)
 have f:k9 (λ x=>(qf (gram h x) r s:k1)) U:=kb (m7.mul (z8 l hs c r (qm s)));exact f.smul ((zB s k).contDiff.comp_contDiffOn ((zB r (k+1)).contDiff.comp_contDiffOn i))
lemma q3P{U:Set (k2 n)}(i:kl U){h:k2 n->k0}(hs:k9 h U){a:k5 n k}(f:k9 a U):k9 (λ x=>zZ (gram h x) k (a x)) U:=by
 have c:(λ x=>zZ (gram h x) k (a x)) =λ x=>(2⁻¹:k1)•∑ r:k3 n,∑ s:k3 n,(qb (gram h x) r s:k1)•zk r (k+1) (zk s k (a x)):=rfl;rw[c];refine ContDiffOn.const_smul (2⁻¹:k1) (ContDiffOn.sum λ r _=>ContDiffOn.sum λ s _=>?_)
 have d:k9 (λ x=>(qb (gram h x) r s:k1)) U:=kb (m7.mul (qu i hs (qm r) s));exact d.smul ((zk r (k+1)).contDiff.comp_contDiffOn ((zk s k).contDiff.comp_contDiffOn f))
lemma q1h(r:k3 n)(f:k2 n →L[k0] qi n k):alternatizeUncurryFin ((zk r k).comp f)=- qh r (alternatizeUncurryFin f):=by
 let H:k2 n →L[k0] k2 n →L[k0] qi n k:=LinearMap.mkContinuous
   {
     toFun:=λ u=>(qy r).smulRight (f u)+(qy r u)•f
     map_add':=λ u v=>by
      apply my;intro w
      change (qy r w)•f (u+v)+(qy r (u+v))•f w =((qy r w)•f u+(qy r u)•f w) +((qy r w)•f v+(qy r v)•f w);rw[ml,ml];module
     map_smul':=λ c u=>by
      apply my;intro w
      change (qy r w)•f (c•u)+(qy r (c•u))•f w =c•((qy r w)•f u+(qy r u)•f w);rw[mn,mn,smul_add,py (qy r w) c (f u)];congr 1;exact smul_assoc c (qy r u) (f w) }
   (2*‖qy r‖*‖f‖) λ u=>by
     refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) λ w=>?_
     change ‖(qy r w)•f u+(qy r u)•f w‖<=_;refine (jw _ _).trans ?_
     rw[jv,jv]
     have i:‖qy r w‖*‖f u‖<=‖qy r‖*‖f‖*‖u‖*‖w‖:=by
      calc ‖qy r w‖*‖f u‖<=(‖qy r‖*‖w‖)*(‖f‖*‖u‖):=jH ((qy r).le_opNorm w) (f.le_opNorm u) (js _) (by positivity)
       _=_:=by ring
     have h2:‖qy r u‖*‖f w‖<=‖qy r‖*‖f‖*‖u‖*‖w‖:=by
      calc ‖qy r u‖*‖f w‖<=(‖qy r‖*‖u‖)*(‖f‖*‖w‖):=jH ((qy r).le_opNorm u) (f.le_opNorm w) (js _) (by positivity)
       _=_:=by ring
     linarith
 have a:∀ u w,H u w=H w u:=λ u w=>by change (qy r w)•f u+(qy r u)•f w =(qy r u)•f w+(qy r w)•f u;exact w1 _ _
 have h:=ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric a
 have d:(alternatizeUncurryFinCLM k0 (k2 n) k1).comp H =
   (zk r k).comp f+(qy r).smulRight (alternatizeUncurryFin f):=by
  apply my
  intro u;change alternatizeUncurryFin ((qy r).smulRight (f u)+(qy r u)•f)=_;rw[ku,pC];rfl
 rw[d,ku] at h;exact pj h
lemma q3D(r s:k3 n)(a:qi n k):qh r (qh s a)=- qh s (qh r a):=by
 have h:=q1h s ((qy r).smulRight a)
 have c:(zk s k).comp ((qy r).smulRight a) =
   (qy r).smulRight (qh s a):=by
  apply my;intro u
  change qh s (qy r u•a)=qy r u•qh s a;exact mn (qh s) _ _
 rw[c] at h;exact h
def q4M(α:k2 n →L[k0] k1):k2 n →L[k0] k1:=(2⁻¹:k1)•(α+I•α.comp (J n))
def q4L(α:k2 n →L[k0] k1):k2 n →L[k0] k1:=(2⁻¹:k1)•(α-I•α.comp (J n))
def q00(α:k2 n →L[k0] k0):k2 n →L[k0] k1:=q4L (k6.comp α)
def W'(n k:ℕ):(k2 n →L[k0] qi n k) →L[k0] (k2 n →L[k0] qi n k):=(2⁻¹:k1)•(ContinuousLinearMap.id k0 _-I•(ContinuousLinearMap.compL k0 (k2 n) (k2 n) (qi n k)).flip (J n))
lemma q4p(f:k2 n →L[k0] qi n k)(v:k2 n):W' n k f v=(2⁻¹:k1)•(f v-I•f (J n v)):=rfl
lemma W_add_W'(f:k2 n →L[k0] qi n k):W n k f+W' n k f=f:=by
 apply my
 intro v;change (2⁻¹:k1)•(f v+I•f (J n v)) +(2⁻¹:k1)•(f v-I•f (J n v))=f v;module
def zg(a:k5 n k):k5 n (k+1):=extDeriv a-qJ a
lemma q4c{a:k5 n k}{x:k2 n}(d:ka a x):zg a x=alternatizeUncurryFin (W' n k (fderiv k0 a x)):=by
 have c:qJ a x+alternatizeUncurryFin (W' n k (fderiv k0 a x)) =
   extDeriv a x:=by
  rw[q0o d,<- ku,W_add_W'];rfl
 exact (eq_sub_of_add_eq' c).symm
def va:qi n k->qi n k:=λ a=>k7.toContinuousLinearMap.compContinuousAlternatingMap a
lemma zn(a:qi n k)(v:Fin k->k2 n):va a v=star (a v):=rfl
lemma q0P(a:qi n k):va (va a)=a:=by ext v;simp [zn]
def q12(k:ℕ):qi n k →L[k0] qi n k:=LinearMap.mkContinuous {
    toFun:=va
    map_add':=λ a b=>by ext v;simp [zn]
    map_smul':=λ r a=>by ext v;simp [zn,Complex.real_smul] }
  1 λ a=>by
    rw[w7];refine ContinuousAlternatingMap.opNorm_le_bound _ (js a) λ v=>?_
    change ‖star (a v)‖<=‖a‖*∏ i,‖v i‖;rw[norm_star];exact a.le_opNorm v
def vB(a:k5 n k):k5 n k:=λ x=>va (a x)
lemma q0O{U:Set (k2 n)}{a:k5 n k}(c:k9 a U):k9 (vB a) U:=(q12 k).contDiff.comp_contDiffOn c
lemma q0m{a:k5 n k}{x:k2 n}(c:ka a x):zg a x=va (qJ (vB a) x):=by
 have f:ka (vB a) x:=(q12 k).differentiableAt.comp x c;have d:fderiv k0 (vB a) x=(q12 k).comp (fderiv k0 a x):=((q12 k).hasFDerivAt.comp x c.hasFDerivAt).fderiv;rw[q4c c,q0o f,d];ext v;simp only[zn,kt,mh,q4p,q4e,mx,kq,ks,kr,jn];refine kn rfl λ i _=>?_
 change (-1:ℤ)^i.1•((2⁻¹:k1)*(fderiv k0 a x (v i) (i.removeNth v)-I*fderiv k0 a x (J n (v i)) (i.removeNth v))) =star ((-1:ℤ)^i.1•((2⁻¹:k1)*(star (fderiv k0 a x (v i) (i.removeNth v)) +I*star (fderiv k0 a x (J n (v i)) (i.removeNth v)))));rw[mQ,mQ,mg,mg,mi,mg,mj,mj]
 have h:star (((-1:ℤ)^i.1:ℤ):k1)=(((-1:ℤ)^i.1:ℤ):k1):=by simp
 have h2:star (2⁻¹:k1)=2⁻¹:=by rw[j3,mu,map_ofNat]
 rw[h,h2,j3,jj];ring
lemma q4b{U:Set (k2 n)}(d:kl U){a:k5 n k}(c:k9 a U):k9 (zg a) U:=(q4N d c).sub (q2P d c)
lemma q1E{a b:k5 n k}{x:k2 n}(h:a =ᶠ[nhds x] b):zg a x=zg b x:=by simp only[zg,mD,h.extDeriv_eq,zv h]
lemma q3j{U:Set (k2 n)}(c:kl U){a:k5 n k}(f:k9 a U){x:k2 n}(d:x∈U):zg (zg a) x=0:=by
 have i:k9 (zg a) U:=q4b c f
 rw[q0m ((i.contDiffAt (c.mem_nhds d)).differentiableAt (by decide))]
 have h:vB (zg a) =ᶠ[nhds x] qJ (vB a):=by
  filter_upwards [c.mem_nhds d] with y hy
  change va (zg a y)=qJ (vB a) y
  rw[q0m ((f.contDiffAt (c.mem_nhds hy)).differentiableAt (by decide)),
   q0P]
 rw[zv h,q0N c (q0O f) d];ext v;simp [zn]
lemma q2m{U:Set (k2 n)}(i:kl U){a:k5 n k}(h:k9 a U){x:k2 n}(c:x∈U):extDeriv (extDeriv a) x=0:=by
 have d:extDeriv a =ᶠ[nhds x] (alternatizeUncurryFinCLM k0 (k2 n) k1)∘fderiv k0 a:=kp λ _=>rfl;have hs:=h.contDiffAt (i.mem_nhds c)
 have f:=(hs.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
 rw[extDeriv,d.fderiv_eq,((alternatizeUncurryFinCLM k0 (k2 n) k1).hasFDerivAt.comp x f.hasFDerivAt).fderiv]
 exact ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric (hs.isSymmSndFDerivAt (by simp;decide))
lemma q2D{U:Set (k2 n)}(c:kl U){a:k5 n k}(h:k9 a U){x:k2 n}(d:x∈U):zg (qJ a) x+qJ (zg a) x=0:=by
 have o:extDeriv (extDeriv a) x=0:=q2m c h d;have h2:qJ (qJ a) x=0:=q0N c h d;have r:zg (zg a) x=0:=q3j c h d
 have l:ka (qJ a) x:=((q2P c h).contDiffAt (c.mem_nhds d)).differentiableAt (by decide)
 have i:ka (zg a) x:=((q4b c h).contDiffAt (c.mem_nhds d)).differentiableAt (by decide)
 have f:extDeriv a=zg a+qJ a:=by funext y;simp [zg]
 rw[f,extDeriv_add i l] at o
 have q:extDeriv (zg a) x=zg (zg a) x+qJ (zg a) x:=by change _=(extDeriv (zg a) x-qJ (zg a) x)+qJ (zg a) x;abel
 have p:extDeriv (qJ a) x=zg (qJ a) x+qJ (qJ a) x:=by change _=(extDeriv (qJ a) x-qJ (qJ a) x)+qJ (qJ a) x;abel
 rw[q,p,h2,r,w6,w5] at o;exact (w1 _ _).trans o
lemma q1f{g:k2 n->k1}{a:k5 n k}{x:k2 n}(d:ka g x)(c:ka a x):qJ (λ y=>g y•a y) x=z6 (q4M (fderiv k0 g x)) (a x)+g x•qJ a x:=by
 rw[q0o (d.fun_smul c),q0o c,fderiv_fun_smul d c]
 have f:W n k (g x•fderiv k0 a x+(fderiv k0 g x).smulRight (a x)) =
   (q4M (fderiv k0 g x)).smulRight (a x)+g x•W n k (fderiv k0 a x):=by
  apply my;intro v
  change (2⁻¹:k1)•((g x•fderiv k0 a x v+(fderiv k0 g x v)•a x) +I•(g x•fderiv k0 a x (J n v)+(fderiv k0 g x (J n v))•a x)) =((2⁻¹:k1)*(fderiv k0 g x v+I*fderiv k0 g x (J n v)))•a x +g x•((2⁻¹:k1)•(fderiv k0 a x v+I•fderiv k0 a x (J n v)));module
 rw[f,ku,pC];rfl
lemma q2O{g:k2 n->k1}{a:k5 n k}{x:k2 n}(d:ka g x)(c:ka a x):zg (λ y=>g y•a y) x=z6 (q4L (fderiv k0 g x)) (a x)+g x•zg a x:=by
 rw[q4c (d.fun_smul c),q4c c,fderiv_fun_smul d c]
 have f:W' n k (g x•fderiv k0 a x+(fderiv k0 g x).smulRight (a x)) =
   (q4L (fderiv k0 g x)).smulRight (a x)+g x•W' n k (fderiv k0 a x):=by
  apply my;intro v
  change (2⁻¹:k1)•((g x•fderiv k0 a x v+(fderiv k0 g x v)•a x)-I•(g x•fderiv k0 a x (J n v)+(fderiv k0 g x (J n v))•a x)) =((2⁻¹:k1)*(fderiv k0 g x v-I*fderiv k0 g x (J n v)))•a x +g x•((2⁻¹:k1)•(fderiv k0 a x v-I•fderiv k0 a x (J n v)));module
 rw[f,ku,pC];rfl
lemma q3F{g:k2 n->k0}{a:k5 n k}{x:k2 n}(c:ka g x)(h:ka a x):qJ (λ y=>(g y:k1)•a y) x =z6 (zV (fderiv k0 g x)) (a x)+(g x:k1)•qJ a x:=by have f:ka (λ y=>(g y:k1)) x:=k6.differentiableAt.comp x c;rw[q1f f h];have d:fderiv k0 (λ y=>(g y:k1)) x=k6.comp (fderiv k0 g x):=(ke x c.hasFDerivAt).fderiv;rw[d];rfl
lemma q3E{g:k2 n->k0}{a:k5 n k}{x:k2 n}(c:ka g x)(h:ka a x):zg (λ y=>(g y:k1)•a y) x =z6 (q00 (fderiv k0 g x)) (a x)+(g x:k1)•zg a x:=by have f:ka (λ y=>(g y:k1)) x:=k6.differentiableAt.comp x c;rw[q2O f h];have d:fderiv k0 (λ y=>(g y:k1)) x=k6.comp (fderiv k0 g x):=(ke x c.hasFDerivAt).fderiv;rw[d];rfl
lemma q4z(r:k3 n){a:k5 n k}{x:k2 n}(c:ka a x):qJ (λ y=>qh r (a y)) x=- qh r (qJ a x):=by
 have f:ka (λ y=>zk r k (a y)) x:=(zk r k).differentiableAt.comp x c;have d:fderiv k0 (λ y=>zk r k (a y)) x=(zk r k).comp (fderiv k0 a x):=((zk r k).hasFDerivAt.comp x c.hasFDerivAt).fderiv
 have h:W n (k+1) ((zk r k).comp (fderiv k0 a x)) =
   (zk r k).comp (W n k (fderiv k0 a x)):=by
  apply my;intro v
  change (2⁻¹:k1)•(qh r (fderiv k0 a x v)+I•qh r (fderiv k0 a x (J n v))) =qh r ((2⁻¹:k1)•(fderiv k0 a x v+I•fderiv k0 a x (J n v)));rw[mn,ml,mn]
 change qJ (λ y=>zk r k (a y)) x=_;rw[q0o f,d,h,q1h,q0o c]
lemma q4H{ι:Type}(s:Finset ι)(f:ι->k5 n k){x:k2 n}(h:∀ i∈s,ka (f i) x):qJ (λ y=>∑ i∈s,f i y) x=∑ i∈s,qJ (f i) x:=by
 classical
 induction s using pt with
 | empty=>
   rw[sum_empty];change qJ (0:k5 n k) x=0;exact q10 x
 | insert a t ha ih=>
   have d:ka (f a) x:=h a (mem_insert_self a t);have c:ka (λ y=>∑ i∈t,f i y) x:=DifferentiableAt.fun_sum λ i hi=>h i (pq hi)
   have l:(λ y=>∑ i∈insert a t,f i y)=f a+(λ y=>∑ i∈t,f i y):=by funext y;exact pr ha
   rw[l,q2d d c,ih (λ i hi=>h i (pq hi)),pr ha]
lemma q4k{a b:k5 n k}{x:k2 n}(f:ka a x)(d:ka b x):qJ (a-b) x=qJ a x-qJ b x:=by
 have c:a-b=a+(-1:k1)•b:=by funext y;change a y-b y=a y+(-1:k1)•b y;module
 rw[c,q2d f (d.const_smul (-1:k1)),q1F];module
lemma q3k{U:Set (k2 n)}(o:kl U){h:k2 n->k0}(hs:k9 h U)(s:k0){a:k5 n k}(ha:k9 a U){x:k2 n}(hx:x∈U):
  let P:=λ {l} (b:k5 n l) (y:k2 n)=>
   (exp (s*h y):k1)•zg (λ z=>(exp (-s*h z):k1)•b z) y
  I•(P (qJ a) x+qJ (P a) x)=(s:k1)•zZ (gram h x) k (a x):=by
 intro P
 have t:∀{l} (b:k5 n l),k9 b U->∀ y∈U,
   P b y=zg b y-(s:k1)•z6 (q00 (fderiv k0 h y)) (b y):=by
  intro l b hb y hy
  have hh:ka h y:=(hs.contDiffAt (o.mem_nhds hy)).differentiableAt (by decide)
  have hC:ka b y:=(hb.contDiffAt (o.mem_nhds hy)).differentiableAt (by decide)
  have ho:ka (λ z=>exp (-s*h z)) y:=(hh.const_mul (-s)).exp
  have hv:fderiv k0 (λ z=>exp (-s*h z)) y =
    (-s*exp (-s*h y))•fderiv k0 h y:=by
   have h1:=((hh.hasFDerivAt.const_mul (-s)).exp).fderiv;rw[h1];apply my;intro v;simp only[pN,jn];ring
  have hr:q00 (fderiv k0 (λ z=>exp (-s*h z)) y) =
    ((-s*exp (-s*h y):k0):k1)•q00 (fderiv k0 h y):=by
   apply my;intro v
   rw[hv];simp only[q00,q4L,pN,sub_apply,mx,Complex.ofRealCLM_apply,jn,j5,j7];ring
  have hw:z6 (q00 (fderiv k0 (λ z=>exp (-s*h z)) y)) (b y) =
    ((-s*exp (-s*h y):k0):k1)•z6 (q00 (fderiv k0 h y)) (b y):=by
   rw[hr];ext v;simp only[zd,pN,jn,kq,kB];refine kn rfl λ i _=>?_
   rw[mQ,mQ];ring
  change (exp (s*h y):k1)•zg (λ z=>(exp (-s*h z):k1)•b z) y=_;rw[q3E ho hC,hw,smul_add,jo,jo]
  have hp:(exp (s*h y):k1)*(exp (-s*h y):k1)=1:=by
   rw[<- j5,<- jW]
   have:s*h y+-s*h y=0:=by ring
   rw[this,pU,j8]
  have hB:(exp (s*h y):k1)*((-s*exp (-s*h y):k0):k1)=-(s:k1):=by rw[j5,j7,w0,hp,w8]
  rw[hp,hB,jr];module
 have h1:=t (qJ a) (q2P o ha) x hx
 have h2:P a =ᶠ[nhds x] λ y=>zg a y-(s:k1)•z6 (q00 (fderiv k0 h y)) (a y):=by
  filter_upwards [o.mem_nhds hx] with y hy
  exact t a ha y hy
 have hi:=((jX o).mp hs).2
 have d (r:k3 n):k9 (λ y=>q00 (fderiv k0 h y) (axis r)) U:=by have he:(λ y=>q00 (fderiv k0 h y) (axis r))=λ y=> (2⁻¹:k1)*((fderiv k0 h y (axis r):k1)-I*(fderiv k0 h y (J n (axis r)):k1)):=funext λ _=>rfl;rw[he];refine m7.mul ((kb (hi.clm_apply m7)).sub (m7.mul (kb (hi.clm_apply m7))))
 have ht:k9 (λ y=>z6 (q00 (fderiv k0 h y)) (a y)) U:=by
  have he:(λ y=>z6 (q00 (fderiv k0 h y)) (a y)) =
    λ y=>∑ r:k3 n,q00 (fderiv k0 h y) (axis r)•zk r k (a y):=by
   funext y;exact zz _ _
  rw[he];exact ContDiffOn.sum λ r _=>(d r).smul ((zk r k).contDiff.comp_contDiffOn ha)
 have hf:ka a x:=(ha.contDiffAt (o.mem_nhds hx)).differentiableAt (by decide)
 have h4:ka (zg a) x:=((q4b o ha).contDiffAt (o.mem_nhds hx)).differentiableAt (by decide)
 have hg:ka (λ y=>z6 (q00 (fderiv k0 h y)) (a y)) x:=(ht.contDiffAt (o.mem_nhds hx)).differentiableAt (by decide)
 have h6:qJ (P a) x=qJ (zg a) x -
   (s:k1)•qJ (λ y=>z6 (q00 (fderiv k0 h y)) (a y)) x:=by
  rw[zv h2];change qJ (zg a-(s:k1)•(λ y=>z6 (q00 (fderiv k0 h y)) (a y))) x=_;rw[q4k h4 (hg.const_smul (s:k1)),q1F]
 have h5:qJ (λ y=>z6 (q00 (fderiv k0 h y)) (a y)) x +z6 (q00 (fderiv k0 h x)) (qJ a x) =
   I•zZ (gram h x) k (a x):=by
  have heq:(λ y=>z6 (q00 (fderiv k0 h y)) (a y)) =λ y=>∑ r:k3 n,q00 (fderiv k0 h y) (axis r)•qh r (a y):=funext λ y=>zz _ _
  rw[heq,q4H Finset.univ (λ r y=>q00 (fderiv k0 h y) (axis r)•qh r (a y)) (λ r _=>(((d r).contDiffAt (o.mem_nhds hx)).differentiableAt (by decide)).fun_smul
    ((zk r k).differentiableAt.comp x hf))]
  have h9 (r:k3 n):qJ (λ y=>q00 (fderiv k0 h y) (axis r)•qh r (a y)) x =∑ p:k3 n,q4M (fderiv k0 (λ y=>q00 (fderiv k0 h y) (axis r)) x) (axis p) •
     qh p (qh r (a x))-q00 (fderiv k0 h x) (axis r)•qh r (qJ a x):=by
   have hc:=((d r).contDiffAt (o.mem_nhds hx)).differentiableAt (by decide)
   have he:ka (λ y=>qh r (a y)) x:=(zk r k).differentiableAt.comp x hf;rw[q1f hc he,q4z r hf,zz];module
  simp_rw[h9,kF];rw[<- zz (q00 (fderiv k0 h x)) (qJ a x),wo];let C (p r:k3 n):k1:=q4M (fderiv k0 (λ y=>q00 (fderiv k0 h y) (axis r)) x) (axis p)
  have c (r:k3 n)(v:k2 n):fderiv k0 (λ y=>q00 (fderiv k0 h y) (axis r)) x v =(2⁻¹:k1)*((fderiv k0 (fderiv k0 h) x v (axis r):k1) -
     I*(fderiv k0 (fderiv k0 h) x v (J n (axis r)):k1)):=by
   have h8:ka (fderiv k0 h) x:=(hi.contDiffAt (o.mem_nhds hx)).differentiableAt (by decide)
   have hA:HasFDerivAt (λ y=>(fderiv k0 h y (axis r):k1)) (k6.comp ((ContinuousLinearMap.apply k0 k0 (axis r)).comp (fderiv k0 (fderiv k0 h) x))) x:=ke x ((ContinuousLinearMap.apply k0 k0 (axis r)).hasFDerivAt.comp x h8.hasFDerivAt);have hz:HasFDerivAt (λ y=>(fderiv k0 h y (J n (axis r)):k1)) (k6.comp ((ContinuousLinearMap.apply k0 k0 (J n (axis r))).comp (fderiv k0 (fderiv k0 h) x))) x:=ke x ((ContinuousLinearMap.apply k0 k0 (J n (axis r))).hasFDerivAt.comp x h8.hasFDerivAt);have hl:=((hA.fun_sub (hz.const_mul I)).const_mul (2⁻¹:k1)).fderiv;change fderiv k0 (λ y=>(2⁻¹:k1)*((fderiv k0 h y (axis r):k1)-I*(fderiv k0 h y (J n (axis r)):k1))) x v=_;rw[hl];simp [ContinuousLinearMap.comp_apply]
  have h7 (p r:k3 n):C p r-C r p=I*(qb (gram h x) p r:k1):=by
   have f:=(hs.contDiffAt (o.mem_nhds hx)).isSymmSndFDerivAt (by simp;decide)
   have h0 (a b:k3 n):C a b=(4⁻¹:k1) *((fderiv k0 (fderiv k0 h) x (axis a) (axis b):k1)-I*(fderiv k0 (fderiv k0 h) x (axis a) (J n (axis b)):k1)+I*(fderiv k0 (fderiv k0 h) x (J n (axis a)) (axis b):k1)
     + (fderiv k0 (fderiv k0 h) x (J n (axis a)) (J n (axis b)):k1)):=by
    change (2⁻¹:k1)*(fderiv k0 (λ y=>q00 (fderiv k0 h y) (axis b)) x (axis a) +I*fderiv k0 (λ y=>q00 (fderiv k0 h y) (axis b)) x (J n (axis a)))=_;rw[c b (axis a),c b (J n (axis a))];ring_nf;simp [Complex.I_sq];ring
   have hu:(qb (gram h x) p r:k1) =(2⁻¹:k1)*((fderiv k0 (fderiv k0 h) x (J n (axis p)) (axis r):k1) -
      (fderiv k0 (fderiv k0 h) x (axis p) (J n (axis r)):k1)):=by
    have hn:qb (gram h x) p r=metric h x (I•axis p) (axis r):=by unfold qb gram;rw[q0R];simp only[metric,py I (_:k0),mn,pN,jn];ring
    rw[hn]
    have hD:I•I•axis p=(-1:k0)•axis p:=by rw[jo,Complex.I_mul_I,neg_one_smul,neg_one_smul]
    have hm:(fderiv k0 (fderiv k0 h) x) ((-1:k0)•axis p) (I•axis r) =
      - (fderiv k0 (fderiv k0 h) x) (axis p) (I•axis r):=by
     rw[(fderiv k0 (fderiv k0 h) x).map_smul (-1:k0) (axis p),pN,neg_one_smul]
    unfold metric;dsimp only
    rw[hD,hm];change ((((fderiv k0 (fderiv k0 h) x (J n (axis p)) (axis r)+- fderiv k0 (fderiv k0 h) x (axis p) (J n (axis r)))/2:k0)):k1)=_;push_cast;ring
   rw[h0 p r,h0 r p,hu,f.eq (axis r) (axis p),f.eq (J n (axis r)) (J n (axis p)),f.eq (axis r) (J n (axis p)),f.eq (J n (axis r)) (axis p)];ring
  have hj:∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x)) =
    (2⁻¹:k1)•∑ p:k3 n,∑ r:k3 n,(C p r-C r p)•qh p (qh r (a x)):=by
   have hd:∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x)) =
     ∑ p:k3 n,∑ r:k3 n,(- C r p)•qh p (qh r (a x)):=by
    refine kn rfl λ r _=>kn rfl λ p _=>?_
    rw[q3D r p];module
   have hE:(2:k1)•∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x)) =
     ∑ p:k3 n,∑ r:k3 n,(C p r-C r p)•qh p (qh r (a x)):=by
    have q:(2:k1)•∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x)) =(∑ p:k3 n,∑ r:k3 n,C p r•qh p (qh r (a x))) +
      (∑ p:k3 n,∑ r:k3 n,(- C r p)•qh p (qh r (a x))):=by
     have h2:(2:k1)•∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x)) =(∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x))) +(∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x))):=by module
     rw[h2,<- hd];exact mw (·+_) kH
    rw[q,<- kE];refine kn rfl λ p _=>?_
    rw[<- kE];refine kn rfl λ r _=>?_
    module
   rw[<- hE,jo];norm_num
  change ∑ r:k3 n,∑ p:k3 n,C p r•qh p (qh r (a x))=_;rw[hj];simp_rw[h7];unfold zZ;simp only[mz,mB,kD,jo];refine kn rfl λ p _=>kn rfl λ r _=>?_
  congr 1;ring
 rw[h1,h6]
 have q:(zg (qJ a) x-(s:k1)•z6 (q00 (fderiv k0 h x)) (qJ a x)) +(qJ (zg a) x-(s:k1)•qJ (λ y=>z6 (q00 (fderiv k0 h y)) (a y)) x) =(zg (qJ a) x+qJ (zg a) x)-(s:k1)•(qJ (λ y=>z6 (q00 (fderiv k0 h y)) (a y)) x +z6 (q00 (fderiv k0 h x)) (qJ a x)):=by module
 rw[q,q2D o ha hx,w4,h5,smul_neg,jo,jo]
 have hI:I*(s:k1)*I=-(s:k1):=by linear_combination (s:k1)*jk
 rw[hI];module
section GlobalOperators
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}
def z7(f:Y->k0)(k:ℕ)(a:zl n (k+2) Y):zl n k Y:=λ c=>c.1.target.indicator (λ x=>q8 (gram (f∘c.1.symm) x) k (a c x))
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma qG(f:Y->k0)(k:ℕ)(a:zl n (k+2) Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):z7 f k a c x=q8 (gram (f∘c.1.symm) x) k (a c x):=kx d _
lemma q34(l:q5 n f)(a:qH n (k+2) Y):z7 f k a.1∈q1T n k Y:=by
 obtain ⟨q,hs,_,K,r,p⟩:=a.property;refine ⟨?_,?_,λ _ _ hx=>kw hx _,K,r,?_⟩
 . intro c d x hx v;have o:d.1 (c.1.symm x)∈d.1.target:=d.1.map_source hx.2;rw[qG f k a.1 c hx.1,qG f k a.1 d o]
   have i:DifferentiableAt k1 (d.1∘c.1.symm) x:=((qR c d).contDiffAt ((c.1.symm.trans d.1).open_source.mem_nhds hx)).differentiableAt (by decide)
   have h:=q1p (l.pos c x hx.1) (l.pos d _ o) (λ u=>q1D i u) (l.transition c d hx) (a.1 d (d.1 (c.1.symm x)))
   have ha':a.1 c x=(a.1 d (d.1 (c.1.symm x))).compContinuousLinearMap
     (fderiv k0 (d.1∘c.1.symm) x):=by
    ext w;exact q c d x hx w
   rw[ha',<- h];rfl
 . intro c;exact (q09 c.1.open_target (l.smooth c) (l.pos c) (hs c)).congr (λ _ hx=>qG _ _ _ _ hx)
 . intro c x hx hn;rw[qG f k a.1 c hx,p c x hx hn,mo]
def zh(d:q5 n f)(k:ℕ):qH n (k+2) Y →ₗ[k1] qH n k Y where
 toFun a:=⟨z7 f k a.1,q34 d a⟩
 map_add' a b:=by
  refine z3 λ c x hx=>?_
  change z7 f k (a.1+b.1) c x=z7 f k a.1 c x+z7 f k b.1 c x;rw[qG _ _ _ _ hx,qG _ _ _ _ hx,qG _ _ _ _ hx];exact ml (q8 (gram (f∘c.1.symm) x) k) (a.1 c x) (b.1 c x)
 map_smul' r a:=by
  refine z3 λ c x hx=>?_
  change z7 f k (r•a.1) c x=r•z7 f k a.1 c x;rw[qG _ _ _ _ hx,qG _ _ _ _ hx];exact mn (q8 (gram (f∘c.1.symm) x) k) r (a.1 c x)
def q9(a:q5 n f):Module.End k1 (qx n Y):=DirectSum.toModule k1 ℕ _ λ l=> match l with
  | 0=>0
  | 1=>0
  | m+2=>(q3 m).comp (zh a m)
lemma vD(c:q5 n f)(a:qH n 0 Y):q9 c (q3 0 a)=0:=by unfold q9 q3;rw[wg];rfl
lemma zR(c:q5 n f)(a:qH n 1 Y):q9 c (q3 1 a)=0:=by unfold q9 q3;rw[wg];rfl
lemma qM(c:q5 n f)(a:qH n (k+2) Y):q9 c (q3 (k+2) a)=q3 k (zh c k a):=by unfold q9 q3;rw[wg];rfl
def q0B(f:Y->k0)(k:ℕ)(a:zl n k Y):zl n (k+2) Y:=λ c=>c.1.target.indicator (λ x=>zZ (gram (f∘c.1.symm) x) k (a c x))
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma zY(f:Y->k0)(k:ℕ)(a:zl n k Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):q0B f k a c x=zZ (gram (f∘c.1.symm) x) k (a c x):=kx d _
lemma q4m(o:q5 n f)(a:qH n k Y):q0B f k a.1∈q1T n (k+2) Y:=by
 obtain ⟨q,hs,_,K,r,p⟩:=a.property;refine ⟨?_,?_,λ _ _ hx=>kw hx _,K,r,?_⟩
 . intro c d x hx v;have l:d.1 (c.1.symm x)∈d.1.target:=d.1.map_source hx.2;rw[zY f k a.1 c hx.1,zY f k a.1 d l]
   have i:DifferentiableAt k1 (d.1∘c.1.symm) x:=((qR c d).contDiffAt ((c.1.symm.trans d.1).open_source.mem_nhds hx)).differentiableAt (by decide)
   have h:=q3a (λ u=>q1D i u) (o.transition c d hx) (a.1 d (d.1 (c.1.symm x)))
   have ha':a.1 c x=(a.1 d (d.1 (c.1.symm x))).compContinuousLinearMap
     (fderiv k0 (d.1∘c.1.symm) x):=by
    ext w;exact q c d x hx w
   rw[ha',<- h];rfl
 . intro c;exact (q3P c.1.open_target (o.smooth c) (hs c)).congr (λ _ hx=>zY _ _ _ _ hx)
 . intro c x hx hn;rw[zY f k a.1 c hx,p c x hx hn,mo]
def q4r(d:q5 n f)(k:ℕ):qH n k Y →ₗ[k1] qH n (k+2) Y where
 toFun a:=⟨q0B f k a.1,q4m d a⟩
 map_add' a b:=by
  refine z3 λ c x hx=>?_
  change q0B f k (a.1+b.1) c x=q0B f k a.1 c x+q0B f k b.1 c x;rw[zY _ _ _ _ hx,zY _ _ _ _ hx,zY _ _ _ _ hx];exact ml (zZ (gram (f∘c.1.symm) x) k) (a.1 c x) (b.1 c x)
 map_smul' r a:=by
  refine z3 λ c x hx=>?_
  change q0B f k (r•a.1) c x=r•q0B f k a.1 c x;rw[zY _ _ _ _ hx,zY _ _ _ _ hx];exact mn (zZ (gram (f∘c.1.symm) x) k) r (a.1 c x)
def q3p(a:q5 n f):Module.End k1 (qx n Y):=DirectSum.toModule k1 ℕ _ λ l=>(q3 (l+2)).comp (q4r a l)
lemma q0K(c:q5 n f)(a:qH n k Y):q3p c (q3 k a)=q3 (k+2) (q4r c k a):=by unfold q3p q3;rw[wg];rfl
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q1o{d:Neg (qH n k Y)}(h:∀ a:qH n k Y,@Neg.neg _ d a+a=0)(a:qH n k Y)(c:k4 n Y)(x:k2 n):(@Neg.neg _ d a).1 c x=- a.1 c x:=by have f:=mw (λ t:qH n k Y=>t.1 c x) (h a);change (@Neg.neg _ d a).1 c x+a.1 c x=0 at f;exact pj f
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma v1{d:HSub (qH n k Y) (qH n k Y) (qH n k Y)}(h:∀ a b:qH n k Y,@HSub.hSub _ _ _ d a b+b=a)(a b:qH n k Y)(c:k4 n Y)(x:k2 n):(@HSub.hSub _ _ _ d a b).1 c x=a.1 c x-b.1 c x:=by have f:=mw (λ t:qH n k Y=>t.1 c x) (h a b);change (@HSub.hSub _ _ _ d a b).1 c x+b.1 c x=a.1 c x at f;exact eq_sub_of_add_eq f
lemma q4q(h:q5 n f)(s:k0)(a:qH n k Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):(q1P h s k a).1 c x =(exp (s*(f∘c.1.symm) x):k1)•zg (λ z=>(exp (-s*(f∘c.1.symm) z):k1)•a.1 c z) x:=by
 simp only[q1P,mA,LinearMap.sub_apply,qn,q4J,za,mz,mB,v8];rw[v1 (λ u v=>wo u v)];dsimp only
 rw[vq _ _ d,qQ _ _ d];rfl
lemma q4j(d:q5 n f)(k:ℕ):(qB d k (q9 d)).L=q3p d:=by
 apply DirectSum.linearMap_ext
 intro l;apply LinearMap.ext
 intro a;change (zF n k:k1)⁻¹•(I•(vG d (zF n k) (z0 n Y (q3 l a)) +z0 n Y (vG d (zF n k) (q3 l a))))=q3p d (q3 l a);rw[zb,vL,vL,zb,q0K,<- ml,<- mn,<- mn];congr 1;refine z3 λ c x hx=>?_
 have p:(za n l Y a).1 c =ᶠ[nhds x] qJ (a.1 c):=by
  filter_upwards [c.1.open_target.mem_nhds hx] with y hy
  exact qQ _ _ hy
 have q:(q1P d (zF n k) l a).1 c =ᶠ[nhds x] λ y=>(exp (zF n k*(f∘c.1.symm) y):k1) •
    zg (λ z=>(exp (-zF n k*(f∘c.1.symm) z):k1)•a.1 c z) y:=by
  filter_upwards [c.1.open_target.mem_nhds hx] with y hy
  exact q4q d (zF n k) a c hy
 have i:(q1P d (zF n k) (l+1) (za n l Y a)).1 c x =(exp (zF n k*(f∘c.1.symm) x):k1) •
    zg (λ z=>(exp (-zF n k*(f∘c.1.symm) z):k1)•qJ (a.1 c) z) x:=by
  rw[q4q d (zF n k) (za n l Y a) c hx];congr 1;refine q1E ?_
  filter_upwards [p] with z hz
  rw[hz]
 have h:(za n (l+1) Y (q1P d (zF n k) l a)).1 c x =qJ (λ y=>(exp (zF n k*(f∘c.1.symm) y):k1) •
    zg (λ z=>(exp (-zF n k*(f∘c.1.symm) z):k1)•a.1 c z) y) x:=by
  change zr (q1P d (zF n k) l a).1 c x=_;rw[qQ _ _ hx];exact zv q
 change (zF n k:k1)⁻¹•(I•((q1P d (zF n k) (l+1) (za n l Y a)).1 c x +(za n (l+1) Y (q1P d (zF n k) l a)).1 c x))=q0B f l a.1 c x;rw[i,h,q3k c.1.open_target (d.smooth c) (zF n k) (a.property.2.1 c) hx,zY f l a.1 c hx]
 have o:(zF n k:k1)≠0:=by unfold zF;split <;> simp
 rw[jo,mS o,jr]
lemma q2X(d:q5 n f)(k:ℕ)(a:qH n k Y):q3 k a∈(qB d k (q9 d)).degree:=by
 change ((qB d k (q9 d)).L*q9 d-q9 d*(qB d k (q9 d)).L) (q3 k a) =((k:k1)-n)•q3 k a;rw[q4j d k];simp only[LinearMap.sub_apply,Module.End.mul_apply];match k with
 | 0=>
   rw[vD,mo,w4,q0K,qM,<- ms,<- mn];congr 1;refine z3 λ c x hx=>?_
   rw[q1o (λ u=>neg_add_cancel u)];simp only[pw,mE];change-z7 f 0 (q4r d 0 a).1 c x=(((0:ℕ):k1)-n)•a.1 c x
   rw[qG _ _ _ _ hx];change-q8 (gram (f∘c.1.symm) x) 0 (q0B f 0 a.1 c x)=_
   rw[zY _ _ _ _ hx];simpa using q3w (d.pos c x hx) (λ r s=>q25 (d.pos c x hx) r s) (a.1 c x)
 | 1=>
   rw[zR,mo,w4,q0K,qM,<- ms,<- mn];congr 1;refine z3 λ c x hx=>?_
   rw[q1o (λ u=>neg_add_cancel u)];simp only[pw,mE];change-z7 f 1 (q4r d 1 a).1 c x=(((1:ℕ):k1)-n)•a.1 c x
   rw[qG _ _ _ _ hx];change-q8 (gram (f∘c.1.symm) x) 1 (q0B f 1 a.1 c x)=_
   rw[zY _ _ _ _ hx]
   simpa using q3T (d.pos c x hx) (λ r s=>q0y _ _ r s)
    (λ r s=>q25 (d.pos c x hx) r s) (a.1 c x)
 | m+2=>
   rw[qM,q0K,q0K,qM,<- mm,<- mn];congr 1;refine z3 λ c x hx=>?_
   rw[v1 (λ u v=>wo u v)];simp only[pw,mE];change q0B f m (zh d m a).1 c x-z7 f (m+2) (q4r d (m+2) a).1 c x =(((m+2:ℕ):k1)-n)•a.1 c x;rw[zY _ _ _ _ hx,qG _ _ _ _ hx];change zZ (gram (f∘c.1.symm) x) m (z7 f m a.1 c x)-q8 (gram (f∘c.1.symm) x) (m+2) (q0B f (m+2) a.1 c x)=_;rw[qG _ _ _ _ hx,zY _ _ _ _ hx];exact q3g (d.pos c x hx) (λ r s=>q0y _ _ r s) (λ r s=>q25 (d.pos c x hx) r s) (a.1 c x)
end GlobalOperators
end GlobalKahlerOps
section IntegrationByParts
open Filter Set
open scoped Matrix
lemma qY{ι:Type*}{F:Type*}[NormedAddCommGroup F][NormedSpace k0 F](s:Finset ι)(f:ι->k2 n->F){x:k2 n}(h:∀ i∈s,ka (f i) x):fderiv k0 (λ y=>∑ i∈s,f i y) x=∑ i∈s,fderiv k0 (f i) x:=by
 classical
 induction s using pt with
 | empty=>simp [fderiv_const_apply]
 | insert a t ha ih=>
   have d:=h a (mem_insert_self a t);have c:ka (λ y=>∑ i∈t,f i y) x:=DifferentiableAt.fun_sum λ i hi=>h i (pq hi);have l:(λ y=>∑ i∈insert a t,f i y)=λ y=>f a y+∑ i∈t,f i y:=funext λ y=>pr ha;rw[l,fderiv_fun_add d c,ih (λ i hi=>h i (pq hi)),pr ha]
lemma z9{ι:Type*}{𝕂:Type*}[NontriviallyNormedField 𝕂][NormedAlgebra k0 𝕂](s:Finset ι)(f:ι->k2 n->𝕂){x:k2 n}(c:∀ i∈s,ka (f i) x):ka (λ y=>∏ i∈s,f i y) x:=by
 classical
 induction s using pt with
 | empty=>simp [differentiableAt_const]
 | insert a t ha ih=>
   have d:(λ y=>∏ i∈insert a t,f i y)=λ y=>f a y*∏ i∈t,f i y:=funext λ y=>Finset.prod_insert ha;rw[d];exact (c a (mem_insert_self a t)).fun_mul (ih λ i hi=>c i (pq hi))
lemma vU{ι:Type*}[DecidableEq ι]{𝕂:Type*}[NontriviallyNormedField 𝕂][NormedAlgebra k0 𝕂](s:Finset ι)(f:ι->k2 n->𝕂){x:k2 n}(o:∀ i∈s,ka (f i) x):fderiv k0 (λ y=>∏ i∈s,f i y) x =∑ i∈s,(∏ j∈s.erase i,f j x)•fderiv k0 (f i) x:=by
 induction s using pt with
 | empty=>simp [fderiv_const_apply]
 | insert a t ha ih=>
   have l:=o a (mem_insert_self a t);have d:ka (λ y=>∏ i∈t,f i y) x:=z9 t f λ i hi=>o i (pq hi);have p:(λ y=>∏ i∈insert a t,f i y)=λ y=>f a y*∏ i∈t,f i y:=funext λ y=>Finset.prod_insert ha;rw[p,m9 l d,ih (λ i hi=>o i (pq hi)),pr ha,Finset.erase_insert ha,kD,w1];congr 1;refine kn rfl λ i hi=>?_
   have c:a≠i:=λ e=>ha (e ▸ hi);rw[Finset.erase_insert_of_ne c,Finset.prod_insert (λ h=>ha (Finset.mem_of_mem_erase h)),jo]
lemma q1s{g:k2 n->k1}(v:ContDiff k0 ∞ g)(hc:ki g)(w:k2 n):(∫ x:k2 n,fderiv k0 g x w)=0:=by
 let u:ℕ->k0:=λ m=>((m:k0)+1)⁻¹
 have a (m:ℕ):0 < u m:=by positivity
 have q (m:ℕ):u m<=1:=by
  have h1:(1:k0)<=(m:k0)+1:=by linarith [Nat.cast_nonneg (α:=k0) m]
  exact inv_le_one_of_one_le₀ h1
 have c:Tendsto u atTop (nhds 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add wK);let F:ℕ->k2 n->k1:=λ m x=>((u m)⁻¹:k1)*(g (x+u m•w)-g x)
 have o (m:ℕ):(∫ x:k2 n,F m x)=0:=by
  have hi:kf g volume:=v.continuous.integrable_of_hasCompactSupport hc;have hi':kf (λ x:k2 n=>g (x+u m•w)) volume:=hi.comp_add_right (u m•w)
  have h3:(∫ x:k2 n,(g (x+u m•w)-g x))=0:=by rw[kW hi' hi,integral_add_right_eq_self g (u m•w),w2]
  simp only[F,kT,h3,wa]
 have r (x:k2 n):Tendsto (λ m=>F m x) atTop (nhds (fderiv k0 g x w)):=by
  have hd:HasDerivAt (λ t:k0=>g (x+t•w)) (fderiv k0 g x w) 0:=by
    have h1:HasDerivAt (λ t:k0=>x+t•w) w 0:=by simpa using (hasDerivAt_id (0:k0)).smul_const w |>.const_add x
    have h2:HasFDerivAt g (fderiv k0 g x) (x+(0:k0)•w):=by simpa using (v.differentiable (by decide) x).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hs:=hd.tendsto_slope_zero_right;have l:Tendsto u atTop (nhdsWithin 0 (Ioi 0)):=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ c (ko λ m=>a m);refine (hs.comp l).congr λ m=>?_
  simp only[wd,jq,w5,F,jg,jc];ring
 obtain ⟨R,hR⟩:=hc.isBounded.subset_closedBall (0:k2 n);let R':=max R 0;have hR':tsupport g⊆closedBall (0:k2 n) R':=hR.trans (k00 (jI _ _))
 have h:Continuous (fderiv k0 g):=(v.continuous_fderiv (by decide))
 have f:ki (fderiv k0 g):=
  hc.of_isClosed_subset (ky _) (jm (λ x hx=>by by_contra hn;exact hx (m8 k0 hn)) (ky _))
 obtain ⟨M,hM⟩:=h.bounded_above_of_compact_support f;let M':=max M 0;have hM' (x:k2 n):‖fderiv k0 g x‖<=M':=(hM x).trans (jI _ _);let K:Set (k2 n):=closedBall (0:k2 n) (R'+‖w‖);have hK:kk K:=wI _ _;let bound:k2 n->k0:=K.indicator (λ _=>M'*‖w‖);have d:kf bound volume:=integrableOn_const (hs:=hK.measure_lt_top.ne) |>.integrable_indicator hK.measurableSet;have p (m:ℕ):kh (F m) volume:=(m2.mul ((v.continuous.comp (m3.add m2)).sub v.continuous)).aestronglyMeasurable
 have i (m:ℕ):∀ᵐ x ∂volume,‖F m x‖<=bound x:=by
  refine ko λ x=>?_
  by_cases hx:x∈K
  . dsimp only[bound];rw[kx hx]
    have h4:=convex_univ.norm_image_sub_le_of_norm_fderiv_le (λ y _=>v.differentiable (by decide) y) (λ y _=>hM' y)
     (mN x) (mN (x+u m•w))
    rw[add_sub_cancel_left,jv,jQ,abs_of_pos (a m)] at h4
    calc
     ‖F m x‖=(u m)⁻¹*‖g (x+u m•w)-g x‖:=by simp only[F,jt,norm_inv,jh,jQ,abs_of_pos (a m)]
     _<=(u m)⁻¹*(M'*(u m*‖w‖)):=kA h4 (inv_nonneg.mpr (a m).le)
     _=M'*‖w‖:=by field_simp [(a m).ne']
  . dsimp only[bound];rw[kw hx]
    have hh:R'+‖w‖ < ‖x‖:=by simpa[K,mK,wx] using hx
    have h5:g x=0:=kv λ hm=>by
     have h7:‖x‖<=R':=by simpa[mK,wx] using hR' hm
     linarith [js w]
    have h0:g (x+u m•w)=0:=kv λ hm=>by
     have h7:‖x+u m•w‖<=R':=by simpa[mK,wx] using hR' hm
     have hf:‖x‖<=‖x+u m•w‖+‖u m•w‖:=by simpa using jx (x+u m•w) (u m•w)
     have hj:‖u m•w‖<=‖w‖:=by rw[jv,jQ,abs_of_pos (a m)];exact mul_le_of_le_one_left (js w) (q m)
     linarith
    simp [F,h5,h0]
 have ht:=tendsto_integral_of_dominated_convergence bound p d i (ko r);simp_rw[o] at ht;exact wJ ht wK
lemma q26{U:Set (k2 n)}(l:kl U){F g:k2 n->k1}(v:k9 F U)(t:ContDiff k0 ∞ g)(hc:ki g)(hs:tsupport g⊆U)(w:k2 n):(∫ x in U,F x*fderiv k0 g x w)=- ∫ x in U,fderiv k0 F x w*g x:=by
 classical
 let H:k2 n->k1:=U.indicator (λ x=>F x*g x)
 have d:ContDiff k0 ∞ H:=by
  rw[contDiff_iff_contDiffAt];intro x;by_cases hx:x∈U
  . refine ((v.contDiffAt (l.mem_nhds hx)).mul t.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [l.mem_nhds hx] with y hy
    exact kx hy _
  . have f:x∉tsupport g:=λ h=>hx (hs h);refine (contDiffAt_const (c:=(0:k1))).congr_of_eventuallyEq ?_
    filter_upwards [(ky g).isOpen_compl.mem_nhds f] with y hy
    by_cases hyU:y∈U
    . dsimp only[H];rw[kx hyU,kv hy,wa]
    . exact kw hyU _
 have i:ki H:=by
  refine hc.of_isClosed_subset (ky _) (jm (λ x hx=>?_) (ky _))
  by_contra f;apply hx
  by_cases hxU:x∈U
  . simp [H,hxU,image_eq_zero_of_notMem_tsupport f]
  . simp [H,hxU]
 have q (x:k2 n):fderiv k0 H x w =
    if x∈U then fderiv k0 F x w*g x+F x*fderiv k0 g x w else 0:=by
  by_cases hx:x∈U
  . rw[if_pos hx]
    have he:H =ᶠ[nhds x] λ y=>F y*g y:=by
      filter_upwards [l.mem_nhds hx] with y hy
      exact kx hy _
    rw[he.fderiv_eq,m9 ((v.contDiffAt (l.mem_nhds hx)).differentiableAt (by decide))
      (t.differentiable (by decide) x)]
    simp only[add_apply,pN,jn];ring
  . rw[if_neg hx];have f:x∉tsupport g:=λ h=>hx (hs h)
    have he:H =ᶠ[nhds x] 0:=by
      filter_upwards [(ky g).isOpen_compl.mem_nhds f] with y hy
      by_cases hyU:y∈U
      . simp [H,hyU,image_eq_zero_of_notMem_tsupport hy]
      . simp [H,hyU]
    rw[he.fderiv_eq];simp
 have h0:=q1s d i w
 have p:kg (λ x=>fderiv k0 F x w*g x) U volume:=by
  have a:kj (λ x=>fderiv k0 F x w*g x) (tsupport g):=((((jX l).mp v).2.continuousOn.clm_apply m4).mul t.continuous.continuousOn).mono hs
  have heq:Set.EqOn (λ x=>fderiv k0 F x w*g x)
      ((tsupport g).indicator (λ x=>fderiv k0 F x w*g x)) U:=by
    intro x _;by_cases hx:x∈tsupport g
    . rw[kx hx]
    . dsimp only
      rw[kw hx,kv hx,wa]
  exact ((a.integrableOn_compact hc).integrable_indicator (ky g).measurableSet).integrableOn.congr_fun heq.symm l.measurableSet
 have o:kg (λ x=>F x*fderiv k0 g x w) U volume:=by
  have a:kj (λ x=>F x*fderiv k0 g x w) (tsupport g):=(v.continuousOn.mul ((t.continuous_fderiv (by decide)).clm_apply
      m2).continuousOn).mono hs
  have heq:Set.EqOn (λ x=>F x*fderiv k0 g x w)
      ((tsupport g).indicator (λ x=>F x*fderiv k0 g x w)) U:=by
    intro x _;by_cases hx:x∈tsupport g
    . rw[kx hx]
    . dsimp only
      rw[kw hx,m8 k0 hx,zero_apply,wa]
  exact ((a.integrableOn_compact hc).integrable_indicator (ky g).measurableSet).integrableOn.congr_fun heq.symm l.measurableSet
 have r:(∫ x:k2 n,fderiv k0 H x w) =
    ∫ x in U,(fderiv k0 F x w*g x+F x*fderiv k0 g x w):=by
  rw[<- j0 l.measurableSet];refine kU (ko λ x=>?_)
  dsimp only
  rw[q x,Set.indicator]
 rw[r,kV p o] at h0;exact eq_neg_of_add_eq_zero_right h0
def qA:(k:ℕ)->(Fin k->k3 n)->qi n k
 | 0,_=>ContinuousAlternatingMap.constOfIsEmpty k0 (k2 n) (Fin 0) (1:k1)
 | k+1,i=>qh (i 0) (qA k (Fin.tail i))
lemma q0g:∀{k:ℕ} (i:Fin k->k3 n) (u:qi n k),∑ j:Fin k->k3 n,qA k i (axis∘j)*star (u (axis∘j)) =(k.factorial:k1)*star (u (axis∘i))
 | 0,i,u=>by have t:(axis∘i)=(axis∘(default:Fin 0->k3 n)):=funext λ r=>r.elim0;simp [qA,t]
 | k+1,i,u=>by
   have he (j:Fin (k+1)->k3 n):qA (k+1) i (axis∘j) =∑ p:Fin (k+1),(-1:ℤ)^p.1•((if j p=i 0 then (1:k1) else 0) *
         qA k (Fin.tail i) (axis∘p.removeNth j)):=by
    change qh (i 0) (qA k (Fin.tail i)) (axis∘j)=_;rw[zU];refine kn rfl λ p _=>?_
    have hc:(qo ((axis∘j) p) (i 0):k1)=if j p=i 0 then 1 else 0:=by rw[wd,<- zm,zO]
    rw[hc];rfl
   simp_rw[he,kC];rw[kH]
   have hp (p:Fin (k+1)):∑ j:Fin (k+1)->k3 n,((-1:ℤ)^p.1•((if j p=i 0 then (1:k1) else 0) *qA k (Fin.tail i) (axis∘p.removeNth j)))*star (u (axis∘j)) =
     (k.factorial:k1)*star (u (axis∘i)):=by
    rw[<- pb (q08 p).symm _ _ (λ _=>rfl),kS]
    have c (s:k3 n)(a:Fin k->k3 n):((-1:ℤ)^p.1•((if p.insertNth (α:=λ _=>k3 n) s a p=i 0 then (1:k1) else 0) *qA k (Fin.tail i) (axis∘p.removeNth (p.insertNth (α:=λ _=>k3 n) s a)))) *star (u (axis∘p.insertNth (α:=λ _=>k3 n) s a)) =
       if s=i 0 then qA k (Fin.tail i) (axis∘a)*star (qg (i 0) u (axis∘a)) else 0:=by
     have d:p.insertNth (α:=λ _=>k3 n) s a p=s:=Fin.insertNth_apply_same (α:=λ _=>k3 n) p s a;have l:p.removeNth (p.insertNth (α:=λ _=>k3 n) s a)=a:=Fin.removeNth_insertNth (α:=λ _=>k3 n) p s a;rw[d,l];by_cases hs:s=i 0
     . subst hs;rw[if_pos rfl,if_pos rfl,w7]
       have t:(-1:ℤ)^p.1•u (axis∘p.insertNth (α:=λ _=>k3 n) (i 0) a) =
         qg (i 0) u (axis∘a):=by
        have h:axis∘p.insertNth (α:=λ _=>k3 n) (i 0) a =
          p.insertNth (axis (i 0)) (axis∘a):=by
         funext m;cases m using p.succAboveCases <;> simp
        rw[h,k0a];rfl
       have q:star (qg (i 0) u (axis∘a)) =
         (-1:k1)^p.1*star (u (axis∘p.insertNth (α:=λ _=>k3 n) (i 0) a)):=by
        rw[<- t,mQ,mg]
        have h1:star (((-1:ℤ)^p.1:ℤ):k1)=(-1:k1)^p.1:=by simp
        rw[h1,mY]
       have h0:(-1:k1)^(p.1*2)=1:=by rw[mY,pow_mul];norm_num
       rw[q,mQ];push_cast
       have o:(-1:k1)^p.1*(qA k (Fin.tail i) (axis∘a)) *star (u (axis∘p.insertNth (α:=λ _=>k3 n) (i 0) a)) =qA k (Fin.tail i) (axis∘a) *
          ((-1:k1)^p.1*star (u (axis∘p.insertNth (α:=λ _=>k3 n) (i 0) a))):=by
        ring
       exact o
     . rw[if_neg hs,if_neg hs,w9,jp,w9]
    have f:∑ x:k3 n,∑ y:Fin k->k3 n,((-1:ℤ)^p.1•((if (q08 p).symm (x,y) p=i 0 then (1:k1) else 0) *qA k (Fin.tail i) (axis∘p.removeNth ((q08 p).symm (x,y))))) *star (u (axis∘(q08 p).symm (x,y))) =∑ s:k3 n,∑ a:Fin k->k3 n,
        if s=i 0 then qA k (Fin.tail i) (axis∘a)*star (qg (i 0) u (axis∘a)) else 0:=by
     refine kn rfl λ s _=>kn rfl λ a _=>?_
     exact c s a
    rw[f,kH];simp only[kP,kM,↓reduceIte];rw[q0g (Fin.tail i) (qg (i 0) u)]
    have v:vecCons (axis (i 0)) (axis∘Fin.tail i)=axis∘i:=by funext m;cases m using Fin.cases <;> rfl
    rw[vK,v]
   simp_rw[hp];rw[kO,kN,k06,mR,<- mZ,Nat.factorial_succ,Nat.cast_mul]
def q1(c:(Fin k->k3 n)->k1):qi n k:=(k.factorial:k1)⁻¹•∑ i:Fin k->k3 n,c i•qA k i
lemma vg(c:(Fin k->k3 n)->k1)(u:qi n k):∑ j:Fin k->k3 n,q1 c (axis∘j)*star (u (axis∘j)) =∑ i:Fin k->k3 n,c i*star (u (axis∘i)):=by
 have a:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
 unfold q1;simp only[kq,jn,qq,kB,kC];rw[kH];refine kn rfl λ i _=>?_
 have d:∑ j:Fin k->k3 n,(k.factorial:k1)⁻¹*(c i*qA k i (axis∘j))*star (u (axis∘j)) =(k.factorial:k1)⁻¹*c i *
    ∑ j:Fin k->k3 n,qA k i (axis∘j)*star (u (axis∘j)):=by
  rw[kB]
  refine kn rfl λ j _=>by ring
 rw[d,q0g];field_simp [a]
def qW(G:Matrix (k3 n) (k3 n) k0)(c:(Fin k->k3 n)->k1):qi n k:=((sqrt G.det:k1)⁻¹*(k.factorial:k1))•q1 (λ i=>∑ j:Fin k->k3 n,(∏ r:Fin k,(G (i r) (j r):k1))*c j)
lemma zH{h:k2 n->k0}{x:k2 n}(hg:(gram h x).PosDef)(c:(Fin k->k3 n)->k1)(u:qi n k):(sqrt (gram h x).det:k1)*(k.factorial:k1)⁻¹ *(∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,((gram h x)⁻¹ (i r) (j r):k1)) *qW (gram h x) c (axis∘i)*star (u (axis∘j))) =∑ j:Fin k->k3 n,c j*star (u (axis∘j)):=by
 let G:=gram h x;have h5:(sqrt G.det:k1)≠0:=je.mpr (jT.mpr hg.det_pos).ne'
 have hk:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
 have y:G⁻¹*G=1:=pB _ (wi.mpr hg.det_pos.ne')
 have f (r s:k3 n):G⁻¹ r s=G⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) hg.inv.isHermitian.eq
 have v:∀ j l:Fin k->k3 n,∑ i:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *
       (∏ r:Fin k,(G (i r) (l r):k1))=if j=l then 1 else 0:=by
   intro j l
   have h4:∑ i:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (j r) (i r):k1)) *(∏ r:Fin k,(G (i r) (l r):k1)) =
       ∏ r:Fin k,∑ a:k3 n,(G⁻¹ (j r) a:k1)*(G a (l r):k1):=by
     rw[k07];refine kn rfl λ i _=>?_
     rw[<- wt]
   have h3:∑ i:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *(∏ r:Fin k,(G (i r) (l r):k1)) =∑ i:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (j r) (i r):k1)) *(∏ r:Fin k,(G (i r) (l r):k1)):=
     kn rfl λ i _=>by congr 1;exact ws rfl λ r _=>by rw[f]
   rw[h3,h4]
   have h1 (r:Fin k):∑ a:k3 n,(G⁻¹ (j r) a:k1)*(G a (l r):k1) =
       if j r=l r then 1 else 0:=by
     have h7:∑ a:k3 n,G⁻¹ (j r) a*G a (l r)=if j r=l r then 1 else 0:=by simpa[p8,po] using congrFun (congrFun y (j r)) (l r)
     have hc:=mw Complex.ofReal h7;push_cast at hc;simpa[apply_ite] using hc
   simp_rw[h1];by_cases hjl:j=l
   . subst hjl;simp
   . rw[if_neg hjl]
     have ⟨r,hr⟩:∃ r,j r≠l r:=by by_contra! hall;exact hjl (funext hall)
     exact pG (kM r) (if_neg hr)
 unfold qW;simp only[kq,jn]
 have q:(sqrt G.det:k1)*(k.factorial:k1)⁻¹ *(((sqrt G.det:k1)⁻¹*(k.factorial:k1)) *∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *q1 (λ p=>∑ l:Fin k->k3 n,(∏ r:Fin k,(G (p r) (l r):k1))*c l) (axis∘i)*star (u (axis∘j))) =∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *q1 (λ p=>∑ l:Fin k->k3 n,(∏ r:Fin k,(G (p r) (l r):k1))*c l)
         (axis∘i)*star (u (axis∘j)):=by
   field_simp [h5,hk]
 have o:∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *(((sqrt G.det:k1)⁻¹*(k.factorial:k1)) *q1 (λ p=>∑ l:Fin k->k3 n,(∏ r:Fin k,(G (p r) (l r):k1))*c l) (axis∘i))*star (u (axis∘j)) =((sqrt G.det:k1)⁻¹*(k.factorial:k1)) *∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *q1 (λ p=>∑ l:Fin k->k3 n,(∏ r:Fin k,(G (p r) (l r):k1))*c l)
          (axis∘i)*star (u (axis∘j)):=by
   rw[kB];refine kn rfl λ i _=>?_
   rw[kB]
   refine kn rfl λ j _=>by ring
 rw[o,q]
 let TG:k2 n →L[k0] k2 n:=((zw n).symm.toLinearMap.comp
     ((toLin' G⁻¹).comp (zw n).toLinearMap)).toContinuousLinearMap
 let u':qi n k:=u.compContinuousLinearMap TG
 have hu' (i:Fin k->k3 n):u' (axis∘i) =
     ∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1))*u (axis∘j):=by
   have h9 (r:k3 n):TG (axis r)=∑ s:k3 n,G⁻¹ r s•axis s:=by
     change zM (G⁻¹ *ᵥ qo (axis r))=_;unfold zM;refine kn rfl λ s _=>?_
     congr 1;rw[mulVec,dotProduct,kJ r]
     . have hc:qo (axis r) r=1:=by
        have:=zO r r
        rw[if_pos rfl,zm] at this;exact_mod_cast this
       rw[hc,w8,f]
     . intro a _ ha
       have hc:qo (axis r) a=0:=by
        have:=zO a r
        rw[if_neg (Ne.symm ha),zm] at this;exact_mod_cast this
       rw[hc,wa]
     . intro h;exact (h (kM r)).elim
   let g:=λ(r:Fin k) (s:k3 n)=>G⁻¹ (i r) s•axis s;have hv:(λ r=>TG ((axis∘i) r))=λ r=>∑ s:k3 n,g r s:=funext λ r=>h9 (i r);change u.toAlternatingMap.toMultilinearMap (λ r=>TG ((axis∘i) r))=_;rw[hv,u.toAlternatingMap.toMultilinearMap.map_sum (α:=λ _=>k3 n) g];refine kn rfl λ j _=>?_
   change u.toAlternatingMap (λ r=>G⁻¹ (i r) (j r)•(axis∘j) r)=_;rw[p7,jg,ja];rfl
 have d (i:Fin k->k3 n):star (u' (axis∘i)) =
     ∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1))*star (u (axis∘j)):=by
   rw[hu',mh];refine kn rfl λ j _=>?_
   rw[mg,<- ja];simp
 have t:∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *q1 (λ p=>∑ l:Fin k->k3 n,(∏ r:Fin k,(G (p r) (l r):k1))*c l) (axis∘i)*star (u (axis∘j)) =∑ i:Fin k->k3 n,q1 (λ p=>∑ l:Fin k->k3 n,(∏ r:Fin k,(G (p r) (l r):k1))*c l)
        (axis∘i)*star (u' (axis∘i)):=by
   refine kn rfl λ i _=>?_
   rw[d,kB]
   refine kn rfl λ j _=>by ring
 rw[t,vg];simp_rw[d,kB,kC];trans ∑ j:Fin k->k3 n,∑ l:Fin k->k3 n,(∑ i:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (i r) (j r):k1)) *(∏ r:Fin k,(G (i r) (l r):k1)))*(c l*star (u (axis∘j)))
 . rw[kH];refine kn rfl λ j _=>?_
   rw[kH];refine kn rfl λ l _=>?_
   rw[kC]
   refine kn rfl λ i _=>by ring
 . refine kn rfl λ j _=>?_
   simp_rw[v];simp only[wl,w7,w9,wv,kM,↓reduceIte]
lemma q0n{a:k5 n k}{x:k2 n}(c:ka a x):qJ a x=(2⁻¹:k1)•∑ r:k3 n,qh r (fderiv k0 a x (axis r)+I•fderiv k0 a x (J n (axis r))):=by
 rw[q0o c];ext v;rw[kt,kq,jn,qq];simp only[q4e,kq,ks,jn,zU,kB];rw[kH];refine kn rfl λ i _=>?_
 have d:fderiv k0 a x (v i) (i.removeNth v) =
   ∑ r:k3 n,(qo (v i) r:k1)*fderiv k0 a x (axis r) (i.removeNth v):=by
  conv_lhs=>rw[<- qD (v i)]
  simp only[zM,mq,mn,kq,qq,jg]
 have h2:fderiv k0 a x (J n (v i)) (i.removeNth v) =
   ∑ r:k3 n,(qo (v i) r:k1)*fderiv k0 a x (J n (axis r)) (i.removeNth v):=by
  conv_lhs=>rw[<- qD (v i)]
  simp only[zM,mq,mn,kq,qq,jg]
 rw[d,h2,kB,<- kE,kB,kD];refine kn rfl λ r _=>?_
 rw[mQ,mQ];ring
lemma q0l{a:k5 n k}{x:k2 n}(c:ka a x):zg a x=(2⁻¹:k1)•∑ r:k3 n,qh r (fderiv k0 a x (axis r)-I•fderiv k0 a x (J n (axis r))):=by
 rw[q4c c];ext v;rw[kt,kq,jn,qq];simp only[q4p,kq,kr,jn,zU,kB];rw[kH];refine kn rfl λ i _=>?_
 have d:fderiv k0 a x (v i) (i.removeNth v) =
   ∑ r:k3 n,(qo (v i) r:k1)*fderiv k0 a x (axis r) (i.removeNth v):=by
  conv_lhs=>rw[<- qD (v i)]
  simp only[zM,mq,mn,kq,qq,jg]
 have h2:fderiv k0 a x (J n (v i)) (i.removeNth v) =
   ∑ r:k3 n,(qo (v i) r:k1)*fderiv k0 a x (J n (axis r)) (i.removeNth v):=by
  conv_lhs=>rw[<- qD (v i)]
  simp only[zM,mq,mn,kq,qq,jg]
 rw[d,h2,kB,<- kF,kB,kD];refine kn rfl λ r _=>?_
 rw[mQ,mQ];ring
def qZ(h:k2 n->k0)(k:ℕ)(v:k5 n (k+1))(r:k3 n)(i:Fin k->k3 n)(y:k2 n):k1:=(sqrt (gram h y).det:k1)*(k.factorial:k1)⁻¹ *∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h y)⁻¹ (i m) (j m):k1)) *(∑ s:k3 n,((gram h y)⁻¹ r s:k1)*qg s (v y) (axis∘j))
def qV(h:k2 n->k0)(k:ℕ)(v:k5 n (k+1))(x:k2 n)(i:Fin k->k3 n):k1:=(2⁻¹:k1)*∑ r:k3 n,(- fderiv k0 (qZ h k v r i) x (axis r) +I*fderiv k0 (qZ h k v r i) x (J n (axis r)))
def qN(h:k2 n->k0)(k:ℕ)(v:k5 n (k+1)):k5 n k:=λ x=>qW (gram h x) (qV h k v x)
lemma vn{U:Set (k2 n)}(p:kl U){h:k2 n->k0}(hs:k9 h U)(o:∀ x∈U,(gram h x).PosDef){v:k5 n (k+1)}(q:k9 v U)(r:k3 n)(i:Fin k->k3 n):k9 (qZ h k v r i) U:=by
 have f:k9 (λ y=>(gram h y).det) U:=qI (qu p hs);have d:k9 (λ y=>(sqrt (gram h y).det:k1)) U:=kb (f.sqrt λ y hy=>(o y hy).det_pos.ne');have a:=z8 p hs o
 have c:k9 (λ y=>∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h y)⁻¹ (i m) (j m):k1)) *
    (∑ s:k3 n,((gram h y)⁻¹ r s:k1)*qg s (v y) (axis∘j))) U:=by
  refine ContDiffOn.sum λ j _=>(ze Finset.univ λ m _=> kb (a (i m) (j m))).mul ?_
  refine ContDiffOn.sum λ s _=>(kb (a r s)).mul ?_
  have l:ContDiff k0 ∞ (λ A:qi n k=>A (axis∘j)):=(k8 k0 (k2 n) k1 (axis∘j)).contDiff;exact l.comp_contDiffOn ((zB s k).contDiff.comp_contDiffOn q)
 exact (d.mul m7).mul c
lemma vl{U:Set (k2 n)}(hU:kl U){h:k2 n->k0}(hs:k9 h U)(hg:∀ x∈U,(gram h x).PosDef){v:k5 n (k+1)}(hv:k9 v U){u:k5 n k}(hu:ContDiff k0 ∞ u)(hc:ki u)(h5:tsupport u⊆U):(∫ x in U,pairing h v (qJ u) x/((k+1).factorial:k1)) =∫ x in U,pairing h (qN h k v) u x/(k.factorial:k1):=by
 have hh:((k+1).factorial:k1)≠0:=by exact_mod_cast (k+1).factorial_ne_zero
 have hk:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
 have p (i:Fin k->k3 n)(x:k2 n)(w:k2 n):
   star (fderiv k0 u x w (axis∘i))=fderiv k0 (λ y=>star (u y (axis∘i))) x w:=by
  let ev:qi n k →L[k0] k1:=k7.toContinuousLinearMap.comp
     ((k8 k0 (k2 n) k1 (axis∘i)).restrictScalars k0)
  have hf:=(ev.hasFDerivAt.comp x (hu.differentiable (by decide) x).hasFDerivAt).fderiv
  exact (mw (λ L:k2 n →L[k0] k1=>L w) hf).symm
 have ha:∀ x∈U,pairing h v (qJ u) x/((k+1).factorial:k1) =(2⁻¹:k1)*∑ r:k3 n,∑ i:Fin k->k3 n,(qZ h k v r i x*fderiv k0 (λ y=>star (u y (axis∘i))) x (axis r)-I*(qZ h k v r i x *
       fderiv k0 (λ y=>star (u y (axis∘i))) x (J n (axis r)))):=by
  intro x hx
  have h8:pairing h v (qJ u) x/((k+1).factorial:k1) =
     (sqrt (gram h x).det:k1)*q4 (gram h x) (k+1) (qJ u x) (v x):=by
   rw[qU (hg x hx)];field_simp [hh]
  rw[h8,q0n (hu.differentiable (by decide) x),vd,
   show star (2⁻¹:k1)=2⁻¹ by rw[j3,mu,map_ofNat],
   vZ]
  rw[w0,kB];congr 1;refine kn rfl λ r _=>?_
  rw[q0D,q0W,vd,
   show star I=-I by simp]
  unfold q4 qZ;simp only[qq,kq,jn,kB,kC];rw[wp,kB,kB,<- kE];refine kn rfl λ i _=>?_
  rw[p i x (axis r),p i x (J n (axis r))];simp only[kB];rw[<- kE,<- kF];refine kn rfl λ j _=>?_
  rw[<- kE,<- kF]
  refine kn rfl λ s _=>by ring
 have h9:∀ x∈U,pairing h (qN h k v) u x/(k.factorial:k1) =(2⁻¹:k1)*∑ r:k3 n,∑ i:Fin k->k3 n,(- fderiv k0 (qZ h k v r i) x (axis r)*star (u x (axis∘i)) +
      I*(fderiv k0 (qZ h k v r i) x (J n (axis r))*star (u x (axis∘i)))):=by
  intro x hx;have h1:=zH (hg x hx) (qV h k v x) (u x)
  have h2:pairing h (qN h k v) u x/(k.factorial:k1) =
     ∑ i:Fin k->k3 n,qV h k v x i*star (u x (axis∘i)):=by
   unfold pairing qN;dsimp only
   rw[mW,mul_right_comm];exact h1
  rw[h2];unfold qV;simp only[kB,kC];rw[kH]
  refine kn rfl λ r _=>kn rfl λ i _=>by ring
 rw[j1 hU.measurableSet ha,j1 hU.measurableSet h9,kT,kT];congr 1;have l (i:Fin k->k3 n):ContDiff k0 ∞ (λ y=>star (u y (axis∘i))):=(k7.toContinuousLinearMap.comp ((k8 k0 (k2 n) k1 (axis∘i)).restrictScalars k0)).contDiff.comp hu
 have a (i:Fin k->k3 n):tsupport (λ y=>star (u y (axis∘i)))⊆tsupport u:=by
  refine jm (λ x hx=>subset_closure λ h0=>hx ?_) (ky u)
  change star (u x (axis∘i))=0;rw[h0];simp
 have h4 (i:Fin k->k3 n):ki (λ y=>star (u y (axis∘i))):=hc.of_isClosed_subset (ky _) (a i)
 have f (r:k3 n)(i:Fin k->k3 n)(w:k2 n):kg (λ x=>qZ h k v r i x *
     fderiv k0 (λ y=>star (u y (axis∘i))) x w) U volume:=by
  have t:kj (λ x=>qZ h k v r i x *fderiv k0 (λ y=>star (u y (axis∘i))) x w) (tsupport u):=((vn hU hs hg hv r i).continuousOn.mul (((l i).continuous_fderiv (by decide)).clm_apply m2).continuousOn).mono h5
  have heq:Set.EqOn (λ x=>qZ h k v r i x *fderiv k0 (λ y=>star (u y (axis∘i))) x w) ((tsupport u).indicator (λ x=>qZ h k v r i x *
      fderiv k0 (λ y=>star (u y (axis∘i))) x w)) U:=by
   intro x _;by_cases hx:x∈tsupport u
   . rw[kx hx]
   . dsimp only
     rw[kw hx,m8 k0 (λ hm=>hx (a i hm)),zero_apply,wa]
  exact ((t.integrableOn_compact hc).integrable_indicator (ky u).measurableSet).integrableOn.congr_fun heq.symm hU.measurableSet
 have o (r:k3 n)(i:Fin k->k3 n)(w:k2 n):kg (λ x=>fderiv k0 (qZ h k v r i) x w *
     star (u x (axis∘i))) U volume:=by
  have t:kj (λ x=>fderiv k0 (qZ h k v r i) x w *star (u x (axis∘i))) (tsupport u):=((((jX hU).mp (vn hU hs hg hv r i)).2.continuousOn.clm_apply m4).mul (l i).continuous.continuousOn).mono h5
  have heq:Set.EqOn (λ x=>fderiv k0 (qZ h k v r i) x w*star (u x (axis∘i))) ((tsupport u).indicator (λ x=>fderiv k0 (qZ h k v r i) x w *
      star (u x (axis∘i)))) U:=by
   intro x _;by_cases hx:x∈tsupport u
   . rw[kx hx]
   . dsimp only
     rw[kw hx,kv (λ hm=>hx (a i hm)),wa]
  exact ((t.integrableOn_compact hc).integrable_indicator (ky u).measurableSet).integrableOn.congr_fun heq.symm hU.measurableSet
 have d (r:k3 n)(i:Fin k->k3 n):kg (λ x=>qZ h k v r i x *fderiv k0 (λ y=>star (u y (axis∘i))) x (axis r)-I*(qZ h k v r i x *fderiv k0 (λ y=>star (u y (axis∘i))) x (J n (axis r)))) U volume:=(f r i (axis r)).sub ((f r i (J n (axis r))).const_mul _)
 have q (r:k3 n)(i:Fin k->k3 n):
   kg (λ x=>- fderiv k0 (qZ h k v r i) x (axis r)*star (u x (axis∘i))) U volume:=by
  have h1:=(o r i (axis r)).neg
  exact h1.congr_fun (λ x _=>by simp [neg_mul]) hU.measurableSet
 have c (r:k3 n)(i:Fin k->k3 n):kg (λ x=>- fderiv k0 (qZ h k v r i) x (axis r)*star (u x (axis∘i)) +I*(fderiv k0 (qZ h k v r i) x (J n (axis r))*star (u x (axis∘i)))) U volume:=(q r i).add ((o r i (J n (axis r))).const_mul _);rw[pJ Finset.univ λ r _=>pK Finset.univ λ i _=>d r i,pJ Finset.univ λ r _=>pK Finset.univ λ i _=>c r i];refine kn rfl λ r _=>?_
 rw[pJ Finset.univ λ i _=>d r i,pJ Finset.univ λ i _=>c r i];refine kn rfl λ i _=>?_
 have h6:(∫ x in U,- fderiv k0 (qZ h k v r i) x (axis r)*star (u x (axis∘i))) =
   - ∫ x in U,fderiv k0 (qZ h k v r i) x (axis r)*star (u x (axis∘i)):=by
  simpa only [wb] using kZ (λ x=>fderiv k0 (qZ h k v r i) x (axis r)*star (u x (axis∘i)))
 rw[kW (f r i (axis r)) ((f r i (J n (axis r))).const_mul _),kV (q r i) ((o r i (J n (axis r))).const_mul _),h6,kT,kT,q26 hU (vn hU hs hg hv r i) (l i) (h4 i) ((a i).trans h5) (axis r),q26 hU (vn hU hs hg hv r i) (l i) (h4 i) ((a i).trans h5) (J n (axis r))];ring
def q0e(h:k2 n->k0):(k:ℕ)->k5 n (k+1)->k5 n k
 | 0,v=>λ x=>-I•q8 (gram h x) 0 (zg v x)
 | m+1,v=>λ x=>-I•(q8 (gram h x) (m+1) (zg v x)-zg (λ y=>q8 (gram h y) m (v y)) x)
lemma vP{U:Set (k2 n)}(t:kl U){h:k2 n->k0}(hs:k9 h U)(y:∀ x∈U,(gram h x).PosDef){v:k5 n (k+1)}(hv:k9 v U):kj (qN h k v) U:=by
 have a:=qu t hs;have q:kj (λ x=>(gram h x).det) U:=(qI a).continuousOn
 have d (i:Fin k->k3 n):kj (λ x=>qV h k v x i) U:=by
  unfold qV;refine m4.mul (pI Finset.univ λ r _=>?_)
  have p:=((jX t).mp (vn t hs y hv r i)).2.continuousOn;exact (p.clm_apply m4).neg.add (m4.mul (p.clm_apply m4))
 have o:kj (λ x=> ((sqrt (gram h x).det:k1)⁻¹*(k.factorial:k1))) U:=((kc q.sqrt).inv₀ λ x hx=> je.mpr (jT.mpr (y x hx).det_pos).ne').mul m4
 have l:kj (λ x:k2 n=>q1 (λ i=>
   ∑ j:Fin k->k3 n,(∏ r:Fin k,(gram h x (i r) (j r):k1))*qV h k v x j)) U:=by
  unfold q1;refine (m4 (c:=(k.factorial:k1)⁻¹)).smul (pI (Finset.univ:Finset (Fin k->k3 n)) (f:=λ i x=>(∑ j:Fin k->k3 n,(∏ r:Fin k,(gram h x (i r) (j r):k1)) *qV h k v x j)•qA k i) λ i _=>?_)
  refine (pI (Finset.univ:Finset (Fin k->k3 n)) (f:=λ j x=>(∏ r:Fin k,(gram h x (i r) (j r):k1))*qV h k v x j) λ j _=>?_).smul (m4 (c:=qA k i))
  exact (pL Finset.univ λ r _=> kc (a (i r) (j r)).continuousOn).mul (d j)
 exact o.smul l
lemma q0G{U:Set (k2 n)}(c:kl U){h:k2 n->k0}(hs:k9 h U)(hg:∀ x∈U,(gram h x).PosDef){w:k5 n k}(hw:kj w U)(hz:∀ u:k5 n k,ContDiff k0 ∞ u->ki u->tsupport u⊆U->(∫ x in U,pairing h w u x)=0){x:k2 n}(d:x∈U):w x=0:=by
 by_contra hne;obtain ⟨b,hn,hq,ho,hr,hm⟩:=ps (n:=⊤) (c.mem_nhds d);have h7:0 < (pairing h w (λ _=>w x) x).re:=vH (hg x d) hne;have r:ContinuousAt (λ y=>(pairing h w (λ _=>w x) y).re) x:=p1.continuousAt.comp (zs (hs.contDiffAt (c.mem_nhds d)) (hg x d) (hw.continuousAt (c.mem_nhds d)) continuousAt_const);have hh:∀ᶠ y in nhds x,0 < (pairing h w (λ _=>w x) y).re:=r.eventually (Ioi_mem_nhds h7);obtain ⟨V,a,hj,hi⟩:=mem_nhds_iff.mp (Filter.inter_mem hh (c.mem_nhds d));obtain ⟨p,l,h3,h1,h4,v⟩:=ps (n:=⊤) (hj.mem_nhds hi);let u:k5 n k:=λ y=>(p y:k1)•w x;have hu:ContDiff k0 ∞ u:=(k6.contDiff.comp h1).smul m5
 have h5:tsupport u⊆tsupport p:=by
  refine jm (λ y hy=>subset_closure λ h0=>hy ?_) (ky p)
  change (p y:k1)•w x=0;rw[h0,j9];exact jq k1 (w x)
 have h6:ki u:=h3.of_isClosed_subset (ky _) h5;have f:tsupport u⊆U:=h5.trans (l.trans (λ _ hy=>(a hy).2));have h0:=mw Complex.re (hz u hu h6 f)
 have o:kg (λ y=>pairing h w u y) U volume:=by
  have q:kj (λ y=>pairing h w u y) (tsupport u):=by intro y hy;exact (zs (hs.contDiffAt (c.mem_nhds (f hy))) (hg y (f hy)) (hw.continuousAt (c.mem_nhds (f hy))) hu.continuous.continuousAt).continuousWithinAt
  have heq:Set.EqOn (λ y=>pairing h w u y)
      ((tsupport u).indicator (λ y=>pairing h w u y)) U:=by
    intro y _;by_cases hy:y∈tsupport u
    . rw[kx hy]
    . rw[kw hy];have ha:u y=0:=kv hy;simp [pairing,ha]
  exact ((q.integrableOn_compact h6).integrable_indicator (ky u).measurableSet).integrableOn.congr_fun heq.symm c.measurableSet
 have h0':(∫ y in U,(pairing h w u y).re)=0:=by
  have:=Complex.reCLM.integral_comp_comm o
  simpa[Complex.reCLM_apply,h0] using this
 have hf:∀ y∈U,0<=(pairing h w u y).re:=by
  intro y _
  have hc:(pairing h w u y).re=p y*(pairing h w (λ _=>w x) y).re:=by
    have hp:pairing h w u y=(p y:k1)*pairing h w (λ _=>w x) y:=by
      simp only[pairing,u,kq,jn,mg,j3,j4,kB]
      refine kn rfl λ i _=>kn rfl λ j _=>by ring
    rw[hp,jf]
  rw[hc];by_cases hy:y∈tsupport p
  . exact jB (h4 ⟨y,rfl⟩).1 (a (l hy)).1.le
  . rw[kv hy,w9]
 have t:0 < ∫ y in U,(pairing h w u y).re:=by
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' c.measurableSet).mpr (ko hf)) o.re).mpr ?_
  refine k04 volume (x:=x) ?_
  have hd:0 < (pairing h w u x).re:=by
    have hp:pairing h w u x=pairing h w (λ _=>w x) x:=by unfold pairing u;simp [v]
    rwa[hp]
  have q:ContinuousAt (λ y=>(pairing h w u y).re) x:=p1.continuousAt.comp (zs (hs.contDiffAt (c.mem_nhds d)) (hg x d) (hw.continuousAt (c.mem_nhds d)) hu.continuous.continuousAt);exact Filter.inter_mem (q.eventually_ne hd.ne') (c.mem_nhds d)
 linarith
lemma vE{g:k2 n->k1}{f:k2 n->k1}{x:k2 n}(a:ka g x)(c:ka f x)(d:fderiv k0 g x=0)(w:k2 n):fderiv k0 (λ y=>g y*f y) x w=g x*fderiv k0 f x w:=by rw[m9 a c];simp [d]
lemma q29{U:Set (k2 n)}(hU:kl U){h:k2 n->k0}(hs:k9 h U)(hg:∀ x∈U,(gram h x).PosDef){d:k2 n}(f:d∈U)(h0:∀ r s:k3 n,fderiv k0 (λ y=>gram h y r s) d=0):(fderiv k0 (λ y=>(gram h y).det) d=0)/\(fderiv k0 (λ y=>(sqrt (gram h y).det:k1)) d=0)/\(∀ r s:k3 n,fderiv k0 (λ y=>(gram h y)⁻¹ r s) d=0):=by
 have hm:=qu hU hs
 have q:fderiv k0 (λ y=>(gram h y).det) d=0:=by
  have o (v:Equiv.Perm (k3 n)):
     fderiv k0 (λ y=>∏ i:k3 n,gram h y (v i) i) d=0:=by
   have hb (i:k3 n):ka (λ y=>gram h y (v i) i) d:=((hm (v i) i).contDiffAt (hU.mem_nhds f)).differentiableAt (by decide)
   rw[vU Finset.univ _ (λ i _=>hb i)]
   exact kI λ i _=>by rw[h0 (v i) i,jp]
  have he:(λ y=>(gram h y).det) =λ y=>∑ v:Equiv.Perm (k3 n),((Equiv.Perm.sign v:ℤ):k0) *
      ∏ i:k3 n,gram h y (v i) i:=by
   funext y;rw[Matrix.det_apply]
   refine Finset.sum_congr rfl λ v _=>by simp [Units.smul_def]
  rw[he,qY Finset.univ _ λ v _=> (z9 Finset.univ _ λ i _=> ((hm (v i) i).contDiffAt (hU.mem_nhds f)).differentiableAt (by decide)).const_mul _]
  exact kI λ v _=>by
   rw[fderiv_const_mul (z9 Finset.univ _ λ i _=> ((hm (v i) i).contDiffAt (hU.mem_nhds f)).differentiableAt (by decide)),
     o v,jp]
 have h3:fderiv k0 (λ y=>(sqrt (gram h y).det:k1)) d=0:=by
  have h8:ka (λ y=>(gram h y).det) d:=((qI hm).contDiffAt (hU.mem_nhds f)).differentiableAt (by decide)
  have hc:ka sqrt (gram h d).det:=(Real.hasDerivAt_sqrt (hg d f).det_pos.ne').differentiableAt;have h1:=((ke d (hc.hasFDerivAt.comp d h8.hasFDerivAt)).fderiv);change fderiv k0 (k6∘sqrt∘λ y=>(gram h y).det) d=0;rw[h1,q,pA,pA]
 have h5 (r s:k3 n):fderiv k0 (λ y=>(gram h y)⁻¹ r s) d=0:=by
  have h7:=z8 hU hs hg
  have l (a b:k3 n):ka (λ y=>(gram h y)⁻¹ a b) d:=((h7 a b).contDiffAt (hU.mem_nhds f)).differentiableAt (by decide)
  have p (a b:k3 n):ka (λ y=>gram h y a b) d:=((hm a b).contDiffAt (hU.mem_nhds f)).differentiableAt (by decide)
  have h4 (a b:k3 n):
     ∑ c:k3 n,gram h d a c•fderiv k0 (λ y=>(gram h y)⁻¹ c b) d=0:=by
   have hj:(λ y=>∑ c:k3 n,gram h y a c*(gram h y)⁻¹ c b) =ᶠ[nhds d]
      λ _=>if a=b then (1:k0) else 0:=by
     filter_upwards [hU.mem_nhds f] with y hy
     have hI:=p9 (gram h y) (wi.mpr (hg y hy).det_pos.ne');simpa[p8,po] using congrFun (congrFun hI a) b
   have ha:fderiv k0 (λ y=>∑ c:k3 n,gram h y a c*(gram h y)⁻¹ c b) d=0:=by rw[hj.fderiv_eq];exact ma _
   rw[qY Finset.univ _ λ c _=>(p a c).fun_mul (l c b)] at ha;refine Eq.trans ?_ ha
   refine kn rfl λ c _=>?_
   rw[m9 (p a c) (l c b),h0 a c,jp,w5]
  have t:(gram h d)⁻¹*(gram h d)=1:=pB _ (wi.mpr (hg d f).det_pos.ne');apply my;intro w
  have hd:∑ a:k3 n,(gram h d)⁻¹ r a *
     (∑ c:k3 n,gram h d a c*fderiv k0 (λ y=>(gram h y)⁻¹ c s) d w)=0:=by
   refine kI λ a _=>?_
   have:=mw (λ L:k2 n →L[k0] k0=>L w) (h4 a s)
   simp only[pO,pN,jn,zero_apply] at this;rw[this,wa]
  have h6:∑ a:k3 n,(gram h d)⁻¹ r a *(∑ c:k3 n,gram h d a c*fderiv k0 (λ y=>(gram h y)⁻¹ c s) d w) =
     fderiv k0 (λ y=>(gram h y)⁻¹ r s) d w:=by
   simp_rw[kB];rw[kH];rw[kJ r]
   . have h1:∑ a:k3 n,(gram h d)⁻¹ r a*(gram h d a r *fderiv k0 (λ y=>(gram h y)⁻¹ r s) d w) =
       ((gram h d)⁻¹*gram h d) r r*fderiv k0 (λ y=>(gram h y)⁻¹ r s) d w:=by
      rw[p8,kC]
      refine kn rfl λ a _=>by ring
     rw[h1,t,Matrix.one_apply_eq,w7]
   . intro c _ hcr
     have h1:∑ a:k3 n,(gram h d)⁻¹ r a*(gram h d a c *fderiv k0 (λ y=>(gram h y)⁻¹ c s) d w) =
       ((gram h d)⁻¹*gram h d) r c*fderiv k0 (λ y=>(gram h y)⁻¹ c s) d w:=by
      rw[p8,kC]
      refine kn rfl λ a _=>by ring
     rw[h1,t,Matrix.one_apply_ne (Ne.symm hcr),w9]
   . intro h;exact (h (kM r)).elim
  rw[<- h6,hd];rfl
 exact ⟨q,h3,h5⟩
lemma q3b:((2:k0)•(1:Matrix (k3 n) (k3 n) k0))⁻¹=(2⁻¹:k0)•(1:Matrix (k3 n) (k3 n) k0):=by
 apply pa
 ext i j;simp [Matrix.mul_apply,Matrix.one_apply]
lemma vV(a:qi n (k+2)):q8 ((2:k0)•1) k a=-(4⁻¹:k1)•∑ s:k3 n,(qt s:k1)•qg s (qg (qm s) a):=by
 unfold q8 qf;simp only[mz,mB,q3b,Matrix.smul_apply,po,jn]
 have c (r s:k3 n):((- qt s*(2⁻¹*if r=qm s then (1:k0) else 0):k0):k1)•qg s (qg r a) =
    if r=qm s then (-(2⁻¹:k1)*(qt s:k1))•qg s (qg r a) else 0:=by
  split_ifs with h
  . congr 1;push_cast;ring
  . simp only[wa,j9];module
 simp_rw[c];rw[kH];simp only[kP,kM,↓reduceIte];rw[kD,kD];refine kn rfl λ s _=>?_
 rw[jo,jo];congr 1;ring
lemma q0H(r:k3 n)(a:qi n 1):q8 ((2:k0)•1) 0 (qh r a)=((2⁻¹:k1)*(qt r:k1))•qg (qm r) a:=by
 rw[vV]
 have f:qm r≠r:=λ e=>by have:=congrArg Prod.snd e;rcases r with ⟨_,b⟩;cases b <;> simp [qm] at this
 have d (s:k3 n):(qt s:k1)•qg s (qg (qm s) (qh r a)) =if s=qm r then -(qt r:k1)•qg (qm r) a
    else if s=r then -(qt r:k1)•qg (qm r) a else 0:=by
  rw[z1 (qm s) r a,mm,mn,v2 s r (qg (qm s) a)];by_cases h1:s=qm r
  . have i:qm (qm r)=r:=by rcases r with ⟨_,b⟩;simp [qm]
    rw[h1,if_pos rfl,i,if_pos rfl,if_neg f,q0w];push_cast;module
  . by_cases h2:s=r
    . rw[if_neg h1,h2,if_pos rfl,if_neg f,if_pos rfl];module
    . have l:qm s≠r:=λ e=>h1 (by rw[<- e];rcases s with ⟨_,b⟩;simp [qm])
      rw[if_neg h1,if_neg h2,if_neg l,if_neg h2];module
 have h:∑ s:k3 n,(qt s:k1)•qg s (qg (qm s) (qh r a)) =
    (-(2:k1)*(qt r:k1))•qg (qm r) a:=by
  simp_rw[d]
  have c (s:k3 n):(if s=qm r then -(qt r:k1)•qg (qm r) a else if s=r then -(qt r:k1)•qg (qm r) a else 0) =(if s=qm r then -(qt r:k1)•qg (qm r) a else 0) +
      (if s=r then -(qt r:k1)•qg (qm r) a else 0):=by
    split_ifs with ha hb
    . exact (f (ha.symm.trans hb)).elim
    . simp
    . simp
    . simp
  simp_rw[c,kE];simp only[kP,kM,↓reduceIte];module
 rw[h,jo];congr 1;ring
lemma q0I(r:k3 n)(a:qi n (m+2)):q8 ((2:k0)•1) (m+1) (qh r a)-qh r (q8 ((2:k0)•1) m a) =((2⁻¹:k1)*(qt r:k1))•qg (qm r) a:=by
 rw[vV,vV,mn,mq]
 have l (c:k1)(x y:qi n (m+1)):c•x-c•y=c•(x-y):=by module
 rw[l,<- kF]
 have h:qm r≠r:=λ e=>by have:=congrArg Prod.snd e;rcases r with ⟨_,b⟩;cases b <;> simp [qm] at this
 have f (s:k3 n):(qt s:k1)•qg s (qg (qm s) (qh r a))-qh r ((qt s:k1)•qg s (qg (qm s) a)) =if s=qm r then -(qt r:k1)•qg (qm r) a
    else if s=r then -(qt r:k1)•qg (qm r) a else 0:=by
  rw[mn,z1 (qm s) r a,mm,mn,z1 s r (qg (qm s) a)];by_cases h1:s=qm r
  . have o:qm (qm r)=r:=by rcases r with ⟨_,b⟩;simp [qm]
    rw[h1,if_pos rfl,o,if_pos rfl,if_neg h,q0w];push_cast;module
  . by_cases h2:s=r
    . rw[if_neg h1,h2,if_pos rfl,if_neg h,if_pos rfl];module
    . have p:qm s≠r:=λ e=>h1 (by rw[<- e];rcases s with ⟨_,b⟩;simp [qm])
      rw[if_neg h1,if_neg h2,if_neg p,if_neg h2];module
 have i:∑ s:k3 n,((qt s:k1)•qg s (qg (qm s) (qh r a))-qh r ((qt s:k1)•qg s (qg (qm s) a))) =
    (-(2:k1)*(qt r:k1))•qg (qm r) a:=by
  simp_rw[f]
  have d (s:k3 n):(if s=qm r then -(qt r:k1)•qg (qm r) a else if s=r then -(qt r:k1)•qg (qm r) a else 0) =(if s=qm r then -(qt r:k1)•qg (qm r) a else 0) +
      (if s=r then -(qt r:k1)•qg (qm r) a else 0):=by
    split_ifs with ha hb
    . exact (h (ha.symm.trans hb)).elim
    . simp
    . simp
    . simp
  simp_rw[d,kE];simp only[kP,kM,↓reduceIte];module
 rw[i,jo];congr 1;ring
lemma q4d{U:Set (k2 n)}(hU:kl U){h:k2 n->k0}(hs:k9 h U)(hg:∀ x∈U,(gram h x).PosDef){d:k2 n}(o:d∈U)(hG:gram h d=(2:k0)•1)(hO:∀ r s:k3 n,fderiv k0 (λ y=>gram h y r s) d=0){v:k5 n (k+1)}(hv:k9 v U):qN h k v d=q0e h k v d:=by
 obtain ⟨_,hl,hw⟩:=q29 hU hs hg o hO;let A₀:qi n k:=-(4⁻¹:k1)•∑ r:k3 n,qg r (fderiv k0 v d (axis r)-I•fderiv k0 v d (J n (axis r)))
 have hb:ka v d:=(hv.contDiffAt (hU.mem_nhds o)).differentiableAt (by decide)
 have h8:=z8 hU hs hg;have hq:=qI (qu hU hs)
 have h5:ka (λ y=>(sqrt (gram h y).det:k1)) d:=k6.differentiableAt.comp d (((Real.hasDerivAt_sqrt (hg d o).det_pos.ne').differentiableAt).comp d ((hq.contDiffAt (hU.mem_nhds o)).differentiableAt (by decide)))
 have h0 (a b:k3 n):fderiv k0 (λ y=>((gram h y)⁻¹ a b:k1)) d=0:=by
  have hd:ka (λ y=>(gram h y)⁻¹ a b) d:=((h8 a b).contDiffAt (hU.mem_nhds o)).differentiableAt (by decide)
  have h1:=(ke d hd.hasFDerivAt).fderiv;change fderiv k0 (k6∘λ y=>(gram h y)⁻¹ a b) d=0;rw[h1,hw a b,pA]
 have p (a b:k3 n):ka (λ y=>((gram h y)⁻¹ a b:k1)) d:=k6.differentiableAt.comp d (((h8 a b).contDiffAt (hU.mem_nhds o)).differentiableAt (by decide))
 have ha (r:k3 n)(i:Fin k->k3 n)(w:k2 n):fderiv k0 (qZ h k v r i) d w =(sqrt (gram h d).det:k1)*(k.factorial:k1)⁻¹ *∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h d)⁻¹ (i m) (j m):k1)) *
      ((2⁻¹:k1)*qg r (fderiv k0 v d w) (axis∘j)):=by
  have t (j:Fin k->k3 n):ka (λ y=>∏ m:Fin k,((gram h y)⁻¹ (i m) (j m):k1)) d:=z9 Finset.univ _ λ m _=>p (i m) (j m)
  have hh (j:Fin k->k3 n):
     fderiv k0 (λ y=>∏ m:Fin k,((gram h y)⁻¹ (i m) (j m):k1)) d=0:=by
    rw[vU Finset.univ _ λ m _=>p (i m) (j m)]
    exact kI λ m _=>by rw[h0 (i m) (j m)];ext w';simp
  have h6 (s:k3 n)(j:Fin k->k3 n):ka (λ y=>qg s (v y) (axis∘j)) d:=((k8 k0 (k2 n) k1 (axis∘j)).differentiableAt.comp _ ((zB s k).differentiableAt.comp d hb))
  have ho (s:k3 n)(j:Fin k->k3 n):fderiv k0 (λ y=>qg s (v y) (axis∘j)) d w =
     qg s (fderiv k0 v d w) (axis∘j):=by
    let ev:qi n (k+1) →L[k0] k1:=((k8 k0 (k2 n) k1 (axis∘j)).restrictScalars k0).comp
      (zB s k)
    have h1:=(ev.hasFDerivAt.comp d hb.hasFDerivAt).fderiv;exact mw (λ L:k2 n →L[k0] k1=>L w) h1
  have q (j:Fin k->k3 n):ka (λ y=>∑ s:k3 n,((gram h y)⁻¹ r s:k1) *qg s (v y) (axis∘j)) d:=DifferentiableAt.fun_sum λ s _=>(p r s).fun_mul (h6 s j);have hj:ka (λ y=>∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h y)⁻¹ (i m) (j m):k1)) *(∑ s:k3 n,((gram h y)⁻¹ r s:k1)*qg s (v y) (axis∘j))) d:=DifferentiableAt.fun_sum λ j _=>(t j).fun_mul (q j)
  have hn:fderiv k0 (λ y=>(sqrt (gram h y).det:k1)*(k.factorial:k1)⁻¹) d=0:=by rw[fderiv_mul_const h5,hl];ext w';simp
  unfold qZ;rw[vE (h5.mul_const _) hj hn w];congr 1;rw[qY Finset.univ _ λ j _=>(t j).fun_mul (q j),pO];refine kn rfl λ j _=>?_
  rw[vE (t j) (q j) (hh j) w];congr 1;rw[qY Finset.univ _ λ s _=>(p r s).fun_mul (h6 s j),pO]
  have hc (s:k3 n):fderiv k0 (λ y=>((gram h y)⁻¹ r s:k1)*qg s (v y) (axis∘j)) d w =
     if r=s then (2⁻¹:k1)*qg s (fderiv k0 v d w) (axis∘j) else 0:=by
    rw[vE (p r s) (h6 s j) (h0 r s) w,ho s j,hG,q3b];simp only[Matrix.smul_apply,po,jn];split_ifs <;> simp
  simp_rw[hc];simp only[wv,kM,↓reduceIte]
 have hH:qN h k v d=A₀:=by
  apply sub_eq_zero.mp
  apply (vv (hg d o) _).mp
  intro u;have hE:(sqrt (gram h d).det:k1)≠0:=je.mpr (jT.mpr (hg d o).det_pos).ne'
  have hk:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
  have hD:q4 (gram h d) k u (qN h k v d-A₀) =
     q4 (gram h d) k u (qN h k v d)-q4 (gram h d) k u A₀:=by
    rw[wm,zT,show -A₀=(-1:k1)•A₀ from (neg_one_smul k1 A₀).symm,z2];ring
  rw[hD,sub_eq_zero];apply wD hE
  have hL:(sqrt (gram h d).det:k1)*q4 (gram h d) k u (qN h k v d) =
     ∑ i:Fin k->k3 n,qV h k v d i*star (u (axis∘i)):=by
    have hp:=zH (hg d o) (qV h k v d) u;have hf:=qU (hg d o) (λ _=>u) (qN h k v)
    have heq:pairing h (qN h k v) (λ _=>u) d/(k.factorial:k1) =
      (sqrt (gram h d).det:k1)*q4 (gram h d) k u (qN h k v d):=by
     rw[hf];field_simp [hk]
    rw[<- heq];unfold pairing qN;dsimp only
    rw[mW,mul_right_comm];exact hp
  rw[hL]
  have hR:(sqrt (gram h d).det:k1)*q4 (gram h d) k u A₀ =∑ i:Fin k->k3 n,((sqrt (gram h d).det:k1)*(k.factorial:k1)⁻¹ *∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h d)⁻¹ (i m) (j m):k1))*A₀ (axis∘j)) *
       star (u (axis∘i)):=by
    unfold q4;simp only[kB,kC]
    refine kn rfl λ i _=>kn rfl λ j _=>by ring
  rw[hR];refine kn rfl λ i _=>?_
  congr 1;unfold qV;simp_rw[ha];simp only[A₀,kq,jn,qq,mm,mn,kr,kB];rw[kH];refine kn rfl λ j _=>?_
  rw[<- kG,<- kE,kB]
  refine kn rfl λ r _=>by ring
 have hF:q0e h k v d=A₀:=by
  have h3:∀ l (g:k3 n->qi n (l+1)) (f:k3 n->qi n l),(∀ r,f r=((2⁻¹:k1)*(qt r:k1))•qg (qm r) (g r))->-I•((2⁻¹:k1)•∑ r:k3 n,f r) =
      -(4⁻¹:k1)•∑ r:k3 n,I•((qt r:k1)•qg (qm r) (g r)):=by
    intro l g f hf;simp_rw[hf,kD,jo];refine kn rfl λ r _=>?_
    congr 1;ring
  have hi:-(4⁻¹:k1)•∑ r:k3 n,I•((qt r:k1) •
      qg (qm r) (fderiv k0 v d (axis r)-I•fderiv k0 v d (J n (axis r))))=A₀:=by
    unfold A₀;congr 1;refine pb (vm n) _ _ λ r=>?_
    have hm:qm (qm r)=r:=by rcases r with ⟨_,b⟩;simp [qm]
    have hJ:J n (axis r)=qt r•axis (qm r):=q0R r
    have hS:J n (axis (qm r))=(- qt r)•axis r:=by change I•axis (qm r)=(- qt r)•axis r;rw[q0R (qm r),hm,q0w]
    change I•((qt r:k1)•qg (qm r) (fderiv k0 v d (axis r)-I•fderiv k0 v d (J n (axis r)))) =qg (qm r) (fderiv k0 v d (axis (qm r))-I•fderiv k0 v d (J n (axis (qm r))))
    have hC (c:k0)(a:qi n (k+1)):c•a=(c:k1)•a:=by ext u;exact jg
    rw[hJ,hS,mn,mn,hC,hC,mm,mm,mn,mn,mn,mn]
    have hM:(qt r:k1)*(qt r:k1)=1:=by exact_mod_cast q03 r
    rw[smul_sub,smul_sub,jo,jo,jo,jo,jo]
    have hQ:I*(qt r:k1)=- (I*((-qt r:k0):k1)):=by push_cast;ring
    have hP:I*(qt r:k1)*I*(qt r:k1)=-1:=by linear_combination (qt r:k1) ^ 2*jk-hM
    rw[hP,hQ];module
  cases k with
  | zero=>
    change -I•q8 (gram h d) 0 (zg v d)=A₀;rw[hG,q0l hb,mn,mq];exact (h3 0 _ _ λ r=>q0H r _).trans hi
  | succ m=>
    change -I•(q8 (gram h d) (m+1) (zg v d)-zg (λ y=>q8 (gram h y) m (v y)) d)=A₀
    have hA (w:k2 n):fderiv k0 (λ y=>q8 (gram h y) m (v y)) d w =
      q8 ((2:k0)•1) m (fderiv k0 v d w):=by
     have he:(λ y=>q8 (gram h y) m (v y)) =λ y=>(2⁻¹:k1)•∑ r:k3 n,∑ s:k3 n,((qf (gram h y) r s:k0):k1)•zB s m (zB r (m+1) (v y)):=rfl
     have h7 (r s:k3 n):(λ y=>(qf (gram h y) r s:k1)) =λ y=>((- qt s:k0):k1)*((gram h y)⁻¹ r (qm s):k1):=funext λ y=>by unfold qf;push_cast;rfl
     have h4 (r s:k3 n):ka (λ y=>(qf (gram h y) r s:k1)) d:=by rw[h7 r s];exact (p r (qm s)).const_mul _
     have hu (r s:k3 n):fderiv k0 (λ y=>(qf (gram h y) r s:k1)) d=0:=by rw[h7 r s,fderiv_const_mul (p r (qm s)),h0 r (qm s)];ext w';simp
     have h9 (r s:k3 n):ka (λ y=>zB s m (zB r (m+1) (v y))) d:=(zB s m).differentiableAt.comp _ ((zB r (m+1)).differentiableAt.comp d hb)
     have hx (r s:k3 n):fderiv k0 (λ y=>zB s m (zB r (m+1) (v y))) d w =
       qg s (qg r (fderiv k0 v d w)):=by
      have h1:=(((zB s m).comp (zB r (m+1))).hasFDerivAt.comp d hb.hasFDerivAt).fderiv;exact mw (λ L:k2 n →L[k0] qi n m=>L w) h1
     rw[he,fderiv_fun_const_smul (DifferentiableAt.fun_sum λ r _=> DifferentiableAt.fun_sum λ s _=>(h4 r s).fun_smul (h9 r s))];rw[pN,qY Finset.univ _ λ r _=> DifferentiableAt.fun_sum λ s _=>(h4 r s).fun_smul (h9 r s),pO];unfold q8;simp only[mz,mB];congr 1;refine kn rfl λ r _=>?_
     rw[qY Finset.univ _ λ s _=>(h4 r s).fun_smul (h9 r s),pO];refine kn rfl λ s _=>?_
     rw[fderiv_fun_smul (h4 r s) (h9 r s)];simp only[add_apply,pN,ContinuousLinearMap.smulRight_apply,hu r s,zero_apply,jq,w5,hx r s,hG]
    have hz:ka (λ y=>q8 (gram h y) m (v y)) d:=((q09 hU hs hg hv).contDiffAt (hU.mem_nhds o)).differentiableAt (by decide)
    rw[hG,q0l hb,q0l hz,mn,mq];simp_rw[hA]
    have hB (x y:qi n (m+1)):(2⁻¹:k1)•x-(2⁻¹:k1)•y=(2⁻¹:k1)•(x-y):=by module
    rw[hB,<- kF]
    have hy (r:k3 n):q8 ((2:k0)•1) (m+1) (qh r (fderiv k0 v d (axis r)-I•fderiv k0 v d (J n (axis r))))-qh r (q8 ((2:k0)•1) m (fderiv k0 v d (axis r))-I•q8 ((2:k0)•1) m (fderiv k0 v d (J n (axis r)))) =((2⁻¹:k1)*(qt r:k1))•qg (qm r)
       (fderiv k0 v d (axis r)-I•fderiv k0 v d (J n (axis r))):=by
     rw[<- mn (q8 ((2:k0)•1) m),<- mm (q8 ((2:k0)•1) m)];exact q0I r _
    exact (h3 (m+1) _ _ hy).trans hi
 rw[hH,hF]
end IntegrationByParts
section NormalCoordinates
open Filter Set
open scoped Matrix ComplexOrder
def qk(h:k2 n->k0)(y:k2 n):Matrix (Fin n) (Fin n) k1:=λ j k=>(2⁻¹:k1)*((metric h y (axis (j,false)) (axis (k,false)):k1)-I*(metric h y (axis (j,false)) (axis (k,true)):k1))
lemma q0r{h:k2 n->k0}{y:k2 n}(hs:ContDiffAt k0 ∞ h y)(u v:k2 n):metric h y u v=metric h y v u:=by
 have a:=hs.isSymmSndFDerivAt (by simp;decide)
 unfold metric;dsimp only
 rw[a.eq u v,a.eq (I•u) (I•v)]
lemma q3S{h:k2 n->k0}{y:k2 n}(_hs:ContDiffAt k0 ∞ h y)(u v:k2 n):metric h y u (I•v)=- metric h y (I•u) v:=by
 have d:metric h y (I•u) (I•(I•v)) =
   metric h y u (I•v):=by
  simp [metric,smul_smul,add_comm]
 have h2:I•I•v=(-1:k0)•v:=by rw[jo,Complex.I_mul_I,neg_one_smul,neg_one_smul]
 rw[<- d,h2];unfold metric;dsimp only
 have c:I•(-1:k0)•v=(-1:k0)•(I•v):=py _ _ _
 have a (w z:k2 n):(fderiv k0 (fderiv k0 h) y) w ((-1:k0)•z) =
   - (fderiv k0 (fderiv k0 h) y) w z:=by
  rw[mn,neg_one_smul]
 rw[c,a,a];ring
lemma vX{h:k2 n->k0}{y:k2 n}(hs:ContDiffAt k0 ∞ h y):(qk h y).IsHermitian:=by
 ext j k;change star (qk h y k j)=qk h y j k;unfold qk;have d:metric h y (axis (k,false)) (axis (j,false)) =metric h y (axis (j,false)) (axis (k,false)):=q0r hs _ _
 have h2:metric h y (axis (k,false)) (axis (j,true)) =
   - metric h y (axis (j,false)) (axis (k,true)):=by
  have c:axis (j,true)=I•axis (j,false):=by have:=q0R (n:=n) (j,false);simpa[qt,qm] using this.symm
  have a:axis (k,true)=I•axis (k,false):=by have:=q0R (n:=n) (k,false);simpa[qt,qm] using this.symm
  rw[c,a,q3S hs,q0r hs]
 rw[d,h2,mg,star_sub,mg,
  show star (2⁻¹:k1)=2⁻¹ by rw[j3,mu,map_ofNat],
  j3,j4,j4,jj]
 push_cast;ring
lemma q18{h:k2 n->k0}{y:k2 n}(_hs:ContDiffAt k0 ∞ h y)(u v:k2 n):metric h y u v=2*(star u ⬝ᵥ (qk h y).mulVec v).re:=by
 have l:=vt h y (qo u) (qo v);rw[qD,qD] at l;rw[l]
 have d:(star u ⬝ᵥ (qk h y).mulVec v).re =
   ∑ j:Fin n,∑ k:Fin n,(star (u j)*(qk h y j k*v k)).re:=by
  simp only[dotProduct,mulVec,mF,kB,Complex.re_sum]
 rw[d,kB,kS];refine kn rfl λ j _=>?_
 rw[kB,kH,kS];refine kn rfl λ k _=>?_
 rw[kH];simp only[Fintype.sum_bool];have i:gram h y (j,false) (k,false)=metric h y (axis (j,false)) (axis (k,false)):=rfl;have f:gram h y (j,false) (k,true)=metric h y (axis (j,false)) (axis (k,true)):=rfl
 have a:gram h y (j,true) (k,true)=metric h y (axis (j,false)) (axis (k,false)):=by have h:=q0y h y (j,false) (k,false);simpa[qt,qm,gram] using h.symm
 have c:gram h y (j,true) (k,false)=- metric h y (axis (j,false)) (axis (k,true)):=by have h:=q0y h y (j,false) (k,true);simp [qt,qm,gram] at h;unfold gram;linarith
 rw[i,f,a,c];unfold qk qo;simp only[Bool.false_eq_true,↓reduceIte,j3,pE,Complex.mul_im,pT,Complex.sub_im,k0h,Complex.conj_im,pQ,pR,Complex.I_re,Complex.I_im];norm_num
 ring
lemma q3z{h:k2 n->k0}{y:k2 n}(hs:ContDiffAt k0 ∞ h y)(p:(gram h y).PosDef):(qk h y).PosDef:=by
 apply Matrix.PosDef.of_dotProduct_mulVec_pos (vX hs)
 intro v hv
 have c:qo v≠0:=by intro q;apply hv;rw[<- qD v,q];funext i;simp [zM]
 have f:0 < metric h y v v:=by
  have l:=vt h y (qo v) (qo v);rw[qD] at l;rw[l];have o:=p.dotProduct_mulVec_pos c;refine o.trans_eq ?_
  simp only[dotProduct,mulVec,mF,mG,kB]
  refine kn rfl λ r _=>kn rfl λ s _=>by ring
 have d:(star v ⬝ᵥ (qk h y).mulVec v).im=0:=by
  apply Complex.conj_eq_iff_im.mp
  change star (star v ⬝ᵥ (qk h y).mulVec v)=star v ⬝ᵥ (qk h y).mulVec v;conv_lhs=>rw[Matrix.star_dotProduct,mj,Matrix.star_mulVec,(vX hs).eq,<- Matrix.dotProduct_mulVec]
 rw[q18 hs v v] at f
 have a:0 < (star v ⬝ᵥ (qk h y).mulVec v).re:=by linarith
 exact Complex.lt_def.mpr ⟨a,d.symm⟩
lemma q24{h:k2 n->k0}{a:k2 n}(hs:ContDiffAt k0 ∞ h a)(hg:(gram h a).PosDef):∃ A:Matrix (Fin n) (Fin n) k1,IsUnit A.det ∧
     let F:k2 n->k2 n:=λ z=>a+A.mulVec z
     gram (h∘F) 0=(2:k0)•1:=by
 have hH:(qk h a).PosDef:=q3z hs hg;let U:Matrix (Fin n) (Fin n) k1:=(hH.isHermitian.eigenvectorUnitary:Matrix (Fin n) (Fin n) k1);let r:Fin n->k0:=hH.isHermitian.eigenvalues;have c (j:Fin n):0 < r j:=hH.eigenvalues_pos j;let D:Matrix (Fin n) (Fin n) k1:=Matrix.diagonal λ j=>((sqrt (r j))⁻¹:k1);let A:Matrix (Fin n) (Fin n) k1:=U*D;have l:Uᴴ*U=1:=Matrix.mem_unitaryGroup_iff'.mp hH.isHermitian.eigenvectorUnitary.prop
 have y:qk h a=U*Matrix.diagonal (RCLike.ofReal∘r)*Uᴴ:=by
   simpa[U,r,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using
     hH.isHermitian.spectral_theorem
 have p:Dᴴ=D:=by
   ext i j;simp only[D,Matrix.conjTranspose_apply,Matrix.diagonal_apply];by_cases h:j=i
   . subst h;simp
   . simp [h,Ne.symm h]
 have x:Aᴴ*qk h a*A=1:=by
   calc
     Aᴴ*qk h a*A
       = Dᴴ*(Uᴴ*U)*Matrix.diagonal (RCLike.ofReal∘r)*(Uᴴ*U)*D:=by simp only[A,Matrix.conjTranspose_mul,y,Matrix.mul_assoc]
     _=D*Matrix.diagonal (RCLike.ofReal∘r)*D:=by rw[l,p,Matrix.mul_one,Matrix.mul_one]
     _=1:=by
         ext i j;simp only[D,Matrix.mul_diagonal,Matrix.diagonal_apply,po,wd,RCLike.ofReal_eq_complex_ofReal];by_cases h:i=j
         . subst h;have h8:(sqrt (r i):k1)≠0:=je.mpr (jT.mpr (c i)).ne'
           have h7:(sqrt (r i):k1)*(sqrt (r i):k1)=(r i:k1):=by rw[<- j5,Real.mul_self_sqrt (c i).le]
           simp only[↓reduceIte];rw[<- h7];field_simp [h8]
         . simp [h]
 have q:IsUnit A.det:=by have t:=mw Matrix.det x;rw[pm,pm,Matrix.det_one] at t;exact wi.mpr (right_ne_zero_of_mul (t.trans_ne one_ne_zero))
 refine ⟨A,q,?_⟩
 let F:k2 n->k2 n:=λ z=>a+A.mulVec z;let AL:k2 n →L[k1] k2 n:=(toLin' A).toContinuousLinearMap
 have o:∀ z,HasFDerivAt F AL z:=λ z=>by have h:=(wP a z).fun_add AL.hasFDerivAt;rwa[w6] at h
 have d:∀ z,DifferentiableAt k1 F z:=λ z=>(o z).differentiableAt;have f:ContDiff k0 ∞ F:=m5.add (AL.restrictScalars k0).contDiff
 have h5:F 0=a:=by simp [F]
 have h1 (u v:k2 n):metric (h∘F) 0 u v=2*(star u ⬝ᵥ v).re:=by
   rw[vI f.contDiffAt (ko d) (h5.symm ▸ hs) EventuallyEq.rfl u v,h5]
   have h3:fderiv k0 F 0=AL.restrictScalars k0:=by rw[(d 0).fderiv_restrictScalars k0,(o 0).fderiv]
   rw[h3,q18 hs];congr 2
   change star (A.mulVec u) ⬝ᵥ (qk h a).mulVec (A.mulVec v)=star u ⬝ᵥ v;rw[Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,<- Matrix.dotProduct_mulVec,pu,x,one_mulVec]
 ext ⟨i,b1⟩ ⟨j,b2⟩;change metric (h∘F) 0 (axis (i,b1)) (axis (j,b2))=((2:k0)•(1:Matrix (k3 n) (k3 n) k0)) (i,b1) (j,b2);rw[h1];simp only[dotProduct,mF,Matrix.smul_apply,po,jn,axis];by_cases hij:i=j
 . subst hij;rw[kJ i]
   . cases b1 <;> cases b2 <;> simp
   . intro k _ hk;simp [hk]
   . intro hm;exact (hm (kM i)).elim
 . have h0:∑ k:Fin n,star (if k=i then (if b1=true then I else 1) else 0) *
       (if k=j then (if b2=true then I else 1) else 0)=0:=by
     refine kI λ k _=>?_
     by_cases hk:k=i
     . subst hk;simp [hij]
     . simp [hk]
   rw[h0,Complex.zero_re,mul_zero,if_neg (by simp [hij]),mul_zero]
lemma q3f{U:Set (k2 n)}(hU:kl U)(h0:(0:k2 n)∈U){h:k2 n->k0}(hs:k9 h U)(a b c:Fin n):(2⁻¹:k1)*(fderiv k0 (λ y=>qk h y c b) 0 (axis (a,false))-I*fderiv k0 (λ y=>qk h y c b) 0 (axis (a,true))) =(2⁻¹:k1)*(fderiv k0 (λ y=>qk h y c a) 0 (axis (b,false))-I*fderiv k0 (λ y=>qk h y c a) 0 (axis (b,true))):=by
 have h7:=((jX hU).mp hs).2;have hb:=((jX hU).mp h7).2
 have f:∀ u v w:k2 n,
   fderiv k0 (fderiv k0 (fderiv k0 h)) 0 u v w=fderiv k0 (fderiv k0 (fderiv k0 h)) 0 v u w:=by
  intro u v w
  have h:=((h7.contDiffAt (hU.mem_nhds h0)).isSymmSndFDerivAt (by simp;decide)).eq u v
  exact mw (λ L:k2 n →L[k0] k0=>L w) h
 have x:ka (fderiv k0 (fderiv k0 h)) 0:=(hb.contDiffAt (hU.mem_nhds h0)).differentiableAt (by decide)
 have o (p' q':k2 n):HasFDerivAt (λ y=>fderiv k0 (fderiv k0 h) y p' q')
   (((fderiv k0 (fderiv k0 (fderiv k0 h)) 0).flip p').flip q') (0:k2 n):=by
  have h1:=x.hasFDerivAt.clm_apply (wP p' (0:k2 n));have h2:=h1.clm_apply (wP q' (0:k2 n))
  have heq:((fderiv k0 (fderiv k0 h) 0 p').comp (0:k2 n →L[k0] k2 n) +((fderiv k0 (fderiv k0 h) 0).comp (0:k2 n →L[k0] k2 n) +(fderiv k0 (fderiv k0 (fderiv k0 h)) 0).flip p').flip q') =((fderiv k0 (fderiv k0 (fderiv k0 h)) 0).flip p').flip q':=by ext u;simp
  rwa[heq] at h2
 have d:∀ u v w:k2 n,
   fderiv k0 (fderiv k0 (fderiv k0 h)) 0 u v w=fderiv k0 (fderiv k0 (fderiv k0 h)) 0 u w v:=by
  intro u v w
  have ha:(λ y=>fderiv k0 (fderiv k0 h) y v w) =ᶠ[nhds 0]
    λ y=>fderiv k0 (fderiv k0 h) y w v:=by
   filter_upwards [hU.mem_nhds h0] with y hy
   exact ((hs.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp;decide)).eq v w
  have hf (p q:k2 n):fderiv k0 (λ y=>fderiv k0 (fderiv k0 h) y p q) 0 u =fderiv k0 (fderiv k0 (fderiv k0 h)) 0 u p q:=mw (λ L:k2 n →L[k0] k0=>L u) (o p q).fderiv;rw[<- hf v w,<- hf w v,ha.fderiv_eq]
 have i (p q w:k2 n):fderiv k0 (λ y=>metric h y p q) 0 w =(fderiv k0 (fderiv k0 (fderiv k0 h)) 0 w p q +
     fderiv k0 (fderiv k0 (fderiv k0 h)) 0 w (I•p) (I•q))/2:=by
  have r:=(((o p q).fun_add (o (I•p) (I•q))).mul_const (2⁻¹:k0)).fderiv
  have heq:(λ y=>metric h y p q)=λ y=> (fderiv k0 (fderiv k0 h) y p q+fderiv k0 (fderiv k0 h) y (I•p) (I•q))*2⁻¹:=funext λ y=>by unfold metric;ring
  rw[heq,mW];have h1:=mw (λ L:k2 n →L[k0] k0=>L w) r;change fderiv k0 (λ y=>(fderiv k0 (fderiv k0 h) y p q+fderiv k0 (fderiv k0 h) y (I•p) (I•q))*2⁻¹) 0 w=_;rw[h1];simp only[pN,add_apply,wX,jn];ring
 have l (j k:Fin n)(w:k2 n):fderiv k0 (λ y=>qk h y j k) 0 w =(2⁻¹:k1)*((fderiv k0 (λ y=>metric h y (axis (j,false)) (axis (k,false))) 0 w:k1) -
     I*(fderiv k0 (λ y=>metric h y (axis (j,false)) (axis (k,true))) 0 w:k1)):=by
  have h3 (p q:k3 n):ka (λ y=>metric h y (axis p) (axis q)) 0:=((qu hU hs p q).contDiffAt (hU.mem_nhds h0)).differentiableAt (by decide)
  have h9:=ke (0:k2 n) (h3 (j,false) (k,false)).hasFDerivAt;have h8:=ke (0:k2 n) (h3 (j,false) (k,true)).hasFDerivAt;have r:=((h9.fun_sub (h8.const_mul I)).const_mul (2⁻¹:k1)).fderiv;exact mw (λ L:k2 n →L[k0] k1=>L w) r
 have hd (j:Fin n):I•axis (j,false)=axis (j,true):=by have:=q0R (n:=n) (j,false);simpa[qt,qm] using this
 have hc (j:Fin n):I•axis (j,true)=(-1:k0)•axis (j,false):=by have:=q0R (n:=n) (j,true);simpa[qt,qm] using this
 have t (u v w:k2 n):fderiv k0 (fderiv k0 (fderiv k0 h)) 0 u v ((-1:k0)•w) =
    - fderiv k0 (fderiv k0 (fderiv k0 h)) 0 u v w:=by
  rw[mn,neg_one_smul]
 rw[l c b,l c b,l c a,l c a,i,i,i,i,i,i,i,i];simp only[hd,hc,t];rw[f (axis (b,false)) (axis (c,false)) (axis (a,false)),d (axis (c,false)) (axis (b,false)) (axis (a,false)),f (axis (c,false)) (axis (a,false)) (axis (b,false)),d (axis (a,false)) (axis (c,false)) (axis (b,false)),f (axis (b,false)) (axis (c,true)) (axis (a,true)),d (axis (c,true)) (axis (b,false)) (axis (a,true)),f (axis (c,true)) (axis (a,true)) (axis (b,false)),d (axis (a,true)) (axis (c,true)) (axis (b,false)),f (axis (b,true)) (axis (c,false)) (axis (a,false)),d (axis (c,false)) (axis (b,true)) (axis (a,false)),f (axis (c,false)) (axis (a,false)) (axis (b,true)),d (axis (a,false)) (axis (c,false)) (axis (b,true)),f (axis (b,true)) (axis (c,true)) (axis (a,true)),d (axis (c,true)) (axis (b,true)) (axis (a,true)),f (axis (c,true)) (axis (a,true)) (axis (b,true)),d (axis (a,true)) (axis (c,true)) (axis (b,true)),f (axis (b,false)) (axis (c,false)) (axis (a,true)),d (axis (c,false)) (axis (b,false)) (axis (a,true)),f (axis (c,false)) (axis (a,true)) (axis (b,false)),d (axis (a,true)) (axis (c,false)) (axis (b,false)),f (axis (b,false)) (axis (c,true)) (axis (a,false)),d (axis (c,true)) (axis (b,false)) (axis (a,false)),f (axis (c,true)) (axis (a,false)) (axis (b,false)),d (axis (a,false)) (axis (c,true)) (axis (b,false)),f (axis (b,true)) (axis (c,false)) (axis (a,true)),d (axis (c,false)) (axis (b,true)) (axis (a,true)),f (axis (c,false)) (axis (a,true)) (axis (b,true)),d (axis (a,true)) (axis (c,false)) (axis (b,true)),f (axis (b,true)) (axis (c,true)) (axis (a,false)),d (axis (c,true)) (axis (b,true)) (axis (a,false)),f (axis (c,true)) (axis (a,false)) (axis (b,true)),d (axis (a,false)) (axis (c,true)) (axis (b,true))];push_cast;ring_nf;simp [Complex.I_sq];ring
lemma q2A{U:Set (k2 n)}(hU:kl U)(hl:(0:k2 n)∈U){h:k2 n->k0}(hs:k9 h U)(hT:gram h 0=(2:k0)•1):∃ F:k2 n->k2 n,F 0=0/\(∀ z,DifferentiableAt k1 F z)/\ContDiff k0 ∞ F/\fderiv k1 F 0=ContinuousLinearMap.id k1 (k2 n)/\gram (h∘F) 0=(2:k0)•1/\∀ r s:k3 n,fderiv k0 (λ z=>gram (h∘F) z r s) 0=0:=by
 let coeff (a b c:Fin n):k1:=(2⁻¹:k1)*(fderiv k0 (λ y=>qk h y c b) 0 (axis (a,false)) -
    I*fderiv k0 (λ y=>qk h y c b) 0 (axis (a,true)))
 have hi (j k:Fin n):k9 (λ y=>qk h y j k) U:=by unfold qk;have hm:=qu hU hs;exact m7.mul ((kb (hm (j,false) (k,false))).sub (m7.mul (kb (hm (j,false) (k,true)))))
 have h7 (a b c:Fin n):coeff a b c=coeff b a c:=q3f hU hl hs a b c
 let F:k2 n->k2 n:=λ z c=>
   z c-(2⁻¹:k1)*∑ a:Fin n,∑ b:Fin n,coeff a b c*z a*z b
 have hj:F 0=0:=by funext c;simp [F]
 let J2 (z:k2 n):Matrix (Fin n) (Fin n) k1:=λ c b=>(if c=b then 1 else 0)-∑ a:Fin n,coeff a b c*z a
 have h0 (z:k2 n):HasFDerivAt F ((toLin' (J2 z)).toContinuousLinearMap) z:=by
   have hQ (c:Fin n):HasFDerivAt (λ w:k2 n=>F w c) ((proj (R:=k1) (φ:=λ _:Fin n=>k1) c).comp
        ((toLin' (J2 z)).toContinuousLinearMap)) z:=by
    have h1:HasFDerivAt (λ w:k2 n=>w c) (proj (R:=k1) (φ:=λ _:Fin n=>k1) c) z:=(proj (R:=k1) (φ:=λ _:Fin n=>k1) c).hasFDerivAt
    have h2:HasFDerivAt (λ w:k2 n=>∑ a:Fin n,∑ b:Fin n,coeff a b c*w a*w b) (∑ a:Fin n,∑ b:Fin n,((coeff a b c*z b)•proj (R:=k1) (φ:=λ _:Fin n=>k1) a +
          (coeff a b c*z a)•proj (R:=k1) (φ:=λ _:Fin n=>k1) b)) z:=by
      refine HasFDerivAt.fun_sum λ a _=>HasFDerivAt.fun_sum λ b _=>?_
      have ha:HasFDerivAt (λ w:k2 n=>coeff a b c*w a) (coeff a b c•proj (R:=k1) (φ:=λ _:Fin n=>k1) a) z:=((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).hasFDerivAt).const_mul (coeff a b c);have hb:HasFDerivAt (λ w:k2 n=>w b) (proj (R:=k1) (φ:=λ _:Fin n=>k1) b) z:=(proj (R:=k1) (φ:=λ _:Fin n=>k1) b).hasFDerivAt;have hZ:=ha.fun_mul hb
      have hO:(coeff a b c*z a)•proj (R:=k1) (φ:=λ _:Fin n=>k1) b +z b•(coeff a b c•proj (R:=k1) (φ:=λ _:Fin n=>k1) a) =(coeff a b c*z b)•proj (R:=k1) (φ:=λ _:Fin n=>k1) a +
          (coeff a b c*z a)•proj (R:=k1) (φ:=λ _:Fin n=>k1) b:=by
        apply my;intro u
        simp only[add_apply,pN,k0b,jn];ring
      rwa[hO] at hZ
    have hW:=h1.fun_sub (h2.const_mul (2⁻¹:k1))
    have hP:proj (R:=k1) (φ:=λ _:Fin n=>k1) c-(2⁻¹:k1)•(∑ a:Fin n,∑ b:Fin n,((coeff a b c*z b)•proj (R:=k1) (φ:=λ _:Fin n=>k1) a +(coeff a b c*z a)•proj (R:=k1) (φ:=λ _:Fin n=>k1) b)) =(proj (R:=k1) (φ:=λ _:Fin n=>k1) c).comp
          ((toLin' (J2 z)).toContinuousLinearMap):=by
      apply my;intro u
      symm
      change ((J2 z).mulVec u) c=_;simp only[J2,mulVec,dotProduct,sub_apply,k0b,pN,pO,add_apply,jn,wr,wl,w7,w9,kF,wv,kM,↓reduceIte,kE];congr 1
      have hK:∑ a:Fin n,∑ b:Fin n,coeff a b c*z b*u a =
          ∑ a:Fin n,∑ b:Fin n,coeff a b c*z a*u b:=by
        rw[kH]
        refine kn rfl λ a _=>kn rfl λ b _=>by rw[h7 b a c]
      rw[hK,<- two_mul,<- mZ,mS (by norm_num:(2:k1)≠0),w7]
      simp_rw[kC];rw[kH]
    rwa[hP] at hW
   have x4:=hasFDerivAt_pi.mpr hQ
   have hN:ContinuousLinearMap.pi (λ c:Fin n=> (proj (R:=k1) (φ:=λ _:Fin n=>k1) c).comp ((toLin' (J2 z)).toContinuousLinearMap)) =
      (toLin' (J2 z)).toContinuousLinearMap:=by
    apply my;intro u;funext c;rfl
   rwa[hN] at x4
 have f:∀ z,DifferentiableAt k1 F z:=λ z=>(h0 z).differentiableAt
 have d:ContDiff k0 ∞ F:=by
   refine contDiff_pi.mpr λ c=>?_
   have hp (a:Fin n):ContDiff k0 ∞ (λ w:k2 n=>w a):=((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0).contDiff;exact (hp c).sub (m5.mul (ContDiff.sum λ a _=>ContDiff.sum λ b _=> (m5.mul (hp a)).mul (hp b)))
 have h9:fderiv k1 F 0=ContinuousLinearMap.id k1 (k2 n):=by rw[(h0 0).fderiv];apply my;intro u;funext c;change ((J2 0).mulVec u) c=u c;simp [J2,mulVec,dotProduct]
 have xh:qk h 0=1:=by
   ext j k;unfold qk
   have xa:metric h 0 (axis (j,false)) (axis (k,false))=if j=k then 2 else 0:=by
    simpa[gram,Matrix.smul_apply,po] using
      congrFun (congrFun hT (j,false)) (k,false)
   have x9:metric h 0 (axis (j,false)) (axis (k,true))=0:=by
    simpa[gram,Matrix.smul_apply,po] using
      congrFun (congrFun hT (j,false)) (k,true)
   rw[xa,x9];simp only[po,j9,wa,w3];split_ifs <;> norm_num
 have hS:gram (h∘F) 0=(2:k0)•1:=by ext r s;change metric (h∘F) 0 (axis r) (axis s)=_;rw[vI d.contDiffAt (ko f) (hj.symm ▸ hs.contDiffAt (hU.mem_nhds hl)) EventuallyEq.rfl,hj,(f 0).fderiv_restrictScalars k0,h9];exact congrFun (congrFun hT r) s
 have ho:∀ᶠ z in nhds (0:k2 n),∀ c b:Fin n,qk (h∘F) z c b =
      ∑ p:Fin n,∑ q:Fin n,star (J2 z p c)*qk h (F z) p q*J2 z q b:=by
   have hD:∀ᶠ z in nhds (0:k2 n),F z∈U:=(d.continuous.continuousAt.preimage_mem_nhds (hj.symm ▸ hU.mem_nhds hl));filter_upwards [hD] with z hz c b
   have hY:ContDiffAt k0 ∞ h (F z):=hs.contDiffAt (hU.mem_nhds hz)
   have hA (u v:k2 n):metric (h∘F) z u v =
      2*(star ((J2 z).mulVec u) ⬝ᵥ (qk h (F z)).mulVec ((J2 z).mulVec v)).re:=by
    rw[vI d.contDiffAt (ko f) hY EventuallyEq.rfl,(f z).fderiv_restrictScalars k0,(h0 z).fderiv,q18 hY];rfl
   have h6 (j:Fin n)(bl:Bool):
      ((J2 z).mulVec (axis (j,bl)))=(if bl then I else 1)•λ p=>J2 z p j:=by
    funext p;simp only[mulVec,dotProduct,mE,jn,axis];rw[kJ j]
    . simp [mul_comm]
    . intro k _ hk;simp [hk]
    . intro hm;exact (hm (kM j)).elim
   let S:k1:=∑ p:Fin n,∑ q:Fin n,star (J2 z p c)*qk h (F z) p q*J2 z q b
   have x3:metric (h∘F) z (axis (c,false)) (axis (b,false))=2*S.re:=by
    rw[hA,h6 c false,h6 b false];simp only[Bool.false_eq_true,↓reduceIte,jr,dotProduct,mulVec,mF,kB,Complex.re_sum,S]
    refine kn rfl λ p _=>kn rfl λ q _=>by rw[mZ]
   have x8:metric (h∘F) z (axis (c,false)) (axis (b,true))=- 2*S.im:=by
    rw[hA,h6 c false,h6 b true];simp only[Bool.false_eq_true,↓reduceIte,jr,dotProduct,mulVec,mF,mE,jn,kB,Complex.re_sum]
    have xg:(∑ p:Fin n,∑ q:Fin n,
        (star (J2 z p c)*(qk h (F z) p q*(I*J2 z q b))).re)=- S.im:=by
      have hL:∑ p:Fin n,∑ q:Fin n,
          star (J2 z p c)*(qk h (F z) p q*(I*J2 z q b))=I*S:=by
        simp only[S,kB]
        refine kn rfl λ p _=>kn rfl λ q _=>by ring
      have hv:(∑ p:Fin n,∑ q:Fin n,(star (J2 z p c)*(qk h (F z) p q*(I*J2 z q b))).re) =(∑ p:Fin n,∑ q:Fin n,
           star (J2 z p c)*(qk h (F z) p q*(I*J2 z q b))).re:=by
        simp only[Complex.re_sum]
      rw[hv,hL,pE,Complex.I_re,Complex.I_im];ring
    have h2:∑ p:Fin n,∑ q:Fin n,2*(star (J2 z p c)*(qk h (F z) p q*(I*J2 z q b))).re =2*∑ p:Fin n,∑ q:Fin n,
          (star (J2 z p c)*(qk h (F z) p q*(I*J2 z q b))).re:=by
      rw[kB];refine kn rfl λ p _=>by rw[kB]
    rw[h2,xg];ring
   change (2⁻¹:k1)*((metric (h∘F) z (axis (c,false)) (axis (b,false)):k1)-I*(metric (h∘F) z (axis (c,false)) (axis (b,true)):k1))=S;rw[x3,x8];apply Complex.ext <;> simp
 have hf (c b:Fin n):fderiv k0 (λ z=>qk (h∘F) z c b) 0=0:=by
   have hD:(λ z=>qk (h∘F) z c b) =ᶠ[nhds 0] λ z=>∑ p:Fin n,∑ q:Fin n,star (J2 z p c)*qk h (F z) p q*J2 z q b:=ho.mono λ z hz=>hz c b;rw[hD.fderiv_eq]
   have h8 (p q:Fin n):HasFDerivAt (λ z=>J2 z p q)
      (- ∑ a:Fin n,coeff a q p•((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0)) 0:=by
    have hX:HasFDerivAt (λ z:k2 n=>∑ a:Fin n,coeff a q p*z a)
        (∑ a:Fin n,coeff a q p•((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0)) 0:=by
      refine HasFDerivAt.fun_sum λ a _=>?_
      have x5:HasFDerivAt (λ z:k2 n=>z a) ((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0) (0:k2 n):=((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0).hasFDerivAt;simpa using x5.const_mul (coeff a q p)
    simpa[J2] using (wP (if p=q then (1:k1) else 0) (0:k2 n)).fun_sub hX
   have o (p q:Fin n):HasFDerivAt (λ z=>star (J2 z p q)) (k7.toContinuousLinearMap.comp (- ∑ a:Fin n,coeff a q p•((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0))) 0:=k7.toContinuousLinearMap.hasFDerivAt.comp (0:k2 n) (h8 p q)
   have hn (p q:Fin n):HasFDerivAt (λ z=>qk h (F z) p q)
      (fderiv k0 (λ y=>qk h y p q) 0) 0:=by
    have h1:HasFDerivAt (λ y=>qk h y p q)
        (fderiv k0 (λ y=>qk h y p q) 0) (F 0):=by
      rw[hj]
      exact (((hi p q).contDiffAt (hU.mem_nhds hl)).differentiableAt (by decide)).hasFDerivAt
    have h2:HasFDerivAt F (ContinuousLinearMap.id k0 (k2 n)) 0:=by
      have:=(h0 0).restrictScalars k0
      have heq:((toLin' (J2 0)).toContinuousLinearMap).restrictScalars k0 =
          ContinuousLinearMap.id k0 (k2 n):=by
        rw[<- (h0 0).fderiv,h9];rfl
      rwa[heq] at this
    have hc:=h1.comp (0:k2 n) h2;rwa[pF] at hc
   have hr (p q:Fin n):fderiv k0 (λ z=>star (J2 z p c)*qk h (F z) p q*J2 z q b) 0 =(if p=c then (1:k1) else 0)•(if p=q then (1:k1) else 0)•(- ∑ a:Fin n,coeff a b q•((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0)) +(if q=b then (1:k1) else 0)•((if p=c then (1:k1) else 0)•fderiv k0 (λ y=>qk h y p q) 0 +(if p=q then (1:k1) else 0)•k7.toContinuousLinearMap.comp
            (- ∑ a:Fin n,coeff a c p•((proj (R:=k1) (φ:=λ _:Fin n=>k1) a).restrictScalars k0))):=by
    have x7:=(o p c).fun_mul (hn p q);have x6:=x7.fun_mul (h8 q b);rw[x6.fderiv]
    have xf (x y:Fin n):J2 0 x y=if x=y then 1 else 0:=by simp [J2]
    have hH0' (x y:Fin n):qk h (F 0) x y=if x=y then 1 else 0:=by rw[hj,xh,po]
    have x2:star (if p=c then (1:k1) else 0)=if p=c then (1:k1) else 0:=by split_ifs <;> simp
    apply my;intro w
    simp only[xf,hH0',x2,add_apply,pN,mx,neg_apply,pO,jn];ring
   have t:∀ p q:Fin n,ka (λ z=>star (J2 z p c)*qk h (F z) p q*J2 z q b) 0:=λ p q=>(((o p c).fun_mul (hn p q)).fun_mul (h8 q b)).differentiableAt;rw[qY Finset.univ _ λ p _=>DifferentiableAt.fun_sum λ q _=>t p q];apply my;intro w;rw[zero_apply,pO]
   have ht:∑ p:Fin n,(fderiv k0 (λ z=>∑ q:Fin n,star (J2 z p c)*qk h (F z) p q*J2 z q b) 0) w =fderiv k0 (λ y=>qk h y c b) 0 w-∑ a:Fin n,coeff a b c*w a -
        ∑ a:Fin n,star (coeff a c b)*star (w a):=by
    have x0 (p:Fin n):(fderiv k0 (λ z=>∑ q:Fin n,star (J2 z p c)*qk h (F z) p q*J2 z q b) 0) w =∑ q:Fin n,((if p=c then (1:k1) else 0)*(if p=q then (1:k1) else 0) *(- ∑ a:Fin n,coeff a b q*w a) +(if q=b then (1:k1) else 0)*(if p=c then (1:k1) else 0) *fderiv k0 (λ y=>qk h y p q) 0 w +(if q=b then (1:k1) else 0)*(if p=q then (1:k1) else 0) *
           (- ∑ a:Fin n,star (coeff a c p)*star (w a))):=by
      rw[qY Finset.univ _ λ q _=>t p q,pO];refine kn rfl λ q _=>?_
      rw[hr p q];simp only[add_apply,pN,neg_apply,pO,mx,k0b,ContinuousLinearMap.coe_restrictScalars',jn,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,ms,mq,mr,<- j3];ring
    simp_rw[x0,kE]
    have xe:∑ p:Fin n,∑ q:Fin n,(if p=c then (1:k1) else 0)*(if p=q then (1:k1) else 0) *
          (- ∑ a:Fin n,coeff a b q*w a)=- ∑ a:Fin n,coeff a b c*w a:=by
      rw[kJ c]
      . rw[kJ c]
        . simp
        . intro q _ hq;simp [Ne.symm hq]
        . intro hm;exact (hm (kM c)).elim
      . intro p _ hp;exact Finset.sum_eq_zero λ q _=>by simp [hp]
      . intro hm;exact (hm (kM c)).elim
    have xd:∑ p:Fin n,∑ q:Fin n,(if q=b then (1:k1) else 0)*(if p=c then (1:k1) else 0) *fderiv k0 (λ y=>qk h y p q) 0 w =
        fderiv k0 (λ y=>qk h y c b) 0 w:=by
      rw[kJ c]
      . rw[kJ b]
        . simp
        . intro q _ hq;simp [hq]
        . intro hm;exact (hm (kM b)).elim
      . intro p _ hp;exact Finset.sum_eq_zero λ q _=>by simp [hp]
      . intro hm;exact (hm (kM c)).elim
    have xc:∑ p:Fin n,∑ q:Fin n,(if q=b then (1:k1) else 0)*(if p=q then (1:k1) else 0) *(- ∑ a:Fin n,star (coeff a c p)*star (w a)) =
        - ∑ a:Fin n,star (coeff a c b)*star (w a):=by
      rw[kH,kJ b]
      . rw[kJ b]
        . simp
        . intro p _ hp;simp [hp]
        . intro hm;exact (hm (kM b)).elim
      . intro q _ hq;exact Finset.sum_eq_zero λ p _=>by simp [hq]
      . intro hm;exact (hm (kM b)).elim
    rw[xe,xd,xc];ring
   rw[ht]
   have h5 (a:Fin n):star (coeff a c b)=(2⁻¹:k1) *(fderiv k0 (λ y=>qk h y c b) 0 (axis (a,false)) +
          I*fderiv k0 (λ y=>qk h y c b) 0 (axis (a,true))):=by
    have hM:(λ y=>star (qk h y b c)) =ᶠ[nhds 0] λ y=>qk h y c b:=by
      filter_upwards [hU.mem_nhds hl] with y hy
      have hh:=vX (hs.contDiffAt (hU.mem_nhds hy));exact congrFun (congrFun hh.eq c) b
    have hC (u:k2 n):star (fderiv k0 (λ y=>qk h y b c) 0 u) =
        fderiv k0 (λ y=>qk h y c b) 0 u:=by
      have hd:=((hi b c).contDiffAt (hU.mem_nhds hl)).differentiableAt (by decide)
      have h1:=(k7.toContinuousLinearMap.hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv;have h2:=mw (λ L:k2 n →L[k0] k1=>L u) h1;change star (fderiv k0 (λ y=>qk h y b c) 0 u)=_;rw[<- show fderiv k0 (λ y=>star (qk h y b c)) 0 u =star (fderiv k0 (λ y=>qk h y b c) 0 u) from h2,hM.fderiv_eq]
    dsimp only[coeff]
    rw[mg,star_sub,mg,
      show star (2⁻¹:k1)=2⁻¹ by rw[j3,mu,map_ofNat],
      show star I=-I by simp,hC,hC]
    ring
   have hI:fderiv k0 (λ y=>qk h y c b) 0 w =∑ a:Fin n,((w a).re:k1)*fderiv k0 (λ y=>qk h y c b) 0 (axis (a,false)) +
      ∑ a:Fin n,((w a).im:k1)*fderiv k0 (λ y=>qk h y c b) 0 (axis (a,true)):=by
    conv_lhs=>rw[<- qD w]
    simp only[zM,kS,Fintype.sum_bool,kE,qo,Bool.false_eq_true,↓reduceIte];rw[ml,mq,mq,w1]
    congr 1 <;> refine kn rfl λ a _=>by rw[mn,jg]
   rw[hI]
   have hR:∑ a:Fin n,coeff a b c*w a+∑ a:Fin n,star (coeff a c b)*star (w a) =∑ a:Fin n,((w a).re:k1)*fderiv k0 (λ y=>qk h y c b) 0 (axis (a,false)) +
      ∑ a:Fin n,((w a).im:k1)*fderiv k0 (λ y=>qk h y c b) 0 (axis (a,true)):=by
    rw[<- kE,<- kE];refine kn rfl λ a _=>?_
    rw[h5 a];dsimp only[coeff];have x1:w a=((w a).re:k1)+((w a).im:k1)*I:=(p2 (w a)).symm
    have hV:star (w a)=((w a).re:k1)-((w a).im:k1)*I:=by apply Complex.ext <;> simp
    rw[hV];conv_lhs=>rw[x1]
    ring_nf;simp [Complex.I_sq];ring
   linear_combination-hR
 refine ⟨F,hj,f,d,h9,hS,λ⟨j,b1⟩ ⟨k,b2⟩=>?_⟩
 have i (p q:Fin n):ka (λ z=>qk (h∘F) z p q) 0:=by
   have hD:=ho.mono λ z hz=>hz p q
   have hw:ContDiffAt k0 ∞ (λ z=>qk (h∘F) z p q) 0:=by
    refine (ContDiffAt.sum λ a _=>ContDiffAt.sum λ b _=>?_).congr_of_eventuallyEq hD
    have hG (x y:Fin n):ContDiffAt k0 ∞ (λ z=>J2 z x y) 0:=by unfold J2;refine contDiffAt_const.sub (ContDiffAt.sum λ l _=> contDiffAt_const.mul ((proj (R:=k1) (φ:=λ _:Fin n=>k1) l).restrictScalars k0).contDiff.contDiffAt)
    exact ((k7.toContinuousLinearMap.contDiff.contDiffAt.comp 0 (hG a p)).mul (((hi a b).contDiffAt (hU.mem_nhds (hj.symm ▸ hl))).comp 0 d.contDiffAt)).mul (hG b q)
   exact hw.differentiableAt (by decide)
 have hE (p q:Fin n):ka (λ z=>(qk (h∘F) z p q).re) 0:=Complex.reCLM.differentiableAt.comp 0 (i p q);have hF (p q:Fin n):ka (λ z=>(qk (h∘F) z p q).im) 0:=Complex.imCLM.differentiableAt.comp 0 (i p q)
 have hx (p q:Fin n):fderiv k0 (λ z=>(qk (h∘F) z p q).re) 0=0:=by have h1:=(Complex.reCLM.hasFDerivAt.comp 0 (i p q).hasFDerivAt).fderiv;change fderiv k0 (Complex.reCLM∘λ z=>qk (h∘F) z p q) 0=0;rw[h1,hf p q,pA]
 have hB (p q:Fin n):fderiv k0 (λ z=>(qk (h∘F) z p q).im) 0=0:=by have h1:=(Complex.imCLM.hasFDerivAt.comp 0 (i p q).hasFDerivAt).fderiv;change fderiv k0 (Complex.imCLM∘λ z=>qk (h∘F) z p q) 0=0;rw[h1,hf p q,pA]
 have h3 (p q:Fin n):(λ z=>gram (h∘F) z (p,false) (q,false)) =
    λ z=>2*(qk (h∘F) z p q).re:=by
   funext z;unfold gram qk;simp
 have h4 (p q:Fin n):(λ z=>gram (h∘F) z (p,false) (q,true)) =
    λ z=>(-2:k0)*(qk (h∘F) z p q).im:=by
   funext z;unfold gram qk;simp
 cases b1 <;> cases b2
 . rw[h3 j k,fderiv_const_mul (hE j k),hx j k,jp]
 . rw[h4 j k,fderiv_const_mul (hF j k),hB j k,jp]
 . have he:(λ z=>gram (h∘F) z (j,true) (k,false)) =
      λ z=>2*(qk (h∘F) z j k).im:=by
    funext z;have h1:=q0y (h∘F) z (j,false) (k,true);simp [qt,qm] at h1;have h2:=congrFun (h4 j k) z;linarith
   rw[he,fderiv_const_mul (hF j k),hB j k,jp]
 . have he:(λ z=>gram (h∘F) z (j,true) (k,true)) =
      λ z=>2*(qk (h∘F) z j k).re:=by
    funext z;have h1:=q0y (h∘F) z (j,false) (k,false);simp [qt,qm] at h1;have h2:=congrFun (h3 j k) z;linarith
   rw[he,fderiv_const_mul (hE j k),hx j k,jp]
lemma q2a{U:Set (k2 n)}(hU:kl U){f:k2 n}(q:f∈U){h:k2 n->k0}(hs:k9 h U)(hg:∀ x∈U,(gram h x).PosDef):∃ (F:k2 n->k2 n) (L:k2 n ≃L[k0] k2 n),F 0=f/\(∀ z,DifferentiableAt k1 F z)/\ContDiff k0 ∞ F/\HasStrictFDerivAt F (L:k2 n →L[k0] k2 n) 0/\gram (h∘F) 0=(2:k0)•1/\∀ r s:k3 n,fderiv k0 (λ z=>gram (h∘F) z r s) 0=0:=by
 obtain ⟨A,p,hh⟩:=q24 (hs.contDiffAt (hU.mem_nhds q)) (hg f q);let c:k2 n->k2 n:=λ z=>f+A.mulVec z;let AL:k2 n →L[k1] k2 n:=(toLin' A).toContinuousLinearMap;let l:k2 n →L[k1] k2 n:=(toLin' A⁻¹).toContinuousLinearMap
 have h6:(AL.restrictScalars k0).comp (l.restrictScalars k0) =
    ContinuousLinearMap.id k0 (k2 n):=by
  apply my;intro u
  change A.mulVec (A⁻¹.mulVec u)=u;rw[pu,p9 A p,one_mulVec]
 have h5:(l.restrictScalars k0).comp (AL.restrictScalars k0) =
    ContinuousLinearMap.id k0 (k2 n):=by
  apply my;intro u
  change A⁻¹.mulVec (A.mulVec u)=u;rw[pu,pB A p,one_mulVec]
 let L:k2 n ≃L[k0] k2 n:={
    toFun:=AL.restrictScalars k0
    invFun:=l.restrictScalars k0
    map_add':=ml _
    map_smul':=mn _
    left_inv:=λ u=>mw (λ T:k2 n →L[k0] k2 n=>T u) h5
    right_inv:=λ u=>mw (λ T:k2 n →L[k0] k2 n=>T u) h6
    continuous_toFun:=(AL.restrictScalars k0).continuous
    continuous_invFun:=(l.restrictScalars k0).continuous }
 have t (z:k2 n):HasFDerivAt c AL z:=by have h:=(wP f z).fun_add AL.hasFDerivAt;rwa[w6] at h
 have a:ContDiff k0 ∞ c:=m5.add (AL.restrictScalars k0).contDiff;let v:Set (k2 n):=c ⁻¹' U;have ha:kl v:=hU.preimage a.continuous
 have h8:(0:k2 n)∈v:=by simpa[v,c] using q
 have h9:k9 (h∘c) v:=hs.comp a.contDiffOn (Set.mapsTo_preimage c U);obtain ⟨h3,hd,i,o,h1,hb,h4⟩:=q2A ha h8 h9 hh;let F:k2 n->k2 n:=c∘h3
 have hi:F 0=f:=by simp [F,c,hd]
 have h0:∀ z,DifferentiableAt k1 F z:=λ z=>(t (h3 z)).differentiableAt.comp z (i z);have d:ContDiff k0 ∞ F:=a.comp o
 have h7:HasFDerivAt F (L:k2 n →L[k0] k2 n) 0:=by have hc:=((t (h3 0)).comp 0 (i 0).hasFDerivAt);rw[h1,pF] at hc;exact hc.restrictScalars k0
 have y:HasStrictFDerivAt F (L:k2 n →L[k0] k2 n) 0:=by
  have hf:=(d.contDiffAt (x:=(0:k2 n))).hasStrictFDerivAt (by decide)
  rwa[h7.fderiv] at hf
 exact ⟨F,L,hi,h0,d,y,hb,h4⟩
lemma q31{F:k2 n->k2 n}{x:k2 n}(d:ContDiffAt k0 ∞ F x)(h:∀ᶠ y in nhds x,DifferentiableAt k1 F y){a:k5 n k}(c:ka a (F x)):zg (zp F a) x=zp F (zg a) x:=by
 have f:=extDeriv_pullback c d (by simp;decide)
 have i:=q32 d h c;change extDeriv (λ y=>(a (F y)).compContinuousLinearMap (fderiv k0 F y)) x-qJ (zp F a) x =zp F (zg a) x;rw[f,i];ext v;rfl
lemma q1t(a:qi n k):q1 (λ i=>a (axis∘i))=a:=by
 let u:=q1 (λ i=>a (axis∘i))-a
 have p:∑ j:Fin k->k3 n,u (axis∘j)*star (u (axis∘j))=0:=by
  have c (j:Fin k->k3 n):u (axis∘j)*star (u (axis∘j)) =q1 (λ i=>a (axis∘i)) (axis∘j)*star (u (axis∘j)) -
     a (axis∘j)*star (u (axis∘j)):=by
   change (q1 (λ i=>a (axis∘i)) (axis∘j)-a (axis∘j)) *star (u (axis∘j))=_;ring
  simp_rw[c,kF,vg,w2]
 have l:∑ j:Fin k->k3 n,‖u (axis∘j)‖^2=0:=by
  have:=mw Complex.re p
  rw[Complex.re_sum,Complex.zero_re] at this;refine Eq.trans ?_ this
  refine kn rfl λ j _=>?_
  rw[j3,Complex.mul_conj,pQ,Complex.normSq_eq_norm_sq]
 have d:u=0:=by
  by_contra hne;obtain ⟨j,q⟩:=q4a u hne
  have h:0 < ‖u (axis∘j)‖^2:=by positivity
  have o:‖u (axis∘j)‖^2<=∑ i:Fin k->k3 n,‖u (axis∘i)‖^2:=ww (f:=λ i=>‖u (axis∘i)‖^2) (λ i _=>jz _) (kM j);linarith
 exact sub_eq_zero.mp d
lemma q0T(F:k2 n->k2 n)(a:k5 n k)(z:k2 n):zp F a z=(k.factorial:k1)⁻¹•∑ i:Fin k->k3 n,(∑ j:Fin k->k3 n,(∏ l:Fin k,(qo (fderiv k0 F z (axis (i l))) (j l):k1)) *a (F z) (axis∘j))•qA k i:=by
 rw[<- q1t (zp F a z)];unfold q1;congr 1;refine kn rfl λ i _=>?_
 congr 1;have c:=congrFun (q2E (a:=zp F a z) (b:=a (F z)) (A:=fderiv k0 F z) (λ _=>rfl)) i;simpa[coeff,mulVec,dotProduct,q07,q02,q3h,ja] using c
lemma vf(r:k3 n):ContDiff k0 ∞ (λ v:k2 n=>qo v r):=((zw n).toContinuousLinearMap |> λ L=> (proj (R:=k0) r).comp L).contDiff
lemma q1V{U V:Set (k2 n)}(r:kl V){F:k2 n->k2 n}(p:k9 F V)(d:MapsTo F V U){a:k5 n k}(q:k9 a U):k9 (zp F a) V:=by
 have heq:EqOn (zp F a) (λ z=>(k.factorial:k1)⁻¹•∑ i:Fin k->k3 n,(∑ j:Fin k->k3 n,(∏ l:Fin k,(qo (fderiv k0 F z (axis (i l))) (j l):k1)) *a (F z) (axis∘j))•qA k i) V:=λ z _=>q0T F a z;refine ContDiffOn.congr ?_ heq
 have h:k9 (fderiv k0 F) V:=((jX r).mp p).2;have o:k9 (a∘F) V:=q.comp p d;refine (m7 (c:=(k.factorial:k1)⁻¹)).smul (ContDiffOn.sum λ i _=>?_)
 refine (ContDiffOn.sum (f:=λ j z=> (∏ l:Fin k,(qo (fderiv k0 F z (axis (i l))) (j l):k1))*a (F z) (axis∘j)) λ j _=>?_).smul (m7 (c:=qA k i))
 refine (ze Finset.univ λ l _=>?_).mul ?_
 . exact kb
    ((vf (j l)).comp_contDiffOn (h.clm_apply m7))
 . exact (k8 k0 (k2 n) k1 (axis∘j)).contDiff.comp_contDiffOn o
lemma q3Z{U V:Set (k2 n)}(r:kl V){F:k2 n->k2 n}(p:k9 F V)(d:MapsTo F V U){a:k5 n k}(q:kj a U):kj (zp F a) V:=by
 have heq:EqOn (zp F a) (λ z=>(k.factorial:k1)⁻¹•∑ i:Fin k->k3 n,(∑ j:Fin k->k3 n,(∏ l:Fin k,(qo (fderiv k0 F z (axis (i l))) (j l):k1)) *a (F z) (axis∘j))•qA k i) V:=λ z _=>q0T F a z;refine ContinuousOn.congr ?_ heq
 have h:kj (fderiv k0 F) V:=((jX r).mp p).2.continuousOn;have o:kj (a∘F) V:=q.comp p.continuousOn d;refine (m4 (c:=(k.factorial:k1)⁻¹)).smul (pI (Finset.univ:Finset (Fin k->k3 n)) (f:=λ i z=>(∑ j:Fin k->k3 n,(∏ l:Fin k,(qo (fderiv k0 F z (axis (i l))) (j l):k1)) *a (F z) (axis∘j))•qA k i) λ i _=>?_)
 refine (pI (Finset.univ:Finset (Fin k->k3 n)) (f:=λ j z=>(∏ l:Fin k,(qo (fderiv k0 F z (axis (i l))) (j l):k1)) *a (F z) (axis∘j)) λ j _=>?_).smul (m4 (c:=qA k i))
 refine (pL Finset.univ λ l _=>?_).mul ?_
 . exact kc
    ((vf (j l)).continuous.comp_continuousOn (h.clm_apply m4))
 . exact (k8 k0 (k2 n) k1 (axis∘j)).continuous.comp_continuousOn o
lemma q3x{U V:Set (k2 n)}(t:kl U)(p:kl V){F:k2 n->k2 n}(hF:k9 F V)(c:∀ z∈V,DifferentiableAt k1 F z)(d:MapsTo F V U){h:k2 n->k0}(hs:k9 h U)(hg:∀ x∈U,(gram h x).PosDef)(h5:∀ z∈V,(gram (h∘F) z).PosDef){v:k5 n (k+1)}(hv:k9 v U){z:k2 n}(i:z∈V):q0e (h∘F) k (zp F v) z=zp F (q0e h k v) z:=by
 have q:F z∈U:=d i;have r (y:k2 n) (o:y∈V) (u w:k2 n) :metric (h∘F) y u w=metric h (F y) (fderiv k0 F y u) (fderiv k0 F y w):=vI (hF.contDiffAt (p.mem_nhds o)) (Filter.eventually_of_mem (p.mem_nhds o) c) (hs.contDiffAt (t.mem_nhds (d o))) EventuallyEq.rfl u w;have f (l:ℕ) (y:k2 n) (o:y∈V) (a:qi n (l+2)) :q8 (gram (h∘F) y) l (a.compContinuousLinearMap (fderiv k0 F y)) =(q8 (gram h (F y)) l a).compContinuousLinearMap (fderiv k0 F y):=(q1p (h5 y o) (hg (F y) (d o)) (λ u=>q1D (c y o) u) (r y o) a).symm;cases k with
 | zero=>
   change -I•q8 (gram (h∘F) z) 0 (zg (zp F v) z) =(-I•q8 (gram h (F z)) 0 (zg v (F z))).compContinuousLinearMap (fderiv k0 F z)
   rw[q31 (hF.contDiffAt (p.mem_nhds i)) (Filter.eventually_of_mem (p.mem_nhds i) c) ((hv.contDiffAt (t.mem_nhds q)).differentiableAt (by decide))]
   change -I•q8 (gram (h∘F) z) 0 ((zg v (F z)).compContinuousLinearMap (fderiv k0 F z))=_;rw[f 0 z i (zg v (F z))];ext w;rfl
 | succ m=>
   change -I•(q8 (gram (h∘F) z) (m+1) (zg (zp F v) z)-zg (λ y=>q8 (gram (h∘F) y) m (zp F v y)) z) =(-I•(q8 (gram h (F z)) (m+1) (zg v (F z))-zg (λ y=>q8 (gram h y) m (v y)) (F z))).compContinuousLinearMap (fderiv k0 F z)
   have h1:zg (zp F v) z=zp F (zg v) z:=q31 (hF.contDiffAt (p.mem_nhds i)) (Filter.eventually_of_mem (p.mem_nhds i) c) ((hv.contDiffAt (t.mem_nhds q)).differentiableAt (by decide))
   have h2:(λ y=>q8 (gram (h∘F) y) m (zp F v y)) =ᶠ[nhds z]
     zp F (λ y=>q8 (gram h y) m (v y)):=by
    filter_upwards [p.mem_nhds i] with y o
    exact f m y o (v (F y))
   have h3:zg (λ y=>q8 (gram (h∘F) y) m (zp F v y)) z =
     zp F (zg (λ y=>q8 (gram h y) m (v y))) z:=by
    rw[q1E h2]
    exact q31 (hF.contDiffAt (p.mem_nhds i)) (Filter.eventually_of_mem (p.mem_nhds i) c) (((q09 t hs hg hv).contDiffAt (t.mem_nhds q)).differentiableAt (by decide))
   rw[h1,h3];change -I•(q8 (gram (h∘F) z) (m+1) ((zg v (F z)).compContinuousLinearMap (fderiv k0 F z))-(zg (λ y=>q8 (gram h y) m (v y)) (F z)).compContinuousLinearMap (fderiv k0 F z))=_;rw[f (m+1) z i (zg v (F z))];ext w;rfl
lemma vi(A:k2 n →L[k0] k2 n)(h:A.det≠0):∃ L:k2 n ≃L[k0] k2 n,(L:k2 n →L[k0] k2 n)=A:=by
 have f:IsUnit (q3h A).det:=wi.mpr (by rwa[q0X])
 let B:k2 n →L[k0] k2 n:=((zw n).symm.toLinearMap.comp
   ((toLin' (q3h A)⁻¹).comp (zw n).toLinearMap)).toContinuousLinearMap
 have a:∀ v:k2 n,qo (A v)=(q3h A).mulVec (qo v):=by
  intro v;conv_lhs=>rw[<- qD v]
  funext i;simp only[zM,mq,mn,mulVec,dotProduct,q3h,mY];change (zw n) (∑ j,qo v j•A (axis j)) i=_;rw[mq (zw n)];simp only[kR,LinearEquiv.map_smul,mE,jn];rfl
 have d:A.comp B=ContinuousLinearMap.id k0 (k2 n):=by
  apply my;intro v
  apply (zw n).injective
  change qo (A (B v))=qo v;rw[a (B v)];change (q3h A).mulVec (qo (zM ((q3h A)⁻¹.mulVec (qo v))))=qo v;rw[q11,pu,p9 _ f,one_mulVec]
 have c:B.comp A=ContinuousLinearMap.id k0 (k2 n):=by
  apply my;intro v
  apply (zw n).injective
  change qo (zM ((q3h A)⁻¹.mulVec (qo (A v))))=qo v;rw[q11,a v,pu,pB _ f,one_mulVec]
 refine ⟨{
    toFun:=A
    invFun:=B
    map_add':=ml A
    map_smul':=mn A
    left_inv:=λ v=>mw (λ T:k2 n →L[k0] k2 n=>T v) c
    right_inv:=λ v=>mw (λ T:k2 n →L[k0] k2 n=>T v) d
    continuous_toFun:=A.continuous
    continuous_invFun:=B.continuous },rfl⟩
lemma ve{U:Set (k2 n)}(hU:kl U){h:k2 n->k0}(hs:k9 h U)(hg:∀ x∈U,(gram h x).PosDef){v:k5 n (k+1)}(hv:k9 v U){hI:k2 n}(hJ:hI∈U):qN h k v hI=q0e h k v hI:=by
 classical
 obtain ⟨F,L,xe,h9,f,h5,xo,xb⟩:=q2a hU hJ hs hg;let e:=h5.toOpenPartialHomeomorph F;have hY:(0:k2 n)∈e.source:=h5.mem_toOpenPartialHomeomorph_source;have hW:(e:k2 n->k2 n)=F:=h5.toOpenPartialHomeomorph_coe;have h3 (z:k2 n):e z=F z:=congrFun hW z
 have hB:Continuous (λ z=>(fderiv k0 F z).det):=by
  have h1:(λ z=>(fderiv k0 F z).det)=λ z=>(q3h (fderiv k0 F z)).det:=funext λ z=>(q0X _).symm;rw[h1]
  have hm (i j:k3 n):Continuous (λ z=>q3h (fderiv k0 F z) i j):=(vf i).continuous.comp (((f.continuous_fderiv (by decide)).clm_apply m2))
  have hQ:(λ z=>(q3h (fderiv k0 F z)).det) =λ z=>∑ σ:Equiv.Perm (k3 n),((Equiv.Perm.sign σ:ℤ):k0) *
        ∏ i:k3 n,q3h (fderiv k0 F z) (σ i) i:=by
    funext z;rw[Matrix.det_apply]
    refine Finset.sum_congr rfl λ σ _=>by simp [Units.smul_def]
  rw[hQ];exact continuous_finsetSum Finset.univ λ σ _=> m2.mul (continuous_finsetProd Finset.univ λ i _=>hm (σ i) i)
 have x2:(fderiv k0 F 0).det≠0:=by
  rw[h5.hasFDerivAt.fderiv];intro h0
  have h1:(L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap).det=1:=by
    have:L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap =ContinuousLinearMap.id k0 (k2 n):=by ext u;simp
    rw[this];exact LinearMap.det_id
  have h2:(L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap).det =L.toContinuousLinearMap.det*L.symm.toContinuousLinearMap.det:=LinearMap.det_comp _ _;rw[h0,w9] at h2;exact one_ne_zero (h1.symm.trans h2)
 let t:Set (k2 n):=(e.source ∩ F ⁻¹' U) ∩ {z | (fderiv k0 F z).det≠0};have d:kl t:=(e.open_source.inter (hU.preimage f.continuous)).inter (isOpen_ne.preimage hB)
 have hh:(0:k2 n)∈t:=⟨⟨hY,by simpa[xe] using hJ⟩,x2⟩
 let W:Set (k2 n):=e.target ∩ e.symm ⁻¹' t;have h6:kl W:=e.continuousOn_symm.isOpen_inter_preimage e.open_target d
 have hE:W⊆U:=λ y hy=>by have h1:F (e.symm y)∈U:=hy.2.1.2;rwa[<- h3,e.right_inv hy.1] at h1
 have x4:F '' t=W:=by
  ext y;constructor
  . rintro ⟨z,hz,rfl⟩;rw[<- h3]
    exact ⟨e.map_source hz.1.1,by simpa[e.left_inv hz.1.1] using hz⟩
  . intro hy
    exact ⟨e.symm y,hy.2,by rw[<- h3];exact e.right_inv hy.1⟩
 have h8:k9 e.symm W:=by
  intro y hy;refine ContDiffAt.contDiffWithinAt ?_
  let z:=e.symm y;have xh:z∈t:=hy.2
  have xd:F z=y:=by rw[<- h3];exact e.right_inv hy.1
  obtain ⟨Lz,x3⟩:=vi (fderiv k0 F z) xh.2
  have ht:HasStrictFDerivAt F (Lz:k2 n →L[k0] k2 n) z:=by rw[x3];exact (f.contDiffAt (x:=z)).hasStrictFDerivAt (by decide)
  have xa:ContDiffAt k0 ∞ (ht.localInverse F Lz z) y:=by
    rw[<- xd]
    exact (f.contDiffAt (x:=z)).to_localInverse ht.hasFDerivAt (by simp)
  refine xa.congr_of_eventuallyEq ?_
  let ez:=ht.toOpenPartialHomeomorph F;have hO:kl ((e.target ∩ ez.target) ∩ e.symm ⁻¹' ez.source):=(e.continuousOn_symm.mono pV).isOpen_inter_preimage (e.open_target.inter ez.open_target) ez.open_source
  have xi:y∈(e.target ∩ ez.target) ∩ e.symm ⁻¹' ez.source:=by
    refine ⟨⟨hy.1,?_⟩,?_⟩
    . rw[<- xd,<- ht.toOpenPartialHomeomorph_coe];exact ez.map_source ht.mem_toOpenPartialHomeomorph_source
    . exact ht.mem_toOpenPartialHomeomorph_source
  filter_upwards [hO.mem_nhds xi] with y' hy'
  have h1:ez (e.symm y')=y':=by rw[ht.toOpenPartialHomeomorph_coe,<- h3,e.right_inv hy'.1.1]
  change e.symm y'=ez.symm y';conv_rhs=>rw[<- h1]
  exact (ez.left_inv hy'.2).symm
 have hc:MapsTo F t U:=λ z hz=>hz.1.2;have hs':k9 (h∘F) t:=hs.comp f.contDiffOn hc
 have hg':∀ z∈t,(gram (h∘F) z).PosDef:=by
  intro z hz;have hC (u w:k2 n):metric (h∘F) z u w =metric h (F z) (fderiv k0 F z u) (fderiv k0 F z w):=vI f.contDiffAt (ko h9) (hs.contDiffAt (hU.mem_nhds (hc hz))) EventuallyEq.rfl u w;have xt:=q15 hC
  have x9:∀ u:k2 n,u≠0->0 < metric (h∘F) z u u:=by
    intro u hu;rw[hC];obtain ⟨Lz,x3⟩:=vi (fderiv k0 F z) hz.2
    have xk:fderiv k0 F z u≠0:=by rw[<- x3];intro h0;exact hu (Lz.injective (by simpa using h0))
    have hm:=vt h (F z) (qo (fderiv k0 F z u)) (qo (fderiv k0 F z u));rw[qD] at hm;rw[hm]
    have xm:qo (fderiv k0 F z u)≠0:=λ h0=>xk (by
      rw[<- qD (fderiv k0 F z u),h0];funext i;simp [zM])
    have hq:=(hg (F z) (hc hz)).dotProduct_mulVec_pos xm;refine hq.trans_eq ?_
    simp only[dotProduct,mulVec,mF,mG,kB]
    refine kn rfl λ r _=>kn rfl λ s _=>by ring
  exact q3A (hs'.contDiffAt (d.mem_nhds hz)) x9
 have hv':k9 (zp F v) t:=q1V d f.contDiffOn hc hv;have hl:kj (zp F (qN h k v)-qN (h∘F) k (zp F v)) t:=(q3Z d f.contDiffOn hc (vP hU hs hg hv)).sub (vP d hs' hg' hv')
 have hr:(zp F (qN h k v)-qN (h∘F) k (zp F v)) 0=0:=by
  refine q0G d hs' hg' hl ?_ hh
  intro o hu₀ huc huV;let u:k5 n k:=W.indicator (zp e.symm o);have hA:MapsTo e.symm W t:=λ _ hy=>hy.2;have ha:k9 (zp e.symm o) W:=q1V h6 h8 hA hu₀.contDiffOn
  have h4:tsupport u⊆W:=by
    have hK:kk (F '' tsupport o):=huc.image f.continuous
    have xn:F '' tsupport o⊆W:=by rw[<- x4];exact wU huV
    refine (jm (λ y hy=>?_) hK.isClosed).trans xn
    by_contra hn;apply hy
    by_cases hyW:y∈W
    . dsimp only[u];rw[kx hyW]
      have hx:e.symm y∉tsupport o:=λ hm=>hn ⟨e.symm y,hm,by
        rw[<- h3];exact e.right_inv hyW.1⟩
      have h0:o (e.symm y)=0:=kv hx;ext w;simp [zp,h0]
    . exact kw hyW _
  have x1:ki u:=by
    have hK:kk (F '' tsupport o):=huc.image f.continuous;refine hK.of_isClosed_subset (ky _) (jm (λ y hy=>?_) hK.isClosed)
    by_contra hn;apply hy
    by_cases hyW:y∈W
    . dsimp only[u];rw[kx hyW]
      have hx:e.symm y∉tsupport o:=λ hm=>hn ⟨e.symm y,hm,by
        rw[<- h3];exact e.right_inv hyW.1⟩
      have h0:o (e.symm y)=0:=kv hx;ext w;simp [zp,h0]
    . exact kw hyW _
  have hd:ContDiff k0 ∞ u:=by
    rw[contDiff_iff_contDiffAt];intro y;by_cases hy:y∈W
    . refine (ha.contDiffAt (h6.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [h6.mem_nhds hy] with y' hy'
      exact kx hy' _
    . have hx:y∉tsupport u:=λ hm=>hy (h4 hm);refine (contDiffAt_const (c:=(0:qi n k))).congr_of_eventuallyEq ?_
      filter_upwards [(ky u).isOpen_compl.mem_nhds hx] with y' hy'
      exact kv hy'
  have hi (z:k2 n)(hz:z∈t):zp F u z=o z:=by
    have x0:F z∈W:=by rw[<- x4];exact ⟨z,hz,rfl⟩
    have hF:(fderiv k0 e.symm (F z)).comp (fderiv k0 F z) =
        ContinuousLinearMap.id k0 (k2 n):=by
      have hN:(e.symm∘F) =ᶠ[nhds z] id:=by
        filter_upwards [e.open_source.mem_nhds hz.1.1] with z' hz'
        change e.symm (F z')=z';rw[<- h3];exact e.left_inv hz'
      have h1:fderiv k0 (e.symm∘F) z=ContinuousLinearMap.id k0 (k2 n):=by rw[hN.fderiv_eq];exact fderiv_id
      rw[<- h1]
      exact (fderiv_comp z ((h8.contDiffAt (h6.mem_nhds x0)).differentiableAt (by decide))
        (f.differentiable (by decide) z)).symm
    ext w;change u (F z) (λ i=>fderiv k0 F z (w i))=o z w;dsimp only[u];rw[kx x0];change o (e.symm (F z)) (λ i=>fderiv k0 e.symm (F z) (fderiv k0 F z (w i)))=o z w;have h2 (i:Fin k):fderiv k0 e.symm (F z) (fderiv k0 F z (w i))=w i:=mw (λ L:k2 n →L[k0] k2 n=>L (w i)) hF;simp_rw[h2];rw[<- h3,e.left_inv hz.1.1]
  have hj (z:k2 n)(hz:z∈t):zp F (qJ u) z=qJ o z:=by
    have hN:o =ᶠ[nhds z] zp F u:=by
      filter_upwards [d.mem_nhds hz] with z' hz'
      exact (hi z' hz').symm
    rw[zv hN,q32 f.contDiffAt (ko h9) (hd.differentiable (by decide) (F z))]
  have hZ {l:ℕ}(hp he:k5 n l):(∫ z in t,pairing (h∘F) (zp F hp) (zp F he) z) =
        ∫ y in W,pairing h hp he y:=by
    rw[<- x4,integral_image_eq_integral_abs_det_fderiv_smul volume d.measurableSet (λ z _=>(f.differentiable (by decide) z).hasFDerivAt.hasFDerivWithinAt)
      (e.injOn.mono λ z hz=>hz.1.1)]
    refine j1 d.measurableSet λ z hz=>?_
    have hC (p q:k2 n):metric (h∘F) z p q =metric h (F z) (fderiv k0 F z p) (fderiv k0 F z q):=vI f.contDiffAt (ko h9) (hs.contDiffAt (hU.mem_nhds (hc hz))) EventuallyEq.rfl p q;exact q1B (hg' z hz) hC (λ _=>rfl) (λ _=>rfl)
  have xc {l:ℕ}(hp he:k5 n l)(hb:tsupport he⊆W):
      (∫ y in W,pairing h hp he y)=∫ y in U,pairing h hp he y:=by
    rw[<- j0 h6.measurableSet,<- j0 hU.measurableSet];refine kU (ko λ y=>?_)
    by_cases hyW:y∈W
    . rw[kx hyW,kx (hE hyW)]
    . rw[kw hyW];by_cases hyU:y∈U
      . rw[kx hyU];have h0:he y=0:=kv λ hm=>hyW (hb hm);simp [pairing,h0]
      . rw[kw hyU]
  have ho:tsupport (qJ u)⊆W:=by
    refine (jm (λ y hy=>?_) (ky u)).trans h4
    by_contra hx;apply hy
    have hN:u =ᶠ[nhds y] 0:=by
      filter_upwards [(ky u).isOpen_compl.mem_nhds hx] with y' hy'
      exact kv hy'
    rw[zv hN,q10]
  have hk:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
  have xr:((k+1).factorial:k1)≠0:=by exact_mod_cast (k+1).factorial_ne_zero
  have hP:(∫ z in t,pairing (h∘F) (zp F (qN h k v)) o z) =
      ∫ z in t,pairing (h∘F) (qN (h∘F) k (zp F v)) o z:=by
    apply mul_right_cancel₀ (inv_ne_zero hk)
    simp_rw[<- mW,<- integral_div]
    have hV:(∫ z in t,pairing (h∘F) (zp F (qN h k v)) o z/(k.factorial:k1)) =
        ∫ y in U,pairing h (qN h k v) u y/(k.factorial:k1):=by
      rw[integral_div,integral_div];congr 1;rw[<- xc (qN h k v) u h4,<- hZ (qN h k v) u]
      exact j1 d.measurableSet λ z hz=>by unfold pairing;simp only[hi z hz]
    have hT:(∫ y in U,pairing h v (qJ u) y/((k+1).factorial:k1)) =
        ∫ z in t,pairing (h∘F) (zp F v) (qJ o) z/((k+1).factorial:k1):=by
      rw[integral_div,integral_div];congr 1;rw[<- xc v (qJ u) ho,<- hZ v (qJ u)]
      exact j1 d.measurableSet λ z hz=>by unfold pairing;simp only[hj z hz]
    rw[hV,<- vl hU hs hg hv hd x1 (h4.trans hE),hT,vl d hs' hg' hv' hu₀ huc huV]
  have hM:∀ z∈t,pairing (h∘F) (zp F (qN h k v)-qN (h∘F) k (zp F v)) o z =
      pairing (h∘F) (zp F (qN h k v)) o z-pairing (h∘F) (qN (h∘F) k (zp F v)) o z:=by
    intro z _;unfold pairing;simp only[mD,kr,wr,kF,wq]
  rw[j1 d.measurableSet hM]
  have hD (w:k5 n k)(hw:kj w t):
      kg (λ z=>pairing (h∘F) w o z) t volume:=by
    have xl:kj (λ z=>pairing (h∘F) w o z) (tsupport o):=by intro z hz;exact (zs (hs'.contDiffAt (d.mem_nhds (huV hz))) (hg' z (huV hz)) (hw.continuousAt (d.mem_nhds (huV hz))) hu₀.continuous.continuousAt).continuousWithinAt
    have heq:EqOn (λ z=>pairing (h∘F) w o z)
        ((tsupport o).indicator (λ z=>pairing (h∘F) w o z)) t:=by
      intro z _;by_cases hz:z∈tsupport o
      . rw[kx hz]
      . dsimp only;rw[kw hz]
        have h0:o z=0:=kv hz;simp [pairing,h0]
    exact ((xl.integrableOn_compact huc).integrable_indicator (ky o).measurableSet).integrableOn.congr_fun heq.symm d.measurableSet
  rw[kW (hD _ (q3Z d f.contDiffOn hc (vP hU hs hg hv))) (hD _ (vP d hs' hg' hv')),hP,w2]
 have xj:zp F (qN h k v) 0=zp F (q0e h k v) 0:=by have h1:zp F (qN h k v) 0=qN (h∘F) k (zp F v) 0:=sub_eq_zero.mp hr;rw[h1,q4d d hs' hg' hh xo xb hv',q3x hU d f.contDiffOn (λ z _=>h9 z) hc hs hg hg' hv hh]
 ext w;have hL:fderiv k0 F 0=L.toContinuousLinearMap:=h5.hasFDerivAt.fderiv;have x8:=mw (λ a:qi n k=>a (λ i=>L.symm (w i))) xj;change qN h k v (F 0) (λ i=>fderiv k0 F 0 (L.symm (w i))) =q0e h k v (F 0) (λ i=>fderiv k0 F 0 (L.symm (w i))) at x8;simpa[xe,hL] using x8
section GlobalAdjoints
open scoped ComplexConjugate
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}
def v0(n k:ℕ)(Y:Type)[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]:qH n k Y →ₗ[k1] qH n (k+1) Y:=q4J n k Y-za n k Y
lemma q1I(a:qH n k Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):(v0 n k Y a).1 c x=zg (a.1 c) x:=by unfold v0;rw[LinearMap.sub_apply,v1 (λ u v=>wo u v)];change q1m a.1 c x-zr a.1 c x=extDeriv (a.1 c) x-qJ (a.1 c) x;rw[vq _ _ d,qQ _ _ d]
def v4(a:zl n k Y):zl n k Y:=λ c=>c.1.target.indicator (vB (a c))
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma z5(a:zl n k Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):v4 a c x=va (a c x):=kx d _
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q3K(a:qH n k Y):v4 a.1∈q1T n k Y:=by
 obtain ⟨l,hs,_,K,o,h⟩:=a.property;refine ⟨?_,?_,λ _ _ hx=>kw hx _,K,o,?_⟩
 . intro c d x hx v;have f:d.1 (c.1.symm x)∈d.1.target:=d.1.map_source hx.2;rw[z5 _ c hx.1,z5 _ d f];change star (a.1 c x v)=star (a.1 d (d.1 (c.1.symm x)) (λ i=>fderiv k0 (d.1∘c.1.symm) x (v i)));rw[l c d x hx v]
 . intro c;exact (q0O (hs c)).congr λ _ hx=>z5 _ _ hx
 . intro c x hx hn;rw[z5 _ c hx,h c x hx hn];ext v;simp [zn]
def qT(a:qH n k Y):qH n k Y:=⟨v4 a.1,q3K a⟩
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma vN(a:qH n k Y):qT (qT a)=a:=by
 refine z3 λ c x hx=>?_
 change v4 (v4 a.1) c x=a.1 c x;rw[z5 _ _ hx,z5 _ _ hx,q0P]
lemma q3G(a:qH n k Y):qT (za n k Y a)=v0 n k Y (qT a):=by
 refine z3 λ c x hx=>?_
 change v4 (za n k Y a).1 c x=(v0 n k Y (qT a)).1 c x;rw[z5 _ _ hx,q1I _ _ hx]
 have heq:(qT a).1 c =ᶠ[nhds x] vB (a.1 c):=by
  filter_upwards [c.1.open_target.mem_nhds hx] with y hy
  exact z5 _ _ hy
 have h:(za n k Y a).1 c x=qJ (a.1 c) x:=qQ _ _ hx
 have f:ka (vB (a.1 c)) x:=((q0O (a.property.2.1 c)).contDiffAt (c.1.open_target.mem_nhds hx)).differentiableAt (by decide)
 rw[q1E heq,q0m f,h];have d:vB (vB (a.1 c))=a.1 c:=funext λ y=>q0P _;rw[d]
lemma vR(a:qH n k Y):qT (v0 n k Y a)=za n k Y (qT a):=by have h:=mw qT (q3G (qT a));rw[vN,vN] at h;exact h.symm
lemma q01(d:q5 n f)(a:qH n (k+2) Y):qT (zh d k a)=zh d k (qT a):=by
 refine z3 λ c x hx=>?_
 change v4 (zh d k a).1 c x=z7 f k (qT a).1 c x;rw[z5 _ _ hx,qG _ _ _ _ hx];change va (z7 f k a.1 c x)=q8 (gram (f∘c.1.symm) x) k (v4 a.1 c x);rw[qG _ _ _ _ hx,z5 _ _ hx];ext v;unfold q8;simp only[zn,mz,mB,kq,qq,jn,j3,mr,mq,mu,map_ofNat,j4];rfl
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q1L(a b:qH n k Y)(y:Y):scalar f (qT a).1 (qT b).1 y=conj (scalar f a.1 b.1 y):=by
 let c:=qF n y;have d:c.1 y∈c.1.target:=c.1.map_source (qK y);have l:(qT a).1 c (c.1 y)=va (a.1 c (c.1 y)):=z5 _ _ d;have h:(qT b).1 c (c.1 y)=va (b.1 c (c.1 y)):=z5 _ _ d;unfold scalar pairing;simp only[map_div₀,mr,mq,j4];congr 1;congr 1;refine kn rfl λ i _=>kn rfl λ j _=>?_
 change (∏ r:Fin k,((gram (f∘c.1.symm) (c.1 y))⁻¹ (i r) (j r):k1)) *(qT b).1 c (c.1 y) (axis∘i)*star ((qT a).1 c (c.1 y) (axis∘j)) =conj (∏ r:Fin k,((gram (f∘c.1.symm) (c.1 y))⁻¹ (i r) (j r):k1)) *conj (b.1 c (c.1 y) (axis∘i))*conj (star (a.1 c (c.1 y) (axis∘j)));rw[l,h,<- ja,j4];simp only[zn,<- j3,mj]
def qC(a:q5 n f):(k:ℕ)->qH n (k+1) Y →ₗ[k1] qH n k Y
 | 0=>(-I)•((zh a 0).comp (v0 n 1 Y))
 | m+1=>(-I)•((zh a (m+1)).comp (v0 n (m+2) Y)-(v0 n m Y).comp (zh a m))
def zC(a:q5 n f):(k:ℕ)->qH n (k+1) Y →ₗ[k1] qH n k Y
 | 0=>I•((zh a 0).comp (za n 1 Y))
 | m+1=>I•((zh a (m+1)).comp (za n (m+2) Y)-(za n m Y).comp (zh a m))
lemma q0F(h:q5 n f)(k:ℕ)(v:qH n (k+1) Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):(qC h k v).1 c x=q0e (f∘c.1.symm) k (v.1 c) x:=by
 cases k with
 | zero=>
   unfold qC;simp only[LinearMap.smul_apply,mA,pw,mE];change (-I)•z7 f 0 (v0 n 1 Y v).1 c x=-I•q8 (gram (f∘c.1.symm) x) 0 (zg (v.1 c) x);rw[qG _ _ _ _ d,q1I _ _ d]
 | succ m=>
   unfold qC;simp only[LinearMap.smul_apply,LinearMap.sub_apply,mA,pw,mE];rw[v1 (λ a b=>wo a b)];change (-I)•((zh h (m+1) (v0 n (m+2) Y v)).1 c x-(v0 n m Y (zh h m v)).1 c x)=-I•(q8 (gram (f∘c.1.symm) x) (m+1) (zg (v.1 c) x)-zg (λ y=>q8 (gram (f∘c.1.symm) y) m (v.1 c y)) x);congr 1
   have i:(zh h (m+1) (v0 n (m+2) Y v)).1 c x =
     q8 (gram (f∘c.1.symm) x) (m+1) (zg (v.1 c) x):=by
    change z7 f (m+1) (v0 n (m+2) Y v).1 c x=_;rw[qG _ _ _ _ d,q1I _ _ d]
   have h2:(v0 n m Y (zh h m v)).1 c x =
     zg (λ y=>q8 (gram (f∘c.1.symm) y) m (v.1 c y)) x:=by
    rw[q1I _ _ d];refine q1E ?_
    filter_upwards [c.1.open_target.mem_nhds d] with y hy
    exact qG _ _ _ _ hy
   rw[i,h2]
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q2x(r:k1)(a:qH n k Y):qT (r•a)=star r•qT a:=by
 refine z3 λ c x hx=>?_
 change v4 (r•a).1 c x=star r•v4 a.1 c x;rw[z5 _ _ hx,z5 _ _ hx];ext v;simp [zn,star_mul']
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q33{d:HSub (qH n k Y) (qH n k Y) (qH n k Y)}(h:∀ a b:qH n k Y,@HSub.hSub _ _ _ d a b+b=a)(a b:qH n k Y):qT (@HSub.hSub _ _ _ d a b)=@HSub.hSub _ _ _ d (qT a) (qT b):=by
 refine z3 λ c x hx=>?_
 change v4 (@HSub.hSub _ _ _ d a b).1 c x =(@HSub.hSub _ _ _ d (qT a) (qT b)).1 c x;rw[z5 _ _ hx,v1 h,v1 h];change va (a.1 c x-b.1 c x)=v4 a.1 c x-v4 b.1 c x;rw[z5 _ _ hx,z5 _ _ hx];ext v;simp [zn]
lemma q2n(d:q5 n f)(k:ℕ)(v:qH n (k+1) Y):qT (qC d k (qT v))=zC d k v:=by
 cases k with
 | zero=>
   unfold qC zC;simp only[LinearMap.smul_apply,mA];rw[q2x,q01,vR,vN]
   have c:star (-I)=I:=by simp
   rw[c]
 | succ m=>
   unfold qC zC;simp only[LinearMap.smul_apply,LinearMap.sub_apply,mA];rw[q2x,q33 (λ a b=>wo a b),q01,vR,vR,q01,vN]
   have c:star (-I)=I:=by simp
   rw[c]
variable [MeasurableSpace Y][BorelSpace Y]
lemma q0s(d:q5 n f)(a b:qH n k Y)(c:k4 n Y)(hs:qj a.1 c.1.source):(∫ y,scalar f a.1 b.1 y ∂vS n f) =∫ x in c.1.target,pairing (f∘c.1.symm) (b.1 c) (a.1 c) x:=by
 have i:q0d c c.1.source=c.1.target:=Set.ext λ _=>⟨λ h=>h.2,λ h=>⟨c.1.map_target h,h⟩⟩;have o:=q1U d a;have l:=q1U d b;rw[<- pl (s:=c.1.source) (λ _ hy=>hs.scalar_zero b.1 hy),vS,d.factor_transform.integral c c.1.open_source.measurableSet (Set.Subset.refl _) (d.factor_cont c) (λ _ hx=>(d.factor_pos c hx).le) (q0A d ⟨a.1,o⟩ ⟨b.1,l⟩).aestronglyMeasurable.restrict,i];apply j1 c.1.open_target.measurableSet
 intro x hx;exact jg.trans (vs d a.property.1 b.property.1 c hx)
lemma q0S(i:q5 n f)(u:qH n k Y)(v:qH n (k+1) Y):(∫ y,scalar f (za n k Y u).1 v.1 y/((k+1).factorial:k1) ∂vS n f) =∫ y,scalar f u.1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f:=by
 have h3 (a:qH n k Y)(hw:q3 k a∈zJ n Y (k+1)):(∫ y,scalar f (za n k Y a).1 v.1 y/((k+1).factorial:k1) ∂vS n f) =
     ∫ y,scalar f a.1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f:=by
  obtain ⟨b,c,t,heq,ht,hd,hc,h7,K,hK,h9,h8⟩:=hw
  have he:a=b:=by have h1:=mw (λ x:qx n Y=>x k) heq;simpa[q3,DirectSum.lof_eq_of] using h1
  subst he;have hg:qj a.1 c.1.source:=λ d x hx hn=>h8 d x hx (λ h=>hn (h9 h));have hh:qj (za n k Y a).1 c.1.source:=λ d x hx hn=>vr hK.isClosed h8 d x hx (λ h=>hn (h9 h));rw[integral_div,integral_div,q0s i (za n k Y a) v c hh,q0s i a (qC i k v) c hg,<- integral_div,<- integral_div]
  have hL:(∫ x in c.1.target,pairing (f∘c.1.symm) (v.1 c) ((za n k Y a).1 c) x /((k+1).factorial:k1)) =
     ∫ x in c.1.target,pairing (f∘c.1.symm) (v.1 c) (qJ t) x/((k+1).factorial:k1):=by
    refine j1 c.1.open_target.measurableSet λ x hx=>?_
    have hi:(za n k Y a).1 c x=qJ t x:=by change zr a.1 c x=qJ t x;rw[qQ _ _ hx];exact zv (wV (c.1.open_target.mem_nhds hx) h7)
    simp only[pairing,hi]
  have hR:(∫ x in c.1.target,pairing (f∘c.1.symm) ((qC i k v).1 c) (a.1 c) x /(k.factorial:k1)) =∫ x in c.1.target,pairing (f∘c.1.symm) (qN (f∘c.1.symm) k (v.1 c)) t x /
      (k.factorial:k1):=by
    refine j1 c.1.open_target.measurableSet λ x hx=>?_
    have h1:(qC i k v).1 c x=qN (f∘c.1.symm) k (v.1 c) x:=by rw[q0F i k v c hx,ve c.1.open_target (i.smooth c) (i.pos c) (v.property.2.1 c) hx]
    have h2:a.1 c x=t x:=h7 hx;simp only[pairing,h1,h2]
  rw[hL,hR];exact vl c.1.open_target (i.smooth c) (i.pos c) (v.property.2.1 c) ht hd hc
 let p:qH n k Y →ₗ[k1] k1:={
    toFun:=λ a=>
     conj ((∫ y,scalar f (za n k Y a).1 v.1 y/((k+1).factorial:k1) ∂vS n f)-∫ y,scalar f a.1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f)
    map_add':=λ a b=>by
     have h6 (x:qH n k Y):kf (λ y=>scalar f (za n k Y x).1 v.1 y /((k+1).factorial:k1)) (vS n f):=(q0A i (qe i (k+1) (za n k Y x)) (qe i (k+1) v)).div_const _;have h5 (x:qH n k Y):kf (λ y=>scalar f x.1 (qC i k v).1 y /(k.factorial:k1)) (vS n f):=(q0A i (qe i k x) (qe i k (qC i k v))).div_const _
     have h1:(∫ y,scalar f (za n k Y (a+b)).1 v.1 y/((k+1).factorial:k1) ∂vS n f) =(∫ y,scalar f (za n k Y a).1 v.1 y/((k+1).factorial:k1) ∂vS n f) +
       (∫ y,scalar f (za n k Y b).1 v.1 y/((k+1).factorial:k1) ∂vS n f):=by
      rw[ml,<- kV (h6 a) (h6 b)];refine kU (ko λ y=>?_)
      change scalar f ((za n k Y a).1+(za n k Y b).1) v.1 y/_=_;rw[q1z i,add_div]
     have h2:(∫ y,scalar f (a+b).1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f) =(∫ y,scalar f a.1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f) +
       (∫ y,scalar f b.1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f):=by
      rw[<- kV (h5 a) (h5 b)];refine kU (ko λ y=>?_)
      change scalar f (a.1+b.1) (qC i k v).1 y/_=_;rw[q1z i,add_div]
     rw[h1,h2,mm,ml,ml,mm,mm];ring
    map_smul':=λ r a=>by
     have h1:(∫ y,scalar f (za n k Y (r•a)).1 v.1 y/((k+1).factorial:k1) ∂vS n f) =
       conj r*∫ y,scalar f (za n k Y a).1 v.1 y/((k+1).factorial:k1) ∂vS n f:=by
      rw[mn,<- kT];refine kU (ko λ y=>?_)
      change scalar f (r•(za n k Y a).1) v.1 y/_=_;rw[q1c i,mX]
     have h2:(∫ y,scalar f (r•a).1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f) =
       conj r*∫ y,scalar f a.1 (qC i k v).1 y/(k.factorial:k1) ∂vS n f:=by
      rw[<- kT];refine kU (ko λ y=>?_)
      change scalar f (r•a.1) (qC i k v).1 y/_=_;rw[q1c i,mX]
     rw[h1,h2,<- wq,mr,RingHom.id_apply,Complex.conj_conj];rfl }
 let L:qx n Y →ₗ[k1] k1:=DirectSum.toModule k1 ℕ k1 λ l=>
    if h:l=k then h ▸ p else 0
 have o (a:qH n k Y):L (q3 k a)=p a:=by unfold L q3;rw[wg,dif_pos rfl]
 have h4:span k1 (zJ n Y (k+1))<=LinearMap.ker L:=by
  refine Submodule.span_le.mpr λ w hw=>?_
  obtain ⟨b,c,t,rfl,q⟩:=hw;change L (q3 k b)=0;rw[o];change conj (_-_)=0;rw[h3 b ⟨b,c,t,rfl,q⟩,w2,mo]
 have hz:L (q3 k u)=0:=h4 (q22 u);rw[o] at hz;change conj (_-_)=0 at hz
 exact sub_eq_zero.mp ((starRingEnd k1).injective (by simpa using hz))
lemma q1Q(a:q5 n f)(u:qH n k Y)(v:qH n (k+1) Y):(∫ y,scalar f (v0 n k Y u).1 v.1 y/((k+1).factorial:k1) ∂vS n f) =∫ y,scalar f u.1 (zC a k v).1 y/(k.factorial:k1) ∂vS n f:=by
 apply (starRingEnd k1).injective
 rw[<- px,<- px]
 have c:(∫ y,conj (scalar f (v0 n k Y u).1 v.1 y/((k+1).factorial:k1)) ∂vS n f) =
   ∫ y,scalar f (za n k Y (qT u)).1 (qT v).1 y/((k+1).factorial:k1) ∂vS n f:=by
  refine kU (ko λ y=>?_)
  dsimp only
  rw[map_div₀,mv,<- q1L,vR]
 have h2:(∫ y,conj (scalar f u.1 (zC a k v).1 y/(k.factorial:k1)) ∂vS n f) =
   ∫ y,scalar f (qT u).1 (qC a k (qT v)).1 y/(k.factorial:k1) ∂vS n f:=by
  refine kU (ko λ y=>?_)
  dsimp only
  rw[map_div₀,mv,<- q1L,<- q2n a k v,vN]
 rw[c,h2];exact q0S a (qT u) (qT v)
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma vO(h:q5 n f){g:Y->k0}(d:qc n g)(a:qH n (k+2) Y):zh h k (qn d (k+2) a)=qn d k (zh h k a):=by
 refine z3 λ c x hx=>?_
 change z7 f k (v8 g a.1) c x=(g (c.1.symm x):k1)•z7 f k a.1 c x;rw[qG _ _ _ _ hx,qG _ _ _ _ hx];exact mn (q8 (gram (f∘c.1.symm) x) k) (g (c.1.symm x):k1) (a.1 c x)
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q1H(c:q5 n f)(s:k0)(a:qH n k Y):q1P c s k a=qn (qv c s) (k+1) (v0 n k Y (qn (qv c (-s)) k a)):=rfl
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q3L(a:q5 n f)(m:ℕ)(b:qH n 0 Y):(qB a m (q9 a)).Pstar (q3 0 b)=0:=by change I•(q9 a (z0 n Y (q3 0 b))-z0 n Y (q9 a (q3 0 b)))=0;rw[zb,zR,vD,mo,w2,jp]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q3M(a:q5 n f)(m l:ℕ)(b:qH n (l+1) Y):(qB a m (q9 a)).Pstar (q3 (l+1) b) =q3 l (zC a l b):=by
 change I•(q9 a (z0 n Y (q3 (l+1) b))-z0 n Y (q9 a (q3 (l+1) b)))=q3 l (zC a l b);cases l with
 | zero=>
   rw[zb,qM,zR,mo,w3,<- mn];rfl
 | succ r=>
   rw[zb,qM,qM,zb,<- mm,<- mn];rfl
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q2i(a:q5 n f)(m:ℕ)(b:qH n 0 Y):(qB a m (q9 a)).Qstar (q3 0 b)=0:=by change -I•(q9 a (vG a (zF n m) (q3 0 b))-vG a (zF n m) (q9 a (q3 0 b)))=0;rw[vL,zR,vD,mo,w2,jp]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q1a(a:q5 n f)(m l:ℕ)(b:qH n (l+1) Y):(qB a m (q9 a)).Qstar (q3 (l+1) b) =q3 l (qn (qv a (zF n m)) l (qC a l (qn (qv a (-zF n m)) (l+1) b))):=by
 let s:=zF n m;change -I•(q9 a (vG a s (q3 (l+1) b))-vG a s (q9 a (q3 (l+1) b)))=_;cases l with
 | zero=>
   rw[vL,qM,zR,mo,w3,<- mn];congr 1;rw[q1H,vO,<- mn (qn (qv a s) 0)];rfl
 | succ r=>
   rw[vL,qM,qM,vL,<- mm,<- mn];congr 1;rw[q1H,q1H,vO,<- vO a (qv a (-s)),<- mm (qn (qv a s) (r+1)),<- mn (qn (qv a s) (r+1))];rfl
variable {E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
lemma q3O(c:q5 n f)(m:ℕ){B:k0}(d:∀ y,|f y|<=B)(H:q7 c (qd c m d) E):zo H.embed (qB c m (q9 c)).P (qB c m (q9 c)).Pstar:=by
 let s:=zF n m;intro w z;induction w using we with
 | zero=>simp
 | add w₁ w₂ h₁ h₂=>
   rw[ml,ml,ml,mc,mc,h₁,h₂]
 | of l a=>
   induction z using we with
   | zero=>simp
   | add z₁ z₂ h₁ h₂=>
     rw[ml,ml,ml,md,md,h₁,h₂]
   | of r b=>
     change inner k1 (H.embed (vG c s (q3 l a))) (H.embed (q3 r b)) =inner k1 (H.embed (q3 l a)) (H.embed ((qB c m (q9 c)).Pstar (q3 r b)));rw[vL,H.embed_put,H.embed_put,H.embed_put];cases r with
     | zero=>
       rw[q3L,mo,mf,H.different _ _ (Nat.succ_ne_zero l)]
     | succ r'=>
       rw[q3M,H.embed_put];by_cases hlr:l=r'
       . subst hlr;rw[H.same,H.same]
         have i:(∫ y,qS c (qd c m d) (qe c (l+1) (q1P c s l a)) (qe c (l+1) b) y ∂vS n f) =∫ y,scalar f (v0 n l Y (qn (qv c (-s)) l a)).1 b.1 y /
            ((l+1).factorial:k1) ∂vS n f:=by
          refine kU (ko λ y=>?_)
          change ((exp (-(s*f y)):k0):k1) *scalar f (v8 (λ z=>exp (s*f z)) (v0 n l Y (qn (qv c (-s)) l a)).1) b.1 y /((l+1).factorial:k1)=_;rw[zN,<- mZ,<- j5,<- jW]
          have o:-(s*f y)+s*f y=0:=by ring
          rw[o,pU,j8,w7]
         have h:(∫ y,qS c (qd c m d) (qe c l a) (qe c l (zC c l b)) y ∂vS n f) =∫ y,scalar f (qn (qv c (-s)) l a).1 (zC c l b).1 y /
            (l.factorial:k1) ∂vS n f:=by
          refine kU (ko λ y=>?_)
          change ((exp (-(s*f y)):k0):k1) *scalar f a.1 (zC c l b).1 y/(l.factorial:k1) =scalar f (v8 (λ z=>exp (-s*f z)) a.1) (zC c l b).1 y /(l.factorial:k1);rw[zN,wb]
         rw[i,h];exact q1Q c (qn (qv c (-s)) l a) b
       . rw[H.different _ _ (λ e=>hlr (Nat.succ.inj e)),H.different _ _ hlr]
lemma q2r(c:q5 n f)(m:ℕ){B:k0}(d:∀ y,|f y|<=B)(H:q7 c (qd c m d) E):zo H.embed (qB c m (q9 c)).Q (qB c m (q9 c)).Qstar:=by
 let s:=zF n m;intro w z;induction w using we with
 | zero=>simp
 | add w₁ w₂ h₁ h₂=>
   rw[ml,ml,ml,mc,mc,h₁,h₂]
 | of l a=>
   induction z using we with
   | zero=>simp
   | add z₁ z₂ h₁ h₂=>
     rw[ml,ml,ml,md,md,h₁,h₂]
   | of r b=>
     change inner k1 (H.embed (z0 n Y (q3 l a))) (H.embed (q3 r b)) =inner k1 (H.embed (q3 l a)) (H.embed ((qB c m (q9 c)).Qstar (q3 r b)));rw[zb,H.embed_put,H.embed_put,H.embed_put];cases r with
     | zero=>
       rw[q2i,mo,mf,H.different _ _ (Nat.succ_ne_zero l)]
     | succ r'=>
       rw[q1a,H.embed_put];by_cases hlr:l=r'
       . subst hlr;rw[H.same,H.same]
         have i:(∫ y,qS c (qd c m d) (qe c (l+1) (za n l Y a)) (qe c (l+1) b) y ∂vS n f) =∫ y,scalar f (za n l Y a).1 (qn (qv c (-s)) (l+1) b).1 y /
            ((l+1).factorial:k1) ∂vS n f:=by
          refine kU (ko λ y=>?_)
          change ((exp (-(s*f y)):k0):k1) *scalar f (za n l Y a).1 b.1 y/((l+1).factorial:k1) =scalar f (za n l Y a).1 (v8 (λ z=>exp (-s*f z)) b.1) y /((l+1).factorial:k1);rw[zG c,wb]
         have h:(∫ y,qS c (qd c m d) (qe c l a) (qe c l (qn (qv c s) l (qC c l (qn (qv c (-s)) (l+1) b)))) y ∂vS n f) =∫ y,scalar f a.1 (qC c l (qn (qv c (-s)) (l+1) b)).1 y /
            (l.factorial:k1) ∂vS n f:=by
          refine kU (ko λ y=>?_)
          change ((exp (-(s*f y)):k0):k1) *scalar f a.1 (v8 (λ z=>exp (s*f z)) (qC c l (qn (qv c (-s)) (l+1) b)).1) y /(l.factorial:k1)=_;rw[zG c,<- mZ,<- j5,<- jW]
          have o:-(s*f y)+s*f y=0:=by ring
          rw[o,pU,j8,w7]
         rw[i,h];exact q0S c a (qn (qv c (-s)) (l+1) b)
       . rw[H.different _ _ (λ e=>hlr (Nat.succ.inj e)),H.different _ _ hlr]
end GlobalAdjoints
end NormalCoordinates
section Mollifier
open Filter Set MeasureTheory
open scoped Topology ENNReal
lemma q2w(n:ℕ):Module.finrank k0 (k2 n)=2*n:=by rw[Module.finrank_pi_fintype,kO,kN,k06,Complex.finrank_real_complex,jn,mY]
lemma q2Y(n:ℕ):∃ ρ:k2 n->k0,ContDiff k0 ∞ ρ/\ki ρ/\tsupport ρ⊆ball (0:k2 n) 1/\(∀ x,0<=ρ x)/\(∫ x:k2 n,ρ x)=1:=by
 obtain ⟨b,l,i,h,o,f⟩:=ps (n:=⊤) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x:=(0:k2 n)) jO));have c (x:k2 n):0<=b x:=(o ⟨x,rfl⟩).1;have d:kf b volume:=h.continuous.integrable_of_hasCompactSupport i
 have a:0 < ∫ x:k2 n,b x:=by
   refine (integral_pos_iff_support_of_nonneg c d).mpr ?_
   refine k04 volume (x:=(0:k2 n)) ?_
   exact h.continuous.continuousAt.eventually_ne (by rw[f];norm_num)
 let I:k0:=∫ x:k2 n,b x;refine ⟨λ x=>I⁻¹*b x,m5.mul h,?_,?_,λ x=>jB (inv_nonneg.mpr a.le) (c x),?_⟩
 . refine i.of_isClosed_subset (ky _) (jm (λ x hx=>subset_closure ?_) (ky b))
   intro p;apply hx;change I⁻¹*b x=0;rw[p,wa]
 . refine (jm (λ x hx=>subset_closure ?_) (ky b)).trans l
   intro p;apply hx;change I⁻¹*b x=0;rw[p,wa]
 . rw[kT,mS a.ne']
def q0(c:k2 n->k0)(a:k0)(x:k2 n):k0:=a ^ (-(2*n:ℤ))*c (a⁻¹•x)
lemma q6{c:k2 n->k0}(a:ContDiff k0 ∞ c)(d:k0):ContDiff k0 ∞ (q0 c d):=m5.mul (a.comp (contDiff_const_smul d⁻¹))
lemma vF{d:k2 n->k0}(a:∀ x,0<=d x){f:k0}(c:0 < f)(x:k2 n):0<=q0 d f x:=jB (zpow_nonneg c.le _) (a _)
lemma zD{c:k2 n->k0}(h:tsupport c⊆ball (0:k2 n) 1){a:k0}(d:0 < a):tsupport (q0 c a)⊆ball (0:k2 n) a:=by
 have f:Function.support (q0 c a)⊆(λ x:k2 n=>a⁻¹•x) ⁻¹' tsupport c:=by
  intro x hx;refine subset_closure ?_
  intro o;apply hx;change a ^ (-(2*n:ℤ))*c (a⁻¹•x)=0;rw[o,wa]
 have i:km ((λ x:k2 n=>a⁻¹•x) ⁻¹' tsupport c):=(ky c).preimage (continuous_const_smul a⁻¹);refine (jm f i).trans ?_
 intro x hx
 have l:‖a⁻¹•x‖ < 1:=by simpa[mL,wx] using h hx
 rw[jv,jQ,abs_of_pos (wz.mpr d)] at l
 have h2:‖x‖ < a:=by
  have:=mul_lt_mul_of_pos_left l d
  rwa[<- mZ,mT d.ne',w7,w8] at this
 simpa[mL,wx] using h2
lemma qp{f:k2 n->k0}(c:tsupport f⊆ball (0:k2 n) 1){a:k0}(d:0 < a):ki (q0 f a):=(wI (0:k2 n) a).of_isClosed_subset (ky _) ((zD c d).trans k01)
lemma vW{c:k2 n->k0}(f:(∫ x:k2 n,c x)=1){d:k0}(a:0 < d):(∫ x:k2 n,q0 c d x)=1:=by
 unfold q0
 rw[kT,Measure.integral_comp_inv_smul,q2w,f,jn,w8,abs_of_pos (pow_pos a _),show (-(2*n:ℤ))=-((2*n:ℕ):ℤ) by push_cast;rfl,
  zpow_neg,zpow_natCast,mS (pow_pos a _).ne']
lemma q1r{c:k2 n->k0}(h:ContDiff k0 ∞ c)(f:tsupport c⊆ball (0:k2 n) 1)(w:k2 n):∃ C:k0,0<=C/\∀{a:k0},0 < a->(∫ x:k2 n,‖fderiv k0 (q0 c a) x w‖*‖x‖)<=C:=by
 have d:Continuous (λ y:k2 n=>‖fderiv k0 c y w‖):=((h.continuous_fderiv (by decide)).clm_apply m2).norm
 have p:ki (λ y:k2 n=>‖fderiv k0 c y w‖):=by
  refine (wI (0:k2 n) 1).of_isClosed_subset (ky _)
    ((jm (λ y hy=>by
     by_contra hn;apply hy;change ‖fderiv k0 c y w‖=0;rw[m8 k0 hn];simp) (ky c)).trans
     (f.trans k01))
 have r:kf (λ y:k2 n=>‖fderiv k0 c y w‖) volume:=d.integrable_of_hasCompactSupport p;refine ⟨∫ y:k2 n,‖fderiv k0 c y w‖,kY λ _=>js _,λ {a} hδ=>?_⟩
 have o (x:k2 n):
    fderiv k0 (q0 c a) x w=a ^ (-(2*n:ℤ))*a⁻¹*fderiv k0 c (a⁻¹•x) w:=by
  have h1:HasFDerivAt (λ z:k2 n=>a⁻¹•z) (a⁻¹•ContinuousLinearMap.id k0 (k2 n)) x:=(wQ x).const_smul a⁻¹
  have h2:HasFDerivAt (λ z:k2 n=>c (a⁻¹•z)) ((fderiv k0 c (a⁻¹•x)).comp (a⁻¹•ContinuousLinearMap.id k0 (k2 n))) x:=(h.differentiable (by decide) (a⁻¹•x)).hasFDerivAt.comp x h1
  have h3:=(h2.const_mul (a ^ (-(2*n:ℤ)))).fderiv;change fderiv k0 (λ z=>a ^ (-(2*n:ℤ))*c (a⁻¹•z)) x w=_;rw[h3];simp only[pN,mx,ContinuousLinearMap.id_apply,mn,jn];ring
 have t (x:k2 n):‖fderiv k0 (q0 c a) x w‖*‖x‖ ≤
    a ^ (-(2*n:ℤ))*‖fderiv k0 c (a⁻¹•x) w‖:=by
  by_cases hx:x∈tsupport (q0 c a)
  . have q:‖x‖ < a:=by simpa[mL,wx] using zD f hδ hx
    rw[o x,jt,jt,jQ,jQ,abs_of_pos (zpow_pos hδ _),abs_of_pos (wz.mpr hδ)]
    have h1:a⁻¹*‖x‖<=1:=by
     have:=kA q.le (inv_nonneg.mpr hδ.le)
     rwa[mS hδ.ne'] at this
    calc
     a ^ (-(2*n:ℤ))*a⁻¹*‖fderiv k0 c (a⁻¹•x) w‖*‖x‖
      = a ^ (-(2*n:ℤ))*‖fderiv k0 c (a⁻¹•x) w‖*(a⁻¹*‖x‖):=by ring
     _<=a ^ (-(2*n:ℤ))*‖fderiv k0 c (a⁻¹•x) w‖*1:=kA h1 (by positivity)
     _=_:=w8 _
  . rw[m8 k0 hx,zero_apply,ju,w9];positivity
 have l:kf (λ x:k2 n=>‖fderiv k0 (q0 c a) x w‖*‖x‖) volume:=by
  have v:ki (λ x:k2 n=>‖fderiv k0 (q0 c a) x w‖*‖x‖):=(qp f hδ).of_isClosed_subset (ky _)
     (jm (λ x hx=>by
      by_contra hn;apply hx;change ‖fderiv k0 (q0 c a) x w‖*‖x‖=0;rw[m8 k0 hn,zero_apply,ju,w9])
      (ky _))
  exact ((((q6 h a).continuous_fderiv (by decide)).clm_apply
    m2).norm.mul continuous_norm).integrable_of_hasCompactSupport v
 have i:kf (λ x:k2 n=>a ^ (-(2*n:ℤ))*‖fderiv k0 c (a⁻¹•x) w‖) volume:=(r.comp_smul (inv_ne_zero hδ.ne')).const_mul _;refine (kX l i t).trans_eq ?_
 rw[kT,Measure.integral_comp_inv_smul volume (λ y=>‖fderiv k0 c y w‖) a,q2w,jn,abs_of_pos (pow_pos hδ _),
  show (-(2*n:ℤ))=-((2*n:ℕ):ℤ) by push_cast;rfl,
  zpow_neg,zpow_natCast,<- mZ,mS (pow_pos hδ _).ne',w7]
lemma q1J{K:k2 n->k2 n->k1}{φ:k2 n->k0}{g:k2 n->k1}(l:Continuous φ)(c:∀ z,0<=φ z)(h7:kf φ volume)(r:kh g volume)(hl:kf (λ y=>‖g y‖^2) volume)(hc:∀ x,kh (λ y=>K x y*g y) volume)(hd:kh (λ x=>∫ y,K x y*g y) volume)(h8:∀ x y,‖K x y‖<=φ (x-y)):kf (λ x=>‖∫ y,K x y*g y‖^2) volume/\(∫ x,‖∫ y,K x y*g y‖^2)<=(∫ z,φ z)^2*(∫ y,‖g y‖^2):=by
 let a:k0:=∫ z:k2 n,φ z;let Ig:k0:=∫ y:k2 n,‖g y‖^2;have f:0<=a:=kY c;have hj:0<=Ig:=kY λ _=>jz _;have o:AEMeasurable (λ p:k2 n × k2 n=> ofReal (φ (p.1-p.2)*‖g p.2‖^2)) (volume.prod volume):=((l.measurable.comp measurable_sub).aemeasurable.mul ((r.norm.aemeasurable.pow_const 2).comp_snd)).ennreal_ofReal
 have h3:(∫⁻ x:k2 n,∫⁻ y:k2 n,ofReal (φ (x-y)*‖g y‖^2)) =
   ofReal (a*Ig):=by
  rw[lintegral_lintegral_swap o]
  have hi (y:k2 n):(∫⁻ x:k2 n,ofReal (φ (x-y)*‖g y‖^2)) =
     ofReal a*ofReal (‖g y‖^2):=by
   have he:(λ x:k2 n=>ofReal (φ (x-y)*‖g y‖^2)) =λ x=>ofReal (φ (x-y))*ofReal (‖g y‖^2):=funext λ x=>pW (c (x-y));rw[he,lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,lintegral_sub_right_eq_self (λ z=>ofReal (φ z)) y,<- j2 h7 (ko c)]
  simp_rw[hi];rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,<- j2 hl (ko λ _=>jz _),pW f]
 have hb:∀ᵐ x ∂volume,(∫⁻ y:k2 n,ofReal (φ (x-y)*‖g y‖^2)) < ⊤:=ae_lt_top' (AEMeasurable.lintegral_prod_right' o) (by rw[h3];exact pY.ne)
 have hh:∀ᵐ x ∂volume,ofReal (‖∫ y,K x y*g y‖^2) ≤
     ofReal a*(∫⁻ y:k2 n,ofReal (φ (x-y)*‖g y‖^2)):=by
  filter_upwards [hb] with x hx
  have i:kf (λ y:k2 n=>φ (x-y)) volume:=by
   have h1:kf (λ y:k2 n=>φ (-y)) volume:=h7.comp_neg;have h2:=h1.comp_sub_right x
   exact h2.congr (Eventually.of_forall λ y=>by simp [sub_eq_add_neg])
  have h9:(∫ y:k2 n,φ (x-y))=a:=by
   have h1:(∫ y:k2 n,φ (x-y))=∫ y:k2 n,φ (-y):=by
     simpa[wm,w1] using
      integral_add_right_eq_self (λ y:k2 n=>φ (-y)) (-x)
   rw[h1,integral_neg_eq_self]
  have h6:kf (λ y:k2 n=>φ (x-y)*‖g y‖^2) volume:=by
   refine ⟨((l.comp (m2.sub m3)).aestronglyMeasurable.mul (r.norm.pow 2)),?_⟩
   rwa[hasFiniteIntegral_iff_ofReal (ko λ y=> jB (c _) (jz _))]
  have q:kf (λ y:k2 n=>φ (x-y)*‖g y‖) volume:=by
   refine (i.add h6).mono' ((l.comp (m2.sub m3)).aestronglyMeasurable.mul r.norm) (ko λ y=>?_)
   rw[jQ,jR (jB (c _) (js _))];change φ (x-y)*‖g y‖<=φ (x-y)+φ (x-y)*‖g y‖^2
   have hw:‖g y‖<=1+‖g y‖^2:=by nlinarith [jz (‖g y‖-1)]
   nlinarith [c (x-y)]
  let J:k0:=∫ y:k2 n,φ (x-y)*‖g y‖;let d:k0:=∫ y:k2 n,φ (x-y)*‖g y‖^2;have hn:0<=J:=kY λ y=>jB (c _) (js _);have ho:0<=d:=kY λ y=>jB (c _) (jz _)
  have hu:J^2<=a*d:=by
   have ha (t:k0):0<=t^2*a-2*t*J+d:=by
     have hp:0<=∫ y:k2 n,φ (x-y)*(t-‖g y‖)^2:=kY λ y=>jB (c _) (jz _)
     have hq:(λ y:k2 n=>φ (x-y)*(t-‖g y‖)^2) =λ y=>(t^2*φ (x-y)-2*t*(φ (x-y)*‖g y‖))+φ (x-y)*‖g y‖^2:=funext λ y=>by ring
     have hf:kf (λ y:k2 n=>t^2*φ (x-y)-2*t*(φ (x-y)*‖g y‖)) volume:=(i.const_mul _).sub (q.const_mul _);rw[hq,kV hf h6,kW (i.const_mul _) (q.const_mul _),kT,kT,h9] at hp;exact hp
   by_cases h0:a=0
   . have hv:J=0:=by
      by_contra hne;have h:=ha ((d+1)/(2*J));have hm:0 < J:=lt_of_le_of_ne hn (Ne.symm hne);rw[h0,wa,w4] at h
      have ht:2*((d+1)/(2*J))*J=d+1:=by field_simp [hm.ne']
      linarith
     rw[hv,h0];norm_num
   . have v:0 < a:=lt_of_le_of_ne f (Ne.symm h0);have h:=ha (J/a)
     have h1:(J/a)^2*a-2*(J/a)*J+d=d-J^2/a:=by field_simp [v.ne'];ring
     rw[h1] at h
     have h2:J^2/a<=d:=by linarith
     exact (div_le_iff₀ v).mp h2 |>.trans_eq (mY _ _)
  have hk:‖∫ y,K x y*g y‖<=J:=by
   refine (norm_integral_le_integral_norm _).trans (kX ?_ q λ y=>?_)
   . exact (q.mono' (hc x).norm (ko λ y=>by rw[jQ,jR (js _),jt];exact kz (h8 x y) (js _)))
   . rw[jt];exact kz (h8 x y) (js _)
  have hg:‖∫ y,K x y*g y‖^2<=a*d:=(jG (js _) hk 2).trans hu
  calc
   ofReal (‖∫ y,K x y*g y‖^2)<=ofReal (a*d):=pX hg
   _=ofReal a*ofReal d:=pW f
   _=ofReal a*(∫⁻ y:k2 n,ofReal (φ (x-y)*‖g y‖^2)):=by rw[j2 h6 (ko λ y=>jB (c _) (jz _))]
 have h4:(∫⁻ x:k2 n,ofReal (‖∫ y,K x y*g y‖^2)) ≤
   ofReal (a^2*Ig):=by
  calc
   (∫⁻ x:k2 n,ofReal (‖∫ y,K x y*g y‖^2))
     ≤ ∫⁻ x:k2 n,ofReal a*(∫⁻ y:k2 n,ofReal (φ (x-y)*‖g y‖^2)):=lintegral_mono_ae hh
   _=ofReal a*(∫⁻ x:k2 n,∫⁻ y:k2 n,ofReal (φ (x-y)*‖g y‖^2)):=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
   _=ofReal a*ofReal (a*Ig):=by rw[h3]
   _=ofReal (a^2*Ig):=by rw[<- pW f,sq,mZ]
 have h5:kf (λ x:k2 n=>‖∫ y,K x y*g y‖^2) volume:=by
  refine ⟨hd.norm.pow 2,?_⟩
  rw[hasFiniteIntegral_iff_ofReal (ko λ _=>jz _)];exact h4.trans_lt pY
 refine ⟨h5,?_⟩
 rw[<- ENNReal.ofReal_le_ofReal_iff (jB (jz a) hj),j2 h5 (ko λ _=>jz _)];exact h4
lemma vQ{E:Type*}[NormedAddCommGroup E][NormedSpace k0 E][NormedSpace k1 E][IsScalarTower k0 k1 E][CompleteSpace E]{d:k2 n->E}(a:ContDiff k0 ∞ d)(p:ki d){g:k2 n->k1}(t:kf g volume)(o:k2 n):HasFDerivAt (λ x=>∫ y:k2 n,g y•d (x-y)) (∫ y:k2 n,g y•fderiv k0 d (o-y)) o:=by
 have h:∃ f:k0,0<=f/\∀ z,‖d z‖<=f:=by obtain ⟨M,hM⟩:=a.continuous.bounded_above_of_compact_support p;exact ⟨max M 0,jJ _ _,λ z=>(hM z).trans (jI _ _)⟩
 have l:ki (fderiv k0 d):=
   p.of_isClosed_subset (ky _) (jm (λ z hz=>by by_contra hn;exact hz (m8 k0 hn)) (ky d))
 have i:∃ c:k0,0<=c/\∀ z,‖fderiv k0 d z‖<=c:=by
   obtain ⟨M,hM⟩:=(a.continuous_fderiv (by decide)).bounded_above_of_compact_support l
   exact ⟨max M 0,jJ _ _,λ z=>(hM z).trans (jI _ _)⟩
 obtain ⟨f,h4,r⟩:=h;obtain ⟨c,h3,h0⟩:=i;refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜:=k0) (s:=Set.univ) (F:=λ x y=>g y•d (x-y)) (F':=λ x y=>g y•fderiv k0 d (x-y)) (bound:=λ y=>c*‖g y‖) Filter.univ_mem ?_ ?_ ?_ ?_ (t.norm.const_mul c) ?_
 . refine ko λ x=>
    t.aestronglyMeasurable.smul (a.continuous.comp (m2.sub m3)).aestronglyMeasurable
 . refine (t.norm.const_mul f).mono'
    (t.aestronglyMeasurable.smul (a.continuous.comp (m2.sub m3)).aestronglyMeasurable)
    (ko λ y=>?_)
   rw[jv,mY];exact kz (r _) (js _)
 . exact t.aestronglyMeasurable.smul
    ((a.continuous_fderiv (by decide)).comp (m2.sub m3)).aestronglyMeasurable
 . refine ko λ y x _=>?_
   rw[jv,mY];exact kz (h0 _) (js _)
 . refine ko λ y x _=>?_
   have h1:HasFDerivAt (λ z:k2 n=>d (z-y)) (fderiv k0 d (x-y)) x:=by
    have hs:HasFDerivAt (λ z:k2 n=>z-y) (ContinuousLinearMap.id k0 (k2 n)) x:=by rw[pk];simp
    have h2:=(a.differentiable (by decide) (x-y)).hasFDerivAt.comp x hs
    simpa[pP] using h2
   let L:E →L[k0] E:=(g y•ContinuousLinearMap.id k1 E).restrictScalars k0
   have hL:HasFDerivAt L L (d (x-y)):=by rw[pk];simp
   have q:=hL.comp x h1
   have heq:L.comp (fderiv k0 d (x-y))=g y•fderiv k0 d (x-y):=by ext v;rfl
   rwa[heq] at q
lemma q1O{E:Type*}[NormedAddCommGroup E][NormedSpace k0 E][NormedSpace k1 E][IsScalarTower k0 k1 E][CompleteSpace E]{d:k2 n->E}(a:ContDiff k0 ∞ d)(c:ki d){g:k2 n->k1}(f:kf g volume):Continuous (λ x:k2 n=>∫ y:k2 n,g y•d (x-y)):=wR.mpr λ x=>(vQ a c f x).continuousAt
lemma q1g:∀(m:ℕ) {E:Type*} [NormedAddCommGroup E] [NormedSpace k0 E] [NormedSpace k1 E] [IsScalarTower k0 k1 E] [CompleteSpace E] {c:k2 n->E},ContDiff k0 ∞ c->ki c->{g:k2 n->k1}->kf g volume->ContDiff k0 m (λ x:k2 n=>∫ y:k2 n,g y•c (x-y))
 | 0,_,_,_,_,_,_,_,hψs,hψc,_,hg=>
   contDiff_zero.mpr (q1O hψs hψc hg)
 | m+1,_,_,_,_,_,_,c,hψs,hψc,g,hg=>by
   rw[Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
   refine ⟨λ x=>(vQ hψs hψc hg x).differentiableAt,by simp,?_⟩
   have d:fderiv k0 (λ x:k2 n=>∫ y:k2 n,g y•c (x-y)) =λ x=>∫ y:k2 n,g y•fderiv k0 c (x-y):=funext λ x=>(vQ hψs hψc hg x).fderiv;rw[d];have a:ContDiff k0 ∞ (fderiv k0 c):=(jY.mp hψs).2
   have f:ki (fderiv k0 c):=
    hψc.of_isClosed_subset (ky _) (jm (λ z hz=>by by_contra hn;exact hz (m8 k0 hn)) (ky c))
   exact q1g m a f hg
def q2(a:k2 n->k0)(c:k0)(g:k2 n->k1)(x:k2 n):k1:=∫ y:k2 n,(q0 a c (x-y):k1)*g y
lemma qP{a:k2 n->k0}(i:ContDiff k0 ∞ a)(h:tsupport a⊆ball (0:k2 n) 1){c:k0}(l:0 < c){g:k2 n->k1}(o:kf g volume):ContDiff k0 ∞ (q2 a c g):=by
 have heq:q2 a c g=λ x=>∫ y:k2 n,g y•(q0 a c (x-y):k1):=by funext x;unfold q2;refine integral_congr_ae (Eventually.of_forall λ y=>by simp [mul_comm])
 rw[heq,contDiff_infty];intro m;have d:ContDiff k0 ∞ (λ z:k2 n=>(q0 a c z:k1)):=k6.contDiff.comp (q6 i c)
 have f:ki (λ z:k2 n=>(q0 a c z:k1)):=(qp h l).of_isClosed_subset (ky _)
   (jm (λ z hz=>by by_contra hn;apply hz;change (q0 a c z:k1)=0;rw[kv hn,j9]) (ky _))
 exact q1g m d f o
lemma q17{c:k2 n->k0}(i:ContDiff k0 ∞ c)(l:tsupport c⊆ball (0:k2 n) 1){a:k0}(p:0 < a){g:k2 n->k1}(q:kf g volume)(x w:k2 n):fderiv k0 (q2 c a g) x w =∫ y:k2 n,(fderiv k0 (q0 c a) (x-y) w:k1)*g y:=by
 have d:ContDiff k0 ∞ (λ z:k2 n=>(q0 c a z:k1)):=k6.contDiff.comp (q6 i a)
 have h:ki (λ z:k2 n=>(q0 c a z:k1)):=(qp l p).of_isClosed_subset (ky _)
   (jm (λ z hz=>by by_contra hn;apply hz;change (q0 c a z:k1)=0;rw[kv hn,j9]) (ky _))
 have heq:q2 c a g=λ z=>∫ y:k2 n,g y•(q0 c a (z-y):k1):=by funext z;unfold q2;refine integral_congr_ae (Eventually.of_forall λ y=>by simp [mul_comm])
 rw[heq,(vQ d h q x).fderiv]
 have o:kf (λ y:k2 n=>g y•fderiv k0 (λ z:k2 n=>(q0 c a z:k1)) (x-y)) volume:=by
  have f:ki (fderiv k0 (λ z:k2 n=>(q0 c a z:k1))):=
   h.of_isClosed_subset (ky _) (jm (λ z hz=>by by_contra hn;exact hz (m8 k0 hn)) (ky _))
  obtain ⟨M,r⟩:=(d.continuous_fderiv (by decide)).bounded_above_of_compact_support f
  refine (q.norm.const_mul (max M 0)).mono' (q.aestronglyMeasurable.smul ((d.continuous_fderiv (by decide)).comp
    (m2.sub m3)).aestronglyMeasurable)
   (ko λ y=>?_)
  rw[jv,mY];exact kz ((r _).trans (jI _ _)) (js _)
 rw[ContinuousLinearMap.integral_apply o w];refine kU (ko λ y=>?_)
 have t:=(ke (x-y) ((q6 i a).differentiable (by decide) (x-y)).hasFDerivAt).fderiv
 change g y*(fderiv k0 (k6∘q0 c a) (x-y) w)=_;rw[t];simp only[mx,Complex.ofRealCLM_apply,mY]
lemma zy{f:k2 n->k0}(c:tsupport f⊆ball (0:k2 n) 1){a:k0}(h:0 < a){L:Set (k2 n)}(hL:kk L){g:k2 n->k1}(o:∀ᵐ y ∂volume,y∉L->g y=0):tsupport (q2 f a g)⊆{x:k2 n | ∃ y∈L,dist x y<=a}:=by
 have q:km {x:k2 n | ∃ y∈L,dist x y<=a}:=by
   have heq:{x:k2 n | ∃ y∈L,dist x y<=a} =
      (λ p:k2 n × k2 n=>p.1+p.2) '' (L ×ˢ closedBall (0:k2 n) a):=by
    ext x;constructor
    . rintro ⟨y,d,hd⟩;refine ⟨(y,x-y),⟨d,?_⟩,wn y x⟩
      simpa[mK,mH] using hd
    . rintro ⟨⟨y,z⟩,⟨d,hz⟩,rfl⟩;refine ⟨y,d,?_⟩
      simpa[mK,mH] using hz
   rw[heq];exact ((hL.prod (wI (0:k2 n) a)).image (wM.add wN)).isClosed
 refine jm (λ x hx=>?_) q
 by_contra hnx;apply hx
 change (∫ y:k2 n,(q0 f a (x-y):k1)*g y)=0;refine integral_eq_zero_of_ae ?_
 filter_upwards [o] with y d
 by_cases hyL:y∈L
 . have v:a < dist x y:=lt_of_not_ge λ l=>hnx ⟨y,hyL,l⟩
   have i:x-y∉tsupport (q0 f a):=λ r=>by
    have t:dist x y < a:=by simpa[mL,mH] using zD c h r
    linarith
   rw[kv i,j9,w9];rfl
 . rw[d hyL,wa];rfl
lemma q04{L:Set (k2 n)}(f:kk L){g:k2 n->k1}(a:kh g volume)(c:kf (λ y=>‖g y‖^2) volume)(d:∀ᵐ y ∂volume,y∉L->g y=0):kf g volume:=by
 have h:kf (L.indicator (λ _:k2 n=>(1:k0))) volume:=(integrableOn_const (hs:=f.measure_lt_top.ne)).integrable_indicator f.measurableSet;refine (h.add c).mono' a ?_
 filter_upwards [d] with y hy
 by_cases hyL:y∈L
 . rw[mC,kx hyL];nlinarith [jz (‖g y‖-1)]
 . rw[hy hyL,ju,mC,kw hyL,w6];exact jz _
lemma vh{h:k2 n->k0}(c:ContDiff k0 ∞ h)(o:tsupport h⊆ball (0:k2 n) 1)(d:∀ x,0<=h x)(r:(∫ x:k2 n,h x)=1){i:k0}(f:0 < i){g:k2 n->k1}(a:kf g volume)(q:kf (λ y=>‖g y‖^2) volume):kf (λ x=>‖q2 h i g x‖^2) volume/\(∫ x,‖q2 h i g x‖^2)<=∫ y,‖g y‖^2:=by
 have l:kf (q0 h i) volume:=(q6 c i).continuous.integrable_of_hasCompactSupport (qp o f)
 have p:=q1J (K:=λ x y=>(q0 h i (x-y):k1)) (φ:=q0 h i) (g:=g) (q6 c i).continuous (vF d f) l a.aestronglyMeasurable q (λ x=>((kd ((q6 c i).continuous.comp (m2.sub m3))).aestronglyMeasurable).mul a.aestronglyMeasurable) (qP c o f a).continuous.aestronglyMeasurable (λ x y=>by rw[jh,jQ,jR (vF d f _)])
 rw[vW r f,one_pow,w7] at p;exact p
lemma q1q{c:k2 n->k0}(q:ContDiff k0 ∞ c)(o:tsupport c⊆ball (0:k2 n) 1)(v:∀ x,0<=c x)(h9:(∫ x:k2 n,c x)=1){φ:k2 n->k1}(i:Continuous φ)(f:ki φ){ε:k0}(ho:0 < ε):∃ δ₀>0,∀{a:k0},0 < a->a<=δ₀->(∫ x:k2 n,‖q2 c a φ x-φ x‖^2)<=ε:=by
 have hD:UniformContinuous φ:=f.uniformContinuous_of_continuous i;let d:Set (k2 n):={x:k2 n | ∃ y∈tsupport φ,dist x y<=1}
 have h5:kk d:=by
  have heq:d=(λ p:k2 n × k2 n=>p.1+p.2) ''
      (tsupport φ ×ˢ closedBall (0:k2 n) 1):=by
    ext x;constructor
    . rintro ⟨y,hy,hd⟩
      exact ⟨(y,x-y),⟨hy,by simpa[mK,mH] using hd⟩,wn y x⟩
    . rintro ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
      exact ⟨y,hy,by simpa[mK,mH] using hz⟩
  rw[heq];exact (f.prod (wI (0:k2 n) 1)).image (wM.add wN)
 let M:k0:=(volume d).toReal+1
 have h:0 < M:=by positivity
 let η:k0:=sqrt (ε/M);have ha:0 < η:=jT.mpr (jF ho h);obtain ⟨t,hg,hB⟩:=Metric.uniformContinuous_iff.mp hD η ha;refine ⟨min t 1,jM hg jO,λ {a} hδ hδle=>?_⟩
 have hw:a<=1:=hδle.trans (jL _ _);have hJ:a<=t:=hδle.trans (jK _ _);have l:kf φ volume:=i.integrable_of_hasCompactSupport f;have r:kf (q0 c a) volume:=(q6 q a).continuous.integrable_of_hasCompactSupport (qp o hδ)
 have hE (x:k2 n):‖q2 c a φ x-φ x‖<=η:=by
  have hr:q2 c a φ x-φ x=∫ y:k2 n,(q0 c a (x-y):k1)*(φ y-φ x):=by
    have h1:φ x=∫ y:k2 n,(q0 c a (x-y):k1)*φ x:=by
      rw[integral_mul_const]
      have ht:kf (λ y:k2 n=>q0 c a (x-y)) volume:=((r.comp_neg).comp_sub_right x).congr (Eventually.of_forall λ y=>by simp [sub_eq_add_neg])
      have h2:(∫ y:k2 n,(q0 c a (x-y):k1))=1:=by
       have hc:=k6.integral_comp_comm ht;change (∫ y:k2 n,k6 (q0 c a (x-y)))=1;rw[hc]
       have h3:(∫ y:k2 n,q0 c a (x-y))=∫ y:k2 n,q0 c a (-y):=by
        simpa[wm,w1] using
         integral_add_right_eq_self (λ y:k2 n=>q0 c a (-y)) (-x)
       rw[h3,integral_neg_eq_self,vW h9 hδ];exact j8
      rw[h2,w7]
    have h8:kf (λ y:k2 n=>(q0 c a (x-y):k1)*φ x) volume:=by
      have h2:kf (λ y:k2 n=>q0 c a (x-y)) volume:=by
       have:=(r.comp_neg).comp_sub_right x
       exact this.congr (Eventually.of_forall λ y=>by simp [sub_eq_add_neg])
      exact (k6.integrable_comp h2).mul_const (φ x)
    have h7:kf (λ y:k2 n=>(q0 c a (x-y):k1)*φ y) volume:=by
      obtain ⟨C,hC⟩:=(q6 q a).continuous.bounded_above_of_compact_support (qp o hδ);refine (l.norm.const_mul (max C 0)).mono' ((kd ((q6 q a).continuous.comp (m2.sub m3))).aestronglyMeasurable.mul i.aestronglyMeasurable) (ko λ y=>?_)
      rw[jt,jh];exact kz ((hC _).trans (jI _ _)) (js _)
    conv_lhs=>rw[q2,h1,<- kW h7 h8]
    exact kU (ko λ y=>by ring)
  rw[hr]
  have hk:kf (λ y:k2 n=>q0 c a (x-y)) volume:=by
    have:=(r.comp_neg).comp_sub_right x
    exact this.congr (Eventually.of_forall λ y=>by simp [sub_eq_add_neg])
  have h6 (y:k2 n):‖(q0 c a (x-y):k1)*(φ y-φ x)‖ ≤
      q0 c a (x-y)*η:=by
    by_cases hy:x-y∈tsupport (q0 c a)
    . have hq:dist y x < t:=by
       have h1:‖x-y‖ < a:=by simpa[mL,wx] using zD o hδ hy
       rw[mI,mH];linarith
      rw[jt,jh,jQ,jR (vF v hδ _)]
      exact kA (by simpa[mH] using (hB hq).le)
       (vF v hδ _)
    . rw[kv hy,j9,w9,ju,w9]
  have h0:kf (λ y:k2 n=>‖(q0 c a (x-y):k1)*(φ y-φ x)‖) volume:=(hk.mul_const η).mono' (((kd ((q6 q a).continuous.comp (m2.sub m3))).mul (i.sub m2)).norm.aestronglyMeasurable) (ko λ y=>by rw[jQ,jR (js _)];exact h6 y)
  refine (norm_integral_le_integral_norm _).trans ((kX h0 (hk.mul_const η) h6).trans_eq ?_)
  rw[integral_mul_const]
  have h3:(∫ y:k2 n,q0 c a (x-y))=1:=by
    have h4:(∫ y:k2 n,q0 c a (x-y))=∫ y:k2 n,q0 c a (-y):=by
      simpa[wm,w1] using
       integral_add_right_eq_self (λ y:k2 n=>q0 c a (-y)) (-x)
    rw[h4,integral_neg_eq_self,vW h9 hδ]
  rw[h3,w7]
 have hp (x:k2 n)(hx:x∉d):‖q2 c a φ x-φ x‖^2=0:=by
  have hF:q2 c a φ x=0:=by
    apply kv
    intro hm;have h1:=zy o hδ f (ko λ y hy=>kv hy) hm;obtain ⟨y,hy,hd⟩:=h1;exact hx ⟨y,hy,hd.trans hw⟩
  have hv:φ x=0:=kv λ hm=>hx ⟨x,hm,by simp⟩
  simp [hF,hv]
 have hb (x:k2 n):‖q2 c a φ x-φ x‖^2<=d.indicator (λ _=>η^2) x:=by
  by_cases hx:x∈d
  . rw[kx hx];exact jG (js _) (hE x) 2
  . rw[kw hx,hp x hx]
 have hi:kf (λ x:k2 n=>‖q2 c a φ x-φ x‖^2) volume:=by
  have h1:=(vh q o v h9 hδ l (i.norm.pow 2 |>.integrable_of_hasCompactSupport
    (f.of_isClosed_subset (ky _) (jm (λ x hx=>by
      by_contra hn;apply hx;change ‖φ x‖^2=0;rw[kv hn];simp)
      (ky φ))))).1
  have h2:kf (λ x:k2 n=>‖φ x‖^2) volume:=(i.norm.pow 2).integrable_of_hasCompactSupport (f.of_isClosed_subset (ky _)
      (jm (λ x hx=>by
       by_contra hn;apply hx;change ‖φ x‖^2=0;rw[kv hn];simp)
       (ky φ)))
  refine ((h1.add h2).const_mul 2).mono' (((qP q o hδ l).continuous.sub i).norm.pow 2).aestronglyMeasurable (ko λ x=>?_)
  rw[jQ,jR (jz _)];change ‖q2 c a φ x-φ x‖^2<=2*(‖q2 c a φ x‖^2+‖φ x‖^2);have hK:=jG (js _) (jx (q2 c a φ x) (φ x)) 2;nlinarith [jz (‖q2 c a φ x‖-‖φ x‖)]
 have hh:kf (d.indicator (λ _:k2 n=>η^2)) volume:=(integrableOn_const (hs:=h5.measure_lt_top.ne)).integrable_indicator h5.measurableSet;refine (kX hi hh hb).trans ?_
 rw[j0 h5.measurableSet,setIntegral_const,jn,Measure.real_def,jU (jE ho.le h.le)]
 have hA:(volume d).toReal<=M:=by dsimp[M];linarith
 calc
  (volume d).toReal*(ε/M)<=M*(ε/M):=kz hA (jE ho.le h.le)
  _=ε:=mU ε h.ne'
lemma zt{d:k2 n->k0}(i:ContDiff k0 ∞ d)(l:tsupport d⊆ball (0:k2 n) 1)(v:∀ x,0<=d x)(h6:(∫ x:k2 n,d x)=1){g:k2 n->k1}(a:kf g volume)(hc:kf (λ y=>‖g y‖^2) volume){ε:k0}(hp:0 < ε):∃ t>0,∀{c:k0},0 < c->c<=t->(∫ x:k2 n,‖q2 d c g x-g x‖^2)<=ε:=by
 have ha:MemLp g (ofReal 2) volume:=by
  rw[show ofReal 2=2 by norm_num,jZ a.aestronglyMeasurable]
  exact hc
 obtain ⟨φ,h5,h0,p,h4⟩:=ha.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num:(0:k0) < 2) (show 0 < ε/12 by positivity)
 have q:MemLp φ 2 volume:=by rwa[show ofReal 2=2 by norm_num] at h4
 have hb:MemLp g 2 volume:=by rwa[show ofReal 2=2 by norm_num] at ha
 have f:kf φ volume:=p.integrable_of_hasCompactSupport h5;have h:kf (λ y:k2 n=>‖g y-φ y‖^2) volume:=(jZ (a.sub f).aestronglyMeasurable).mp (hb.sub q)
 have hg:(∫ y:k2 n,‖g y-φ y‖^2)<=ε/12:=by simpa[Real.rpow_two] using h0
 obtain ⟨t,h8,hd⟩:=q1q i l v h6 p h5 (show 0 < ε/6 by positivity)
 refine ⟨t,h8,λ {c} hδ hδle=>?_⟩
 have hi (x:k2 n):q2 d c g x-g x =
   (q2 d c (g-φ) x+(q2 d c φ x-φ x))-(g x-φ x):=by
  have hm:q2 d c (g-φ) x=q2 d c g x-q2 d c φ x:=by
   unfold q2
   have h9:∃ C,∀ z,‖(q0 d c z:k1)‖<=C:=by
    obtain ⟨C,hC⟩:=(q6 i c).continuous.bounded_above_of_compact_support (qp l hδ)
    exact ⟨max C 0,λ z=>by rw[jh];exact (hC z).trans (jI _ _)⟩
   obtain ⟨C,hC⟩:=h9
   have hn:kf (λ y=>(q0 d c (x-y):k1)*g y) volume:=(a.norm.const_mul C).mono' ((kd ((q6 i c).continuous.comp (m2.sub m3))).aestronglyMeasurable.mul a.aestronglyMeasurable) (ko λ y=>by rw[jt];exact kz (hC _) (js _))
   have hl:kf (λ y=>(q0 d c (x-y):k1)*φ y) volume:=(f.norm.const_mul C).mono' ((kd ((q6 i c).continuous.comp (m2.sub m3))).aestronglyMeasurable.mul p.aestronglyMeasurable) (ko λ y=>by rw[jt];exact kz (hC _) (js _))
   rw[<- kW hn hl]
   exact integral_congr_ae (Eventually.of_forall λ y=>by simp [mul_sub])
  rw[hm];ring
 have h1:=vh i l v h6 hδ (a.sub f) h
 have o:kf (λ x:k2 n=>‖q2 d c φ x-φ x‖^2) volume:=by
  have h3:kf (λ y=>‖φ y‖^2) volume:=(jZ p.aestronglyMeasurable).mp q;have ho:=(vh i l v h6 hδ f h3).1;refine ((ho.add h3).const_mul 2).mono' (((qP i l hδ f).continuous.sub p).norm.pow 2).aestronglyMeasurable (ko λ x=>?_)
  rw[jQ,jR (jz _)];change ‖q2 d c φ x-φ x‖^2<=2*(‖q2 d c φ x‖^2+‖φ x‖^2);have hf:=jG (js _) (jx (q2 d c φ x) (φ x)) 2;nlinarith [jz (‖q2 d c φ x‖-‖φ x‖)]
 have hh (x:k2 n):‖q2 d c g x-g x‖^2 ≤
   3*‖q2 d c (g-φ) x‖^2+3*‖q2 d c φ x-φ x‖^2+3*‖g x-φ x‖^2:=by
  rw[hi x];have hf:‖(q2 d c (g-φ) x+(q2 d c φ x-φ x))-(g x-φ x)‖<=‖q2 d c (g-φ) x‖+‖q2 d c φ x-φ x‖+‖g x-φ x‖:=(jx _ _).trans (wG (jw _ _) wc);have hq:=jG (js _) hf 2;nlinarith [jz (‖q2 d c (g-φ) x‖-‖q2 d c φ x-φ x‖),jz (‖q2 d c (g-φ) x‖-‖g x-φ x‖),jz (‖q2 d c φ x-φ x‖-‖g x-φ x‖)]
 have h7:kf (λ x:k2 n=>‖q2 d c g x-g x‖^2) volume:=(((h1.1.const_mul 3).add (o.const_mul 3)).add (h.const_mul 3)).mono' (((qP i l hδ a).continuous.aestronglyMeasurable.sub a.aestronglyMeasurable).norm.pow 2) (ko λ x=>by rw[jQ,jR (jz _)];exact hh x)
 have r:kf (λ x:k2 n=>3*‖q2 d c (g-φ) x‖^2+3*‖q2 d c φ x-φ x‖^2) volume:=(h1.1.const_mul 3).add (o.const_mul 3);refine (kX h7 (r.add (h.const_mul 3)) hh).trans ?_
 change (∫ x:k2 n,(3*‖q2 d c (g-φ) x‖^2+3*‖q2 d c φ x-φ x‖^2)+3*‖g x-φ x‖^2)<=ε;rw[kV r (h.const_mul 3),kV (h1.1.const_mul 3) (o.const_mul 3),kT,kT,kT];have h1':(∫ x:k2 n,‖q2 d c (g-φ) x‖^2)<=∫ y:k2 n,‖g y-φ y‖^2:=h1.2;have h2':=hd hδ hδle;linarith
lemma q0V{c:k2 n->k0}(d:ContDiff k0 ∞ c)(_hρt:tsupport c⊆ball (0:k2 n) 1){a:k0}(_hδ:0 < a){φ:k2 n->k1}(f:ContDiff k0 ∞ φ)(h:ki φ)(x w:k2 n):(∫ y:k2 n,(fderiv k0 (q0 c a) (x-y) w:k1)*φ y) =q2 c a (λ y=>fderiv k0 φ y w) x:=by
 have o:ContDiff k0 ∞ (λ y:k2 n=>(q0 c a (x-y):k1)):=k6.contDiff.comp ((q6 d a).comp (m5.sub m6))
 have i (y:k2 n):fderiv k0 (λ z:k2 n=>(q0 c a (x-z):k1)) y w =
    - (fderiv k0 (q0 c a) (x-y) w:k1):=by
  have q:HasFDerivAt (λ z:k2 n=>x-z) (- ContinuousLinearMap.id k0 (k2 n)) y:=by simpa using (wP (x:k2 n) y).sub (wQ (𝕜:=k0) y)
  have h2:=ke y (((q6 d a).differentiable (by decide) (x-y)).hasFDerivAt.comp y q)
  have p:=mw (λ L:k2 n →L[k0] k1=>L w) h2.fderiv;change fderiv k0 (k6∘q0 c a∘λ z=>x-z) y w=_;rw[p];simp [ContinuousLinearMap.comp_apply]
 have l:=q26 isOpen_univ o.contDiffOn f h (Set.subset_univ _) w;simp only[Measure.restrict_univ] at l;rw[q2,l,<- kZ];refine kU (ko λ y=>?_)
 dsimp only;rw[i y];ring
lemma q2C{U K:Set (k2 n)}(q:kl U)(r:kk K)(o:K⊆U):∃ c:k2 n->k0,ContDiff k0 ∞ c/\ki c/\tsupport c⊆U/\(∀ x∈K,c x=1):=by
 refine r.induction_on ?_ ?_ ?_ ?_
 . refine ⟨0,contDiff_const,by simp [HasCompactSupport],by simp,λ _ h=>h.elim⟩
 . rintro s t hst ⟨c,h1,h2,h3,h4⟩;exact ⟨c,h1,h2,h3,λ x hx=>h4 x (hst hx)⟩
 . rintro s t ⟨ψ₁,hs₁,hc₁,ht₁,he₁⟩ ⟨ψ₂,hs₂,hc₂,ht₂,he₂⟩;let c:=λ x=>ψ₁ x+ψ₂ x-ψ₁ x*ψ₂ x
   have a:tsupport c⊆tsupport ψ₁ ∪ tsupport ψ₂:=by
     refine jm (λ x hx=>?_) ((ky ψ₁).union (ky ψ₂))
     by_contra hn;rw[Set.mem_union,not_or] at hn;apply hx
     change ψ₁ x+ψ₂ x-ψ₁ x*ψ₂ x=0;rw[kv hn.1,kv hn.2];ring
   refine ⟨c,(hs₁.add hs₂).sub (hs₁.mul hs₂),(hc₁.union hc₂).of_isClosed_subset (ky _) a,a.trans (Set.union_subset ht₁ ht₂),?_⟩
   rintro x (hx | hx)
   . dsimp only[c];rw[he₁ x hx];ring
   . dsimp only[c];rw[he₂ x hx];ring
 . intro x hx;obtain ⟨b,i,l,d,_,f⟩:=ps (n:=⊤) (q.mem_nhds (o hx));let g:=λ y=>smoothTransition (2*b y);have p:ContDiff k0 ∞ g:=Real.smoothTransition.contDiff.comp (m5.mul d)
   have a:tsupport g⊆tsupport b:=
     jm (λ y hy=>by
      by_contra hn;apply hy;change smoothTransition (2*b y)=0;rw[kv hn,wa];exact Real.smoothTransition.zero_of_nonpos wc)
      (ky b)
   let s:={y:k2 n | 1 < 2*b y}
   have hs:s∈nhds x:=(m2.mul d.continuous).continuousAt.eventually (Ioi_mem_nhds (by change 1 < 2*b x;rw[f];norm_num))
   refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,g,p,l.of_isClosed_subset (ky _) a,a.trans i,λ y hy=>Real.smoothTransition.one_of_one_le (le_of_lt hy)⟩
lemma vA{f:k2 n->k0}(i:ContDiff k0 ∞ f)(p:tsupport f⊆ball (0:k2 n) 1){m:k2 n->k1}(v:ContDiff k0 ∞ m)(h5:ki m)(w:k2 n){c:k0}(t:0 < c){h:k2 n->k1}(hh:kf h volume)(x:k2 n):fderiv k0 (λ z=>m z*q2 f c h z) x w-∫ y:k2 n,(fderiv k0 (q0 f c) (x-y) w:k1)*(m y*h y) =fderiv k0 m x w*q2 f c h x +∫ y:k2 n,((fderiv k0 (q0 f c) (x-y) w:k1)*(m x-m y))*h y:=by
 obtain ⟨h1,q⟩:=v.continuous.bounded_above_of_compact_support h5;let a:k0:=max h1 0;have o:0<=a:=jJ _ _;have l (z:k2 n):‖m z‖<=a:=(q z).trans (jI _ _)
 rw[m9 (v.differentiable (by decide) x)
  ((qP i p t hh).differentiable (by decide) x)]
 simp only[add_apply,pN,jn];rw[q17 i p t hh x w,<- kT]
 have r:∃ B:k0,0<=B/\∀ z,‖(fderiv k0 (q0 f c) z w:k1)‖<=B:=by
  have h8:ki (λ z=>fderiv k0 (q0 f c) z w):=(qp p t).of_isClosed_subset (ky _)
    (jm (λ z hz=>by by_contra hn;apply hz;change fderiv k0 (q0 f c) z w=0;rw[m8 k0 hn,zero_apply]) (ky _))
  obtain ⟨B,hB⟩:=(((q6 i c).continuous_fderiv (by decide)).clm_apply
   m2).bounded_above_of_compact_support h8
  exact ⟨max B 0,jJ _ _,λ z=>by rw[jh];exact (hB z).trans (jI _ _)⟩
 obtain ⟨B,h0,hB⟩:=r
 have d:Continuous (λ y:k2 n=>(fderiv k0 (q0 f c) (x-y) w:k1)):=kd ((((q6 i c).continuous_fderiv (by decide)).clm_apply m2).comp
    (m2.sub m3))
 have h7:kf (λ y:k2 n=>m x*((fderiv k0 (q0 f c) (x-y) w:k1)*h y)) volume:=(hh.norm.const_mul (a*B)).mono' (m1.mul (d.aestronglyMeasurable.mul hh.aestronglyMeasurable))
   (ko λ y=>by
    rw[jt,jt]
    calc ‖m x‖*(‖(fderiv k0 (q0 f c) (x-y) w:k1)‖*‖h y‖)
      ≤ a*(B*‖h y‖):=jH (l x) (kz (hB _) (js _)) (by positivity) o
     _=a*B*‖h y‖:=by ring)
 have h6:kf (λ y:k2 n=>(fderiv k0 (q0 f c) (x-y) w:k1)*(m y*h y)) volume:=(hh.norm.const_mul (B*a)).mono' (d.aestronglyMeasurable.mul (v.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable))
   (ko λ y=>by
    rw[jt,jt]
    calc ‖(fderiv k0 (q0 f c) (x-y) w:k1)‖*(‖m y‖*‖h y‖)
      ≤ B*(a*‖h y‖):=jH (hB _) (kz (l y) (js _)) (by positivity) h0
     _=B*a*‖h y‖:=by ring)
 rw[w1 (∫ y:k2 n,m x*((fderiv k0 (q0 f c) (x-y) w:k1)*h y)),add_sub_assoc,<- kW h7 h6,mY (q2 f c h x)];congr 1
 exact kU (ko λ y=>by ring)
lemma q0z{f:k2 n->k0}(i:ContDiff k0 ∞ f)(l:tsupport f⊆ball (0:k2 n) 1)(hf:∀ x,0<=f x)(hp:(∫ x:k2 n,f x)=1){m:k2 n->k1}(r:ContDiff k0 ∞ m)(hg:ki m)(w:k2 n):∃ CF:k0,0<=CF/\∀{d:k0},0 < d->∀{h:k2 n->k1},kf h volume->kf (λ y=>‖h y‖^2) volume->kf (λ x:k2 n=>‖fderiv k0 (λ z=>m z*q2 f d h z) x w-∫ y:k2 n,(fderiv k0 (q0 f d) (x-y) w:k1)*(m y*h y)‖^2) volume/\(∫ x:k2 n,‖fderiv k0 (λ z=>m z*q2 f d h z) x w-∫ y:k2 n,(fderiv k0 (q0 f d) (x-y) w:k1)*(m y*h y)‖^2)<=CF*∫ y:k2 n,‖h y‖^2:=by
 obtain ⟨hk,hc⟩:=r.continuous.bounded_above_of_compact_support hg;let he:k0:=max hk 0;have h8 (x:k2 n):‖m x‖<=he:=(hc x).trans (jI _ _)
 have h9:ki (fderiv k0 m):=
  hg.of_isClosed_subset (ky _) (jm (λ x hx=>by by_contra hn;exact hx (m8 k0 hn)) (ky m))
 obtain ⟨hj,hb⟩:=(r.continuous_fderiv (by decide)).bounded_above_of_compact_support h9
 let a:k0:=max hj 0;have h0:0<=a:=jJ _ _;have p (x:k2 n):‖fderiv k0 m x‖<=a:=(hb x).trans (jI _ _)
 have h7 (x y:k2 n):‖m x-m y‖<=a*‖x-y‖:=convex_univ.norm_image_sub_le_of_norm_fderiv_le (λ z _=>r.differentiable (by decide) z)
    (λ z _=>p z) (mN y) (mN x)
 obtain ⟨hl,hr,hs⟩:=q1r i l w;let CF:k0:=2*(a*‖w‖)^2+2*(a*hl)^2
 refine ⟨CF,by positivity,λ {d} hδ {h} hh hhl2=>?_⟩
 let comm (x:k2 n):k1:=fderiv k0 (λ z=>m z*q2 f d h z) x w -
    ∫ y:k2 n,(fderiv k0 (q0 f d) (x-y) w:k1)*(m y*h y)
 have c (x:k2 n):=vA i l r hg w hδ hh x;have hi:=vh i l hf hp hδ hh hhl2
 have o:kf (λ x:k2 n=>‖fderiv k0 m x w*q2 f d h x‖^2) volume:=by
  refine (hi.1.const_mul ((a*‖w‖)^2)).mono' ((((r.continuous_fderiv (by decide)).clm_apply m2).mul
     (qP i l hδ hh).continuous).norm.pow 2).aestronglyMeasurable
    (ko λ x=>?_)
  rw[jQ,jR (jz _),jt,jA];have h1:‖fderiv k0 m x w‖<=a*‖w‖:=((fderiv k0 m x).le_opNorm w).trans (kz (p x) (js w));exact kz (jG (js _) h1 2) (jz _)
 have hu:(∫ x:k2 n,‖fderiv k0 m x w*q2 f d h x‖^2) ≤
    (a*‖w‖)^2*∫ y:k2 n,‖h y‖^2:=by
  refine (kX o (hi.1.const_mul ((a*‖w‖)^2)) λ x=>?_).trans ?_
  . rw[jt,jA];have h1:‖fderiv k0 m x w‖<=a*‖w‖:=((fderiv k0 m x).le_opNorm w).trans (kz (p x) (js w));exact kz (jG (js _) h1 2) (jz _)
  . rw[kT];exact kA hi.2 (jz _)
 let φ (z:k2 n):k0:=a*(‖fderiv k0 (q0 f d) z w‖*‖z‖)
 have t:Continuous φ:=m2.mul ((((q6 i d).continuous_fderiv (by decide)).clm_apply
    m2).norm.mul continuous_norm)
 have h4:kf φ volume:=by
  have hv:ki φ:=(qp l hδ).of_isClosed_subset (ky _)
     (jm (λ z hz=>by
      by_contra hn;apply hz;change a*(‖fderiv k0 (q0 f d) z w‖*‖z‖)=0;rw[m8 k0 hn,zero_apply,ju,w9,wa])
      (ky _))
  exact t.integrable_of_hasCompactSupport hv
 have v:Continuous (λ x:k2 n=>
    ∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y):=by
  have heq:(λ x:k2 n=> ∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y) =λ x=>m x*fderiv k0 (q2 f d h) x w -
      ∫ y:k2 n,(m y*h y)•(fderiv k0 (q0 f d) (x-y) w:k1):=by
    funext x;have hd:=c x
    have h1:fderiv k0 (λ z=>m z*q2 f d h z) x w =
      m x*fderiv k0 (q2 f d h) x w+fderiv k0 m x w*q2 f d h x:=by
     rw[m9 (r.differentiable (by decide) x)
      ((qP i l hδ hh).differentiable (by decide) x)]
     simp only[add_apply,pN,jn];ring
    rw[h1] at hd
    have h2:(∫ y:k2 n,(m y*h y)•(fderiv k0 (q0 f d) (x-y) w:k1)) =∫ y:k2 n,(fderiv k0 (q0 f d) (x-y) w:k1)*(m y*h y):=integral_congr_ae (Eventually.of_forall λ y=>by simp [mul_comm])
    rw[h2];linear_combination -hd
  rw[heq]
  have h5:kf (λ y:k2 n=>m y*h y) volume:=(hh.norm.const_mul he).mono' (r.continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable) (ko λ y=>by rw[jt];exact kz (h8 y) (js _))
  have hm:ContDiff k0 ∞ (λ z:k2 n=>(fderiv k0 (q0 f d) z w:k1)):=k6.contDiff.comp (((jY.mp (q6 i d)).2).clm_apply m5)
  have ho:ki (λ z:k2 n=>(fderiv k0 (q0 f d) z w:k1)):=(qp l hδ).of_isClosed_subset (ky _)
     (jm (λ z hz=>by by_contra hn;apply hz;change (fderiv k0 (q0 f d) z w:k1)=0;rw[m8 k0 hn,zero_apply,j9]) (ky _))
  exact (r.continuous.mul (((qP i l hδ hh).continuous_fderiv (by decide)).clm_apply
    m2)).sub (q1O hm ho h5)
 have ha:=q1J (K:=λ x y=>(fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y)) (φ:=φ) (g:=h) t (λ z=>jB h0 (jB (js _) (js _))) h4 hh.aestronglyMeasurable hhl2 (λ x=>(((kd ((((q6 i d).continuous_fderiv (by decide)).clm_apply m2).comp
     (m2.sub m3))).mul (m2.sub r.continuous)).aestronglyMeasurable).mul
     hh.aestronglyMeasurable)
  v.aestronglyMeasurable
  (λ x y=>by
    rw[jt,jh]
    calc ‖fderiv k0 (q0 f d) (x-y) w‖*‖m x-m y‖
      ≤ ‖fderiv k0 (q0 f d) (x-y) w‖*(a*‖x-y‖):=kA (h7 x y) (js _)
     _=φ (x-y):=by dsimp[φ];ring)
 have h6:(∫ z:k2 n,φ z)<=a*hl:=by dsimp only[φ];rw[kT];exact kA (hs hδ) h0
 have hq (x:k2 n):‖comm x‖^2<=2*‖fderiv k0 m x w*q2 f d h x‖^2 +
    2*‖∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y‖^2:=by
  dsimp only[comm];rw[c x];have hy:=jG (js _) (jw (fderiv k0 m x w*q2 f d h x) (∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y)) 2;nlinarith [jz (‖fderiv k0 m x w*q2 f d h x‖-‖∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y‖)]
 have h3:Continuous comm:=by
  have heq:comm=λ x=>fderiv k0 m x w*q2 f d h x +∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y:=funext c;rw[heq]
  exact (((r.continuous_fderiv (by decide)).clm_apply m2).mul
    (qP i l hδ hh).continuous).add v
 have q:kf (λ x:k2 n=>‖comm x‖^2) volume:=((o.const_mul 2).add (ha.1.const_mul 2)).mono' (h3.norm.pow 2).aestronglyMeasurable (ko λ x=>by rw[jQ,jR (jz _)];exact hq x)
 refine ⟨q,(kX q ((o.const_mul 2).add (ha.1.const_mul 2)) hq).trans ?_⟩
 change (∫ x:k2 n,2*‖fderiv k0 m x w*q2 f d h x‖^2 +2*‖∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y‖^2)<=_;rw[kV (o.const_mul 2) (ha.1.const_mul 2),kT,kT]
 have hT2_le':(∫ x:k2 n,‖∫ y:k2 n,((fderiv k0 (q0 f d) (x-y) w:k1)*(m x-m y))*h y‖^2)<=(a*hl)^2*∫ y:k2 n,‖h y‖^2:=ha.2.trans (kz (jG (kY λ _=>by dsimp[φ];positivity)
    h6 2) (kY λ _=>jz _))
 dsimp only[CF];nlinarith
lemma vz{l:k2 n->k0}(i:ContDiff k0 ∞ l)(r:tsupport l⊆ball (0:k2 n) 1)(h5:∀ x,0<=l x)(hm:(∫ x:k2 n,l x)=1){m:k2 n->k1}(hI:ContDiff k0 ∞ m)(x5:ki m)(w:k2 n){g:k2 n->k1}(q:kf g volume)(hW:kf (λ y=>‖g y‖^2) volume){ε:k0}(xL:0 < ε):∃ δ₀>0,∀{c:k0},0 < c->c<=δ₀->kf (λ x:k2 n=>‖fderiv k0 (λ z=>m z*q2 l c g z) x w-∫ y:k2 n,(fderiv k0 (q0 l c) (x-y) w:k1)*(m y*g y)‖^2) volume/\(∫ x:k2 n,‖fderiv k0 (λ z=>m z*q2 l c g z) x w-∫ y:k2 n,(fderiv k0 (q0 l c) (x-y) w:k1)*(m y*g y)‖^2)<=ε:=by
 obtain ⟨xp,xc⟩:=hI.continuous.bounded_above_of_compact_support x5;let f:k0:=max xp 0;have hu (x:k2 n):‖m x‖<=f:=(xc x).trans (jI _ _)
 have xa:ki (fderiv k0 m):=
  x5.of_isClosed_subset (ky _) (jm (λ x hx=>by by_contra hn;exact hx (m8 k0 hn)) (ky m))
 obtain ⟨xo,xb⟩:=(hI.continuous_fderiv (by decide)).bounded_above_of_compact_support xa
 let o:k0:=max xo 0;have hX (x:k2 n):‖fderiv k0 m x‖<=o:=(xb x).trans (jI _ _)
 let comm (c:k0)(h:k2 n->k1)(x:k2 n):k1:=fderiv k0 (λ z=>m z*q2 l c h z) x w -
   ∫ y:k2 n,(fderiv k0 (q0 l c) (x-y) w:k1)*(m y*h y)
 have h0:∀{c:k0} (_hδ:0 < c) {h:k2 n->k1} (_hh:kf h volume) (x:k2 n),comm c h x=fderiv k0 m x w*q2 l c h x +∫ y:k2 n,((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*h y:=λ {_} hδ {_} hh x=>vA i r hI x5 w hδ hh x;obtain ⟨CF,xe,t⟩:=q0z i r h5 hm hI x5 w
 have xh:MemLp g (ofReal 2) volume:=by
  rw[show ofReal 2=2 by norm_num,jZ q.aestronglyMeasurable]
  exact hW
 obtain ⟨a,h9,hF,hD,hC⟩:=xh.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num:(0:k0) < 2)
   (show 0 < ε/(16*(CF+1)) by positivity)
 have h4:MemLp a 2 volume:=by rwa[show ofReal 2=2 by norm_num] at hC
 have hV:MemLp g 2 volume:=by rwa[show ofReal 2=2 by norm_num] at xh
 have v:kf a volume:=hD.integrable_of_hasCompactSupport h9;have hr:kf (λ y=>‖a y‖^2) volume:=(jZ hD.aestronglyMeasurable).mp h4;have hs:kf (λ y=>‖g y-a y‖^2) volume:=(jZ (q.sub v).aestronglyMeasurable).mp (hV.sub h4)
 have xq:(∫ y:k2 n,‖g y-a y‖^2)<=ε/(16*(CF+1)):=by simpa[Real.rpow_two] using hF
 obtain ⟨hj,hg,hA⟩:=zt i r h5 hm v hr (show 0 < ε/(16*(CF+1)) by positivity)
 let φ:k2 n->k1:=q2 l hj a;have hf:ContDiff k0 ∞ φ:=qP i r hg v
 have hl:ki φ:=by
  have hK:=zy r hg h9 (ko λ y hy=>kv hy)
  have xn:kk {x:k2 n | ∃ y∈tsupport a,dist x y<=hj}:=by
   have heq:{x:k2 n | ∃ y∈tsupport a,dist x y<=hj} =
      (λ p:k2 n × k2 n=>p.1+p.2) '' (tsupport a ×ˢ closedBall (0:k2 n) hj):=by
    ext x;constructor
    . rintro ⟨y,hy,hd⟩
      exact ⟨(y,x-y),⟨hy,by simpa[mK,mH] using hd⟩,wn y x⟩
    . rintro ⟨⟨y,z⟩,⟨hy,hz⟩,rfl⟩
      exact ⟨y,hy,by simpa[mK,mH] using hz⟩
   rw[heq];exact (h9.prod (wI (0:k2 n) hj)).image (wM.add wN)
  exact xn.of_isClosed_subset (ky _) hK
 have d:kf φ volume:=hf.continuous.integrable_of_hasCompactSupport hl;have hk:kf (λ y=>‖φ y‖^2) volume:=(vh i r h5 hm hg v hr).1
 have hE:kf (λ y=>‖g y-φ y‖^2) volume:=by
  have hU:MemLp φ 2 volume:=by rw[jZ hf.continuous.aestronglyMeasurable];exact hk
  exact (jZ (q.sub d).aestronglyMeasurable).mp (hV.sub hU)
 have hS:(∫ y:k2 n,‖g y-φ y‖^2)<=ε/(4*(CF+1)):=by
  have xl (y:k2 n):‖g y-φ y‖^2<=2*‖g y-a y‖^2+2*‖φ y-a y‖^2:=by
   have h1:g y-φ y=(g y-a y)-(φ y-a y):=by ring
   rw[h1];have xk:=jG (js _) (jx (g y-a y) (φ y-a y)) 2;nlinarith [jz (‖g y-a y‖-‖φ y-a y‖)]
  have ht:kf (λ y=>‖φ y-a y‖^2) volume:=by
   have hU:MemLp φ 2 volume:=by rw[jZ hf.continuous.aestronglyMeasurable];exact hk
   exact (jZ (d.sub v).aestronglyMeasurable).mp (hU.sub h4)
  refine (kX hE ((hs.const_mul 2).add (ht.const_mul 2)) xl).trans ?_
  change (∫ x:k2 n,2*‖g x-a x‖^2+2*‖φ x-a x‖^2)<=_;rw[kV (hs.const_mul 2) (ht.const_mul 2),kT,kT];have h2:(∫ x:k2 n,‖φ x-a x‖^2)<=ε/(16*(CF+1)):=hA hg wc
  have xU:2*(ε/(16*(CF+1)))+2*(ε/(16*(CF+1)))=ε/(4*(CF+1)):=by field_simp [show CF+1≠0 by positivity];ring
  linarith
 have hp:ContDiff k0 ∞ (λ y=>fderiv k0 φ y w):=((jY.mp hf).2).clm_apply m5
 have hc:ki (λ y=>fderiv k0 φ y w):=
  hl.of_isClosed_subset (ky _) (jm (λ y hy=>by
   by_contra hn;apply hy;change fderiv k0 φ y w=0;rw[m8 k0 hn,zero_apply])
   (ky φ))
 have hL:ContDiff k0 ∞ (λ y=>m y*φ y):=hI.mul hf
 have hH:ki (λ y=>m y*φ y):=
  hl.of_isClosed_subset (ky _) (jm (λ y hy=>by
   by_contra hn;apply hy;change m y*φ y=0;rw[kv hn,wa])
   (ky φ))
 have he:ContDiff k0 ∞ (λ y=>fderiv k0 (λ z=>m z*φ z) y w):=((jY.mp hL).2).clm_apply m5
 have h7:ki (λ y=>fderiv k0 (λ z=>m z*φ z) y w):=
  hH.of_isClosed_subset (ky _) (jm (λ y hy=>by by_contra hn;apply hy;change fderiv k0 (λ z=>m z*φ z) y w=0;rw[m8 k0 hn,zero_apply]) (ky _))
 have ho {F:k2 n->k1}(x0:ContDiff k0 ∞ F)(hN:ki F):kf (λ y=>‖F y‖^2) volume:=(x0.continuous.norm.pow 2).integrable_of_hasCompactSupport
   (hN.of_isClosed_subset (ky _) (jm (λ y hy=>by
    by_contra hn;apply hy;change ‖F y‖^2=0;rw[kv hn];simp)
    (ky F)))
 obtain ⟨hR,x3,xH⟩:=zt i r h5 hm d hk (show 0 < ε/(36*((o*‖w‖)^2+1)) by positivity)
 obtain ⟨hQ,x2,xG⟩:=zt i r h5 hm (hp.continuous.integrable_of_hasCompactSupport hc) (ho hp hc) (show 0 < ε/(36*(f^2+1)) by positivity)
 obtain ⟨hP,x1,xF⟩:=zt i r h5 hm (he.continuous.integrable_of_hasCompactSupport h7) (ho he h7) (show 0 < ε/36 by positivity)
 refine ⟨min hR (min hQ hP),jM x3 (jM x2 x1),λ {c} hδ hδle=>?_⟩
 have xu:c<=hR:=hδle.trans (jK _ _);have xt:c<=hQ:=hδle.trans ((jL _ _).trans (jK _ _));have xs:c<=hP:=hδle.trans ((jL _ _).trans (jL _ _))
 have hJ:∀ x:k2 n,comm c g x=comm c (g-φ) x+comm c φ x:=by
  intro x;rw[h0 hδ q x,h0 hδ (q.sub d) x,h0 hδ d x]
  have xd:∃ B:k0,0<=B/\∀ z,‖(q0 l c z:k1)‖<=B:=by
   obtain ⟨B,hB⟩:=(q6 i c).continuous.bounded_above_of_compact_support (qp r hδ)
   exact ⟨max B 0,jJ _ _,λ z=>by rw[jh];exact (hB z).trans (jI _ _)⟩
  obtain ⟨B,xJ,hB⟩:=xd
  have x6:q2 l c (g-φ) x+q2 l c φ x=q2 l c g x:=by
   unfold q2
   have x9:kf (λ y=>(q0 l c (x-y):k1)*(g-φ) y) volume:=((q.sub d).norm.const_mul B).mono' ((kd ((q6 i c).continuous.comp (m2.sub m3))).aestronglyMeasurable.mul (q.sub d).aestronglyMeasurable) (ko λ y=>by rw[jt];exact kz (hB _) (js _))
   have x8:kf (λ y=>(q0 l c (x-y):k1)*φ y) volume:=(d.norm.const_mul B).mono' ((kd ((q6 i c).continuous.comp (m2.sub m3))).aestronglyMeasurable.mul d.aestronglyMeasurable) (ko λ y=>by rw[jt];exact kz (hB _) (js _))
   rw[<- kV x9 x8]
   exact kU (ko λ y=>by change _*(g y-φ y)+_*φ y=_;ring)
  have hZ:∃ B2:k0,0<=B2/\∀ z,‖(fderiv k0 (q0 l c) z w:k1)‖<=B2:=by
   have xI:ki (λ z=>fderiv k0 (q0 l c) z w):=(qp r hδ).of_isClosed_subset (ky _)
      (jm (λ z hz=>by by_contra hn;apply hz;change fderiv k0 (q0 l c) z w=0;rw[m8 k0 hn,zero_apply]) (ky _))
   obtain ⟨B2,xg⟩:=(((q6 i c).continuous_fderiv (by decide)).clm_apply
    m2).bounded_above_of_compact_support xI
   exact ⟨max B2 0,jJ _ _,λ z=>by rw[jh];exact (xg z).trans (jI _ _)⟩
  obtain ⟨B2,xf,xg⟩:=hZ
  have x7:(∫ y:k2 n,((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*(g y-φ y)) +(∫ y:k2 n,((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*φ y) =
    ∫ y:k2 n,((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*g y:=by
   have hi (h:k2 n->k1)(hh:kf h volume):kf (λ y:k2 n=>((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*h y) volume:=(hh.norm.const_mul (B2*(2*f))).mono' (((kd ((((q6 i c).continuous_fderiv (by decide)).clm_apply m2).comp
        (m2.sub m3))).mul (m2.sub hI.continuous)).aestronglyMeasurable.mul
       hh.aestronglyMeasurable)
      (ko λ y=>by
       rw[jt,jt]
       have xD:‖m x-m y‖<=2*f:=(jx _ _).trans (by linarith [hu x,hu y])
       exact kz (jH (xg _) xD (js _) xf) (js _))
   have hi1':kf (λ y:k2 n=>((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*(g y-φ y)) volume:=hi (g-φ) (q.sub d);rw[<- kV hi1' (hi φ d)]
   exact kU (ko λ y=>by ring)
  have hk_lin':(∫ y:k2 n,((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*(g-φ) y) +(∫ y:k2 n,((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*φ y) =∫ y:k2 n,((fderiv k0 (q0 l c) (x-y) w:k1)*(m x-m y))*g y:=x7;rw[<- x6,<- hk_lin'];ring
 have hw (x:k2 n):comm c φ x =fderiv k0 m x w*(q2 l c φ x-φ x) +m x*(q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w)-(q2 l c (λ y=>fderiv k0 (λ z=>m z*φ z) y w) x -
    fderiv k0 (λ z=>m z*φ z) x w):=by
  dsimp only[comm]
  rw[m9 (hI.differentiable (by decide) x)
   ((qP i r hδ d).differentiable (by decide) x),
   m9 (hI.differentiable (by decide) x) (hf.differentiable (by decide) x)]
  simp only[add_apply,pN,jn];rw[q17 i r hδ d x w,q0V i r hδ hf hl x w,q0V i r hδ hL hH x w];ring
 have hv:(∫ x:k2 n,‖comm c φ x‖^2)<=ε/4:=by
  have xl (x:k2 n):‖comm c φ x‖^2<=3*((o*‖w‖)^2*‖q2 l c φ x-φ x‖^2) +3*(f^2*‖q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w‖^2) +3*‖q2 l c (λ y=>fderiv k0 (λ z=>m z*φ z) y w) x -
      fderiv k0 (λ z=>m z*φ z) x w‖^2:=by
   rw[hw x]
   have ha:‖fderiv k0 m x w*(q2 l c φ x-φ x)‖<=(o*‖w‖)*‖q2 l c φ x-φ x‖:=by rw[jt];exact kz (((fderiv k0 m x).le_opNorm w).trans (kz (hX x) (js w))) (js _)
   have hb:‖m x*(q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w)‖ ≤
      f*‖q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w‖:=by
    rw[jt];exact kz (hu x) (js _)
   set cA:=‖fderiv k0 m x w*(q2 l c φ x-φ x)‖;set cB:=‖m x*(q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w)‖
   set cC:=‖q2 l c (λ y=>fderiv k0 (λ z=>m z*φ z) y w) x -
    fderiv k0 (λ z=>m z*φ z) x w‖
   set e:=fderiv k0 m x w*(q2 l c φ x-φ x) +m x*(q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w) -
    (q2 l c (λ y=>fderiv k0 (λ z=>m z*φ z) y w) x-fderiv k0 (λ z=>m z*φ z) x w)
   have xk:‖e‖<=cA+cB+cC:=(jx _ _).trans (wG (jw _ _) wc)
   have xM:‖e‖^2<=3*cA^2+3*cB^2+3*cC^2:=by
    have:=jG (js _) xk 2
    nlinarith [jz (cA-cB),jz (cA-cC),jz (cB-cC)]
   have xT:cA^2<=(o*‖w‖)^2*‖q2 l c φ x-φ x‖^2:=by rw[<- jA];exact jG (js _) ha 2
   have xg:cB^2<=f^2*‖q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w‖^2:=by rw[<- jA];exact jG (js _) hb 2
   linarith
  have h6 {F:k2 n->k1}(x0:ContDiff k0 ∞ F)(hN:ki F):
    kf (λ x:k2 n=>‖q2 l c F x-F x‖^2) volume:=by
   have xw:kf F volume:=x0.continuous.integrable_of_hasCompactSupport hN;have xj:=ho x0 hN;have xE:=(vh i r h5 hm hδ xw xj).1
   refine ((xE.add xj).const_mul 2).mono' (((qP i r hδ xw).continuous.sub x0.continuous).norm.pow 2).aestronglyMeasurable
    (ko λ x=>by
      rw[jQ,jR (jz _)];change ‖q2 l c F x-F x‖^2<=2*(‖q2 l c F x‖^2+‖F x‖^2)
      have:=jG (js _) (jx (q2 l c F x) (F x)) 2
      nlinarith [jz (‖q2 l c F x‖-‖F x‖)])
  have x9:=((h6 hf hl).const_mul ((o*‖w‖)^2)).const_mul 3;have x8:=((h6 hp hc).const_mul (f^2)).const_mul 3;have xv:=(h6 he h7).const_mul 3;have xi:kf (λ x:k2 n=>3*((o*‖w‖)^2*‖q2 l c φ x-φ x‖^2) +3*(f^2*‖q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w‖^2)) volume:=x9.add x8;refine (kX (t hδ d hk).1 (xi.add xv) xl).trans ?_
  change (∫ x:k2 n,(3*((o*‖w‖)^2*‖q2 l c φ x-φ x‖^2) +3*(f^2*‖q2 l c (λ y=>fderiv k0 φ y w) x-fderiv k0 φ x w‖^2)) +3*‖q2 l c (λ y=>fderiv k0 (λ z=>m z*φ z) y w) x-fderiv k0 (λ z=>m z*φ z) x w‖^2)<=_;rw[kV xi xv,kV x9 x8,kT,kT,kT,kT,kT];have h1:=xH hδ xu;have h2:=xG hδ xt;have h3:=xF hδ xs
  have xP:(o*‖w‖)^2*(ε/(36*((o*‖w‖)^2+1)))<=ε/36:=by
   have hG:0 < (o*‖w‖)^2+1:=by positivity
   have xm:(o*‖w‖)^2<=(o*‖w‖)^2+1:=by linarith
   calc
    (o*‖w‖)^2*(ε/(36*((o*‖w‖)^2+1)))
      ≤ ((o*‖w‖)^2+1)*(ε/(36*((o*‖w‖)^2+1))):=kz xm (by positivity)
    _=ε/36:=by field_simp [hG.ne']
  have xO:f^2*(ε/(36*(f^2+1)))<=ε/36:=by
   have hG:0 < f^2+1:=by positivity
   have xm:f^2<=f^2+1:=by linarith
   calc
    f^2*(ε/(36*(f^2+1)))<=(f^2+1)*(ε/(36*(f^2+1))):=kz xm (by positivity)
    _=ε/36:=by field_simp [hG.ne']
  have h1':=kA h1 (jz (o*‖w‖));have h2':=kA h2 (jz f);linarith
 have hY:=t hδ q hW;have hq:=t hδ (q.sub d) hE;have hM:=t hδ d hk
 have hT (x:k2 n):‖comm c g x‖^2<=2*‖comm c (g-φ) x‖^2+2*‖comm c φ x‖^2:=by rw[hJ x];have xk:=jG (js _) (jw (comm c (g-φ) x) (comm c φ x)) 2;nlinarith [jz (‖comm c (g-φ) x‖-‖comm c φ x‖)]
 refine ⟨hY.1,(kX hY.1 ((hq.1.const_mul 2).add (hM.1.const_mul 2)) hT).trans ?_⟩
 change (∫ x:k2 n,2*‖comm c (g-φ) x‖^2+2*‖comm c φ x‖^2)<=_;rw[kV (hq.1.const_mul 2) (hM.1.const_mul 2),kT,kT]
 have x4:CF*(∫ y:k2 n,‖g y-φ y‖^2)<=ε/4:=by
  have h1:=kA hS xe
  have hG:0 < CF+1:=by positivity
  calc
   CF*(∫ y:k2 n,‖g y-φ y‖^2)<=CF*(ε/(4*(CF+1))):=h1
   _<=(CF+1)*(ε/(4*(CF+1))):=kz (by linarith) (by positivity)
   _=ε/4:=by field_simp [hG.ne']
 have hcb_sub':(∫ x:k2 n,‖comm c (g-φ) x‖^2)<=CF*∫ y:k2 n,‖g y-φ y‖^2:=hq.2
 exact (wG (kA (hcb_sub'.trans x4) jN) (kA hv jN)).trans_eq (by ring)
lemma q21{α:Type*}[SeminormedAddCommGroup α](a b:α):‖a+b‖^2<=2*‖a‖^2+2*‖b‖^2:=by have h:=jG (js _) (jw a b) 2;nlinarith [jz (‖a‖-‖b‖)]
lemma q16{α:Type*}[SeminormedAddCommGroup α](a b:α):‖a-b‖^2<=2*‖a‖^2+2*‖b‖^2:=by have h:=jG (js _) (jx a b) 2;nlinarith [jz (‖a‖-‖b‖)]
end Mollifier
section WeakRegularity
open Filter Set MeasureTheory
open scoped ComplexConjugate
lemma zf(r:k1):r•(0:qi n k)=0:=by ext v;simp
lemma q3i(a:qi n k):(0:k1)•a=0:=by ext v;simp
lemma q3B(r:k1)(a b:qi n k):r•a-r•b=r•(a-b):=by ext v;simp [mul_sub]
lemma q3C(r s:k1)(a:qi n k):(r+s)•a=r•a+s•a:=by ext v;simp [add_mul]
lemma zK:q1 (0:(Fin k->k3 n)->k1)=0:=by ext v;simp [q1]
lemma q1l(G:Matrix (k3 n) (k3 n) k0):qW G (0:(Fin k->k3 n)->k1)=0:=by ext v;simp [qW,q1]
lemma q37(A:k2 n →L[k0] k2 n)(α:k2 n →L[k0] k1)(a:qi n k):(z6 α a).compContinuousLinearMap A=z6 (α.comp A) (a.compContinuousLinearMap A):=by
 ext v;simp only[pp,zd,mx];refine kn rfl λ i _=>?_
 have c:i.removeNth (λ j=>A (v j))=λ j=>A (i.removeNth v j):=by funext j;simp [Fin.removeNth]
 change (-1:ℤ) ^ i.1•(α (A (v i))*a (i.removeNth (λ j=>A (v j))))=_;rw[c];rfl
lemma q41{A:k2 n →L[k0] k2 n}(a:∀ v,A (I•v)=I•A v)(α:k2 n →L[k0] k0):(zV α).comp A=zV (α.comp A):=by
 apply my;intro v
 simp only[mx,q0C,a]
lemma q47{h g:k2 n->k0}{x y:k2 n}{A:k2 n →L[k0] k2 n}(i:(gram h x).PosDef)(p:(gram g y).PosDef)(o:∀ u v,metric h x u v=metric g y (A u) (A v))(α:k2 n →L[k0] k1)(a:qi n (k+1)):(qX (gram g y) α a).compContinuousLinearMap A =qX (gram h x) (α.comp A) (a.compContinuousLinearMap A):=by
 apply sub_eq_zero.mp
 apply (vv i _).mp
 intro u
 have f:q4 (gram h x) k u ((qX (gram g y) α a).compContinuousLinearMap A-qX (gram h x) (α.comp A) (a.compContinuousLinearMap A)) =q4 (gram h x) k u ((qX (gram g y) α a).compContinuousLinearMap A) -
   q4 (gram h x) k u (qX (gram h x) (α.comp A) (a.compContinuousLinearMap A)):=by
  rw[wm,zT,
   show -qX (gram h x) (α.comp A) (a.compContinuousLinearMap A) =(-1:k1)•qX (gram h x) (α.comp A) (a.compContinuousLinearMap A) from (neg_one_smul _ _).symm,
   z2];ring
 rw[f,sub_eq_zero]
 have d:A.det≠0:=by have l:=q15 o;have c:=mw Matrix.det l;rw[pm,pm,pv,q0X] at c;intro r;rw[r,w9,w9] at c;exact i.det_pos.ne' c
 obtain ⟨L,q⟩:=vi A d;let u':qi n k:=u.compContinuousLinearMap L.symm.toContinuousLinearMap
 have hu':u=u'.compContinuousLinearMap A:=by ext v;simp [u',<- q,Function.comp_def]
 rw[hu',<- zP,<- q37,q06 i p o,q06 i p o,zP]
lemma vo{h:k2 n->k0}{x:k2 n}(d:(gram h x).PosDef)(α:k2 n →L[k0] k0){C:k0}(y:0<=C)(t:∀ v:k2 n,|α v|<=C*sqrt (metric h x v v))(a:qi n 0):(q4 (gram h x) 1 (z6 (zV α) a) (z6 (zV α) a)).re<=C ^ 2*(q4 (gram h x) 0 a a).re:=by
 rw[zP,q2l,z2]
 have f:0<=(q4 (gram h x) 0 a a).re:=by
  have q:=qU d (λ _=>a) (λ _=>a)
  have c:(pairing h (λ _=>a) (λ _=>a) x).re =
     sqrt (gram h x).det*(q4 (gram h x) 0 a a).re:=by
   have:=mw Complex.re q
   simpa[pE] using this
  have o:0<=(pairing h (λ _=>a) (λ _=>a) x).re:=by
   by_cases p:a=0
   . simp [pairing,p]
   . exact (vH d p).le
  rw[c] at o;exact nonneg_of_mul_nonneg_right o (jT.mpr d.det_pos)
 have i:(q4 (gram h x) 0 a a).im=0:=by
  have q:star (q4 (gram h x) 0 a a)=q4 (gram h x) 0 a a:=by
   have o:=qU d (λ _=>a) (λ _=>a)
   have c:(pairing h (λ _=>a) (λ _=>a) x).im=0:=by simp [pairing,Complex.mul_im];right;ring
   have r:(sqrt (gram h x).det:k1)≠0:=je.mpr (jT.mpr d.det_pos).ne';have l:=mw Complex.im o;simp only[Nat.factorial_zero,Nat.cast_one,w8,Complex.mul_im,pQ,pR,w9,w5,c] at l;have p:(q4 (gram h x) 0 a a).im=0:=(mul_eq_zero.mp l.symm).resolve_left (jT.mpr d.det_pos).ne';exact Complex.conj_eq_iff_im.mpr p
  exact Complex.conj_eq_iff_im.mp q
 rw[pE,i,wa,w3];exact kz (q1u d α y t) f
lemma zX{h:k2 n->k0}{x:k2 n}(v:(gram h x).PosDef)(a:qi n k):0<=(q4 (gram h x) k a a).re/\(q4 (gram h x) k a a).im=0:=by
 have y:=qU v (λ _=>a) (λ _=>a)
 have t (r s:k3 n):(gram h x)⁻¹ r s=(gram h x)⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) v.inv.isHermitian.eq
 have q:star (pairing h (λ _=>a) (λ _=>a) x)=pairing h (λ _=>a) (λ _=>a) x:=by
  unfold pairing;dsimp only
  rw[mg,j3,j4,<- j3,mh];congr 1;rw[kH];refine kn rfl λ i _=>?_
  rw[mh];refine kn rfl λ j _=>?_
  rw[mg,mg,mj,<- ja,j3,j4,<- j3,ja];simp_rw[t];ring
 have p:(pairing h (λ _=>a) (λ _=>a) x).im=0:=Complex.conj_eq_iff_im.mp q
 have o:0<=(pairing h (λ _=>a) (λ _=>a) x).re:=by
  by_cases h0:a=0
  . simp [pairing,h0]
  . exact (vH v h0).le
 have d:0 < sqrt (gram h x).det*(k.factorial:k0):=jC (jT.mpr v.det_pos) (by exact_mod_cast k.factorial_pos)
 have c:pairing h (λ _=>a) (λ _=>a) x =
    ((sqrt (gram h x).det*(k.factorial:k0):k0):k1)*q4 (gram h x) k a a:=by
  rw[y];push_cast;rfl
 have f:=mw Complex.re c;have l:=mw Complex.im c;rw[jf] at f;rw[Complex.im_ofReal_mul,p] at l;exact ⟨nonneg_of_mul_nonneg_right (f ▸ o) d,(mul_eq_zero.mp l.symm).resolve_left d.ne'⟩
lemma zL{h:k2 n->k0}{x:k2 n}(l:(gram h x).PosDef)(α:k2 n →L[k0] k0){C:k0}(q:0<=C)(p:∀ v:k2 n,|α v|<=C*sqrt (metric h x v v))(a:qi n (k+1)):(q4 (gram h x) (k+2) (z6 (zV α) a) (z6 (zV α) a)).re +(q4 (gram h x) k (qX (gram h x) (zV α) a) (qX (gram h x) (zV α) a)).re<=C ^ 2*(q4 (gram h x) (k+1) a a).re:=by
 rw[zP]
 have h2:q4 (gram h x) k (qX (gram h x) (zV α) a) (qX (gram h x) (zV α) a) =
   q4 (gram h x) (k+1) a (z6 (zV α) (qX (gram h x) (zV α) a)):=by
  have f:=(zP (gram h x) (zV α) (qX (gram h x) (zV α) a) a).symm
  have d:star (q4 (gram h x) (k+1) (z6 (zV α) (qX (gram h x) (zV α) a)) a) =
    q4 (gram h x) (k+1) a (z6 (zV α) (qX (gram h x) (zV α) a)):=by
   have o (r s:k3 n):(gram h x)⁻¹ r s=(gram h x)⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) l.inv.isHermitian.eq
   unfold q4
   rw[mg,show star (((k+1).factorial:k1)⁻¹)=(((k+1).factorial:k1)⁻¹) by rw[j3,mu,mv],mh]
   congr 1;rw[kH];refine kn rfl λ i _=>?_
   rw[mh];refine kn rfl λ j _=>?_
   rw[mg,mg,mj,<- ja,j3,j4,<- j3,ja];simp_rw[o];ring
  have c:star (q4 (gram h x) k (qX (gram h x) (zV α) a) (qX (gram h x) (zV α) a)) =q4 (gram h x) k (qX (gram h x) (zV α) a) (qX (gram h x) (zV α) a):=Complex.conj_eq_iff_im.mpr (zX l _).2;rw[<- c,f,d]
 rw[h2,<- pS,<- zT,q2y,z2];have ⟨hre_nn,him0⟩:=zX l a;rw[pE,him0,wa,w3];exact kz (q1u l α q p) hre_nn
section MultiplierCommutators
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y]{f:Y->k0}
def ql(g:Y->k0)(k:ℕ)(a:zl n k Y):zl n (k+1) Y:=λ c=>c.1.target.indicator (λ x=>z6 (zV (fderiv k0 (g∘c.1.symm) x)) (a c x))
def qE(f g:Y->k0)(k:ℕ)(a:zl n (k+1) Y):zl n k Y:=λ c=>c.1.target.indicator (λ x=> qX (gram (f∘c.1.symm) x) (zV (fderiv k0 (g∘c.1.symm) x)) (a c x))
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma qr(g:Y->k0)(k:ℕ)(a:zl n k Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):ql g k a c x=z6 (zV (fderiv k0 (g∘c.1.symm) x)) (a c x):=kx d _
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma qz(f g:Y->k0)(k:ℕ)(a:zl n (k+1) Y)(c:k4 n Y){x:k2 n}(d:x∈c.1.target):qE f g k a c x =qX (gram (f∘c.1.symm) x) (zV (fderiv k0 (g∘c.1.symm) x)) (a c x):=kx d _
lemma q0k{g:Y->k0}(o:qc n g)(c d:k4 n Y){x:k2 n}(a:x∈(c.1.symm.trans d.1).source):fderiv k0 (g∘c.1.symm) x =(fderiv k0 (g∘d.1.symm) (d.1 (c.1.symm x))).comp (fderiv k0 (d.1∘c.1.symm) x):=by
 have l:=(c.1.symm.trans d.1).open_source
 have f:(g∘c.1.symm) =ᶠ[nhds x] (g∘d.1.symm)∘(d.1∘c.1.symm):=by
  filter_upwards [l.mem_nhds a] with y hy
  simp only[wd];rw[d.1.left_inv (show c.1.symm y∈d.1.source from hy.2)]
 have i:ka (g∘d.1.symm) (d.1 (c.1.symm x)):=((o d).contDiffAt (d.1.open_target.mem_nhds (d.1.map_source a.2))).differentiableAt (by decide)
 have h:ka (d.1∘c.1.symm) x:=(((qR c d).contDiffAt (l.mem_nhds a)).restrict_scalars k0).differentiableAt (by decide)
 rw[f.fderiv_eq,fderiv_comp x i h];rfl
lemma vk{g:Y->k0}(i:qc n g){a:zl n k Y}(l:vx a):vx (ql g k a):=by
 intro c d x hx v;have h:d.1 (c.1.symm x)∈d.1.target:=d.1.map_source hx.2;rw[qr _ _ _ c hx.1,qr _ _ _ d h]
 have f:DifferentiableAt k1 (d.1∘c.1.symm) x:=((qR c d).contDiffAt ((c.1.symm.trans d.1).open_source.mem_nhds hx)).differentiableAt (by decide)
 have ha':a c x=(a d (d.1 (c.1.symm x))).compContinuousLinearMap (fderiv k0 (d.1∘c.1.symm) x):=by ext w;exact l c d x hx w
 rw[q0k i c d hx,<- q41 (λ u=>q1D f u),ha',<- q37];rfl
lemma vw(l:q5 n f){g:Y->k0}(o:qc n g){a:zl n (k+1) Y}(p:vx a):vx (qE f g k a):=by
 intro c d x hx v;have i:d.1 (c.1.symm x)∈d.1.target:=d.1.map_source hx.2;rw[qz _ _ _ _ c hx.1,qz _ _ _ _ d i]
 have h:DifferentiableAt k1 (d.1∘c.1.symm) x:=((qR c d).contDiffAt ((c.1.symm.trans d.1).open_source.mem_nhds hx)).differentiableAt (by decide)
 have ha':a c x=(a d (d.1 (c.1.symm x))).compContinuousLinearMap (fderiv k0 (d.1∘c.1.symm) x):=by ext w;exact p c d x hx w
 rw[q0k o c d hx,<- q41 (λ u=>q1D h u),ha',<- q47 (l.pos c x hx.1) (l.pos d _ i) (l.transition c d hx)];rfl
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q2f{g:Y->k0}(f:qc n g){a:zl n k Y}(l:∀ c,k9 (a c) c.1.target)(c:k4 n Y):k9 (ql g k a c) c.1.target:=by
 refine ContDiffOn.congr ?_ (λ _ hx=>qr _ _ _ _ hx)
 have h:(λ x=>z6 (zV (fderiv k0 (g∘c.1.symm) x)) (a c x)) =λ x=>∑ r:k3 n,zV (fderiv k0 (g∘c.1.symm) x) (axis r)•zk r k (a c x):=funext λ x=>zz _ _;rw[h];have d:=((jX c.1.open_target).mp (f c)).2;refine ContDiffOn.sum λ r _=>?_
 have i:k9 (λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r)) c.1.target:=by have o:(λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r))=λ x=> (2⁻¹:k1)*((fderiv k0 (g∘c.1.symm) x (axis r):k1) +I*(fderiv k0 (g∘c.1.symm) x (I•axis r):k1)):=funext λ _=>rfl;rw[o];exact m7.mul ((kb (d.clm_apply m7)).add (m7.mul (kb (d.clm_apply m7))))
 exact i.smul ((zk r k).contDiff.comp_contDiffOn (l c))
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q2I(h:q5 n f){g:Y->k0}(l:qc n g){a:zl n (k+1) Y}(p:∀ c,k9 (a c) c.1.target)(c:k4 n Y):k9 (qE f g k a c) c.1.target:=by
 refine ContDiffOn.congr ?_ (λ _ hx=>qz _ _ _ _ _ hx)
 have i:=((jX c.1.open_target).mp (l c)).2;have d:=z8 c.1.open_target (h.smooth c) (h.pos c)
 have o (r:k3 n):k9 (λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r)) c.1.target:=by have q:(λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r))=λ x=> (2⁻¹:k1)*((fderiv k0 (g∘c.1.symm) x (axis r):k1) +I*(fderiv k0 (g∘c.1.symm) x (I•axis r):k1)):=funext λ _=>rfl;rw[q];exact m7.mul ((kb (i.clm_apply m7)).add (m7.mul (kb (i.clm_apply m7))))
 unfold qX;simp only[mz,mB];refine ContDiffOn.sum λ r _=>ContDiffOn.sum λ s _=>?_
 exact ((k7.toContinuousLinearMap.contDiff.comp_contDiffOn (o r)).mul (kb (d r s))).smul ((zB s k).contDiff.comp_contDiffOn (p c))
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q19{g:Y->k0}(h:qc n g){a:zl n k Y}(o:∀ c,kj (a c) c.1.target)(c:k4 n Y):kj (ql g k a c) c.1.target:=by
 refine ContinuousOn.congr ?_ (λ _ hx=>qr _ _ _ _ hx)
 have i:(λ x=>z6 (zV (fderiv k0 (g∘c.1.symm) x)) (a c x)) =λ x=>∑ r:k3 n,zV (fderiv k0 (g∘c.1.symm) x) (axis r)•zk r k (a c x):=funext λ x=>zz _ _;rw[i];have d:=((jX c.1.open_target).mp (h c)).2.continuousOn;refine pI Finset.univ (f:=λ r x=> zV (fderiv k0 (g∘c.1.symm) x) (axis r)•zk r k (a c x)) λ r _=>?_
 have l:kj (λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r)) c.1.target:=by have p:(λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r))=λ x=> (2⁻¹:k1)*((fderiv k0 (g∘c.1.symm) x (axis r):k1) +I*(fderiv k0 (g∘c.1.symm) x (I•axis r):k1)):=funext λ _=>rfl;rw[p];exact m4.mul ((kc (d.clm_apply m4)).add (m4.mul (kc (d.clm_apply m4))))
 exact l.smul ((zk r k).continuous.comp_continuousOn (o c))
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] in
lemma q1w(h:q5 n f){g:Y->k0}(l:qc n g){a:zl n (k+1) Y}(p:∀ c,kj (a c) c.1.target)(c:k4 n Y):kj (qE f g k a c) c.1.target:=by
 refine ContinuousOn.congr ?_ (λ _ hx=>qz _ _ _ _ _ hx)
 have i:=((jX c.1.open_target).mp (l c)).2.continuousOn;have d:=z8 c.1.open_target (h.smooth c) (h.pos c)
 have o (r:k3 n):kj (λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r)) c.1.target:=by have q:(λ x=>zV (fderiv k0 (g∘c.1.symm) x) (axis r))=λ x=> (2⁻¹:k1)*((fderiv k0 (g∘c.1.symm) x (axis r):k1) +I*(fderiv k0 (g∘c.1.symm) x (I•axis r):k1)):=funext λ _=>rfl;rw[q];exact m4.mul ((kc (i.clm_apply m4)).add (m4.mul (kc (i.clm_apply m4))))
 unfold qX;simp only[mz,mB];refine pI Finset.univ (f:=λ r x=>∑ s:k3 n,(star (zV (fderiv k0 (g∘c.1.symm) x) (axis r))*((gram (f∘c.1.symm) x)⁻¹ r s:k1))•qg s (a c x)) λ r _=>?_
 refine pI Finset.univ (f:=λ s x=> (star (zV (fderiv k0 (g∘c.1.symm) x) (axis r))*((gram (f∘c.1.symm) x)⁻¹ r s:k1))•qg s (a c x)) λ s _=>?_
 exact ((k7.continuous.comp_continuousOn (o r)).mul (kc (d r s).continuousOn)).smul ((zB s k).continuous.comp_continuousOn (p c))
lemma q2H{g:Y->k0}(d:qc n g)(a:qH n k Y):ql g k a.1∈q1T n (k+1) Y:=by
 obtain ⟨h,hs,_,K,i,f⟩:=a.property;refine ⟨vk d h,q2f d hs,λ _ _ hx=>kw hx _,K,i,λ c x hx hn=>?_⟩
 rw[qr _ _ _ _ hx,f c x hx hn];ext v;simp [zd]
lemma q35(h:q5 n f){g:Y->k0}(d:qc n g)(a:qH n (k+1) Y):qE f g k a.1∈q1T n k Y:=by
 obtain ⟨l,hs,_,K,o,i⟩:=a.property;refine ⟨vw h d l,q2I h d hs,λ _ _ hx=>kw hx _,K,o,λ c x hx hn=>?_⟩
 rw[qz _ _ _ _ _ hx,i c x hx hn,mo]
def q2R{g:Y->k0}(d:qc n g)(k:ℕ):qH n k Y →ₗ[k1] qH n (k+1) Y where
 toFun a:=⟨ql g k a.1,q2H d a⟩
 map_add' a b:=by
  refine z3 λ c x hx=>?_
  change ql g k (a.1+b.1) c x=ql g k a.1 c x+ql g k b.1 c x;rw[qr _ _ _ _ hx,qr _ _ _ _ hx,qr _ _ _ _ hx];ext v;simp [zd,Finset.sum_add_distrib,mul_add]
 map_smul' r a:=by
  refine z3 λ c x hx=>?_
  change ql g k (r•a.1) c x=r•ql g k a.1 c x;rw[qr _ _ _ _ hx,qr _ _ _ _ hx]
  ext v;simp [zd,Finset.mul_sum];refine Finset.sum_congr rfl λ i _=>by ring
def q3N(h:q5 n f){g:Y->k0}(d:qc n g)(k:ℕ):qH n (k+1) Y →ₗ[k1] qH n k Y where
 toFun a:=⟨qE f g k a.1,q35 h d a⟩
 map_add' a b:=by
  refine z3 λ c x hx=>?_
  change qE f g k (a.1+b.1) c x=qE f g k a.1 c x+qE f g k b.1 c x;rw[qz _ _ _ _ _ hx,qz _ _ _ _ _ hx,qz _ _ _ _ _ hx];exact ml (qX _ _) (a.1 c x) (b.1 c x)
 map_smul' r a:=by
  refine z3 λ c x hx=>?_
  change qE f g k (r•a.1) c x=r•qE f g k a.1 c x;rw[qz _ _ _ _ _ hx,qz _ _ _ _ _ hx];exact mn (qX _ _) r (a.1 c x)
def z4{g:Y->k0}(a:qc n g):Module.End k1 (qx n Y):=DirectSum.toModule k1 ℕ _ λ l=>(q3 (l+1)).comp (q2R a l)
def zj(c:q5 n f){g:Y->k0}(a:qc n g):Module.End k1 (qx n Y):=DirectSum.toModule k1 ℕ _ λ l=> match l with
  | 0=>0
  | m+1=>(q3 m).comp (q3N c a m)
lemma vu{g:Y->k0}(c:qc n g)(a:qH n k Y):z4 c (q3 k a)=q3 (k+1) (q2R c k a):=by unfold z4 q3;rw[wg,mA]
lemma q0t(d:q5 n f){g:Y->k0}(c:qc n g)(a:qH n 0 Y):zj d c (q3 0 a)=0:=by unfold zj q3;rw[wg];rfl
lemma q0u(d:q5 n f){g:Y->k0}(c:qc n g)(a:qH n (k+1) Y):zj d c (q3 (k+1) a)=q3 k (q3N d c k a):=by unfold zj q3;rw[wg,mA]
lemma q0a{g:Y->k0}(d:qc n g)(w:qx n Y):z0 n Y (qs d w)=qs d (z0 n Y w)+z4 d w:=by
 induction w using we with
 | zero=>simp
 | add w₁ w₂ h₁ h₂=>simp only[ml,h₁,h₂];abel
 | of l a=>
   change z0 n Y (qs d (q3 l a)) =qs d (z0 n Y (q3 l a))+z4 d (q3 l a);rw[vy,zb,zb,vy,vu,<- ml];congr 1;refine z3 λ c x hx=>?_
   change zr (v8 g a.1) c x =(g (c.1.symm x):k1)•zr a.1 c x+ql g l a.1 c x;rw[qQ _ _ hx,qQ _ _ hx,qr _ _ _ _ hx]
   have f:ka (g∘c.1.symm) x:=((d c).contDiffAt (c.1.open_target.mem_nhds hx)).differentiableAt (by decide)
   have h:ka (a.1 c) x:=((a.property.2.1 c).contDiffAt (c.1.open_target.mem_nhds hx)).differentiableAt (by decide)
   exact (q3F f h).trans (w1 _ _)
variable [MeasurableSpace Y][BorelSpace Y]{W:zW Y}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma qO(h:q5 n f)(a b:zl n k Y)(y:Y):scalar f a b y/(k.factorial:k1) =q4 (gram (f∘(qF n y).1.symm) ((qF n y).1 y)) k (a (qF n y) ((qF n y).1 y)) (b (qF n y) ((qF n y).1 y)):=by
 have d:(qF n y).1 y∈(qF n y).1.target:=(qF n y).1.map_source (qK y);have c:(sqrt (gram (f∘(qF n y).1.symm) ((qF n y).1 y)).det:k1)≠0:=je.mpr (jT.mpr (h.pos (qF n y) _ d).det_pos).ne'
 have i:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
 unfold scalar zx;dsimp only
 rw[qU (h.pos (qF n y) _ d)];field_simp [c,i]
lemma q2U(d:q5 n f)(H:q7 d W E){g:Y->k0}(h:qc n g):zo H.embed (z4 h) (zj d h):=by
 intro w z;induction w using we with
 | zero=>simp
 | add w₁ w₂ h₁ h₂=>rw[ml,ml,ml,mc,mc,h₁,h₂]
 | of l a=>
   induction z using we with
   | zero=>simp
   | add z₁ z₂ h₁ h₂=>rw[ml,ml,ml,md,md,h₁,h₂]
   | of r b=>
     change inner k1 (H.embed (z4 h (q3 l a))) (H.embed (q3 r b)) =inner k1 (H.embed (q3 l a)) (H.embed (zj d h (q3 r b)));rw[vu,H.embed_put,H.embed_put,H.embed_put];cases r with
     | zero=>
       rw[q0t,mo,mf,H.different _ _ (Nat.succ_ne_zero l)]
     | succ r'=>
       rw[q0u,H.embed_put];by_cases hlr:l=r'
       . subst hlr;rw[H.same,H.same];refine kU (ko λ y=>?_)
         unfold qS;rw[mX,mX];congr 1;rw[qO d,qO d];let c:=qF n y;have i:c.1 y∈c.1.target:=c.1.map_source (qK y);change q4 (gram (f∘c.1.symm) (c.1 y)) (l+1) (ql g l a.1 c (c.1 y)) (b.1 c (c.1 y)) =q4 (gram (f∘c.1.symm) (c.1 y)) l (a.1 c (c.1 y)) (qE f g l b.1 c (c.1 y));rw[qr _ _ _ _ i,qz _ _ _ _ _ i];exact zP _ _ _ _
       . rw[H.different _ _ (λ e=>hlr (Nat.succ.inj e)),H.different _ _ hlr]
lemma q1S(d:q5 n f)(H:q7 d W E){g:Y->k0}(c:qc n g):zo H.embed (qs c) (qs c):=by
 intro w z;induction w using we with
 | zero=>simp
 | add w₁ w₂ h₁ h₂=>rw[ml,ml,ml,mc,mc,h₁,h₂]
 | of l a=>
   induction z using we with
   | zero=>simp
   | add z₁ z₂ h₁ h₂=>rw[ml,ml,ml,md,md,h₁,h₂]
   | of r b=>
     change inner k1 (H.embed (qs c (q3 l a))) (H.embed (q3 r b)) =inner k1 (H.embed (q3 l a)) (H.embed (qs c (q3 r b)));rw[vy,vy,H.embed_put,H.embed_put,H.embed_put,H.embed_put];by_cases hlr:l=r
     . subst hlr;rw[H.same,H.same];refine kU (ko λ y=>?_)
       change (W.w y:k1)*scalar f (v8 g a.1) b.1 y/(l.factorial:k1) =(W.w y:k1)*scalar f a.1 (v8 g b.1) y/(l.factorial:k1);rw[zN,zG d]
     . rw[H.different _ _ hlr,H.different _ _ hlr]
lemma q7.embed_injective(h:q5 n f)(H:q7 h W E):Function.Injective H.embed:=by
 intro hb w₂ heq;apply sub_eq_zero.mp
 let z:=hb-w₂
 have hz:H.embed z=0:=by rw[mm,heq,w2]
 apply DirectSum.ext;intro l
 change z l=0
 have h3:H.put l (qe h l (z l))=0:=by
  have p:inner k1 (H.put l (qe h l (z l))) (H.embed z) =
    inner k1 (H.put l (qe h l (z l))) (H.put l (qe h l (z l))):=by
   have t:∀ u:qx n Y,inner k1 (H.put l (qe h l (z l))) (H.embed u) =
        inner k1 (H.put l (qe h l (z l))) (H.put l (qe h l (u l))):=by
    intro u;induction u using we with
    | zero=>simp
    | add u₁ u₂ h₁ h₂=>
      rw[ml,md,h₁,h₂,DirectSum.add_apply,ml,ml,md]
    | of r a=>
      change inner k1 _ (H.embed (q3 r a))=_;rw[H.embed_put];by_cases hlr:l=r
      . subst hlr;have hl:(DirectSum.of (λ m=>qH n m Y) l a) l=a:=DirectSum.of_eq_same (β:=λ m=>qH n m Y) l a;rw[hl]
      . have hl:(DirectSum.of (λ m=>qH n m Y) r a) l=0:=DirectSum.of_eq_of_ne (β:=λ m=>qH n m Y) r l a hlr;rw[H.different _ _ hlr,hl,mo,mo,mf]
   exact t z
  rw[hz,mf] at p;exact inner_self_eq_zero.mp p.symm
 have h5:‖H.put l (qe h l (z l))‖^2=0:=by rw[h3,ju,pg jP]
 rw[H.norm_sq] at h5;refine z3 λ c x hx=>?_
 by_contra hne
 have h8:Continuous (zE W (qe h l (z l))):=by have h1:Continuous (λ y=>(W.w y:k1)*scalar f (z l).1 (z l).1 y/(l.factorial:k1)):=((kd W.cont).mul (q0h h (qe h l (z l)).property.1 (qe h l (z l)).property.1)).div_const _;exact p1.comp h1
 have v:0 < zE W (qe h l (z l)) (c.1.symm x):=by
  unfold zE qS;rw[<- jd,pn,jf]
  have hk:0 < (scalar f (z l).1 (z l).1 (c.1.symm x)).re:=by have hn:=vs h (z l).property.1 (z l).property.1 c hx;have h1:=mw Complex.re hn;rw[jf] at h1;have he:0 < (pairing (f∘c.1.symm) ((z l).1 c) ((z l).1 c) x).re:=vH (h.pos c x hx) hne;rw[<- h1] at he;exact pos_of_mul_pos_right he (h.factor_pos c hx).le
  exact jF (jC (W.pos _) hk) (by exact_mod_cast l.factorial_pos)
 have ha:0 < ∫ y,zE W (qe h l (z l)) y ∂vS n f:=by
  refine (integral_pos_iff_support_of_nonneg (q0E W _) (zu W _)).mpr ?_
  have hs:=h.locallyFinite
  have i:0 < vS n f {y | zE W (qe h l (z l)) y≠0}:=by
   have h7:kl {y | 0 < zE W (qe h l (z l)) y}:=isOpen_lt m2 h8;have hc:{y | 0 < zE W (qe h l (z l)) y}⊆{y | zE W (qe h l (z l)) y≠0}:=λ y hy=>hy.ne';have hU:kl (c.1.source ∩ {y | 0 < zE W (qe h l (z l)) y}):=c.1.open_source.inter h7;have hg:c.1.symm x∈c.1.source ∩ {y | 0 < zE W (qe h l (z l)) y}:=⟨c.1.map_target hx,v⟩;have hd:kl (c.1.target ∩ c.1.symm ⁻¹' (c.1.source ∩ {y | 0 < zE W (qe h l (z l)) y})):=c.1.continuousOn_symm.isOpen_inter_preimage c.1.open_target hU;obtain ⟨b,hh,h9,hq,_,hp⟩:=ps (n:=⊤) (hd.mem_nhds ⟨hx,hg⟩);let K:=tsupport b;have d:K⊆c.1.target:=hh.trans pV
   have h6:c.1.symm '' K⊆{y | zE W (qe h l (z l)) y≠0}:=by rintro _ ⟨u,hu,rfl⟩;exact hc (hh hu).2.2
   have hm:=h.factor_transform.mass c h9 d ((h.factor_cont c).mono d) (λ _ hz=>(h.factor_pos c (d hz)).le)
   have h4:0 < ∫ u in K,zx f c u:=by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' h9.measurableSet).mpr (ko λ u hu=>(h.factor_pos c (d hu)).le)) ((h.factor_cont c).mono d |>.integrableOn_compact h9)).mpr ?_
    have q:kl {u | b u≠0}:=isOpen_ne.preimage hq.continuous;have o:{u | b u≠0}⊆K:=subset_closure;have h0:{u | b u≠0}⊆Function.support (zx f c) ∩ K:=λ u hu=>⟨(h.factor_pos c (d (o hu))).ne',o hu⟩;refine wF ?_ (measure_mono h0)
    exact k04 volume (q.mem_nhds (show x∈{u | b u≠0} from by change b x≠0;rw[hp];norm_num))
   refine wF ?_ (measure_mono h6)
   change 0 < q27 (zx f) (c.1.symm '' K);rw[hm];exact ENNReal.ofReal_pos.mpr h4
  simpa[Function.support] using i
 linarith
lemma q1x(h:q5 n f)(m:ℕ){B:k0}(p:∀ y,|f y|<=B)(H:q7 h (qd h m p) E){g:Y->k0}(c:qc n g)(w:qx n Y):(qB h m (q9 h)).Qstar (qs c w) =qs c ((qB h m (q9 h)).Qstar w)-zj h c w:=by
 let D:=qB h m (q9 h);have i:=q2r h m p H;have a:=q1S h H c;have o:=q2U h H c;apply H.embed_injective
 apply sub_eq_zero.mp
 let d:=D.Qstar (qs c w)-(qs c (D.Qstar w)-zj h c w)
 have l (z:qx n Y):inner k1 (H.embed z) (H.embed d)=0:=by simp only[d,mm,me];rw[<- i z (qs c w),<- a z (D.Qstar w),<- i (qs c z) w,<- o z w,<- a (D.Q z) w];change inner k1 (H.embed (qs c (z0 n Y z))) (H.embed w)-(inner k1 (H.embed (z0 n Y (qs c z))) (H.embed w)-inner k1 (H.embed (z4 c z)) (H.embed w))=0;rw[q0a c z,ml,mc];ring
 have q:=l d;rw[inner_self_eq_zero] at q;simpa[d,mm] using q
def v5(n:ℕ){Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y](f:Y->k0)(C:k0)(g:Y->k0):Prop:=∀ c:k4 n Y,∀ x∈c.1.target,∀ v:k2 n,
  |fderiv k0 (g∘c.1.symm) x v|<=C*sqrt (metric (f∘c.1.symm) x v v)
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma q2b(i:q5 n f)(W:zW Y){g:Y->k0}{C:k0}(o:0<=C)(h:v5 n f C g)(a:zl n 0 Y)(y:Y):(W.w y*(qL f (ql g 0 a) y/(1:k0)))<=C ^ 2*(W.w y*(qL f a y/(1:k0))):=by
 let c:=qF n y;have d:c.1 y∈c.1.target:=c.1.map_source (qK y)
 have p:qL f (ql g 0 a) y/(1:k0) =(q4 (gram (f∘c.1.symm) (c.1 y)) 1
    (ql g 0 a c (c.1 y)) (ql g 0 a c (c.1 y))).re:=by
  have:=mw Complex.re (qO i (ql g 0 a) (ql g 0 a) y)
  simpa[qL] using this
 have h2:qL f a y/(1:k0) =
   (q4 (gram (f∘c.1.symm) (c.1 y)) 0 (a c (c.1 y)) (a c (c.1 y))).re:=by
  have:=mw Complex.re (qO i a a y)
  simpa[qL] using this
 rw[p,h2,qr _ _ _ _ d];have l:=vo (i.pos c _ d) (fderiv k0 (g∘c.1.symm) (c.1 y)) o (h c _ d) (a c (c.1 y));have q:=(W.pos y).le;nlinarith
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma q0Z(o:q5 n f)(W:zW Y){g:Y->k0}{C:k0}(q:0<=C)(i:v5 n f C g)(a:zl n (k+1) Y)(y:Y):W.w y*(qL f (ql g (k+1) a) y/((k+2).factorial:k0)) +W.w y*(qL f (qE f g k a) y/(k.factorial:k0))<=C ^ 2*(W.w y*(qL f a y/((k+1).factorial:k0))):=by
 let c:=qF n y;have h:c.1 y∈c.1.target:=c.1.map_source (qK y)
 have d (l:ℕ)(b:zl n l Y):qL f b y/(l.factorial:k0) =
    (q4 (gram (f∘c.1.symm) (c.1 y)) l (b c (c.1 y)) (b c (c.1 y))).re:=by
  have:=mw Complex.re (qO o b b y)
  simpa[qL,<- Complex.ofReal_natCast,pn] using this
 rw[d (k+2) _,d k _,d (k+1) _,qr _ _ _ _ h,qz _ _ _ _ _ h];have p:=zL (o.pos c _ h) (fderiv k0 (g∘c.1.symm) (c.1 y)) q (i c _ h) (a c (c.1 y));have r:=(W.pos y).le;nlinarith
def zq(h:q5 n f){g:Y->k0}(hg:qc n g){C:k0}(hC:0<=C)(h0:v5 n f C g)(k:ℕ):qa h k →ₗ[k1] qa h (k+1) where
 toFun a:=by
  refine ⟨ql g k a.1,⟨vk hg a.property.1.1,q19 hg a.property.1.2⟩,?_⟩
  have q:zc (ql g k a.1):=⟨vk hg a.property.1.1,q19 hg a.property.1.2⟩;refine (a.property.2.const_mul (C ^ 2*((k+1).factorial:k0)/(k.factorial:k0))).mono' (q.size_cont h).aestronglyMeasurable (ko λ y=>?_)
  rw[jQ,jR (show 0<=qL f _ y from zA h _ y)];let c:=qF n y;have o:c.1 y∈c.1.target:=c.1.map_source (qK y)
  have p (l:ℕ)(b:zl n l Y):qL f b y/(l.factorial:k0) =
       (q4 (gram (f∘c.1.symm) (c.1 y)) l (b c (c.1 y)) (b c (c.1 y))).re:=by
    have:=mw Complex.re (qO h b b y)
    simpa[qL,<- Complex.ofReal_natCast,pn] using this
  have h4:qL f (ql g k a.1) y/((k+1).factorial:k0) ≤
      C ^ 2*(qL f a.1 y/(k.factorial:k0)):=by
    rw[p (k+1) _,p k _,qr _ _ _ _ o];cases k with
    | zero=>exact vo (h.pos c _ o) _ hC (h0 c _ o) _
    | succ m=>
      have h1:=zL (h.pos c _ o) (fderiv k0 (g∘c.1.symm) (c.1 y)) hC (h0 c _ o) (a.1 c (c.1 y));have h2:=(zX (h.pos c _ o) (qX (gram (f∘c.1.symm) (c.1 y)) (zV (fderiv k0 (g∘c.1.symm) (c.1 y))) (a.1 c (c.1 y)))).1;linarith
  have t:(0:k0) < ((k+1).factorial:k0):=by exact_mod_cast (k+1).factorial_pos
  have d:=kz h4 t.le;rw[mV _ t.ne'] at d;refine d.trans_eq ?_;ring
 map_add' a b:=by
  apply wk;funext c x
  by_cases hx:x∈c.1.target
  . change ql g k (a.1+b.1) c x=ql g k a.1 c x+ql g k b.1 c x;rw[qr _ _ _ _ hx,qr _ _ _ _ hx,qr _ _ _ _ hx];ext v;simp [zd,Finset.sum_add_distrib,mul_add]
  . simp [ql,hx]
 map_smul' r a:=by
  apply wk;funext c x
  by_cases hx:x∈c.1.target
  . change ql g k (r•a.1) c x=r•ql g k a.1 c x;rw[qr _ _ _ _ hx,qr _ _ _ _ hx]
    ext v;simp [zd,Finset.mul_sum];refine Finset.sum_congr rfl λ i _=>by ring
  . change ql g k (r•a.1) c x=r•ql g k a.1 c x;unfold ql;rw[kw hx,kw hx];exact (zf r).symm
def vb(d:q5 n f){g:Y->k0}(q:qc n g){C:k0}(hC:0<=C)(v:v5 n f C g)(k:ℕ):qa d (k+1) →ₗ[k1] qa d k where
 toFun a:=by
  refine ⟨qE f g k a.1,⟨vw d q a.property.1.1,q1w d q a.property.1.2⟩,?_⟩
  have o:zc (qE f g k a.1):=⟨vw d q a.property.1.1,q1w d q a.property.1.2⟩;refine (a.property.2.const_mul (C ^ 2*(k.factorial:k0)/((k+1).factorial:k0))).mono' (o.size_cont d).aestronglyMeasurable (ko λ y=>?_)
  rw[jQ,jR (show 0<=qL f _ y from zA d _ y)];let c:=qF n y;have p:c.1 y∈c.1.target:=c.1.map_source (qK y)
  have i (l:ℕ)(b:zl n l Y):qL f b y/(l.factorial:k0) =
      (q4 (gram (f∘c.1.symm) (c.1 y)) l (b c (c.1 y)) (b c (c.1 y))).re:=by
    have:=mw Complex.re (qO d b b y)
    simpa[qL,<- Complex.ofReal_natCast,pn] using this
  have t:qL f (qE f g k a.1) y/(k.factorial:k0) ≤
     C ^ 2*(qL f a.1 y/((k+1).factorial:k0)):=by
    rw[i k _,i (k+1) _,qz _ _ _ _ _ p];have h1:=zL (d.pos c _ p) (fderiv k0 (g∘c.1.symm) (c.1 y)) hC (v c _ p) (a.1 c (c.1 y));have h2:=(zX (d.pos c _ p) (z6 (zV (fderiv k0 (g∘c.1.symm) (c.1 y))) (a.1 c (c.1 y)))).1;linarith
  have hk:(0:k0) < (k.factorial:k0):=by exact_mod_cast k.factorial_pos
  have h:=kz t hk.le;rw[mV _ hk.ne'] at h;refine h.trans_eq ?_;ring
 map_add' a b:=by
  apply wk;funext c x
  by_cases hx:x∈c.1.target
  . change qE f g k (a.1+b.1) c x=qE f g k a.1 c x+qE f g k b.1 c x;rw[qz _ _ _ _ _ hx,qz _ _ _ _ _ hx,qz _ _ _ _ _ hx];exact ml (qX _ _) _ _
  . simp [qE,hx]
 map_smul' r a:=by
  apply wk;funext c x
  by_cases hx:x∈c.1.target
  . change qE f g k (r•a.1) c x=r•qE f g k a.1 c x;rw[qz _ _ _ _ _ hx,qz _ _ _ _ _ hx];exact mn (qX _ _) r _
  . change qE f g k (r•a.1) c x=r•qE f g k a.1 c x;unfold qE;rw[kw hx,kw hx];exact (zf r).symm
lemma q7.wedgeBar_energy_zero(d:q5 n f)(H:q7 d W E){g:Y->k0}(i:qc n g){C:k0}(h:0<=C)(c:v5 n f C g)(a:qa d 0):‖H.put 1 (zq d i h c 0 a)‖^2<=(C*‖H.put 0 a‖)^2:=by
 rw[jA,H.norm_sq,H.norm_sq,<- kT];refine kX (zu W _) ((zu W _).const_mul _) λ y=>?_
 have l:=q2b d W h c a.1 y;simpa[zE,qS,qL,zq,<- Complex.ofReal_natCast,pn,Complex.re_ofReal_mul,mul_div_assoc] using l
lemma q7.wedgeBar_intBar_energy_succ(d:q5 n f)(H:q7 d W E){g:Y->k0}(i:qc n g){C:k0}(h:0<=C)(c:v5 n f C g)(k:ℕ)(a:qa d (k+1)):‖H.put (k+2) (zq d i h c (k+1) a)‖^2 +‖H.put k (vb d i h c k a)‖^2<=(C*‖H.put (k+1) a‖)^2:=by
 rw[jA,H.norm_sq,H.norm_sq,H.norm_sq,<- kV (zu W _) (zu W _),<- kT];refine kX ((zu W _).add (zu W _)) ((zu W _).const_mul _) λ y=>?_
 have l:=q0Z d W h c a.1 y;simpa[zE,qS,qL,zq,vb,<- Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_ofReal_mul,mul_div_assoc] using l
lemma q7.wedgeBar_move(h:q5 n f)(H:q7 h W E){g:Y->k0}(x:qc n g){C:k0}(hC:0<=C)(q:v5 n f C g)(w:qx n Y)(a:qa h k):inner k1 (H.embed w) (H.put (k+1) (zq h x hC q k a)) =inner k1 (H.embed (zj h x w)) (H.put k a):=by
 induction w using we with
 | zero=>simp
 | add w₁ w₂ h₁ h₂=>rw[ml,ml,ml,mc,mc,h₁,h₂]
 | of l t=>
   change inner k1 (H.embed (q3 l t)) _=inner k1 (H.embed (zj h x (q3 l t))) _;rw[H.embed_put];cases l with
   | zero=>
     rw[q0t,mo,inner_zero_left,H.different _ _ (Nat.zero_ne_add_one k)]
   | succ l'=>
     rw[q0u,H.embed_put];by_cases hlk:l'=k
     . subst hlk;rw[H.same,H.same];refine kU (ko λ y=>?_)
       unfold qS;rw[mX,mX];congr 1;rw[qO h,qO h];let c:=qF n y;have o:c.1 y∈c.1.target:=c.1.map_source (qK y);change q4 (gram (f∘c.1.symm) (c.1 y)) (l'+1) (t.1 c (c.1 y)) (ql g l' a.1 c (c.1 y)) =q4 (gram (f∘c.1.symm) (c.1 y)) l' (qE f g l' t.1 c (c.1 y)) (a.1 c (c.1 y));rw[qr _ _ _ _ o,qz _ _ _ _ _ o]
       have d (l:ℕ)(u v:qi n l):star (q4 (gram (f∘c.1.symm) (c.1 y)) l v u) =
          q4 (gram (f∘c.1.symm) (c.1 y)) l u v:=by
        have p (r s:k3 n):(gram (f∘c.1.symm) (c.1 y))⁻¹ r s =
          (gram (f∘c.1.symm) (c.1 y))⁻¹ s r:=by
         simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r)
          (h.pos c _ o).inv.isHermitian.eq
        unfold q4
        rw[mg,show star ((l.factorial:k1)⁻¹)=(l.factorial:k1)⁻¹ by rw[j3,mu,mv],mh]
        congr 1;rw[kH];refine kn rfl λ i _=>?_
        rw[mh];refine kn rfl λ j _=>?_
        rw[mg,mg,mj,<- ja,j3,j4,<- j3,ja];simp_rw[p];ring
       rw[<- d (l'+1),zP,d l']
     . rw[H.different _ _ (λ e=>hlk (Nat.succ.inj e)),H.different _ _ hlk]
lemma q7.intBar_move(d:q5 n f)(H:q7 d W E){g:Y->k0}(i:qc n g){C:k0}(p:0<=C)(h:v5 n f C g)(w:qx n Y)(a:qa d (k+1)):inner k1 (H.embed w) (H.put k (vb d i p h k a)) =inner k1 (H.embed (z4 i w)) (H.put (k+1) a):=by
 induction w using we with
 | zero=>simp
 | add w₁ w₂ h₁ h₂=>rw[ml,ml,ml,mc,mc,h₁,h₂]
 | of l t=>
   change inner k1 (H.embed (q3 l t)) _=inner k1 (H.embed (z4 i (q3 l t))) _;rw[vu,H.embed_put,H.embed_put];by_cases hlk:l=k
   . subst hlk;rw[H.same,H.same];refine kU (ko λ y=>?_)
     unfold qS;rw[mX,mX];congr 1;rw[qO d,qO d];let c:=qF n y;have o:c.1 y∈c.1.target:=c.1.map_source (qK y);change q4 (gram (f∘c.1.symm) (c.1 y)) l (t.1 c (c.1 y)) (qE f g l a.1 c (c.1 y)) =q4 (gram (f∘c.1.symm) (c.1 y)) (l+1) (ql g l t.1 c (c.1 y)) (a.1 c (c.1 y));rw[qr _ _ _ _ o,qz _ _ _ _ _ o];exact (zP _ _ _ _).symm
   . rw[H.different _ _ hlk,H.different _ _ (λ e=>hlk (Nat.succ.inj e))]
lemma q7.over_mul_and_comm [CompleteSpace E](p:q5 n f)(H:q7 p W E){L:Set Y}{k:ℕ}{u:E}(hu:u∈H.over k L){g:Y->k0}(q:qc n g)(hm:q2J g){C:k0}(hC:0<=C)(o:v5 n f C g):∃ (v:E) (wu iu:E),v∈H.over k (L ∩ tsupport g)/\wu∈H.over (k+1) (L ∩ tsupport g)/\(match k with | 0=>iu=0 | m+1=>iu∈H.over m (L ∩ tsupport g))/\‖wu‖^2+‖iu‖^2<=(C*‖u‖)^2/\(∀ w:qx n Y,inner k1 (H.embed w) v=inner k1 (H.embed (qs q w)) u)/\(∀ w:qx n Y,inner k1 (H.embed w) wu=inner k1 (H.embed (zj p q w)) u)/\(∀ w:qx n Y,inner k1 (H.embed w) iu=inner k1 (H.embed (z4 q w)) u)/\(∀ a:qa p k,dist (H.put k (zi p hm k a)) v<=dist (H.put k a) u)/\(∀ a:qa p k,dist (H.put (k+1) (zq p q hC o k a)) wu<=C*dist (H.put k a) u)/\(match k with
       | 0=>True
       | m+1=>∀ a:qa p (m+1),dist (H.put m (vb p q hC o m a)) iu<=C*dist (H.put (m+1) a) u):=by
 obtain ⟨x,hx,h⟩:=wh.mp hu;choose b hb_supp hb_eq using hx;have hb':(λ i=>H.put k (b i))=x:=funext hb_eq;rw[<- hb'] at h;let M:=zi p hm k;let h7:=zq p q hC o k
 have h5 (d a₂:qa p k):
     dist (H.put k (M d)) (H.put k (M a₂))<=dist (H.put k d) (H.put k a₂):=by
   rw[mH,mH,<- mm (H.put k),<- mm (H.put k),<- mm M];exact H.contract hm _
 have h4 (d a₂:qa p k):
     dist (H.put (k+1) (h7 d)) (H.put (k+1) (h7 a₂))<=C*dist (H.put k d) (H.put k a₂):=by
   rw[mH,mH,<- mm (H.put (k+1)),<- mm (H.put k),<- mm h7];apply wy _ (jB hC (js _))
   cases k with
   | zero=>exact H.wedgeBar_energy_zero p q hC o _
   | succ m=>
     have h1:=H.wedgeBar_intBar_energy_succ p q hC o m (d-a₂);linarith [jz ‖H.put m (vb p q hC o m (d-a₂))‖]
 have h9:CauchySeq (λ i=>H.put k (M (b i))):=by
   refine Metric.cauchySeq_iff.mpr λ δ hδ=>?_
   obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp h.cauchySeq δ hδ;exact ⟨N,λ i hi j hj=>(h5 _ _).trans_lt (hN i hi j hj)⟩
 have h8:CauchySeq (λ i=>H.put (k+1) (h7 (b i))):=by
   refine Metric.cauchySeq_iff.mpr λ δ hδ=>?_
   obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp h.cauchySeq (δ/(C+1)) (by positivity)
   refine ⟨N,λ i hi j hj=>(h4 _ _).trans_lt ?_⟩
   have hE:=hN i hi j hj
   have hz:0 < C+1:=by linarith
   calc C*dist (H.put k (b i)) (H.put k (b j))
       ≤ (C+1)*dist (H.put k (b i)) (H.put k (b j)):=kz (by linarith) mJ
     _ < (C+1)*(δ/(C+1)):=mul_lt_mul_of_pos_left hE hz
     _=δ:=mU δ hz.ne'
 obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete h9;obtain ⟨wu,ho⟩:=cauchySeq_tendsto_of_complete h8
 have hr (i:ℕ):qj (M (b i)).1 (L ∩ tsupport g):=by
   intro c x hx hn;by_cases hL:c.1.symm x∈L
   . have ht:c.1.symm x∉tsupport g:=λ hg'=>hn ⟨hL,hg'⟩;have h0:g (c.1.symm x)=0:=kv ht;change (g (c.1.symm x):k1)•(b i).1 c x=0;rw[h0,j9];exact jq k1 ((b i).1 c x)
   . change (g (c.1.symm x):k1)•(b i).1 c x=0;rw[hb_supp i c x hx hL];exact zf _
 have hq (i:ℕ):qj (h7 (b i)).1 (L ∩ tsupport g):=by
   intro c x hx hn;change ql g k (b i).1 c x=0;rw[qr _ _ _ _ hx];by_cases hL:c.1.symm x∈L
   . have ht:c.1.symm x∉tsupport g:=λ hg'=>hn ⟨hL,hg'⟩
     have hF:(g∘c.1.symm) =ᶠ[nhds x] 0:=by
       filter_upwards [(c.1.symm.continuousAt hx).preimage_mem_nhds ((ky g).isOpen_compl.mem_nhds ht)] with y hy
       exact kv (f:=g) hy
     have hw:fderiv k0 (g∘c.1.symm) x=0:=by rw[hF.fderiv_eq];exact ma 0
     rw[hw];ext w;simp [zd,q0C]
   . rw[hb_supp i c x hx hL];ext w;simp [zd]
 have he:v∈H.over k (L ∩ tsupport g):=mem_closure_of_tendsto hv (ko λ i=>⟨M (b i),hr i,rfl⟩);have r:wu∈H.over (k+1) (L ∩ tsupport g):=mem_closure_of_tendsto ho (ko λ i=>⟨h7 (b i),hq i,rfl⟩)
 have hp (w:qx n Y):inner k1 (H.embed w) v=inner k1 (H.embed (qs q w)) u:=by
   apply wJ ((wK (x:=H.embed w)).inner (𝕜:=k1) hv)
   simp_rw[M,H.move q hm];exact wK.inner h
 have hd (w:qx n Y):inner k1 (H.embed w) wu=inner k1 (H.embed (zj p q w)) u:=by
   apply wJ ((wK (x:=H.embed w)).inner (𝕜:=k1) ho)
   simp_rw[h7,H.wedgeBar_move p q hC o];exact wK.inner h
 have hh (a:qa p k):dist (H.put k (M a)) v<=dist (H.put k a) u:=pz (wK.dist hv) (wK.dist h) (ko λ i=>h5 a (b i));have h3 (a:qa p k):dist (H.put (k+1) (h7 a)) wu<=C*dist (H.put k a) u:=pz (wK.dist ho) (wK.mul (wK.dist h)) (ko λ i=>h4 a (b i));cases k with
 | zero=>
   refine ⟨v,wu,0,he,r,rfl,?_,hp,hd,λ w=>?_,hh,h3,trivial⟩
   . rw[ju,pg jP,w5];exact pz (ho.norm.pow 2) ((wK.mul h.norm).pow 2) (ko λ i=>H.wedgeBar_energy_zero p q hC o (b i))
   . rw[mf]
     have h0 (i:ℕ):inner k1 (H.embed (z4 q w)) (H.put 0 (b i))=0:=by
       induction w using we with
       | zero=>simp
       | add w₁ w₂ h₁ h₂=>rw[ml,ml,mc,h₁,h₂,w5]
       | of l t=>
         change inner k1 (H.embed (z4 q (q3 l t))) (H.put 0 (b i))=0;rw[vu,H.embed_put];exact H.different _ _ (Nat.succ_ne_zero l) _ _
     exact (wJ (wK.inner h) (by simp_rw[h0];exact wK)).symm
 | succ m=>
   let hc:=vb p q hC o m
   have h6 (d a₂:qa p (m+1)):
       dist (H.put m (hc d)) (H.put m (hc a₂))<=C*dist (H.put (m+1) d) (H.put (m+1) a₂):=by
     rw[mH,mH,<- mm (H.put m),<- mm (H.put (m+1)),<- mm hc];apply wy _ (jB hC (js _))
     have h1:=H.wedgeBar_intBar_energy_succ p q hC o m (d-a₂);linarith [jz ‖H.put (m+2) (zq p q hC o (m+1) (d-a₂))‖]
   have ha:CauchySeq (λ i=>H.put m (hc (b i))):=by
     refine Metric.cauchySeq_iff.mpr λ δ hδ=>?_
     obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp h.cauchySeq (δ/(C+1)) (by positivity)
     refine ⟨N,λ i hi j hj=>(h6 _ _).trans_lt ?_⟩
     have hE:=hN i hi j hj
     have hz:0 < C+1:=by linarith
     calc C*dist (H.put (m+1) (b i)) (H.put (m+1) (b j))
         ≤ (C+1)*dist (H.put (m+1) (b i)) (H.put (m+1) (b j)):=kz (by linarith) mJ
       _ < (C+1)*(δ/(C+1)):=mul_lt_mul_of_pos_left hE hz
       _=δ:=mU δ hz.ne'
   obtain ⟨iu,hB⟩:=cauchySeq_tendsto_of_complete ha
   have hs (i:ℕ):qj (hc (b i)).1 (L ∩ tsupport g):=by
     intro c x hx hn;change qE f g m (b i).1 c x=0;rw[qz _ _ _ _ _ hx];by_cases hL:c.1.symm x∈L
     . have ht:c.1.symm x∉tsupport g:=λ hg'=>hn ⟨hL,hg'⟩
       have hF:(g∘c.1.symm) =ᶠ[nhds x] 0:=by
         filter_upwards [(c.1.symm.continuousAt hx).preimage_mem_nhds ((ky g).isOpen_compl.mem_nhds ht)] with y hy
         exact kv (f:=g) hy
       have hw:fderiv k0 (g∘c.1.symm) x=0:=by rw[hF.fderiv_eq];exact ma 0
       rw[hw];ext w;unfold qX;simp [q0C]
     . rw[hb_supp i c x hx hL,mo]
   refine ⟨v,wu,iu,he,r,mem_closure_of_tendsto hB (ko λ i=>⟨hc (b i),hs i,rfl⟩),?_,hp,hd,λ w=>?_,hh,h3,λ a=> pz (wK.dist hB) (wK.mul (wK.dist h)) (ko λ i=>h6 a (b i))⟩
   . exact pz ((ho.norm.pow 2).add (hB.norm.pow 2))
       ((wK.mul h.norm).pow 2)
       (ko λ i=>H.wedgeBar_intBar_energy_succ p q hC o m (b i))
   . apply wJ ((wK (x:=H.embed w)).inner (𝕜:=k1) hB)
     simp_rw[hc,H.intBar_move p q hC o];exact wK.inner h
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma q1e(hn:1<=n)(hf:q5 n f)(W:zW Y)(c:k4 n Y){L:Set (k2 n)}(hL:kk L)(hs:L⊆c.1.target)(l:ℕ):∃ c₁ c₂:k0,0 < c₁/\c₁<=c₂/\∀ x∈L,∀ a:qi n l,c₁*(∑ i:Fin l->k3 n,‖a (axis∘i)‖^2)<=W.w (c.1.symm x)*(pairing (f∘c.1.symm) (λ _=>a) (λ _=>a) x).re/(l.factorial:k0)/\W.w (c.1.symm x)*(pairing (f∘c.1.symm) (λ _=>a) (λ _=>a) x).re/(l.factorial:k0)<=c₂*(∑ i:Fin l->k3 n,‖a (axis∘i)‖^2):=by
 by_cases hLe:L.Nonempty
 . let S:Set ((Fin l->k3 n)->k0):={u | ∑ i:Fin l->k3 n,(u i)^2=1};have hc:km S:=isClosed_eq (continuous_finsetSum Finset.univ λ i _=>(continuous_apply i).pow 2) m2
   have hz:Bornology.IsBounded S:=by
     rw[Metric.isBounded_iff_subset_closedBall (0:(Fin l->k3 n)->k0)];refine ⟨1,λ u hu=>?_⟩
     rw[mK,wx,pH k0d];intro i;rw[jQ];have hH:(u i)^2<=∑ j:Fin l->k3 n,(u j)^2:=ww (f:=λ j=>(u j)^2) (λ j _=>jz _) (kM i);rw[hu] at hH
     exact abs_le_one_iff_mul_self_le_one.mpr (by simpa[sq] using hH)
   have h9:kk S:=Metric.isCompact_of_isClosed_isBounded hc hz
   have ho:Nonempty (Fin l->k3 n):=⟨λ _=>(⟨0,by omega⟩,false)⟩
   have hr:S.Nonempty:=by
     obtain ⟨hd⟩:=ho;refine ⟨λ i=>if i=hd then 1 else 0,?_⟩
     change ∑ i:Fin l->k3 n,(if i=hd then (1:k0) else 0)^2=1;rw[kJ hd]
     . simp
     . intro i _ hi;simp [hi]
     . intro hm;exact (hm (kM hd)).elim
   let y:k2 n × ((Fin l->k3 n)->k0)->k0:=λ p=>
     star p.2 ⬝ᵥ (q02 (gram (f∘c.1.symm) p.1)⁻¹ l).mulVec p.2
   have hb (r s:k3 n):kj (λ x=>(gram (f∘c.1.symm) x)⁻¹ r s) L:=((z8 c.1.open_target (hf.smooth c) (hf.pos c) r s).continuousOn).mono hs
   have h4:kj y (L ×ˢ S):=by
     have heq:y=λ p=>∑ i:Fin l->k3 n,∑ j:Fin l->k3 n,
        p.2 i*(∏ r:Fin l,(gram (f∘c.1.symm) p.1)⁻¹ (i r) (j r))*p.2 j:=by
       funext ⟨x,u⟩;simp only[y,dotProduct,mulVec,mF,mG,q02,kB]
       refine kn rfl λ i _=>kn rfl λ j _=>by ring
     rw[heq];refine pI Finset.univ λ i _=>pI Finset.univ λ j _=>?_
     have hN:kj (λ p:k2 n × ((Fin l->k3 n)->k0)=>p.2 i) (L ×ˢ S):=((continuous_apply i).comp wN).continuousOn;have hM:kj (λ p:k2 n × ((Fin l->k3 n)->k0)=>p.2 j) (L ×ˢ S):=((continuous_apply j).comp wN).continuousOn;have hK:kj (λ p:k2 n × ((Fin l->k3 n)->k0)=> ∏ r:Fin l,(gram (f∘c.1.symm) p.1)⁻¹ (i r) (j r)) (L ×ˢ S):=pL Finset.univ λ r _=> (hb (i r) (j r)).comp wO (λ _ hp=>hp.1);exact (hN.mul hK).mul hM
   obtain ⟨t,hk,h8⟩:=(hL.prod h9).exists_isMinOn (hLe.prod hr) h4;obtain ⟨h6,hE,hl⟩:=(hL.prod h9).exists_isMaxOn (hLe.prod hr) h4
   have q:0 < y t:=by
     have hC:t.2≠0:=λ h0=>by
       have h2:∑ i:Fin l->k3 n,(0:k0)^2=1:=by have:=hk.2;rw[h0] at this;exact this
       simp at h2
     exact (q2V (hf.pos c t.1 (hs hk.1)).inv l).dotProduct_mulVec_pos hC
   have h7 (x:k2 n)(hx:x∈L)(u:(Fin l->k3 n)->k0):
       y t*(∑ i,(u i)^2)<=y (x,u)/\y (x,u)<=y h6*(∑ i,(u i)^2):=by
     by_cases hu:u=0
     . subst hu;change y t*(∑ i:Fin l->k3 n,(0:k0)^2)<=star (0:(Fin l->k3 n)->k0) ⬝ᵥ (q02 (gram (f∘c.1.symm) x)⁻¹ l).mulVec 0/\star (0:(Fin l->k3 n)->k0) ⬝ᵥ (q02 (gram (f∘c.1.symm) x)⁻¹ l).mulVec 0<=y h6*(∑ i:Fin l->k3 n,(0:k0)^2);simp [dotProduct,mulVec]
     . have o:0 < ∑ i:Fin l->k3 n,(u i)^2:=by
        obtain ⟨i,hi⟩:∃ i,u i≠0:=by by_contra! h;exact hu (funext h)
        exact wF (sq_pos_of_ne_zero hi) (ww (f:=λ j=>(u j)^2) (λ j _=>jz _) (kM i))
       let r:k0:=sqrt (∑ i,(u i)^2);have hy:0 < r:=jT.mpr o;let v:(Fin l->k3 n)->k0:=λ i=>r⁻¹*u i
       have hG:v∈S:=by change ∑ i,(r⁻¹*u i)^2=1;simp_rw[jA,<- kB,inv_pow];rw[show r^2=∑ i,(u i)^2 from jU o.le,mS o.ne']
       have hw:y (x,u)=r^2*y (x,v):=by
        simp only[y,v,dotProduct,mulVec,mF,mG,kB];refine kn rfl λ i _=>kn rfl λ j _=>?_
        field_simp [hy.ne']
       rw[hw,jU o.le,mY (y t),mY (y h6)];exact ⟨kA (h8 ⟨hx,hG⟩) o.le,kA (hl ⟨hx,hG⟩) o.le⟩
   let ψ:k2 n->k0:=λ x=>
     W.w (c.1.symm x)*sqrt (gram (f∘c.1.symm) x).det/(l.factorial:k0)
   have h3:kj ψ L:=(((W.cont.comp_continuousOn (c.1.continuousOn_symm.mono hs)).mul ((qI (qu c.1.open_target (hf.smooth c))).continuousOn.mono hs).sqrt).div_const _);obtain ⟨h5,hA,he⟩:=hL.exists_isMinOn hLe h3;obtain ⟨hj,hB,ht⟩:=hL.exists_isMaxOn hLe h3
   have d:0 < ψ h5:=jF (jC (W.pos _) (jT.mpr (hf.pos c h5 (hs hA)).det_pos)) (by exact_mod_cast l.factorial_pos)
   have hF:y t<=y h6:=h8 hE;have hg:ψ h5<=ψ hj:=he hB;refine ⟨ψ h5*y t,ψ hj*y h6,jC d q,jH hg hF q.le (d.le.trans hg),λ x hx a=>?_⟩
   have hD:=q2M (f∘c.1.symm) (λ _=>a) x;let ur:(Fin l->k3 n)->k0:=λ i=>(a (axis∘i)).re;let ui:(Fin l->k3 n)->k0:=λ i=>(a (axis∘i)).im
   have ha:∑ i:Fin l->k3 n,‖a (axis∘i)‖^2 =
       (∑ i,(ur i)^2)+(∑ i,(ui i)^2):=by
     rw[<- kE];refine kn rfl λ i _=>?_
     rw[<- Complex.normSq_eq_norm_sq,Complex.normSq_apply];dsimp[ur,ui];ring
   have hq:W.w (c.1.symm x)*(pairing (f∘c.1.symm) (λ _=>a) (λ _=>a) x).re /
       (l.factorial:k0)=ψ x*(y (x,ur)+y (x,ui)):=by
     rw[hD];dsimp[ψ,y,ur,ui];ring
   rw[hq,ha];have h1:=h7 x hx ur;have h2:=h7 x hx ui;have hQ:ψ h5<=ψ x:=he hx;have hP:ψ x<=ψ hj:=ht hx
   have hR:0<=y (x,ur)+y (x,ui):=by
     have:=h1.1;have:=h2.1
     nlinarith [kL (λ i (_:i∈Finset.univ)=>jz (ur i)),kL (λ i (_:i∈Finset.univ)=>jz (ui i))]
   constructor
   . nlinarith [d,q,kL (λ i (_:i∈Finset.univ)=>jz (ur i)),kL (λ i (_:i∈Finset.univ)=>jz (ui i))]
   . nlinarith [d,q,kL (λ i (_:i∈Finset.univ)=>jz (ur i)),kL (λ i (_:i∈Finset.univ)=>jz (ui i))]
 . rw[wS] at hLe;exact ⟨1,1,jO,wc,λ x hx=>(hLe ▸ hx).elim⟩
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q0b(c:k4 n Y){a:k5 n k}(ha:ContDiff k0 ∞ a)(hf:ki a)(h8:tsupport a⊆c.1.target):∃ t:qH n k Y,qj t.1 (c.1.symm '' tsupport a)/\(∀ x∈c.1.target,t.1 c x=a x):=by
 classical
 let K:Set Y:=c.1.symm '' tsupport a;have hK:kk K:=hf.image_of_continuousOn (c.1.continuousOn_symm.mono h8);have hg:K⊆c.1.source:=mO.mpr λ _ p=>c.1.map_target (h8 p)
 let rep:zl n k Y:=λ d x=>
  if x∈(d.1.symm.trans c.1).source then zp (c.1∘d.1.symm) a x else 0
 have r (x:k2 n)(p:x∈c.1.target):rep c x=a x:=by
  have o:x∈(c.1.symm.trans c.1).source:=⟨p,c.1.map_target p⟩;dsimp only[rep];rw[if_pos o]
  have h5:(c.1∘c.1.symm) =ᶠ[nhds x] id:=by
    filter_upwards [c.1.open_target.mem_nhds p] with y hy
    exact c.1.right_inv hy
  have hc:fderiv k0 (c.1∘c.1.symm) x=ContinuousLinearMap.id k0 (k2 n):=by rw[h5.fderiv_eq];exact fderiv_id
  ext v;simp [zp,hc,c.1.right_inv p]
 have l:qj rep K:=by
  intro d x p hn;by_cases o:x∈(d.1.symm.trans c.1).source
  . dsimp only[rep];rw[if_pos o];have h4:c.1 (d.1.symm x)∉tsupport a:=λ hm=> hn ⟨c.1 (d.1.symm x),hm,c.1.left_inv o.2⟩;have h0:a (c.1 (d.1.symm x))=0:=kv h4;ext v;simp [zp,h0]
  . dsimp only[rep];rw[if_neg o]
 have q:rep∈q1T n k Y:=by
  refine ⟨?_,?_,λ d x p=>by dsimp only[rep];rw[if_neg (λ h=>p h.1)],K,hK,l⟩
  . intro f d₂ x p v;by_cases h1:x∈(f.1.symm.trans c.1).source
    . have h2:d₂.1 (f.1.symm x)∈(d₂.1.symm.trans c.1).source:=⟨d₂.1.map_source p.2,by
        change d₂.1.symm (d₂.1 (f.1.symm x))∈c.1.source;rw[d₂.1.left_inv (show f.1.symm x∈d₂.1.source from p.2)];exact h1.2⟩
      dsimp only[rep];rw[if_pos h1,if_pos h2]
      have h5:(c.1∘f.1.symm) =ᶠ[nhds x] (c.1∘d₂.1.symm)∘(d₂.1∘f.1.symm):=by
       filter_upwards [(f.1.symm.trans d₂.1).open_source.mem_nhds p] with y hy
       simp only[wd];rw[d₂.1.left_inv (show f.1.symm y∈d₂.1.source from hy.2)]
      have he:ka (c.1∘d₂.1.symm) (d₂.1 (f.1.symm x)):=(((qR d₂ c).contDiffAt ((d₂.1.symm.trans c.1).open_source.mem_nhds h2)).restrict_scalars k0).differentiableAt (by decide)
      have hd:ka (d₂.1∘f.1.symm) x:=(((qR f d₂).contDiffAt ((f.1.symm.trans d₂.1).open_source.mem_nhds p)).restrict_scalars k0).differentiableAt (by decide)
      have h6:fderiv k0 (c.1∘f.1.symm) x =
        (fderiv k0 (c.1∘d₂.1.symm) (d₂.1 (f.1.symm x))).comp (fderiv k0 (d₂.1∘f.1.symm) x):=by
       rw[h5.fderiv_eq,fderiv_comp x he hd];rfl
      change a (c.1 (f.1.symm x)) (λ i=>fderiv k0 (c.1∘f.1.symm) x (v i)) =a (c.1 (d₂.1.symm (d₂.1 (f.1.symm x)))) (λ i=>fderiv k0 (c.1∘d₂.1.symm) (d₂.1 (f.1.symm x)) (fderiv k0 (d₂.1∘f.1.symm) x (v i)));rw[d₂.1.left_inv (show f.1.symm x∈d₂.1.source from p.2),h6];rfl
    . have h2:d₂.1 (f.1.symm x)∉(d₂.1.symm.trans c.1).source:=λ hm=>by
       have h3:d₂.1.symm (d₂.1 (f.1.symm x))∈c.1.source:=hm.2;rw[d₂.1.left_inv (show f.1.symm x∈d₂.1.source from p.2)] at h3;exact h1 ⟨p.1,h3⟩
      dsimp only[rep];rw[if_neg h1,if_neg h2];simp
  . intro d x p;refine ContDiffAt.contDiffWithinAt ?_
    by_cases o:x∈(d.1.symm.trans c.1).source
    . have ho:=(d.1.symm.trans c.1).open_source;have h9:=q1V ho ((qR d c).restrict_scalars k0) (λ _ hy=>c.1.map_source hy.2) ha.contDiffOn;refine (h9.contDiffAt (ho.mem_nhds o)).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds o] with y hy
      dsimp only[rep];rw[if_pos hy]
    . have h4:d.1.symm x∉K:=λ hm=>o ⟨p,hg hm⟩;refine (contDiffAt_const (c:=(0:qi n k))).congr_of_eventuallyEq ?_
      filter_upwards [d.1.open_target.mem_nhds p,(d.1.symm.continuousAt p).preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds h4)] with y hy hyK
      exact l d y hy hyK
 exact ⟨⟨rep,q⟩,l,r⟩
lemma q2F(d:q5 n f)(W:zW Y)(H:q7 d W E)(c:k4 n Y){a b:qa d l}(q:qj a.1 c.1.source):inner k1 (H.put l a) (H.put l b) =∫ x in c.1.target,(W.w (c.1.symm x):k1) *pairing (f∘c.1.symm) (b.1 c) (a.1 c) x/(l.factorial:k1):=by
 have p:q0d c c.1.source=c.1.target:=Set.ext λ _=>⟨λ h=>h.2,λ h=>⟨c.1.map_target h,h⟩⟩;rw[H.same]
 have i:∀ y∉c.1.source,qS d W a b y=0:=λ y hy=>by unfold qS;rw[q.scalar_zero b.1 hy,wa,zero_div]
 rw[<- pl i,vS,d.factor_transform.integral c c.1.open_source.measurableSet (Set.Subset.refl _) (d.factor_cont c) (λ _ hx=>(d.factor_pos c hx).le) (vC d W a b).aestronglyMeasurable.restrict,p];refine j1 c.1.open_target.measurableSet λ x hx=>?_
 unfold qS;have o:(zx f c x:k1)*scalar f a.1 b.1 (c.1.symm x) =pairing (f∘c.1.symm) (b.1 c) (a.1 c) x:=jg.symm.trans (vs d a.property.1.1 b.property.1.1 c hx);rw[jg,mX,mX,<- mZ,mY (zx f c x:k1),mZ,<- mX,o]
lemma q0L(i:q5 n f)(W:zW Y)(H:q7 i W E)(c:k4 n Y){a:qa i l}(q:qj a.1 c.1.source):‖H.put l a‖^2=∫ x in c.1.target,W.w (c.1.symm x)*(pairing (f∘c.1.symm) (a.1 c) (a.1 c) x).re/(l.factorial:k0):=by
 have p:q0d c c.1.source=c.1.target:=Set.ext λ _=>⟨λ h=>h.2,λ h=>⟨c.1.map_target h,h⟩⟩;rw[H.norm_sq]
 have d:∀ y∉c.1.source,zE W a y=0:=λ y hy=>by unfold zE qS;rw[q.scalar_zero a.1 hy,wa,zero_div,Complex.zero_re]
 rw[<- pl d,vS,i.factor_transform.integral c c.1.open_source.measurableSet (Set.Subset.refl _) (i.factor_cont c) (λ _ hx=>(i.factor_pos c hx).le) (zu W a).aestronglyMeasurable.restrict,p];refine j1 c.1.open_target.measurableSet λ x hx=>?_
 unfold zE qS
 have o:zx f c x*(scalar f a.1 a.1 (c.1.symm x)).re =
   (pairing (f∘c.1.symm) (a.1 c) (a.1 c) x).re:=by
  have:=mw Complex.re (vs i a.property.1.1 a.property.1.1 c hx)
  simpa[jg] using this
 rw[jn,<- jd,pn,jf];rw[mX,<- mZ,mY (zx f c x),mZ,<- mX,o,<- mX]
lemma q1j{g:k2 n->k1}(a:MemLp g 2 volume):‖a.toLp g‖^2=∫ x:k2 n,‖g x‖^2:=by
 rw[Lp.norm_toLp,a.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
  ENNReal.toReal_ofReal (k09 (kY λ _=>k09 (js _) _) _),
  <- Real.rpow_natCast,<- Real.rpow_mul (kY λ _=>k09 (js _) _)]
 simp
lemma q0j{g:k2 n->k1}(c:MemLp g 2 volume)(F:Lp k1 2 volume):‖c.toLp g-F‖^2=∫ x:k2 n,‖g x-(F:k2 n->k1) x‖^2:=by
 have a:MemLp (g-(F:k2 n->k1)) 2 volume:=c.sub (Lp.memLp F)
 have heq:c.toLp g-F=a.toLp (g-(F:k2 n->k1)):=Lp.ext (by
  filter_upwards [Lp.coeFn_sub (c.toLp g) F,c.coeFn_toLp,a.coeFn_toLp] with x h1 h2 h3
  simp only[mD] at h1 h3 ⊢;rw[h1,h2,h3])
 rw[heq,q1j a];rfl
lemma q1G [CompleteSpace E](hn:1<=n)(hf:q5 n f)(W:zW Y)(H:q7 hf W E)(c:k4 n Y){hD:Set Y}(xJ:kk hD)(hr:hD⊆c.1.source){l:ℕ}{z:E}(hz:z∈H.over l hD):
   let L:=c.1 '' hD
   ∃ Z:(Fin l->k3 n)->k2 n->k1,(∀ i,kf (Z i) volume/\kf (λ x=>‖Z i x‖^2) volume/\∀ᵐ x ∂volume,x∉L->Z i x=0) ∧
     (∀ᵐ x ∂volume,∀ i,q1 (λ j=>Z j x) (axis∘i)=Z i x) ∧
     (∀ b:qH n l Y,qj b.1 c.1.source->inner k1 (H.embed (q3 l b)) z =∫ x in c.1.target,(W.w (c.1.symm x):k1) *pairing (f∘c.1.symm) (λ y=>q1 (λ j=>Z j y)) (b.1 c) x /(l.factorial:k1)) ∧
     (∀{hB:Set Y},kk hB->hD⊆hB->hB⊆c.1.source->∃ C₂>0,∀ w:qH n l Y,qj w.1 hB->‖H.embed (q3 l w)-z‖^2 ≤
           C₂*∑ i:Fin l->k3 n,∫ x:k2 n,‖c.1.target.indicator (λ y=>w.1 c y (axis∘i)) x-Z i x‖^2):=by
 intro L;have hL:kk L:=xJ.image_of_continuousOn (c.1.continuousOn.mono hr);have hj:L⊆c.1.target:=mO.mpr λ _ hy=>c.1.map_source (hr hy);obtain ⟨h9,ht,x0,_,y5⟩:=q1e hn hf W c hL hj l;obtain ⟨y2,x5,hh⟩:=wh.mp hz;choose a ha_supp ha_eq using x5;have ha':(λ m=>H.put l (a m))=y2:=funext ha_eq;rw[<- ha'] at hh;let comp (m:ℕ) (i:Fin l->k3 n) (x:k2 n):k1:=L.indicator (λ y=>(a m).1 c y (axis∘i)) x
 have o (m:ℕ)(i:Fin l->k3 n):MemLp (comp m i) 2 volume:=by
   have hv:kj (λ y=>(a m).1 c y (axis∘i)) L:=((k8 k0 (k2 n) k1 (axis∘i)).continuous.comp_continuousOn ((a m).property.1.2 c)).mono hj
   have xg:kf (λ x=>‖comp m i x‖^2) volume:=by
     have heq:(λ x=>‖comp m i x‖^2)=L.indicator (λ y=>‖(a m).1 c y (axis∘i)‖^2):=by funext x;by_cases hx:x∈L <;> simp [comp,hx]
     rw[heq];exact ((hv.norm.pow 2).integrableOn_compact hL).integrable_indicator hL.measurableSet
   have hY:kh (comp m i) volume:=(m0 hL.measurableSet).mpr (hv.aestronglyMeasurable hL.measurableSet);exact (jZ hY).mpr xg
 have hQ (v t:ℕ)(i:Fin l->k3 n):
     (∫ x:k2 n,‖comp v i x-comp t i x‖^2)<=h9⁻¹*‖H.put l (a v)-H.put l (a t)‖^2:=by
   have xO:H.put l (a v)-H.put l (a t)=H.put l (a v-a t):=(LinearMap.map_sub (H.put l) (a v) (a t)).symm
   have hX:qj (a v-a t).1 c.1.source:=λ d x hx hn=>by change (a v).1 d x-(a t).1 d x=0;rw[ha_supp v d x hx (λ h=>hn (hr h)),ha_supp t d x hx (λ h=>hn (hr h)),w2]
   rw[xO,q0L hf W H c hX]
   have hu:(λ x:k2 n=>‖comp v i x-comp t i x‖^2) =
       L.indicator (λ y=>‖(a v-a t).1 c y (axis∘i)‖^2):=by
     funext x;by_cases hx:x∈L <;> simp [comp,hx]
   rw[hu,j0 hL.measurableSet]
   have yb:(∫ x in L,‖(a v-a t).1 c x (axis∘i)‖^2)<=h9⁻¹*∫ x in L,W.w (c.1.symm x) *
         (pairing (f∘c.1.symm) ((a v-a t).1 c) ((a v-a t).1 c) x).re/(l.factorial:k0):=by
     rw[<- kT];have xh:kg (λ x=>‖(a v-a t).1 c x (axis∘i)‖^2) L volume:=((((k8 k0 (k2 n) k1 (axis∘i)).continuous.comp_continuousOn ((a v-a t).property.1.2 c)).mono hj).norm.pow 2).integrableOn_compact hL
     have xU:kg (λ x=>W.w (c.1.symm x) *
         (pairing (f∘c.1.symm) ((a v-a t).1 c) ((a v-a t).1 c) x).re/(l.factorial:k0)) L volume:=by
       have hv:kj (λ x=>W.w (c.1.symm x) *
           (pairing (f∘c.1.symm) ((a v-a t).1 c) ((a v-a t).1 c) x).re/(l.factorial:k0)) L:=by
         intro x hx;have hp:=q1C ((hf.smooth c).contDiffAt (c.1.open_target.mem_nhds (hj hx))) (hf.pos c x (hj hx)) (((a v-a t).property.1.2 c).continuousAt (c.1.open_target.mem_nhds (hj hx)));exact (((W.cont.continuousAt.comp (c.1.symm.continuousAt (hj hx))).mul hp).div_const _).continuousWithinAt
       exact hv.integrableOn_compact hL
     refine setIntegral_mono_on xh (xU.const_mul h9⁻¹) hL.measurableSet λ x hx=>?_
     have h1:=(y5 x hx ((a v-a t).1 c x)).1;have h2:‖(a v-a t).1 c x (axis∘i)‖^2<=∑ j:Fin l->k3 n,‖(a v-a t).1 c x (axis∘j)‖^2:=ww (f:=λ j=>‖(a v-a t).1 c x (axis∘j)‖^2) (λ j _=>jz _) (kM i);have h3:=(kA h2 x0.le).trans h1;rwa[le_inv_mul_iff₀ x0]
   have xv:(∫ x in L,W.w (c.1.symm x) *(pairing (f∘c.1.symm) ((a v-a t).1 c) ((a v-a t).1 c) x).re/(l.factorial:k0)) =∫ x in c.1.target,W.w (c.1.symm x) *
         (pairing (f∘c.1.symm) ((a v-a t).1 c) ((a v-a t).1 c) x).re/(l.factorial:k0):=by
     rw[<- j0 hL.measurableSet,<- j0 c.1.open_target.measurableSet];refine kU (ko λ x=>?_)
     by_cases hxL:x∈L
     . rw[kx hxL,kx (hj hxL)]
     . rw[kw hxL];by_cases hxU:x∈c.1.target
       . rw[kx hxU];have hG:c.1.symm x∉hD:=λ hm=>hxL ⟨c.1.symm x,hm,c.1.right_inv hxU⟩
         have h0:(a v-a t).1 c x=0:=by change (a v).1 c x-(a t).1 c x=0;rw[ha_supp v c x hxU hG,ha_supp t c x hxU hG,w2]
         simp [pairing,h0]
       . rw[kw hxU]
   rwa[<- xv]
 have y7 (i:Fin l->k3 n):∃ f:Lp k1 2 volume,
     Tendsto (λ m=>(o m i).toLp (comp m i)) atTop (nhds f):=by
   refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr λ δ hδ=>?_)
   obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hh.cauchySeq (δ/(sqrt h9⁻¹+1)) (by positivity)
   refine ⟨N,λ v hm₁ t hm₂=>?_⟩
   rw[mH,<- MemLp.toLp_sub (o v i) (o t i)];have xQ:=hQ v t i
   have x6:‖((o v i).sub (o t i)).toLp (comp v i-comp t i)‖ =
       sqrt (∫ x:k2 n,‖comp v i x-comp t i x‖^2):=by
     rw[<- jV (js _),q1j ((o v i).sub (o t i))];rfl
   rw[x6]
   have xG:sqrt (∫ x:k2 n,‖comp v i x-comp t i x‖^2) ≤
       sqrt h9⁻¹*‖H.put l (a v)-H.put l (a t)‖:=by
     refine (Real.sqrt_le_sqrt xQ).trans_eq ?_
     rw[wZ (inv_nonneg.mpr x0.le),jV (js _)]
   have xm:=hN v hm₁ t hm₂;rw[mH] at xm
   have xx:0 < sqrt h9⁻¹+1:=by positivity
   calc
     sqrt (∫ x:k2 n,‖comp v i x-comp t i x‖^2)
       ≤ sqrt h9⁻¹*‖H.put l (a v)-H.put l (a t)‖:=xG
     _<=(sqrt h9⁻¹+1)*‖H.put l (a v)-H.put l (a t)‖:=kz (by linarith) (js _)
     _ < (sqrt h9⁻¹+1)*(δ/(sqrt h9⁻¹+1)):=mul_lt_mul_of_pos_left xm xx
     _=δ:=mU δ xx.ne'
 choose F hF using y7;let Z (i:Fin l->k3 n) (x:k2 n):k1:=L.indicator (F i) x
 have hq (i:Fin l->k3 n):Z i =ᵐ[volume] F i:=by
   have h0:∀ᵐ x ∂volume,x∉L->(F i:k2 n->k1) x=0:=by
     have x7:Tendsto (λ m=>∫ x:k2 n,‖comp m i x-(F i:k2 n->k1) x‖^2) atTop (nhds 0):=by
       have h1:Tendsto (λ m=>‖(o m i).toLp (comp m i)-F i‖^2) atTop (nhds 0):=by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hF i)).pow 2
       exact h1.congr λ m=>q0j (o m i) (F i)
     have xj:(∫ x in Lᶜ,‖(F i:k2 n->k1) x‖^2)=0:=by
       have xG (m:ℕ):(∫ x in Lᶜ,‖(F i:k2 n->k1) x‖^2) ≤
           ∫ x:k2 n,‖comp m i x-(F i:k2 n->k1) x‖^2:=by
         have xc:kf (λ x=>‖comp m i x-(F i:k2 n->k1) x‖^2) volume:=(jZ (((o m i).sub (Lp.memLp (F i))).aestronglyMeasurable)).mp ((o m i).sub (Lp.memLp (F i)))
         have heq:(∫ x in Lᶜ,‖(F i:k2 n->k1) x‖^2) =∫ x in Lᶜ,‖comp m i x-(F i:k2 n->k1) x‖^2:=
           j1 hL.isClosed.measurableSet.compl λ x hx=>by simp [comp,Set.indicator_of_notMem hx]
         rw[heq];exact setIntegral_le_integral xc (ko λ _=>jz _)
       have xS:(∫ x in Lᶜ,‖(F i:k2 n->k1) x‖^2)<=0:=ge_of_tendsto x7 (ko xG);exact wE xS (kY λ _=>jz _)
     have y0:kg (λ x=>‖(F i:k2 n->k1) x‖^2) Lᶜ volume:=((jZ (Lp.aestronglyMeasurable (F i))).mp (Lp.memLp (F i))).integrableOn;have xr:=(integral_eq_zero_iff_of_nonneg_ae (ko λ _=>jz _) y0).mp xj;rw[Filter.EventuallyEq,ae_restrict_iff' hL.isClosed.measurableSet.compl] at xr;filter_upwards [xr] with x hx hnx
     have xP:‖(F i:k2 n->k1) x‖^2=0:=hx hnx;exact wB.mp (pf.mp xP)
   filter_upwards [h0] with x hx
   by_cases hxL:x∈L
   . exact kx hxL _
   . dsimp only[Z];rw[kw hxL,hx hxL]
 have hA (i:Fin l->k3 n):kf (λ x=>‖Z i x‖^2) volume:=((jZ (Lp.aestronglyMeasurable (F i))).mp (Lp.memLp (F i))).congr (hq i |>.symm.mono λ x hx=>by dsimp only;rw[hx])
 have h7 (i:Fin l->k3 n):kh (Z i) volume:=(Lp.aestronglyMeasurable (F i)).congr (hq i).symm;have hS (i:Fin l->k3 n):∀ᵐ x ∂volume,x∉L->Z i x=0:=ko λ x hx=>kw hx _;have hJ (i:Fin l->k3 n):kf (Z i) volume:=q04 hL (h7 i) (hA i) (hS i)
 have hI (i:Fin l->k3 n):
     Tendsto (λ m=>∫ x:k2 n,‖comp m i x-Z i x‖^2) atTop (nhds 0):=by
   have h1:Tendsto (λ m=>‖(o m i).toLp (comp m i)-F i‖^2) atTop (nhds 0):=by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hF i)).pow 2
   exact h1.congr λ m=>(q0j (o m i) (F i)).trans (kU ((hq i).symm.mono λ x hx=>by dsimp only;rw[hx]))
 have x1:∀ᵐ x ∂volume,∀ i,q1 (λ j=>Z j x) (axis∘i)=Z i x:=by
   have xs (i:Fin l->k3 n):∀ᵐ x ∂volume,q1 (λ j=>Z j x) (axis∘i)=Z i x:=by
     have y8 (m:ℕ)(x:k2 n):q1 (λ j=>comp m j x) (axis∘i)=comp m i x:=by
       by_cases hx:x∈L
       . simp only[comp,kx hx,q1t]
       . simp only[comp,kw hx,q1];simp
     have x9:∃ C:k0,0<=C/\∀(h9 ht:(Fin l->k3 n)->k1),‖q1 h9 (axis∘i)-q1 ht (axis∘i)‖^2 ≤
           C*∑ j:Fin l->k3 n,‖h9 j-ht j‖^2:=by
       let M:k0:=∑ j:Fin l->k3 n,‖(l.factorial:k1)⁻¹*qA l j (axis∘i)‖^2;refine ⟨M,kL λ _ _=>jz _,λ h9 ht=>?_⟩
       have xH:q1 h9 (axis∘i)-q1 ht (axis∘i) =
           ∑ j:Fin l->k3 n,((l.factorial:k1)⁻¹*qA l j (axis∘i))*(h9 j-ht j):=by
         unfold q1;simp only[kq,qq,jn,kB,<- kF]
         refine kn rfl λ j _=>by ring
       rw[xH]
       calc
         ‖∑ j:Fin l->k3 n,((l.factorial:k1)⁻¹*qA l j (axis∘i))*(h9 j-ht j)‖^2
           ≤ (∑ j:Fin l->k3 n,‖(l.factorial:k1)⁻¹*qA l j (axis∘i)‖*‖h9 j-ht j‖)^2:=by
             refine jG (js _) ((jy _ _).trans_eq ?_) 2
             refine kn rfl λ j _=>jt _ _
         _<=M*∑ j:Fin l->k3 n,‖h9 j-ht j‖^2:=kQ Finset.univ _ _
     obtain ⟨C,yc,hC⟩:=x9
     have hP:kf (λ x=>‖q1 (λ j=>Z j x) (axis∘i)-Z i x‖^2) volume:=by
       have hY:kh (λ x=>q1 (λ j=>Z j x) (axis∘i)-Z i x) volume:=by
         have heq:(λ x=>q1 (λ j=>Z j x) (axis∘i)-Z i x) =
             λ x=>(l.factorial:k1)⁻¹*(∑ j:Fin l->k3 n,Z j x*qA l j (axis∘i))-Z i x:=by
           funext x;unfold q1;simp
         rw[heq];exact (m1.mul (wW Finset.univ λ j _=> (h7 j).mul m1)).sub (h7 i)
       have xi:kf (λ x=>2*(C*∑ j:Fin l->k3 n,‖Z j x‖^2)+2*‖Z i x‖^2) volume:=(((pK Finset.univ λ j _=>hA j).const_mul C).const_mul 2).add ((hA i).const_mul 2);refine xi.mono' (hY.norm.pow 2) (ko λ x=>?_)
       rw[jQ,jR (jz _)]
       have yd:q1 (0:(Fin l->k3 n)->k1) (axis∘i)=0:=by rw[zK];rfl
       have h1:=hC (λ j=>Z j x) 0;rw[yd,w3] at h1
       have h2:∑ j:Fin l->k3 n,‖Z j x-(0:(Fin l->k3 n)->k1) j‖^2=∑ j,‖Z j x‖^2:=by simp
       rw[h2] at h1;exact (q16 _ _).trans (wG (kA h1 jN) wc)
     have h0:(∫ x:k2 n,‖q1 (λ j=>Z j x) (axis∘i)-Z i x‖^2)=0:=by
       have xF (m:ℕ):(∫ x:k2 n,‖q1 (λ j=>Z j x) (axis∘i)-Z i x‖^2)<=2*C*(∑ j:Fin l->k3 n,∫ x:k2 n,‖comp m j x-Z j x‖^2) +
           2*∫ x:k2 n,‖comp m i x-Z i x‖^2:=by
         have y3 (x:k2 n):‖q1 (λ j=>Z j x) (axis∘i)-Z i x‖^2 ≤
             2*C*(∑ j:Fin l->k3 n,‖comp m j x-Z j x‖^2)+2*‖comp m i x-Z i x‖^2:=by
           have heq:q1 (λ j=>Z j x) (axis∘i)-Z i x =(q1 (λ j=>Z j x) (axis∘i)-q1 (λ j=>comp m j x) (axis∘i)) +(comp m i x-Z i x):=by rw[y8 m x];ring
           rw[heq];have h1:=hC (λ j=>Z j x) (λ j=>comp m j x)
           have xM:∑ j:Fin l->k3 n,‖Z j x-comp m j x‖^2=∑ j,‖comp m j x-Z j x‖^2:=kn rfl λ j _=>by rw[norm_sub_rev]
           rw[xM] at h1;have h2:=(q21 (q1 (λ j=>Z j x) (axis∘i)-q1 (λ j=>comp m j x) (axis∘i)) (comp m i x-Z i x)).trans (wG (kA h1 jN) wc);rwa[<- mZ] at h2
         have ho (j:Fin l->k3 n):kf (λ x=>‖comp m j x-Z j x‖^2) volume:=(jZ (((o m j).aestronglyMeasurable.sub (h7 j)))).mp ((o m j).sub ((jZ (h7 j)).mpr (hA j)));refine (kX hP ((((pK Finset.univ λ j _=>ho j).const_mul (2*C))).add ((ho i).const_mul 2)) y3).trans_eq ?_
         change (∫ x:k2 n,2*C*(∑ j:Fin l->k3 n,‖comp m j x-Z j x‖^2) +2*‖comp m i x-Z i x‖^2)=_;rw[kV ((pK Finset.univ λ j _=>ho j).const_mul _) ((ho i).const_mul _),kT,kT,pJ Finset.univ λ j _=>ho j]
       have xB:Tendsto (λ m=>2*C*(∑ j:Fin l->k3 n,∫ x:k2 n,‖comp m j x-Z j x‖^2) +
           2*∫ x:k2 n,‖comp m i x-Z i x‖^2) atTop (nhds 0):=by
         have xN:Tendsto (λ m=>∑ j:Fin l->k3 n,∫ x:k2 n,‖comp m j x-Z j x‖^2) atTop (nhds 0):=by simpa using pM Finset.univ λ j _=>hI j
         simpa using (wK.mul xN).add (wK.mul (hI i))
       exact wE (ge_of_tendsto xB (ko xF)) (kY λ _=>jz _)
     have xr:=(integral_eq_zero_iff_of_nonneg_ae (ko λ _=>jz _) hP).mp h0;filter_upwards [xr] with x hx
     exact sub_eq_zero.mp (wB.mp (pf.mp hx))
   exact mP.mpr xs
 refine ⟨Z,λ i=>⟨hJ i,hA i,hS i⟩,x1,?_,?_⟩
 . intro b hb;have xe:Tendsto (λ m=>inner k1 (H.embed (q3 l b)) (H.put l (a m))) atTop (nhds (inner k1 (H.embed (q3 l b)) z)):=wK.inner hh;let h5 (j:Fin l->k3 n) (x:k2 n):k1:=(W.w (c.1.symm x):k1)*(sqrt (gram (f∘c.1.symm) x).det:k1) *(∑ r:Fin l->k3 n,(∏ s:Fin l,((gram (f∘c.1.symm) x)⁻¹ (j s) (r s):k1)) *star (b.1 c x (axis∘r)))/(l.factorial:k1)
   have he (j:Fin l->k3 n):kj (h5 j) L:=by have hW:=kc (W.cont.comp_continuousOn (c.1.continuousOn_symm.mono hj));have xX:=kc ((qI (qu c.1.open_target (hf.smooth c))).continuousOn.mono hj).sqrt;have xT (p q:k3 n):kj (λ x=>((gram (f∘c.1.symm) x)⁻¹ p q:k1)) L:=kc ((z8 c.1.open_target (hf.smooth c) (hf.pos c) p q).continuousOn.mono hj);have xY (r:Fin l->k3 n):kj (λ x=>star (b.1 c x (axis∘r))) L:=k7.continuous.comp_continuousOn ((k8 k0 (k2 n) k1 (axis∘r)).continuous.comp_continuousOn ((b.property.2.1 c).continuousOn.mono hj));exact ((hW.mul xX).mul (pI Finset.univ λ r _=> (pL Finset.univ λ s _=>xT (j s) (r s)).mul (xY r))).div_const _
   have hH (x:k2 n)(u:qi n l):(W.w (c.1.symm x):k1)*pairing (f∘c.1.symm) (λ _=>u) (b.1 c) x/(l.factorial:k1) =
         ∑ j:Fin l->k3 n,h5 j x*u (axis∘j):=by
     unfold pairing h5;simp only[kB,kC,pD];refine kn rfl λ j _=>?_
     refine kn rfl λ r _=>by ring
   have x3 (m:ℕ):inner k1 (H.embed (q3 l b)) (H.put l (a m)) =
       ∑ j:Fin l->k3 n,∫ x in L,h5 j x*comp m j x:=by
     rw[H.embed_put,q2F hf W H c (show qj (qe hf l b).1 c.1.source from hb)]
     have x4:(∫ x in c.1.target,(W.w (c.1.symm x):k1) *pairing (f∘c.1.symm) ((a m).1 c) (b.1 c) x/(l.factorial:k1)) =
         ∫ x in L,∑ j:Fin l->k3 n,h5 j x*comp m j x:=by
       rw[<- j0 c.1.open_target.measurableSet,<- j0 hL.measurableSet];refine kU (ko λ x=>?_)
       by_cases hxL:x∈L
       . rw[kx (hj hxL),kx hxL];change (W.w (c.1.symm x):k1)*pairing (f∘c.1.symm) (λ _=>(a m).1 c x) (b.1 c) x/(l.factorial:k1)=_;rw[hH x ((a m).1 c x)]
         refine Finset.sum_congr rfl λ j _=>by simp [comp,hxL]
       . rw[kw hxL];by_cases hxU:x∈c.1.target
         . rw[kx hxU];have hG:c.1.symm x∉hD:=λ hm=>hxL ⟨c.1.symm x,hm,c.1.right_inv hxU⟩;have h0:(a m).1 c x=0:=ha_supp m c x hxU hG;simp [pairing,h0]
         . rw[kw hxU]
     change (∫ x in c.1.target,(W.w (c.1.symm x):k1) *pairing (f∘c.1.symm) ((a m).1 c) (b.1 c) x/(l.factorial:k1))=_;rw[x4]
     have hi (j:Fin l->k3 n):kg (λ x=>h5 j x*comp m j x) L volume:=by
       have hc:kj (λ x=>h5 j x*(a m).1 c x (axis∘j)) L:=(he j).mul (((k8 k0 (k2 n) k1 (axis∘j)).continuous.comp_continuousOn ((a m).property.1.2 c)).mono hj)
       exact (hc.integrableOn_compact hL).congr_fun (λ x hx=>by simp [comp,hx]) hL.measurableSet
     exact pJ Finset.univ λ j _=>hi j
   have xt:(∫ x in c.1.target,(W.w (c.1.symm x):k1) *pairing (f∘c.1.symm) (λ y=>q1 (λ j=>Z j y)) (b.1 c) x/(l.factorial:k1)) =
       ∑ j:Fin l->k3 n,∫ x in L,h5 j x*Z j x:=by
     have y6 (j:Fin l->k3 n):kg (λ x=>h5 j x*Z j x) L volume:=by
       obtain ⟨M,hM⟩:=hL.exists_bound_of_continuousOn (he j)
       refine ((hJ j).integrableOn.norm.const_mul (max M 0)).mono' (((he j).aestronglyMeasurable hL.measurableSet).mul (h7 j).restrict)
         (ae_restrict_of_forall_mem hL.measurableSet λ x hx=>by rw[jt];exact kz ((hM x hx).trans (jI _ _)) (js _))
     rw[<- pJ Finset.univ λ j _=>y6 j,<- j0 c.1.open_target.measurableSet,<- j0 hL.measurableSet];refine kU ?_
     filter_upwards [x1] with x hx
     by_cases hxL:x∈L
     . rw[kx (hj hxL),kx hxL];change (W.w (c.1.symm x):k1)*pairing (f∘c.1.symm) (λ _=>q1 (λ j=>Z j x)) (b.1 c) x/(l.factorial:k1)=_;rw[hH x _]
       refine kn rfl λ j _=>by rw[hx j]
     . rw[kw hxL];by_cases hxU:x∈c.1.target
       . rw[kx hxU]
         have h0:q1 (λ j=>Z j x)=0:=by rw[show (λ j=>Z j x)=0 from funext λ j=>kw hxL _,zK]
         simp [pairing,h0]
       . rw[kw hxU]
   have x8:Tendsto (λ m=>∑ j:Fin l->k3 n,∫ x in L,h5 j x*comp m j x) atTop
       (nhds (∑ j:Fin l->k3 n,∫ x in L,h5 j x*Z j x)):=by
     refine pM Finset.univ λ j _=>?_
     obtain ⟨M',ya⟩:=hL.exists_bound_of_continuousOn (he j);let M:k0:=max M' 1;have hK:0 < M:=wF jO (jJ _ _);have xk (x:k2 n) (hx:x∈L):‖h5 j x‖<=M:=(ya x hx).trans (jI _ _);rw[wL];intro ε hε;let V:k0:=(volume L).toReal+1
     have xu:0 < V:=by positivity
     let η:k0:=ε/(2*M*V)
     have xb:0 < η:=by positivity
     obtain ⟨N,hN⟩:=wL.mp (hI j) (2*η*ε/M) (by positivity)
     refine ⟨N,λ m hm=>?_⟩
     rw[mH]
     have xW:kg (λ x=>h5 j x*comp m j x) L volume:=by
       have hc:kj (λ x=>h5 j x*(a m).1 c x (axis∘j)) L:=(he j).mul (((k8 k0 (k2 n) k1 (axis∘j)).continuous.comp_continuousOn ((a m).property.1.2 c)).mono hj)
       exact (hc.integrableOn_compact hL).congr_fun (λ x hx=>by simp [comp,hx]) hL.measurableSet
     have xV:kg (λ x=>h5 j x*Z j x) L volume:=((hJ j).integrableOn.norm.const_mul M).mono' (((he j).aestronglyMeasurable hL.measurableSet).mul (h7 j).restrict)
         (ae_restrict_of_forall_mem hL.measurableSet λ x hx=>by rw[jt];exact kz (xk x hx) (js _))
     have hZ:kf (λ x:k2 n=>‖comp m j x-Z j x‖^2) volume:=(jZ (((o m j).aestronglyMeasurable.sub (h7 j)))).mp ((o m j).sub ((jZ (h7 j)).mpr (hA j)))
     have hu:(∫ x in L,h5 j x*comp m j x)-(∫ x in L,h5 j x*Z j x) =
         ∫ x in L,h5 j x*(comp m j x-Z j x):=by
       rw[<- kW xW xV]
       exact j1 hL.measurableSet λ x _=>by ring
     rw[hu];have xi:kg (λ x=>M*η+(M/(4*η))*‖comp m j x-Z j x‖^2) L volume:=(integrableOn_const (hs:=hL.measure_lt_top.ne)).add (hZ.integrableOn.const_mul _)
     have xl (x:k2 n)(hx:x∈L):
         ‖h5 j x*(comp m j x-Z j x)‖<=M*η+(M/(4*η))*‖comp m j x-Z j x‖^2:=by
       rw[jt]
       have h1:‖comp m j x-Z j x‖<=η+(4*η)⁻¹*‖comp m j x-Z j x‖^2:=by
         have xQ:0<=(‖comp m j x-Z j x‖-2*η)^2:=jz _
         have h4:0 < 4*η:=by positivity
         rw[<- mul_le_mul_iff_right₀ h4]
         have xE:(4*η)*(η+(4*η)⁻¹*‖comp m j x-Z j x‖^2) =4*η^2+‖comp m j x-Z j x‖^2:=by field_simp [h4.ne']
         rw[xE];nlinarith
       have h2:=jH (xk x hx) h1 (js _) hK.le;refine h2.trans_eq ?_;ring
     have xK:‖∫ x in L,h5 j x*(comp m j x-Z j x)‖ ≤
         M*η*(volume L).toReal+(M/(4*η))*∫ x:k2 n,‖comp m j x-Z j x‖^2:=by
       refine (norm_integral_le_integral_norm _).trans ?_
       refine (setIntegral_mono_on (xW.sub xV |>.congr_fun (λ _ _=>by simp only[mD];ring) hL.measurableSet).norm
         xi hL.measurableSet xl).trans ?_
       rw[kV (integrableOn_const (C:=M*η) (hs:=hL.measure_lt_top.ne)) (hZ.integrableOn.const_mul _),setIntegral_const,jn,Measure.real_def,kT,mY (volume L).toReal]
       exact wG wc (kA (setIntegral_le_integral hZ (ko λ _=>jz _)) (by positivity))
     have xZ:=hN m hm;rw[Real.dist_eq,w3,jR (kY λ _=>jz _)] at xZ
     have yi:M*η*(volume L).toReal < ε/2:=by
       have xm:(volume L).toReal < V:=by dsimp[V];linarith
       calc M*η*(volume L).toReal < M*η*V:=mul_lt_mul_of_pos_left xm (by positivity)
         _=ε/2:=by dsimp[η];field_simp [hK.ne',xu.ne']
     have yh:(M/(4*η))*(∫ x:k2 n,‖comp m j x-Z j x‖^2) < ε/2:=by
       calc (M/(4*η))*(∫ x:k2 n,‖comp m j x-Z j x‖^2)
           < (M/(4*η))*(2*η*ε/M):=mul_lt_mul_of_pos_left xZ (by positivity)
         _=ε/2:=by field_simp [hK.ne',xb.ne'];ring
     linarith
   rw[xt]
   exact wJ xe (by simpa[x3] using x8)
 . intro hB hK₁ hK₀₁ hK₁c;let hd:Set (k2 n):=c.1 '' hB;have hg:kk hd:=hK₁.image_of_continuousOn (c.1.continuousOn.mono hK₁c);have h8:hd⊆c.1.target:=mO.mpr λ _ hy=>c.1.map_source (hK₁c hy);have xw:L⊆hd:=wU hK₀₁;obtain ⟨_,hk,xq,xI,xR⟩:=q1e hn hf W c hg h8 l;have hR:0 < hk:=wF xq xI;refine ⟨hk,hR,λ w hw=>?_⟩
   let wf:qa hf l:=qe hf l w;let u (i:Fin l->k3 n) (x:k2 n):k1:=c.1.target.indicator (λ y=>w.1 c y (axis∘i)) x
   have hV (i:Fin l->k3 n):u i=hd.indicator (λ y=>w.1 c y (axis∘i)):=by
     funext x;by_cases hxL:x∈hd
     . rw[kx hxL];exact kx (h8 hxL) _
     . rw[kw hxL];by_cases hxU:x∈c.1.target
       . dsimp only[u];rw[kx hxU];have hG:c.1.symm x∉hB:=λ hm=>hxL ⟨c.1.symm x,hm,c.1.right_inv hxU⟩;rw[hw c x hxU hG];simp
       . exact kw hxU _
   have h6 (i:Fin l->k3 n):MemLp (u i) 2 volume:=by
     rw[hV i];have hc:kj (λ y=>w.1 c y (axis∘i)) hd:=((k8 k0 (k2 n) k1 (axis∘i)).continuous.comp_continuousOn ((w.property.2.1 c).continuousOn)).mono h8
     have xg:kf (λ x=>‖hd.indicator (λ y=>w.1 c y (axis∘i)) x‖^2) volume:=by
       have heq:(λ x=>‖hd.indicator (λ y=>w.1 c y (axis∘i)) x‖^2) =
           hd.indicator (λ y=>‖w.1 c y (axis∘i)‖^2):=by
         funext x;by_cases hx:x∈hd <;> simp [hx]
       rw[heq];exact ((hc.norm.pow 2).integrableOn_compact hg).integrable_indicator hg.measurableSet
     exact (jZ ((m0 hg.measurableSet).mpr (hc.aestronglyMeasurable hg.measurableSet))).mpr xg
   have xD (m:ℕ):‖H.embed (q3 l w)-H.put l (a m)‖^2 ≤
       hk*∑ i:Fin l->k3 n,‖(h6 i).toLp (u i)-(o m i).toLp (comp m i)‖^2:=by
     have xC:qj (wf-a m).1 c.1.source:=λ d x hx hn=>by change w.1 d x-(a m).1 d x=0;rw[hw d x hx (λ h=>hn (hK₁c h)),ha_supp m d x hx (λ h=>hn (hr h)),w2]
     rw[H.embed_put,<- LinearMap.map_sub (H.put l) wf (a m),q0L hf W H c xC]
     have hT:(∫ x in c.1.target,W.w (c.1.symm x) *(pairing (f∘c.1.symm) ((wf-a m).1 c) ((wf-a m).1 c) x).re/(l.factorial:k0)) =∫ x in hd,W.w (c.1.symm x) *
           (pairing (f∘c.1.symm) ((wf-a m).1 c) ((wf-a m).1 c) x).re/(l.factorial:k0):=by
       rw[<- j0 c.1.open_target.measurableSet,<- j0 hg.measurableSet];refine kU (ko λ x=>?_)
       by_cases hxL:x∈hd
       . rw[kx (h8 hxL),kx hxL]
       . rw[kw hxL];by_cases hxU:x∈c.1.target
         . rw[kx hxU];have hG:c.1.symm x∉hB:=λ hm=>hxL ⟨c.1.symm x,hm,c.1.right_inv hxU⟩
           have h0:(wf-a m).1 c x=0:=by change w.1 c x-(a m).1 c x=0;rw[hw c x hxU hG,ha_supp m c x hxU (λ h=>hG (hK₀₁ h)),w2]
           simp [pairing,h0]
         . rw[kw hxU]
     rw[hT]
     have xh:kg (λ x=>W.w (c.1.symm x) *
         (pairing (f∘c.1.symm) ((wf-a m).1 c) ((wf-a m).1 c) x).re/(l.factorial:k0)) hd volume:=by
       have hv:kj (λ x=>W.w (c.1.symm x) *
           (pairing (f∘c.1.symm) ((wf-a m).1 c) ((wf-a m).1 c) x).re/(l.factorial:k0)) hd:=by
         intro x hx;have hp:=q1C ((hf.smooth c).contDiffAt (c.1.open_target.mem_nhds (h8 hx))) (hf.pos c x (h8 hx)) (((wf-a m).property.1.2 c).continuousAt (c.1.open_target.mem_nhds (h8 hx)));exact (((W.cont.continuousAt.comp (c.1.symm.continuousAt (h8 hx))).mul hp).div_const _).continuousWithinAt
       exact hv.integrableOn_compact hg
     have xz (i:Fin l->k3 n):kg (λ x=>‖(wf-a m).1 c x (axis∘i)‖^2) hd volume:=((((k8 k0 (k2 n) k1 (axis∘i)).continuous.comp_continuousOn ((wf-a m).property.1.2 c)).mono h8).norm.pow 2).integrableOn_compact hg
     have xf:(∫ x in hd,W.w (c.1.symm x) *(pairing (f∘c.1.symm) ((wf-a m).1 c) ((wf-a m).1 c) x).re/(l.factorial:k0)) ≤
         hk*∑ i:Fin l->k3 n,∫ x in hd,‖(wf-a m).1 c x (axis∘i)‖^2:=by
       rw[<- pJ Finset.univ λ i _=>xz i,<- kT];exact setIntegral_mono_on xh ((pK Finset.univ λ i _=>xz i).const_mul hk) hg.measurableSet λ x hx=>(xR x hx ((wf-a m).1 c x)).2
     refine xf.trans_eq ?_
     congr 1;refine kn rfl λ i _=>?_
     have xn:‖(h6 i).toLp (u i)-(o m i).toLp (comp m i)‖^2 =
         ∫ x:k2 n,‖u i x-comp m i x‖^2:=by
       rw[<- MemLp.toLp_sub (h6 i) (o m i),q1j ((h6 i).sub (o m i))];rfl
     rw[xn,<- j0 hg.measurableSet];refine kU (ko λ x=>?_)
     by_cases hxL₁:x∈hd
     . rw[kx hxL₁,hV i];dsimp only
       rw[kx hxL₁];by_cases hxL:x∈L
       . simp [comp,hxL];rfl
       . rw[show comp m i x=0 from kw hxL _,w3];have hG:c.1.symm x∉hD:=λ hm=>hxL ⟨c.1.symm x,hm,c.1.right_inv (h8 hxL₁)⟩;have h0:(a m).1 c x=0:=ha_supp m c x (h8 hxL₁) hG;change ‖w.1 c x (axis∘i)-(a m).1 c x (axis∘i)‖^2=_;rw[h0];simp
     . rw[kw hxL₁,hV i];dsimp only
       rw[kw hxL₁,
         show comp m i x=0 from kw (λ h=>hxL₁ (xw h)) _]
       simp
   have xp:Tendsto (λ m=>‖H.embed (q3 l w)-H.put l (a m)‖^2) atTop (nhds (‖H.embed (q3 l w)-z‖^2)):=((wK (x:=H.embed (q3 l w)).sub hh).norm).pow 2;have xo:Tendsto (λ m=>hk*∑ i:Fin l->k3 n,‖(h6 i).toLp (u i)-(o m i).toLp (comp m i)‖^2) atTop (nhds (hk*∑ i:Fin l->k3 n,‖(h6 i).toLp (u i)-F i‖^2)):=wK.mul (pM Finset.univ λ i _=> ((wK (x:=(h6 i).toLp (u i)).sub (hF i)).norm).pow 2);refine (pz xp xo (ko xD)).trans_eq ?_
   congr 1;refine kn rfl λ i _=>?_
   exact (q0j (h6 i) (F i)).trans (kU ((hq i).symm.mono λ x hx=>by dsimp only;rw[hx]))
lemma q7.over_mono(o:q5 n f)(H:q7 o W E){i d:Set Y}(h:i⊆d){l:ℕ}{z:E}(p:z∈H.over l i):z∈H.over l d:=closure_mono (wU (show {a:qa o l | qj a.1 i}⊆{a:qa o l | qj a.1 d} from λ _ ha c x hx hn=>ha c x hx λ q=>hn (h q))) p
lemma q7.over_add(hf:q5 n f)(H:q7 hf W E){K:Set Y}{l:ℕ}{o i:E}(t:o∈H.over l K)(r:i∈H.over l K):o+i∈H.over l K:=by
 obtain ⟨y,q,d⟩:=wh.mp t;obtain ⟨v,p,a⟩:=wh.mp r;choose h ha₁ he₁ using q;choose a₂ ha₂ he₂ using p;refine mem_closure_of_tendsto (d.add a) (ko λ m=>⟨h m+a₂ m,?_,?_⟩)
 . intro c x hx hn;change (h m).1 c x+(a₂ m).1 c x=0;have h1:qj (h m).1 K:=ha₁ m;have h2:qj (a₂ m).1 K:=ha₂ m;rw[h1 c x hx hn,h2 c x hx hn,w5]
 . rw[ml,he₁ m,he₂ m]
lemma q7.over_neg(p:q5 n f)(H:q7 p W E){K:Set Y}{l:ℕ}{z:E}(i:z∈H.over l K):-z∈H.over l K:=by
 obtain ⟨u,o,h⟩:=wh.mp i;choose a ha he using o;refine mem_closure_of_tendsto h.neg (ko λ m=>⟨-a m,?_,?_⟩)
 . intro c x hx hn;change -(a m).1 c x=0;have q:qj (a m).1 K:=ha m;rw[q c x hx hn,neg_zero]
 . have r:-a m+a m=0:=wk (by funext c x;exact neg_add_cancel _)
   have d:H.put l (-a m)+H.put l (a m)=0:=by rw[<- ml,r,mo]
   rw[pj d,he m]
lemma q4i(h:k2 n->k0)(x:k2 n)(r:k0)(u:k2 n):metric h x (r•u) (r•u)=r^2*metric h x u u:=by
 unfold metric;dsimp only
 rw[py I r]
 have a (v:k2 n):fderiv k0 (fderiv k0 h) x (r•v) (r•v)=r^2*fderiv k0 (fderiv k0 h) x v v:=by rw[mn,mn,pN,jn,jn];ring
 rw[a u,a (I•u)];ring
lemma q2Q(L:k2 n →L[k0] k0){w:k2 n}(a:0 < ‖w‖):
  |L w|=‖w‖*|L (‖w‖⁻¹•w)|:=by
 rw[mn,jn,abs_mul,abs_of_pos (wz.mpr a),<- mZ,mT a.ne',w7]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q3o(hn:1<=n)(hf:q5 n f)(c:k4 n Y){K:Set Y}(hK:kk K)(hc:K⊆c.1.source){ψ:Y->k0}(hh:qc n ψ)(h4:∀ y∉K,ψ y=0):∃ C:k0,0<=C/\v5 n f C ψ:=by
 let L:Set (k2 n):=c.1 '' K;have hL:kk L:=hK.image_of_continuousOn (c.1.continuousOn.mono hc);have hb:L⊆c.1.target:=mO.mpr λ _ hy=>c.1.map_source (hc hy);by_cases hLe:L.Nonempty
 . let S:Set (k2 n):=Metric.sphere 0 1;have hS:kk S:=isCompact_sphere (0:k2 n) 1
   have h8:S.Nonempty:=by
     refine ⟨axis (⟨0,hn⟩,false),?_⟩
     rw[p4,wx];apply wE
     . rw[pH k0d];intro j;dsimp[axis];split_ifs <;> simp
     . have h1:=norm_le_pi_norm (axis (⟨0,hn⟩,false)) ⟨0,hn⟩;simpa[axis] using h1
   let i:k2 n->k0:=ψ∘c.1.symm;have ha:kj (fderiv k0 i) L:=(((jX c.1.open_target).mp (hh c)).2.continuousOn).mono hb;have l:kj (λ p:k2 n × k2 n=>|fderiv k0 i p.1 p.2|) (L ×ˢ S):=((ha.comp wO (λ _ hp=>hp.1)).clm_apply continuousOn_snd).abs
   have o:kj (λ p:k2 n × k2 n=>sqrt (metric (f∘c.1.symm) p.1 p.2 p.2)) (L ×ˢ S):=by
     have heq:(λ p:k2 n × k2 n=>metric (f∘c.1.symm) p.1 p.2 p.2) =
        λ p=>∑ r:k3 n,∑ s:k3 n,qo p.2 r*qo p.2 s*gram (f∘c.1.symm) p.1 r s:=by
       funext ⟨x,v⟩;have hm:=vt (f∘c.1.symm) x (qo v) (qo v);rwa[qD] at hm
     refine ContinuousOn.sqrt ?_
     rw[heq];refine pI Finset.univ λ r _=>pI Finset.univ λ s _=>?_
     exact (((vf r).continuous.comp wN).continuousOn.mul ((vf s).continuous.comp wN).continuousOn).mul (((qu c.1.open_target (hf.smooth c) r s).continuousOn.mono hb).comp wO (λ _ hp=>hp.1))
   obtain ⟨h6,_,hk⟩:=(hL.prod hS).exists_isMaxOn (hLe.prod h8) l;obtain ⟨a,h5,hj⟩:=(hL.prod hS).exists_isMinOn (hLe.prod h8) o
   have h:0 < sqrt (metric (f∘c.1.symm) a.1 a.2 a.2):=by
     refine jT.mpr ?_
     have h9:qo a.2≠0:=by
       intro h0
       have ho:a.2=0:=by rw[<- qD a.2,h0];simp [zM]
       have h1:‖a.2‖=1:=by simpa[S,p4,wx] using h5.2
       rw[ho,ju] at h1;norm_num at h1
     have hm:=vt (f∘c.1.symm) a.1 (qo a.2) (qo a.2);rw[qD] at hm;rw[hm];have hq:=(hf.pos c a.1 (hb h5.1)).dotProduct_mulVec_pos h9;refine hq.trans_eq ?_
     simp only[dotProduct,mulVec,mF,mG,kB]
     exact kn rfl λ r _=>kn rfl λ s _=>by ring
   let M:k0:=|fderiv k0 i h6.1 h6.2|
   let m:k0:=sqrt (metric (f∘c.1.symm) a.1 a.2 a.2);refine ⟨M/m,jE (jS _) h.le,λ d x hx v=>?_⟩
   by_cases hyK:d.1.symm x∈K
   . have h7:x∈(d.1.symm.trans c.1).source:=⟨hx,hc hyK⟩;have hl:c.1 (d.1.symm x)∈L:=⟨d.1.symm x,hyK,rfl⟩;rw[q0k hh d c h7,mx,hf.transition d c h7];let w:k2 n:=fderiv k0 (c.1∘d.1.symm) x v;change |fderiv k0 i (c.1 (d.1.symm x)) w|<=M/m*sqrt (metric (f∘c.1.symm) (c.1 (d.1.symm x)) w w);by_cases hw0:w=0
     . rw[hw0,mo,abs_zero];exact jB (jE (jS _) h.le) (Real.sqrt_nonneg _)
     . have q:0 < ‖w‖:=wA.mpr hw0;let u:k2 n:=‖w‖⁻¹•w
       have hi:u∈S:=by simp [S,u,norm_smul,inv_mul_cancel₀ q.ne']
       have t:metric (f∘c.1.symm) (c.1 (d.1.symm x)) w w =
         ‖w‖^2*metric (f∘c.1.symm) (c.1 (d.1.symm x)) u u:=by
        have hm:metric (f∘c.1.symm) (c.1 (d.1.symm x)) u u =(‖w‖⁻¹)^2*metric (f∘c.1.symm) (c.1 (d.1.symm x)) w w:=q4i (f∘c.1.symm) (c.1 (d.1.symm x)) ‖w‖⁻¹ w;rw[hm,inv_pow,<- mZ,mT (pow_ne_zero 2 q.ne'),w7]
       have h1:|fderiv k0 i (c.1 (d.1.symm x)) w|=‖w‖*|fderiv k0 i (c.1 (d.1.symm x)) u|:=q2Q (fderiv k0 i (c.1 (d.1.symm x))) q;have h2:|fderiv k0 i (c.1 (d.1.symm x)) u|<=M:=hk (Set.mk_mem_prod hl hi);have h3:m<=sqrt (metric (f∘c.1.symm) (c.1 (d.1.symm x)) u u):=hj (Set.mk_mem_prod hl hi);rw[h1,t,wZ (jz _),jV q.le]
       calc ‖w‖*|fderiv k0 i (c.1 (d.1.symm x)) u|
         ≤ ‖w‖*M:=kA h2 q.le
        _=M/m*(‖w‖*m):=by rw[div_mul_eq_mul_div,w0 M,<- mZ,mul_div_cancel_right₀ _ (show m≠0 from h.ne')]
        _<=M/m*(‖w‖*sqrt (metric (f∘c.1.symm) (c.1 (d.1.symm x)) u u)):=kA (kA h3 q.le) (jE (jS _) h.le)
   . have ht:(ψ∘d.1.symm) =ᶠ[nhds x] 0:=by
       filter_upwards [(d.1.symm.continuousAt hx).preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hyK)] with z hz
       exact h4 _ hz
     rw[ht.fderiv_eq,show (0:k2 n->k0)=λ _=>(0:k0) from rfl,ma,zero_apply,abs_zero];exact jB (jE (jS _) h.le) (Real.sqrt_nonneg _)
 . rw[wS] at hLe
   have hu:K=∅:=Set.eq_empty_of_forall_notMem λ y hy=>by
     have:c.1 y∈L:=⟨y,hy,rfl⟩
     rw[hLe] at this;exact this
   refine ⟨0,wc,λ d x hx v=>?_⟩
   have h0:ψ∘d.1.symm=0:=funext λ z=>h4 _ (by rw[hu];exact Set.notMem_empty _)
   rw[h0,show (0:k2 n->k0)=λ _=>(0:k0) from rfl,ma,zero_apply,abs_zero,w9]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q2Z(hn:1<=n)(hf:q5 n f){h6:Set Y}(he:kk h6):∃ (M:ℕ) (c:Fin M->k4 n Y) (ψ:Fin M->Y->k0) (K:Fin M → Set Y) (C:Fin M->k0) (h:Set Y),kl h/\h6⊆h/\(∀ y∈h,∑ j:Fin M,ψ j y=1)/\(∀ j:Fin M,qc n (ψ j)/\q2J (ψ j)/\0<=C j/\v5 n f (C j) (ψ j)/\kk (K j)/\K j⊆(c j).1.source/\∀ y∉K j,ψ j y=0):=by
 have hi (y:Y):∃ (s:Set Y) (φ:Y->k0) (K:Set Y) (c:k4 n Y),kl s/\y∈s/\qc n φ/\q2J φ/\(∀ z∈s,φ z=1) ∧
    kk K/\K⊆c.1.source/\∀ z∉K,φ z=0:=by
  obtain ⟨hg,χ,ha,hj,h1,K,c,hK,ho,hz⟩:=q1k (n:=n) y;let φ:Y->k0:=λ z=>smoothTransition (χ z);have v:qc n φ:=λ d=>Real.smoothTransition.contDiff.comp_contDiffOn (hj d);have o:q2J φ:=⟨v.cont,λ z=>⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩⟩
  exact ⟨interior hg,φ,K,c,wH,mem_interior_iff_mem_nhds.mpr ha,v,o,λ z hz'=>by dsimp[φ];rw[h1 z (mb hz')];exact Real.smoothTransition.one_of_one_le wc,
    hK,ho,λ z hz'=>by dsimp[φ];rw[hz z hz'];exact Real.smoothTransition.zero_of_nonpos wc⟩
 choose s φ K c hs_open hy_s v o hφ1 hKc_comp hKc_sub hφz using hi;obtain ⟨t,ht⟩:=he.elim_finite_subcover s hs_open (λ y _=>k0g.mpr ⟨y,hy_s y⟩);let e:Fin t.card ≃ t:=(Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm;let M:ℕ:=t.card;let cs (j:Fin M):k4 n Y:=c (e j).1;let Ks (j:Fin M):Set Y:=K (e j).1;let r (j:Fin M):Y->k0:=φ (e j).1;let ψ (j:Fin M) (z:Y):k0:=r j z*∏ i:Fin M,if i.1 < j.1 then 1-r i z else 1
 have x:∀(m:ℕ) (a:Fin m->k0),(∑ j:Fin m,a j*∏ i:Fin m,if i.1 < j.1 then 1-a i else 1) =
      1-∏ i:Fin m,(1-a i):=by
  intro m;induction m with
  | zero=>intro a;simp
  | succ m ih=>
    intro a;rw[Fin.sum_univ_castSucc]
    have hd (j:Fin m):(∏ i:Fin (m+1),if i.1 < j.castSucc.1 then 1-a i else 1) =
         ∏ i:Fin m,if i.1 < j.1 then 1-a i.castSucc else 1:=by
      rw[Fin.prod_univ_castSucc]
      have hm:¬ (Fin.last m).1 < j.castSucc.1:=by simp
      rw[if_neg hm,w8];rfl
    have hb:(∏ i:Fin (m+1),if i.1 < (Fin.last m).1 then 1-a i else 1) =
        ∏ i:Fin m,(1-a i.castSucc):=by
      rw[Fin.prod_univ_castSucc];simp only[Fin.val_last,lt_self_iff_false,↓reduceIte,w8];exact ws rfl λ i _=>if_pos i.isLt
    simp_rw[hd];rw[ih (λ i=>a i.castSucc),hb,Fin.prod_univ_castSucc];ring
 let h:Set Y:=⋃ j:Fin M,s (e j).1;have h5:kl h:=isOpen_iUnion λ j=>hs_open (e j).1
 have hp:h6⊆h:=λ y hy=>by
  obtain ⟨w,hl,hk⟩:=Set.mem_iUnion₂.mp (ht hy)
  exact k0g.mpr ⟨e.symm ⟨w,hl⟩,by simpa using hk⟩
 have l (j:Fin M):qc n (ψ j):=λ d=>
  (v (e j).1 d).mul (ze Finset.univ λ i _=>by
    by_cases hij:i.1 < j.1
    . simp only[if_pos hij];exact m7.sub (v (e i).1 d)
    . simp only[if_neg hij];exact m7)
 have h0 (j:Fin M):q2J (ψ j):=by
  refine ⟨(l j).cont,λ z=>?_⟩
  have q:0<=∏ i:Fin M,if i.1 < j.1 then 1-r i z else 1:=
    Finset.prod_nonneg λ i _=>by
      split_ifs
      . exact k0c.mpr ((o (e i).1).2 z).2
      . exact k0d
  have h3:(∏ i:Fin M,if i.1 < j.1 then 1-r i z else 1)<=1:=
    Finset.prod_le_one (λ i _=>by
      split_ifs
      . exact k0c.mpr ((o (e i).1).2 z).2
      . exact k0d) (λ i _=>by
      split_ifs
      . exact sub_le_self _ ((o (e i).1).2 z).1
      . exact wc)
  exact ⟨jB ((o (e j).1).2 z).1 q,mul_le_one₀ ((o (e j).1).2 z).2 q h3⟩
 have p (j:Fin M):∀ z∉Ks j,ψ j z=0:=λ z hz=>by dsimp[ψ,r];rw[hφz (e j).1 z hz,w9]
 have h8 (j:Fin M):∃ C ≥ 0,v5 n f C (ψ j):=q3o hn hf (cs j) (hKc_comp (e j).1) (hKc_sub (e j).1) (l j) (p j);choose C hC_nn hC_gb using h8;refine ⟨M,cs,ψ,Ks,C,h,h5,hp,λ z hz=>?_,λ j=> ⟨l j,h0 j,hC_nn j,hC_gb j,hKc_comp (e j).1,hKc_sub (e j).1,p j⟩⟩
 rw[x M (λ i=>r i z)];obtain ⟨h9,hc⟩:=k0g.mp hz
 have h7:(∏ i:Fin M,(1-r i z))=0:=pG (kM h9) (by dsimp[r];rw[hφ1 (e h9).1 z hc,w2])
 rw[h7,w3]
end MultiplierCommutators
end WeakRegularity
section FriedrichsApprox
open Filter Set MeasureTheory
open scoped ComplexConjugate Matrix
lemma zI{h:k2 n->k0}{a a₂ b:k5 n k}{x:k2 n}(c:a x=a₂ x):pairing h a b x=pairing h a₂ b x:=by unfold pairing;rw[c]
lemma q0U{h:k2 n->k0}{a c b₂:k5 n k}{x:k2 n}(d:c x=b₂ x):pairing h a c x=pairing h a b₂ x:=by unfold pairing;rw[d]
lemma q1d{h:k2 n->k0}(c:k1)(a b:k5 n k)(x:k2 n):pairing h (λ z=>c•a z) b x=c*pairing h a b x:=by
 unfold pairing;dsimp only
 rw[w0 c (sqrt (gram h x).det:k1)];congr 1;rw[kB];refine kn rfl λ i _=>?_
 rw[kB];refine kn rfl λ j _=>?_
 rw[kq,jn];ring
lemma q2W{ι:Type}(s:Finset ι){h:k2 n->k0}(a:ι->k5 n k)(b:k5 n k)(x:k2 n):pairing h (λ z=>∑ r∈s,a r z) b x=∑ r∈s,pairing h (a r) b x:=by
 unfold pairing;dsimp only
 rw[<- kB];congr 1
 calc (∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h x)⁻¹ (i m) (j m):k1))*(∑ r∈s,a r x) (axis∘i)*star (b x (axis∘j)))
   = ∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,∑ r∈s,(∏ m:Fin k,((gram h x)⁻¹ (i m) (j m):k1))*a r x (axis∘i)*star (b x (axis∘j)):=by
       refine kn rfl λ i _=>kn rfl λ j _=>?_
       rw[qq,kB,kC]
  _=∑ i:Fin k->k3 n,∑ r∈s,∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h x)⁻¹ (i m) (j m):k1))*a r x (axis∘i)*star (b x (axis∘j)):=kn rfl λ i _=>kH
  _=∑ r∈s,∑ i:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h x)⁻¹ (i m) (j m):k1))*a r x (axis∘i)*star (b x (axis∘j)):=kH
lemma q0i{h:k2 n->k0}{x:k2 n}(d:(gram h x).PosDef)(a b:k5 n k):star (pairing h a b x)=pairing h b a x:=by
 have c (r s:k3 n):(gram h x)⁻¹ r s=(gram h x)⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) d.inv.isHermitian.eq
 unfold pairing;dsimp only
 rw[mg,j3,j4,<- j3,mh];congr 1;rw[kH];refine kn rfl λ i _=>?_
 rw[mh];refine kn rfl λ j _=>?_
 rw[mg,mg,mj,<- ja,j3,j4,<- j3,ja];simp_rw[c];ring
lemma q2c{u:k5 n k}{x:k2 n}(h:ka u x)(j:Fin (k+1)->k3 n):qJ u x (axis∘j)=(2⁻¹:k1)*∑ p:Fin (k+1),(-1:ℤ)^p.1•(fderiv k0 (λ z=>u z (axis∘p.removeNth j)) x (axis (j p)) +I*fderiv k0 (λ z=>u z (axis∘p.removeNth j)) x (J n (axis (j p)))):=by
 rw[q0n h];simp only[kq,jn,qq,zU];congr 1;rw[kH];refine kn rfl λ p _=>?_
 have i (r:k3 n):(qo ((axis∘j) p) r:k1)=if j p=r then 1 else 0:=by rw[wd,<- zm,zO]
 have f (w:k2 n):fderiv k0 u x w (p.removeNth (axis∘j)) =
    fderiv k0 (λ z=>u z (axis∘p.removeNth j)) x w:=by
  have d:p.removeNth (axis∘j)=axis∘p.removeNth j:=by funext q;simp [Fin.removeNth]
  rw[d];have a:=((k8 k0 (k2 n) k1 (axis∘p.removeNth j)).hasFDerivAt.comp x h.hasFDerivAt).fderiv;exact (mw (λ L:k2 n →L[k0] k1=>L w) a).symm
 have c:∑ r:k3 n,(-1:ℤ)^p.1•((qo ((axis∘j) p) r:k1) *(fderiv k0 u x (axis r)+I•fderiv k0 u x (J n (axis r))) (p.removeNth (axis∘j))) =(-1:ℤ)^p.1•(fderiv k0 u x (axis (j p)) (p.removeNth (axis∘j)) +
     I*fderiv k0 u x (J n (axis (j p))) (p.removeNth (axis∘j))):=by
  rw[kJ (j p)]
  . rw[i (j p),if_pos rfl,w7];simp
  . intro r _ hr;rw[i r,if_neg (Ne.symm hr),w9,jp]
  . intro l;exact (l (kM _)).elim
 rw[c,f,f]
lemma vT{h:k2 n->k0}{x:k2 n}(y:(gram h x).PosDef)(i:Fin k->k3 n)(u:qi n k):pairing h (λ _=>q1 (λ l=>if l=i then (1:k1) else 0)) (λ _=>u) x /(k.factorial:k1) =(sqrt (gram h x).det:k1)*(k.factorial:k1)⁻¹ *∑ j:Fin k->k3 n,(∏ r:Fin k,((gram h x)⁻¹ (i r) (j r):k1))*star (u (axis∘j)):=by
 let G:=gram h x
 have f (r s:k3 n):G⁻¹ r s=G⁻¹ s r:=by simpa using mw (λ M:Matrix (k3 n) (k3 n) k0=>M s r) y.inv.isHermitian.eq
 let d:k2 n →L[k0] k2 n:=((zw n).symm.toLinearMap.comp
   ((toLin' G⁻¹).comp (zw n).toLinearMap)).toContinuousLinearMap
 let u':qi n k:=u.compContinuousLinearMap d
 have c (p:Fin k->k3 n):star (u' (axis∘p)) =
   ∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (p r) (j r):k1))*star (u (axis∘j)):=by
  have q (r:k3 n):d (axis r)=∑ s:k3 n,G⁻¹ r s•axis s:=by
   change zM (G⁻¹ *ᵥ qo (axis r))=_;unfold zM;refine kn rfl λ s _=>?_
   congr 1;rw[mulVec,dotProduct,kJ r]
   . have o:qo (axis r) r=1:=by
      have:=zO r r;rw[if_pos rfl,zm] at this;exact_mod_cast this
     rw[o,w8,f]
   . intro a _ ha
     have o:qo (axis r) a=0:=by have:=zO a r;rw[if_neg (Ne.symm ha),zm] at this;exact_mod_cast this
     rw[o,wa]
   . intro v;exact (v (kM r)).elim
  let g:=λ(r:Fin k) (s:k3 n)=>G⁻¹ (p r) s•axis s;have t:(λ r=>d ((axis∘p) r))=λ r=>∑ s:k3 n,g r s:=funext λ r=>q (p r)
  have hu':u' (axis∘p)=∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (p r) (j r):k1))*u (axis∘j):=by
   change u.toAlternatingMap.toMultilinearMap (λ r=>d ((axis∘p) r))=_;rw[t,u.toAlternatingMap.toMultilinearMap.map_sum (α:=λ _=>k3 n) g];refine kn rfl λ j _=>?_
   change u.toAlternatingMap (λ r=>G⁻¹ (p r) (j r)•(axis∘j) r)=_;rw[p7,jg,ja];rfl
  rw[hu',mh]
  refine kn rfl λ j _=>by rw[mg,<- ja];simp
 unfold pairing;rw[mW,mY _ (k.factorial:k1)⁻¹,<- mZ,mY (k.factorial:k1)⁻¹];congr 1
 have h1:∑ p:Fin k->k3 n,∑ j:Fin k->k3 n,(∏ r:Fin k,(G⁻¹ (p r) (j r):k1)) *q1 (λ l=>if l=i then (1:k1) else 0) (axis∘p)*star (u (axis∘j)) =
   ∑ p:Fin k->k3 n,q1 (λ l=>if l=i then (1:k1) else 0) (axis∘p)*star (u' (axis∘p)):=by
  refine kn rfl λ p _=>?_
  rw[c,kB]
  refine kn rfl λ j _=>by ring
 rw[h1,vg];simp only[wl,w7,w9,kP,kM,↓reduceIte,c];rfl
lemma q0p{h:k2 n->k0}{x:k2 n}(f:(gram h x).PosDef)(r:k3 n)(i:Fin k->k3 n)(u:qi n (k+1)):pairing h (λ _=>qh r (q1 (λ l=>if l=i then (1:k1) else 0))) (λ _=>u) x /((k+1).factorial:k1) =(sqrt (gram h x).det:k1)*(k.factorial:k1)⁻¹ *∑ j:Fin k->k3 n,(∏ m:Fin k,((gram h x)⁻¹ (i m) (j m):k1)) *(∑ s:k3 n,((gram h x)⁻¹ r s:k1)*star (u (axis∘Fin.cons s j))):=by
 have h1:=qU f (λ _=>u) (λ _=>qh r (q1 (λ l=>if l=i then (1:k1) else 0)))
 have v:((k+1).factorial:k1)≠0:=by exact_mod_cast (k+1).factorial_ne_zero
 rw[h1,mZ,mX,ph _ v]
 have d (l:ℕ)(a b:qi n l):star (q4 (gram h x) l a b)=q4 (gram h x) l b a:=by
  have q:(sqrt (gram h x).det:k1)≠0:=je.mpr (jT.mpr f.det_pos).ne'
  have hl:(l.factorial:k1)≠0:=by exact_mod_cast l.factorial_ne_zero
  have y:=mw star (qU f (λ _=>a) (λ _=>b));have hb:=qU f (λ _=>b) (λ _=>a);rw[q0i f,hb,mg,mg,j3,j4,mv,<- j3] at y
  have p:(sqrt (gram h x).det:k1)*(l.factorial:k1)*q4 (gram h x) l b a =
    (sqrt (gram h x).det:k1)*(l.factorial:k1)*star (q4 (gram h x) l a b):=by
   linear_combination y
  exact (wD (wC q hl) p).symm
 have h2:=mw star (q0D (gram h x) r (q1 (λ l=>if l=i then (1:k1) else 0)) u);rw[d (k+1),d k] at h2;rw[h2];have c:=vT f i (∑ s:k3 n,((gram h x)⁻¹ r s:k1)•qg s u);have t:=qU f (λ _=>∑ s:k3 n,((gram h x)⁻¹ r s:k1)•qg s u) (λ _=>q1 (λ l=>if l=i then (1:k1) else 0))
 have hk:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
 rw[t,mZ,mX,ph _ hk] at c;rw[c];congr 1;refine kn rfl λ j _=>?_
 congr 1;rw[qq,mh];refine kn rfl λ s _=>?_
 rw[kq,jn,mg,j3,j4,<- j3,mY,vK]
 have o:vecCons (axis s) (axis∘j)=axis∘Fin.cons s j:=by funext m;cases m using Fin.cases <;> rfl
 rw[o,mY]
lemma q2p{L U:Set (k2 n)}(v:kk L)(x:kl U)(q:L⊆U):∃ (a:Set (k2 n)) (d:k0),0 < d/\kk a/\L⊆interior a/\a⊆U/\∀ y∈L,closedBall y (2*d)⊆interior a:=by
 obtain ⟨a,l,f,i⟩:=exists_compact_between v x q
 have o:∃ r>0,∀ y∈L,closedBall y r⊆interior a:=by
  refine v.induction_on ?_ ?_ ?_ ?_
  . exact ⟨1,jO,λ _ h=>h.elim⟩
  . rintro s t hst ⟨r,p,h⟩;exact ⟨r,p,λ y hy=>h y (hst hy)⟩
  . rintro s t ⟨r₁,hr₁,h₁⟩ ⟨r₂,hr₂,h₂⟩;refine ⟨min r₁ r₂,jM hr₁ hr₂,λ y hy=>?_⟩
    rcases hy with hy | hy
    . exact (k00 (jK _ _)).trans (h₁ y hy)
    . exact (k00 (jL _ _)).trans (h₂ y hy)
  . intro y hy;obtain ⟨r,p,c⟩:=Metric.isOpen_iff.mp wH y (f hy)
    refine ⟨ball y (r/2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (by positivity)),
      r/4,by positivity,λ z hz w hw=>c ?_⟩
    have h1:dist z y < r/2:=mL.mp hz;have h2:dist w z<=r/4:=mK.mp hw;have h3:dist w y<=dist w z+dist z y:=dist_triangle w z y;rw[mL];linarith
 obtain ⟨r,p,c⟩:=o
 refine ⟨a,r/2,by positivity,l,f,i,λ y hy=>?_⟩
 simpa[mU r jP] using c y hy
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y][MeasurableSpace Y][BorelSpace Y]{f:Y->k0}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
omit [MeasurableSpace Y] [BorelSpace Y] in
lemma q1b(h:q5 n f)(k:ℕ){v:qH n (k+1) Y}{K:Set Y}(q:km K)(p:qj v.1 K):qj (qC h k v).1 K:=by
 intro c x hx hn;rw[q0F h k v c hx,<- ve c.1.open_target (h.smooth c) (h.pos c) (v.property.2.1 c) hx]
 have o:v.1 c =ᶠ[nhds x] 0:=by
  filter_upwards [c.1.open_target.mem_nhds hx,(c.1.symm.continuousAt hx).preimage_mem_nhds (q.isOpen_compl.mem_nhds hn)] with y hy hyK
  exact p c y hy hyK
 unfold qN
 have a:qV (f∘c.1.symm) k (v.1 c) x=0:=by
  funext i;unfold qV
  have l (r:k3 n):qZ (f∘c.1.symm) k (v.1 c) r i =ᶠ[nhds x] 0:=by
   filter_upwards [o] with y hy
   unfold qZ;simp [hy]
  have d (r:k3 n):fderiv k0 (qZ (f∘c.1.symm) k (v.1 c) r i) x=0:=by rw[(l r).fderiv_eq];exact ma 0
  simp [d]
 rw[a,q1l]
lemma vY{d:k2 n->k0}(c:ContDiff k0 ∞ d)(h:tsupport d⊆ball (0:k2 n) 1){a:k0}(p:0 < a){V:(Fin k->k3 n)->k2 n->k1}(o:∀ i,kf (V i) volume)(f:∀ᵐ y ∂volume,∀ i,q1 (λ j=>V j y) (axis∘i)=V i y)(x:k2 n)(l:Fin k->k3 n):q1 (λ i=>q2 d a (V i) x) (axis∘l)=q2 d a (V l) x:=by
 obtain ⟨B,r⟩:=(q6 c a).continuous.bounded_above_of_compact_support (qp h p)
 have q (i:Fin k->k3 n):kf (λ y=>(q0 d a (x-y):k1)*V i y) volume:=((o i).norm.const_mul (max B 0)).mono' ((kd ((q6 c a).continuous.comp (m2.sub m3))).aestronglyMeasurable.mul (o i).aestronglyMeasurable)
   (ko λ y=>by rw[jt,jh];exact kz ((r _).trans (jI _ _)) (js _))
 unfold q1 q2;simp only[kq,jn,qq]
 have t:(∑ i:Fin k->k3 n,(∫ y:k2 n,(q0 d a (x-y):k1)*V i y) *qA k i (axis∘l)) =∫ y:k2 n,∑ i:Fin k->k3 n,((q0 d a (x-y):k1)*V i y) *
    qA k i (axis∘l):=by
  simp_rw[<- integral_mul_const];exact (pJ Finset.univ λ i _=>(q i).mul_const (qA k i (axis∘l))).symm
 rw[t,<- kT];refine kU ?_
 filter_upwards [f] with y hy
 have h2:=hy l;unfold q1 at h2;simp only[kq,jn,qq] at h2;rw[<- h2,kB,kB,kB]
 refine kn rfl λ i _=>by ring
lemma q2G(hf:q5 n f)(k:ℕ){B:k0}(hb:∀ y,|f y|<=B)(H:q7 hf (qd hf k hb) E)(c:k4 n Y){hi:Set Y}(xq:kk hi)(hA:hi⊆c.1.source){xc:Set (k2 n)}{ha:k0}(_hδm:0 < ha)(x6:xc⊆c.1.target)(xl:∀ y∈c.1 '' hi,closedBall y (2*ha)⊆interior xc){o:k2 n->k0}(h6:ContDiff k0 ∞ o)(hc:tsupport o⊆ball (0:k2 n) 1){a:k0}(hl:0 < a)(xF:a<=ha){v fQ:E}{V:(Fin k->k3 n)->k2 n->k1}{FQ:(Fin (k+1)->k3 n)->k2 n->k1}(hR:∀ i,kf (V i) volume)(xw:∀ i,∀ᵐ y ∂volume,y∉c.1 '' hi->V i y=0)(hS:∀ᵐ y ∂volume,∀ i,q1 (λ l=>V l y) (axis∘i)=V i y)(xx:∀ b:qH n k Y,qj b.1 c.1.source->inner k1 (H.embed (q3 k b)) v=∫ y in c.1.target,((qd hf k hb).w (c.1.symm y):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>V l z)) (b.1 c) y/(k.factorial:k1))(xb:∀ j,∀ᵐ y ∂volume,y∉c.1 '' hi->FQ j y=0)(x7:∀ᵐ y ∂volume,∀ j,q1 (λ l=>FQ l y) (axis∘j)=FQ j y)(xs:∀ b:qH n (k+1) Y,qj b.1 c.1.source->inner k1 (H.embed (q3 (k+1) b)) fQ=∫ y in c.1.target,((qd hf k hb).w (c.1.symm y):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>FQ l z)) (b.1 c) y/((k+1).factorial:k1))(hY:∀ w:qx n Y,inner k1 (H.embed ((qB hf k (q9 hf)).Qstar w)) v =inner k1 (H.embed w) fQ)(x:k2 n)(j:Fin (k+1)->k3 n):c.1.target.indicator (λ y=>qJ (λ z=>q1 (λ i=>q2 o a (V i) z)) y (axis∘j)) x =q2 o a (FQ j) x:=by
 let L:=c.1 '' hi;have hL:kk L:=xq.image_of_continuousOn (c.1.continuousOn.mono hA);have xz:L⊆c.1.target:=mO.mpr λ _ hy=>c.1.map_source (hA hy);let xt:={z:k2 n | ∃ y∈L,dist z y<=a}
 have hT:km xt:=by
   have heq:xt=(λ p:k2 n × k2 n=>p.1+p.2) '' (L ×ˢ closedBall (0:k2 n) a):=by
     ext z;constructor
     . rintro ⟨y,hy,hd⟩;exact ⟨(y,z-y),⟨hy,by simpa[mK,mH] using hd⟩,wn y z⟩
     . rintro ⟨⟨y,w⟩,⟨hy,hw⟩,rfl⟩;exact ⟨y,hy,by simpa[mK,mH] using hw⟩
   rw[heq];exact ((hL.prod (wI 0 a)).image (wM.add wN)).isClosed
 by_cases hxL:x∈xt
 . obtain ⟨hH,hW,xC⟩:=hxL
   have hh:closedBall x a⊆c.1.target:=λ z hz=>by
     have h1:dist z hH<=2*ha:=by have:=dist_triangle z x hH;have:=mK.mp hz;linarith
     exact x6 (mb (xl hH hW (mK.mpr h1)))
   have hX:x∈c.1.target:=hh (p5 hl.le);rw[kx hX];let h:=f∘c.1.symm;let W:=qd hf k hb;let Wc:k2 n->k0:=λ y=>W.w (c.1.symm y);have xm:k9 Wc c.1.target:=((m7.mul (hf.smooth c)).neg).exp;have hr (y:k2 n):0 < Wc y:=W.pos _;let h7 (y:k2 n):qi n (k+1):=(Wc y:k1)⁻¹•qW (gram h y) (λ i=>if i=j then (q0 o a (x-y):k1) else 0);let ψ:k5 n (k+1):=c.1.target.indicator h7
   have hF:tsupport (λ y:k2 n=>q0 o a (x-y))⊆closedBall x a:=by
     refine jm (λ y hy=>?_) isClosed_closedBall
     by_contra hn
     have xg:x-y∉tsupport (q0 o a):=λ hm=>by
       have xH:dist y x < a:=by simpa[mL,wx,mI,mH] using zD hc hl hm
       exact hn (mK.mpr xH.le)
     exact hy (kv xg)
   have h5:tsupport ψ⊆closedBall x a:=by
     refine jm (λ y hy=>?_) isClosed_closedBall
     by_contra hn;apply hy;dsimp only[ψ];by_cases hyU:y∈c.1.target
     . rw[kx hyU];dsimp only[h7];have h0:q0 o a (x-y)=0:=kv (f:=λ y=>q0 o a (x-y)) λ hm=>hn (hF hm)
       rw[show (λ i=>if i=j then (q0 o a (x-y):k1) else 0)=0 from by funext i;simp [h0],q1l,zf]
     . exact kw hyU _
   have hx:ki ψ:=(wI x a).of_isClosed_subset (ky _) h5
   have xd:ContDiff k0 ∞ ψ:=by
     rw[contDiff_iff_contDiffAt];intro y;by_cases hyU:y∈c.1.target
     . refine (ContDiffOn.contDiffAt ?_ (c.1.open_target.mem_nhds hyU)).congr_of_eventuallyEq
         (wV (c.1.open_target.mem_nhds hyU) λ z hz=>kx hz _)
       have x4:k9 (λ z=>(Wc z:k1)⁻¹) c.1.target:=(kb xm).inv λ z _=>je.mpr (hr z).ne';have hO:k9 (λ z=>((sqrt (gram h z).det:k1)⁻¹*((k+1).factorial:k1))) c.1.target:=((kb ((qI (qu c.1.open_target (hf.smooth c))).sqrt λ z hz=> (hf.pos c z hz).det_pos.ne')).inv λ z hz=> je.mpr (jT.mpr (hf.pos c z hz).det_pos).ne').mul m7;have xB:k9 (λ z=>(q0 o a (x-z):k1)) c.1.target:=(k6.contDiff.comp ((q6 h6 a).comp (m5.sub m6))).contDiffOn
       refine x4.smul (hO.smul ((m7 (c:=((k+1).factorial:k1)⁻¹)).smul (ContDiffOn.sum λ i _=>(ContDiffOn.sum (f:=λ l z=> (∏ r:Fin (k+1),(gram h z (i r) (l r):k1))*(if l=j then (q0 o a (x-z):k1) else 0)) λ l _=>(ze Finset.univ λ r _=> kb (qu c.1.open_target (hf.smooth c) (i r) (l r))).mul (by by_cases xI:l=j <;> simp [xI,xB,contDiffOn_const])).smul
           (m7 (c:=qA (k+1) i)))))
     . have xg:y∉tsupport ψ:=λ hm=>hyU (hh (h5 hm));exact (contDiffAt_const (c:=(0:qi n (k+1)))).congr_of_eventuallyEq (wV ((ky ψ).isOpen_compl.mem_nhds xg) λ z hz=>kv hz)
   obtain ⟨b,hq,x9⟩:=q0b c xd hx (h5.trans hh);have x2:qj b.1 c.1.source:=λ d z hz hn=> hq d z hz λ hm=>hn (mO.mpr (λ _ hw=>c.1.map_target (hh (h5 hw))) hm)
   have xy:inner k1 (H.embed (q3 (k+1) b)) fQ=q2 o a (FQ j) x:=by
     apply (starRingEnd k1).injective
     change star (inner k1 (H.embed (q3 (k+1) b)) fQ)=star (q2 o a (FQ j) x);rw[xs b x2];unfold q2;change (starRingEnd k1) _=(starRingEnd k1) _;rw[<- px,<- px];rw[<- j0 c.1.open_target.measurableSet];refine kU ?_
     filter_upwards [x7,xb j] with y hy_alt hy_s
     by_cases hyU:y∈c.1.target
     . rw[kx hyU];change star ((Wc y:k1)*pairing h (λ z=>q1 (λ l=>FQ l z)) (b.1 c) y /((k+1).factorial:k1))=star ((q0 o a (x-y):k1)*FQ j y);rw[star_div₀,mg,j3,mv,j4,<- j3,q0i (hf.pos c y hyU),zI (x9 y hyU)]
       have xf:(Wc y:k1)*pairing h ψ (λ z=>q1 (λ l=>FQ l z)) y/((k+1).factorial:k1) =
           (q0 o a (x-y):k1)*star (q1 (λ l=>FQ l y) (axis∘j)):=by
         rw[zI (show ψ y=h7 y from kx hyU _)];dsimp only[h7];have xO:(Wc y:k1)≠0:=je.mpr (hr y).ne'
         have xe:pairing h (λ z=>(Wc z:k1)⁻¹•qW (gram h z) (λ i=>if i=j then (q0 o a (x-z):k1) else 0)) (λ z=>q1 (λ l=>FQ l z)) y =(Wc y:k1)⁻¹*pairing h (λ z=> qW (gram h z) (λ i=>if i=j then (q0 o a (x-z):k1) else 0))
              (λ z=>q1 (λ l=>FQ l z)) y:=by
           unfold pairing;simp only[kq,jn,kB]
           refine kn rfl λ i _=>kn rfl λ l _=>by ring
         rw[xe,<- mZ,mT xO,w7];have hp:=zH (hf.pos c y hyU) (λ i=>if i=j then (q0 o a (x-y):k1) else 0) (q1 (λ l=>FQ l y));simp only[wl,w9,kP,kM,↓reduceIte] at hp;unfold pairing;rw[mW,mY _ ((k+1).factorial:k1)⁻¹,<- mZ,mY ((k+1).factorial:k1)⁻¹];exact hp
       rw[xf,hy_alt j,mg,j3,j4,<- j3,mY]
     . rw[kw hyU,hy_s (λ hm=>hyU (xz hm)),wa,mo]
   let s:=zF n k
   let b':qH n k Y:=qn (qv hf s) k
     (qC hf k (qn (qv hf (-s)) (k+1) b))
   have x3:(qB hf k (q9 hf)).Qstar (q3 (k+1) b)=q3 k b':=q1a hf k k b
   have hP:qj b'.1 c.1.source:=by
     have xr:km (c.1.symm '' tsupport ψ):=(hx.image_of_continuousOn (c.1.continuousOn_symm.mono (h5.trans hh))).isClosed
     have h1:qj (qn (qv hf (-s)) (k+1) b).1 (c.1.symm '' tsupport ψ):=λ d z hz hn=>by change _•b.1 d z=0;rw[hq d z hz hn];exact zf _
     have h2:=q1b hf k xr h1;intro d z hz hn;change _•(qC hf k (qn (qv hf (-s)) (k+1) b)).1 d z=0;rw[h2 d z hz λ hm=>hn (mO.mpr (λ _ hw=>c.1.map_target (hh (h5 hw))) hm)];exact zf _
   let cx (y:k2 n)(l:Fin k->k3 n):k1:=∑ p:Fin (k+1),if p.removeNth j=l then
       (2⁻¹:k1)*(-1:ℤ)^p.1•((fderiv k0 (q0 o a) (x-y) (axis (j p)):k1)-I*(fderiv k0 (q0 o a) (x-y) (J n (axis (j p))):k1)) else 0
   have hQ (y:k2 n)(hy:y∈c.1.target):(qn (qv hf (-s)) (k+1) b).1 c y =
         qW (gram h y) (λ i=>if i=j then (q0 o a (x-y):k1) else 0):=by
     change (exp (-s*h y):k1)•b.1 c y=_;rw[x9 y hy];dsimp only[ψ];rw[kx hy];dsimp only[h7,Wc,W,qd,s,h];rw[wd,jo,wb,mT (je.mpr (Real.exp_pos _).ne'),jr]
   have hU (y:k2 n)(hy:y∈c.1.target):
       (Wc y:k1)•b'.1 c y=qW (gram h y) (cx y):=by
     have xv:(Wc y:k1)•b'.1 c y =
         qN h k ((qn (qv hf (-s)) (k+1) b).1 c) y:=by
       change (exp (-(s*h y)):k1)•((exp (s*h y):k1)•(qC hf k (qn (qv hf (-s)) (k+1) b)).1 c y)=_
       rw[jo,<- j5,<- jW,show -(s*h y)+s*h y=0 by ring,
         pU,j8,jr,q0F hf k _ c hy,
         <- ve c.1.open_target (hf.smooth c) (hf.pos c) ((qn (qv hf (-s)) (k+1) b).property.2.1 c) hy]
     rw[xv];apply sub_eq_zero.mp
     refine q0G (w:=λ z=>qN h k ((qn (qv hf (-s)) (k+1) b).1 c) z-qW (gram h z) (cx z)) c.1.open_target (hf.smooth c) (hf.pos c) ?_ ?_ hy
     . have h1:=vP c.1.open_target (hf.smooth c) (hf.pos c)
         ((qn (qv hf (-s)) (k+1) b).property.2.1 c)
       have xj (l:Fin k->k3 n):kj (λ z=>cx z l) c.1.target:=by
         refine pI Finset.univ λ p _=>?_
         by_cases hpl:p.removeNth j=l
         . simp only[if_pos hpl]
           have hN (w:k2 n):kj (λ z=>(fderiv k0 (q0 o a) (x-z) w:k1)) c.1.target:=(kd ((((q6 h6 a).continuous_fderiv (by decide)).clm_apply
              m2).comp (m2.sub m3))).continuousOn
           exact m4.mul (ContinuousOn.zsmul ((hN _).sub (m4.mul (hN _))) _)
         . simp only[if_neg hpl];exact m4
       have h2:kj (λ z=>qW (gram h z) (cx z)) c.1.target:=by have hO:kj (λ z=>(sqrt (gram h z).det:k1)⁻¹*(k.factorial:k1)) c.1.target:=((kc ((qI (qu c.1.open_target (hf.smooth c))).continuousOn.sqrt)).inv₀ λ z hz=>je.mpr (jT.mpr (hf.pos c z hz).det_pos).ne').mul m4;refine hO.smul ((m4 (c:=(k.factorial:k1)⁻¹)).smul (pI Finset.univ λ i _=> (pI Finset.univ λ l _=> (pL Finset.univ λ r _=> kc (qu c.1.open_target (hf.smooth c) (i r) (l r)).continuousOn).mul (xj l)).smul (m4 (c:=qA k i))))
       exact h1.sub h2
     . intro u hu huc hus
       have hk:(k.factorial:k1)≠0:=by exact_mod_cast k.factorial_ne_zero
       apply wD (inv_ne_zero hk)
       rw[wa,<- kT]
       have hC:(∫ z in c.1.target,(k.factorial:k1)⁻¹ *pairing (f∘c.1.symm) (λ z=>qN h k ((qn (qv hf (-s)) (k+1) b).1 c) z-qW (gram h z) (cx z)) u z) =(∫ z in c.1.target,pairing h (qN h k ((qn (qv hf (-s)) (k+1) b).1 c)) u z/(k.factorial:k1)) -
           (∫ z in c.1.target,pairing h (λ z=>qW (gram h z) (cx z)) u z/(k.factorial:k1)):=by
         have xK:kg (λ z=>pairing h (qN h k ((qn (qv hf (-s)) (k+1) b).1 c)) u z /
            (k.factorial:k1)) c.1.target volume:=by
           have x1:kj (λ z=>pairing h (qN h k ((qn (qv hf (-s)) (k+1) b).1 c)) u z /(k.factorial:k1)) (tsupport u):=λ z hz=> ((zs ((hf.smooth c).contDiffAt (c.1.open_target.mem_nhds (hus hz))) (hf.pos c z (hus hz)) ((vP c.1.open_target (hf.smooth c) (hf.pos c) ((qn (qv hf (-s)) (k+1) b).property.2.1 c)).continuousAt (c.1.open_target.mem_nhds (hus hz))) hu.continuous.continuousAt).div_const _).continuousWithinAt
           exact ((x1.integrableOn_compact huc).integrable_indicator (ky u).measurableSet).integrableOn.congr_fun
            (λ z _=>by
              by_cases hz:z∈tsupport u
              . rw[kx hz]
              . have xG:u z=0:=kv hz;rw[kw hz,pairing,xG];simp)
            c.1.open_target.measurableSet
         have xJ:kg (λ z=>pairing h (λ z=>qW (gram h z) (cx z)) u z /
            (k.factorial:k1)) c.1.target volume:=by
           have heq:Set.EqOn (λ z=>pairing h (λ z=>qW (gram h z) (cx z)) u z/(k.factorial:k1))
              (λ z=>∑ l:Fin k->k3 n,cx z l*star (u z (axis∘l))) c.1.target:=λ z hz=>by
            have hp:=zH (hf.pos c z hz) (cx z) (u z);dsimp only;unfold pairing;dsimp only
            rw[mW,mY _ (k.factorial:k1)⁻¹,<- mZ,mY (k.factorial:k1)⁻¹];exact hp
           refine IntegrableOn.congr_fun ?_ heq.symm c.1.open_target.measurableSet
           refine pK Finset.univ λ l _=>?_
           have hD:Continuous (λ z=>cx z l):=by
            refine continuous_finsetSum Finset.univ λ p _=>?_
            by_cases hpl:p.removeNth j=l
            . simp only[if_pos hpl]
              have hN (w:k2 n):Continuous (λ z=>(fderiv k0 (q0 o a) (x-z) w:k1)):=kd ((((q6 h6 a).continuous_fderiv (by decide)).clm_apply
                 m2).comp (m2.sub m3))
              exact m2.mul (Continuous.zsmul ((hN _).sub (m2.mul (hN _))) _)
            . simp only[if_neg hpl];exact m2
           have xk:ki (λ z=>cx z l*star (u z (axis∘l))):=
            huc.of_isClosed_subset (ky _) (jm (λ z hz=>by by_contra hn;apply hz;change cx z l*star (u z (axis∘l))=0;rw[kv hn];simp) (ky u))
           exact (hD.mul (k7.continuous.comp ((k8 k0 (k2 n) k1 (axis∘l)).continuous.comp hu.continuous))).integrable_of_hasCompactSupport xk |>.integrableOn
         rw[<- kW xK xJ];refine j1 c.1.open_target.measurableSet λ z _=>?_
         unfold pairing;simp only[kr,wr,wq,kF,mW];ring
       rw[hC,sub_eq_zero,<- vl c.1.open_target (hf.smooth c) (hf.pos c) ((qn (qv hf (-s)) (k+1) b).property.2.1 c) hu huc hus]
       have xp:(∫ z in c.1.target,pairing h ((qn (qv hf (-s)) (k+1) b).1 c) (qJ u) z /((k+1).factorial:k1)) =
           ∫ z in c.1.target,(q0 o a (x-z):k1)*star (qJ u z (axis∘j)):=by
         refine j1 c.1.open_target.measurableSet λ z hz=>?_
         rw[zI (a₂:=λ _=>qW (gram h z) (λ i=>if i=j then (q0 o a (x-z):k1) else 0)) (hQ z hz)];have hp:=zH (hf.pos c z hz) (λ i=>if i=j then (q0 o a (x-z):k1) else 0) (qJ u z);simp only[wl,w9,kP,kM,↓reduceIte] at hp;unfold pairing;rw[mW,mY _ ((k+1).factorial:k1)⁻¹,<- mZ,mY ((k+1).factorial:k1)⁻¹];exact hp
       have xn:(∫ z in c.1.target,pairing h (λ z=>qW (gram h z) (cx z)) u z/(k.factorial:k1)) =
           ∫ z in c.1.target,∑ l:Fin k->k3 n,cx z l*star (u z (axis∘l)):=by
         refine j1 c.1.open_target.measurableSet λ z hz=>?_
         have hp:=zH (hf.pos c z hz) (cx z) (u z);unfold pairing;rw[mW,mY _ (k.factorial:k1)⁻¹,<- mZ,mY (k.factorial:k1)⁻¹];exact hp
       rw[xp,xn];have xa:k9 (λ z:k2 n=>(q0 o a (x-z):k1)) c.1.target:=(k6.contDiff.comp ((q6 h6 a).comp (m5.sub m6))).contDiffOn
       have xu (z w:k2 n):fderiv k0 (λ y:k2 n=>(q0 o a (x-y):k1)) z w =
           -(fderiv k0 (q0 o a) (x-z) w:k1):=by
         have h1:HasFDerivAt (λ y:k2 n=>x-y) (-ContinuousLinearMap.id k0 (k2 n)) z:=by simpa using (wP (x:k2 n) z).sub (wQ (𝕜:=k0) z)
         have h2:=ke z (((q6 h6 a).differentiable (by decide) (x-z)).hasFDerivAt.comp z h1)
         change fderiv k0 (k6∘q0 o a∘λ y=>x-y) z w=_;rw[mw (λ L:k2 n →L[k0] k1=>L w) h2.fderiv];simp
       have t (l:Fin k->k3 n):ContDiff k0 ∞ (λ z=>star (u z (axis∘l))):=k7.contDiff.comp ((k8 k0 (k2 n) k1 (axis∘l)).contDiff.comp hu)
       have h3 (l:Fin k->k3 n):ki (λ z=>star (u z (axis∘l))):=
         huc.of_isClosed_subset (ky _) (jm (λ z hz=>by by_contra hn;apply hz;change star (u z (axis∘l))=0;rw[kv hn];simp) (ky u))
       have h9 (l:Fin k->k3 n):tsupport (λ z=>star (u z (axis∘l)))⊆c.1.target:=
         (jm (λ z hz=>by by_contra hn;apply hz;change star (u z (axis∘l))=0;rw[kv hn];simp) (ky u)).trans hus
       have hg (l:Fin k->k3 n)(z w:k2 n):
           star (fderiv k0 (λ y=>u y (axis∘l)) z w)=fderiv k0 (λ y=>star (u y (axis∘l))) z w:=by
         have h1:=(k7.toContinuousLinearMap.hasFDerivAt.comp z (((k8 k0 (k2 n) k1 (axis∘l)).contDiff.comp hu).differentiable (by decide) z).hasFDerivAt).fderiv
         exact (mw (λ L:k2 n →L[k0] k1=>L w) h1).symm
       have ht (p:Fin (k+1)):(∫ z in c.1.target,(q0 o a (x-z):k1)*((2⁻¹:k1)*(-1:ℤ)^p.1•(fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (axis (j p))-I*fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (J n (axis (j p)))))) =∫ z in c.1.target,(2⁻¹:k1)*(-1:ℤ)^p.1•((fderiv k0 (q0 o a) (x-z) (axis (j p)):k1)-I*(fderiv k0 (q0 o a) (x-z) (J n (axis (j p))):k1)) *
            star (u z (axis∘p.removeNth j)):=by
         have xi:=q26 c.1.open_target xa (t (p.removeNth j)) (h3 (p.removeNth j)) (h9 (p.removeNth j)) (axis (j p));have xh:=q26 c.1.open_target xa (t (p.removeNth j)) (h3 (p.removeNth j)) (h9 (p.removeNth j)) (J n (axis (j p)))
         have hK (w:k2 n):kg (λ z=>(q0 o a (x-z):k1) *
            fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z w) c.1.target volume:=by
           have hj:ki (λ z=>(q0 o a (x-z):k1) *fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z w):=(h3 (p.removeNth j)).of_isClosed_subset (ky _)
              (jm (λ z hz=>by by_contra hn;apply hz;change _*fderiv k0 _ z w=0;rw[m8 k0 hn];simp) (ky _))
           exact ((kd ((q6 h6 a).continuous.comp (m2.sub m3))).mul ((((t (p.removeNth j)).continuous_fderiv (by decide)).clm_apply m2))).integrable_of_hasCompactSupport hj |>.integrableOn
         have x8 (w:k2 n):kg (λ z=>(fderiv k0 (q0 o a) (x-z) w:k1) *
            star (u z (axis∘p.removeNth j))) c.1.target volume:=by
           have hj:ki (λ z=>(fderiv k0 (q0 o a) (x-z) w:k1) *star (u z (axis∘p.removeNth j))):=(h3 (p.removeNth j)).of_isClosed_subset (ky _)
              (jm (λ z hz=>by by_contra hn;apply hz;change _*star (u z (axis∘p.removeNth j))=0;rw[kv hn,wa]) (ky _))
           exact ((kd ((((q6 h6 a).continuous_fderiv (by decide)).clm_apply m2).comp (m2.sub m3))).mul
            (t (p.removeNth j)).continuous).integrable_of_hasCompactSupport hj |>.integrableOn
         have xQ:(∫ z in c.1.target,(q0 o a (x-z):k1)*((2⁻¹:k1)*(-1:ℤ)^p.1•(fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (axis (j p))-I*fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (J n (axis (j p)))))) =((2⁻¹:k1)*((-1:ℤ)^p.1:k1)) *((∫ z in c.1.target,(q0 o a (x-z):k1) *fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (axis (j p)))-I*(∫ z in c.1.target,(q0 o a (x-z):k1) *
                 fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (J n (axis (j p))))):=by
           rw[<- kT,<- kW (hK _) ((hK _).const_mul _),<- kT]
           refine j1 c.1.open_target.measurableSet λ z _=>by rw[mQ];push_cast;ring
         have xP:(∫ z in c.1.target,(2⁻¹:k1)*(-1:ℤ)^p.1•((fderiv k0 (q0 o a) (x-z) (axis (j p)):k1)-I*(fderiv k0 (q0 o a) (x-z) (J n (axis (j p))):k1)) *star (u z (axis∘p.removeNth j))) =((2⁻¹:k1)*((-1:ℤ)^p.1:k1)) *((∫ z in c.1.target,(fderiv k0 (q0 o a) (x-z) (axis (j p)):k1) *star (u z (axis∘p.removeNth j)))-I*(∫ z in c.1.target,(fderiv k0 (q0 o a) (x-z) (J n (axis (j p))):k1) *
                 star (u z (axis∘p.removeNth j)))):=by
           rw[<- kT,<- kW (x8 _) ((x8 _).const_mul _),<- kT]
           refine j1 c.1.open_target.measurableSet λ z _=>by rw[mQ];push_cast;ring
         rw[xQ,xP,xi,xh];simp_rw[xu,wb,kZ,neg_neg]
       have x0:(∫ z in c.1.target,(q0 o a (x-z):k1)*star (qJ u z (axis∘j))) =∑ p:Fin (k+1),∫ z in c.1.target,(q0 o a (x-z):k1)*((2⁻¹:k1)*(-1:ℤ)^p.1•(fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (axis (j p)) -
              I*fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (J n (axis (j p))))):=by
         rw[<- pJ Finset.univ]
         . refine j1 c.1.open_target.measurableSet λ z _=>?_
           rw[q2c (hu.differentiable (by decide) z) j,mg,
            show star (2⁻¹:k1)=2⁻¹ by simp,mh,kB,kB]
           refine kn rfl λ p _=>?_
           rw[mQ,mg,show star (((-1:ℤ)^p.1:ℤ):k1)=((-1:ℤ)^p.1:k1) by simp,
            mi,mg,j3,jj,<- j3,
            hg,hg,mQ]
           push_cast;ring
         . intro p _
           have hj:ki (λ z=>(q0 o a (x-z):k1)*((2⁻¹:k1)*(-1:ℤ)^p.1•(fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (axis (j p))-I*fderiv k0 (λ y=>star (u y (axis∘p.removeNth j))) z (J n (axis (j p)))))):=(h3 (p.removeNth j)).of_isClosed_subset (ky _)
              (jm (λ z hz=>by by_contra hn;apply hz;change _*(_*(_•(fderiv k0 _ z _-_*fderiv k0 _ z _)))=0;rw[m8 k0 hn];simp) (ky _))
           exact ((kd ((q6 h6 a).continuous.comp (m2.sub m3))).mul (m2.mul (Continuous.zsmul ((((t (p.removeNth j)).continuous_fderiv (by decide)).clm_apply m2).sub
                (m2.mul (((t (p.removeNth j)).continuous_fderiv (by decide)).clm_apply
                 m2))) _))).integrable_of_hasCompactSupport hj |>.integrableOn
       have hZ:(∫ z in c.1.target,∑ l:Fin k->k3 n,cx z l*star (u z (axis∘l))) =∑ p:Fin (k+1),∫ z in c.1.target,(2⁻¹:k1)*(-1:ℤ)^p.1•((fderiv k0 (q0 o a) (x-z) (axis (j p)):k1)-I*(fderiv k0 (q0 o a) (x-z) (J n (axis (j p))):k1)) *
            star (u z (axis∘p.removeNth j)):=by
         rw[<- pJ Finset.univ]
         . refine j1 c.1.open_target.measurableSet λ z _=>?_
           simp only[cx,kC];rw[kH];refine kn rfl λ p _=>?_
           simp only[wl,w9,wv,kM,↓reduceIte]
         . intro p _
           have hj:ki (λ z=>(2⁻¹:k1)*(-1:ℤ)^p.1•((fderiv k0 (q0 o a) (x-z) (axis (j p)):k1)-I*(fderiv k0 (q0 o a) (x-z) (J n (axis (j p))):k1)) *star (u z (axis∘p.removeNth j))):=(h3 (p.removeNth j)).of_isClosed_subset (ky _)
              (jm (λ z hz=>by by_contra hn;apply hz;change _*star (u z (axis∘p.removeNth j))=0;rw[kv hn,wa]) (ky _))
           exact ((m2.mul (Continuous.zsmul ((kd ((((q6 h6 a).continuous_fderiv (by decide)).clm_apply m2).comp (m2.sub m3))).sub
              (m2.mul (kd ((((q6 h6 a).continuous_fderiv (by decide)).clm_apply m2).comp (m2.sub m3))))) _)).mul
            (t (p.removeNth j)).continuous).integrable_of_hasCompactSupport hj |>.integrableOn
       rw[x0,hZ];exact kn rfl λ p _=>ht p
   have xA:inner k1 (H.embed ((qB hf k (q9 hf)).Qstar (q3 (k+1) b))) v =
       qJ (λ z=>q1 (λ i=>q2 o a (V i) z)) x (axis∘j):=by
     have x5:ContDiff k0 ∞ (λ z=>q1 (λ i=>q2 o a (V i) z)):=(m5 (c:=(k.factorial:k1)⁻¹)).smul (ContDiff.sum λ i _=> (qP h6 hc hl (hR i)).smul (m5 (c:=qA k i)));rw[x3,xx b' hP];apply (starRingEnd k1).injective
     change star _=star _
     rw[q2c (x5.differentiable (by decide) x) j]
     have hE (p:Fin (k+1)):(λ z=>q1 (λ i=>q2 o a (V i) z) (axis∘p.removeNth j)) =q2 o a (V (p.removeNth j)):=funext λ z=>vY h6 hc hl hR hS z _;simp_rw[hE,q17 h6 hc hl (hR _)];change (starRingEnd k1) _=_;rw[<- px]
     have h1:(∫ y in c.1.target,(starRingEnd k1) ((Wc y:k1) *pairing h (λ z=>q1 (λ l=>V l z)) (b'.1 c) y/(k.factorial:k1))) =
         ∫ y:k2 n,∑ l:Fin k->k3 n,cx y l*star (V l y):=by
       rw[<- j0 c.1.open_target.measurableSet];refine kU ?_
       filter_upwards [hS,mP.mpr xw] with y hy_alt hy_s
       by_cases hyU:y∈c.1.target
       . rw[kx hyU];change star ((Wc y:k1)*pairing h (λ z=>q1 (λ l=>V l z)) (b'.1 c) y /(k.factorial:k1))=_;rw[star_div₀,mg,j3,mv,j4,<- j3,q0i (hf.pos c y hyU)]
         have xe:(Wc y:k1)*pairing h (b'.1 c) (λ z=>q1 (λ l=>V l z)) y/(k.factorial:k1) =
            pairing h (λ z=>(Wc z:k1)•b'.1 c z) (λ z=>q1 (λ l=>V l z)) y/(k.factorial:k1):=by
           unfold pairing;simp only[kq,jn,kB,pD];refine kn rfl λ p _=>kn rfl λ q _=>by ring
         rw[xe]
         have xN:pairing h (λ z=>(Wc z:k1)•b'.1 c z) (λ z=>q1 (λ l=>V l z)) y/(k.factorial:k1) =
            ∑ l:Fin k->k3 n,cx y l*star (q1 (λ r=>V r y) (axis∘l)):=by
           have hp:=zH (hf.pos c y hyU) (cx y) (q1 (λ r=>V r y));unfold pairing;dsimp only
           rw[hU y hyU,mW,mY _ (k.factorial:k1)⁻¹,<- mZ,mY (k.factorial:k1)⁻¹];exact hp
         rw[xN];exact kn rfl λ l _=>by rw[hy_alt l]
       . rw[kw hyU]
         symm;exact kI λ l _=>by rw[hy_s l (λ hm=>hyU (xz hm))];simp
     rw[h1]
     have h8 (p:Fin (k+1))(w:k2 n):
         kf (λ y:k2 n=>(fderiv k0 (q0 o a) (x-y) w:k1)*star (V (p.removeNth j) y)) volume:=by
       have hj:ki (λ z=>fderiv k0 (q0 o a) z w):=(qp hc hl).of_isClosed_subset (ky _)
           (jm (λ z hz=>by by_contra hn;apply hz;change fderiv k0 (q0 o a) z w=0;rw[m8 k0 hn,zero_apply]) (ky _))
       obtain ⟨M,hM⟩:=(((q6 h6 a).continuous_fderiv (by decide)).clm_apply
         m2).bounded_above_of_compact_support hj
       refine ((hR (p.removeNth j)).norm.const_mul (max M 0)).mono' ((kd ((((q6 h6 a).continuous_fderiv (by decide)).clm_apply
           m2).comp (m2.sub m3))).aestronglyMeasurable.mul
           (k7.continuous.comp_aestronglyMeasurable (hR _).aestronglyMeasurable))
         (ko λ y=>by rw[jt,jh,norm_star];exact kz ((hM _).trans (jI _ _)) (js _))
     have hI:(∫ y:k2 n,∑ l:Fin k->k3 n,cx y l*star (V l y)) =∑ p:Fin (k+1),((2⁻¹:k1)*((-1:ℤ)^p.1:k1)) *((∫ y:k2 n,(fderiv k0 (q0 o a) (x-y) (axis (j p)):k1)*star (V (p.removeNth j) y)) -
            I*∫ y:k2 n,(fderiv k0 (q0 o a) (x-y) (J n (axis (j p))):k1)*star (V (p.removeNth j) y)):=by
       have hB (p:Fin (k+1)):((2⁻¹:k1)*((-1:ℤ)^p.1:k1)) *((∫ y:k2 n,(fderiv k0 (q0 o a) (x-y) (axis (j p)):k1)*star (V (p.removeNth j) y))-I*∫ y:k2 n,(fderiv k0 (q0 o a) (x-y) (J n (axis (j p))):k1)*star (V (p.removeNth j) y)) =∫ y:k2 n,((2⁻¹:k1)*((-1:ℤ)^p.1:k1)) *((fderiv k0 (q0 o a) (x-y) (axis (j p)):k1)*star (V (p.removeNth j) y) -
              I*((fderiv k0 (q0 o a) (x-y) (J n (axis (j p))):k1)*star (V (p.removeNth j) y))):=by
         rw[<- kT,<- kW (h8 p (axis (j p))) ((h8 p (J n (axis (j p)))).const_mul I),<- kT]
       simp_rw[hB];rw[<- pJ Finset.univ]
       . refine kU (ko λ y=>?_)
         simp only[cx,kC];rw[kH];refine kn rfl λ p _=>?_
         simp only[wl,w9,wv,kM,↓reduceIte,mQ,Int.cast_pow,Int.cast_neg,Int.cast_one];ring
       . intro p _;exact ((h8 p (axis (j p))).sub ((h8 p (J n (axis (j p)))).const_mul I)).const_mul ((2⁻¹:k1)*((-1:ℤ)^p.1:k1))
     rw[hI]
     rw[mg,show star (2⁻¹:k1)=2⁻¹ by simp,mh,kB]
     refine kn rfl λ p _=>?_
     rw[mQ,mg,show star (((-1:ℤ)^p.1:ℤ):k1)=((-1:ℤ)^p.1:k1) by simp,
       mi,mg,j3,jj,<- j3]
     have x1 (w:k2 n):star (∫ y,(fderiv k0 (q0 o a) (x-y) w:k1)*V (p.removeNth j) y) =
         ∫ y,(fderiv k0 (q0 o a) (x-y) w:k1)*star (V (p.removeNth j) y):=by
       rw[j3,<- px]
       exact kU (ko λ y=>by dsimp only;rw[mr,j4])
     rw[x1,x1];ring
   rw[<- xA,<- xy];exact hY (q3 (k+1) b)
 . have xo:q2 o a (FQ j) x=0:=kv λ hm=>hxL (zy hc hl hL (xb j) hm);rw[xo];by_cases hX:x∈c.1.target
   . rw[kx hX]
     have xM:(λ z=>q1 (λ i=>q2 o a (V i) z)) =ᶠ[nhds x] 0:=by
       filter_upwards [hT.isOpen_compl.mem_nhds hxL] with z hz
       have xL (i:Fin k->k3 n):q2 o a (V i) z=0:=kv λ hm=>hz (zy hc hl hL (xw i) hm);rw[show (λ i=>q2 o a (V i) z)=0 from funext xL,zK];rfl
     rw[zv xM,q10];rfl
   . exact kw hX _
lemma q30{h:k2 n->k0}{x:k2 n}(hg:(gram h x).PosDef)(m:ℕ){w:k0}(hw:0 < w)(c:(Fin m->k3 n)->k1):(w:k1)⁻¹•qW (gram h x) (λ i=>(w:k1)*(sqrt (gram h x).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h x)⁻¹ (i q) (l q):k1))*c l) =q1 c:=by
 let G:=gram h x;have t:(sqrt G.det:k1)≠0:=je.mpr (jT.mpr hg.det_pos).ne'
 have hm:(m.factorial:k1)≠0:=by exact_mod_cast m.factorial_ne_zero
 have v:(w:k1)≠0:=je.mpr hw.ne';have f:G*G⁻¹=1:=p9 _ (wi.mpr hg.det_pos.ne')
 have h1 (p l:Fin m->k3 n):∑ i:Fin m->k3 n,(∏ q:Fin m,(G (p q) (i q):k1)) *
     (∏ q:Fin m,(G⁻¹ (i q) (l q):k1))=if p=l then 1 else 0:=by
  have r:∑ i:Fin m->k3 n,(∏ q:Fin m,(G (p q) (i q):k1)) *(∏ q:Fin m,(G⁻¹ (i q) (l q):k1)) =
     ∏ q:Fin m,∑ a:k3 n,(G (p q) a:k1)*(G⁻¹ a (l q):k1):=by
    rw[k07];exact kn rfl λ i _=>(wt).symm
  rw[r]
  have he (q:Fin m):∑ a:k3 n,(G (p q) a:k1)*(G⁻¹ a (l q):k1)=if p q=l q then 1 else 0:=by
    have y:∑ a:k3 n,G (p q) a*G⁻¹ a (l q)=if p q=l q then 1 else 0:=by simpa[p8,po] using congrFun (congrFun f (p q)) (l q)
    have hc:=mw Complex.ofReal y;push_cast at hc;simpa[apply_ite] using hc
  simp_rw[he];by_cases hpl:p=l
  . subst hpl;simp
  . rw[if_neg hpl]
    have ⟨q,hq⟩:∃ q,p q≠l q:=by by_contra! hall;exact hpl (funext hall)
    exact pG (kM q) (if_neg hq)
 unfold qW q1;rw[jo,jo,mY _ (m.factorial:k1)⁻¹,<- jo]
 have d (p:Fin m->k3 n):((w:k1)⁻¹*((sqrt G.det:k1)⁻¹*(m.factorial:k1))) *(∑ i:Fin m->k3 n,(∏ q:Fin m,(G (p q) (i q):k1)) *((w:k1)*(sqrt G.det:k1)*(m.factorial:k1)⁻¹ *
       ∑ l:Fin m->k3 n,(∏ q:Fin m,(G⁻¹ (i q) (l q):k1))*c l))=c p:=by
  have o:(∑ i:Fin m->k3 n,(∏ q:Fin m,(G (p q) (i q):k1)) *((w:k1)*(sqrt G.det:k1)*(m.factorial:k1)⁻¹ *∑ l:Fin m->k3 n,(∏ q:Fin m,(G⁻¹ (i q) (l q):k1))*c l)) =((w:k1)*(sqrt G.det:k1)*(m.factorial:k1)⁻¹) *∑ l:Fin m->k3 n,(∑ i:Fin m->k3 n,(∏ q:Fin m,(G (p q) (i q):k1)) *
       (∏ q:Fin m,(G⁻¹ (i q) (l q):k1)))*c l:=by
    simp_rw[kB,kC];rw[kH];refine kn rfl λ l _=>?_
    rw[kB]
    refine kn rfl λ i _=>by ring
  rw[o,<- mZ,show ((w:k1)⁻¹*((sqrt G.det:k1)⁻¹*(m.factorial:k1))) *((w:k1)*(sqrt G.det:k1)*(m.factorial:k1)⁻¹)=1 by field_simp [v,t,hm],w7]
  simp_rw[h1];simp
 congr 1;rw[kD]
 refine kn rfl λ p _=>by rw[jo];exact mw (·•qA m p) (d p)
lemma q48(G:Matrix (k3 n) (k3 n) k0)(u v:(Fin m->k3 n)->k1):qW G u-qW G v=qW G (λ i=>u i-v i):=by
 ext w;unfold qW q1;simp only[kr,kq,jn,qq,kB,kC,<- kF];refine kn rfl λ i _=>?_
 refine kn rfl λ j _=>by ring
open Classical in
lemma q2q(hf:q5 n f)(m:ℕ){B:k0}(hb:∀ y,|f y|<=B)(H:q7 hf (qd hf (m+1) hb) E)(c:k4 n Y){h7:Set Y}(xh:kk h7)(hE:h7⊆c.1.source){hk:Set (k2 n)}{ho:k0}(h9:hk⊆c.1.target)(hA:∀ y∈c.1 '' h7,closedBall y (2*ho)⊆interior hk){hl:k2 n->k0}(hp:∀ x∈hk,hl x=1){t:k2 n->k0}(hi:ContDiff k0 ∞ t)(hh:tsupport t⊆ball (0:k2 n) 1){o:k0}(hq:0 < o)(hO:o<=ho){v fQs:E}{V:(Fin (m+1)->k3 n)->k2 n->k1}{h6:(Fin m->k3 n)->k2 n->k1}(x7:∀ i,kf (V i) volume)(x6:∀ i,∀ᵐ y ∂volume,y∉c.1 '' h7->V i y=0)(hV:∀ᵐ y ∂volume,∀ i,q1 (λ l=>V l y) (axis∘i)=V i y)(xv:∀ b:qH n (m+1) Y,qj b.1 c.1.source->inner k1 (H.embed (q3 (m+1) b)) v=∫ y in c.1.target,((qd hf (m+1) hb).w (c.1.symm y):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>V l z)) (b.1 c) y/((m+1).factorial:k1))(xj:∀ i,∀ᵐ y ∂volume,y∉c.1 '' h7->h6 i y=0)(hY:∀ᵐ y ∂volume,∀ i,q1 (λ l=>h6 l y) (axis∘i)=h6 i y)(x8:∀ b:qH n m Y,qj b.1 c.1.source->inner k1 (H.embed (q3 m b)) fQs=∫ y in c.1.target,((qd hf (m+1) hb).w (c.1.symm y):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>h6 l z)) (b.1 c) y/(m.factorial:k1))(hQ:∀ w:qx n Y,inner k1 (H.embed ((qB hf (m+1) (q9 hf)).Q w)) v =inner k1 (H.embed w) fQs)(x:k2 n)(i:Fin m->k3 n):
   let h:=f∘c.1.symm;let Wc:k2 n->k0:=λ y=>(qd hf (m+1) hb).w (c.1.symm y);let coeffA (r:k3 n) (j:Fin m->k3 n) (s:k3 n) (y:k2 n):k1:=c.1.target.indicator (λ y=>(hl y:k1)*(Wc y:k1) *(sqrt (gram h y).det:k1)*(m.factorial:k1)⁻¹ *(∏ q:Fin m,((gram h y)⁻¹ (i q) (j q):k1))*((gram h y)⁻¹ r s:k1)) y;let Bf (y:k2 n):k1:=(c.1 '' h7).indicator (λ y=>(Wc y:k1)*(sqrt (gram h y).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h y)⁻¹ (i q) (l q):k1))*h6 l y) y
   x∈hk →
    qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) x i -
      q2 t o Bf x =
    if x∈{z:k2 n | ∃ y∈c.1 '' h7,dist z y<=o} then
      (2⁻¹:k1)*∑ r:k3 n,∑ j:Fin m->k3 n,∑ s:k3 n,(- (fderiv k0 (λ z=>coeffA r j s z*q2 t o (V (Fin.cons s j)) z) x (axis r)-∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (axis r):k1) *(coeffA r j s y*V (Fin.cons s j) y)) +I*(fderiv k0 (λ z=>coeffA r j s z*q2 t o (V (Fin.cons s j)) z) x (J n (axis r))-∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1) *(coeffA r j s y*V (Fin.cons s j) y)))
    else 0:=by
 intro h Wc coeffA Bf hxL₁;let L:=c.1 '' h7;have hL:kk L:=xh.image_of_continuousOn (c.1.continuousOn.mono hE);have hI:L⊆c.1.target:=mO.mpr λ _ hy=>c.1.map_source (hE hy);let xm:={z:k2 n | ∃ y∈L,dist z y<=o}
 have hX:km xm:=by
   have heq:xm=(λ p:k2 n × k2 n=>p.1+p.2) '' (L ×ˢ closedBall (0:k2 n) o):=by
    ext z;constructor
    . rintro ⟨y,hy,hd⟩;exact ⟨(y,z-y),⟨hy,by simpa[mK,mH] using hd⟩,wn y z⟩
    . rintro ⟨⟨y,w⟩,⟨hy,hw⟩,rfl⟩;exact ⟨y,hy,by simpa[mK,mH] using hw⟩
   rw[heq];exact ((hL.prod (wI 0 o)).image (wM.add wN)).isClosed
 by_cases hxLδ:x∈xm
 . rw[if_pos hxLδ];obtain ⟨hM,x3,xz⟩:=hxLδ
   have ht:closedBall x o⊆interior hk:=λ z hz=>by
    have h1:dist z hM<=2*ho:=by have:=dist_triangle z x hM;have:=mK.mp hz;linarith
    exact hA hM x3 (mK.mpr h1)
   have hP:x∈interior hk:=ht (p5 hq.le);have hD:closedBall x o⊆c.1.target:=ht.trans (mb.trans h9);let h8:qi n m:=q1 (λ l=>if l=i then (1:k1) else 0);let φ:k5 n m:=λ y=>(q0 t o (x-y):k1)•h8
   have hJ:tsupport (λ y:k2 n=>q0 t o (x-y))⊆closedBall x o:=by
    refine jm (λ y hy=>?_) isClosed_closedBall
    by_contra hn
    have xD:x-y∉tsupport (q0 t o):=λ hm=>by
      have xE:dist y x < o:=by simpa[mL,wx,mI,mH] using zD hh hq hm
      exact hn (mK.mpr xE.le)
    exact hy (kv xD)
   have h4:tsupport φ⊆closedBall x o:=
    jm (λ y hy=>by
      by_contra hn;apply hy;dsimp only[φ];rw[kv (f:=λ y=>q0 t o (x-y)) (λ hm=>hn (hJ hm)),j9];exact q3i h8)
      isClosed_closedBall
   have hB:ki φ:=(wI x o).of_isClosed_subset (ky _) h4;have hN:ContDiff k0 ∞ φ:=(k6.contDiff.comp ((q6 hi o).comp (m5.sub m6))).smul m5;obtain ⟨a,hu,xb⟩:=q0b c hN hB (h4.trans hD);have x4:qj a.1 c.1.source:=λ d z hz hn=> hu d z hz λ hm=>hn (mO.mpr (λ _ hw=>c.1.map_target (hD (h4 hw))) hm)
   have hW:qj (za n m Y a).1 c.1.source:=by have xi:km (c.1.symm '' tsupport φ):=(hB.image_of_continuousOn (c.1.continuousOn_symm.mono (h4.trans hD))).isClosed;have h1:=vr xi hu;intro d z hz hn;exact h1 d z hz λ hm=>hn (mO.mpr (λ _ hw=>c.1.map_target (hD (h4 hw))) hm)
   have xw:inner k1 (H.embed (q3 m a)) fQs=q2 t o Bf x:=by
    apply (starRingEnd k1).injective
    change star _=star _;rw[x8 a x4];unfold q2;change (starRingEnd k1) _=(starRingEnd k1) _;rw[<- px,<- px,<- j0 c.1.open_target.measurableSet];refine kU ?_
    filter_upwards [hY,mP.mpr xj] with y hy_alt hy_s
    by_cases h5:y∈c.1.target
    . rw[kx h5];change star ((Wc y:k1)*pairing h (λ z=>q1 (λ l=>h6 l z)) (a.1 c) y /(m.factorial:k1))=star ((q0 t o (x-y):k1)*Bf y);rw[star_div₀,mg,j3,mv,j4,<- j3,q0i (hf.pos c y h5),zI (xb y h5)]
      have xC:pairing h φ (λ z=>q1 (λ l=>h6 l z)) y/(m.factorial:k1) =(q0 t o (x-y):k1)*(pairing h (λ _=>h8) (λ z=>q1 (λ l=>h6 l z)) y /
            (m.factorial:k1)):=by
        unfold pairing φ;simp only[kq,jn,kB,pD];refine kn rfl λ p _=>kn rfl λ q _=>by ring
      rw[mX,xC,q0U (b₂:=λ _=>q1 (λ l=>h6 l y)) rfl,
        show pairing h (λ _=>h8) (λ _=>q1 (λ l=>h6 l y)) y/(m.factorial:k1) =(sqrt (gram h y).det:k1)*(m.factorial:k1)⁻¹ *∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h y)⁻¹ (i q) (l q):k1)) *star (q1 (λ r=>h6 r y) (axis∘l)) from vT (hf.pos c y h5) i (q1 (λ l=>h6 l y))]
      by_cases hyL:y∈L
      . dsimp only[Bf];rw[kx hyL];rw[mg,mg,mg,mg,j3,j4,j4,j4,mu,mv,mq (starRingEnd k1),<- j3]
        have xp:∑ l:Fin m->k3 n,star ((∏ q:Fin m,((gram h y)⁻¹ (i q) (l q):k1))*h6 l y) =∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h y)⁻¹ (i q) (l q):k1)) *
             star (q1 (λ r=>h6 r y) (axis∘l)):=by
          refine kn rfl λ l _=>?_
          rw[j3,mr,<- ja,j4,hy_alt l]
        rw[xp];ring
      . dsimp only[Bf];rw[kw hyL,wa,star_zero]
        have h0:∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h y)⁻¹ (i q) (l q):k1)) *star (q1 (λ r=>h6 r y) (axis∘l))=0:=kI λ l _=>by rw[hy_alt l,hy_s l hyL];simp
        rw[h0];simp
    . rw[kw h5];dsimp only[Bf];rw[kw (λ hm=>h5 (hI hm)),wa,mo]
   have xx:inner k1 (H.embed ((qB hf (m+1) (q9 hf)).Q (q3 m a))) v =(2⁻¹:k1)*∑ r:k3 n,∑ j:Fin m->k3 n,∑ s:k3 n,(- (∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (axis r):k1)*(coeffA r j s y*V (Fin.cons s j) y)) +I*∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1) *
            (coeffA r j s y*V (Fin.cons s j) y)):=by
    change inner k1 (H.embed (z0 n Y (q3 m a))) v=_;rw[zb,xv (za n m Y a) hW];apply (starRingEnd k1).injective
    change (starRingEnd k1) _=star _;rw[<- px,<- j0 c.1.open_target.measurableSet]
    have hU (y:k2 n)(hy:y∈c.1.target):(za n m Y a).1 c y=(2⁻¹:k1)•∑ r:k3 n,(- (fderiv k0 (q0 t o) (x-y) (axis r):k1) -
            I*(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1))•qh r h8:=by
      change zr a.1 c y=_
      rw[qQ _ _ hy,zv (wV (c.1.open_target.mem_nhds hy) xb),q0n (hN.differentiable (by decide) y)]
      congr 1;refine kn rfl λ r _=>?_
      have xs (w:k2 n):fderiv k0 φ y w=-(fderiv k0 (q0 t o) (x-y) w:k1)•h8:=by
        have h1:HasFDerivAt (λ z:k2 n=>x-z) (-ContinuousLinearMap.id k0 (k2 n)) y:=by simpa using (wP (x:k2 n) y).sub (wQ (𝕜:=k0) y)
        have h2:=((ke y (((q6 hi o).differentiable (by decide) (x-y)).hasFDerivAt.comp y h1)).smul_const h8).fderiv
        have h3:=mw (λ L:k2 n →L[k0] qi n m=>L w) h2;change fderiv k0 (λ y=>(k6∘q0 t o∘HSub.hSub x) y•h8) y w=_;rw[h3];ext v;simp [Complex.real_smul]
      rw[xs (axis r),xs (J n (axis r)),jo,<- q3C,mn];congr 1;ring
    have ha (r:k3 n)(j:Fin m->k3 n)(s:k3 n)(w:k2 n):kf (λ y:k2 n=>(fderiv k0 (q0 t o) (x-y) w:k1) *
          (coeffA r j s y*star (V (Fin.cons s j) y))) volume:=by
      have xI:ki (λ z=>fderiv k0 (q0 t o) z w):=(qp hh hq).of_isClosed_subset (ky _)
          (jm (λ z hz=>by by_contra hn;apply hz;change fderiv k0 (q0 t o) z w=0;rw[m8 k0 hn,zero_apply]) (ky _))
      obtain ⟨x2,xg⟩:=(((q6 hi o).continuous_fderiv (by decide)).clm_apply
        m2).bounded_above_of_compact_support xI
      have hv:kj (coeffA r j s) L:=by
        have xJ:=kc ((qd hf (m+1) hb).cont.comp_continuousOn (c.1.continuousOn_symm.mono hI));have xt:=kc ((qI (qu c.1.open_target (hf.smooth c))).continuousOn.mono hI).sqrt;have xa (p q:k3 n):kj (λ y=>((gram h y)⁻¹ p q:k1)) L:=kc ((z8 c.1.open_target (hf.smooth c) (hf.pos c) p q).continuousOn.mono hI);have h1:kj (λ y=>(Wc y:k1)*(sqrt (gram h y).det:k1)*(m.factorial:k1)⁻¹ *(∏ q:Fin m,((gram h y)⁻¹ (i q) (j q):k1))*((gram h y)⁻¹ r s:k1)) L:=(((xJ.mul xt).mul m4).mul (pL Finset.univ λ q _=>xa (i q) (j q))).mul (xa r s);refine h1.congr λ y hy=>?_
        dsimp only[coeffA];rw[kx (hI hy),hp y (mb (hA y hy (p5 (jB jN (hq.le.trans hO))))),j8,w7]
      obtain ⟨x1,xf⟩:=hL.exists_bound_of_continuousOn hv
      have hR:kh (λ y=>coeffA r j s y*star (V (Fin.cons s j) y)) volume:=by
        have heq:(λ y=>coeffA r j s y*star (V (Fin.cons s j) y)) =ᵐ[volume]
            λ y=>L.indicator (coeffA r j s) y*star (V (Fin.cons s j) y):=by
          filter_upwards [x6 (Fin.cons s j)] with y hy
          by_cases hyL:y∈L
          . rw[kx hyL]
          . rw[kw hyL,hy hyL];simp
        refine (((m0 hL.measurableSet).mpr (hv.aestronglyMeasurable hL.measurableSet)).mul (k7.continuous.comp_aestronglyMeasurable (x7 _).aestronglyMeasurable)).congr heq.symm
      refine ((x7 (Fin.cons s j)).norm.const_mul (max x2 0*max x1 0)).mono' ((kd ((((q6 hi o).continuous_fderiv (by decide)).clm_apply
          m2).comp (m2.sub m3))).aestronglyMeasurable.mul hR) ?_
      filter_upwards [x6 (Fin.cons s j)] with y hy
      by_cases hyL:y∈L
      . rw[jt,jt,jh,norm_star]
        calc ‖fderiv k0 (q0 t o) (x-y) w‖*(‖coeffA r j s y‖*‖V (Fin.cons s j) y‖)
            ≤ max x2 0*(max x1 0*‖V (Fin.cons s j) y‖):=jH ((xg _).trans (jI _ _)) (kz ((xf y hyL).trans (jI _ _)) (js _)) (by positivity) (jJ _ _)
          _=max x2 0*max x1 0*‖V (Fin.cons s j) y‖:=by ring
      . rw[hy hyL];simp
    have x9:(λ y:k2 n=>c.1.target.indicator (λ y=>(starRingEnd k1) ((Wc y:k1) *pairing h (λ z=>q1 (λ l=>V l z)) ((za n m Y a).1 c) y/((m+1).factorial:k1))) y) =ᵐ[volume] λ y=>(2⁻¹:k1)*∑ r:k3 n,∑ j:Fin m->k3 n,∑ s:k3 n,((- (fderiv k0 (q0 t o) (x-y) (axis r):k1)-I*(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1)) *
            (coeffA r j s y*star (V (Fin.cons s j) y))):=by
      filter_upwards [hV,mP.mpr x6] with y hy_alt hy_s
      by_cases hyL:y∈L
      . have h5:y∈c.1.target:=hI hyL;have xo:hl y=1:=hp y (mb (hA y hyL (p5 (jB jN (hq.le.trans hO)))));rw[kx h5];change star ((Wc y:k1)*pairing h (λ z=>q1 (λ l=>V l z)) ((za n m Y a).1 c) y /((m+1).factorial:k1))=_;rw[star_div₀,mg,j3,mv,j4,<- j3,q0i (hf.pos c y h5),zI (a₂:=λ _=>(2⁻¹:k1)•∑ r:k3 n,(- (fderiv k0 (q0 t o) (x-y) (axis r):k1)-I*(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1))•qh r h8) (hU y h5)]
        have xq:pairing h (λ _=>(2⁻¹:k1)•∑ r:k3 n,(- (fderiv k0 (q0 t o) (x-y) (axis r):k1)-I*(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1))•qh r h8) (λ z=>q1 (λ l=>V l z)) y/((m+1).factorial:k1) =(2⁻¹:k1)*∑ r:k3 n,(- (fderiv k0 (q0 t o) (x-y) (axis r):k1)-I*(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1)) *
             (pairing h (λ _=>qh r h8) (λ _=>q1 (λ l=>V l y)) y/((m+1).factorial:k1)):=by
          rw[q1d,q2W,mX,pD];congr 1;refine kn rfl λ r _=>?_
          rw[q1d,mX,q0U (b₂:=λ _=>q1 (λ l=>V l y)) rfl]
        rw[mX,xq];have xG (r:k3 n) :pairing h (λ _=>qh r h8) (λ _=>q1 (λ l=>V l y)) y/((m+1).factorial:k1) =(sqrt (gram h y).det:k1)*(m.factorial:k1)⁻¹ *∑ j:Fin m->k3 n,(∏ q:Fin m,((gram h y)⁻¹ (i q) (j q):k1)) *(∑ s:k3 n,((gram h y)⁻¹ r s:k1)*star (q1 (λ l=>V l y) (axis∘Fin.cons s j))):=q0p (hf.pos c y h5) r i (q1 (λ l=>V l y));simp_rw[xG];rw[<- mZ,mY (Wc y:k1) (2⁻¹:k1),mZ,kB];congr 1;refine kn rfl λ r _=>?_
        simp only[kB];refine kn rfl λ j _=>kn rfl λ s _=>?_
        dsimp only[coeffA];rw[kx h5,xo,j8,w7,hy_alt (Fin.cons s j)];ring
      . have xK:q1 (λ l=>V l y)=0:=by
          rw[show (λ l=>V l y)=0 from funext λ l=>hy_s l hyL,zK]
        by_cases h5:y∈c.1.target
        . rw[Set.indicator_of_mem h5,zI (a₂:=λ _=>0) xK];simp [pairing,hy_s _ hyL]
        . rw[Set.indicator_of_notMem h5];simp [hy_s _ hyL]
    rw[kU x9,kT]
    have hx:(∫ y:k2 n,∑ r:k3 n,∑ j:Fin m->k3 n,∑ s:k3 n,((- (fderiv k0 (q0 t o) (x-y) (axis r):k1)-I*(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1)) *(coeffA r j s y*star (V (Fin.cons s j) y)))) =∑ r:k3 n,∑ j:Fin m->k3 n,∑ s:k3 n,(- (∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (axis r):k1) *(coeffA r j s y*star (V (Fin.cons s j) y)))-I*∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1) *
             (coeffA r j s y*star (V (Fin.cons s j) y))):=by
      have hC (r:k3 n)(j:Fin m->k3 n)(s:k3 n):kf (λ y=>-((fderiv k0 (q0 t o) (x-y) (axis r):k1) *(coeffA r j s y*star (V (Fin.cons s j) y)))) volume:=(ha r j s (axis r)).neg
      have xd (r:k3 n)(j:Fin m->k3 n)(s:k3 n):kf (λ y=>((- (fderiv k0 (q0 t o) (x-y) (axis r):k1)-I*(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1)) *(coeffA r j s y*star (V (Fin.cons s j) y)))) volume:=((hC r j s).sub ((ha r j s (J n (axis r))).const_mul I)).congr (ko λ y=>by simp only[mD];ring)
      rw[pJ Finset.univ λ r _=>pK Finset.univ λ j _=> pK Finset.univ λ s _=>xd r j s];refine kn rfl λ r _=>?_
      rw[pJ Finset.univ λ j _=>pK Finset.univ λ s _=>xd r j s];refine kn rfl λ j _=>?_
      rw[pJ Finset.univ λ s _=>xd r j s];refine kn rfl λ s _=>?_
      rw[<- kT,<- kZ,<- kW (hC r j s) ((ha r j s (J n (axis r))).const_mul I)]
      exact kU (ko λ y=>by dsimp only;ring)
    rw[hx,mg,show star (2⁻¹:k1)=2⁻¹ by simp,mh]
    congr 1;refine kn rfl λ r _=>?_
    rw[mh];refine kn rfl λ j _=>?_
    rw[mh];refine kn rfl λ s _=>?_
    rw[mi,star_neg,mg,j3,jj,<- j3]
    have hc (w:k2 n):star (∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) w:k1) *(coeffA r j s y*V (Fin.cons s j) y)) =∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) w:k1) *
          (coeffA r j s y*star (V (Fin.cons s j) y)):=by
      rw[j3,<- px];refine kU (ko λ y=>?_)
      have hZ:(starRingEnd k1) (coeffA r j s y)=coeffA r j s y:=by
        dsimp only[coeffA];by_cases h5:y∈c.1.target
        . rw[kx h5];simp only[mr,j4,mu,mv,<- ja]
        . rw[kw h5,mo]
      dsimp only;rw[mr,mr,j4,hZ]
    rw[hc,hc];ring
   have hK:q2 t o Bf x =(2⁻¹:k1)*∑ r:k3 n,∑ j:Fin m->k3 n,∑ s:k3 n,(- (∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (axis r):k1)*(coeffA r j s y*V (Fin.cons s j) y)) +I*∫ y:k2 n,(fderiv k0 (q0 t o) (x-y) (J n (axis r)):k1) *
            (coeffA r j s y*V (Fin.cons s j) y)):=by
    rw[<- xw,<- xx];exact (hQ (q3 m a)).symm
   have hS:qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) x i =(2⁻¹:k1)*∑ r:k3 n,∑ j:Fin m->k3 n,∑ s:k3 n,(- fderiv k0 (λ z=>coeffA r j s z*q2 t o (V (Fin.cons s j)) z) x (axis r) +
          I*fderiv k0 (λ z=>coeffA r j s z*q2 t o (V (Fin.cons s j)) z) x (J n (axis r))):=by
    unfold qV;congr 1;refine kn rfl λ r _=>?_
    have hH:qZ h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) r i =ᶠ[nhds x]
        λ z=>∑ j:Fin m->k3 n,∑ s:k3 n,coeffA r j s z*q2 t o (V (Fin.cons s j)) z:=by
      filter_upwards [wH.mem_nhds hP] with z hz
      have xA:z∈c.1.target:=h9 (mb hz);unfold qZ;simp only[kB];refine kn rfl λ j _=>?_
      refine kn rfl λ s _=>?_
      have hG:qg s ((Wc z:k1)•q1 (λ l=>q2 t o (V l) z)) (axis∘j) =
          (Wc z:k1)*q2 t o (V (Fin.cons s j)) z:=by
        rw[vK,kq,jn]
        have xe:vecCons (axis s) (axis∘j)=axis∘Fin.cons s j:=by funext q;cases q using Fin.cases <;> rfl
        rw[xe,vY hi hh hq x7 hV]
      rw[hG];dsimp only[coeffA];rw[kx xA,hp z (mb hz),j8,w7];ring
    have hj (j:Fin m->k3 n)(s:k3 n):
        ka (λ z=>coeffA r j s z*q2 t o (V (Fin.cons s j)) z) x:=by
      have xk:k9 (λ z=>(Wc z:k1)*(sqrt (gram h z).det:k1)*(m.factorial:k1)⁻¹ *
          (∏ q:Fin m,((gram h z)⁻¹ (i q) (j q):k1))*((gram h z)⁻¹ r s:k1)) c.1.target:=by
        have x5:k9 (λ z=>(Wc z:k1)) c.1.target:=kb ((p0.comp_contDiffOn
             ((m7 (c:=-zF n (m+1))).mul (hf.smooth c))).congr λ z _=>by
             change exp (-(zF n (m+1)*f (c.1.symm z))) =exp ((-zF n (m+1))*f (c.1.symm z));rw[wb])
        have hT:=kb ((qI (qu c.1.open_target (hf.smooth c))).sqrt λ z hz=>(hf.pos c z hz).det_pos.ne');have hr (p q:k3 n):=kb (z8 c.1.open_target (hf.smooth c) (hf.pos c) p q);exact (((x5.mul hT).mul m7).mul (ze Finset.univ λ q _=>hr (i q) (j q))).mul (hr r s)
      have x0:ka (coeffA r j s) x:=by
        refine ((xk.contDiffAt (c.1.open_target.mem_nhds (h9 hxL₁))).congr_of_eventuallyEq ?_).differentiableAt (by decide)
        filter_upwards [wH.mem_nhds hP] with z hz
        dsimp only[coeffA];rw[kx (h9 (mb hz)),hp z (mb hz),j8,w7]
      exact x0.mul ((qP hi hh hq (x7 _)).differentiable (by decide) x)
    have hs (w:k2 n):fderiv k0 (qZ h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) r i) x w =∑ j:Fin m->k3 n,∑ s:k3 n,
          fderiv k0 (λ z=>coeffA r j s z*q2 t o (V (Fin.cons s j)) z) x w:=by
      rw[hH.fderiv_eq,fderiv_fun_sum λ j _=>DifferentiableAt.fun_sum λ s _=>hj j s];simp only[pO];refine kn rfl λ j _=>?_
      rw[fderiv_fun_sum λ s _=>hj j s];simp
    rw[hs (axis r),hs (J n (axis r))];simp only[kB,<- kG,<- kE]
   rw[hS,hK];simp only[<- wq,<- kF]
   congr 1;refine kn rfl λ r _=>kn rfl λ j _=>
    kn rfl λ s _=>by ring
 . rw[if_neg hxLδ];have xy:q2 t o Bf x=0:=kv λ hm=>hxLδ (zy hh hq hL (ko λ y hy=>kw hy _) hm)
   have xc:qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) x i=0:=by
    have xH:(λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) =ᶠ[nhds x] 0:=by
      filter_upwards [hX.isOpen_compl.mem_nhds hxLδ] with z hz
      have xF (l:Fin (m+1)->k3 n):q2 t o (V l) z=0:=kv λ hm=>hz (zy hh hq hL (x6 l) hm);rw[show (λ l=>q2 t o (V l) z)=0 from funext xF,zK,zf];rfl
    unfold qV
    have xB (r:k3 n):qZ h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) r i =ᶠ[nhds x] 0:=by filter_upwards [xH] with z hz;unfold qZ;simp [hz]
    have xr (r:k3 n):fderiv k0 (qZ h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 t o (V l) y)) r i) x=0:=by rw[(xB r).fderiv_eq];exact ma 0
    simp [xr]
   rw[xy,xc,w2]
end FriedrichsApprox
section GlobalApprox
open Filter Set MeasureTheory
open scoped ComplexConjugate
lemma q20{ι:Type}(s:Finset ι)(g:ι->k1):‖∑ i∈s,g i‖^2<=(s.card:k0)*∑ i∈s,‖g i‖^2:=by
 calc ‖∑ i∈s,g i‖^2
   ≤ (∑ i∈s,(1:k0)*‖g i‖)^2:=by
       refine jG (js _) ((jy s g).trans_eq ?_) 2
       exact kn rfl λ _ _=>(w7 _).symm
  _<=(∑ _∈s,(1:k0)^2)*∑ i∈s,‖g i‖^2:=kQ s _ _
  _=(s.card:k0)*∑ i∈s,‖g i‖^2:=by simp
lemma q1i(c a:k1):‖-c+I*a‖^2<=2*(‖c‖^2+‖a‖^2):=by
 have d:‖-c+I*a‖<=‖c‖+‖a‖:=(jw _ _).trans_eq (by rw[norm_neg,jt,ji,w7])
 have f:=jG (js _) d 2;nlinarith [jz (‖c‖-‖a‖)]
lemma q0Y{h:k2 n->k0}{m:ℕ}{u v:k5 n (m+1)}{x:k2 n}(a:u =ᶠ[nhds x] v):qV h m u x=qV h m v x:=by
 funext i;unfold qV;congr 1;refine kn rfl λ r _=>?_
 have c:qZ h m u r i =ᶠ[nhds x] qZ h m v r i:=a.mono λ y hy=>by unfold qZ;rw[hy]
 rw[c.fderiv_eq]
variable {Y:Type}[MetricSpace Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y][MeasurableSpace Y][BorelSpace Y]{f:Y->k0}{E:Type}[NormedAddCommGroup E][InnerProductSpace k1 E]
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma q3c(hf:q5 n f)(W:zW Y)(c:k4 n Y){L:Set (k2 n)}(hL:kk L)(t:L⊆c.1.target)(m:ℕ)(o:(Fin m->k3 n)->k2 n->k1)(v:∀ l,kf (o l) volume)(p:∀ l,kf (λ x=>‖o l x‖^2) volume)(i:Fin m->k3 n):
  let Bf (y:k2 n):k1:=L.indicator (λ y=>(W.w (c.1.symm y):k1)*(sqrt (gram (f∘c.1.symm) y).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram (f∘c.1.symm) y)⁻¹ (i q) (l q):k1))*o l y) y
  kf (λ y=>‖Bf y‖^2) volume/\kf Bf volume:=by
 intro Bf;let fac (l:Fin m->k3 n) (y:k2 n):k1:=(W.w (c.1.symm y):k1)*(sqrt (gram (f∘c.1.symm) y).det:k1)*(m.factorial:k1)⁻¹ *∏ q:Fin m,((gram (f∘c.1.symm) y)⁻¹ (i q) (l q):k1);have d (l:Fin m->k3 n):kj (fac l) L:=(((kc (W.cont.comp_continuousOn (c.1.continuousOn_symm.mono t))).mul (kc ((qI (qu c.1.open_target (hf.smooth c))).continuousOn.mono t).sqrt)).mul m4).mul (pL Finset.univ λ q _=> kc ((z8 c.1.open_target (hf.smooth c) (hf.pos c) (i q) (l q)).continuousOn.mono t))
 have r (l:Fin m->k3 n):∃ M ≥ 0,∀ y∈L,‖fac l y‖<=M:=by obtain ⟨M,hM⟩:=hL.exists_bound_of_continuousOn (d l);exact ⟨max M 0,jJ _ _,λ y hy=>(hM y hy).trans (jI _ _)⟩
 choose Mf hMf_nn hMf using r
 have a:kh Bf volume:=by
  have heq:Bf=λ y=>∑ l:Fin m->k3 n,L.indicator (fac l) y*o l y:=by
    funext y;dsimp only[Bf,fac];by_cases hy:y∈L
    . rw[kx hy,kB]
      refine kn rfl λ l _=>by rw[kx hy];ring
    . rw[kw hy];symm
      exact kI λ l _=>by rw[kw hy,w9]
  rw[heq];exact wW Finset.univ λ l _=> ((m0 hL.measurableSet).mpr ((d l).aestronglyMeasurable hL.measurableSet)).mul (v l).aestronglyMeasurable
 have h:(0:k0)<=(card (Fin m->k3 n):k0):=Nat.cast_nonneg _
 have h0:kf (λ y=>‖Bf y‖^2) volume:=by
  refine ((pK Finset.univ λ l _=>(p l).const_mul (Mf l ^ 2)).const_mul (card (Fin m->k3 n):k0)).mono' (a.norm.pow 2) (ko λ y=>?_)
  rw[jQ,jR (jz _)];by_cases hy:y∈L
  . have heq:Bf y=∑ l:Fin m->k3 n,fac l y*o l y:=by
      dsimp only[Bf,fac];rw[kx hy,kB]
      exact kn rfl λ l _=>by ring
    rw[heq];refine (q20 Finset.univ _).trans ?_
    rw[kN];refine kA (kK λ l _=>?_) h
    rw[jt,jA];exact kz (jG (js _) (hMf l y hy) 2) (jz _)
  . dsimp only[Bf];rw[kw hy,ju,pg jP];exact jB h (kL λ l _=>jB (jz _) (jz _))
 exact ⟨h0,q04 hL a h0 (ko λ y hy=>kw hy _)⟩
omit [IsManifold 𝓘(ℂ, Model n) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
lemma q2e(hf:q5 n f)(W:zW Y)(c:k4 n Y){d:Set (k2 n)}(t:kk d)(a:d⊆c.1.target)(m:ℕ):∃ MD:k0,0 < MD/\∀ x∈d,∀ u:(Fin m->k3 n)->k1,(∑ l:Fin m->k3 n,‖((W.w (c.1.symm x):k1)⁻¹•qW (gram (f∘c.1.symm) x) u) (axis∘l)‖^2)<=MD*∑ i:Fin m->k3 n,‖u i‖^2:=by
 let h:=f∘c.1.symm;let Wc (x:k2 n):k0:=W.w (c.1.symm x);let Dcoeff (l i:Fin m->k3 n) (x:k2 n):k1:=(Wc x:k1)⁻¹*((sqrt (gram h x).det:k1)⁻¹*(m.factorial:k1))*(m.factorial:k1)⁻¹ *∑ p:Fin m->k3 n,(∏ q:Fin m,(gram h x (p q) (i q):k1))*qA m p (axis∘l)
 have o (l i:Fin m->k3 n):kj (Dcoeff l i) d:=by have hW:=(kc (W.cont.comp_continuousOn (c.1.continuousOn_symm.mono a))).inv₀ λ x _=> je.mpr (W.pos _).ne';have h0:=(kc ((qI (qu c.1.open_target (hf.smooth c))).continuousOn.mono a).sqrt).inv₀ λ x hx=>je.mpr (jT.mpr (hf.pos c x (a hx)).det_pos).ne';exact ((hW.mul (h0.mul m4)).mul m4).mul (pI Finset.univ λ p _=> (pL Finset.univ λ q _=> kc ((qu c.1.open_target (hf.smooth c) (p q) (i q)).continuousOn.mono a)).mul m4)
 have v (l i:Fin m->k3 n):∃ M ≥ 0,∀ x∈d,‖Dcoeff l i x‖<=M:=by obtain ⟨M,hM⟩:=t.exists_bound_of_continuousOn (o l i);exact ⟨max M 0,jJ _ _,λ x hx=>(hM x hx).trans (jI _ _)⟩
 choose y hMd_nn hMd using v;let MD:k0:=(∑ l:Fin m->k3 n,∑ i:Fin m->k3 n,(y l i)^2)+1
 refine ⟨MD,by positivity,λ x hx u=>?_⟩
 have r (l:Fin m->k3 n):‖((Wc x:k1)⁻¹•qW (gram h x) u) (axis∘l)‖^2 ≤
    (∑ i:Fin m->k3 n,(y l i)^2)*∑ i:Fin m->k3 n,‖u i‖^2:=by
  have heq:((Wc x:k1)⁻¹•qW (gram h x) u) (axis∘l) =
    ∑ i:Fin m->k3 n,Dcoeff l i x*u i:=by
   unfold qW q1 Dcoeff;simp only[kq,jn,qq,kB,kC];rw[kH];refine kn rfl λ i _=>?_
   refine kn rfl λ p _=>by ring
  rw[heq]
  calc ‖∑ i:Fin m->k3 n,Dcoeff l i x*u i‖^2
    ≤ (∑ i:Fin m->k3 n,y l i*‖u i‖)^2:=by
        refine jG (js _) ((jy _ _).trans (kK λ i _=>?_)) 2
        rw[jt];exact kz (hMd l i x hx) (js _)
   _<=(∑ i:Fin m->k3 n,(y l i)^2)*∑ i:Fin m->k3 n,‖u i‖^2:=kQ Finset.univ _ _
 calc (∑ l:Fin m->k3 n,‖((Wc x:k1)⁻¹•qW (gram h x) u) (axis∘l)‖^2)
   ≤ ∑ l:Fin m->k3 n,(∑ i:Fin m->k3 n,(y l i)^2)*∑ i:Fin m->k3 n,‖u i‖^2:=kK λ l _=>r l
  _=(∑ l:Fin m->k3 n,∑ i:Fin m->k3 n,(y l i)^2)*∑ i:Fin m->k3 n,‖u i‖^2:=(kC _ _ _).symm
  _<=MD*∑ i:Fin m->k3 n,‖u i‖^2:=kz (by dsimp[MD];linarith only) (kL λ _ _=>jz _)
lemma q1R(hf:q5 n f)(k:ℕ){B:k0}(hb:∀ y,|f y|<=B)(H:q7 hf (qd hf k hb) E)(c:k4 n Y){t:Set Y}(hi:kk t)(h6:t⊆c.1.source){o:Set (k2 n)}{h0:k0}(hB:0 < h0)(h4:kk o)(p:o⊆c.1.target)(hg:∀ y∈c.1 '' t,closedBall y (2*h0)⊆interior o){ρ:k2 n->k0}(h9:ContDiff k0 ∞ ρ)(h3:tsupport ρ⊆ball (0:k2 n) 1){v fQ:E}{V:(Fin k->k3 n)->k2 n->k1}{FQ:(Fin (k+1)->k3 n)->k2 n->k1}{CV hI:k0}(hw:∀ i,kf (V i) volume)(hv:∀ i,∀ᵐ x ∂volume,x∉c.1 '' t->V i x=0)(h5:∀ᵐ x ∂volume,∀ i,q1 (λ l=>V l x) (axis∘i)=V i x)(hz:∀ a:qH n k Y,qj a.1 c.1.source->inner k1 (H.embed (q3 k a)) v =∫ x in c.1.target,((qd hf k hb).w (c.1.symm x):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>V l z)) (a.1 c) x/(k.factorial:k1))(hN:∀ a:qH n k Y,qj a.1 (c.1.symm '' o)->‖H.embed (q3 k a)-v‖^2<=CV*∑ i:Fin k->k3 n,∫ x:k2 n,‖c.1.target.indicator (λ y=>a.1 c y (axis∘i)) x-V i x‖^2)(hD:∀ j,∀ᵐ x ∂volume,x∉c.1 '' t->FQ j x=0)(hj:∀ᵐ x ∂volume,∀ j,q1 (λ l=>FQ l x) (axis∘j)=FQ j x)(hs:∀ b:qH n (k+1) Y,qj b.1 c.1.source->inner k1 (H.embed (q3 (k+1) b)) fQ =∫ x in c.1.target,((qd hf k hb).w (c.1.symm x):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>FQ l z)) (b.1 c) x/((k+1).factorial:k1))(hE:∀ b:qH n (k+1) Y,qj b.1 (c.1.symm '' o)->‖H.embed (q3 (k+1) b)-fQ‖^2<=hI*∑ j:Fin (k+1)->k3 n,∫ x:k2 n,‖c.1.target.indicator (λ y=>b.1 c y (axis∘j)) x-FQ j x‖^2)(hp:∀ w:qx n Y,inner k1 (H.embed ((qB hf k (q9 hf)).Qstar w)) v =inner k1 (H.embed w) fQ)(δ:k0)(ha:0 < δ)(hu:δ<=h0):∃ w:qH n k Y,qj w.1 (c.1.symm '' o)/\(∀ x∈c.1.target,w.1 c x=q1 (λ i=>q2 ρ δ (V i) x))/\‖H.embed (q3 k w)-v‖^2<=CV*∑ i:Fin k->k3 n,∫ x:k2 n,‖q2 ρ δ (V i) x-V i x‖^2/\‖H.embed ((qB hf k (q9 hf)).Q (q3 k w))-fQ‖^2<=hI*∑ j:Fin (k+1)->k3 n,∫ x:k2 n,‖q2 ρ δ (FQ j) x-FQ j x‖^2:=by
 let L:=c.1 '' t;have hL:kk L:=hi.image_of_continuousOn (c.1.continuousOn.mono h6);let hl:Set Y:=c.1.symm '' o;have hA:kk hl:=h4.image_of_continuousOn (c.1.continuousOn_symm.mono p);let hk:k5 n k:=λ x=>q1 (λ i=>q2 ρ δ (V i) x);have hr:ContDiff k0 ∞ hk:=(m5 (c:=(k.factorial:k1)⁻¹)).smul (ContDiff.sum λ i _=> (qP h9 h3 ha (hw i)).smul (m5 (c:=qA k i)))
 have r:{x:k2 n | ∃ y∈L,dist x y<=δ}⊆o:=λ x ⟨y,hy,hd⟩=> mb (hg y hy (mK.mpr (by linarith)))
 have h:tsupport hk⊆o:=by
  refine jm (λ x hx=>?_) h4.isClosed
  by_contra hn;apply hx;dsimp only[hk];have hK (i:Fin k->k3 n):q2 ρ δ (V i) x=0:=kv λ hm=>hn (r (zy h3 ha hL (hv i) hm));rw[show (λ i=>q2 ρ δ (V i) x)=0 from funext hK,zK]
 have hh:ki hk:=h4.of_isClosed_subset (ky _) h;obtain ⟨w,hc,he⟩:=q0b c hr hh (h.trans p);have q:qj w.1 hl:=λ d x hx hn=> hc d x hx λ hm=>hn (wU h hm);have h7:qj (za n k Y w).1 hl:=vr hA.isClosed q;have h1:=hN w q
 have hG (i:Fin k->k3 n):(λ x:k2 n=>c.1.target.indicator (λ y=>w.1 c y (axis∘i)) x) =
    λ x=>q2 ρ δ (V i) x:=by
  funext x;by_cases hxU:x∈c.1.target
  . rw[kx hxU,he x hxU];exact vY h9 h3 ha hw h5 x i
  . rw[kw hxU]
    symm;exact kv λ hm=>
      hxU (p (r (zy h3 ha hL (hv i) hm)))
 have h2:=hE (za n k Y w) h7
 have hF (j:Fin (k+1)->k3 n):(λ x:k2 n=>c.1.target.indicator (λ y=>(za n k Y w).1 c y (axis∘j)) x) =
      λ x=>q2 ρ δ (FQ j) x:=by
  funext x
  have hM:c.1.target.indicator (λ y=>(za n k Y w).1 c y (axis∘j)) x =
      c.1.target.indicator (λ y=>qJ hk y (axis∘j)) x:=by
    by_cases hxU:x∈c.1.target
    . rw[kx hxU,kx hxU];change zr w.1 c x (axis∘j)=_;rw[qQ _ _ hxU,zv (wV (c.1.open_target.mem_nhds hxU) he)]
    . rw[kw hxU,kw hxU]
  rw[hM];exact q2G hf k hb H c hi h6 hB p hg h9 h3 ha hu hw hv h5 hz hD hj hs hp x j
 simp_rw[hG] at h1;simp_rw[hF] at h2;refine ⟨w,q,he,h1,?_⟩
 change ‖H.embed (z0 n Y (q3 k w))-fQ‖^2<=_;rwa[zb]
lemma q0Q(hf:q5 n f)(m:ℕ){B:k0}(hb:∀ y,|f y|<=B)(H:q7 hf (qd hf (m+1) hb) E)(c:k4 n Y){hg:Set Y}(hV:kk hg)(hv:hg⊆c.1.source){t:Set (k2 n)}{hH:k0}(hp:kk t)(x6:c.1 '' hg⊆interior t)(h6:t⊆c.1.target)(xf:∀ y∈c.1 '' hg,closedBall y (2*hH)⊆interior t){hl:k2 n->k0}(x9:∀ x∈t,hl x=1){ρ:k2 n->k0}(hJ:ContDiff k0 ∞ ρ)(hI:tsupport ρ⊆ball (0:k2 n) 1)(xa:∀ x,0<=ρ x)(xn:(∫ x:k2 n,ρ x)=1){v fQs:E}{V:(Fin (m+1)->k3 n)->k2 n->k1}{h8:(Fin m->k3 n)->k2 n->k1}(xq:∀ i,kf (V i) volume)(xy:∀ i,∀ᵐ x ∂volume,x∉c.1 '' hg->V i x=0)(x5:∀ᵐ x ∂volume,∀ i,q1 (λ l=>V l x) (axis∘i)=V i x)(xh:∀ a:qH n (m+1) Y,qj a.1 c.1.source->inner k1 (H.embed (q3 (m+1) a)) v =∫ x in c.1.target,((qd hf (m+1) hb).w (c.1.symm x):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>V l z)) (a.1 c) x/((m+1).factorial:k1))(hY:∀ i,kf (h8 i) volume)(hM:∀ i,kf (λ x=>‖h8 i x‖^2) volume)(hX:∀ i,∀ᵐ x ∂volume,x∉c.1 '' hg->h8 i x=0)(hu:∀ᵐ x ∂volume,∀ i,q1 (λ l=>h8 l x) (axis∘i)=h8 i x)(hZ:∀ b:qH n m Y,qj b.1 c.1.source->inner k1 (H.embed (q3 m b)) fQs =∫ x in c.1.target,((qd hf (m+1) hb).w (c.1.symm x):k1) *pairing (f∘c.1.symm) (λ z=>q1 (λ l=>h8 l z)) (b.1 c) x/(m.factorial:k1))(hR:∀ w:qx n Y,inner k1 (H.embed ((qB hf (m+1) (q9 hf)).Q w)) v =inner k1 (H.embed w) fQs){hk MD:k0}(hq:0 < hk)(ho:0 < MD)(xk:∀ a:qH n m Y,qj a.1 (c.1.symm '' t)->‖H.embed (q3 m a)-fQs‖^2<=hk*∑ l:Fin m->k3 n,∫ x:k2 n,‖c.1.target.indicator (λ y=>a.1 c y (axis∘l)) x-h8 l x‖^2)(xz:∀ x∈t,∀ u:(Fin m->k3 n)->k1,(∑ l:Fin m->k3 n,‖(((qd hf (m+1) hb).w (c.1.symm x):k1)⁻¹•qW (gram (f∘c.1.symm) x) u) (axis∘l)‖^2)<=MD*∑ i:Fin m->k3 n,‖u i‖^2){δ η:k0}(x1:0 < δ)(hP:δ<=hH)(xt:0 < η){w:qH n (m+1) Y}(hS:qj w.1 (c.1.symm '' t))(xo:∀ x∈c.1.target,w.1 c x=q1 (λ i=>q2 ρ δ (V i) x))(xl:∀ i:Fin m->k3 n,(∫ x:k2 n,‖q2 ρ δ (λ y=>(c.1 '' hg).indicator (λ y=> ((qd hf (m+1) hb).w (c.1.symm y):k1)*(sqrt (gram (f∘c.1.symm) y).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram (f∘c.1.symm) y)⁻¹ (i q) (l q):k1))*h8 l y) y) x-(c.1 '' hg).indicator (λ y=> ((qd hf (m+1) hb).w (c.1.symm y):k1)*(sqrt (gram (f∘c.1.symm) y).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram (f∘c.1.symm) y)⁻¹ (i q) (l q):k1))*h8 l y) x‖^2)<=η^2/(4*hk*MD*((card (Fin m->k3 n):k0)+1)))(hG:∀(i:Fin m->k3 n) (p:k3 n × (Fin m->k3 n) × k3 n),
    let coeffA (x:k2 n):k1:=c.1.target.indicator (λ y=>
      (hl y:k1)*((qd hf (m+1) hb).w (c.1.symm y):k1) *(sqrt (gram (f∘c.1.symm) y).det:k1)*(m.factorial:k1)⁻¹ *(∏ q:Fin m,((gram (f∘c.1.symm) y)⁻¹ (i q) (p.2.1 q):k1)) *((gram (f∘c.1.symm) y)⁻¹ p.1 p.2.2:k1)) x
    kf (λ x:k2 n=>‖fderiv k0 (λ z=>coeffA z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (axis p.1)-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (axis p.1):k1) *(coeffA y*V (Fin.cons p.2.2 p.2.1) y)‖^2) volume ∧
    (∫ x:k2 n,‖fderiv k0 (λ z=>coeffA z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (axis p.1)-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (axis p.1):k1) *(coeffA y*V (Fin.cons p.2.2 p.2.1) y)‖^2) ≤
      (η^2/(4*hk*MD*((card (Fin m->k3 n):k0)+1))) /(2*((card (k3 n × (Fin m->k3 n) × k3 n):k0)+1)^2))
  (hF:∀(i:Fin m->k3 n) (p:k3 n × (Fin m->k3 n) × k3 n),
    let coeffA (x:k2 n):k1:=c.1.target.indicator (λ y=>
      (hl y:k1)*((qd hf (m+1) hb).w (c.1.symm y):k1) *(sqrt (gram (f∘c.1.symm) y).det:k1)*(m.factorial:k1)⁻¹ *(∏ q:Fin m,((gram (f∘c.1.symm) y)⁻¹ (i q) (p.2.1 q):k1)) *((gram (f∘c.1.symm) y)⁻¹ p.1 p.2.2:k1)) x
    kf (λ x:k2 n=>‖fderiv k0 (λ z=>coeffA z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (J n (axis p.1))-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (J n (axis p.1)):k1) *(coeffA y*V (Fin.cons p.2.2 p.2.1) y)‖^2) volume ∧
    (∫ x:k2 n,‖fderiv k0 (λ z=>coeffA z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (J n (axis p.1))-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (J n (axis p.1)):k1) *(coeffA y*V (Fin.cons p.2.2 p.2.1) y)‖^2) ≤
      (η^2/(4*hk*MD*((card (Fin m->k3 n):k0)+1))) /(2*((card (k3 n × (Fin m->k3 n) × k3 n):k0)+1)^2)) :
  ‖H.embed ((qB hf (m+1) (q9 hf)).Qstar (q3 (m+1) w))-fQs‖<=η:=by
 let W:=qd hf (m+1) hb;let L:=c.1 '' hg;have hL:kk L:=hV.image_of_continuousOn (c.1.continuousOn.mono hv);have xA:L⊆c.1.target:=mO.mpr λ _ hy=>c.1.map_source (hv hy);let hA:Set Y:=c.1.symm '' t;have xi:kk hA:=hp.image_of_continuousOn (c.1.continuousOn_symm.mono h6);let h:=f∘c.1.symm;let Wc:k2 n->k0:=λ y=>W.w (c.1.symm y);have hU (y:k2 n):0 < Wc y:=W.pos _
 have xg:k9 Wc c.1.target:=(p0.comp_contDiffOn
    ((m7 (c:=-zF n (m+1))).mul (hf.smooth c))).congr λ y _=>by
    change exp (-(zF n (m+1)*f (c.1.symm y))) =exp ((-zF n (m+1))*f (c.1.symm y));rw[wb]
 let coeffA (r:k3 n)(i j:Fin m->k3 n)(s:k3 n)(x:k2 n):k1:=c.1.target.indicator (λ y=>(hl y:k1)*(Wc y:k1)*(sqrt (gram h y).det:k1) *(m.factorial:k1)⁻¹*(∏ q:Fin m,((gram h y)⁻¹ (i q) (j q):k1))*((gram h y)⁻¹ r s:k1)) x;let Bf (i:Fin m->k3 n) (y:k2 n):k1:=L.indicator (λ y=>(Wc y:k1)*(sqrt (gram h y).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h y)⁻¹ (i q) (l q):k1))*h8 l y) y;have hc (i:Fin m->k3 n):kf (λ y=>‖Bf i y‖^2) volume/\kf (Bf i) volume:=q3c hf W c hL xA m h8 hY hM i;let Nm:k0:=(card (Fin m->k3 n):k0)+1;let Ntot:k0:=(card (k3 n × (Fin m->k3 n) × k3 n):k0)+1;let o:k0:=η^2/(4*hk*MD*Nm);let h7:k0:=o/(2*Ntot^2);apply wy _ xt.le
 let s:=zF n (m+1)
 let qw:qH n m Y:=qn (qv hf s) m
  (qC hf m (qn (qv hf (-s)) (m+1) w))
 have x3:(qB hf (m+1) (q9 hf)).Qstar (q3 (m+1) w)=q3 m qw:=q1a hf (m+1) m w
 have hi:qj qw.1 hA:=by
  have h1:qj (qn (qv hf (-s)) (m+1) w).1 hA:=λ d x hx hn=>by change _•w.1 d x=0;rw[hS d x hx hn];exact zf _
  have h2:=q1b hf m xi.isClosed h1;intro d x hx hn;change _•(qC hf m _).1 d x=0;rw[h2 d x hx hn];exact zf _
 rw[x3];refine (xk qw hi).trans ?_
 have xb (x:k2 n)(hx:x∈c.1.target):qw.1 c x=(Wc x:k1)⁻¹•qW (gram h x)
      (qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x):=by
  change (exp (s*h x):k1)•(qC hf m (qn (qv hf (-s)) (m+1) w)).1 c x=_;rw[q0F hf m _ c hx,<- ve c.1.open_target (hf.smooth c) (hf.pos c) ((qn (qv hf (-s)) (m+1) w).property.2.1 c) hx]
  have xw:(qn (qv hf (-s)) (m+1) w).1 c =ᶠ[nhds x]
      λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y):=by
    filter_upwards [c.1.open_target.mem_nhds hx] with y hy
    change (exp (-s*h y):k1)•w.1 c y=(exp (-(s*h y)):k1)•_;rw[xo y hy,wb]
  unfold qN;rw[q0Y xw];congr 1;dsimp only[Wc,W,qd,s];rw[<- jc,Real.exp_neg,inv_inv];rfl
 have hC:∀ᵐ x ∂volume,(∑ l:Fin m->k3 n,‖c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x-h8 l x‖^2)<=MD*∑ i:Fin m->k3 n,t.indicator (λ x=>
        ‖qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x‖^2) x:=by
  filter_upwards [hu,mP.mpr hX] with x hx_alt hx_s
  by_cases hxL₁:x∈t
  . have hh:x∈c.1.target:=h6 hxL₁
    have hW:q1 (λ l=>h8 l x)=(Wc x:k1)⁻¹•qW (gram h x) (λ i=>Bf i x):=by
      by_cases hQ:x∈L
      . have x7:(λ i=>Bf i x)=λ i=>(Wc x:k1)*(sqrt (gram h x).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h x)⁻¹ (i q) (l q):k1))*h8 l x:=funext λ i=>kx hQ _;rw[x7,q30 (hf.pos c x hh) m (hU x)]
      . have xs:(λ i=>Bf i x)=0:=funext λ i=>kw hQ _
        rw[xs,q1l,zf,
          show (λ l=>h8 l x)=0 from funext λ l=>hx_s l hQ,zK]
    have xe (l:Fin m->k3 n):c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x-h8 l x =((Wc x:k1)⁻¹•qW (gram h x) (λ i=> qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x))
           (axis∘l):=by
      rw[kx hh,xb x hh,<- hx_alt l,hW,<- kr,q3B,q48]
    simp_rw[xe,kx hxL₁];exact xz x hxL₁ _
  . have hQ:x∉L:=λ hm=>hxL₁ (mb (x6 hm))
    have h0:∑ l:Fin m->k3 n,‖c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x-h8 l x‖^2=0:=by
      refine kI λ l _=>?_
      rw[hx_s l hQ,w3];by_cases hh:x∈c.1.target
      . rw[kx hh]
        have xc:c.1.symm x∉hA:=λ hm=>hxL₁ (by
          obtain ⟨z,hz,he⟩:=hm;have:=mw c.1 he
          rw[c.1.right_inv (h6 hz),c.1.right_inv hh] at this;rwa[<- this])
        rw[hi c x hh xc];simp
      . rw[kw hh];simp
    rw[h0]
    exact jB ho.le (kL λ i _=>by rw[kw hxL₁])
 have hj (i:Fin m->k3 n):kf (t.indicator (λ x=> ‖qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x‖^2)) volume/\(∫ x:k2 n,t.indicator (λ x=> ‖qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x‖^2) x) ≤
      4*o:=by
  let G (x:k2 n):k1:=qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-q2 ρ δ (Bf i) x
  have hO (x:k2 n)(hx:x∈t):‖G x‖^2<=Ntot*∑ p:k3 n × (Fin m->k3 n) × k3 n,(‖fderiv k0 (λ z=>coeffA p.1 i p.2.1 p.2.2 z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (axis p.1)-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (axis p.1):k1) *(coeffA p.1 i p.2.1 p.2.2 y*V (Fin.cons p.2.2 p.2.1) y)‖^2 +‖fderiv k0 (λ z=>coeffA p.1 i p.2.1 p.2.2 z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (J n (axis p.1))-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (J n (axis p.1)):k1) *
            (coeffA p.1 i p.2.1 p.2.2 y*V (Fin.cons p.2.2 p.2.1) y)‖^2):=by
    have heq:=q2q hf m hb H c hV hv h6 xf x9 hJ hI x1 hP xq xy x5 xh hX hu hZ hR x i hx;dsimp only at heq
    by_cases hxLδ:x∈{z:k2 n | ∃ y∈L,dist z y<=δ}
    . rw[if_pos hxLδ] at heq
      have xj:G x=(2⁻¹:k1)*∑ p:k3 n × (Fin m->k3 n) × k3 n,(-(fderiv k0 (λ z=>coeffA p.1 i p.2.1 p.2.2 z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (axis p.1)-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (axis p.1):k1) *(coeffA p.1 i p.2.1 p.2.2 y*V (Fin.cons p.2.2 p.2.1) y)) +Complex.I*(fderiv k0 (λ z=>coeffA p.1 i p.2.1 p.2.2 z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (J n (axis p.1))-∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (J n (axis p.1)):k1) *
             (coeffA p.1 i p.2.1 p.2.2 y*V (Fin.cons p.2.2 p.2.1) y))):=by
        rw[show G x=_ from heq];congr 1;symm;rw[kS];refine kn rfl λ r _=>kS _
      rw[xj,jt,jA,show ‖(2⁻¹:k1)‖^2=4⁻¹ by norm_num]
      refine (kA (q20 Finset.univ _) (by norm_num)).trans ?_
      rw[kN,<- mZ]
      calc 4⁻¹*(card (k3 n × (Fin m->k3 n) × k3 n):k0)*∑ p,_
          ≤ 4⁻¹*(card (k3 n × (Fin m->k3 n) × k3 n):k0) *∑ p,2*_:=kA (kK λ p _=>q1i _ _) (by positivity)
        _=(2⁻¹*(card (k3 n × (Fin m->k3 n) × k3 n):k0))*∑ p,_:=by rw[<- kB];ring
        _<=Ntot*∑ p,_:=kz (by dsimp[Ntot];linarith only[])
           (kL λ _ _=>by positivity)
    . rw[if_neg hxLδ] at heq;rw[show G x=0 from heq,ju,pg jP]
      exact jB (by positivity) (kL λ _ _=>by positivity)
  have hd:kf (λ x:k2 n=>‖q2 ρ δ (Bf i) x-Bf i x‖^2) volume:=by
    have xv:=(vh hJ hI xa xn x1 (hc i).2 (hc i).1).1
    refine ((xv.add (hc i).1).const_mul 2).mono' (((qP hJ hI x1 (hc i).2).continuous.aestronglyMeasurable.sub (hc i).2.aestronglyMeasurable).norm.pow 2)
      (ko λ x=>by rw[jQ,jR (jz _)];simp only[mC,wp];exact q16 _ _)
  let Cterm (p:k3 n × (Fin m->k3 n) × k3 n)(x:k2 n):k0:=‖fderiv k0 (λ z=>coeffA p.1 i p.2.1 p.2.2 z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (axis p.1) -
        ∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (axis p.1):k1) *(coeffA p.1 i p.2.1 p.2.2 y*V (Fin.cons p.2.2 p.2.1) y)‖^2 +
    ‖fderiv k0 (λ z=>coeffA p.1 i p.2.1 p.2.2 z*q2 ρ δ (V (Fin.cons p.2.2 p.2.1)) z) x (J n (axis p.1)) -
        ∫ y:k2 n,(fderiv k0 (q0 ρ δ) (x-y) (J n (axis p.1)):k1) *(coeffA p.1 i p.2.1 p.2.2 y*V (Fin.cons p.2.2 p.2.1) y)‖^2
  have ha (p:k3 n × (Fin m->k3 n) × k3 n):kf (Cterm p) volume:=(hG i p).1.add (hF i p).1;let dom (x:k2 n):k0:=2*(Ntot*∑ p:k3 n × (Fin m->k3 n) × k3 n,Cterm p x) +2*‖q2 ρ δ (Bf i) x-Bf i x‖^2;have hs:kf dom volume:=(((pK Finset.univ λ p _=>ha p).const_mul Ntot).const_mul 2).add (hd.const_mul 2)
  have hE:kj (λ x=>qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i) t:=by
    have x4:k9 (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) c.1.target:=(kb xg).smul (((m5 (c:=((m+1).factorial:k1)⁻¹)).smul (ContDiff.sum λ l _=> (qP hJ hI x1 (xq l)).smul (m5 (c:=qA (m+1) l)))).contDiffOn);refine (m4.mul (pI Finset.univ λ r _=>?_)).mono h6
    have ht:=((jX c.1.open_target).mp (vn c.1.open_target (hf.smooth c) (hf.pos c) x4 r i)).2.continuousOn;exact (ht.clm_apply m4).neg.add (m4.mul (ht.clm_apply m4))
  have hD:kh (t.indicator (λ x=> ‖qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x‖^2)) volume:=(m0 hp.measurableSet).mpr (((hE.aestronglyMeasurable hp.measurableSet).sub (hc i).2.aestronglyMeasurable.restrict).norm.pow 2)
  have hw (x:k2 n):
      t.indicator (λ x=>‖qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x‖^2) x<=dom x:=by
    by_cases hx:x∈t
    . rw[kx hx]
      have h1:qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x =G x+(q2 ρ δ (Bf i) x-Bf i x):=by dsimp[G];ring
      rw[h1];have h2:=q21 (G x) (q2 ρ δ (Bf i) x-Bf i x);have h3:‖G x‖^2<=Ntot*∑ p,Cterm p x:=hO x hx;dsimp only[dom];linarith only[h2,h3]
    . rw[kw hx];dsimp only[dom]
      exact jD (jB jN (jB (by positivity)
        (kL λ _ _=>by dsimp[Cterm];positivity))) (by positivity)
  have hr:kf (t.indicator (λ x=> ‖qV h m (λ y=>(Wc y:k1)•q1 (λ l=>q2 ρ δ (V l) y)) x i-Bf i x‖^2)) volume:=
    hs.mono' hD (ko λ x=>by rw[jQ,jR (Set.indicator_nonneg (λ _ _=>jz _) x)];exact hw x)
  refine ⟨hr,(kX hr hs hw).trans ?_⟩
  dsimp only[dom];rw[kV (((pK Finset.univ λ p _=>ha p).const_mul Ntot).const_mul 2) (hd.const_mul 2),kT,kT,kT,pJ Finset.univ λ p _=>ha p]
  have x2:(∑ p:k3 n × (Fin m->k3 n) × k3 n,∫ x:k2 n,Cterm p x)<=Ntot*(2*h7):=by
    calc _<=∑ _:k3 n × (Fin m->k3 n) × k3 n,(2*h7):=by
          refine kK λ p _=>?_
          dsimp only[Cterm];rw[kV (hG i p).1 (hF i p).1];linarith only[(hG i p).2,(hF i p).2]
      _=(card (k3 n × (Fin m->k3 n) × k3 n):k0)*(2*h7):=by rw[kO,kN,mR]
      _<=Ntot*(2*h7):=kz (by dsimp[Ntot];linarith only[]) (by positivity)
  have xr:2*(Ntot*(Ntot*(2*h7)))=2*o:=by dsimp only[h7];field_simp [show Ntot≠0 by positivity]
  have h1:2*(Ntot*∑ p,∫ x,Cterm p x)<=2*o:=by
    rw[<- xr]
    exact kA (kA x2 (by positivity)) jN
  have h2:(∫ x:k2 n,‖q2 ρ δ (Bf i) x-Bf i x‖^2)<=o:=xl i;linarith only[h1,h2]
 have hK (l:Fin m->k3 n):
    kf (λ x:k2 n=>‖c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x-h8 l x‖^2) volume:=by
  have h1:kf (λ x=>‖c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x‖^2) volume:=by
    have heq:(λ x=>‖c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x‖^2) =
        t.indicator (λ y=>‖qw.1 c y (axis∘l)‖^2):=by
      funext x;by_cases hxL₁:x∈t
      . rw[kx hxL₁,kx (h6 hxL₁)]
      . rw[kw hxL₁];by_cases hh:x∈c.1.target
        . rw[kx hh]
          have xc:c.1.symm x∉hA:=λ hm=>hxL₁ (by
           obtain ⟨z,hz,he⟩:=hm;have:=mw c.1 he
           rw[c.1.right_inv (h6 hz),c.1.right_inv hh] at this;rwa[<- this])
          rw[hi c x hh xc];simp
        . rw[kw hh];simp
    rw[heq];exact ((((k8 k0 (k2 n) k1 (axis∘l)).continuous.comp_continuousOn (qw.property.2.1 c).continuousOn).mono h6).norm.pow 2 |>.integrableOn_compact hp).integrable_indicator hp.measurableSet
  have xd:kh (λ x=>c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x) volume:=(m0 c.1.open_target.measurableSet).mpr (((k8 k0 (k2 n) k1 (axis∘l)).continuous.comp_continuousOn (qw.property.2.1 c).continuousOn).aestronglyMeasurable c.1.open_target.measurableSet)
  refine ((h1.add (hM l)).const_mul 2).mono'
    ((xd.sub (hY l).aestronglyMeasurable).norm.pow 2) (ko λ x=>by rw[jQ,jR (jz _)];simp only[mC,wp];exact q16 _ _)
 have hT:(∑ l:Fin m->k3 n,∫ x:k2 n,‖c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x-h8 l x‖^2) ≤
    MD*(Nm*(4*o)):=by
  rw[<- pJ Finset.univ λ l _=>hK l];refine (integral_mono_ae (pK Finset.univ λ l _=>hK l) ((pK Finset.univ λ i _=>(hj i).1).const_mul MD) hC).trans ?_
  rw[kT,pJ Finset.univ λ i _=>(hj i).1];refine kA ?_ ho.le
  calc (∑ i:Fin m->k3 n,∫ x,t.indicator _ x)
      ≤ ∑ _:Fin m->k3 n,(4*o):=kK λ i _=>(hj i).2
    _=(card (Fin m->k3 n):k0)*(4*o):=by rw[kO,kN,mR]
    _<=Nm*(4*o):=kz (by dsimp[Nm];linarith only[]) (by positivity)
 calc hk*(∑ l:Fin m->k3 n,∫ x:k2 n,‖c.1.target.indicator (λ y=>qw.1 c y (axis∘l)) x-h8 l x‖^2)
    ≤ hk*(MD*(Nm*(4*o))):=kA hT hq.le
  _=η^2:=by dsimp only[o];field_simp [hq.ne',ho.ne',show Nm≠0 by positivity]
lemma q1v [CompleteSpace E](hn:1<=n)(hf:q5 n f)(k:ℕ){B:k0}(hb:∀ y,|f y|<=B)(H:q7 hf (qd hf k hb) E)(c:k4 n Y){hw:Set Y}(hc:kk hw)(o:hw⊆c.1.source){v fQ fQs:E}(hv:v∈H.over k hw)(xX:fQ∈H.over (k+1) hw)(xB:match k with | 0=>fQs=0 | m+1=>fQs∈H.over m hw)(xt:∀ w:qx n Y,inner k1 (H.embed ((qB hf k (q9 hf)).Qstar w)) v =inner k1 (H.embed w) fQ)(x7:∀ w:qx n Y,inner k1 (H.embed ((qB hf k (q9 hf)).Q w)) v =inner k1 (H.embed w) fQs){η:k0}(hS:0 < η):∃ w:qH n k Y,‖H.embed (q3 k w)-v‖<=η/\‖H.embed ((qB hf k (q9 hf)).Q (q3 k w))-fQ‖<=η/\‖H.embed ((qB hf k (q9 hf)).Qstar (q3 k w))-fQs‖<=η:=by
 let W:=qd hf k hb;let L:=c.1 '' hw;have hL:kk L:=hc.image_of_continuousOn (c.1.continuousOn.mono o);have xP:L⊆c.1.target:=mO.mpr λ _ hy=>c.1.map_source (o hy);obtain ⟨xT,hi,x5,ht,hP,h0,xa⟩:=q2p hL c.1.open_target xP;let xl:Set Y:=c.1.symm '' xT;have hK:kk xl:=ht.image_of_continuousOn (c.1.continuousOn_symm.mono h0);have hE:xl⊆c.1.source:=mO.mpr λ _ hy=>c.1.map_target (h0 hy);have ha:hw⊆xl:=λ y hy=> ⟨c.1 y,mb (hP ⟨y,hy,rfl⟩),c.1.left_inv (o hy)⟩;obtain ⟨ρ,ho,_,hl,h8,hA⟩:=q2Y n;obtain ⟨V,hs,hO,xd,xu⟩:=q1G hn hf W H c hc o hv;obtain ⟨FQ,he,xj,xv,xi⟩:=q1G hn hf W H c hc o xX;obtain ⟨CV,h7,xZ⟩:=xu hK ha hE;obtain ⟨hh,h4,xS⟩:=xi hK ha hE;have xc (i:Fin k->k3 n):kf (V i) volume:=(hs i).1;have xb (i:Fin k->k3 n):kf (λ x=>‖V i x‖^2) volume:=(hs i).2.1;have xO (i:Fin k->k3 n):∀ᵐ x ∂volume,x∉L->V i x=0:=(hs i).2.2;have xR (j:Fin (k+1)->k3 n):kf (FQ j) volume:=(he j).1;have xJ (j:Fin (k+1)->k3 n):kf (λ x=>‖FQ j x‖^2) volume:=(he j).2.1;have xQ (j:Fin (k+1)->k3 n):∀ᵐ x ∂volume,x∉L->FQ j x=0:=(he j).2.2;let NV:k0:=(card (Fin k->k3 n):k0)+1;let NFQ:k0:=(card (Fin (k+1)->k3 n):k0)+1
 have x6 (i:Fin k->k3 n):∃ d>0,∀{a:k0},0 < a->a<=d->(∫ x:k2 n,‖q2 ρ a (V i) x-V i x‖^2)<=η^2/(CV*NV):=zt ho hl h8 hA (xc i) (xb i) (by positivity)
 have hU (j:Fin (k+1)->k3 n):∃ d>0,∀{a:k0},0 < a->a<=d->(∫ x:k2 n,‖q2 ρ a (FQ j) x-FQ j x‖^2)<=η^2/(hh*NFQ):=zt ho hl h8 hA (xR j) (xJ j) (by positivity)
 choose dV hdV_pos hdV using x6;choose y1 hdFQ_pos hdFQ using hU
 have t {ι:Type}[Fintype ι](d:ι->k0)(hd:∀ i,0 < d i):
     ∃ d₀>0,∀ i,d₀<=d i:=by
   by_cases hne:(Finset.univ:Finset ι).Nonempty
   . exact ⟨Finset.univ.inf' hne d,(Finset.lt_inf'_iff hne).mpr λ i _=>hd i,λ i=>Finset.inf'_le d (kM i)⟩
   . rw[Finset.not_nonempty_iff_eq_empty] at hne
     exact ⟨1,jO,λ i=>False.elim (by simpa[hne] using kM i)⟩
 obtain ⟨xC,hC,hG⟩:=t dV hdV_pos;obtain ⟨x4,hp,hD⟩:=t y1 hdFQ_pos;have xz (a:k0) (h9:0 < a) (xF:a<=hi):=q1R hf k hb H c hc o x5 ht h0 xa ho hl xc xO hO xd xZ xQ xj xv xS xt a h9 xF;cases k with
 | zero=>
   let a:k0:=min hi (min xC x4);have h9:0 < a:=jM x5 (jM hC hp);obtain ⟨w,_,_,x9,xe⟩:=xz a h9 (jK _ _);refine ⟨w,?_,?_,?_⟩
   . apply wy _ hS.le
     refine x9.trans ?_
     have hq:(∑ i:Fin 0->k3 n,∫ x:k2 n,‖q2 ρ a (V i) x-V i x‖^2) ≤
         (card (Fin 0->k3 n):k0)*(η^2/(CV*NV)):=by
       calc (∑ i:Fin 0->k3 n,∫ x:k2 n,‖q2 ρ a (V i) x-V i x‖^2)
          ≤ ∑ _:Fin 0->k3 n,η^2/(CV*NV):=kK λ i _=>hdV i h9 ((jL _ _).trans ((jK _ _).trans (hG i)))
         _=(card (Fin 0->k3 n):k0)*(η^2/(CV*NV)):=by simp
     calc CV*(∑ i:Fin 0->k3 n,∫ x:k2 n,‖q2 ρ a (V i) x-V i x‖^2)
         ≤ CV*(NV*(η^2/(CV*NV))):=kA (hq.trans (kz (by dsimp[NV];linarith) (by positivity))) h7.le
       _=η^2:=by field_simp [h7.ne',show NV≠0 by positivity]
   . apply wy _ hS.le
     refine xe.trans ?_
     have hq:(∑ j:Fin 1->k3 n,∫ x:k2 n,‖q2 ρ a (FQ j) x-FQ j x‖^2) ≤
         (card (Fin 1->k3 n):k0)*(η^2/(hh*NFQ)):=by
       calc (∑ j:Fin 1->k3 n,∫ x:k2 n,‖q2 ρ a (FQ j) x-FQ j x‖^2)
          ≤ ∑ _:Fin 1->k3 n,η^2/(hh*NFQ):=kK λ j _=>hdFQ j h9 ((jL _ _).trans ((jL _ _).trans (hD j)))
         _=(card (Fin 1->k3 n):k0)*(η^2/(hh*NFQ)):=by simp
     calc hh*(∑ j:Fin 1->k3 n,∫ x:k2 n,‖q2 ρ a (FQ j) x-FQ j x‖^2)
         ≤ hh*(NFQ*(η^2/(hh*NFQ))):=kA (hq.trans (kz (by dsimp[NFQ];linarith) (by positivity))) h4.le
       _=η^2:=by field_simp [h4.ne',show NFQ≠0 by positivity]
   . rw[q2i,mo,xB,w2,ju];exact hS.le
 | succ m=>
   obtain ⟨xm,h5,x2,xh,x1⟩:=q1G hn hf W H c hc o xB;obtain ⟨xU,hM,xK⟩:=x1 hK ha hE;have xg (i:Fin m->k3 n):kf (xm i) volume:=(h5 i).1;have hQ (i:Fin m->k3 n):kf (λ x=>‖xm i x‖^2) volume:=(h5 i).2.1;have xI (i:Fin m->k3 n):∀ᵐ x ∂volume,x∉L->xm i x=0:=(h5 i).2.2;obtain ⟨h6,xD,xo,xn,xE⟩:=q2C c.1.open_target ht h0;let h:=f∘c.1.symm;let Wc:k2 n->k0:=λ y=>W.w (c.1.symm y);have xH:k9 Wc c.1.target:=((m7.mul (hf.smooth c)).neg).exp;have xN (y:k2 n):0 < Wc y:=W.pos _;let coeffA (r:k3 n) (i j:Fin m->k3 n) (s:k3 n) (y:k2 n):k1:=c.1.target.indicator (λ y=>(h6 y:k1)*(Wc y:k1) *(sqrt (gram h y).det:k1)*(m.factorial:k1)⁻¹ *(∏ q:Fin m,((gram h y)⁻¹ (i q) (j q):k1))*((gram h y)⁻¹ r s:k1)) y
   have hu (r:k3 n)(i j:Fin m->k3 n)(s:k3 n):ContDiff k0 ∞ (coeffA r i j s):=by
     rw[contDiff_iff_contDiffAt];intro y;by_cases hyU:y∈c.1.target
     . refine (ContDiffOn.contDiffAt ?_ (c.1.open_target.mem_nhds hyU)).congr_of_eventuallyEq
         (wV (c.1.open_target.mem_nhds hyU) λ z hz=>kx hz _)
       have h1:k9 (λ z=>(h6 z:k1)) c.1.target:=kb xD.contDiffOn;have h2:=kb xH;have h3:=kb ((qI (qu c.1.open_target (hf.smooth c))).sqrt λ z hz=> (hf.pos c z hz).det_pos.ne');have xA (p q:k3 n):=kb (z8 c.1.open_target (hf.smooth c) (hf.pos c) p q);exact (((((h1.mul h2).mul h3).mul m7).mul (ze Finset.univ λ q _=>xA (i q) (j q))).mul (xA r s))
     . have xW:y∉tsupport h6:=λ hm=>hyU (xn hm);refine (contDiffAt_const (c:=(0:k1))).congr_of_eventuallyEq ?_
       filter_upwards [(ky h6).isOpen_compl.mem_nhds xW] with z hz
       dsimp only[coeffA];by_cases hzU:z∈c.1.target
       . rw[kx hzU,kv hz];simp
       . exact kw hzU _
   have xk (r:k3 n)(i j:Fin m->k3 n)(s:k3 n):ki (coeffA r i j s):=
     xo.of_isClosed_subset (ky _) (jm (λ z hz=>by
       by_contra hn;apply hz;dsimp only[coeffA];by_cases hzU:z∈c.1.target
       . rw[kx hzU,kv hn];simp
       . exact kw hzU _) (ky h6))
   let Bf (i:Fin m->k3 n)(y:k2 n):k1:=L.indicator (λ y=>(Wc y:k1)*(sqrt (gram h y).det:k1) *(m.factorial:k1)⁻¹*∑ l:Fin m->k3 n,(∏ q:Fin m,((gram h y)⁻¹ (i q) (l q):k1))*xm l y) y;have hR (i:Fin m->k3 n):kf (λ y=>‖Bf i y‖^2) volume/\kf (Bf i) volume:=q3c hf W c hL xP m xm xg hQ i;obtain ⟨MD,xf,xY⟩:=q2e hf W c ht h0 m;let Nm:k0:=(card (Fin m->k3 n):k0)+1;let Ntot:k0:=(card (k3 n × (Fin m->k3 n) × k3 n):k0)+1;let hj:k0:=η^2/(4*xU*MD*Nm)
   have hT:0 < hj:=by positivity
   have x0 (i:Fin m->k3 n):∃ d>0,∀{a:k0},0 < a->a<=d->(∫ x:k2 n,‖q2 ρ a (Bf i) x-Bf i x‖^2)<=hj:=zt ho hl h8 hA (hR i).2 (hR i).1 hT;choose y4 hdBf_pos hdBf using x0;obtain ⟨xy,hJ,hZ⟩:=t y4 hdBf_pos;let hk:k0:=hj/(2*Ntot^2)
   have hB:0 < hk:=by positivity
   have hY (p:(Fin m->k3 n) × k3 n × (Fin m->k3 n) × k3 n):∃ d>0,∀{a:k0},0 < a->a<=d->kf (λ x:k2 n=>‖fderiv k0 (λ z=>coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 z *q2 ρ a (V (Fin.cons p.2.2.2 p.2.2.1)) z) x (axis p.2.1)-∫ y:k2 n,(fderiv k0 (q0 ρ a) (x-y) (axis p.2.1):k1) *(coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 y*V (Fin.cons p.2.2.2 p.2.2.1) y)‖^2) volume/\(∫ x:k2 n,‖fderiv k0 (λ z=>coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 z *q2 ρ a (V (Fin.cons p.2.2.2 p.2.2.1)) z) x (axis p.2.1)-∫ y:k2 n,(fderiv k0 (q0 ρ a) (x-y) (axis p.2.1):k1) *(coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 y*V (Fin.cons p.2.2.2 p.2.2.1) y)‖^2)<=hk:=vz ho hl h8 hA (hu _ _ _ _) (xk _ _ _ _) (axis p.2.1) (xc _) (xb _) hB;have hW (p:(Fin m->k3 n) × k3 n × (Fin m->k3 n) × k3 n) :∃ d>0,∀{a:k0},0 < a->a<=d->kf (λ x:k2 n=>‖fderiv k0 (λ z=>coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 z *q2 ρ a (V (Fin.cons p.2.2.2 p.2.2.1)) z) x (J n (axis p.2.1))-∫ y:k2 n,(fderiv k0 (q0 ρ a) (x-y) (J n (axis p.2.1)):k1) *(coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 y*V (Fin.cons p.2.2.2 p.2.2.1) y)‖^2) volume/\(∫ x:k2 n,‖fderiv k0 (λ z=>coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 z *q2 ρ a (V (Fin.cons p.2.2.2 p.2.2.1)) z) x (J n (axis p.2.1))-∫ y:k2 n,(fderiv k0 (q0 ρ a) (x-y) (J n (axis p.2.1)):k1) *(coeffA p.2.1 p.1 p.2.2.1 p.2.2.2 y*V (Fin.cons p.2.2.2 p.2.2.1) y)‖^2)<=hk:=vz ho hl h8 hA (hu _ _ _ _) (xk _ _ _ _) (J n (axis p.2.1)) (xc _) (xb _) hB;choose y3 hdC1_pos hdC1 using hY;choose y2 hdC2_pos hdC2 using hW;obtain ⟨xx,hI,hX⟩:=t y3 hdC1_pos;obtain ⟨xw,hH,hV⟩:=t y2 hdC2_pos;let a:k0:=min hi (min xC (min x4 (min xy (min xx xw))));have h9:0 < a:=jM x5 (jM hC (jM hp (jM hJ (jM hI hH))));have hF:a<=hi:=jK _ _;have xG:a<=xC:=(jL _ _).trans (jK _ _);have xp:a<=x4:=(jL _ _).trans ((jL _ _).trans (jK _ _));have xs:a<=xy:=(jL _ _).trans ((jL _ _).trans ((jL _ _).trans (jK _ _)));have xr:a<=xx:=(jL _ _).trans ((jL _ _).trans ((jL _ _).trans ((jL _ _).trans (jK _ _))));have xq:a<=xw:=(jL _ _).trans ((jL _ _).trans ((jL _ _).trans ((jL _ _).trans (jL _ _))));obtain ⟨w,x8,xL,x9,xe⟩:=xz a h9 hF;refine ⟨w,?_,?_,?_⟩
   . apply wy _ hS.le
     refine x9.trans ?_
     have hq:(∑ i:Fin (m+1)->k3 n,∫ x:k2 n,‖q2 ρ a (V i) x-V i x‖^2) ≤
         (card (Fin (m+1)->k3 n):k0)*(η^2/(CV*NV)):=by
       calc _<=∑ _:Fin (m+1)->k3 n,η^2/(CV*NV):=kK λ i _=>hdV i h9 (xG.trans (hG i))
         _=_:=by simp
     calc CV*(∑ i,∫ x,‖q2 ρ a (V i) x-V i x‖^2)
         ≤ CV*(NV*(η^2/(CV*NV))):=kA (hq.trans (kz (by dsimp[NV];linarith) (by positivity))) h7.le
       _=η^2:=by field_simp [h7.ne',show NV≠0 by positivity]
   . apply wy _ hS.le
     refine xe.trans ?_
     have hq:(∑ j:Fin (m+2)->k3 n,∫ x:k2 n,‖q2 ρ a (FQ j) x-FQ j x‖^2) ≤
         (card (Fin (m+2)->k3 n):k0)*(η^2/(hh*NFQ)):=by
       calc _<=∑ _:Fin (m+2)->k3 n,η^2/(hh*NFQ):=kK λ j _=>hdFQ j h9 (xp.trans (hD j))
         _=_:=by simp
     calc hh*(∑ j,∫ x,‖q2 ρ a (FQ j) x-FQ j x‖^2)
         ≤ hh*(NFQ*(η^2/(hh*NFQ))):=kA (hq.trans (kz (by dsimp[NFQ];linarith) (by positivity))) h4.le
       _=η^2:=by field_simp [h4.ne',show NFQ≠0 by positivity]
   . exact q0Q hf m hb H c hc o ht hP h0 xa xE
       ho hl h8 hA xc xO hO xd xg hQ xI x2 xh x7
       hM xf xK xY h9 hF hS x8 xL
       (λ i=>hdBf i h9 (xs.trans (hZ i)))
       (λ i p=>hdC1 (i,p) h9 (xr.trans (hX (i,p))))
       (λ i p=>hdC2 (i,p) h9 (xq.trans (hV (i,p))))
lemma q7.put_eq_zero_of_target{W:zW Y}(a:q5 n f)(H:q7 a W E){l:ℕ}{c:qa a l}(i:∀ d:k4 n Y,∀ x∈d.1.target,c.1 d x=0):H.put l c=0:=by
 apply wB.mp;apply pf.mp;rw[H.norm_sq]
 refine integral_eq_zero_of_ae (ko λ y=>?_)
 unfold zE qS scalar pairing;have h:=(qF n y).1.map_source (qK y);simp [i (qF n y) _ h]
lemma q0f{W:zW Y}(i:q5 n f)(H:q7 i W E)(k:ℕ){v l fQs:E}(h:∀ a:k0,0 < a->∃ w:qH n k Y,‖H.embed (q3 k w)-v‖<=a/\‖H.embed ((qB i k (q9 i)).Q (q3 k w))-l‖<=a/\‖H.embed ((qB i k (q9 i)).Qstar (q3 k w))-fQs‖<=a):(v,‖fQs‖^2+‖l‖^2)∈closure (q0J (qB i k (q9 i)) H.embed):=by
 let D:=qB i k (q9 i);rw[mM];intro r hr;let Bnorm:k0:=‖fQs‖+‖l‖+1;let a:k0:=min 1 (min (r/2) (r/(8*Bnorm)))
 have c:0 < a:=jM jO (jM (by positivity) (by positivity))
 have h7:a<=1:=jK _ _;have h5:a<=r/2:=(jL _ _).trans (jK _ _);have h6:a<=r/(8*Bnorm):=(jL _ _).trans (jL _ _);obtain ⟨w,hd,he,ha⟩:=h a c;refine ⟨(H.embed (q3 k w),‖H.embed (D.Qstar (q3 k w))‖^2+‖H.embed (D.Q (q3 k w))‖^2),⟨q3 k w,q2X i k w,rfl⟩,?_⟩
 have d (x y:E)(hc:‖x-y‖<=a):|‖x‖^2-‖y‖^2|<=a*(2*‖y‖+a):=by
  have h1:|‖x‖-‖y‖|<=a:=(abs_norm_sub_norm_le x y).trans hc
  have h2:‖x‖+‖y‖<=2*‖y‖+a:=by have:=(abs_le.mp h1).2;linarith only[this]
  rw[show ‖x‖^2-‖y‖^2=(‖x‖-‖y‖)*(‖x‖+‖y‖) by ring,abs_mul,
   jR (jD (js x) (js y))]
  exact jH h1 h2 (jD (js x) (js y)) c.le
 have hh:dist v (H.embed (q3 k w)) < r:=by rw[mI,mH];linarith only[hd,h5,hr]
 have hg:dist (‖fQs‖^2+‖l‖^2) (‖H.embed (D.Qstar (q3 k w))‖^2+‖H.embed (D.Q (q3 k w))‖^2) < r:=by
  set x1:k0:=‖H.embed (D.Qstar (q3 k w))‖^2;set t:k0:=‖H.embed (D.Q (q3 k w))‖^2;set q:k0:=‖fQs‖^2;set p:k0:=‖l‖^2;rw[Real.dist_eq,abs_sub_comm];have h1:|x1-q|<=a*(2*‖fQs‖+a):=d _ _ ha;have h2:|t-p|<=a*(2*‖l‖+a):=d _ _ he
  have h8:|(x1+t)-(q+p)|<=|x1-q|+|t-p|:=by
   rw[show (x1+t)-(q+p)=(x1-q)+(t-p) by ring]
   exact abs_add_le _ _
  have h3:a*(2*‖fQs‖+a)+a*(2*‖l‖+a)<=2*Bnorm*a:=by
   have h9:2*‖fQs‖+a+(2*‖l‖+a)<=2*Bnorm:=by dsimp[Bnorm];linarith only[h7]
   calc a*(2*‖fQs‖+a)+a*(2*‖l‖+a)
     = (2*‖fQs‖+a+(2*‖l‖+a))*a:=by ring
    _<=(2*Bnorm)*a:=kz h9 c.le
  have h4:2*Bnorm*a<=r/4:=by
   have o:0 < Bnorm:=by dsimp[Bnorm];positivity
   calc 2*Bnorm*a<=2*Bnorm*(r/(8*Bnorm)):=kA h6 (by positivity)
    _=r/4:=by field_simp [o.ne'];ring
  exact lt_of_le_of_lt (h8.trans ((wG h1 h2).trans (h3.trans h4))) (by linarith only[hr])
 exact max_lt hh hg
lemma q2z [SecondCountableTopology Y][CompleteSpace E](hn:1<=n)(p:q5 n f)(k:ℕ){B:k0}(hb:∀ y,|f y|<=B)(H:q7 p (qd p k hb) E)(a:qa p k):
   let D:=qB p k (q9 p)
   ∀ u∈(span k1 (insert (H.put k a) ((λ w=>H.embed (D.Q w)) '' zJ n Y k))).topologicalClosure,(∀ w∈zJ n Y k,inner k1 (H.embed (D.Q w)) u=0) →
     (∀ w,inner k1 (H.embed (D.Qstar w)) u=0) →
     ∀ ε:k0,0 < ε->∃ K:Set Y,kk K ∧
       ∀ χ,q4B (n:=n) f K ε χ →
        ∃ (v:E) (t:k0),(v,t)∈closure (q0J D H.embed) ∧
         ‖u-v‖<=ε/\t<=(ε*‖u‖)^2:=by
 intro D u hu hδ hd ε hε;let W:=qd p k hb;have hJ:u∈closure (Set.range (H.put k)):=H.degree_mem a hu;have x8:∀ w:qx n Y,inner k1 (H.embed (D.Q w)) u=0:=H.lower_all hJ hδ
 have x0:u∈H.over k Set.univ:=by
   have heq:H.put k '' {b:qa p k | qj b.1 Set.univ}=Set.range (H.put k):=by
     ext z;constructor
     . rintro ⟨b,_,rfl⟩;exact ⟨b,rfl⟩
     . rintro ⟨b,rfl⟩;exact ⟨b,λ _ _ _ h=>(h (mN _)).elim,rfl⟩
   unfold q7.over;rwa[heq]
 obtain ⟨_,⟨hc,rfl⟩,ha₀⟩:=mM.mp hJ (ε/4) (by positivity)
 obtain ⟨K,hK,xb⟩:=H.tight hc (show 0 < ε/2 by positivity)
 refine ⟨K,hK,λ χ hχ=>?_⟩
 have q:qc n χ:=hχ.2.2.2.1;have ho:q2J χ:=⟨q.cont,hχ.2.1⟩;have xg:v5 n f ε χ:=hχ.2.2.2.2;obtain ⟨v,fQ,x9,hO,hC,hg,x6,hY,xc,x5,xa,_,_⟩:=H.over_mul_and_comm p x0 q ho hε.le xg;let h5:Set Y:=tsupport χ;have xh:kk h5:=hχ.1;have hq:v∈H.over k h5:=H.over_mono p wT hO;have hk:fQ∈H.over (k+1) h5:=H.over_mono p wT hC;let fQs:E:=-x9
 have h6:match k with | 0=>fQs=0 | m+1=>fQs∈H.over m h5:=by
   cases k with
   | zero=>dsimp only[fQs];rw[hg,neg_zero]
   | succ m=>exact H.over_neg p (H.over_mono p wT hg)
 have hZ:‖u-v‖<=ε:=by
   have hl:dist (H.put k (zi p ho k hc)) v<=dist (H.put k hc) u:=xa hc
   have ht:dist (H.put k hc) (H.put k (zi p ho k hc))<=ε/2:=by rw[mH];exact xb χ ho hχ.2.2.1
   rw[<- mH];have h:=dist_triangle4 u (H.put k hc) (H.put k (zi p ho k hc)) v;rw[mI (H.put k hc) u] at hl;linarith
 have hM (w:qx n Y):inner k1 (H.embed (D.Qstar w)) v=inner k1 (H.embed w) fQ:=by
   rw[hY,xc];have h8:=q1x p k hb H q w
   have heq:qs q (D.Qstar w)=D.Qstar (qs q w)+zj p q w:=by change qs q ((qB p k (q9 p)).Qstar w)=_;rw[h8];abel
   rw[heq,ml,mc,hd (qs q w),w6]
 have hw (w:qx n Y):inner k1 (H.embed (D.Q w)) v=inner k1 (H.embed w) fQs:=by
   rw[hY,inner_neg_right,x5];have h8:=q0a q w
   have heq:qs q (D.Q w)=D.Q (qs q w)-z4 q w:=by change qs q (z0 n Y w)=z0 n Y (qs q w)-_;rw[h8];abel
   rw[heq,mm,inner_sub_left,x8 (qs q w),w4]
 have x4:‖fQs‖^2+‖fQ‖^2<=(ε*‖u‖)^2:=by dsimp only[fQs];rw[norm_neg,w1];exact x6
 refine ⟨v,‖fQs‖^2+‖fQ‖^2,?_,hZ,x4⟩
 obtain ⟨M,cs,ψ,Ks,Cs,xp,x7,xn,x3,c⟩:=q2Z hn p xh;have hQ (j:Fin M):=H.over_mul_and_comm p hq (c j).1 (c j).2.1 (c j).2.2.1 (c j).2.2.2.1;have hR (j:Fin M):=H.over_mul_and_comm p hk (c j).1 (c j).2.1 (c j).2.2.1 (c j).2.2.2.1;choose vj wvj ivj hvj_o hwvj_o hivj_o _ hvj_in hwvj_in hivj_in hvj_lip hwvj_lip hivj_lip using hQ;choose hT _ _ hfQj_o _ _ _ hfQj_in _ _ hfQj_lip _ _ using hR
 have he {l:ℕ}(b:qa p l)(h4:qj b.1 h5):
     (∑ j:Fin M,H.put l (zi p (c j).2.1 l b))=H.put l b:=by
   rw[<- mq]
   have hD:H.put l ((∑ j:Fin M,zi p (c j).2.1 l b)-b)=0:=by
     refine H.put_eq_zero_of_target p λ d x hx=>?_
     change ((∑ j:Fin M,zi p (c j).2.1 l b).1 d x)-b.1 d x=0;rw[p6,kR,kR];change (∑ j:Fin M,(ψ j (d.1.symm x):k1)•b.1 d x)-b.1 d x=0;by_cases hy:d.1.symm x∈h5
     . rw[<- Finset.sum_smul,<- jb,x3 _ (xn hy),j8,jr,w2]
     . rw[h4 d x hx hy];simp [zf]
   have xk:(∑ j:Fin M,zi p (c j).2.1 l b)-b+b =∑ j:Fin M,zi p (c j).2.1 l b:=wk (by funext d x;exact wo _ _)
   have xm:H.put l (∑ j:Fin M,zi p (c j).2.1 l b) =
       H.put l ((∑ j:Fin M,zi p (c j).2.1 l b)-b)+H.put l b:=by
     rw[<- ml,xk]
   rw[xm,hD,w6]
 have hs (d:k4 n Y){x:k2 n}(hx:x∈d.1.target)(hy:d.1.symm x∈h5):
     (∑ j:Fin M,fderiv k0 (ψ j∘d.1.symm) x)=0:=by
   have xr:(λ z=>∑ j:Fin M,(ψ j∘d.1.symm) z) =ᶠ[nhds x] λ _=>(1:k0):=by
     filter_upwards [(d.1.symm.continuousAt hx).preimage_mem_nhds (x7.mem_nhds (xn hy))] with z hz
     exact x3 (d.1.symm z) hz
   have hD (j:Fin M):ka (ψ j∘d.1.symm) x:=(((c j).1 d).contDiffAt (d.1.open_target.mem_nhds hx)).differentiableAt (by decide)
   rw[<- fderiv_fun_sum λ j _=>hD j,xr.fderiv_eq];exact ma 1
 have x1 {l:ℕ}(b:qa p l)(h4:qj b.1 h5):
     (∑ j:Fin M,H.put (l+1) (zq p (c j).1 (c j).2.2.1 (c j).2.2.2.1 l b))=0:=by
   rw[<- mq];refine H.put_eq_zero_of_target p λ d x hx=>?_
   rw[p6,kR,kR];change (∑ j:Fin M,ql (ψ j) l b.1 d x)=0;ext w;rw[qq];by_cases hy:d.1.symm x∈h5
   . simp_rw[qr _ _ _ _ hx,zd];rw[kH];refine kI λ r _=>?_
     rw[<- kD,<- kC]
     have hE:(∑ j:Fin M,zV (fderiv k0 (ψ j∘d.1.symm) x) (w r))=0:=by
       simp only[q0C,<- kB,kE,<- jb]
       have h1 (u:k2 n):∑ j:Fin M,fderiv k0 (ψ j∘d.1.symm) x u=0:=by
        have:=mw (λ L:k2 n →L[k0] k0=>L u) (hs d hx hy)
        simpa using this
       rw[h1,h1];simp
     rw[hE,w9,jp]
   . exact kI λ j _=>by rw[qr _ _ _ _ hx,h4 d x hx hy];simp [zd]
 have x2 {m:ℕ}(b:qa p (m+1))(h4:qj b.1 h5):
     (∑ j:Fin M,H.put m (vb p (c j).1 (c j).2.2.1 (c j).2.2.2.1 m b))=0:=by
   rw[<- mq];refine H.put_eq_zero_of_target p λ d x hx=>?_
   rw[p6,kR,kR];change (∑ j:Fin M,qE f (ψ j) m b.1 d x)=0;ext w;rw[qq];by_cases hy:d.1.symm x∈h5
   . simp_rw[qz _ _ _ _ _ hx];unfold qX;simp only[mz,mB,qq,kq,jn];rw[kH];refine kI λ s _=>?_
     rw[kH];refine kI λ r _=>?_
     have hE:(∑ j:Fin M,star (zV (fderiv k0 (ψ j∘d.1.symm) x) (axis s)))=0:=by
       rw[<- mh]
       have h0:(∑ j:Fin M,zV (fderiv k0 (ψ j∘d.1.symm) x) (axis s))=0:=by
        simp only[q0C,<- kB,kE,<- jb]
        have h1 (u:k2 n):∑ j:Fin M,fderiv k0 (ψ j∘d.1.symm) x u=0:=by
         have:=mw (λ L:k2 n →L[k0] k0=>L u) (hs d hx hy)
         simpa using this
        rw[h1,h1];simp
       rw[h0,star_zero]
     rw[<- kC,<- kC,hE,w9,w9]
   . exact kI λ j _=>by rw[qz _ _ _ _ _ hx,h4 d x hx hy,mo];rfl
 have hh:(∑ j:Fin M,vj j)=v/\(∑ j:Fin M,wvj j)=0/\(∑ j:Fin M,ivj j)=0:=by
   obtain ⟨hX,h9,o⟩:=wh.mp hq;choose b h4 hb_e using h9;have hb':(λ i=>H.put k (b i))=hX:=funext hb_e;rw[<- hb'] at o
   have h1 (j:Fin M):Tendsto (λ i=>H.put k (zi p (c j).2.1 k (b i))) atTop (nhds (vj j)):=
     wL.mpr λ r hr=>by obtain ⟨N,hN⟩:=wL.mp o r hr;exact ⟨N,λ i hi=>(hvj_lip j (b i)).trans_lt (hN i hi)⟩
   have h2 (j:Fin M):Tendsto (λ i=>H.put (k+1) (zq p (c j).1 (c j).2.2.1 (c j).2.2.2.1 k (b i))) atTop (nhds (wvj j)):=
     wL.mpr λ r hr=>by
       have hG:0 < Cs j+1:=by linarith [(c j).2.2.1]
       obtain ⟨N,hN⟩:=wL.mp o (r/(Cs j+1)) (jF hr hG);refine ⟨N,λ i hi=>(hwvj_lip j (b i)).trans_lt ?_⟩
       calc Cs j*dist (H.put k (b i)) v<=(Cs j+1)*dist (H.put k (b i)) v:=kz (by linarith) mJ
        _ < (Cs j+1)*(r/(Cs j+1)):=mul_lt_mul_of_pos_left (hN i hi) hG
        _=r:=mU r hG.ne'
   refine ⟨wJ (pM Finset.univ λ j _=>h1 j) (by simp_rw[he _ (h4 _)];exact o),
     wJ (pM Finset.univ λ j _=>h2 j)
       (by simp_rw[x1 _ (h4 _)];exact wK),?_⟩
   cases k with
   | zero=>exact kI λ j _=>hivj_o j
   | succ m=>
     have h3 (j:Fin M):Tendsto (λ i=>H.put m (vb p (c j).1 (c j).2.2.1 (c j).2.2.2.1 m (b i))) atTop (nhds (ivj j)):=
       wL.mpr λ r hr=>by
        have hG:0 < Cs j+1:=by linarith [(c j).2.2.1]
        obtain ⟨N,hN⟩:=wL.mp o (r/(Cs j+1)) (jF hr hG);refine ⟨N,λ i hi=>(hivj_lip j (b i)).trans_lt ?_⟩
        calc Cs j*dist (H.put (m+1) (b i)) v<=(Cs j+1)*dist (H.put (m+1) (b i)) v:=kz (by linarith) mJ
         _ < (Cs j+1)*(r/(Cs j+1)):=mul_lt_mul_of_pos_left (hN i hi) hG
         _=r:=mU r hG.ne'
     exact wJ (pM Finset.univ λ j _=>h3 j) (by simp_rw[x2 _ (h4 _)];exact wK)
 have hP:(∑ j:Fin M,hT j)=fQ:=by
   obtain ⟨hX,h9,o⟩:=wh.mp hk;choose b h4 hb_e using h9;have hb':(λ i=>H.put (k+1) (b i))=hX:=funext hb_e;rw[<- hb'] at o
   have h1 (j:Fin M):Tendsto (λ i=>H.put (k+1) (zi p (c j).2.1 (k+1) (b i))) atTop (nhds (hT j)):=
     wL.mpr λ r hr=>by obtain ⟨N,hN⟩:=wL.mp o r hr;exact ⟨N,λ i hi=>(hfQj_lip j (b i)).trans_lt (hN i hi)⟩
   exact wJ (pM Finset.univ λ j _=>h1 j) (by simp_rw[he _ (h4 _)];exact o)
 have hB:∃ ha:Fin M->E,(∀ j,match k with | 0=>ha j=0 | m+1=>ha j∈H.over m (h5 ∩ tsupport (ψ j)))/\(∀ j (w:qx n Y),inner k1 (H.embed w) (ha j)=inner k1 (H.embed (qs (c j).1 w)) fQs) ∧
     (∑ j:Fin M,ha j=fQs):=by
   cases k with
   | zero=>
     refine ⟨λ _=>0,λ _=>rfl,λ j w=>by rw[h6,mf,mf],?_⟩
     simp [h6]
   | succ m=>
     have hp (j:Fin M):=H.over_mul_and_comm p h6 (c j).1 (c j).2.1 (c j).2.2.1 (c j).2.2.2.1;choose g _ _ hg_o _ _ _ hg_in _ _ hg_lip _ _ using hp;refine ⟨g,hg_o,hg_in,?_⟩
     obtain ⟨hX,h9,o⟩:=wh.mp h6;choose b h4 hb_e using h9;have hb':(λ i=>H.put m (b i))=hX:=funext hb_e;rw[<- hb'] at o
     have xq (j:Fin M):Tendsto (λ i=>H.put m (zi p (c j).2.1 m (b i))) atTop (nhds (g j)):=
       wL.mpr λ r hr=>by obtain ⟨N,hN⟩:=wL.mp o r hr;exact ⟨N,λ i hi=>(hg_lip j (b i)).trans_lt (hN i hi)⟩
     exact wJ (pM Finset.univ λ j _=>xq j) (by simp_rw[he _ (h4 _)];exact o)
 obtain ⟨ha,hv,hS,hA⟩:=hB;refine q0f p H k λ η hη_pos=>?_
 have hj (j:Fin M):∃ wj:qH n k Y,‖H.embed (q3 k wj)-vj j‖<=η/(M+1:k0)/\‖H.embed (D.Q (q3 k wj))-(hT j+wvj j)‖<=η/(M+1:k0) ∧
     ‖H.embed (D.Qstar (q3 k wj))-(ha j-ivj j)‖<=η/(M+1:k0):=by
   have h7:h5 ∩ tsupport (ψ j)⊆Ks j:=wT.trans (jm (λ y hy=>by by_contra hn;exact hy ((c j).2.2.2.2.2.2 y hn))
       (c j).2.2.2.2.1.isClosed)
   refine q1v hn p k hb H (cs j) (c j).2.2.2.2.1 (c j).2.2.2.2.2.1 (H.over_mono p h7 (hvj_o j)) (H.over_add p (H.over_mono p h7 (hfQj_o j)) (H.over_mono p h7 (hwvj_o j))) ?_ ?_ ?_ (show 0 < η/(M+1:k0) by positivity)
   . cases k with
     | zero=>rw[hv j,hivj_o j,w3]
     | succ m=>
       rw[wm];exact H.over_add p (H.over_mono p h7 (hv j)) (H.over_neg p (H.over_mono p h7 (hivj_o j)))
   . intro w;rw[hvj_in j,md,hfQj_in j,hwvj_in j];have h8:=q1x p k hb H (c j).1 w
     have heq:qs (c j).1 (D.Qstar w) =
        D.Qstar (qs (c j).1 w)+zj p (c j).1 w:=by
       change qs (c j).1 ((qB p k (q9 p)).Qstar w)=_;rw[h8];abel
     rw[heq,ml,mc,hM]
   . intro w;rw[hvj_in j,me,hS j,hivj_in j];have h8:=q0a (c j).1 w
     have heq:qs (c j).1 (D.Q w) =
        D.Q (qs (c j).1 w)-z4 (c j).1 w:=by
       change qs (c j).1 (z0 n Y w)=z0 n Y (qs (c j).1 w)-_;rw[h8];abel
     rw[heq,mm,inner_sub_left,hw]
 choose wj hwj_v hwj_Q hwj_Qs using hj;let w:qH n k Y:=∑ j:Fin M,wj j
 have hF:(M:k0)*(η/(M+1:k0))<=η:=by
   have xs:(0:k0) < M+1:=by positivity
   calc (M:k0)*(η/(M+1:k0))<=(M+1:k0)*(η/(M+1:k0)):=kz (by linarith only) (by positivity)
     _=η:=mU η xs.ne'
 refine ⟨w,?_,?_,?_⟩
 . have heq:H.embed (q3 k w)-v=∑ j:Fin M,(H.embed (q3 k (wj j))-vj j):=by
     dsimp only[w];rw[mq,mq,<- hh.1,kF]
   rw[heq]
   calc ‖∑ j:Fin M,(H.embed (q3 k (wj j))-vj j)‖
       ≤ ∑ j:Fin M,‖H.embed (q3 k (wj j))-vj j‖:=jy _ _
     _<=∑ _:Fin M,η/(M+1:k0):=kK λ j _=>hwj_v j
     _=(M:k0)*(η/(M+1:k0)):=by simp
     _<=η:=hF
 . have heq:H.embed (D.Q (q3 k w))-fQ=∑ j:Fin M,(H.embed (D.Q (q3 k (wj j)))-(hT j+wvj j)):=by
     dsimp only[w];rw[mq,mq,mq,kF,kE,hP,hh.2.1,w5]
   rw[heq]
   calc ‖∑ j:Fin M,(H.embed (D.Q (q3 k (wj j)))-(hT j+wvj j))‖
       ≤ ∑ j:Fin M,‖H.embed (D.Q (q3 k (wj j)))-(hT j+wvj j)‖:=jy _ _
     _<=∑ _:Fin M,η/(M+1:k0):=kK λ j _=>hwj_Q j
     _=(M:k0)*(η/(M+1:k0)):=by simp
     _<=η:=hF
 . have heq:H.embed (D.Qstar (q3 k w))-fQs =
       ∑ j:Fin M,(H.embed (D.Qstar (q3 k (wj j)))-(ha j-ivj j)):=by
     dsimp only[w];rw[mq,mq,mq,kF,kF,hA,hh.2.2,w3]
   rw[heq]
   calc ‖∑ j:Fin M,(H.embed (D.Qstar (q3 k (wj j)))-(ha j-ivj j))‖
       ≤ ∑ j:Fin M,‖H.embed (D.Qstar (q3 k (wj j)))-(ha j-ivj j)‖:=jy _ _
     _<=∑ _:Fin M,η/(M+1:k0):=kK λ j _=>hwj_Qs j
     _=(M:k0)*(η/(M+1:k0)):=by simp
     _<=η:=hF
end GlobalApprox
section Bridge
lemma q36{n p q:ℕ}(hn:1<=n)(Y:Type)[MetricSpace Y][SecondCountableTopology Y][ChartedSpace (k2 n) Y][IsManifold 𝓘(k1,k2 n) ∞ Y][MeasurableSpace Y][BorelSpace Y](f:Y->k0)(a:k4 n Y->k5 n (p+q))(ha:harmonic p q f a){B:k0}(hB:∀ y,|f y|<=B)(i:∀ c:k4 n Y,let h:=f∘c.1.symm
   k9 h c.1.target ∧
   (∀ x∈c.1.target,∀ v:k2 n,v≠0->0 < metric h x v v) ∧
   (∀ x∈c.1.target,(gram h x).PosDef) ∧
   (∀ x∈c.1.target,qJ (a c) x=0)/\q2K h c.1.target (p+q) (a c)) :
  q1n f a:=by
 let o:q5 n f:=⟨λ c=>(i c).1,λ c=>(i c).2.2.1⟩;let W:zW Y:=qd o (p+q) hB;obtain ⟨E,_,_,_,⟨H⟩⟩:=q3H o W;have r:zc a:=⟨λ c d x hx v=>((ha.2 c).2.2 x hx.1).2.2 d hx.2 v,λ c=>(ha.2 c).1.continuousOn⟩;let a':qa o (p+q):=⟨a,r,q2N o r ha.1⟩;let D:=qB o (p+q) (q9 o);have t:=q3O o (p+q) hB H;have l:=q2r o (p+q) hB H
 refine ⟨qx n Y,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,⟨{
   D:=D
   j:=H.embed
   adjP:=t
   adjQ:=l
   alpha:=H.put (p+q) a'
   closed:=H.closed l a' (λ c=>(ha.2 c).1) (λ c=>(i c).2.2.2.1)
   eval:=H.eval a'
   lower:=zJ n Y (p+q)
   kills:=H.kills_lower a' (λ c=>(i c).2.2.2.2)
   mass:=H.mass a'
   approx:=q2z hn o (p+q) hB H a' }⟩⟩
lemma build_construction:q2S:=by intro n hn Y _ _ _ _ f p q _ _ _ a ha ⟨B,hB,_⟩ _ hloc;let _:MeasurableSpace Y:=borel Y;let _:BorelSpace Y:=⟨rfl⟩;exact q36 hn Y f a ha hB hloc
end Bridge
end
end OMA.MO304034
theorem e_mo304034_h2:OMA.R_mo_304034_R1.H2:=OMA.MO304034.h2_of_construction OMA.MO304034.build_construction
end OMAWrap_H2

theorem OMA.solution : type_of% @OMA.S_mo_304034.main :=
  OMA.R_mo_304034_R1.main e_mo304034_h1 e_mo304034_h2
