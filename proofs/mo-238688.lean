import OMAStatements.S_mo_238688
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-238688`: Tubular neighborhood and Hessian of squared distance to a `C³` Jordan curve

Let `γ : ℝ → EuclideanSpace ℝ (Fin 3)` be a `C³`, `T`-periodic (`T > 0`) curve, injective on
`[0, T)`, with everywhere nonvanishing derivative `deriv γ t ≠ 0`.

Consider the `C²` orthogonality function `F (x, t) = ⟪x - γ t, deriv γ t⟫`. At every
`(γ t₀, t₀)`, we have `F (γ t₀, t₀) = 0` and `∂F/∂t (γ t₀, t₀) = -‖deriv γ t₀‖ ^ 2 ≠ 0`,
so the derivative in `t`, `fderiv ℝ F (γ t₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ` is
invertible. By the implicit function theorem (`ContDiffAt.implicitFunction`), there exists a
local `C²` parameter map `τ : E → ℝ` near `γ t₀` with `F (x, t) = 0 ↔ t = τ x` locally.

The periodic curve induces a closed embedding of `AddCircle T`, so a point of the curve close to
`γ t₀` has a parameter close to `t₀`. Hence every closest point `y ∈ range γ` to `x` near `γ t₀`
is `γ t` with `t` near `t₀` minimizing `u ↦ ‖x - γ u‖ ^ 2`, so `F (x, t) = 0`, `t = τ x` and
`y = γ (τ x)`. Taking `π x` a closest point in `range γ`, `π` agrees locally with `γ ∘ τ`, hence
is `C²` near the curve, and `y ↦ infDist y (range γ) ^ 2` is `y ↦ ‖y - π y‖ ^ 2`.
Differentiating `y ↦ ‖y - π y‖ ^ 2` twice yields the exact Hessian identity.
-/

section

open scoped Topology RealInnerProductSpace
open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_238688.main := by
  intro γ T hT hγ hper hinj hγ'
  have hγ2 : ContDiff ℝ 2 (deriv γ) := (show ContDiff ℝ (2 + 1) γ from hγ).deriv'
  have hγd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have := Fact.mk hT
  rw [← zero_add T] at hinj
  have hemb : Topology.IsClosedEmbedding hper.lift :=
    Continuous.isClosedEmbedding (f := hper.lift) (hγd.continuous.quotient_liftOn' _) fun a b h =>
      (AddCircle.equivIco T 0).injective <| Subtype.ext <|
        hinj (Subtype.prop _) (Subtype.prop _) <| by simpa [← hper.lift_coe] using h
  choose π hπm hπd using fun x =>
    (hper.compact_of_continuous hT.ne' hγd.continuous).exists_infDist_eq_dist (range_nonempty γ) x
  have hπle : ∀ x s, dist x (π x) ≤ dist x (γ s) := fun x s =>
    hπd x ▸ infDist_le_dist_of_mem (mem_range_self s)
  simp only [hπd]
  refine ⟨interior {x | (∀ y ∈ range γ, dist x y = dist x (π x) → y = π x) ∧ ContDiffAt ℝ 2 π x},
    π, isOpen_interior, ?_, fun x hx => ⟨hπm x, rfl, (interior_subset hx).1⟩, ?_⟩
  rintro _ ⟨t₀, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  let F : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun p => ⟪p.1 - γ p.2, deriv γ p.2⟫
  have hF : ContDiffAt ℝ 2 F (γ t₀, t₀) :=
    ((contDiff_fst.sub ((hγ.of_le (by norm_num)).comp contDiff_snd)).inner ℝ
      (hγ2.comp contDiff_snd)).contDiffAt
  have h1 := (hF.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t₀
    ((hasDerivAt_const t₀ (γ t₀)).prodMk (hasDerivAt_id t₀))
  have h2 := h1.unique (((hγd t₀).hasDerivAt.const_sub (γ t₀)).inner ℝ
    (hγ2.differentiable two_ne_zero t₀).hasDerivAt)
  have hinv : (fderiv ℝ F (γ t₀, t₀) ∘L .inr ℝ _ ℝ).IsInvertible :=
    ⟨.unitsEquivAut ℝ (.mk0 (fderiv ℝ F (γ t₀, t₀) (0, 1)) (by simp [h2, hγ' t₀])), by ext; simp⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ :=
    mem_nhds_prod_iff.1 (hF.eventually_apply_eq_iff_implicitFunction two_ne_zero hinv)
  obtain ⟨V, hV, hVU⟩ : ∃ V ∈ 𝓝 (γ t₀), hper.lift ⁻¹' V ⊆ (↑) '' U₂ := by
    have : ((↑) : ℝ → AddCircle T) '' U₂ ∈ 𝓝 ↑t₀ := QuotientAddGroup.isOpenMap_coe.image_mem_nhds hU₂
    rwa [hemb.isInducing.nhds_eq_comap] at this
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  have hsol : ∀ᶠ x in 𝓝 (γ t₀), ∀ y ∈ range γ, dist x y = dist x (π x) →
      y = γ (hF.implicitFunction two_ne_zero hinv x) := by
    filter_upwards [hU₁, ball_mem_nhds (γ t₀) (half_pos hρ)] with x hx1 hx
    rintro _ ⟨s, rfl⟩ hs
    obtain ⟨t, ht, hts⟩ := hVU (a := s) (hρV (show dist (γ s) (γ t₀) < ρ by
      linarith [dist_triangle_left (γ s) (γ t₀) x, hπle x t₀, mem_ball.1 hx]))
    replace hts : γ t = γ s := congrArg hper.lift hts
    have hmin : IsLocalMin (fun u => ‖x - γ u‖ ^ 2) t := .of_forall fun u => by
      simp only [← dist_eq_norm, hts, hs]
      exact pow_le_pow_left₀ dist_nonneg (hπle x u) 2
    have h0 := hmin.hasDerivAt_eq_zero ((hγd t).hasDerivAt.const_sub x).norm_sq
    rw [← hts, (hU (mk_mem_prod hx1 ht)).1 (by simpa [F] using h0)]
  filter_upwards [hsol.eventually_nhds,
    (hF.contDiffAt_implicitFunction two_ne_zero hinv).eventually (by simp)] with x hx hc
  have hπτ : π =ᶠ[𝓝 x] fun z => γ (hF.implicitFunction two_ne_zero hinv z) :=
    hx.mono fun z hz => hz _ (hπm z) rfl
  exact ⟨fun y hy h => (hx.self_of_nhds y hy h).trans hπτ.self_of_nhds.symm,
    ((hγ.of_le (by norm_num)).contDiffAt.comp x hc).congr_of_eventuallyEq hπτ⟩
  simp only [dist_eq_norm]
  refine ⟨fun x hx => (interior_subset hx).2.contDiffWithinAt,
    fun x hx => ((contDiffAt_id.sub (interior_subset hx).2).norm_sq ℝ).contDiffWithinAt,
    fun x hx v w => ?_⟩
  have hπ := (interior_subset hx).2
  have hπ' := (hπ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg := (((contDiffAt_id.sub hπ).norm_sq ℝ).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero
  have h1 : (fun y => fderiv ℝ (fun z => ‖z - π z‖ ^ 2) y w) =ᶠ[𝓝 x]
      fun y => 2 * ⟪y - π y, w - fderiv ℝ π y w⟫ := by
    filter_upwards [hπ.eventually (by simp)] with y hy
    exact congr($(((hasFDerivAt_id y).sub
      (hy.differentiableAt two_ne_zero).hasFDerivAt).norm_sq.fderiv) w).trans (by simp [inner_sub_left, inner_sub_right])
  have h2 := (((hasFDerivAt_id x).sub (hπ.differentiableAt two_ne_zero).hasFDerivAt).inner ℝ
    ((hasFDerivAt_const w x).sub (hπ'.hasFDerivAt.clm_apply (hasFDerivAt_const w x)))).const_mul 2
  have h3 := congr($((hg.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).unique
    (h2.congr_of_eventuallyEq h1)) v)
  simp [real_inner_comm] at h3 ⊢
  linear_combination h3

end
