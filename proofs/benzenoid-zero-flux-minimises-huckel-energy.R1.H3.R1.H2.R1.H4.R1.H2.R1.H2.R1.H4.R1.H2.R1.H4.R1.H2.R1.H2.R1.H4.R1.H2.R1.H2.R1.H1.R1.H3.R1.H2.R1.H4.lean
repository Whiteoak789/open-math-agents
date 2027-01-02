import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-! The exact original general Hermitian determinant/trace comparison. Original problem/reduction authors @nlhoahiep and @damred; the narrower independent role source retains the prior public catacondensed proof credit. -/

/- Exact independently checked role source BenzenoidOneInteriorCoulsonPrimitiveV2 d7c1873987e6cce701f6e327a16972cb3b06dfc9 -/
open Real Filter Set Topology Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof (da5a685f); original source credits retained. This is the same mathematical theorem in narrower independent source pages. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)

lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]


end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOneInteriorCoulsonDerivativeV2 5ca5126feeca0f46be16f0368f8a7e18c955fd13 -/
open Real Filter Set Topology Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof (da5a685f); original source credits retained. This is the same mathematical theorem in narrower independent source pages. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl
  all_goals first | (funext x; rfl) | (change Real.log (1+(a/t)^2) = Real.log (1+(a/t)^2); rfl) | skip
  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    <;> ring


end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOneInteriorCoulsonTopLimitV2 6acd2c2ea62f739164a997a97e9b59b593ba21e3 -/
open Real Filter Set Topology Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof (da5a685f); original source credits retained. This is the same mathematical theorem in narrower independent source pages. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
lemma tendsto_primitive_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx] <;> ring
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh


end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOneInteriorCoulsonZeroLimitV2 3bdc1594002c2501d1e6cf4c412fbf05f5f978ba -/
open Real Filter Set Topology Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof (da5a685f); original source credits retained. This is the same mathematical theorem in narrower independent source pages. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
lemma tendsto_primitive_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn] <;> ring,
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring


end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOneInteriorCoulsonIndependentLimitsAssemblyV2 3142d3921a02ac682c216f9e366e2600d9feafe3 -/
open Real Filter Set Topology Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof (da5a685f); original source credits retained. This is the same mathematical theorem in narrower independent source pages. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_zero (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_top (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)

end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOneInteriorSpectrumScaledV1 5587ab3a46f0762f289f9da8a6020df211f86cd7 -/
open Matrix Polynomial Complex Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof da5a685f, original source credits retained. Narrow independent spectral statements, unchanged mathematical proof bodies. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring


end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOneInteriorSpectrumRootMassV1 c1c56b1e7074c0a9caee16bd4fe8d1a9484b0f26 -/
open Matrix Polynomial Complex Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof da5a685f, original source credits retained. Narrow independent spectral statements, unchanged mathematical proof bodies. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Function.comp_def, Complex.norm_real]


end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOneInteriorSpectrumDeterminantNormV1 2900d2bc17faa27bfbd5db77fee4f68ebbc5b77c -/
open Matrix Polynomial Complex Finset
open scoped BigOperators
/- Exact prior public merged catacondensed proof da5a685f, original source credits retained. Narrow independent spectral statements, unchanged mathematical proof bodies. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp <;> ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht] <;> ring

end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry

/- Exact independently checked role source BenzenoidOriginalIndependentCoulsonSpectralTraceTransportV1 014aa5b974e8ea17a3ee6612a0fedc6bcb27a9a9 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Polynomial Complex Finset
open scoped BigOperators
/-- Exact general Hermitian spectral trace-norm comparison from the physical
scaled determinant inequality. It is independent of the graph geometry. -/
theorem spectral_trace_abs_le_of_scaled_det_norm {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A:Matrix ι ι ℂ)(B:Matrix κ κ ℂ)(hA:A.IsHermitian)(hB:B.IsHermitian)
    (hdet:∀ t:ℝ,0<t→‖(FluxSpectrum.scaled A t).det‖≤‖(FluxSpectrum.scaled B t).det‖):
    (A.charpoly.roots.map (fun z=>‖z‖)).sum≤(B.charpoly.roots.map (fun z=>‖z‖)).sum := by
  rw [FluxSpectrum.root_mass _ hA,FluxSpectrum.root_mass _ hB]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ hA t ht,←FluxSpectrum.determinant_norm_sq _ hB t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact independently checked role source BenzenoidOriginalNonringSixLiteralH4SpectralTraceV1 c5fd628214daa2b1e4228e8f65b5c353cb17fa70 -/
namespace Astra2.OriginalNonringSixLiteralH4
open Matrix Polynomial Complex Finset
open scoped BigOperators
def H4 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ),
    A.IsHermitian → B.IsHermitian →
    (∀ t:ℝ,0 < t →
      ‖(1+(Complex.I/(t:ℂ))•A).det‖ ≤ ‖(1+(Complex.I/(t:ℂ))•B).det‖) →
    (A.charpoly.roots.map (fun z=>‖z‖)).sum ≤ (B.charpoly.roots.map (fun z=>‖z‖)).sum
theorem actual_registered_nonring_H4 : H4 := by
  intro ι _ _ A B ha hb h
  exact Astra2.BenzenoidOneInterior.Geometry.FluxHex.spectral_trace_abs_le_of_scaled_det_norm A B ha hb h
end Astra2.OriginalNonringSixLiteralH4

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  exact Astra2.OriginalNonringSixLiteralH4.actual_registered_nonring_H4
