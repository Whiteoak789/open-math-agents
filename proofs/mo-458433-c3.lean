import OMAStatements.S_mo_458433_c3

/-!
The count moments use the formulas of mo-458433-c2. The remaining formulas compute
count probabilities by a finite matrix exponential and conditional duration laws
by splitting independent exponential coordinates at the deadline.
-/
namespace OMA.P_mo_458433_c3

open OMA.S_mo_458433_c3
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Matrix Matrix.Norms.Operator Topology

private lemma kernel_flip (r : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    kernel r f t = exp (-(r * t)) * ∫ x in (0 : ℝ)..t, r * exp (r * x) * f x := by
  unfold kernel
  rw [← intervalIntegral.integral_const_mul]
  rw [show (∫ x in (0 : ℝ)..t, exp (-(r * t)) * (r * exp (r * x) * f x)) =
      ∫ x in (0 : ℝ)..t, exp (-(r * t)) * (r * exp (r * (t - x)) * f (t - x)) by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (a := 0) (b := t) (f := fun x => exp (-(r * t)) * (r * exp (r * x) * f x)) t).symm]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [show -(r * x) = -(r * t) + r * (t - x) by ring, exp_add]
  ring

private lemma continuous_kernel (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (kernel r f) := by
  change Continuous (fun t => kernel r f t)
  simp only [kernel_flip]
  exact (by fun_prop : Continuous fun t : ℝ => exp (-(r * t))).mul
    (intervalIntegral.continuous_primitive
      (fun a b => (by fun_prop : Continuous fun x : ℝ => r * exp (r * x) * f x).intervalIntegrable a b) 0)

private lemma ode_kernel (r : ℝ) {f g : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (r * g x - r * f x) x) (t : ℝ) :
    f t = exp (-(r * t)) * f 0 + kernel r g t := by
  have deriv (x : ℝ) :
      HasDerivAt (fun y => exp (r * y) * f y) (r * exp (r * x) * g x) x := by
    have H : HasDerivAt (fun y => exp (r * y)) (exp (r * x) * r) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul r).exp
    have he : exp (r * x) * r * f x + exp (r * x) * (r * g x - r * f x) =
        r * exp (r * x) * g x := by ring
    exact he ▸ H.fun_mul (hd x)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun x _ => deriv x)
    ((by fun_prop : Continuous fun x : ℝ => r * exp (r * x) * g x).intervalIntegrable 0 t)
  rw [kernel_flip, H, mul_zero, exp_zero, one_mul, mul_sub, ← mul_assoc, ← exp_add,
    neg_add_cancel, exp_zero, one_mul]
  ring

private lemma continuous_mass (n : ℕ) (r : Fin n → ℝ) (s : ℝ) :
    Continuous (mass n r s) := by
  induction n with
  | zero =>
    change Continuous (fun t : ℝ => exp (-(s * t)))
    fun_prop
  | succ n ih =>
    exact continuous_kernel _ (ih _)

private lemma matrix_entry_deriv {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (t : ℝ) :
    HasDerivAt (fun x : ℝ => NormedSpace.exp (x • Q) i j)
      ((Q * NormedSpace.exp (t • Q)) i j) t := by
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun A => A i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := continuous_apply_apply i j }
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' Q t)

private lemma matrix_mass_eq (n : ℕ) (r : Fin n → ℝ) (s t : ℝ) :
    mass n r s t = matrixMass r s t := by
  classical
  let rate (i : Fin (n + 1)) := if h : i.val < n then r ⟨i.val, h⟩ else s
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => if i = j then -rate i else if i.val + 1 = j.val then rate i else 0
  let E (i : Fin (n + 1)) (x : ℝ) := NormedSpace.exp (x • Q) i (Fin.last n)
  have init (i) : E i 0 = if i = Fin.last n then 1 else 0 := by
    simp [E, Matrix.one_apply]
  have bottom (x : ℝ) : HasDerivAt (E (Fin.last n)) (s * 0 - s * E (Fin.last n) x) x := by
    have row (j) : Q (Fin.last n) j = if j = Fin.last n then -s else 0 := by
      by_cases h : j = Fin.last n
      · simp [Q, rate, h]
      · have h' : n + 1 ≠ j.val := by omega
        simp [Q, Fin.val_last, rate, h, Ne.symm h, h']
    convert matrix_entry_deriv Q (Fin.last n) (Fin.last n) x using 1
    simp [Matrix.mul_apply, row, ite_mul, zero_mul, E, neg_mul]
  have step (i : Fin (n + 1)) (hi : i.val < n) (x : ℝ) :
      HasDerivAt (E i) (rate i * E ⟨i.val + 1, by omega⟩ x - rate i * E i x) x := by
    let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [j] at this
    have row (k) : Q i k = (if k = i then -rate i else 0) + (if k = j then rate i else 0) := by
      by_cases hik : k = i
      · simp [Q, hik, hij]
      · have h : (i.val + 1 = k.val) ↔ k = j := by
          rw [Fin.ext_iff]; exact eq_comm
        simp [Q, hik, Ne.symm hik, h]
    convert matrix_entry_deriv Q i (Fin.last n) x using 1
    change rate i * E j x - rate i * E i x = _
    simp [Matrix.mul_apply, row, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, E, neg_mul]
    ring
  have aux (k : ℕ) (i : Fin (n + 1)) (hi : i.val + k = n) (x : ℝ) :
      E i x = mass k (fun j => r ⟨i.val + j.val, by omega⟩) s x := by
    induction k generalizing i x with
    | zero =>
      have h : i = Fin.last n := Fin.ext (by simpa using hi)
      subst i
      simpa [mass, init, kernel] using (ode_kernel s continuous_const bottom x)
    | succ k ih =>
      let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
      have hlast : i ≠ Fin.last n := by intro h; subst i; simp at hi
      have hr : rate i = r ⟨i.val, by omega⟩ := dif_pos (by omega)
      have hd (z) := step i (by omega) z
      have hc : Continuous (E j) :=
        continuous_iff_continuousAt.mpr fun z => (matrix_entry_deriv Q j (Fin.last n) z).continuousAt
      rw [ode_kernel (rate i) hc hd x, init, if_neg hlast, mul_zero, zero_add, hr, mass]
      congr 1
      funext z
      rw [ih j (by dsimp [j]; omega)]
      congr 1
      funext y
      congr 1
      exact Fin.ext (by simp [j, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])
  simpa [matrixMass, E, Q, rate] using (aux n 0 (by simp) t).symm

private noncomputable def weight {n : ℕ} (s t : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  if ∑ i, x i ≤ t then ENNReal.ofReal (exp (-(s * (t - ∑ i, x i)))) else 0

private lemma weight_meas {n : ℕ} (s t : ℝ) : Measurable (@weight n s t) := by
  unfold weight
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
    measurable_const

private lemma expDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

private lemma slice {n : ℕ} (r : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (hr : ∀ i, 0 < r i) (s t : ℝ) (U : Set ℝ) (hU : MeasurableSet U) :
    completed r s t {x | x j ∈ U} =
      ∫⁻ x in U, exponentialPDF (r j) x * completed (r ∘ j.succAbove) s (t - x) univ := by
  letI (i : Fin (n + 1)) := isProbabilityMeasure_expMeasure (hr i)
  letI : IsProbabilityMeasure (firstJobs (r ∘ j.succAbove)) := by
    change IsProbabilityMeasure (Measure.pi fun i => expMeasure (r (j.succAbove i)))
    infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  have hp := (measurePreserving_piFinSuccAbove (fun i => expMeasure (r i)) j).symm
  have hm : MeasurableSet {x : Fin (n + 1) → ℝ | x j ∈ U} :=
    (measurable_pi_apply j) hU
  change ((firstJobs r).withDensity (weight s t)) _ = _
  rw [withDensity_apply _ hm, ← lintegral_indicator hm]
  change (∫⁻ x, ({x : Fin (n + 1) → ℝ | x j ∈ U}).indicator (weight s t) x
      ∂Measure.pi (fun i => expMeasure (r i))) = _
  rw [← hp.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [lintegral_prod (fun z => ({x : Fin (n + 1) → ℝ | x j ∈ U}).indicator
    (weight s t) (e.symm z)) (((weight_meas s t).indicator hm).comp e.symm.measurable).aemeasurable]
  have hfun : (fun x : ℝ => completed (r ∘ j.succAbove) s (t - x) univ) =
      fun x => ∫⁻ z, weight s (t - x) z ∂firstJobs (r ∘ j.succAbove) := by
    funext x
    rw [completed, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  have hf : Measurable (fun x : ℝ => completed (r ∘ j.succAbove) s (t - x) univ) := by
    rw [hfun]
    apply Measurable.lintegral_prod_right
    unfold weight
    exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
      measurable_const
  have hpdf : Measurable (exponentialPDF (r j)) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have hconv : (∫⁻ x in U, completed (r ∘ j.succAbove) s (t - x) univ ∂expMeasure (r j)) =
      ∫⁻ x in U, exponentialPDF (r j) x * completed (r ∘ j.succAbove) s (t - x) univ := by
    rw [expDensity]
    exact setLIntegral_withDensity_eq_setLIntegral_mul volume hpdf hf hU
  rw [← hconv, ← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, congrFun hfun x]
    apply lintegral_congr
    intro z
    have hcoord : e.symm (x, z) j = x := by simp [e]
    have hsum : ∑ i, e.symm (x, z) i = x + ∑ i, z i := by
      rw [j.sum_univ_succAbove, hcoord]
      simp [e]
    have hmem : e.symm (x, z) ∈ {y : Fin (n + 1) → ℝ | y j ∈ U} := by
      change e.symm (x, z) j ∈ U
      rwa [hcoord]
    simp only [indicator_of_mem hmem, weight, hsum]
    have hle : x + ∑ i, z i ≤ t ↔ ∑ i, z i ≤ t - x := by
      constructor <;> intro h <;> linarith
    simp only [hle, sub_add_eq_sub_sub]
  · rw [indicator_of_notMem hx]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    have hmem : e.symm (x, z) ∉ {y : Fin (n + 1) → ℝ | y j ∈ U} := by
      change e.symm (x, z) j ∉ U
      simpa [e] using hx
    exact indicator_of_notMem hmem _

private lemma kernel_lintegral (r t : ℝ) (hr : 0 < r) (f : ℝ → ℝ)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ x → 0 ≤ f x) :
    (∫⁻ x, exponentialPDF r x * (if 0 ≤ t - x then ENNReal.ofReal (f (t - x)) else 0)) =
      if 0 ≤ t then ENNReal.ofReal (kernel r f t) else 0 := by
  let g := fun x : ℝ => r * exp (-(r * x)) * f (t - x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have eqn : (fun x => exponentialPDF r x *
      (if 0 ≤ t - x then ENNReal.ofReal (f (t - x)) else 0)) =
      (Icc 0 t).indicator (fun x => ENNReal.ofReal (g x)) := by
    funext x
    rw [exponentialPDF_eq]
    by_cases hx : 0 ≤ x <;> by_cases ht : x ≤ t
    · simp [hx, ht, sub_nonneg.mpr ht, g, ENNReal.ofReal_mul (mul_nonneg hr.le (exp_pos _).le)]
    · simp [hx, ht, show ¬ 0 ≤ t - x by linarith]
    · simp [hx]
    · simp [hx]
  rw [eqn, lintegral_indicator measurableSet_Icc]
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    change (∫⁻ x in Icc 0 t, ENNReal.ofReal (g x)) = ENNReal.ofReal (∫ x in 0..t, g x)
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · exact hg.continuousOn.integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact mul_nonneg (mul_nonneg hr.le (exp_pos _).le) (hn _ (sub_nonneg.mpr hx.2))
  · rw [if_neg ht, Icc_eq_empty ht, Measure.restrict_empty, lintegral_zero_measure]

private lemma mass_nonneg (n : ℕ) (r : Fin n → ℝ) (s t : ℝ)
    (hr : ∀ i, 0 ≤ r i) (ht : 0 ≤ t) : 0 ≤ mass n r s t := by
  induction n generalizing t with
  | zero => exact (exp_pos _).le
  | succ n ih =>
    apply intervalIntegral.integral_nonneg ht
    intro x hx
    exact mul_nonneg (mul_nonneg (hr 0) (exp_pos _).le) (ih _ _ (fun i => hr i.succ)
      (sub_nonneg.mpr hx.2))

private lemma completed_mass_aux {n : ℕ} (r : Fin n → ℝ) (s t : ℝ)
    (hr : ∀ i, 0 < r i) :
    completed r s t univ = if 0 ≤ t then ENNReal.ofReal (mass n r s t) else 0 := by
  induction n generalizing t with
  | zero =>
    have h : (firstJobs r) univ = 1 := by simp [firstJobs, Measure.pi_univ]
    rw [completed, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp [mass, lintegral_const, h]
  | succ n ih =>
    have eqn := slice r 0 hr s t univ MeasurableSet.univ
    simp only [mem_univ, setOf_true, Measure.restrict_univ, Fin.succAbove_zero] at eqn
    rw [eqn]
    rw [lintegral_congr (fun x => congrArg (fun z => exponentialPDF (r 0) x * z)
      (ih (r ∘ Fin.succ) (t - x) (fun i => hr i.succ)))]
    exact kernel_lintegral _ _ (hr 0) _ (continuous_mass _ _ _) (fun x hx =>
      mass_nonneg _ _ _ _ (fun i => (hr i.succ).le) hx)

private lemma completed_mass {n : ℕ} (r : Fin n → ℝ) (s t : ℝ) (hr : ∀ i, 0 < r i) :
    completed r s t univ = if 0 ≤ t then ENNReal.ofReal (matrixMass r s t) else 0 := by
  rw [completed_mass_aux r s t hr, matrix_mass_eq]

private lemma survival (s u : ℝ) (hs : 0 < s) (hu : 0 ≤ u) :
    expMeasure s (Ioi u) = ENNReal.ofReal (exp (-(s * u))) := by
  letI := isProbabilityMeasure_expMeasure hs
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    expDensity, withDensity_apply _ measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hs,
    if_pos hu]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · congr 1
    ring
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))

private lemma censored_set_meas {n : ℕ} (t : ℝ) :
    MeasurableSet {z : (Fin n → ℝ) × ℝ | (∑ i, z.1 i) ≤ t ∧ t < (∑ i, z.1 i) + z.2} := by
  have h : Measurable (fun z : (Fin n → ℝ) × ℝ => ∑ i, z.1 i) := by fun_prop
  exact (measurableSet_le h measurable_const).inter
    (measurableSet_lt measurable_const (h.add measurable_snd))

private lemma censored_fst {n : ℕ} (r : Fin n → ℝ) (s t : ℝ) (hs : 0 < s) :
    Measure.map Prod.fst (censored r s t) = completed r s t := by
  letI := isProbabilityMeasure_expMeasure hs
  ext U hU
  rw [Measure.map_apply measurable_fst hU, censored, Measure.restrict_apply (measurable_fst hU),
    Measure.prod_apply ((measurable_fst hU).inter (censored_set_meas t)),
    completed, withDensity_apply _ hU, ← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U
  · simp only [indicator_of_mem hx, weight]
    by_cases ht : ∑ i, x i ≤ t
    · rw [if_pos ht, show Prod.mk x ⁻¹' (Prod.fst ⁻¹' U ∩
          {z | (∑ i, z.1 i) ≤ t ∧ t < (∑ i, z.1 i) + z.2}) = Ioi (t - ∑ i, x i) by
        ext z
        simp [hx, ht, sub_lt_iff_lt_add']]
      exact survival _ _ hs (sub_nonneg.mpr ht)
    · simp [ht, hx, Set.preimage_inter, Set.preimage, inter_def]
  · simp [hx, Set.preimage_inter, Set.preimage, inter_def]

private lemma cdf_mass_apply {n : ℕ} (r : Fin n → ℝ) (t : ℝ) (hr : ∀ i, 0 < r i) :
    (firstJobs r) {x | ∑ i, x i ≤ t} = cdfMass r t := by
  rw [cdfMass, ← completed_mass r 0 t hr, completed, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ, zero_mul, neg_zero, exp_zero, ENNReal.ofReal_one]
  rw [← lintegral_indicator_one (measurableSet_le (by fun_prop) measurable_const)]
  rfl

private lemma completed_cond {n : ℕ} (r : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (s t : ℝ) (hr : ∀ i, 0 < r i) (ht : completed r s t univ ≠ 0)
    (U : Set ℝ) (hU : MeasurableSet U) :
    completed r s t {x | x j ∈ U} / completed r s t univ =
        (∫⁻ x in U, exponentialPDF (r j) x *
          (if 0 ≤ t - x then ENNReal.ofReal (matrixMass (r ∘ j.succAbove) s (t - x))
           else 0)) / ENNReal.ofReal (matrixMass r s t) := by
  have h : 0 ≤ t := by
    by_contra hh
    exact ht (by rw [completed_mass r s t hr, if_neg hh])
  rw [slice r j hr s t U hU, completed_mass r s t hr, if_pos h]
  simp_rw [completed_mass (r ∘ j.succAbove) s _ (fun i => hr _)]

private lemma censored_cond {n : ℕ} (r : Fin n → ℝ) (s t : ℝ) (hr : ∀ i, 0 < r i)
    (hs : 0 < s) (ht : censored r s t univ ≠ 0) (U : Set ℝ) (hU : MeasurableSet U) :
    censored r s t {z | z.2 ∈ U} / censored r s t univ =
        (∫⁻ x in U, exponentialPDF s x * (cdfMass r t - cdfMass r (t - x))) /
          ENNReal.ofReal (matrixMass r s t) := by
  letI (i : Fin n) := isProbabilityMeasure_expMeasure (hr i)
  letI := isProbabilityMeasure_expMeasure hs
  letI : IsProbabilityMeasure (firstJobs r) := by
    change IsProbabilityMeasure (Measure.pi fun i => expMeasure (r i))
    infer_instance
  have hden : censored r s t univ = completed r s t univ := by
    rw [← censored_fst r s t hs, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have ht' : 0 ≤ t := by
    by_contra h
    exact ht (by rw [hden, completed_mass r s t hr, if_neg h])
  rw [hden, completed_mass r s t hr, if_pos ht']
  congr 1
  change censored r s t (Prod.snd ⁻¹' U) = _
  rw [censored, Measure.restrict_apply (measurable_snd hU),
    Measure.prod_apply_symm ((measurable_snd hU).inter (censored_set_meas t))]
  have hm : Measurable (fun x : ℝ => cdfMass r t - cdfMass r (t - x)) := by
    have H : Continuous (fun y => matrixMass r 0 y) := by
      simp_rw [← matrix_mass_eq]
      exact continuous_mass _ _ _
    unfold cdfMass
    exact measurable_const.sub (Measurable.ite
      (measurableSet_le measurable_const (by fun_prop)) (by fun_prop) measurable_const)
  have hpdf : Measurable (exponentialPDF s) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have hconv : (∫⁻ x in U, (cdfMass r t - cdfMass r (t - x)) ∂expMeasure s) =
      ∫⁻ x in U, exponentialPDF s x * (cdfMass r t - cdfMass r (t - x)) := by
    rw [expDensity]
    exact setLIntegral_withDensity_eq_setLIntegral_mul volume hpdf hm hU
  rw [← hconv, ← lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    by_cases hx' : 0 ≤ x
    · have hsub : {z : Fin n → ℝ | ∑ i, z i ≤ t - x} ⊆ {z | ∑ i, z i ≤ t} :=
        fun z hz => le_trans hz (sub_le_self _ hx')
      rw [show (fun y : Fin n → ℝ => (y, x)) ⁻¹' (Prod.snd ⁻¹' U ∩
          {z | (∑ i, z.1 i) ≤ t ∧ t < (∑ i, z.1 i) + z.2}) =
          {z | ∑ i, z i ≤ t} \ {z | ∑ i, z i ≤ t - x} by
        ext z
        simp [hx, not_le, sub_lt_iff_lt_add]]
      rw [measure_sdiff hsub (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet
        (measure_ne_top _ _), cdf_mass_apply r t hr, cdf_mass_apply r (t - x) hr]
    · rw [show (fun y : Fin n → ℝ => (y, x)) ⁻¹' (Prod.snd ⁻¹' U ∩
          {z | (∑ i, z.1 i) ≤ t ∧ t < (∑ i, z.1 i) + z.2}) = ∅ by
        ext z
        have hn : ¬ ((∑ i, z i) ≤ t ∧ t < (∑ i, z i) + x) :=
          fun h => by linarith [h.1, h.2, not_le.mp hx']
        simp [hx, hn]]
      rw [measure_empty]
      have hm' : cdfMass r t ≤ cdfMass r (t - x) := by
        rw [← cdf_mass_apply r t hr, ← cdf_mass_apply r (t - x) hr]
        apply measure_mono
        intro z hz
        change (∑ i, z i) ≤ t at hz
        change (∑ i, z i) ≤ t - x
        linarith only [hz, not_le.mp hx']
      simp [tsub_eq_zero_of_le hm']
  · simp [hx, Set.preimage_inter, Set.preimage, inter_def]
private lemma kernel_const (r c t : ℝ) :
    kernel r (fun _ => c) t = (1 - exp (-(r * t))) * c := by
  unfold kernel
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_neg_exp_mul_exp (r := r) (x := x))
      ((by fun_prop : Continuous fun x : ℝ => r * exp (-(r * x))).intervalIntegrable 0 t)]
  simp [sub_eq_add_neg, add_comm]

private lemma kernel_bound (r t C : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) {f : ℝ → ℝ}
    (H : ∀ x ∈ Icc 0 t, ‖f x‖ ≤ C) :
    ‖kernel r f t‖ ≤ (1 - exp (-(r * t))) * C := by
  rw [← kernel_const]
  apply intervalIntegral.norm_integral_le_of_norm_le ht ?_
    ((by fun_prop : Continuous fun x : ℝ => r * exp (-(r * x)) * C).intervalIntegrable _ _)
  exact .of_forall fun x hx => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (H (t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (mul_nonneg hr (exp_pos _).le)

private lemma kernel_sub (r t T : ℝ) (ht : t ∈ Icc 0 T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    kernel r (fun x => f x - g x) t = kernel r f t - kernel r g t := by
  have hint (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 T)) :
      IntervalIntegrable (fun x => r * exp (-(r * x)) * h (t - x)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht.1
    refine (by fun_prop : ContinuousOn (fun x : ℝ => r * exp (-(r * x))) _).mul
      (hh.comp (by fun_prop) ?_)
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1, ht.2]⟩
  simp only [kernel, mul_sub]
  exact intervalIntegral.integral_sub (hint _ hf) (hint _ hg)

private lemma kernel_congr (r t : ℝ) (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 t, f x = g x) : kernel r f t = kernel r g t := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht] at hx
  dsimp only
  rw [h _ ⟨by linarith [hx.2], by linarith [hx.1]⟩]

private lemma rate_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    0 < rate a b k := by unfold rate; split <;> assumption

private lemma rate_succ (a b : ℝ) (k : ℕ) : rate a b (k + 1) = rate b a k := by
  unfold rate
  split <;> split <;> first | rfl | omega

private lemma count_step (a b t : ℝ) (k : ℕ) :
    countMass a b t (k + 1) = kernel a (fun x => countMass b a x k) t := by
  simp only [countMass, mass, rate_succ, Function.comp_apply]
  rw [Fin.val_zero, show rate a b 0 = a by simp [rate]]
  congr 2
  funext i
  exact rate_succ a b i.val

private lemma count_zero (a b t : ℝ) : countMass a b t 0 = exp (-(a * t)) := by
  simp [countMass, mass, rate]

private lemma count_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) : 0 ≤ countMass a b t k :=
  mass_nonneg _ _ _ _ (fun i => (rate_pos a b ha hb i.val).le) ht

private noncomputable def cap (a b T : ℝ) : ℝ := 1 - exp (-(max a b * T))

private lemma cap_nonneg {a b T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) : 0 ≤ cap a b T :=
  sub_nonneg.mpr <| exp_le_one_iff.mpr <| neg_nonpos.mpr <|
    mul_nonneg (le_trans ha (le_max_left _ _)) hT

private lemma cap_lt_one (a b T : ℝ) : cap a b T < 1 := sub_lt_self _ (exp_pos _)

private lemma rate_factor {a b t T : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc 0 T) :
    1 - exp (-(a * t)) ≤ cap a b T := by
  unfold cap
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  apply neg_le_neg
  exact mul_le_mul (le_max_left _ _) ht.2 ht.1 (le_trans ha (le_max_left _ _))

private lemma count_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) (T t : ℝ)
    (ht : t ∈ Icc 0 T) : ‖countMass a b t k‖ ≤ cap a b T ^ k := by
  induction k generalizing a b t with
  | zero =>
    rw [count_zero, Real.norm_eq_abs, abs_of_pos (exp_pos _), pow_zero]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le ht.1))
  | succ k ih =>
    rw [count_step]
    have H (x : ℝ) (hx : x ∈ Icc 0 t) :
        ‖countMass b a x k‖ ≤ cap a b T ^ k := by
      rw [show cap a b T = cap b a T by simp [cap, max_comm]]
      exact ih b a hb ha x ⟨hx.1, le_trans hx.2 ht.2⟩
    exact (kernel_bound a t _ ha.le ht.1 H).trans (by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (rate_factor ha.le ht)
        (pow_nonneg (cap_nonneg ha.le (le_trans ht.1 ht.2)) _))

private lemma continuous_count (a b : ℝ) (k : ℕ) : Continuous fun t => countMass a b t k :=
  continuous_mass _ _ _

private def PolyBound (w : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖w k‖ ≤ C * (k + 1 : ℝ)^2

private lemma poly_id (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ k + 1) : PolyBound w := by
  refine ⟨1, zero_le_one, fun k => ?_⟩
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (hw k).1]
  exact (hw k).2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

private lemma poly_sq (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ k + 1) :
    PolyBound (fun k => w k ^ 2) := by
  refine ⟨1, zero_le_one, fun k => ?_⟩
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hw k).1 (hw k).2 _

private lemma poly_add {u v : ℕ → ℝ} (hu : PolyBound u) (hv : PolyBound v) :
    PolyBound (fun k => u k + v k) := by
  obtain ⟨A, hA, hAu⟩ := hu
  obtain ⟨B, hB, hBv⟩ := hv
  refine ⟨A + B, add_nonneg hA hB, fun k => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hAu k) (hBv k))

private lemma poly_mul (c : ℝ) {w : ℕ → ℝ} (hw : PolyBound w) :
    PolyBound (fun k => c * w k) := by
  obtain ⟨C, hC, hCw⟩ := hw
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun k => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCw k) (norm_nonneg _)

private lemma poly_shift {w : ℕ → ℝ} (hw : PolyBound w) :
    PolyBound (fun k => w (k + 1)) := by
  obtain ⟨C, hC, hCw⟩ := hw
  refine ⟨4 * C, by positivity, fun k => (hCw (k + 1)).trans ?_⟩
  push_cast
  have h (k : ℕ) : ((k : ℝ) + 1 + 1)^2 ≤ 4 * (k + 1 : ℝ)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    C * ((k : ℝ) + 1 + 1)^2 ≤ C * (4 * (k + 1 : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (h k) hC
    _ = _ := by ring

private lemma summable_bound (p C : ℝ) (hp : ‖p‖ < 1) :
    Summable (fun k : ℕ => C * (k + 1 : ℝ)^2 * p^k) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one 2 hp).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hp).mul_left 2)
  have h' := h.add (summable_geometric_of_norm_lt_one hp)
  refine (h'.mul_left C).congr fun k => ?_
  ring

private noncomputable def W (a b : ℝ) (w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k, w k * countMass a b t k

private lemma W_summable (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {w : ℕ → ℝ} (hw : PolyBound w) (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun k => w k * countMass a b t k) := by
  obtain ⟨C, hC, hCw⟩ := hw
  have hp := cap_nonneg (b := b) ha.le ht
  have hp' : ‖cap a b t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hp]; exact cap_lt_one _ _ _
  refine (summable_bound (cap a b t) C hp').of_norm_bounded ?_
  intro k
  rw [norm_mul]
  exact mul_le_mul (hCw k) (count_bound a b ha hb k t t ⟨ht, le_rfl⟩)
    (norm_nonneg _) (by positivity)

private lemma W_cont (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {w : ℕ → ℝ} (hw : PolyBound w) (T : ℝ) (hT : 0 ≤ T) :
    ContinuousOn (W a b w) (Icc 0 T) := by
  obtain ⟨C, hC, hCw⟩ := hw
  have hp := cap_nonneg (b := b) ha.le hT
  apply continuousOn_tsum (u := fun k : ℕ => C * (k + 1 : ℝ)^2 * cap a b T ^ k)
  · exact fun k => (continuous_const.mul (continuous_count a b k)).continuousOn
  · apply summable_bound
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact cap_lt_one _ _ _
  · intro k t ht
    rw [norm_mul]
    exact mul_le_mul (hCw k) (count_bound a b ha hb k T t ht) (norm_nonneg _) (by positivity)

private lemma W_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {w : ℕ → ℝ} (hw : PolyBound w) (t : ℝ) (ht : 0 ≤ t) :
    W a b w t = w 0 * exp (-(a * t)) + kernel a (W b a (fun k => w (k + 1))) t := by
  let p := cap b a t
  have hp : 0 ≤ p := cap_nonneg hb.le ht
  have hp' : ‖p‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hp]; exact cap_lt_one _ _ _
  obtain ⟨C, hC, hCw⟩ := poly_shift hw
  have HS : HasSum (fun k => w (k + 1) * countMass a b t (k + 1))
      (kernel a (W b a (fun k => w (k + 1))) t) := by
    have H := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := 0) (b := t)
      (F := fun k x => a * exp (-(a * x)) * (w (k + 1) * countMass b a (t - x) k))
      (f := fun x => a * exp (-(a * x)) * W b a (fun k => w (k + 1)) (t - x))
      (fun k _ => (a * C) * (k + 1 : ℝ)^2 * p^k)
      (fun k => ((by fun_prop : Continuous fun x : ℝ => a * exp (-(a * x))).mul
        (continuous_const.mul ((continuous_count b a k).comp (by fun_prop)))).aestronglyMeasurable)
      ?_ (.of_forall fun _ _ => summable_bound p _ hp') intervalIntegrable_const ?_
    · have hEq (k : ℕ) : w (k + 1) * countMass a b t (k + 1) =
          ∫ x in (0 : ℝ)..t, a * exp (-(a * x)) * (w (k + 1) * countMass b a (t - x) k) := by
        rw [count_step, kernel, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        ring
      simp_rw [hEq]
      exact H
    · intro k
      refine .of_forall fun x hx => ?_
      rw [uIoc_of_le ht] at hx
      have hx' : t - x ∈ Icc 0 t := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have he := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hx.1.le))
      rw [norm_mul, Real.norm_eq_abs (a * exp (-(a * x))),
        abs_of_nonneg (mul_nonneg ha.le (exp_pos _).le), norm_mul]
      calc
        _ ≤ a * (C * (k + 1 : ℝ)^2 * p^k) := by
          refine mul_le_mul ?_ (mul_le_mul (hCw k) (count_bound b a hb ha k t _ hx')
            (norm_nonneg _) (by positivity)) (by positivity) ha.le
          exact mul_le_of_le_one_right ha.le he
        _ = _ := by ring
    · refine .of_forall fun x hx => ?_
      rw [uIoc_of_le ht] at hx
      exact (W_summable b a hb ha (poly_shift hw) (t - x)
        (sub_nonneg.mpr hx.2)).hasSum.mul_left _
  change (∑' k, w k * countMass a b t k) = _
  rw [(W_summable a b ha hb hw t ht).tsum_eq_zero_add, count_zero, HS.tsum_eq]
private lemma kernel_pair_unique (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hF : ∀ t ∈ Icc 0 T, f t = kernel a g t)
    (hG : ∀ t ∈ Icc 0 T, g t = kernel b f t) :
    (∀ t ∈ Icc 0 T, f t = 0) ∧ (∀ t ∈ Icc 0 T, g t = 0) := by
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT) (hf.norm.sup hg.norm)
  let C := max ‖f x‖ ‖g x‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  have Hb (t : ℝ) (ht : t ∈ Icc 0 T) : max ‖f t‖ ‖g t‖ ≤ C := hm ht
  have Ha' : ‖f x‖ ≤ cap a b T * C := by
    rw [hF x hx]
    exact (kernel_bound a x C ha.le hx.1 (fun y hy =>
      (le_max_right _ _).trans (Hb y ⟨hy.1, hy.2.trans hx.2⟩))).trans
      (mul_le_mul_of_nonneg_right (rate_factor ha.le hx) hC)
  have Hb' : ‖g x‖ ≤ cap a b T * C := by
    rw [hG x hx, show cap a b T = cap b a T by simp [cap, max_comm]]
    exact (kernel_bound b x C hb.le hx.1 (fun y hy =>
      (le_max_left _ _).trans (Hb y ⟨hy.1, hy.2.trans hx.2⟩))).trans
      (mul_le_mul_of_nonneg_right (rate_factor hb.le hx) hC)
  have hC0 : C = 0 := by
    by_contra h0
    exact (not_lt_of_ge (max_le Ha' Hb'))
      (mul_lt_of_lt_one_left (lt_of_le_of_ne hC (Ne.symm h0)) (cap_lt_one a b T))
  constructor
  · intro t ht
    exact norm_le_zero_iff.mp ((le_max_left _ _).trans ((Hb t ht).trans_eq hC0))
  · intro t ht
    exact norm_le_zero_iff.mp ((le_max_right _ _).trans ((Hb t ht).trans_eq hC0))

private lemma paired_eq (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T)
    (f g F G p q c d : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hF : ContinuousOn F (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T)) (hd : ContinuousOn d (Icc 0 T))
    (h₁ : ∀ t ∈ Icc 0 T, F t = p t + kernel a (fun x => c x + G x) t)
    (h₂ : ∀ t ∈ Icc 0 T, G t = q t + kernel b (fun x => d x + F x) t)
    (h₃ : ∀ t ∈ Icc 0 T, f t = p t + kernel a (fun x => c x + g x) t)
    (h₄ : ∀ t ∈ Icc 0 T, g t = q t + kernel b (fun x => d x + f x) t) :
    EqOn F f (Icc 0 T) ∧ EqOn G g (Icc 0 T) := by
  have H₁ (t : ℝ) (ht : t ∈ Icc 0 T) : F t - f t = kernel a (fun x => G x - g x) t := by
    rw [h₁ t ht, h₃ t ht, add_sub_add_left_eq_sub]
    simpa only [Pi.add_apply, add_sub_add_left_eq_sub] using
      (kernel_sub a t T ht (f := fun x => c x + G x) (g := fun x => c x + g x)
        (hc.add hG) (hc.add hg)).symm
  have H₂ (t : ℝ) (ht : t ∈ Icc 0 T) : G t - g t = kernel b (fun x => F x - f x) t := by
    rw [h₂ t ht, h₄ t ht, add_sub_add_left_eq_sub]
    simpa only [Pi.add_apply, add_sub_add_left_eq_sub] using
      (kernel_sub b t T ht (f := fun x => d x + F x) (g := fun x => d x + f x)
        (hd.add hF) (hd.add hf)).symm
  obtain ⟨e₁, e₂⟩ := kernel_pair_unique a b T ha hb hT (hF.sub hf) (hG.sub hg) H₁ H₂
  exact ⟨fun _ ht => sub_eq_zero.mp (e₁ _ ht), fun _ ht => sub_eq_zero.mp (e₂ _ ht)⟩

private lemma W_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {u v : ℕ → ℝ} (hu : PolyBound u) (hv : PolyBound v) (t : ℝ) (ht : 0 ≤ t) :
    W a b (fun k => u k + v k) t = W a b u t + W a b v t := by
  unfold W
  simp only [add_mul]
  exact (W_summable a b ha hb hu t ht).tsum_add (W_summable a b ha hb hv t ht)

private lemma W_mul (a b c : ℝ) (w : ℕ → ℝ) (t : ℝ) :
    W a b (fun k => c * w k) t = c * W a b w t := by
  simp only [W, mul_assoc, tsum_mul_left]

private lemma poly_one : PolyBound (fun _ => 1) :=
  poly_id _ fun k => ⟨zero_le_one, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

private lemma W_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    W a b (fun _ => 1) t = 1 := by
  have e₁ (x : ℝ) (hx : x ∈ Icc 0 t) :
      W a b (fun _ => 1) x =
        exp (-(a * x)) + kernel a (fun z => 0 + W b a (fun _ => 1) z) x := by
    simpa only [one_mul, zero_add] using W_step a b ha hb poly_one x hx.1
  have e₂ (x : ℝ) (hx : x ∈ Icc 0 t) :
      W b a (fun _ => 1) x =
        exp (-(b * x)) + kernel b (fun z => 0 + W a b (fun _ => 1) z) x := by
    simpa only [one_mul, zero_add] using W_step b a hb ha poly_one x hx.1
  have e₃ (r x : ℝ) : (1 : ℝ) = exp (-(r * x)) + kernel r (fun _ => 0 + 1) x := by
    simp [kernel_const]
  exact (paired_eq a b t ha hb ht (fun _ => 1) (fun _ => 1) _ _ _ _ (fun _ => 0)
    (fun _ => 0) continuousOn_const continuousOn_const (W_cont a b ha hb poly_one t ht)
    (W_cont b a hb ha poly_one t ht) continuousOn_const continuousOn_const
    e₁ e₂ (fun x _ => e₃ a x) (fun x _ => e₃ b x)).1 ⟨ht, le_rfl⟩

private noncomputable def A (k : ℕ) : ℝ := countA k
private noncomputable def B (k : ℕ) : ℝ := countB k
private noncomputable def A2 (k : ℕ) : ℝ := A k ^ 2
private noncomputable def B2 (k : ℕ) : ℝ := B k ^ 2

private lemma A_bound (k : ℕ) : 0 ≤ A k ∧ A k ≤ k + 1 := by
  unfold A countA
  exact ⟨by positivity, by exact_mod_cast (show (k + 1) / 2 ≤ k + 1 by omega)⟩

private lemma B_bound (k : ℕ) : 0 ≤ B k ∧ B k ≤ k + 1 := by
  unfold B countB
  exact ⟨by positivity, by exact_mod_cast (show k / 2 ≤ k + 1 by omega)⟩

private lemma poly_A : PolyBound A := poly_id _ A_bound
private lemma poly_B : PolyBound B := poly_id _ B_bound
private lemma poly_A2 : PolyBound A2 := poly_sq _ A_bound
private lemma poly_B2 : PolyBound B2 := poly_sq _ B_bound

private lemma A_succ (k : ℕ) : A (k + 1) = 1 + B k := by
  unfold A B countA countB
  exact_mod_cast (show (k + 1 + 1) / 2 = 1 + k / 2 by omega)

private lemma B_succ (k : ℕ) : B (k + 1) = A k := rfl

private lemma A2_succ (k : ℕ) : A2 (k + 1) = (1 + 2 * B k) + B2 k := by
  simp only [A2, B2, A_succ]
  ring

private lemma B2_succ (k : ℕ) : B2 (k + 1) = A2 k := rfl

private lemma W_A_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    W a b A t = kernel a (fun x => 1 + W b a B x) t := by
  rw [W_step a b ha hb poly_A t ht]
  have h0 : A 0 = 0 := by norm_num [A, countA]
  simp only [h0, zero_mul, zero_add, A_succ]
  apply kernel_congr a t ht
  intro x hx
  rw [W_add b a hb ha poly_one poly_B x hx.1, W_one b a hb ha x hx.1]

private lemma W_B_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    W a b B t = kernel a (W b a A) t := by
  rw [W_step a b ha hb poly_B t ht]
  have h0 : B 0 = 0 := by norm_num [B, countB]
  simp only [h0, zero_mul, zero_add, B_succ]

private lemma W_A2_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    W a b A2 t = kernel a (fun x => (1 + 2 * W b a B x) + W b a B2 x) t := by
  rw [W_step a b ha hb poly_A2 t ht]
  have h0 : A2 0 = 0 := by norm_num [A2, A, countA]
  simp only [h0, zero_mul, zero_add, A2_succ]
  apply kernel_congr a t ht
  intro x hx
  rw [W_add b a hb ha (poly_add poly_one (poly_mul 2 poly_B)) poly_B2 x hx.1,
    W_add b a hb ha poly_one (poly_mul 2 poly_B) x hx.1, W_one b a hb ha x hx.1, W_mul]

private lemma W_B2_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : 0 ≤ t) :
    W a b B2 t = kernel a (W b a A2) t := by
  rw [W_step a b ha hb poly_B2 t ht]
  have h0 : B2 0 = 0 := by norm_num [B2, B, countB]
  simp only [h0, zero_mul, zero_add, B2_succ]

private noncomputable def rawA (a b t : ℝ) : ℝ := varA a b t + meanA a b t ^ 2
private noncomputable def rawB (a b t : ℝ) : ℝ := varB a b t + meanB a b t ^ 2

private lemma deriv_decay (k x : ℝ) :
    deriv (fun y => exp (-(k * y))) x = -(k * exp (-(k * x))) := by
  simpa only [neg_neg] using (hasDerivAt_neg_exp_mul_exp (r := k) (x := x)).fun_neg.deriv

private lemma deriv_scale (c x : ℝ) : deriv (HMul.hMul c : ℝ → ℝ) x = c := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul c).deriv

private lemma meanA_step (a b t : ℝ) (h : a + b ≠ 0) :
    meanA a b t = kernel a (fun x => 1 + meanB b a x) t := by
  have D (x : ℝ) : HasDerivAt (meanA a b)
      (a * (1 + meanB b a x) - a * meanA a b x) x := by
    have hD : DifferentiableAt ℝ (meanA a b) x := by unfold meanA; fun_prop
    have he : deriv (meanA a b) x = a * (1 + meanB b a x) - a * meanA a b x := by
      unfold meanA meanB
      simp only [show b + a = a + b by ring]
      simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, 
        deriv_div_const, deriv_id'', deriv_const, deriv_decay, deriv_scale]
      field_simp [h] <;> ring
    exact he ▸ hD.hasDerivAt
  simpa [meanA, mul_zero, exp_zero, sub_self, zero_div] using
    (ode_kernel a (f := meanA a b) (g := fun x => 1 + meanB b a x)
      (by unfold meanB; fun_prop) D t)

private lemma meanB_step (a b t : ℝ) (h : a + b ≠ 0) :
    meanB a b t = kernel a (meanA b a) t := by
  have D (x : ℝ) : HasDerivAt (meanB a b)
      (a * meanA b a x - a * meanB a b x) x := by
    have hD : DifferentiableAt ℝ (meanB a b) x := by unfold meanB; fun_prop
    have he : deriv (meanB a b) x = a * meanA b a x - a * meanB a b x := by
      unfold meanA meanB
      simp only [show b + a = a + b by ring]
      simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, 
        deriv_div_const, deriv_id'', deriv_const, deriv_decay, deriv_scale]
      field_simp [h] <;> ring
    exact he ▸ hD.hasDerivAt
  simpa [meanB, mul_zero, exp_zero, sub_self, zero_div] using
    (ode_kernel a (f := meanB a b) (g := meanA b a) (by unfold meanA; fun_prop) D t)

private lemma rawA_step (a b t : ℝ) (h : a + b ≠ 0) :
    rawA a b t = kernel a (fun x => (1 + 2 * meanB b a x) + rawB b a x) t := by
  have D (x : ℝ) : HasDerivAt (rawA a b)
      (a * ((1 + 2 * meanB b a x) + rawB b a x) - a * rawA a b x) x := by
    have hD : DifferentiableAt ℝ (rawA a b) x := by unfold rawA varA meanA; fun_prop
    have he : deriv (rawA a b) x = a * ((1 + 2 * meanB b a x) + rawB b a x) - a * rawA a b x := by
      unfold rawA rawB varA varB meanA meanB
      simp only [show b + a = a + b by ring]
      simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, 
        deriv_fun_pow, deriv_div_const, deriv_id'', deriv_const, deriv_decay, deriv_scale]
      norm_num only [Nat.reduceSub, pow_one]
      generalize hrate : a + b = d at h ⊢
      field_simp [h]
      subst d
      ring
    exact he ▸ hD.hasDerivAt
  have h0 : rawA a b 0 = 0 := by
    simp only [rawA, varA, meanA, mul_zero, neg_zero, exp_zero, sub_self, mul_one, zero_div,
      zero_add, add_zero]
    ring
  simpa [h0] using (ode_kernel a (f := rawA a b)
    (g := fun x => (1 + 2 * meanB b a x) + rawB b a x)
    (by unfold rawB varB meanB; fun_prop) D t)

private lemma rawB_step (a b t : ℝ) (h : a + b ≠ 0) :
    rawB a b t = kernel a (rawA b a) t := by
  have D (x : ℝ) : HasDerivAt (rawB a b)
      (a * rawA b a x - a * rawB a b x) x := by
    have hD : DifferentiableAt ℝ (rawB a b) x := by unfold rawB varB meanB; fun_prop
    have he : deriv (rawB a b) x = a * rawA b a x - a * rawB a b x := by
      unfold rawA rawB varA varB meanA meanB
      simp only [show b + a = a + b by ring]
      simp (disch := fun_prop) only [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, 
        deriv_fun_pow, deriv_div_const, deriv_id'', deriv_const, deriv_decay, deriv_scale]
      norm_num only [Nat.reduceSub, pow_one]
      generalize hrate : a + b = d at h ⊢
      field_simp [h]
      subst d
      ring
    exact he ▸ hD.hasDerivAt
  have h0 : rawB a b 0 = 0 := by
    simp only [rawB, varB, meanB, mul_zero, neg_zero, exp_zero, sub_self, mul_one, zero_div,
      zero_add, add_zero]
    ring
  simpa [h0] using (ode_kernel a (f := rawB a b) (g := rawA b a)
    (by unfold rawA varA meanA; fun_prop) D t)

private lemma W_means (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) :
    EqOn (W a b A) (meanA a b) (Icc 0 T) ∧ EqOn (W b a B) (meanB b a) (Icc 0 T) := by
  refine paired_eq a b T ha hb hT _ _ _ _ (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (by unfold meanA; fun_prop) (by unfold meanB; fun_prop)
    (W_cont a b ha hb poly_A T hT) (W_cont b a hb ha poly_B T hT)
    continuousOn_const continuousOn_const ?_ ?_ ?_ ?_
  · exact fun t ht => by simpa only [zero_add] using W_A_step a b ha hb t ht.1
  · exact fun t ht => by simpa only [zero_add] using W_B_step b a hb ha t ht.1
  · exact fun t _ => by simpa only [zero_add] using meanA_step a b t (add_pos ha hb).ne'
  · exact fun t _ => by simpa only [zero_add] using meanB_step b a t (add_pos hb ha).ne'

private lemma W_raws (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) :
    EqOn (W a b A2) (rawA a b) (Icc 0 T) ∧ EqOn (W b a B2) (rawB b a) (Icc 0 T) := by
  refine paired_eq a b T ha hb hT _ _ _ _ (fun _ => 0) (fun _ => 0)
    (fun x => 1 + 2 * meanB b a x) (fun _ => 0)
    (by unfold rawA varA meanA; fun_prop) (by unfold rawB varB meanB; fun_prop)
    (W_cont a b ha hb poly_A2 T hT) (W_cont b a hb ha poly_B2 T hT)
    (by unfold meanB; fun_prop) continuousOn_const ?_ ?_ ?_ ?_
  · intro t ht
    rw [zero_add, W_A2_step a b ha hb t ht.1]
    apply kernel_congr a t ht.1
    intro x hx
    rw [(W_means a b T ha hb hT).2 (show x ∈ Icc 0 T from ⟨hx.1, hx.2.trans ht.2⟩)]
  · exact fun t ht => by simpa only [zero_add] using W_B2_step b a hb ha t ht.1
  · exact fun t _ => by simpa only [zero_add] using rawA_step a b t (add_pos ha hb).ne'
  · exact fun t _ => by simpa only [zero_add] using rawB_step b a t (add_pos hb ha).ne'

private lemma count_moments (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
      (∀ k, 0 ≤ countMass a b t k) ∧
      HasSum (countMass a b t) 1 ∧
      HasSum (fun k => (countA k : ℝ) * countMass a b t k) (meanA a b t) ∧
      HasSum (fun k => (countB k : ℝ) * countMass a b t k) (meanB a b t) ∧
      HasSum (fun k => ((countA k : ℝ) - meanA a b t)^2 * countMass a b t k)
        (varA a b t) ∧
      HasSum (fun k => ((countB k : ℝ) - meanB a b t)^2 * countMass a b t k)
        (varB a b t) := by
  have h0 := (W_summable a b ha hb poly_one t ht).hasSum
  change HasSum _ (W a b (fun _ => 1) t) at h0
  rw [W_one a b ha hb t ht] at h0
  simp only [one_mul] at h0
  have ht' : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hs (w : ℕ → ℝ) (hw : PolyBound w) : HasSum (fun k => w k * countMass a b t k)
      (W a b w t) := (W_summable a b ha hb hw t ht).hasSum
  have hA := hs A poly_A
  have hB := hs B poly_B
  have hA2 := hs A2 poly_A2
  have hB2 := hs B2 poly_B2
  rw [(W_means a b t ha hb ht).1 ht'] at hA
  rw [(W_means b a t hb ha ht).2 ht'] at hB
  rw [(W_raws a b t ha hb ht).1 ht'] at hA2
  rw [(W_raws b a t hb ha ht).2 ht'] at hB2
  refine ⟨count_nonneg a b ha hb t ht, h0, hA, hB, ?_, ?_⟩
  · have h := (hA2.sub (hA.mul_left (2 * meanA a b t))).add (h0.mul_left (meanA a b t ^ 2))
    have hfun : (fun k => ((countA k : ℝ) - meanA a b t)^2 * countMass a b t k) =
        fun k => A2 k * countMass a b t k - 2 * meanA a b t * (A k * countMass a b t k) +
          meanA a b t ^ 2 * countMass a b t k := by
      funext k
      unfold A2 A
      ring
    rw [hfun, show varA a b t =
      rawA a b t - 2 * meanA a b t * meanA a b t + meanA a b t ^ 2 * 1 by unfold rawA; ring]
    exact h
  · have h := (hB2.sub (hB.mul_left (2 * meanB a b t))).add (h0.mul_left (meanB a b t ^ 2))
    have hfun : (fun k => ((countB k : ℝ) - meanB a b t)^2 * countMass a b t k) =
        fun k => B2 k * countMass a b t k - 2 * meanB a b t * (B k * countMass a b t k) +
          meanB a b t ^ 2 * countMass a b t k := by
      funext k
      unfold B2 B
      ring
    rw [hfun, show varB a b t =
      rawB a b t - 2 * meanB a b t * meanB a b t + meanB a b t ^ 2 * 1 by unfold rawB; ring]
    exact h
private lemma count_marginals (a b t : ℝ) (n : ℕ) :
    (∑' k, if countA k = n then countMass a b t k else 0) = pmfA a b t n ∧
    (∑' k, if countB k = n then countMass a b t k else 0) = pmfB a b t n := by
  classical
  constructor
  · by_cases h : n = 0
    · subst n
      rw [tsum_eq_sum (s := {0})]
      · simp [countA, pmfA]
      · intro k hk
        have h : countA k ≠ 0 := by
          simp only [Finset.mem_singleton] at hk
          unfold countA
          omega
        rw [if_neg h]
    · rw [tsum_eq_sum (s := {2 * n, 2 * n - 1})]
      · rw [Finset.sum_pair (show 2 * n ≠ 2 * n - 1 by omega)]
        have h₁ : countA (2 * n) = n := by unfold countA; omega
        have h₂ : countA (2 * n - 1) = n := by unfold countA; omega
        simp [pmfA, h, h₁, h₂]
      · intro k hk
        have h' : countA k ≠ n := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          unfold countA
          omega
        rw [if_neg h']
  · rw [tsum_eq_sum (s := {2 * n, 2 * n + 1})]
    · rw [Finset.sum_pair (show 2 * n ≠ 2 * n + 1 by omega)]
      have h₁ : countB (2 * n) = n := by unfold countB; omega
      have h₂ : countB (2 * n + 1) = n := by unfold countB; omega
      simp [pmfB, h₁, h₂]
    · intro k hk
      have h : countB k ≠ n := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        unfold countB
        omega
      rw [if_neg h]

private lemma later_duration {n : ℕ} (r : Fin n → ℝ) (s t q : ℝ)
    (hr : ∀ i, 0 < r i) (hs : 0 < s) (hq : 0 < q) (ht : censored r s t univ ≠ 0)
    (U : Set ℝ) :
    ((censored r s t).prod (expMeasure q)) (univ ×ˢ U) / censored r s t univ =
      expMeasure q U := by
  letI := isProbabilityMeasure_expMeasure hq
  have hfin : censored r s t univ ≠ ∞ := by
    rw [← show Measure.map Prod.fst (censored r s t) univ = censored r s t univ by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ],
      censored_fst r s t hs, completed_mass r s t hr]
    split_ifs <;> simp
  rw [Measure.prod_prod, mul_comm, ENNReal.mul_div_cancel_right ht hfin]

end OMA.P_mo_458433_c3

open OMA.P_mo_458433_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_458433_c3.main := by
  exact ⟨matrix_mass_eq, count_marginals, count_moments,
    fun _ r s t _ hs => censored_fst r s t hs,
    fun _ r s t hr _ => completed_mass r s t hr,
    fun _ r j s t hr _ => completed_cond r j s t hr,
    fun _ r s t hr hs => censored_cond r s t hr hs,
    fun _ r s t q hr hs hq => later_duration r s t q hr hs hq⟩
