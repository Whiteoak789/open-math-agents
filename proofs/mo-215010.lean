import OMAStatements.S_mo_215010
noncomputable section
open OMA.S_mo_215010 Set Filter Metric MeasureTheory
open scoped Topology ContDiff

def diag (d : Mode → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖d i‖ ≤ C) : H →L[ℂ] H :=
  lp.mapCLM 2 (fun i => .mul ℂ ℂ (d i)) hC fun i => (ContinuousLinearMap.opNorm_mul_apply_le ..).trans (h i)

def uni (d : Mode → ℂ) (h : ∀ i, ‖d i‖ = 1) : H ≃ₗᵢ[ℂ] H :=
  have ne i : d i ≠ 0 := norm_ne_zero_iff.mp (by simp [h])
  { (diag d 1 zero_le_one fun i => (h i).le).toLinearMap with
    invFun := diag (fun i => (d i)⁻¹) 1 zero_le_one fun i => by simp [h]
    left_inv := fun _ => lp.ext <| funext fun i => inv_mul_cancel_left₀ (ne i) _
    right_inv := fun _ => lp.ext <| funext fun i => mul_inv_cancel_left₀ (ne i) _
    norm_map' := fun _ => le_antisymm (lp.norm_mono two_ne_zero fun i => by simp [diag,h])
      (lp.norm_mono two_ne_zero fun i => by simp [diag,h]) }

theorem spectral {T : H →L[ℂ] H} {d : Mode → ℂ} (ht : ∀ x i, T x i = d i*x i) :
    spectrum ℂ T = closure (range d) := by
  have eval (z) (x : H) (i) : (algebraMap ℂ (H →L[ℂ] H) z - T) x i = (z-d i)*x i := by
    change z*x i - T x i = _
    rw [ht,sub_mul]
  refine Subset.antisymm (fun z hz => by_contra fun out => ?_) (closure_minimal ?_ (spectrum.isClosed _))
  · rw [Metric.mem_closure_range_iff] at out
    push Not at out
    obtain ⟨ε,pos,far⟩ := out
    have sep i : ε ≤ ‖z-d i‖ := (far i).trans_eq (dist_eq_norm ..)
    have nz i : z-d i ≠ 0 := norm_pos_iff.mp (pos.trans_le (sep i))
    exact spectrum.notMem_iff.mpr (ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨fun x y e => lp.ext <| funext fun i => mul_left_cancel₀ (nz i) (by rw [← eval,← eval,e]),
      fun x => ⟨diag (fun i => (z-d i)⁻¹) ε⁻¹ (inv_nonneg.mpr pos.le) (fun i => norm_inv (z-d i) ▸ inv_anti₀ pos (sep i)) x,
        lp.ext <| funext fun i => (eval ..).trans (mul_inv_cancel_left₀ (nz i) _)⟩⟩) hz
  · rintro _ ⟨i,rfl⟩ no
    obtain ⟨x,hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp no).2 (lp.single (E := fun _ : Mode => ℂ) 2 i 1)
    simpa [hx] using eval (d i) x i

theorem wpos (l : ℕ) : 0 < weight l := Real.sqrt_pos.mpr (by positivity)

theorem large : Tendsto (fun n : ℕ => weight (n+1)) atTop atTop :=
  tendsto_atTop_mono (fun n => Real.le_sqrt_of_sq_le (by nlinarith : ((n+1 : ℕ) : ℝ)^2 ≤ _))
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem ratioBound (i : Mode) : |ratio i| ≤ 1 := by
  have h := Nat.cast_le (α := ℝ).mpr i.valid
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  rw [ratio,abs_div,abs_of_pos (wpos _),div_le_one (wpos _)]
  exact h.trans (Real.le_sqrt_of_sq_le (by nlinarith))

def phase (i : Mode) : ℂ := if i.order < 0 then Complex.I else -Complex.I
def flp (i : Mode) : ℂ := if i.order = 1 then Complex.I else phase i

theorem phaseUnit (i : Mode) : ‖phase i‖ = 1 := by unfold phase; split <;> simp
theorem flipUnit (i : Mode) : ‖flp i‖ = 1 := by unfold flp; split <;> simp [phaseUnit]

theorem posDiag (i : Mode) : phase i * symbol i = (|ratio i| : ℝ) := by
  unfold phase symbol
  split_ifs with hm
  · rw [abs_of_neg (show ratio i < 0 from div_neg_of_neg_of_pos (by exact_mod_cast hm) (wpos _))]
    simp [← mul_assoc]
  · rw [abs_of_nonneg (show 0 ≤ ratio i from div_nonneg (by exact_mod_cast le_of_not_gt hm) (wpos _).le)]
    simp [← mul_assoc]

theorem memSeg (i : Mode) : phase i * symbol i ∈ segment01 :=
  posDiag i ▸ ⟨_,⟨abs_nonneg _,ratioBound i⟩,rfl⟩

theorem phaseEntry (i : Mode) (h : i.order = 1) : flp i * symbol i = ((-(1/weight i.degree):ℝ):ℂ) := by
  simp [flp,h,symbol,ratio,← mul_assoc]

theorem segDense (p : Mode → ℂ) (h : ∀ i, i.order ≤ 0 → p i = (|ratio i| : ℝ)) :
    segment01 ⊆ closure (range p) := by
  rintro _ ⟨t,ht,rfl⟩
  refine mem_closure_of_tendsto ((Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_nat_floor_mul_div_atTop ht.1).comp large)) (.of_forall fun n => ?_)
  have : t*weight (n+1) < (n+2 : ℕ) := (mul_le_of_le_one_left (wpos _).le ht.2).trans_lt
    ((Real.sqrt_lt' (by positivity)).mpr (by push_cast; nlinarith))
  have := (Nat.floor_lt' (by omega)).mpr this
  refine ⟨⟨n+1,-⌊t*weight (n+1)⌋₊,by omega⟩,?_⟩
  rw [h _ (by simp)]
  simp [ratio,abs_div,abs_of_pos (wpos _)]

theorem segCompact : IsCompact segment01 := isCompact_Icc.image Complex.continuous_ofReal

theorem segZero : (0:ℂ) ∈ segment01 := ⟨0,by simp,rfl⟩

theorem spikeLim : Tendsto spike atTop (𝓝 0) := by
  unfold spike
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop large).neg

theorem spikeInj : Function.Injective spike := Complex.ofReal_injective.comp <|
  StrictMono.injective (f := fun k : ℕ => -(1/weight (k+1))) fun n m h =>
    neg_lt_neg (one_div_lt_one_div_of_lt (wpos _) (Real.sqrt_lt_sqrt (by positivity) (by gcongr)))

theorem spikeNotSeg (n : ℕ) : spike n ∉ segment01 := by
  rintro ⟨t,ht,eq⟩
  linarith [ht.1,Complex.ofReal_injective eq,one_div_pos.mpr (wpos (n+1))]

theorem withSpikesClosed {v : ℕ → ℂ} (lim : Tendsto v atTop (𝓝 0)) :
    IsClosed (segment01 ∪ range v) := by
  have := (segCompact.union lim.isCompact_insert_range).isClosed
  rwa [union_insert,insert_eq_of_mem (mem_union_left _ segZero)] at this

theorem flipClosure : closure (range fun i => flp i*symbol i) = segment01 ∪ range spike := by
  refine (closure_minimal (range_subset_iff.mpr fun i => ?_) (withSpikesClosed spikeLim)).antisymm
    (union_subset (segDense _ fun i _ => by rw [flp,if_neg (by omega),posDiag]) ?_)
  · by_cases h : i.order = 1
    · have v := i.valid
      rw [h] at v
      refine .inr ⟨i.degree-1,?_⟩
      rw [phaseEntry i h,spike,Nat.sub_add_cancel (show 1 ≤ i.degree from v)]
    · rw [flp,if_neg h]
      exact .inl (memSeg i)
  · rintro _ ⟨n,rfl⟩
    exact subset_closure ⟨⟨n+1,1,by simp⟩,phaseEntry _ rfl⟩

theorem punctured (n : ℕ) : ∃ K : Set ℂ, IsClosed K ∧ spike n ∉ K ∧
    segment01 ∪ range spike ⊆ {spike n} ∪ K := by
  refine ⟨_,withSpikesClosed (v := Function.update spike n 0) (spikeLim.congr' ((eventually_gt_atTop n).mono
    fun k hk => (Function.update_of_ne hk.ne' ..).symm)),?_,?_⟩
  · rintro (h|⟨k,eq⟩)
    · exact spikeNotSeg n h
    · rw [Function.update_apply] at eq
      split_ifs at eq with hk
      · exact spikeNotSeg n (eq ▸ segZero)
      · exact hk (spikeInj eq)
  · rintro _ (h|⟨k,rfl⟩)
    · exact .inr (.inl h)
    · obtain rfl | hk := eq_or_ne k n
      · exact .inl rfl
      · exact .inr (.inr ⟨k,Function.update_of_ne hk ..⟩)

theorem component (n : ℕ) : connectedComponentIn (segment01 ∪ range spike) (spike n) = {spike n} := by
  have base := mem_connectedComponentIn (show spike n ∈ segment01 ∪ range spike from .inr (mem_range_self n))
  obtain ⟨K,closed,miss,cover⟩ := punctured n
  have sub := (connectedComponentIn_subset (segment01 ∪ range spike) (spike n)).trans cover
  refine Subset.antisymm (fun z hz => by_contra fun out => ?_) (singleton_subset_iff.mpr base)
  obtain ⟨w,_,rfl,hw⟩ := isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn _ _
    isClosed_singleton closed sub ⟨_,base,rfl⟩ ⟨z,hz,(sub hz).resolve_left out⟩
  exact miss hw

theorem sphereResult : sphereAnswer := by
  refine ⟨fun A i x => ((((hasDerivAt_id x).ofReal_comp.const_mul _).cexp).const_mul A).congr_deriv
    (by simp [OMA.S_mo_215010.harmonic]; ring),fun c i => ?_,?_⟩
  · have nz : (weight i.degree : ℂ) ≠ 0 := by exact_mod_cast (wpos _).ne'
    simp only [symbol,ratio,Complex.ofReal_div,Complex.ofReal_intCast]
    field_simp
  let D := diag symbol 1 zero_le_one fun i => by simpa [symbol] using ratioBound i
  have comp (T : H →L[ℂ] H) (d : Mode → ℂ) (ht : ∀ x i, T x i = d i*x i) :
      spectrum ℂ (T.comp D) = closure (range fun i => d i*symbol i) :=
    spectral fun _ _ => (ht ..).trans (mul_assoc ..).symm
  have neg := (comp (uni flp flipUnit).toContinuousLinearEquiv.toContinuousLinearMap flp fun _ _ => rfl).trans flipClosure
  exact ⟨D,uni phase phaseUnit,uni flp flipUnit,fun _ _ => rfl,(comp _ phase fun _ _ => rfl).trans
    ((closure_minimal (range_subset_iff.mpr memSeg) segCompact.isClosed).antisymm (segDense _ fun i _ => posDiag i)),neg,fun n => neg ▸ component n,spikeInj,comp⟩

def move (a : Plane) (f : Plane → ℝ) (x : Plane) := f (x+a)

theorem partMove (a v : Plane) (f : Plane → ℝ) :
    partialD v (move a f) = move a (partialD v f) :=
  funext fun _ => DFunLike.congr_fun (fderiv_comp_add_right a) v

theorem smoothPart {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (v : Plane) : ContDiff ℝ ∞ (partialD v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem sobMove (a : Plane) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : sob2 (move a f) = sob2 f := by
  have h {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) : ltwo (move a g) = ltwo g := congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hg.continuous.aestronglyMeasurable (measurePreserving_add_right volume a))
  simp only [sob2,sob1,dx,dy,partMove,h hf,h (smoothPart hf _),h (smoothPart (smoothPart hf _) _)]

theorem planeResult : planeAnswer := by
  intro C _
  let cutoff : ContDiffBump (0:Plane) := default
  let test (x : Plane) : ℝ := cutoff x * x.2
  have sm : ContDiff ℝ ∞ test := cutoff.contDiff.mul contDiff_snd
  have cp : HasCompactSupport test := cutoff.hasCompactSupport.mul_right
  let N := C*sob2 test+1
  let g := move (-N,0) test
  have sg : ContDiff ℝ ∞ g := sm.comp (contDiff_id.add contDiff_const)
  have cg : HasCompactSupport g := cp.comp_homeomorph (Homeomorph.addRight _)
  have cr : HasCompactSupport (rotation g) := .intro cg fun x hx => by
    simp [OMA.S_mo_215010.rotation,dx,dy,partialD,fderiv_of_notMem_tsupport ℝ hx]
  have sr : Continuous (rotation g) := (continuous_snd.neg.mul (smoothPart sg (1,0)).continuous).add
    (continuous_fst.mul (smoothPart sg (0,1)).continuous)
  let Q : Set Plane := Ioo N (N+1) ×ˢ Ioo (0:ℝ) 1
  have eq : ∀ z ∈ Q, g z = z.2 := fun z hz => by
    have d : z+(-N,0) ∈ closedBall (0:Plane) 1 := by
      rw [mem_closedBall_zero_iff]
      refine max_le (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) <;> dsimp <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2]
    simp [g,move,test,cutoff.one_of_mem_closedBall d]
  have rv : ∀ z ∈ Q, rotation g z = z.1 := fun z hz => by
    have he : g =ᶠ[𝓝 z] Prod.snd := eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz) eq
    simp [OMA.S_mo_215010.rotation,dx,dy,partialD,he.fderiv_eq,fderiv_snd]
  have bound := le_eLpNorm_of_bddBelow (μ := volume) (p := 2) (f := rotation g) (s := Q) two_ne_zero (by simp)
    N.toNNReal (measurableSet_Ioo.prod measurableSet_Ioo) (ae_of_all _ fun z hz => by
      rw [Real.toNNReal_le_iff_le_coe,rv z hz]
      exact hz.1.1.le.trans (Real.le_norm_self _))
  rw [show volume Q = 1 by simp [Q,Measure.volume_eq_prod],ENNReal.one_rpow,ENNReal.smul_def,smul_eq_mul,mul_one] at bound
  have b : C*sob2 test+1 ≤ ltwo (rotation g) := (Real.le_coe_toNNReal N).trans
    (ENNReal.toReal_mono (sr.memLp_of_hasCompactSupport cr).2.ne bound)
  refine ⟨g,sg,cg,?_⟩
  have h0 (f) : 0 ≤ ltwo f := ENNReal.toReal_nonneg
  unfold sob1
  rw [show sob2 g = sob2 test from sobMove _ sm]
  linarith [h0 (dx (rotation g)),h0 (dy (rotation g))]

theorem OMA.solution : type_of% @OMA.S_mo_215010.main :=
  by
  refine ⟨planeResult,sphereResult,fun θ φ => ?_,
    (isConnected_Icc zero_le_one).image _ Complex.continuous_ofReal.continuousOn,fun n => ?_⟩
  · dsimp only [spherePoint]
    refine ⟨?_,?_,fun t => by simp [← add_assoc,Real.cos_add_two_pi,Real.sin_add_two_pi]⟩
    · linear_combination Real.sin θ^2*Real.sin_sq_add_cos_sq φ+Real.sin_sq_add_cos_sq θ
    · have a := (hasDerivAt_id (0:ℝ)).const_add φ
      convert (a.cos.const_mul (Real.sin θ)).prodMk ((a.sin.const_mul (Real.sin θ)).prodMk (hasDerivAt_const (0:ℝ) (Real.cos θ))) using 1 <;> simp
  · obtain ⟨K,hK,miss,cover⟩ := punctured n
    exact ⟨Kᶜ,hK.isOpen_compl,miss,Subset.antisymm (fun _ hz => (cover hz.2).resolve_right hz.1)
      (singleton_subset_iff.mpr ⟨miss,.inr (mem_range_self n)⟩)⟩
end
