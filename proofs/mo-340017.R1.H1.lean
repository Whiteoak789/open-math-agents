import OMAReductions.R_mo_340017_R1
import Mathlib

/-!
# The Fermat quartic surface is simply connected

Target: `mo-340017.R1.H1`, a step of the reduction `reductions/mo-340017.R1.lean`.
Question: https://mathoverflow.net/questions/340017

**The result is known.** It is a case of the Lefschetz hyperplane theorem: a smooth complex surface in projective three-space is
simply connected. No novelty is claimed. This step alone does not answer the question, which also needs the steps H2 and H3 of the
reduction; the reduction calls H3 open.

The surface is the set of orthogonal projections `z z*` with `|z| = 1` and `∑ z i ^ 4 = 0`. The proof is elementary and uses neither
the Lefschetz theorem nor Morse theory.

1. `Frm4.sc_cover`: a space is simply connected if it has an open cover by simply connected sets with a common point whose pairwise
   intersections are path-connected. This is the easy part of the Seifert-van Kampen theorem.
2. `Frm4.L a w` is the fourth root of `w` near `a`. It is continuous as long as `w / a ^ 4` is not a negative real number and
   `w = 0` where `a = 0` (`Frm4.L_cont`).
3. The affine surface `F`, given by `a ^ 4 + b ^ 4 + c ^ 4 = -1`, deforms onto the part `J` where all three fourth powers are real and
   nonpositive, along straight lines in the fourth powers (`Frm4.F_sc`). This is the method of Pham for Brieskorn varieties.
   `J` is the join of three sets of four points. It is covered by four open sets that deform onto cones, and two of them meet in a set
   that deforms onto a connected graph (`Frm4.J_sc`).
4. The four sets `z i ≠ 0` are copies of `F`, and two of them meet in the part of `F` where one coordinate is not zero. Explicit paths
   connect that part (`Frm4.D_pc`). So step 1 applies again (`Frm4.Q_sc`).
-/

/-! ### Part: covers, retracts and paths -/
section
open Set Topology
open scoped unitInterval
namespace Frm4

/-- Two paths inside a simply connected set are homotopic in the whole space. -/
lemma sc_hom {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsSimplyConnected U) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : p.Homotopic q := by
  have := hU.simplyConnectedSpace
  have hx : x ∈ U := by simpa using hp 0
  have hy : y ∈ U := by simpa using hp 1
  let p' : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ := ⟨⟨fun t => ⟨p t, hp t⟩, by fun_prop⟩, by simp, by simp⟩
  let q' : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ := ⟨⟨fun t => ⟨q t, hq t⟩, by fun_prop⟩, by simp, by simp⟩
  exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨Subtype.val, continuous_subtype_val⟩

/-- An open cover by simply connected sets with a common point and path-connected pairwise
intersections: the space is simply connected. -/
theorem sc_cover {X ι : Type*} [TopologicalSpace X] (U : ι → Set X) (x₀ : X)
    (ho : ∀ i, IsOpen (U i)) (hs : ∀ i, IsSimplyConnected (U i)) (h0 : ∀ i, x₀ ∈ U i)
    (hc : ∀ x, ∃ i, x ∈ U i) (hi : ∀ i j, IsPathConnected (U i ∩ U j)) :
    SimplyConnectedSpace X := by
  have good : ∀ {y : X} (q q' : Path x₀ y), (∃ i, ∀ t, q t ∈ U i) → (∃ i, ∀ t, q' t ∈ U i) →
      q.Homotopic q' := by
    rintro y q q' ⟨i, hq⟩ ⟨j, hq'⟩
    have hy : y ∈ U i ∩ U j := ⟨by simpa using hq 1, by simpa using hq' 1⟩
    obtain ⟨r, hr⟩ := (hi i j).joinedIn x₀ ⟨h0 i, h0 j⟩ y hy
    exact (sc_hom (hs i) q r hq fun t => (hr t).1).trans
      (sc_hom (hs j) r q' (fun t => (hr t).2) hq')
  have ex : ∀ (i : ι) (y : X), y ∈ U i → ∃ q : Path x₀ y, ∀ t, q t ∈ U i := fun i y hy =>
    (hs i).isPathConnected.joinedIn x₀ (h0 i) y hy
  have main : ∀ {a b : X} (γ : Path a b) (q : Path x₀ a) (q' : Path x₀ b),
      (∃ i, ∀ t, q t ∈ U i) → (∃ i, ∀ t, q' t ∈ U i) → (q.trans γ).Homotopic q' := by
    intro a b γ
    obtain ⟨t, t0, tm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i => γ ⁻¹' U i) (fun i => (ho i).preimage γ.continuous)
      (fun s _ => mem_iUnion.2 (hc (γ s)))
    have step : ∀ m, ∀ (q : Path x₀ (γ (t 0))) (q' : Path x₀ (γ (t m))),
        (∃ i, ∀ t, q t ∈ U i) → (∃ i, ∀ t, q' t ∈ U i) →
        (q.trans (γ.subpath (t 0) (t m))).Homotopic q' := by
      intro m
      induction m with
      | zero =>
        intro q q' h h'
        rw [Path.subpath_self]
        exact (Path.Homotopic.symm ⟨(Path.Homotopy.transRefl q).symm⟩).trans (good q q' h h')
      | succ m ih =>
        intro q q' h h'
        obtain ⟨i, hi'⟩ := ht m
        have hle := tm (Nat.le_succ m)
        obtain ⟨r, hr⟩ := ex i (γ (t m)) (hi' ⟨le_rfl, hle⟩)
        have hsub : ∀ s, γ.subpath (t m) (t (m+1)) s ∈ U i := by
          intro s
          have : γ.subpath (t m) (t (m+1)) s ∈ range (γ.subpath (t m) (t (m+1))) := ⟨s, rfl⟩
          rw [Path.range_subpath_of_le _ _ _ hle] at this
          obtain ⟨u, hu, hu'⟩ := this
          rw [← hu']; exact hi' hu
        have e1 : (q.trans (γ.subpath (t 0) (t (m+1)))).Homotopic
            (q.trans ((γ.subpath (t 0) (t m)).trans (γ.subpath (t m) (t (m+1))))) :=
          Path.Homotopic.hcomp (.refl _)
            (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩)
        have e2 : (q.trans ((γ.subpath (t 0) (t m)).trans (γ.subpath (t m) (t (m+1))))).Homotopic
            ((q.trans (γ.subpath (t 0) (t m))).trans (γ.subpath (t m) (t (m+1)))) :=
          Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩
        have e3 := Path.Homotopic.hcomp (ih q r h ⟨i, hr⟩)
          (Path.Homotopic.refl (γ.subpath (t m) (t (m+1))))
        refine ((e1.trans e2).trans e3).trans (good _ _ ⟨i, fun s => ?_⟩ h')
        rw [Path.trans_apply]
        split_ifs
        exacts [hr _, hsub _]
    have step' := step n
    rw [t0, hn n le_rfl] at step'
    intro q q' h h'
    have := step' (q.cast rfl γ.source) (q'.cast rfl γ.target) h h'
    rw [Path.subpath_zero_one] at this
    have := this.pathCast rfl γ.target.symm
    convert this using 1 <;> (ext s; simp [Path.trans_apply])
  rw [simply_connected_iff_paths_homotopic']
  have pc : ∀ y, Joined x₀ y := fun y => by
    obtain ⟨i, hi⟩ := hc y
    obtain ⟨q, _⟩ := ex i y hi
    exact ⟨q⟩
  refine ⟨⟨⟨x₀⟩, fun x y => (pc x).symm.trans (pc y)⟩, fun {x y} p p' => ?_⟩
  obtain ⟨i, hx⟩ := hc x
  obtain ⟨j, hy⟩ := hc y
  obtain ⟨q, hq⟩ := ex i x hx
  obtain ⟨q', hq'⟩ := ex j y hy
  have h := (main p q q' ⟨i, hq⟩ ⟨j, hq'⟩).trans (main p' q q' ⟨i, hq⟩ ⟨j, hq'⟩).symm
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans] at h
  rw [← Path.Homotopic.Quotient.eq]
  have h2 := congrArg (fun z => (Path.Homotopic.Quotient.mk q).symm.trans z) h
  simpa [← Path.Homotopic.Quotient.trans_assoc] using h2

/-- A set that deforms inside itself onto a simply connected subset is simply connected. -/
theorem sc_retract {V : Type*} [TopologicalSpace V] {S T : Set V} (hTS : T ⊆ S) (H : ℝ × V → V)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ S)) (h0 : ∀ x ∈ S, H (0, x) = x)
    (h1 : ∀ x ∈ S, H (1, x) ∈ T) (hS : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ S, H (t, x) ∈ S)
    (hT : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ T, H (t, x) ∈ T) (sT : IsSimplyConnected T) :
    IsSimplyConnected S := by
  have := sT.simplyConnectedSpace
  have cH : Continuous fun p : I × S => H ((p.1 : ℝ), (p.2 : V)) :=
    hH.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let r : C(S, T) := ⟨fun x => ⟨H (1, x), h1 x x.2⟩,
    (cH.comp (continuous_const.prodMk continuous_id : Continuous fun x : S => ((1 : I), x))).subtype_mk _⟩
  let i : C(T, S) := ⟨fun x => ⟨x, hTS x.2⟩, by fun_prop⟩
  let A : ContinuousMap.Homotopy (ContinuousMap.id S) (i.comp r) :=
    { toFun := fun p => ⟨H (p.1, p.2), hS _ p.1.2 _ p.2.2⟩
      continuous_toFun := cH.subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x x.2)
      map_one_left := fun x => rfl }
  let B : ContinuousMap.Homotopy (ContinuousMap.id T) (r.comp i) :=
    { toFun := fun p => ⟨H (p.1, p.2), hT _ p.1.2 _ p.2.2⟩
      continuous_toFun := (cH.comp (by fun_prop : Continuous fun p : I × T =>
        ((p.1, (⟨p.2, hTS p.2.2⟩ : S)) : I × S))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x (hTS x.2))
      map_one_left := fun x => rfl }
  let e : ContinuousMap.HomotopyEquiv S T := ⟨r, i, ⟨A.symm⟩, ⟨B.symm⟩⟩
  exact e.simplyConnectedSpace

lemma sc_point {V : Type*} [TopologicalSpace V] (x : V) : IsSimplyConnected ({x} : Set V) := by
  have : ContractibleSpace ({x} : Set V) := inferInstance
  exact (inferInstance : SimplyConnectedSpace ({x} : Set V))

/-- A path in a set from a function on the unit interval. -/
lemma joined_of {V : Type*} [TopologicalSpace V] {S : Set V} (f : ℝ → V)
    (hf : ContinuousOn f (Icc 0 1)) (hS : ∀ t ∈ Icc (0:ℝ) 1, f t ∈ S) :
    JoinedIn S (f 0) (f 1) := by
  refine JoinedIn.ofLine hf rfl rfl ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hS t ht
end Frm4
end

/-! ### Part: continuous fourth roots -/
section
open Set Topology Filter Complex
namespace Frm4

/-- The fourth root of `w` near `a`. -/
noncomputable def L (a w : ℂ) : ℂ := a * (w / a ^ 4) ^ (1 / 4 : ℂ)

lemma L_pow {a w : ℂ} (h : a = 0 → w = 0) : L a w ^ 4 = w := by
  by_cases ha : a = 0
  · simp [L, ha, h ha]
  · have : ((w / a ^ 4) ^ (1 / 4 : ℂ)) ^ 4 = w / a ^ 4 := by
      have := Complex.cpow_nat_inv_pow (w / a ^ 4) (n := 4) (by norm_num)
      simpa [one_div] using this
    rw [L, mul_pow, this]
    field_simp

lemma L_self (a : ℂ) : L a (a ^ 4) = a := by
  by_cases ha : a = 0
  · simp [L, ha]
  · simp [L, div_self (pow_ne_zero 4 ha)]

lemma L_zero (a : ℂ) : L a 0 = 0 := by
  simp [L]

lemma L_real {a w : ℂ} (c : ℝ) (hc : 0 ≤ c) (h : w = c * a ^ 4) :
    L a w = ((c ^ (1 / 4 : ℝ) : ℝ) : ℂ) * a := by
  by_cases ha : a = 0
  · simp [L, ha]
  · have : w / a ^ 4 = (c : ℂ) := by rw [h]; field_simp
    rw [L, this, mul_comm, Complex.ofReal_cpow hc]
    norm_num

/-- The angle condition under which `L` is continuous. -/
def Ok (a w : ℂ) : Prop := (a = 0 → w = 0) ∧ (a ≠ 0 → 0 ≤ (w / a ^ 4).re ∨ (w / a ^ 4).im ≠ 0)

lemma L_cont {T : Type*} [TopologicalSpace T] {s : Set T} {a w : T → ℂ} (ha : ContinuousOn a s)
    (hw : ContinuousOn w s) (h : ∀ x ∈ s, Ok (a x) (w x)) :
    ContinuousOn (fun x => L (a x) (w x)) s := by
  intro x hx
  by_cases h0 : a x = 0
  · have hw0 := (h x hx).1 h0
    have e : L (a x) (w x) = 0 := by simp [L, h0]
    rw [ContinuousWithinAt, e, tendsto_zero_iff_norm_tendsto_zero]
    have h4 : Tendsto (fun y => ‖L (a y) (w y)‖ ^ 4) (𝓝[s] x) (𝓝 0) := by
      have : Tendsto (fun y => ‖w y‖) (𝓝[s] x) (𝓝 0) := by
        have := (hw x hx).norm
        rwa [ContinuousWithinAt, hw0, norm_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← norm_pow, L_pow (h y hy).1]
    have h5 := h4.rpow_const (p := (1/4 : ℝ)) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h5
    refine h5.congr fun y => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  · refine (ha x hx).mul ?_
    have c1 : ContinuousWithinAt (fun y => w y / a y ^ 4) s x :=
      (hw x hx).div ((ha x hx).pow 4) (pow_ne_zero 4 h0)
    have c2 : ContinuousAt (fun z : ℂ => z ^ (1 / 4 : ℂ)) (w x / a x ^ 4) :=
      Complex.continuousAt_cpow_const_of_re_pos ((h x hx).2 h0) (by norm_num)
    exact c2.comp_continuousWithinAt (f := fun y => w y / a y ^ 4) c1

lemma ok_real {a w : ℂ} (c : ℝ) (hc : 0 ≤ c) (h : w = c * a ^ 4) : Ok a w := by
  refine ⟨fun ha => by simp [h, ha], fun ha => Or.inl ?_⟩
  have : w / a ^ 4 = (c : ℂ) := by rw [h]; field_simp
  rw [this]; simpa using hc

/-- Real fourth root. -/
noncomputable def q (x : ℝ) : ℝ := x ^ (1 / 4 : ℝ)
lemma q_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ q x := Real.rpow_nonneg h _
lemma q_pow {x : ℝ} (h : 0 ≤ x) : q x ^ 4 = x := by
  rw [q, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
lemma q_zero : q 0 = 0 := Real.zero_rpow (by norm_num)
lemma q_one : q 1 = 1 := Real.one_rpow _
lemma q_cont : Continuous q := Real.continuous_rpow_const (by norm_num)
lemma q_powC {x : ℝ} (h : 0 ≤ x) : (q x : ℂ) ^ 4 = x := by exact_mod_cast q_pow h
lemma L_q {a w : ℂ} (c : ℝ) (hc : 0 ≤ c) (h : w = c * a ^ 4) : L a w = (q c : ℂ) * a :=
  L_real c hc h

lemma ok_of {a w : ℂ} (h0 : a = 0 → w = 0)
    (h : 0 ≤ w.re * (a ^ 4).re + w.im * (a ^ 4).im) : Ok a w := by
  refine ⟨h0, fun _ => Or.inl ?_⟩
  rw [Complex.div_re, ← add_div]
  exact div_nonneg h (Complex.normSq_nonneg _)

lemma root_ex : ∃ z : ℂ, z ^ 4 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)

/-- Polar form of a number whose fourth power is real and nonpositive. -/
lemma polar {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : x ^ 4 = -(r : ℂ)) :
    ∃ α : ℂ, α ^ 4 = -1 ∧ x = (q r : ℂ) * α := by
  rcases hr.eq_or_lt with rfl | hr'
  · obtain ⟨z, hz⟩ := root_ex
    exact ⟨z, hz, by simpa [q_zero] using h⟩
  · have hq : (q r : ℂ) ^ 4 = r := q_powC hr
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
    have h0 : (q r : ℂ) ≠ 0 := fun e => by rw [e] at hq; exact hrC (by simpa using hq.symm)
    refine ⟨x / q r, ?_, by field_simp⟩
    rw [div_pow, hq, h]; field_simp

/-- Two fourth roots of `-1` differ by a power of `i`. -/
lemma roots4 {z ζ : ℂ} (hz : z ^ 4 = -1) (h : ζ ^ 4 = -1) :
    z = ζ ∨ z = I * ζ ∨ z = I * (I * ζ) ∨ z = I * (I * (I * ζ)) := by
  have e : (z - ζ) * ((z - I * ζ) * ((z + ζ) * (z + I * ζ))) = 0 := by
    linear_combination hz - h + (z ^ 2 * ζ ^ 2 - ζ ^ 4) * (-1 : ℂ) * I_sq
  have i2 : ∀ w : ℂ, I * (I * w) = -w := fun w => by rw [← mul_assoc, I_mul_I]; ring
  rcases mul_eq_zero.1 e with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inr (Or.inl (sub_eq_zero.1 h))
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inr (Or.inr (Or.inl (by rw [i2]; exact eq_neg_of_add_eq_zero_left h)))
  · exact Or.inr (Or.inr (Or.inr (by rw [i2]; exact eq_neg_of_add_eq_zero_left h)))
end Frm4
end

/-! ### Part: the affine surface -/
section
open Set Topology Filter Complex
namespace Frm4

/-- The affine Fermat surface. -/
def F : Set (Fin 3 → ℂ) := {a | ∑ i, a i ^ 4 = -1}

/-- Its real core: all fourth powers are real and nonpositive. -/
def J : Set (Fin 3 → ℂ) := {a | a ∈ F ∧ ∀ i, (a i ^ 4).re ≤ 0 ∧ (a i ^ 4).im = 0}

noncomputable def P (a : Fin 3 → ℂ) : ℝ := ∑ i, max (a i ^ 4).re 0
noncomputable def v (a : Fin 3 → ℂ) (i : Fin 3) : ℝ := min (a i ^ 4).re 0 / (1 + P a)

lemma P_nn (a) : 0 ≤ P a := Finset.sum_nonneg fun _ _ => le_max_right _ _
lemma v_np (a i) : v a i ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (by linarith [P_nn a])
lemma v_mul (a i) : 0 ≤ v a i * (a i ^ 4).re := by
  have hp := P_nn a
  rw [v, div_mul_eq_mul_div]
  refine div_nonneg ?_ (by linarith)
  rcases le_total (a i ^ 4).re 0 with h | h
  · rw [min_eq_left h]; exact mul_self_nonneg _
  · rw [min_eq_right h]; simp
lemma v_sum {a} (ha : a ∈ F) : ∑ i, v a i = -1 := by
  have hp := P_nn a
  have h : ∑ i, (a i ^ 4).re = -1 := by
    have := congrArg Complex.re ha; simpa using this
  have h2 : ∑ i, min (a i ^ 4).re 0 + P a = ∑ i, (a i ^ 4).re := by
    rw [P, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [min_add_max, add_zero]
  simp only [v]
  rw [← Finset.sum_div, div_eq_iff (by linarith)]
  linarith

noncomputable def H1 (p : ℝ × (Fin 3 → ℂ)) (i : Fin 3) : ℂ :=
  L (p.2 i) ((1 - p.1 : ℝ) * p.2 i ^ 4 + (p.1 * v p.2 i : ℝ))

lemma H1_ok {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a : Fin 3 → ℂ) (i) :
    Ok (a i) ((1 - t : ℝ) * a i ^ 4 + (t * v a i : ℝ)) := by
  refine ok_of (fun h => by simp [h, v]) ?_
  have h1 := mul_nonneg ht.1 (v_mul a i)
  have h2 := mul_nonneg (sub_nonneg.2 ht.2)
    (add_nonneg (mul_self_nonneg (a i ^ 4).re) (mul_self_nonneg (a i ^ 4).im))
  simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im]
  linarith

lemma H1_pow {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a : Fin 3 → ℂ) (i) :
    H1 (t, a) i ^ 4 = (1 - t : ℝ) * a i ^ 4 + (t * v a i : ℝ) := L_pow (H1_ok ht a i).1

lemma H1_F {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {a} (ha : a ∈ F) : H1 (t, a) ∈ F := by
  have hv : (∑ i, (v a i : ℂ)) = -1 := by exact_mod_cast v_sum ha
  have ha' : ∑ i, a i ^ 4 = -1 := ha
  change ∑ i, H1 (t, a) i ^ 4 = -1
  simp only [H1_pow ht, ofReal_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv, ha']
  push_cast; ring

theorem F_sc (hJ : IsSimplyConnected J) : IsSimplyConnected F := by
  refine sc_retract (T := J) (fun _ h => h.1) H1 ?_ ?_ ?_ (fun t ht a ha => H1_F ht ha) ?_ hJ
  · refine continuousOn_pi.2 fun i => L_cont (by fun_prop) ?_ fun x hx => H1_ok hx.1 _ _
    have cP : Continuous P := by unfold P; fun_prop
    have cv : Continuous fun a => v a i := by
      unfold v
      exact Continuous.div (by fun_prop) (by fun_prop) fun a => by linarith [P_nn a]
    have : Continuous fun p : ℝ × (Fin 3 → ℂ) => v p.2 i := cv.comp continuous_snd
    fun_prop
  · intro a _
    funext i
    simp [H1, L_self]
  · intro a ha
    refine ⟨H1_F ⟨zero_le_one, le_rfl⟩ ha, fun i => ?_⟩
    rw [H1_pow ⟨zero_le_one, le_rfl⟩]
    simpa using v_np a i
  · intro t ht a ha
    refine ⟨H1_F ht ha.1, fun i => ?_⟩
    rw [H1_pow ht]
    have h1 := mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 (ha.2 i).1)
    have h2 := mul_nonneg ht.1 (neg_nonneg.2 (v_np a i))
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, (ha.2 i).2]
    constructor <;> linarith

/-! ### The core -/

lemma J_iff {a : Fin 3 → ℂ} {r : Fin 3 → ℝ} (h : ∀ i, a i ^ 4 = -(r i : ℂ)) (h0 : ∀ i, 0 ≤ r i)
    (hs : r 0 + r 1 + r 2 = 1) : a ∈ J := by
  refine ⟨?_, fun i => by rw [h i]; simpa using h0 i⟩
  change ∑ i, a i ^ 4 = -1
  have : (r 0 : ℂ) + r 1 + r 2 = 1 := by exact_mod_cast hs
  rw [Fin.sum_univ_three, h, h, h]
  linear_combination -this

noncomputable def rr (a : Fin 3 → ℂ) (i : Fin 3) : ℝ := -(a i ^ 4).re

lemma J_pow {a} (ha : a ∈ J) (i) : a i ^ 4 = -(rr a i : ℂ) := by
  apply Complex.ext <;> simp [rr, (ha.2 i).2]
lemma J_nn {a} (ha : a ∈ J) (i) : 0 ≤ rr a i := neg_nonneg.2 (ha.2 i).1
lemma J_sum {a} (ha : a ∈ J) : rr a 0 + rr a 1 + rr a 2 = 1 := by
  have := congrArg Complex.re (show ∑ i, a i ^ 4 = -1 from ha.1)
  rw [Fin.sum_univ_three] at this
  simp only [add_re, neg_re, one_re] at this
  simp only [rr]; linarith

/-- The part of `|a 2| ^ 4` that is not on the ray of `ζ`. -/
noncomputable def ρ (ζ : ℂ) (a : Fin 3 → ℂ) : ℝ :=
  rr a 2 - (max (a 2 * (starRingEnd ℂ) ζ).re 0) ^ 4

lemma ρ_cont (ζ) : Continuous (ρ ζ) := by unfold ρ rr; fun_prop

lemma root_conj {ζ : ℂ} (h : ζ ^ 4 = -1) : ζ * (starRingEnd ℂ) ζ = 1 := by
  have h1 : ‖ζ‖ ^ 4 = 1 := by rw [← norm_pow, h]; simp
  have h2 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]; simp

lemma ρ_cases {ζ : ℂ} (h : ζ ^ 4 = -1) {a} (ha : a ∈ J) :
    (ρ ζ a = 0 ∧ a 2 = (q (rr a 2) : ℂ) * ζ) ∨ ρ ζ a = rr a 2 := by
  obtain ⟨α, hα, e⟩ := polar (J_nn ha 2) (J_pow ha 2)
  have hq := q_nn (J_nn ha 2)
  have hq4 := q_pow (J_nn ha 2)
  have hc := root_conj h
  have key : ∀ c : ℂ, α = c * ζ → a 2 * (starRingEnd ℂ) ζ = (q (rr a 2) : ℂ) * c := fun c hc' => by
    rw [e, hc']; linear_combination (q (rr a 2) : ℂ) * c * hc
  rcases roots4 hα h with h' | h' | h' | h'
  · left
    refine ⟨?_, by rw [← h']; exact e⟩
    rw [ρ, key 1 (by rw [h', one_mul])]
    simp [max_eq_left hq, hq4]
  · right
    rw [ρ, key I h']; simp
  · right
    rw [ρ, key (-1) (by rw [h', ← mul_assoc, I_mul_I])]
    simp [max_eq_right (neg_nonpos.2 hq)]
  · right
    rw [ρ, key (-I) (by rw [h', ← mul_assoc I I, I_mul_I]; ring)]; simp

lemma ρ_nn {ζ : ℂ} (h : ζ ^ 4 = -1) {a} (ha : a ∈ J) : 0 ≤ ρ ζ a := by
  rcases ρ_cases h ha with h | h
  · exact h.1.ge
  · rw [h]; exact J_nn ha 2

lemma ρ_scale (ζ : ℂ) {a b : Fin 3 → ℂ} {κ : ℝ} (hκ : 0 ≤ κ) (h : b 2 = κ * a 2) :
    ρ ζ b = κ ^ 4 * ρ ζ a := by
  have e1 : rr b 2 = κ ^ 4 * rr a 2 := by
    rw [rr, rr, h, mul_pow, ← ofReal_pow, re_ofReal_mul]; ring
  have e2 : max (b 2 * (starRingEnd ℂ) ζ).re 0 = κ * max (a 2 * (starRingEnd ℂ) ζ).re 0 := by
    rw [h, mul_assoc, re_ofReal_mul, mul_max_of_nonneg _ _ hκ, mul_zero]
  rw [ρ, ρ, e1, e2]; ring

/-- Push `σ`, a part of `|a 2| ^ 4`, to zero. -/
noncomputable def G (σ : (Fin 3 → ℂ) → ℝ) (p : ℝ × (Fin 3 → ℂ)) : Fin 3 → ℂ :=
  ![L (p.2 0) (((1 - (1 - p.1) * σ p.2) / (1 - σ p.2) : ℝ) * p.2 0 ^ 4),
    L (p.2 1) (((1 - (1 - p.1) * σ p.2) / (1 - σ p.2) : ℝ) * p.2 1 ^ 4),
    L (p.2 2) (p.2 2 ^ 4 + (p.1 * σ p.2 : ℝ))]

section
variable {σ : (Fin 3 → ℂ) → ℝ} {a : Fin 3 → ℂ} (ha : a ∈ J) (hσ : σ a = 0 ∨ σ a = rr a 2)
  (h1 : σ a < 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
include ha hσ h1 ht

lemma G_c : 0 ≤ (1 - (1 - t) * σ a) / (1 - σ a) := by
  have : 0 ≤ σ a := by rcases hσ with h | h <;> rw [h]; exact J_nn ha 2
  refine div_nonneg ?_ (by linarith)
  nlinarith [mul_nonneg ht.1 this]

lemma G_two : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ a 2 ^ 4 + (t * σ a : ℝ) = (c : ℂ) * a 2 ^ 4 ∧
    (c = 1 - t ∨ σ a = 0) := by
  rcases hσ with h | h
  · exact ⟨1, zero_le_one, le_rfl, by simp [h], Or.inr h⟩
  · refine ⟨1 - t, by linarith [ht.2], by linarith [ht.1], ?_, Or.inl rfl⟩
    rw [h, J_pow ha 2]; push_cast; ring

lemma G_ok (i) : ∀ w, w = ![(((1 - (1 - t) * σ a) / (1 - σ a) : ℝ) * a 0 ^ 4 : ℂ),
    (((1 - (1 - t) * σ a) / (1 - σ a) : ℝ) * a 1 ^ 4 : ℂ), a 2 ^ 4 + (t * σ a : ℝ)] i →
    Ok (a i) w := by
  obtain ⟨c, c0, -, e, -⟩ := G_two ha hσ h1 ht
  rintro w rfl
  fin_cases i
  · exact ok_real _ (G_c ha hσ h1 ht) rfl
  · exact ok_real _ (G_c ha hσ h1 ht) rfl
  · exact ok_real c c0 e

lemma G_J : G σ (t, a) ∈ J := by
  obtain ⟨c, c0, -, e, -⟩ := G_two ha hσ h1 ht
  have hc := G_c ha hσ h1 ht
  have hs := J_sum ha
  refine J_iff (r := ![(1 - (1 - t) * σ a) / (1 - σ a) * rr a 0,
    (1 - (1 - t) * σ a) / (1 - σ a) * rr a 1, rr a 2 - t * σ a]) ?_ ?_ ?_
  · intro i
    fin_cases i
    · change L _ _ ^ 4 = _
      refine (L_pow (G_ok ha hσ h1 ht 0 _ rfl).1).trans ?_
      simp [J_pow ha 0]
    · change L _ _ ^ 4 = _
      refine (L_pow (G_ok ha hσ h1 ht 1 _ rfl).1).trans ?_
      simp [J_pow ha 1]
    · change L _ _ ^ 4 = _
      refine (L_pow (G_ok ha hσ h1 ht 2 _ rfl).1).trans ?_
      simp [J_pow ha 2]; ring
  · intro i
    fin_cases i
    · exact mul_nonneg hc (J_nn ha 0)
    · exact mul_nonneg hc (J_nn ha 1)
    · change 0 ≤ rr a 2 - t * σ a
      have := J_nn ha 2
      rcases hσ with h | h
      · rw [h]; linarith
      · rw [h]; nlinarith [mul_nonneg (sub_nonneg.2 ht.2) this]
  · change (1 - (1 - t) * σ a) / (1 - σ a) * rr a 0 + (1 - (1 - t) * σ a) / (1 - σ a) * rr a 1
      + (rr a 2 - t * σ a) = 1
    have hne : 1 - σ a ≠ 0 := by linarith
    rcases hσ with h | h
    · rw [h]; simp; linarith
    · have h01 : rr a 0 + rr a 1 = 1 - σ a := by rw [h]; linarith
      rw [← mul_add, h01, div_mul_cancel₀ _ hne, h]; ring

lemma G_κ : ∃ κ : ℝ, 0 ≤ κ ∧ κ ^ 4 ≤ 1 ∧ G σ (t, a) 2 = κ * a 2 ∧ (κ ^ 4 = 1 - t ∨ σ a = 0) := by
  obtain ⟨c, c0, c1, e, h⟩ := G_two ha hσ h1 ht
  exact ⟨q c, q_nn c0, by rwa [q_pow c0], L_q c c0 e, by rwa [q_pow c0]⟩
end

lemma G_zero {σ : (Fin 3 → ℂ) → ℝ} {a : Fin 3 → ℂ} (h1 : σ a < 1) : G σ (0, a) = a := by
  have hne : 1 - σ a ≠ 0 := by linarith
  funext i
  fin_cases i <;> simp [G, div_self hne, L_self]

lemma G_cont {σ : (Fin 3 → ℂ) → ℝ} (cσ : Continuous σ) {S : Set (Fin 3 → ℂ)}
    (hS : ∀ a ∈ S, a ∈ J ∧ (σ a = 0 ∨ σ a = rr a 2) ∧ σ a < 1) :
    ContinuousOn (G σ) (Icc 0 1 ×ˢ S) := by
  have cs : Continuous fun p : ℝ × (Fin 3 → ℂ) => σ p.2 := cσ.comp continuous_snd
  have cc : ContinuousOn (fun p : ℝ × (Fin 3 → ℂ) => (1 - (1 - p.1) * σ p.2) / (1 - σ p.2))
      (Icc 0 1 ×ˢ S) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => by linarith [(hS _ hp.2).2.2]
  have cc' := Complex.continuous_ofReal.comp_continuousOn cc
  refine continuousOn_pi.2 fun i => ?_
  have hk := fun (p : ℝ × (Fin 3 → ℂ)) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ S) =>
    G_ok (hS _ hp.2).1 (hS _ hp.2).2.1 (hS _ hp.2).2.2 hp.1
  fin_cases i
  · exact L_cont (by fun_prop) (cc'.mul (by fun_prop)) fun p hp => hk p hp 0 _ rfl
  · exact L_cont (by fun_prop) (cc'.mul (by fun_prop)) fun p hp => hk p hp 1 _ rfl
  · exact L_cont (by fun_prop) (by fun_prop) fun p hp => hk p hp 2 _ rfl

def W (ζ : ℂ) : Set (Fin 3 → ℂ) := {a | a ∈ J ∧ ρ ζ a < 1}
def C (ζ : ℂ) : Set (Fin 3 → ℂ) := {a | a ∈ J ∧ ρ ζ a = 0}
def K : Set (Fin 3 → ℂ) := {a | a ∈ J ∧ a 2 = 0}

lemma C_sc {ζ : ℂ} (h : ζ ^ 4 = -1) : IsSimplyConnected (C ζ) := by
  let H : ℝ × (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun p =>
    ![L (p.2 0) ((1 - p.1 : ℝ) * p.2 0 ^ 4), L (p.2 1) ((1 - p.1 : ℝ) * p.2 1 ^ 4),
      (q ((1 - p.1) * rr p.2 2 + p.1) : ℂ) * ζ]
  have hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ C ζ, H (t, a) ∈ C ζ := by
    intro t ht a ha
    have t1 : 0 ≤ 1 - t := by linarith [ht.2]
    have hr : 0 ≤ (1 - t) * rr a 2 + t := add_nonneg (mul_nonneg t1 (J_nn ha.1 2)) ht.1
    constructor
    · refine J_iff (r := ![(1 - t) * rr a 0, (1 - t) * rr a 1, (1 - t) * rr a 2 + t]) ?_ ?_ ?_
      · intro i
        fin_cases i
        · change L _ _ ^ 4 = _
          rw [L_pow (ok_real _ t1 rfl).1]; simp [J_pow ha.1 0]
        · change L _ _ ^ 4 = _
          rw [L_pow (ok_real _ t1 rfl).1]; simp [J_pow ha.1 1]
        · change ((q ((1 - t) * rr a 2 + t) : ℂ) * ζ) ^ 4 = -(((1 - t) * rr a 2 + t : ℝ) : ℂ)
          rw [mul_pow, q_powC hr, h]; ring
      · intro i
        fin_cases i
        exacts [mul_nonneg t1 (J_nn ha.1 0), mul_nonneg t1 (J_nn ha.1 1), hr]
      · have := J_sum ha.1
        change (1 - t) * rr a 0 + (1 - t) * rr a 1 + ((1 - t) * rr a 2 + t) = 1
        linear_combination (1 - t) * this
    · have e : H (t, a) 2 = (q ((1 - t) * rr a 2 + t) : ℂ) * (![0, 0, ζ] : Fin 3 → ℂ) 2 := rfl
      rw [ρ_scale ζ (q_nn hr) e]
      have : ρ ζ ![0, 0, ζ] = 0 := by simp [ρ, rr, h, root_conj h]
      rw [this, mul_zero]
  have he : H (1, ![0, 0, ζ]) = ![0, 0, ζ] := by
    funext i; fin_cases i <;> simp [H, L_zero, q_one]
  have h1 : ∀ a, H (1, a) = ![0, 0, ζ] := fun a => by
    funext i; fin_cases i <;> simp [H, L_zero, q_one]
  refine sc_retract (T := {![0, 0, ζ]}) ?_ H ?_ ?_ (fun a _ => h1 a) hm ?_ (sc_point _)
  · rintro _ rfl
    refine ⟨J_iff (r := ![0, 0, 1]) (fun i => by fin_cases i <;> simp [h])
      (fun i => by fin_cases i <;> simp) (by simp), by simp [ρ, rr, h, root_conj h]⟩
  · refine continuousOn_pi.2 fun i => ?_
    have cq := q_cont
    have cr : Continuous fun p : ℝ × (Fin 3 → ℂ) => rr p.2 2 := by unfold rr; fun_prop
    fin_cases i
    · exact L_cont (by fun_prop) (by fun_prop) fun p hp => ok_real _ (sub_nonneg.2 hp.1.2) rfl
    · exact L_cont (by fun_prop) (by fun_prop) fun p hp => ok_real _ (sub_nonneg.2 hp.1.2) rfl
    · change ContinuousOn (fun p : ℝ × (Fin 3 → ℂ) => (q ((1 - p.1) * rr p.2 2 + p.1) : ℂ) * ζ) _
      fun_prop
  · intro a ha
    have h2 : a 2 = (q (rr a 2) : ℂ) * ζ := by
      rcases ρ_cases h ha.1 with h' | h'
      · exact h'.2
      · have : rr a 2 = 0 := h'.symm.trans ha.2
        have h4 := J_pow ha.1 2
        rw [this] at h4 ⊢
        simpa [q_zero] using h4
    funext i
    fin_cases i
    · simp [H, L_self]
    · simp [H, L_self]
    · simpa [H] using h2.symm
  · rintro t ht _ rfl
    have : rr ![0, 0, ζ] 2 = 1 := by simp [rr, h]
    funext i
    fin_cases i
    · simp [H, L]
    · simp [H, L]
    · simp [H, this, q_one]

lemma W_sc {ζ : ℂ} (h : ζ ^ 4 = -1) : IsSimplyConnected (W ζ) := by
  have hc : ∀ a ∈ W ζ, a ∈ J ∧ (ρ ζ a = 0 ∨ ρ ζ a = rr a 2) ∧ ρ ζ a < 1 := fun a ha =>
    ⟨ha.1, (ρ_cases h ha.1).imp And.left id, ha.2⟩
  have hCW : C ζ ⊆ W ζ := fun a ha => ⟨ha.1, by rw [ha.2]; exact one_pos⟩
  refine sc_retract hCW (G (ρ ζ)) (G_cont (ρ_cont ζ) hc) (fun a ha => G_zero ha.2) ?_ ?_ ?_ (C_sc h)
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hc a ha
    have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨κ, k0, k1, e, hk⟩ := G_κ h1 h2 h3 ht
    refine ⟨G_J h1 h2 h3 ht, ?_⟩
    rw [ρ_scale ζ k0 e]
    rcases hk with hk | hk <;> simp [hk]
  · intro t ht a ha
    obtain ⟨h1, h2, h3⟩ := hc a ha
    obtain ⟨κ, k0, k1, e, hk⟩ := G_κ h1 h2 h3 ht
    refine ⟨G_J h1 h2 h3 ht, ?_⟩
    rw [ρ_scale ζ k0 e]
    nlinarith [ρ_nn h h1]
  · intro t ht a ha
    obtain ⟨h1, h2, h3⟩ := hc a (hCW ha)
    obtain ⟨κ, k0, k1, e, hk⟩ := G_κ h1 h2 h3 ht
    refine ⟨G_J h1 h2 h3 ht, ?_⟩
    rw [ρ_scale ζ k0 e, ha.2, mul_zero]

/-- An edge of the graph `K`. -/
noncomputable def Ed (α β : ℂ) (s : ℝ) : Fin 3 → ℂ := ![(q (1 - s) : ℂ) * α, (q s : ℂ) * β, 0]

lemma Ed_K {α β : ℂ} (hα : α ^ 4 = -1) (hβ : β ^ 4 = -1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Ed α β s ∈ K := by
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  refine ⟨J_iff (r := ![1 - s, s, 0]) ?_ ?_ (by simp), rfl⟩
  · intro i
    fin_cases i
    · change ((q (1 - s) : ℂ) * α) ^ 4 = -((1 - s : ℝ) : ℂ)
      rw [mul_pow, q_powC h1, hα]; ring
    · change ((q s : ℂ) * β) ^ 4 = -(s : ℂ)
      rw [mul_pow, q_powC hs.1, hβ]; ring
    · simp [Ed]
  · intro i
    fin_cases i
    exacts [h1, hs.1, le_rfl]

lemma Ed_join {α β : ℂ} (hα : α ^ 4 = -1) (hβ : β ^ 4 = -1) {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) : JoinedIn K (Ed α β s) (Ed α β u) := by
  have cq := q_cont
  have := joined_of (S := K) (fun t => Ed α β ((1 - t) * s + t * u)) ?_ ?_
  · simpa using this
  · refine (continuous_pi fun i => ?_).continuousOn
    fin_cases i <;> simp only [Ed] <;> simp <;> fun_prop
  · intro t ht
    refine Ed_K hα hβ ⟨add_nonneg (mul_nonneg (by linarith [ht.2]) hs.1) (mul_nonneg ht.1 hu.1), ?_⟩
    nlinarith [hs.2, hu.2, ht.1, ht.2]

lemma K_join {ω : ℂ} (hω : ω ^ 4 = -1) {a} (ha : a ∈ K) : JoinedIn K a ![ω, 0, 0] := by
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨α, hα, e0⟩ := polar (J_nn ha.1 0) (J_pow ha.1 0)
  obtain ⟨β, hβ, e1⟩ := polar (J_nn ha.1 1) (J_pow ha.1 1)
  have h2 : rr a 2 = 0 := by simp [rr, ha.2]
  have hs := J_sum ha.1
  have n0 := J_nn ha.1 0
  have n1 := J_nn ha.1 1
  have ea : a = Ed α β (rr a 1) := by
    have : 1 - rr a 1 = rr a 0 := by linarith
    funext i
    fin_cases i
    · simpa [Ed, this] using e0
    · simpa [Ed] using e1
    · simpa [Ed] using ha.2
  have ew : (![ω, 0, 0] : Fin 3 → ℂ) = Ed ω β 0 := by simp [Ed, q_one, q_zero]
  have em : Ed α β 1 = Ed ω β 1 := by simp [Ed, q_zero]
  rw [ew]
  nth_rw 1 [ea]
  have := Ed_join hα hβ (s := rr a 1) ⟨n1, by linarith⟩ m1
  rw [em] at this
  exact this.trans (Ed_join hω hβ m1 m0)

theorem J_sc : IsSimplyConnected J := by
  obtain ⟨ω, hω⟩ := root_ex
  have hx : (![ω, 0, 0] : Fin 3 → ℂ) ∈ K :=
    ⟨J_iff (r := ![1, 0, 0]) (fun i => by fin_cases i <;> simp [hω])
      (fun i => by fin_cases i <;> simp) (by simp), rfl⟩
  have hKW : ∀ {ζ : ℂ}, K ⊆ W ζ := fun {ζ} a ha => ⟨ha.1, by simp [ρ, rr, ha.2]⟩
  have im : ∀ S : Set (Fin 3 → ℂ), S ⊆ J → (Subtype.val '' (Subtype.val ⁻¹' S : Set J)) = S :=
    fun S hS => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hS]
  have WJ : ∀ ζ, W ζ ⊆ J := fun ζ a ha => ha.1
  change SimplyConnectedSpace J
  refine sc_cover (X := J) (ι := {ζ : ℂ // ζ ^ 4 = -1}) (fun ζ => Subtype.val ⁻¹' W ζ) ⟨_, hx.1⟩
    ?_ ?_ (fun ζ => hKW hx) ?_ ?_
  · intro ζ
    have : (Subtype.val ⁻¹' W ζ : Set J) = {a : J | ρ ζ a < 1} := by
      ext a; exact ⟨fun h => h.2, fun h => ⟨a.2, h⟩⟩
    rw [this]
    exact isOpen_lt ((ρ_cont ζ).comp continuous_subtype_val) continuous_const
  · intro ζ
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, im _ (WJ ζ)]
    exact W_sc ζ.2
  · rintro ⟨a, ha⟩
    have hs := J_sum ha
    have n0 := J_nn ha 0
    have n1 := J_nn ha 1
    by_cases h : rr a 2 < 1
    · refine ⟨⟨ω, hω⟩, ha, ?_⟩
      rcases ρ_cases hω ha with h' | h' <;> simp only [h', h]
      exact one_pos
    · obtain ⟨α, hα, e⟩ := polar (J_nn ha 2) (J_pow ha 2)
      refine ⟨⟨α, hα⟩, ha, ?_⟩
      have h1 : rr a 2 = 1 := by linarith
      rw [h1, q_one, ofReal_one, one_mul] at e
      change ρ α a < 1
      rw [ρ, h1, e, root_conj hα]; simp
  · intro ζ ξ
    by_cases hne : ζ = ξ
    · subst hne
      rw [inter_self]
      refine IsSimplyConnected.isPathConnected ?_
      rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, im _ (WJ ζ)]
      exact W_sc ζ.2
    rw [← preimage_inter, IsEmbedding.subtypeVal.isInducing.isPathConnected_iff,
      im _ (inter_subset_left.trans (WJ ζ))]
    refine ⟨_, ⟨hKW hx, hKW hx⟩, fun {a} ha => JoinedIn.symm ?_⟩
    have haJ := ha.1.1
    have n2 := J_nn haJ 2
    have hr : rr a 2 < 1 := by
      rcases ρ_cases ζ.2 haJ with h | h
      · rcases ρ_cases ξ.2 haJ with h' | h'
        · by_contra hc
          have hp : 0 < rr a 2 := by linarith
          have q0 : (q (rr a 2) : ℂ) ≠ 0 := fun e => by
            have := q_powC n2
            rw [e] at this
            have : rr a 2 = 0 := by exact_mod_cast (by simpa using this.symm : (rr a 2 : ℂ) = 0)
            linarith
          exact hne (Subtype.ext (mul_left_cancel₀ q0 (h.2.symm.trans h'.2)))
        · rw [← h']; exact ha.2.2
      · rw [← h]; exact ha.1.2
    have cσ : Continuous fun a : Fin 3 → ℂ => rr a 2 := by unfold rr; fun_prop
    have hS : ∀ b ∈ ({a} : Set (Fin 3 → ℂ)), b ∈ J ∧ (rr b 2 = 0 ∨ rr b 2 = rr b 2) ∧ rr b 2 < 1 := by
      rintro _ rfl; exact ⟨haJ, Or.inr rfl, hr⟩
    have hj := joined_of (S := W ζ ∩ W ξ) (fun t => G (fun a => rr a 2) (t, a))
      ((G_cont cσ hS).comp (by fun_prop) fun t ht => ⟨ht, rfl⟩) ?_
    · simp only [G_zero (σ := fun a => rr a 2) hr] at hj
      refine hj.trans ((K_join hω ?_).mono fun b hb => ⟨hKW hb, hKW hb⟩)
      have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      obtain ⟨κ, k0, k1, e, hk⟩ := G_κ (σ := fun a => rr a 2) haJ (Or.inr rfl) hr ht
      refine ⟨G_J haJ (Or.inr rfl) hr ht, ?_⟩
      rcases hk with hk | hk
      · have : κ = 0 := by simpa using hk
        rw [e, this]; simp
      · have h4 := J_pow haJ 2
        have hk' : rr a 2 = 0 := hk
        have : a 2 = 0 := by simpa [hk'] using h4
        rw [e, this]; simp
    · intro t ht
      obtain ⟨κ, k0, k1, e, hk⟩ := G_κ (σ := fun a => rr a 2) haJ (Or.inr rfl) hr ht
      have hJ := G_J (σ := fun a => rr a 2) haJ (Or.inr rfl) hr ht
      constructor
      · refine ⟨hJ, ?_⟩
        rw [ρ_scale _ k0 e]
        nlinarith [ρ_nn ζ.2 haJ, ha.1.2]
      · refine ⟨hJ, ?_⟩
        rw [ρ_scale _ k0 e]
        nlinarith [ρ_nn ξ.2 haJ, ha.2.2]
end Frm4
end

/-! ### Part: the projective surface -/
section
open Set Topology Filter Complex
namespace Frm4

lemma ok_im {a w : ℂ} (ha : a ≠ 0) (h : w.im * (a ^ 4).re - w.re * (a ^ 4).im ≠ 0) : Ok a w := by
  refine ⟨fun h' => absurd h' ha, fun _ => Or.inr ?_⟩
  rw [Complex.div_im, ← sub_div]
  exact div_ne_zero h (by rw [Ne, Complex.normSq_eq_zero]; exact pow_ne_zero 4 ha)

def D (k : Fin 3) : Set (Fin 3 → ℂ) := {a | a ∈ F ∧ a k ≠ 0}

/-- Scale the fourth powers other than the `k`-th by `c` and keep the sum. -/
noncomputable def w (k : Fin 3) (a : Fin 3 → ℂ) (c : ℂ) (i : Fin 3) : ℂ :=
  c * a i ^ 4 + if i = k then c - 1 else 0

lemma D_move {k : Fin 3} {a : Fin 3 → ℂ} (ha : a ∈ D k) (c : ℝ → ℂ) (hc : Continuous c)
    (h1 : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (c t).re)
    (h2 : ∀ t ∈ Icc (0:ℝ) 1, w k a (c t) k ≠ 0 ∧ Ok (a k) (w k a (c t) k)) :
    JoinedIn (D k) (fun i => L (a i) (w k a (c 0) i)) (fun i => L (a i) (w k a (c 1) i)) := by
  have ok : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, Ok (a i) (w k a (c t) i) := by
    intro t ht i
    by_cases hi : i = k
    · subst hi; exact (h2 t ht).2
    · simp only [w, if_neg hi, add_zero]
      refine ok_of (fun h => by simp [h]) ?_
      have := mul_nonneg (h1 t ht) (add_nonneg (mul_self_nonneg (a i ^ 4).re)
        (mul_self_nonneg (a i ^ 4).im))
      simp only [mul_re, mul_im]
      linarith
  refine joined_of (fun t i => L (a i) (w k a (c t) i)) ?_ fun t ht => ⟨?_, fun h0 => ?_⟩
  · refine continuousOn_pi.2 fun i => L_cont continuousOn_const ?_ fun t ht => ok t ht i
    unfold w; split_ifs <;> fun_prop
  · change ∑ i, L (a i) (w k a (c t) i) ^ 4 = -1
    have e : ∀ i, L (a i) (w k a (c t) i) ^ 4 = c t * a i ^ 4 + if i = k then c t - 1 else 0 :=
      fun i => L_pow (ok t ht i).1
    have : ∑ i, a i ^ 4 = -1 := ha.1
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, this]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · have := L_pow (ok t ht k).1
    change L (a k) _ = 0 at h0
    rw [h0] at this
    exact (h2 t ht).1 (by simpa using this.symm)

/-- From a point whose `k`-th fourth power is not a positive real to a vertex. -/
lemma D_vertex {k : Fin 3} {a : Fin 3 → ℂ} (ha : a ∈ D k)
    (hu : (a k ^ 4).im ≠ 0 ∨ (a k ^ 4).re < 0) :
    ∃ ζ : ℂ, ζ ^ 4 = -1 ∧ JoinedIn (D k) a (Pi.single k ζ) := by
  have h := D_move ha (fun t => ((1 - t : ℝ) : ℂ)) (by fun_prop)
    (fun t ht => by simpa using ht.2) fun t ht => by
      have e1 : (w k a ((1 - t : ℝ) : ℂ) k).re = (1 - t) * (a k ^ 4).re - t := by
        simp only [w, if_true, add_re, re_ofReal_mul, sub_re, ofReal_re, one_re]; ring
      have e2 : (w k a ((1 - t : ℝ) : ℂ) k).im = (1 - t) * (a k ^ 4).im := by
        simp only [w, if_true, add_im, im_ofReal_mul, sub_im, ofReal_im, one_im]; ring
      have t0 := ht.1
      have t1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      constructor
      · intro h0
        rw [h0] at e1 e2
        simp only [zero_re, zero_im] at e1 e2
        rcases hu with hu | hu
        · have : 1 - t = 0 := by
            rcases mul_eq_zero.1 e2.symm with h | h
            exacts [h, absurd h hu]
          rw [this] at e1; linarith
        · nlinarith [mul_nonneg t1 (neg_nonneg.2 hu.le)]
      · by_cases hi : (a k ^ 4).im = 0
        · have hr : (a k ^ 4).re < 0 := hu.resolve_left fun h => h hi
          refine ok_of (fun h => absurd h ha.2) ?_
          rw [e1, e2, hi]
          nlinarith [mul_nonneg t1 (mul_self_nonneg (a k ^ 4).re), mul_nonneg t0 (neg_nonneg.2 hr.le)]
        · rcases t0.eq_or_lt with h0 | h0
          · refine ok_of (fun h => absurd h ha.2) ?_
            rw [e1, e2, ← h0]
            nlinarith [mul_self_nonneg (a k ^ 4).re, mul_self_nonneg (a k ^ 4).im]
          · refine ok_im ha.2 ?_
            rw [e1, e2]
            have : (1 - t) * (a k ^ 4).im * (a k ^ 4).re - ((1 - t) * (a k ^ 4).re - t) * (a k ^ 4).im
              = t * (a k ^ 4).im := by ring
            rw [this]; exact mul_ne_zero h0.ne' hi
  have s : (fun i => L (a i) (w k a ((1 - (0:ℝ) : ℝ) : ℂ) i)) = a := by
    funext i; simp [w, L_self]
  have e : (fun i => L (a i) (w k a ((1 - (1:ℝ) : ℝ) : ℂ) i)) = Pi.single k (L (a k) (-1)) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp [w]
    · simp [w, hi, L_zero]
  simp only [s, e] at h
  exact ⟨_, L_pow fun h => absurd h ha.2, h⟩

lemma D_to {k : Fin 3} {a : Fin 3 → ℂ} (ha : a ∈ D k) :
    ∃ ζ : ℂ, ζ ^ 4 = -1 ∧ JoinedIn (D k) a (Pi.single k ζ) := by
  by_cases hu : (a k ^ 4).im ≠ 0 ∨ (a k ^ 4).re < 0
  · exact D_vertex ha hu
  push Not at hu
  obtain ⟨hi, hr⟩ := hu
  have hne : (a k ^ 4).re ≠ 0 := fun h => pow_ne_zero 4 ha.2 (Complex.ext h hi)
  have hp : 0 < (a k ^ 4).re := lt_of_le_of_ne hr hne.symm
  have e1 : ∀ t : ℝ, (w k a (1 + t * I) k).re = (a k ^ 4).re := fun t => by
    simp [w, -ofReal_pow, hi, mul_re]
  have e2 : ∀ t : ℝ, (w k a (1 + t * I) k).im = t * ((a k ^ 4).re + 1) := fun t => by
    simp [w, -ofReal_pow, hi, mul_im]; ring
  have ok : ∀ t : ℝ, Ok (a k) (w k a (1 + t * I) k) := fun t => by
    refine ok_of (fun h => absurd h ha.2) ?_
    rw [e1, hi]; nlinarith
  have h := D_move ha (fun t => 1 + t * I) (by fun_prop) (fun t _ => by simp) fun t _ =>
    ⟨fun h => hne (by rw [← e1 t, h]; rfl), ok t⟩
  have s : (fun i => L (a i) (w k a (1 + ((0:ℝ) : ℂ) * I) i)) = a := by
    funext i; simp [w, L_self]
  simp only [s] at h
  obtain ⟨ζ, hζ, h'⟩ := D_vertex h.target_mem (Or.inl (by
    rw [L_pow (ok 1).1, e2]; linarith))
  exact ⟨ζ, hζ, h.trans h'⟩

lemma sum_two (k j : Fin 3) (h : j ≠ k) (x y : ℂ) :
    ∑ i, (if i = k then x else if i = j then y else 0) ^ 4 = x ^ 4 + y ^ 4 := by
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_three] at h ⊢ <;> ring

lemma D_turn (k : Fin 3) {ζ : ℂ} (h : ζ ^ 4 = -1) :
    JoinedIn (D k) (Pi.single k ζ) (Pi.single k (I * ζ)) := by
  obtain ⟨j, hj⟩ := exists_ne k
  have cq := q_cont
  have hζ : ζ ≠ 0 := fun h0 => by simp [h0] at h
  have hJ := joined_of (S := D k) (fun t i => if i = k then ζ * exp (Real.pi * t / 2 * I) else
      if i = j then (q (2 * Real.sin (Real.pi * t)) : ℂ) * exp (Real.pi / 8 * I + Real.pi * t / 4 * I)
      else 0) ?_ fun t ht => ⟨?_, ?_⟩
  · have e0 : (fun i => if i = k then ζ * exp (Real.pi * (0:ℝ) / 2 * I) else
        if i = j then (q (2 * Real.sin (Real.pi * 0)) : ℂ) *
          exp (Real.pi / 8 * I + Real.pi * (0:ℝ) / 4 * I) else 0) = (Pi.single k ζ : Fin 3 → ℂ) := by
      funext i; by_cases hi : i = k
      · subst hi; simp
      · simp [hi, q_zero]
    have e1 : (fun i => if i = k then ζ * exp (Real.pi * (1:ℝ) / 2 * I) else
        if i = j then (q (2 * Real.sin (Real.pi * 1)) : ℂ) *
          exp (Real.pi / 8 * I + Real.pi * (1:ℝ) / 4 * I) else 0)
        = (Pi.single k (I * ζ) : Fin 3 → ℂ) := by
      funext i; by_cases hi : i = k
      · subst hi
        have : exp (Real.pi * (1:ℝ) / 2 * I) = I := by
          rw [ofReal_one, mul_one]; exact Complex.exp_pi_div_two_mul_I
        simp only [if_true, this, Pi.single_eq_same]
        exact mul_comm _ _
      · simp [hi, q_zero]
    rwa [e0, e1] at hJ
  · refine (continuous_pi fun i => ?_).continuousOn
    split_ifs <;> fun_prop
  · have hs : 0 ≤ 2 * Real.sin (Real.pi * t) := mul_nonneg zero_le_two
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
        (by nlinarith [Real.pi_pos, ht.2]))
    change ∑ i, _ = _
    rw [sum_two k j hj, mul_pow, mul_pow, q_powC hs, h, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have a1 : exp (((4:ℕ) : ℂ) * (Real.pi * t / 2 * I)) = exp (Real.pi * t * I) * exp (Real.pi * t * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have a2 : exp (((4:ℕ) : ℂ) * (Real.pi / 8 * I + Real.pi * t / 4 * I)) = I * exp (Real.pi * t * I) := by
      have : exp (Real.pi / 2 * I) * exp (Real.pi * t * I) = I * exp (Real.pi * t * I) := by
        rw [Complex.exp_pi_div_two_mul_I]
      rw [← this, ← Complex.exp_add]; congr 1; push_cast; ring
    have a3 : exp (-(Real.pi * t) * I) * exp (Real.pi * t * I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [a1, a2]
    push_cast
    rw [Complex.sin]
    linear_combination -a3 + (exp (-(Real.pi * t) * I) * exp (Real.pi * t * I)
      - exp (Real.pi * t * I) * exp (Real.pi * t * I)) * I_sq
  · simp only [if_true]
    exact mul_ne_zero hζ (Complex.exp_ne_zero _)

theorem D_pc (k : Fin 3) : IsPathConnected (D k) := by
  obtain ⟨ω, hω⟩ := root_ex
  have tI : ∀ {z : ℂ}, z ^ 4 = -1 → (I * z) ^ 4 = -1 := fun h => by
    rw [mul_pow, I_pow_four, one_mul, h]
  have t1 := D_turn k hω
  have t2 := t1.trans (D_turn k (tI hω))
  have t3 := t2.trans (D_turn k (tI (tI hω)))
  refine ⟨_, t1.source_mem, fun {a} ha => ?_⟩
  obtain ⟨ζ, hζ, hj⟩ := D_to ha
  refine JoinedIn.trans ?_ hj.symm
  rcases roots4 hζ hω with h | h | h | h <;> rw [h]
  exacts [JoinedIn.refl t1.source_mem, t1, t2, t3]

/-! ### Charts of the projective surface -/

/-- The rank one matrix of a vector. -/
def mt (z : Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ := fun i j => z i * star (z j)

def Q : Set (Fin 4 → Fin 4 → ℂ) :=
  Set.image (fun z : EuclideanSpace ℂ (Fin 4) => fun i j => z i * star (z j))
    {z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1 ∧ ∑ i, z i ^ 4 = 0}

noncomputable def nn (z : Fin 4 → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

lemma nn_pos {z : Fin 4 → ℂ} {i} (h : z i ≠ 0) : 0 < nn z :=
  Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 h⟩

lemma Q_mk {z : Fin 4 → ℂ} (hz : 0 < nn z) (h : ∑ i, z i ^ 4 = 0) :
    (fun i j => mt z i j / (nn z : ℂ)) ∈ Q := by
  have hs : 0 < √(nn z) := Real.sqrt_pos.2 hz
  have hss : ((√(nn z) : ℝ) : ℂ) * (√(nn z) : ℝ) = nn z := by
    exact_mod_cast Real.mul_self_sqrt hz.le
  have hs0 : ((√(nn z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨WithLp.toLp 2 fun i => z i / (√(nn z) : ℝ), ⟨?_, ?_⟩, ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have : ∀ i, ‖z i / ((√(nn z) : ℝ) : ℂ)‖ ^ 2 = Complex.normSq (z i) / nn z := fun i => by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hz.le,
        Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Finset.sum_div]
    exact div_self hz.ne'
  · simp only [div_pow]
    rw [← Finset.sum_div, h, zero_div]
  · funext i j
    simp only [mt, star_div₀, RCLike.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, hss]

lemma Q_out {M} (h : M ∈ Q) : ∃ z : Fin 4 → ℂ, nn z = 1 ∧ ∑ i, z i ^ 4 = 0 ∧ M = mt z := by
  obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := h
  refine ⟨z, ?_, h2, rfl⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
  simpa [nn, Complex.normSq_eq_norm_sq] using h1

def U (i : Fin 4) : Set (Fin 4 → Fin 4 → ℂ) := {M | M ∈ Q ∧ M i i ≠ 0}

lemma mt_diag (z : Fin 4 → ℂ) (i) : mt z i i = Complex.normSq (z i) := Complex.mul_conj _

lemma mt_ne {z : Fin 4 → ℂ} {i} : mt z i i ≠ 0 ↔ z i ≠ 0 := by
  rw [mt_diag, Ne, Complex.ofReal_eq_zero, Complex.normSq_eq_zero]

/-- Homogeneous coordinates with a one in place `i`. -/
def li (i : Fin 4) (a : Fin 3 → ℂ) : Fin 4 → ℂ := Fin.insertNth (α := fun _ => ℂ) i 1 a

lemma li_same (i a) : li i a i = 1 := Fin.insertNth_apply_same (α := fun _ => ℂ) i 1 a
lemma li_succ (i a j) : li i a (i.succAbove j) = a j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℂ) i 1 a j

lemma li_cont (i) : Continuous (li i) := by
  refine continuous_pi fun l => ?_
  rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
  · simp only [li_same]; fun_prop
  · simp only [li_succ]; fun_prop

lemma li_pos (i a) : 0 < nn (li i a) := nn_pos (i := i) (by rw [li_same]; exact one_ne_zero)

noncomputable def φ (i : Fin 4) (a : Fin 3 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun k l => mt (li i a) k l / (nn (li i a) : ℂ)

lemma φ_cont (i) : Continuous (φ i) := by
  have h := li_cont i
  have h' : ∀ k, Continuous fun a => li i a k := fun k => (continuous_apply k).comp h
  refine continuous_pi fun k => continuous_pi fun l => ?_
  refine Continuous.div ((h' k).mul (h' l).star) ?_ fun a => by exact_mod_cast (li_pos i a).ne'
  unfold nn
  exact Complex.continuous_ofReal.comp
    (continuous_finset_sum _ fun k _ => Complex.continuous_normSq.comp (h' k))

lemma φ_Q (i) {a} (ha : a ∈ F) : φ i a ∈ Q := by
  refine Q_mk (li_pos i a) ?_
  rw [Fin.sum_univ_succAbove _ i, li_same]
  simp only [li_succ]
  rw [show ∑ j, a j ^ 4 = -1 from ha]; norm_num

lemma φ_ne (i) (a) (k) : φ i a k k ≠ 0 ↔ li i a k ≠ 0 := by
  have : (nn (li i a) : ℂ) ≠ 0 := by exact_mod_cast (li_pos i a).ne'
  rw [φ, div_ne_zero_iff, mt_ne]; exact and_iff_left this

noncomputable def ψ (i : Fin 4) (M : Fin 4 → Fin 4 → ℂ) : Fin 3 → ℂ :=
  fun j => M (i.succAbove j) i / M i i

lemma ψ_φ (i a) : ψ i (φ i a) = a := by
  have : (nn (li i a) : ℂ) ≠ 0 := by exact_mod_cast (li_pos i a).ne'
  funext j
  simp only [ψ, φ, mt, li_same, li_succ, star_one, mul_one]
  field_simp

lemma ψ_mt {i} {z : Fin 4 → ℂ} (h : z i ≠ 0) (j) : ψ i (mt z) j = z (i.succAbove j) / z i := by
  have : star (z i) ≠ 0 := star_ne_zero.2 h
  simp only [ψ, mt]
  rw [mul_div_mul_right _ _ this]

lemma ψ_F {i M} (h : M ∈ U i) : ψ i M ∈ F := by
  obtain ⟨z, h1, h2, rfl⟩ := Q_out h.1
  have hz := mt_ne.1 h.2
  change ∑ j, ψ i (mt z) j ^ 4 = -1
  simp only [ψ_mt hz, div_pow]
  rw [Fin.sum_univ_succAbove _ i] at h2
  rw [← Finset.sum_div, div_eq_iff (pow_ne_zero 4 hz)]
  linear_combination h2

lemma φ_ψ {i M} (h : M ∈ U i) : φ i (ψ i M) = M := by
  obtain ⟨z, h1, h2, rfl⟩ := Q_out h.1
  have hz := mt_ne.1 h.2
  have e : li i (ψ i (mt z)) = fun k => z k / z i := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [li_same, div_self hz]
    · rw [li_succ, ψ_mt hz]
  have en : nn (fun k => z k / z i) = 1 / Complex.normSq (z i) := by
    simp only [nn, Complex.normSq_div]
    rw [← Finset.sum_div]; congr 1
  funext k l
  have hs : star (z i) ≠ 0 := star_ne_zero.2 hz
  have hc : (Complex.normSq (z i) : ℂ) = z i * star (z i) := (Complex.mul_conj _).symm
  simp only [φ]
  rw [e, en]
  simp only [mt, star_div₀]
  push_cast
  rw [hc]
  field_simp

lemma U_sc (i) : IsSimplyConnected (U i) := by
  have : SimplyConnectedSpace F := F_sc J_sc
  have cψ : ContinuousOn (ψ i) (U i) := continuousOn_pi.2 fun j =>
    ContinuousOn.div (by fun_prop) (by fun_prop) fun M hM => hM.2
  let e : U i ≃ₜ F :=
    { toFun := fun M => ⟨ψ i M, ψ_F M.2⟩
      invFun := fun a => ⟨φ i a, φ_Q i a.2, (φ_ne i a i).2 (by rw [li_same]; exact one_ne_zero)⟩
      left_inv := fun M => Subtype.ext (φ_ψ M.2)
      right_inv := fun a => Subtype.ext (ψ_φ i a)
      continuous_toFun := (continuousOn_iff_continuous_restrict.1 cψ).subtype_mk _
      continuous_invFun := ((φ_cont i).comp continuous_subtype_val).subtype_mk _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

lemma U_inter (i k) : U i ∩ U (i.succAbove k) = φ i '' D k := by
  ext M
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨ψ i M, ⟨ψ_F h1, ?_⟩, φ_ψ h1⟩
    have := h2.2
    rwa [← φ_ψ h1, φ_ne, li_succ] at this
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨φ_Q i ha.1, (φ_ne i a i).2 (by rw [li_same]; exact one_ne_zero)⟩,
      φ_Q i ha.1, (φ_ne i a _).2 (by rw [li_succ]; exact ha.2)⟩

theorem Q_sc : SimplyConnectedSpace Q := by
  obtain ⟨ω, hω⟩ := root_ex
  have hω0 : ω ≠ 0 := fun h0 => by simp [h0] at hω
  let z : Fin 4 → ℂ := ![1, 1, ω, ω]
  have z0 : ∀ i, z i ≠ 0 := fun i => by fin_cases i <;> simp [z, hω0]
  have hp : 0 < nn z := nn_pos (z0 0)
  have hz : ∑ i, z i ^ 4 = 0 := by simp [Fin.sum_univ_four, z, hω]
  have im : ∀ S : Set (Fin 4 → Fin 4 → ℂ), S ⊆ Q → (Subtype.val '' (Subtype.val ⁻¹' S : Set Q)) = S :=
    fun S hS => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hS]
  have UQ : ∀ i, U i ⊆ Q := fun i M h => h.1
  have sc : ∀ i, IsSimplyConnected (Subtype.val ⁻¹' U i : Set Q) := fun i => by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, im _ (UQ i)]
    exact U_sc i
  refine sc_cover (X := Q) (fun i => Subtype.val ⁻¹' U i) ⟨_, Q_mk hp hz⟩ ?_ sc ?_ ?_ ?_
  · intro i
    have : (Subtype.val ⁻¹' U i : Set Q) = {M : Q | M.1 i i ≠ 0} := by
      ext M; exact ⟨fun h => h.2, fun h => ⟨M.2, h⟩⟩
    rw [this]
    exact isOpen_ne_fun ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))
      continuous_const
  · intro i
    exact ⟨Q_mk hp hz, div_ne_zero (mt_ne.2 (z0 i)) (by exact_mod_cast hp.ne')⟩
  · rintro ⟨M, hM⟩
    obtain ⟨y, h1, h2, rfl⟩ := Q_out hM
    have : ∃ i, y i ≠ 0 := by
      by_contra! h
      simp [nn, h] at h1
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hM, mt_ne.2 hi⟩
  · intro i j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · rw [inter_self]; exact (sc _).isPathConnected
    · rw [← preimage_inter, IsEmbedding.subtypeVal.isInducing.isPathConnected_iff,
        im _ (inter_subset_left.trans (UQ i)), U_inter]
      exact (D_pc k).image (φ_cont i)
end Frm4
end

theorem OMA.solution : OMA.R_mo_340017_R1.H1 := Frm4.Q_sc
