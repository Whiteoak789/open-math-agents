import OMAStatements.S_mo_507473_c2
import Mathlib

namespace HT507473

open OMA.S_mo_507473_c2 unitInterval
open scoped Matrix.Norms.L2Operator ContinuousMap

variable {n k : ℕ}

/-- Conjugation of a tuple by a unitary. -/
def cj (u : Matrix.unitaryGroup (Fin n) ℂ) (x : Tup n k) : Tup n k := fun j => u.1 * x j * star u.1

lemma cj_cont (u : Matrix.unitaryGroup (Fin n) ℂ) : Continuous (cj (k := k) u) :=
  continuous_pi fun j => (continuous_const.mul (continuous_apply j)).mul continuous_const

lemma cj_herm (u : Matrix.unitaryGroup (Fin n) ℂ) {x : Tup n k} (h : ∀ j, (x j).IsHermitian) (j) :
    (cj u x j).IsHermitian := by
  have := Matrix.isHermitian_mul_mul_conjTranspose u.1 (h j)
  exact this

lemma cj_norm (u : Matrix.unitaryGroup (Fin n) ℂ) (x : Tup n k) : ‖cj u x‖ = ‖x‖ := by
  have : ∀ j, ‖cj u x j‖ = ‖x j‖ := fun j => by
    unfold cj
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have h : ∀ j, ‖cj u x j‖₊ = ‖x j‖₊ := fun j => NNReal.eq (this j)
  simp only [Pi.norm_def, h]

lemma cj_trace (u : Matrix.unitaryGroup (Fin n) ℂ) (x : Tup n k) (j) : (cj u x j).trace = (x j).trace := by
  unfold cj
  rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- The mean normalised trace. -/
noncomputable def mt (x : Tup n k) : ℝ := (∑ j, (x j).trace).re / (n * k)

/-- The projection off the line of constant tuples. -/
noncomputable def P (x : Tup n k) : Tup n k := fun j => x j - ((mt x : ℝ) : ℂ) • 1

lemma mt_cont : Continuous (mt (n := n) (k := k)) := by
  unfold mt
  refine (Complex.continuous_re.comp (continuous_finsetSum _ fun j _ => ?_)).div_const _
  exact (continuous_apply j).matrix_trace

lemma P_cont : Continuous (P (n := n) (k := k)) :=
  continuous_pi fun j => (continuous_apply j).sub ((Complex.continuous_ofReal.comp mt_cont).smul continuous_const)

lemma mt_cj (u : Matrix.unitaryGroup (Fin n) ℂ) (x : Tup n k) : mt (cj u x) = mt x := by
  simp only [mt, cj_trace]

lemma P_cj (u : Matrix.unitaryGroup (Fin n) ℂ) (x : Tup n k) : P (cj u x) = cj u (P x) := by
  funext j
  simp only [P, mt_cj]
  show u.1 * x j * star u.1 - ((mt x : ℝ) : ℂ) • 1 = u.1 * (x j - ((mt x : ℝ) : ℂ) • 1) * star u.1
  have hu : u.1 * star u.1 = 1 := Unitary.coe_mul_star_self u
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hu]

lemma mt_lin (a b : ℝ) (x y : Tup n k) : mt (a • x + b • y) = a * mt x + b * mt y := by
  simp only [mt, Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Matrix.trace_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, Complex.add_re, Complex.smul_re, smul_eq_mul]
  ring

lemma P_lin (a b : ℝ) (x y : Tup n k) : P (a • x + b • y) = a • P x + b • P y := by
  funext j
  simp only [P, mt_lin, Pi.add_apply, Pi.smul_apply, smul_sub]
  push_cast
  simp only [add_smul, mul_smul, Complex.coe_smul]
  abel

lemma herm_lin (a b : ℝ) {x y : Tup n k} (hx : ∀ j, (x j).IsHermitian) (hy : ∀ j, (y j).IsHermitian) (j) :
    ((a • x + b • y) j).IsHermitian := by
  have h1 := hx j; have h2 := hy j
  unfold Matrix.IsHermitian at *
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1, h2]

lemma P_herm {x : Tup n k} (h : ∀ j, (x j).IsHermitian) (j) : (P x j).IsHermitian := by
  have h1 := h j
  unfold Matrix.IsHermitian at *
  simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1]

lemma P_trace (hn : 0 < n) (hk : 0 < k) {x : Tup n k} (h : ∀ j, (x j).IsHermitian) :
    ∑ j, (P x j).trace = 0 := by
  have him : (∑ j, (x j).trace).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : star (x j).trace = (x j).trace := by rw [← Matrix.trace_conjTranspose, h j]
    exact Complex.conj_eq_iff_im.1 this
  have hr : ∑ j, (x j).trace = (((∑ j, (x j).trace).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [him]; simp)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [P, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, mt, smul_eq_mul, nsmul_eq_mul]
  rw [sub_eq_zero]
  conv_lhs => rw [hr]
  push_cast
  field_simp

lemma P_of_trace {x : Tup n k} (h : ∑ j, (x j).trace = 0) : P x = x := by
  funext j; simp [P, mt, h]

lemma P_ne (hn : 0 < n) (hk : 0 < k) {x : Tup n k} (hx : x ∈ A n k) : P x ≠ 0 := fun h0 => by
  have hj : ∀ j, x j = ((mt x : ℝ) : ℂ) • 1 := fun j => sub_eq_zero.1 (congrFun h0 j)
  refine hx.2.2 ⟨mt x, ?_, funext hj⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : ‖x ⟨0, hk⟩‖ ≤ 1 := (norm_le_pi_norm x _).trans hx.2.1
  rw [hj, norm_smul, norm_one, mul_one, Complex.norm_real] at h1
  exact abs_le.1 h1

lemma mem_A {x : Tup n k} (h : ∀ j, (x j).IsHermitian) (h1 : ‖x‖ ≤ 1) (h2 : P x ≠ 0) (hn : 0 < n)
    (hk : 0 < k) : x ∈ A n k := by
  refine ⟨h, h1, ?_⟩
  rintro ⟨r, -, rfl⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine h2 (funext fun j => ?_)
  have : mt (fun _ : Fin k => ((r : ℂ) • 1 : Matrix (Fin n) (Fin n) ℂ)) = r := by
    simp [mt, Matrix.trace_smul]; field_simp
  show (r : ℂ) • 1 - ((mt _ : ℝ) : ℂ) • 1 = 0
  rw [this, sub_self]

/-- Radial projection to the sphere. -/
noncomputable def R (x : Tup n k) : Tup n k := ‖P x‖⁻¹ • P x

lemma R_mem (hn : 0 < n) (hk : 0 < k) {x : Tup n k} (hx : x ∈ A n k) : R x ∈ T n k := by
  have h0 := P_ne hn hk hx
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have := herm_lin ‖P x‖⁻¹ 0 (P_herm hx.1) (P_herm hx.1) j
    simpa [R] using this
  · rw [R, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · simp only [R, Pi.smul_apply, Matrix.trace_smul, ← Finset.smul_sum, P_trace hn hk hx.1, smul_zero]

lemma R_cj (u : Matrix.unitaryGroup (Fin n) ℂ) (x : Tup n k) : R (cj u x) = cj u (R x) := by
  funext j; simp [R, P_cj, cj_norm, cj]

lemma T_sub (hn : 0 < n) (hk : 0 < k) {x : Tup n k} (hx : x ∈ T n k) : x ∈ A n k :=
  mem_A hx.1 hx.2.1.le (by
    rw [P_of_trace hx.2.2]; intro h; have := hx.2.1; rw [h] at this; simp at this) hn hk

lemma R_T {x : Tup n k} (hx : x ∈ T n k) : R x = x := by
  rw [R, P_of_trace hx.2.2, hx.2.1]; simp

lemma mix (hn : 0 < n) (hk : 0 < k) {x y : Tup n k} (hx : x ∈ A n k) (hy : y ∈ A n k) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : a • P x + b • P y ≠ 0) : a • x + b • y ∈ A n k := by
  refine mem_A (herm_lin a b hx.1 hy.1) ?_ (by rwa [P_lin]) hn hk
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  nlinarith [hx.2.1, hy.2.1]

/-- The straight homotopy from the identity to the radial projection. -/
noncomputable def Hf (t : ℝ) (x : Tup n k) : Tup n k := (1 - t) • x + t • R x

lemma Hf_mem (hn : 0 < n) (hk : 0 < k) {x : Tup n k} (hx : x ∈ A n k) (t : I) : Hf t x ∈ A n k := by
  have h0 := P_ne hn hk hx
  have hT := R_mem hn hk hx
  refine mix hn hk hx (T_sub hn hk hT) (by linarith [t.2.2]) t.2.1 (by ring) ?_
  rw [P_of_trace hT.2.2, R, smul_smul, ← add_smul]
  have h1 : 0 < ‖P x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 h0)
  refine smul_ne_zero (ne_of_gt ?_) h0
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos h h1; linarith [t.2.2]

lemma Hf_cj (u : Matrix.unitaryGroup (Fin n) ℂ) (t : ℝ) (x : Tup n k) : Hf t (cj u x) = cj u (Hf t x) := by
  funext j; simp [Hf, R_cj, cj, mul_add, add_mul]

lemma R_cont (hn : 0 < n) (hk : 0 < k) : Continuous fun x : A n k => R x.1 :=
  ((P_cont.comp continuous_subtype_val).norm.inv₀ fun x => norm_ne_zero_iff.2 (P_ne hn hk x.2)).smul
    (P_cont.comp continuous_subtype_val)

lemma quot_open (S : Set (Tup n k)) (hS : ∀ u, ∀ x ∈ S, cj u x ∈ S) :
    IsOpenQuotientMap (Quotient.mk (conj S)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  refine isOpen_coinduced.2 ?_
  have : Quotient.mk (conj S) ⁻¹' (Quotient.mk (conj S) '' U) =
      ⋃ u, (fun x : S => (⟨cj u x.1, hS u _ x.2⟩ : S)) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨u, hu⟩ := Quotient.exact hxy.symm
      refine ⟨u, ?_⟩
      have : (⟨cj u x.1, hS u _ x.2⟩ : S) = y := Subtype.ext (funext fun j => (hu j).symm)
      rwa [this]
    · rintro ⟨u, hu⟩
      exact ⟨_, hu, (Quotient.sound (s := conj S) ⟨u, fun j => rfl⟩).symm⟩
  change IsOpen (Quotient.mk (conj S) ⁻¹' (Quotient.mk (conj S) '' U))
  rw [this]
  exact isOpen_iUnion fun u => hU.preimage
    (((cj_cont u).comp continuous_subtype_val).subtype_mk _)

lemma A_inv (hn : 0 < n) (hk : 0 < k) (u) (x : Tup n k) (hx : x ∈ A n k) : cj u x ∈ A n k := by
  refine mem_A (cj_herm u hx.1) ((cj_norm u x).trans_le hx.2.1) (fun h => ?_) hn hk
  have := cj_norm u (P x)
  rw [← P_cj, h, norm_zero] at this
  exact P_ne hn hk hx (norm_eq_zero.1 this.symm)

lemma equiv (hn : 0 < n) (hk : 0 < k) :
    Nonempty (Quotient (conj (A n k)) ≃ₕ Quotient (conj (T n k))) := by
  let f : C(Quotient (conj (A n k)), Quotient (conj (T n k))) :=
    ⟨Quotient.map (fun x => ⟨R x.1, R_mem hn hk x.2⟩) (by
      rintro x y ⟨u, h⟩
      refine ⟨u, fun j => ?_⟩
      have : y.1 = cj u x.1 := funext h
      show R y.1 j = _
      rw [this, R_cj]; rfl), by
      refine Continuous.quotient_map' ((R_cont hn hk).subtype_mk _) _⟩
  let g : C(Quotient (conj (T n k)), Quotient (conj (A n k))) :=
    ⟨Quotient.map (fun x => ⟨x.1, T_sub hn hk x.2⟩) (by rintro x y ⟨u, h⟩; exact ⟨u, h⟩), by
      refine Continuous.quotient_map' (continuous_subtype_val.subtype_mk _) _⟩
  have hq := quot_open (A n k) (A_inv hn hk)
  let F : I × Quotient (conj (A n k)) → Quotient (conj (A n k)) := fun p =>
    Quotient.map (fun x => (⟨Hf p.1 x.1, Hf_mem hn hk x.2 p.1⟩ : A n k)) (by
      rintro x y ⟨u, h⟩
      refine ⟨u, fun j => ?_⟩
      have : y.1 = cj u x.1 := funext h
      show Hf _ y.1 j = _
      rw [this, Hf_cj]; rfl) p.2
  have hF : Continuous F := by
    rw [← (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff]
    have hc : Continuous fun p : I × A n k => (⟨Hf p.1 p.2.1, Hf_mem hn hk p.2.2 p.1⟩ : A n k) := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun p : I × A n k => ((p.1 : I) : ℝ) := continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h1).smul (continuous_subtype_val.comp continuous_snd)).add
        (h1.smul ((R_cont hn hk).comp continuous_snd))
    exact hq.continuous.comp hc
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨F, hF⟩, fun q => ?_, fun q => ?_⟩⟩
    · induction q using Quotient.inductionOn with | _ x =>
      refine congrArg (Quotient.mk _) (Subtype.ext ?_)
      show Hf ((0 : I) : ℝ) x.1 = x.1
      simp [Hf]
    · induction q using Quotient.inductionOn with | _ x =>
      refine congrArg (Quotient.mk _) (Subtype.ext ?_)
      show Hf ((1 : I) : ℝ) x.1 = R x.1
      simp [Hf]
  · have : f.comp g = ContinuousMap.id _ := by
      ext q
      induction q using Quotient.inductionOn with | _ x =>
      exact congrArg (Quotient.mk _) (Subtype.ext (R_T x.2))
    rw [this]

lemma joined (hn : 0 < n) (hk : 0 < k) {x y : Tup n k} (hx : x ∈ A n k) (hy : y ∈ A n k)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • P x + b • P y ≠ 0) : JoinedIn (A n k) x y := by
  refine JoinedIn.of_segment_subset ?_
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  exact mix hn hk hx hy ha hb hab (h a b ha hb hab)

lemma pathconn (hn : 2 ≤ n) (hk : 0 < k) : IsPathConnected (A n k) := by
  have hn0 : 0 < n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let M1 : Matrix (Fin n) (Fin n) ℂ := Matrix.single i0 i1 1 + Matrix.single i1 i0 1
  let M2 : Matrix (Fin n) (Fin n) ℂ := Matrix.single i0 i0 1 - Matrix.single i1 i1 1
  have hM1 : M1.IsHermitian := by
    simp [M1, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single, add_comm]
  have hM2 : M2.IsHermitian := by
    simp [M2, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_single]
  have t1 : M1.trace = 0 := by
    simp [M1, Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ h01,
      Matrix.trace_single_eq_of_ne _ _ _ h01.symm]
  have t2 : M2.trace = 0 := by simp [M2, Matrix.trace_sub]
  have ind : ∀ a b : ℝ, a • M1 + b • M2 = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have e1 := congrFun (congrFun h i0) i1
    have e2 := congrFun (congrFun h i0) i0
    simp [M1, M2, Matrix.single_apply, h01, h01.symm] at e1 e2
    exact ⟨e1, e2⟩
  let y1 : Tup n k := fun _ => M1
  let y2 : Tup n k := fun _ => M2
  have ind' : ∀ a b : ℝ, a • y1 + b • y2 = 0 → a = 0 ∧ b = 0 := fun a b h => ind a b (congrFun h ⟨0, hk⟩)
  have hy1 : y1 ≠ 0 := fun h => one_ne_zero (ind' 1 0 (by rw [h]; simp)).1
  have hy2 : y2 ≠ 0 := fun h => one_ne_zero (ind' 0 1 (by rw [h]; simp)).2
  have mk : ∀ y : Tup n k, y ≠ 0 → (∀ j, (y j).IsHermitian) → ∑ j, (y j).trace = 0 →
      P (‖y‖⁻¹ • y) = ‖y‖⁻¹ • y ∧ ‖y‖⁻¹ • y ∈ A n k := fun y h0 hh ht => by
    have hT : ‖y‖⁻¹ • y ∈ T n k := by
      refine ⟨fun j => by simpa using herm_lin ‖y‖⁻¹ 0 hh hh j, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · simp only [Pi.smul_apply, Matrix.trace_smul, ← Finset.smul_sum, ht, smul_zero]
    exact ⟨P_of_trace hT.2.2, T_sub hn0 hk hT⟩
  obtain ⟨p1, m1⟩ := mk y1 hy1 (fun _ => hM1) (by simp [y1, t1])
  obtain ⟨p2, m2⟩ := mk y2 hy2 (fun _ => hM2) (by simp [y2, t2])
  have c1 : ‖y1‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hy1)
  have c2 : ‖y2‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hy2)
  have j12 : JoinedIn (A n k) (‖y1‖⁻¹ • y1) (‖y2‖⁻¹ • y2) := by
    refine joined hn0 hk m1 m2 fun a b _ _ hab h => ?_
    rw [p1, p2, smul_smul, smul_smul] at h
    obtain ⟨h1, h2⟩ := ind' _ _ h
    have h1 := (mul_eq_zero.1 h1).resolve_right c1
    have h2 := (mul_eq_zero.1 h2).resolve_right c2
    linarith
  refine ⟨_, m1, fun {x} hx => ?_⟩
  by_cases hc : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • P x + b • P (‖y1‖⁻¹ • y1) ≠ 0
  · exact (joined hn0 hk hx m1 hc).symm
  · push Not at hc
    obtain ⟨a, b, ha, hb, hab, h⟩ := hc
    have hx0 := P_ne hn0 hk hx
    rw [p1, smul_smul] at h
    have ha0 : a ≠ 0 := fun h0 => by
      rw [h0, zero_smul, zero_add] at h
      have hb1 : b = 1 := by linarith
      rw [hb1, one_mul] at h
      exact (smul_ne_zero c1 hy1) h
    have hb0 : b ≠ 0 := fun h0 => by
      rw [h0, zero_mul, zero_smul, add_zero] at h
      exact smul_ne_zero ha0 hx0 h
    refine j12.trans (joined hn0 hk hx m2 fun a' b' _ _ hab' h' => ?_).symm
    rw [p2, smul_smul] at h'
    have h3 : (-(a' * (b * ‖y1‖⁻¹))) • y1 + (a * (b' * ‖y2‖⁻¹)) • y2 = 0 := by
      have e1 : a' • (a • P x + (b * ‖y1‖⁻¹) • y1) = 0 := by rw [h, smul_zero]
      have e2 : a • (a' • P x + (b' * ‖y2‖⁻¹) • y2) = 0 := by rw [h', smul_zero]
      have : a • (a' • P x + (b' * ‖y2‖⁻¹) • y2) - a' • (a • P x + (b * ‖y1‖⁻¹) • y1) = 0 := by
        rw [e1, e2, sub_zero]
      rw [← this]; module
    obtain ⟨h4, h5⟩ := ind' _ _ h3
    have h4 := (mul_eq_zero.1 (neg_eq_zero.1 h4)).resolve_right (mul_ne_zero hb0 c1)
    have h5 := (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left ha0)).resolve_right c2
    linarith

end HT507473

open HT507473 OMA.S_mo_507473_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_507473_c2.main := by
  intro n k hn hk
  refine ⟨equiv hn hk, fun h2 => ?_⟩
  have : PathConnectedSpace (A n k) := isPathConnected_iff_pathConnectedSpace.1 (pathconn h2 hk)
  infer_instance
