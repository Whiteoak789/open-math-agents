import OMAStatements.S_wp_hermite_s_problem_c2

open OMA.S_wp_hermite_s_problem_c2 Polynomial Filter Topology

namespace HermiteExpansion

variable {d k c n : ℕ} {x : ℝ}

noncomputable def poly (v : Vec n) : ℚ[X] := ofFn n v

lemma coeff_poly (v : Vec n) (i : ℕ) : (poly v).coeff i = entry v i := by
  by_cases h : i < n
  · rw [entry, dif_pos h]; exact ofFn_coeff_eq_val_of_lt v h
  · rw [entry, dif_neg h]; exact ofFn_coeff_eq_zero_of_ge v (le_of_not_gt h)

lemma poly_pad {p : ℚ[X]} (h : p.natDegree < n) : poly (toFn n p) = p :=
  ofFn_comp_toFn_eq_id_of_natDegree_lt h

lemma value_eq (v : Vec (d + 1)) (q : ℚ) : value v q = (poly v).eval q := by
  have h : (poly v).natDegree < d + 1 := ofFn_natDegree_lt (by omega) v
  rw [eval_eq_sum_range' h]
  simp only [value, coeff_poly]

lemma value_cast (v : Vec (d + 1)) (q : ℚ) :
    (value v q : ℝ) = aeval (q : ℝ) (poly v) := by
  rw [value_eq]
  exact (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) q (poly v)).symm

lemma head_iff (v : Vec (d + 1)) :
    entry v d ≠ 0 ↔ poly v ≠ 0 ∧ (poly v).natDegree = d := by
  rw [← coeff_poly]
  constructor
  · intro h
    exact ⟨fun e => h (by rw [e, coeff_zero]),
      natDegree_eq_of_le_of_coeff_ne_zero
        (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) v)) h⟩
  · rintro ⟨h, e⟩
    have ht : (poly v).coeff (poly v).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h
    rwa [e] at ht

noncomputable def productAt (d i : ℕ) : ℚ[X] :=
  poly (factors d i).1 * poly (factors d i).2

lemma differs_iff (v : Vec (d + 1)) (i : ℕ) :
    differs v i = true ↔ poly v ≠ productAt d i := by
  simp only [differs, decide_eq_true_eq, productAt]
  constructor
  · rintro ⟨r, hr⟩ e
    apply hr
    simpa only [coeff_mul, coeff_poly] using congrArg (fun p : ℚ[X] => p.coeff r) e
  · intro h
    by_contra! hn
    apply h
    ext r
    by_cases hr : r < 2 * d + 1
    · rw [coeff_mul]
      simp only [coeff_poly]
      exact hn ⟨r, hr⟩
    · have h₀ : (poly v).natDegree < d + 1 := ofFn_natDegree_lt (by omega) v
      have hb (w : Vec d) : (poly w).natDegree ≤ d := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        rw [coeff_poly, entry, dif_neg (by omega)]
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (poly v).natDegree < r),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
          (Nat.add_le_add (hb _) (hb _))) (by omega : d + d < r))]

/-- 可约非零多项式必能在有限阶段被两个较低次数的因子排除。 -/
lemma sieve {v : Vec (d + 1)} (hn : poly v ≠ 0) (hd : (poly v).natDegree = d)
    (hp : 0 < d) : (∀ i, differs v i = true) ↔ Irreducible (poly v) := by
  simp only [differs_iff]
  constructor
  · intro h
    refine ⟨not_isUnit_of_natDegree_pos _ (hd.symm ▸ hp), ?_⟩
    intro a b eq
    have ha : a ≠ 0 := fun e => hn (by rw [eq, e, zero_mul])
    have hb : b ≠ 0 := fun e => hn (by rw [eq, e, mul_zero])
    have hsum := hd
    rw [eq, natDegree_mul ha hb] at hsum
    by_cases ua : a.natDegree = 0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha, ua]; rfl))
    by_cases ub : b.natDegree = 0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb, ub]; rfl))
    exfalso
    let f : Vec d × Vec d := (toFn d a, toFn d b)
    apply h (Encodable.encode f)
    have hf : factors d (Encodable.encode f) = f := by simp [factors]
    rw [productAt, hf]
    change poly v = poly (toFn d a) * poly (toFn d b)
    rw [poly_pad (by omega : a.natDegree < d), poly_pad (by omega : b.natDegree < d)]
    exact eq
  · intro irr i eq
    unfold productAt at eq
    have ha : poly (factors d i).1 ≠ 0 := fun e => hn (by rw [eq, e, zero_mul])
    have hb : poly (factors d i).2 ≠ 0 := fun e => hn (by rw [eq, e, mul_zero])
    have hsum := hd
    rw [eq, natDegree_mul ha hb] at hsum
    have bound (w : Vec d) : (poly w).natDegree < d := ofFn_natDegree_lt hp w
    rcases irr.isUnit_or_isUnit eq with h | h
    · have := natDegree_eq_zero_of_isUnit h
      have := bound (factors d i).2
      omega
    · have := natDegree_eq_zero_of_isUnit h
      have := bound (factors d i).1
      omega

lemma pass_iff (d k c : ℕ) (s : ℕ → ℚ) :
    passes d s k c = true ↔
    entry (readModel d c).1 d ≠ 0 ∧ (readModel d c).2.1 ≤ (readModel d c).2.2 ∧
    ∀ j ≤ k, differs (readModel d c).1 j = true ∧ closeAt (readModel d c) s j = true := by
  simp only [passes, decide_eq_true_eq, Fin.forall_iff, Nat.lt_succ_iff]

lemma close_iff (M : Model d) (s : ℕ → ℚ) (j : ℕ) :
    closeAt M s j = true ↔
    |(bisect M.1 M.2 j).1 - s j| ≤ 2 * scale j ∧
    |(bisect M.1 M.2 j).2 - s j| ≤ 2 * scale j ∧
    value M.1 (bisect M.1 M.2 j).1 ≤ scale j ∧
    -scale j ≤ value M.1 (bisect M.1 M.2 j).2 := by
  simp only [closeAt, decide_eq_true_eq]

lemma scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

lemma scale_anti : Antitone scale :=
  fun _ _ le => pow_le_pow_of_le_one (by norm_num) (by norm_num) le

lemma scale_limit : Tendsto (fun j => (scale j : ℝ)) atTop (𝓝 0) := by
  simp only [scale, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma sample_bound (x : ℝ) (j : ℕ) : |(sample x j : ℝ) - x| ≤ (scale j : ℝ) := by
  have hs : (0 : ℝ) < scale j := by exact_mod_cast scale_pos j
  have h₁ := (le_div_iff₀ hs).mp (Int.floor_le (x / (scale j : ℝ)))
  have h₂ := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x / (scale j : ℝ)))
  unfold sample
  push_cast
  rw [abs_le]
  constructor <;> linarith

lemma near_sample {q : ℚ} {j : ℕ} (h : |(q : ℝ) - x| ≤ (scale j : ℝ)) :
    |q - sample x j| ≤ 2 * scale j := by
  have b := abs_le.mp (sample_bound x j)
  have a := abs_le.mp h
  have t : |(q : ℝ) - sample x j| ≤ 2 * (scale j : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  exact_mod_cast t

lemma near_input {q : ℚ} {j : ℕ} (h : |q - sample x j| ≤ 2 * scale j) :
    |(q : ℝ) - x| ≤ 3 * (scale j : ℝ) := by
  have t : |(q : ℝ) - sample x j| ≤ 2 * (scale j : ℝ) := by exact_mod_cast h
  have a := abs_le.mp t
  have b := abs_le.mp (sample_bound x j)
  rw [abs_le]; constructor <;> linarith

lemma recovers {q : ℕ → ℚ} (h : ∀ j, |(q j : ℝ) - x| ≤ 3 * (scale j : ℝ)) :
    Tendsto (fun j => (q j : ℝ)) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun j => 3 * (scale j : ℝ)) atTop (𝓝 0) := by
    simpa using scale_limit.const_mul 3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => dist_nonneg) (fun j => by rw [Real.dist_eq]; exact h j)

/-- 对任意有限精度，都可以用足够小的非零单项式系数避开已检查的有限个乘积。 -/
lemma finite_fit (d : ℕ) (x : ℝ) (k : ℕ) : ∃ c, passes d (sample x) k c = true := by
  let q := sample x k
  let bad := (Set.Iic k).image (fun i => (productAt d i).coeff d)
  have hb : bad.Finite := (Set.finite_Iic k).image _
  have hpos := scale_pos k
  have hden : 0 < |q ^ d| + 1 := by positivity
  obtain ⟨t, ⟨ht, ht'⟩, htbad⟩ :=
    (Set.Ioo_infinite (div_pos hpos hden)).exists_notMem_finite hb
  let p : ℚ[X] := C t * X ^ d
  have hd : p.natDegree = d := natDegree_C_mul_X_pow d t ht.ne'
  have hc : p.coeff d = t := by simp [p]
  let v := toFn (d + 1) p
  have hv : poly v = p := poly_pad (by omega)
  let M : Model d := (v, q, q)
  refine ⟨Encodable.encode M, (pass_iff _ _ _ _).mpr ?_⟩
  have hread : readModel d (Encodable.encode M) = M := by simp [readModel]
  rw [hread]
  refine ⟨?_, le_rfl, ?_⟩
  · change entry v d ≠ 0
    rw [← coeff_poly, hv, hc]
    exact ht.ne'
  intro j hj
  constructor
  · apply (differs_iff v j).mpr
    intro e
    apply htbad
    refine ⟨j, hj, ?_⟩
    change (productAt d j).coeff d = t
    rw [← e, hv, hc]
  · have hq : |q - sample x j| ≤ 2 * scale j := by
      apply near_sample
      exact (sample_bound x k).trans (by exact_mod_cast scale_anti hj)
    have hval : |value v q| ≤ scale j := by
      rw [value_eq, hv]
      simp only [p, eval_mul, eval_C, eval_pow, eval_X, abs_mul, abs_of_pos ht]
      have hlt := (lt_div_iff₀ hden).mp ht'
      linarith [scale_anti hj]
    have same (i : ℕ) : bisect v (q, q) i = (q, q) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [bisect, ih]
        simp only [show (q + q) / 2 = q by ring, ite_self]
    rw [close_iff]
    unfold M
    simp only [same]
    exact ⟨hq, hq, (abs_le.mp hval).2, (abs_le.mp hval).1⟩

/-- 输入为二进制截断值序列。有效性证明只用于保证搜索终止，运行时只读取有理数。 -/
def searchDigit (d : ℕ) (s : ℕ → ℚ) (k : ℕ) (hs : ∃ x, sample x = s) : ℕ :=
  Nat.find (p := fun c => passes d s k c = true) (by
    obtain ⟨x, rfl⟩ := hs
    exact finite_fit d x k)

/-- 任意通过所有精度检验的固定码都给出输入的不可约方程。 -/
lemma fixed_degree (h : ∀ k, passes d (sample x) k c = true) : HasDegree d x := by
  let M := readModel d c
  let l (j : ℕ) := (bisect M.1 M.2 j).1
  let r (j : ℕ) := (bisect M.1 M.2 j).2
  have hs (j : ℕ) : differs M.1 j = true ∧ closeAt M (sample x) j = true :=
    ((pass_iff _ _ _ _).mp (h j)).2.2 j le_rfl
  have hc (j : ℕ) := (close_iff _ _ _).mp (hs j).2
  have hl := recovers (x := x) (q := l) (fun j => near_input (hc j).1)
  have hr := recovers (x := x) (q := r) (fun j => near_input (hc j).2.1)
  have cont : Continuous (fun z : ℝ => aeval z (poly M.1)) := Polynomial.continuous_aeval _
  have hu : aeval x (poly M.1) ≤ (0 : ℝ) := by
    apply le_of_tendsto_of_tendsto' ((cont.tendsto x).comp hl) scale_limit
    intro j
    change aeval (l j : ℝ) (poly M.1) ≤ (scale j : ℝ)
    rw [← value_cast]
    exact Rat.cast_le.mpr (hc j).2.2.1
  have hd : (0 : ℝ) ≤ aeval x (poly M.1) := by
    have hn : Tendsto (fun j => (↑(-scale j) : ℝ)) atTop (𝓝 0) := by
      simpa only [Rat.cast_neg, neg_zero] using scale_limit.neg
    apply le_of_tendsto_of_tendsto' hn ((cont.tendsto x).comp hr)
    intro j
    change (↑(-scale j) : ℝ) ≤ aeval (r j : ℝ) (poly M.1)
    rw [← value_cast]
    exact Rat.cast_le.mpr (hc j).2.2.2
  have hz := le_antisymm hu hd
  obtain ⟨hne, hdeg⟩ := (head_iff M.1).mp ((pass_iff _ _ _ _).mp (h 0)).1
  have hpos := natDegree_pos_of_aeval_root hne hz (fun y hy => by simpa using hy)
  exact ⟨poly M.1, (sieve hne hdeg (by omega)).mp (fun j => (hs j).1), hdeg, hz⟩

/-- 取使根处导数为正的符号。特征零保证不可约多项式的根都是单根。 -/
lemma orient (h : HasDegree d x) :
    ∃ p : ℚ[X], Irreducible p ∧ p.natDegree = d ∧ aeval x p = 0 ∧
      0 < aeval x (derivative p) := by
  obtain ⟨p, hi, hd, hx⟩ := h
  rcases lt_or_gt_of_ne (hi.separable.aeval_derivative_ne_zero hx) with hn | hp
  · have assoc : Associated p (-p) := ⟨-1, by simp⟩
    exact ⟨-p, assoc.irreducible hi, by simpa using hd, by simp [hx], by simpa using hn⟩
  · exact ⟨p, hi, hd, hx, hp⟩

lemma bracket {p : ℚ[X]} (hp : 0 < aeval x (derivative p)) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < (b : ℝ) ∧ (b : ℝ) - a ≤ 1 ∧
      StrictMonoOn (fun z : ℝ => aeval z p) (Set.Icc (a : ℝ) (b : ℝ)) := by
  have h : ∀ᶠ y : ℝ in 𝓝 x, 0 < aeval y (derivative p) :=
    (Polynomial.continuous_aeval (derivative p)).continuousAt.eventually (lt_mem_nhds hp)
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := h.exists_Ioo_subset
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (max_lt hl (by linarith : x - 1/2 < x))
  obtain ⟨b, hxb, hb⟩ := exists_rat_btwn (lt_min hu (by linarith : x < x + 1/2))
  obtain ⟨hla, ha'⟩ := max_lt_iff.mp ha
  obtain ⟨hbu, hb'⟩ := lt_min_iff.mp hb
  refine ⟨a, b, hax, hxb, by linarith, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (Polynomial.continuous_aeval p).continuousOn
  intro z hz
  obtain ⟨haz, hzb⟩ := interior_subset hz
  rw [Polynomial.deriv_aeval]
  exact sub ⟨hla.trans_le haz, hzb.trans_lt hbu⟩

def Encloses (x : ℝ) (a b : ℚ) (j : ℕ) (u : ℚ × ℚ) : Prop :=
  (a : ℝ) ≤ u.1 ∧ (u.1 : ℝ) ≤ x ∧ x ≤ (u.2 : ℝ) ∧ (u.2 : ℝ) ≤ b ∧
    (u.2 : ℝ) - u.1 ≤ (scale j : ℝ)

lemma half_step {v : Vec (d + 1)} {a b : ℚ} {j : ℕ} {u : ℚ × ℚ}
    (hz : aeval x (poly v) = 0)
    (hm : StrictMonoOn (fun z : ℝ => aeval z (poly v)) (Set.Icc (a : ℝ) (b : ℝ)))
    (h : Encloses x a b j u) :
    Encloses x a b (j + 1)
      (let m := (u.1 + u.2) / 2
       if value v m < 0 then (m, u.2) else (u.1, m)) := by
  obtain ⟨hal, hlx, hxr, hrb, hw⟩ := h
  let m := (u.1 + u.2) / 2
  have mid : (m : ℝ) = ((u.1 : ℝ) + u.2) / 2 := by unfold m; push_cast; rfl
  have hm' : (m : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := by
    constructor <;> linarith
  have hx' : x ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨hal.trans hlx, hxr.trans hrb⟩
  have side := hm.lt_iff_lt hm' hx'
  simp only [hz, ← value_cast, Rat.cast_lt_zero] at side
  have hscale : (scale (j + 1) : ℝ) = (scale j : ℝ) / 2 := by
    simp only [scale, pow_succ]; push_cast; ring
  change Encloses x a b (j + 1) (if value v m < 0 then (m, u.2) else (u.1, m))
  split_ifs with hs
  · exact ⟨hm'.1, (side.mp hs).le, hxr, hrb, by dsimp; linarith⟩
  · exact ⟨hal, hlx, le_of_not_gt (mt side.mpr hs), hm'.2, by dsimp; linarith⟩

lemma good_bracket {v : Vec (d + 1)} {a b : ℚ}
    (hz : aeval x (poly v) = 0)
    (ha : (a : ℝ) < x) (hb : x < (b : ℝ)) (hw : (b : ℝ) - a ≤ 1)
    (hm : StrictMonoOn (fun z : ℝ => aeval z (poly v)) (Set.Icc (a : ℝ) (b : ℝ)))
    (j : ℕ) : closeAt (d := d) (v, a, b) (sample x) j = true := by
  have enc (i : ℕ) : Encloses x a b i (bisect v (a, b) i) := by
    induction i with
    | zero => exact ⟨le_rfl, ha.le, hb.le, le_rfl, by simpa [bisect, scale] using hw⟩
    | succ i ih => rw [bisect]; exact half_step hz hm ih
  let u := bisect v (a, b) j
  obtain ⟨hal, hlx, hxr, hrb, width⟩ : Encloses x a b j u := enc j
  have hl : (u.1 : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨hal, hlx.trans hb.le⟩
  have hr : (u.2 : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨ha.le.trans hxr, hrb⟩
  have hx : x ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨ha.le, hb.le⟩
  have lo := hm.monotoneOn hl hx hlx
  have hi := hm.monotoneOn hx hr hxr
  simp only [hz, ← value_cast, Rat.cast_nonpos, Rat.cast_nonneg] at lo hi
  have hs := scale_pos j
  apply (close_iff _ _ _).mpr
  exact ⟨near_sample (q := u.1) (by rw [abs_le]; constructor <;> linarith),
    near_sample (q := u.2) (by rw [abs_le]; constructor <;> linarith),
    lo.trans hs.le, (neg_nonpos.mpr hs.le).trans hi⟩

lemma degree_fixed (h : HasDegree d x) : ∃ c, ∀ k, passes d (sample x) k c = true := by
  obtain ⟨p, hi, hd, hz, hp⟩ := orient h
  obtain ⟨a, b, ha, hb, hw, hm⟩ := bracket hp
  let v := toFn (d + 1) p
  have hv : poly v = p := poly_pad (by omega)
  have hpos : 0 < d := hd ▸ natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have hne : poly v ≠ 0 := hv.symm ▸ hi.ne_zero
  have hdeg : (poly v).natDegree = d := by rw [hv, hd]
  have hs := (sieve hne hdeg hpos).mpr (by rw [hv]; exact hi)
  let M : Model d := (v, a, b)
  refine ⟨Encodable.encode M, fun k => (pass_iff _ _ _ _).mpr ?_⟩
  have hread : readModel d (Encodable.encode M) = M := by simp [readModel]
  rw [hread]
  exact ⟨(head_iff v).mpr ⟨hne, hdeg⟩, Rat.cast_le.mp (ha.trans hb).le,
    fun j _ => ⟨hs j, good_bracket (v := v) (by rw [hv, hz]) ha hb hw
      (by rw [hv]; exact hm) j⟩⟩


/-- 检验随精度累积，首个合格码只会增大。 -/
lemma pass_down {s : ℕ → ℚ} {j : ℕ} (le : j ≤ k) (h : passes d s k c = true) :
    passes d s j c = true := by
  obtain ⟨h₁, h₂, h₃⟩ := (pass_iff _ _ _ _).mp h
  exact (pass_iff _ _ _ _).mpr ⟨h₁, h₂, fun i hi => h₃ i (hi.trans le)⟩

lemma periodic_bound {a : ℕ → ℕ} (hm : Monotone a) (h : EventuallyPeriodic a) :
    BddAbove (Set.range a) := by
  obtain ⟨N, p, _, hp, he⟩ := h
  refine ⟨a (N + p), ?_⟩
  rintro _ ⟨i, rfl⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i ≤ N + p
    · exact hm hi
    · have eq := he (i - p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at eq
      exact eq.le.trans (ih (i - p) (by omega))

lemma stable {a : ℕ → ℕ} (hm : Monotone a) (hb : BddAbove (Set.range a)) :
    ∃ N, ∀ i ≥ N, a i = a N := by
  obtain ⟨N, hN⟩ := Nat.sSup_mem (Set.range_nonempty a) hb
  refine ⟨N, fun i hi => le_antisymm ?_ (hm hi)⟩
  exact (le_csSup hb (Set.mem_range_self i)).trans hN.ge

lemma criterion {a : ℕ → ℕ}
    (h : ∀ k, IsLeast {c | passes d (sample x) k c = true} (a k)) :
    EventuallyPeriodic a ↔ HasDegree d x := by
  have hm : Monotone a := fun i j le => (h i).2 (pass_down le (h j).1)
  constructor
  · intro hp
    obtain ⟨N, hn⟩ := stable hm (periodic_bound hm hp)
    apply fixed_degree (c := a N)
    intro k
    have hh : passes d (sample x) (N + k) (a (N + k)) = true := (h _).1
    rw [hn (N + k) (by omega)] at hh
    exact pass_down (by omega) hh
  · intro hx
    obtain ⟨c, hc⟩ := degree_fixed hx
    have hb : BddAbove (Set.range a) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (h i).2 (hc i)
    obtain ⟨N, hn⟩ := stable hm hb
    exact ⟨N + 1, 1, by omega, by omega,
      fun i hi => (hn (i + 1) (by omega)).trans (hn i (by omega)).symm⟩

end HermiteExpansion

open HermiteExpansion

theorem OMA.solution : type_of% @OMA.S_wp_hermite_s_problem_c2.main := by
  intro d
  let a : ℝ → ℕ → ℕ := fun x k => searchDigit d (sample x) k ⟨x, rfl⟩
  have first (x : ℝ) (k : ℕ) :
      IsLeast {c | passes d (sample x) k c = true} (a x k) :=
    ⟨Nat.find_spec (finite_fit d x k), fun _ h => Nat.find_min' (finite_fit d x k) h⟩
  have accuracy (x : ℝ) (k : ℕ) :
      |(convergent d k (a x k) : ℝ) - x| ≤ 3 * (scale k : ℝ) := by
    have hh := ((pass_iff d k (a x k) (sample x)).mp (first x k).1).2.2 k le_rfl
    exact near_input ((close_iff _ _ _).mp hh.2).1
  refine ⟨a, first, accuracy, ?_, fun x => criterion (first x)⟩
  intro x y hxy
  have hx := recovers (q := fun k => convergent d k (a x k)) (accuracy x)
  have hy := recovers (q := fun k => convergent d k (a y k)) (accuracy y)
  rw [hxy] at hx
  exact tendsto_nhds_unique hx hy
