import OMAStatements.S_mo_486019_c2

namespace OMA.P_mo_486019_c2

open MvPolynomial OMA.S_mo_486019_c2

noncomputable def F : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 * (X 0 ^ 2 - C 4) ^ 2 + X 1 ^ 2

noncomputable def G : MvPolynomial (Fin 2) ℝ :=
  X 1 * (X 1 - C 1 - X 0) * (X 1 - C 1 + X 0) * (X 1 - C 3 - X 0) * (X 1 - C 3 + X 0)

lemma evalF (v : Fin 2 → ℝ) : eval v F = v 0 ^ 2 * (v 0 ^ 2 - 4) ^ 2 + v 1 ^ 2 := by
  simp [F]

lemma evalG (x y : ℝ) :
    eval ![x, y] G = y * (y - 1 - x) * (y - 1 + x) * (y - 3 - x) * (y - 3 + x) := by
  simp [G]

lemma memF (v : Fin 2 → ℝ) :
    v ∈ zeroSet F ↔ v 1 = 0 ∧ (v 0 = 0 ∨ v 0 = 2 ∨ v 0 = -2) := by
  simp only [zeroSet, Set.mem_setOf_eq, evalF]
  constructor
  · intro h
    have h1 : v 0 ^ 2 * (v 0 ^ 2 - 4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0 * (v 0 ^ 2 - 4)), sq_nonneg (v 1)]
    have h2 : v 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (v 0 * (v 0 ^ 2 - 4)), sq_nonneg (v 1)]
    refine ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h2, ?_⟩
    rcases mul_eq_zero.mp h1 with h | h
    · left; exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    · have h3 := pow_eq_zero_iff (two_ne_zero) |>.mp h
      have : (v 0 - 2) * (v 0 + 2) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp this with h4 | h4
      · right; left; linarith
      · right; right; linarith
  · rintro ⟨h1, h0 | h0 | h0⟩ <;> rw [h1, h0] <;> norm_num

lemma F_sub_G {v : Fin 2 → ℝ} (hv : v ∈ zeroSet F) : v ∈ zeroSet G := by
  have h1 := ((memF v).mp hv).1
  show eval v G = 0
  simp [G, h1]

lemma nz {h : MvPolynomial (Fin 2) ℝ} (hZ : zeroSet F = zeroSet G ∩ zeroSet h) (x y : ℝ)
    (hg : eval ![x, y] G = 0) (hf : ¬ (y = 0 ∧ (x = 0 ∨ x = 2 ∨ x = -2))) :
    eval ![x, y] h ≠ 0 := by
  intro he
  apply hf
  have : ![x, y] ∈ zeroSet F := by rw [hZ]; exact ⟨hg, he⟩
  simpa using (memF _).mp this

lemma zer {h : MvPolynomial (Fin 2) ℝ} (hZ : zeroSet F = zeroSet G ∩ zeroSet h) (x : ℝ)
    (hx : x = 0 ∨ x = 2 ∨ x = -2) : eval ![x, 0] h = 0 := by
  have : ![x, 0] ∈ zeroSet F := (memF _).mpr ⟨by simp, by simpa using hx⟩
  rw [hZ] at this
  exact this.2

lemma pos_transfer {s : Set ℝ} (hs : IsPreconnected s) (φ : ℝ → ℝ) (hφ : ContinuousOn φ s)
    (hnz : ∀ x ∈ s, φ x ≠ 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (h : 0 < φ x) : 0 < φ y := by
  by_contra hle
  push_neg at hle
  obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hy hx hφ ⟨hle, h.le⟩
  exact hnz z hz hz0

lemma seg {h : MvPolynomial (Fin 2) ℝ} (hZ : zeroSet F = zeroSet G ∩ zeroSet h) (a b c d : ℝ)
    (hg : ∀ t : ℝ, eval ![a + t * (c - a), b + t * (d - b)] G = 0)
    (hf : ∀ t : ℝ, b + t * (d - b) = 0 →
      a + t * (c - a) ≠ 0 ∧ a + t * (c - a) ≠ 2 ∧ a + t * (c - a) ≠ -2)
    (h0 : 0 < eval ![a, b] h) : 0 < eval ![c, d] h := by
  have hc : Continuous fun t : ℝ => eval ![a + t * (c - a), b + t * (d - b)] h :=
    (MvPolynomial.continuous_eval h).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hne : ∀ t ∈ (Set.univ : Set ℝ), eval ![a + t * (c - a), b + t * (d - b)] h ≠ 0 := by
    intro t _
    apply nz hZ _ _ (hg t)
    rintro ⟨hy, hx⟩
    obtain ⟨h1, h2, h3⟩ := hf t hy
    rcases hx with hx | hx | hx
    · exact h1 hx
    · exact h2 hx
    · exact h3 hx
  have := pos_transfer isPreconnected_univ _ hc.continuousOn hne (Set.mem_univ 0)
    (Set.mem_univ 1) (by simpa using h0)
  simpa using this

/-- Restriction of `h` to the line `y = 0`. -/
noncomputable def R (h : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial ℝ) h

lemma R_eval (h : MvPolynomial (Fin 2) ℝ) (x : ℝ) : (R h).eval x = eval ![x, 0] h := by
  unfold R
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]; fin_cases i <;> simp

lemma R_deg (h : MvPolynomial (Fin 2) ℝ) : (R h).natDegree ≤ h.totalDegree := by
  unfold R
  conv_lhs => rw [h.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq]
  have hle := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  calc _ ≤ ((Polynomial.X : Polynomial ℝ) ^ m 0 * (0 : Polynomial ℝ) ^ m 1).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
    _ ≤ ((Polynomial.X : Polynomial ℝ) ^ m 0).natDegree + ((0 : Polynomial ℝ) ^ m 1).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ m 0 + m 1 * 0 := by
        gcongr
        · simp
        · exact Polynomial.natDegree_pow_le.trans (by simp)
    _ ≤ _ := by omega

lemma oneD (q : Polynomial ℝ) (hd : q.natDegree ≤ 5)
    (hnz : ∀ x : ℝ, x ≠ 0 → x ≠ 2 → x ≠ -2 → q.eval x ≠ 0)
    (z0 : q.eval 0 = 0) (z2 : q.eval 2 = 0) (zm2 : q.eval (-2) = 0)
    (p3 : 0 < q.eval (-3)) (p1 : 0 < q.eval (-1)) (q1 : 0 < q.eval 1) (q3 : 0 < q.eval 3) :
    False := by
  have hc : Continuous fun x => q.eval x := q.continuous
  -- local minimum at a root `r` with positive values at `l < r < u`
  have locmin : ∀ l r u : ℝ, l < r → r < u → q.eval r = 0 →
      (∀ x ∈ Set.Ico l r, x ≠ 0 ∧ x ≠ 2 ∧ x ≠ -2) →
      (∀ x ∈ Set.Ioc r u, x ≠ 0 ∧ x ≠ 2 ∧ x ≠ -2) →
      0 < q.eval l → 0 < q.eval u → q.derivative.eval r = 0 := by
    intro l r u hl hu hr hL hU pl pu
    have hmin : IsLocalMin (fun x => q.eval x) r := by
      refine Filter.mem_of_superset (Ioo_mem_nhds hl hu) ?_
      intro x hx
      show q.eval r ≤ q.eval x
      rw [hr]
      rcases lt_trichotomy x r with hxr | hxr | hxr
      · have := pos_transfer isPreconnected_Ico (fun x => q.eval x) hc.continuousOn
          (fun y hy => by obtain ⟨a1, a2, a3⟩ := hL y hy; exact hnz y a1 a2 a3)
          (Set.left_mem_Ico.mpr hl) ⟨hx.1.le, hxr⟩ pl
        exact this.le
      · rw [hxr, hr]
      · have := pos_transfer isPreconnected_Ioc (fun x => q.eval x) hc.continuousOn
          (fun y hy => by obtain ⟨a1, a2, a3⟩ := hU y hy; exact hnz y a1 a2 a3)
          (Set.right_mem_Ioc.mpr hu) ⟨hxr, hx.2.le⟩ pu
        exact this.le
    have := hmin.deriv_eq_zero
    rwa [Polynomial.deriv] at this
  have dm2 := locmin (-3) (-2) (-1) (by norm_num) (by norm_num) zm2
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith)
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith) p3 p1
  have d0 := locmin (-1) 0 1 (by norm_num) (by norm_num) z0
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith)
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith) p1 q1
  have d2 := locmin 1 2 3 (by norm_num) (by norm_num) z2
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith)
    (fun x hx => by obtain ⟨h1, h2⟩ := hx; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith) q1 q3
  have hq := Polynomial.as_sum_range' q 6 (by omega)
  have e : ∀ x : ℝ, q.eval x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 +
      q.coeff 3 * x ^ 3 + q.coeff 4 * x ^ 4 + q.coeff 5 * x ^ 5 := by
    intro x
    conv_lhs => rw [hq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Polynomial.eval_add,
      Polynomial.eval_monomial, Polynomial.eval_finset_sum]
    ring
  have e' : ∀ x : ℝ, q.derivative.eval x = q.coeff 1 + 2 * q.coeff 2 * x +
      3 * q.coeff 3 * x ^ 2 + 4 * q.coeff 4 * x ^ 3 + 5 * q.coeff 5 * x ^ 4 := by
    intro x
    conv_lhs => rw [hq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_sum,
      Polynomial.derivative_monomial, Polynomial.eval_add, Polynomial.eval_monomial,
      Polynomial.eval_finset_sum]
    norm_num
    ring
  rw [e] at z0 z2 zm2 q1
  rw [e'] at d0 d2 dm2
  norm_num at z0 z2 zm2 q1 d0 d2 dm2
  linarith

lemma core_pos (h : MvPolynomial (Fin 2) ℝ) (hZ : zeroSet F = zeroSet G ∩ zeroSet h)
    (p01 : 0 < eval ![0, 1] h) : 6 ≤ h.totalDegree := by
  by_contra hlt
  push_neg at hlt
  have pm10 : 0 < eval ![-1, 0] h := seg hZ 0 1 (-1) 0 (fun t => by rw [evalG]; ring)
    (fun t ht => by refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> linarith) p01
  have p10 : 0 < eval ![1, 0] h := seg hZ 0 1 1 0 (fun t => by rw [evalG]; ring)
    (fun t ht => by refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> linarith) p01
  have pm12 : 0 < eval ![-1, 2] h := seg hZ 0 1 (-1) 2 (fun t => by rw [evalG]; ring)
    (fun t ht => by refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> linarith) p01
  have pm30 : 0 < eval ![-3, 0] h := seg hZ (-1) 2 (-3) 0 (fun t => by rw [evalG]; ring)
    (fun t ht => by refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> linarith) pm12
  have p12 : 0 < eval ![1, 2] h := seg hZ 0 1 1 2 (fun t => by rw [evalG]; ring)
    (fun t ht => by refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> linarith) p01
  have p30 : 0 < eval ![3, 0] h := seg hZ 1 2 3 0 (fun t => by rw [evalG]; ring)
    (fun t ht => by refine ⟨?_, ?_, ?_⟩ <;> intro hx <;> linarith) p12
  apply oneD (R h) ((R_deg h).trans (by omega))
  · intro x h1 h2 h3
    rw [R_eval]
    exact nz hZ x 0 (by rw [evalG]; ring) (by simp [h1, h2, h3])
  · rw [R_eval]; exact zer hZ 0 (by norm_num)
  · rw [R_eval]; exact zer hZ 2 (by norm_num)
  · rw [R_eval]; exact zer hZ (-2) (by norm_num)
  · rw [R_eval]; exact pm30
  · rw [R_eval]; exact pm10
  · rw [R_eval]; exact p10
  · rw [R_eval]; exact p30

lemma core (h : MvPolynomial (Fin 2) ℝ) (hZ : zeroSet F = zeroSet G ∩ zeroSet h) :
    6 ≤ h.totalDegree := by
  have n01 : eval ![0, 1] h ≠ 0 := nz hZ 0 1 (by rw [evalG]; ring) (by norm_num)
  rcases n01.lt_or_gt with hneg | hpos
  · have hz : zeroSet (-h) = zeroSet h := by ext v; simp [zeroSet]
    rw [← totalDegree_neg]
    exact core_pos (-h) (hz ▸ hZ) (by simp; linarith)
  · exact core_pos h hZ hpos

lemma mul_le {p q : MvPolynomial (Fin 2) ℝ} {m n : ℕ} (hp : p.totalDegree ≤ m)
    (hq : q.totalDegree ≤ n) : (p * q).totalDegree ≤ m + n :=
  (totalDegree_mul p q).trans (add_le_add hp hq)

lemma lin_m (c : ℝ) : (X 1 - C c - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans
    (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))) (by rw [totalDegree_X]))

lemma lin_p (c : ℝ) : (X 1 - C c + X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans
    (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))) (by rw [totalDegree_X]))

lemma G_deg : G.totalDegree ≤ 5 := by
  have := mul_le (mul_le (mul_le (mul_le (le_of_eq (totalDegree_X (R := ℝ) (1 : Fin 2)))
    (lin_m 1)) (lin_p 1)) (lin_m 3)) (lin_p 3)
  unfold G
  omega

lemma F_deg : F.totalDegree ≤ 6 := by
  have hx0 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 * 1 :=
    (totalDegree_pow _ 2).trans (by rw [totalDegree_X])
  have hx1 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 * 1 :=
    (totalDegree_pow _ 2).trans (by rw [totalDegree_X])
  have h2 : (X 0 ^ 2 - C 4 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by omega) (by rw [totalDegree_C]; omega))
  have h3 : ((X 0 ^ 2 - C 4) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 * 2 :=
    (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 h2)
  have h4 := mul_le hx0 h3
  unfold F
  exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))

lemma G_pos : 0 < G.totalDegree := by
  by_contra h0
  have h0' : G.totalDegree = 0 := by omega
  have hC := totalDegree_eq_zero_iff_eq_C.mp h0'
  have e1 : eval ![0, 0] G = 0 := by rw [evalG]; ring
  have e2 : eval ![0, 2] G = 2 := by rw [evalG]; norm_num
  rw [hC, eval_C] at e1 e2
  linarith

end OMA.P_mo_486019_c2

open OMA.P_mo_486019_c2 in
/-- Counterexample f = x²(x²-4)² + y², g = y(y-1-x)(y-1+x)(y-3-x)(y-3+x): any h cutting out
V(f) inside V(g) is positive on the four slanted lines, so h(x,0) has double roots at 0, ±2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486019_c2.main) := by
  intro H
  have hF6 : 6 ≤ F.totalDegree :=
    core F (by ext v; exact ⟨fun hv => ⟨F_sub_G hv, hv⟩, fun hv => hv.2⟩)
  obtain ⟨h, hd, hZ⟩ := H F G G_pos (by have := G_deg; omega) (fun v hv => F_sub_G hv)
  have := core h hZ
  have := F_deg
  omega
