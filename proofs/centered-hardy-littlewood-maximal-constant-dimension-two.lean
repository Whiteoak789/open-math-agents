import OMAStatements.S_centered_hardy_littlewood_maximal_constant_dimension_two

open OMA.S_centered_hardy_littlewood_maximal_constant_dimension_two

namespace OMA.P_centered_hardy_littlewood_maximal_constant_dimension_two

open MeasureTheory Set

lemma cube_eq (x : Fin 2 → ℝ) {r : ℝ} (hr : 0 ≤ r) : cube x r = Metric.closedBall x r := by
  ext y
  simp only [cube, mem_setOf_eq, Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq]

lemma vol_ball (x : Fin 2 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rw [Real.volume_pi_closedBall x hr]
  simp

lemma vol_cube (x : Fin 2 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (cube x r)).toReal = (2 * r) ^ 2 := by
  rw [cube_eq x hr, vol_ball x hr, ENNReal.toReal_ofReal (by positivity)]

/-! ### Upper bound -/

lemma upper_aux (f : (Fin 2 → ℝ) → ℝ) (hf : Integrable f volume) {α : ℝ} (hα : 0 < α)
    {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal α * volume {x : Fin 2 → ℝ | ENNReal.ofReal α ≤ maximal f x} ≤
      ENNReal.ofReal (s * (1 + s) ^ 2 * ∫ x, |f x|) := by
  have hs0 : 0 < s := by linarith
  set E := {x : Fin 2 → ℝ | ENNReal.ofReal α ≤ maximal f x} with hE
  set β := α / s with hβ
  have hβ0 : 0 < β := by positivity
  have hβα : β < α := div_lt_self hα hs
  have hfa : Integrable (fun x => |f x|) volume := hf.abs
  have key : ∀ x : Fin 2 → ℝ, ∃ r : ℝ, x ∈ E →
      0 < r ∧ β * (2 * r) ^ 2 ≤ ∫ y in Metric.closedBall x r, |f y| := by
    intro x
    by_cases hx : x ∈ E
    · have h1 : ENNReal.ofReal β < maximal f x :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hα).2 hβα) hx
      unfold maximal at h1
      rw [lt_iSup_iff] at h1
      obtain ⟨r, h1⟩ := h1
      rw [lt_iSup_iff] at h1
      obtain ⟨hr, h1⟩ := h1
      refine ⟨r, fun _ => ⟨hr, ?_⟩⟩
      have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβ0.le).1 h1
      rw [vol_cube x hr.le, cube_eq x hr.le, lt_div_iff₀ (by positivity)] at h2
      exact h2.le
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using key
  have hbound : ∀ a ∈ E, r a ≤ Real.sqrt ((∫ x, |f x|) / (4 * β)) := by
    intro a ha
    obtain ⟨h0, h1⟩ := hr a ha
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    have h2 : ∫ y in Metric.closedBall a (r a), |f y| ≤ ∫ x, |f x| :=
      setIntegral_le_integral hfa (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    nlinarith
  obtain ⟨u, huE, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a : Fin 2 → ℝ => Metric.closedBall a (r a)) E r s hs (fun a ha => (hr a ha).1.le)
    _ hbound (fun a ha => ⟨a, Metric.mem_closedBall_self (hr a ha).1.le⟩)
  have hucount : u.Countable := by
    apply hud.countable_of_nonempty_interior
    intro a ha
    exact ⟨a, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (hr a (huE ha)).1)⟩
  have hsub : E ⊆ ⋃ b ∈ u, Metric.closedBall b ((1 + s) * r b) := by
    intro a ha
    obtain ⟨b, hb, ⟨z, hz1, hz2⟩, hab⟩ := hcov a ha
    refine mem_iUnion₂.2 ⟨b, hb, ?_⟩
    rw [Metric.mem_closedBall] at hz1 hz2 ⊢
    have := dist_triangle_left a b z
    linarith
  have hterm : ∀ b : u, ENNReal.ofReal α *
      volume (Metric.closedBall (b : Fin 2 → ℝ) ((1 + s) * r b)) ≤
      ENNReal.ofReal (s * (1 + s) ^ 2) *
        ∫⁻ y in Metric.closedBall (b : Fin 2 → ℝ) (r b), ENNReal.ofReal |f y| := by
    intro b
    obtain ⟨h0, h1⟩ := hr b (huE b.2)
    rw [vol_ball _ (by positivity), ← ofReal_integral_eq_lintegral_ofReal hfa.integrableOn
      (Filter.Eventually.of_forall fun _ => abs_nonneg _),
      ← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hαβ : α = s * β := by rw [hβ]; field_simp
    calc α * (2 * ((1 + s) * r b)) ^ 2 = s * (1 + s) ^ 2 * (β * (2 * r b) ^ 2) := by
          rw [hαβ]; ring
      _ ≤ _ := by gcongr
  haveI := hucount.to_subtype
  calc ENNReal.ofReal α * volume E
      ≤ ENNReal.ofReal α * ∑' b : u, volume (Metric.closedBall (b : Fin 2 → ℝ) ((1 + s) * r b)) := by
        gcongr
        exact (measure_mono hsub).trans (measure_biUnion_le volume hucount _)
    _ = ∑' b : u, ENNReal.ofReal α *
          volume (Metric.closedBall (b : Fin 2 → ℝ) ((1 + s) * r b)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' b : u, ENNReal.ofReal (s * (1 + s) ^ 2) *
        ∫⁻ y in Metric.closedBall (b : Fin 2 → ℝ) (r b), ENNReal.ofReal |f y| :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (s * (1 + s) ^ 2) * ∑' b : u,
        ∫⁻ y in Metric.closedBall (b : Fin 2 → ℝ) (r b), ENNReal.ofReal |f y| :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (s * (1 + s) ^ 2) *
        ∫⁻ y in ⋃ b ∈ u, Metric.closedBall b (r b), ENNReal.ofReal |f y| := by
        rw [lintegral_biUnion hucount (fun b _ => Metric.isClosed_closedBall.measurableSet) hud]
    _ ≤ ENNReal.ofReal (s * (1 + s) ^ 2) * ∫⁻ y, ENNReal.ofReal |f y| := by
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal (s * (1 + s) ^ 2 * ∫ x, |f x|) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hfa
          (Filter.Eventually.of_forall fun _ => abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]

lemma admissible_four : Admissible 4 := by
  intro f hf α hα
  have hc : Continuous fun s : ℝ => ENNReal.ofReal (s * (1 + s) ^ 2 * ∫ x, |f x|) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have ht : Filter.Tendsto (fun s : ℝ => ENNReal.ofReal (s * (1 + s) ^ 2 * ∫ x, |f x|))
      (nhdsWithin 1 (Ioi 1)) (nhds (ENNReal.ofReal (4 * ∫ x, |f x|))) := by
    have h := hc.tendsto 1
    have e : (1 : ℝ) * (1 + 1) ^ 2 = 4 := by norm_num
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact upper_aux f hf hα hs

/-! ### Lower bound -/

/-- lattice points -/
def pt (p : ℤ × ℤ) : Fin 2 → ℝ := ![100 * (p.1 : ℝ), 134 * (p.2 : ℝ)]

/-- index grid -/
noncomputable def G : Finset (ℤ × ℤ) := Finset.Icc (-1000) 1000 ×ˢ Finset.Icc (-1000) 1000

/-- the small squares -/
def sq (p : ℤ × ℤ) : Set (Fin 2 → ℝ) := Metric.closedBall (pt p) (1 / 10)

/-- the test function -/
noncomputable def F (x : Fin 2 → ℝ) : ℝ := ∑ p ∈ G, (sq p).indicator (fun _ => (1 : ℝ)) x

lemma sq_meas (p : ℤ × ℤ) : MeasurableSet (sq p) := Metric.isClosed_closedBall.measurableSet

lemma sq_vol (p : ℤ × ℤ) : volume (sq p) = ENNReal.ofReal (1 / 25) := by
  unfold sq
  rw [vol_ball _ (by norm_num)]
  norm_num

lemma sq_int (p : ℤ × ℤ) : Integrable ((sq p).indicator (fun _ => (1 : ℝ))) volume := by
  rw [integrable_indicator_iff (sq_meas p)]
  apply integrableOn_const
  · rw [sq_vol]; exact ENNReal.ofReal_ne_top
  · simp

lemma F_int : Integrable F volume := by
  unfold F
  exact integrable_finset_sum _ fun p _ => sq_int p

lemma F_nonneg (x : Fin 2 → ℝ) : 0 ≤ F x :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

lemma F_abs (x : Fin 2 → ℝ) : |F x| = F x := abs_of_nonneg (F_nonneg x)

lemma sq_integral (p : ℤ × ℤ) : ∫ x, (sq p).indicator (fun _ => (1 : ℝ)) x = 1 / 25 := by
  rw [integral_indicator (sq_meas p), setIntegral_const, Measure.real, sq_vol,
    ENNReal.toReal_ofReal (by norm_num)]
  simp

lemma F_integral : ∫ x, |F x| = 2001 ^ 2 / 25 := by
  simp only [F_abs]
  unfold F
  rw [integral_finset_sum _ fun p _ => sq_int p]
  simp only [sq_integral, Finset.sum_const]
  have : G.card = 2001 ^ 2 := by
    unfold G
    rw [Finset.card_product, Int.card_Icc]
    rfl
  rw [this]
  norm_num

lemma maximal_ge (q : Fin 2 → ℝ) (S : Finset (ℤ × ℤ)) (hS : S ⊆ G) {r : ℝ} (hr : 0 < r)
    (h : ∀ p ∈ S, |100 * (p.1 : ℝ) - q 0| ≤ r ∧ |134 * (p.2 : ℝ) - q 1| ≤ r)
    {A : ℝ} (hA : A * (2 * (r + 1 / 10)) ^ 2 ≤ S.card / 25) :
    ENNReal.ofReal A ≤ maximal F q := by
  have hr' : 0 < r + 1 / 10 := by linarith
  unfold maximal
  refine le_iSup₂_of_le (r + 1 / 10) hr' (ENNReal.ofReal_le_ofReal ?_)
  rw [vol_cube q hr'.le, cube_eq q hr'.le, le_div_iff₀ (by positivity)]
  refine hA.trans ?_
  simp only [F_abs]
  have h1 : ∀ p ∈ S, ∫ x in Metric.closedBall q (r + 1 / 10),
      (sq p).indicator (fun _ => (1 : ℝ)) x = 1 / 25 := by
    intro p hp
    have hsub : sq p ⊆ Metric.closedBall q (r + 1 / 10) := by
      apply Metric.closedBall_subset_closedBall'
      have : dist (pt p) q ≤ r := by
        rw [dist_pi_le_iff hr.le]
        intro i
        rw [Real.dist_eq]
        fin_cases i
        · simpa [pt] using (h p hp).1
        · simpa [pt] using (h p hp).2
      linarith
    rw [setIntegral_indicator (sq_meas p), inter_eq_self_of_subset_right hsub,
      ← integral_indicator (sq_meas p), sq_integral]
  calc (S.card : ℝ) / 25 = ∑ p ∈ S, ∫ x in Metric.closedBall q (r + 1 / 10),
        (sq p).indicator (fun _ => (1 : ℝ)) x := by
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ p ∈ G, ∫ x in Metric.closedBall q (r + 1 / 10),
        (sq p).indicator (fun _ => (1 : ℝ)) x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hS
        intro p _ _
        exact integral_nonneg fun x => indicator_nonneg (fun _ _ => zero_le_one) _
    _ = ∫ x in Metric.closedBall q (r + 1 / 10), F x := by
        unfold F
        rw [integral_finset_sum _ fun p _ => (sq_int p).integrableOn]

/-- the level -/
noncomputable def lev : ℝ := 1229 / 10 ^ 7 / 25

lemma covered (q : Fin 2 → ℝ) (h0 : |q 0| ≤ 99800) (h1 : |q 1| ≤ 133732) :
    ENNReal.ofReal lev ≤ maximal F q := by
  obtain ⟨i, hi1, hi2⟩ : ∃ i : ℤ, 100 * (i : ℝ) - q 0 ≤ 50 ∧ -50 ≤ 100 * (i : ℝ) - q 0 := by
    have := abs_le.1 (abs_sub_round (q 0 / 100))
    exact ⟨round (q 0 / 100), by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, 134 * (j : ℝ) - q 1 ≤ 67 ∧ -67 ≤ 134 * (j : ℝ) - q 1 := by
    have := abs_le.1 (abs_sub_round (q 1 / 134))
    exact ⟨round (q 1 / 134), by linarith [this.1], by linarith [this.2]⟩
  rw [abs_le] at h0 h1
  have bi1 : i ≤ 999 := by
    have : (i : ℝ) < 1000 := by linarith
    have : i < 1000 := by exact_mod_cast this
    omega
  have bi2 : -999 ≤ i := by
    have : (-1000 : ℝ) < i := by linarith
    have : -1000 < i := by exact_mod_cast this
    omega
  have bj1 : j ≤ 999 := by
    have : (j : ℝ) < 1000 := by linarith
    have : j < 1000 := by exact_mod_cast this
    omega
  have bj2 : -999 ≤ j := by
    have : (-1000 : ℝ) < j := by linarith
    have : -1000 < j := by exact_mod_cast this
    omega
  obtain ⟨e, he, he1, he2⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (e : ℝ) * (100 * (i : ℝ) - q 0) ≤ 0 ∧
      -50 ≤ (e : ℝ) * (100 * (i : ℝ) - q 0) := by
    rcases le_total (100 * (i : ℝ) - q 0) 0 with h | h
    · exact ⟨1, Or.inl rfl, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-1, Or.inr rfl, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ (d : ℝ) * (134 * (j : ℝ) - q 1) ≤ 0 ∧
      -67 ≤ (d : ℝ) * (134 * (j : ℝ) - q 1) := by
    rcases le_total (134 * (j : ℝ) - q 1) 0 with h | h
    · exact ⟨1, Or.inl rfl, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨-1, Or.inr rfl, by push_cast; linarith, by push_cast; linarith⟩
  by_cases c1 : (d : ℝ) * (134 * (j : ℝ) - q 1) ≤ -45
  · by_cases c2 : (e : ℝ) * (100 * (i : ℝ) - q 0) ≤ -10
    · -- four points
      refine maximal_ge q (({i, i + e} : Finset ℤ) ×ˢ ({j, j + d} : Finset ℤ)) ?_
        (r := 90) (by norm_num) ?_ ?_
      · intro p hp
        simp only [G, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc] at hp ⊢
        omega
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
        obtain ⟨ha, hb⟩ := hp
        constructor
        · rcases he with rfl | rfl <;> rcases ha with rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
        · rcases hd with rfl | rfl <;> rcases hb with rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
      · rw [Finset.card_product, Finset.card_pair (by omega), Finset.card_pair (by omega)]
        norm_num [lev]
    · -- six points
      push Not at c2
      refine maximal_ge q (({i, i + 1, i - 1} : Finset ℤ) ×ˢ ({j, j + d} : Finset ℤ)) ?_
        (r := 110) (by norm_num) ?_ ?_
      · intro p hp
        simp only [G, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc] at hp ⊢
        omega
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
        obtain ⟨ha, hb⟩ := hp
        constructor
        · rcases he with rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
        · rcases hd with rfl | rfl <;> rcases hb with rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
      · have h3 : ({i, i + 1, i - 1} : Finset ℤ).card = 3 :=
          Finset.card_eq_three.2 ⟨i, i + 1, i - 1, by omega, by omega, by omega, rfl⟩
        rw [Finset.card_product, h3, Finset.card_pair (by omega)]
        norm_num [lev]
  · push Not at c1
    by_cases c2 : (e : ℝ) * (100 * (i : ℝ) - q 0) ≤ -45
    · -- two points
      refine maximal_ge q (({i, i + e} : Finset ℤ) ×ˢ ({j} : Finset ℤ)) ?_
        (r := 60) (by norm_num) ?_ ?_
      · intro p hp
        simp only [G, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_Icc] at hp ⊢
        omega
      · rintro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hp
        obtain ⟨ha, rfl⟩ := hp
        constructor
        · rcases he with rfl | rfl <;> rcases ha with rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
        · rcases hd with rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
      · rw [Finset.card_product, Finset.card_pair (by omega), Finset.card_singleton]
        norm_num [lev]
    · -- one point
      push Not at c2
      refine maximal_ge q {(i, j)} ?_ (r := 45) (by norm_num) ?_ ?_
      · intro p hp
        rw [Finset.mem_singleton] at hp
        subst hp
        simp only [G, Finset.mem_product, Finset.mem_Icc]
        omega
      · intro p hp
        rw [Finset.mem_singleton] at hp
        subst hp
        constructor
        · rcases he with rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
        · rcases hd with rfl | rfl <;> push_cast at * <;>
            rw [abs_le] <;> constructor <;> linarith
      · rw [Finset.card_singleton]
        norm_num [lev]

lemma lower {C : ℝ} (hC : Admissible C) : (1.6213 : ℝ) ≤ C := by
  have hl : 0 < lev := by norm_num [lev]
  have h := hC F F_int lev hl
  rw [F_integral] at h
  have hbox : ENNReal.ofReal (199600 * 267464) ≤
      volume {x : Fin 2 → ℝ | ENNReal.ofReal lev ≤ maximal F x} := by
    have hv : volume (Icc (![-99800, -133732] : Fin 2 → ℝ) ![99800, 133732]) =
        ENNReal.ofReal (199600 * 267464) := by
      rw [Real.volume_Icc_pi, Fin.prod_univ_two, ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [← hv]
    apply measure_mono
    intro q hq
    rw [mem_Icc, Pi.le_def, Pi.le_def] at hq
    have a0 := hq.1 0
    have a1 := hq.1 1
    have b0 := hq.2 0
    have b1 := hq.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1 b0 b1
    exact covered q (abs_le.2 ⟨a0, b0⟩) (abs_le.2 ⟨a1, b1⟩)
  have h2 : ENNReal.ofReal (lev * (199600 * 267464)) ≤ ENNReal.ofReal (C * (2001 ^ 2 / 25)) := by
    rw [ENNReal.ofReal_mul hl.le]
    exact (mul_le_mul_right hbox _).trans h
  by_contra hlt
  push Not at hlt
  have h3 : lev * (199600 * 267464) ≤ C * (2001 ^ 2 / 25) := by
    by_contra h4
    push Not at h4
    exact absurd h2 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h4))
  unfold lev at h3
  norm_num at h3 hlt
  linarith

lemma const_le : (3 / 4 - Real.sqrt 2 / 4 + Real.sqrt 6 / 2 : ℝ) ≤ 1.6213 := by
  have h2 : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h6 : Real.sqrt 6 ≤ 2.4495 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  norm_num at h2 h6 ⊢
  linarith

end OMA.P_centered_hardy_littlewood_maximal_constant_dimension_two

theorem OMA.solution : type_of% @OMA.S_centered_hardy_littlewood_maximal_constant_dimension_two.main := by
  constructor
  · exact le_csInf ⟨4, OMA.P_centered_hardy_littlewood_maximal_constant_dimension_two.admissible_four⟩
      fun C hC =>
        OMA.P_centered_hardy_littlewood_maximal_constant_dimension_two.const_le.trans
          (OMA.P_centered_hardy_littlewood_maximal_constant_dimension_two.lower hC)
  · exact csInf_le ⟨1.6213, fun C hC =>
        OMA.P_centered_hardy_littlewood_maximal_constant_dimension_two.lower hC⟩
      OMA.P_centered_hardy_littlewood_maximal_constant_dimension_two.admissible_four
