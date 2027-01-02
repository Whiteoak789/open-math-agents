import OMAStatements.S_mo_147406
import Mathlib

section
open OMA.S_mo_147406 Finset Filter MeasureTheory

private def I (s j : ℕ) : Set ℝ := Set.Ico ((j:ℝ) / (2 * s + 1)) ((j + 1) / (2 * s + 1))

private def blk (p : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := p (Nat.sqrt k) (k - Nat.sqrt k ^ 2)

private noncomputable def ind (t x : ℝ) : ℝ := if x < t then 1 else 0

private theorem left_mem (s j : ℕ) : (j:ℝ) / (2 * s + 1) ∈ I s j :=
  ⟨le_rfl, div_lt_div_of_pos_right (lt_add_one _) (by positivity)⟩

private theorem mem_cell (s : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) : ∃ j < 2 * s + 1, x ∈ I s j := by
  have hm : (0:ℝ) < 2 * s + 1 := by positivity
  have h := mul_nonneg hx.1 hm.le
  refine ⟨_, ?_, (div_le_iff₀ hm).2 (Nat.floor_le h), (lt_div_iff₀ hm).2 (Nat.lt_floor_add_one _)⟩
  rw [Nat.floor_lt h]; push_cast; nlinarith [hx.2]

private theorem sum_blk (p : ℕ → ℕ → ℝ) (G : ℝ → ℝ) (S : ℕ) :
    ∑ k ∈ range (S ^ 2), G (blk p k) = ∑ s ∈ range S, ∑ j ∈ range (2 * s + 1), G (p s j) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [show (S + 1) ^ 2 = S ^ 2 + (2 * S + 1) by ring, sum_range_add, ih, sum_range_succ (n := S)]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [blk, Nat.sqrt_add_eq' S (by omega), Nat.add_sub_cancel_left]

private theorem Icc_range (F : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Icc 1 N, F (k - 1) = ∑ k ∈ range N, F k := by
  induction N <;> simp [sum_Icc_succ_top, sum_range_succ, *]

section
variable (p : ℕ → ℕ → ℝ) (hp : ∀ s j, p s j ∈ I s j)
include hp

private theorem blk_mem (n : ℕ) : blk p n ∈ Set.Ico (0:ℝ) 1 := by
  have hj : n - Nat.sqrt n ^ 2 < 2 * Nat.sqrt n + 1 := by
    have := Nat.sqrt_le_add n; rw [sq]; omega
  obtain ⟨a, b⟩ := hp (Nat.sqrt n) (n - Nat.sqrt n ^ 2)
  exact ⟨le_trans (by positivity) a, b.trans_le ((div_le_one (by positivity)).2 (by exact_mod_cast hj))⟩

private theorem block_bound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : ℕ) :
    |∑ j ∈ range (2 * s + 1), (ind t (p s j) - t)| ≤ 1 := by
  have hm : (0:ℝ) < 2 * s + 1 := by positivity
  have h1 := Nat.floor_le (mul_nonneg ht0 hm.le)
  have h2 := Nat.lt_floor_add_one (t * (2 * s + 1))
  set k := ⌊t * (2 * s + 1)⌋₊
  have lo : range k ⊆ (range (2 * s + 1)).filter (fun j => p s j < t) := fun j hj => by
    have hj : (j:ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 hj
    have : (j:ℝ) < (2 * s + 1 : ℕ) := by push_cast; nlinarith
    refine mem_filter.2 ⟨mem_range.2 (by exact_mod_cast this), (hp s j).2.trans_le ?_⟩
    rw [div_le_iff₀ hm]; linarith
  have hi : (range (2 * s + 1)).filter (fun j => p s j < t) ⊆ range (k + 1) := fun j hj => by
    have := (hp s j).1.trans_lt (mem_filter.1 hj).2
    rw [div_lt_iff₀ hm] at this
    exact mem_range.2 (by exact_mod_cast this.trans h2)
  have a := card_le_card lo
  have b := card_le_card hi
  rw [card_range] at a b
  rify at a b
  simp [ind, sum_sub_distrib, sum_boole, abs_le]
  constructor <;> nlinarith

private theorem tend (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun N : ℕ => (∑ k ∈ range N, ind t (blk p k)) / N) atTop (nhds t) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hg : Tendsto (fun N : ℕ => 3 * (√N / N : ℝ)) atTop (nhds 0) := by
    simp_rw [Real.sqrt_div_self]
    simpa using (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul (3:ℝ)
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun N hN => ?_) hg
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_sub' hN'.ne', Real.norm_eq_abs, abs_div, Nat.abs_cast, ← mul_div_assoc]
  gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt zero_le_three)
  have hr : N - N.sqrt ^ 2 ≤ 2 * N.sqrt := by
    have := Nat.sqrt_le_add N; rw [sq]; omega
  rify [Nat.sqrt_le' N] at hr
  have e : ∑ k ∈ range N, ind t (blk p k) - N * t = ∑ k ∈ range N, (ind t (blk p k) - t) := by
    simp [sum_sub_distrib]
  rw [e, ← sum_range_add_sum_Ico _ (Nat.sqrt_le' N), sum_blk p (fun x => ind t x - t)]
  have hA : |∑ s ∈ range N.sqrt, ∑ j ∈ range (2 * s + 1), (ind t (p s j) - t)| ≤ N.sqrt :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => block_bound p hp t ht0 ht1 s).trans_eq (by simp))
  have hB : |∑ k ∈ Ico (N.sqrt ^ 2) N, (ind t (blk p k) - t)| ≤ (N - N.sqrt ^ 2 : ℕ) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => abs_sub_le_of_nonneg_of_le
      (by unfold ind; positivity) (by unfold ind; split_ifs <;> norm_num) ht0 ht1).trans_eq (by simp))
  push_cast [Nat.sqrt_le' N] at hB
  refine (abs_add_le _ _).trans ?_
  linarith

private theorem equi : EquiDistrib (fun k => blk p (k - 1)) := by
  refine ⟨fun k _ => blk_mem p hp _, fun c d hc hcd hd => ?_⟩
  refine ((tend p hp d (hc.trans hcd) hd).sub (tend p hp c hc (hcd.trans hd))).congr fun N => ?_
  rw [← coe_filter, Set.ncard_coe_finset, ← sum_boole, ← sub_div, ← sum_sub_distrib,
    ← Icc_range fun k => ind d (blk p k) - ind c (blk p k)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  obtain h | h := lt_or_ge (blk p (k - 1)) c
  · simp [ind, h, h.not_ge, h.trans_le hcd]
  · simp [ind, h, h.not_gt]

end

section
variable (f : ℝ → ℝ) (L : ℝ)
    (H : ∀ a : ℕ → ℝ, EquiDistrib a →
      Tendsto (fun N : ℕ => (1 / (N:ℝ)) * ∑ k ∈ Icc 1 N, f (a k)) atTop (nhds L))
include H

private theorem key (p q : ℕ → ℕ → ℝ) (hp : ∀ s j, p s j ∈ I s j) (hq : ∀ s j, q s j ∈ I s j)
    (c : ℝ) (hc : 0 < c)
    (hs : ∀ s : ℕ, c * (2 * s + 1) ≤ ∑ j ∈ range (2 * s + 1), (f (p s j) - f (q s j))) : False := by
  have T := ((H _ (equi p hp)).sub (H _ (equi q hq))).comp (tendsto_pow_atTop (α := ℕ) two_ne_zero)
  rw [sub_self] at T
  refine hc.not_ge (ge_of_tendsto T ((eventually_gt_atTop 0).mono fun S hS => ?_))
  have e := sum_blk p (fun _ => c) S
  simp at e
  rw [Function.comp_apply, Icc_range (fun k => f (blk p k)), Icc_range (fun k => f (blk q k)), sum_blk,
    sum_blk, ← mul_sub, ← sum_sub_distrib, one_div_mul_eq_div, Nat.cast_pow,
    le_div_iff₀ (by positivity), mul_comm, e]
  exact sum_le_sum fun s _ => by simpa [mul_comm] using hs s

private theorem upper : ∃ M, ∀ x ∈ Set.Ico (0:ℝ) 1, f x ≤ M := by
  by_contra! hne
  have : ∀ s : ℕ, ∃ p : ℕ → ℝ, (∀ j, p j ∈ I s j) ∧
      1 * (2 * (s:ℝ) + 1) ≤ ∑ j ∈ range (2 * s + 1), (f (p j) - f (j / (2 * s + 1))) := by
    intro s
    obtain ⟨y, hy, hfy⟩ := hne (∑ j ∈ range (2 * s + 1), |f (j / (2 * s + 1))| + (2 * s + 1))
    obtain ⟨j, hj, hyj⟩ := mem_cell s hy
    refine ⟨fun i => if i = j then y else i / (2 * s + 1), fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      exacts [h ▸ hyj, left_mem s i]
    · rw [sum_eq_single_of_mem j (mem_range.2 hj) fun i _ h => by simp [h]]
      simp only [↓reduceIte]
      have := single_le_sum (f := fun i : ℕ => |f (i / (2 * s + 1))|) (fun i _ => abs_nonneg _)
        (mem_range.2 hj)
      linarith [le_abs_self (f (j / (2 * s + 1)))]
  choose p hp h using this
  exact key f L H p _ hp left_mem 1 one_pos h

private theorem cont : ∀ᵐ x ∂(volume.restrict (Set.Ico (0:ℝ) 1)), ContinuousAt f x := by
  classical
  let D : ℝ → Set ℝ := fun ε => {x | ∀ U ∈ nhds x, ∃ y ∈ U, ∃ z ∈ U, ε ≤ f y - f z}
  have h0 : ∀ ε > 0, volume.restrict (Set.Ico (0:ℝ) 1) (D ε) = 0 := by
    intro ε hε
    rw [Measure.restrict_apply' measurableSet_Ico]
    by_contra hn
    let B : ℕ → ℕ → Prop := fun s j => ∃ y ∈ I s j, ∃ z ∈ I s j, ε ≤ f y - f z
    have hch : ∀ s j : ℕ, ∃ y ∈ I s j, ∃ z ∈ I s j, (if B s j then ε else 0) ≤ f y - f z := by
      intro s j
      split_ifs with h
      exacts [h, ⟨_, left_mem s j, _, left_mem s j, (sub_self _).ge⟩]
    choose p hp q hq h using hch
    refine key f L H p q hp hq _ (mul_pos hε (ENNReal.toReal_pos hn
      (measure_ne_top_of_subset Set.inter_subset_right measure_Ico_lt_top.ne))) fun s => ?_
    refine le_trans ?_ (sum_le_sum fun j _ => h s j)
    have hm : (0:ℝ) < 2 * s + 1 := by positivity
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ ε, mul_assoc]
    gcongr
    rw [← le_div_iff₀ hm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have hcov : D ε ∩ Set.Ico (0:ℝ) 1 ⊆ (⋃ j ∈ (range (2 * s + 1)).filter (B s), I s j) ∪
        Set.range (fun j : ℕ => (j:ℝ) / (2 * s + 1)) := by
      rintro x ⟨hxD, hx⟩
      obtain ⟨j, hj, h1, h2⟩ := mem_cell s hx
      obtain rfl | h3 := h1.eq_or_lt
      · exact Or.inr ⟨j, rfl⟩
      obtain ⟨y, hy, z, hz, hyz⟩ := hxD _ (Ioo_mem_nhds h3 h2)
      exact Or.inl (Set.mem_biUnion (mem_filter.2 ⟨mem_range.2 hj, y, Set.Ioo_subset_Ico_self hy,
        z, Set.Ioo_subset_Ico_self hz, hyz⟩) ⟨h1, h2⟩)
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [(Set.countable_range _).measure_zero, add_zero]
    refine (measure_biUnion_finset_le _ _).trans_eq ?_
    simp [I, ← sub_div]
    simp [div_eq_mul_inv, ENNReal.ofReal_mul]
  have : ∀ᵐ x ∂(volume.restrict (Set.Ico (0:ℝ) 1)), ∀ n : ℕ, x ∉ D (1 / (n + 1)) :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (h0 _ (by positivity))
  filter_upwards [this] with x hx
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h : ¬∀ U ∈ nhds x, ∃ y ∈ U, ∃ z ∈ U, 1 / ((n:ℝ) + 1) ≤ f y - f z := hx n
  push Not at h
  obtain ⟨U, hU, h⟩ := h
  filter_upwards [hU] with y hy
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hxU := mem_of_mem_nhds hU
  exact ⟨(h y hy x hxU).trans hn, (h x hxU y hy).trans hn⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_147406.main := by
  intro f _ H
  refine ⟨?_, cont f _ H⟩
  obtain ⟨M1, h1⟩ := upper f _ H
  obtain ⟨M2, h2⟩ := upper (fun x => -f x) _ fun a ha => (H a ha).neg.congr fun N => by simp
  exact ⟨max M1 M2, fun x hx => abs_le'.2 ⟨le_max_of_le_left (h1 x hx), le_max_of_le_right (h2 x hx)⟩⟩

end
